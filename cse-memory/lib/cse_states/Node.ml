(** The owned content of a tree node: CSE's [Owned_Node] at the CompCert
    configuration ([bot_theories/]: [Compact_Node] over [Array_Node] over the
    full single, [With_Undefined] over [With_Zero] over [Fragment_Single] over
    [Int_Single]), over what it stores beside numbers ([FragmentSingle]). The
    names and the comments here say pointer for that payload, whichever it is;
    at a pointer it is [PointerNode].

    Values cross the interface as Gillian-C's GIL values ([{{ "int", n }}],
    [{{ "long", n }}], [{{ loc, ofs }}], [undefined]) and are read with
    Gillian-C's [MonadicSVal]. Inside a node an integer is held as stored and
    means its wrap at the node's chunk ([IntSingle.svalue_srel]); array elements
    are raw, integers as numbers and pointers as [{{ loc, ofs }}], as in
    Gillian-C's [SVArray]. *)

open Gil_syntax
open Monadic
module Delayed = Fast.Delayed
module Ppx_sat_runtime = Fast.Ppx_sat_runtime
module DR = Delayed_result
module SS = Gillian.Utils.Containers.SS
module NSVal = SVal
module SVal = MonadicSVal
module A = ByteArith
open Delayed.Syntax
open DR.Syntax

module Make (P : FragmentSingle.PAYLOAD) = struct
  type decline = Sigs.decline

  (** Whether a whole pointer is stored at the chunk. *)
  let is_pointer_chunk c = Chunk.equal (A.norm_chunk c) P.chunk

  (** The chunk a name stands for. Of the capability chunks a node knows its
      payload's alone. *)
  let chunk_of_string s : Chunk.t option =
    match Chunk.of_string s with
    | Mcap _ as c when not (is_pointer_chunk c) -> None
    | c -> Some c
    | exception Failure _ -> None

  let aligned = P.aligned

  (** The chunks where a pointer value is an array element: whole pointers at
      the pointer chunk, one fragment each at the byte chunk ([FragmentSingle.v]
      [outer_chunk]). *)
  let holds_pointers c =
    is_pointer_chunk c || Chunk.equal (A.norm_chunk c) A.byte_chunk

  (** The chunks where a program stores and loads a pointer value
      ([FragmentSingle.v] [store_outer]). *)
  let stores_pointers c =
    is_pointer_chunk c || (P.byte_stores && holds_pointers c)

  (** A node over a range [\[lo, hi)]. A run does not record its width, where
      [Compact_Node]'s does ([Compact u k], symbolically [SCompact]), and
      neither does an array: every operation is given the node's range, and they
      take their extent from it, as Gillian-C's [mem_val] does. A merge of two
      pieces records where its left piece ends, which the range alone does not
      say, and a slice which bytes of its value it is. *)
  type t =
    | Zeros  (** every byte zero ([Compact_Node.Compact], the run of zeros) *)
    | Undef
        (** every byte undefined ([Compact_Node.Compact], the run of undefined)
        *)
    | Single of { chunk : Chunk.t; value : SVal.t }
        (** one value filling its chunk ([Array_Node.single_node]): an integer
            ([SVint], [SVlong] at the 64-bit chunk) as stored, a whole pointer
            at the pointer chunk, or a float at its own chunk; never
            [SUndefined] *)
    | Array of {
        chunk : Chunk.t;
        values : Expr.t;
        ranged : bool;
        defined : bool;
      }
        (** a run of values at one chunk ([Array_Node.array_node]): a GIL list
            whose length is the range's width over the chunk's. At the pointer
            chunk an element may be a pointer, at the byte chunk a fragment
            value ([PAYLOAD.frag_value]), and any element may be undefined.
            [ranged]: the run is a specification's array of integers, one at an
            integer chunk and not in the class [{{ "ptr" }}]
            ([fragment_class_expr]), or a part of one, and every element is
            undefined or an integer in the chunk's range ([ranged_chunk]); a
            read tests the undefined case of the element it reads and, on the
            other side, learns its type and range, testing no other kind.
            [defined]: the run is a specification's array whose list is stated
            to be in the class [{{ "int" }}] ([defined_class_expr]), or a part
            of one: no element is undefined. It implies [ranged]. A read tests
            no undefined case, and a consume at a literal width learns each
            element's type and range *)
    | Merged of { left : t; lwidth : Expr.t; right : t }
        (** two adjacent pieces no single form holds, the left [lwidth] bytes
            wide ([Compact_Node.SMergedZ] and the slices [arr_slice] cuts):
            different chunks side by side, zeros beside a run they do not
            divide, the two sides of a cut through one array element, or a
            [ranged] run beside a run at its chunk not known to be in the
            chunk's range *)
    | Sliced of { base : t; from : int; len : int }
        (** bytes [\[from, from + len)] of the one value that [base] is, a
            [Single] or an [Array] of one element whose kind a cut did not read
            ([Compact_Node.SSlicedZ]): a cut inside a value leaves a slice of it
            on each side. Its cells are the value's, read when something reads
            them. Never the whole value: [0 < len] and [len] is less than the
            value's width ([slice]) *)
  [@@deriving yojson]

  let rec pp fmt = function
    | Zeros -> Fmt.string fmt "ZEROS"
    | Undef -> Fmt.string fmt "UNDEF"
    | Single { chunk; value } ->
        Fmt.pf fmt "(%a : %a)" SVal.pp value Chunk.pp chunk
    | Array { chunk; values; ranged; defined } ->
        Fmt.pf fmt "(%a : many %a%s%s)" Expr.pp values Chunk.pp chunk
          (if ranged then ", ranged" else "")
          (if defined then ", defined" else "")
    | Merged { left; lwidth; right } ->
        Fmt.pf fmt "@[<hov 1>[%a |%a| %a]@]" pp left Expr.pp lwidth pp right
    | Sliced { base; from; len } ->
        Fmt.pf fmt "(bytes %d..%d of %a)" from (from + len) pp base

  let ok = DR.ok
  let decline (msg : string) : ('a, decline) DR.t = DR.error msg
  let init ~size:_ = Undef

  (** A parent holding all zeros or all undefined content drops its children
      ([Compact_Fold_Symbolic.sfolds]: by constructor). *)
  let folds = function
    | Zeros | Undef -> true
    | _ -> false

  (* ------------------------------------------------------------------ *)
  (* Values                                                              *)
  (* ------------------------------------------------------------------ *)

  type kind = KInt | KPtr | KFloat | KUndef

  let is_undef_lit = function
    | Expr.Lit Undefined -> true
    | _ -> false

  (** The kind of a value and its raw element, as Gillian-C's
      [SVArray.singleton] writes it. *)
  let kind_and_raw : SVal.t -> kind * Expr.t = function
    | SVint e | SVlong e -> (KInt, e)
    | SVfloat e | SVsingle e -> (KFloat, e)
    | SUndefined -> (KUndef, Lit Undefined)
    | whole -> (KPtr, P.raw_of_sval whole)

  let raw_of_sval v = snd (kind_and_raw v)

  (** The value a node holds for the raw element [e] of known kind [k] at [ch].
  *)
  let sval_of_raw ch k e : SVal.t =
    match k with
    | KInt -> if Chunk.equal (A.norm_chunk ch) Mint64 then SVlong e else SVint e
    | KFloat -> (
        match A.norm_chunk ch with
        | Mfloat32 -> SVsingle e
        | _ -> SVfloat e)
    | KPtr -> P.sval_of_raw e
    | KUndef -> SUndefined

  let is_int e = Expr.Infix.(Expr.typeof e == Expr.type_ IntType)
  let is_num e = Expr.Infix.(Expr.typeof e == Expr.type_ NumberType)

  let syntactic_kind : Expr.t -> kind option = function
    | Lit (Int _) -> Some KInt
    | Lit (Num _) -> Some KFloat
    | Lit Undefined -> Some KUndef
    | e when P.is_visible e -> Some KPtr
    | _ -> None

  (** Element [k] of the list [xs]: of a sublist [l-sub(l, s, n)], element
      [s + k] of [l], which a solver reads more easily; only positions inside
      the node are read, so [k < n]. *)
  let nth_e (xs : Expr.t) (k : Expr.t) : Expr.t =
    match xs with
    | LstSub (l, s, _) -> Expr.list_nth_e l Expr.Infix.(s + k)
    | _ -> Expr.list_nth_e xs k

  let nth xs k = nth_e xs (Expr.int k)

  (** The facts a producer can learn of an element [e] of an array at [ch]
      ([Ptr_Single.selem_test]): an integer at an integer chunk, a number at a
      float chunk. At the pointer and byte chunks CSE's condition is a
      disjunction, an integer or a pointer value; Gillian's reducer types a
      variable once per formula, so that disjunction would read as its pointer
      side alone. It is not learned there: each reading decides the element's
      kind in its own branch ([elem_kind]). *)
  let elem_facts ch e =
    if A.is_float_chunk ch then [ is_num e ]
    else if holds_pointers ch then []
    else [ is_int e ]

  (** Whether a syntactic element is admissible at [ch]. *)
  let kind_admissible ch = function
    | KFloat -> A.is_float_chunk ch
    | KInt -> not (A.is_float_chunk ch)
    | KPtr -> holds_pointers ch
    | KUndef -> true

  (** [d], and everything after it in its branch, with a type environment of its
      own. Gillian's reducer records in place the type of each variable a
      learned fact uses in a typed position ([Pc.extend]), and the branches of
      one computation share the environment of the state it started from
      ([FINDINGS.md] §1.1). The two kinds of an element type it differently: an
      integer branch's arithmetic records [Int], a pointer branch's [List].
      Shared, the first such record reaches the other kind's branch, which then
      either loses its satisfiable path or, holding the other type as a learned
      type, raises when the engine takes it back ([Pc.to_gpc]: "Type_env update:
      Conflict"). *)
  let own_type_env (d : 'a Delayed.t) : 'a Delayed.t =
    Delayed.of_resolver (fun ~curr_pc ->
        Delayed.resolve ~curr_pc:(Pc.copy curr_pc) d)

  (** [undef ()] where the element [e] may be undefined and is, [defined ()]
      where it is not, each in its own type environment; no test where [e] is
      syntactically a value. *)
  let branch_undef
      (e : Expr.t)
      ~(undef : unit -> 'a Delayed.t)
      ~(defined : unit -> 'a Delayed.t) : 'a Delayed.t =
    match e with
    | Lit Undefined -> undef ()
    | Lit _ | EList _ -> defined ()
    | _ ->
        Delayed.branch_on
          Expr.Infix.(e == Expr.Lit Undefined)
          ~then_:(fun () -> own_type_env (undef ()))
          ~else_:(fun () -> own_type_env (defined ()))

  (** The kind of the element [e] of an array at [ch], as [Ptr_Single] reads an
      element of unknown kind ([SVElem]). At the pointer and byte chunks the
      read branches on the integer test, and the other branch takes the element
      to be a pointer value (at the byte chunk, a fragment's). That assumption
      stands in for the condition CSE's producer publishes for every element
      there, an integer or a pointer ([Ptr_Single.selem_test], of each element
      by [Array_Node.selems_pc]), which [elem_facts] cannot learn: CSE's [array]
      resource is false for an element that is neither, so no state an array
      describes holds one, and no read here has a third branch. At another chunk
      the element is an integer, and at a float chunk a number, the condition
      the producer of an array of literal count learns; a read learns it for an
      element of an array of symbolic count. Each branch learns its own kind, in
      its own type environment ([own_type_env]). Before any of this the read
      tests whether the element is undefined ([branch_undef]), since an array's
      element may be. *)
  let rec elem_kind ch e : kind Delayed.t =
    match syntactic_kind e with
    | Some k -> Delayed.return k
    | None ->
        branch_undef e
          ~undef:(fun () -> Delayed.return KUndef)
          ~defined:(fun () -> elem_kind_defined ch e)

  and elem_kind_defined ch e : kind Delayed.t =
    match syntactic_kind e with
    | Some k -> Delayed.return k
    | None ->
        if not (holds_pointers ch) then
          Delayed.return ~learned:(elem_facts ch e)
            (if A.is_float_chunk ch then KFloat else KInt)
        else
          Delayed.branch_on (is_int e)
            ~then_:(fun () -> own_type_env (Delayed.return KInt))
            ~else_:(fun () ->
              own_type_env
                (let learned, learned_types = P.learned ch e in
                 Delayed.return ~learned ~learned_types KPtr))

  (** The chunks at which the elements of a specification's array are integers
      in the chunk's range: every chunk but the pointer chunk, whose elements
      may be pointers, and the float chunks. At the byte chunk CSE keeps pointer
      fragments as a second kind of element, in any array there; here an array
      whose elements are fragments says so by its class ([fragment_class_expr]).
      The rule is CSE's ([Int_Single.elem_srel] at a chunk of its
      [Range_Config]). CSE publishes the range of a list of symbolic count as
      one fact ([Single_Node_Symbolic_Facts.kind_pc], [Op1AllIn]), where the
      port learns each element's range when it reads it ([byte_range_facts]).
      Gillian-C learns [[0, 255]] of the byte chunk's elements alone
      ([SVArray.learn_chunk]). *)
  let ranged_chunk ch = not (is_pointer_chunk ch || A.is_float_chunk ch)

  (** The least and the greatest integer a [ranged_chunk] holds: the range an
      [ints_in] fact states of the elements of an array at the chunk. *)
  let chunk_bounds (ch : Chunk.t) =
    let b = A.bits ch in
    if A.is_signed ch then (Z.neg (A.zpow2 (b - 1)), Z.pred (A.zpow2 (b - 1)))
    else (Z.zero, Z.pred (A.zpow2 b))

  (** What a read learns of an element of a ranged run: an integer in the
      chunk's range. *)
  let ranged_facts ch e = [ is_int e; A.in_range ch e ]

  (** The class list of an array resource, its third in: the class every element
      of its list is in. [{{ "int" }}]: every element is an integer in the
      chunk's range and none is undefined ([defined]). [{{ "ptr" }}]: the array
      is at the byte chunk and every element is a fragment of a pointer. An
      array with no class list holds integers, any of them possibly undefined.

      A consume answers from the ins alone, and what it answers is compared with
      the specification's list afterwards. So the class, and not the list, is
      what says at a call that fragments are asked for. *)
  let defined_class_expr = Expr.EList [ Expr.string "int" ]

  let fragment_class_expr = Expr.EList [ Expr.string "ptr" ]

  let is_class name (e : Expr.t) =
    match e with
    | EList [ Lit (String s) ] | Lit (LList [ String s ]) -> String.equal s name
    | _ -> false

  let is_defined_class = is_class "int"
  let is_fragment_class = is_class "ptr"

  (** The class of a part whose out is an element as an array's list holds it, a
      number for an integer, and not a value: of an element of unknown kind no
      expression says the value. *)
  let element_class_expr = Expr.EList [ Expr.string "elem" ]

  let is_element_class = is_class "elem"

  (** The elements of a list that is written out. *)
  let written_elems : Expr.t -> Expr.t list option = function
    | EList l -> Some l
    | Lit (LList l) -> Some (List.map (fun v -> Expr.Lit v) l)
    | _ -> None

  (** The facts that make every element of [xs] a fragment's value; [None] where
      [xs] is not written out, is empty, or has an element of another form. *)
  let written_fragments (xs : Expr.t) : Expr.t list option =
    match written_elems xs with
    | None | Some [] -> None
    | Some es ->
        List.fold_right
          (fun e acc ->
            match (P.written_fragment e, acc) with
            | Some facts, Some rest -> Some (facts @ rest)
            | _ -> None)
          es (Some [])

  let is_written_fragment e = Option.is_some (P.written_fragment e)

  (** Whether an element that the list [xs] shows passes [test]: one of a list
      that is written out, or of such a list in a join, a repeat or a sublist.
  *)
  let rec shows_element test (xs : Expr.t) =
    match (written_elems xs, xs) with
    | Some es, _ -> List.exists test es
    | None, NOp (LstCat, parts) -> List.exists (shows_element test) parts
    | None, BinOp (x, LstRepeat, _) -> test x
    | None, LstSub (l, _, _) -> shows_element test l
    | None, _ -> false

  (** The kind of the element [e] of a run at [ch]. In a [ranged] run it is
      undefined or an integer, the integer's type and range learned, with no
      other kind tested; in a [defined] run it is an integer, with no test. In
      any other run it is [elem_kind]'s. *)
  let run_elem_kind ?(defined = false) ~ranged ch e : kind Delayed.t =
    if ranged then
      if not defined then
        match syntactic_kind e with
        | Some k -> Delayed.return k
        | None ->
            branch_undef e
              ~undef:(fun () -> Delayed.return KUndef)
              ~defined:(fun () ->
                Delayed.return ~learned:(ranged_facts ch e) KInt)
      else Delayed.return ~learned:(ranged_facts ch e) KInt
    else elem_kind ch e

  (** What a read answers: an integer, a pointer, a float, or undefined (CSE's
      [VNull] off a load, CompCert's [Vundef]). *)
  type read = RInt of Expr.t | RPtr of Expr.t | RFloat of Expr.t | RUndef

  (** A read as a Gillian-C value at the chunk it was read at: an integer is an
      [int], or a [long] at the 64-bit chunk (Gillian-C's [of_chunk_and_expr]).
  *)
  let gil_of_read ch : read -> Expr.t Delayed.t = function
    | RInt e -> SVal.to_gil_expr (sval_of_raw ch KInt e)
    | RPtr p -> Delayed.return p
    | RFloat e -> SVal.to_gil_expr (sval_of_raw ch KFloat e)
    | RUndef -> Delayed.return (Expr.Lit Undefined)

  let gil_of_sval (v : SVal.t) : Expr.t Delayed.t = SVal.to_gil_expr v

  (* ------------------------------------------------------------------ *)
  (* Cells                                                               *)
  (* ------------------------------------------------------------------ *)

  (** One byte of content ([Undefined_Single.scell] over [Ptr_Single.scell]): an
      integer byte, a fragment of a pointer, or an undefined byte. *)
  type cell = Byte of Expr.t | Frag of P.frag | UCell

  let is_fragment_cell = function
    | Frag _ -> true
    | Byte _ | UCell -> false

  let rec take n = function
    | x :: r when n > 0 -> x :: take (n - 1) r
    | _ -> []

  let rec drop n = function
    | _ :: r when n > 0 -> drop (n - 1) r
    | l -> l

  (** The cells of one value of kind [k] at [ch], in address order
      ([Ptr_Single.value_bytes], [ssingle_cell]): an integer's bytes; a whole
      pointer's fragments, one for each byte; a fragment value's one fragment; a
      float's bytes are undefined, as Gillian-C reads a float at any other
      chunk. *)
  let value_cells ch k raw : cell list =
    match k with
    | KInt -> List.map (fun b -> Byte b) (A.bytes_of_int raw ch)
    | KPtr ->
        if is_pointer_chunk ch then
          List.init (A.size ch) (fun i -> Frag (P.cut raw i))
        else [ Frag (P.frag_of_value raw) ]
    | KFloat -> List.init (A.size ch) (fun _ -> UCell)
    | KUndef -> List.init (A.size ch) (fun _ -> UCell)

  let undef_cells n = List.init n (fun _ -> UCell)

  (** The chunk of the one value that a slice's base is, and its width. *)
  let value_chunk = function
    | Single { chunk; _ } | Array { chunk; _ } -> chunk
    | Zeros | Undef | Merged _ | Sliced _ ->
        invalid_arg "Node.value_chunk: not a node of one value"

  let value_width t = A.size (value_chunk t)

  (** The first [n] cells (a literal count) of a node [w] bytes wide
      ([Compact_Node.scells_br]). An array element of unknown kind is read under
      its kind's branch ([run_elem_kind]), and a slice as its value is, from the
      slice's first byte ([scells_br] of [SSlicedZ a f]: [a]'s cells from [f]).
      A merge whose left width is symbolic is read in one branch per place its
      boundary can fall inside the window, and one where it falls at or past the
      window's end: the pieces have positive widths. *)
  let rec cells (t : t) ~(w : Expr.t) (n : int) : (cell list, decline) DR.t =
    match t with
    | Zeros -> ok (List.init n (fun _ -> Byte Expr.zero_i))
    | Undef -> ok (undef_cells n)
    | Single { chunk; value } ->
        let kind, raw = kind_and_raw value in
        ok (take n (value_cells chunk kind raw))
    | Array { chunk; values; ranged; defined } ->
        let sc = A.size chunk in
        let nelems = (n + sc - 1) / sc in
        let+ elems =
          Delayed.all
            (List.init nelems (fun j ->
                 let e = nth values j in
                 Delayed.map (run_elem_kind ~ranged ~defined chunk e) (fun k ->
                     value_cells chunk k e)))
        in
        Ok (take n (List.concat elems))
    | Sliced { base; from; len = _ } ->
        let++ cs = cells base ~w:(Expr.int (value_width base)) (from + n) in
        drop from cs
    | Merged { left; lwidth; right } -> (
        let wr = Expr.Infix.(w - lwidth) in
        let at k =
          if n <= k then cells left ~w:lwidth n
          else
            let** a = cells left ~w:lwidth k in
            let++ b = cells right ~w:wr (n - k) in
            a @ b
        in
        match A.lit_int_opt lwidth with
        | Some k -> at k
        | None ->
            let rec try_k k =
              if k >= n then cells left ~w:lwidth n
              else
                Delayed.branch_on
                  Expr.Infix.(lwidth == Expr.int k)
                  ~then_:(fun () ->
                    let** a = cells left ~w:(Expr.int k) k in
                    let++ b = cells right ~w:wr (n - k) in
                    a @ b)
                  ~else_:(fun () -> try_k (k + 1))
            in
            try_k 1)

  (** A run of bytes' values. The array is not [ranged]: it is no
      specification's. *)
  let byte_array vs =
    Array
      {
        chunk = A.byte_chunk;
        values = EList vs;
        ranged = false;
        defined = false;
      }

  (** The number of values at chunk size [sc] in [w] bytes. *)
  let count_of (w : Expr.t) (sc : int) : Expr.t =
    if sc = 1 then w else A.fdiv_nonneg w (Z.of_int sc)

  (** The node holding the run [xs] of [count] values at [ch]: a single where it
      is one syntactic value ([Array_Node.values_node]), undefined where that
      value is [undefined], an array, [ranged] or not, otherwise. *)
  let arr_node ?(defined = false) ~ranged ch (xs : Expr.t) (count : Expr.t) : t
      =
    match (count, xs) with
    | Lit (Int z), EList [ e ] when Z.equal z Z.one -> (
        match syntactic_kind e with
        | Some KUndef -> Undef
        | Some k when kind_admissible ch k && k <> KPtr ->
            Single { chunk = ch; value = sval_of_raw ch k e }
        | Some KPtr when is_pointer_chunk ch ->
            Single { chunk = ch; value = sval_of_raw ch KPtr e }
        | _ -> Array { chunk = ch; values = xs; ranged; defined })
    | _ -> Array { chunk = ch; values = xs; ranged; defined }

  (* ------------------------------------------------------------------ *)
  (* The pieces of one element, side by side                             *)
  (* ------------------------------------------------------------------ *)

  (** Bytes [\[from, from + len)] of the one value that [base] is: the value
      itself where they are all of it. Undefined bytes are undefined. *)
  let slice (base : t) ~from ~len : t =
    match base with
    | Undef -> Undef
    | _ when from = 0 && len = value_width base -> base
    | _ -> Sliced { base; from; len }

  (** The numbers of a term, each as its bits. *)
  let numbers (e : Expr.t) : int64 list =
    let found = ref [] in
    let visitor =
      object
        inherit [_] Visitors.iter
        method! visit_Num () f = found := Int64.bits_of_float f :: !found
      end
    in
    visitor#visit_expr () e;
    !found

  (** Whether two terms are one value, byte by byte. The engine's equality takes
      [0.0] for [-0.0], whose last bytes differ. *)
  let same_bytes a b =
    Expr.equal a b && List.equal Int64.equal (numbers a) (numbers b)

  (** The value two slices are of, if it is one: equal terms, or an element of
      an array beside the single that holds the same value at its chunk, whose
      cells are the element's. What one records of the value holds of it
      wherever it was cut. *)
  let one_value (a : t) (b : t) : t option =
    match (a, b) with
    | Array x, Array y
      when Chunk.equal x.chunk y.chunk && same_bytes x.values y.values ->
        Some
          (Array
             {
               x with
               ranged = x.ranged || y.ranged;
               defined = x.defined || y.defined;
             })
    | (Array { chunk; values; ranged; _ } as run), (Single v as single)
    | (Single v as single), (Array { chunk; values; ranged; _ } as run)
      when Chunk.equal chunk v.chunk
           && same_bytes values (EList [ raw_of_sval v.value ]) ->
        Some (if ranged then run else single)
    | Single x, Single y
      when Chunk.equal x.chunk y.chunk
           &&
           let kind, e = kind_and_raw x.value
           and kind', e' = kind_and_raw y.value in
           kind = kind' && same_bytes e e' -> Some a
    | _ -> None

  (** Two slices of one value that touch, as one ([Compact_Node.stouch]). *)
  let touch (left : t) (right : t) : t option =
    match (left, right) with
    | Sliced l, Sliced r when l.from + l.len = r.from ->
        one_value l.base r.base
        |> Option.map (slice ~from:l.from ~len:(l.len + r.len))
    | _ -> None

  (** The node a reader is given ([Compact_Node.srejoin]): one of the same
      cells, where slices of one value that stand side by side are one slice of
      it, or the value. So a window that holds a value cut and put together
      again is read as the value, and not through its bytes. The rest of the
      window keeps its shape: the joined piece takes the left one's place, and
      what was merged onto the right one is merged onto it in the same order
      ([sput], [sattach]). A slice is of one value here, so a join always puts a
      cut value back, which is the condition CSE's rule tests ([sinside]). A
      node in which nothing touches is returned as it is. The rule looks at the
      pieces alone and asks no solver. *)
  let rec rejoin (t : t) : t =
    let rec last = function
      | Merged { right; _ } -> last right
      | t -> t
    in
    let rec first = function
      | Merged { left; _ } -> first left
      | t -> t
    in
    (* [t] with [j] for its last piece *)
    let rec put j = function
      | Merged m -> Merged { m with right = put j m.right }
      | _ -> j
    in
    (* [t], [w] bytes wide with the first piece of the other node in it, and the
       rest of that node *)
    let rec attach t ~w = function
      | Merged { left; lwidth; right } ->
          let left = attach t ~w left in
          Merged { left; lwidth = Expr.Infix.(w + lwidth); right }
      | _ -> t
    in
    match t with
    | Merged m -> (
        let left = rejoin m.left and right = rejoin m.right in
        match touch (last left) (first right) with
        | Some j -> attach (put j left) ~w:m.lwidth right
        | None when left == m.left && right == m.right -> t
        | None -> Merged { m with left; right })
    | _ -> t

  (* ------------------------------------------------------------------ *)
  (* Decoding                                                            *)
  (* ------------------------------------------------------------------ *)

  (** Whether [e] surely lies in the chunk's range, with no solver call. *)
  let surely_in_range ch (e : Expr.t) =
    match e with
    | Lit (Int _) -> Expr.equal (A.wrap ch e) e
    | _ -> Chunk.equal (A.norm_chunk ch) A.byte_chunk && A.is_visible_byte e

  (** One stored integer read whole at a chunk of its width
      ([Int_Single.ssingle_load]): the value as stored where it lies in the
      chunk's range, and its wrap elsewhere. A literal is wrapped outright. *)
  let read_int_whole (e : Expr.t) (ch : Chunk.t) : read Delayed.t =
    if surely_in_range ch e then Delayed.return (RInt e)
    else
      match e with
      | Lit (Int _) -> Delayed.return (RInt (A.wrap ch e))
      | _ ->
          Delayed.branch_on (A.in_range ch e)
            ~then_:(fun () -> Delayed.return (RInt e))
            ~else_:(fun () -> Delayed.return (RInt (A.wrap ch e)))

  (** The integer that [bytes] spell at [ch], their number being its width: the
      one they are all the bytes of, wrapped where it is not known to be in
      range, and their sum where they are not visibly one's. The terms are
      compared as the path reduces them, since two bytes of one element can name
      it differently. *)
  let int_of_cells (bytes : Expr.t list) (ch : Chunk.t) : Expr.t Delayed.t =
    let sum () = Delayed.return (A.int_of_bytes bytes ch) in
    match bytes with
    | [] | [ _ ] -> sum ()
    | _ when List.exists (fun b -> Option.is_some (A.lit_int b)) bytes -> sum ()
    | _ -> (
        let whole bs = A.whole_of_bytes ~same:same_bytes bs in
        let* e =
          match whole bytes with
          | Some e -> Delayed.return (Some e)
          | None ->
              Delayed.map (Delayed.all (List.map Delayed.reduce bytes)) whole
        in
        match e with
        | None -> sum ()
        | Some e when surely_in_range ch e -> Delayed.return e
        | Some e ->
            Delayed.if_sure (A.in_range ch e)
              ~then_:(fun () -> Delayed.return e)
              ~else_:(fun () -> Delayed.return (A.wrap ch e)))

  (** A chunk's worth of cells decoded at an integer chunk
      ([Ptr_Single.scells_decode]): bytes read as their integer, wrapped; all
      the fragments of one pointer in order read as that pointer at the pointer
      chunk, under the condition that they are, and as undefined under its
      negation; any other mix, and any undefined byte, reads undefined. Without
      [pointers], fragments read undefined with no condition, for a reader to
      which a pointer is undefined too. At the byte chunk the one fragment reads
      as its value where a program loads it so ([PAYLOAD.byte_stores]). *)
  let decode_int ?(pointers = true) (cs : cell list) (ch : Chunk.t) :
      read Delayed.t =
    let ret = Delayed.return in
    if List.exists (fun c -> c = UCell) cs then ret RUndef
    else
      let bytes =
        List.filter_map
          (function
            | Byte b -> Some b
            | _ -> None)
          cs
      in
      let frags =
        List.filter_map
          (function
            | Frag f -> Some f
            | _ -> None)
          cs
      in
      if List.length bytes = List.length cs then
        Delayed.map (int_of_cells bytes ch) (fun e -> RInt e)
      else
        match frags with
        | [ f ] when P.byte_stores && Chunk.equal ch A.byte_chunk ->
            ret (RPtr (P.frag_value f))
        | _
          when pointers
               && List.length frags = List.length cs
               && is_pointer_chunk ch
               && List.length frags = A.size ch -> (
            let p, conds = P.join frags in
            match conds with
            | [] -> ret (RPtr p)
            | _ ->
                Delayed.branch_on (Expr.conjunct conds)
                  ~then_:(fun () -> ret (RPtr p))
                  ~else_:(fun () -> ret RUndef))
        | _ -> ret RUndef

  (* ------------------------------------------------------------------ *)
  (* Load                                                                *)
  (* ------------------------------------------------------------------ *)

  let zero_of_chunk ch =
    if A.is_float_chunk ch then Expr.Lit (Num 0.) else Expr.zero_i

  (** The integer chunk as wide as the float chunk [ch]. *)
  let int_chunk_of_float ch =
    if A.size ch = 4 then Chunk.Mint32 else Chunk.Mint64

  (** A float at [ch] read off integer content, given the integer the window
      holds: [0.0] where that integer is 0, and undefined where it is not, in
      one branch each unless the path decides it; undefined over anything else.
  *)
  let float_of_int_read ch : read -> read Delayed.t =
    let zero () = Delayed.return (RFloat (zero_of_chunk ch)) in
    let undef () = Delayed.return RUndef in
    function
    | RInt (Lit (Int z)) -> if Z.equal z Z.zero then zero () else undef ()
    | RInt e ->
        Delayed.branch_on Expr.Infix.(e == Expr.zero_i) ~then_:zero ~else_:undef
    | RPtr _ | RFloat _ | RUndef -> undef ()

  (** What a load at [ch] reads off a node [w] bytes wide, [w] being [ch]'s
      width ([Compact_Node.snode_load]). One value of the chunk's width is read
      whole ([Compact_Node.sload_raw]); any other node is read through its cells
      ([sload_window]). Without [pointers], fragments read undefined with no
      condition ([decode_int]).

      A float, the port's own, is read at its own chunk; over any other content
      the window is read as an integer of its width, as a load at that integer
      chunk reads it, and the float is [0.0] where that integer is 0 and
      undefined elsewhere ([float_of_int_read]): zero bytes read [0.0] however
      they were stored, and a float at another chunk, a pointer or a piece of
      one, or an undefined byte reads undefined. *)
  let rec load_read ?(pointers = true) (t : t) ~(w : Expr.t) (ch : Chunk.t) :
      (read, decline) DR.t =
    let okd x = Delayed.map x Result.ok in
    let n = A.size ch in
    if A.is_float_chunk ch then
      match t with
      | Zeros -> ok (RFloat (zero_of_chunk ch))
      | Single { chunk; value = SVfloat e | SVsingle e }
        when Chunk.equal (A.norm_chunk chunk) ch -> ok (RFloat e)
      | Array { chunk; values; _ } when Chunk.equal chunk ch ->
          let e = nth values 0 in
          okd
            (Delayed.map (elem_kind ch e) (function
              | KUndef -> RUndef
              | _ -> RFloat e))
      | _ ->
          let** r = load_read ~pointers:false t ~w (int_chunk_of_float ch) in
          okd (float_of_int_read ch r)
    else
      match t with
      | Undef -> ok RUndef
      | Zeros -> ok (RInt Expr.zero_i)
      | Single { chunk; value } when A.size chunk = n -> (
          match kind_and_raw value with
          | KInt, e -> okd (read_int_whole e ch)
          | KPtr, p when is_pointer_chunk ch -> ok (RPtr p)
          | _ -> ok RUndef)
      | Array { chunk; values; ranged = true; defined }
        when Chunk.equal (A.norm_chunk chunk) ch ->
          (* an element of a ranged run is its own reading at its chunk *)
          let e = nth values 0 in
          okd
            (Delayed.map (run_elem_kind ~ranged:true ~defined chunk e) (function
              | KUndef -> RUndef
              | _ -> RInt e))
      | Array { chunk; values; ranged; defined } when A.size chunk = n ->
          let e = nth values 0 in
          okd
            (let* k = run_elem_kind ~ranged ~defined chunk e in
             match k with
             | KInt -> read_int_whole e ch
             | KPtr when stores_pointers ch && stores_pointers chunk ->
                 Delayed.return (RPtr e)
             | KPtr | KFloat | KUndef -> Delayed.return RUndef)
      | _ ->
          let** cs = cells t ~w n in
          okd (decode_int ~pointers cs ch)

  let load t ~lo ~hi ~chunk =
    let ch = A.norm_chunk chunk in
    let** r = load_read (rejoin t) ~w:Expr.Infix.(hi - lo) ch in
    Delayed.map (gil_of_read ch r) Result.ok

  (* ------------------------------------------------------------------ *)
  (* Store                                                               *)
  (* ------------------------------------------------------------------ *)

  (** The node a store of [sv] at [ch] builds ([Compact_Node.node_store] over
      [Ptr_Single.encode]): an integer at any integer chunk, held as given; a
      pointer at the pointer chunk; a float at its own chunk; anything else, a
      pointer at another chunk included, undefined bytes, as CompCert's
      [encode_val] writes [Undef]. Null is the integer 0. *)
  let node_of_sval (ch : Chunk.t) (sv : SVal.t) : t =
    match sv with
    | SUndefined -> Undef
    | SVint e | SVlong e ->
        if A.is_float_chunk ch then Undef
        else Single { chunk = ch; value = sval_of_raw ch KInt e }
    | SVfloat _ as f ->
        if Chunk.equal ch Mfloat64 then Single { chunk = ch; value = f }
        else Undef
    | SVsingle _ as f ->
        if Chunk.equal ch Mfloat32 then Single { chunk = ch; value = f }
        else Undef
    | whole ->
        if is_pointer_chunk ch then Single { chunk = ch; value = whole }
        else Undef

  (** The branches of reading a GIL value ([PAYLOAD.of_gil_expr]) play the part
      of CSE's type tests in [Ptr_Single.sencode]; a value Gillian-C has no
      reading for stores undefined bytes. One byte of a pointer, where the
      payload stores one, is written as its value. *)
  let store_node ch (v : Expr.t) : t Delayed.t =
    let ch = A.norm_chunk ch in
    let+ s = P.of_gil_expr ch v in
    match s with
    | Some (Value sv) -> node_of_sval ch sv
    | Some (Fragment f) -> byte_array [ P.frag_value f ]
    | None -> Undef

  let store ~chunk v = Delayed.map (store_node chunk v) Result.ok

  (* ------------------------------------------------------------------ *)
  (* Split                                                               *)
  (* ------------------------------------------------------------------ *)

  let is_zero_expr e = Expr.equal e Expr.zero_i

  (** Bytes [\[from, from + len)] of one value, cut [k] bytes in. *)
  let cut_slice base ~from ~len k =
    (slice base ~from ~len:k, slice base ~from:(from + k) ~len:(len - k))

  (** The run [\[from, from + len)] of an array at [ch], as a node. A run of one
      value names that element ([l-nth]) rather than a sublist of one. *)
  let sub_run
      ?(defined = false)
      ~ranged
      ch
      (xs : Expr.t)
      ~(from : Expr.t)
      ~(len : Expr.t) =
    match A.lit_int_opt len with
    | Some 1 -> arr_node ~defined ~ranged ch (Expr.EList [ nth_e xs from ]) len
    | _ ->
        arr_node ~defined ~ranged ch
          (Expr.list_sub ~lst:xs ~start:from ~size:len)
          len

  (** [f k] for the literal [k] that [d] is, in [\[1, n)]: one branch per
      candidate where [d] is symbolic ([Compact_Node.sload_sym]'s residue split,
      made at the cut). *)
  let at_literal_cut ~n (d : Expr.t) (f : int -> ('a, decline) DR.t) :
      ('a, decline) DR.t =
    match A.lit_int_opt d with
    | Some k ->
        if 0 < k && k < n then f k
        else decline "Node.split: a cut outside the node"
    | None ->
        let rec go k =
          if k >= n then decline "Node.split: a cut outside the node"
          else
            Delayed.branch_on
              Expr.Infix.(d == Expr.int k)
              ~then_:(fun () -> f k)
              ~else_:(fun () -> go (k + 1))
        in
        go 1

  (** [left] then [right], dropping [left] where its count [c] is zero. *)
  let seq_after_count
      (c : Expr.t)
      (left : unit -> t)
      ~(lwidth : Expr.t)
      (right : t) : (t, decline) DR.t =
    if is_zero_expr c then ok right
    else
      match A.lit_int c with
      | Some _ -> ok (Merged { left = left (); lwidth; right })
      | None ->
          Delayed.branch_on
            Expr.Infix.(c == Expr.zero_i)
            ~then_:(fun () -> ok right)
            ~else_:(fun () -> ok (Merged { left = left (); lwidth; right }))

  (** [left] then [right], dropping [right] where its count [c] is zero. *)
  let seq_before_count
      (left : t)
      ~(lwidth : Expr.t)
      (c : Expr.t)
      (right : unit -> t) : (t, decline) DR.t =
    if is_zero_expr c then ok left
    else
      match A.lit_int c with
      | Some _ -> ok (Merged { left; lwidth; right = right () })
      | None ->
          Delayed.branch_on
            Expr.Infix.(c == Expr.zero_i)
            ~then_:(fun () -> ok left)
            ~else_:(fun () -> ok (Merged { left; lwidth; right = right () }))

  (** The two windows [\[0, d)] and [\[d, w)] of an array of [n] values at [ch]
      ([Array_Node.arr_slice] through [arr_split]). A cut on a value boundary
      keeps the chunk: the two runs of values, Gillian-C's [SVArray.array_sub].
      A cut inside value [j], [r] bytes in, keeps the values on either side at
      their chunk, and value [j]'s two sides as two slices of it, which read no
      kind, as CSE's [Compact_Node.sarr_split] leaves a cut as slices of the
      node and reads nothing. The sides are not merged into the runs. The runs
      on either side, and the slices' value, keep [ranged] and [defined]. *)
  let split_array ?(defined = false) ~ranged ch xs ~w ~d : (t * t, decline) DR.t
      =
    let sc = A.size ch in
    let zsc = Z.of_int sc in
    let n = count_of w sc in
    let aligned () =
      let j = A.fdiv_nonneg d zsc in
      ok
        ( sub_run ~defined ~ranged ch xs ~from:Expr.zero_i ~len:j,
          sub_run ~defined ~ranged ch xs ~from:j ~len:Expr.Infix.(n - j) )
    in
    let inside r =
      let j = A.fdiv_nonneg Expr.Infix.(d - Expr.int r) zsc in
      let value = sub_run ~defined ~ranged ch xs ~from:j ~len:Expr.one_i in
      let before, after = cut_slice value ~from:0 ~len:sc r in
      let** left =
        seq_after_count j
          (fun () -> sub_run ~defined ~ranged ch xs ~from:Expr.zero_i ~len:j)
          ~lwidth:Expr.Infix.(j * Expr.int sc)
          before
      in
      let rest = Expr.Infix.(n - j - Expr.one_i) in
      let++ right =
        seq_before_count after
          ~lwidth:(Expr.int (sc - r))
          rest
          (fun () ->
            sub_run ~defined ~ranged ch xs
              ~from:Expr.Infix.(j + Expr.one_i)
              ~len:rest)
      in
      (left, right)
    in
    if sc = 1 then aligned ()
    else
      match A.lit_int d with
      | Some dz ->
          let r = Z.to_int (Z.erem dz zsc) in
          if r = 0 then aligned () else inside r
      | None ->
          let rec by_residue r =
            if r >= sc then
              decline "Node.split: a cut whose residue is no value of [0, size)"
            else
              Delayed.branch_on
                Expr.Infix.(A.fmod_nonneg d zsc == Expr.int r)
                ~then_:(fun () -> if r = 0 then aligned () else inside r)
                ~else_:(fun () -> by_residue (r + 1))
          in
          by_residue 0

  (** The cut of a node [w] bytes wide at [d] bytes in, [0 < d < w]
      ([Compact_Node.ssplit]): zeros and undefined bytes split into themselves
      ([Compact_Node.sarr_split]); a single value into two slices of it, unlike
      Gillian-C's [Node.split], which keeps nothing; an array as [split_array];
      a slice into two slices of the same value ([sarr_split] of an [SSlicedZ],
      with the slice of a slice flattened, GILLIAN_PORT.md §9.2 item 4), none of
      these reading a kind; a merge where the cut falls. *)
  let rec split_at (t : t) ~(w : Expr.t) ~(d : Expr.t) : (t * t, decline) DR.t =
    match t with
    | Zeros -> ok (Zeros, Zeros)
    | Undef -> ok (Undef, Undef)
    | Single _ ->
        let len = value_width t in
        at_literal_cut ~n:len d (fun k -> ok (cut_slice t ~from:0 ~len k))
    | Array { chunk; values; ranged; defined } ->
        split_array ~defined ~ranged chunk values ~w ~d
    | Sliced { base; from; len } ->
        at_literal_cut ~n:len d (fun k -> ok (cut_slice base ~from ~len k))
    | Merged { left; lwidth; right } -> (
        let wr = Expr.Infix.(w - lwidth) in
        let at_boundary () = ok (left, right) in
        let in_left () =
          let++ l1, l2 = split_at left ~w:lwidth ~d in
          (l1, Merged { left = l2; lwidth = Expr.Infix.(lwidth - d); right })
        in
        let in_right () =
          let++ r1, r2 = split_at right ~w:wr ~d:Expr.Infix.(d - lwidth) in
          (Merged { left; lwidth; right = r1 }, r2)
        in
        match (A.lit_int d, A.lit_int lwidth) with
        | Some a, Some b ->
            let c = Z.compare a b in
            if c = 0 then at_boundary ()
            else if c < 0 then in_left ()
            else in_right ()
        | _ ->
            if Expr.equal d lwidth then at_boundary ()
            else
              Delayed.branch_on
                Expr.Infix.(d == lwidth)
                ~then_:at_boundary
                ~else_:(fun () ->
                  Delayed.branch_on
                    Expr.Infix.(d < lwidth)
                    ~then_:in_left ~else_:in_right))

  let split t ~lo ~hi ~at =
    let* d = Delayed.reduce Expr.Infix.(at - lo) in
    let* w = Delayed.reduce Expr.Infix.(hi - lo) in
    split_at t ~w ~d

  (* ------------------------------------------------------------------ *)
  (* Merge                                                               *)
  (* ------------------------------------------------------------------ *)

  let run_values = function
    | Single { value; _ } -> Expr.EList [ raw_of_sval value ]
    | Array { values; _ } -> values
    | _ -> invalid_arg "Node.run_values"

  let is_ranged = function
    | Array { ranged; _ } -> ranged
    | _ -> false

  (** Whether a run is recorded [defined]. *)
  let is_defined = function
    | Array { defined; _ } -> defined
    | _ -> false

  (** Whether no element of the list [xs] is undefined, visibly: a literal list
      of values, a join of such lists, or a repeat of a value. *)
  let rec list_visibly_defined (xs : Expr.t) =
    let elem e =
      match syntactic_kind e with
      | Some KUndef | None -> false
      | Some _ -> true
    in
    match xs with
    | EList l -> List.for_all elem l
    | Lit (LList l) -> List.for_all (fun v -> elem (Expr.Lit v)) l
    | NOp (LstCat, parts) -> List.for_all list_visibly_defined parts
    | BinOp (x, LstRepeat, _) -> elem x
    | _ -> false

  (** Whether a run visibly holds no undefined element: a [defined] array, an
      array whose list is [list_visibly_defined], or a single, whose value is
      never undefined. *)
  let visibly_defined = function
    | Array { defined = true; _ } -> true
    | Array { values; _ } -> list_visibly_defined values
    | Single _ -> true
    | _ -> false

  (** Whether a node visibly holds no undefined value: zeros, a single, a run
      [visibly_defined], a slice of such a value, or a merge of such pieces. *)
  let rec node_defined = function
    | Zeros | Single _ -> true
    | Array _ as a -> visibly_defined a
    | Merged { left; right; _ } -> node_defined left && node_defined right
    | Sliced { base; _ } -> node_defined base
    | Undef -> false

  (** Whether a node holds a [defined] run, or a part of one. *)
  let rec holds_defined_run = function
    | Array { defined; _ } -> defined
    | Sliced { base; _ } -> holds_defined_run base
    | Merged { left; right; _ } ->
        holds_defined_run left || holds_defined_run right
    | _ -> false

  (** Whether the element [e] visibly is undefined or in [ch]'s range. *)
  let elem_visibly_ranged ch e = surely_in_range ch e || is_undef_lit e

  (** Whether every element of the list [xs] visibly passes [elem], with no
      solver call: a literal list, a join of such lists, a repeat of such a
      value or a sublist of such a list. *)
  let rec list_visibly elem (xs : Expr.t) =
    match xs with
    | EList l -> List.for_all elem l
    | Lit (LList l) -> List.for_all (fun v -> elem (Expr.Lit v)) l
    | NOp (LstCat, parts) -> List.for_all (list_visibly elem) parts
    | BinOp (x, LstRepeat, _) -> elem x
    | LstSub (l, _, _) -> list_visibly elem l
    | _ -> false

  (** Whether every element of the list visibly is undefined or lies in [ch]'s
      range. *)
  let list_visibly_ranged ch = list_visibly (elem_visibly_ranged ch)

  (** Whether a run at [ch] visibly holds undefined values and integers in the
      chunk's range, with no solver call: a [ranged] array, an array whose list
      is [list_visibly_ranged], or a single whose value [surely_in_range]. *)
  let visibly_ranged ch = function
    | Array { ranged = true; _ } -> true
    | Array { values; _ } -> list_visibly_ranged ch values
    | Single { value = SVint e | SVlong e; _ } -> surely_in_range ch e
    | _ -> false

  (** Zeros [zw] bytes wide beside a run at [ch] ([Compact_Node.uniform_at]):
      where [ch]'s width divides [zw], they are that many zero values at [ch]
      and the merge is one run ([l-repeat], where Gillian-C uses a fresh list
      under a quantified constraint); otherwise the two stay side by side. Zeros
      are in every integer chunk's range, so the run they make is [ranged] where
      the other run is. *)
  let rec zeros_beside ~zeros_left ~zw ~ch ~(run : t) ~(rw : Expr.t) :
      t Delayed.t =
    uniform_beside ~piece:Zeros ~elem:(zero_of_chunk ch) ~zeros_left ~zw ~ch
      ~run ~rw

  (** [zeros_beside] for a uniform [piece], zeros or undefined, whose every
      value at [ch] is [elem]: undefined beside a run at [ch] is that many
      undefined values where [ch]'s width divides it, as zeros are. An undefined
      [piece] stays beside a [defined] run. *)
  and uniform_beside ~piece ~elem ~zeros_left ~zw ~ch ~(run : t) ~(rw : Expr.t)
      : t Delayed.t =
    let sc = A.size ch in
    let zsc = Z.of_int sc in
    let joined () =
      let zeros = Expr.list_repeat elem (A.fdiv_nonneg zw zsc) in
      let values =
        if zeros_left then Expr.list_cat zeros (run_values run)
        else Expr.list_cat (run_values run) zeros
      in
      Delayed.return
        (Array
           {
             chunk = ch;
             values;
             ranged = is_ranged run;
             defined = piece = Zeros && is_defined run;
           })
    in
    let apart () =
      Delayed.return
        (if zeros_left then Merged { left = piece; lwidth = zw; right = run }
         else Merged { left = run; lwidth = rw; right = piece })
    in
    (* A [defined] run stays apart from undefined bytes, which would end its
     record. *)
    if piece = Undef && is_defined run then apart ()
    else if sc = 1 then joined ()
    else
      match A.lit_int zw with
      | Some z -> if Z.equal (Z.erem z zsc) Z.zero then joined () else apart ()
      | None ->
          Delayed.branch_on
            Expr.Infix.(A.fmod_nonneg zw zsc == Expr.zero_i)
            ~then_:joined ~else_:apart

  (** The node of two adjacent nodes ([Compact_Node.merge] over
      [Compact_Node.arr_merge] and [Array_Node.arr_merge]): zeros with zeros and
      undefined with undefined stay one; two runs at one chunk are one run,
      unless one is [ranged] and the other is not [visibly_ranged], or one is
      [defined] and the other is not [visibly_defined], when they stay side by
      side, each read as it is ([Compact_Node.sarr_merge] keeps every merge as
      [SMergedZ]), so that no merge reads a value; zeros or undefined beside a
      run decay at its chunk where they divide ([uniform_beside]); anything
      else, slices included, is kept side by side, read through its cells. *)
  let merge_w (left : t) (wl : Expr.t) (right : t) (wr : Expr.t) : t Delayed.t =
    match (left, right) with
    | Zeros, Zeros -> Delayed.return Zeros
    | Undef, Undef -> Delayed.return Undef
    | Undef, (Single { chunk; _ } | Array { chunk; _ }) ->
        uniform_beside ~piece:Undef ~elem:(Expr.Lit Undefined) ~zeros_left:true
          ~zw:wl ~ch:chunk ~run:right ~rw:wr
    | (Single { chunk; _ } | Array { chunk; _ }), Undef ->
        uniform_beside ~piece:Undef ~elem:(Expr.Lit Undefined) ~zeros_left:false
          ~zw:wr ~ch:chunk ~run:left ~rw:wl
    | ( (Single { chunk = c1; _ } | Array { chunk = c1; _ }),
        (Single { chunk = c2; _ } | Array { chunk = c2; _ }) )
      when Chunk.equal c1 c2 ->
        let values = Expr.list_cat (run_values left) (run_values right) in
        (* A [defined] run joins only a run visibly defined, which keeps its
         record; otherwise the two stay side by side. *)
        let recorded = is_defined left || is_defined right in
        if recorded && not (visibly_defined left && visibly_defined right) then
          Delayed.return (Merged { left; lwidth = wl; right })
        else if not (is_ranged left || is_ranged right) then
          Delayed.return
            (Array { chunk = c1; values; ranged = false; defined = false })
        else if visibly_ranged c1 left && visibly_ranged c1 right then
          Delayed.return
            (Array { chunk = c1; values; ranged = true; defined = recorded })
        else Delayed.return (Merged { left; lwidth = wl; right })
    | Zeros, (Single { chunk; _ } | Array { chunk; _ }) ->
        zeros_beside ~zeros_left:true ~zw:wl ~ch:chunk ~run:right ~rw:wr
    | (Single { chunk; _ } | Array { chunk; _ }), Zeros ->
        zeros_beside ~zeros_left:false ~zw:wr ~ch:chunk ~run:left ~rw:wl
    | _ -> Delayed.return (Merged { left; lwidth = wl; right })

  let merge ~left ~lo ~mid ~right ~hi =
    merge_w left Expr.Infix.(mid - lo) right Expr.Infix.(hi - mid)

  (* ------------------------------------------------------------------ *)
  (* Resources                                                           *)
  (* ------------------------------------------------------------------ *)

  let chunk_of_ins_expr : Expr.t -> Chunk.t option = function
    | Lit (String s) -> Option.map A.norm_chunk (chunk_of_string s)
    | _ -> None

  (** The bytes [\[from, upto)] of a value at [ch] that a part is, if they are
      written as literals and are some of the value's. *)
  let part_of (ch : Chunk.t) ~from ~upto : (int * int) option =
    match (A.lit_int_opt from, A.lit_int_opt upto) with
    | Some from, Some upto when 0 <= from && from < upto && upto <= A.size ch ->
        Some (from, upto)
    | _ -> None

  (** Where a resource starting at [lo] ends, from its ins
      ([Compact_Node.ssingle_hi], [sarray_hi], [snamed_hi]). *)
  let rm_hi (pred : Sigs.node_pred) ~lo ~(ins : Expr.t list) : Expr.t option =
    let open Expr.Infix in
    match (pred, ins) with
    | Single, [ c ] ->
        Option.map (fun ch -> lo + Expr.int (A.size ch)) (chunk_of_ins_expr c)
    | Array, ([ count; c ] | [ count; c; _ ]) ->
        Option.map
          (fun ch -> lo + (Expr.int (A.size ch) * count))
          (chunk_of_ins_expr c)
    | Part, c :: from :: upto :: ([] | [ _ ]) ->
        Option.bind (chunk_of_ins_expr c) (fun ch ->
            Option.map
              (fun (from, upto) -> lo + Expr.int Stdlib.(upto - from))
              (part_of ch ~from ~upto))
    | (Hole | Zeros), [ hi ] -> Some hi
    | _ -> None

  (** What a producer learns of an array's elements at every count: nothing. The
      run it builds is [ranged] at every integer chunk but the pointer chunk
      ([ranged_chunk]); at a literal count [array_facts] learns each element's
      type and range, and at a symbolic count the read of an element learns
      them, since a range over a list of symbolic length is a quantified fact.
      Gillian-C's [SVArray.learn_chunk] assumes each byte is in [[0, 255]] when
      it produces. *)
  let byte_range_facts (_ch : Chunk.t) (_xs : Expr.t) (_count : Expr.t) :
      Expr.t list =
    []

  (** The facts an array of [count] elements [xs] at [ch] is produced under
      ([Compact_Node.sfixed_of_rm], [skind_of_rm]): it is not empty, and its
      length is [count]. An element may be undefined, so nothing is learned of
      it, except where the array is [defined]: there, at a literal count, each
      element's [ranged_facts], the type and the range. Otherwise an element's
      kind is learned when it is read: from [ranged] where the chunk is a
      [ranged_chunk], by [elem_kind] at the pointer chunk, whose list is one
      untyped list of no single kind. [None] where a syntactic fact is false: a
      literal element the chunk does not admit, which at a [ranged_chunk] is any
      literal but [undefined] or an integer in the chunk's range, and in a
      [defined] array any literal but an integer in range. *)
  let array_facts ?(defined = false) ch (xs : Expr.t) (count : Expr.t) :
      Expr.t list option =
    let literal_list =
      match xs with
      | EList l -> Some (List.length l)
      | Lit (LList l) -> Some (List.length l)
      | _ -> None
    in
    match A.lit_int_opt count with
    | Some k when k <= 0 -> None
    | Some k -> (
        let len_ok, len_fact =
          match literal_list with
          | Some m -> (m = k, [])
          | None -> (true, [ Expr.Infix.(Expr.list_length xs == count) ])
        in
        if not len_ok then None
        else
          let elems = List.init k (fun i -> nth xs i) in
          let rec conds acc = function
            | [] -> Some (List.rev acc)
            | e :: r -> (
                match syntactic_kind (e : Expr.t) with
                | Some kd ->
                    if
                      kind_admissible ch kd
                      && ((not (ranged_chunk ch))
                         || (kd = KUndef && not defined)
                         || (kd = KInt && surely_in_range ch e))
                    then conds acc r
                    else None
                | None -> (
                    match e with
                    | Lit _ -> None
                    | _ ->
                        let facts = if defined then ranged_facts ch e else [] in
                        conds (List.rev_append facts acc) r))
          in
          match conds [] elems with
          | Some cs -> Some (len_fact @ cs @ byte_range_facts ch xs count)
          | None -> None)
    | None ->
        Some
          (Expr.Infix.[ Expr.zero_i < count; Expr.list_length xs == count ]
          @ byte_range_facts ch xs count)

  (** A resource whose arguments do not have its shape: a count of ins or outs
      other than its own, or a chunk that is not a chunk's name. Gillian-C
      raises on these too ([Gillian-C/lib/MonadicSMemory.ml:418],
      [fail_ungracefully]); vanishing instead would drop every state that states
      the resource. *)
  let ill_shaped (pred : Sigs.node_pred) ~ins ~outs =
    let name =
      match pred with
      | Single -> "single"
      | Array -> "array"
      | Part -> "part"
      | Hole -> "hole"
      | Zeros -> "zeros"
    in
    Fmt.failwith "CSE Node: %s with ins %a and outs %a does not have its shape"
      name (Fmt.Dump.list Expr.pp) ins (Fmt.Dump.list Expr.pp) outs

  (** The run of an array of [count] elements [xs] at [ch] in the class
      [{{ "ptr" }}], and its width: a byte array of the fragments' values. It is
      false where [count] is not the list's length. A list that is not written
      out raises, and so does an element that is no pair of a location and an
      integer: nothing here would say which pointer the fragments are of. *)
  let fragment_array ch (xs : Expr.t) (count : Expr.t) : (t * Expr.t) Delayed.t
      =
    match (written_elems xs, written_fragments xs) with
    | Some es, Some learned when Chunk.equal ch A.byte_chunk -> (
        let length = List.length es in
        let run =
          (arr_node ~ranged:false ch xs (Expr.int length), Expr.int length)
        in
        match A.lit_int_opt count with
        | Some k when k <> length -> Delayed.vanish ()
        | Some _ -> Delayed.return ~learned run
        | None ->
            Delayed.return
              ~learned:(Expr.Infix.(count == Expr.int length) :: learned)
              run)
    | _ ->
        failwith
          "Node.produce: an array of a pointer's fragments, the class {{ \
           \"ptr\" }}, is bytes in a list that is written out, each element a \
           pair of a location and an integer"

  (** Whether an array of integers is given a pointer, or a fragment of one, as
      an element ([PAYLOAD.written_fragment]). Its list, or an element, may be a
      variable that the path condition states equal to one written out. The
      array would be false; it is refused by name instead, since CSE's array at
      the byte chunk holds fragments, and a path that vanishes proves whatever
      is claimed of it. *)
  let given_fragment (xs : Expr.t) : bool Delayed.t =
    Delayed.of_resolver (fun ~curr_pc ->
        let forms : Expr.t -> Expr.t list = function
          | LVar _ as x ->
              (* with the facts learned on the way, as an unfolded predicate's *)
              let pfs = FOSolver.build_full_pfs curr_pc in
              x :: Engine.Reduction.get_equal_expressions pfs x
          | e -> [ e ]
        in
        let is_fragment e = List.exists is_written_fragment (forms e) in
        Delayed.resolve ~curr_pc
          (Delayed.return (List.exists (shows_element is_fragment) (forms xs))))

  (** A part ([CompactNode.v] [spart_of_rm]) is the slice of the whole resource
      it is a part of, a [Single] of the value or an [Array] of the one element,
      produced under the same facts. It raises where its bounds are not literals
      that lie in the value: the resource would be false, and a path that
      vanishes proves whatever is claimed of it. *)
  let rec produce
      (pred : Sigs.node_pred)
      ~lo
      ~(ins : Expr.t list)
      ~(outs : Expr.t list) : (t * Expr.t) Delayed.t =
    let open Expr.Infix in
    match (pred, ins, outs) with
    | Part, c :: from :: upto :: cls, [ v ] -> (
        match
          Option.map (fun ch -> part_of ch ~from ~upto) (chunk_of_ins_expr c)
        with
        | None -> ill_shaped pred ~ins ~outs
        | Some None ->
            Fmt.failwith
              "Node.produce: a part of a value at %a from byte %a to byte %a: \
               the bytes have to be literals and to lie in the value"
              Expr.pp c Expr.pp from Expr.pp upto
        | Some (Some (from, upto)) -> (
            let whole pred ins outs =
              Delayed.map (produce pred ~lo ~ins ~outs) (fun (value, _) ->
                  let len = Stdlib.(upto - from) in
                  (slice value ~from ~len, lo + Expr.int len))
            in
            match cls with
            | [] -> whole Single [ c ] [ v ]
            | [ cls ] when is_element_class cls ->
                whole Array [ Expr.one_i; c ] [ Expr.EList [ v ] ]
            | _ -> ill_shaped pred ~ins ~outs))
    | Single, [ c ], [ v ] -> (
        match chunk_of_ins_expr c with
        | Some ch ->
            let hi = lo + Expr.int (A.size ch) in
            Delayed.map (store_node ch v) (fun n -> (n, hi))
        | None -> ill_shaped pred ~ins ~outs)
    | Array, [ count; c; cls ], [ xs ] when is_fragment_class cls -> (
        match chunk_of_ins_expr c with
        | Some ch ->
            Delayed.map (fragment_array ch xs count) (fun (n, w) -> (n, lo + w))
        | None -> ill_shaped pred ~ins ~outs)
    | Array, [ _; _; cls ], _ when Stdlib.not (is_defined_class cls) ->
        ill_shaped pred ~ins ~outs
    | Array, ([ count; c ] | [ count; c; _ ]), [ xs ] -> (
        let defined =
          match ins with
          | [ _; _; cls ] -> is_defined_class cls
          | _ -> false
        in
        match chunk_of_ins_expr c with
        | Some ch when Stdlib.(defined && not (ranged_chunk ch)) ->
            ill_shaped pred ~ins ~outs
        | Some ch -> (
            let* refused =
              if ranged_chunk ch then given_fragment xs
              else Delayed.return false
            in
            if refused then
              failwith
                "Node.produce: an array of integers is given a pointer, or a \
                 fragment of one, as an element; an array of fragments is \
                 written out whole, every element a fragment"
            else
              let hi = lo + (Expr.int (A.size ch) * count) in
              match array_facts ~defined ch xs count with
              | Some learned ->
                  Delayed.return ~learned
                    (arr_node ~defined ~ranged:(ranged_chunk ch) ch xs count, hi)
              | None -> Delayed.vanish ())
        | None -> ill_shaped pred ~ins ~outs)
    | Hole, [ hi ], [] -> Delayed.return ~learned:[ lo < hi ] (Undef, hi)
    | Zeros, [ hi ], [] -> Delayed.return ~learned:[ lo < hi ] (Zeros, hi)
    | _ -> ill_shaped pred ~ins ~outs

  (** An integer held at a [ranged_chunk] [ch] as an array there holds it: what
      a load at [ch] reads of it ([read_int_whole]), the integer itself where it
      lies in the chunk's range and its wrap elsewhere. *)
  let ranged_int ch (e : Expr.t) : Expr.t Delayed.t =
    Delayed.map (read_int_whole e ch) (function
      | RInt v -> v
      | RPtr _ | RFloat _ | RUndef -> assert false)

  (** An element of a run at a [ranged_chunk] [ch] that is not [ranged], as an
      array there holds it: an integer by [ranged_int]; [None] for a pointer
      fragment, which no array at [ch] holds. *)
  let ranged_elem ch (e : Expr.t) : Expr.t option Delayed.t =
    let* k = elem_kind ch e in
    match k with
    | KInt -> Delayed.map (ranged_int ch e) Option.some
    | KUndef -> Delayed.return (Some (Expr.Lit Undefined))
    | KPtr | KFloat -> Delayed.return None

  let all_some (l : 'a option list) : 'a list option =
    List.fold_right
      (fun v acc ->
        match (v, acc) with
        | Some v, Some l -> Some (v :: l)
        | _ -> None)
      l (Some [])

  (** The list [xs] of a run at a [ranged_chunk] [ch] that is not [ranged], as
      an array there holds it: itself where it is [list_visibly_ranged];
      otherwise a literal list, a join of lists or a repeat of a value, each
      element by [ranged_elem]. [None] where an element is a pointer fragment,
      and for any other list, a sublist or a variable, whose elements this does
      not see. *)
  let rec ranged_list ch (xs : Expr.t) : Expr.t option Delayed.t =
    let each elems rebuild =
      Delayed.map (Delayed.all elems) (fun vs ->
          Option.map rebuild (all_some vs))
    in
    if list_visibly_ranged ch xs then Delayed.return (Some xs)
    else
      match xs with
      | EList l -> each (List.map (ranged_elem ch) l) (fun l -> Expr.EList l)
      | Lit (LList l) ->
          each
            (List.map (fun v -> ranged_elem ch (Expr.Lit v)) l)
            (fun l -> Expr.EList l)
      | NOp (LstCat, parts) ->
          each
            (List.map (ranged_list ch) parts)
            (fun ps -> Expr.NOp (LstCat, ps))
      | BinOp (x, LstRepeat, k) ->
          Delayed.map (ranged_elem ch x)
            (Option.map (fun v -> Expr.list_repeat v k))
      | _ -> Delayed.return None

  (** The raw elements a run of cells is at [ch]
      ([Compact_Node.scells_array_c]): at the byte chunk each cell's byte; at a
      wider chunk each [size ch] cells decoded; [undefined] for an undefined
      cell, or a group of undefined cells; [None] where a group is partly
      undefined, or, at the byte chunk, a cell is a pointer fragment, which an
      array of integers does not hold (CSE's [scells_array_c] reads it as its
      fragment value; here [consume_fragments] does). *)
  let elements_of_cells (cs : cell list) (ch : Chunk.t) :
      Expr.t list option Delayed.t =
    if Chunk.equal ch A.byte_chunk then
      Delayed.return
        (List.fold_right
           (fun c acc ->
             match (c, acc) with
             | _, None -> None
             | Byte b, Some l -> Some (b :: l)
             | UCell, Some l -> Some (Expr.Lit Undefined :: l)
             | Frag _, Some _ -> None)
           cs (Some []))
    else
      let sc = A.size ch in
      let rec groups = function
        | [] -> []
        | l -> take sc l :: groups (drop sc l)
      in
      let+ reads =
        Delayed.all
          (List.map
             (fun g ->
               if List.for_all (fun c -> c = UCell) g then
                 Delayed.return (RFloat (Expr.Lit Undefined))
               else decode_int g ch)
             (groups cs))
      in
      List.fold_right
        (fun r acc ->
          match (r, acc) with
          | _, None -> None
          | RInt v, Some l -> Some (v :: l)
          | RPtr p, Some l -> Some (p :: l)
          | RFloat (Lit Undefined), Some l -> Some (Expr.Lit Undefined :: l)
          | (RFloat _ | RUndef), Some _ -> None)
        reads (Some [])

  (** What every element at [ch] of a run of zeros, or of undefined, is
      ([F.uniform_literal]). *)
  let run_element (run : t) ch =
    match run with
    | Zeros -> zero_of_chunk ch
    | Undef -> Expr.Lit Undefined
    | Single _ | Array _ | Merged _ | Sliced _ ->
        invalid_arg "Node.run_element: not a run of zeros or of undefined"

  (** The values of a node [w] bytes wide as one list at [ch], where it is a run
      at [ch] ([Compact_Node.sarray_vals]): its own list; zeros, inside a merge,
      as zero values where [ch]'s width divides them; a merge of such pieces as
      their lists joined ([l+]); a slice whose width [ch]'s divides, its cells
      read at [ch], so that a part of a value beside a run of any length is read
      with it. [None] where it is not. At a [ranged_chunk] the list holds
      integers in the chunk's range, as a specification's array there does: a
      [ranged] run gives its list, a single its value by [ranged_int], and any
      other run its list by [ranged_list]; where that is [None], the node is
      read through its cells. *)
  let rec array_vals (t : t) ~(w : Expr.t) (ch : Chunk.t) :
      Expr.t option Delayed.t =
    let sc = A.size ch in
    let zsc = Z.of_int sc in
    match t with
    | Single { chunk; value = SVint e | SVlong e }
      when Chunk.equal chunk ch && ranged_chunk ch ->
        Delayed.map (ranged_int ch e) (fun v -> Some (Expr.EList [ v ]))
    | Single { chunk; value } when Chunk.equal chunk ch ->
        Delayed.return (Some (Expr.EList [ raw_of_sval value ]))
    | Array { chunk; values; ranged; _ } when Chunk.equal chunk ch ->
        if ranged || not (ranged_chunk ch) then Delayed.return (Some values)
        else ranged_list ch values
    | (Zeros | Undef) as u -> (
        let some () =
          Delayed.return
            (Some (Expr.list_repeat (run_element u ch) (A.fdiv_nonneg w zsc)))
        in
        match A.lit_int w with
        | Some z ->
            if Z.equal (Z.erem z zsc) Z.zero then some ()
            else Delayed.return None
        | None ->
            if sc = 1 then some ()
            else
              Delayed.branch_on
                Expr.Infix.(A.fmod_nonneg w zsc == Expr.zero_i)
                ~then_:some
                ~else_:(fun () -> Delayed.return None))
    | Merged { left; lwidth; right } -> (
        let* a = array_vals left ~w:lwidth ch in
        match a with
        | None -> Delayed.return None
        | Some a -> (
            let+ b = array_vals right ~w:Expr.Infix.(w - lwidth) ch in
            match b with
            | None -> None
            | Some b -> Some (Expr.list_cat a b)))
    | Sliced { len; _ } when len mod sc = 0 && not (A.is_float_chunk ch) -> (
        let* cs = cells t ~w len in
        match cs with
        | Error _ -> Delayed.return None
        | Ok cs ->
            Delayed.map (elements_of_cells cs ch)
              (Option.map (fun l -> Expr.EList l)))
    | _ -> Delayed.return None

  (** A single at [ch] read off a node [w] bytes wide, [w] being [ch]'s width,
      up to cells ([Compact_Node.spayload_c] under [ssingle_branches_by], the OX
      reading): a single at [ch] gives its value; one element of a run at [ch]
      gives the element, read by its kind, where a fragment at the byte chunk
      declines since no store builds one; any other node gives its cells decoded
      at [ch], declining where they decode to undefined ([sstore_decoded]),
      unless every cell is undefined. Undefined memory gives [undefined], as
      zeros give zero. *)
  let consume_single (t : t) ~(w : Expr.t) (ch : Chunk.t) :
      (Expr.t list, decline) DR.t =
    let out d = Delayed.map d (fun e -> Ok [ e ]) in
    let n = A.size ch in
    match t with
    | Undef -> out (Delayed.return (Expr.Lit Undefined))
    | Single { chunk; value } when Chunk.equal chunk ch ->
        out (gil_of_sval value)
    | Single { chunk; value = SVint e | SVlong e }
      when A.size chunk = n && not (A.is_float_chunk ch) ->
        out (gil_of_read ch (RInt (A.wrap ch e)))
    | Array { chunk; values; ranged; defined } when Chunk.equal chunk ch -> (
        let e = nth values 0 in
        let* k = run_elem_kind ~ranged ~defined ch e in
        match k with
        | KUndef -> out (Delayed.return (Expr.Lit Undefined))
        | KInt -> out (gil_of_read ch (RInt e))
        | KFloat -> out (gil_of_read ch (RFloat e))
        | KPtr ->
            if stores_pointers ch then out (Delayed.return e)
            else
              decline
                "Node.consume: single over a pointer fragment, which no store \
                 builds")
    | Zeros when A.is_float_chunk ch ->
        out (gil_of_read ch (RFloat (zero_of_chunk ch)))
    | _ -> (
        if A.is_float_chunk ch then
          decline "Node.consume: a float single read through cells"
        else
          let** cs = cells t ~w n in
          let* r = decode_int cs ch in
          match r with
          | RUndef when List.for_all (fun c -> c = UCell) cs ->
              out (Delayed.return (Expr.Lit Undefined))
          | RUndef ->
              decline
                "Node.consume: single over cells that decode to undefined \
                 (undefined bytes, or pointer fragments that are no one \
                 pointer)"
          | r -> out (gil_of_read ch r))

  (** An array at [ch] read off a node [w] bytes wide, up to cells
      ([Compact_Node.sarray_payload_c] under [sarray_branches_by], the OX
      reading): a run at [ch], or a merge of runs and dividing zeros, gives its
      list ([array_vals]); otherwise, at a literal width, its cells read at [ch]
      ([scells_array_c]). Zeros or undefined on their own are read as a run of
      their values at any width: at a symbolic one as a repeat of the value
      ([array_vals]), at a literal one through their cells. At a [ranged_chunk]
      the answer holds undefined values and integers in the chunk's range, and
      over a pointer or a fragment of one the read declines and says so. *)
  let consume_array (t : t) ~(w : Expr.t) (ch : Chunk.t) :
      (Expr.t list, decline) DR.t =
    let through_cells () =
      match A.lit_int_opt w with
      | None ->
          decline
            "Node.consume: an array read through cells at a symbolic width"
      | Some wn -> (
          if wn mod A.size ch <> 0 then
            decline
              "Node.consume: an array whose width is no multiple of its chunk"
          else if A.is_float_chunk ch then
            match t with
            | (Zeros | Undef) as u ->
                let elem = run_element u ch in
                ok [ Expr.EList (List.init (wn / A.size ch) (fun _ -> elem)) ]
            | _ -> decline "Node.consume: a float array read through cells"
          else
            let** cs = cells t ~w wn in
            let* els = elements_of_cells cs ch in
            match els with
            | Some l -> ok [ Expr.EList l ]
            | None when ranged_chunk ch && List.exists is_fragment_cell cs ->
                decline
                  "Node.consume: an array of integers is asked of memory that \
                   holds a pointer, or a fragment of one"
            | None ->
                decline
                  "Node.consume: array over cells that decode to undefined \
                   (undefined bytes, or pointer fragments that are no one \
                   pointer)")
    in
    match t with
    | (Zeros | Undef) when A.lit_int_opt w = None -> (
        let* v = array_vals t ~w ch in
        match v with
        | Some xs -> ok [ xs ]
        | None -> through_cells ())
    | Zeros | Undef -> through_cells ()
    | _ -> (
        let* v = array_vals t ~w ch in
        match v with
        | Some xs -> ok [ xs ]
        | None -> through_cells ())

  (** The array of the class [{{ "ptr" }}] read off a node [w] bytes wide: the
      values of the fragments its bytes are, in the form a produce of the class
      takes. A run of fragments answers its own list; any other node is read
      through its cells, at a literal width, every one of which has to be a
      fragment ([scells_array_c]). *)
  let consume_fragments (t : t) ~(w : Expr.t) (ch : Chunk.t) :
      (Expr.t list, decline) DR.t =
    let answer xs =
      if Option.is_some (written_fragments xs) then ok [ xs ]
      else
        decline
          "Node.consume: an array of a pointer's fragments is asked of memory \
           that holds something else"
    in
    match t with
    | _ when not (Chunk.equal ch A.byte_chunk) ->
        decline
          "Node.consume: an array of a pointer's fragments is one of bytes"
    | Array { chunk; values; ranged = false; _ }
      when Chunk.equal chunk ch && Option.is_some (written_elems values) ->
        answer values
    | _ -> (
        match A.lit_int_opt w with
        | None ->
            decline
              "Node.consume: an array of a pointer's fragments read through \
               cells at a symbolic width"
        | Some n ->
            let** cs = cells t ~w n in
            answer
              (Expr.EList
                 (List.map
                    (function
                      | Frag f -> P.frag_value f
                      | Byte b -> b
                      | UCell -> Expr.Lit Undefined)
                    cs)))

  (** [consume_array], and, over a node that holds a [defined] run and visibly
      holds no undefined value ([node_defined]), at a [ranged_chunk] and a
      literal width, each answered element's type and range learned. *)
  let consume_array_learning (t : t) ~(w : Expr.t) (ch : Chunk.t) :
      (Expr.t list, decline) DR.t =
    let** outs = consume_array t ~w ch in
    match (outs, A.lit_int_opt w) with
    | [ xs ], Some wn
      when ranged_chunk ch && holds_defined_run t && node_defined t ->
        let elems = List.init (wn / A.size ch) (fun k -> nth xs k) in
        let learned =
          List.concat_map
            (fun e ->
              if Option.is_some (syntactic_kind e) then []
              else ranged_facts ch e)
            elems
        in
        Delayed.return ~learned (Ok outs)
    | _ -> ok outs

  (** Whether a node [w] bytes wide holds no undefined value, checked piece by
      piece: a piece recorded or visibly defined ([node_defined]) passes; a run
      of literal width or a literal list not recorded has each element that is
      not syntactically a value tested against [undefined], the undefined case
      declining; a slice is checked as its value is; any other piece declines,
      with no solver call. *)
  let rec check_defined (t : t) ~(w : Expr.t) : (unit, decline) DR.t =
    if node_defined t then ok ()
    else
      match t with
      | Merged { left; lwidth; right } ->
          let** () = check_defined left ~w:lwidth in
          check_defined right ~w:Expr.Infix.(w - lwidth)
      | Array { chunk; values; _ } -> (
          let count =
            match values with
            | EList l -> Some (List.length l)
            | Lit (LList l) -> Some (List.length l)
            | _ -> Option.map (fun wn -> wn / A.size chunk) (A.lit_int_opt w)
          in
          match count with
          | Some k ->
              let rec go = function
                | [] -> ok ()
                | e :: r -> (
                    match syntactic_kind e with
                    | Some KUndef ->
                        decline
                          "Node.consume: a defined array over an undefined \
                           element"
                    | Some _ -> go r
                    | None ->
                        branch_undef e
                          ~undef:(fun () ->
                            decline
                              "Node.consume: a defined array over an element \
                               that may be undefined")
                          ~defined:(fun () -> go r))
              in
              go (List.init k (fun i -> nth values i))
          | None ->
              decline
                "Node.consume: a defined array over a run of symbolic count \
                 not recorded defined")
      | Sliced { base; _ } ->
          check_defined base ~w:(Expr.int (value_width base))
      | _ ->
          decline
            "Node.consume: a defined array over memory that may be undefined"

  (** [consume_array] for an array whose list is stated in the class
      [{{ "int" }}] ([defined]): the list answered is visibly defined, or the
      node passes [check_defined]. At a literal width each element's type and
      range is learned, true of every element the check passed. *)
  let consume_array_defined (t : t) ~(w : Expr.t) (ch : Chunk.t) :
      (Expr.t list, decline) DR.t =
    if not (ranged_chunk ch) then
      decline "Node.consume: a class list at a chunk with no range"
    else
      let** outs = consume_array t ~w ch in
      let** () =
        match outs with
        | [ xs ] when list_visibly_defined xs -> ok ()
        | _ -> check_defined t ~w
      in
      match (outs, A.lit_int_opt w) with
      | [ xs ], Some wn ->
          let elems = List.init (wn / A.size ch) (fun k -> nth xs k) in
          let learned =
            List.concat_map
              (fun e ->
                if Option.is_some (syntactic_kind e) then []
                else ranged_facts ch e)
              elems
          in
          Delayed.return ~learned (Ok outs)
      | _ -> ok outs

  (** [CompactNode.v] [saround]: the whole value at [ch] whose bytes from [from]
      on a node of [len] bytes is, if the node says so: a slice at that place of
      a value, or, where a value at [ch] is a part of a wider one, of the wider
      one's bytes around it; and undefined bytes, which are a part of
      [undefined]. A part that is all of the value is whatever the node is. *)
  let value_around (t : t) (ch : Chunk.t) ~from ~len : t option =
    let size = A.size ch in
    match t with
    | _ when from = 0 && len = size -> Some t
    | Undef -> Some Undef
    | Sliced { base; from = at; len = _ }
      when from <= at && at - from + size <= value_width base ->
        Some (slice base ~from:(at - from) ~len:size)
    | _ -> None

  (** A part read off a node ([CompactNode.v] [spart_outs]): the whole value
      around it is read as a [Single] at [ch], or, where the element is asked
      for, as an [Array] of one. Fragments that are listed and not all of a
      pointer, slices of two values, and other bytes than are asked for decline.
  *)
  let consume_part (t : t) (ch : Chunk.t) ~from ~upto ~cls :
      (Expr.t list, decline) DR.t =
    let whole = Expr.int (A.size ch) in
    match value_around t ch ~from ~len:(upto - from) with
    | None ->
        decline
          (Fmt.str
             "Node.consume: bytes %d to %d of a value at %s are asked of \
              memory that is not known to hold them"
             from upto (Chunk.to_string ch))
    | Some value -> (
        match cls with
        | [] -> consume_single value ~w:whole ch
        | [ cls ] when is_element_class cls ->
            let++ outs = consume_array value ~w:whole ch in
            List.map (fun xs -> nth xs 0) outs
        | _ ->
            decline "Node.consume: a part whose class list is none of its own")

  (** What has to hold for content to be a run, and what holds where it is not,
      each in the form that the solver answers: [fails] says what the negation
      of [holds] does, and need not be written as that. *)
  type condition = { holds : Expr.t; fails : Expr.t }

  let element_is v e =
    { holds = Expr.Infix.(e == v); fails = Expr.Infix.(not (e == v)) }

  (** What has to hold for every element of the list [xs], of [count] elements,
      to be [v] ([CompactNode.v] [slist_is]): nothing where the list shows it,
      and [None] where an element visibly is another value. A list that is
      written out is asked element by element, a join part by part, since the
      solver does not find that a join of repeats is a repeat, and a repeat by
      its one element, which is more than an empty one needs. Any other list is
      asked to be [v] repeated. That it is not is said of one element: of one of
      those counted, or, where they are many or their number is not known, of
      the one at some index, a variable of its own. *)
  let rec list_is v (xs : Expr.t) ~(count : Expr.t) :
      condition list option Delayed.t =
    let elements es =
      let element e =
        if Expr.equal e v then Some []
        else if Option.is_some (syntactic_kind e) then None
        else Some [ element_is v e ]
      in
      Delayed.return (Option.map List.concat (all_some (List.map element es)))
    in
    match xs with
    | xs when list_visibly (Expr.equal v) xs -> Delayed.return (Some [])
    | EList es -> elements es
    | Lit (LList l) -> elements (List.map (fun l -> Expr.Lit l) l)
    | BinOp (e, LstRepeat, _) -> elements [ e ]
    | NOp (LstCat, parts) ->
        let part xs = list_is v xs ~count:(Expr.list_length xs) in
        Delayed.map
          (Delayed.all (List.map part parts))
          (fun asked -> Option.map List.concat (all_some asked))
    | _ -> (
        let* count = Delayed.reduce count in
        let holds = Expr.Infix.(xs == Expr.list_repeat v count) in
        let differs j = (element_is v (nth_e xs j)).fails in
        match A.lit_int_opt count with
        | Some k when k < 100 ->
            let fails =
              Expr.disjunct (List.init k (fun j -> differs (Expr.int j)))
            in
            Delayed.return (Some [ { holds; fails } ])
        | _ ->
            let index = LVar.alloc () in
            let j = Expr.LVar index in
            let fails =
              Expr.Infix.(Expr.zero_i <= j && j < count && differs j)
            in
            Delayed.return
              ~learned_types:[ (index, IntType) ]
              (Some [ { holds; fails } ]))

  (** What has to hold for every byte of a node [w] bytes wide to be the one of
      [run], zeros or undefined ([CompactNode.v] [suniform]). A run answers by
      what it is, and a merge asks both its sides. A value or an array is read
      as an array at its own chunk, and a slice at the byte chunk
      ([consume_array]), and the list read is asked to be [run]'s element
      repeated ([list_is]).

      A slice of a float is undefined where the float is, since its cells do not
      say which bytes they are ([value_cells]). A float is not read as zero
      bytes: the engine takes [-0.0], whose last byte is not zero, for [0.0]
      ([same_bytes]). *)
  let rec run_conditions ~(run : t) (t : t) ~(w : Expr.t) :
      (condition list, decline) DR.t =
    let other () =
      decline
        (match run with
        | Zeros -> "Node.consume: zeros over memory that is not all zero"
        | _ -> "Node.consume: undef over memory that is not all undefined")
    in
    match (run, t) with
    | Zeros, Zeros | Undef, Undef -> ok []
    | _, (Zeros | Undef) -> other ()
    | _, Merged { left; lwidth; right } ->
        let** l = run_conditions ~run left ~w:lwidth in
        let++ r = run_conditions ~run right ~w:Expr.Infix.(w - lwidth) in
        l @ r
    | Undef, _ when node_defined t -> other ()
    | _, Sliced { base; _ } when A.is_float_chunk (value_chunk base) ->
        run_conditions ~run base ~w:(Expr.int (value_width base))
    | _, (Single _ | Array _ | Sliced _) -> (
        let ch =
          match t with
          | Sliced _ -> A.byte_chunk
          | _ -> value_chunk t
        in
        if run = Zeros && A.is_float_chunk ch then
          decline
            "Node.consume: zeros over a float, which may be -0.0 where it \
             equals 0.0"
        else
          let** outs = consume_array t ~w ch in
          let xs = List.hd outs and v = run_element run ch in
          let* xs =
            if list_visibly (Expr.equal v) xs then Delayed.return xs
            else Delayed.reduce xs
          in
          let* conditions = list_is v xs ~count:(count_of w (A.size ch)) in
          match conditions with
          | Some conditions -> ok conditions
          | None -> other ())

  (** [zeros] and [undef] ([CompactNode.v] [compact_outs]): content every byte
      of which is the one of [run], however it was written. Where the content
      does not show it, it is asked under one condition, that of all its pieces
      together, with an answer where it holds and a decline where it does not.
      Where the solver cannot decide one of the two, that case is kept. *)
  let consume_run (run : t) (t : t) ~(w : Expr.t) : (Expr.t list, decline) DR.t
      =
    let** conditions = run_conditions ~run t ~w in
    if conditions = [] then ok []
    else
      let holds = Expr.conjunct (List.map (fun c -> c.holds) conditions) in
      let fails = Expr.disjunct (List.map (fun c -> c.fails) conditions) in
      let answer () =
        own_type_env (Delayed.return ~learned:[ holds ] (Ok []))
      in
      let refuse () =
        own_type_env
          (Delayed.return ~learned:[ fails ]
             (Error
                (match run with
                | Zeros ->
                    "Node.consume: zeros over memory that may not be zero"
                | _ ->
                    "Node.consume: undef over memory that may not be undefined")))
      in
      let* may_fail = Delayed.may_hold fails in
      if not may_fail then answer ()
      else
        let* may_hold = Delayed.may_hold holds in
        if may_hold then Delayed.branches [ answer (); refuse () ]
        else refuse ()

  let consume (pred : Sigs.node_pred) (t : t) ~lo ~hi ~(ins : Expr.t list) :
      (Expr.t list, decline) DR.t =
    let w = Expr.Infix.(hi - lo) in
    let t = rejoin t in
    match (pred, ins) with
    | Hole, [ _ ] -> consume_run Undef t ~w
    | Zeros, [ _ ] -> consume_run Zeros t ~w
    | Single, [ c ] -> (
        match chunk_of_ins_expr c with
        | Some ch -> consume_single t ~w ch
        | None -> decline "Node.consume: single with no chunk name")
    | Array, [ _; c ] -> (
        match chunk_of_ins_expr c with
        | Some ch -> consume_array_learning t ~w ch
        | None -> decline "Node.consume: array with no chunk name")
    | Array, [ _; c; cls ] when is_defined_class cls -> (
        match chunk_of_ins_expr c with
        | Some ch -> consume_array_defined t ~w ch
        | None -> decline "Node.consume: array with no chunk name")
    | Array, [ _; c; cls ] when is_fragment_class cls -> (
        match chunk_of_ins_expr c with
        | Some ch -> consume_fragments t ~w ch
        | None -> decline "Node.consume: array with no chunk name")
    | Part, c :: from :: upto :: cls -> (
        match
          Option.bind (chunk_of_ins_expr c) (fun ch ->
              Option.map (fun part -> (ch, part)) (part_of ch ~from ~upto))
        with
        | Some (ch, (from, upto)) -> consume_part t ch ~from ~upto ~cls
        | None -> decline "Node.consume: part with ill-formed ins")
    | Array, [ _; _; _ ] ->
        decline
          "Node.consume: an array whose class list is neither {{ \"int\" }} \
           nor {{ \"ptr\" }}"
    | _ -> decline "Node.consume: ill-formed ins"

  (* ------------------------------------------------------------------ *)
  (* Assertions                                                          *)
  (* ------------------------------------------------------------------ *)

  let gil_of_sval_undelayed v = fst (SVal.to_gil_expr_undelayed v)

  (** Whether the list [xs] visibly holds a fragment's value, or a pointer. *)
  let holds_fragment =
    shows_element (fun e ->
        syntactic_kind e = Some KPtr || is_written_fragment e)

  (** The resources a leaf over [\[lo, hi)] is, each with where it starts: a
      zeros node is [zeros], an undefined one [undef], a single a [single] at
      its chunk, an array an [array] of its count, and a merge its two pieces'.
      A summary with no cells is no leaf and has none. A slice is a [part] of
      its value, and an element of a [defined] array is an integer. Any other
      element's kind is not known, and its part is of the element, in the class
      [{{ "elem" }}]; one that may lie out of its chunk's range has no resource:
      a produce would take it to be in range. A [ranged] run is exported as an
      [array], which a produce makes [ranged] again. A run of pointer fragments
      is the [array] of the class [{{ "ptr" }}]. A run that holds fragments
      beside other bytes, or a part of a run of them, has none: no class says
      it, and an [array] with no class is of integers. *)
  let rec assertions (t : t) ~lo ~hi :
      (Expr.t * Sigs.node_pred * Expr.t list * Expr.t list) list =
    match t with
    | Zeros -> [ (lo, Zeros, [ hi ], []) ]
    | Undef -> [ (lo, Hole, [ hi ], []) ]
    | Single { chunk; value } ->
        [
          (lo, Single, [ A.chunk_expr chunk ], [ gil_of_sval_undelayed value ]);
        ]
    | Array { chunk; values; ranged; defined } ->
        let cls =
          if defined then [ defined_class_expr ]
          else if ranged || not (ranged_chunk chunk && holds_fragment values)
          then []
          else if Option.is_some (written_fragments values) then
            [ fragment_class_expr ]
          else
            failwith
              "Node.assertions: a run of bytes that holds pointer fragments \
               beside other bytes is not exported"
        in
        let count = count_of Expr.Infix.(hi - lo) (A.size chunk) in
        [ (lo, Array, [ count; A.chunk_expr chunk ] @ cls, [ values ]) ]
    | Merged { left; lwidth; right } ->
        let mid = Expr.Infix.(lo + lwidth) in
        assertions left ~lo ~hi:mid @ assertions right ~lo:mid ~hi
    | Sliced { base; from; len } -> (
        let part cls v =
          let bounds = [ Expr.int from; Expr.int (from + len) ] in
          [
            ( lo,
              Sigs.Part,
              (A.chunk_expr (value_chunk base) :: bounds) @ cls,
              [ v ] );
          ]
        in
        match base with
        | Single { value; _ } -> part [] (gil_of_sval_undelayed value)
        | Array { chunk; _ }
          when ranged_chunk chunk && not (visibly_ranged chunk base) ->
            failwith
              "Node.assertions: a slice of an array's element that may be out \
               of its chunk's range is not exported"
        | Array { chunk; values; defined = true; _ } ->
            part []
              (gil_of_sval_undelayed (sval_of_raw chunk KInt (nth values 0)))
        | Array { values; _ } -> part [ element_class_expr ] (nth values 0)
        | Zeros | Undef | Merged _ | Sliced _ -> assert false)

  (** The pure facts that go with [assertions]: the types of a single's value,
      the length of an array whose list is not literal, and the type and range
      of an element of a [defined] array that a part is of. *)
  let rec assertions_others (t : t) ~lo ~hi : Asrt.atom list =
    match t with
    | Zeros | Undef -> []
    | Sliced { base = Single _ as single; _ } ->
        assertions_others single ~lo ~hi
    | Sliced { base = Array { chunk; values; defined = true; _ }; _ } ->
        List.map (fun e -> Asrt.Pure e) (ranged_facts chunk (nth values 0))
    | Sliced _ -> []
    | Single { value; _ } -> (
        match snd (SVal.to_gil_expr_undelayed value) with
        | [] -> []
        | tys -> [ Asrt.Types tys ])
    | Array { chunk; values; _ } -> (
        match values with
        | EList _ | Lit (LList _) -> []
        | _ ->
            let count = count_of Expr.Infix.(hi - lo) (A.size chunk) in
            [ Asrt.Pure Expr.Infix.(Expr.list_length values == count) ])
    | Merged { left; lwidth; right } ->
        let mid = Expr.Infix.(lo + lwidth) in
        assertions_others left ~lo ~hi:mid @ assertions_others right ~lo:mid ~hi

  (* ------------------------------------------------------------------ *)
  (* Variables and substitution                                          *)
  (* ------------------------------------------------------------------ *)

  let rec lvars = function
    | Zeros | Undef -> SS.empty
    | Single { value; _ } -> NSVal.lvars value
    | Array { values; _ } -> Expr.lvars values
    | Sliced { base; _ } -> lvars base
    | Merged { left; lwidth; right } ->
        SS.union (lvars left) (SS.union (Expr.lvars lwidth) (lvars right))

  let rec alocs = function
    | Zeros | Undef -> SS.empty
    | Single { value; _ } -> NSVal.alocs value
    | Array { values; _ } -> Expr.alocs values
    | Sliced { base; _ } -> alocs base
    | Merged { left; lwidth; right } ->
        SS.union (alocs left) (SS.union (Expr.alocs lwidth) (alocs right))

  let rec substitution ~le_subst = function
    | (Zeros | Undef) as t -> t
    | Single { chunk; value } ->
        Single { chunk; value = NSVal.substitution ~le_subst value }
    | Array { chunk; values; ranged; defined } ->
        Array { chunk; values = le_subst values; ranged; defined }
    | Sliced s -> Sliced { s with base = substitution ~le_subst s.base }
    | Merged { left; lwidth; right } ->
        Merged
          {
            left = substitution ~le_subst left;
            lwidth = le_subst lwidth;
            right = substitution ~le_subst right;
          }

  let rec is_concrete = function
    | Zeros | Undef -> true
    | Single { value; _ } -> Expr.is_concrete (raw_of_sval value)
    | Array { values; _ } -> Expr.is_concrete values
    | Sliced { base; _ } -> is_concrete base
    | Merged { left; lwidth; right } ->
        is_concrete left && Expr.is_concrete lwidth && is_concrete right
end
