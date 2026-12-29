(** The set of defined lists: the fact "every element of the list is an integer
    in [[lo, hi]]", kept beside the memory and keyed by the list
    ([MODEL_REDESIGN.md] §7.1). CSE states it as
    [Op1AllIn [ECInt lo (hi + 1)] xs] ([theories/Basics.v];
    [theories/LogicalExpression.v] [eval_op1_Op1AllIn_ints_true]); a
    specification writes it [ints_in(xs, lo, hi)]. An element of an [ARRAY] may
    be undefined, so a specification that reads an array's values and needs them
    defined states the fact, and the set carries it across a split, a store, a
    merge and a call that gives the bytes back as a plain [ARRAY]: as a
    quantified formula in the path condition, the solver does not carry it over
    a list of symbolic length.

    - The core predicate is [<mem_defined>(xs, lo, hi; )], with no location and
      no outs. The front end compiles to it an [ints_in] that does not pair with
      an [ARRAY] of the same star at the array's chunk's range; a fact that
      pairs is that array with the class [{{ "int" }}], the record on the run,
      whose produce also enters its list here.
    - A consume of the predicate leaves the state as it was: the fact is pure.
      Where the set does not decide the list, the consume fails in verification;
      in bi-abduction it enters the list, assuming the fact as the engine
      assumes a pure fact there ([matching_walker.ml] [cons_pure]; CSE's
      [consPure]).
    - Entering a list checks the fact against the path condition: its instances
      at the element terms the path condition names, and the elements of a list
      of literal length, are learned, and the path vanishes if they contradict
      it. A new entry then records the memory's runs that hold a list the set
      now decides: each such plain array is consumed plain and produced with the
      class, through the memory's own predicate, so that a run is recorded
      whichever comes first, its array or its fact.
    - The set never reaches into the node. A plain array whose list it decides
      is produced with the class; an array with the class that the memory
      refuses is consumed plain, and holds if the set decides the list it
      answers; a plain consume at a literal count learns each element's type and
      range where the set decides its list.

    A list is decided at a range when it is in the set at that range or a
    narrower one, a slice of a decided list, a concatenation of decided lists, a
    run of a decided element, a literal list of decided elements, or a list the
    path condition states equal to one of these ([decide], [decide_via_eq]).
    Where these fail, the set is widened by the path condition's equalities,
    without the solver ([widen]).

    The set is not a resource: emptiness and the leak check read the memory
    alone. *)

open Gil_syntax
open Monadic
open Delayed.Syntax
module Combinators = Gillian.Combinators
module Fix = Combinators.Fix
module Recovery_tactic = Gillian.General.Recovery_tactic
module SS = Gillian.Utils.Containers.SS
module Subst = Gillian.Symbolic.Subst
module DR = Delayed_result

(** Every element of [list] is an integer in [[lo, hi]]. *)
type entry = { list : Expr.t; lo : Expr.t; hi : Expr.t } [@@deriving yojson]

let same_range a ~lo ~hi = Expr.equal a.lo lo && Expr.equal a.hi hi

(** An entry answers for a range that contains its own: a list in [[0, 9]] is in
    [[0, 255]]. *)
let covers a ~(lo : Expr.t) ~(hi : Expr.t) =
  same_range a ~lo ~hi
  ||
  match (a.lo, a.hi, lo, hi) with
  | Lit (Int al), Lit (Int ah), Lit (Int l), Lit (Int h) ->
      Z.leq l al && Z.leq ah h
  | _ -> false

let add defs d =
  if
    List.exists
      (fun d' -> same_range d' ~lo:d.lo ~hi:d.hi && Expr.equal d'.list d.list)
      defs
  then defs
  else d :: defs

let rec all_d = function
  | [] -> Delayed.return true
  | d :: rest ->
      let* b = d () in
      if b then all_d rest else Delayed.return false

let rec any_d = function
  | [] -> Delayed.return false
  | d :: rest ->
      let* b = d () in
      if b then Delayed.return true else any_d rest

(** A literal that is not an integer in the range. *)
let elem_visibly_out ~(lo : Expr.t) ~(hi : Expr.t) (e : Expr.t) =
  match (e, lo, hi) with
  | Lit (Int z), Lit (Int l), Lit (Int h) -> not (Z.leq l z && Z.leq z h)
  | Lit (Int _), _, _ -> false
  | Lit _, _, _ -> true
  | _ -> false

(** A literal list with an element the fact rules out: entering it vanishes. *)
let visibly_false ~lo ~hi (xs : Expr.t) =
  match xs with
  | EList es -> List.exists (elem_visibly_out ~lo ~hi) es
  | Lit (LList ls) -> List.exists (fun v -> elem_visibly_out ~lo ~hi (Lit v)) ls
  | _ -> false

(** What the fact says of one element. *)
let elem_fact ~lo ~hi e =
  Expr.Infix.(Expr.typeof e == Expr.type_ IntType && lo <= e && e <= hi)

(** The elements of [xs] the fact is learned of one by one: the elements of a
    literal list that are not literals, or each [l-nth(xs, j)] below a literal
    length of at most 64, the [count] of an array or a slice's own. *)
let named_elems ?count (xs : Expr.t) : Expr.t list =
  let nths n = List.init n (fun j -> Expr.BinOp (xs, LstNth, Expr.int j)) in
  match (xs, count) with
  | EList es, _ ->
      List.filter
        (function
          | Expr.Lit _ -> false
          | _ -> true)
        es
  | Lit _, _ -> []
  | _, Some n when n <= 64 -> nths n
  | LstSub (_, _, Lit (Int n)), None when Z.leq n (Z.of_int 64) ->
      nths (Z.to_int n)
  | _ -> []

(** Whether the set [defs] decides [xs] at [[lo, hi]]. [trusted]: [xs] is a list
    the memory answers, so a slice of it, or an element, is in bounds. *)
let rec decide defs ~lo ~hi ~trusted (xs : Expr.t) : bool Delayed.t =
  if List.exists (fun d -> covers d ~lo ~hi && Expr.equal d.list xs) defs then
    Delayed.return true
  else
    match xs with
    | EList es -> all_d (List.map (fun e () -> elem defs ~lo ~hi ~trusted e) es)
    | Lit (LList ls) ->
        all_d
          (List.map (fun v () -> elem defs ~lo ~hi ~trusted (Expr.Lit v)) ls)
    | BinOp (x, LstRepeat, _) -> elem defs ~lo ~hi ~trusted x
    | NOp (LstCat, parts) ->
        all_d (List.map (fun p () -> decide defs ~lo ~hi ~trusted p) parts)
    | LstSub (l, i, n) ->
        let* inner = decide defs ~lo ~hi ~trusted l in
        if not inner then Delayed.return false
        else if trusted then Delayed.return true
        else
          Delayed.entails []
            Expr.Infix.(
              Expr.zero_i <= i && Expr.zero_i <= n
              && i + n <= Expr.list_length l)
    | _ -> Delayed.return false

(** Whether the element [e] is decided: an integer literal in the range, an
    element of a literal list in the set, [l-nth(D, i)] of a decided [D] with
    [i] in bounds, or, failing those, an element the path entails is an integer
    in the range. *)
and elem defs ~(lo : Expr.t) ~(hi : Expr.t) ~trusted (e : Expr.t) :
    bool Delayed.t =
  match (e, lo, hi) with
  | Lit (Int z), Lit (Int l), Lit (Int h) ->
      Delayed.return (Z.leq l z && Z.leq z h)
  | Lit _, _, _ -> Delayed.return false
  | _
    when List.exists
           (fun d ->
             covers d ~lo ~hi
             &&
             match d.list with
             | EList es -> List.exists (Expr.equal e) es
             | _ -> false)
           defs -> Delayed.return true
  | BinOp (d, LstNth, i), _, _ ->
      let* inner = decide defs ~lo ~hi ~trusted d in
      if not inner then Delayed.entails [] (elem_fact ~lo ~hi e)
      else if trusted then Delayed.return true
      else
        Delayed.entails []
          Expr.Infix.(Expr.zero_i <= i && i < Expr.list_length d)
  | _ -> Delayed.entails [] (elem_fact ~lo ~hi e)

let rec parts (e : Expr.t) : Expr.t list =
  match e with
  | NOp (LstCat, ps) -> List.concat_map parts ps
  | _ -> [ e ]

(** The path condition's equalities, as it states them. *)
let equalities () : (Expr.t * Expr.t) list Delayed.t =
  let+ pc = Delayed.leak_pc_copy () in
  Engine.PFS.fold_left
    (fun acc f ->
      match f with
      | Expr.BinOp (a, Equal, b) -> (a, b) :: acc
      | _ -> acc)
    [] pc.Engine.Gpc.pfs

(** The set widened by the path condition, without the solver: for a member [m],
    each part of [m] if it is a concatenation, and each part of a list the path
    condition states equal to [m], at [m]'s range. [Op1AllIn] of a concatenation
    is [Op1AllIn] of each part, and the path condition holds on the path.
    Repeated while it adds, at most four rounds; computed for one question and
    never stored. *)
let widen defs : entry list Delayed.t =
  let+ eqs = equalities () in
  let found d =
    parts d.list
    @ List.concat_map
        (fun (a, b) ->
          if Expr.equal a d.list then parts b
          else if Expr.equal b d.list then parts a
          else [])
        eqs
  in
  let step defs =
    List.fold_left
      (fun acc d ->
        List.fold_left (fun acc l -> add acc { d with list = l }) acc (found d))
      defs defs
  in
  let rec fix n defs =
    let defs' = step defs in
    if n = 0 || List.length defs' = List.length defs then defs'
    else fix (n - 1) defs'
  in
  fix 3 defs

(** Whether a list the path condition states equal to [xs] is decided over
    [wide], following up to four equalities. *)
let decide_via_eq wide ~lo ~hi xs =
  let equals_of xs =
    let+ eqs = equalities () in
    List.filter_map
      (fun (a, b) ->
        if Expr.equal a xs then Some b
        else if Expr.equal b xs then Some a
        else None)
      eqs
  in
  let rec go depth seen xs =
    if depth = 0 then Delayed.return false
    else
      let* others = equals_of xs in
      let others =
        List.filter (fun y -> not (List.exists (Expr.equal y) seen)) others
      in
      any_d
        (List.map
           (fun y () ->
             let* b = decide wide ~lo ~hi ~trusted:false y in
             if b then Delayed.return true else go (depth - 1) (y :: seen) y)
           others)
  in
  go 4 [ xs ] xs

(** [decide]; then [decide] over the set widened by the path condition; then a
    list the path condition states equal to [xs]. *)
let decide_widened defs ~lo ~hi ~trusted xs =
  let* held = decide defs ~lo ~hi ~trusted xs in
  if held || defs = [] then Delayed.return held
  else
    let* wide = widen defs in
    let* b =
      if List.length wide = List.length defs then Delayed.return false
      else decide wide ~lo ~hi ~trusted xs
    in
    if b then Delayed.return true else decide_via_eq wide ~lo ~hi xs

(** The element terms [l-nth(D, i)] an expression names. *)
let rec nths acc (e : Expr.t) =
  match e with
  | BinOp (d, LstNth, i) ->
      let acc =
        if List.exists (fun (d', i') -> Expr.equal d d' && Expr.equal i i') acc
        then acc
        else (d, i) :: acc
      in
      nths (nths acc d) i
  | BinOp (a, _, b) -> nths (nths acc a) b
  | UnOp (_, a) -> nths acc a
  | LstSub (a, b, c) -> nths (nths (nths acc a) b) c
  | NOp (_, es) | EList es | ESet es | ConstructorApp (_, es) | FuncApp (_, es)
    -> List.fold_left nths acc es
  | _ -> acc

(** The fact's instances at the element terms the path condition names: for each
    [l-nth(D, i)] there with [D] decided at [d]'s range over the set widened by
    the path condition, the element is an integer in the range where [i] is in
    [D]'s bounds. Each is quantifier-free and follows from the fact. *)
let instances defs (d : entry) : Expr.t list Delayed.t =
  let* pc = Delayed.leak_pc_copy () in
  match Engine.PFS.fold_left nths [] pc.Engine.Gpc.pfs with
  | [] -> Delayed.return []
  | terms ->
      let* wide = widen defs in
      let+ decided =
        Delayed.all
          (List.map
             (fun (dl, i) ->
               let+ b = decide wide ~lo:d.lo ~hi:d.hi ~trusted:false dl in
               if b then Some (dl, i) else None)
             terms)
      in
      List.filter_map
        (Option.map (fun (dl, i) ->
             let e = Expr.BinOp (dl, LstNth, i) in
             Expr.Infix.(
               Expr.zero_i <= i
               && i < Expr.list_length dl ==> elem_fact ~lo:d.lo ~hi:d.hi e)))
        decided

(** What an array of [cnt] elements whose list the set decides says of each
    element, where [cnt] is a literal. *)
let count_learned cnt ~lo ~hi xs =
  match cnt with
  | Expr.Lit (Int n) ->
      List.map (elem_fact ~lo ~hi) (named_elems ~count:(Z.to_int n) xs)
  | _ -> []

(** [P]: what the memory's nodes store beside numbers, whose chunk has no range
    ([Node.ranged_chunk]). *)
module Make (P : Cse_states.FragmentSingle.PAYLOAD) (M : Choice.MEMORY) :
  Choice.MEMORY = struct
  module Node = Cse_states.Node.Make (P)

  (** The range of a chunk named by a literal string, where it has one
      ([Node.ranged_chunk]). *)
  let chunk_range (chk : Expr.t) =
    match chk with
    | Lit (String c) -> (
        match Node.chunk_of_string c with
        | Some ch when Node.ranged_chunk ch ->
            let lo, hi = Node.chunk_bounds ch in
            Some (Expr.int_z lo, Expr.int_z hi)
        | _ -> None)
    | _ -> None

  (** The entry an array with the class [{{ "int" }}] states as it is produced:
      its list, at its chunk's range. *)
  let classed_content name (args : Expr.t list) : entry option =
    match (name, args) with
    | "array", [ _; _; _; chk; cls; content ] when Node.is_defined_class cls ->
        Option.map
          (fun (lo, hi) -> { list = content; lo; hi })
          (chunk_range chk)
    | _ -> None

  type t = { mem : M.t; defs : entry list } [@@deriving yojson]

  type err_t =
    | Mem_err of M.err_t
    | Not_defined of Expr.t * Expr.t * Expr.t
        (** the set does not decide the list at the range *)
  [@@deriving yojson]

  (* A memory error prints as the memory's, as the stack's choice prints the
     stack's ([Choice]). *)
  let pp_err_t fmt = function
    | Mem_err e -> M.pp_err_t fmt e
    | Not_defined (xs, lo, hi) ->
        Fmt.pf fmt "(Not_defined (%a, %a, %a))" Expr.pp xs Expr.pp lo Expr.pp hi

  let show_err_t = Fmt.to_to_string pp_err_t

  type action = M.action

  let action_from_str = M.action_from_str
  let action_to_str = M.action_to_str

  type pred = Mem_pred of M.pred | Defined [@@deriving yojson]

  let pred_from_str s =
    if String.equal s "defined" then Some Defined
    else Option.map (fun p -> Mem_pred p) (M.pred_from_str s)

  let pred_to_str = function
    | Defined -> "defined"
    | Mem_pred p -> M.pred_to_str p

  let is_array p = String.equal (M.pred_to_str p) "array"
  let empty () = { mem = M.empty (); defs = [] }

  let lift s r =
    Result.map (fun (mem, outs) -> ({ s with mem }, outs)) r
    |> Result.map_error (fun e -> Mem_err e)

  (** Every plain array of [mem] at a ranged chunk whose list [defs] decides,
      consumed plain and produced with the class: its run is recorded. *)
  let record_runs defs mem : M.t Delayed.t =
    let plain =
      List.filter_map
        (fun (p, ins, outs) ->
          match (ins, outs) with
          | [ _; _; _; chk ], [ xs ] when is_array p ->
              Option.map
                (fun (lo, hi) -> (p, ins, xs, lo, hi))
                (chunk_range chk)
          | _ -> None)
        (M.assertions mem)
    in
    match plain with
    | [] -> Delayed.return mem
    | plain ->
        let* wide = widen defs in
        List.fold_left
          (fun acc (p, ins, xs, lo, hi) ->
            let* mem = acc in
            let* held = decide wide ~lo ~hi ~trusted:true xs in
            if not held then Delayed.return mem
            else
              let* r = M.consume p mem ins in
              match r with
              | Ok (mem', [ xs' ]) ->
                  M.produce p mem' (ins @ [ Node.defined_class_expr; xs' ])
              | _ -> Delayed.return mem)
          (Delayed.return mem) plain

  (** The set gains [d]. The facts [learned] and the fact's instances at the
      element terms the path condition names are checked against it, and the
      path vanishes if they contradict it, as the engine's [cons_pure] does; the
      engine adds a component's learned facts unchecked. A new entry then
      records the runs whose list the set decides. *)
  let enter ?(learned = []) s d : t Delayed.t =
    let defs = add s.defs d in
    let fresh = List.length defs <> List.length s.defs in
    let* insts = instances defs d in
    let facts = learned @ insts in
    let* consistent =
      match facts with
      | [] -> Delayed.return true
      | _ -> Delayed.check_sat (Expr.conjunct facts)
    in
    if not consistent then Delayed.vanish ()
    else
      let* mem =
        if fresh then record_runs defs s.mem else Delayed.return s.mem
      in
      Delayed.return ~learned:facts { mem; defs }

  let execute_action a s args =
    let+ r = M.execute_action a s.mem args in
    lift s r

  let consume p s ins =
    match (p, ins) with
    (* An array with the class: where the memory refuses it, the run is not
       recorded, and the plain array holds if the set decides its list. *)
    | Mem_pred p, [ loc; ofs; cnt; chk; cls ]
      when is_array p && Node.is_defined_class cls -> (
        match chunk_range chk with
        | None -> Delayed.map (M.consume p s.mem ins) (lift s)
        | Some (lo, hi) -> (
            let* r = M.consume p s.mem ins in
            match r with
            | Ok _ -> Delayed.return (lift s r)
            | Error e0 -> (
                let* r = M.consume p s.mem [ loc; ofs; cnt; chk ] in
                match r with
                | Ok (mem, [ xs ]) ->
                    let* held =
                      decide_widened s.defs ~lo ~hi ~trusted:true xs
                    in
                    let learned = count_learned cnt ~lo ~hi xs in
                    if held then
                      Delayed.return ~learned (Ok ({ s with mem }, [ xs ]))
                    else if !Gillian.Utils.Config.under_approximation then
                      if visibly_false ~lo ~hi xs then Delayed.vanish ()
                      else
                        let+ s' =
                          enter ~learned { s with mem } { list = xs; lo; hi }
                        in
                        Ok (s', [ xs ])
                    else DR.error (Mem_err e0)
                | _ -> DR.error (Mem_err e0))))
    (* A plain array at a literal count whose list the set decides: each
       element's type and range. *)
    | Mem_pred p, [ _; _; cnt; chk ] when s.defs <> [] && is_array p -> (
        match chunk_range chk with
        | None -> Delayed.map (M.consume p s.mem ins) (lift s)
        | Some (lo, hi) -> (
            let* r = M.consume p s.mem ins in
            match r with
            | Ok (mem, [ xs ]) ->
                let* held = decide_widened s.defs ~lo ~hi ~trusted:true xs in
                if held then
                  Delayed.return
                    ~learned:(count_learned cnt ~lo ~hi xs)
                    (Ok ({ s with mem }, [ xs ]))
                else DR.ok ({ s with mem }, [ xs ])
            | r -> Delayed.return (lift s r)))
    | Mem_pred p, _ -> Delayed.map (M.consume p s.mem ins) (lift s)
    | Defined, [ xs; lo; hi ] ->
        let* held = decide_widened s.defs ~lo ~hi ~trusted:false xs in
        let learned = List.map (elem_fact ~lo ~hi) (named_elems xs) in
        if held then Delayed.return ~learned (Ok (s, []))
        else if !Gillian.Utils.Config.under_approximation then
          if visibly_false ~lo ~hi xs then Delayed.vanish ()
          else
            let+ s' = enter ~learned s { list = xs; lo; hi } in
            Ok (s', [])
        else DR.error (Not_defined (xs, lo, hi))
    | Defined, _ -> failwith "Defined.consume: a list and two bounds"

  let produce p s args =
    match (p, args) with
    (* A plain array whose list the set decides: produced with the class. *)
    | Mem_pred p, [ loc; ofs; cnt; chk; content ]
      when s.defs <> [] && is_array p -> (
        match chunk_range chk with
        | None ->
            let+ mem = M.produce p s.mem args in
            { s with mem }
        | Some (lo, hi) ->
            let* held = decide_widened s.defs ~lo ~hi ~trusted:false content in
            let args =
              if held then
                [ loc; ofs; cnt; chk; Node.defined_class_expr; content ]
              else args
            in
            let+ mem = M.produce p s.mem args in
            { s with mem })
    | Mem_pred p, _ -> (
        let* mem = M.produce p s.mem args in
        match classed_content (M.pred_to_str p) args with
        | Some d -> enter { s with mem } d
        | None -> Delayed.return { s with mem })
    | Defined, [ xs; lo; hi ] ->
        if visibly_false ~lo ~hi xs then Delayed.vanish ()
        else
          let learned = List.map (elem_fact ~lo ~hi) (named_elems xs) in
          enter ~learned s { list = xs; lo; hi }
    | Defined, _ -> failwith "Defined.produce: a list and two bounds"

  let compose a b =
    let+ mem = M.compose a.mem b.mem in
    { mem; defs = List.fold_left add a.defs b.defs }

  let is_exclusively_owned s e = M.is_exclusively_owned s.mem e
  let is_empty s = M.is_empty s.mem
  let is_concrete s = M.is_concrete s.mem

  let instantiate args =
    let mem, outs = M.instantiate args in
    ({ mem; defs = [] }, outs)

  let assertions s =
    List.map
      (fun (p, ins, outs) -> (Mem_pred p, ins, outs))
      (M.assertions s.mem)
    @ List.map (fun d -> (Defined, [ d.list; d.lo; d.hi ], [])) s.defs

  let assertions_others s = M.assertions_others s.mem

  let can_fix = function
    | Mem_err e -> M.can_fix e
    | Not_defined _ -> false

  let get_fixes = function
    | Mem_err e ->
        Fix.map_corepred
          (fun (p, ins, outs) -> (Mem_pred p, ins, outs))
          (M.get_fixes e)
    | Not_defined _ -> []

  let get_recovery_tactic s = function
    | Mem_err e -> M.get_recovery_tactic s.mem e
    | Not_defined (xs, _, _) -> Recovery_tactic.try_unfold [ xs ]

  let entry_exprs d = [ d.list; d.lo; d.hi ]

  let lvars s =
    List.fold_left
      (fun acc d ->
        List.fold_left
          (fun acc e -> SS.union acc (Expr.lvars e))
          acc (entry_exprs d))
      (M.lvars s.mem) s.defs

  let alocs s =
    List.fold_left
      (fun acc d ->
        List.fold_left
          (fun acc e -> SS.union acc (Expr.alocs e))
          acc (entry_exprs d))
      (M.alocs s.mem) s.defs

  let substitution subst s =
    let+ mem = M.substitution subst s.mem in
    let sub = Subst.subst_in_expr subst ~partial:true in
    {
      mem;
      defs =
        List.fold_left
          (fun acc d ->
            add acc { list = sub d.list; lo = sub d.lo; hi = sub d.hi })
          [] s.defs;
    }

  let pp fmt s =
    M.pp fmt s.mem;
    match s.defs with
    | [] -> ()
    | defs ->
        let pp_entry f d =
          Fmt.pf f "%a in [%a, %a]" Expr.pp d.list Expr.pp d.lo Expr.pp d.hi
        in
        Fmt.pf fmt "@\n@[<v 2>DEFINED LISTS:@\n%a@]"
          Fmt.(list ~sep:cut pp_entry)
          defs

  let list_actions = M.list_actions

  let list_preds () =
    List.map (fun (p, ins, outs) -> (Mem_pred p, ins, outs)) (M.list_preds ())
    @ [ (Defined, [ "list"; "lo"; "hi" ], []) ]

  let sure_is_nonempty s = M.sure_is_nonempty s.mem
end
