(* The capability's node: what one leaf of a block holds, stored, cut and
   loaded. The parts are the examples of the Rocq under their names
   (bot_theories/Stacks/Cheri/CheriConfig.v, CapSingle.v, CheriNode.v, each
   [Examples_16]); what follows them has no closed form there.

   Left out, with the reason:
   - CheriConfig.v [Examples_64] (2): the width is a constant here, 16;
   - CheriNode.v [cut_known_capability] and [fragments_held]: an array of bytes
     that holds fragments. No resource here has one, and the checks are that the
     node refuses by name to give one, and an array given that may be one;
   - CheriNode.v [kinds_produced]: the port keeps an array of unknown length as
     one list and asks an element's kind when it reads it, so there is no list
     of kinds to compare. "an element of an array", below, is its check. *)

open Gil_syntax
open Monadic
open Cse_concrete.Val
open Both
module Config = Cheri_gil_lib.CheriConfig
module Payload = Conc.ListPayload
module Single = Conc.CheriMemory.UndefinedSingle
module CN = Conc.CheriMemory.CompactNode
module N = Symb.CheriNode
module DR = Symb.CheriActions.DR

let z = Z.of_int
let int n = VInt (z n)
let cap16 = Config.cap_chunk
let u8 = Chunk.Mint8unsigned
let i8 = Chunk.Mint8signed
let i32 = Chunk.Mint32

(* [c] of the Rocq: tagged, local, its cursor at 32 of a block of 64 bytes *)
let c =
  {
    (Conc.CheriAuthorise.new_cap "7" Z.zero (z 64)) with
    ptr = ("7", z 32);
    cap_store_local = false;
  }

let untagged = Conc.CapValue.untag c
let fragment i c = Conc.CapValue.fragment (z i) c

(* {1 CheriConfig.v} *)

let () =
  check "names"
    (List.map Config.chunk_of_string
       [
         "int8signed";
         "int8unsigned";
         "int16signed";
         "int16unsigned";
         "int32";
         "int64";
         "cap16";
       ]
    = List.map Option.some
        Chunk.
          [
            Mint8signed;
            Mint8unsigned;
            Mint16signed;
            Mint16unsigned;
            Mint32;
            Mint64;
            Mcap 16;
          ]);
  check "no_name"
    (List.for_all
       (fun s -> Config.chunk_of_string s = None)
       [ "cap32"; "cap"; "wideint128"; "ptr"; "float32"; "float64" ]);
  let stored ch =
    Option.bind
      (Single.encode (int 200) ch)
      (fun v -> Single.bytes_decode (Single.value_bytes v ch) ch)
  in
  check "stored_integers"
    (stored i8 = Some (int (-56)) && stored u8 = Some (int 200));
  let offsets = [ 0; 1; 2; 3; 4; 8; 16; 24; 32 ] in
  let aligned ch = List.map (fun o -> Payload.aligned (z o) ch) offsets in
  let saligned ch =
    List.map
      (fun o ->
        Expr.equal
          (reduced (pc_of []) (Symb.ListPayload.aligned (Expr.int o) ch))
          Expr.true_)
      offsets
  in
  let at_16 = List.map (fun o -> o mod 16 = 0) offsets in
  check "alignment" (aligned cap16 = at_16 && saligned cap16 = at_16);
  List.iter
    (fun ch ->
      check
        ("alignment, " ^ Chunk.to_string ch)
        (List.for_all Fun.id (aligned ch @ saligned ch)))
    [ i8; u8; Mint16signed; Mint16unsigned; i32; Mint64 ];
  check "ranged"
    (List.map N.ranged_chunk [ u8; Mint64; cap16 ] = [ true; true; false ])

(* {1 CapSingle.v} *)

let stored v ch =
  match Single.encode v ch with
  | Some x -> Single.value_bytes x ch
  | None -> []

let loaded bs ch = Single.bytes_decode bs ch
let whole = stored (VCap c) cap16
let take k = List.filteri (fun i _ -> i < k)
let drop k = List.filteri (fun i _ -> i >= k)

let () =
  let is bs ch v = Option.equal equal (loaded bs ch) (Some v) in
  check "load_whole" (List.length whole = 16 && is whole cap16 (VCap c));
  check "load_byte"
    (is (take 1 (drop 5 whole)) u8 (fragment 5 c)
    && is (take 1 (drop 5 whole)) i8 VNull);
  let again bs =
    Option.map
      (fun (v, ch) -> Single.value_bytes v ch)
      (Single.bytes_reconstitute bs)
  in
  let whole_again = function
    | Some bs -> is bs cap16 (VCap c)
    | None -> false
  in
  check "cut_and_rejoin"
    (whole_again (again (take 7 whole @ drop 7 whole))
    && List.for_all
         (fun bs -> not (whole_again (again bs)))
         [ drop 7 whole @ take 7 whole; take 7 whole; drop 7 whole ]);
  let bs = take 1 whole @ stored (int 0) u8 @ drop 2 whole in
  check "overwritten"
    (List.length bs = 16 && is bs cap16 VNull && not (whole_again (again bs)));
  (* each byte loaded, changed by [f] and stored *)
  let copied f bs =
    List.concat
      (List.mapi
         (fun i b ->
           match loaded [ b ] u8 with
           | Some v -> stored (f i v) u8
           | None -> [])
         bs)
  in
  let same _ v = v and untag _ v = Conc.CheriTags.fragment_untag v in
  check "copy_bytes"
    (is (copied same whole) cap16 (VCap c)
    && is (copied untag whole) cap16 (VCap untagged));
  check "copy_bytes_not"
    (is (copied (fun i -> if i = 3 then untag i else same i) whole) cap16 VNull
    && (not (is (take 15 (copied same whole)) cap16 (VCap c)))
    && is (List.rev (copied same whole)) cap16 VNull);
  (* A store that does not fit writes undefined bytes: no value is refused. *)
  List.iter
    (fun (name, v, ch) ->
      check ("not_stored, " ^ name)
        (is (stored v ch) ch VNull
        ||
        (* no value at all, as in the Rocq *)
        stored v ch = []))
    [
      ("a capability at one byte", VCap c, u8);
      ("a byte at sixteen", fragment 3 c, cap16);
      ("undefined", VNull, cap16);
      ("a byte at the signed chunk", fragment 3 c, i8);
    ]

(* {1 CheriNode.v} *)

let conc_store v ch = CN.node_store ch v
let conc_load n ch = Option.bind n (fun n -> CN.node_load n ch)
let resolve ?(pc = pc_of []) d = Delayed.resolve ~curr_pc:pc d

(* the one value of a program over the symbolic node *)
let only ?pc d =
  match resolve ?pc d with
  | [ b ] -> Some (Branch.value b)
  | _ -> None

let expr v = expr_of (fun b -> Expr.Lit (Loc (key b))) v

let symb_store ?pc v ch =
  match only ?pc (N.store ~chunk:ch v) with
  | Some (Ok n) -> Some n
  | _ -> None

let symb_load ?pc n ~w ch =
  match only ?pc (N.load n ~lo:Expr.zero_i ~hi:(Expr.int w) ~chunk:ch) with
  | Some (Ok v) -> Some v
  | _ -> None

(* The symbolic answer is the concrete one's expression. An integer has its type
   beside it, which the chunk gives. *)
let agrees v = function
  | None -> false
  | Some e -> (
      match ((e : Expr.t), v) with
      | EList [ Lit (String _); n ], VInt i ->
          Expr.equal (reduced (pc_of []) n) (Expr.int_z i)
      | _ -> Expr.equal (reduced (pc_of []) e) (reduced (pc_of []) (expr v)))

let stored_loaded name v ch ch' expected =
  let conc = conc_load (conc_store v ch) ch' in
  check (name ^ ", concrete") (Option.equal equal conc (Some expected));
  let symb =
    Option.bind
      (symb_store (expr v) ch)
      (fun n -> symb_load n ~w:(Chunk.size ch) ch')
  in
  check (name ^ ", symbolic") (agrees expected symb)

(* the node of [v], and its two parts at [k], joined in the order [join] *)
let cut_joined v ~at:k ~swap =
  let ( let* ) = Option.bind in
  let w = 16 in
  let conc =
    let* n = conc_store v cap16 in
    let* a, b = CN.arr_split n (z k) in
    CN.node_load (if swap then CN.arr_merge b a else CN.arr_merge a b) cap16
  in
  let symb =
    let* n = symb_store (expr v) cap16 in
    let i = Expr.int in
    let* cut = only (N.split n ~lo:(i 0) ~hi:(i w) ~at:(i k)) in
    let* a, b = Result.to_option cut in
    let* joined =
      if swap then
        only (N.merge ~left:b ~lo:(i 0) ~mid:(i (w - k)) ~right:a ~hi:(i w))
      else only (N.merge ~left:a ~lo:(i 0) ~mid:(i k) ~right:b ~hi:(i w))
    in
    symb_load joined ~w cap16
  in
  (conc, symb)

let () =
  stored_loaded "store_then_load, a capability" (VCap c) cap16 cap16 (VCap c);
  stored_loaded "store_then_load, a byte" (fragment 3 c) u8 u8 (fragment 3 c);
  stored_loaded "store_then_load, NULL" (int 0) cap16 cap16 (int 0);
  stored_loaded "store_then_load, a number" (int 5) i32 i32 (int 5);
  stored_loaded "store_undefined, a capability" (VCap c) u8 u8 VNull;
  stored_loaded "store_undefined, a byte" (fragment 3 c) cap16 cap16 VNull;
  stored_loaded "store_undefined, undefined" VNull cap16 cap16 VNull;
  List.iter
    (fun k ->
      let conc, symb = cut_joined (VCap c) ~at:k ~swap:false in
      let name = Fmt.str "cut_and_join at %d" k in
      check (name ^ ", concrete") (Option.equal equal conc (Some (VCap c)));
      check (name ^ ", symbolic") (agrees (VCap c) symb);
      let conc, symb = cut_joined (VCap c) ~at:k ~swap:true in
      check
        (name ^ ", swapped, concrete")
        (Option.equal equal conc (Some VNull));
      check (name ^ ", swapped, symbolic") (agrees VNull symb))
    [ 1; 7; 8; 15 ]

(* the node of the first [n] bytes of [c], each stored alone *)
let bytes_stored n =
  let open Delayed_result.Syntax in
  let byte k = N.store ~chunk:u8 (expr (fragment k c)) in
  let rec go left k =
    if k = n then DR.ok left
    else
      let** right = byte k in
      let i = Expr.int in
      Delayed.bind
        (N.merge ~left ~lo:(i 0) ~mid:(i k) ~right ~hi:(i (k + 1)))
        (fun n -> go n (k + 1))
  in
  let** first = byte 0 in
  go first 1

(* [cut_known_capability] and [fragments_held], refused by name *)
let () =
  let i = Expr.int in
  let ins = [ i 3; Expr.string "int8unsigned" ] in
  let consumed =
    let open Delayed_result.Syntax in
    let** n = bytes_stored 3 in
    N.consume Array n ~lo:(i 0) ~hi:(i 3) ~ins
  in
  check "cut_known_capability, not covered"
    (match only consumed with
    | Some (Error _) -> true
    | _ -> false);
  let given ?(facts = []) ?(count = i 3) ?(cls = []) bytes =
    match
      resolve ~pc:(pc_of facts)
        (N.produce Array ~lo:(i 4)
           ~ins:([ count; Expr.string "int8unsigned" ] @ cls)
           ~outs:[ bytes ])
    with
    | [] -> "lost"
    | bs ->
        let allows b = FOSolver.sat ~pc:(Branch.pc b) (Expr.conjunct facts) in
        if List.exists allows bs then "held" else "contradicted"
    | exception Failure _ -> "refused"
  in
  let list bytes = Expr.EList bytes in
  let f k = expr (fragment k c) in
  let y = Expr.LVar "#y" and y' = Expr.LVar "#y'" and ys = Expr.LVar "#ys" in
  let number e = Expr.type_eq e IntType in
  let is name expected answer = check name (String.equal answer expected) in
  is "fragments_held, not covered" "refused" (given (list [ f 4; f 5; f 6 ]));
  is "a fragment beside integers" "refused" (given (list [ i 7; f 5; i 7 ]));
  is "a byte known to be a fragment" "refused"
    (given ~facts:[ Symb.CapValue.is_fragment y ] (list [ i 7; y; i 7 ]));
  is "integers and undefined" "held" (given (list [ i 7; Lit Undefined; i 0 ]));
  is "a capability among bytes" "lost"
    (given (list [ i 7; expr (VCap c); i 7 ]));
  (* a byte that may be a fragment, whatever the bytes beside it are *)
  is "an unknown byte" "refused" (given (list [ i 7; y; Lit Undefined ]));
  is "an unknown byte after an integer" "refused"
    (given ~facts:[ number y ] (list [ y; y'; i 7 ]));
  is "an unknown last byte" "refused" (given (list [ i 7; i 7; y ]));
  is "unknown bytes" "refused" (given ys);
  is "unknown integers" "held"
    (given ~facts:[ number y; number y' ] (list [ y; y'; i 7 ]));
  is "an unknown undefined byte" "held"
    (given ~facts:[ Expr.type_eq y UndefinedType ] (list [ i 7; y; i 7 ]));
  let stated = List.init 3 (fun k -> number (Expr.list_nth ys k)) in
  is "unknown bytes, each stated an integer" "held" (given ~facts:stated ys);
  let cls = [ list [ Expr.string "int" ] ] in
  is "unknown bytes, all integers" "held" (given ~cls ys);
  is "unknown bytes, of unknown number" "held"
    (given ~count:(Expr.LVar "#n") ys)

(* {1 With an unknown} *)

let typed types facts =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (x, ty) -> Engine.Type_env.update gamma x ty) types;
  Pc.make ~pfs:(Engine.PFS.of_list facts) ~gamma ~matching:false ()

let x = Expr.LVar "#x"
let is_undefined (e : Expr.t) = Expr.equal e (Lit Undefined)

(* each path of [d] ends in one of [cases], whose fact it knows, and each case
   has a path *)
let cases name ?(pc = pc_of []) d expected =
  let bs = resolve ~pc d in
  let label v = List.find_opt (fun (test, _) -> test v) expected in
  check (name ^ ", paths")
    (bs <> []
    && List.for_all
         (fun b ->
           match label (Branch.value b) with
           | Some (_, fact) ->
               FOSolver.check_entailment ~pc:(Branch.pc b) (fact b)
           | None -> false)
         bs);
  check (name ^ ", each case")
    (List.for_all
       (fun (test, _) -> List.exists (fun b -> test (Branch.value b)) bs)
       expected)

let () =
  let store_load ch v ch' =
    let open Delayed.Syntax in
    let* n = N.store ~chunk:ch v in
    match n with
    | Error e -> DR.error e
    | Ok n -> N.load n ~lo:Expr.zero_i ~hi:(Expr.int (Chunk.size ch)) ~chunk:ch'
  in
  let value test = function
    | Ok v -> test v
    | Error _ -> false
  in
  let is_x = value (Expr.equal x) in
  let undefined = value is_undefined in
  let number =
    value (function
      | Expr.EList [ Lit (String _); _ ] -> true
      | _ -> false)
  in
  let known _ = Expr.true_ in
  let list_of n _ = Expr.Infix.(Expr.list_length x == Expr.int n) in
  (* [symbolic_store] and [symbolic_store_and_reload]: a capability on one path,
     itself again; a number on another; undefined on the last *)
  cases "symbolic_store_and_reload"
    ~pc:(typed [ ("#x", ListType) ] [])
    (store_load cap16 x cap16)
    [ (is_x, list_of 10); (number, list_of 2); (undefined, known) ];
  cases "a stored byte"
    ~pc:(typed [ ("#x", ListType) ] [])
    (store_load u8 x u8)
    [ (is_x, list_of 2); (number, list_of 2); (undefined, known) ];
  (* [byte_of_capability]: byte 5 of an unknown capability *)
  let i = Expr.int in
  let byte =
    let open Delayed.Syntax in
    let* n = N.store ~chunk:cap16 x in
    match n with
    | Error e -> DR.error e
    | Ok n -> (
        let* r = N.split n ~lo:(i 0) ~hi:(i 16) ~at:(i 5) in
        match r with
        | Error e -> DR.error e
        | Ok (_, right) -> (
            let* l = N.split right ~lo:(i 5) ~hi:(i 16) ~at:(i 6) in
            match l with
            | Error e -> DR.error e
            | Ok (n, _) -> N.load n ~lo:(i 5) ~hi:(i 6) ~chunk:u8))
  in
  cases "byte_of_capability"
    ~pc:(typed [ ("#x", ListType) ] [ Symb.CapValue.is_cap x ])
    byte
    [ (value (Expr.equal (EList [ i 5; x ])), list_of 10) ];
  (* [null_at_capability_chunk]: NULL is sixteen zero bytes *)
  stored_loaded "null_at_capability_chunk" (int 0) cap16 cap16 (int 0);
  let zero_byte =
    Option.bind
      (symb_store (expr (int 0)) cap16)
      (fun n ->
        Option.bind
          (only (N.split n ~lo:(i 0) ~hi:(i 16) ~at:(i 1)))
          (function
            | Ok (n, _) -> symb_load n ~w:1 u8
            | Error _ -> None))
  in
  check "null_at_capability_chunk, a byte" (agrees (int 0) zero_byte);
  (* A float is not a value of this stack. The node reads one from four bytes,
     and a fragment among them makes it undefined. *)
  let four ch =
    let open Delayed_result.Syntax in
    let** n = bytes_stored 4 in
    N.load n ~lo:(i 0) ~hi:(i 4) ~chunk:ch
  in
  List.iter
    (fun ch ->
      check
        (Fmt.str "four fragments at %s" (Chunk.to_string ch))
        (match only (four ch) with
        | Some (Ok v) -> is_undefined v
        | _ -> false))
    [ Mfloat32; Mint32 ];
  (* An element of an array of unknown values: at the capability's chunk a
     capability, a number or undefined, and what is loaded is the element. At a
     chunk of integers the answer is in the chunk's range or undefined. *)
  let xs = Expr.LVar "#xs" in
  let element ch =
    N.produce Array ~lo:(i 0)
      ~ins:[ i 2; Expr.string (Chunk.to_string ch) ]
      ~outs:[ xs ]
    |> fun d ->
    Delayed.bind d (fun (n, hi) ->
        let open Delayed.Syntax in
        let w = Chunk.size ch in
        let* r = N.split n ~lo:(i 0) ~hi ~at:(i w) in
        match r with
        | Error e -> DR.error e
        | Ok (n, _) -> N.load n ~lo:(i 0) ~hi:(i w) ~chunk:ch)
  in
  let pc () = typed [ ("#xs", ListType) ] [] in
  let first = Expr.list_nth xs 0 in
  let listed = value (Expr.equal first) in
  let ten _ = Expr.Infix.(Expr.list_length first == i 10) in
  cases "an element of an array, cap16" ~pc:(pc ()) (element cap16)
    [ (listed, ten); (number, known); (undefined, known) ];
  let in_range b =
    match Branch.value b with
    | Ok (Expr.EList [ _; n ]) ->
        let m = Z.shift_left Z.one 63 in
        Expr.Infix.(Expr.int_z (Z.neg m) <= n && n < Expr.int_z m)
    | _ -> Expr.false_
  in
  cases "an element of an array, int64" ~pc:(pc ()) (element Mint64)
    [ (number, in_range); (undefined, known) ];
  (* A cut inside an unknown capability asks nothing about it and leaves two
     slices: put together again it is itself, on one path. *)
  let rejoined =
    let open Delayed.Syntax in
    let* n = N.store ~chunk:cap16 x in
    match n with
    | Error e -> DR.error e
    | Ok n -> (
        let* r = N.split n ~lo:(i 0) ~hi:(i 16) ~at:(i 7) in
        match r with
        | Error e -> DR.error e
        | Ok (a, b) ->
            let* n = N.merge ~left:a ~lo:(i 0) ~mid:(i 7) ~right:b ~hi:(i 16) in
            N.load n ~lo:(i 0) ~hi:(i 16) ~chunk:cap16)
  in
  let pc = typed [ ("#x", ListType) ] [ Symb.CapValue.is_cap x ] in
  check "slices"
    (match resolve ~pc rejoined with
    | [ b ] -> is_x (Branch.value b)
    | _ -> false);
  let cut =
    Option.bind
      (symb_store (expr (VCap c)) cap16)
      (fun n -> only (N.split n ~lo:(i 0) ~hi:(i 16) ~at:(i 7)))
  in
  check "slices, of a known one"
    (match cut with
    | Some
        (Ok
           (N.Sliced { from = 0; len = 7; _ }, N.Sliced { from = 7; len = 9; _ }))
      -> true
    | _ -> false)

let () = finish "payload"
