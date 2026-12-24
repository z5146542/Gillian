(* A read of array elements of unknown kind, as the engine takes it: the node's
   computation is resolved against a path condition, and each branch is turned
   back into the engine's path condition by [Pc.to_gpc], as
   [MonadicSMemory.Lift.execute_action] does
   (GillianCore/monadic/MonadicSMemory.ml:69-74). A branch whose learned types
   conflict with the type environment raises there. With [-show] the outcomes
   are printed instead of checked. *)

open Gil_syntax
open Monadic
module N = Cse_memory.Cse_states.PointerNode
module Chunk = Cse_memory.Chunk

let show_mode = Array.exists (String.equal "-show") Sys.argv
let failures = ref 0
let checks = ref 0

let check name expected actual =
  incr checks;
  if show_mode then Fmt.pr "%s@.  %s@." name actual
  else if String.equal expected actual then Fmt.pr "PASS %s@." name
  else (
    incr failures;
    Fmt.pr "FAIL %s@.  expected: %s@.  actual:   %s@." name expected actual)

let i = Expr.int
let lv x = Expr.LVar x

(* The branches of [d], each converted with [Pc.to_gpc]: how many, and the
   first conversion that raises, if any. Also which of [vars] the caller's
   type environment holds afterwards: the engine passes its own state's
   environment in, so a type recorded there reaches every path. *)
let outcome ?(vars = []) d =
  let gamma = Engine.Type_env.init () in
  let curr_pc = Pc.make ~pfs:(Engine.PFS.init ()) ~gamma ~matching:false () in
  let bs = Delayed.resolve ~curr_pc d in
  let raised =
    List.find_map
      (fun b ->
        match Pc.to_gpc (Branch.pc b) with
        | _ -> None
        | exception Failure m -> Some m)
      bs
  in
  let typed =
    List.filter_map
      (fun x ->
        Option.map (fun t -> x ^ ":" ^ Type.str t) (Engine.Type_env.get gamma x))
      vars
  in
  Fmt.str "%d branches; %s; caller's environment: [%s]" (List.length bs)
    (match raised with
    | None -> "every branch converts"
    | Some m -> "raises: " ^ m)
    (String.concat ", " typed)

let () =
  let b0 = lv "#b0" and b1 = lv "#b1" and x = lv "#x" in
  let bytes =
    N.Array
      {
        chunk = Mint8unsigned;
        values = Expr.EList [ b0; b1 ];
        ranged = false;
        defined = false;
      }
  in
  (* aws_byte_cursor_read_be16: two bytes of unknown kind read at int16, each
     undefined, an integer or a pointer fragment *)
  check "two untyped bytes loaded at int16unsigned"
    "9 branches; every branch converts; caller's environment: []"
    (outcome ~vars:[ "#b0"; "#b1" ]
       (N.load bytes ~lo:(i 0) ~hi:(i 2) ~chunk:Mint16unsigned));
  (* one byte of unknown kind read at int8 *)
  check "one untyped byte loaded at int8unsigned"
    "4 branches; every branch converts; caller's environment: []"
    (outcome ~vars:[ "#b0" ]
       (N.load
          (N.Array
             {
               chunk = Mint8unsigned;
               values = Expr.EList [ b0 ];
               ranged = false;
               defined = false;
             })
          ~lo:(i 0) ~hi:(i 1) ~chunk:Mint8unsigned));
  (* an element of unknown kind at the pointer chunk, loaded whole *)
  check "an untyped int64 element loaded at int64"
    "4 branches; every branch converts; caller's environment: []"
    (outcome ~vars:[ "#x" ]
       (N.load
          (N.Array
             {
               chunk = Mint64;
               values = Expr.EList [ x ];
               ranged = false;
               defined = false;
             })
          ~lo:(i 0) ~hi:(i 8) ~chunk:Mint64));
  (* the same element consumed as a single *)
  check "an untyped int64 element consumed as single(int64)"
    "3 branches; every branch converts; caller's environment: []"
    (outcome ~vars:[ "#x" ]
       (N.consume Single
          (N.Array
             {
               chunk = Mint64;
               values = Expr.EList [ x ];
               ranged = false;
               defined = false;
             })
          ~lo:(i 0) ~hi:(i 8)
          ~ins:[ Expr.string "int64" ]))

let () =
  Fmt.pr "@.%d checks, %d failures@." !checks !failures;
  if !failures > 0 then exit 1
