(* The actions on a capability alone. The first part is the examples of
   theories/CapabilityAuthority.v, under their names, on both halves; then each
   action on a grid of capabilities, one half against the other; then the two
   forms of a capability, there and back. *)

open Gil_syntax
open Cse_concrete.Val
open Both
module C = Conc.CheriOperations
module S = Symb.CheriOperations

let z = Z.of_int

(* The literal that a closed expression is *)
let rec literal : Expr.t -> Literal.t option = function
  | Lit l -> Some l
  | EList es ->
      let ls = List.filter_map literal es in
      if List.length ls = List.length es then Some (LList ls) else None
  | _ -> None

let closed e = literal (reduced (pc_of []) e)

let symbolic op args =
  let args = List.map (fun l -> Expr.Lit l) args in
  match Monadic.Delayed.resolve ~curr_pc:(pc_of []) (S.execute op args) with
  | [ b ] -> (
      match Monadic.Branch.value b with
      | Ok es -> (
          match closed (EList es) with
          | Some (LList outs) -> Some (Ok outs)
          | _ -> None)
      | Error (Refused err) -> Some (Error err)
      | Error _ -> None)
  | _ -> None

let gives name op args expected =
  check (name ^ ", concrete") (C.execute op args = expected);
  check (name ^ ", symbolic") (symbolic op args = Some expected)

let both name op args v = gives name op args (Result.map (fun v -> [ v ]) v)

(* {1 theories/CapabilityAuthority.v} *)

(* the bounds 8 to 24 and every permission, with the cursor at 12 *)
let c = { (Conc.CheriAuthorise.new_cap "$l3" (z 12) (z 16)) with base = z 8 }
let prog ?(size = 1) c = C.to_program ~size:(z size) c
let int n = Literal.Int (z n)

let () =
  let read name op v = both name op [ prog c ] (Ok v) in
  read "field_tag" Get_tag (Bool true);
  read "field_ptr" Get_address (LList [ Loc "$l3"; int 12 ]);
  (* the cursor from the lower bound: two fields, and no operator *)
  read "the offset" Get_offset (int 4);
  let narrowed = Conc.CapValue.(set_addr (z 15) (set_bounds (z 12) c)) in
  both "the offset, after bounds_set" Get_offset [ prog narrowed ] (Ok (int 3));
  both "the offset, below the bound" Get_offset
    [ prog { c with ptr = ("$l3", z 2) } ]
    (Ok (int (-6)));
  read "field_base" Get_base (int 8);
  read "field_length" Get_length (int 16);
  both "field_perm" Get_perm [ prog c; String "cap_store" ] (Ok (Bool true));
  let derive name op args c' = both name op (prog c :: args) (Ok (prog c')) in
  derive "untag" Tag_clear [] { c with tag = false };
  derive "clear_perm" Perms_clear [ String "global" ] { c with global = false };
  derive "set_addr" Address_set [ int (-4) ] { c with ptr = ("$l3", z (-4)) };
  let bounds tag n = { c with tag; base = z 12; length = z n } in
  derive "set_bounds_inside" Bounds_set [ int 12 ] (bounds true 12);
  derive "set_bounds_outside" Bounds_set [ int 13 ] (bounds false 13);
  derive "set_bounds_negative" Bounds_set [ int (-4) ] (bounds false (-4));
  let pointer = Literal.LList [ Loc "$l3"; int 12 ] in
  both "no_capability 1" Tag_clear [ pointer ] (Error "Type");
  both "no_capability 2" Address_set [ pointer; int 0 ] (Error "Type")

(* {1 One half against the other} *)

let flags = [ true; false ]

let grid =
  List.concat_map
    (fun tag ->
      List.concat_map
        (fun ofs ->
          List.concat_map
            (fun base ->
              List.concat_map
                (fun length ->
                  let c =
                    {
                      c with
                      tag;
                      ptr = ("$l3", z ofs);
                      base = z base;
                      length = z length;
                    }
                  in
                  c
                  :: List.map
                       (fun (_, p) -> Conc.CapValue.clear_perm p c)
                       Actions.perms)
                [ -1; 0; 16 ])
            [ 0; 8 ])
        [ -4; 0; 8; 12; 24; 25 ])
    flags

let calls : (string * Actions.operation * Literal.t list) list =
  List.map
    (fun (name, _) ->
      ("get_perms " ^ name, Actions.Get_perm, [ Literal.String name ]))
    Actions.perms
  @ List.map
      (fun (name, _) ->
        ("perms_clear " ^ name, Actions.Perms_clear, [ Literal.String name ]))
      Actions.perms
  @ List.concat_map
      (fun (name, op) ->
        match (op : Actions.operation) with
        | Null | Cap_width | Get_perm | Perms_clear -> []
        | Get_address | Get_offset | Get_base | Get_length | Get_tag | Tag_clear
          -> [ (name, op, []) ]
        | Address_set | Bounds_set | Add | Cast ->
            List.map
              (fun n -> (Fmt.str "%s %d" name n, op, [ int n ]))
              [ -4; 0; 3; 12; 16; 17 ])
      Actions.operations

let () =
  List.iter
    (fun (name, op, args) ->
      check name
        (List.for_all
           (fun c ->
             let args = prog ~size:4 c :: args in
             symbolic op args = Some (C.execute op args))
           grid))
    calls;
  (* the list of the outputs is the capability *)
  gives "NULL" Null [] (Ok (C.elements ~size:Z.one C.null_cap));
  gives "cap_width" Cap_width [] (Ok [ int 16 ]);
  (* what is no argument *)
  List.iter
    (fun (name, op, args) -> both name op args (Error "Type"))
    [
      ( "bounds_set, no number",
        Actions.Bounds_set,
        [ prog c; Literal.Bool true ] );
      ("cap_add, no number", Add, [ prog c; prog c ]);
      ("perms_clear, no permission", Perms_clear, [ prog c; String "execute" ]);
      ("get_tag, a number", Get_tag, [ LList [ String "int32"; int 0 ] ]);
      ("get_tag, no argument", Get_tag, []);
      ("get_tag, twelve numbers", Get_tag, [ LList (List.init 12 int) ]);
    ]

(* {1 The two forms} *)

let one_path d =
  match Monadic.Delayed.resolve ~curr_pc:(pc_of []) d with
  | [ b ] -> Some (Monadic.Branch.value b)
  | _ -> None

let ( let* ) = Option.bind

let () =
  let loc b = Expr.Lit (Loc b) in
  let crossing name l v =
    check (name ^ ", in") (equal (C.to_memory l) v);
    check (name ^ ", in, symbolic")
      (Option.is_some
         (let* e = one_path (S.to_memory (Lit l)) in
          let* l = closed e in
          let* l' = closed (expr_of loc v) in
          match (l, l') with
          (* the integer's type beside it is not looked at *)
          | LList [ String _; n ], LList [ String _; n' ] when n = n' -> Some ()
          | l, l' when l = l' -> Some ()
          | _ -> None));
    check (name ^ ", back") (Literal.equal (C.of_memory v) l);
    check
      (name ^ ", back, symbolic")
      (Option.is_some
         (let* e = one_path (S.of_memory (expr_of loc v)) in
          let* l' = closed e in
          if Literal.equal l l' then Some () else None))
  in
  crossing "NULL" C.null_program (VInt Z.zero);
  crossing "undefined" Undefined VUndef;
  List.iteri
    (fun i c ->
      crossing (Fmt.str "capability %d" i) (prog c) (VCap c);
      let i = i mod 16 in
      let byte = Conc.CapValue.fragment (z i) c in
      let form = Option.get (closed (expr_of loc byte)) in
      crossing (Fmt.str "byte %d of a capability" i) form byte)
    grid;
  (* A pointee's size is lost, and NULL with another cursor is no NULL. *)
  check "the pointee's size" (equal (C.to_memory (prog ~size:4 c)) (VCap c));
  (* An unknown answer of the memory may be NULL, which has a path of its own
     beside a capability's. *)
  let x = Expr.LVar "#x" in
  let answers = Monadic.Delayed.resolve ~curr_pc:(pc_of []) (S.of_memory x) in
  check "an unknown value, back"
    (List.map
       (fun b ->
         match Monadic.Branch.value b with
         | v when Expr.equal v S.null_program -> "NULL"
         | v when Expr.equal v x -> "itself"
         | _ -> "a capability")
       answers
    |> List.sort compare
    = [ "NULL"; "a capability"; "itself" ]);
  let next = { C.null_cap with ptr = (fst C.null_cap.ptr, Z.one) } in
  crossing "NULL + 1" (prog next) (VCap next);
  both "NULL + 1, by cap_add" Add [ C.null_program; int 1 ] (Ok (prog next))

(* {1 The actions on memory, called as a program calls them}

   Each kind of argument has one form: a number beside its type as a value, a
   bare integer as a size, and neither as an address. *)

let () =
  let cap = Conc.CheriAuthorise.new_cap "1" Z.zero (z 32) in
  let st =
    run "a block" empty (Layer (Checked Checked_alloc))
      [ VInt (z 32) ]
      (Answers [ VCap cap ])
  in
  let on_block name = { cap with ptr = (name, Z.zero) } in
  let c = prog (on_block "$l1") in
  let c_symb =
    match loc_in st.locs "1" with
    | Lit (Loc name) | ALoc name -> prog (on_block name)
    | e -> Fmt.failwith "operations: a block %a" Expr.pp e
  in
  let int32 = Literal.String "int32" in
  let typed ty n = Literal.LList [ String ty; int n ] in
  let call name args expected =
    let written =
      Fmt.str "@[<h>[%s](%a)@]" name Fmt.(list ~sep:comma Literal.pp) args
    in
    let concrete =
      match Cheri_gil_lib.CMemory.execute_action name st.conc args with
      | Ok _ -> "ok"
      | Error { outs = [ String err ]; _ } -> err
      | Error e -> Cheri_gil_lib.CMemory.show_err_t e
    in
    let args =
      List.map (fun l -> Expr.Lit (if l = c then c_symb else l)) args
    in
    let symbolic =
      Symb_stack.execute_action
        (Option.get (Symb_stack.action_from_str name))
        st.symb args
      |> Monadic.Delayed.resolve ~curr_pc:st.pc
      |> List.map (fun b -> ending (Monadic.Branch.value b))
    in
    check (written ^ ", concrete") (concrete = expected);
    check (written ^ ", symbolic") (symbolic = [ expected ])
  in
  call "store" [ c; typed "int" 7; int32 ] "ok";
  call "store" [ c; int 7; int32 ] "Type";
  call "store" [ c; int 0; String "cap" ] "Type";
  call "store" [ c; typed "int32" 7; int32 ] "Type";
  call "store" [ c; Num 7.; int32 ] "Type";
  call "store" [ c; Null; int32 ] "ok";
  call "store" [ int 0; typed "int" 7; int32 ] "Type";
  call "load" [ int 0; int32 ] "Type";
  call "load" [ C.null_program; int32 ] "TagViolation";
  call "free" [ int 0 ] "Type";
  call "free" [ C.null_program ] "ok";
  call "alloc" [ int 8 ] "ok";
  call "alloc" [ typed "int" 8 ] "Type";
  call "move" [ c; c; int 0 ] "ok";
  call "move" [ c; c; typed "int" 0 ] "Type";
  call "move" [ int 0; c; int 4 ] "Type"

let () = finish "operations"
