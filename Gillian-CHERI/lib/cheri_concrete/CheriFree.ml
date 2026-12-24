(** [free] through a capability ([CheriFree.v]).

    It takes the capability that an allocation gave, with its cursor at the
    start. The block's own [free] sees only a pointer, so the capability is
    compared with the block here. [free] of NULL does nothing. The answer is the
    capability with its tag cleared, or NULL. *)

open Cse_concrete.Val
open Cse_concrete.ProgramAdder
open CapValue

(** [cask]: [yes] if the pointer is valid, and [no] if not. With [weak], one
    past the end of a block that is not empty is valid too. *)
let ask p ~weak yes no =
  Do
    ( Actions.Valid,
      [ p; VBool weak ],
      function
      | [ VBool true ] -> yes ()
      | _ -> no () )

(** [cfree_tests]: the cursor is at the block's start, and the length is one
    that a block can have *)
let tests (c : cap) =
  let open Z.Compare in
  [
    (c.tag, "TagViolation");
    (Z.equal (ofs c) Z.zero && ofs c <= Z.add c.base c.length, "logical");
    (Z.zero <= c.length && c.length < CheriConfig.modulus, "logical");
  ]

(** [cfree_block] *)
let free_block c =
  Do
    ( Actions.Free,
      [ CheriAuthorise.ptr_of c ],
      fun _ -> Ret (true, [ VCap (untag c) ]) )

(** [cfree_sized]: a block is freed only through a capability of exactly its
    size. No action answers the size, but the validity of the offset one length
    on tells the two apart: a valid one means that the block is longer, and one
    past the end that it is as long. If neither holds and offset 0 is valid, the
    block is shorter. What is left is a freed block, or an empty one, which has
    no offset past the end. *)
let free_sized (c : cap) =
  let hi = VPtr (block c, Z.add (ofs c) c.length) in
  let refuse () = fail "logical" in
  let free () = free_block c in
  ask hi ~weak:false refuse (fun () ->
      ask hi ~weak:true free (fun () ->
          ask (CheriAuthorise.ptr_of c) ~weak:false refuse (fun () ->
              if Z.equal c.length Z.zero then free () else fail "after")))

(** [cfree] *)
let free v =
  CheriAuthorise.cap_or_null v
    ~null:(fun () -> Ret (true, [ v ]))
    (fun c -> checks (tests c) (fun () -> free_sized c))
