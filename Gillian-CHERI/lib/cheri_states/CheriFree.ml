(** [free] through a capability ([CheriFree.v]).

    It takes the capability that an allocation gave, with its cursor at the
    start. The block's own [free] sees only a pointer, so the capability is
    compared with the block here. [free] of NULL does nothing. The answer is the
    capability with its tag cleared, or NULL. *)

open Gil_syntax
open CapValue
open CheriActions

(** [sfree_tests]: the cursor is at the block's start, and the length is one
    that a block can have *)
let tests c =
  let open Expr.Infix in
  [
    (tag c, "TagViolation");
    (ofs c == Expr.zero_i && ofs c <= base c + length c, "logical");
    (Expr.zero_i <= length c && length c < CheriAuthorise.modulus, "logical");
  ]

module Make (M : BELOW) = struct
  open DR.Syntax

  let below a s args = lift_below (M.run a s args)

  (** [sask]: [yes] if the pointer is valid, and [no] if not. With [weak], one
      past the end of a block that is not empty is valid too. *)
  let ask s ptr ~weak yes no =
    let** s, outs = below Valid s [ ptr; Expr.bool weak ] in
    match outs with
    | [ valid ] ->
        Fast.branch_on valid ~then_:(fun () -> yes s) ~else_:(fun () -> no s)
    | _ -> no s

  (** [sfree_block] *)
  let free_block c s =
    let++ s, _ = below Free s [ field Ptr c ] in
    (s, [ untag c ])

  (** [sfree_sized]: a block is freed only through a capability of exactly its
      size. No action answers the size, but the validity of the offset one
      length on tells the two apart: a valid one means that the block is longer,
      and one past the end that it is as long. If neither holds and offset 0 is
      valid, the block is shorter. What is left is a freed block, or an empty
      one, which has no offset past the end. *)
  let free_sized c s =
    let hi = Expr.EList [ block c; Expr.Infix.(ofs c + length c) ] in
    let refuse_size _ = refuse "logical" in
    ask s hi ~weak:false refuse_size (fun s ->
        ask s hi ~weak:true (free_block c) (fun s ->
            ask s (field Ptr c) ~weak:false refuse_size (fun s ->
                Fast.branch_on
                  Expr.Infix.(length c == Expr.zero_i)
                  ~then_:(fun () -> free_block c s)
                  ~else_:(fun () -> refuse "after"))))

  (** [sfree] *)
  let free s v =
    CheriAuthorise.cap_or_null v
      ~null:(fun () -> DR.ok (s, [ v ]))
      (fun c -> checks (tests c) (fun () -> free_sized c s))
end
