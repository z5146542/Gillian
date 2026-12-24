(** The tag of a capability in memory ([CheriTags.v]).

    Each byte of a stored capability has its own bit of the tag, and the blocks
    below keep the bits as they are, so a program that copies a capability byte
    by byte would make a second one with its tag set. The load and the store
    here are programs over those below that prevent it:
    - a fragment that is loaded or stored alone has its bit cleared;
    - a load of a capability whose bits are mixed, which the blocks answer as
      undefined, reads the bytes and answers the capability untagged;
    - at the capability's chunk, zero bytes load as NULL, and other plain bytes
      as undefined.

    The blocks hold a fragment at the unsigned byte chunk only. A load at the
    signed one that answers undefined is done again at the unsigned one, and a
    fragment is stored at the unsigned one from both. *)

open Gil_syntax
open CapValue
open CheriActions

let byte_name = Expr.string (Chunk.to_string Mint8unsigned)

(** [sis_piece]: it is the fragment [i] of [c0], up to its bit; [c0] is
    untagged. *)
let is_piece i c0 f =
  Expr.Infix.(index f == Expr.int i && untag (fragment_cap f) == c0)

module Make (M : BELOW) = struct
  type t = M.t
  type err_t = M.err_t [@@deriving show, yojson]

  open DR.Syntax

  let answer s v = DR.ok (s, [ v ])
  let undefined s = answer s (Expr.Lit Undefined)

  (** {1 Reading a capability byte by byte} *)

  (** [sbyte]: the byte at [ptr], handed to [k] if it is a fragment. Any other
      ends the program with undefined. *)
  let byte s ptr k =
    let** s, outs = M.run Load s [ ptr; byte_name ] in
    match outs with
    | [ f ] -> if_fragment f (fun () -> k s f) ~other:(fun () -> undefined s)
    | _ -> undefined s

  (** [spieces]: the bytes from [i] on are the fragments of [c0]. *)
  let rec pieces s ptr c0 i =
    if i = CheriConfig.cap_width then answer s c0
    else
      let ptr_i =
        Expr.EList
          [ Expr.list_nth ptr 0; Expr.Infix.(Expr.list_nth ptr 1 + Expr.int i) ]
      in
      byte s ptr_i (fun s f ->
          Fast.branch_on (is_piece i c0 f)
            ~then_:(fun () -> pieces s ptr c0 (i + 1))
            ~else_:(fun () -> undefined s))

  (** [sreread]: the capability that all the bytes are of is the first one's. *)
  let reread s ptr =
    byte s ptr (fun s f ->
        Fast.branch_on
          Expr.Infix.(index f == Expr.zero_i)
          ~then_:(fun () -> pieces s ptr (untag (fragment_cap f)) 1)
          ~else_:(fun () -> undefined s))

  (** {1 The load} *)

  (** [swhole]: what the capability's chunk answers, after the load below
      answered [v] *)
  let whole ptr s v =
    by_kind
      [
        (is_undef v, fun () -> reread s ptr);
        (is_null v, fun () -> answer s null);
        (is_int v, fun () -> undefined s);
        (is_cap v, fun () -> answer s v);
      ]
      ~none:(fun () -> undefined s)

  let alone s f = answer s (fragment_untag f)

  (** [ssigned] *)
  let signed ptr s v =
    Fast.branch_on (is_undef v)
      ~then_:(fun () -> byte s ptr alone)
      ~else_:(fun () -> answer s v)

  (** [salone] *)
  let unsigned s v =
    if_fragment v (fun () -> alone s v) ~other:(fun () -> answer s v)

  (** What a program does with an answer at the chunk, if it is not the answer
      itself *)
  let after ptr : Chunk.t -> _ = function
    | Mint8unsigned -> Some unsigned
    | Mint8signed -> Some (signed ptr)
    | Mcap _ -> Some (whole ptr)
    | _ -> None

  let chunk_named : Expr.t -> Chunk.t option = function
    | Lit (String str) -> CheriConfig.chunk_of_string str
    | _ -> None

  (** [sload]. A chunk that is no literal is for the block to give up on. *)
  let load s ptr ech =
    let** s, outs = M.run Load s [ ptr; ech ] in
    match (Option.bind (chunk_named ech) (after ptr), outs) with
    | Some k, [ v ] -> k s v
    | _ -> DR.ok (s, outs)

  (** {1 The store}

      [sstore] *)

  let store s ptr v ech =
    let below v ech = M.run Store s [ ptr; v; ech ] in
    match chunk_named ech with
    | Some (Mint8unsigned | Mint8signed) ->
        if_fragment v
          (fun () -> below (fragment_untag v) byte_name)
          ~other:(fun () -> below v ech)
    | _ -> below v ech

  (** [sprogram]: the other actions are those below. *)
  let run (a : Actions.block_action) s args =
    match (a, args) with
    | Load, [ ptr; ech ] -> load s ptr ech
    | Store, [ ptr; v; ech ] -> store s ptr v ech
    | _ -> M.run a s args
end
