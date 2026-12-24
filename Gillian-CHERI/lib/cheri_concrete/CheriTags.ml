(** The tag of a capability in memory ([CheriTags.v]): a load and a store as
    programs over those below, which keep each byte's bit of a tag as it is.

    - A fragment that is loaded or stored alone has its bit cleared.
    - A load of a capability whose bits are mixed, which the blocks answer as
      undefined, reads the bytes and answers the capability untagged.
    - At the capability's chunk, zero bytes load as NULL, the integer 0, and
      other plain bytes as undefined.

    The blocks hold a fragment at the unsigned byte chunk only. A load at the
    signed one that answers undefined is done again at the unsigned one, and a
    fragment is stored at the unsigned one from both. *)

open Cse_concrete.Val
open Cse_concrete.ProgramAdder
open CapValue
open CheriActions

let byte_name = VString (Chunk.to_string Mint8unsigned)

(** [fragment_untag]: any value but a fragment is as it was. *)
let fragment_untag v =
  match fragment_of v with
  | Some (i, c) -> fragment i (untag c)
  | None -> v

let undefined = Ret (true, [ VNull ])
let pass a vs = Do (a, vs, fun outs -> Ret (true, outs))

(** {1 Reading a capability byte by byte} *)

(** [cbyte]: the byte at the pointer [v], handed to [k] if it is a fragment. Any
    other ends the program with undefined. *)
let byte v k =
  Do
    ( Actions.Load,
      [ v; byte_name ],
      function
      | [ w ] -> (
          match fragment_of w with
          | Some (i, c) -> k i c
          | None -> undefined)
      | _ -> undefined )

(** [is_piece]: it is the fragment [i] of [c0], up to its bit; [c0] is untagged.
*)
let is_piece i c0 j c = Z.equal j i && equal_capability (untag c) c0

(** [cpieces]: the bytes from [i] on are the fragments of [c0]. *)
let rec pieces b o c0 i =
  if i = CheriConfig.cap_width then Ret (true, [ VCap c0 ])
  else
    byte
      (VPtr (b, Z.add o (Z.of_int i)))
      (fun j c ->
        if is_piece (Z.of_int i) c0 j c then pieces b o c0 (i + 1)
        else undefined)

(** [creread]: the capability that all the bytes are of is the first one's. *)
let reread b o =
  byte
    (VPtr (b, o))
    (fun j c -> if Z.equal j Z.zero then pieces b o (untag c) 1 else undefined)

(** {1 The load} *)

(** [cwhole]: what the capability's chunk answers *)
let whole va = function
  | [ v ] -> (
      if Option.is_some (cap_of v) || is_null v then Ret (true, [ v ])
      else
        match va with
        | VPtr (b, o) when is_undef v -> reread b o
        | _ -> undefined)
  | outs -> Ret (true, outs)

(** [calone] *)
let alone = function
  | [ v ] -> Ret (true, [ fragment_untag v ])
  | outs -> Ret (true, outs)

(** [csigned] *)
let signed va = function
  | [ v ] when is_undef v ->
      byte va (fun i c -> Ret (true, [ fragment i (untag c) ]))
  | outs -> Ret (true, outs)

let chunk_named = function
  | VString str -> CheriConfig.chunk_of_string str
  | _ -> None

(** [cload] *)
let load va vch =
  let after outs =
    match chunk_named vch with
    | Some (Mcap _) -> whole va outs
    | Some Mint8unsigned -> alone outs
    | Some Mint8signed -> signed va outs
    | _ -> Ret (true, outs)
  in
  Do (Actions.Load, [ va; vch ], after)

(** {1 The store}

    [cstore] *)

let store va v vch =
  match chunk_named vch with
  | Some (Mint8unsigned | Mint8signed) when is_fragment v ->
      pass Actions.Store [ va; fragment_untag v; byte_name ]
  | _ -> pass Actions.Store [ va; v; vch ]

(** [cprogram]: the other actions are those below. *)
let program (a : Actions.block_action) vs =
  match (a, vs) with
  | Load, [ va; vch ] -> load va vch
  | Store, [ va; v; vch ] -> store va v vch
  | _ -> pass a vs
