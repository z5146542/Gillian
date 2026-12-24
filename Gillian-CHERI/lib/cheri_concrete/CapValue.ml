(** Capabilities and their bytes, as values ([CapValue.v]), and the derivations
    of one capability from another ([theories/Basics.v] [cap_untag] to
    [cap_set_bounds]).

    A fragment is one byte of a stored capability as a value of its own: the
    list of its index and the capability. The capability in it carries the
    byte's own bit as its tag. *)

open Cse_concrete.Val

type cap = capability

type perm = Actions.perm =
  | CPLoad
  | CPCapLoad
  | CPStore
  | CPCapStore
  | CPCapStoreLocal
  | CPGlobal

let block (c : cap) = fst c.ptr
let ofs (c : cap) = snd c.ptr

(** [cap_of] *)
let cap_of = function
  | VCap c -> Some c
  | _ -> None

(** [fragment_of] *)
let fragment_of = function
  | VList [ VInt i; VCap c ] -> Some (i, c)
  | _ -> None

let is_fragment v = Option.is_some (fragment_of v)
let fragment i c = VList [ VInt i; VCap c ]

(** [cap_has_perm] *)
let has_perm (c : cap) = function
  | CPLoad -> c.load
  | CPCapLoad -> c.cap_load
  | CPStore -> c.store
  | CPCapStore -> c.cap_store
  | CPCapStoreLocal -> c.cap_store_local
  | CPGlobal -> c.global

(** [cap_tagged_local]: such a capability may be stored only through one that
    has [CPCapStoreLocal] *)
let tagged_local (c : cap) = c.tag && not c.global

(** [cap_untag] *)
let untag (c : cap) = { c with tag = false }

(** [val_untag] *)
let val_untag = function
  | VCap c -> VCap (untag c)
  | v -> v

(** [cap_clear_perm] *)
let clear_perm p (c : cap) =
  match p with
  | CPLoad -> { c with load = false }
  | CPCapLoad -> { c with cap_load = false }
  | CPStore -> { c with store = false }
  | CPCapStore -> { c with cap_store = false }
  | CPCapStoreLocal -> { c with cap_store_local = false }
  | CPGlobal -> { c with global = false }

(** [cap_set_addr]: the tag stays, inside the bounds or not *)
let set_addr o (c : cap) = { c with ptr = (block c, o) }

(** [cap_set_bounds]: the bounds become the [n] bytes from the cursor. Outside
    the old bounds, or with a negative length, the tag is cleared. *)
let set_bounds n (c : cap) =
  let open Z.Compare in
  let o = ofs c in
  let inside =
    Z.zero <= n && c.base <= o && Z.add o n <= Z.add c.base c.length
  in
  { c with tag = c.tag && inside; base = o; length = n }
