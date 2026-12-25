(** The actions of the capability layers and their names, one definition for the
    symbolic half ([cheri_states]) and the concrete one ([cheri_concrete]). *)

(** {1 The memory below the checks}

    [CheriActions.v] *)

(** What a move does with the capabilities in its window *)
type move_tags =
  | Keep
  | Clear  (** the source may not load capabilities: every tag is cleared *)
  | Refuse  (** the destination may not store them: a tag is an error *)
  | Refuse_local
      (** the same for a capability that is not global, and no other *)
[@@deriving eq, show, yojson]

(** The four, by the names that the memory's move takes them by *)
let moves =
  [
    ("keep", Keep);
    ("clear", Clear);
    ("refuse", Refuse);
    ("refuse_local", Refuse_local);
  ]

(** A pointer is a pair of a block and an offset. *)
type block_action =
  | Load  (** [[pointer; chunk]] *)
  | Store  (** [[pointer; value; chunk]] *)
  | Alloc  (** [[size]] *)
  | Free  (** [[pointer]] *)
  | Valid  (** [[pointer; weak]] *)
  | Move of move_tags  (** [[destination; source; size]] *)
  | Store_zeros  (** [[pointer; size]] *)
  | Drop  (** [[pointer; level]], where a block has a permission level *)

(** {1 The checked actions}

    [CheriAuthorise.v] [checked_action], and [free] beside them ([CheriFree.v]
    [freeing_action]). An address is a capability or NULL. *)

type checked_action =
  | Checked_load  (** [[address; chunk]] *)
  | Checked_store  (** [[address; value; chunk]] *)
  | Checked_alloc  (** [[size]] *)
  | Checked_move  (** [[destination; source; size]] *)
  | Checked_store_zeros  (** [[address; size]] *)

type freeing_action =
  | Checked of checked_action
  | Checked_free  (** [[address]] *)

let freeing =
  [
    ("alloc", Checked Checked_alloc);
    ("load", Checked Checked_load);
    ("store", Checked Checked_store);
    ("move", Checked Checked_move);
    ("store_zeros", Checked Checked_store_zeros);
    ("free", Checked_free);
  ]

(** {1 Global objects} *)

(** What the code that sets up a program's globals calls. It has no capability
    and passes the checks and the tags as it is. *)
type set_up_action =
  | Alloc_global
      (** [[location; size]]: a block of zeros at the location. The Rocq has no
          such action: its [alloc] may take any place that is not held
          ([ShapedStack.v], [step_at_spec]), and zeros are stores after it. *)
  | Lower_level
      (** [[location; level]]: [memact_drop_perm], the block's level *)

let set_up = [ ("allocglobal", Alloc_global); ("dropperm", Lower_level) ]

(** {1 The actions on a capability alone} *)

(** [cap_perm] ([theories/Basics.v]), in the order of a capability's fields *)
type perm =
  | CPLoad
  | CPCapLoad
  | CPStore
  | CPCapStore
  | CPCapStoreLocal
  | CPGlobal

let perms =
  [
    ("load", CPLoad);
    ("cap_load", CPCapLoad);
    ("store", CPStore);
    ("cap_store", CPCapStore);
    ("cap_store_local", CPCapStoreLocal);
    ("global", CPGlobal);
  ]

(** What a program does with a capability that touches no memory
    ([CheriOperations]), and what the runtime asks of the configuration *)
type operation =
  | Null  (** [[]]: NULL *)
  | Cap_width  (** [[]]: [CheriConfig.cap_width] *)
  | Get_address  (** [[c]]: the cursor, a pointer *)
  | Get_offset  (** [[c]]: the cursor less the base *)
  | Get_base  (** [[c]] *)
  | Get_length  (** [[c]] *)
  | Get_tag  (** [[c]] *)
  | Get_perm  (** [[c; name]] *)
  | Tag_clear  (** [[c]] *)
  | Perms_clear  (** [[c; name]] *)
  | Address_set  (** [[c; offset]] *)
  | Bounds_set  (** [[c; length]] *)
  | Add  (** [[c; n]]: the cursor, [n] pointees on *)
  | Cast  (** [[c; size]]: the pointee's size *)

let operations =
  [
    ("NULL", Null);
    ("cap_width", Cap_width);
    ("get_address", Get_address);
    ("get_offset", Get_offset);
    ("get_base", Get_base);
    ("get_length", Get_length);
    ("get_tag", Get_tag);
    ("get_perms", Get_perm);
    ("tag_clear", Tag_clear);
    ("perms_clear", Perms_clear);
    ("address_set", Address_set);
    ("bounds_set", Bounds_set);
    ("cap_add", Add);
    ("cap_cast", Cast);
  ]

(** {1 Names} *)

let named table name = List.assoc_opt name table
let name_in table a = fst (List.find (fun (_, a') -> a = a') table)
