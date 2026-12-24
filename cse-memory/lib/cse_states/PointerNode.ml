(** The node layer at pointers, CompCert's ([Ptr_Single] in
    [CC_NodeInstantiation.v]). *)

include Node.Make (FragmentSingle.Pointer)
