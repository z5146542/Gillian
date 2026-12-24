(** The concrete memory at pointers, CompCert's ([ShapedMemory.v],
    [Shaped_Memory_F]): each module at the pointer payload, under the name of
    its file. *)

module PtrSingle = FragmentSingle.Make (FragmentSingle.Pointer)
module UndefinedSingle = UndefinedSingle.Make (FragmentSingle.Pointer)
module ArrayNode = ArrayNode.Make (FragmentSingle.Pointer)
module CompactNode = CompactNode.Make (FragmentSingle.Pointer)
module TreeNode = TreeNode.Make (FragmentSingle.Pointer)
module ShapedTree = ShapedTree.Make (FragmentSingle.Pointer)
module ShapedMemory = ShapedMemory.Make (ShapedTree)
