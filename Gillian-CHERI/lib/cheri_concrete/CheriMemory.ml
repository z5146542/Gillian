(** The memory below the capability layers: CompCert's assembly over the
    capability's block ([CheriNode.v], [CheriPlaced.v], [Shaped_Memory_F]), each
    module of the library at the capability payload, under the name of its file.
*)

module CapSingle = Cse_concrete.FragmentSingle.Make (ListPayload)
module UndefinedSingle = Cse_concrete.UndefinedSingle.Make (ListPayload)
module CompactNode = Cse_concrete.CompactNode.Make (ListPayload)
module ShapedTree = Cse_concrete.ShapedTree.Make (ListPayload)
module Block = CheriPlaced.Make (ShapedTree)
module ShapedMemory = Cse_concrete.ShapedMemory.Make (Block)
