import LeanVerify.Correctness
namespace LeanVerify
def tensorx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (tensorx_kitMint tensorx_kitInit 2 (2 * tensorx_kitUnitCostWei)).isSome = true := by decide
example : tensorx_kitMint { tensorx_kitInit with locked := 2 } 1 tensorx_kitUnitCostWei = none := by decide
example : tensorx_kitAcceptOwner tensorx_kitInit 0 = none := by decide
end LeanVerify
