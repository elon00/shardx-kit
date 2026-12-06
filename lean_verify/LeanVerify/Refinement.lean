import LeanVerify.Correctness
namespace LeanVerify
def shardx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (shardx_kitMint shardx_kitInit 2 (2 * shardx_kitUnitCostWei)).isSome = true := by decide
example : shardx_kitMint { shardx_kitInit with locked := 2 } 1 shardx_kitUnitCostWei = none := by decide
example : shardx_kitAcceptOwner shardx_kitInit 0 = none := by decide
end LeanVerify
