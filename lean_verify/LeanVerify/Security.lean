import LeanVerify.Invariants
namespace LeanVerify
theorem shardx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : shardx_kitMint st amt val = none := by
  simp [shardx_kitMint, hLock]

theorem shardx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * shardx_kitUnitCostWei) : shardx_kitMint st amt val = none := by
  unfold shardx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem shardx_kit_zero_owner_rejected (st : ContractState) :
    shardx_kitAcceptOwner st 0 = none := by
  simp [shardx_kitAcceptOwner]
end LeanVerify
