import LeanVerify.Security
namespace LeanVerify
theorem shardx_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : shardx_kitMint st amt val = some st') :
    st'.totalSupply <= shardx_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold shardx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem shardx_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : shardx_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold shardx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
