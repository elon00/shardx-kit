import LeanVerify.Transitions
namespace LeanVerify
def shardx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= shardx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
