import LeanVerify.Transitions
namespace LeanVerify
def tensorx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= tensorx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
