import LeanVerify.Invariants
namespace LeanVerify
theorem tensorx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : tensorx_kitMint st amt val = none := by
  simp [tensorx_kitMint, hLock]

theorem tensorx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * tensorx_kitUnitCostWei) : tensorx_kitMint st amt val = none := by
  unfold tensorx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem tensorx_kit_zero_owner_rejected (st : ContractState) :
    tensorx_kitAcceptOwner st 0 = none := by
  simp [tensorx_kitAcceptOwner]
end LeanVerify
