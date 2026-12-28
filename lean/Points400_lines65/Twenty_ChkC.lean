import Twenty_Data

/-! Kernel checks for the point blocks 10 to 14. -/

namespace Twenty

lemma chkBlock10 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*10+i) (20*10+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock11 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*11+i) (20*11+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock12 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*12+i) (20*12+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock13 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*13+i) (20*13+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock14 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*14+i) (20*14+j)) 400) 20 = true := by
  decide +kernel

end Twenty
