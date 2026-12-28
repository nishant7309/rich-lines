import Twenty_Data

/-! Kernel checks for the point blocks 5 to 9. -/

namespace Twenty

lemma chkBlock5 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*5+i) (20*5+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock6 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*6+i) (20*6+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock7 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*7+i) (20*7+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock8 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*8+i) (20*8+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock9 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*9+i) (20*9+j)) 400) 20 = true := by
  decide +kernel

end Twenty
