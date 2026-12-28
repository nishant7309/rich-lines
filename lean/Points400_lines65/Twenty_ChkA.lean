import Twenty_Data

/-! Kernel checks for the point blocks 0 to 4. -/

namespace Twenty

lemma chkBlock0 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*0+i) (20*0+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock1 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*1+i) (20*1+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock2 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*2+i) (20*2+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock3 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*3+i) (20*3+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock4 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*4+i) (20*4+j)) 400) 20 = true := by
  decide +kernel

end Twenty
