import Twenty_Data

/-! Kernel checks for the point blocks 15 to 19. -/

namespace Twenty

lemma chkBlock15 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*15+i) (20*15+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock16 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*16+i) (20*16+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock17 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*17+i) (20*17+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock18 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*18+i) (20*18+j)) 400) 20 = true := by
  decide +kernel
lemma chkBlock19 : ∀ i < 20, ∀ j < i, Nat.ble (cnt (colI (20*19+i) (20*19+j)) 400) 20 = true := by
  decide +kernel

end Twenty
