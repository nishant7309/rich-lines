import Twenty_Data

/-! Kernel check: the 400 points are distinct modulo `p`. -/

namespace Twenty

lemma chkDist0 : ∀ i < 200, ∀ j < 0+i, ent xT (0+i) ≠ ent xT j ∨ ent yT (0+i) ≠ ent yT j := by
  decide +kernel
lemma chkDist1 : ∀ i < 80, ∀ j < 200+i, ent xT (200+i) ≠ ent xT j ∨ ent yT (200+i) ≠ ent yT j := by
  decide +kernel
lemma chkDist2 : ∀ i < 60, ∀ j < 280+i, ent xT (280+i) ≠ ent xT j ∨ ent yT (280+i) ≠ ent yT j := by
  decide +kernel
lemma chkDist3 : ∀ i < 60, ∀ j < 340+i, ent xT (340+i) ≠ ent xT j ∨ ent yT (340+i) ≠ ent yT j := by
  decide +kernel
lemma chkDist : ∀ i < 400, ∀ j < i, ent xT i ≠ ent xT j ∨ ent yT i ≠ ent yT j := by
  intro i hi j hj
  rcases lt_or_ge i 200 with h | h
  · have := chkDist0 (i-0) (by omega) j (by omega); rwa [show 0 + (i-0) = i by omega] at this
  rcases lt_or_ge i 280 with h | h
  · have := chkDist1 (i-200) (by omega) j (by omega); rwa [show 200 + (i-200) = i by omega] at this
  rcases lt_or_ge i 340 with h | h
  · have := chkDist2 (i-280) (by omega) j (by omega); rwa [show 280 + (i-280) = i by omega] at this
  · have := chkDist3 (i-340) (by omega) j (by omega); rwa [show 340 + (i-340) = i by omega] at this

end Twenty
