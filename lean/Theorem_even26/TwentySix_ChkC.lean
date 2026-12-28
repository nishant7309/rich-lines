import TwentySix_Data

/-! Kernel check: no two of the last 25 points are collinear modulo `p` with more than 24 others. -/

namespace TwentySix

lemma pair0 : ∀ i < 13, ∀ j < i, chkPair i j = true := by decide +kernel
lemma pair1 : ∀ i < 6, ∀ j < 13+i, chkPair (13+i) j = true := by decide +kernel
lemma pair2 : ∀ i < 6, ∀ j < 19+i, chkPair (19+i) j = true := by decide +kernel
lemma chkPair_all : ∀ i < 25, ∀ j < i, chkPair i j = true := by
  intro i hi j hj
  rcases lt_or_ge i 13 with h | h
  · exact pair0 i h j hj
  rcases lt_or_ge i 19 with h | h
  · have := pair1 (i-13) (by omega) j (by omega); rwa [show 13 + (i-13) = i by omega] at this
  · have := pair2 (i-19) (by omega) j (by omega); rwa [show 19 + (i-19) = i by omega] at this

end TwentySix
