import TwentySix_Data

/-! Kernel checks for the 85 lines: exact incidences, and at most 26 points modulo `p`. -/

namespace TwentySix

lemma inc0 : ∀ j < 22, chkInc j = true := by decide +kernel
lemma inc1 : ∀ j < 22, chkInc (22+j) = true := by decide +kernel
lemma inc2 : ∀ j < 22, chkInc (44+j) = true := by decide +kernel
lemma inc3 : ∀ j < 19, chkInc (66+j) = true := by decide +kernel
lemma chkInc_all : ∀ j < 85, chkInc j = true := by
  intro j hj
  rcases lt_or_ge j 22 with h | h
  · exact inc0 j h
  rcases lt_or_ge j 44 with h | h
  · have := inc1 (j-22) (by omega); rwa [show 22 + (j-22) = j by omega] at this
  rcases lt_or_ge j 66 with h | h
  · have := inc2 (j-44) (by omega); rwa [show 44 + (j-44) = j by omega] at this
  · have := inc3 (j-66) (by omega); rwa [show 66 + (j-66) = j by omega] at this

lemma chkOn_all : ∀ j < 85, chkOn j = true := by decide +kernel

end TwentySix
