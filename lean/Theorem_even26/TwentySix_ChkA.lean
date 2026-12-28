import TwentySix_Data

/-! Kernel checks for the 676 points: tables, order, index lists, last 25 points. -/

namespace TwentySix

lemma chkPt_all : ∀ i < 676, chkPt i = true := by decide +kernel
lemma chkLn_all : ∀ j < 85, chkLn j = true := by decide +kernel
lemma ent_lt : ∀ i < 676, ent xT i < p ∧ ent yT i < p := by decide +kernel
lemma chkSort : ∀ n < 675, Nat.blt (16777216 * ent xT (ent permT n) + ent yT (ent permT n))
    (16777216 * ent xT (ent permT (n+1)) + ent yT (ent permT (n+1))) = true := by decide +kernel
lemma chkRank : ∀ i < 676, ent rankT i < 676 ∧ ent permT (ent rankT i) = i := by decide +kernel
lemma chkIdx : ∀ j < 85, (idx j).Nodup ∧ (idx j).length = 26 ∧ ∀ k ∈ idx j, k < 676 := by
  decide +kernel
lemma chkIdxInj : ∀ i < 85, ∀ j < 85, (∀ k ∈ idx i, k ∈ idx j) → i = j := by decide +kernel
/-- Points up to 650 are on the line of their block. -/
lemma chkBlock : ∀ i < 651, (idx ((i-1)/25)).elem i = true := by decide +kernel
lemma chkWit_all : ∀ q < 25, ∀ i < 25, chkWit q i = true := by decide +kernel

end TwentySix
