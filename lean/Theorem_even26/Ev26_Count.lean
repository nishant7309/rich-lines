import Ev26_CaseA
import Ev26_CaseB
import Ev26_CaseT
import Mathlib.Tactic

/-! Case checks for the counts of `Ev26_Count` (one vertex or one kind of vertex each). -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Real

namespace Ev26
open RL Od3 OddC
variable {m s : ℕ}

theorem count_b (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) (j2 : j ≠ 2 * m)
    (j4 : j ≠ 4 * m) :
    cnt m (S0 m s) (bP m j) + (if j = 5 * m ∨ j = 5 * m - 1 then 1 else 0) = 6 * m - 4 := by
  by_cases h : j = 5 * m
  · rw [if_pos (Or.inl h), h, cnt_b5m hs hm hodd]; omega
  by_cases h' : j = 5 * m - 1
  · rw [if_pos (Or.inr h'), h', cnt_b5m1 hs hm hodd]; omega
  rw [if_neg (by omega), add_zero]
  by_cases h1 : j = 0
  · rw [h1, cnt_b00 hs hm hodd]
  by_cases h2 : j = 3 * m
  · rw [h2, cnt_b3m hs hm hodd]
  by_cases h3 : j = m
  · rw [h3, cnt_b1m hs hm hodd]
  by_cases h4 : j = 1
  · rw [h4, cnt_b01 hs hm hodd]
  by_cases h5 : j = 6 * m - 1
  · rw [h5, cnt_bm1 hs hm hodd]
  exact cnt_bG hs hm hodd hj j2 j4 h h' h1 h2 h3 h4 h5

theorem count_a (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {i : ℕ} (hi : i < 6 * m) (i3 : i ≠ 3 * m) :
    cnt m (S0 m s) (aP m i) + (if i = 1 ∨ i = 2 * m then 1 else 0) = 6 * m - 4 := by
  by_cases h1 : i = 1
  · rw [if_pos (Or.inl h1), h1, cnt_a1 hs hm hodd]; omega
  by_cases h2 : i = 2 * m
  · rw [if_pos (Or.inr h2), h2, cnt_a2m hs hm hodd]; omega
  rw [if_neg (by omega), add_zero]
  by_cases hW : Wc s i
  · exact count_W hs hm hodd hi hW
  by_cases hT : i = 3 * s ∨ i = 6 * s ∨ i = 9 * s ∨ i = 12 * s ∨ i = 18 * s ∨ i = 21 * s ∨ i = 24 * s ∨ i = 27 * s
  · exact count_T hs hm hodd hT
  have : i = 0 ∨ i = m ∨ i = 4 * m ∨ i = 5 * m ∨ i = 2 * m + 1 ∨ i = 6 * m - 1 ∨ i = 4 * m - 1 := by
    unfold Wc at hW; omega
  rcases this with h | h | h | h | h | h | h <;> rw [h]
  · exact cnt_a00 hs hm hodd
  · exact cnt_a1m hs hm hodd
  · exact cnt_a4m hs hm hodd
  · exact cnt_a5m hs hm hodd
  · exact cnt_a2m1 hs hm hodd
  · exact cnt_am1 hs hm hodd
  · exact cnt_a4m1 hs hm hodd

theorem count_H (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (3 * m)) + 2 ≤ 6 * m - 4 := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hsub : ((Finset.range (6 * m)).filter fun k : ℕ => val m (aP m (3 * m)) k ∈ S0 m s k) ⊆
      Finset.range (6 * m) \ {0, 2 * m, 4 * m, m, 5 * m, 1} := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk, h⟩ := hk
    rw [Finset.mem_sdiff, Finset.mem_range]
    refine ⟨hk, fun hc => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0 hs hm (by omega)] at h; unfold Wc at h; omega
    · rw [a2 (by omega) (by omega)] at h; omega
    · exact s4 hm2 _ h
    · rw [a1 hs hm hodd (by omega)] at h; omega
    · rw [a5 hs hm hodd (by omega)] at h; omega
    · rw [aG hm2 hodd (by omega) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Fc; omega)] at h; omega
  have hc : ({0, 2 * m, 4 * m, m, 5 * m, 1} : Finset ℕ).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp only [mem5]; omega), card5]
    all_goals omega
  have := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset, Finset.card_range, hc] at this
  · unfold cnt; omega
  · intro k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega

end Ev26
