import Ev26_Star
import Mathlib.Tactic

/-! Every star point other than `a (3m)` is on `6m - 4` lines of the classes, and `6m - 5` if it is on a join. -/

open Real

namespace Ev26
open RL Od3 OddC
variable {m s : ℕ}

theorem miss (E : Finset ℕ) (S : ℕ → Finset ℝ) (l : ℝ × ℝ) (hE : ∀ k ∈ E, k < 6 * m)
    (h : ∀ k < 6 * m, val m l k ∈ S k ↔ k ∉ E) : cnt m S l = 6 * m - E.card := by
  classical
  have : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ S k) = Finset.range (6 * m) \ E := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    exact and_congr_right fun hk => h k hk
  unfold cnt
  rw [this, Finset.card_sdiff_of_subset (fun k hk => Finset.mem_range.2 (hE k hk)), Finset.card_range]

theorem card4 {a b c d : ℕ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    ({a, b, c, d} : Finset ℕ).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [h4, h5]),
    Finset.card_pair h6]

theorem card5 {a b c d e : ℕ} (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) (h1 : b ≠ c) (h2 : b ≠ d) (h3 : b ≠ e) (h4 : c ≠ d)
    (h5 : c ≠ e) (h6 : d ≠ e) : ({a, b, c, d, e} : Finset ℕ).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [h]), card4 h1 h2 h3 h4 h5 h6]

theorem mem4 {a b c d k : ℕ} : k ∈ ({a, b, c, d} : Finset ℕ) ↔ k = a ∨ k = b ∨ k = c ∨ k = d := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
theorem mem5 {a b c d e k : ℕ} : k ∈ ({a, b, c, d, e} : Finset ℕ) ↔ k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e := by
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem master_a (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {i : ℕ} (hi : i < 6 * m) (E : Finset ℕ)
    (hE : ∀ k ∈ E, k < 6 * m) (h0 : Wc s i ↔ 0 ∉ E) (h2 : (i = 2 * m + 1 ∨ i + 1 = 6 * m) ↔ 2 * m ∉ E)
    (h4 : 4 * m ∈ E) (h3 : 3 * m ∉ E) (hT : (2 * i ≠ m - 1 ∧ 2 * i ≠ m - 1 + 6 * m) ↔ m - 1 ∉ E)
    (h1 : (i ≠ 3 * m ∧ i ≠ 4 * m ∧ i ≠ m ∧ i ≠ 0 ∧ i ≠ 2 * m ∧ i ≠ 5 * m) ↔ m ∉ E)
    (h5 : (i ≠ 3 * m ∧ i ≠ 2 * m) ↔ 5 * m ∉ E)
    (hF : ∀ k, Fc s k → ((i ≠ 3 * m ∧ i + 3 * m ≠ k ∧ i ≠ k + 3 * m) ↔ k ∉ E))
    (hG : ∀ k < 6 * m, k ≠ 0 → k ≠ 2 * m → k ≠ 4 * m → k ≠ 3 * m → k ≠ m - 1 → k ≠ m → k ≠ 5 * m → ¬ Fc s k →
      ((2 * i ≠ k ∧ 2 * i ≠ k + 6 * m ∧ i ≠ 3 * m ∧ i + 3 * m ≠ k ∧ i ≠ k + 3 * m) ↔ k ∉ E)) :
    cnt m (S0 m s) (aP m i) = 6 * m - E.card := by
  have hm2 : 2 ≤ m := by omega
  refine miss E _ _ hE fun k hk => ?_
  by_cases k0 : k = 0
  · subst k0; rw [a0 hs hm hi, h0]
  by_cases k2 : k = 2 * m
  · subst k2; rw [a2 (by omega) hi, h2]
  by_cases k4 : k = 4 * m
  · subst k4; exact iff_of_false (s4 hm2 _) (by simpa using h4)
  by_cases k3 : k = 3 * m
  · subst k3; exact iff_of_true (a3 hm2 hodd hi) h3
  by_cases kT : k = m - 1
  · subst kT; rw [aT hs hm hodd hi, hT]
  by_cases k1 : k = m
  · subst k1; rw [a1 hs hm hodd hi, h1]
  by_cases k5 : k = 5 * m
  · subst k5; rw [a5 hs hm hodd hi, h5]
  by_cases kF : Fc s k
  · rw [aF hs hm hodd hi kF, hF k kF]
  · rw [aG hm2 hodd hi hk k0 k2 k4 k3 kT k1 k5 kF, hG k hk k0 k2 k4 k3 kT k1 k5 kF]

theorem master_b (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) (j2 : j ≠ 2 * m)
    (j4 : j ≠ 4 * m) (E : Finset ℕ)
    (hE : ∀ k ∈ E, k < 6 * m) (h0 : (j = 1 ∨ j + 1 = 6 * m) ↔ 0 ∉ E) (h2 : 2 * m ∈ E)
    (h4 : 4 * m ∈ E) (h3 : 3 * m ∉ E)
    (hT : (2 * j ≠ m - 1 ∧ 2 * j ≠ m - 1 + 6 * m ∧ j ≠ m ∧ j + 1 ≠ 6 * m) ↔ m - 1 ∉ E)
    (h1 : (j ≠ 5 * m ∧ j ≠ 3 * m) ↔ m ∉ E)
    (h5 : (j ≠ 5 * m ∧ j ≠ 0 ∧ j + 1 ≠ 5 * m ∧ j ≠ 1) ↔ 5 * m ∉ E)
    (hG : ∀ k < 6 * m, k ≠ 0 → k ≠ 2 * m → k ≠ 4 * m → k ≠ 3 * m → k ≠ m - 1 → k ≠ m → k ≠ 5 * m →
      ((2 * j ≠ k ∧ 2 * j ≠ k + 6 * m) ↔ k ∉ E)) :
    cnt m (S0 m s) (bP m j) = 6 * m - E.card := by
  have hm2 : 2 ≤ m := by omega
  refine miss E _ _ hE fun k hk => ?_
  by_cases k0 : k = 0
  · subst k0; rw [b0 hs hm hodd hj, h0]
  by_cases k2 : k = 2 * m
  · subst k2; exact iff_of_false (b2 hs hm hodd hj) (by simpa using h2)
  by_cases k4 : k = 4 * m
  · subst k4; exact iff_of_false (s4 hm2 _) (by simpa using h4)
  by_cases k3 : k = 3 * m
  · subst k3; exact iff_of_true (b3 hm2 hodd hj) h3
  by_cases kT : k = m - 1
  · subst kT; rw [bT hs hm hodd hj, hT]
  by_cases k1 : k = m
  · subst k1; rw [b1 hs hm hodd hj j2 j4, h1]
  by_cases k5 : k = 5 * m
  · subst k5; rw [b5 hs hm hodd hj j2 j4, h5]
  by_cases kF : Fc s k
  · rw [bF hs hm hodd hj kF, hG k hk k0 k2 k4 k3 kT k1 k5]
  · rw [bG hm2 hodd hj hk k0 k2 k4 k3 kT k1 k5 kF, hG k hk k0 k2 k4 k3 kT k1 k5]

theorem red (i : ℕ) (hi : i < 12 * m) : ∃ g < 6 * m, i = g ∨ i = g + 6 * m := by
  by_cases h : i < 6 * m
  · exact ⟨i, h, Or.inl rfl⟩
  · exact ⟨i - 6 * m, by omega, Or.inr (by omega)⟩

end Ev26
