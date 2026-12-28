import Od3_Set
import OddC_Fill
import Mathlib.Tactic

/-! Every star point lies on exactly `6m - 4` lines of the classes `k < 6m`, before filling
(the line at infinity is not a neighbour of star points): the count is `6m - 3`. -/

open Real

namespace Od3
open RL OddC
variable {m : ℕ}

noncomputable def aP (m i : ℕ) : ℝ × ℝ := (cos ((2 * i : ℕ) * u m), sin ((2 * i : ℕ) * u m))
noncomputable def bP (m i : ℕ) : ℝ × ℝ := (1 + cos ((2 * i : ℕ) * u m), sin ((2 * i : ℕ) * u m))
/-- the reflection that exchanges the two polygons -/
def sP (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1, p.2)

theorem val_a (i k : ℕ) : val m (aP m i) k = cos ((2 * i - k : ℤ) * u m) := by
  push_cast; rw [sub_mul, cos_sub]; simp only [val, aP]; push_cast; ring

/-- Which vertices of the first polygon lie on a chord of class `k`. -/
theorem in_D (hm : 2 ≤ m) (hodd : m % 2 = 1) {i k : ℕ} (hi : i < 6 * m) (hk : k < 6 * m) :
    val m (aP m i) k ∈ D m k ↔
      (2 * i ≠ k ∧ 2 * i ≠ k + 6 * m) ∨ (i = m ∧ k = 2 * m) ∨ (i = 5 * m ∧ k = 4 * m) := by
  have h6 := six_u hm
  have half : ∀ a, 2 * a ≤ 6 * m → cos (a * (2 * u m)) = 1 / 2 → a = m := by
    intro a ha h
    rw [← cos_two_m hm] at h
    have := inj' hm (i := 2 * a) (j := 2 * m) ha (by omega) (by rw [← h]; congr 1; push_cast; ring)
    omega
  rw [val_a]
  constructor
  · intro h
    by_cases h1 : 2 * i = k
    · right; left
      have e : cos ((2 * i - k : ℤ) * u m) = 1 := by
        rw [show (2 * i - k : ℤ) = 0 by omega]; simp
      rw [e] at h
      rcases mem_D.1 h with h | h
      · exact absurd (A_lt hm h).2 (lt_irrefl _)
      · obtain ⟨j, hj, e⟩ := mem_A.1 h
        have hb := half i (by omega) (sum_one hm hodd (b := j / 2) (by
          rw [show (i : ℝ) * (2 * u m) = k * u m by rw [← h1]; push_cast; ring,
            show ((j / 2 : ℕ) : ℝ) * (2 * u m) = j * u m by
              have : (j : ℝ) = 2 * (j / 2 : ℕ) := by exact_mod_cast (by omega : j = 2 * (j / 2))
              rw [this]; ring, e]; ring))
        omega
    by_cases h2 : 2 * i = k + 6 * m
    · right; right
      have e : cos ((2 * i - k : ℤ) * u m) = -1 := by
        rw [show (2 * i - k : ℤ) = (6 * m : ℕ) by omega, ← c6 hm]; simp
      rw [e] at h
      rcases mem_D.1 h with h | h
      · exact absurd (A_lt hm h).1 (lt_irrefl _)
      · obtain ⟨j, hj, e⟩ := mem_A.1 h
        have t1 : cos ((3 * m - k / 2 : ℕ) * (2 * u m)) = -cos (k * u m) := by
          rw [cos_neg' hm (by omega : k + (6 * m - k) = 6 * m)]
          have : ((6 * m - k : ℕ) : ℝ) = 2 * (3 * m - k / 2 : ℕ) := by
            exact_mod_cast (by omega : 6 * m - k = 2 * (3 * m - k / 2))
          rw [this]; congr 1; ring
        have t2 : cos ((3 * m - j / 2 : ℕ) * (2 * u m)) = -cos (j * u m) := by
          rw [cos_neg' hm (by omega : j + (6 * m - j) = 6 * m)]
          have : ((6 * m - j : ℕ) : ℝ) = 2 * (3 * m - j / 2 : ℕ) := by
            exact_mod_cast (by omega : 6 * m - j = 2 * (3 * m - j / 2))
          rw [this]; congr 1; ring
        have hb := half (3 * m - k / 2) (by omega) (sum_one hm hodd (b := 3 * m - j / 2) (by
          rw [t1, t2, e]; ring))
        omega
    exact Or.inl ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mem_D.2 (Or.inl (mA hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    · refine mem_D.2 (Or.inr (mem_A.2 ⟨2 * i, by omega, ?_⟩))
      rw [show (2 * (i : ℤ) - (2 * i : ℕ) : ℤ) = 0 by push_cast; ring, cos_two_m hm]; simp; norm_num
    · refine mem_D.2 (Or.inr (mem_A.2 ⟨4 * m, by omega, ?_⟩))
      rw [show (2 * ((5 * m : ℕ) : ℤ) - (4 * m : ℕ) : ℤ) = (6 * m : ℕ) by push_cast; ring, Int.cast_natCast,
        c6 hm, c4 hm]; norm_num

/-- the vertices touched by the exchange of chords -/
def Sp (m i : ℕ) : Prop := i = 1 ∨ i = 2 * m - 1 ∨ i = 3 * m + 1 ∨ i = 5 * m - 1

theorem in_S0 (hm : 3 ≤ m) (hodd : m % 2 = 1) {i k : ℕ} (hi : i < 6 * m) (hk : k < 6 * m) :
    val m (aP m i) k ∈ S0 m k ↔
      ((2 * i ≠ k ∧ 2 * i ≠ k + 6 * m) ∨ (i = m ∧ k = 2 * m) ∨ (i = 5 * m ∧ k = 4 * m)) ∧ k ≠ m ∧
      (k = 0 → i ≠ m ∧ i ≠ 5 * m) ∧ (k = 2 * m → ¬ Sp m i) ∧ (k = 5 * m → Sp m i) := by
  have hm2 : 2 ≤ m := by omega
  have hD := in_D hm2 hodd hi hk
  by_cases h0 : k = 0
  · subst h0
    rw [S0, if_pos rfl, Finset.mem_erase, hD, val_a]
    have : cos ((2 * i - (0 : ℕ) : ℤ) * u m) = 1 / 2 ↔ i = m ∨ i = 5 * m := by
      rw [← cos_two_m hm2]
      constructor
      · intro h
        have := ceq hm2 (z := 2 * i - (0 : ℕ)) (w := (2 * m : ℕ)) (by omega) (by omega) (by omega) (by omega)
          (by rw [h]; simp)
        omega
      · rintro (rfl | rfl)
        · congr 1
        · rw [← cos_two_pi_sub, ← six_u hm2]; congr 1; push_cast; ring
    rw [ne_eq, this]; omega
  by_cases h2 : k = 2 * m
  · subst h2
    rw [S0, if_neg h0, if_pos rfl, Finset.mem_erase, Finset.mem_erase, hD, val_a]
    have t1 : cos ((2 * i - (2 * m : ℕ) : ℤ) * u m) = cc m ↔ i = 1 ∨ i = 2 * m - 1 := by
      rw [cc]
      constructor
      · intro h
        have := ceq hm2 (z := 2 * i - (2 * m : ℕ)) (w := (2 * m - 2 : ℕ)) (by omega) (by omega) (by omega) (by omega)
          (by rw [h]; simp)
        omega
      · rintro (rfl | rfl)
        · rw [← cos_neg]; congr 1; push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; ring
        · congr 1; push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * m), Nat.cast_sub (by omega : 1 ≤ 2 * m)]; ring
    have t2 : cos ((2 * i - (2 * m : ℕ) : ℤ) * u m) = -cc m ↔ i = 3 * m + 1 ∨ i = 5 * m - 1 := by
      rw [cc, cos_neg' hm2 (by omega : 2 * m - 2 + (4 * m + 2) = 6 * m)]
      constructor
      · intro h
        have := ceq hm2 (z := 2 * i - (2 * m : ℕ)) (w := (4 * m + 2 : ℕ)) (by omega) (by omega) (by omega) (by omega)
          (by rw [h]; simp)
        omega
      · rintro (rfl | rfl)
        · congr 1; push_cast; ring
        · rw [← cos_two_pi_sub, ← six_u hm2]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ 5 * m)]; ring
    rw [ne_eq, ne_eq, t1, t2]; unfold Sp; omega
  by_cases h4 : k = 4 * m
  · subst h4
    rw [S0, if_neg h0, if_neg h2, if_pos rfl, Finset.mem_erase, Finset.mem_erase, hD, val_a]
    have := av1 hm hodd (z := 2 * i - (4 * m : ℕ)) (by omega) (by omega) (by omega)
    have t1 := this.1
    have t2 := this.2
    rw [cc]
    rw [and_iff_right t2, and_iff_right t1]
    unfold Sp; omega
  by_cases h1 : k = m
  · subst h1
    rw [S0, if_neg h0, if_neg h2, if_neg h4, if_pos rfl, Finset.mem_insert, Finset.mem_singleton, val_a]
    have := av2 hm hodd (z := 2 * i - k) (by omega) (by omega) (by omega)
    refine iff_of_false ?_ (by simp)
    rw [dd, not_or]; exact this
  by_cases h5 : k = 5 * m
  · subst h5
    rw [S0, if_neg h0, if_neg h2, if_neg h4, if_neg h1, if_pos rfl, Finset.mem_insert, Finset.mem_singleton, val_a]
    have t1 : cos ((2 * i - (5 * m : ℕ) : ℤ) * u m) = dd m ↔ i = 3 * m + 1 ∨ i = 2 * m - 1 := by
      rw [dd]
      constructor
      · intro h
        have := ceq hm2 (z := 2 * i - (5 * m : ℕ)) (w := (m + 2 : ℕ)) (by omega) (by omega) (by omega) (by omega)
          (by rw [h]; simp)
        omega
      · rintro (rfl | rfl)
        · congr 1; push_cast; ring
        · rw [← cos_neg]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; ring
    have t2 : cos ((2 * i - (5 * m : ℕ) : ℤ) * u m) = -dd m ↔ i = 1 ∨ i = 5 * m - 1 := by
      rw [dd, cos_neg' hm2 (by omega : m + 2 + (5 * m - 2) = 6 * m)]
      constructor
      · intro h
        have := ceq hm2 (z := 2 * i - (5 * m : ℕ)) (w := (5 * m - 2 : ℕ)) (by omega) (by omega) (by omega) (by omega)
          (by rw [h]; simp)
        omega
      · rintro (rfl | rfl)
        · rw [← cos_neg]; congr 1; push_cast [Nat.cast_sub (by omega : 2 ≤ 5 * m)]; ring
        · congr 1; push_cast [Nat.cast_sub (by omega : 2 ≤ 5 * m), Nat.cast_sub (by omega : 1 ≤ 5 * m)]; ring
    rw [t1, t2]; unfold Sp; omega
  rw [S0, if_neg h0, if_neg h2, if_neg h4, if_neg h1, if_neg h5, hD]; omega

theorem three {x y z : ℕ} (P : ℕ → Prop) [DecidablePred P] (hx : x < 6 * m) (hy : y < 6 * m)
    (hz : z < 6 * m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ k < 6 * m, P k ↔ k ≠ x ∧ k ≠ y ∧ k ≠ z) : ((Finset.range (6 * m)).filter P).card = 6 * m - 3 := by
  have : (Finset.range (6 * m)).filter P = Finset.range (6 * m) \ {x, y, z} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine and_congr_right fun hk => ?_
    rw [h k hk]; tauto
  rw [this, Finset.card_sdiff_of_subset, Finset.card_range]
  · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  · intro k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega

theorem count_a (hm : 3 ≤ m) (hodd : m % 2 = 1) {i : ℕ} (hi : i < 6 * m) :
    cnt m (S0 m) (aP m i) = 6 * m - 3 := by
  classical
  unfold cnt
  by_cases h1 : i = m ∨ i = 5 * m
  · refine three (x := 0) (y := m) (z := 5 * m) _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro k hk; rw [in_S0 hm hodd hi hk]; unfold Sp; omega
  obtain ⟨g, hg, hg'⟩ : ∃ g < 6 * m, 2 * i = g ∨ 2 * i = g + 6 * m := by
    by_cases h : 2 * i < 6 * m
    · exact ⟨2 * i, h, Or.inl rfl⟩
    · exact ⟨2 * i - 6 * m, by omega, Or.inr (by omega)⟩
  by_cases h2 : Sp m i
  · refine three (x := g) (y := m) (z := 2 * m) _ hg (by omega) (by omega) (by omega)
      (by unfold Sp at h2; omega) (by omega) ?_
    intro k hk; rw [in_S0 hm hodd hi hk]; unfold Sp at h2 ⊢; omega
  · refine three (x := g) (y := m) (z := 5 * m) _ hg (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro k hk; rw [in_S0 hm hodd hi hk]; unfold Sp at h2 ⊢; omega

/-! ### The second polygon, by reflection -/

theorem val_s (hm : 2 ≤ m) (p : ℝ × ℝ) {k : ℕ} (hk : k ≤ 6 * m) :
    val m (sP p) (6 * m - k) = val m p k - cos (k * u m) := by
  have h6 := six_u hm
  have e : ((6 * m - k : ℕ) : ℝ) * u m = π - k * u m := by rw [Nat.cast_sub hk, ← h6]; push_cast; ring
  simp only [val, sP]; rw [e, cos_pi_sub, sin_pi_sub]; ring

theorem cnt_s (hm : 2 ≤ m) (p : ℝ × ℝ) : cnt m (S0 m) (sP p) = cnt m (S0 m) p := by
  classical
  unfold cnt
  let f : ℕ → ℕ := fun k => if k = 0 then 0 else 6 * m - k
  have key : ∀ k < 6 * m, val m (sP p) (f k) ∈ S0 m (f k) ↔ val m p k ∈ S0 m k := by
    intro k hk
    by_cases h : k = 0
    · subst h
      simp only [f, if_true]
      rw [← S0_zero hm (val m p 0)]
      simp [val, sP]
    · simp only [f, if_neg h]
      rw [val_s hm p hk.le, S0_symm hm (by omega) hk]
  have ff : ∀ k < 6 * m, f (f k) = k ∧ f k < 6 * m := by
    intro k hk; simp only [f]; split_ifs <;> omega
  refine Finset.card_bij' (fun k _ => f k) (fun k _ => f k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨(ff k hk.1).2, (key _ (ff k hk.1).2).1 ?_⟩
    rw [(ff k hk.1).1]; exact hk.2
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨(ff k hk.1).2, (key k hk.1).2 hk.2⟩
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; exact (ff k hk.1).1
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; exact (ff k hk.1).1

theorem b_eq (hm : 2 ≤ m) {j : ℕ} (hj : j < 6 * m) : ∃ i < 6 * m, bP m j = sP (aP m i) := by
  have h6 := six_u hm
  by_cases h : j ≤ 3 * m
  · refine ⟨3 * m - j, by omega, ?_⟩
    have e : ((2 * (3 * m - j) : ℕ) : ℝ) * u m = π - (2 * j : ℕ) * u m := by
      rw [← h6]; push_cast [Nat.cast_sub h]; ring
    simp only [bP, sP, aP]; rw [e, cos_pi_sub, sin_pi_sub, sub_neg_eq_add]
  · refine ⟨9 * m - j, by omega, ?_⟩
    have e : ((2 * (9 * m - j) : ℕ) : ℝ) * u m = π - (2 * j : ℕ) * u m + 2 * π := by
      rw [← h6]; push_cast [Nat.cast_sub (by omega : j ≤ 9 * m)]; ring
    simp only [bP, sP, aP]; rw [e, cos_add_two_pi, sin_add_two_pi, cos_pi_sub, sin_pi_sub, sub_neg_eq_add]

theorem count_b (hm : 3 ≤ m) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) :
    cnt m (S0 m) (bP m j) = 6 * m - 3 := by
  obtain ⟨i, hi, e⟩ := b_eq (by omega) hj
  rw [e, cnt_s (by omega), count_a hm hodd hi]

end Od3
