import Main_Rings
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Cosines of integer multiples of `u`; the four values that no polygon chord attains. -/

open Real

namespace Od3
open RL
variable {m : ℕ}

theorem mono (hm : 2 ≤ m) {i j : ℕ} (h : i ≤ j) (hj : j ≤ 6 * m) : cos (j * u m) ≤ cos (i * u m) := by
  have hu := u_pos hm
  have h1 : (i : ℝ) ≤ j := by exact_mod_cast h
  have h2 : (j : ℝ) ≤ 6 * m := by exact_mod_cast hj
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rw [← six_u hm]; nlinarith) (by nlinarith)

theorem inj' (hm : 2 ≤ m) {i j : ℕ} (hi : i ≤ 6 * m) (hj : j ≤ 6 * m)
    (h : cos (i * u m) = cos (j * u m)) : i = j := by
  have hu := u_pos hm
  have h1 : (i : ℝ) ≤ 6 * m := by exact_mod_cast hi
  have h2 : (j : ℝ) ≤ 6 * m := by exact_mod_cast hj
  have := injOn_cos ⟨by positivity, by rw [← six_u hm]; nlinarith⟩
    ⟨by positivity, by rw [← six_u hm]; nlinarith⟩ h
  exact_mod_cast mul_right_cancel₀ hu.ne' this

theorem fold (hm : 2 ≤ m) {z : ℤ} (h1 : -(12 * m) < z) (h2 : z < 12 * m) :
    ∃ j : ℕ, j ≤ 6 * m ∧ cos (z * u m) = cos (j * u m) ∧
      (z = j ∨ z = -j ∨ z = 12 * m - j ∨ z = j - 12 * m) := by
  have h6 := six_u hm
  by_cases h : z.natAbs ≤ 6 * m
  · refine ⟨z.natAbs, h, ?_, by omega⟩
    obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
    · simp
    · rw [Int.natAbs_neg, Int.natAbs_natCast]; push_cast; rw [neg_mul, cos_neg]
  · refine ⟨12 * m - z.natAbs, by omega, ?_, by omega⟩
    rcases Int.natAbs_eq z with e | e
    · have : ((12 * m - z.natAbs : ℕ) : ℝ) = 12 * m - z := by
        have : ((12 * m - z.natAbs : ℕ) : ℤ) = 12 * m - z := by omega
        exact_mod_cast this
      rw [this, show (12 * (m:ℝ) - z) * u m = 2 * π - z * u m by rw [← h6]; ring, cos_two_pi_sub]
    · have : ((12 * m - z.natAbs : ℕ) : ℝ) = 12 * m + z := by
        have : ((12 * m - z.natAbs : ℕ) : ℤ) = 12 * m + z := by omega
        exact_mod_cast this
      rw [this, show (12 * (m:ℝ) + z) * u m = z * u m + 2 * π by rw [← h6]; ring, cos_add_two_pi]

/-- equal cosines -/
theorem ceq (hm : 2 ≤ m) {z w : ℤ} (h1 : -(12 * m) < z) (h2 : z < 12 * m) (h3 : -(12 * m) < w)
    (h4 : w < 12 * m) (h : cos (z * u m) = cos (w * u m)) :
    z = w ∨ z = -w ∨ z + w = 12 * m ∨ z + w = -(12 * m) ∨ z - w = 12 * m ∨ z - w = -(12 * m) := by
  obtain ⟨i, hi, ei, ci⟩ := fold hm h1 h2
  obtain ⟨j, hj, ej, cj⟩ := fold hm h3 h4
  have := inj' hm hi hj (by rw [← ei, ← ej, h])
  omega

theorem cos_neg' (hm : 2 ≤ m) {i j : ℕ} (h : i + j = 6 * m) : -cos (i * u m) = cos (j * u m) := by
  rw [cos_refl hm h, neg_neg]

/-- a value strictly between two neighbours of one parity -/
theorem between (hm : 2 ≤ m) {j : ℕ} (hj : j + 2 ≤ 6 * m) {v : ℝ} (h1 : v < cos (j * u m))
    (h2 : cos ((j + 2 : ℕ) * u m) < v) {z : ℤ} (hz : (z - j) % 2 = 0) (a1 : -(12 * m) < z)
    (a2 : z < 12 * m) : cos (z * u m) ≠ v := by
  obtain ⟨i, hi, ei, ci⟩ := fold hm a1 a2
  rw [ei]
  intro h
  have : i ≤ j ∨ j + 2 ≤ i := by omega
  rcases this with g | g
  · have := mono hm g (by omega); linarith
  · have := mono hm g hi; linarith

section bounds
theorem s_bd (hm : 3 ≤ m) : 0 < sin (u m) ∧ sin (u m) < 0.18 ∧ 0.96 < cos (u m) := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hu := u_pos (by omega : 2 ≤ m)
  have h6 := six_u (by omega : 2 ≤ m)
  have hp := pi_lt_d2
  have h1 : u m < 0.176 := by nlinarith
  have hs := sin_u_pos (by omega : 2 ≤ m)
  have hl := sin_lt hu
  refine ⟨hs, by linarith, ?_⟩
  have := one_sub_sq_div_two_le_cos (x := u m)
  nlinarith

theorem q3 : (1.73 : ℝ) < √3 ∧ √3 < 1.74 ∧ √3 * √3 = 3 := by
  refine ⟨?_, ?_, mul_self_sqrt (by norm_num)⟩
  · exact lt_sqrt_of_sq_lt (by norm_num)
  · exact (sqrt_lt' (by norm_num)).2 (by norm_num)

theorem c2m (hm : 3 ≤ m) : cos ((2 * m - 2 : ℕ) * u m) =
    1 / 2 - sin (u m) ^ 2 + √3 * sin (u m) * cos (u m) := by
  have h6 := six_u (by omega : 2 ≤ m)
  rw [show ((2 * m - 2 : ℕ) : ℝ) * u m = π / 3 - 2 * u m by
    push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; rw [← h6]; ring,
    cos_sub, cos_pi_div_three, sin_pi_div_three, cos_two_mul, sin_two_mul]
  have := sin_sq_add_cos_sq (u m)
  linear_combination this

theorem cm2 (hm : 3 ≤ m) : cos ((m + 2 : ℕ) * u m) =
    √3 / 2 - √3 * sin (u m) ^ 2 - sin (u m) * cos (u m) := by
  have h6 := six_u (by omega : 2 ≤ m)
  rw [show ((m + 2 : ℕ) : ℝ) * u m = π / 6 + 2 * u m by push_cast; rw [← h6]; ring,
    cos_add, cos_pi_div_six, sin_pi_div_six, cos_two_mul, sin_two_mul]
  have := sin_sq_add_cos_sq (u m)
  linear_combination √3 * this

theorem cm (hm : 3 ≤ m) : cos ((m : ℕ) * u m) = √3 / 2 := by
  have h6 := six_u (by omega : 2 ≤ m)
  rw [show (m : ℝ) * u m = π / 6 by rw [← h6]; ring, cos_pi_div_six]

/-- In class `4m` (and `2m`) the deleted chords of one polygon miss the other polygon. -/
theorem av1 (hm : 3 ≤ m) (hodd : m % 2 = 1) {z : ℤ} (hz : z % 2 = 0) (a1 : -(12 * m) < z)
    (a2 : z < 12 * m) : cos (z * u m) ≠ -(1 / 2) + cos ((2 * m - 2 : ℕ) * u m) ∧
      cos (z * u m) ≠ -(1 / 2) - cos ((2 * m - 2 : ℕ) * u m) := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨s0, s1, c1⟩ := s_bd hm
  obtain ⟨t0, t1, t2⟩ := q3
  have cl := cos_le_one (u m)
  rw [c2m hm]
  constructor
  · refine between hm2 (j := 3 * m - 3) (by omega) ?_ ?_ (by omega) a1 a2
    · rw [cos_compl hm2 (by omega : 3 * m - 3 + 3 = 3 * m)]
      push_cast; rw [sin_three_mul]
      have e : √3 * cos (u m) < 1.74 := by nlinarith
      have : 0 < sin (u m) * (3 - 4 * sin (u m) ^ 2 + sin (u m) - √3 * cos (u m)) :=
        mul_pos s0 (by nlinarith)
      nlinarith
    · rw [cos_compl hm2 (by omega : 3 * m - 3 + 2 + 1 = 3 * m)]
      push_cast; rw [one_mul]
      have e : 1.6 < √3 * cos (u m) := by nlinarith
      have : 0 < sin (u m) * (√3 * cos (u m) - sin (u m) - 1) := mul_pos s0 (by linarith)
      nlinarith
  · have := neg_one_le_cos (z * u m)
    have e : 1.6 < √3 * cos (u m) := by nlinarith
    have : 0 < sin (u m) * (√3 * cos (u m) - sin (u m)) := mul_pos s0 (by linarith)
    intro h; nlinarith

/-- In class `m` (and `5m`) the added chords of one polygon miss the other polygon. -/
theorem av2 (hm : 3 ≤ m) (hodd : m % 2 = 1) {z : ℤ} (hz : z % 2 = 1) (a1 : -(12 * m) < z)
    (a2 : z < 12 * m) : cos (z * u m) ≠ cos (m * u m) + cos ((m + 2 : ℕ) * u m) ∧
      cos (z * u m) ≠ cos (m * u m) - cos ((m + 2 : ℕ) * u m) := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨s0, s1, c1⟩ := s_bd hm
  obtain ⟨t0, t1, t2⟩ := q3
  have cl := cos_le_one (u m)
  rw [cm hm, cm2 hm]
  constructor
  · have := cos_le_one (z * u m)
    have e1 : sin (u m) * cos (u m) < 0.18 := by nlinarith
    have e2 : √3 * sin (u m) ^ 2 < 0.1 := by
      have : sin (u m) ^ 2 < 0.0324 := by nlinarith
      nlinarith
    intro h; linarith
  · refine between hm2 (j := 3 * m - 2) (by omega) ?_ ?_ (by omega) a1 a2
    · rw [cos_compl hm2 (by omega : 3 * m - 2 + 2 = 3 * m)]
      push_cast; rw [sin_two_mul]
      have e : √3 * sin (u m) < 0.4 := by nlinarith
      have : 0 < sin (u m) * (cos (u m) - √3 * sin (u m)) := mul_pos s0 (by linarith)
      nlinarith
    · rw [cos_compl hm2 (by omega : 3 * m - 2 + 2 + 0 = 3 * m)]
      push_cast; rw [zero_mul, sin_zero]
      have : 0 < sin (u m) * cos (u m) := mul_pos s0 (by linarith)
      have : 0 ≤ √3 * sin (u m) ^ 2 := by positivity
      linarith
end bounds

end Od3
