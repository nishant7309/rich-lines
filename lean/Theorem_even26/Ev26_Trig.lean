import Ev26_Gal
import Od3_Star
import Mathlib.Tactic

/-! The offsets that are special in the construction, and the two joins. -/

open Real

namespace Ev26
open RL Od3
variable {m : ℕ}

theorem c22 (hm : 3 ≤ m) : cos ((2 * m + 2 : ℕ) * u m) =
    1 / 2 - sin (u m) ^ 2 - √3 * sin (u m) * cos (u m) := by
  have h6 := six_u (by omega : 2 ≤ m)
  rw [show ((2 * m + 2 : ℕ) : ℝ) * u m = π / 3 + 2 * u m by push_cast; rw [← h6]; ring,
    cos_add, cos_pi_div_three, sin_pi_div_three, cos_two_mul, sin_two_mul]
  have := sin_sq_add_cos_sq (u m)
  linear_combination this

/-- The chord `a (-1) a (2m+1)` of class `2m` misses the second polygon. -/
theorem miss1 (hm : 3 ≤ m) (hodd : m % 2 = 1) {z : ℤ} (hz : z % 2 = 0) (a1 : -(12 * m) < z)
    (a2 : z < 12 * m) : 1 / 2 + cos (z * u m) ≠ cos ((2 * m + 2 : ℕ) * u m) := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨s0, s1, c1⟩ := s_bd hm
  obtain ⟨t0, t1, t2⟩ := q3
  have cl := cos_le_one (u m)
  rw [c22 hm]
  have := between hm2 (j := 3 * m + 1) (v := -(sin (u m) ^ 2 + √3 * sin (u m) * cos (u m))) (by omega) ?_ ?_
    (by omega) a1 a2
  · intro h; apply this; linarith
  · rw [cos_refl hm2 (by omega : 3 * m + 1 + (3 * m - 1) = 6 * m), cos_compl hm2 (by omega : 3 * m - 1 + 1 = 3 * m)]
    push_cast; rw [one_mul]
    have e : 1.6 < √3 * cos (u m) := by nlinarith
    have : 0 < sin (u m) * (√3 * cos (u m) + sin (u m) - 1) := mul_pos s0 (by linarith)
    nlinarith
  · rw [cos_refl hm2 (by omega : 3 * m + 1 + 2 + (3 * m - 3) = 6 * m), cos_compl hm2 (by omega : 3 * m - 3 + 3 = 3 * m)]
    push_cast; rw [sin_three_mul]
    have e : √3 * cos (u m) < 1.74 := by nlinarith
    have : 0 < sin (u m) * (3 - 4 * sin (u m) ^ 2 - sin (u m) - √3 * cos (u m)) :=
      mul_pos s0 (by nlinarith)
    nlinarith

theorem c5m (hm : 3 ≤ m) : cos ((5 * m : ℕ) * u m) = -(√3 / 2) := by
  rw [c5 (by omega), cm hm]

/-- The chord `b 1 b (5m-1)` of class `5m` misses the first polygon. -/
theorem miss2 (hm : 3 ≤ m) : cos ((5 * m : ℕ) * u m) + cos ((5 * m - 2 : ℕ) * u m) < -1 := by
  obtain ⟨s0, s1, c1⟩ := s_bd hm
  obtain ⟨t0, t1, t2⟩ := q3
  have cl := cos_le_one (u m)
  rw [c5m hm, cos_refl (by omega) (by omega : 5 * m - 2 + (m + 2) = 6 * m), cm2 hm]
  have e1 : sin (u m) * cos (u m) < 0.18 := by nlinarith
  have e2 : √3 * sin (u m) ^ 2 < 0.1 := by
    have : sin (u m) ^ 2 < 0.0324 := by nlinarith
    nlinarith
  linarith

theorem miss2' (hm : 3 ≤ m) : 2 * cos ((5 * m : ℕ) * u m) < -1 := by
  obtain ⟨t0, t1, t2⟩ := q3
  rw [c5m hm]; linarith

/-- The chord `b m b (-1)` of class `m - 1` misses the first polygon. -/
theorem miss3 (hm : 3 ≤ m) : 1 < cos ((m - 1 : ℕ) * u m) + cos ((m + 1 : ℕ) * u m) := by
  obtain ⟨s0, s1, c1⟩ := s_bd hm
  obtain ⟨t0, t1, t2⟩ := q3
  have h6 := six_u (by omega : 2 ≤ m)
  rw [show ((m - 1 : ℕ) : ℝ) * u m = π / 6 - u m by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; rw [← h6]; ring,
    show ((m + 1 : ℕ) : ℝ) * u m = π / 6 + u m by push_cast; rw [← h6]; ring, cos_add, cos_sub, cos_pi_div_six]
  nlinarith

theorem miss4 (hm : 3 ≤ m) : 1 < 1 + cos ((2 : ℕ) * u m) := by
  have := cos_two_m (m := m) (by omega)
  have := mono (m := m) (by omega) (i := 2) (j := 2 * m) (by omega) (by omega)
  linarith

/-- the first join has no direction `k u` -/
theorem join1 (hm : 5 ≤ m) (k : ℕ) : val m (aP m 1) k ≠ val m (bP m (5 * m - 1)) k := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨s0, s1, c1⟩ := s_bd (by omega : 3 ≤ m)
  have h6 := six_u hm2
  have hu := u_pos hm2
  have hul := u_le hm2
  have e : ∀ x : ℕ, ((aP m 1).1 - (bP m (5 * m - 1)).1) * cos (x * u m) + ((aP m 1).2 - (bP m (5 * m - 1)).2) * sin (x * u m)
      = cos ((x - 2) * u m) - cos (x * u m) - cos ((x + 2 * m + 2) * u m) := by
    intro x
    have e1 : cos ((x + 2 * m + 2) * u m) = cos (x * u m - (2 * (5 * m - 1) : ℕ) * u m) := by
      rw [← cos_add_two_pi (x * u m - _)]; congr 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ 5 * m)]; rw [← h6]; ring
    rw [e1, show ((x : ℝ) - 2) * u m = x * u m - (2 * 1 : ℕ) * u m by push_cast; ring, cos_sub, cos_sub]
    simp only [aP, bP]; ring
  have := no_zero hm2 (p := (aP m 1).1 - (bP m (5 * m - 1)).1) (q := (aP m 1).2 - (bP m (5 * m - 1)).2)
    (a := m - 3) (by
      rw [e, e]
      have h30 : cos (π / 3) = 1 / 2 := cos_pi_div_three
      have x1 : ((m - 3 : ℕ) : ℝ) = m - 3 := by push_cast [Nat.cast_sub (by omega : 3 ≤ m)]; ring
      have x2 : ((m - 3 + 1 : ℕ) : ℝ) = m - 2 := by push_cast [Nat.cast_sub (by omega : 3 ≤ m)]; ring
      rw [x1, x2]
      -- values `sin u (2 sin (π/6 - 4u) - 1)` and `2 sin (π/6 - 3u) sin u`
      have a1 : cos (((m : ℝ) - 3 - 2) * u m) - cos (((m : ℝ) - 3) * u m) - cos (((m : ℝ) - 3 + 2 * m + 2) * u m)
          = sin (u m) * (2 * sin (((m : ℝ) - 4) * u m) - 1) := by
        rw [show ((m : ℝ) - 3 - 2) * u m = ((m : ℝ) - 4) * u m - u m by ring,
          show ((m : ℝ) - 3) * u m = ((m : ℝ) - 4) * u m + u m by ring,
          show ((m : ℝ) - 3 + 2 * m + 2) * u m = π / 2 - u m by rw [← h6]; ring, cos_pi_div_two_sub, cos_sub, cos_add]
        ring
      have a2 : cos (((m : ℝ) - 2 - 2) * u m) - cos (((m : ℝ) - 2) * u m) - cos (((m : ℝ) - 2 + 2 * m + 2) * u m)
          = 2 * sin (((m : ℝ) - 3) * u m) * sin (u m) := by
        rw [show ((m : ℝ) - 2 - 2) * u m = ((m : ℝ) - 3) * u m - u m by ring,
          show ((m : ℝ) - 2) * u m = ((m : ℝ) - 3) * u m + u m by ring,
          show ((m : ℝ) - 2 + 2 * m + 2) * u m = π / 2 by rw [← h6]; ring, cos_pi_div_two, cos_sub, cos_add]
        ring
      rw [a1, a2]
      have h3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
      have b1 : sin (((m : ℝ) - 4) * u m) < 1 / 2 := by
        rw [← sin_pi_div_six]
        exact sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by linarith [pi_pos]) (by nlinarith)
      have b2 : 0 < sin (((m : ℝ) - 3) * u m) := by
        have h5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
        exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
      have : 0 < sin (u m) * (1 - 2 * sin (((m : ℝ) - 4) * u m)) * (2 * sin (((m : ℝ) - 3) * u m) * sin (u m)) := by
        have : 0 < 1 - 2 * sin (((m : ℝ) - 4) * u m) := by linarith
        positivity
      linarith)
  intro h
  apply this k
  simp only [val] at h; linear_combination h

/-- the second join has no direction `k u` -/
theorem join2 (hm : 3 ≤ m) (k : ℕ) : val m (aP m (2 * m)) k ≠ val m (bP m (5 * m)) k := by
  have hm2 : 2 ≤ m := by omega
  have h6 := six_u hm2
  have e1 : ((2 * (2 * m) : ℕ) : ℝ) * u m = π - π / 3 := by rw [← h6]; push_cast; ring
  have e4 : ((2 * (5 * m) : ℕ) : ℝ) * u m = -(π / 3) + 2 * π := by rw [← h6]; push_cast; ring
  intro h
  apply no_dir hm2 k
  simp only [val, aP, bP] at h
  rw [e1, e4, cos_pi_sub, sin_pi_sub, cos_add_two_pi, sin_add_two_pi, cos_neg, sin_neg, cos_pi_div_three,
    sin_pi_div_three] at h
  linarith

end Ev26
