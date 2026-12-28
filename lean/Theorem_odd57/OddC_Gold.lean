import Main_Rings
import Mathlib.NumberTheory.Real.Irrational

/-! Theorem 1.3(c): the golden ratio facts. `p = 1/φ = 2 cos 72°`.
The field automorphism `√5 ↦ -√5` is replaced by a recurrence for pairs of integers. -/

open Real

namespace OddC

/-- `1/φ`. -/
noncomputable def p : ℝ := (√5 - 1) / 2

theorem s5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem p_sq : p ^ 2 = 1 - p := by unfold p; linear_combination s5 / 4
theorem p_pos : 0 < p := by
  have : (1:ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  unfold p; linarith
theorem p_lt : p < 1 := by nlinarith [p_sq, p_pos]
theorem p_gt : 1 / 2 < p := by nlinarith [p_sq, p_pos]
theorem p_irr : Irrational p := by
  have h : Irrational √5 := by
    have := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
    exact_mod_cast this
  rintro ⟨q, hq⟩
  apply h
  refine ⟨2 * q + 1, ?_⟩
  push_cast; rw [hq]; unfold p; ring

theorem int_part {a b : ℤ} (h : (a:ℝ) + b * p = 2) : (a:ℝ) = 2 ∧ (b:ℝ) = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; simp [h]
  · exfalso
    apply p_irr
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    refine ⟨(2 - a) / b, ?_⟩
    push_cast; rw [div_eq_iff hb']; linarith

/-- If `2 cos θ = a + b/φ` with integers `a, b` and the conjugate `a - b φ` exceeds `2`, then no
multiple of `θ` is a multiple of `2 π`. -/
theorem no_period {θ : ℝ} {a b : ℤ} (h : 2 * cos θ = a + b * p) (hc : 2 < a - b * (1 + p)) (n : ℕ) :
    cos ((n + 1 : ℕ) * θ) ≠ 1 := by
  have key : ∀ n : ℕ, ∃ c d c' d' : ℤ, 2 * cos (n * θ) = c + d * p ∧
      2 * cos ((n + 1 : ℕ) * θ) = c' + d' * p ∧
      2 ≤ (c:ℝ) - d * (1 + p) ∧ (c:ℝ) - d * (1 + p) < c' - d' * (1 + p) := by
    intro n
    induction n with
    | zero => exact ⟨2, 0, a, b, by simp, by simpa using h, by simp, by simpa using hc⟩
    | succ n ih =>
      obtain ⟨c, d, c', d', h1, h2, h3, h4⟩ := ih
      refine ⟨c', d', a * c' + b * d' - c, a * d' + b * c' - b * d' - d, h2, ?_, by linarith, ?_⟩
      · have e : cos ((n + 1 + 1 : ℕ) * θ) = 2 * cos θ * cos ((n + 1 : ℕ) * θ) - cos (n * θ) := by
          have e1 : ((n + 1 + 1 : ℕ):ℝ) * θ = (n + 1 : ℕ) * θ + θ := by push_cast; ring
          have e2 : ((n : ℕ):ℝ) * θ = (n + 1 : ℕ) * θ - θ := by push_cast; ring
          rw [e1, e2, cos_add, cos_sub]; ring
        rw [e]
        generalize cos ((n + 1 : ℕ) * θ) = X at h2 ⊢
        push_cast
        linear_combination (2 * X) * h + (a + b * p) * h2 - h1 + (b * d' : ℝ) * p_sq
      · have e : ((a * c' + b * d' - c : ℤ):ℝ) - ((a * d' + b * c' - b * d' - d : ℤ):ℝ) * (1 + p) =
            (a - b * (1 + p)) * (c' - d' * (1 + p)) - (c - d * (1 + p)) := by
          push_cast; linear_combination (-(b * d') : ℝ) * p_sq
        rw [e]
        nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0:ℝ) < c' - d' * (1 + p))]
  intro h1
  obtain ⟨c, d, c', d', -, h2, h3, h4⟩ := key n
  rw [h1, mul_one] at h2
  obtain ⟨h5, h6⟩ := int_part h2.symm
  rw [h5, h6] at h4
  linarith

open RL
variable {m : ℕ}

theorem sq_ne (hm : 2 ≤ m) (j : ℕ) {a b : ℤ} (h : 4 * cos (j * u m) ^ 2 - 2 = a + b * p)
    (hc : 2 < a - b * (1 + p)) : False := by
  apply no_period (θ := 2 * (j * u m)) (a := a) (b := b) (by rw [cos_two_mul]; linarith) hc (6 * m - 1)
  have e : ((6 * m - 1 + 1 : ℕ):ℝ) * (2 * (j * u m)) = j * (2 * π) := by
    rw [Nat.sub_add_cancel (by omega), ← six_u hm]; push_cast; ring
  rw [e, cos_nat_mul_two_pi]

theorem cos_m (hm : 2 ≤ m) : cos (m * u m) ^ 2 = 3 / 4 := by
  have : (m:ℝ) * u m = π / 6 := by have := six_u hm; linarith
  rw [this, cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Fact 1: no `q_g` is on an inner line. -/
theorem fact1 (hm : 2 ≤ m) (j : ℕ) : cos (j * u m) ^ 2 ≠ (p * cos (m * u m)) ^ 2 := by
  intro h
  rw [mul_pow, cos_m hm, p_sq] at h
  exact sq_ne hm j (a := 1) (b := -3) (by rw [h]; push_cast; ring) (by push_cast; linarith [p_pos])

/-- Fact 2: no outer foot is on an inner line. -/
theorem fact2 (hm : 2 ≤ m) (j : ℕ) : cos (j * u m) ^ 2 ≠ p ^ 2 := by
  intro h
  rw [p_sq] at h
  exact sq_ne hm j (a := 2) (b := -4) (by rw [h]; push_cast; ring) (by push_cast; linarith [p_pos])

section shared
variable {s : ℕ}

theorem cos36 : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
theorem cos72 : cos (2 * (π / 5)) = p * (1 / 2) := by
  rw [cos_two_mul, cos36]; unfold p; linear_combination s5 / 8

theorem su (hs : 1 ≤ s) : (s:ℝ) * u (5 * s) = π / 30 := by
  have := six_u (m := 5 * s) (by omega); push_cast at this; linarith

theorem sh1 (hs : 1 ≤ s) : cos ((9 * s : ℕ) * u (5 * s)) = p * cos ((3 * s : ℕ) * u (5 * s)) := by
  have h := su hs
  have e1 : ((9 * s : ℕ):ℝ) * u (5 * s) = 3 * (π / 10) := by push_cast; linarith
  have e2 : ((3 * s : ℕ):ℝ) * u (5 * s) = π / 10 := by push_cast; linarith
  rw [e1, e2, cos_three_mul]
  have h2 := cos_two_mul (π / 10)
  rw [show 2 * (π / 10) = π / 5 by ring, cos36] at h2
  unfold p; linear_combination (-2 * cos (π / 10)) * h2
theorem sh2 (hs : 1 ≤ s) : cos ((10 * s : ℕ) * u (5 * s)) = p * cos ((6 * s : ℕ) * u (5 * s)) := by
  have h := su hs
  have e1 : ((10 * s : ℕ):ℝ) * u (5 * s) = π / 3 := by push_cast; linarith
  have e2 : ((6 * s : ℕ):ℝ) * u (5 * s) = π / 5 := by push_cast; linarith
  rw [e1, e2, cos36, cos_pi_div_three]; unfold p; linear_combination -s5 / 8
theorem sh3 (hs : 1 ≤ s) : cos ((12 * s : ℕ) * u (5 * s)) = p * cos ((10 * s : ℕ) * u (5 * s)) := by
  have h := su hs
  have e1 : ((12 * s : ℕ):ℝ) * u (5 * s) = 2 * (π / 5) := by push_cast; linarith
  have e2 : ((10 * s : ℕ):ℝ) * u (5 * s) = π / 3 := by push_cast; linarith
  rw [e1, e2, cos72, cos_pi_div_three]
/-- the same on the opposite side -/
theorem sh_neg (hs : 1 ≤ s) {i j i' j' : ℕ} (h : cos (i * u (5 * s)) = p * cos (j * u (5 * s)))
    (hi : i' + i = 6 * (5 * s)) (hj : j' + j = 6 * (5 * s)) :
    cos (i' * u (5 * s)) = p * cos (j' * u (5 * s)) := by
  rw [cos_refl (by omega) hi, cos_refl (by omega) hj, h]; ring
end shared

end OddC
