import Od57_CountB
import Mathlib.Tactic

/-! The joins of `a_i` and `b_{i+30s}`: lines through `(1/2, 0)` that are in no class. -/

open Real Matrix

namespace Od57
open RL OddC Od3
variable {s : ℕ}

theorem lem6u (hs : 1 ≤ s) {z c : ℤ} (z1 : -(120 * s) < z) (z2 : z < 120 * s) (c1 : -(120 * s) < c)
    (c2 : c < 120 * s) (h : 2 * cos (z * u (10 * s)) = cos (c * u (10 * s))) :
    ((c = 30 * s ∨ c = -(30 * s) ∨ c = 90 * s ∨ c = -(90 * s)) ∧
      (z = 30 * s ∨ z = -(30 * s) ∨ z = 90 * s ∨ z = -(90 * s))) ∨
    (c = 0 ∧ (z = 20 * s ∨ z = -(20 * s) ∨ z = 100 * s ∨ z = -(100 * s))) ∨
    ((c = 60 * s ∨ c = -(60 * s)) ∧ (z = 40 * s ∨ z = -(40 * s) ∨ z = 80 * s ∨ z = -(80 * s))) := by
  have hm : 2 ≤ 10 * s := by omega
  have zer : ∀ w : ℤ, -(120 * s) < w → w < 120 * s → cos (w * u (10 * s)) = 0 →
      w = 30 * s ∨ w = -(30 * s) ∨ w = 90 * s ∨ w = -(90 * s) := by
    intro w w1 w2 hw
    have := ceq hm (z := w) (w := (3 * (10 * s) : ℕ)) (by omega) (by omega) (by omega) (by omega)
      (by rw [hw, Int.cast_natCast, c3 hm])
    omega
  rcases lem6 hm h with h0 | h0 | h0
  · left
    exact ⟨zer c c1 c2 h0, zer z z1 z2 (by linarith)⟩
  · right; left
    have a := ceq hm (z := c) (w := 0) (by omega) (by omega) (by omega) (by omega) (by rw [h0]; simp)
    have b := halfval hs z1 z2 (by linarith)
    exact ⟨by omega, b⟩
  · right; right
    have a := ceq hm (z := c) (w := (6 * (10 * s) : ℕ)) (by omega) (by omega) (by omega) (by omega)
      (by rw [h0, Int.cast_natCast, c6 hm])
    have b := ceq hm (z := z) (w := (4 * (10 * s) : ℕ)) (by omega) (by omega) (by omega) (by omega)
      (by rw [Int.cast_natCast, c4 hm]; linarith)
    omega

noncomputable def wv (s i : ℕ) : Fin 3 → ℝ :=
  ![-(aP (10 * s) i).2, (aP (10 * s) i).1 - 1 / 2, -(aP (10 * s) i).2 / 2]

/-- no centre, no shared point -/
def Ok (s i : ℕ) : Prop := i < 60 * s ∧ i ≠ 0 ∧ i ≠ 10 * s ∧ i ≠ 30 * s ∧ i ≠ 50 * s

theorem WW_ok (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : WW s i) : Ok s i := by
  unfold WW at h; unfold Ok; omega

theorem ln_wv (l : ℝ × ℝ) (i : ℕ) : ln l ⬝ᵥ wv s i =
    -(aP (10 * s) i).2 * l.1 + ((aP (10 * s) i).1 - 1 / 2) * l.2 + (aP (10 * s) i).2 / 2 := by
  rw [Transfer.dot3]; simp [ln, wv]; ring

theorem on_self (i : ℕ) : ln (aP (10 * s) i) ⬝ᵥ wv s i = 0 := by rw [ln_wv]; ring
theorem on_mid (i : ℕ) : ln (1 / 2, 0) ⬝ᵥ wv s i = 0 := by rw [ln_wv]; ring
theorem on_h (p : ℝ × ℝ) (i : ℕ) : ln (hP p) ⬝ᵥ wv s i = -(ln p ⬝ᵥ wv s i) := by
  rw [ln_wv, ln_wv]; simp only [hP]; ring

theorem on_a (hs : 1 ≤ s) {i j : ℕ} (hi : Ok s i) (hj : j < 60 * s)
    (h : ln (aP (10 * s) j) ⬝ᵥ wv s i = 0) : j = i := by
  have hm : 2 ≤ 10 * s := by omega
  unfold Ok at hi
  rw [ln_wv] at h
  simp only [aP] at h
  have e1 : ((2 * i : ℕ) : ℝ) * u (10 * s) = ((i + j : ℤ) : ℝ) * u (10 * s) - ((j - i : ℤ) : ℝ) * u (10 * s) := by
    push_cast; ring
  have e2 : ((2 * j : ℕ) : ℝ) * u (10 * s) = ((i + j : ℤ) : ℝ) * u (10 * s) + ((j - i : ℤ) : ℝ) * u (10 * s) := by
    push_cast; ring
  rw [e1, e2, cos_sub, sin_sub, cos_add, sin_add] at h
  have p1 := sin_sq_add_cos_sq (((i + j : ℤ) : ℝ) * u (10 * s))
  have f : sin (((j - i : ℤ) : ℝ) * u (10 * s)) *
      (2 * cos (((j - i : ℤ) : ℝ) * u (10 * s)) - cos (((i + j : ℤ) : ℝ) * u (10 * s))) = 0 := by
    linear_combination h - 2 * sin (((j - i : ℤ) : ℝ) * u (10 * s)) * cos (((j - i : ℤ) : ℝ) * u (10 * s)) * p1
  rcases mul_eq_zero.1 f with f | f
  · have g : cos (((2 * (j - i) : ℤ) : ℝ) * u (10 * s)) = cos (((0 : ℤ) : ℝ) * u (10 * s)) := by
      have := cos_two_mul' (((j - i : ℤ) : ℝ) * u (10 * s))
      have q := sin_sq_add_cos_sq (((j - i : ℤ) : ℝ) * u (10 * s))
      rw [f] at this q
      rw [show ((2 * (j - i) : ℤ) : ℝ) * u (10 * s) = 2 * (((j - i : ℤ) : ℝ) * u (10 * s)) by push_cast; ring, this]
      simp only [Int.cast_zero, zero_mul, cos_zero]; linarith
    have := ceq hm (by omega) (by omega) (by omega) (by omega) g
    omega
  · have := lem6u hs (z := j - i) (c := i + j) (by omega) (by omega) (by omega) (by omega) (by linarith)
    omega

theorem no_class (hs : 1 ≤ s) {i k : ℕ} (hi : Ok s i) (hk : k < 60 * s) :
    wv s i 0 * sin (k * u (10 * s)) - wv s i 1 * cos (k * u (10 * s)) ≠ 0 := by
  intro h
  unfold Ok at hi
  simp only [wv, aP, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have : 2 * cos (((2 * i - k : ℤ) : ℝ) * u (10 * s)) = cos (((k : ℤ) : ℝ) * u (10 * s)) := by
    rw [show ((2 * i - k : ℤ) : ℝ) * u (10 * s) = ((2 * i : ℕ) : ℝ) * u (10 * s) - k * u (10 * s) by push_cast; ring,
      cos_sub, Int.cast_natCast]
    linear_combination -2 * h
  have := lem6u hs (by omega) (by omega) (by omega) (by omega) this
  omega

theorem wv_pt (hs : 1 ≤ s) {i k : ℕ} (hi : Ok s i) (hk : k < 60 * s) (q c : ℝ) :
    wv s i ≠ c • pt (10 * s) k q := by
  intro h
  apply no_class hs hi hk
  rw [h]; simp [pt]; ring
theorem pt_wv (hs : 1 ≤ s) {i k : ℕ} (hi : Ok s i) (hk : k < 60 * s) (q c : ℝ) :
    pt (10 * s) k q ≠ c • wv s i := by
  intro h
  by_cases hc : c = 0
  · rw [hc, zero_smul] at h
    exact (org_ne_pt (m := 10 * s) k q 0).2 (by rw [h, zero_smul])
  · apply wv_pt hs hi hk q c⁻¹
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
theorem wv_org (hs : 1 ≤ s) {i : ℕ} (hi : Ok s i) (c : ℝ) : wv s i ≠ c • org := by
  intro h
  apply no_class hs hi (k := 0) (by omega)
  rw [h]; simp [org]
theorem wv_ne (hs : 1 ≤ s) {i : ℕ} (hi : Ok s i) : wv s i ≠ 0 := by
  intro h; apply wv_org hs hi 0; rw [h, zero_smul]
theorem org_wv (hs : 1 ≤ s) {i : ℕ} (hi : Ok s i) (c : ℝ) : org ≠ c • wv s i := by
  intro h
  by_cases hc : c = 0
  · rw [hc, zero_smul] at h
    have := congrFun h 2; simp [org] at this
  · apply wv_org hs hi c⁻¹
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
theorem wv_wv (hs : 1 ≤ s) {i j : ℕ} (hi : Ok s i) (hj : Ok s j) {c : ℝ} (h : wv s j = c • wv s i) : i = j := by
  apply on_a hs hj hi.1
  rw [h, dotProduct_smul, on_self, smul_zero]

/-- two joins meet only in `(1/2, 0)` -/
theorem two_joins (hs : 1 ≤ s) {i j : ℕ} (hi : Ok s i) (hj : Ok s j) {l : ℝ × ℝ} (hl : l ≠ (1 / 2, 0))
    (h1 : ln l ⬝ᵥ wv s i = 0) (h2 : ln l ⬝ᵥ wv s j = 0) : j = i := by
  apply on_a hs hi hj.1
  rw [ln_wv] at *
  generalize (aP (10 * s) i).1 = x at *
  generalize (aP (10 * s) i).2 = y at *
  generalize (aP (10 * s) j).1 = x' at *
  generalize (aP (10 * s) j).2 = y' at *
  by_contra hne
  apply hl
  have a : (l.1 - 1 / 2) * (-y * x' + (x - 1 / 2) * y' + y / 2) = 0 := by
    linear_combination (x' - 1 / 2) * h1 - (x - 1 / 2) * h2
  have b : l.2 * (-y * x' + (x - 1 / 2) * y' + y / 2) = 0 := by
    linear_combination y' * h1 - y * h2
  exact Prod.ext (by have := (mul_eq_zero.1 a).resolve_right hne; simp only; linarith)
    ((mul_eq_zero.1 b).resolve_right hne)

end Od57
#print axioms Od57.two_joins
#print axioms Od57.wv_wv
