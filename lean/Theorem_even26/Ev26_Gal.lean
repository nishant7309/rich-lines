import Od3_Trig
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

/-! `cos (j u) = -2 cos (k u)` with `u = π / (6m)`, `m` odd, `j ≡ k (mod 2)` only for `cos (k u) = 0, ± 1/2`.
One Galois conjugation (exponent `3m+2`) replaces the "all conjugates" argument. And Niven's theorem for
the join of `a (2m)` and `b (5m)`. -/

open Real Polynomial

namespace Ev26
open RL
variable {m : ℕ}

theorem pw (hm : 2 ≤ m) (a : ℕ) {μ : ℂ} (hμ : μ = Complex.exp (2 * π * Complex.I / ((12 * m : ℕ) : ℂ))) :
    μ ^ a + μ ^ ((12 * m - 1) * a) = ((2 * cos (a * u m) : ℝ) : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have e1 : μ ^ a = Complex.exp ((a * u m : ℂ) * Complex.I) := by
    rw [hμ, ← Complex.exp_nat_mul]; congr 1; unfold u; push_cast; field_simp; ring
  have e2 : μ ^ ((12 * m - 1) * a) = Complex.exp (-(a * u m : ℂ) * Complex.I) := by
    rw [hμ, ← Complex.exp_nat_mul, ← Complex.exp_periodic.int_mul (-a : ℤ)]
    congr 1; unfold u; push_cast [Nat.cast_sub (by omega : 1 ≤ 12 * m)]; field_simp; ring
  rw [e1, e2]; push_cast; rw [Complex.two_cos]

theorem conj (hm : 2 ≤ m) {t : ℕ} (ht : Nat.Coprime t (12 * m)) {a b : ℕ}
    (h : cos (a * u m) + 2 * cos (b * u m) = 0) :
    cos ((t * a : ℕ) * u m) + 2 * cos ((t * b : ℕ) * u m) = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Complex.exp (2 * π * Complex.I / ((12 * m : ℕ) : ℂ)) := ⟨_, rfl⟩
  have hp : IsPrimitiveRoot μ (12 * m) := by rw [hμ]; exact Complex.isPrimitiveRoot_exp _ (by omega)
  set P : ℤ[X] := X ^ a + X ^ ((12 * m - 1) * a) + 2 * (X ^ b + X ^ ((12 * m - 1) * b)) with hP
  have h1 : aeval μ P = 0 := by
    simp only [hP, map_mul, map_add, map_pow, aeval_X, map_ofNat]
    rw [pw hm a hμ, pw hm b hμ, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show 2 * cos (a * u m) + 2 * (2 * cos (b * u m)) = 0 by linarith]; simp
  have h2 : minpoly ℤ μ ∣ P := minpoly.isIntegrallyClosed_dvd (hp.isIntegral (by omega)) h1
  rw [hp.minpoly_eq_pow_coprime ht] at h2
  have h3 : aeval (μ ^ t) P = 0 := by
    obtain ⟨Q, hQ⟩ := h2
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  simp only [hP, map_mul, map_add, map_pow, aeval_X, map_ofNat, ← pow_mul] at h3
  rw [show t * ((12 * m - 1) * a) = (12 * m - 1) * (t * a) by ring,
    show t * ((12 * m - 1) * b) = (12 * m - 1) * (t * b) by ring, pw hm _ hμ, pw hm _ hμ] at h3
  have h4 : 2 * cos ((t * a : ℕ) * u m) + 2 * (2 * cos ((t * b : ℕ) * u m)) = 0 := by
    exact_mod_cast h3
  linarith

theorem dblsq (hm : 2 ≤ m) (a : ℕ) : cos (((3 * m + 2) * a : ℕ) * u m) ^ 2 =
    (1 + (-1) ^ a * (2 * (2 * cos (a * u m) ^ 2 - 1) ^ 2 - 1)) / 2 := by
  have := six_u hm
  have e : 2 * (((3 * m + 2) * a : ℕ) * u m) = 2 * (2 * (a * u m)) + a * π := by
    push_cast; rw [← this]; ring
  have := cos_two_mul (((3 * m + 2) * a : ℕ) * u m)
  rw [e, cos_add_nat_mul_pi, cos_two_mul, cos_two_mul] at this
  linarith

theorem no_refl (hm : 2 ≤ m) (hodd : m % 2 = 1) {j k : ℕ} (hjk : j % 2 = k % 2)
    (h : cos (j * u m) = -(2 * cos (k * u m))) : cos (k * u m) = 0 ∨ cos (k * u m) ^ 2 = 1 / 4 := by
  have hc : Nat.Coprime (3 * m + 2) (12 * m) := by
    have h2 : Nat.Coprime (3 * m + 2) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have h3 : Nat.Coprime (3 * m + 2) (3 * m) := by
      rw [Nat.coprime_self_add_left, Nat.coprime_comm, Nat.coprime_two_right, Nat.odd_iff]; omega
    rw [show 12 * m = 2 * (2 * (3 * m)) by ring]; exact h2.mul_right (h2.mul_right h3)
  have h1 := conj hm hc (a := j) (b := k) (by linarith)
  have h2 : cos (((3 * m + 2) * j : ℕ) * u m) ^ 2 = 4 * cos (((3 * m + 2) * k : ℕ) * u m) ^ 2 := by
    rw [show cos (((3 * m + 2) * j : ℕ) * u m) = -(2 * cos (((3 * m + 2) * k : ℕ) * u m)) by linarith]; ring
  rw [dblsq hm, dblsq hm, h] at h2
  have hp : (-1 : ℝ) ^ j = (-1) ^ k := by
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [(Nat.even_iff.2 e).neg_one_pow, (Nat.even_iff.2 (hjk.trans e)).neg_one_pow]
    · rw [(Nat.odd_iff.2 e).neg_one_pow, (Nat.odd_iff.2 (hjk.trans e)).neg_one_pow]
  rw [hp] at h2
  generalize cos (k * u m) = y at *
  rcases neg_one_pow_eq_or ℝ k with e | e <;> rw [e] at h2
  · right
    have : (y ^ 2 - 1 / 4) * (4 * y ^ 2 + 1) = 0 := by linear_combination h2 / 12
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith [sq_nonneg y]
  · left
    have : y ^ 2 * y ^ 2 = 0 := by linear_combination -h2 / 48
    simpa using this

/-- The line through `(-1/2, √3/2)` and `(3/2, -√3/2)` has no direction `k u`. -/
theorem no_dir (hm : 2 ≤ m) (k : ℕ) : 2 * cos (k * u m) ≠ √3 * sin (k * u m) := by
  intro h
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h1 : 4 * cos (k * u m) ^ 2 = 3 * sin (k * u m) ^ 2 := by
    linear_combination (2 * cos (k * u m) + √3 * sin (k * u m)) * h + sin (k * u m) ^ 2 * h3
  have h2 : cos (2 * (k * u m)) = -1 / 7 := by
    rw [cos_two_mul]; have := sin_sq_add_cos_sq (k * u m); linarith
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have := niven (θ := 2 * (k * u m)) ⟨k / (3 * m), by unfold u; push_cast; field_simp; ring⟩
    ⟨-1 / 7, by rw [h2]; push_cast; ring⟩
  rw [h2] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  norm_num at this

/-- If a linear form in `(cos, sin)` changes sign between two neighbours, it vanishes at no multiple of `u`. -/
theorem no_zero (hm : 2 ≤ m) {p q : ℝ} {a : ℕ}
    (h : (p * cos (a * u m) + q * sin (a * u m)) * (p * cos ((a + 1 : ℕ) * u m) + q * sin ((a + 1 : ℕ) * u m)) < 0)
    (k : ℕ) : p * cos (k * u m) + q * sin (k * u m) ≠ 0 := by
  intro h0
  have hu := u_pos hm
  have h6 := six_u hm
  -- `f (a) = κ sin ((a - k) u)`
  set κ := q * cos (k * u m) - p * sin (k * u m) with hκ
  have key : ∀ x : ℝ, p * cos (x * u m) + q * sin (x * u m) = κ * sin ((x - k) * u m) := by
    intro x
    rw [show (x - k) * u m = x * u m - k * u m by ring, sin_sub, hκ]
    have := sin_sq_add_cos_sq (k * u m)
    linear_combination (cos (x * u m) * cos (k * u m) + sin (x * u m) * sin (k * u m)) * h0
      - (p * cos (x * u m) + q * sin (x * u m)) * this
  rw [key, key] at h
  have h1 : sin (((a : ℝ) - k) * u m) * sin (((a + 1 : ℕ) - (k : ℝ)) * u m) < 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg (sq_nonneg κ) hc]
  -- reduce modulo `6m`
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = a - k := ⟨_, rfl⟩
  have hN : (0 : ℤ) < 6 * m := by omega
  have r0 := Int.emod_nonneg z hN.ne'
  have r1 := Int.emod_lt_of_pos z hN
  have r2 := Int.emod_add_mul_ediv z (6 * m)
  generalize z % (6 * m) = r at r0 r1 r2
  generalize z / (6 * m) = w at r2
  have e1 : ((a : ℝ) - k) * u m = r * u m + w * π := by
    have : (a : ℝ) - k = r + 6 * m * w := by exact_mod_cast (by rw [r2, hz] : (a : ℤ) - k = r + 6 * m * w)
    rw [this, ← h6]; ring
  have e2 : (((a + 1 : ℕ) : ℝ) - k) * u m = (r + 1) * u m + w * π := by
    push_cast; rw [show (a : ℝ) + 1 - k = (a - k) + 1 by ring, add_mul, e1]; ring
  rw [e1, e2, sin_add_int_mul_pi, sin_add_int_mul_pi] at h1
  have q0 : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have q1 : (r : ℝ) + 1 ≤ 6 * m := by exact_mod_cast r1
  have s1 : 0 ≤ sin (r * u m) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [← h6]; nlinarith)
  have s2 : 0 ≤ sin ((r + 1) * u m) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [← h6]; nlinarith)
  have : ((-1 : ℝ) ^ w) * ((-1 : ℝ) ^ w) = 1 := by
    rw [← mul_zpow]; norm_num
  have : 0 ≤ (((-1 : ℝ) ^ w) * ((-1 : ℝ) ^ w)) * (sin (r * u m) * sin ((r + 1) * u m)) := by
    rw [this, one_mul]; exact mul_nonneg s1 s2
  nlinarith

end Ev26
