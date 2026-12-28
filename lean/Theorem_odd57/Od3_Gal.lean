import Main_Rings
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! `cos (2a u) + cos (2b u) = 1` with `u = π / (6m)`, `m` odd, only for `cos (2a u) = 1/2`.
One Galois conjugation (the exponent `3m+2`, which squares the odd part) replaces the averaging
over the whole Galois group in the paper proof. -/

open Real Polynomial

namespace Od3
open RL
variable {m : ℕ}

theorem pw (hm : 2 ≤ m) (a : ℕ) {μ : ℂ} (hμ : μ = Complex.exp (2 * π * Complex.I / ((6 * m : ℕ) : ℂ))) :
    μ ^ a + μ ^ ((6 * m - 1) * a) = ((2 * cos (a * (2 * u m)) : ℝ) : ℂ) := by
  have h0 : ((6 * m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 6 * m ≠ 0)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have e1 : μ ^ a = Complex.exp ((a * (2 * u m) : ℂ) * Complex.I) := by
    rw [hμ, ← Complex.exp_nat_mul]; congr 1; unfold u; push_cast; field_simp
  have e2 : μ ^ ((6 * m - 1) * a) = Complex.exp (-(a * (2 * u m) : ℂ) * Complex.I) := by
    rw [hμ, ← Complex.exp_nat_mul, ← Complex.exp_periodic.int_mul (-a : ℤ)]
    congr 1; unfold u; push_cast [Nat.cast_sub (by omega : 1 ≤ 6 * m)]; field_simp; ring
  rw [e1, e2]; push_cast; rw [Complex.two_cos]

theorem conj (hm : 2 ≤ m) {t : ℕ} (ht : Nat.Coprime t (6 * m)) {a b : ℕ}
    (h : cos (a * (2 * u m)) + cos (b * (2 * u m)) = 1) :
    cos ((t * a : ℕ) * (2 * u m)) + cos ((t * b : ℕ) * (2 * u m)) = 1 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Complex.exp (2 * π * Complex.I / ((6 * m : ℕ) : ℂ)) := ⟨_, rfl⟩
  have hp : IsPrimitiveRoot μ (6 * m) := by rw [hμ]; exact Complex.isPrimitiveRoot_exp _ (by omega)
  set P : ℤ[X] := X ^ a + X ^ ((6 * m - 1) * a) + (X ^ b + X ^ ((6 * m - 1) * b)) - 2 with hP
  have h1 : aeval μ P = 0 := by
    simp only [hP, map_sub, map_add, map_pow, aeval_X, map_ofNat]
    rw [pw hm a hμ, pw hm b hμ, ← Complex.ofReal_add, ← mul_add, h]; push_cast; ring
  have h2 : minpoly ℤ μ ∣ P := minpoly.isIntegrallyClosed_dvd (hp.isIntegral (by omega)) h1
  rw [hp.minpoly_eq_pow_coprime ht] at h2
  have h3 : aeval (μ ^ t) P = 0 := by
    obtain ⟨Q, hQ⟩ := h2
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  simp only [hP, map_sub, map_add, map_pow, aeval_X, map_ofNat, ← pow_mul] at h3
  rw [show t * ((6 * m - 1) * a) = (6 * m - 1) * (t * a) by ring,
    show t * ((6 * m - 1) * b) = (6 * m - 1) * (t * b) by ring, pw hm _ hμ, pw hm _ hμ] at h3
  have h4 : 2 * cos ((t * a : ℕ) * (2 * u m)) + 2 * cos ((t * b : ℕ) * (2 * u m)) - 2 = 0 := by
    exact_mod_cast h3
  linarith

theorem dbl (hm : 2 ≤ m) (a : ℕ) : cos (((3 * m + 2) * a : ℕ) * (2 * u m)) =
    (-1) ^ a * (2 * cos (a * (2 * u m)) ^ 2 - 1) := by
  have := six_u hm
  rw [← cos_two_mul, ← cos_add_nat_mul_pi]
  congr 1; push_cast; rw [← this]; ring

theorem sum_one (hm : 2 ≤ m) (hodd : m % 2 = 1) {a b : ℕ}
    (h : cos (a * (2 * u m)) + cos (b * (2 * u m)) = 1) : cos (a * (2 * u m)) = 1 / 2 := by
  have hc : Nat.Coprime (3 * m + 2) (6 * m) := by
    have h2 : Nat.Coprime (3 * m + 2) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have h3 : Nat.Coprime (3 * m + 2) (3 * m) := by
      rw [Nat.coprime_self_add_left, Nat.coprime_comm, Nat.coprime_two_right, Nat.odd_iff]; omega
    rw [show 6 * m = 2 * (3 * m) by ring]; exact h2.mul_right h3
  have h1 := conj hm hc h
  have h2 := conj hm hc h1
  rw [dbl hm ((3 * m + 2) * a), dbl hm ((3 * m + 2) * b)] at h2
  rw [dbl hm a, dbl hm b] at h1 h2
  have sg : ∀ c : ℕ, (-1 : ℝ) ^ ((3 * m + 2) * c) = (-1) ^ c := by
    intro c; rw [pow_mul, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
  rw [sg, sg] at h2
  generalize cos (a * (2 * u m)) = x at *
  generalize cos (b * (2 * u m)) = y at *
  obtain rfl : y = 1 - x := by linarith
  rcases neg_one_pow_eq_or ℝ a with ea | ea <;> rcases neg_one_pow_eq_or ℝ b with eb | eb <;>
    rw [ea, eb] at h1 h2
  · exfalso
    have q : x ^ 2 = x + 1 / 4 := by linarith
    have q1 : 2 * x ^ 2 - 1 = 2 * x - 1 / 2 := by linarith
    have q2 : 2 * (1 - x) ^ 2 - 1 = 3 / 2 - 2 * x := by linarith
    rw [q1, q2] at h2
    nlinarith
  · exfalso
    have : x = 3 / 4 := by linarith
    rw [this] at h2; norm_num at h2
  · exfalso
    have : x = 1 / 4 := by linarith
    rw [this] at h2; norm_num at h2
  · nlinarith [sq_nonneg (2 * x - 1)]

end Od3
#print axioms Od3.sum_one
