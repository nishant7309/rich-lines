import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The ring `ℤ[2 cos 6°]` for the 676-point set

Elements are integer vectors in the basis `1, c, …, c^7`, where `c = 2 cos (2π/60)` is a root of
`x^8 - 7x^6 + 14x^4 - 8x^2 + 1`. An element that vanishes in `ℝ` vanishes modulo the prime `p`,
because `ζ₆₀` has minimal polynomial `Φ₆₀` over `ℤ` and `Φ₆₀` has a root modulo `p`.
-/

namespace TwentySix
open Polynomial

structure Q8 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
deriving DecidableEq

namespace Q8
def add (x y : Q8) : Q8 :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d, x.e+y.e, x.f+y.f, x.g+y.g, x.h+y.h⟩
def sub (x y : Q8) : Q8 :=
  ⟨x.a-y.a, x.b-y.b, x.c-y.c, x.d-y.d, x.e-y.e, x.f-y.f, x.g-y.g, x.h-y.h⟩
def mul (x y : Q8) : Q8 :=
  let p0 := x.a*y.a
  let p1 := x.a*y.b + x.b*y.a
  let p2 := x.a*y.c + x.b*y.b + x.c*y.a
  let p3 := x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a
  let p4 := x.a*y.e + x.b*y.d + x.c*y.c + x.d*y.b + x.e*y.a
  let p5 := x.a*y.f + x.b*y.e + x.c*y.d + x.d*y.c + x.e*y.b + x.f*y.a
  let p6 := x.a*y.g + x.b*y.f + x.c*y.e + x.d*y.d + x.e*y.c + x.f*y.b + x.g*y.a
  let p7 := x.a*y.h + x.b*y.g + x.c*y.f + x.d*y.e + x.e*y.d + x.f*y.c + x.g*y.b + x.h*y.a
  let p8 := x.b*y.h + x.c*y.g + x.d*y.f + x.e*y.e + x.f*y.d + x.g*y.c + x.h*y.b
  let p9 := x.c*y.h + x.d*y.g + x.e*y.f + x.f*y.e + x.g*y.d + x.h*y.c
  let p10 := x.d*y.h + x.e*y.g + x.f*y.f + x.g*y.e + x.h*y.d
  let p11 := x.e*y.h + x.f*y.g + x.g*y.f + x.h*y.e
  let p12 := x.f*y.h + x.g*y.g + x.h*y.f
  let p13 := x.g*y.h + x.h*y.g
  let p14 := x.h*y.h
  let q12 := p12 + 7*p14
  let q11 := p11 + 7*p13
  let q10 := p10 + 7*q12 - 14*p14
  let q9 := p9 + 7*q11 - 14*p13
  let q8 := p8 + 7*q10 - 14*q12 + 8*p14
  ⟨p0 - q8, p1 - q9, p2 + 8*q8 - q10, p3 + 8*q9 - q11, p4 - 14*q8 + 8*q10 - q12,
   p5 - 14*q9 + 8*q11 - p13, p6 + 7*q8 - 14*q10 + 8*q12 - p14, p7 + 7*q9 - 14*q11 + 8*p13⟩
end Q8

/-- The value of an element at `t`. -/
def ev {K : Type*} [CommRing K] (t : K) (x : Q8) : K :=
  x.a + x.b*t + x.c*t^2 + x.d*t^3 + x.e*t^4 + x.f*t^5 + x.g*t^6 + x.h*t^7

section
variable {K : Type*} [CommRing K] {t : K}
lemma ev_add (x y : Q8) : ev t (x.add y) = ev t x + ev t y := by
  simp only [ev, Q8.add]; push_cast; ring
lemma ev_sub (x y : Q8) : ev t (x.sub y) = ev t x - ev t y := by
  simp only [ev, Q8.sub]; push_cast; ring

lemma ev_mul (ht : t^8 - 7*t^6 + 14*t^4 - 8*t^2 + 1 = 0) (x y : Q8) :
    ev t (x.mul y) = ev t x * ev t y := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := y
  simp only [ev, Q8.mul]
  push_cast
  generalize (x0:K) = x0, (x1:K) = x1, (x2:K) = x2, (x3:K) = x3, (x4:K) = x4, (x5:K) = x5,
    (x6:K) = x6, (x7:K) = x7, (y0:K) = y0, (y1:K) = y1, (y2:K) = y2, (y3:K) = y3, (y4:K) = y4,
    (y5:K) = y5, (y6:K) = y6, (y7:K) = y7
  linear_combination (
    -(x7*y7)*t^6 - (x6*y7 + x7*y6)*t^5 - (x5*y7 + x6*y6 + x7*y5 + 7*(x7*y7))*t^4
    - (x4*y7 + x5*y6 + x6*y5 + x7*y4 + 7*(x6*y7 + x7*y6))*t^3
    - (x3*y7 + x4*y6 + x5*y5 + x6*y4 + x7*y3 + 7*(x5*y7 + x6*y6 + x7*y5 + 7*(x7*y7))
        - 14*(x7*y7))*t^2
    - (x2*y7 + x3*y6 + x4*y5 + x5*y4 + x6*y3 + x7*y2
        + 7*(x4*y7 + x5*y6 + x6*y5 + x7*y4 + 7*(x6*y7 + x7*y6)) - 14*(x6*y7 + x7*y6))*t
    - (x1*y7 + x2*y6 + x3*y5 + x4*y4 + x5*y3 + x6*y2 + x7*y1
        + 7*(x3*y7 + x4*y6 + x5*y5 + x6*y4 + x7*y3 + 7*(x5*y7 + x6*y6 + x7*y5 + 7*(x7*y7))
          - 14*(x7*y7))
        - 14*(x5*y7 + x6*y6 + x7*y5 + 7*(x7*y7)) + 8*(x7*y7))) * ht
end

/-! ### The real number `c` and the residue `cz` -/

/-- `2 cos 6°`. -/
noncomputable def cr : ℝ := 2 * Real.cos (2 * Real.pi / 60)

noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (60:ℕ))
lemma ζ_prim : IsPrimitiveRoot ζ 60 := Complex.isPrimitiveRoot_exp 60 (by norm_num)
lemma ζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _

lemma cr_eq : (cr : ℂ) = ζ + ζ⁻¹ := by
  rw [cr, ζ, ← Complex.exp_neg]
  push_cast
  rw [Complex.cos]
  have h1 : (2 * (Real.pi:ℂ) / 60) * Complex.I = 2 * Real.pi * Complex.I / 60 := by ring
  have h2 : -(2 * (Real.pi:ℂ) / 60) * Complex.I = -(2 * Real.pi * Complex.I / 60) := by ring
  rw [h1, h2]; ring

lemma ζ_pow_ne {k : ℕ} (h0 : 0 < k) (hk : k < 60) : ζ^k ≠ 1 :=
  ζ_prim.pow_ne_one_of_pos_of_lt h0.ne' hk

lemma ζ_phi : ζ^16 + ζ^14 - ζ^10 - ζ^8 - ζ^6 + ζ^2 + 1 = 0 := by
  have h60 : ζ^60 = 1 := ζ_prim.pow_eq_one
  have h30 : ζ^30 + 1 = 0 := by
    have : (ζ^30 - 1) * (ζ^30 + 1) = 0 := by linear_combination h60
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (ζ_pow_ne (by norm_num) (by norm_num)))
  have h10 : ζ^10 + 1 ≠ 0 := by
    intro h
    exact ζ_pow_ne (k := 20) (by norm_num) (by norm_num) (by linear_combination (ζ^10 - 1) * h)
  have h4 : ζ^4 - ζ^2 + 1 ≠ 0 := by
    intro h
    exact ζ_pow_ne (k := 12) (by norm_num) (by norm_num)
      (by linear_combination (ζ^6 - 1) * (ζ^2 + 1) * h)
  have h20 : ζ^20 - ζ^10 + 1 = 0 := by
    have : (ζ^10 + 1) * (ζ^20 - ζ^10 + 1) = 0 := by linear_combination h30
    exact (mul_eq_zero.mp this).resolve_left h10
  have : (ζ^4 - ζ^2 + 1) * (ζ^16 + ζ^14 - ζ^10 - ζ^8 - ζ^6 + ζ^2 + 1) = 0 := by
    linear_combination h20
  exact (mul_eq_zero.mp this).resolve_left h4

lemma cr_root : cr^8 - 7*cr^6 + 14*cr^4 - 8*cr^2 + 1 = 0 := by
  have h : (cr:ℂ)^8 - 7*(cr:ℂ)^6 + 14*(cr:ℂ)^4 - 8*(cr:ℂ)^2 + 1 = 0 := by
    rw [cr_eq]
    have h0 := ζ_ne
    have : ζ^8 * ((ζ + ζ⁻¹)^8 - 7*(ζ + ζ⁻¹)^6 + 14*(ζ + ζ⁻¹)^4 - 8*(ζ + ζ⁻¹)^2 + 1) = 0 := by
      rw [← ζ_phi]; field_simp; ring
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)
  exact_mod_cast h

/-- The modulus, a primitive 60th root of unity `w` modulo it, and `cz = w + 1/w`. -/
abbrev p : ℕ := 1048681
def w : ZMod p := 144501
def cz : ZMod p := 38008

instance : Fact p.Prime := ⟨by norm_num⟩

lemma w_prim : IsPrimitiveRoot w 60 := by
  refine IsPrimitiveRoot.mk_of_lt w (by norm_num) (by decide +kernel) ?_
  have : ∀ l < 60, 0 < l → w^l ≠ 1 := by decide +kernel
  exact fun l h1 h2 => this l h2 h1

lemma cz_root : cz^8 - 7*cz^6 + 14*cz^4 - 8*cz^2 + 1 = 0 := by decide +kernel
lemma cz_eq : cz * w = w^2 + 1 := by decide +kernel
lemma w_ne : w ≠ 0 := by decide +kernel

/-- `t^7 * ev (t + 1/t) x` as a polynomial in `t`. -/
noncomputable def lift (x : Q8) : ℤ[X] :=
  C x.a * X^7 + C x.b * ((X^2+1) * X^6) + C x.c * ((X^2+1)^2 * X^5) + C x.d * ((X^2+1)^3 * X^4)
  + C x.e * ((X^2+1)^4 * X^3) + C x.f * ((X^2+1)^5 * X^2) + C x.g * ((X^2+1)^6 * X)
  + C x.h * (X^2+1)^7

lemma lift_eval {K : Type*} [CommRing K] {t s : K} (h : s * t = t^2 + 1) (x : Q8) :
    aeval t (lift x) = t^7 * ev s x := by
  simp only [lift, map_add, map_mul, map_pow, aeval_X, map_one, ← h, ev,
    eq_intCast, map_intCast]
  ring

/-- What vanishes in `ℝ` vanishes modulo `p`. -/
theorem ev_zero {x : Q8} (h : ev cr x = 0) : ev cz x = 0 := by
  have h1 : aeval ζ (lift x) = 0 := by
    rw [lift_eval (s := (cr:ℂ)) (by rw [cr_eq]; have := ζ_ne; field_simp)]
    have : ev (cr:ℂ) x = ((ev cr x : ℝ) : ℂ) := by simp only [ev]; push_cast; ring
    rw [this, h]; simp
  have h2 : cyclotomic 60 ℤ ∣ lift x := by
    rw [cyclotomic_eq_minpoly ζ_prim (by norm_num)]
    exact minpoly.isIntegrallyClosed_dvd (ζ_prim.isIntegral (by norm_num)) h1
  have h3 : aeval w (cyclotomic 60 ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact w_prim.isRoot_cyclotomic (by norm_num)
  obtain ⟨q, hq⟩ := h2
  have h4 : w^7 * ev cz x = 0 := by
    rw [← lift_eval cz_eq, hq, map_mul, h3, zero_mul]
  exact (mul_eq_zero.mp h4).resolve_left (pow_ne_zero _ w_ne)

end TwentySix
