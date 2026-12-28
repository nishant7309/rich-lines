import Main_Rings
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! Three-term relations between cosines of rational angles, by single Galois conjugations. -/

open Real Polynomial

namespace Od57

noncomputable def th (M : ℕ) : ℝ := 2 * π / M

theorem th_mul {M : ℕ} (hM : 0 < M) : (M : ℝ) * th M = 2 * π := by
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold th; field_simp

theorem pw {M : ℕ} (hM : 0 < M) (a : ℕ) {μ : ℂ} (hμ : μ = Complex.exp (2 * π * Complex.I / (M : ℂ))) :
    μ ^ a + μ ^ ((M - 1) * a) = ((2 * cos (a * th M) : ℝ) : ℂ) := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have e1 : μ ^ a = Complex.exp ((a * th M : ℂ) * Complex.I) := by
    rw [hμ, ← Complex.exp_nat_mul]; congr 1; unfold th; push_cast; field_simp
  have e2 : μ ^ ((M - 1) * a) = Complex.exp (-(a * th M : ℂ) * Complex.I) := by
    rw [hμ, ← Complex.exp_nat_mul, ← Complex.exp_periodic.int_mul (-a : ℤ)]
    congr 1; unfold th; push_cast [Nat.cast_sub (by omega : 1 ≤ M)]; field_simp; ring
  rw [e1, e2]; push_cast; rw [Complex.two_cos]

/-- Galois conjugation of `cos + cos = cos`. -/
theorem conj {M : ℕ} (hM : 0 < M) {t : ℕ} (ht : Nat.Coprime t M) {a b c : ℕ}
    (h : cos (a * th M) + cos (b * th M) = cos (c * th M)) :
    cos ((t * a : ℕ) * th M) + cos ((t * b : ℕ) * th M) = cos ((t * c : ℕ) * th M) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Complex.exp (2 * π * Complex.I / (M : ℂ)) := ⟨_, rfl⟩
  have hp : IsPrimitiveRoot μ M := by rw [hμ]; exact Complex.isPrimitiveRoot_exp _ (by omega)
  set P : ℤ[X] := X ^ a + X ^ ((M - 1) * a) + (X ^ b + X ^ ((M - 1) * b)) -
    (X ^ c + X ^ ((M - 1) * c)) with hP
  have h1 : aeval μ P = 0 := by
    simp only [hP, map_sub, map_add, map_pow, aeval_X]
    rw [pw hM a hμ, pw hM b hμ, pw hM c hμ, ← h]; push_cast; ring
  have h2 : minpoly ℤ μ ∣ P := minpoly.isIntegrallyClosed_dvd (hp.isIntegral hM) h1
  rw [hp.minpoly_eq_pow_coprime ht] at h2
  have h3 : aeval (μ ^ t) P = 0 := by
    obtain ⟨Q, hQ⟩ := h2
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  simp only [hP, map_sub, map_add, map_pow, aeval_X, ← pow_mul] at h3
  rw [show t * ((M - 1) * a) = (M - 1) * (t * a) by ring,
    show t * ((M - 1) * b) = (M - 1) * (t * b) by ring,
    show t * ((M - 1) * c) = (M - 1) * (t * c) by ring, pw hM _ hμ, pw hM _ hμ, pw hM _ hμ] at h3
  have h4 : 2 * cos ((t * a : ℕ) * th M) + 2 * cos ((t * b : ℕ) * th M) -
      2 * cos ((t * c : ℕ) * th M) = 0 := by exact_mod_cast h3
  linarith

/-- `t = 1 + M/2` -/
theorem half {q : ℕ} (hq : 0 < q) (a : ℕ) :
    cos (((q + 1) * a : ℕ) * th (2 * q)) = (-1) ^ a * cos (a * th (2 * q)) := by
  have := th_mul (M := 2 * q) (by omega)
  rw [← cos_add_nat_mul_pi]; congr 1; push_cast at this ⊢; linear_combination (a / 2 : ℝ) * this

/-- `t = 2 + M/2` -/
theorem dbl {q : ℕ} (hq : 0 < q) (a : ℕ) :
    cos (((q + 2) * a : ℕ) * th (2 * q)) = (-1) ^ a * (2 * cos (a * th (2 * q)) ^ 2 - 1) := by
  have := th_mul (M := 2 * q) (by omega)
  rw [← cos_two_mul, ← cos_add_nat_mul_pi]
  congr 1; push_cast at this ⊢; linear_combination (a / 2 : ℝ) * this

theorem quarter_aux {a : ℕ} (ha : a % 2 = 1) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    ∀ x : ℝ, cos (x + a * (π / 2)) = e * sin x := by
  have : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases this with h | h
  · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
    have : (a : ℝ) = 4 * (a / 4 : ℕ) + 1 := by exact_mod_cast (by omega : a = 4 * (a / 4) + 1)
    rw [this, show x + (4 * ((a / 4 : ℕ) : ℝ) + 1) * (π / 2) = x + π / 2 + (a / 4 : ℕ) * (2 * π) by ring,
      cos_add_nat_mul_two_pi, cos_add_pi_div_two]; ring
  · refine ⟨1, Or.inl rfl, fun x => ?_⟩
    have : (a : ℝ) = 4 * (a / 4 : ℕ) + 3 := by exact_mod_cast (by omega : a = 4 * (a / 4) + 3)
    rw [this, show x + (4 * ((a / 4 : ℕ) : ℝ) + 3) * (π / 2) = x + π / 2 + π + (a / 4 : ℕ) * (2 * π) by ring,
      cos_add_nat_mul_two_pi, cos_add_pi, cos_add_pi_div_two]; ring

/-- `t = 1 + M/4` -/
theorem quarter {q : ℕ} (hq : 0 < q) {a : ℕ} (ha : a % 2 = 1) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    cos (((q + 1) * a : ℕ) * th (4 * q)) = e * sin (a * th (4 * q)) := by
  obtain ⟨e, he, h⟩ := quarter_aux ha
  refine ⟨e, he, ?_⟩
  have := th_mul (M := 4 * q) (by omega)
  rw [← h]; congr 1; push_cast at this ⊢; linear_combination (a / 4 : ℝ) * this

/-- `t = 2 + M/4` -/
theorem quarter2 {q : ℕ} (hq : 0 < q) {a : ℕ} (ha : a % 2 = 1) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    cos (((q + 2) * a : ℕ) * th (4 * q)) = e * sin (2 * (a * th (4 * q))) := by
  obtain ⟨e, he, h⟩ := quarter_aux ha
  refine ⟨e, he, ?_⟩
  have := th_mul (M := 4 * q) (by omega)
  rw [← h]; congr 1; push_cast at this ⊢; linear_combination (a / 4 : ℝ) * this

theorem halve {q a : ℕ} (hq : 0 < q) (ha : a % 2 = 0) :
    cos (a * th (2 * q)) = cos ((a / 2 : ℕ) * th q) := by
  have : (a : ℝ) = 2 * (a / 2 : ℕ) := by exact_mod_cast (by omega : a = 2 * (a / 2))
  have h0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  conv_lhs => rw [this]
  congr 1; unfold th; push_cast; field_simp

theorem cop4 {q : ℕ} (h : q % 2 = 0) : Nat.Coprime (q + 1) (4 * q) := by
  have h2 : Nat.Coprime (q + 1) 2 := by rw [Nat.coprime_two_right, Nat.odd_iff]; omega
  rw [show 4 * q = 2 * (2 * q) by ring]
  exact h2.mul_right (h2.mul_right (by simp))
theorem cop2 {q : ℕ} (h : q % 2 = 0) : Nat.Coprime (q + 1) (2 * q) := by
  have h2 : Nat.Coprime (q + 1) 2 := by rw [Nat.coprime_two_right, Nat.odd_iff]; omega
  exact h2.mul_right (by simp)
theorem copq {q : ℕ} (h : q % 2 = 1) : Nat.Coprime (q + 2) q := by
  rw [Nat.coprime_self_add_left, Nat.coprime_comm, Nat.coprime_two_right, Nat.odd_iff]; omega
theorem cop2' {q : ℕ} (h : q % 2 = 1) : Nat.Coprime (q + 2) (2 * q) := by
  have h2 : Nat.Coprime (q + 2) 2 := by rw [Nat.coprime_two_right, Nat.odd_iff]; omega
  exact h2.mul_right (copq h)
theorem cop4' {q : ℕ} (h : q % 2 = 1) : Nat.Coprime (q + 2) (4 * q) := by
  have h2 : Nat.Coprime (q + 2) 2 := by rw [Nat.coprime_two_right, Nat.odd_iff]; omega
  rw [show 4 * q = 2 * (2 * q) by ring]
  exact h2.mul_right (h2.mul_right (copq h))

theorem two_mul' (M a : ℕ) : cos ((2 * a : ℕ) * th M) = 2 * cos (a * th M) ^ 2 - 1 := by
  rw [← cos_two_mul]; congr 1; push_cast; ring

/-- Lemma 4: three odd multiples. -/
theorem odd3 {q : ℕ} (hq : 0 < q) (he : q % 2 = 0) {a b c : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 1) (h : cos (a * th (4 * q)) + cos (b * th (4 * q)) = cos (c * th (4 * q))) :
    cos (b * th (4 * q) - c * th (4 * q)) = 1 / 2 ∨ cos (b * th (4 * q) + c * th (4 * q)) = 1 / 2 := by
  have h1 := conj (by omega) (cop4 he) h
  obtain ⟨e1, g1, f1⟩ := quarter hq ha
  obtain ⟨e2, g2, f2⟩ := quarter hq hb
  obtain ⟨e3, g3, f3⟩ := quarter hq hc
  rw [f1, f2, f3] at h1
  rw [cos_sub, cos_add]
  have p1 := sin_sq_add_cos_sq (a * th (4 * q))
  have p2 := sin_sq_add_cos_sq (b * th (4 * q))
  have p3 := sin_sq_add_cos_sq (c * th (4 * q))
  generalize cos (a * th (4 * q)) = x at *
  generalize cos (b * th (4 * q)) = y at *
  generalize cos (c * th (4 * q)) = z at *
  generalize sin (a * th (4 * q)) = x' at *
  generalize sin (b * th (4 * q)) = y' at *
  generalize sin (c * th (4 * q)) = z' at *
  obtain rfl : x = z - y := by linarith
  have k : x' = e1 * (e3 * z' - e2 * y') := by
    rcases g1 with rfl | rfl <;> linarith
  subst k
  rcases g1 with rfl | rfl <;> rcases g2 with rfl | rfl <;> rcases g3 with rfl | rfl <;>
    first
    | (left; nlinarith)
    | (right; nlinarith)

/-- Lemma 5: `cos + cos = 1`. -/
theorem sum_one : ∀ M : ℕ, 0 < M → ∀ a b : ℕ, cos (a * th M) + cos (b * th M) = 1 →
    cos (a * th M) = 0 ∨ cos (a * th M) = 1 / 2 ∨ cos (a * th M) = 1 := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hM a b h
  have h' : cos (a * th M) + cos (b * th M) = cos ((0 : ℕ) * th M) := by simpa using h
  rcases Nat.mod_two_eq_zero_or_one M with e | e
  · obtain ⟨q, rfl⟩ : ∃ q, M = 2 * q := ⟨M / 2, by omega⟩
    have hq : 0 < q := by omega
    rcases Nat.mod_two_eq_zero_or_one q with e' | e'
    · by_cases hab : a % 2 = 0 ∧ b % 2 = 0
      · rw [halve hq hab.1, halve hq hab.2] at h
        rw [halve hq hab.1]; exact ih q (by omega) hq _ _ h
      · have h1 := conj hM (cop2 e') h'
        rw [half hq, half hq, half hq] at h1
        simp only [pow_zero, Nat.cast_zero, zero_mul, cos_zero, one_mul] at h1
        rcases Nat.mod_two_eq_zero_or_one a with ea | ea <;>
          rcases Nat.mod_two_eq_zero_or_one b with eb | eb
        · exact absurd ⟨ea, eb⟩ hab
        · rw [Even.neg_one_pow (Nat.even_iff.2 ea), Odd.neg_one_pow (Nat.odd_iff.2 eb)] at h1
          right; right; linarith
        · rw [Odd.neg_one_pow (Nat.odd_iff.2 ea), Even.neg_one_pow (Nat.even_iff.2 eb)] at h1
          left; linarith
        · rw [Odd.neg_one_pow (Nat.odd_iff.2 ea), Odd.neg_one_pow (Nat.odd_iff.2 eb)] at h1
          exfalso; linarith
    · have h1 := conj hM (cop2' e') h'
      have h2 := conj hM (cop2' e') h1
      rw [dbl hq ((q + 2) * a), dbl hq ((q + 2) * b), dbl hq ((q + 2) * 0)] at h2
      rw [dbl hq a, dbl hq b, dbl hq 0] at h1 h2
      have sg : ∀ c : ℕ, (-1 : ℝ) ^ ((q + 2) * c) = (-1) ^ c := by
        intro c; rw [pow_mul, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
      rw [sg, sg, sg] at h2
      simp only [pow_zero, Nat.cast_zero, zero_mul, cos_zero, one_mul] at h1 h2
      right; left
      generalize cos (a * th (2 * q)) = x at *
      generalize cos (b * th (2 * q)) = y at *
      obtain rfl : y = 1 - x := by linarith
      rcases neg_one_pow_eq_or ℝ a with ea | ea <;> rcases neg_one_pow_eq_or ℝ b with eb | eb <;>
        rw [ea, eb] at h1 h2
      · exfalso
        have q0 : x ^ 2 = x + 1 / 4 := by linarith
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
  · exfalso
    have hc : Nat.Coprime 2 M := by rw [Nat.coprime_two_left, Nat.odd_iff]; exact e
    have h1 := conj hM hc h'
    have h2 := conj hM hc h1
    rw [two_mul' M (2 * a), two_mul' M (2 * b), two_mul' M (2 * 0)] at h2
    rw [two_mul' M a, two_mul' M b, two_mul' M 0] at h1 h2
    simp only [Nat.cast_zero, zero_mul, cos_zero] at h1 h2
    generalize cos (a * th M) = x at *
    generalize cos (b * th M) = y at *
    obtain rfl : y = 1 - x := by linarith
    have q0 : x ^ 2 = x + 1 / 4 := by linarith
    have q1 : 2 * x ^ 2 - 1 = 2 * x - 1 / 2 := by linarith
    have q2 : 2 * (1 - x) ^ 2 - 1 = 3 / 2 - 2 * x := by linarith
    rw [q1, q2] at h2
    nlinarith

/-- Lemma 6: `2 cos = cos` only for the values `0, ±1` on the right. -/
theorem dbl_cos : ∀ M : ℕ, 0 < M → ∀ a b : ℕ, 2 * cos (a * th M) = cos (b * th M) →
    cos (b * th M) = 0 ∨ cos (b * th M) = 1 ∨ cos (b * th M) = -1 := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hM a b h
  have h' : cos (a * th M) + cos (a * th M) = cos (b * th M) := by linarith
  rcases Nat.mod_two_eq_zero_or_one M with e | e
  · obtain ⟨q, rfl⟩ : ∃ q, M = 2 * q := ⟨M / 2, by omega⟩
    have hq : 0 < q := by omega
    rcases Nat.mod_two_eq_zero_or_one q with e' | e'
    · have h1 := conj hM (cop2 e') h'
      rw [half hq, half hq] at h1
      rcases Nat.mod_two_eq_zero_or_one a with ea | ea <;>
        rcases Nat.mod_two_eq_zero_or_one b with eb | eb
      · rw [halve hq ea, halve hq eb] at h
        rw [halve hq eb]; exact ih q (by omega) hq _ _ h
      · rw [Even.neg_one_pow (Nat.even_iff.2 ea), Odd.neg_one_pow (Nat.odd_iff.2 eb)] at h1
        left; linarith
      · rw [Odd.neg_one_pow (Nat.odd_iff.2 ea), Even.neg_one_pow (Nat.even_iff.2 eb)] at h1
        left; linarith
      · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
        have hr : 0 < r := by omega
        rw [show 2 * (2 * r) = 4 * r by ring] at *
        have p1 := sin_sq_add_cos_sq (a * th (4 * r))
        have p2 := sin_sq_add_cos_sq (b * th (4 * r))
        rcases Nat.mod_two_eq_zero_or_one r with er | er
        · exfalso
          obtain ⟨e1, g1, f1⟩ := quarter hr ea
          obtain ⟨e2, g2, f2⟩ := quarter hr eb
          have h2 := conj hM (cop4 er) h'
          rw [f1, f2] at h2
          have h3 : (e1 * sin (a * th (4 * r)) + e1 * sin (a * th (4 * r))) ^ 2 =
            (e2 * sin (b * th (4 * r))) ^ 2 := by rw [h2]
          rw [← h'] at p2
          rcases g1 with rfl | rfl <;> rcases g2 with rfl | rfl <;> nlinarith
        · obtain ⟨e1, g1, f1⟩ := quarter2 hr ea
          obtain ⟨e2, g2, f2⟩ := quarter2 hr eb
          have h2 := conj hM (cop4' er) h'
          rw [f1, f2, sin_two_mul, sin_two_mul, ← h'] at h2
          rw [← h'] at p2 ⊢
          generalize cos (a * th (4 * r)) = x at *
          generalize sin (a * th (4 * r)) = y at *
          generalize sin (b * th (4 * r)) = z at *
          by_cases hx : x = 0
          · left; rw [hx]; ring
          · exfalso
            have h4 : e1 * y = e2 * z := by
              apply mul_left_cancel₀ hx; linarith
            have h5 : (e1 * y) ^ 2 = (e2 * z) ^ 2 := by rw [h4]
            have : x ^ 2 = 0 := by
              rcases g1 with rfl | rfl <;> rcases g2 with rfl | rfl <;> nlinarith
            exact hx (pow_eq_zero_iff (two_ne_zero) |>.1 this)
    · have h1 := conj hM (cop2' e') h'
      rw [dbl hq, dbl hq, ← h'] at h1
      rw [← h']
      generalize cos (a * th (2 * q)) = x at *
      rcases neg_one_pow_eq_or ℝ a with ea | ea <;> rcases neg_one_pow_eq_or ℝ b with eb | eb <;>
        rw [ea, eb] at h1
      · nlinarith [sq_nonneg x]
      · have : (x + x - 1) * (x + x + 1) = 0 := by nlinarith
        right; rcases mul_eq_zero.1 this with h | h
        · left; linarith
        · right; linarith
      · have : (x + x - 1) * (x + x + 1) = 0 := by nlinarith
        right; rcases mul_eq_zero.1 this with h | h
        · left; linarith
        · right; linarith
      · nlinarith [sq_nonneg x]
  · exfalso
    have hc : Nat.Coprime 2 M := by rw [Nat.coprime_two_left, Nat.odd_iff]; exact e
    have h1 := conj hM hc h'
    rw [two_mul', two_mul', ← h'] at h1
    nlinarith [sq_nonneg (cos (a * th M))]

/-! ### In terms of `u m` (`u = π / 6m`), integer multiples -/

open RL
variable {m : ℕ}

theorem u_th : u m = th (12 * m) := by unfold u th; push_cast; rw [show (12 * (m:ℝ)) = 2 * (6 * m) by ring,
    mul_div_mul_left _ _ two_ne_zero]

theorem cabs (z : ℤ) : cos (z * u m) = cos ((z.natAbs : ℕ) * u m) := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simp
  · rw [Int.natAbs_neg, Int.natAbs_natCast]; push_cast; rw [neg_mul, cos_neg]

theorem lem4 (hm : 2 ≤ m) (he : m % 2 = 0) {a b c : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (h : cos (a * u m) + cos (b * u m) = cos (c * u m)) :
    cos ((b - c : ℤ) * u m) = 1 / 2 ∨ cos ((b + c : ℤ) * u m) = 1 / 2 := by
  rw [cabs a, cabs b, cabs c, u_th, show 12 * m = 4 * (3 * m) by ring] at h
  have := odd3 (q := 3 * m) (by omega) (by omega) (by omega) (by omega) (by omega) h
  rw [show 4 * (3 * m) = 12 * m by ring, ← u_th, ← sub_mul, ← add_mul] at this
  push_cast
  have t : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = z ∨ ((z.natAbs : ℕ) : ℝ) = -z := by
    intro z; rw [Nat.cast_natAbs, Int.cast_abs]; exact abs_choice _
  rcases t b with e | e <;> rcases t c with f | f <;> rw [e, f] at this
  · exact this
  · rw [sub_neg_eq_add, ← sub_eq_add_neg] at this; exact this.symm
  · rw [show (-(b:ℝ) - c) * u m = -((b + c) * u m) by ring, cos_neg,
      show (-(b:ℝ) + c) * u m = -((b - c) * u m) by ring, cos_neg] at this; exact this.symm
  · rw [show (-(b:ℝ) - -c) * u m = -((b - c) * u m) by ring, cos_neg,
      show (-(b:ℝ) + -c) * u m = -((b + c) * u m) by ring, cos_neg] at this; exact this

theorem lem5 (hm : 2 ≤ m) {a b : ℕ} (h : cos (a * u m) + cos (b * u m) = 1) :
    cos (a * u m) = 0 ∨ cos (a * u m) = 1 / 2 ∨ cos (a * u m) = 1 := by
  rw [u_th] at *; exact sum_one _ (by omega) a b h

theorem lem6 (hm : 2 ≤ m) {a b : ℤ} (h : 2 * cos (a * u m) = cos (b * u m)) :
    cos (b * u m) = 0 ∨ cos (b * u m) = 1 ∨ cos (b * u m) = -1 := by
  rw [cabs a, cabs b, u_th] at h
  rw [cabs b, u_th]; exact dbl_cos _ (by omega) _ _ h

end Od57
#print axioms Od57.lem4
#print axioms Od57.lem5
#print axioms Od57.lem6
