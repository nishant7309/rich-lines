import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Tactic

section S_Main_Rings

/-! The ring values on an axis: the shared rings, and `card (F m k) = 6 m - 3`. -/

open Real

namespace RL

/-- The angle `π / N`, `N = 6 m`. -/
noncomputable def u (m : ℕ) : ℝ := π / (6 * m)
/-- The distance of the inner star. -/
noncomputable def r (m : ℕ) : ℝ := 2 * sin (u m)

def Js (m p : ℕ) : Finset ℕ := (Finset.range (6 * m)).filter fun j => 0 < j ∧ j ≠ 3 * m ∧ j % 2 = p % 2
noncomputable def Rg (m p : ℕ) : Finset ℝ := (Js m p).image fun j : ℕ => cos (j * u m)
noncomputable def F (m k : ℕ) : Finset ℝ :=
  insert 0 (Rg m k ∪ (Rg m (k + m + 1)).image fun x => x / r m)

variable {m : ℕ}

theorem u_pos (hm : 2 ≤ m) : 0 < u m := by
  unfold u; have : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  positivity
theorem six_u (hm : 2 ≤ m) : 6 * m * u m = π := by
  unfold u; have : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp
theorem u_le (hm : 2 ≤ m) : 12 * u m ≤ π := by
  have h := six_u hm; have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [u_pos hm]

theorem sin_u_pos (hm : 2 ≤ m) : 0 < sin (u m) :=
  sin_pos_of_pos_of_lt_pi (u_pos hm) (by linarith [u_le hm, u_pos hm])
theorem sin_u_lt (hm : 2 ≤ m) : sin (u m) < 1 / 2 := by
  rw [← sin_pi_div_six]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [u_pos hm, pi_pos]) (by linarith [pi_pos])
    (by linarith [u_le hm, u_pos hm])
theorem r_pos (hm : 2 ≤ m) : 0 < r m := by unfold r; linarith [sin_u_pos hm]
theorem r_lt (hm : 2 ≤ m) : r m < 1 := by unfold r; linarith [sin_u_lt hm]

theorem ang_mem (hm : 2 ≤ m) {j : ℕ} (h : j < 6 * m) : (j:ℝ) * u m ∈ Set.Icc 0 π := by
  have h1 : (j:ℝ) < 6 * m := by exact_mod_cast h
  have := u_pos hm
  exact ⟨by positivity, by rw [← six_u hm]; nlinarith⟩

theorem cos_inj (hm : 2 ≤ m) {i j : ℕ} (hi : i < 6 * m) (hj : j < 6 * m)
    (h : cos (i * u m) = cos (j * u m)) : i = j := by
  have := injOn_cos (ang_mem hm hi) (ang_mem hm hj) h
  exact_mod_cast mul_right_cancel₀ (u_pos hm).ne' this

theorem cos_lt_one (hm : 2 ≤ m) {j : ℕ} (h0 : 0 < j) (hj : j < 6 * m) : cos (j * u m) < 1 := by
  have := strictAntiOn_cos (ang_mem hm (by omega : 0 < 6 * m)) (ang_mem hm hj)
    (by have := u_pos hm; have : (0:ℝ) < j := by exact_mod_cast h0
        push_cast; nlinarith)
  simpa using this

/-- `cos ((N - j) u) = - cos (j u)` -/
theorem cos_refl (hm : 2 ≤ m) {i j : ℕ} (h : i + j = 6 * m) : cos (i * u m) = - cos (j * u m) := by
  have h1 : (i:ℝ) + j = 6 * m := by exact_mod_cast h
  rw [← cos_pi_sub, ← six_u hm, ← h1]; congr 1; ring

theorem neg_one_lt_cos (hm : 2 ≤ m) {j : ℕ} (h0 : 0 < j) (hj : j < 6 * m) : -1 < cos (j * u m) := by
  rw [cos_refl hm (by omega : j + (6 * m - j) = 6 * m)]
  linarith [cos_lt_one hm (by omega : 0 < 6 * m - j) (by omega)]

/-- `cos ((3m - x) u) = sin (x u)` -/
theorem cos_compl (hm : 2 ≤ m) {i x : ℕ} (h : i + x = 3 * m) : cos (i * u m) = sin (x * u m) := by
  have h1 : (i:ℝ) + x = 3 * m := by exact_mod_cast h
  rw [← cos_pi_div_two_sub]; congr 1
  have := six_u hm
  have : (i:ℝ) = 3 * m - x := by linarith
  rw [this]; linarith

theorem small_x (hm : 2 ≤ m) {x : ℕ} (hx : x ≤ 3 * m) (h : sin (x * u m) ≤ 2 * sin (u m)) : x ≤ 2 := by
  by_contra hc
  have h3 : (3:ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
  have h4 : (x:ℝ) ≤ 3 * m := by exact_mod_cast hx
  have hu := u_pos hm
  have h5 : sin (3 * u m) ≤ sin (x * u m) := by
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith [pi_pos]
    · have := six_u hm; nlinarith
    · nlinarith
  rw [sin_three_mul] at h5
  have := sin_u_pos hm; have := sin_u_lt hm
  nlinarith [mul_pos (sin_u_pos hm) (sub_pos.2 (sin_u_lt hm)), sq_nonneg (sin (u m)),
    mul_pos (mul_pos (sin_u_pos hm) (sub_pos.2 (sin_u_lt hm))) (by linarith : (0:ℝ) < 1/2 + sin (u m))]

theorem cos_two_m (hm : 2 ≤ m) : cos ((2 * m : ℕ) * u m) = 1 / 2 := by
  rw [← cos_pi_div_three]; congr 1; have := six_u hm; push_cast; linarith

/-- Positive half of the classification of coincidences. -/
theorem cls_half (hm : 2 ≤ m) {i j : ℕ} (hi : i < 3 * m) (hj0 : 0 < j) (hj : j < 6 * m)
    (h : cos (i * u m) = 2 * sin (u m) * cos (j * u m)) :
    (i = 3 * m - 1 ∧ j = 2 * m) ∨ (i = 3 * m - 2 ∧ j = 1) := by
  have hs := sin_u_pos hm
  rw [cos_compl hm (by omega : i + (3 * m - i) = 3 * m)] at h
  have hx := small_x hm (by omega : 3 * m - i ≤ 3 * m)
    (by rw [h]; nlinarith [cos_lt_one hm hj0 hj])
  obtain hx | hx : 3 * m - i = 1 ∨ 3 * m - i = 2 := by omega
  · left; refine ⟨by omega, ?_⟩
    rw [hx] at h
    apply cos_inj hm hj (by omega)
    rw [cos_two_m hm]
    have : sin (u m) * (2 * cos (j * u m) - 1) = 0 := by push_cast at h; rw [one_mul] at h; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs.ne'
    · linarith
  · right; refine ⟨by omega, ?_⟩
    rw [hx] at h
    apply cos_inj hm hj (by omega)
    have h' : sin (2 * u m) = 2 * sin (u m) * cos (j * u m) := by exact_mod_cast h
    rw [sin_two_mul] at h'
    have := mul_left_cancel₀ (by positivity) h'
    simp [this]

/-- Which ring values coincide (the values `j = 3m` give `0`). -/
theorem cls (hm : 2 ≤ m) {i j : ℕ} (_hi0 : 0 < i) (hi : i < 6 * m) (hi3 : i ≠ 3 * m)
    (hj0 : 0 < j) (hj : j < 6 * m) (h : cos (i * u m) = 2 * sin (u m) * cos (j * u m)) :
    (i = 3 * m - 1 ∧ j = 2 * m) ∨ (i = 3 * m - 2 ∧ j = 1) ∨
    (i = 3 * m + 1 ∧ j = 4 * m) ∨ (i = 3 * m + 2 ∧ j = 6 * m - 1) := by
  rcases lt_or_gt_of_ne hi3 with hl | hl
  · rcases cls_half hm hl hj0 hj h with h | h <;> simp [h]
  · have := cls_half hm (by omega : 6 * m - i < 3 * m) (by omega : 0 < 6 * m - j) (by omega) (by
      rw [cos_refl hm (by omega : (6 * m - i) + i = 6 * m),
        cos_refl hm (by omega : (6 * m - j) + j = 6 * m), h]; ring)
    omega

/-- The two identities behind the shared rings. -/
theorem shared1 (hm : 2 ≤ m) : cos ((3 * m - 1 : ℕ) * u m) = 2 * sin (u m) * cos ((2 * m : ℕ) * u m) := by
  rw [cos_two_m hm, cos_compl hm (by omega : (3 * m - 1) + 1 = 3 * m)]; push_cast; rw [one_mul]; ring
theorem shared2 (hm : 2 ≤ m) : cos ((3 * m - 2 : ℕ) * u m) = 2 * sin (u m) * cos ((1 : ℕ) * u m) := by
  rw [cos_compl hm (by omega : (3 * m - 2) + 2 = 3 * m)]; push_cast; rw [sin_two_mul, one_mul]
theorem shared3 (hm : 2 ≤ m) : cos ((3 * m + 1 : ℕ) * u m) = 2 * sin (u m) * cos ((4 * m : ℕ) * u m) := by
  rw [cos_refl hm (by omega : (3 * m + 1) + (3 * m - 1) = 6 * m), shared1 hm,
    cos_refl hm (by omega : 4 * m + 2 * m = 6 * m)]; ring
theorem shared4 (hm : 2 ≤ m) : cos ((3 * m + 2 : ℕ) * u m) = 2 * sin (u m) * cos ((6 * m - 1 : ℕ) * u m) := by
  rw [cos_refl hm (by omega : (3 * m + 2) + (3 * m - 2) = 6 * m), shared2 hm,
    cos_refl hm (by omega : (6 * m - 1) + 1 = 6 * m)]; ring

theorem mem_Js {p j : ℕ} : j ∈ Js m p ↔ j < 6 * m ∧ 0 < j ∧ j ≠ 3 * m ∧ j % 2 = p % 2 := by simp [Js]

theorem card_Rg (hm : 2 ≤ m) (p : ℕ) : (Rg m p).card = (Js m p).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj h
  have hi := mem_Js.1 (Finset.mem_coe.1 hi); have hj := mem_Js.1 (Finset.mem_coe.1 hj)
  exact cos_inj hm hi.1 hj.1 h

theorem card_Js_add (hm : 2 ≤ m) (p : ℕ) : (Js m p).card + (Js m (p + m + 1)).card = 6 * m - 2 := by
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [← Finset.card_union_of_disjoint]
    · have : Js m p ∪ Js m (p + m + 1) = (Finset.Ioo 0 (6 * m)).erase (3 * m) := by
        ext j; simp only [Finset.mem_union, mem_Js, Finset.mem_erase, Finset.mem_Ioo]; omega
      rw [this, Finset.card_erase_of_mem (by simp; omega), Nat.card_Ioo]; omega
    · rw [Finset.disjoint_left]; intro j; simp only [mem_Js]; omega
  · have h2 : Js m (p + m + 1) = Js m p := by ext j; simp only [mem_Js]; omega
    rw [h2]
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · have : Js m p = (Finset.Ioo 0 (3 * m)).image fun i => 2 * i := by
        ext j; simp only [mem_Js, Finset.mem_image, Finset.mem_Ioo]
        constructor
        · intro h; exact ⟨j / 2, by omega, by omega⟩
        · rintro ⟨i, h, rfl⟩; omega
      rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ioo]; omega
    · have : Js m p = ((Finset.range (3 * m)).erase (3 * t + 1)).image fun i => 2 * i + 1 := by
        ext j; simp only [mem_Js, Finset.mem_image, Finset.mem_erase, Finset.mem_range]
        constructor
        · intro h; exact ⟨j / 2, by omega, by omega⟩
        · rintro ⟨i, h, rfl⟩; omega
      rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
        Finset.card_erase_of_mem (by simp; omega), Finset.card_range]; omega

/-- The common values of the two stars on axis `k`: exactly two of them. -/
theorem inter_card (hm : 2 ≤ m) (k : ℕ) :
    (Rg m k ∩ (Rg m (k + m + 1)).image fun x => x / r m).card = 2 := by
  have hr := r_pos hm
  have key : ∀ i j : ℕ, cos (i * u m) = 2 * sin (u m) * cos (j * u m) ↔
      cos (i * u m) / r m = cos (j * u m) := by
    intro i j; rw [div_eq_iff hr.ne']; unfold r; constructor <;> intro h <;> linarith
  have main : ∀ a b : ℕ, a < 6 * m → b < 6 * m → a ≠ b →
      (Rg m k ∩ (Rg m (k + m + 1)).image fun x => x / r m) = {cos (a * u m), cos (b * u m)} →
      (Rg m k ∩ (Rg m (k + m + 1)).image fun x => x / r m).card = 2 := by
    intro a b ha hb hab h
    rw [h, Finset.card_pair]; exact fun h => hab (cos_inj hm ha hb h)
  have mem : ∀ y, y ∈ (Rg m k ∩ (Rg m (k + m + 1)).image fun x => x / r m) ↔
      ∃ i ∈ Js m (k + m + 1), ∃ j ∈ Js m k, cos (i * u m) = 2 * sin (u m) * cos (j * u m) ∧
        y = cos (j * u m) := by
    intro y
    simp only [Rg, Finset.mem_inter, Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, i, hi, h⟩; exact ⟨i, hi, j, hj, (key i j).2 h, rfl⟩
    · rintro ⟨i, hi, j, hj, h, rfl⟩; exact ⟨⟨j, hj, rfl⟩, i, hi, (key i j).1 h⟩
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · apply main (2 * m) (4 * m) (by omega) (by omega) (by omega)
    ext y; rw [mem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, j, hj, h, rfl⟩
      rw [mem_Js] at hi hj
      rcases cls hm hi.2.1 hi.1 hi.2.2.1 hj.2.1 hj.1 h with h | h | h | h
      · left; rw [h.2]
      · omega
      · right; rw [h.2]
      · omega
    · rintro (rfl | rfl)
      · exact ⟨3 * m - 1, mem_Js.2 (by omega), 2 * m, mem_Js.2 (by omega), shared1 hm, rfl⟩
      · exact ⟨3 * m + 1, mem_Js.2 (by omega), 4 * m, mem_Js.2 (by omega), shared3 hm, rfl⟩
  · apply main 1 (6 * m - 1) (by omega) (by omega) (by omega)
    ext y; rw [mem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, j, hj, h, rfl⟩
      rw [mem_Js] at hi hj
      rcases cls hm hi.2.1 hi.1 hi.2.2.1 hj.2.1 hj.1 h with h | h | h | h
      · omega
      · left; rw [h.2]
      · omega
      · right; rw [h.2]
    · rintro (rfl | rfl)
      · exact ⟨3 * m - 2, mem_Js.2 (by omega), 1, mem_Js.2 (by omega), shared2 hm, rfl⟩
      · exact ⟨3 * m + 2, mem_Js.2 (by omega), 6 * m - 1, mem_Js.2 (by omega), shared4 hm, rfl⟩

theorem cos_three_m (hm : 2 ≤ m) : cos ((3 * m : ℕ) * u m) = 0 := by
  rw [← cos_pi_div_two]; congr 1; have := six_u hm; push_cast; linarith

theorem zero_notMem_Rg (hm : 2 ≤ m) (p : ℕ) : (0:ℝ) ∉ Rg m p := by
  simp only [Rg, Finset.mem_image, not_exists, not_and]
  intro j hj h
  rw [mem_Js] at hj
  rw [← cos_three_m hm] at h
  exact hj.2.2.1 (cos_inj hm hj.1 (by omega) h)

/-- Lemma 2.4 of the paper: `N - 4` ring values on each axis, and `0`. -/
theorem card_F (hm : 2 ≤ m) (k : ℕ) : (F m k).card = 6 * m - 3 := by
  have hr := r_pos hm
  have h1 := Finset.card_union_add_card_inter (Rg m k) ((Rg m (k + m + 1)).image fun x => x / r m)
  rw [inter_card hm, Finset.card_image_of_injective _ (fun a b h => by
    simpa [div_left_inj' hr.ne'] using h), card_Rg hm, card_Rg hm, card_Js_add hm] at h1
  unfold F
  rw [Finset.card_insert_of_notMem]
  · omega
  · rw [Finset.mem_union, Finset.mem_image]
    rintro (h | ⟨x, hx, h⟩)
    · exact zero_notMem_Rg hm _ h
    · rcases div_eq_zero_iff.1 h with h | h
      · exact zero_notMem_Rg hm _ (h ▸ hx)
      · exact hr.ne' h

end RL

end S_Main_Rings

section S_Od3_Gal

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

end S_Od3_Gal

section S_Od3_Trig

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

end S_Od3_Trig

section S_Od3_Set

/-! The offsets of the chords of the two `6m`-gons in each class `k < 6m`, and the set `S0 k` that is
kept. Four chords are deleted in the classes `2m`, `4m` and four are put back in the classes `m`, `5m`, so
that no star point is damaged. Here: sizes and the symmetry `x ↦ 1 - x`. -/

open Real

namespace Od3
open RL
variable {m : ℕ}

def J (m k : ℕ) : Finset ℕ := (Finset.range (6 * m)).filter fun j => 0 < j ∧ j % 2 = k % 2
/-- offsets of the chords of the first polygon in class `k` -/
noncomputable def A (m k : ℕ) : Finset ℝ := (J m k).image fun j : ℕ => cos (j * u m)
/-- offsets of the chords of the second polygon in class `k` -/
noncomputable def B (m k : ℕ) : Finset ℝ := (J m k).image fun j : ℕ => cos (k * u m) + cos (j * u m)
noncomputable def D (m k : ℕ) : Finset ℝ := A m k ∪ B m k
noncomputable def cc (m : ℕ) : ℝ := cos ((2 * m - 2 : ℕ) * u m)
noncomputable def dd (m : ℕ) : ℝ := cos ((m + 2 : ℕ) * u m)

noncomputable def S0 (m k : ℕ) : Finset ℝ :=
  if k = 0 then (D m k).erase (1 / 2)
  else if k = 2 * m then ((D m k).erase (cc m)).erase (-cc m)
  else if k = 4 * m then ((D m k).erase (-(1 / 2) + cc m)).erase (-(1 / 2) - cc m)
  else if k = m then {cos (m * u m) + dd m, cos (m * u m) - dd m}
  else if k = 5 * m then {dd m, -dd m}
  else D m k

theorem mem_J {k j : ℕ} : j ∈ J m k ↔ j < 6 * m ∧ 0 < j ∧ j % 2 = k % 2 := by simp [J]
theorem mem_A {k : ℕ} {x : ℝ} : x ∈ A m k ↔ ∃ j : ℕ, (j < 6 * m ∧ 0 < j ∧ j % 2 = k % 2) ∧ cos (j * u m) = x := by
  simp [A, mem_J]
theorem mem_B {k : ℕ} {x : ℝ} : x ∈ B m k ↔ x - cos (k * u m) ∈ A m k := by
  simp only [mem_A, B, Finset.mem_image, mem_J]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith
theorem mem_D {k : ℕ} {x : ℝ} : x ∈ D m k ↔ x ∈ A m k ∨ x - cos (k * u m) ∈ A m k := by
  rw [D, Finset.mem_union, mem_B]
theorem A_par {k k' : ℕ} (h : k % 2 = k' % 2) : A m k = A m k' := by unfold A J; rw [h]

theorem A_neg (hm : 2 ≤ m) {k : ℕ} {x : ℝ} : -x ∈ A m k ↔ x ∈ A m k := by
  have : ∀ y, y ∈ A m k → -y ∈ A m k := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_A.1 hy
    exact mem_A.2 ⟨6 * m - j, by omega, (cos_neg' hm (by omega)).symm⟩
  exact ⟨fun h => by simpa using this _ h, this x⟩

theorem A_lt (hm : 2 ≤ m) {k : ℕ} {x : ℝ} (h : x ∈ A m k) : -1 < x ∧ x < 1 := by
  obtain ⟨j, hj, rfl⟩ := mem_A.1 h
  exact ⟨neg_one_lt_cos hm hj.2.1 hj.1, cos_lt_one hm hj.2.1 hj.1⟩

theorem mA (hm : 2 ≤ m) {k : ℕ} {z : ℤ} (h1 : -(12 * m) < z) (h2 : z < 12 * m) (hp : (z - k) % 2 = 0)
    (h0 : z ≠ 0) (h6 : z ≠ 6 * m) (h7 : z ≠ -(6 * m)) : cos (z * u m) ∈ A m k := by
  obtain ⟨j, hj, e, c⟩ := fold hm h1 h2
  exact mem_A.2 ⟨j, by omega, e.symm⟩

theorem c6 (hm : 2 ≤ m) : cos ((6 * m : ℕ) * u m) = -1 := by
  push_cast; rw [six_u hm, cos_pi]
theorem c4 (hm : 2 ≤ m) : cos ((4 * m : ℕ) * u m) = -(1 / 2) := by
  rw [cos_refl hm (by omega : 4 * m + 2 * m = 6 * m), cos_two_m hm]
theorem c3 (hm : 2 ≤ m) : cos ((3 * m : ℕ) * u m) = 0 := by
  rw [cos_compl hm (by omega : 3 * m + 0 = 3 * m)]; simp
theorem c5 (hm : 2 ≤ m) : cos ((5 * m : ℕ) * u m) = -cos (m * u m) :=
  cos_refl hm (by omega : 5 * m + m = 6 * m)

/-! ### Symmetry -/

theorem D_symm (hm : 2 ≤ m) {k : ℕ} (hk : k ≤ 6 * m) (v : ℝ) :
    v - cos (k * u m) ∈ D m (6 * m - k) ↔ v ∈ D m k := by
  rw [mem_D, mem_D, A_par (by omega : (6 * m - k) % 2 = k % 2),
    ← cos_neg' hm (by omega : k + (6 * m - k) = 6 * m)]
  rw [show v - cos (k * u m) - -cos (k * u m) = v by ring]; exact or_comm

theorem D_zero (hm : 2 ≤ m) (v : ℝ) : 1 - v ∈ D m 0 ↔ v ∈ D m 0 := by
  rw [mem_D, mem_D]; simp only [Nat.cast_zero, zero_mul, cos_zero]
  rw [show 1 - v - 1 = -v by ring, A_neg hm, ← A_neg hm (x := 1 - v), neg_sub]; exact or_comm

theorem S0_zero (hm : 2 ≤ m) (v : ℝ) : 1 - v ∈ S0 m 0 ↔ v ∈ S0 m 0 := by
  simp only [S0, if_true, Finset.mem_erase]
  rw [D_zero hm]
  refine and_congr_left fun _ => not_congr ?_
  constructor <;> intro h <;> linarith

theorem S0_symm (hm : 2 ≤ m) {k : ℕ} (h0 : 0 < k) (hk : k < 6 * m) (v : ℝ) :
    v - cos (k * u m) ∈ S0 m (6 * m - k) ↔ v ∈ S0 m k := by
  have hD := D_symm hm hk.le v
  by_cases h2 : k = 2 * m
  · subst h2
    rw [S0, if_neg (by omega), if_neg (by omega), if_pos (by omega), S0, if_neg (by omega), if_pos rfl]
    rw [cos_two_m hm] at hD
    simp only [Finset.mem_erase, cos_two_m hm, hD]
    refine and_congr (not_congr ?_) (and_congr_left fun _ => not_congr ?_) <;>
      constructor <;> intro h <;> linarith
  by_cases h4 : k = 4 * m
  · subst h4
    rw [S0, if_neg (by omega), if_pos (by omega), S0, if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [c4 hm] at hD
    simp only [Finset.mem_erase, c4 hm, hD]
    refine and_congr (not_congr ?_) (and_congr_left fun _ => not_congr ?_) <;>
      constructor <;> intro h <;> linarith
  by_cases h1 : k = m
  · subst h1
    rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  by_cases h5 : k = 5 * m
  · subst h5
    rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    simp only [Finset.mem_insert, Finset.mem_singleton, c5 hm]
    refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hD]

/-! ### Sizes -/

theorem card_J (hm : 2 ≤ m) (hodd : m % 2 = 1) (k : ℕ) : (J m k).card = if k % 2 = 0 then 3 * m - 1 else 3 * m := by
  split_ifs with h
  · have : J m k = (Finset.range (3 * m - 1)).image fun s => 2 * s + 2 := by
      ext j; simp only [mem_J, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h; exact ⟨j / 2 - 1, by omega, by omega⟩
      · rintro ⟨s, h, rfl⟩; omega
    rw [this, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  · have : J m k = (Finset.range (3 * m)).image fun s => 2 * s + 1 := by
      ext j; simp only [mem_J, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h; exact ⟨j / 2, by omega, by omega⟩
      · rintro ⟨s, h, rfl⟩; omega
    rw [this, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

theorem card_D {k : ℕ} (E : Finset ℕ) (hE : E ⊆ J m k)
    (h : ∀ l ∈ E, cos (k * u m) + cos (l * u m) ∈ A m k) :
    (D m k).card + E.card ≤ (J m k).card + (J m k).card := by
  have hs : D m k ⊆ A m k ∪ (J m k \ E).image fun j : ℕ => cos (k * u m) + cos (j * u m) := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      by_cases hjE : j ∈ E
      · exact Finset.mem_union_left _ (h j hjE)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hj, hjE⟩))
  have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h2 : (A m k).card ≤ (J m k).card := Finset.card_image_le
  have h3 : ((J m k \ E).image fun j : ℕ => cos (k * u m) + cos (j * u m)).card ≤ (J m k \ E).card :=
    Finset.card_image_le
  have h4 := Finset.card_sdiff_add_card_eq_card hE
  omega

def l1 (m k : ℕ) : ℕ := if k < 4 * m then 4 * m - k else k - 4 * m
def l2 (m k : ℕ) : ℕ := if k < 2 * m then k + 4 * m else 8 * m - k

theorem co1 (hm : 2 ≤ m) {k : ℕ} (hk : k < 6 * m) (h2 : k ≠ 2 * m) :
    cos (k * u m) + cos (l1 m k * u m) ∈ A m k := by
  have h6 := six_u hm
  have e : cos (l1 m k * u m) = cos (((k : ℤ) - 4 * m : ℤ) * u m) := by
    unfold l1; split_ifs with h
    · rw [← cos_neg]; congr 1; push_cast [Nat.cast_sub h.le]; ring
    · congr 1; push_cast [Nat.cast_sub (not_lt.1 h)]; ring
  have : cos (k * u m) + cos (l1 m k * u m) = cos (((k : ℤ) - 2 * m : ℤ) * u m) := by
    rw [e]
    have e1 : (k : ℝ) * u m = (k - 2 * m) * u m + π / 3 := by rw [← h6]; ring
    have e2 : (((k : ℤ) - 4 * m : ℤ) : ℝ) * u m = (k - 2 * m) * u m - π / 3 := by push_cast; rw [← h6]; ring
    rw [e1, e2, cos_add, cos_sub, cos_pi_div_three]; push_cast; ring
  rw [this]; exact mA hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem co2 (hm : 2 ≤ m) {k : ℕ} (hk : k < 6 * m) (h4 : k ≠ 4 * m) :
    cos (k * u m) + cos (l2 m k * u m) ∈ A m k := by
  have h6 := six_u hm
  have e : cos (l2 m k * u m) = cos (((k : ℤ) + 4 * m : ℤ) * u m) := by
    unfold l2; split_ifs with h
    · push_cast; rfl
    · rw [← cos_two_pi_sub]; congr 1; push_cast [Nat.cast_sub (by omega : k ≤ 8 * m)]; rw [← h6]; ring
  have : cos (k * u m) + cos (l2 m k * u m) = cos (((k : ℤ) + 2 * m : ℤ) * u m) := by
    rw [e]
    have e1 : (k : ℝ) * u m = (k + 2 * m) * u m - π / 3 := by rw [← h6]; ring
    have e2 : (((k : ℤ) + 4 * m : ℤ) : ℝ) * u m = (k + 2 * m) * u m + π / 3 := by push_cast; rw [← h6]; ring
    rw [e1, e2, cos_add, cos_sub, cos_pi_div_three]; push_cast; ring
  rw [this]; exact mA hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem card_odd (hm : 2 ≤ m) (hodd : m % 2 = 1) {k : ℕ} (hk : k < 6 * m) (hk1 : k % 2 = 1)
    (h1 : k ≠ m) (h3 : k ≠ 3 * m) (h5 : k ≠ 5 * m) : (D m k).card ≤ 6 * m - 4 := by
  have hc : ({l1 m k, l2 m k, 6 * m - k, 3 * m} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, l2]; split_ifs <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, l1, l2]; split_ifs <;> omega
  have := card_D (m := m) (k := k) {l1 m k, l2 m k, 6 * m - k, 3 * m} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, l1, l2] at hx
      rw [mem_J]; split_ifs at hx <;> omega) (by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact co1 hm hk (by omega)
    · exact co2 hm hk (by omega)
    · rw [← cos_neg' hm (by omega : k + (6 * m - k) = 6 * m)]
      exact mem_A.2 ⟨3 * m, by omega, by rw [c3 hm]; ring⟩
    · rw [c3 hm, add_zero]; exact mem_A.2 ⟨k, by omega, rfl⟩)
  rw [hc, card_J hm hodd, if_neg (by omega)] at this
  omega

theorem card_even (hm : 2 ≤ m) (hodd : m % 2 = 1) {k : ℕ} (hk : k < 6 * m) (hk1 : k % 2 = 0)
    (h1 : k ≠ 0) (h3 : k ≠ 2 * m) (h5 : k ≠ 4 * m) : (D m k).card ≤ 6 * m - 4 := by
  have hc : ({l1 m k, l2 m k} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair]
    simp only [l1, l2]; split_ifs <;> omega
  have := card_D (m := m) (k := k) {l1 m k, l2 m k} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, l1, l2] at hx
      rw [mem_J]; split_ifs at hx <;> omega) (by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact co1 hm hk (by omega)
    · exact co2 hm hk (by omega))
  rw [hc, card_J hm hodd, if_pos (by omega)] at this
  omega

theorem card_zero (hm : 2 ≤ m) (hodd : m % 2 = 1) : (D m 0).card ≤ 6 * m - 3 := by
  have := card_D (m := m) (k := 0) {l1 m 0} (by
      intro x hx
      simp only [Finset.mem_singleton, l1] at hx
      rw [mem_J]; split_ifs at hx <;> omega) (by
    intro l hl
    rw [Finset.mem_singleton.1 hl]; exact co1 hm (by omega) (by omega))
  rw [Finset.card_singleton, card_J hm hodd, if_pos (by omega)] at this
  omega

theorem card_S0 (hm : 3 ≤ m) (hodd : m % 2 = 1) {k : ℕ} (hk : k < 6 * m) :
    (S0 m k).card ≤ 6 * m - 4 := by
  have hm2 : 2 ≤ m := by omega
  have ccpos : 0 < cc m := by
    rw [cc, ← c3 hm2]
    exact lt_of_le_of_ne (mono hm2 (by omega) (by omega)) (fun h => by
      have := inj' hm2 (by omega) (by omega) h; omega)
  have hJ : ∀ k, k % 2 = 0 → (D m k).card ≤ 6 * m - 2 := by
    intro k hk
    have := card_D (m := m) (k := k) ∅ (by simp) (by simp)
    rw [Finset.card_empty, card_J hm2 hodd, if_pos hk] at this; omega
  have hcA : ∀ k, k % 2 = 0 → cc m ∈ A m k := fun k hk => mem_A.2 ⟨2 * m - 2, by omega, rfl⟩
  unfold S0
  split_ifs with h0 h2 h4 h1 h5
  · subst h0
    rw [Finset.card_erase_of_mem]
    · have := card_zero hm2 hodd; omega
    · exact mem_D.2 (Or.inl (mem_A.2 ⟨2 * m, by omega, cos_two_m hm2⟩))
  · have hk2 : k % 2 = 0 := by omega
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · have := hJ k hk2; omega
    · exact mem_D.2 (Or.inl (hcA k hk2))
    · refine Finset.mem_erase.2 ⟨by linarith, mem_D.2 (Or.inl ((A_neg hm2).2 (hcA k hk2)))⟩
  · have hk2 : k % 2 = 0 := by omega
    have e : cos (k * u m) = -(1 / 2) := by rw [h4, c4 hm2]
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · have := hJ k hk2; omega
    · exact mem_D.2 (Or.inr (by rw [e, add_sub_cancel_left]; exact hcA k hk2))
    · refine Finset.mem_erase.2 ⟨by linarith, mem_D.2 (Or.inr ?_)⟩
      rw [e, show -(1 / 2) - cc m - -(1 / 2) = -cc m by ring]; exact (A_neg hm2).2 (hcA k hk2)
  · exact Finset.card_le_two.trans (by omega)
  · exact Finset.card_le_two.trans (by omega)
  · by_cases h3 : k = 3 * m
    · have := card_D (m := m) (k := k) (J m k) (fun _ h => h) (by
        intro l hl; rw [h3, c3 hm2, zero_add, ← h3]; exact Finset.mem_image_of_mem _ hl)
      rw [card_J hm2 hodd, if_neg (by omega)] at this; omega
    · rcases Nat.mod_two_eq_zero_or_one k with h | h
      · exact card_even hm2 hodd hk h h0 h2 h4
      · exact card_odd hm2 hodd hk h h1 h3 h5

theorem card_three (hm : 3 ≤ m) (hodd : m % 2 = 1) : (S0 m (3 * m)).card ≤ 3 * m := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have := card_D (m := m) (k := 3 * m) (J m (3 * m)) (fun _ h => h) (by
    intro l hl; rw [c3 hm2, zero_add]; exact Finset.mem_image_of_mem _ hl)
  rw [card_J hm2 hodd, if_neg (by omega)] at this; omega

theorem card_one (hm : 3 ≤ m) : (S0 m m).card ≤ 2 ∧ (S0 m (5 * m)).card ≤ 2 := by
  constructor
  · rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact Finset.card_le_two
  · rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    exact Finset.card_le_two

/-- everything kept is a chord offset -/
theorem S0_sub (hm : 3 ≤ m) (hodd : m % 2 = 1) {k : ℕ} : S0 m k ⊆ D m k := by
  have hm2 : 2 ≤ m := by omega
  intro x hx
  unfold S0 at hx
  have hd : ∀ k, k % 2 = 1 → dd m ∈ A m k := fun k hk => mem_A.2 ⟨m + 2, by omega, rfl⟩
  split_ifs at hx with h0 h2 h4 h1 h5
  · exact Finset.mem_of_mem_erase hx
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  · subst h1
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact mem_D.2 (Or.inr (by rw [add_sub_cancel_left]; exact hd _ hodd))
    · rw [Finset.mem_singleton.1 hx]
      refine mem_D.2 (Or.inr ?_)
      rw [show cos (k * u k) - dd k - cos (k * u k) = -dd k by ring]; exact (A_neg hm2).2 (hd _ hodd)
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact mem_D.2 (Or.inl (hd _ (by omega)))
    · rw [Finset.mem_singleton.1 hx]; exact mem_D.2 (Or.inl ((A_neg hm2).2 (hd _ (by omega))))
  · exact hx

end Od3

end S_Od3_Set

section S_Main_Lines

/-! The points used on each axis, and the `2 N` star lines with exactly `N - 2` of them. -/

open Real

namespace RL
variable {m : ℕ}

/-- Values used on axis `k`: nothing on axis `1`; on the perpendicular axis `1 + 3 m`
the point at infinity is exchanged for `e`. -/
noncomputable def T (m : ℕ) (e : ℝ) (k : ℕ) : Finset ℝ :=
  if k = 1 then ∅ else if k = 1 + 3 * m then insert e ((F m k).erase 0) else F m k

theorem zero_mem_F (k : ℕ) : (0:ℝ) ∈ F m k := by simp [F]

/-- Reduction of the direction difference. -/
theorem reduce (hm : 2 ≤ m) {k g : ℕ} (hk : k < 6 * m) (hg : g < 12 * m) (h : k ≠ g % (6 * m)) :
    ∃ j : ℕ, 0 < j ∧ j < 6 * m ∧ j % 2 = (k + g) % 2 ∧ (j = 3 * m ↔ (k + 3 * m) % (6 * m) = g % (6 * m)) ∧
      cos (((k:ℝ) - g) * u m) = cos (j * u m) := by
  have hg2 : g = g % (6 * m) ∨ g = g % (6 * m) + 6 * m := by
    rcases lt_or_ge g (6 * m) with h1 | h1
    · left; rw [Nat.mod_eq_of_lt h1]
    · right; rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hgl := Nat.mod_lt g (by omega : 0 < 6 * m)
  have hk2 : (k + 3 * m) % (6 * m) = if k < 3 * m then k + 3 * m else k - 3 * m := by
    split_ifs with h1
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hk2]
  generalize g % (6 * m) = g' at *
  have e2 := six_u hm
  -- absolute difference
  rcases le_total g k with hle | hle
  · refine ⟨k - g, by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
    rw [Nat.cast_sub hle]
  · rcases lt_or_ge (g - k) (6 * m) with h1 | h1
    · refine ⟨g - k, by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
      rw [Nat.cast_sub hle, ← cos_neg]; congr 1; ring
    · refine ⟨12 * m - (g - k), by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_sub hle, ← cos_add_two_pi]
      congr 1; push_cast; linarith

theorem mem_F_iff (k : ℕ) (x : ℝ) : x ∈ F m k ↔ x = 0 ∨ (∃ j ∈ Js m k, x = cos (j * u m)) ∨
    ∃ j ∈ Js m (k + m + 1), x = cos (j * u m) / r m := by
  simp only [F, Rg, Finset.mem_insert, Finset.mem_union, Finset.mem_image, exists_exists_and_eq_and]
  simp only [eq_comm]

/-- `1` and `1/r` (and their negatives) are not ring values: Lemma 2.6 of the paper. -/
theorem abs_ne (hm : 2 ≤ m) {k : ℕ} {x : ℝ} (hx : x ∈ F m k) : x ^ 2 ≠ 1 ∧ x ^ 2 ≠ (1 / r m) ^ 2 := by
  have hr := r_pos hm; have hr1 := r_lt hm
  have hrr : 1 < 1 / r m := by rw [lt_div_iff₀ hr]; linarith
  rcases (mem_F_iff k x).1 hx with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · constructor
    · norm_num
    · have : 0 < (1 / r m) ^ 2 := by positivity
      intro h; rw [← h] at this; norm_num at this
  · rw [mem_Js] at hj
    have h1 := cos_lt_one hm hj.2.1 hj.1
    have h2 := neg_one_lt_cos hm hj.2.1 hj.1
    constructor <;> intro h <;> nlinarith
  · rw [mem_Js] at hj
    have h1 := cos_lt_one hm hj.2.1 hj.1
    have h2 := neg_one_lt_cos hm hj.2.1 hj.1
    rw [div_pow, div_pow, ne_eq, ne_eq, div_eq_iff (by positivity), div_left_inj' (by positivity)]
    refine ⟨?_, by intro h; nlinarith⟩
    intro h
    rw [one_mul] at h
    -- cos (j u) = ± 2 sin u
    have key : ∀ i : ℕ, 0 < i → i < 6 * m → cos (i * u m) = 2 * sin (u m) → False := by
      intro i hi0 hi hc
      have hi3 : i < 3 * m := by
        by_contra h3
        have := cos_refl hm (by omega : i + (6 * m - i) = 6 * m)
        have h4 : 0 ≤ cos ((6 * m - i : ℕ) * u m) := by
          rw [cos_compl hm (by omega : (6 * m - i) + (3 * m - (6 * m - i)) = 3 * m)]
          have := ang_mem hm (by omega : 3 * m - (6 * m - i) < 6 * m)
          exact sin_nonneg_of_nonneg_of_le_pi this.1 this.2
        have := sin_u_pos hm; linarith
      rw [cos_compl hm (by omega : i + (3 * m - i) = 3 * m)] at hc
      have hx := small_x hm (by omega : 3 * m - i ≤ 3 * m) hc.le
      have hs := sin_u_pos hm
      obtain h5 | h5 : 3 * m - i = 1 ∨ 3 * m - i = 2 := by omega
      · rw [h5] at hc; push_cast at hc; rw [one_mul] at hc; linarith
      · rw [h5] at hc; push_cast at hc; rw [sin_two_mul] at hc
        have h6 := cos_lt_one hm (by omega : 0 < 1) (by omega : 1 < 6 * m)
        push_cast at h6; rw [one_mul] at h6
        nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact key j hj.2.1 hj.1 (by rw [h]; rfl)
    · refine key (6 * m - j) (by omega) (by omega) ?_
      rw [cos_refl hm (by omega : (6 * m - j) + j = 6 * m), h, neg_neg]; rfl

/-- The two stars: `s = 1` with even normals, `s = 1/r` with normals of parity `m + 1`. -/
def IsStar (m : ℕ) (s : ℝ) (c : ℕ) : Prop := (s = 1 ∧ c % 2 = 0) ∨ (s = 1 / r m ∧ c % 2 = (m + 1) % 2)

theorem star_ne {s : ℝ} {c : ℕ} (hm : 2 ≤ m) (h : IsStar m s c) : 0 < s := by
  have := r_pos hm
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> positivity

theorem star_notMem (hm : 2 ≤ m) {s : ℝ} {g k : ℕ} (h : IsStar m s g) (hg : g < 12 * m)
    (hk : k = g % (6 * m)) : s * cos (((k:ℝ) - g) * u m) ∉ F m k := by
  have hc : cos (((k:ℝ) - g) * u m) ^ 2 = 1 := by
    rcases lt_or_ge g (6 * m) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hk; subst hk; simp
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hk
      have : ((k:ℝ) - g) * u m = -π := by
        rw [hk, Nat.cast_sub h1, ← six_u hm]; push_cast; ring
      rw [this]; simp
  intro hF
  have := abs_ne hm hF
  rw [mul_pow, hc, mul_one] at this
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact this.1 (by norm_num)
  · exact this.2 rfl

theorem star_mem (hm : 2 ≤ m) {s : ℝ} {g k : ℕ} (h : IsStar m s g) (hg : g < 12 * m)
    (hk : k < 6 * m) (hne : k ≠ g % (6 * m)) : s * cos (((k:ℝ) - g) * u m) ∈ F m k ∧
      (s * cos (((k:ℝ) - g) * u m) = 0 ↔ (k + 3 * m) % (6 * m) = g % (6 * m)) := by
  obtain ⟨j, h0, hj, hp, h3, hc⟩ := reduce hm hk hg hne
  have hs := star_ne hm h
  rw [hc]
  constructor
  · by_cases hj3 : j = 3 * m
    · rw [hj3, cos_three_m hm, mul_zero]; exact zero_mem_F k
    · rw [mem_F_iff]; right
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · left; exact ⟨j, mem_Js.2 (by omega), by ring⟩
      · right; exact ⟨j, mem_Js.2 (by omega), by ring⟩
  · rw [← h3, mul_eq_zero, or_iff_right hs.ne', ← cos_three_m hm]
    exact ⟨fun h => cos_inj hm hj (by omega) h, fun h => by rw [h]⟩

/-- Each star line contains exactly `N - 2` points of the set. -/
theorem star_count (hm : 2 ≤ m) {s e : ℝ} {g : ℕ} (h : IsStar m s g) (hg : g < 12 * m)
    (he : e ≠ s * cos ((((1 + 3 * m : ℕ):ℝ) - g) * u m)) :
    ((Finset.range (6 * m)).filter fun k : ℕ => s * cos (((k:ℝ) - g) * u m) ∈ T m e k).card
      = 6 * m - 2 := by
  have hgl := Nat.mod_lt g (by omega : 0 < 6 * m)
  have h13 : (1 + 3 * m + 3 * m) % (6 * m) = 1 := by
    rw [show 1 + 3 * m + 3 * m = 1 + 6 * m by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have key : ((Finset.range (6 * m)).filter fun k : ℕ => s * cos (((k:ℝ) - g) * u m) ∈ T m e k)
      = Finset.range (6 * m) \ {1, if g % (6 * m) = 1 then 1 + 3 * m else g % (6 * m)} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    refine and_congr_right fun hk => ?_
    unfold T
    by_cases h1 : k = 1
    · simp [h1]
    by_cases hkg : k = g % (6 * m)
    · have hn := star_notMem hm h hg hkg
      have : ¬ (g % (6 * m) = 1) := by omega
      by_cases h2 : k = 1 + 3 * m
      · have : e ≠ s * cos (((k:ℝ) - g) * u m) := by rw [h2]; exact he
        rw [if_neg h1, if_pos h2, Finset.mem_insert, Finset.mem_erase, or_iff_right this.symm,
          if_neg (by omega), ← hkg]
        simp [hn]
      · simp [h1, h2, hn, ← hkg]
    · obtain ⟨hF, h0⟩ := star_mem hm h hg hk hkg
      by_cases h2 : k = 1 + 3 * m
      · have he' : e ≠ s * cos (((k:ℝ) - g) * u m) := by rw [h2]; exact he
        rw [if_neg h1, if_pos h2, Finset.mem_insert, Finset.mem_erase, or_iff_right he'.symm,
          and_iff_left hF, ne_eq, h0]
        rw [h2] at hkg ⊢
        rw [h13]
        split_ifs <;> omega
      · rw [if_neg h1, if_neg h2]
        simp only [hF, true_iff]
        split_ifs <;> omega
  rw [key, Finset.card_sdiff_of_subset, Finset.card_pair, Finset.card_range]
  · split_ifs <;> omega
  · intro x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    split_ifs <;> omega

/-- The line at infinity. -/
theorem inf_count (hm : 2 ≤ m) {e : ℝ} (he : e ≠ 0) :
    ((Finset.range (6 * m)).filter fun k : ℕ => (0:ℝ) ∈ T m e k).card = 6 * m - 2 := by
  have key : ((Finset.range (6 * m)).filter fun k : ℕ => (0:ℝ) ∈ T m e k)
      = Finset.range (6 * m) \ {1, 1 + 3 * m} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine and_congr_right fun hk => ?_
    unfold T
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2, he.symm]
    · simp [h1, h2, zero_mem_F]
  rw [key, Finset.card_sdiff_of_subset, Finset.card_pair, Finset.card_range]
  · omega
  · intro x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]; omega

theorem card_T (hm : 2 ≤ m) {e : ℝ} {k : ℕ} (he : e ∉ F m (1 + 3 * m)) (h1 : k ≠ 1) :
    (T m e k).card = 6 * m - 3 := by
  unfold T
  rw [if_neg h1]
  split_ifs with h2
  · rw [h2, Finset.card_insert_of_notMem (fun h => he (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem (zero_mem_F _), card_F hm]; omega
  · exact card_F hm k

end RL

end S_Main_Lines

section S_Transfer

/-!
# From projective incidences to the affine plane

Points are nonzero vectors `P i : Fin 3 → ℝ`, lines are nonzero covectors `u l : Fin 3 → ℝ`,
and `P i` lies on `u l` iff `u l ⬝ᵥ P i = 0`. All statements live in `namespace Transfer`.

Usage.
* Milestone A: `milestoneA P u hP hPP hu huu n hn` with
  `hP : ∀ i, P i ≠ 0`, `hPP : NonProp P`, `hu : ∀ l, u l ≠ 0`, `huu : NonProp u`,
  `hn : ∀ l, {i | u l ⬝ᵥ P i = 0}.ncard = n`.
  It gives `S : Finset (ℝ × ℝ)` with `Nat.card ι` points and `L : Finset (Set (ℝ × ℝ))` with
  `Nat.card κ` (distinct) lines, each with exactly `n` points of `S`.
* Milestone B: `milestoneB`, with the further input
  `hmax : ∀ v ≠ 0, {i | v ⬝ᵥ P i = 0}.ncard ≤ n`; then no affine line has more than `n` points.
* `milestoneA_finset`, `milestoneB_finset`: the same for finsets of vectors and covectors.
* To get `NonProp` from a nonzero 2 x 2 minor use `nonProp_of_minor`;
  to unfold a dot product use `dot3`.
* `exists_affine_chart` is the underlying map, if the coordinates themselves are needed.
-/

open Matrix

namespace Transfer

/-- `a x + b y = c` as a set of points. -/
def lineSet (a b c : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}

/-- A line of the affine plane. -/
def IsLine (ℓ : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}

/-- The members of the family are pairwise non-proportional. -/
def NonProp {ι : Type*} (P : ι → Fin 3 → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ c : ℝ, P j ≠ c • P i

theorem dot3 (u v : Fin 3 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- A nonzero 2 x 2 minor for each pair gives non-proportionality. -/
theorem nonProp_of_minor {ι : Type*} (P : ι → Fin 3 → ℝ)
    (h : ∀ i j, i ≠ j → ∃ r s, P i r * P j s ≠ P i s * P j r) : NonProp P := by
  intro i j hij c hc
  obtain ⟨r, s, hrs⟩ := h i j hij
  apply hrs
  rw [hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- For a nonzero vector `v`, only finitely many planes `(1, t, t^2)` contain `v`. -/
theorem finite_bad (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    {t : ℝ | v 0 + t * v 1 + t ^ 2 * v 2 = 0}.Finite := by
  classical
  let p : Polynomial ℝ :=
    Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X + Polynomial.C (v 2) * Polynomial.X ^ 2
  have hp : p ≠ 0 := by
    intro h
    apply hv
    have h0 := congrArg (fun q => Polynomial.coeff q 0) h
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h
    have h2 := congrArg (fun q => Polynomial.coeff q 2) h
    simp [p, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1 h2
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  refine (p.roots.toFinset.finite_toSet).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hp]
  simp only [Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  linarith

/-- Every covector kills some nonzero vector. -/
theorem exists_orth (u : Fin 3 → ℝ) : ∃ q : Fin 3 → ℝ, q ≠ 0 ∧ u ⬝ᵥ q = 0 := by
  by_cases h : u 0 = 0 ∧ u 1 = 0
  · refine ⟨![1, 0, 0], fun e => ?_, ?_⟩
    · simpa using congrFun e 0
    · rw [dot3]; simp [h.1]
  · refine ⟨![u 1, -u 0, 0], fun e => h ⟨?_, ?_⟩, ?_⟩
    · simpa using congrFun e 1
    · simpa using congrFun e 0
    · rw [dot3]; simp; ring

/-- Key step: some plane `(1, t, t^2)` through 0 misses all given nonzero vectors and is
not proportional to any of the given covectors. -/
theorem exists_plane {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hu : ∀ l, u l ≠ 0) :
    ∃ t : ℝ, (∀ i, P i 0 + t * P i 1 + t ^ 2 * P i 2 ≠ 0) ∧
      ∀ l, u l 1 - u l 0 * t ≠ 0 ∨ u l 2 - u l 0 * t ^ 2 ≠ 0 := by
  choose q hq0 hq using fun l => exists_orth (u l)
  have hf := (Set.finite_iUnion fun i => finite_bad (P i) (hP i)).union
    (Set.finite_iUnion fun l => finite_bad (q l) (hq0 l))
  obtain ⟨t, ht⟩ := hf.exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at ht
  refine ⟨t, ht.1, fun l => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have e := hq l
  rw [dot3] at e
  have e' : u l 0 * (q l 0 + t * q l 1 + t ^ 2 * q l 2) = 0 := by
    linear_combination e - q l 1 * h1 - q l 2 * h2
  rcases mul_eq_zero.1 e' with h0 | h0
  · apply hu l
    funext i
    rw [h0] at h1 h2
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · exact ht.2 l h0

/-- Equal affine lines have proportional equations. -/
theorem lineSet_eq {a b c a' b' c' : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h' : a' ≠ 0 ∨ b' ≠ 0)
    (e : lineSet a b c = lineSet a' b' c') :
    ∃ k : ℝ, k ≠ 0 ∧ a' = k * a ∧ b' = k * b ∧ c' = k * c := by
  have hd : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases h with h | h <;> positivity
  have m1 : ((a * c / (a ^ 2 + b ^ 2), b * c / (a ^ 2 + b ^ 2)) : ℝ × ℝ) ∈ lineSet a b c := by
    simp only [lineSet, Set.mem_ofPred_eq]; field_simp
  have m2 : ((a * c / (a ^ 2 + b ^ 2) - b, b * c / (a ^ 2 + b ^ 2) + a) : ℝ × ℝ)
      ∈ lineSet a b c := by
    simp only [lineSet, Set.mem_ofPred_eq]; field_simp; ring
  rw [e] at m1 m2
  simp only [lineSet, Set.mem_ofPred_eq] at m1 m2
  have hx : a * b' = b * a' := by linear_combination m2 - m1
  have ha : a' = (a * a' + b * b') / (a ^ 2 + b ^ 2) * a := by
    field_simp; linear_combination (-b) * hx
  have hb : b' = (a * a' + b * b') / (a ^ 2 + b ^ 2) * b := by
    field_simp; linear_combination a * hx
  refine ⟨(a * a' + b * b') / (a ^ 2 + b ^ 2), ?_, ha, hb, ?_⟩
  · intro h0
    rw [h0, zero_mul] at ha hb
    exact h'.elim (fun k => k ha) (fun k => k hb)
  · rw [← m1]; field_simp

/-- The affine chart. `f` sends points to `ℝ × ℝ`, and `a l x + b l y = c l` is the image of
line `l`. The last clause pulls an arbitrary affine line back to a projective line. -/
theorem exists_affine_chart {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hPP : NonProp P)
    (hu : ∀ l, u l ≠ 0) (huu : NonProp u) :
    ∃ (f : ι → ℝ × ℝ) (a b c : κ → ℝ), Function.Injective f ∧
      (∀ l, a l ≠ 0 ∨ b l ≠ 0) ∧
      Function.Injective (fun l => lineSet (a l) (b l) (c l)) ∧
      (∀ l i, a l * (f i).1 + b l * (f i).2 = c l ↔ u l ⬝ᵥ P i = 0) ∧
      (∀ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) → ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ i, a' * (f i).1 + b' * (f i).2 = c' ↔ v ⬝ᵥ P i = 0) := by
  obtain ⟨t, ht, hl⟩ := exists_plane P u hP hu
  refine ⟨fun i => (P i 1 / (P i 0 + t * P i 1 + t ^ 2 * P i 2),
      P i 2 / (P i 0 + t * P i 1 + t ^ 2 * P i 2)),
    fun l => u l 1 - u l 0 * t, fun l => u l 2 - u l 0 * t ^ 2, fun l => -u l 0,
    ?_, hl, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hi := ht i
    have hj := ht j
    simp only [Prod.mk.injEq] at hij
    obtain ⟨h1, h2⟩ := hij
    rw [div_eq_div_iff hi hj] at h1 h2
    refine hPP i j hne ((P j 0 + t * P j 1 + t ^ 2 * P j 2) /
      (P i 0 + t * P i 1 + t ^ 2 * P i 2)) ?_
    funext r
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    fin_cases r
    · simp only [Fin.zero_eta]
      linear_combination t * h1 + t ^ 2 * h2
    · simp only [Fin.mk_one]
      linear_combination -h1
    · simp only [Fin.reduceFinMk]
      linear_combination -h2
  · intro l m hlm
    by_contra hne
    obtain ⟨k, -, h1, h2, h3⟩ := lineSet_eq (hl l) (hl m) hlm
    refine huu l m hne k ?_
    funext r
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases r
    · simp only [Fin.zero_eta]
      linear_combination -h3
    · simp only [Fin.mk_one]
      linear_combination h1 - t * h3
    · simp only [Fin.reduceFinMk]
      linear_combination h2 - t ^ 2 * h3
  · intro l i
    have hi := ht i
    rw [dot3]
    simp only
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hi]
    constructor <;> intro h <;> linear_combination h
  · intro a b c hab
    refine ⟨![-c, a - c * t, b - c * t ^ 2], fun e => ?_, fun i => ?_⟩
    · have h0 : c = 0 := by simpa using congrFun e 0
      have h1 : a - c * t = 0 := by simpa using congrFun e 1
      have h2 : b - c * t ^ 2 = 0 := by simpa using congrFun e 2
      rw [h0] at h1 h2
      exact hab.elim (fun k => k (by linarith)) (fun k => k (by linarith))
    · have hi := ht i
      rw [dot3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hi]
      constructor <;> intro h <;> linear_combination h

/-- Counting form. The numbers of points and lines are kept, line `l` keeps its number of points,
and any bound `m` valid for all projective lines is valid for all affine lines. -/
theorem transfer {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hPP : NonProp P)
    (hu : ∀ l, u l ≠ 0) (huu : NonProp u) :
    ∃ (S : Finset (ℝ × ℝ)) (g : κ → Set (ℝ × ℝ)), S.card = Nat.card ι ∧
      Function.Injective g ∧ (∀ l, IsLine (g l)) ∧
      (∀ l, ((S : Set (ℝ × ℝ)) ∩ g l).ncard = {i | u l ⬝ᵥ P i = 0}.ncard) ∧
      (∀ m : ℕ, (∀ v : Fin 3 → ℝ, v ≠ 0 → {i | v ⬝ᵥ P i = 0}.ncard ≤ m) →
        ∀ ℓ, IsLine ℓ → ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard ≤ m) := by
  classical
  obtain ⟨f, a, b, c, hf, hab, hinj, hinc, hback⟩ := exists_affine_chart P u hP hPP hu huu
  have hfin : (Set.range f).Finite := Set.finite_range f
  have key : ∀ (ℓ : Set (ℝ × ℝ)) (v : Fin 3 → ℝ), (∀ i, f i ∈ ℓ ↔ v ⬝ᵥ P i = 0) →
      ((hfin.toFinset : Set (ℝ × ℝ)) ∩ ℓ).ncard = {i | v ⬝ᵥ P i = 0}.ncard := by
    intro ℓ v h
    rw [← Set.ncard_image_of_injective _ hf]
    congr 1
    ext p
    simp only [Set.Finite.coe_toFinset, Set.mem_inter_iff, Set.mem_range, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, (h i).1 hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (h i).2 hi⟩
  refine ⟨hfin.toFinset, fun l => lineSet (a l) (b l) (c l), ?_, hinj,
    fun l => ⟨a l, b l, c l, hab l, rfl⟩, fun l => key _ _ (hinc l), ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Set.image_univ,
      Set.ncard_image_of_injective _ hf, Set.ncard_univ]
  · rintro m hm ℓ ⟨a', b', c', h', rfl⟩
    obtain ⟨v, hv, hvi⟩ := hback a' b' c' h'
    rw [key _ v hvi]
    exact hm v hv

/-- `Nat.card κ` projective lines with exactly `n` points each, and no projective line with more
than `n`, give the same in the affine plane. -/
theorem milestoneB {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hPP : NonProp P)
    (hu : ∀ l, u l ≠ 0) (huu : NonProp u) (n : ℕ)
    (hn : ∀ l, {i | u l ⬝ᵥ P i = 0}.ncard = n)
    (hmax : ∀ v : Fin 3 → ℝ, v ≠ 0 → {i | v ⬝ᵥ P i = 0}.ncard ≤ n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = Nat.card ι ∧ L.card = Nat.card κ ∧
      (∀ ℓ ∈ L, IsLine ℓ ∧ ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard = n) ∧
      ∀ ℓ, IsLine ℓ → ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard ≤ n := by
  classical
  obtain ⟨S, g, hS, hg, hline, hcard, hle⟩ := transfer P u hP hPP hu huu
  have hfin : (Set.range g).Finite := Set.finite_range g
  refine ⟨S, hfin.toFinset, hS, ?_, ?_, hle n hmax⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Set.image_univ,
      Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  · intro ℓ hℓ
    obtain ⟨l, rfl⟩ := hfin.mem_toFinset.1 hℓ
    exact ⟨hline l, (hcard l).trans (hn l)⟩

/-- `Nat.card κ` projective lines with exactly `n` of the `Nat.card ι` points each give the same
in the affine plane. -/
theorem milestoneA {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hPP : NonProp P)
    (hu : ∀ l, u l ≠ 0) (huu : NonProp u) (n : ℕ)
    (hn : ∀ l, {i | u l ⬝ᵥ P i = 0}.ncard = n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = Nat.card ι ∧ L.card = Nat.card κ ∧
      ∀ ℓ ∈ L, IsLine ℓ ∧ ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard = n := by
  classical
  obtain ⟨S, g, hS, hg, hline, hcard, -⟩ := transfer P u hP hPP hu huu
  have hfin : (Set.range g).Finite := Set.finite_range g
  refine ⟨S, hfin.toFinset, hS, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Set.image_univ,
      Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  · intro ℓ hℓ
    obtain ⟨l, rfl⟩ := hfin.mem_toFinset.1 hℓ
    exact ⟨hline l, (hcard l).trans (hn l)⟩

theorem ncard_subtype (T : Finset (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    {i : T | v ⬝ᵥ (i : Fin 3 → ℝ) = 0}.ncard = {p | p ∈ T ∧ v ⬝ᵥ p = 0}.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext p
  simp [and_comm]

/-- `milestoneB` for finsets `T` of points and `U` of covectors. -/
theorem milestoneB_finset (T U : Finset (Fin 3 → ℝ)) (hT : ∀ p ∈ T, p ≠ 0)
    (hTT : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ c : ℝ, q ≠ c • p) (hU : ∀ w ∈ U, w ≠ 0)
    (hUU : ∀ w ∈ U, ∀ z ∈ U, w ≠ z → ∀ c : ℝ, z ≠ c • w) (n : ℕ)
    (hn : ∀ w ∈ U, {p | p ∈ T ∧ w ⬝ᵥ p = 0}.ncard = n)
    (hmax : ∀ v : Fin 3 → ℝ, v ≠ 0 → {p | p ∈ T ∧ v ⬝ᵥ p = 0}.ncard ≤ n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))), S.card = T.card ∧ L.card = U.card ∧
      (∀ ℓ ∈ L, IsLine ℓ ∧ ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard = n) ∧
      ∀ ℓ, IsLine ℓ → ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard ≤ n := by
  have := milestoneB (fun i : T => (i : Fin 3 → ℝ)) (fun l : U => (l : Fin 3 → ℝ))
    (fun i => hT _ i.2) (fun i j h => hTT _ i.2 _ j.2 fun e => h (Subtype.ext e))
    (fun l => hU _ l.2) (fun i j h => hUU _ i.2 _ j.2 fun e => h (Subtype.ext e)) n
    (fun l => (ncard_subtype T l).trans (hn _ l.2))
    (fun v hv => (ncard_subtype T v).trans_le (hmax v hv))
  simpa using this

/-- `milestoneA` for finsets `T` of points and `U` of covectors. -/
theorem milestoneA_finset (T U : Finset (Fin 3 → ℝ)) (hT : ∀ p ∈ T, p ≠ 0)
    (hTT : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ c : ℝ, q ≠ c • p) (hU : ∀ w ∈ U, w ≠ 0)
    (hUU : ∀ w ∈ U, ∀ z ∈ U, w ≠ z → ∀ c : ℝ, z ≠ c • w) (n : ℕ)
    (hn : ∀ w ∈ U, {p | p ∈ T ∧ w ⬝ᵥ p = 0}.ncard = n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))), S.card = T.card ∧ L.card = U.card ∧
      ∀ ℓ ∈ L, IsLine ℓ ∧ ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard = n := by
  have := milestoneA (fun i : T => (i : Fin 3 → ℝ)) (fun l : U => (l : Fin 3 → ℝ))
    (fun i => hT _ i.2) (fun i j h => hTT _ i.2 _ j.2 fun e => h (Subtype.ext e))
    (fun l => hU _ l.2) (fun i j h => hUU _ i.2 _ j.2 fun e => h (Subtype.ext e)) n
    (fun l => (ncard_subtype T l).trans (hn _ l.2))
  simpa using this

end Transfer

end S_Transfer

section S_Main_Core

/-! From the `(k,q)` description to vectors in `ℝ³`, and then to the plane by `Transfer`. -/

open Real Matrix

namespace RL
variable {m : ℕ}

theorem sin_diff_ne (hm : 2 ≤ m) {k k' : ℕ} (hk : k < 6 * m) (hk' : k' < 6 * m) (h : k ≠ k') :
    sin (k * u m) * cos (k' * u m) - cos (k * u m) * sin (k' * u m) ≠ 0 := by
  rw [← sin_sub]
  have hu := u_pos hm
  have h1 := ang_mem hm hk; have h2 := ang_mem hm hk'
  have l1 : (k:ℝ) * u m < π := by
    rw [← six_u hm]; have : (k:ℝ) < 6 * m := by exact_mod_cast hk
    nlinarith
  have l2 : (k':ℝ) * u m < π := by
    rw [← six_u hm]; have : (k':ℝ) < 6 * m := by exact_mod_cast hk'
    nlinarith
  rw [ne_eq, sin_eq_zero_iff_of_lt_of_lt (by linarith [h1.1, h2.1]) (by linarith [h1.1, h2.1]), ← sub_mul,
    mul_eq_zero, not_or]
  exact ⟨by rw [sub_eq_zero]; exact_mod_cast h, hu.ne'⟩

noncomputable def pt (m k : ℕ) (q : ℝ) : Fin 3 → ℝ := ![cos (k * u m), sin (k * u m), q]
def org : Fin 3 → ℝ := ![0, 0, 1]
noncomputable def ax (m k : ℕ) : Fin 3 → ℝ := ![-sin (k * u m), cos (k * u m), 0]
def ln (l : ℝ × ℝ) : Fin 3 → ℝ := ![l.1, l.2, -1]

theorem pt_inj (hm : 2 ≤ m) {k k' : ℕ} {q q' c : ℝ} (hk : k < 6 * m) (hk' : k' < 6 * m)
    (h : pt m k' q' = c • pt m k q) : k = k' ∧ (c = 1 ∧ q' = q) := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [pt] at h0 h1 h2
  have : k = k' := by
    by_contra hne
    apply sin_diff_ne hm hk hk' hne
    rw [h0, h1]; ring
  subst this
  have hc : c = 1 := by
    have := sin_sq_add_cos_sq (k * u m)
    have e : c * (sin (k * u m) ^ 2 + cos (k * u m) ^ 2) = 1 := by
      linear_combination this - sin (k * u m) * h1 - cos (k * u m) * h0
    rw [this] at e; linarith
  exact ⟨rfl, hc, by rw [h2, hc, one_mul]⟩

theorem sc_ne (x : ℝ) : ¬ (cos x = 0 ∧ sin x = 0) := by
  rintro ⟨h1, h2⟩; have := sin_sq_add_cos_sq x; rw [h1, h2] at this; norm_num at this

/-- The set of points as vectors. -/
noncomputable def Pts (m : ℕ) (S : ℕ → Finset ℝ) : Finset (Fin 3 → ℝ) :=
  insert org (((Finset.range (6 * m)).sigma S).image fun x => pt m x.1 x.2)

theorem mem_Pts {S : ℕ → Finset ℝ} {p : Fin 3 → ℝ} :
    p ∈ Pts m S ↔ p = org ∨ ∃ k < 6 * m, ∃ q ∈ S k, p = pt m k q := by
  simp only [Pts, Finset.mem_insert, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Sigma.exists]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, q, ⟨hk, hq⟩, rfl⟩; exact ⟨k, hk, q, hq, rfl⟩
  · rintro ⟨k, hk, q, hq, rfl⟩; exact ⟨k, q, ⟨hk, hq⟩, rfl⟩

theorem org_ne_pt (k : ℕ) (q c : ℝ) : org ≠ c • pt m k q ∧ pt m k q ≠ c • org := by
  constructor <;> intro h
  · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp [pt, org] at h0 h1 h2
    rcases h0 with h0 | h0
    · simp [h0] at h2
    · rcases h1 with h1 | h1
      · simp [h1] at h2
      · exact sc_ne _ ⟨h0, h1⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [pt, org] at h0 h1
    exact sc_ne _ ⟨h0, h1⟩

theorem card_Pts (hm : 2 ≤ m) (S : ℕ → Finset ℝ) :
    (Pts m S).card = ∑ k ∈ Finset.range (6 * m), (S k).card + 1 := by
  unfold Pts
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_sigma]
  · rintro ⟨k, q⟩ hx ⟨k', q'⟩ hy h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at hx hy
    obtain ⟨rfl, -, rfl⟩ := pt_inj hm hx.1 hy.1 (c := 1) (by rw [one_smul]; exact h.symm)
    rfl
  · simp only [Finset.mem_image, not_exists, not_and]
    intro x _ h
    exact (org_ne_pt x.1 x.2 1).1 (by rw [one_smul]; exact h.symm)

theorem ln_org (l : ℝ × ℝ) : ln l ⬝ᵥ org ≠ 0 := by rw [Transfer.dot3]; simp [ln, org]
theorem ln_pt (l : ℝ × ℝ) (k : ℕ) (q : ℝ) :
    ln l ⬝ᵥ pt m k q = 0 ↔ l.1 * cos (k * u m) + l.2 * sin (k * u m) = q := by
  rw [Transfer.dot3]; simp [ln, pt]; constructor <;> intro h <;> linarith

/-- Number of points on a line not through the centre. -/
theorem ncard_ln (hm : 2 ≤ m) (S : ℕ → Finset ℝ) (l : ℝ × ℝ) :
    {p | p ∈ Pts m S ∧ ln l ⬝ᵥ p = 0}.ncard =
      ((Finset.range (6 * m)).filter fun k : ℕ => l.1 * cos (k * u m) + l.2 * sin (k * u m) ∈ S k).card := by
  have : {p | p ∈ Pts m S ∧ ln l ⬝ᵥ p = 0} =
      (((Finset.range (6 * m)).filter fun k : ℕ => l.1 * cos (k * u m) + l.2 * sin (k * u m) ∈ S k).image
        fun k : ℕ => pt m k (l.1 * cos (k * u m) + l.2 * sin (k * u m)) : Finset _) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_Pts, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨rfl | ⟨k, hk, q, hq, rfl⟩, h⟩
      · exact absurd h (ln_org l)
      · rw [ln_pt] at h; subst h; exact ⟨k, ⟨hk, hq⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hq⟩, rfl⟩
      exact ⟨Or.inr ⟨k, hk, _, hq, rfl⟩, (ln_pt _ _ _).2 rfl⟩
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro k hk k' hk' h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk hk'
  exact (pt_inj hm hk.1 hk'.1 (c := 1) (by rw [one_smul]; exact h.symm)).1

/-- A line through the centre with a point on axis `k` contains the points of axis `k` and the centre. -/
theorem ncard_ax (hm : 2 ≤ m) (S : ℕ → Finset ℝ) {k : ℕ} (hk : k < 6 * m) (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (h2 : v 2 = 0) (hvk : v 0 * cos (k * u m) + v 1 * sin (k * u m) = 0) :
    {p | p ∈ Pts m S ∧ v ⬝ᵥ p = 0}.ncard = (S k).card + 1 := by
  have only : ∀ k' < 6 * m, v 0 * cos (k' * u m) + v 1 * sin (k' * u m) = 0 → k' = k := by
    intro k' hk' h
    by_contra hne
    have hd := sin_diff_ne hm hk' hk hne
    have e0 : v 0 * (sin (k' * u m) * cos (k * u m) - cos (k' * u m) * sin (k * u m)) = 0 := by
      linear_combination sin (k' * u m) * hvk - sin (k * u m) * h
    have e1 : v 1 * (sin (k' * u m) * cos (k * u m) - cos (k' * u m) * sin (k * u m)) = 0 := by
      linear_combination cos (k * u m) * h - cos (k' * u m) * hvk
    apply hv
    ext i; fin_cases i
    · exact (mul_eq_zero.1 e0).resolve_right hd
    · exact (mul_eq_zero.1 e1).resolve_right hd
    · exact h2
  have dp : ∀ k' q, v ⬝ᵥ pt m k' q = v 0 * cos (k' * u m) + v 1 * sin (k' * u m) := by
    intro k' q; rw [Transfer.dot3, h2]; simp [pt]
  have : {p | p ∈ Pts m S ∧ v ⬝ᵥ p = 0} = (insert org ((S k).image (pt m k)) : Finset _) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_Pts, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨rfl | ⟨k', hk', q, hq, rfl⟩, h⟩
      · left; rfl
      · rw [dp] at h; obtain rfl := only k' hk' h; right; exact ⟨q, hq, rfl⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨Or.inl rfl, by rw [Transfer.dot3, h2]; simp [org]⟩
      · exact ⟨Or.inr ⟨k, hk, q, hq, rfl⟩, by rw [dp, hvk]⟩
  rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro q q' h
    have := congrFun h 2
    simpa [pt] using this
  · simp only [Finset.mem_image, not_exists, not_and]
    intro q _ h
    exact (org_ne_pt k q 1).1 (by rw [one_smul]; exact h.symm)

/-- Covectors: axes `k ≠ 1` and the lines `(A,B) ∈ Λ`. -/
noncomputable def Cov (m : ℕ) (Λ : Finset (ℝ × ℝ)) : Finset (Fin 3 → ℝ) :=
  (((Finset.range (6 * m)).erase 1).image (ax m)) ∪ Λ.image ln

theorem ax_ne (k : ℕ) : ax m k ≠ 0 := by
  intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [ax] at h0 h1; exact sc_ne _ ⟨h1, h0⟩
theorem ln_ne (l : ℝ × ℝ) : ln l ≠ 0 := by
  intro h; have h2 := congrFun h 2; simp [ln] at h2

theorem ax_ax (hm : 2 ≤ m) {k k' : ℕ} {c : ℝ} (hk : k < 6 * m) (hk' : k' < 6 * m)
    (h : ax m k' = c • ax m k) : k = k' := by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [ax] at h0 h1
  by_contra hne
  apply sin_diff_ne hm hk hk' hne
  rw [h1, h0]; ring
theorem ln_ln {l l' : ℝ × ℝ} {c : ℝ} (h : ln l' = c • ln l) : l = l' := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [ln] at h0 h1 h2
  subst h2
  ext <;> simp [h0, h1]
theorem ax_ln (k : ℕ) (l : ℝ × ℝ) (c : ℝ) : ax m k ≠ c • ln l ∧ ln l ≠ c • ax m k := by
  constructor <;> intro h
  · have h2 := congrFun h 2
    simp [ax, ln] at h2
    exact ax_ne k (by rw [h, h2, zero_smul])
  · have h2 := congrFun h 2
    simp [ax, ln] at h2

theorem card_Cov (hm : 2 ≤ m) (Λ : Finset (ℝ × ℝ)) : (Cov m Λ).card = 6 * m - 1 + Λ.card := by
  unfold Cov
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_erase_of_mem (by simp; omega), Finset.card_range]
  · intro l l' h; exact ln_ln (c := 1) (by rw [one_smul]; exact h.symm)
  · intro k hk k' hk' h
    simp at hk hk'
    exact ax_ax hm hk.1 hk'.1 (c := 1) (by rw [one_smul]; exact h.symm)
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨k, _, rfl⟩ l _ h
    exact (ax_ln k l 1).1 (by rw [one_smul]; exact h.symm)

theorem mem_Cov {Λ : Finset (ℝ × ℝ)} {w : Fin 3 → ℝ} :
    w ∈ Cov m Λ ↔ (∃ k < 6 * m, k ≠ 1 ∧ w = ax m k) ∨ ∃ l ∈ Λ, w = ln l := by
  simp only [Cov, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_range]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h.2, h.1, rfl⟩
  · rintro ⟨k, h, h', rfl⟩; exact ⟨k, ⟨h', h⟩, rfl⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h, rfl⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h, rfl⟩

/-- What the `(k,q)` description has to provide. -/
structure Data (m : ℕ) (S : ℕ → Finset ℝ) (Λ : Finset (ℝ × ℝ)) : Prop where
  empty : S 1 = ∅
  axis : ∀ k, k ≠ 1 → (S k).card = 6 * m - 3
  cardL : Λ.card = 12 * m + 1
  line : ∀ l ∈ Λ, ((Finset.range (6 * m)).filter
    fun k : ℕ => l.1 * cos (k * u m) + l.2 * sin (k * u m) ∈ S k).card = 6 * m - 2

theorem Data.cardP (hm : 2 ≤ m) {S : ℕ → Finset ℝ} {Λ : Finset (ℝ × ℝ)} (D : Data m S Λ) :
    (Pts m S).card = (6 * m - 2) ^ 2 := by
  rw [card_Pts hm, ← Finset.add_sum_erase _ _ (by simp; omega : 1 ∈ Finset.range (6 * m)),
    Finset.sum_congr rfl (fun k hk => D.axis k (Finset.ne_of_mem_erase hk)), Finset.sum_const,
    Finset.card_erase_of_mem (by simp; omega), Finset.card_range, D.empty]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Finset.card_empty, smul_eq_mul]
  rw [show 6 * (2 + t) - 1 = 6 * t + 11 by omega, show 6 * (2 + t) - 3 = 6 * t + 9 by omega,
    show 6 * (2 + t) - 2 = 6 * t + 10 by omega]
  ring

theorem Data.count (hm : 2 ≤ m) {S : ℕ → Finset ℝ} {Λ : Finset (ℝ × ℝ)} (D : Data m S Λ) :
    ∀ w ∈ Cov m Λ, {p | p ∈ Pts m S ∧ w ⬝ᵥ p = 0}.ncard = 6 * m - 2 := by
  intro w hw
  rcases mem_Cov.1 hw with ⟨k, hk, h1, rfl⟩ | ⟨l, hl, rfl⟩
  · rw [ncard_ax hm S hk (ax m k) (ax_ne k) (by simp [ax]) (by simp [ax]; ring), D.axis k h1]; omega
  · rw [ncard_ln hm, D.line l hl]

theorem Pts_ne {S : ℕ → Finset ℝ} : ∀ p ∈ Pts m S, p ≠ 0 := by
  intro p hp h
  rcases mem_Pts.1 hp with rfl | ⟨k, _, q, _, rfl⟩
  · exact (org_ne_pt (m := m) 0 0 0).1 (by rw [h, zero_smul])
  · exact (org_ne_pt k q 0).2 (by rw [h, zero_smul])

theorem Pts_np (hm : 2 ≤ m) {S : ℕ → Finset ℝ} :
    ∀ p ∈ Pts m S, ∀ q ∈ Pts m S, p ≠ q → ∀ c : ℝ, q ≠ c • p := by
  intro p hp p' hp' hne c h
  rcases mem_Pts.1 hp with rfl | ⟨k, hk, q, _, rfl⟩ <;>
    rcases mem_Pts.1 hp' with rfl | ⟨k', hk', q', _, rfl⟩
  · exact hne rfl
  · exact (org_ne_pt _ _ _).2 h
  · exact (org_ne_pt _ _ _).1 h
  · obtain ⟨rfl, -, rfl⟩ := pt_inj hm hk hk' h; exact hne rfl

theorem Cov_ne {Λ : Finset (ℝ × ℝ)} : ∀ w ∈ Cov m Λ, w ≠ 0 := by
  intro w hw
  rcases mem_Cov.1 hw with ⟨k, _, _, rfl⟩ | ⟨l, _, rfl⟩
  · exact ax_ne k
  · exact ln_ne l

theorem Cov_np (hm : 2 ≤ m) {Λ : Finset (ℝ × ℝ)} :
    ∀ w ∈ Cov m Λ, ∀ z ∈ Cov m Λ, w ≠ z → ∀ c : ℝ, z ≠ c • w := by
  intro p hp p' hp' hne c h
  rcases mem_Cov.1 hp with ⟨k, hk, _, rfl⟩ | ⟨l, _, rfl⟩ <;>
    rcases mem_Cov.1 hp' with ⟨k', hk', _, rfl⟩ | ⟨l', _, rfl⟩
  · exact hne (by rw [ax_ax hm hk hk' h])
  · exact (ax_ln _ _ _).2 h
  · exact (ax_ln _ _ _).1 h
  · exact hne (by rw [ln_ln h])

theorem Data.max (hm : 2 ≤ m) {S : ℕ → Finset ℝ} {Λ : Finset (ℝ × ℝ)} (D : Data m S Λ)
    (H : ∀ l ∉ Λ, ((Finset.range (6 * m)).filter
      fun k : ℕ => l.1 * cos (k * u m) + l.2 * sin (k * u m) ∈ S k).card ≤ 6 * m - 2) :
    ∀ v : Fin 3 → ℝ, v ≠ 0 → {p | p ∈ Pts m S ∧ v ⬝ᵥ p = 0}.ncard ≤ 6 * m - 2 := by
  intro v hv
  by_cases h2 : v 2 = 0
  · by_cases hk : ∃ k < 6 * m, v 0 * cos (k * u m) + v 1 * sin (k * u m) = 0
    · obtain ⟨k, hk, h⟩ := hk
      rw [ncard_ax hm S hk v hv h2 h]
      by_cases h1 : k = 1
      · rw [h1, D.empty, Finset.card_empty]; omega
      · rw [D.axis k h1]; omega
    · have : {p | p ∈ Pts m S ∧ v ⬝ᵥ p = 0} ⊆ {org} := by
        rintro p ⟨hp, h⟩
        rcases mem_Pts.1 hp with rfl | ⟨k, hk', q, _, rfl⟩
        · rfl
        · exact absurd ⟨k, hk', by rw [Transfer.dot3, h2] at h; simpa [pt] using h⟩ hk
      have := Set.ncard_le_ncard this
      rw [Set.ncard_singleton] at this; omega
  · have : {p | p ∈ Pts m S ∧ v ⬝ᵥ p = 0} =
        {p | p ∈ Pts m S ∧ ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ p = 0} := by
      ext p
      refine and_congr_right fun _ => ?_
      have : v ⬝ᵥ p = -v 2 * (ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ p) := by
        rw [Transfer.dot3, Transfer.dot3]; simp [ln]; field_simp; ring
      rw [this, mul_eq_zero, or_iff_right (neg_ne_zero.2 h2)]
    rw [this, ncard_ln hm]
    by_cases hl : (-v 0 / v 2, -v 1 / v 2) ∈ Λ
    · exact (D.line _ hl).le
    · exact H _ hl

end RL

end S_Main_Core

section S_Main_Set

/-! The `2 N + 1` lines not through the centre, the choice of `e`, and the counts. -/

open Real

namespace RL
variable {m : ℕ}

/-- Value of the line `l` on axis `k`. -/
noncomputable def val (m : ℕ) (l : ℝ × ℝ) (k : ℕ) : ℝ := l.1 * cos (k * u m) + l.2 * sin (k * u m)

noncomputable def starLine (m : ℕ) (s : ℝ) (g : ℕ) : ℝ × ℝ := (s * cos (g * u m), s * sin (g * u m))

theorem val_star (s : ℝ) (g k : ℕ) : val m (starLine m s g) k = s * cos (((k:ℝ) - g) * u m) := by
  rw [sub_mul, cos_sub]; simp only [val, starLine]; ring

noncomputable def star (m : ℕ) (s : ℝ) (c : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range (6 * m)).image fun i => starLine m s (2 * i + c)

/-- The line at infinity, the outer star, the inner star. -/
noncomputable def Lam (m : ℕ) : Finset (ℝ × ℝ) :=
  insert (0, 0) (star m 1 0 ∪ star m (1 / r m) ((m + 1) % 2))

theorem mem_star {s : ℝ} {c : ℕ} {l : ℝ × ℝ} :
    l ∈ star m s c ↔ ∃ i < 6 * m, l = starLine m s (2 * i + c) := by
  simp only [star, Finset.mem_image, Finset.mem_range, eq_comm]

theorem norm_star (s : ℝ) (g : ℕ) : (starLine m s g).1 ^ 2 + (starLine m s g).2 ^ 2 = s ^ 2 := by
  simp only [starLine]; linear_combination s ^ 2 * sin_sq_add_cos_sq (g * u m)

theorem card_star (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) {c : ℕ} : (star m s c).card = 6 * m := by
  unfold star
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only [starLine, Prod.mk.injEq, mul_eq_mul_left_iff, hs.ne', or_false] at h
  have hu := u_pos hm; have h6 := six_u hm
  have h1 : cos (((2 * i + c : ℕ):ℝ) * u m - ((2 * j + c : ℕ):ℝ) * u m) = 1 := by
    rw [cos_sub, h.1, h.2]; linear_combination sin_sq_add_cos_sq (((2 * j + c : ℕ):ℝ) * u m)
  have e : ((2 * i + c : ℕ):ℝ) * u m - ((2 * j + c : ℕ):ℝ) * u m = 2 * ((i:ℝ) - j) * u m := by
    push_cast; ring
  rw [e] at h1
  have hi' : (i:ℝ) + 1 ≤ 6 * m := by exact_mod_cast hi
  have hj' : (j:ℝ) + 1 ≤ 6 * m := by exact_mod_cast hj
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  rw [cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith), mul_eq_zero, or_iff_left hu.ne'] at h1
  have : (i:ℝ) = j := by linarith
  exact_mod_cast this

theorem rinv_gt (hm : 2 ≤ m) : 1 < 1 / r m := by rw [lt_div_iff₀ (r_pos hm)]; linarith [r_lt hm]

theorem card_Lam (hm : 2 ≤ m) : (Lam m).card = 12 * m + 1 := by
  have hr := rinv_gt hm
  unfold Lam
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint, card_star hm one_pos,
    card_star hm (by linarith)]
  · ring
  · rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨i, _, rfl⟩ := mem_star.1 h1
    obtain ⟨j, _, h⟩ := mem_star.1 h2
    have h3 := norm_star (m := m) 1 (2 * i + 0)
    rw [h, norm_star] at h3; nlinarith
  · rw [Finset.mem_union, mem_star, mem_star]
    rintro (⟨i, _, h⟩ | ⟨i, _, h⟩)
    · have := norm_star (m := m) 1 (2 * i + 0); rw [← h] at this; norm_num at this
    · have := norm_star (m := m) (1 / r m) (2 * i + (m + 1) % 2); rw [← h] at this
      simp only at this; nlinarith

theorem data (hm : 2 ≤ m) {e : ℝ} (he : e ∉ F m (1 + 3 * m)) (hl : ∀ l ∈ Lam m, val m l (1 + 3 * m) ≠ e) :
    Data m (T m e) (Lam m) where
  empty := by simp [T]
  axis k h := card_T hm he h
  cardL := card_Lam hm
  line l h := by
    change (Finset.filter (fun k : ℕ => val m l k ∈ T m e k) _).card = _
    have h' := hl l h
    have st : ∀ (s : ℝ) (g : ℕ), IsStar m s g → g < 12 * m → l = starLine m s g →
        (Finset.filter (fun k : ℕ => val m l k ∈ T m e k) (Finset.range (6 * m))).card = 6 * m - 2 := by
      rintro s g hs hg rfl
      simp only [val_star] at h' ⊢
      exact star_count hm hs hg h'.symm
    rw [Lam, Finset.mem_insert, Finset.mem_union, mem_star, mem_star] at h
    rcases h with rfl | ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
    · simp only [val, zero_mul, add_zero]
      exact inf_count hm (fun h0 => he (h0 ▸ zero_mem_F _))
    · exact st _ _ (Or.inl ⟨rfl, by omega⟩) (by omega) hh
    · exact st _ _ (Or.inr ⟨rfl, by omega⟩) (by omega) hh

/-- The value on axis `b = 1 + 3 m` of the line through `(k₁,q₁)` and `(k₂,q₂)`. -/
noncomputable def join (m : ℕ) (x y : Σ _ : ℕ, ℝ) : ℝ :=
  (x.2 * (sin (y.1 * u m) * cos ((1 + 3 * m : ℕ) * u m) - cos (y.1 * u m) * sin ((1 + 3 * m : ℕ) * u m))
    - y.2 * (sin (x.1 * u m) * cos ((1 + 3 * m : ℕ) * u m) - cos (x.1 * u m) * sin ((1 + 3 * m : ℕ) * u m)))
    / (sin (y.1 * u m) * cos (x.1 * u m) - cos (y.1 * u m) * sin (x.1 * u m))

theorem join_eq (hm : 2 ≤ m) (l : ℝ × ℝ) {k k' : ℕ} (hk : k < 6 * m) (hk' : k' < 6 * m) (h : k ≠ k') :
    val m l (1 + 3 * m) = join m ⟨k, val m l k⟩ ⟨k', val m l k'⟩ := by
  unfold join
  rw [eq_div_iff (sin_diff_ne hm hk' hk h.symm)]
  simp only [val]; ring

/-- A suitable `e` exists: finitely many values are excluded. -/
theorem exists_e (m : ℕ) : ∃ e : ℝ, e ∉ F m (1 + 3 * m) ∧ (∀ l ∈ Lam m, val m l (1 + 3 * m) ≠ e) ∧
    ∀ x ∈ (Finset.range (6 * m)).sigma (F m), ∀ y ∈ (Finset.range (6 * m)).sigma (F m), join m x y ≠ e := by
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F m (1 + 3 * m) ∪
    ((Lam m).image (fun l => val m l (1 + 3 * m)) ∪
    (((Finset.range (6 * m)).sigma (F m)) ×ˢ ((Finset.range (6 * m)).sigma (F m))).image
      fun z => join m z.1 z.2))
  simp only [Finset.mem_union, not_or] at he
  refine ⟨e, he.1, fun l hl h => he.2.1 (Finset.mem_image.2 ⟨l, hl, h⟩), fun x hx y hy h => he.2.2 ?_⟩
  exact Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, h⟩

theorem T_sub {e x : ℝ} {k : ℕ} (hx : x ∈ T m e k) (h : k = 1 + 3 * m → x ≠ e) : x ∈ F m k := by
  unfold T at hx
  split_ifs at hx with h1 h2
  · simp at hx
  · rcases Finset.mem_insert.1 hx with h3 | h3
    · exact absurd h3 (h h2)
    · exact Finset.mem_of_mem_erase h3
  · exact hx

open Classical in
/-- Axes on which `l` passes through a double point of the star with normals of parity `c`. -/
noncomputable def Hit (m c : ℕ) (l : ℝ × ℝ) : Finset ℕ :=
  (Finset.range (6 * m)).filter fun k : ℕ => ∃ j ∈ Js m (k + c), val m l k = cos (j * u m)

theorem mem_Hit {c k : ℕ} {l : ℝ × ℝ} :
    k ∈ Hit m c l ↔ k < 6 * m ∧ ∃ j ∈ Js m (k + c), val m l k = cos (j * u m) := by simp [Hit]

/-- The one-star lemma: a line outside the star (normals of parity `c`), not at infinity, contains
at most `2 N / 5` double points of the star. -/
def Few (m : ℕ) (c : ℕ) : Prop := ∀ l : ℝ × ℝ, l ≠ (0, 0) → (∀ g : ℕ, g % 2 = c % 2 → l ≠ starLine m 1 g) →
  5 * (Hit m c l).card ≤ 12 * m

theorem star_period (hm : 2 ≤ m) (s : ℝ) (g : ℕ) : starLine m s (g % (12 * m)) = starLine m s g := by
  have h := Nat.div_add_mod g (12 * m)
  have h6 := six_u hm
  have : (g:ℝ) * u m = ((g % (12 * m) : ℕ):ℝ) * u m + (g / (12 * m) : ℕ) * (2 * π) := by
    conv_lhs => rw [← h]
    push_cast; rw [← h6]; ring
  simp only [starLine]
  rw [this, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

theorem not_star (hm : 2 ≤ m) {s : ℝ} {c g : ℕ} {l : ℝ × ℝ} (hc : c < 2) (hg : g % 2 = c)
    (hl : l ∉ star m s c) : l ≠ starLine m s g := by
  rintro rfl
  apply hl
  rw [← star_period hm]
  have := Nat.mod_lt g (by omega : 0 < 12 * m)
  have h2 : g % (12 * m) % 2 = g % 2 := Nat.mod_mod_of_dvd _ ⟨6 * m, by ring⟩
  exact mem_star.2 ⟨g % (12 * m) / 2, by omega, by congr 1; omega⟩

theorem max_count (hm : 2 ≤ m) (h0 : Few m 0) (h1 : Few m (m + 1)) {e : ℝ}
    (he : ∀ x ∈ (Finset.range (6 * m)).sigma (F m), ∀ y ∈ (Finset.range (6 * m)).sigma (F m), join m x y ≠ e)
    (l : ℝ × ℝ) (hl : l ∉ Lam m) :
    ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ T m e k).card ≤ 6 * m - 2 := by
  have hr := r_pos hm
  rw [Lam, Finset.mem_insert, Finset.mem_union, not_or, not_or] at hl
  obtain ⟨hz, hs0, hs1⟩ := hl
  by_cases hb : val m l (1 + 3 * m) = e
  · have : (((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ T m e k).erase (1 + 3 * m)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k hk k' hk'
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk hk'
      by_contra hne
      refine he ⟨k, val m l k⟩ ?_ ⟨k', val m l k'⟩ ?_ ?_
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨hk.2.1, T_sub hk.2.2 fun h => absurd h hk.1⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨hk'.2.1, T_sub hk'.2.2 fun h => absurd h hk'.1⟩
      · rw [← join_eq hm l hk.2.1 hk'.2.1 hne, hb]
    have h3 := Finset.pred_card_le_card_erase
      (s := (Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ T m e k) (a := 1 + 3 * m)
    omega
  · have hr' : ((r m * l.1, r m * l.2) : ℝ × ℝ) ≠ (0, 0) := by
      intro h
      simp only [Prod.mk.injEq, mul_eq_zero, hr.ne', false_or] at h
      exact hz (Prod.ext h.1 h.2)
    have c0 := h0 l hz (fun g hg => not_star hm (by omega) (by simpa using hg) hs0)
    have c1 := h1 (r m * l.1, r m * l.2) hr' (by
      intro g hg h
      apply not_star hm (s := 1 / r m) (g := g) (by omega) hg hs1
      simp only [starLine, Prod.mk.injEq, one_mul] at h ⊢
      ext
      · rw [← h.1]; field_simp
      · rw [← h.2]; field_simp)
    have cz : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k hk k' hk'
      rw [Finset.mem_filter, Finset.mem_range] at hk hk'
      simp only [val] at hk hk'
      by_contra hne
      have hd := sin_diff_ne hm hk.1 hk'.1 hne
      apply hz
      ext
      · apply (mul_eq_zero.1 (?_ : l.1 * _ = 0)).resolve_right hd
        linear_combination sin (k * u m) * hk'.2 - sin (k' * u m) * hk.2
      · apply (mul_eq_zero.1 (?_ : l.2 * _ = 0)).resolve_right hd
        linear_combination cos (k' * u m) * hk.2 - cos (k * u m) * hk'.2
    have sub : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ T m e k) ⊆
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0) ∪
        (Hit m 0 l ∪ Hit m (m + 1) (r m * l.1, r m * l.2)) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      have hk1 := Finset.mem_range.1 hk.1
      simp only [Finset.mem_union, Finset.mem_filter, mem_Hit, hk.1, hk1, true_and]
      rcases (mem_F_iff k _).1 (T_sub hk.2 (by rintro rfl; exact hb)) with h | h | ⟨j, hj, h⟩
      · left; exact h
      · right; left; exact h
      · right; right; refine ⟨j, hj, ?_⟩
        rw [eq_div_iff hr.ne'] at h
        rw [← h]; simp only [val]; ring
    have := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega

end RL

end S_Main_Set

section S_OddC_Fill

/-! Completion of axes by generic points. -/

open Real

namespace OddC
open RL
variable {m : ℕ}

/-- Number of points of the description `S` on the line `l`. -/
noncomputable def cnt (m : ℕ) (S : ℕ → Finset ℝ) (l : ℝ × ℝ) : ℕ :=
  ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ S k).card

/-- Value on axis `t` of the line through `(k₁,q₁)` and `(k₂,q₂)`. -/
noncomputable def join (m t : ℕ) (x y : Σ _ : ℕ, ℝ) : ℝ :=
  (x.2 * (sin (y.1 * u m) * cos (t * u m) - cos (y.1 * u m) * sin (t * u m))
    - y.2 * (sin (x.1 * u m) * cos (t * u m) - cos (x.1 * u m) * sin (t * u m)))
    / (sin (y.1 * u m) * cos (x.1 * u m) - cos (y.1 * u m) * sin (x.1 * u m))

theorem join_eq (hm : 2 ≤ m) (t : ℕ) (l : ℝ × ℝ) {k k' : ℕ} (hk : k < 6 * m) (hk' : k' < 6 * m)
    (h : k ≠ k') : val m l t = join m t ⟨k, val m l k⟩ ⟨k', val m l k'⟩ := by
  unfold join
  rw [eq_div_iff (sin_diff_ne hm hk' hk h.symm)]
  simp only [val]; ring

/-- One generic point on axis `t`. -/
theorem step (hm : 2 ≤ m) (S : ℕ → Finset ℝ) (Λ : Finset (ℝ × ℝ)) (t : ℕ) :
    ∃ e, e ∉ S t ∧ ∀ l, cnt m (Function.update S t (insert e (S t))) l = cnt m S l ∨
      (cnt m (Function.update S t (insert e (S t))) l ≤ 2 ∧ l ∉ Λ) := by
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (S t ∪ (Λ.image (fun l => val m l t) ∪
    (((Finset.range (6 * m)).sigma S) ×ˢ ((Finset.range (6 * m)).sigma S)).image
      fun z => join m t z.1 z.2))
  simp only [Finset.mem_union, not_or] at he
  refine ⟨e, he.1, fun l => ?_⟩
  by_cases hv : val m l t = e
  · right
    refine ⟨?_, fun hl => he.2.1 (Finset.mem_image.2 ⟨l, hl, hv⟩)⟩
    have : (((Finset.range (6 * m)).filter fun k : ℕ =>
        val m l k ∈ Function.update S t (insert e (S t)) k).erase t).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k hk k' hk'
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk hk'
      rw [Function.update_of_ne hk.1] at hk
      rw [Function.update_of_ne hk'.1] at hk'
      by_contra hne
      apply he.2.2
      refine Finset.mem_image.2 ⟨(⟨k, val m l k⟩, ⟨k', val m l k'⟩), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_sigma, Finset.mem_range]
        exact ⟨hk.2, hk'.2⟩
      · rw [← join_eq hm t l hk.2.1 hk'.2.1 hne, hv]
    have h3 := Finset.pred_card_le_card_erase (s := (Finset.range (6 * m)).filter fun k : ℕ =>
        val m l k ∈ Function.update S t (insert e (S t)) k) (a := t)
    unfold cnt; omega
  · left
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro k _
    by_cases h : k = t
    · subst h; rw [Function.update_self, Finset.mem_insert, or_iff_right hv]
    · rw [Function.update_of_ne h]

theorem fill (hm : 2 ≤ m) (K : Finset ℕ) (M : ℕ) (Λ : Finset (ℝ × ℝ)) :
    ∀ (d : ℕ) (S₀ : ℕ → Finset ℝ), (∀ k ∈ K, (S₀ k).card ≤ M) → ∑ k ∈ K, (M - (S₀ k).card) = d →
    ∃ S : ℕ → Finset ℝ, (∀ k ∉ K, S k = S₀ k) ∧ (∀ k ∈ K, (S k).card = M) ∧
      ∀ l, cnt m S l = cnt m S₀ l ∨ (cnt m S l ≤ 2 ∧ l ∉ Λ) := by
  intro d
  induction d with
  | zero =>
    intro S₀ h h0
    rw [Finset.sum_eq_zero_iff] at h0
    exact ⟨S₀, fun _ _ => rfl, fun k hk => by have := h k hk; have := h0 k hk; omega, fun _ => Or.inl rfl⟩
  | succ d ih =>
    intro S₀ h h0
    obtain ⟨t, ht, ht0⟩ : ∃ t ∈ K, M - (S₀ t).card ≠ 0 := by
      by_contra hc; push Not at hc
      rw [Finset.sum_eq_zero hc] at h0; omega
    obtain ⟨e, he, hl⟩ := step hm S₀ Λ t
    have hc : (Function.update S₀ t (insert e (S₀ t)) t).card = (S₀ t).card + 1 := by
      rw [Function.update_self, Finset.card_insert_of_notMem he]
    have hs : ∑ k ∈ K, (M - (Function.update S₀ t (insert e (S₀ t)) k).card) = d := by
      rw [← Finset.add_sum_erase _ _ ht] at h0 ⊢
      rw [hc, Finset.sum_congr rfl (g := fun k => M - (S₀ k).card)]
      · omega
      · intro k hk; rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    obtain ⟨S, h1, h2, h3⟩ := ih (Function.update S₀ t (insert e (S₀ t))) (by
      intro k hk
      by_cases hkt : k = t
      · subst hkt; rw [hc]; omega
      · rw [Function.update_of_ne hkt]; exact h k hk) hs
    refine ⟨S, ?_, h2, ?_⟩
    · intro k hk; rw [h1 k hk, Function.update_of_ne (fun h => hk (by rw [h]; exact ht))]
    · intro l
      rcases h3 l with h3 | h3
      · rw [h3]; exact hl l
      · exact Or.inr h3

end OddC

end S_OddC_Fill

section S_Od3_Star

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

end S_Od3_Star

section S_Poly

namespace Poly
open Real Finset

/-- Monotonicity, `P` inside the circle. -/
lemma cos_in {ρ x x' a a' : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (e : ρ * cos x = cos a)
    (e' : ρ * cos x' = cos a') (sa : 0 < sin a) (sa' : 0 < sin a') (hx : sin (x - x') ≠ 0) :
    cos (x - x') < cos (a - a') := by
  have hη : 0 < 1 - ρ ^ 2 := by nlinarith
  have p1 := sin_sq_add_cos_sq x
  have p2 := sin_sq_add_cos_sq x'
  have q1 : sin a ^ 2 = sin x ^ 2 + (1 - ρ ^ 2) * cos x ^ 2 := by
    have := sin_sq_add_cos_sq a; rw [← e] at this; linarith
  have q2 : sin a' ^ 2 = sin x' ^ 2 + (1 - ρ ^ 2) * cos x' ^ 2 := by
    have := sin_sq_add_cos_sq a'; rw [← e'] at this; linarith
  have key : (sin a * sin a') ^ 2 = (sin x * sin x' + (1 - ρ ^ 2) * (cos x * cos x')) ^ 2
      + (1 - ρ ^ 2) * sin (x - x') ^ 2 := by
    rw [mul_pow, q1, q2, sin_sub]; ring
  have hpos : 0 < (1 - ρ ^ 2) * sin (x - x') ^ 2 := by positivity
  have h : sin x * sin x' + (1 - ρ ^ 2) * (cos x * cos x') < sin a * sin a' :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
  rw [cos_sub, cos_sub, ← e, ← e']
  nlinarith

/-- Monotonicity, `P` outside the circle. -/
lemma cos_out {ρ x x' a a' : ℝ} (h1 : 1 < ρ) (e : ρ * cos x = cos a)
    (e' : ρ * cos x' = cos a') (sa : 0 < sin a) (sa' : 0 < sin a') (sx : 0 < sin x)
    (sx' : 0 < sin x') (hx : sin (x - x') ≠ 0) :
    cos (a - a') < cos (x - x') := by
  have hη : 0 < ρ ^ 2 - 1 := by nlinarith
  have q1 : sin a ^ 2 = sin x ^ 2 - (ρ ^ 2 - 1) * cos x ^ 2 := by
    have := sin_sq_add_cos_sq a; rw [← e] at this; linarith [sin_sq_add_cos_sq x]
  have q2 : sin a' ^ 2 = sin x' ^ 2 - (ρ ^ 2 - 1) * cos x' ^ 2 := by
    have := sin_sq_add_cos_sq a'; rw [← e'] at this; linarith [sin_sq_add_cos_sq x']
  have key : (sin a * sin a') ^ 2 = (sin x * sin x' - (ρ ^ 2 - 1) * (cos x * cos x')) ^ 2
      - (ρ ^ 2 - 1) * sin (x - x') ^ 2 := by
    rw [mul_pow, q1, q2, sin_sub]; ring
  have hpos : 0 < (ρ ^ 2 - 1) * sin (x - x') ^ 2 := by positivity
  have r1 : (ρ ^ 2 - 1) * cos x ^ 2 < sin x ^ 2 := by nlinarith [pow_pos sa 2]
  have r2 : (ρ ^ 2 - 1) * cos x' ^ 2 < sin x' ^ 2 := by nlinarith [pow_pos sa' 2]
  have hp : 0 < sin x * sin x' - (ρ ^ 2 - 1) * (cos x * cos x') := by
    have : ((ρ ^ 2 - 1) * (cos x * cos x')) ^ 2 < (sin x * sin x') ^ 2 := by
      have := mul_lt_mul'' r1 r2 (by positivity) (by positivity)
      calc _ = (ρ ^ 2 - 1) * cos x ^ 2 * ((ρ ^ 2 - 1) * cos x' ^ 2) := by ring
        _ < _ := this
        _ = _ := by ring
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) this]
  have h : sin a * sin a' < sin x * sin x' - (ρ ^ 2 - 1) * (cos x * cos x') :=
    lt_of_pow_lt_pow_left₀ 2 hp.le (by linarith)
  rw [cos_sub, cos_sub, ← e, ← e']
  nlinarith

lemma cos_le_of_between {N : ℕ} (hN : 0 < N) {m r : ℤ} (h0 : 0 ≤ m) (h1 : m ≤ r)
    (h2 : r ≤ 2 * N - m) : cos (π * r / N) ≤ cos (π * m / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have a0 : (0 : ℝ) ≤ m := by exact_mod_cast h0
  have a1 : (m : ℝ) ≤ r := by exact_mod_cast h1
  have a2 : (r : ℝ) ≤ 2 * N - m := by exact_mod_cast h2
  have hp := pi_pos
  rcases le_total (r : ℝ) N with h | h
  · apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hN']; nlinarith
    · gcongr
  · have : cos (π * r / N) = cos (π * (2 * N - r) / N) := by
      rw [← cos_two_pi_sub]; congr 1; field_simp
    rw [this]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hN']; nlinarith
    · gcongr; linarith

lemma cos_int_mod {N : ℕ} (hN : 0 < N) (D : ℤ) :
    cos (π * (D % (2 * N) : ℤ) / N) = cos (π * D / N) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h : (D : ℝ) = (D % (2 * N) : ℤ) + 2 * N * (D / (2 * N) : ℤ) := by
    exact_mod_cast (Int.emod_add_mul_ediv D (2 * N)).symm
  have : π * D / N = π * (D % (2 * N) : ℤ) / N + (D / (2 * N) : ℤ) * (2 * π) := by
    conv_lhs => rw [h]
    field_simp
  rw [this, cos_add_int_mul_two_pi]

/-- (C) for odd `D`. -/
lemma cos_odd {N : ℕ} (hN : 0 < N) {D : ℤ} (h : D % 2 = 1) :
    cos (π * D / N) ≤ cos (π * (1 : ℤ) / N) := by
  rw [← cos_int_mod hN D]
  have a := Int.emod_nonneg D (b := 2 * N) (by omega)
  have b := Int.emod_lt_of_pos D (b := 2 * N) (by omega)
  have c : D % (2 * N) % 2 = 1 := by rw [Int.emod_emod_of_dvd _ (dvd_mul_right 2 (N : ℤ))]; exact h
  exact cos_le_of_between hN (by omega) (by omega) (by omega)

/-- (C) for even `D`. -/
lemma cos_even {N : ℕ} (hN : 0 < N) {D : ℤ} (h : D % 2 = 0) (h0 : D % (2 * N) ≠ 0) :
    cos (π * D / N) ≤ cos (π * (2 : ℤ) / N) := by
  rw [← cos_int_mod hN D]
  have a := Int.emod_nonneg D (b := 2 * N) (by omega)
  have b := Int.emod_lt_of_pos D (b := 2 * N) (by omega)
  have c : D % (2 * N) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (dvd_mul_right 2 (N : ℤ))]; exact h
  exact cos_le_of_between hN (by omega) (by omega) (by omega)

lemma sin_d {N : ℕ} {d : ℤ} (h0 : 0 < d) (h1 : d < N) : 0 < sin (π * d / N) := by
  have a0 : (0 : ℝ) < d := by exact_mod_cast h0
  have a1 : (d : ℝ) < N := by exact_mod_cast h1
  have hN : (0 : ℝ) < N := a0.trans a1
  have hp := pi_pos
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hN]; nlinarith

/-- `sin (D π / N) ≠ 0` unless `N ∣ D`. -/
lemma sin_ne {N : ℕ} (hN : 0 < N) {D : ℤ} (h : ¬ (N : ℤ) ∣ D) : sin (π * D / N) ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
  have hN' : (N : ℝ) ≠ 0 := by positivity
  apply h
  refine ⟨n, ?_⟩
  have : (D : ℝ) = N * n := by
    field_simp at hn
    linarith
  exact_mod_cast this

lemma cos_d_inj {N : ℕ} {d d' : ℤ} (h0 : 0 < d) (h1 : d < N) (h0' : 0 < d') (h1' : d' < N)
    (h : cos (π * d / N) = cos (π * d' / N)) : d = d' := by
  have a0 : (0 : ℝ) < d := by exact_mod_cast h0
  have a1 : (d : ℝ) < N := by exact_mod_cast h1
  have b0 : (0 : ℝ) < d' := by exact_mod_cast h0'
  have b1 : (d' : ℝ) < N := by exact_mod_cast h1'
  have hN : (0 : ℝ) < N := a0.trans a1
  have hp := pi_pos
  have := injOn_cos ⟨by positivity, by rw [div_le_iff₀ hN]; nlinarith⟩
    ⟨by positivity, by rw [div_le_iff₀ hN]; nlinarith⟩ h
  field_simp at this
  exact_mod_cast this

/-- Condition (*). -/
def Sol (N : ℕ) (ρ α : ℝ) (k d : ℤ) : Prop :=
  0 < d ∧ d < N ∧ (k - d) % 2 = 0 ∧ ρ * cos (α + π * k / N) = cos (π * d / N)

lemma Sol.shift {N : ℕ} {ρ α : ℝ} {k d : ℤ} (h : Sol N ρ α k d) :
    Sol N ρ α (k + N) (N - d) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  refine ⟨by omega, by omega, by omega, ?_⟩
  have e1 : α + π * ((k + N : ℤ) : ℝ) / N = α + π * k / N + π := by push_cast; field_simp; ring
  have e2 : π * ((N - d : ℤ) : ℝ) / N = π - π * d / N := by push_cast; field_simp
  rw [e1, e2, cos_add_pi, cos_pi_sub, ← h3]; ring

lemma Sol.shift' {N : ℕ} {ρ α : ℝ} {k d : ℤ} (h : Sol N ρ α (k + N) d) :
    Sol N ρ α k (N - d) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  refine ⟨by omega, by omega, by omega, ?_⟩
  have e1 : α + π * ((k + N : ℤ) : ℝ) / N = α + π * k / N + π := by push_cast; field_simp; ring
  have e2 : π * ((N - d : ℤ) : ℝ) / N = π - π * d / N := by push_cast; field_simp
  rw [e1, cos_add_pi] at h3
  rw [e2, cos_pi_sub, ← h3]; ring

lemma sub_eq (N : ℕ) (α : ℝ) (k k' : ℤ) :
    (α + π * k / N) - (α + π * k' / N) = π * ((k - k' : ℤ) : ℝ) / N := by push_cast; ring
lemma sub_eq' (N : ℕ) (k k' : ℤ) :
    π * k / N - π * k' / N = π * ((k - k' : ℤ) : ℝ) / N := by push_cast; ring

lemma in_lt {N : ℕ} {ρ α : ℝ} (hr0 : 0 ≤ ρ) (hr : ρ < 1) {k d k' d' : ℤ} (h : Sol N ρ α k d)
    (h' : Sol N ρ α k' d') (hk : ¬ (N : ℤ) ∣ k - k') :
    cos (π * ((k - k' : ℤ) : ℝ) / N) < cos (π * ((d - d' : ℤ) : ℝ) / N) := by
  have hN : 0 < N := by have := h.1; have := h.2.1; omega
  have := cos_in hr0 hr h.2.2.2 h'.2.2.2 (sin_d h.1 h.2.1) (sin_d h'.1 h'.2.1)
    (by rw [sub_eq]; exact sin_ne hN hk)
  rwa [sub_eq, sub_eq'] at this

lemma in_one {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 ≤ ρ) (hr : ρ < 1) {k d d' : ℤ}
    (h : Sol N ρ α (k + 1) d) (h' : Sol N ρ α k d') : False := by
  have e : k + 1 - k = 1 := by ring
  have := in_lt hr0 hr h h' (by rw [e]; intro hd; have := Int.le_of_dvd (by norm_num) hd; omega)
  rw [e] at this
  have h2 := cos_odd (N := N) (by omega) (D := d - d')
    (by have := h.2.2.1; have := h'.2.2.1; omega)
  linarith

lemma in_two {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 ≤ ρ) (hr : ρ < 1) {k d d' : ℤ}
    (h : Sol N ρ α (k + 2) d) (h' : Sol N ρ α k d') : d = d' := by
  by_contra hne
  have e : k + 2 - k = 2 := by ring
  have := in_lt hr0 hr h h' (by rw [e]; intro hd; have := Int.le_of_dvd (by norm_num) hd; omega)
  rw [e] at this
  obtain ⟨a1, a2, a3, -⟩ := h
  obtain ⟨b1, b2, b3, -⟩ := h'
  have h2 := cos_even (N := N) (by omega) (D := d - d') (by omega) (by
    intro h0
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
    have : q = 0 := by
      by_contra hq0
      rcases lt_or_gt_of_ne hq0 with h | h
      · nlinarith
      · nlinarith
    subst this; omega)
  linarith

lemma in_three {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 < ρ) (hr : ρ < 1) {k d d' d'' : ℤ}
    (h : Sol N ρ α k d) (h' : Sol N ρ α (k + 2) d') (h'' : Sol N ρ α (k + 4) d'') : False := by
  have e1 := in_two hN hr0.le hr h' h
  have e2 := in_two (k := k + 2) hN hr0.le hr (by rw [show k + 2 + 2 = k + 4 by ring]; exact h'') h'
  subst e2; subst e1
  have hN' : (0 : ℝ) < N := by positivity
  set x := α + π * ((k + 2 : ℤ) : ℝ) / N with hx
  set v := π * ((2 : ℤ) : ℝ) / N with hv
  have f1 : α + π * (k : ℝ) / N = x - v := by rw [hx, hv]; push_cast; ring
  have f2 : α + π * ((k + 4 : ℤ) : ℝ) / N = x + v := by rw [hx, hv]; push_cast; ring
  have g1 := h.2.2.2
  have g2 := h'.2.2.2
  have g3 := h''.2.2.2
  rw [f1] at g1; rw [f2] at g3
  have c1 : cos (x - v) = cos x := mul_left_cancel₀ hr0.ne' (g1.trans g2.symm)
  have c3 : cos (x + v) = cos x := mul_left_cancel₀ hr0.ne' (g3.trans g2.symm)
  rw [cos_sub] at c1; rw [cos_add] at c3
  have sv : 0 < sin v := sin_d (by norm_num) (by omega)
  have z1 : sin x = 0 := by
    have : sin x * sin v = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right sv.ne'
  have z2 : cos x = 0 := by
    have : cos x * (1 - cos v) = 0 := by linarith
    refine (mul_eq_zero.1 this).resolve_right ?_
    intro hc
    have := sin_sq_add_cos_sq v
    rw [show cos v = 1 by linarith] at this
    nlinarith
  have := sin_sq_add_cos_sq x
  rw [z1, z2] at this; norm_num at this

/-- Outside: normalised solutions have `d`-gaps at least 3. -/
lemma out_gap {N : ℕ} {ρ α : ℝ} (hr : 1 < ρ) {k d k' d' : ℤ} (h : Sol N ρ α k d)
    (h' : Sol N ρ α k' d') (s : 0 < sin (α + π * k / N)) (s' : 0 < sin (α + π * k' / N))
    (hk : ¬ (N : ℤ) ∣ k - k') : 3 ≤ |d - d'| := by
  have hN : 0 < N := by have := h.1; have := h.2.1; omega
  have := cos_out hr h.2.2.2 h'.2.2.2 (sin_d h.1 h.2.1) (sin_d h'.1 h'.2.1) s s'
    (by rw [sub_eq]; exact sin_ne hN hk)
  rw [sub_eq, sub_eq'] at this
  have p1 := h.2.2.1
  have p2 := h'.2.2.1
  by_contra hlt
  have hc : cos (π * ((d - d' : ℤ) : ℝ) / N) = cos (π * ((|d - d'| : ℤ) : ℝ) / N) := by
    rcases abs_choice (d - d') with e | e <;> rw [e]
    rw [← cos_neg]; congr 1; push_cast; ring
  rw [hc] at this
  have h3 : |d - d'| = 0 ∨ |d - d'| = 1 ∨ |d - d'| = 2 := by
    have := abs_nonneg (d - d'); omega
  have habs : |d - d'| % 2 = (d - d') % 2 := by
    rcases abs_choice (d - d') with e | e <;> rw [e]; omega
  rcases h3 with e | e | e <;> rw [e] at this habs
  · simp only [Int.cast_zero, mul_zero, zero_div, cos_zero] at this
    linarith [cos_le_one (π * ((k - k' : ℤ) : ℝ) / N)]
  · linarith [cos_odd hN (D := k - k') (by omega)]
  · linarith [cos_even hN (D := k - k') (by omega)
      (fun h0 => hk ((dvd_mul_left (N : ℤ) 2).trans (Int.dvd_of_emod_eq_zero h0)))]

/-! ### Counting -/

lemma sum_shift {N : ℕ} (f : ℕ → ℕ) (hf : ∀ k, f (k + N) = f k) (i : ℕ) :
    ∑ k ∈ range N, f (k + i) = ∑ k ∈ range N, f k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun k => f (k + i)) N
    have h2 := sum_range_succ' (fun k => f (k + i)) N
    have h3 : f (N + i) = f (0 + i) := by rw [add_comm N i, hf, zero_add]
    have h4 : ∑ k ∈ range N, f (k + (i + 1)) = ∑ k ∈ range N, f (k + 1 + i) :=
      sum_congr rfl fun k _ => by congr 1; ring
    omega

/-- A periodic set with no two neighbours and no `k, k+2, k+4` has density at most 2/5. -/
lemma window {N : ℕ} (p : ℕ → Prop) [DecidablePred p] (hp : ∀ k, p (k + N) ↔ p k)
    (h1 : ∀ k, p k → ¬ p (k + 1)) (h2 : ∀ k, p k → p (k + 2) → ¬ p (k + 4)) :
    5 * #{k ∈ range N | p k} ≤ 2 * N := by
  set f : ℕ → ℕ := fun k => if p k then 1 else 0 with hf
  have hper : ∀ k, f (k + N) = f k := fun k => by simp only [hf, hp]
  have hw : ∀ k, f (k + 0) + f (k + 1) + f (k + 2) + f (k + 3) + f (k + 4) ≤ 2 := by
    intro k
    have a0 := h1 k
    have a1 := h1 (k + 1)
    have a2 := h1 (k + 2)
    have a3 := h1 (k + 3)
    have b := h2 k
    simp only [hf, add_zero]
    simp only [add_assoc, Nat.reduceAdd] at a1 a2 a3
    split_ifs <;> first | omega | (exfalso; tauto)
  have hs := sum_le_sum fun k (_ : k ∈ range N) => hw k
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hs
  rw [sum_shift f hper, sum_shift f hper, sum_shift f hper, sum_shift f hper,
    sum_shift f hper] at hs
  rw [card_filter]
  change 5 * ∑ k ∈ range N, f k ≤ 2 * N
  omega

lemma good_in {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 < ρ) (hr : ρ < 1) (G : Finset ℕ)
    (hG : ∀ k ∈ G, k < N ∧ ∃ d, Sol N ρ α k d) : 5 * #G ≤ 2 * N := by
  classical
  have := window (N := N) (fun k : ℕ => ∃ d, Sol N ρ α k d)
    (fun k => ⟨fun ⟨d, h⟩ => ⟨N - d, by push_cast at h; exact h.shift'⟩,
      fun ⟨d, h⟩ => ⟨N - d, by push_cast; exact h.shift⟩⟩)
    (fun k ⟨d, h⟩ ⟨d', h'⟩ => in_one hN hr0.le hr (by push_cast at h'; exact h') h)
    (fun k ⟨d, h⟩ ⟨d', h'⟩ ⟨d'', h''⟩ => in_three hN hr0 hr h (by push_cast at h'; exact h')
      (by push_cast at h''; exact h''))
  have hsub : G ⊆ {k ∈ range N | ∃ d, Sol N ρ α ((k : ℕ) : ℤ) d} := fun k hk => by
    rw [mem_filter, mem_range]; exact hG k hk
  have := card_le_card hsub
  omega

lemma good_out {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr : 1 < ρ) (G : Finset ℕ)
    (hG : ∀ k ∈ G, k < N ∧ ∃ d, Sol N ρ α k d) : 5 * #G ≤ 2 * N := by
  classical
  have hnorm : ∀ k ∈ G, ∃ k' d : ℤ, Sol N ρ α k' d ∧ 0 < sin (α + π * k' / N) ∧
      (k' = k ∨ k' = k + N) := by
    intro k hk
    obtain ⟨-, d, h⟩ := hG k hk
    have hs0 : sin (α + π * ((k : ℤ) : ℝ) / N) ≠ 0 := by
      intro h0
      have a := sin_sq_add_cos_sq (α + π * ((k : ℤ) : ℝ) / N)
      have b := sin_sq_add_cos_sq (π * (d : ℝ) / N)
      rw [← h.2.2.2] at b
      rw [h0] at a
      rw [mul_pow, show cos (α + π * ((k : ℤ) : ℝ) / N) ^ 2 = 1 by linarith, mul_one] at b
      nlinarith [sq_nonneg (sin (π * (d : ℝ) / N))]
    rcases lt_or_gt_of_ne hs0 with hs | hs
    · refine ⟨k + N, N - d, h.shift, ?_, Or.inr rfl⟩
      have hN' : (N : ℝ) ≠ 0 := by positivity
      have e1 : α + π * (((k : ℤ) + N : ℤ) : ℝ) / N = α + π * ((k : ℤ) : ℝ) / N + π := by
        push_cast; field_simp; ring
      rw [e1, sin_add_pi]; linarith
    · exact ⟨k, d, h, hs, Or.inl rfl⟩
  choose! K D hK using hnorm
  have hmaps : ∀ k ∈ G, ((D k - 1) / 3).toNat ∈ range ((N + 1) / 3) := by
    intro k hk
    obtain ⟨⟨a, b, -⟩, -⟩ := hK k hk
    rw [mem_range]; omega
  have hinj : Set.InjOn (fun k => ((D k - 1) / 3).toNat) (G : Set ℕ) := by
    intro k hk k' hk' he
    by_contra hne
    have hk := mem_coe.1 hk
    have hk' := mem_coe.1 hk'
    obtain ⟨h, s, c⟩ := hK k hk
    obtain ⟨h', s', c'⟩ := hK k' hk'
    have l := (hG k hk).1
    have l' := (hG k' hk').1
    have g := out_gap hr h h' s s' (by
      rintro ⟨q, hq⟩
      have hd : (N : ℤ) ∣ (k : ℤ) - k' := by
        rcases c with c | c <;> rcases c' with c' | c' <;> rw [c, c'] at hq
        · exact ⟨q, hq⟩
        · exact ⟨q + 1, by linarith⟩
        · exact ⟨q - 1, by linarith⟩
        · exact ⟨q, by linarith⟩
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega)
    have a := h.1
    have a' := h'.1
    simp only at he
    rcases abs_choice (D k - D k') with e | e <;> rw [e] at g <;> omega
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at this
  omega

lemma no_good_one {N : ℕ} {α : ℝ} (hv : ∀ e : ℤ, cos (α + 2 * π * e / N) ≠ 1) {k d : ℤ}
    (h : Sol N 1 α k d) : False := by
  obtain ⟨-, -, h2, h3⟩ := h
  rw [one_mul, Real.cos_eq_cos_iff] at h3
  obtain ⟨n, hn | hn⟩ := h3
  · obtain ⟨e, he⟩ : ∃ e, k = d + 2 * e := ⟨(k - d) / 2, by omega⟩
    apply hv e
    have : α + 2 * π * e / N = ((-n : ℤ) : ℝ) * (2 * π) := by
      rw [he] at hn; push_cast at hn ⊢
      have : π * ((d : ℝ) + 2 * e) / N = π * d / N + 2 * π * e / N := by ring
      linarith
    rw [this, cos_int_mul_two_pi]
  · obtain ⟨e, he⟩ : ∃ e, k = 2 * e - d := ⟨(k + d) / 2, by omega⟩
    apply hv e
    have : α + 2 * π * e / N = (n : ℝ) * (2 * π) := by
      rw [he] at hn; push_cast at hn ⊢
      have : π * (2 * (e : ℝ) - d) / N = 2 * π * e / N - π * d / N := by ring
      linarith
    rw [this, cos_int_mul_two_pi]

/-- Dual form: at most `2N/5` chords of a regular `N`-gon pass through a point that is neither
the centre nor a vertex. -/
theorem pairs_bound {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 < ρ)
    (hv : ρ = 1 → ∀ e : ℤ, cos (α + 2 * π * e / N) ≠ 1) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ q ∈ Q, q.1 < q.2 ∧ q.2 < N ∧
      ρ * cos (α + π * (q.1 + q.2) / N) = cos (π * (q.2 - q.1) / N)) :
    5 * #Q ≤ 2 * N := by
  classical
  have hS : ∀ q ∈ Q, Sol N ρ α ((q.1 : ℤ) + q.2) ((q.2 : ℤ) - q.1) := by
    intro q hq
    obtain ⟨a, b, c⟩ := hQ q hq
    refine ⟨by omega, by omega, by omega, ?_⟩
    push_cast; exact c
  have hinj : Set.InjOn (fun q : ℕ × ℕ => (q.1 + q.2) % N) (Q : Set (ℕ × ℕ)) := by
    have aux : ∀ q ∈ Q, ∀ q' ∈ Q, q.1 + q.2 = q'.1 + q'.2 + N → False := by
      intro q hq q' hq' he
      obtain ⟨a, b, -⟩ := hQ q hq
      obtain ⟨a', b', -⟩ := hQ q' hq'
      have h := hS q hq
      have h' := (hS q' hq').shift
      rw [show (q.1 : ℤ) + q.2 = q'.1 + q'.2 + N by exact_mod_cast he] at h
      have := cos_d_inj h.1 h.2.1 h'.1 h'.2.1 (h.2.2.2.symm.trans h'.2.2.2)
      omega
    intro q hq q' hq' he
    have hq := mem_coe.1 hq
    have hq' := mem_coe.1 hq'
    obtain ⟨a, b, -⟩ := hQ q hq
    obtain ⟨a', b', -⟩ := hQ q' hq'
    simp only at he
    have hsum : q.1 + q.2 = q'.1 + q'.2 := by
      have c1 : (q.1 + q.2) % N = if q.1 + q.2 < N then q.1 + q.2 else q.1 + q.2 - N := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have c2 : (q'.1 + q'.2) % N =
          if q'.1 + q'.2 < N then q'.1 + q'.2 else q'.1 + q'.2 - N := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [c1, c2] at he
      split_ifs at he
      · exact he
      · exact (aux q' hq' q hq (by omega)).elim
      · exact (aux q hq q' hq' (by omega)).elim
      · omega
    have h := hS q hq
    have h' := hS q' hq'
    rw [show (q.1 : ℤ) + q.2 = q'.1 + q'.2 by exact_mod_cast hsum] at h
    have := cos_d_inj h.1 h.2.1 h'.1 h'.2.1 (h.2.2.2.symm.trans h'.2.2.2)
    ext <;> omega
  rw [← card_image_of_injOn hinj]
  have hG : ∀ k ∈ Q.image (fun q : ℕ × ℕ => (q.1 + q.2) % N),
      k < N ∧ ∃ d, Sol N ρ α ((k : ℕ) : ℤ) d := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
    obtain ⟨a, b, -⟩ := hQ q hq
    have h := hS q hq
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    by_cases hlt : q.1 + q.2 < N
    · simp only [Nat.mod_eq_of_lt hlt]
      exact ⟨_, by push_cast; exact h⟩
    · have e : (q.1 + q.2) % N = q.1 + q.2 - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [e]
      refine ⟨_, Sol.shift' (d := (q.2 : ℤ) - q.1) ?_⟩
      rw [show ((q.1 + q.2 - N : ℕ) : ℤ) + N = q.1 + q.2 by omega]
      exact h
  rcases lt_trichotomy ρ 1 with h | h | h
  · exact good_in hN hr0 h _ hG
  · subst h
    have : Q.image (fun q : ℕ × ℕ => (q.1 + q.2) % N) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨-, d, hd⟩ := hG k hk
      exact no_good_one (hv rfl) hd
    rw [this]; simp
  · exact good_out hN h _ hG

/-! ### The statement for lines -/

/-- Direction of the `i`-th normal. -/
noncomputable def ang (N : ℕ) (φ : ℝ) (i : ℕ) : ℝ := φ + 2 * π * i / N

/-- A point `(X : Y : Z)` on star lines `i < j` is `w (cos s, sin s, cos δ / r)`. -/
lemma meet {N i j : ℕ} {φ r X Y Z : ℝ} (hij : i < j) (hj : j < N) (hr : r ≠ 0)
    (h1 : cos (ang N φ i) * X + sin (ang N φ i) * Y = r * Z)
    (h2 : cos (ang N φ j) * X + sin (ang N φ j) * Y = r * Z) :
    ∃ w, X = w * cos (φ + π * (i + j) / N) ∧ Y = w * sin (φ + π * (i + j) / N) ∧
      Z = w * (cos (π * (j - i) / N) / r) := by
  have hs : 0 < sin (π * ((j : ℝ) - i) / N) := by
    have := sin_d (N := N) (d := (j : ℤ) - i) (by omega) (by omega)
    push_cast at this; exact this
  set s := φ + π * ((i : ℝ) + j) / N with hsdef
  set δ := π * ((j : ℝ) - i) / N with hd
  have e1 : ang N φ i = s - δ := by rw [ang, hsdef, hd]; ring
  have e2 : ang N φ j = s + δ := by rw [ang, hsdef, hd]; ring
  rw [e1, cos_sub, sin_sub] at h1
  rw [e2, cos_add s δ, sin_add s δ] at h2
  have k1 : cos s * Y - sin s * X = 0 := by
    have : sin δ * (cos s * Y - sin s * X) = 0 := by linear_combination (h2 - h1) / 2
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  have k2 : (cos s * X + sin s * Y) * cos δ = r * Z := by linear_combination (h2 + h1) / 2
  have p := sin_sq_add_cos_sq s
  refine ⟨cos s * X + sin s * Y, ?_, ?_, ?_⟩
  · linear_combination (-X) * p - sin s * k1
  · linear_combination (-Y) * p + cos s * k1
  · field_simp; linarith

/-- **Lemma 3.3** (homogeneous form, points at infinity allowed). The star consists of the
`N ≥ 5` lines `cos θ_i x + sin θ_i y = r z`, `θ_i = φ + 2πi/N`. The line `a x + b y = c z` is not
the line at infinity, does not pass through `O = (0:0:1)` and is not a line of the star. Then at
most `2N/5` of its points lie on two lines of the star. -/
theorem star_bound {ι : Type*} {N : ℕ} (hN : 5 ≤ N) {φ r a b c : ℝ} (hr : r ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0)
    (hl : ∀ i < N, ¬ ∃ t : ℝ, a = t * cos (ang N φ i) ∧ b = t * sin (ang N φ i) ∧ c = t * r)
    (T : Finset ι) (X Y Z : ι → ℝ)
    (hne : ∀ p ∈ T, X p ≠ 0 ∨ Y p ≠ 0 ∨ Z p ≠ 0)
    (hdiff : ∀ p ∈ T, ∀ q ∈ T,
      (∃ t : ℝ, X q = t * X p ∧ Y q = t * Y p ∧ Z q = t * Z p) → p = q)
    (hon : ∀ p ∈ T, a * X p + b * Y p = c * Z p)
    (hT : ∀ p ∈ T, ∃ i < N, ∃ j < N, i ≠ j ∧
      cos (ang N φ i) * X p + sin (ang N φ i) * Y p = r * Z p ∧
      cos (ang N φ j) * X p + sin (ang N φ j) * Y p = r * Z p) :
    5 * #T ≤ 2 * N := by
  classical
  -- polar form of the pole of the line
  set P : ℂ := ⟨r * a / c, r * b / c⟩ with hP
  have hP0 : P ≠ 0 := by
    intro h
    have h1 : r * a / c = 0 := congrArg Complex.re h
    have h2 : r * b / c = 0 := congrArg Complex.im h
    rcases hab with h | h
    · exact div_ne_zero (mul_ne_zero hr h) hc h1
    · exact div_ne_zero (mul_ne_zero hr h) hc h2
  set ρ := ‖P‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hP0
  have hA : r * a / c = ρ * cos P.arg := (Complex.norm_mul_cos_arg P).symm
  have hB : r * b / c = ρ * sin P.arg := (Complex.norm_mul_sin_arg P).symm
  set ψ := P.arg
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hv : ρ = 1 → ∀ e : ℤ, cos (φ - ψ + 2 * π * e / N) ≠ 1 := by
    intro h1 e he
    rw [h1, one_mul] at hA hB
    have m0 := Int.emod_nonneg e (b := (N : ℤ)) (by omega)
    have m1 := Int.emod_lt_of_pos e (b := (N : ℤ)) (by omega)
    obtain ⟨i, hie⟩ := Int.eq_ofNat_of_zero_le m0
    have hdm : (e : ℝ) = i + N * (e / N : ℤ) := by
      have := Int.emod_add_mul_ediv e N
      rw [hie] at this
      exact_mod_cast this.symm
    have e1 : φ - ψ + 2 * π * e / N = (ang N φ i - ψ) + (e / N : ℤ) * (2 * π) := by
      rw [ang, hdm]; field_simp; ring
    rw [e1, cos_add_int_mul_two_pi, cos_sub] at he
    have p1 := sin_sq_add_cos_sq (ang N φ i)
    have p2 := sin_sq_add_cos_sq ψ
    have hz : (cos (ang N φ i) - cos ψ) ^ 2 + (sin (ang N φ i) - sin ψ) ^ 2 = 0 := by
      linear_combination p1 + p2 - 2 * he
    have c1 : cos ψ = cos (ang N φ i) := by
      nlinarith [sq_nonneg (cos (ang N φ i) - cos ψ), sq_nonneg (sin (ang N φ i) - sin ψ)]
    have c2 : sin ψ = sin (ang N φ i) := by
      nlinarith [sq_nonneg (cos (ang N φ i) - cos ψ), sq_nonneg (sin (ang N φ i) - sin ψ)]
    refine hl i (by omega) ⟨c / r, ?_, ?_, ?_⟩
    · rw [← c1, ← hA]; field_simp
    · rw [← c2, ← hB]; field_simp
    · field_simp
  have hT' : ∀ p ∈ T, ∃ i j : ℕ, ∃ w : ℝ, i < j ∧ j < N ∧ w ≠ 0 ∧
      X p = w * cos (φ + π * (i + j) / N) ∧ Y p = w * sin (φ + π * (i + j) / N) ∧
      Z p = w * (cos (π * (j - i) / N) / r) := by
    intro p hp
    have fin : ∀ i j : ℕ, i < j → j < N →
        cos (ang N φ i) * X p + sin (ang N φ i) * Y p = r * Z p →
        cos (ang N φ j) * X p + sin (ang N φ j) * Y p = r * Z p → ∃ w, i < j ∧ j < N ∧ w ≠ 0 ∧
        X p = w * cos (φ + π * (i + j) / N) ∧ Y p = w * sin (φ + π * (i + j) / N) ∧
        Z p = w * (cos (π * (j - i) / N) / r) := by
      intro i j hij hj h1 h2
      obtain ⟨w, x, y, z⟩ := meet hij hj hr h1 h2
      refine ⟨w, hij, hj, ?_, x, y, z⟩
      rintro rfl
      rw [zero_mul] at x y z
      rcases hne p hp with h | h | h
      exacts [h x, h y, h z]
    obtain ⟨i, hi, j, hj, hij, h1, h2⟩ := hT p hp
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, fin i j h hj h1 h2⟩
    · exact ⟨j, i, fin j i h hi h2 h1⟩
  choose! I J w hIJ hJ hw hX hY hZ using hT'
  have hinj : Set.InjOn (fun p => (I p, J p)) (T : Set ι) := by
    intro p hp q hq he
    have hp := mem_coe.1 hp
    have hq := mem_coe.1 hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    have w0 := hw p hp
    refine hdiff p hp q hq ⟨w q / w p, ?_, ?_, ?_⟩
    · rw [hX p hp, hX q hq, e1, e2]; field_simp
    · rw [hY p hp, hY q hq, e1, e2]; field_simp
    · rw [hZ p hp, hZ q hq, e1, e2]; field_simp
  rw [← card_image_of_injOn hinj]
  apply pairs_bound (α := φ - ψ) hN hρ0 hv
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
  refine ⟨hIJ p hp, hJ p hp, ?_⟩
  have h := hon p hp
  rw [hX p hp, hY p hp, hZ p hp] at h
  simp only
  set s := φ + π * ((I p : ℝ) + J p) / N with hs
  set C := cos (π * ((J p : ℝ) - I p) / N)
  have h' : a * cos s + b * sin s = c * (C / r) :=
    mul_left_cancel₀ (hw p hp) (by linear_combination h)
  have e : φ - ψ + π * ((I p : ℝ) + J p) / N = s - ψ := by rw [hs]; ring
  rw [e, cos_sub]
  calc ρ * (cos s * cos ψ + sin s * sin ψ)
      = (ρ * cos ψ) * cos s + (ρ * sin ψ) * sin s := by ring
    _ = r / c * (a * cos s + b * sin s) := by rw [← hA, ← hB]; ring
    _ = C := by rw [h']; field_simp

/-- Affine form: finite points only. -/
theorem star_bound_affine {N : ℕ} (hN : 5 ≤ N) {φ r a b c : ℝ} (hr : r ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0)
    (hl : ∀ i < N, ¬ ∃ t : ℝ, a = t * cos (ang N φ i) ∧ b = t * sin (ang N φ i) ∧ c = t * r)
    (T : Finset (ℝ × ℝ)) (hon : ∀ p ∈ T, a * p.1 + b * p.2 = c)
    (hT : ∀ p ∈ T, ∃ i < N, ∃ j < N, i ≠ j ∧
      cos (ang N φ i) * p.1 + sin (ang N φ i) * p.2 = r ∧
      cos (ang N φ j) * p.1 + sin (ang N φ j) * p.2 = r) :
    5 * #T ≤ 2 * N := by
  refine star_bound hN hr hab hc hl T Prod.fst Prod.snd (fun _ => 1)
    (fun _ _ => Or.inr (Or.inr one_ne_zero)) ?_ (fun p hp => by rw [mul_one]; exact hon p hp)
    (fun p hp => by simpa only [mul_one] using hT p hp)
  rintro p - q - ⟨t, h1, h2, h3⟩
  have : t = 1 := by linarith
  subst this
  ext <;> linarith

/-- Blueprint form (`Main_Few`): a point is (axis `k`, signed inverse distance `q`), the line is
`q = A cos ku + B sin ku`, `u = π/N`, and the star of normal parity `c ∈ {0,1}` at distance `R` has
on axis `k` the double points `q = cos (ju) / R` with `0 < j < N`, `j ≡ k + c mod 2`. A line that is
not the line at infinity and not a star line meets at most `2N/5` axes in such a point. -/
theorem axes_bound {N c : ℕ} (hN : 5 ≤ N) (hc : c < 2) {R A B : ℝ} (hR : R ≠ 0)
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (hl : ∀ g : ℤ, g % 2 = c → ¬ (A = cos (π * g / N) / R ∧ B = sin (π * g / N) / R))
    (G : Finset ℕ) (hG : ∀ k ∈ G, k < N ∧ ∃ j : ℕ, 0 < j ∧ j < N ∧ j % 2 = (k + c) % 2 ∧
      A * cos (π * k / N) + B * sin (π * k / N) = cos (π * j / N) / R) :
    5 * #G ≤ 2 * N := by
  classical
  set P : ℂ := ⟨R * A, R * B⟩ with hP
  have hP0 : P ≠ 0 := by
    intro h
    have h1 : R * A = 0 := congrArg Complex.re h
    have h2 : R * B = 0 := congrArg Complex.im h
    rcases hAB with h | h
    · exact mul_ne_zero hR h h1
    · exact mul_ne_zero hR h h2
  set ρ := ‖P‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hP0
  have hA : R * A = ρ * cos P.arg := (Complex.norm_mul_cos_arg P).symm
  have hB : R * B = ρ * sin P.arg := (Complex.norm_mul_sin_arg P).symm
  set ψ := P.arg
  set α := -ψ - π * c / N with hα
  have hS : ∀ k ∈ G, ∃ d, Sol N ρ α ((k : ℤ) + c) d := by
    intro k hk
    obtain ⟨-, j, j0, j1, j2, h⟩ := hG k hk
    refine ⟨j, by omega, by omega, by omega, ?_⟩
    have e : α + π * (((k : ℤ) + c : ℤ) : ℝ) / N = π * k / N - ψ := by
      rw [hα]; push_cast; ring
    rw [e, cos_sub]
    push_cast
    calc ρ * (cos (π * k / N) * cos ψ + sin (π * k / N) * sin ψ)
        = (ρ * cos ψ) * cos (π * k / N) + (ρ * sin ψ) * sin (π * k / N) := by ring
      _ = R * (A * cos (π * k / N) + B * sin (π * k / N)) := by rw [← hA, ← hB]; ring
      _ = cos (π * j / N) := by rw [h]; field_simp
  set f : ℕ → ℕ := fun k => if k + c < N then k + c else k + c - N with hf
  have hinj : Set.InjOn f (G : Set ℕ) := by
    intro k hk k' hk' he
    have l := (hG k (mem_coe.1 hk)).1
    have l' := (hG k' (mem_coe.1 hk')).1
    simp only [hf] at he
    split_ifs at he <;> omega
  rw [← card_image_of_injOn hinj]
  have hG' : ∀ k ∈ G.image f, k < N ∧ ∃ d, Sol N ρ α ((k : ℕ) : ℤ) d := by
    intro k hk
    obtain ⟨k, hkG, rfl⟩ := mem_image.1 hk
    have l := (hG k hkG).1
    obtain ⟨d, h⟩ := hS k hkG
    simp only [hf]
    split_ifs with hlt
    · exact ⟨hlt, d, by push_cast; exact h⟩
    · refine ⟨by omega, N - d, Sol.shift' ?_⟩
      rw [show ((k + c - N : ℕ) : ℤ) + N = k + c by omega]
      exact h
  rcases lt_trichotomy ρ 1 with h | h | h
  · exact good_in hN hρ0 h _ hG'
  · have hv : ∀ e : ℤ, cos (α + 2 * π * e / N) ≠ 1 := by
      intro e he
      rw [h, one_mul] at hA hB
      have e1 : α + 2 * π * e / N = π * ((2 * e - c : ℤ) : ℝ) / N - ψ := by
        rw [hα]; push_cast; ring
      rw [e1, cos_sub] at he
      set t := π * ((2 * e - c : ℤ) : ℝ) / N
      have p1 := sin_sq_add_cos_sq t
      have p2 := sin_sq_add_cos_sq ψ
      have hz : (cos t - cos ψ) ^ 2 + (sin t - sin ψ) ^ 2 = 0 := by
        linear_combination p1 + p2 - 2 * he
      have c1 : cos ψ = cos t := by
        nlinarith [sq_nonneg (cos t - cos ψ), sq_nonneg (sin t - sin ψ)]
      have c2 : sin ψ = sin t := by
        nlinarith [sq_nonneg (cos t - cos ψ), sq_nonneg (sin t - sin ψ)]
      refine hl (2 * e - c) (by omega) ⟨?_, ?_⟩
      · change A = cos t / R
        rw [← c1, ← hA]; field_simp
      · change B = sin t / R
        rw [← c2, ← hB]; field_simp
    have : G.image f = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨-, d, hd⟩ := hG' k hk
      rw [h] at hd
      exact no_good_one hv hd
    rw [this]; simp
  · exact good_out hN h _ hG'

/-- `axes_bound` in the notation of `Main_Rings` (`N = 6m`, `u = π / (6m)`): at most `N/2 - 2`. -/
theorem axes_bound_u {m c : ℕ} (hm : 2 ≤ m) (hc : c < 2) {u R A B : ℝ} (hu : u = π / (6 * m))
    (hR : R ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hl : ∀ g : ℤ, g % 2 = c → ¬ (A = cos (g * u) / R ∧ B = sin (g * u) / R))
    (G : Finset ℕ) (hG : ∀ k ∈ G, k < 6 * m ∧ ∃ j : ℕ, 0 < j ∧ j < 6 * m ∧ j % 2 = (k + c) % 2 ∧
      A * cos (k * u) + B * sin (k * u) = cos (j * u) / R) :
    #G ≤ 3 * m - 2 := by
  have e : ∀ x : ℝ, π * x / ((6 * m : ℕ) : ℝ) = x * u := by
    intro x; rw [hu]; push_cast; ring
  have := axes_bound (N := 6 * m) (c := c) (by omega) hc hR hAB
    (fun g hg => by rw [e]; exact hl g hg) G
    (fun k hk => by
      obtain ⟨h1, j, h2, h3, h4, h5⟩ := hG k hk
      exact ⟨h1, j, h2, h3, h4, by rw [e, e]; exact h5⟩)
  omega

/-- The two-star count of the main theorem: `N = 6m ≥ 12` gives at most `N - 4` in total. -/
lemma two_stars {m x y : ℕ} (hm : 2 ≤ m) (hx : 5 * x ≤ 2 * (6 * m)) (hy : 5 * y ≤ 2 * (6 * m)) :
    x ≤ 3 * m - 2 ∧ y ≤ 3 * m - 2 ∧ x + y ≤ 6 * m - 4 := by
  have h1 : x ≤ 3 * m - 2 := by omega
  have h2 : y ≤ 3 * m - 2 := by omega
  omega

end Poly


end S_Poly

section S_Od3_Final

/-! Theorem: for `n ≡ 3 (mod 12)`, `n ≥ 15`, there are `n²` points and `3n + 4` lines with exactly `n`
of them, and no line has more. Dual picture: two regular `6m`-gons (`6m = n + 3`, `m` odd) on unit
circles through each other's centres. -/

open Real Matrix

namespace Od3
open RL OddC
variable {m : ℕ}

/-! ### Star points -/

noncomputable def Star (m : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range (6 * m)).image (aP m) ∪ (Finset.range (6 * m) \ {2 * m, 4 * m}).image (bP m)

theorem ang_inj (hm : 2 ≤ m) {i j : ℕ} (hi : i < 6 * m) (hj : j < 6 * m)
    (hc : cos ((2 * i : ℕ) * u m) = cos ((2 * j : ℕ) * u m))
    (hs : sin ((2 * i : ℕ) * u m) = sin ((2 * j : ℕ) * u m)) : i = j := by
  have h : cos ((2 * i - 2 * j : ℤ) * u m) = cos ((0 : ℤ) * u m) := by
    push_cast; rw [sub_mul, cos_sub]; push_cast at hc hs; rw [hc, hs]
    have := sin_sq_add_cos_sq (2 * (j : ℝ) * u m)
    simp; linarith
  have := ceq hm (by omega) (by omega) (by omega) (by omega) h
  omega

theorem b_shared (hm : 2 ≤ m) : bP m (2 * m) = aP m m ∧ bP m (4 * m) = aP m (5 * m) := by
  have h6 := six_u hm
  have e1 : ((2 * (2 * m) : ℕ) : ℝ) * u m = π - π / 3 := by rw [← h6]; push_cast; ring
  have e2 : ((2 * m : ℕ) : ℝ) * u m = π / 3 := by rw [← h6]; push_cast; ring
  have e3 : ((2 * (4 * m) : ℕ) : ℝ) * u m = π / 3 + π := by rw [← h6]; push_cast; ring
  have e4 : ((2 * (5 * m) : ℕ) : ℝ) * u m = -(π / 3) + 2 * π := by rw [← h6]; push_cast; ring
  constructor
  · simp only [bP, aP]; rw [e1, e2, cos_pi_sub, sin_pi_sub, cos_pi_div_three]; norm_num
  · simp only [bP, aP]
    rw [e3, e4, cos_add_pi, sin_add_pi, cos_add_two_pi, sin_add_two_pi, cos_neg, sin_neg, cos_pi_div_three]
    norm_num

theorem mem_Star (hm : 2 ≤ m) {p : ℝ × ℝ} :
    p ∈ Star m ↔ ∃ i < 6 * m, p = aP m i ∨ p = bP m i := by
  simp only [Star, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi.1, Or.inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · by_cases h2 : i = 2 * m
      · left; exact ⟨m, by omega, by rw [h2, (b_shared hm).1]⟩
      by_cases h4 : i = 4 * m
      · left; exact ⟨5 * m, by omega, by rw [h4, (b_shared hm).2]⟩
      exact Or.inr ⟨i, ⟨hi, by omega⟩, rfl⟩

theorem card_Star (hm : 2 ≤ m) : (Star m).card = 12 * m - 2 := by
  unfold Star
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn,
    Finset.card_sdiff_of_subset, Finset.card_range, Finset.card_pair (by omega)]
  · omega
  · intro k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
  · intro i hi j hj h
    simp only [Finset.coe_sdiff, Finset.coe_range, Set.mem_diff, Set.mem_Iio] at hi hj
    simp only [bP, Prod.mk.injEq] at h
    exact ang_inj hm hi.1 hj.1 (by linarith [h.1]) h.2
  · intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [aP, Prod.mk.injEq] at h
    exact ang_inj hm hi hj h.1 h.2
  · rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h2
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [bP, aP, Prod.mk.injEq] at h
    have p1 := sin_sq_add_cos_sq (((2 * i : ℕ) : ℝ) * u m)
    have p2 := sin_sq_add_cos_sq (((2 * j : ℕ) : ℝ) * u m)
    rw [← h.1, ← h.2] at p1
    have hc : cos (((2 * j : ℕ) : ℝ) * u m) = cos ((4 * m : ℕ) * u m) := by
      rw [c4 hm]; nlinarith
    have := ceq hm (z := (2 * j : ℕ)) (w := (4 * m : ℕ)) (by omega) (by omega) (by omega) (by omega)
      (by simpa using hc)
    omega

theorem count_star (hm : 3 ≤ m) (hodd : m % 2 = 1) : ∀ l ∈ Star m, cnt m (S0 m) l = 6 * m - 3 := by
  intro l hl
  obtain ⟨i, hi, rfl | rfl⟩ := (mem_Star (by omega)).1 hl
  · exact count_a hm hodd hi
  · exact count_b hm hodd hi

/-! ### Other points -/

theorem few (hm : 2 ≤ m) {l : ℝ × ℝ} (h0 : l ≠ (0, 0)) (h : ∀ i < 6 * m, l ≠ aP m i) :
    5 * ((Finset.range (6 * m)).filter fun k => val m l k ∈ A m k).card ≤ 2 * (6 * m) := by
  have e : ∀ x : ℝ, π * x / ((6 * m : ℕ) : ℝ) = x * u m := by
    intro x; unfold u; push_cast; ring
  refine Poly.axes_bound (N := 6 * m) (c := 0) (R := 1) (A := l.1) (B := l.2) (by omega) (by omega) one_ne_zero ?_ ?_ _ ?_
  · by_contra hc; push Not at hc; exact h0 (Prod.ext hc.1 hc.2)
  · rintro g hg ⟨h1, h2⟩
    have hN : (0 : ℤ) < 6 * m := by omega
    have r0 := Int.emod_nonneg (g / 2) hN.ne'
    have r1 := Int.emod_lt_of_pos (g / 2) hN
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le r0
    have r2 := Int.emod_add_mul_ediv (g / 2) (6 * m)
    rw [hi] at r2 r1
    generalize g / 2 / (6 * (m : ℤ)) = z at r2
    have r3 : g = 2 * (i + 6 * m * z) := by rw [r2]; push_cast at hg; omega
    have r4 : (g : ℝ) * u m = (2 * i : ℕ) * u m + z * (2 * π) := by
      rw [r3, ← six_u hm]; push_cast; ring
    apply h i (by omega)
    rw [e, r4, div_one] at h1 h2
    rw [cos_add_int_mul_two_pi] at h1
    rw [sin_add_int_mul_two_pi] at h2
    exact Prod.ext h1 h2
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨j, hj, h⟩ := mem_A.1 hk.2
    refine ⟨hk.1, j, hj.2.1, hj.1, by omega, ?_⟩
    rw [e, e, h, div_one]; rfl

theorem max0 (hm : 3 ≤ m) (hodd : m % 2 = 1) : ∀ l ∉ Star m, cnt m (S0 m) l ≤ 6 * m - 3 := by
  classical
  have hm2 : 2 ≤ m := by omega
  have h6 := six_u hm2
  intro l hl
  rw [mem_Star hm2] at hl; push Not at hl
  have a0 : aP m 0 = (1, 0) := by simp [aP]
  have b3 : bP m (3 * m) = (0, 0) := by
    have : ((2 * (3 * m) : ℕ) : ℝ) * u m = π := by rw [← h6]; push_cast; ring
    simp only [bP]; rw [this]; simp
  have f1 := few hm2 (l := l) (by rw [← b3]; exact (hl (3 * m) (by omega)).2) (fun i hi => (hl i hi).1)
  have f2 := few hm2 (l := (l.1 - 1, l.2)) (by
      intro h; apply (hl 0 (by omega)).1; rw [a0]
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by simp; linarith [h.1]) h.2) (by
      intro i hi h; apply (hl i hi).2
      simp only [aP, bP, Prod.mk.injEq] at h ⊢
      exact Prod.ext (by simp only; linarith [h.1]) h.2)
  have hs : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ S0 m k) ⊆
      ((Finset.range (6 * m)).filter fun k => val m l k ∈ A m k) ∪
        ((Finset.range (6 * m)).filter fun k => val m (l.1 - 1, l.2) k ∈ A m k) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases mem_D.1 (S0_sub hm hodd hk.2) with h | h
    · exact Or.inl ⟨hk.1, h⟩
    · refine Or.inr ⟨hk.1, ?_⟩
      have : val m (l.1 - 1, l.2) k = val m l k - cos (k * u m) := by simp only [val]; ring
      rw [this]; exact h
  have := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  unfold cnt; omega

/-! ### Filling and transfer -/

/-- classes whose point at infinity is rich -/
def K (m : ℕ) : Finset ℕ := Finset.range (6 * m) \ {m, 3 * m, 5 * m}
theorem mem_K {k : ℕ} : k ∈ K m ↔ k < 6 * m ∧ k ≠ m ∧ k ≠ 3 * m ∧ k ≠ 5 * m := by simp [K]
theorem K_sub (hm : 2 ≤ m) : ({m, 3 * m, 5 * m} : Finset ℕ) ⊆ Finset.range (6 * m) := by
  intro k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
theorem card_three' (hm : 2 ≤ m) : ({m, 3 * m, 5 * m} : Finset ℕ).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
theorem card_K (hm : 2 ≤ m) : (K m).card = 6 * m - 3 := by
  rw [K, Finset.card_sdiff_of_subset (K_sub hm), Finset.card_range, card_three' hm]

/-- The kept offsets, with generic lines added: `6m - 4` in the rich classes, and `2`, `6m - 8`, `2`
in the classes `m`, `3m`, `5m`. -/
theorem exists_T (hm : 3 ≤ m) (hodd : m % 2 = 1) : ∃ T : ℕ → Finset ℝ,
    (∀ k ∈ K m, (T k).card = 6 * m - 4) ∧ (T m).card = 2 ∧ (T (3 * m)).card = 6 * m - 8 ∧
    (T (5 * m)).card = 2 ∧ (∀ l ∈ Star m, cnt m T l = 6 * m - 3) ∧ ∀ l, cnt m T l ≤ 6 * m - 3 := by
  have hm2 : 2 ≤ m := by omega
  have c3 := card_three hm hodd
  obtain ⟨c1, c5⟩ := card_one hm
  obtain ⟨T1, a1, a2, a3⟩ := fill hm2 (K m) (6 * m - 4) (Star m) _ (S0 m)
    (fun k hk => card_S0 hm hodd (mem_K.1 hk).1) rfl
  have n1 : m ∉ K m := by simp [mem_K]
  have n3 : 3 * m ∉ K m := by simp [mem_K]
  have n5 : 5 * m ∉ K m := by simp [mem_K]
  obtain ⟨T2, b1, b2, b3⟩ := fill hm2 {m, 5 * m} 2 (Star m) _ T1 (by
    intro k hk
    rcases Finset.mem_insert.1 hk with h | h
    · rw [h, a1 _ n1]; exact c1
    · rw [Finset.mem_singleton.1 h, a1 _ n5]; exact c5) rfl
  have n3' : 3 * m ∉ ({m, 5 * m} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  obtain ⟨T, d1, d2, d3⟩ := fill hm2 {3 * m} (6 * m - 8) (Star m) _ T2 (by
    intro k hk
    rw [Finset.mem_singleton.1 hk, b1 _ n3', a1 _ n3]; omega) rfl
  have st : ∀ l ∈ Star m, cnt m T l = 6 * m - 3 := by
    intro l hl
    rcases d3 l with h | h
    · rcases b3 l with h' | h'
      · rcases a3 l with h'' | h''
        · rw [h, h', h'', count_star hm hodd l hl]
        · exact absurd hl h''.2
      · exact absurd hl h'.2
    · exact absurd hl h.2
  refine ⟨T, ?_, ?_, d2 _ (by simp), ?_, st, ?_⟩
  · intro k hk
    have hk' := mem_K.1 hk
    rw [d1 k (by simp; omega), b1 k (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), a2 k hk]
  · rw [d1 m (by simp; omega), b2 m (by simp)]
  · rw [d1 (5 * m) (by simp; omega), b2 (5 * m) (by simp)]
  · intro l
    by_cases hl : l ∈ Star m
    · exact (st l hl).le
    · have := max0 hm hodd l hl
      have := a3 l; have := b3 l; have := d3 l
      omega

theorem card_all (hm : 3 ≤ m) {T : ℕ → Finset ℝ} (h : ∀ k ∈ K m, (T k).card = 6 * m - 4)
    (h1 : (T m).card = 2) (h3 : (T (3 * m)).card = 6 * m - 8) (h5 : (T (5 * m)).card = 2) :
    (Pts m T).card = (6 * m - 3) ^ 2 := by
  have hm2 : 2 ≤ m := by omega
  have e := Finset.sum_sdiff (f := fun k => (T k).card) (K_sub hm2)
  rw [card_Pts hm2, ← e, show Finset.range (6 * m) \ {m, 3 * m, 5 * m} = K m from rfl,
    Finset.sum_congr rfl h, Finset.sum_const, card_K hm2, Finset.sum_insert, Finset.sum_pair (by omega), h1, h3, h5]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [smul_eq_mul]
    rw [show 6 * (3 + t) - 3 = 6 * t + 15 by omega, show 6 * (3 + t) - 4 = 6 * t + 14 by omega,
      show 6 * (3 + t) - 8 = 6 * t + 10 by omega]
    ring
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem max_all (hm : 3 ≤ m) {S : ℕ → Finset ℝ} (h1 : ∀ k < 6 * m, (S k).card ≤ 6 * m - 4)
    (H : ∀ l, cnt m S l ≤ 6 * m - 3) :
    ∀ v : Fin 3 → ℝ, v ≠ 0 → {q | q ∈ Pts m S ∧ v ⬝ᵥ q = 0}.ncard ≤ 6 * m - 3 := by
  have hm2 : 2 ≤ m := by omega
  intro v hv
  by_cases h2 : v 2 = 0
  · by_cases hk : ∃ k < 6 * m, v 0 * cos (k * u m) + v 1 * sin (k * u m) = 0
    · obtain ⟨k, hk, h⟩ := hk
      rw [ncard_ax hm2 S hk v hv h2 h]
      have := h1 k hk; omega
    · have : {q | q ∈ Pts m S ∧ v ⬝ᵥ q = 0} ⊆ {org} := by
        rintro q ⟨hp, h⟩
        rcases mem_Pts.1 hp with rfl | ⟨k, hk', q, _, rfl⟩
        · rfl
        · exact absurd ⟨k, hk', by rw [Transfer.dot3, h2] at h; simpa [pt] using h⟩ hk
      have := Set.ncard_le_ncard this
      rw [Set.ncard_singleton] at this; omega
  · have : {q | q ∈ Pts m S ∧ v ⬝ᵥ q = 0} =
        {q | q ∈ Pts m S ∧ ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ q = 0} := by
      ext q
      refine and_congr_right fun _ => ?_
      have : v ⬝ᵥ q = -v 2 * (ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ q) := by
        rw [Transfer.dot3, Transfer.dot3]; simp [ln]; field_simp; ring
      rw [this, mul_eq_zero, or_iff_right (neg_ne_zero.2 h2)]
    rw [this]
    exact (ncard_ln hm2 S _).trans_le (H _)

/-- covectors of the rich lines: the axes in `K` and the star points -/
noncomputable def Co (m : ℕ) : Finset (Fin 3 → ℝ) := (K m).image (ax m) ∪ (Star m).image ln

theorem mem_Co {w : Fin 3 → ℝ} : w ∈ Co m ↔ (∃ k ∈ K m, w = ax m k) ∨ ∃ l ∈ Star m, w = ln l := by
  simp only [Co, Finset.mem_union, Finset.mem_image, eq_comm]

theorem card_Co (hm : 2 ≤ m) : (Co m).card = 18 * m - 5 := by
  unfold Co
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injective, card_K hm,
    card_Star hm]
  · omega
  · intro l l' h; exact ln_ln (c := 1) (by rw [one_smul]; exact h.symm)
  · intro k hk k' hk' h
    exact ax_ax hm (mem_K.1 hk).1 (mem_K.1 hk').1 (c := 1) (by rw [one_smul]; exact h.symm)
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨k, _, rfl⟩ l _ h
    exact (ax_ln k l 1).1 (by rw [one_smul]; exact h.symm)

theorem Co_ne : ∀ w ∈ Co m, w ≠ 0 := by
  intro w hw
  rcases mem_Co.1 hw with ⟨k, _, rfl⟩ | ⟨l, _, rfl⟩
  · exact ax_ne k
  · exact ln_ne l

theorem Co_np (hm : 2 ≤ m) : ∀ w ∈ Co m, ∀ z ∈ Co m, w ≠ z → ∀ c : ℝ, z ≠ c • w := by
  intro p hp p' hp' hne c h
  rcases mem_Co.1 hp with ⟨k, hk, rfl⟩ | ⟨l, _, rfl⟩ <;>
    rcases mem_Co.1 hp' with ⟨k', hk', rfl⟩ | ⟨l', _, rfl⟩
  · exact hne (by rw [ax_ax hm (mem_K.1 hk).1 (mem_K.1 hk').1 h])
  · exact (ax_ln _ _ _).2 h
  · exact (ax_ln _ _ _).1 h
  · exact hne (by rw [ln_ln h])

end Od3

open RL Od3 in
/-- `n = 6m - 3` with `m` odd, `m ≥ 3`. -/
theorem rich_lines_three (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) (n : ℕ) (hn : n = 6 * m - 3) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 4 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨T, h, h1, h3, h5, hs, hall⟩ := exists_T hm hodd
  have hT : ∀ k < 6 * m, (T k).card ≤ 6 * m - 4 := by
    intro k hk
    by_cases hK : k ∈ Od3.K m
    · exact (h k hK).le
    · have : k = m ∨ k = 3 * m ∨ k = 5 * m := by rw [Od3.mem_K] at hK; omega
      rcases this with e | e | e <;> rw [e]
      · rw [h1]; omega
      · rw [h3]; omega
      · rw [h5]; omega
  obtain ⟨S, L, hS, hL, hc, hmax⟩ := Transfer.milestoneB_finset (Pts m T) (Od3.Co m) Pts_ne (Pts_np hm2)
    Od3.Co_ne (Od3.Co_np hm2) (6 * m - 3)
    (by
      intro w hw
      rcases Od3.mem_Co.1 hw with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
      · rw [ncard_ax hm2 T (Od3.mem_K.1 hk).1 (ax m k) (ax_ne k) (by simp [ax]) (by simp [ax]; ring), h k hk]
        omega
      · exact (ncard_ln hm2 T l).trans (hs l hl))
    (Od3.max_all hm hT hall)
  rw [← hn] at hc hmax
  exact ⟨S, L, by rw [hS, Od3.card_all hm h h1 h3 h5, hn], by rw [hL, Od3.card_Co hm2]; omega, hc,
    fun a b c hab => hmax _ ⟨a, b, c, hab, rfl⟩⟩

/-- **Theorem**: `n ≡ 3 (mod 12)`, `n ≥ 15`. -/
theorem rich_lines_three' (n : ℕ) (hn : n % 12 = 3) (h15 : 15 ≤ n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 4 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n :=
  rich_lines_three ((n + 3) / 6) (by omega) (by omega) n (by omega)


end S_Od3_Final

#print axioms rich_lines_three'
#check @rich_lines_three'
