import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.NumberTheory.Real.Irrational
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

section S_OddC_Gold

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

end S_OddC_Gold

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

section S_OddC_Lines

/-! The set before completion: ring points without the `q_g`, and the outer feet.
Every star line has exactly `N - 3` points of it. -/

open Real

namespace OddC
open RL
variable {m : ℕ}

def J (m k : ℕ) : Finset ℕ := (Finset.range (6 * m)).filter fun j => 0 < j ∧ j % 2 = k % 2
theorem mem_J {k j : ℕ} : j ∈ J m k ↔ j < 6 * m ∧ 0 < j ∧ j % 2 = k % 2 := by simp [J]

/-- Ring values on axis `k` (inner star, outer star). -/
noncomputable def R (m k : ℕ) : Finset ℝ :=
  (J m k).image (fun j : ℕ => cos (j * u m)) ∪ (J m k).image (fun j : ℕ => p * cos (j * u m))

theorem mem_R {k : ℕ} {x : ℝ} : x ∈ R m k ↔ (∃ j ∈ J m k, x = cos (j * u m)) ∨
    ∃ j ∈ J m k, x = p * cos (j * u m) := by
  simp only [R, Finset.mem_union, Finset.mem_image, eq_comm]

/-- The index of the discarded point on the odd axis `k`. -/
def j0 (m k : ℕ) : ℕ := if (k + 3 * m) % 4 = 0 then m else 5 * m
/-- The axis on which the outer line `g` loses its point (`g` even, `g < 2 N`). -/
def dd (m g : ℕ) : ℕ :=
  if g % 4 = 0 then (if g + m < 6 * m then g + m else if g + m < 12 * m then g + m - 6 * m else g + m - 12 * m)
  else (if g < m then g + 5 * m else if g < 7 * m then g - m else g - 7 * m)
def Dis (k : ℕ) : Prop := k = 1 ∨ k = 3
instance : DecidablePred Dis := fun k => by unfold Dis; infer_instance

noncomputable def feet (m k : ℕ) : Finset ℝ :=
  (if Dis (dd m k) then ∅ else {p}) ∪ (if Dis (dd m (k + 6 * m)) then ∅ else {-p})

/-- The values on axis `k` before the completion. -/
noncomputable def S0 (m k : ℕ) : Finset ℝ :=
  if Dis k then ∅ else if k % 2 = 1 then (R m k).erase (p * cos (j0 m k * u m)) else R m k ∪ feet m k

theorem card_J_odd {k : ℕ} (hk : k % 2 = 1) : (J m k).card ≤ 3 * m := by
  have : J m k ⊆ (Finset.range (3 * m)).image fun i => 2 * i + 1 := by
    intro j hj; rw [mem_J] at hj
    simp only [Finset.mem_image, Finset.mem_range]; exact ⟨j / 2, by omega, by omega⟩
  simpa using (Finset.card_le_card this).trans Finset.card_image_le
theorem card_J_even {k : ℕ} (hk : k % 2 = 0) : (J m k).card ≤ 3 * m - 1 := by
  have : J m k ⊆ (Finset.Ioo 0 (3 * m)).image fun i => 2 * i := by
    intro j hj; rw [mem_J] at hj
    simp only [Finset.mem_image, Finset.mem_Ioo]; exact ⟨j / 2, by omega, by omega⟩
  simpa using (Finset.card_le_card this).trans Finset.card_image_le

theorem card_R {k : ℕ} (hm : 2 ≤ m) (I : Finset ℕ)
    (h : ∀ i ∈ I, i ∈ J m k ∧ ∃ j ∈ J m k, cos (i * u m) = p * cos (j * u m)) :
    (R m k).card + I.card ≤ 2 * (J m k).card := by
  have h1 := Finset.card_union_add_card_inter ((J m k).image (fun j : ℕ => cos (j * u m)))
    ((J m k).image (fun j : ℕ => p * cos (j * u m)))
  have h2 := Finset.card_image_le (s := J m k) (f := fun j : ℕ => cos (j * u m))
  have h3 := Finset.card_image_le (s := J m k) (f := fun j : ℕ => p * cos (j * u m))
  have h4 : I.card = (I.image fun j : ℕ => cos (j * u m)).card := by
    rw [Finset.card_image_of_injOn]
    intro i hi j hj e
    exact cos_inj hm (mem_J.1 (h i hi).1).1 (mem_J.1 (h j hj).1).1 e
  have h5 : (I.image fun j : ℕ => cos (j * u m)) ⊆ (J m k).image (fun j : ℕ => cos (j * u m)) ∩
      (J m k).image (fun j : ℕ => p * cos (j * u m)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h6, j, hj, h7⟩ := h i hi
    exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨i, h6, rfl⟩, Finset.mem_image.2 ⟨j, hj, h7.symm⟩⟩
  have := Finset.card_le_card h5
  unfold R; omega

theorem j0_mem (hm : m % 2 = 1) {k : ℕ} (hk : k % 2 = 1) : j0 m k ∈ J m k := by
  rw [mem_J]; unfold j0; split_ifs <;> omega

theorem card_S0 {s : ℕ} (hs : s % 2 = 1) (k : ℕ) : (S0 (5 * s) k).card ≤ 6 * (5 * s) - 4 := by
  have hs1 : 1 ≤ s := by omega
  have hm : 2 ≤ 5 * s := by omega
  unfold S0
  split_ifs with h1 h2
  · simp
  · rw [Finset.card_erase_of_mem (mem_R.2 (Or.inr ⟨_, j0_mem (by omega) h2, rfl⟩))]
    have h3 := card_R (m := 5 * s) (k := k) hm {9 * s, 15 * s, 21 * s} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨mem_J.2 (by omega), 3 * s, mem_J.2 (by omega), sh1 hs1⟩
      · refine ⟨mem_J.2 (by omega), 15 * s, mem_J.2 (by omega), ?_⟩
        have := cos_three_m hm
        rw [show 3 * (5 * s) = 15 * s by ring] at this
        rw [this, mul_zero]
      · exact ⟨mem_J.2 (by omega), 27 * s, mem_J.2 (by omega),
          sh_neg hs1 (sh1 hs1) (by omega) (by omega)⟩)
    have h4 : ({9 * s, 15 * s, 21 * s} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩
    have := card_J_odd (m := 5 * s) h2
    omega
  · have h3 := card_R (m := 5 * s) (k := k) hm ({10 * s, 12 * s} ∪ {18 * s, 20 * s}) (by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with (rfl | rfl) | (rfl | rfl)
      · exact ⟨mem_J.2 (by omega), 6 * s, mem_J.2 (by omega), sh2 hs1⟩
      · exact ⟨mem_J.2 (by omega), 10 * s, mem_J.2 (by omega), sh3 hs1⟩
      · exact ⟨mem_J.2 (by omega), 20 * s, mem_J.2 (by omega),
          sh_neg hs1 (sh3 hs1) (by omega) (by omega)⟩
      · exact ⟨mem_J.2 (by omega), 24 * s, mem_J.2 (by omega),
          sh_neg hs1 (sh2 hs1) (by omega) (by omega)⟩)
    have h4 : (({10 * s, 12 * s} ∪ {18 * s, 20 * s} : Finset ℕ)).card = 4 := by
      rw [Finset.card_union_of_disjoint, Finset.card_pair (by omega), Finset.card_pair (by omega)]
      rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := card_J_even (m := 5 * s) (k := k) (by omega)
    have h5 := Finset.card_union_le (R (5 * s) k) (feet (5 * s) k)
    have h6 : (feet (5 * s) k).card ≤ 2 := by
      unfold feet
      refine (Finset.card_union_le _ _).trans ?_
      split_ifs <;> simp
    omega

/-- Reduction of the direction difference, with the index. -/
theorem reduce' (hm : 2 ≤ m) {k g : ℕ} (hk : k < 6 * m) (hg : g < 12 * m) (h : k ≠ g) (h' : k + 6 * m ≠ g) :
    ∃ j : ℕ, 0 < j ∧ j < 6 * m ∧ (k = g + j ∨ g = k + j ∨ g + j = k + 12 * m) ∧
      cos (((k:ℝ) - g) * u m) = cos (j * u m) := by
  have e2 := six_u hm
  rcases le_total g k with hle | hle
  · refine ⟨k - g, by omega, by omega, by omega, ?_⟩
    rw [Nat.cast_sub hle]
  · rcases lt_or_ge (g - k) (6 * m) with h1 | h1
    · refine ⟨g - k, by omega, by omega, by omega, ?_⟩
      rw [Nat.cast_sub hle, ← cos_neg]; congr 1; ring
    · refine ⟨12 * m - (g - k), by omega, by omega, by omega, ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_sub hle, ← cos_add_two_pi]
      congr 1; push_cast; linarith

theorem cos_opp (hm : 2 ≤ m) (k : ℕ) : cos (((k:ℝ) - (k + 6 * m : ℕ)) * u m) = -1 := by
  have : ((k:ℝ) - (k + 6 * m : ℕ)) * u m = -π := by rw [← six_u hm]; push_cast; ring
  rw [this]; simp

theorem sq_lt (hm : 2 ≤ m) {j k : ℕ} (hj : j ∈ J m k) : cos (j * u m) ^ 2 < 1 := by
  rw [mem_J] at hj
  have h1 := cos_lt_one hm hj.2.1 hj.1
  have h2 := neg_one_lt_cos hm hj.2.1 hj.1
  nlinarith

theorem one_notMem (hm : 2 ≤ m) {k : ℕ} {x : ℝ} (hx : x ^ 2 = 1) : x ∉ R m k := by
  have := p_pos; have := p_lt
  intro h
  rcases mem_R.1 h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact absurd hx (sq_lt hm hj).ne
  · have := sq_lt hm hj
    rw [mul_pow] at hx; nlinarith
theorem p_notMem (hm : 2 ≤ m) {k : ℕ} {x : ℝ} (hx : x ^ 2 = p ^ 2) : x ∉ R m k := by
  have := p_pos
  intro h
  rcases mem_R.1 h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact fact2 hm j hx
  · have := sq_lt hm hj
    have h2 : 0 < p ^ 2 := by positivity
    rw [mul_pow] at hx; nlinarith

theorem mem_feet {k : ℕ} {x : ℝ} : x ∈ feet m k ↔
    (x = p ∧ ¬ Dis (dd m k)) ∨ (x = -p ∧ ¬ Dis (dd m (k + 6 * m))) := by
  unfold feet; split_ifs <;> simp [*]

/-- Inner line `g`: on axis `k` it has a point unless `k` is the axis of its foot. -/
theorem inner_iff (hm : 2 ≤ m) (hodd : m % 2 = 1) {k g : ℕ} (hk : k < 6 * m) (hg : g < 12 * m)
    (hg2 : g % 2 = 0) (hD : ¬ Dis k) :
    cos (((k:ℝ) - g) * u m) ∈ S0 m k ↔ ¬ (k = g ∨ k + 6 * m = g) := by
  have h0 := p_pos; have h1 := p_lt
  unfold S0; rw [if_neg hD]
  constructor
  · intro h hf
    have hc : cos (((k:ℝ) - g) * u m) ^ 2 = 1 := by
      rcases hf with rfl | rfl
      · simp
      · rw [cos_opp hm]; norm_num
    rw [if_neg (by omega), Finset.mem_union, or_iff_right (one_notMem hm hc), mem_feet] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hc <;> nlinarith
  · intro hf
    obtain ⟨j, j1, j2, j3, hc⟩ := reduce' hm hk hg (by omega) (by omega)
    have hR : cos (((k:ℝ) - g) * u m) ∈ R m k :=
      mem_R.2 (Or.inl ⟨j, mem_J.2 (by omega), hc⟩)
    split_ifs with h2
    · refine Finset.mem_erase.2 ⟨fun h => ?_, hR⟩
      rw [hc] at h
      apply fact1 hm j
      rw [h, mul_pow, mul_pow]; congr 1
      unfold j0; split_ifs
      · rfl
      · rw [cos_refl hm (by omega : 5 * m + m = 6 * m), neg_sq]
    · exact Finset.mem_union_left _ hR

theorem j0_iff (hodd : m % 2 = 1) {k g j : ℕ} (hk : k < 6 * m) (hg : g < 12 * m) (hg2 : g % 2 = 0)
    (h2 : k % 2 = 1) (j2 : j < 6 * m) (j3 : k = g + j ∨ g = k + j ∨ g + j = k + 12 * m) :
    j = j0 m k ↔ k = dd m g := by
  have a : j0 m k = m ∧ (k + 3 * m) % 4 = 0 ∨ j0 m k = 5 * m ∧ (k + 3 * m) % 4 ≠ 0 := by
    unfold j0; split_ifs with h <;> simp [h]
  have b : g % 4 = 0 ∧ (dd m g = g + m ∨ dd m g + 6 * m = g + m ∨ dd m g + 12 * m = g + m) ∧ dd m g < 6 * m ∨
      g % 4 = 2 ∧ (dd m g = g + 5 * m ∨ dd m g + m = g ∨ dd m g + 7 * m = g) ∧ dd m g < 6 * m := by
    unfold dd
    by_cases h4 : g % 4 = 0
    · left; rw [if_pos h4]; refine ⟨h4, ?_⟩; split_ifs <;> omega
    · right; rw [if_neg h4]; refine ⟨by omega, ?_⟩; split_ifs <;> omega
  generalize j0 m k = x at *
  generalize dd m g = y at *
  rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b' | b' | b', b2⟩ | ⟨b, b' | b' | b', b2⟩ <;>
    rcases j3 with j3 | j3 | j3 <;> omega

/-- The axis, other than the discarded ones, on which the outer line `g` has no point. -/
def miss (m g : ℕ) : ℕ := if Dis (dd m g) then (if g < 6 * m then g else g - 6 * m) else dd m g

theorem outer_iff (hm : 2 ≤ m) (hodd : m % 2 = 1) {k g : ℕ} (hk : k < 6 * m) (hg : g < 12 * m)
    (hg2 : g % 2 = 0) (hD : ¬ Dis k) :
    p * cos (((k:ℝ) - g) * u m) ∈ S0 m k ↔ k ≠ miss m g := by
  have h0 := p_pos
  have hdd : dd m g % 2 = 1 := by unfold dd; split_ifs <;> omega
  unfold S0; rw [if_neg hD]
  by_cases hf : k = g ∨ k + 6 * m = g
  · have hc : (p * cos (((k:ℝ) - g) * u m)) ^ 2 = p ^ 2 := by
      rcases hf with rfl | rfl
      · simp
      · rw [cos_opp hm]; ring
    rw [if_neg (by omega), Finset.mem_union, or_iff_right (p_notMem hm hc), mem_feet]
    unfold miss
    rcases hf with rfl | rfl
    · rw [sub_self, zero_mul, cos_zero, mul_one, if_pos hk]
      simp only [true_and, (by linarith : p ≠ -p), false_and, or_false]
      split_ifs with h
      · simp [h]
      · simp only [h, not_false_iff, true_iff]; omega
    · rw [cos_opp hm, mul_neg, mul_one, if_neg (by omega : ¬ (k + 6 * m < 6 * m)), Nat.add_sub_cancel]
      simp only [true_and, (by linarith : -p ≠ p), false_and, false_or]
      split_ifs with h
      · simp [h]
      · simp only [h, not_false_iff, true_iff]; omega
  · obtain ⟨j, j1, j2, j3, hc⟩ := reduce' hm hk hg (by omega) (by omega)
    have hR : p * cos (((k:ℝ) - g) * u m) ∈ R m k :=
      mem_R.2 (Or.inr ⟨j, mem_J.2 (by omega), by rw [hc]⟩)
    have hmiss : k = miss m g ↔ k = dd m g := by
      unfold miss
      split_ifs with h h'
      · refine ⟨fun h => by omega, fun h2 => absurd (h2 ▸ h) hD⟩
      · refine ⟨fun h => by omega, fun h2 => absurd (h2 ▸ h) hD⟩
      · rfl
    rw [ne_eq, hmiss]
    split_ifs with h2
    · rw [Finset.mem_erase, and_iff_left hR, hc, ne_eq, not_iff_not, mul_right_inj' h0.ne']
      have hj : cos (j * u m) = cos (j0 m k * u m) ↔ j = j0 m k :=
        ⟨fun h => cos_inj hm j2 (mem_J.1 (j0_mem hodd h2)).1 h, fun h => by rw [h]⟩
      rw [hj]
      exact j0_iff hodd hk hg hg2 h2 j2 j3
    · refine iff_of_true (Finset.mem_union_left _ hR) (by omega)

/-- The `2 N` star lines. -/
noncomputable def Lam (m : ℕ) : Finset (ℝ × ℝ) := star m 1 0 ∪ star m p 0

theorem card_Lam (hm : 2 ≤ m) : (Lam m).card = 12 * m := by
  unfold Lam
  rw [Finset.card_union_of_disjoint, card_star hm one_pos, card_star hm p_pos]
  · ring
  · rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨i, _, rfl⟩ := mem_star.1 h1
    obtain ⟨j, _, h⟩ := mem_star.1 h2
    have h3 := norm_star (m := m) 1 (2 * i + 0)
    rw [h, norm_star] at h3; nlinarith [p_lt, p_pos]

theorem count_of (_hm : 5 ≤ m) {l : ℝ × ℝ} {x : ℕ} (hx : x < 6 * m) (hD : ¬ Dis x)
    (h : ∀ k < 6 * m, ¬ Dis k → (val m l k ∈ S0 m k ↔ k ≠ x)) : cnt m (S0 m) l = 6 * m - 3 := by
  unfold cnt
  unfold Dis at *
  have : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ S0 m k) =
      Finset.range (6 * m) \ {1, 3, x} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_range]
    refine and_congr_right fun hk => ?_
    by_cases hd : k = 1 ∨ k = 3
    · have : S0 m k = ∅ := by unfold S0; exact if_pos hd
      rw [this]; simp; omega
    · rw [h k hk hd]; omega
  rw [this, Finset.card_sdiff_of_subset, Finset.card_range,
    Finset.card_eq_three.2 ⟨1, 3, x, by omega, by omega, by omega, rfl⟩]
  intro y; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]; omega

theorem count_star (hm : 5 ≤ m) (hodd : m % 2 = 1) : ∀ l ∈ Lam m, cnt m (S0 m) l = 6 * m - 3 := by
  intro l hl
  rw [Lam, Finset.mem_union, mem_star, mem_star] at hl
  rcases hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · generalize hg : 2 * i + 0 = g
    refine count_of hm (x := if g < 6 * m then g else g - 6 * m) (by split_ifs <;> omega)
      (by unfold Dis; split_ifs <;> omega) ?_
    intro k hk hD
    rw [val_star, one_mul, inner_iff (by omega) hodd hk (by omega) (by omega) hD]
    split_ifs <;> omega
  · generalize hg : 2 * i + 0 = g
    refine count_of hm (x := miss m g) ?_ ?_ ?_
    · unfold miss dd; split_ifs <;> omega
    · unfold miss; split_ifs with h h'
      · unfold Dis; omega
      · unfold Dis; omega
      · exact h
    intro k hk hD
    rw [val_star, outer_iff (by omega) hodd hk (by omega) (by omega) hD]

end OddC

end S_OddC_Lines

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

section S_Main_Few

/-! The one-star lemma `Few`, from `Poly.star_bound`. -/

open Real

namespace RL
variable {m : ℕ}

theorem normal (hm : 2 ≤ m) (c : ℕ) (g : ℤ) (hg : (g - c) % 2 = 0) :
    ∃ i < 6 * m, (i : ℤ) = ((g - c) / 2) % (6 * m) ∧
      cos (Poly.ang (6 * m) (c * u m) i) = cos (g * u m) ∧
      sin (Poly.ang (6 * m) (c * u m) i) = sin (g * u m) := by
  have hN : (0:ℤ) < 6 * m := by omega
  have h0 := Int.emod_nonneg ((g - c) / 2) hN.ne'
  have h1 := Int.emod_lt_of_pos ((g - c) / 2) hN
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨i, by omega, hi.symm, ?_⟩
  have h2 := Int.emod_add_mul_ediv ((g - c) / 2) (6 * m)
  have h3 : g = c + 2 * (i + 6 * m * ((g - c) / 2 / (6 * m))) := by rw [hi] at h2; rw [h2]; omega
  generalize (g - c) / 2 / (6 * m) = z at h3
  have h4 : (g:ℝ) = c + 2 * (i + 6 * m * z) := by exact_mod_cast h3
  have h6 := six_u hm
  have h5 : (g:ℝ) * u m = Poly.ang (6 * m) (c * u m) i + z * (2 * π) := by
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [Poly.ang, h4, ← h6]; push_cast; field_simp; ring
  rw [h5, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

theorem few (hm : 2 ≤ m) (c : ℕ) : Few m c := by
  intro l hl hs
  have := Poly.star_bound (N := 6 * m) (by omega) (φ := c * u m) (r := 1) (a := l.1) (b := l.2) (c := 1)
    one_ne_zero (by
      by_contra h; push Not at h; exact hl (Prod.ext h.1 h.2)) one_ne_zero
    (by
      rintro i hi ⟨t, h1, h2, h3⟩
      have ht : t = 1 := by linarith
      apply hs (2 * i + c) (by omega)
      have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have e : Poly.ang (6 * m) (c * u m) i = ((2 * i + c : ℕ):ℝ) * u m := by
        rw [Poly.ang]; push_cast; unfold u; field_simp; ring
      rw [e] at h1 h2
      ext <;> simp [starLine, h1, h2, ht])
    (Hit m c l) (fun k => cos (k * u m)) (fun k => sin (k * u m)) (fun k => val m l k)
    (by
      intro k _
      by_contra h; push Not at h; exact sc_ne _ ⟨h.1, h.2.1⟩)
    (by
      rintro k hk k' hk' ⟨t, h1, h2, h3⟩
      refine (pt_inj hm (mem_Hit.1 hk).1 (mem_Hit.1 hk').1 (q := val m l k) (q' := val m l k') (c := t) ?_).1
      ext i; fin_cases i
      · simpa [pt] using h1
      · simpa [pt] using h2
      · simpa [pt] using h3)
    (by intro k _; simp [val])
    (by
      intro k hk
      obtain ⟨hk, j, hj, h⟩ := mem_Hit.1 hk
      rw [mem_Js] at hj
      obtain ⟨i, hi, hi', c1, s1⟩ := normal hm c ((k:ℤ) + j) (by omega)
      obtain ⟨i', hi2, hi2', c2, s2⟩ := normal hm c ((k:ℤ) - j) (by omega)
      refine ⟨i, hi, i', hi2, ?_, ?_, ?_⟩
      · rintro rfl
        rw [hi'] at hi2'
        have hd := Int.ModEq.dvd hi2'.symm
        have hd' : ((k:ℤ) + j - c) / 2 - ((k:ℤ) - j - c) / 2 = j := by omega
        rw [hd'] at hd
        have := Int.le_of_dvd (by omega) hd
        omega
      · rw [c1, s1, h, one_mul, ← cos_sub]; congr 1; push_cast; ring
      · rw [c2, s2, h, one_mul, ← cos_sub, ← cos_neg]; congr 1; push_cast; ring)
  omega

end RL

end S_Main_Few

section S_OddC_Max

/-! No other line has more than `N - 3` points of the set before completion. -/

open Real

namespace OddC
open RL
variable {m : ℕ}

theorem inf_le (hm : 5 ≤ m) (hodd : m % 2 = 1) : cnt m (S0 m) (0, 0) ≤ 6 * m - 3 := by
  have h0 := p_pos
  have hm2 : 2 ≤ m := by omega
  have key : ((Finset.range (6 * m)).filter fun k : ℕ => val m (0, 0) k ∈ S0 m k) ⊆
      (Finset.range (6 * m)) \ {0, 2, 4} := by
    intro k hk
    rw [Finset.mem_filter] at hk
    simp only [val, zero_mul, add_zero] at hk
    refine Finset.mem_sdiff.2 ⟨hk.1, fun he => ?_⟩
    have hk2 : k % 2 = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he; omega
    have h := hk.2
    unfold S0 at h
    rw [if_neg (by unfold Dis; omega), if_neg (by omega), Finset.mem_union, mem_feet, mem_R] at h
    have hz : ∀ j ∈ J m k, cos (j * u m) ≠ 0 := by
      intro j hj hc
      rw [mem_J] at hj
      rw [← cos_three_m hm2] at hc
      have := cos_inj hm2 hj.1 (by omega) hc
      omega
    rcases h with (⟨j, hj, h⟩ | ⟨j, hj, h⟩) | ⟨h, -⟩ | ⟨h, -⟩
    · exact hz j hj h.symm
    · exact hz j hj ((mul_eq_zero.1 h.symm).resolve_left h0.ne')
    · linarith
    · linarith
  refine (Finset.card_le_card key).trans ?_
  rw [Finset.card_sdiff_of_subset]
  · simp
  · intro y; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]; omega

/-- A line contains at most two of the feet. -/
theorem feet_le (hm : 2 ≤ m) (l : ℝ × ℝ) (hl : l ≠ (0, 0)) :
    ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2).card ≤ 2 := by
  have h0 := p_pos
  have hrho : l.1 ^ 2 + l.2 ^ 2 ≠ 0 := by
    intro h
    apply hl
    have h1 : l.1 ^ 2 = 0 := by nlinarith [sq_nonneg l.1, sq_nonneg l.2]
    have h2 : l.2 ^ 2 = 0 := by nlinarith [sq_nonneg l.1, sq_nonneg l.2]
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  let w : ℕ → ℝ := fun k => l.1 * sin (k * u m) - l.2 * cos (k * u m)
  let f : ℕ → ℝ := fun k => val m l k * w k
  have hw : ∀ k, val m l k ^ 2 + w k ^ 2 = l.1 ^ 2 + l.2 ^ 2 := by
    intro k; simp only [val, w]
    linear_combination (l.1 ^ 2 + l.2 ^ 2) * sin_sq_add_cos_sq (k * u m)
  set D := p ^ 2 * (l.1 ^ 2 + l.2 ^ 2 - p ^ 2) with hD
  have hf : ∀ k, val m l k ^ 2 = p ^ 2 → f k ^ 2 = D := by
    intro k hk
    have := hw k
    simp only [f, mul_pow]; rw [hk] at this ⊢; rw [hD]; linear_combination p ^ 2 * this
  have hinj : Set.InjOn f ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2) := by
    intro k hk k' hk' h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk hk'
    by_contra hne
    apply sin_diff_ne hm hk.1 hk'.1 hne
    -- `v w' = v' w` up to the common square
    have e1 : val m l k * w k' = val m l k' * w k := by
      have hv : val m l k * val m l k' ≠ 0 := by
        have h2 : (val m l k * val m l k') ^ 2 = (p ^ 2) ^ 2 := by rw [mul_pow, hk.2, hk'.2]; ring
        intro h3; rw [h3] at h2
        have : 0 < (p ^ 2) ^ 2 := by positivity
        rw [← h2] at this; norm_num at this
      apply mul_left_cancel₀ hv
      simp only [f] at h
      linear_combination (val m l k' * w k') * hk.2 - (val m l k * w k) * hk'.2 - p ^ 2 * h
    apply (mul_eq_zero.1 (?_ : (l.1 ^ 2 + l.2 ^ 2) * _ = 0)).resolve_left hrho
    simp only [val, w] at e1
    linear_combination -e1
  rw [← Finset.card_image_of_injOn hinj]
  have : (((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2).image f) ⊆ {√D, -√D} := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have h := hf k (Finset.mem_filter.1 hk).2
    have hD0 : 0 ≤ D := by rw [← h]; positivity
    have : f k ^ 2 = √D ^ 2 := by rw [h, Real.sq_sqrt hD0]
    simpa using sq_eq_sq_iff_eq_or_eq_neg.1 this
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem S0_sub {k : ℕ} {x : ℝ} (h : x ∈ S0 m k) : x ∈ R m k ∨ x ^ 2 = p ^ 2 := by
  unfold S0 at h
  split_ifs at h
  · simp at h
  · exact Or.inl (Finset.mem_of_mem_erase h)
  · rcases Finset.mem_union.1 h with h | h
    · exact Or.inl h
    · right
      rcases mem_feet.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> ring

theorem max0 (hm : 5 ≤ m) (hodd : m % 2 = 1) (l : ℝ × ℝ) (hl : l ∉ Lam m) : cnt m (S0 m) l ≤ 6 * m - 3 := by
  have h0 := p_pos
  have hm2 : 2 ≤ m := by omega
  by_cases hz : l = (0, 0)
  · rw [hz]; exact inf_le hm hodd
  rw [Lam, Finset.mem_union, not_or] at hl
  obtain ⟨hs0, hs1⟩ := hl
  have hr' : ((p⁻¹ * l.1, p⁻¹ * l.2) : ℝ × ℝ) ≠ (0, 0) := by
    intro h
    simp only [Prod.mk.injEq, mul_eq_zero, inv_eq_zero, h0.ne', false_or] at h
    exact hz (Prod.ext h.1 h.2)
  have c0 := few hm2 0 l hz (fun g hg => not_star hm2 (by omega) (by simpa using hg) hs0)
  have c1 := few hm2 0 (p⁻¹ * l.1, p⁻¹ * l.2) hr' (by
    intro g hg h
    apply not_star hm2 (s := p) (g := g) (by omega) (by simpa using hg) hs1
    simp only [starLine, Prod.mk.injEq, one_mul] at h ⊢
    ext
    · rw [← h.1]; field_simp
    · rw [← h.2]; field_simp)
  have cz : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk k' hk'
    rw [Finset.mem_filter, Finset.mem_range] at hk hk'
    by_contra hne
    apply hz
    have hd := sin_diff_ne hm2 hk.1 hk'.1 hne
    simp only [val] at hk hk'
    ext
    · apply (mul_eq_zero.1 (?_ : l.1 * _ = 0)).resolve_right hd
      linear_combination sin (k * u m) * hk'.2 - sin (k' * u m) * hk.2
    · apply (mul_eq_zero.1 (?_ : l.2 * _ = 0)).resolve_right hd
      linear_combination cos (k' * u m) * hk.2 - cos (k * u m) * hk'.2
  have cf := feet_le hm2 l hz
  have sub : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ S0 m k) ⊆
      (((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0) ∪
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2)) ∪
      (Hit m 0 l ∪ Hit m 0 (p⁻¹ * l.1, p⁻¹ * l.2)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hk1 := Finset.mem_range.1 hk.1
    simp only [Finset.mem_union, Finset.mem_filter, mem_Hit, hk.1, hk1, true_and]
    rcases S0_sub hk.2 with h | h
    · rcases mem_R.1 h with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · by_cases h3 : j = 3 * m
        · left; left; rw [h, h3, cos_three_m hm2]
        · right; left
          exact ⟨j, by rw [mem_J] at hj; exact mem_Js.2 (by omega), h⟩
      · by_cases h3 : j = 3 * m
        · left; left; rw [h, h3, cos_three_m hm2, mul_zero]
        · right; right
          refine ⟨j, by rw [mem_J] at hj; exact mem_Js.2 (by omega), ?_⟩
          have : cos (j * u m) = p⁻¹ * val m l k := by rw [h]; field_simp
          rw [this]; simp only [val]; ring
    · left; right; exact h
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le (((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0) ∪
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2))
      (Hit m 0 l ∪ Hit m 0 (p⁻¹ * l.1, p⁻¹ * l.2))
  have h3 := Finset.card_union_le ((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0)
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2)
  have h4 := Finset.card_union_le (Hit m 0 l) (Hit m 0 (p⁻¹ * l.1, p⁻¹ * l.2))
  unfold cnt
  omega

end OddC

end S_OddC_Max

section S_Ev30_Line

/-! Adding a generic line `l` of a given direction to a finite set `P` of points of the projective plane
(vectors in `ℝ³`), together with its intersections with some lines `M ⊆ Λ`.
Every line outside `Λ ∪ {l}` keeps its number of points or has at most two. -/

open Matrix

namespace Ev30

abbrev V := Fin 3 → ℝ

/-- Cross product. -/
def cr (a b : V) : V := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cr0 (a b : V) : cr a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
theorem cr1 (a b : V) : cr a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
theorem cr2 (a b : V) : cr a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem dot_left (a b : V) : a ⬝ᵥ cr a b = 0 := by rw [Transfer.dot3, cr0, cr1, cr2]; ring
theorem dot_right (a b : V) : b ⬝ᵥ cr a b = 0 := by rw [Transfer.dot3, cr0, cr1, cr2]; ring
theorem cr_self (a : V) : cr a a = 0 := by
  ext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_comm {a b : V} (h : cr a b = 0) : cr b a = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  rw [cr0] at h0; rw [cr1] at h1; rw [cr2] at h2
  simp only [Pi.zero_apply] at h0 h1 h2
  ext i; fin_cases i
  · change cr b a 0 = 0; rw [cr0]; linarith
  · change cr b a 1 = 0; rw [cr1]; linarith
  · change cr b a 2 = 0; rw [cr2]; linarith
theorem cr_smul (a : V) (c : ℝ) : cr a (c • a) = 0 := by
  ext i; fin_cases i <;> simp [cr] <;> ring

theorem par {x y : V} (hx : x ≠ 0) (h : cr y x = 0) : ∃ c : ℝ, y = c • x := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  rw [cr0] at h0; rw [cr1] at h1; rw [cr2] at h2
  simp only [Pi.zero_apply] at h0 h1 h2
  by_cases a : x 0 = 0
  · by_cases b : x 1 = 0
    · by_cases c : x 2 = 0
      · exact absurd (by ext i; fin_cases i <;> assumption) hx
      · refine ⟨y 2 / x 2, ?_⟩
        ext i; fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> field_simp <;> simp <;> linarith
    · refine ⟨y 1 / x 1, ?_⟩
      ext i; fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> field_simp <;> simp <;> linarith
  · refine ⟨y 0 / x 0, ?_⟩
    ext i; fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> field_simp <;> simp <;> linarith

theorem key {a b x : V} (h : cr a b ≠ 0) (hx : x ≠ 0) (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ cr a b = c • x := by
  rw [Transfer.dot3] at ha hb
  obtain ⟨c, hc⟩ := par (y := cr a b) hx (by
    ext i; fin_cases i
    · change cr (cr a b) x 0 = 0; rw [cr0, cr1, cr2]; linear_combination b 0 * ha - a 0 * hb
    · change cr (cr a b) x 1 = 0; rw [cr1, cr0, cr2]; linear_combination b 1 * ha - a 1 * hb
    · change cr (cr a b) x 2 = 0; rw [cr2, cr0, cr1]; linear_combination b 2 * ha - a 2 * hb)
  exact ⟨c, by rintro rfl; exact h (by rw [hc, zero_smul]), hc⟩

theorem dot_smul' (a x : V) (c : ℝ) : a ⬝ᵥ (c • x) = c * (a ⬝ᵥ x) := by
  simp only [Transfer.dot3, Pi.smul_apply, smul_eq_mul]; ring
theorem dot_comm' (a b : V) : a ⬝ᵥ b = b ⬝ᵥ a := by simp only [Transfer.dot3]; ring

/-- Two points on two different lines are the same. -/
theorem par2 {a b x y : V} (h : cr a b ≠ 0) (hx : a ⬝ᵥ x = 0) (hx' : b ⬝ᵥ x = 0) (hy : a ⬝ᵥ y = 0)
    (hy' : b ⬝ᵥ y = 0) : cr x y = 0 := by
  by_contra hc
  have ha : a ≠ 0 := by rintro rfl; apply h; ext i; fin_cases i <;> simp [cr]
  obtain ⟨c, hc0, h1⟩ := key hc ha (by rw [dot_comm']; exact hx) (by rw [dot_comm']; exact hy)
  apply h
  have h2 : cr (c • a) b = 0 := by
    rw [← h1]
    rw [Transfer.dot3] at hx' hy'
    ext i; fin_cases i
    · change cr (cr x y) b 0 = 0; rw [cr0, cr1, cr2]; linear_combination y 0 * hx' - x 0 * hy'
    · change cr (cr x y) b 1 = 0; rw [cr1, cr0, cr2]; linear_combination y 1 * hx' - x 1 * hy'
    · change cr (cr x y) b 2 = 0; rw [cr2, cr0, cr1]; linear_combination y 2 * hx' - x 2 * hy'
  have h3 : cr (c • a) b = c • cr a b := by
    ext i; fin_cases i <;> simp [cr] <;> ring
  rw [h3] at h2
  exact (smul_eq_zero.1 h2).resolve_left hc0

/-- Nonzero and pairwise not proportional. -/
def Good (P : Finset V) : Prop := (∀ p ∈ P, p ≠ 0) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → cr p q ≠ 0

theorem good_of {P : Finset V} (h : ∀ p ∈ P, p ≠ 0)
    (h2 : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ c : ℝ, q ≠ c • p) : Good P :=
  ⟨h, fun p hp q hq hne hc => by
    obtain ⟨c, hc⟩ := par (h p hp) (cr_comm hc)
    exact h2 p hp q hq hne c hc⟩
theorem Good.np {P : Finset V} (h : Good P) : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ c : ℝ, q ≠ c • p := by
  rintro p hp q hq hne c rfl
  exact h.2 p hp _ hq hne (cr_smul p c)

open Classical in
/-- Number of points of `P` on the line `v`. -/
noncomputable def cn (P : Finset V) (v : V) : ℕ := (P.filter fun p => v ⬝ᵥ p = 0).card

theorem cn_ncard (P : Finset V) (v : V) : {p | p ∈ P ∧ v ⬝ᵥ p = 0}.ncard = cn P v := by
  classical
  unfold cn
  rw [← Set.ncard_coe_finset]; congr 1; ext p; simp

open Classical in
theorem addline {P Λ M : Finset V} {d0 d1 : ℝ} (hd : d0 ^ 2 + d1 ^ 2 ≠ 0) (hP : Good P) (hΛ : Good Λ)
    (hM : M ⊆ Λ) (hM2 : ∀ μ ∈ M, μ 0 * d1 - μ 1 * d0 ≠ 0) :
    ∃ (l : V) (Q : Finset V), l 0 = d0 ∧ l 1 = d1 ∧ Good (P ∪ Q) ∧ Disjoint P Q ∧ Q.card = M.card ∧
      l ≠ 0 ∧ (∀ v ∈ Λ, cr v l ≠ 0) ∧
      (∀ v ∈ Λ, cn (P ∪ Q) v = cn P v + if v ∈ M then 1 else 0) ∧
      cn (P ∪ Q) l = (P.filter fun p => p 2 = 0 ∧ d0 * p 0 + d1 * p 1 = 0).card + M.card ∧
      ∀ v, v ≠ 0 → (∀ w ∈ Λ, cr w v ≠ 0) → cr l v ≠ 0 →
        cn (P ∪ Q) v = cn P v ∨ cn (P ∪ Q) v ≤ 2 := by
  set G : Finset V := Λ ∪ (P ×ˢ P).image (fun z => cr z.1 z.2) with hG
  set Z : Finset V := P ∪ (G ×ˢ G).image (fun z => cr z.1 z.2) with hZ
  obtain ⟨h, hh⟩ := Infinite.exists_notMem_finset (Z.image (fun z => (d0 * z 0 + d1 * z 1) / z 2) ∪
    Λ.image (fun z => -(z 2 * (d0 ^ 2 + d1 ^ 2)) / (d0 * z 0 + d1 * z 1)))
  rw [Finset.mem_union, not_or] at hh
  obtain ⟨hh1, hh2⟩ := hh
  set l : V := ![d0, d1, -h] with hl
  have l0 : l 0 = d0 := rfl
  have l1 : l 1 = d1 := rfl
  have l2 : l 2 = -h := rfl
  have hz : ∀ z ∈ Z, z 2 ≠ 0 → l ⬝ᵥ z ≠ 0 := by
    intro z hz h2 h3
    apply hh1
    refine Finset.mem_image.2 ⟨z, hz, ?_⟩
    rw [Transfer.dot3, l0, l1, l2] at h3
    rw [div_eq_iff h2]; linarith
  have hlΛ : ∀ v ∈ Λ, cr v l ≠ 0 := by
    intro v hv hc
    have hl' : l ≠ 0 := by
      intro h; apply hd; rw [← l0, ← l1, h]; simp
    obtain ⟨c, hc⟩ := par hl' hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hΛ.1 v hv (by rw [hc, zero_smul])
    apply hh2
    refine Finset.mem_image.2 ⟨v, hv, ?_⟩
    have e0 : v 0 = c * d0 := by rw [hc]; simp [l0]
    have e1 : v 1 = c * d1 := by rw [hc]; simp [l1]
    have e2 : v 2 = c * -h := by rw [hc]; simp [l2]
    have : d0 * v 0 + d1 * v 1 ≠ 0 := by
      rw [e0, e1, show d0 * (c * d0) + d1 * (c * d1) = c * (d0 ^ 2 + d1 ^ 2) by ring]
      exact mul_ne_zero hc0 hd
    rw [div_eq_iff this, e0, e1, e2]; ring
  have x2 : ∀ μ ∈ M, cr μ l 2 ≠ 0 := by
    intro μ hμ; rw [cr2, l0, l1]; exact hM2 μ hμ
  have x0 : ∀ μ ∈ M, cr μ l ≠ 0 := by
    intro μ hμ h; apply x2 μ hμ; rw [h]; rfl
  have A : ∀ μ ∈ M, ∀ w ∈ G, cr μ w ≠ 0 → w ⬝ᵥ cr μ l ≠ 0 := by
    intro μ hμ w hw hne h0
    obtain ⟨c, hc, e⟩ := key hne (x0 μ hμ) (dot_left _ _) h0
    refine hz (cr μ w) ?_ ?_ ?_
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(μ, w), Finset.mem_product.2 ⟨Finset.mem_union_left _ (hM hμ), hw⟩, rfl⟩)
    · rw [e]; exact mul_ne_zero hc (x2 μ hμ)
    · rw [e, dot_smul', dot_right, mul_zero]
  have AΛ : ∀ μ ∈ M, ∀ w ∈ Λ, w ≠ μ → w ⬝ᵥ cr μ l ≠ 0 := fun μ hμ w hw hne =>
    A μ hμ w (Finset.mem_union_left _ hw) (hΛ.2 μ (hM hμ) w hw hne.symm)
  set Q := M.image (fun μ => cr μ l) with hQ
  have mQ : ∀ x ∈ Q, ∃ μ ∈ M, cr μ l = x := fun x hx => Finset.mem_image.1 hx
  have PQ : ∀ p ∈ P, ∀ x ∈ Q, cr p x ≠ 0 := by
    intro p hp x hx hc
    obtain ⟨μ, hμ, rfl⟩ := mQ x hx
    obtain ⟨c, hc⟩ := par (x0 μ hμ) hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hP.1 p hp (by rw [hc, zero_smul])
    refine hz p (Finset.mem_union_left _ hp) ?_ ?_
    · rw [hc]; exact mul_ne_zero hc0 (x2 μ hμ)
    · rw [hc, dot_smul', dot_right, mul_zero]
  have QQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → cr x y ≠ 0 := by
    intro x hx y hy hne hc
    obtain ⟨μ, hμ, rfl⟩ := mQ x hx
    obtain ⟨ν, hν, rfl⟩ := mQ y hy
    obtain ⟨c, hc⟩ := par (x0 μ hμ) (cr_comm hc)
    refine AΛ ν hν μ (hM hμ) (fun h => hne (by rw [h])) ?_
    rw [hc, dot_smul', dot_left, mul_zero]
  have dis : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro p hp hq; exact PQ p hp p hq (cr_self p)
  have cQ : Q.card = M.card := by
    apply Finset.card_image_of_injOn
    intro μ hμ ν hν h
    by_contra hne
    refine AΛ ν hν μ (hM hμ) hne ?_
    simp only at h
    rw [← h, dot_left]
  have add : ∀ v, cn (P ∪ Q) v = cn P v + cn Q v := by
    intro v; unfold cn
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter dis
  refine ⟨l, Q, l0, l1, ⟨?_, ?_⟩, dis, cQ, ?_, hlΛ, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact hP.1 p hp
    · obtain ⟨μ, hμ, rfl⟩ := mQ p hp; exact x0 μ hμ
  · intro p hp q hq hne
    rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
    · exact hP.2 p hp q hq hne
    · exact PQ p hp q hq
    · exact fun h => PQ q hq p hp (cr_comm h)
    · exact QQ p hp q hq hne
  · intro h; apply hd; rw [← l0, ← l1, h]; simp
  · intro v hv
    rw [add]; congr 1
    unfold cn
    split_ifs with hvM
    · rw [Finset.card_eq_one]
      refine ⟨cr v l, ?_⟩
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, h⟩
        obtain ⟨μ, hμ, rfl⟩ := mQ x hx
        by_contra hne
        exact AΛ μ hμ v hv (fun h => hne (by rw [h])) h
      · rintro rfl; exact ⟨Finset.mem_image.2 ⟨v, hvM, rfl⟩, dot_left _ _⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      obtain ⟨μ, hμ, rfl⟩ := mQ x hx
      exact AΛ μ hμ v hv (fun h => hvM (h ▸ hμ))
  · rw [add, ← cQ]; congr 1
    · unfold cn; congr 1; apply Finset.filter_congr
      intro p hp
      rw [Transfer.dot3, l0, l1]
      constructor
      · intro h
        have : p 2 = 0 := by
          by_contra h2; exact hz p (Finset.mem_union_left _ hp) h2 (by rw [Transfer.dot3, l0, l1, h])
        rw [this] at h; exact ⟨this, by linarith⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]; ring
    · unfold cn; congr 1; apply Finset.filter_true_of_mem
      intro x hx
      obtain ⟨μ, hμ, rfl⟩ := mQ x hx
      exact dot_right _ _
  · intro v hv hvΛ hvl
    rw [add]
    by_cases h0 : cn Q v = 0
    · left; omega
    · right
      have h1 : cn Q v ≤ 1 := by
        unfold cn; rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        by_contra hne
        apply QQ x hx.1 y hy.1 hne
        obtain ⟨μ, hμ, hx'⟩ := mQ x hx.1
        obtain ⟨ν, hν, hy'⟩ := mQ y hy.1
        exact par2 hvl (by rw [← hx']; exact dot_right _ _) hx.2 (by rw [← hy']; exact dot_right _ _) hy.2
      have h2 : cn P v ≤ 1 := by
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
        rw [Finset.mem_filter] at hx
        obtain ⟨μ, hμ, rfl⟩ := mQ x hx.1
        unfold cn; rw [Finset.card_le_one]
        intro p hp q hq
        rw [Finset.mem_filter] at hp hq
        by_contra hne
        obtain ⟨c, hc, e⟩ := key (hP.2 p hp.1 q hq.1 hne) hv (by rw [dot_comm']; exact hp.2)
          (by rw [dot_comm']; exact hq.2)
        refine A μ hμ (cr p q) (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(p, q), Finset.mem_product.2 ⟨hp.1, hq.1⟩, rfl⟩)) ?_ ?_
        · rw [e]; intro h
          have h3 : cr μ (c • v) = c • cr μ v := by
            ext i; fin_cases i <;> simp [cr] <;> ring
          rw [h3] at h
          exact hvΛ μ (hM hμ) ((smul_eq_zero.1 h).resolve_left hc)
        · rw [e, dot_comm', dot_smul', dot_comm', hx.2, mul_zero]
      omega

end Ev30

end S_Ev30_Line

section S_Ev30_Set

/-! The starting set: ring points, points at infinity on the even axes, some feet, and the
crossings `C` of a line of the outer star with the line of the inner star turned by 60 degrees.
`p = 1/φ`; the outer star has values `p cos`, the inner star has values `cos`. -/

open Real Matrix

namespace Ev30
open RL OddC
variable {m : ℕ}

/-! ### The arithmetic fact (1.4) -/

/-- If `4 cos α = 2 + 3 p` then no multiple of `α` is a multiple of `2 π` (`2 cos α` is not an
algebraic integer; here by parity in `ℤ[φ]`). -/
theorem no_period2 {α : ℝ} (h : 4 * cos α = 2 + 3 * p) (n : ℕ) : cos ((n + 1 : ℕ) * α) ≠ 1 := by
  have key : ∀ n : ℕ, ∃ a b c d : ℤ, 2 ^ n * (2 * cos (n * α)) = a + b * p ∧
      2 ^ (n + 1) * (2 * cos ((n + 1 : ℕ) * α)) = c + d * p ∧ ¬ (c % 2 = 0 ∧ d % 2 = 0) := by
    intro n
    induction n with
    | zero => exact ⟨2, 0, 2, 3, by simp, by norm_num; linarith, by norm_num⟩
    | succ n ih =>
      obtain ⟨a, b, c, d, h1, h2, h3⟩ := ih
      refine ⟨c, d, 2 * c + 3 * d - 4 * a, 3 * c - d - 4 * b, h2, ?_, by omega⟩
      have e : cos ((n + 1 + 1 : ℕ) * α) = 2 * cos α * cos ((n + 1 : ℕ) * α) - cos (n * α) := by
        have e1 : ((n + 1 + 1 : ℕ):ℝ) * α = (n + 1 : ℕ) * α + α := by push_cast; ring
        have e2 : ((n : ℕ):ℝ) * α = (n + 1 : ℕ) * α - α := by push_cast; ring
        rw [e1, e2, cos_add, cos_sub]; ring
      rw [e]
      generalize cos ((n + 1 : ℕ) * α) = X at h2 ⊢
      generalize cos (n * α) = Y at h1 ⊢
      rw [pow_succ] at h2
      rw [pow_succ, pow_succ]
      generalize (2:ℝ) ^ n = T at h1 h2 ⊢
      push_cast
      linear_combination (4 * T * X) * h + (2 + 3 * p) * h2 - 4 * h1 + (3 * d : ℝ) * p_sq
  intro h1
  obtain ⟨a, b, c, d, -, h2, h3⟩ := key n
  rw [h1, mul_one] at h2
  have hd : d = 0 := by
    by_contra hd
    apply p_irr
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
    refine ⟨(2 ^ (n + 1) * 2 - c) / d, ?_⟩
    push_cast; rw [div_eq_iff hd']; linarith
  subst hd
  have h4 : c = 2 ^ (n + 1) * 2 := by
    have : (c:ℝ) = 2 ^ (n + 1) * 2 := by rw [h2]; simp
    exact_mod_cast this
  omega

/-- `tan` of the angle between the normal of `A_a` and the point `C_a`. -/
noncomputable def t : ℝ := (2 * p - 1) / √3
theorem s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem t_s3 : t * √3 = 2 * p - 1 := by unfold t; field_simp
theorem t_sq : 3 * t ^ 2 = 5 - 8 * p := by
  have : (t * √3) ^ 2 = (2 * p - 1) ^ 2 := by rw [t_s3]
  rw [mul_pow, s3] at this
  linear_combination this + 4 * p_sq

theorem tan_ne (hm : 2 ≤ m) (j : ℤ) : sin (j * u m) ^ 2 ≠ t ^ 2 * cos (j * u m) ^ 2 := by
  intro h
  have hp := p_pos
  apply no_period2 (α := 2 * (j * u m)) ?_ (6 * m - 1)
  · have e : ((6 * m - 1 + 1 : ℕ):ℝ) * (2 * (j * u m)) = j * (2 * π) := by
      rw [Nat.sub_add_cancel (by omega), ← six_u hm]; push_cast; ring
    rw [e, cos_int_mul_two_pi]
  · rw [cos_two_mul]
    have h1 := sin_sq_add_cos_sq (j * u m)
    generalize cos (j * u m) ^ 2 = X at *
    rw [h] at h1
    have h2 : 8 * (1 - p) * X = 3 := by linear_combination 3 * h1 - X * t_sq
    rw [← p_sq] at h2
    have h3 : p ^ 2 * (2 + p) = 1 := by linear_combination (p + 1) * p_sq
    linear_combination -8 * X * h3 + (2 + p) * h2

theorem sin_zero (hm : 2 ≤ m) {e : ℤ} (h : sin (e * u m) = 0) : ∃ n : ℤ, e = 6 * m * n := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  refine ⟨n, ?_⟩
  have : (e:ℝ) = 6 * m * n := by
    apply mul_right_cancel₀ (u_pos hm).ne'
    rw [← hn, ← six_u hm]; ring
  exact_mod_cast this

/-! ### The points `C` -/

noncomputable def cpt (m g : ℕ) : V :=
  ![cos (g * u m) - t * sin (g * u m), sin (g * u m) + t * cos (g * u m), p]

theorem cpt_ax (hm : 2 ≤ m) (g k : ℕ) : ax m k ⬝ᵥ cpt m g ≠ 0 := by
  intro h
  rw [Transfer.dot3] at h
  simp [ax, cpt] at h
  apply tan_ne hm ((g:ℤ) - k)
  have e : (((g:ℤ) - k : ℤ):ℝ) * u m = g * u m - k * u m := by push_cast; ring
  rw [e, sin_sub, cos_sub]
  have : sin (g * u m) * cos (k * u m) - cos (g * u m) * sin (k * u m) =
      -(t * (cos (g * u m) * cos (k * u m) + sin (g * u m) * sin (k * u m))) := by linear_combination h
  rw [this]; ring

theorem cpt_star (s : ℝ) (g h : ℕ) : ln (starLine m s h) ⬝ᵥ cpt m g =
    s * (cos (((h:ℤ) - g : ℤ) * u m) + t * sin (((h:ℤ) - g : ℤ) * u m)) - p := by
  have e : (((h:ℤ) - g : ℤ):ℝ) * u m = h * u m - g * u m := by push_cast; ring
  rw [Transfer.dot3, e, sin_sub, cos_sub]
  simp [ln, starLine, cpt]; ring

theorem cpt_outer (hm : 2 ≤ m) {g h : ℕ} (hg : g < 12 * m) (hh : h < 12 * m) (hg2 : g % 2 = 0)
    (hh2 : h % 2 = 0) : ln (starLine m p h) ⬝ᵥ cpt m g = 0 ↔ h = g := by
  rw [cpt_star]
  constructor
  · intro H
    obtain ⟨e, he⟩ : ∃ e : ℤ, (h:ℤ) - g = 2 * e := ⟨((h:ℤ) - g) / 2, by omega⟩
    have h1 : cos (((h:ℤ) - g : ℤ) * u m) + t * sin (((h:ℤ) - g : ℤ) * u m) = 1 := by
      apply mul_left_cancel₀ p_pos.ne'; linarith
    have e2 : ((2 * e : ℤ):ℝ) * u m = 2 * (e * u m) := by push_cast; ring
    rw [he, e2, cos_two_mul, sin_two_mul] at h1
    have h2 : sin (e * u m) * (t * cos (e * u m) - sin (e * u m)) = 0 := by
      linear_combination h1 / 2 - sin_sq_add_cos_sq (e * u m)
    rcases mul_eq_zero.1 h2 with h2 | h2
    · obtain ⟨n, hn⟩ := sin_zero hm h2
      have : n = 0 := by
        by_contra hn0
        rcases lt_or_gt_of_ne hn0 with h | h
        · have : 6 * (m:ℤ) * n ≤ 6 * m * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · have : 6 * (m:ℤ) * 1 ≤ 6 * m * n := mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      subst this; omega
    · exact absurd (by rw [← sub_eq_zero.1 h2]; ring) (tan_ne hm e)
  · rintro rfl; simp

theorem cos_60 (hm : 2 ≤ m) : cos ((2 * m : ℤ) * u m) = 1 / 2 := by
  rw [← cos_two_m hm]; push_cast; rfl
theorem sin_60 (hm : 2 ≤ m) : sin ((2 * m : ℤ) * u m) = √3 / 2 := by
  rw [← sin_pi_div_three]; congr 1; have := six_u hm; push_cast; linarith

theorem cpt_inner (hm : 2 ≤ m) {g h : ℕ} (hg : g < 12 * m) (hh : h < 12 * m) (hg2 : g % 2 = 0)
    (hh2 : h % 2 = 0) : ln (starLine m 1 h) ⬝ᵥ cpt m g = 0 ↔ h = g + 2 * m ∨ h + 12 * m = g + 2 * m := by
  have h60 : cos ((2 * m : ℤ) * u m) + t * sin ((2 * m : ℤ) * u m) = p := by
    rw [cos_60 hm, sin_60 hm]; linear_combination t_s3 / 2
  rw [cpt_star, one_mul]
  constructor
  · intro H
    obtain ⟨e, he⟩ : ∃ e : ℤ, (h:ℤ) - g = 2 * e + 2 * m := ⟨((h:ℤ) - g - 2 * m) / 2, by omega⟩
    have e1 : (((h:ℤ) - g : ℤ):ℝ) * u m = ((e + 2 * m : ℤ):ℝ) * u m + e * u m := by
      rw [he]; push_cast; ring
    have e2 : ((2 * m : ℤ):ℝ) * u m = ((e + 2 * m : ℤ):ℝ) * u m - e * u m := by push_cast; ring
    rw [e1, cos_add, sin_add] at H
    rw [e2, cos_sub, sin_sub] at h60
    have h2 : sin (e * u m) * (t * cos ((e + 2 * m : ℤ) * u m) - sin ((e + 2 * m : ℤ) * u m)) = 0 := by
      linear_combination (H - h60) / 2
    rcases mul_eq_zero.1 h2 with h2 | h2
    · obtain ⟨n, hn⟩ := sin_zero hm h2
      have : n = 0 ∨ n = -1 := by
        by_contra hn0
        rcases (by omega : n ≤ -2 ∨ 1 ≤ n) with h | h
        · have : 6 * (m:ℤ) * n ≤ 6 * m * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · have : 6 * (m:ℤ) * 1 ≤ 6 * m * n := mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      rcases this with rfl | rfl <;> omega
    · exact absurd (by rw [← sub_eq_zero.1 h2]; ring) (tan_ne hm (e + 2 * m))
  · rintro (h1 | h1)
    · have : (h:ℤ) - g = 2 * m := by omega
      rw [this, h60, sub_self]
    · have : (h:ℤ) - g = 2 * m - 12 * m := by omega
      have e : ((2 * m - 12 * m : ℤ):ℝ) * u m = (2 * m : ℤ) * u m - 2 * π := by
        rw [← six_u hm]; push_cast; ring
      rw [this, e, cos_sub_two_pi, sin_sub_two_pi, h60, sub_self]

open Classical in
noncomputable def Cs (m : ℕ) : Finset V := (Finset.Ioo (3 * m) (6 * m)).image fun i => cpt m (2 * i)
theorem mem_Cs {x : V} : x ∈ Cs m ↔ ∃ i, (3 * m < i ∧ i < 6 * m) ∧ cpt m (2 * i) = x := by simp [Cs]

theorem cpt_inj (hm : 2 ≤ m) {i j : ℕ} (hi : i < 6 * m) (hj : j < 6 * m)
    (h : cpt m (2 * i) = cpt m (2 * j)) : i = j := by
  have := (cpt_outer hm (g := 2 * i) (h := 2 * i) (by omega) (by omega) (by omega) (by omega)).2 rfl
  rw [h, cpt_outer hm (by omega) (by omega) (by omega) (by omega)] at this
  omega

theorem card_Cs (hm : 2 ≤ m) : (Cs m).card = 3 * m - 1 := by
  unfold Cs
  rw [Finset.card_image_of_injOn, Nat.card_Ioo]
  · omega
  · intro i hi j hj h
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
    exact cpt_inj hm hi.2 hj.2 h

theorem cn_one {P : Finset V} {v x : V} (hx : x ∈ P) (h0 : v ⬝ᵥ x = 0)
    (h : ∀ y ∈ P, v ⬝ᵥ y = 0 → y = x) : cn P v = 1 := by
  unfold cn
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y; rw [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun hy => h y hy.1 hy.2, by rintro rfl; exact ⟨hx, h0⟩⟩
theorem cn_zero {P : Finset V} {v : V} (h : ∀ y ∈ P, v ⬝ᵥ y ≠ 0) : cn P v = 0 := by
  unfold cn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun x hx => h x hx

theorem Cs_outer (hm : 2 ≤ m) {h : ℕ} (hh : h < 12 * m) (hh2 : h % 2 = 0) :
    cn (Cs m) (ln (starLine m p h)) = if 6 * m < h then 1 else 0 := by
  split_ifs with h6
  · refine cn_one (x := cpt m (2 * (h / 2))) (mem_Cs.2 ⟨h / 2, by omega, rfl⟩)
      ((cpt_outer hm (by omega) hh (by omega) hh2).2 (by omega)) ?_
    intro y hy h0
    obtain ⟨i, hi, rfl⟩ := mem_Cs.1 hy
    rw [cpt_outer hm (by omega) hh (by omega) hh2] at h0
    congr 1; omega
  · refine cn_zero fun y hy h0 => ?_
    obtain ⟨i, hi, rfl⟩ := mem_Cs.1 hy
    rw [cpt_outer hm (by omega) hh (by omega) hh2] at h0
    omega

theorem Cs_inner (hm : 2 ≤ m) {h : ℕ} (hh : h < 12 * m) (hh2 : h % 2 = 0) :
    cn (Cs m) (ln (starLine m 1 h)) = if 2 * m ≤ h ∧ h ≤ 8 * m then 0 else 1 := by
  split_ifs with h6
  · refine cn_zero fun y hy h0 => ?_
    obtain ⟨i, hi, rfl⟩ := mem_Cs.1 hy
    rw [cpt_inner hm (by omega) hh (by omega) hh2] at h0
    omega
  · obtain ⟨i, hi, hi'⟩ : ∃ i, (3 * m < i ∧ i < 6 * m) ∧ (h = 2 * i + 2 * m ∨ h + 12 * m = 2 * i + 2 * m) := by
      by_cases h7 : h < 2 * m
      · exact ⟨h / 2 + 5 * m, by omega, by omega⟩
      · exact ⟨h / 2 - m, by omega, by omega⟩
    refine cn_one (x := cpt m (2 * i)) (mem_Cs.2 ⟨i, hi, rfl⟩)
      ((cpt_inner hm (by omega) hh (by omega) hh2).2 hi') ?_
    intro y hy h0
    obtain ⟨j, hj, rfl⟩ := mem_Cs.1 hy
    rw [cpt_inner hm (by omega) hh (by omega) hh2] at h0
    congr 1; omega

/-! ### The points on the axes -/

noncomputable def S0 (m k : ℕ) : Finset ℝ :=
  R m k ∪ ((if k % 2 = 0 then {0, p} else ∅) ∪ if k = 0 then {-p, -1} else ∅)
theorem mem_S0 {k : ℕ} {x : ℝ} : x ∈ S0 m k ↔
    x ∈ R m k ∨ (k % 2 = 0 ∧ (x = 0 ∨ x = p)) ∨ (k = 0 ∧ (x = -p ∨ x = -1)) := by
  unfold S0; split_ifs <;> simp [*] <;> first | omega | tauto

theorem card_S0 {s : ℕ} (hs : s % 2 = 1) (k : ℕ) : (S0 (5 * s) k).card + 1 + (if k = 0 then 0 else 2) +
    (if k % 2 = 0 ∧ k ≠ 0 then 1 else 0) ≤ 6 * (5 * s) := by
  have hs1 : 1 ≤ s := by omega
  have hm : 2 ≤ 5 * s := by omega
  unfold S0
  by_cases h2 : k % 2 = 1
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Finset.union_empty, Finset.union_empty]
    have h3 := card_R (m := 5 * s) (k := k) hm {9 * s, 15 * s, 21 * s} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨mem_J.2 (by omega), 3 * s, mem_J.2 (by omega), sh1 hs1⟩
      · refine ⟨mem_J.2 (by omega), 15 * s, mem_J.2 (by omega), ?_⟩
        have := cos_three_m hm
        rw [show 3 * (5 * s) = 15 * s by ring] at this
        rw [this, mul_zero]
      · exact ⟨mem_J.2 (by omega), 27 * s, mem_J.2 (by omega),
          sh_neg hs1 (sh1 hs1) (by omega) (by omega)⟩)
    have h4 : ({9 * s, 15 * s, 21 * s} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩
    have := card_J_odd (m := 5 * s) h2
    omega
  · have h3 := card_R (m := 5 * s) (k := k) hm ({10 * s, 12 * s} ∪ {18 * s, 20 * s}) (by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with (rfl | rfl) | (rfl | rfl)
      · exact ⟨mem_J.2 (by omega), 6 * s, mem_J.2 (by omega), sh2 hs1⟩
      · exact ⟨mem_J.2 (by omega), 10 * s, mem_J.2 (by omega), sh3 hs1⟩
      · exact ⟨mem_J.2 (by omega), 20 * s, mem_J.2 (by omega),
          sh_neg hs1 (sh3 hs1) (by omega) (by omega)⟩
      · exact ⟨mem_J.2 (by omega), 24 * s, mem_J.2 (by omega),
          sh_neg hs1 (sh2 hs1) (by omega) (by omega)⟩)
    have h4 : (({10 * s, 12 * s} ∪ {18 * s, 20 * s} : Finset ℕ)).card = 4 := by
      rw [Finset.card_union_of_disjoint, Finset.card_pair (by omega), Finset.card_pair (by omega)]
      rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := card_J_even (m := 5 * s) (k := k) (by omega)
    have h5 := Finset.card_union_le (R (5 * s) k)
      ((if k % 2 = 0 then {0, p} else ∅) ∪ if k = 0 then {-p, -1} else ∅)
    have h6 := Finset.card_union_le (if k % 2 = 0 then ({0, p} : Finset ℝ) else ∅)
      (if k = 0 then {-p, -1} else ∅)
    have h7 : (if k % 2 = 0 then ({0, p} : Finset ℝ) else ∅).card ≤ 2 := by
      split_ifs; exacts [Finset.card_le_two, by simp]
    have h8 : (if k = 0 then ({-p, -1} : Finset ℝ) else ∅).card ≤ if k = 0 then 2 else 0 := by
      split_ifs; exacts [Finset.card_le_two, by simp]
    split_ifs at h5 h6 h7 h8 ⊢ <;> omega

/-- A line that meets every axis but one in the set. -/
theorem count_foot {l : ℝ × ℝ} {f : ℕ} (hf : f < 6 * m) (h : ∀ k < 6 * m, k ≠ f → val m l k ∈ S0 m k)
    {b : ℕ} (hb : b = 1 ∧ val m l f ∈ S0 m f ∨ b = 0 ∧ val m l f ∉ S0 m f) :
    cnt m (S0 m) l = 6 * m - 1 + b := by
  unfold cnt
  rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rw [Finset.filter_true_of_mem, Finset.card_range]
    · omega
    · intro k hk
      by_cases hkf : k = f
      · rw [hkf]; exact hb
      · exact h k (Finset.mem_range.1 hk) hkf
  · have : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ S0 m k) = (Finset.range (6 * m)).erase f := by
      ext k; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rintro rfl; exact hb h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h k h2 h1⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_range.2 hf), Finset.card_range]; rfl

theorem nonfoot (hm : 2 ≤ m) {k g : ℕ} (hk : k < 6 * m) (hg : g < 12 * m) (hg2 : g % 2 = 0)
    (h1 : k ≠ g) (h2 : k + 6 * m ≠ g) : ∃ j ∈ J m k, cos (((k:ℝ) - g) * u m) = cos (j * u m) := by
  obtain ⟨j, j1, j2, j3, hc⟩ := reduce' hm hk hg h1 h2
  exact ⟨j, mem_J.2 (by omega), hc⟩

theorem cnt_inner (hm : 2 ≤ m) {g : ℕ} (hg : g < 12 * m) (hg2 : g % 2 = 0) :
    cnt m (S0 m) (starLine m 1 g) = 6 * m - 1 + if g = 6 * m then 1 else 0 := by
  have h0 := p_pos; have h1 := p_lt
  apply count_foot (f := if g < 6 * m then g else g - 6 * m) (by split_ifs <;> omega)
  · intro k hk hf
    obtain ⟨j, hj, h⟩ := nonfoot hm hk hg hg2 (by split_ifs at hf <;> omega) (by split_ifs at hf <;> omega)
    rw [val_star, one_mul]
    exact mem_S0.2 (Or.inl (mem_R.2 (Or.inl ⟨j, hj, h⟩)))
  · rw [val_star, one_mul]
    by_cases h6 : g < 6 * m
    · right
      rw [if_pos h6, if_neg (by omega), sub_self, zero_mul, cos_zero]
      refine ⟨rfl, ?_⟩
      rw [mem_S0, or_iff_right (one_notMem hm (by norm_num))]
      rintro (⟨-, h | h⟩ | ⟨-, h | h⟩) <;> linarith
    · obtain ⟨f, rfl⟩ : ∃ f, g = f + 6 * m := ⟨g - 6 * m, by omega⟩
      rw [if_neg h6, Nat.add_sub_cancel, cos_opp hm]
      by_cases hf : f = 0
      · left; exact ⟨if_pos (by omega), mem_S0.2 (Or.inr (Or.inr ⟨hf, Or.inr rfl⟩))⟩
      · right
        refine ⟨if_neg (by omega), ?_⟩
        rw [mem_S0, or_iff_right (one_notMem hm (by norm_num))]
        rintro (⟨-, h | h⟩ | ⟨h, -⟩)
        · linarith
        · linarith
        · exact hf h

theorem cnt_outer (hm : 2 ≤ m) {g : ℕ} (hg : g < 12 * m) (hg2 : g % 2 = 0) :
    cnt m (S0 m) (starLine m p g) = 6 * m - 1 + if 6 * m < g then 0 else 1 := by
  have h0 := p_pos; have h1 := p_lt
  apply count_foot (f := if g < 6 * m then g else g - 6 * m) (by split_ifs <;> omega)
  · intro k hk hf
    obtain ⟨j, hj, h⟩ := nonfoot hm hk hg hg2 (by split_ifs at hf <;> omega) (by split_ifs at hf <;> omega)
    rw [val_star]
    exact mem_S0.2 (Or.inl (mem_R.2 (Or.inr ⟨j, hj, by rw [h]⟩)))
  · rw [val_star]
    by_cases h6 : g < 6 * m
    · left
      rw [if_pos h6, if_neg (by omega), sub_self, zero_mul, cos_zero, mul_one]
      exact ⟨rfl, mem_S0.2 (Or.inr (Or.inl ⟨hg2, Or.inr rfl⟩))⟩
    · obtain ⟨f, rfl⟩ : ∃ f, g = f + 6 * m := ⟨g - 6 * m, by omega⟩
      rw [if_neg h6, Nat.add_sub_cancel, cos_opp hm, mul_neg, mul_one]
      by_cases hf : f = 0
      · left; exact ⟨if_neg (by omega), mem_S0.2 (Or.inr (Or.inr ⟨hf, Or.inl rfl⟩))⟩
      · right
        refine ⟨if_pos (by omega), ?_⟩
        rw [mem_S0, or_iff_right (p_notMem hm (by ring))]
        rintro (⟨-, h | h⟩ | ⟨h, -⟩)
        · linarith
        · linarith
        · exact hf h

theorem cnt_inf (hm : 2 ≤ m) (hodd : m % 2 = 1) : cnt m (S0 m) (0, 0) = 6 * m := by
  unfold cnt
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro k hk
  simp only [val, zero_mul, add_zero]
  rw [mem_S0]
  by_cases h : k % 2 = 0
  · exact Or.inr (Or.inl ⟨h, Or.inl rfl⟩)
  · exact Or.inl (mem_R.2 (Or.inl ⟨3 * m, mem_J.2 (by omega), (cos_three_m hm).symm⟩))

/-! ### Together -/

open Classical in
noncomputable def P0 (m : ℕ) : Finset V := Pts m (S0 m) ∪ Cs m

theorem Pts_axis (hm : 2 ≤ m) {S : ℕ → Finset ℝ} {x : V} (h : x ∈ Pts m S) : ∃ k < 6 * m, ax m k ⬝ᵥ x = 0 := by
  rcases mem_Pts.1 h with rfl | ⟨k, hk, q, _, rfl⟩
  · exact ⟨0, by omega, by rw [Transfer.dot3]; simp [ax, org]⟩
  · exact ⟨k, hk, by rw [Transfer.dot3]; simp [ax, pt]; ring⟩

theorem good_P0 (hm : 2 ≤ m) : Good (P0 m) := by
  have hc0 : ∀ g, cpt m g ≠ 0 := fun g h => by
    have := congrFun h 2; simp [cpt, p_pos.ne'] at this
  apply good_of
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Pts_ne x hx
    · obtain ⟨i, _, rfl⟩ := mem_Cs.1 hx; exact hc0 _
  · intro x hx y hy hne c hc
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact Pts_np hm x hx y hy hne c hc
    · obtain ⟨i, _, rfl⟩ := mem_Cs.1 hy
      obtain ⟨k, _, h⟩ := Pts_axis hm hx
      exact cpt_ax hm _ k (by rw [hc, dot_smul', h, mul_zero])
    · obtain ⟨i, _, rfl⟩ := mem_Cs.1 hx
      obtain ⟨k, _, h⟩ := Pts_axis hm hy
      rw [hc, dot_smul'] at h
      have := (mul_eq_zero.1 h).resolve_right (cpt_ax hm _ k)
      exact Pts_ne y hy (by rw [hc, this, zero_smul])
    · obtain ⟨i, _, rfl⟩ := mem_Cs.1 hx
      obtain ⟨j, _, rfl⟩ := mem_Cs.1 hy
      have h2 := congrFun hc 2
      simp [cpt, p_pos.ne'] at h2
      exact hne (by rw [hc, h2, one_smul])

theorem disj (hm : 2 ≤ m) : Disjoint (Pts m (S0 m)) (Cs m) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := mem_Cs.1 hy
  obtain ⟨k, _, h⟩ := Pts_axis hm hx
  exact cpt_ax hm _ k h

theorem cn_P0 (hm : 2 ≤ m) (v : V) : cn (P0 m) v = cn (Pts m (S0 m)) v + cn (Cs m) v := by
  classical
  unfold cn P0
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (disj hm)

theorem cn_ln (hm : 2 ≤ m) (l : ℝ × ℝ) : cn (P0 m) (ln l) = cnt m (S0 m) l + cn (Cs m) (ln l) := by
  rw [cn_P0 hm, ← cn_ncard, ncard_ln hm]; rfl
theorem cn_ax (hm : 2 ≤ m) {k : ℕ} (hk : k < 6 * m) : cn (P0 m) (ax m k) = (S0 m k).card + 1 := by
  rw [cn_P0 hm, cn_zero (P := Cs m), add_zero, ← cn_ncard,
    ncard_ax hm _ hk (ax m k) (ax_ne k) (by simp [ax]) (by simp [ax]; ring)]
  intro y hy; obtain ⟨i, _, rfl⟩ := mem_Cs.1 hy; exact cpt_ax hm _ k
theorem card_P0 (hm : 2 ≤ m) : (P0 m).card = ∑ k ∈ Finset.range (6 * m), (S0 m k).card + 1 + (3 * m - 1) := by
  unfold P0
  rw [Finset.card_union_of_disjoint (disj hm), card_Pts hm, card_Cs hm]

theorem P0_inf (hm : 2 ≤ m) (hodd : m % 2 = 1) : cn (P0 m) (ln (0, 0)) = 6 * m := by
  rw [cn_ln hm, cnt_inf hm hodd, cn_zero, add_zero]
  intro y hy; obtain ⟨i, _, rfl⟩ := mem_Cs.1 hy
  rw [Transfer.dot3]; simp [ln, cpt, p_pos.ne']
theorem P0_outer (hm : 2 ≤ m) {g : ℕ} (hg : g < 12 * m) (hg2 : g % 2 = 0) :
    cn (P0 m) (ln (starLine m p g)) = 6 * m := by
  rw [cn_ln hm, cnt_outer hm hg hg2, Cs_outer hm hg hg2]; split_ifs <;> omega
theorem P0_inner (hm : 2 ≤ m) {g : ℕ} (hg : g < 12 * m) (hg2 : g % 2 = 0) :
    cn (P0 m) (ln (starLine m 1 g)) + (if 2 * m ≤ g ∧ g ≤ 8 * m ∧ g ≠ 6 * m then 1 else 0) = 6 * m := by
  rw [cn_ln hm, cnt_inner hm hg hg2, Cs_inner hm hg hg2]; split_ifs <;> omega

end Ev30

end S_Ev30_Set

section S_Ev30_Fill

/-! Filling every axis up to `N` points, one generic point at a time. -/

open Real Matrix

namespace Ev30
open RL
variable {m : ℕ}

theorem cn_par {P : Finset V} {l v : V} (hl : l ≠ 0) (hv : v ≠ 0) (h : cr l v = 0) : cn P v = cn P l := by
  classical
  obtain ⟨c, rfl⟩ := par hl (cr_comm h)
  have hc : c ≠ 0 := by rintro rfl; exact hv (zero_smul _ _)
  unfold cn; congr 1; apply Finset.filter_congr
  intro p _
  rw [dot_comm', dot_smul', dot_comm' p l, mul_eq_zero, or_iff_right hc]

open Classical in
/-- At most one point at infinity in a given direction. -/
theorem inf_dir {P : Finset V} (hP : Good P) {d0 d1 : ℝ} (hd : d0 ^ 2 + d1 ^ 2 ≠ 0) :
    (P.filter fun p => p 2 = 0 ∧ d0 * p 0 + d1 * p 1 = 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  rw [Finset.mem_filter] at hp hq
  by_contra hne
  apply hP.2 p hp.1 q hq.1 hne
  refine par2 (a := ![d0, d1, 0]) (b := ![0, 0, 1]) ?_ ?_ ?_ ?_ ?_
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [cr] at h0 h1
    apply hd; rw [h0, h1]; norm_num
  · rw [Transfer.dot3]; simp; linarith [hp.2.2]
  · rw [Transfer.dot3]; simp [hp.2.1]
  · rw [Transfer.dot3]; simp; linarith [hq.2.2]
  · rw [Transfer.dot3]; simp [hq.2.1]

theorem sin_ne (hm : 2 ≤ m) {k : ℕ} (h0 : k ≠ 0) (hk : k < 6 * m) : sin (k * u m) ≠ 0 := by
  have := sin_diff_ne hm hk (by omega : 0 < 6 * m) h0
  simpa using this

theorem step (hm : 2 ≤ m) {P Λ : Finset V} (hP : Good P) (hΛ : Good Λ) (hA : ∀ k < 6 * m, ax m k ∈ Λ)
    {t : ℕ} (ht : t < 6 * m) : ∃ P' : Finset V, Good P' ∧ P'.card = P.card + 1 ∧
      cn P' (ax m t) = cn P (ax m t) + 1 ∧ (∀ v ∈ Λ, v ≠ ax m t → cn P' v = cn P v) ∧
      ∀ v, v ≠ 0 → (∀ w ∈ Λ, cr w v ≠ 0) → cn P' v = cn P v ∨ cn P' v ≤ 2 := by
  classical
  obtain ⟨d0, d1, hd, h1⟩ : ∃ d0 d1 : ℝ, d0 ^ 2 + d1 ^ 2 ≠ 0 ∧ ax m t 0 * d1 - ax m t 1 * d0 ≠ 0 := by
    by_cases h0 : t = 0
    · exact ⟨1, 0, by norm_num, by subst h0; simp [ax]⟩
    · exact ⟨0, 1, by norm_num, by simpa [ax] using sin_ne hm h0 ht⟩
  obtain ⟨l, Q, -, -, h2, h3, h4, h5, -, h6, h7, h8⟩ := addline (M := {ax m t}) hd hP hΛ
    (by simpa using hA t ht) (by simpa using h1)
  refine ⟨P ∪ Q, h2, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint h3, h4, Finset.card_singleton]
  · rw [h6 _ (hA t ht), if_pos (Finset.mem_singleton_self _)]
  · intro v hv hne; rw [h6 v hv, if_neg (by simpa using hne), add_zero]
  · intro v hv hvΛ
    by_cases hc : cr l v = 0
    · right
      rw [cn_par h5 hv hc, h7, Finset.card_singleton]
      have := inf_dir hP hd; omega
    · exact h8 v hv hvΛ hc

theorem fill (hm : 2 ≤ m) {Λ : Finset V} (hΛ : Good Λ) (hA : ∀ k < 6 * m, ax m k ∈ Λ) (M : ℕ) :
    ∀ (d : ℕ) (P : Finset V), Good P → (∀ k < 6 * m, cn P (ax m k) ≤ M) →
      ∑ k ∈ Finset.range (6 * m), (M - cn P (ax m k)) = d →
    ∃ P' : Finset V, Good P' ∧ P'.card = P.card + d ∧ (∀ k < 6 * m, cn P' (ax m k) = M) ∧
      (∀ v ∈ Λ, (∀ k < 6 * m, v ≠ ax m k) → cn P' v = cn P v) ∧
      ∀ v, v ≠ 0 → (∀ w ∈ Λ, cr w v ≠ 0) → cn P' v = cn P v ∨ cn P' v ≤ 2 := by
  intro d
  induction d with
  | zero =>
    intro P hP h h0
    rw [Finset.sum_eq_zero_iff] at h0
    refine ⟨P, hP, rfl, fun k hk => ?_, fun _ _ _ => rfl, fun _ _ _ => Or.inl rfl⟩
    have := h k hk; have := h0 k (Finset.mem_range.2 hk); omega
  | succ d ih =>
    intro P hP h h0
    obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Finset.range (6 * m), M - cn P (ax m t) ≠ 0 := by
      by_contra hc; push Not at hc
      rw [Finset.sum_eq_zero hc] at h0; omega
    have ht' := Finset.mem_range.1 ht
    obtain ⟨P1, g, c, a1, a2, a3⟩ := step hm hP hΛ hA ht'
    have a2' : ∀ k < 6 * m, k ≠ t → cn P1 (ax m k) = cn P (ax m k) := fun k hk hne =>
      a2 _ (hA k hk) (fun h => hne (ax_ax hm hk ht' (c := 1) (by rw [one_smul]; exact h.symm)))
    obtain ⟨P2, b1, b2, b3, b4, b5⟩ := ih P1 g (by
      intro k hk
      by_cases hkt : k = t
      · subst hkt; rw [a1]; omega
      · rw [a2' k hk hkt]; exact h k hk) (by
      rw [← Finset.add_sum_erase _ _ ht] at h0 ⊢
      rw [a1, Finset.sum_congr rfl (g := fun k => M - cn P (ax m k))]
      · omega
      · intro k hk
        rw [a2' k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)])
    refine ⟨P2, b1, by omega, b3, ?_, ?_⟩
    · intro v hv hk; rw [b4 v hv hk, a2 v hv (hk t ht')]
    · intro v hv hw
      rcases b5 v hv hw with h | h
      · rw [h]; exact a3 v hv hw
      · exact Or.inr h

end Ev30

end S_Ev30_Fill

section S_Ev30_Max

/-! No line other than the axes, the star lines and the line at infinity has more than `N`
points of the starting set. -/

open Real Matrix

namespace Ev30
open RL OddC
variable {m : ℕ}

theorem Cs_circ {x : V} (hx : x ∈ Cs m) : x 2 = p ∧ x 0 ^ 2 + x 1 ^ 2 = 1 + t ^ 2 := by
  obtain ⟨i, _, rfl⟩ := mem_Cs.1 hx
  refine ⟨rfl, ?_⟩
  have h0 : cpt m (2 * i) 0 = cos ((2 * i : ℕ) * u m) - t * sin ((2 * i : ℕ) * u m) := rfl
  have h1 : cpt m (2 * i) 1 = sin ((2 * i : ℕ) * u m) + t * cos ((2 * i : ℕ) * u m) := rfl
  rw [h0, h1]
  linear_combination (1 + t ^ 2) * sin_sq_add_cos_sq ((2 * i : ℕ) * u m)

/-- The points `C` lie on a circle: at most two on a line. -/
theorem Cs_le {v : V} (hv : v 0 ^ 2 + v 1 ^ 2 ≠ 0) : cn (Cs m) v ≤ 2 := by
  classical
  unfold cn
  let f : V → ℝ := fun x => v 0 * x 1 - v 1 * x 0
  set D := (v 0 ^ 2 + v 1 ^ 2) * (1 + t ^ 2) - (v 2 * p) ^ 2 with hD
  have hf : ∀ x ∈ (Cs m).filter fun x => v ⬝ᵥ x = 0, f x ^ 2 = D ∧ v 0 * x 0 + v 1 * x 1 = - (v 2 * p) ∧ x 2 = p := by
    intro x hx
    rw [Finset.mem_filter, Transfer.dot3] at hx
    obtain ⟨h1, h2⟩ := Cs_circ hx.1
    have h3 := hx.2
    rw [h1] at h3
    have h4 : v 0 * x 0 + v 1 * x 1 = - (v 2 * p) := by linarith
    refine ⟨?_, h4, h1⟩
    have h5 : (v 0 * x 0 + v 1 * x 1) ^ 2 = (v 2 * p) ^ 2 := by rw [h4]; ring
    simp only [f]; rw [hD, ← h2, ← h5]; ring
  have hinj : Set.InjOn f ((Cs m).filter fun x => v ⬝ᵥ x = 0) := by
    intro x hx y hy h
    obtain ⟨-, a, a2⟩ := hf x hx
    obtain ⟨-, b, b2⟩ := hf y hy
    simp only [f] at h
    ext i; fin_cases i
    · apply mul_left_cancel₀ hv
      change (v 0 ^ 2 + v 1 ^ 2) * x 0 = (v 0 ^ 2 + v 1 ^ 2) * y 0
      linear_combination v 0 * (a - b) - v 1 * h
    · apply mul_left_cancel₀ hv
      change (v 0 ^ 2 + v 1 ^ 2) * x 1 = (v 0 ^ 2 + v 1 ^ 2) * y 1
      linear_combination v 1 * (a - b) + v 0 * h
    · exact a2.trans b2.symm
  rw [← Finset.card_image_of_injOn hinj]
  have : (((Cs m).filter fun x => v ⬝ᵥ x = 0).image f) ⊆ {√D, -√D} := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have h := (hf x hx).1
    have hD0 : 0 ≤ D := by rw [← h]; positivity
    have : f x ^ 2 = √D ^ 2 := by rw [h, Real.sq_sqrt hD0]
    simpa using sq_eq_sq_iff_eq_or_eq_neg.1 this
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem max_cnt (hm : 5 ≤ m) (l : ℝ × ℝ) (hz : l ≠ (0, 0)) (hl : l ∉ OddC.Lam m) :
    cnt m (S0 m) l + 2 ≤ 6 * m := by
  have h0 := p_pos
  have hm2 : 2 ≤ m := by omega
  rw [OddC.Lam, Finset.mem_union, not_or] at hl
  obtain ⟨hs0, hs1⟩ := hl
  have hr' : ((p⁻¹ * l.1, p⁻¹ * l.2) : ℝ × ℝ) ≠ (0, 0) := by
    intro h
    simp only [Prod.mk.injEq, mul_eq_zero, inv_eq_zero, h0.ne', false_or] at h
    exact hz (Prod.ext h.1 h.2)
  have c0 := few hm2 0 l hz (fun g hg => not_star hm2 (by omega) (by simpa using hg) hs0)
  have c1 := few hm2 0 (p⁻¹ * l.1, p⁻¹ * l.2) hr' (by
    intro g hg h
    apply not_star hm2 (s := p) (g := g) (by omega) (by simpa using hg) hs1
    simp only [starLine, Prod.mk.injEq, one_mul] at h ⊢
    ext
    · rw [← h.1]; field_simp
    · rw [← h.2]; field_simp)
  have cz : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk k' hk'
    rw [Finset.mem_filter, Finset.mem_range] at hk hk'
    by_contra hne
    apply hz
    have hd := sin_diff_ne hm2 hk.1 hk'.1 hne
    simp only [val] at hk hk'
    ext
    · apply (mul_eq_zero.1 (?_ : l.1 * _ = 0)).resolve_right hd
      linear_combination sin (k * u m) * hk'.2 - sin (k' * u m) * hk.2
    · apply (mul_eq_zero.1 (?_ : l.2 * _ = 0)).resolve_right hd
      linear_combination cos (k' * u m) * hk.2 - cos (k * u m) * hk'.2
  have cf := feet_le hm2 l hz
  have sub : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ S0 m k) ⊆
      ({0} ∪ (((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0) ∪
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2))) ∪
      (Hit m 0 l ∪ Hit m 0 (p⁻¹ * l.1, p⁻¹ * l.2)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hk1 := Finset.mem_range.1 hk.1
    simp only [Finset.mem_union, Finset.mem_filter, mem_Hit, hk.1, hk1, true_and, Finset.mem_singleton]
    rcases mem_S0.1 hk.2 with h | ⟨-, h | h⟩ | ⟨h, -⟩
    · rcases mem_R.1 h with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · by_cases h3 : j = 3 * m
        · left; right; left; rw [h, h3, cos_three_m hm2]
        · right; left
          exact ⟨j, by rw [mem_J] at hj; exact mem_Js.2 (by omega), h⟩
      · by_cases h3 : j = 3 * m
        · left; right; left; rw [h, h3, cos_three_m hm2, mul_zero]
        · right; right
          refine ⟨j, by rw [mem_J] at hj; exact mem_Js.2 (by omega), ?_⟩
          have : cos (j * u m) = p⁻¹ * val m l k := by rw [h]; field_simp
          rw [this]; simp only [val]; ring
    · left; right; left; exact h
    · left; right; right; rw [h]
    · left; left; exact h
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le ({0} ∪ (((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0) ∪
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2)))
      (Hit m 0 l ∪ Hit m 0 (p⁻¹ * l.1, p⁻¹ * l.2))
  have h5 := Finset.card_union_le {0} (((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0) ∪
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2))
  have h3 := Finset.card_union_le ((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0)
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ^ 2 = p ^ 2)
  have h4 := Finset.card_union_le (Hit m 0 l) (Hit m 0 (p⁻¹ * l.1, p⁻¹ * l.2))
  rw [Finset.card_singleton] at h5
  unfold cnt
  omega

/-- The bound for the starting set. -/
theorem max_P0 (hm : 5 ≤ m) {v : V} (hv : v ≠ 0) (hax : ∀ k < 6 * m, cr (ax m k) v ≠ 0)
    (hln : ∀ l, l = (0, 0) ∨ l ∈ OddC.Lam m → cr (ln l) v ≠ 0) : cn (P0 m) v ≤ 6 * m := by
  have hm2 : 2 ≤ m := by omega
  have h01 : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h
    have h1 : v 0 = 0 := by
      have : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      simpa using this
    have h2 : v 1 = 0 := by
      have : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      simpa using this
    apply hln (0, 0) (Or.inl rfl)
    ext i; fin_cases i <;> simp [cr, ln, h1, h2]
  have hC := Cs_le (m := m) h01
  by_cases h2 : v 2 = 0
  · have : cn (Pts m (S0 m)) v ≤ 1 := by
      unfold cn; rw [Finset.card_le_one]
      have : ∀ x ∈ (Pts m (S0 m)).filter fun x => v ⬝ᵥ x = 0, x = org := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases mem_Pts.1 hx.1 with rfl | ⟨k, hk, q, _, rfl⟩
        · rfl
        · exfalso
          have h := hx.2
          rw [Transfer.dot3, h2] at h
          simp [pt] at h
          apply hax k hk
          ext i; fin_cases i
          · simp [cr, ax, h2]
          · simp [cr, ax, h2]
          · simp [cr, ax]; linarith
      intro x hx y hy; rw [this x hx, this y hy]
    rw [cn_P0 hm2]; omega
  · set l : ℝ × ℝ := (-v 0 / v 2, -v 1 / v 2) with hl
    have hc : cr (ln l) v = 0 := by
      ext i; fin_cases i <;> simp [cr, ln, hl] <;> field_simp <;> ring
    have hz : l ≠ (0, 0) := fun h => hln l (Or.inl h) hc
    have hL : l ∉ OddC.Lam m := fun h => hln l (Or.inr h) hc
    have e : cn (Pts m (S0 m)) v = cnt m (S0 m) l := by
      have := ncard_ln hm2 (S0 m) l
      rw [cn_ncard] at this
      rw [cn_par (ln_ne l) hv hc, this]; rfl
    have := max_cnt hm l hz hL
    rw [cn_P0 hm2, e]; omega

end Ev30

end S_Ev30_Max

section S_Ev30_Final

/-! For `n ≡ 30 (mod 60)` there are `n²` points and `3n + 4` lines with exactly `n` of them, and no
line has more. -/

open Real Matrix

namespace Ev30
open RL OddC
variable {m : ℕ}

theorem good_insert {Λ : Finset V} (h : Good Λ) {l : V} (hl : l ≠ 0) (h2 : ∀ v ∈ Λ, cr v l ≠ 0) :
    Good (insert l Λ) := by
  constructor
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hl
    · exact h.1 v hv
  · intro v hv w hw hne
    rcases Finset.mem_insert.1 hv with rfl | hv' <;> rcases Finset.mem_insert.1 hw with rfl | hw'
    · exact absurd rfl hne
    · exact fun h => h2 w hw' (cr_comm h)
    · exact h2 v hv'
    · exact h.2 v hv' w hw' hne

/-- The line at infinity and the star lines. -/
noncomputable def La (m : ℕ) : Finset (ℝ × ℝ) := insert (0, 0) (OddC.Lam m)
theorem mem_La {l : ℝ × ℝ} : l ∈ La m ↔ l = (0, 0) ∨ l ∈ OddC.Lam m := by simp [La]
theorem card_La (hm : 2 ≤ m) : (La m).card = 12 * m + 1 := by
  unfold La
  rw [Finset.card_insert_of_notMem, OddC.card_Lam hm]
  rw [OddC.Lam, Finset.mem_union, mem_star, mem_star]
  rintro (⟨i, _, h⟩ | ⟨i, _, h⟩)
  · have := norm_star (m := m) 1 (2 * i + 0); rw [← h] at this; norm_num at this
  · have := norm_star (m := m) p (2 * i + 0); rw [← h] at this
    have := p_pos; simp only at *; nlinarith

/-- Axes, star lines, line at infinity. -/
noncomputable def L0 (m : ℕ) : Finset V := insert (ax m 1) (Cov m (La m))
theorem mem_L0 (hm : 2 ≤ m) {v : V} : v ∈ L0 m ↔ (∃ k < 6 * m, v = ax m k) ∨ ∃ l ∈ La m, v = ln l := by
  unfold L0
  rw [Finset.mem_insert, mem_Cov]
  constructor
  · rintro (h | ⟨k, h, _, h'⟩ | h)
    · exact Or.inl ⟨1, by omega, h⟩
    · exact Or.inl ⟨k, h, h'⟩
    · exact Or.inr h
  · rintro (⟨k, h, h'⟩ | h)
    · by_cases h1 : k = 1
      · subst h1; exact Or.inl h'
      · exact Or.inr (Or.inl ⟨k, h, h1, h'⟩)
    · exact Or.inr (Or.inr h)
theorem card_L0 (hm : 2 ≤ m) : (L0 m).card = 18 * m + 1 := by
  unfold L0
  rw [Finset.card_insert_of_notMem, card_Cov hm, card_La hm]
  · omega
  · rw [mem_Cov]
    rintro (⟨k, h, h1, h'⟩ | ⟨l, _, h⟩)
    · exact h1 (ax_ax hm h (by omega) (c := 1) (by rw [one_smul]; exact h'))
    · exact (ax_ln 1 l 1).1 (by rw [one_smul]; exact h)
theorem good_L0 (hm : 2 ≤ m) : Good (L0 m) := by
  apply good_of
  · intro v hv
    rcases (mem_L0 hm).1 hv with ⟨k, _, rfl⟩ | ⟨l, _, rfl⟩
    · exact ax_ne k
    · exact ln_ne l
  · intro v hv w hw hne c h
    rcases (mem_L0 hm).1 hv with ⟨k, hk, rfl⟩ | ⟨l, _, rfl⟩ <;>
      rcases (mem_L0 hm).1 hw with ⟨k', hk', rfl⟩ | ⟨l', _, rfl⟩
    · exact hne (by rw [ax_ax hm hk hk' h])
    · exact (ax_ln _ _ _).2 h
    · exact (ax_ln _ _ _).1 h
    · exact hne (by rw [ln_ln h])

open Classical in
/-- All axes but one. -/
noncomputable def M1 (m : ℕ) : Finset V := (Finset.Ioo 0 (6 * m)).image (ax m)
open Classical in
/-- The even axes but one, and half of the inner star. -/
noncomputable def M3 (m : ℕ) : Finset V := (Finset.Ioo 0 (3 * m)).image (fun i => ax m (2 * i)) ∪
  ((Finset.Icc m (4 * m)).erase (3 * m)).image (fun i => ln (starLine m 1 (2 * i)))

theorem ax_eq (hm : 2 ≤ m) {k k' : ℕ} (hk : k < 6 * m) (hk' : k' < 6 * m) (h : ax m k = ax m k') : k = k' :=
  ax_ax hm hk hk' (c := 1) (by rw [one_smul]; exact h.symm)
theorem ax_ne_ln (k : ℕ) (l : ℝ × ℝ) : ax m k ≠ ln l := fun h =>
  (ax_ln k l 1).1 (by rw [one_smul]; exact h)
theorem ln_eq {l l' : ℝ × ℝ} (h : ln l = ln l') : l = l' := ln_ln (c := 1) (by rw [one_smul]; exact h.symm)
theorem star_eq (hm : 2 ≤ m) {i j : ℕ} (hi : i < 6 * m) (hj : j < 6 * m)
    (h : starLine m 1 (2 * i) = starLine m 1 (2 * j)) : i = j := by
  have hc := card_star hm one_pos (c := 0)
  unfold RL.star at hc
  have := Finset.card_image_iff.1 (hc.trans (Finset.card_range _).symm)
  exact this (by simpa using hi) (by simpa using hj) h

theorem mem_M1 {v : V} : v ∈ M1 m ↔ ∃ k, (0 < k ∧ k < 6 * m) ∧ ax m k = v := by simp [M1]
theorem mem_M3 {v : V} : v ∈ M3 m ↔ (∃ i, (0 < i ∧ i < 3 * m) ∧ ax m (2 * i) = v) ∨
    ∃ i, (i ≠ 3 * m ∧ m ≤ i ∧ i ≤ 4 * m) ∧ ln (starLine m 1 (2 * i)) = v := by simp [M3]

theorem card_M1 (hm : 2 ≤ m) : (M1 m).card = 6 * m - 1 := by
  unfold M1
  rw [Finset.card_image_of_injOn, Nat.card_Ioo]
  · omega
  · intro i hi j hj h
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
    exact ax_eq hm hi.2 hj.2 h
theorem card_M3 (hm : 2 ≤ m) : (M3 m).card = 6 * m - 1 := by
  unfold M3
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn, Nat.card_Ioo,
    Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
  · omega
  · intro i hi j hj h
    simp only [Finset.coe_erase, Finset.coe_Icc, Set.mem_sdiff, Set.mem_Icc] at hi hj
    exact star_eq hm (by omega) (by omega) (ln_eq h)
  · intro i hi j hj h
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
    have := ax_eq hm (by omega) (by omega) h
    omega
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, _, h⟩ := Finset.mem_image.1 h2
    exact ax_ne_ln _ _ h.symm

theorem M1_sub (hm : 2 ≤ m) : M1 m ⊆ L0 m := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := mem_M1.1 hv
  exact (mem_L0 hm).2 (Or.inl ⟨k, hk.2, rfl⟩)
theorem M3_sub (hm : 2 ≤ m) : M3 m ⊆ L0 m := by
  intro v hv
  rcases mem_M3.1 hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (mem_L0 hm).2 (Or.inl ⟨2 * i, by omega, rfl⟩)
  · refine (mem_L0 hm).2 (Or.inr ⟨_, mem_La.2 (Or.inr ?_), rfl⟩)
    exact Finset.mem_union_left _ (mem_star.2 ⟨i, by omega, rfl⟩)

theorem M1_dir (hm : 2 ≤ m) : ∀ v ∈ M1 m, v 0 * 1 - v 1 * 0 ≠ 0 := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := mem_M1.1 hv
  simpa [ax] using sin_ne hm (by omega) hk.2
theorem M3_dir (hm : 2 ≤ m) (hodd : m % 2 = 1) : ∀ v ∈ M3 m, v 0 * 1 - v 1 * 0 ≠ 0 := by
  intro v hv
  rcases mem_M3.1 hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have := sin_ne hm (k := 2 * i) (by omega) (by omega)
    rw [mul_one, mul_zero, sub_zero]
    exact neg_ne_zero.2 this
  · have : cos ((2 * i : ℕ) * u m) ≠ 0 := by
      intro h
      obtain ⟨z, hz⟩ := cos_eq_zero_iff.1 h
      have h1 : ((2 * i : ℕ):ℝ) = (2 * z + 1) * (3 * m) := by
        apply mul_right_cancel₀ (u_pos hm).ne'
        rw [hz, ← six_u hm]; ring
      have h2 : ((2 * i : ℕ):ℤ) = (2 * z + 1) * (3 * m) := by exact_mod_cast h1
      have h3 : ((2 * z + 1) * (3 * (m:ℤ))) % 2 = 1 := by
        rw [Int.mul_emod, show (2 * z + 1) % 2 = 1 by omega, show (3 * (m:ℤ)) % 2 = 1 by omega]; rfl
      rw [← h2] at h3; omega
    rw [mul_one, mul_zero, sub_zero]
    change 1 * cos ((2 * i : ℕ) * u m) ≠ 0
    rwa [one_mul]

theorem ax_M1 (hm : 2 ≤ m) {k : ℕ} (hk : k < 6 * m) : ax m k ∈ M1 m ↔ k ≠ 0 := by
  rw [mem_M1]
  constructor
  · rintro ⟨j, hj, h⟩; have := ax_eq hm hj.2 hk h; omega
  · intro h; exact ⟨k, by omega, rfl⟩
theorem ax_M3 (hm : 2 ≤ m) {k : ℕ} (hk : k < 6 * m) : ax m k ∈ M3 m ↔ k % 2 = 0 ∧ k ≠ 0 := by
  rw [mem_M3]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, _, h⟩)
    · have := ax_eq hm (by omega) hk h; omega
    · exact absurd h.symm (ax_ne_ln _ _)
  · intro h; exact Or.inl ⟨k / 2, by omega, by congr 1; omega⟩
theorem ln_M1 (l : ℝ × ℝ) : ln l ∉ M1 m := by
  rw [mem_M1]; rintro ⟨k, _, h⟩; exact ax_ne_ln _ _ h
theorem ln_M3 {l : ℝ × ℝ} (h1 : l.1 ^ 2 + l.2 ^ 2 ≠ 1) : ln l ∉ M3 m := by
  rw [mem_M3]
  rintro (⟨k, _, h⟩ | ⟨i, _, h⟩)
  · exact ax_ne_ln _ _ h
  · apply h1; rw [← ln_eq h, norm_star]; norm_num
theorem star_M3 (hm : 2 ≤ m) {i : ℕ} (hi : i < 6 * m) :
    ln (starLine m 1 (2 * i)) ∈ M3 m ↔ 2 * m ≤ 2 * i ∧ 2 * i ≤ 8 * m ∧ 2 * i ≠ 6 * m := by
  rw [mem_M3]
  constructor
  · rintro (⟨k, _, h⟩ | ⟨j, hj, h⟩)
    · exact absurd h (ax_ne_ln _ _)
    · have := star_eq hm (by omega) hi (ln_eq h); omega
  · intro h; exact Or.inr ⟨i, by omega, rfl⟩

/-- Every line of `L0` that is no axis has exactly `N` points after the third line is added. -/
theorem full (hm : 2 ≤ m) (hodd : m % 2 = 1) {l : ℝ × ℝ} (hl : l ∈ La m) :
    cn (P0 m) (ln l) + (if ln l ∈ M3 m then 1 else 0) = 6 * m := by
  have h0 := p_pos; have h1 := p_lt
  rcases mem_La.1 hl with rfl | hl
  · rw [P0_inf hm hodd, if_neg (ln_M3 (by norm_num)), add_zero]
  · rw [OddC.Lam, Finset.mem_union, mem_star, mem_star] at hl
    rcases hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [add_zero, ← P0_inner hm (g := 2 * i) (by omega) (by omega)]
      simp only [star_M3 hm hi]
    · rw [P0_outer hm (by omega) (by omega), if_neg (ln_M3 (by rw [RL.norm_star]; nlinarith)), add_zero]

open Classical in
/-- The point of the set at infinity on the added lines. -/
theorem inf_one (hm : 2 ≤ m) {P : Finset V} (hP : Good P) (h : P0 m ⊆ P) :
    (P.filter fun x => x 2 = 0 ∧ 0 * x 0 + 1 * x 1 = 0).card = 1 := by
  have h1 := inf_dir hP (d0 := 0) (d1 := 1) (by norm_num)
  have h2 : 0 < (P.filter fun x => x 2 = 0 ∧ 0 * x 0 + 1 * x 1 = 0).card := by
    refine Finset.card_pos.2 ⟨pt m 0 0, Finset.mem_filter.2 ⟨h (Finset.mem_union_left _ (mem_Pts.2
      (Or.inr ⟨0, by omega, 0, mem_S0.2 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)), rfl⟩))), ?_⟩⟩
    simp [pt]
  omega

theorem main (hm : 5 ≤ m) (hodd : m % 2 = 1) (hS : ∀ k, (S0 m k).card + 1 + (if k = 0 then 0 else 2) +
    (if k % 2 = 0 ∧ k ≠ 0 then 1 else 0) ≤ 6 * m) :
    ∃ P U : Finset V, Good P ∧ Good U ∧ P.card = (6 * m) ^ 2 ∧ U.card = 18 * m + 4 ∧
      (∀ w ∈ U, cn P w = 6 * m) ∧ ∀ v, v ≠ 0 → cn P v ≤ 6 * m := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hd : (0:ℝ) ^ 2 + 1 ^ 2 ≠ 0 := by norm_num
  obtain ⟨l1, Q1, -, -, g1, d1, c1, n1, z1, a1, b1, m1⟩ :=
    addline hd (good_P0 hm2) (good_L0 hm2) (M1_sub hm2) (M1_dir hm2)
  have G1 := good_insert (good_L0 hm2) n1 z1
  have i1 : l1 ∉ L0 m := fun h => z1 _ h (cr_self _)
  have s1 : L0 m ⊆ insert l1 (L0 m) := Finset.subset_insert _ _
  obtain ⟨l2, Q2, -, -, g2, d2, c2, n2, z2, a2, b2, m2⟩ :=
    addline hd g1 G1 ((M1_sub hm2).trans s1) (M1_dir hm2)
  have G2 := good_insert G1 n2 z2
  have i2 : l2 ∉ insert l1 (L0 m) := fun h => z2 _ h (cr_self _)
  have s2 := s1.trans (Finset.subset_insert l2 (insert l1 (L0 m)))
  obtain ⟨l3, Q3, -, -, g3, d3, c3, n3, z3, a3, b3, m3⟩ :=
    addline hd g2 G2 ((M3_sub hm2).trans s2) (M3_dir hm2 hodd)
  have G3 := good_insert G2 n3 z3
  have i3 : l3 ∉ insert l2 (insert l1 (L0 m)) := fun h => z3 _ h (cr_self _)
  have s3 := s2.trans (Finset.subset_insert l3 (insert l2 (insert l1 (L0 m))))
  rw [inf_one hm2 (good_P0 hm2) subset_rfl, card_M1 hm2] at b1
  rw [inf_one hm2 g1 Finset.subset_union_left, card_M1 hm2] at b2
  rw [inf_one hm2 g2 (Finset.subset_union_left.trans Finset.subset_union_left), card_M3 hm2] at b3
  have p1 := Finset.card_union_of_disjoint d1
  have p2 := Finset.card_union_of_disjoint d2
  have p3 := Finset.card_union_of_disjoint d3
  set P1 := P0 m ∪ Q1
  set P2 := P1 ∪ Q2
  set P3 := P2 ∪ Q3
  set U := insert l3 (insert l2 (insert l1 (L0 m))) with hU
  have old : ∀ v ∈ L0 m, cn P3 v = cn (P0 m) v + (if v ∈ M1 m then 1 else 0) + (if v ∈ M1 m then 1 else 0)
      + if v ∈ M3 m then 1 else 0 := by
    intro v hv
    rw [a3 v (s2 hv), a2 v (s1 hv), a1 v hv]
  have hax : ∀ k < 6 * m, cn P3 (ax m k) = (S0 m k).card + 1 + (if k = 0 then 0 else 2) +
      (if k % 2 = 0 ∧ k ≠ 0 then 1 else 0) := by
    intro k hk
    rw [old _ ((mem_L0 hm2).2 (Or.inl ⟨k, hk, rfl⟩)), cn_ax hm2 hk]
    simp only [ax_M1 hm2 hk, ax_M3 hm2 hk]
    split_ifs <;> omega
  have hsum : ∑ k ∈ Finset.range (6 * m), cn P3 (ax m k) =
      ∑ k ∈ Finset.range (6 * m), (S0 m k).card + 6 * m + 2 * (6 * m - 1) + (3 * m - 1) := by
    rw [Finset.sum_congr rfl (fun k hk => hax k (Finset.mem_range.1 hk)), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : 0 < 6 * m)), if_pos rfl,
          Finset.sum_congr rfl (fun k hk => if_neg (Finset.ne_of_mem_erase hk)), Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range, smul_eq_mul]
        omega
    · rw [← Finset.card_filter]
      have : ((Finset.range (6 * m)).filter fun k => k % 2 = 0 ∧ k ≠ 0) =
          (Finset.Ioo 0 (3 * m)).image fun i => 2 * i := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ioo]
        constructor
        · intro h; exact ⟨k / 2, by omega, by omega⟩
        · rintro ⟨i, h, rfl⟩; omega
      rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ioo]
      omega
  have hle : ∀ k < 6 * m, cn P3 (ax m k) ≤ 6 * m := fun k hk => by rw [hax k hk]; exact hS k
  obtain ⟨P, e1, e2, e3, e4, e5⟩ := fill hm2 G3
    (fun k hk => s3 ((mem_L0 hm2).2 (Or.inl ⟨k, hk, rfl⟩))) (6 * m) _ P3 g3 hle rfl
  have hsum2 : ∑ k ∈ Finset.range (6 * m), (6 * m - cn P3 (ax m k)) +
      ∑ k ∈ Finset.range (6 * m), cn P3 (ax m k) = (6 * m) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 6 * m)
      (fun k hk => Nat.sub_add_cancel (hle k (Finset.mem_range.1 hk)))]
    simp [sq]
  have notax : ∀ v, v ∉ L0 m → ∀ k < 6 * m, v ≠ ax m k := by
    rintro v hv k hk rfl; exact hv ((mem_L0 hm2).2 (Or.inl ⟨k, hk, rfl⟩))
  have M1n : ∀ v, v ∉ L0 m → v ∉ M1 m := fun v hv h => hv (M1_sub hm2 h)
  have M3n : ∀ v, v ∉ L0 m → v ∉ M3 m := fun v hv h => hv (M3_sub hm2 h)
  have i2' : l2 ∉ L0 m := fun h => i2 (s1 h)
  have i3' : l3 ∉ L0 m := fun h => i3 (s2 h)
  have cnt : ∀ w ∈ U, cn P w = 6 * m := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw1
    · rw [e4 _ hw (notax _ i3'), b3]; omega
    · rcases Finset.mem_insert.1 hw1 with rfl | hw2
      · rw [e4 _ hw (notax _ i2'), a3 _ hw1, if_neg (M3n _ i2'), b2]; omega
      · rcases Finset.mem_insert.1 hw2 with rfl | hw3
        · rw [e4 _ hw (notax _ i1), a3 _ hw1, if_neg (M3n _ i1), a2 _ hw2, if_neg (M1n _ i1), b1]; omega
        · rcases (mem_L0 hm2).1 hw3 with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
          · exact e3 k hk
          · rw [e4 _ hw (fun k _ => (ax_ne_ln k l).symm), old _ hw3, if_neg (ln_M1 l)]
            exact full hm2 hodd hl
  refine ⟨P, U, e1, G3, ?_, ?_, cnt, ?_⟩
  · have := card_P0 hm2
    have h1 := card_M1 hm2
    have h3 := card_M3 hm2
    rw [e2]
    omega
  · rw [hU, Finset.card_insert_of_notMem i3, Finset.card_insert_of_notMem i2,
      Finset.card_insert_of_notMem i1, card_L0 hm2]
  · intro v hv
    by_cases hw : ∃ w ∈ U, cr w v = 0
    · obtain ⟨w, hw, h⟩ := hw
      rw [cn_par (G3.1 w hw) hv h, cnt w hw]
    · push Not at hw
      have w3 : cr l3 v ≠ 0 := hw _ (Finset.mem_insert_self _ _)
      have w2 : cr l2 v ≠ 0 := hw _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have w1 : cr l1 v ≠ 0 :=
        hw _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have w0 : ∀ w ∈ L0 m, cr w v ≠ 0 := fun w h => hw w (s3 h)
      have k0 := max_P0 hm hv (fun k hk => w0 _ ((mem_L0 hm2).2 (Or.inl ⟨k, hk, rfl⟩)))
        (fun l hl => w0 _ ((mem_L0 hm2).2 (Or.inr ⟨l, mem_La.2 hl, rfl⟩)))
      have k1 := m1 v hv w0 w1
      have k2 := m2 v hv (fun w h => hw w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))) w2
      have k3 := m3 v hv (fun w h => hw w (Finset.mem_insert_of_mem h)) w3
      have k4 := e5 v hv hw
      omega

end Ev30

open Ev30 in
/-- `n = 30 s` with `s` odd. -/
theorem rich_lines_even30 (s : ℕ) (hs : s % 2 = 1) (n : ℕ) (hn : n = 30 * s) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 4 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n := by
  obtain ⟨P, U, gP, gU, cP, cU, hc, hmax⟩ := main (m := 5 * s) (by omega) (by omega) (Ev30.card_S0 hs)
  have hn' : 6 * (5 * s) = n := by omega
  rw [hn'] at cP hc hmax
  obtain ⟨S, L, hS, hL, h, hm⟩ := Transfer.milestoneB_finset P U gP.1 gP.np gU.1 gU.np n
    (fun w hw => (cn_ncard P w).trans (hc w hw)) (fun v hv => (cn_ncard P v).trans_le (hmax v hv))
  exact ⟨S, L, hS.trans cP, by rw [hL, cU]; omega, h, fun a b c hab => hm _ ⟨a, b, c, hab, rfl⟩⟩

/-- **The new family**: for every `n ≡ 30 (mod 60)` there are a set `S` of `n²` points of the plane and a
set `L` of `3n + 4` distinct lines `{p | a x + b y = c}`, each containing exactly `n` points of `S`, and
no line of the plane contains more than `n` points of `S`. -/
theorem rich_lines_even30' (n : ℕ) (hn : n % 60 = 30) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 4 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n :=
  rich_lines_even30 (n / 30) (by omega) n (by omega)


end S_Ev30_Final

#print axioms rich_lines_even30'
#check @rich_lines_even30'
