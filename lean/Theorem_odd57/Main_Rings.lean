import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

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
