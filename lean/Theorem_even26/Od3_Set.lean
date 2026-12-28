import Od3_Gal
import Od3_Trig
import Mathlib.Tactic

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
