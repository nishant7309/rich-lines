import Ev26_Trig
import Mathlib.Tactic

/-! The kept offsets `S0 k` in each class `k < 6m`, `m = 5s`, and their numbers. -/

open Real

namespace Ev26
open RL Od3
variable {m s : ℕ}

/-- the classes at 36, 72, 108, 144 degrees -/
def Fc (s k : ℕ) : Prop := k = 6 * s ∨ k = 12 * s ∨ k = 18 * s ∨ k = 24 * s
instance (s k : ℕ) : Decidable (Fc s k) := by unfold Fc; infer_instance

/-- the vertices `a i`, `i < 3m`, repaired by the chord `a i a (-i)` -/
def W0 (s : ℕ) : Finset ℕ :=
  Finset.range (15 * s) \ {0, 3 * s, 6 * s, 9 * s, 12 * s, 5 * s, 10 * s, 1, 10 * s + 1}

theorem mem_W0 {i : ℕ} : i ∈ W0 s ↔ i < 15 * s ∧ i ≠ 0 ∧ i ≠ 3 * s ∧ i ≠ 6 * s ∧ i ≠ 9 * s ∧ i ≠ 12 * s ∧
    i ≠ 5 * s ∧ i ≠ 10 * s ∧ i ≠ 1 ∧ i ≠ 10 * s + 1 := by
  simp only [W0, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or]

noncomputable def S0 (m s k : ℕ) : Finset ℝ :=
  if k = 0 then insert (1 + cos ((2 : ℕ) * u m)) ((W0 s).image fun i : ℕ => cos ((2 * i : ℕ) * u m))
  else if k = 2 * m then {cos ((2 * m + 2 : ℕ) * u m)}
  else if k = 4 * m then ∅
  else if k = 3 * m then D m k
  else if k = m - 1 then (D m k).erase (cos (k * u m) + cos ((m + 1 : ℕ) * u m))
  else if k = m then (((D m k).erase (-cos (k * u m))).erase (cos (k * u m))).erase 0
  else if k = 5 * m then (((D m k).erase (-cos (k * u m))).erase (2 * cos (k * u m))).erase
    (cos (k * u m) + cos ((5 * m - 2 : ℕ) * u m))
  else if Fc s k then insert 1 (insert (-1) ((D m k).erase (-cos (k * u m))))
  else (D m k).erase (-cos (k * u m))

theorem negk (hm : 2 ≤ m) {k : ℕ} (h0 : 0 < k) (hk : k < 6 * m) : -cos (k * u m) ∈ D m k :=
  mem_D.2 (Or.inl ((A_neg hm).2 (mem_A.2 ⟨k, by omega, rfl⟩)))

theorem card_W0 (hs : 2 ≤ s) : (W0 s).card = 15 * s - 9 := by
  have hc : ({0, 3 * s, 6 * s, 9 * s, 12 * s, 5 * s, 10 * s, 1, 10 * s + 1} : Finset ℕ).card = 9 := by
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    simp
  rw [W0, Finset.card_sdiff_of_subset, Finset.card_range, hc]
  intro i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega

theorem card_S0_zero (hs : 2 ≤ s) (hm : m = 5 * s) : (S0 m s 0).card ≤ 3 * m - 8 := by
  rw [S0, if_pos rfl]
  have h1 := Finset.card_insert_le (1 + cos ((2 : ℕ) * u m)) ((W0 s).image fun i : ℕ => cos ((2 * i : ℕ) * u m))
  have h2 : ((W0 s).image fun i : ℕ => cos ((2 * i : ℕ) * u m)).card ≤ _ := Finset.card_image_le
  rw [card_W0 hs] at h2; omega

theorem card_S0_two (hm : 2 ≤ m) : (S0 m s (2 * m)).card = 1 := by
  rw [S0, if_neg (by omega), if_pos rfl, Finset.card_singleton]

theorem card_S0_four (hm : 2 ≤ m) : (S0 m s (4 * m)).card = 0 := by
  rw [S0, if_neg (by omega), if_neg (by omega), if_pos rfl, Finset.card_empty]

theorem card_S0_three (hm : 2 ≤ m) (hodd : m % 2 = 1) : (S0 m s (3 * m)).card ≤ 3 * m := by
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have := card_D (m := m) (k := 3 * m) (J m (3 * m)) (fun _ h => h) (by
    intro l hl; rw [c3 hm, zero_add]; exact Finset.mem_image_of_mem _ hl)
  rw [card_J hm hodd, if_neg (by omega)] at this; omega

/-- classes `m`, `5m` -/
theorem card_m (hm : 2 ≤ m) (hodd : m % 2 = 1) {k : ℕ} (hk : k = m ∨ k = 5 * m) : (D m k).card ≤ 6 * m - 2 := by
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
    · exact co1 hm (by omega) (by omega)
    · exact co2 hm (by omega) (by omega))
  rw [hc, card_J hm hodd, if_neg (by omega)] at this
  omega

theorem c36 (hm : m = 5 * s) (hs : 1 ≤ s) : cos ((6 * s : ℕ) * u m) - cos ((12 * s : ℕ) * u m) = 1 / 2 := by
  have h6 := six_u (m := m) (by omega)
  have hms : (m : ℝ) = 5 * s := by exact_mod_cast hm
  rw [hms] at h6
  rw [show ((6 * s : ℕ) : ℝ) * u m = π / 5 by push_cast; linarith,
    show ((12 * s : ℕ) : ℝ) * u m = 2 * (π / 5) by push_cast; linarith, cos_two_mul, cos_pi_div_five]
  have : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  linear_combination -this / 8

/-- Classes at 36, 72, 108, 144 degrees: two more coincidences. -/
theorem card_F (hm : m = 5 * s) (hs : 1 ≤ s) (hodd : m % 2 = 1) {k : ℕ} (hk : Fc s k) :
    (D m k).card ≤ 6 * m - 6 := by
  have hm2 : 2 ≤ m := by omega
  have h36 := c36 hm hs
  have h2 := cos_two_m hm2
  have h4 := c4 hm2
  have r18 : cos ((18 * s : ℕ) * u m) = -cos ((12 * s : ℕ) * u m) := cos_refl hm2 (by omega)
  have r24 : cos ((24 * s : ℕ) * u m) = -cos ((6 * s : ℕ) * u m) := cos_refl hm2 (by omega)
  obtain ⟨x, y, hxy, hx, hy, h1, h2⟩ : ∃ x y : ℕ, ({l1 m k, l2 m k, x, y} : Finset ℕ).card = 4 ∧ x ∈ J m k ∧ y ∈ J m k ∧
      cos (k * u m) + cos (x * u m) ∈ A m k ∧ cos (k * u m) + cos (y * u m) ∈ A m k := by
    have card4 : ∀ a b c d : ℕ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ({a, b, c, d} : Finset ℕ).card = 4 := by
      intro a b c d h1 h2 h3 h4 h5 h6
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [h4, h5]),
        Finset.card_pair h6]
    rcases hk with rfl | rfl | rfl | rfl
    · refine ⟨4 * m, 18 * s, ?_, mem_J.2 (by omega), mem_J.2 (by omega), mem_A.2 ⟨12 * s, by omega, ?_⟩,
        mem_A.2 ⟨2 * m, by omega, ?_⟩⟩
      · apply card4 <;> (try simp only [l1, l2]) <;> (try split_ifs) <;> omega
      · linarith
      · linarith
    · refine ⟨2 * m, 24 * s, ?_, mem_J.2 (by omega), mem_J.2 (by omega), mem_A.2 ⟨6 * s, by omega, ?_⟩,
        mem_A.2 ⟨4 * m, by omega, ?_⟩⟩
      · apply card4 <;> (try simp only [l1, l2]) <;> (try split_ifs) <;> omega
      · linarith
      · linarith
    · refine ⟨4 * m, 6 * s, ?_, mem_J.2 (by omega), mem_J.2 (by omega), mem_A.2 ⟨24 * s, by omega, ?_⟩,
        mem_A.2 ⟨2 * m, by omega, ?_⟩⟩
      · apply card4 <;> (try simp only [l1, l2]) <;> (try split_ifs) <;> omega
      · linarith
      · linarith
    · refine ⟨2 * m, 12 * s, ?_, mem_J.2 (by omega), mem_J.2 (by omega), mem_A.2 ⟨18 * s, by omega, ?_⟩,
        mem_A.2 ⟨4 * m, by omega, ?_⟩⟩
      · apply card4 <;> (try simp only [l1, l2]) <;> (try split_ifs) <;> omega
      · linarith
      · linarith
  unfold Fc at hk
  have := card_D (m := m) (k := k) {l1 m k, l2 m k, x, y} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [mem_J]; unfold l1; split_ifs <;> omega
      · rw [mem_J]; unfold l2; split_ifs <;> omega
      · exact hx
      · exact hy) (by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact co1 hm2 (by omega) (by omega)
    · exact co2 hm2 (by omega) (by omega)
    · exact h1
    · exact h2)
  rw [hxy, card_J hm2 hodd, if_pos (by omega)] at this
  omega

theorem card_erase3 {E : Finset ℝ} {x y z : ℝ} (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E) (h1 : y ≠ x) (h2 : z ≠ x)
    (h3 : z ≠ y) : (((E.erase x).erase y).erase z).card = E.card - 3 := by
  rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem hx]
  · omega
  · exact Finset.mem_erase.2 ⟨h1, hy⟩
  · exact Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, hz⟩⟩

/-- The rich classes have at most `6m - 5` offsets. -/
theorem card_S0 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {k : ℕ} (hk : k < 6 * m) (k0 : k ≠ 0)
    (k2 : k ≠ 2 * m) (k3 : k ≠ 3 * m) (k4 : k ≠ 4 * m) : (S0 m s k).card ≤ 6 * m - 5 := by
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hn := negk hm2 (by omega) hk
  obtain ⟨t0, t1, t2⟩ := q3
  rw [S0, if_neg k0, if_neg k2, if_neg k4, if_neg k3]
  split_ifs with h1 h2 h5 hF
  · rw [Finset.card_erase_of_mem]
    · have := card_even hm2 hodd hk (by omega) k0 k2 k4; omega
    · exact mem_D.2 (Or.inr (by rw [add_sub_cancel_left]; exact mem_A.2 ⟨m + 1, by omega, rfl⟩))
  · subst h2
    have c := cm hm3
    rw [card_erase3 hn (mem_D.2 (Or.inl (mem_A.2 ⟨k, by omega, rfl⟩)))
      (mem_D.2 (Or.inl (mem_A.2 ⟨3 * k, by omega, c3 hm2⟩)))]
    · have := card_m hm2 hodd (Or.inl rfl); omega
    · rw [c]; intro h; linarith
    · rw [c]; intro h; linarith
    · rw [c]; intro h; linarith
  · have c : cos (k * u m) = -(√3 / 2) := by rw [h5, c5m hm3]
    have c' : cos ((5 * m - 2 : ℕ) * u m) ≠ cos (k * u m) := by
      intro h; have := inj' hm2 (by omega) (by omega) h; omega
    have m2 : cos (k * u m) + cos ((5 * m - 2 : ℕ) * u m) < -1 := by rw [h5]; exact miss2 hm3
    have := cm hm3
    rw [card_erase3 hn (mem_D.2 (Or.inr (by rw [two_mul, add_sub_cancel_right]; exact mem_A.2 ⟨k, by omega, rfl⟩)))
      (mem_D.2 (Or.inr (by rw [add_sub_cancel_left]; exact mem_A.2 ⟨5 * m - 2, by omega, rfl⟩)))]
    · have := card_m hm2 hodd (Or.inr h5); omega
    · rw [c]; intro h; linarith
    · rw [c] at m2 ⊢; intro h; linarith
    · intro h; apply c'; linarith
  · have h1 := Finset.card_insert_le (1 : ℝ) (insert (-1) ((D m k).erase (-cos (k * u m))))
    have h2 := Finset.card_insert_le (-1 : ℝ) ((D m k).erase (-cos (k * u m)))
    rw [Finset.card_erase_of_mem hn] at h2
    have := card_F hm (by omega) hodd hF
    omega
  · rw [Finset.card_erase_of_mem hn]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have := card_even hm2 hodd hk h k0 k2 k4; omega
    · have := card_odd hm2 hodd hk h h2 k3 h5; omega

end Ev26
