import Od57_CountB
import OddC_Gold
import Mathlib.Tactic

/-! Sizes of the sets `S1 s k`. The two extra coincidences at 36, 72, 108, 144 degrees (and the ones
that replace them at 60 and 120) come from `cos 36 - cos 72 = 1/2`. -/

open Real

namespace Od57
open RL OddC Od3
variable {s : ℕ}

theorem card_J' (hs : 1 ≤ s) (k : ℕ) : (J (10 * s) k).card = if k % 2 = 0 then 30 * s - 1 else 30 * s := by
  split_ifs with h
  · have : J (10 * s) k = (Finset.range (30 * s - 1)).image fun t => 2 * t + 2 := by
      ext j; simp only [mem_J, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h; exact ⟨j / 2 - 1, by omega, by omega⟩
      · rintro ⟨t, h, rfl⟩; omega
    rw [this, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  · have : J (10 * s) k = (Finset.range (30 * s)).image fun t => 2 * t + 1 := by
      ext j; simp only [mem_J, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h; exact ⟨j / 2, by omega, by omega⟩
      · rintro ⟨t, h, rfl⟩; omega
    rw [this, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

/-- each listed coincidence `cos k + cos l = cos j` lowers the size by one -/
theorem size (hs : 1 ≤ s) {k : ℕ} (E : Finset ℕ)
    (h : ∀ l ∈ E, (0 < l ∧ l < 60 * s ∧ l % 2 = k % 2) ∧ cos (k * u (10 * s)) + cos (l * u (10 * s)) ∈ A (10 * s) k) :
    (D (10 * s) k).card + E.card ≤ if k % 2 = 0 then 60 * s - 2 else 60 * s := by
  have := card_D (m := 10 * s) (k := k) E (fun l hl => mem_J.2 (by have := (h l hl).1; omega)) (fun l hl => (h l hl).2)
  rw [card_J' hs] at this
  split_ifs at this ⊢ <;> omega

theorem co3 (hs : 1 ≤ s) {k : ℕ} (_h0 : 0 < k) (hk : k < 60 * s) (_he : k % 2 = 0) :
    cos (k * u (10 * s)) + cos ((60 * s - k : ℕ) * u (10 * s)) ∈ A (10 * s) k := by
  rw [← cos_neg' (m := 10 * s) (by omega) (by omega : k + (60 * s - k) = 6 * (10 * s))]
  exact mem_A.2 ⟨3 * (10 * s), by omega, by rw [c3 (by omega)]; ring⟩
theorem co4 (hs : 1 ≤ s) {k : ℕ} (_h0 : 0 < k) (hk : k < 60 * s) :
    cos (k * u (10 * s)) + cos ((30 * s : ℕ) * u (10 * s)) ∈ A (10 * s) k := by
  rw [show 30 * s = 3 * (10 * s) by ring, c3 (by omega), add_zero]; exact mem_A.2 ⟨k, by omega, rfl⟩

theorem vals (hs : 1 ≤ s) : cos ((12 * s : ℕ) * u (10 * s)) = 1 / 2 + cos ((24 * s : ℕ) * u (10 * s)) ∧
    cos ((36 * s : ℕ) * u (10 * s)) = -cos ((24 * s : ℕ) * u (10 * s)) ∧
    cos ((48 * s : ℕ) * u (10 * s)) = -cos ((12 * s : ℕ) * u (10 * s)) ∧
    cos ((20 * s : ℕ) * u (10 * s)) = 1 / 2 ∧ cos ((40 * s : ℕ) * u (10 * s)) = -(1 / 2) := by
  have hm : 2 ≤ 10 * s := by omega
  have h6 := six_u hm
  refine ⟨?_, cos_refl hm (by omega), cos_refl hm (by omega), ?_, ?_⟩
  · have e1 : ((12 * s : ℕ) : ℝ) * u (10 * s) = π / 5 := by push_cast at h6 ⊢; linarith
    have e2 : ((24 * s : ℕ) : ℝ) * u (10 * s) = 2 * (π / 5) := by push_cast at h6 ⊢; linarith
    rw [e1, e2, cos36, cos72]; unfold p; ring
  · rw [show 20 * s = 2 * (10 * s) by ring]; exact cos_two_m hm
  · rw [show 40 * s = 4 * (10 * s) by ring]; exact c4 hm

theorem gold (_hs : 1 ≤ s) {k l j : ℕ} (hj : j < 60 * s ∧ 0 < j ∧ j % 2 = k % 2)
    (h : cos (j * u (10 * s)) = cos (k * u (10 * s)) + cos (l * u (10 * s))) :
    cos (k * u (10 * s)) + cos (l * u (10 * s)) ∈ A (10 * s) k := mem_A.2 ⟨j, by omega, h⟩

theorem card_T (s k : ℕ) : (Tn s k).card ≤ (if UU s (k / 2) then 2 else 0) + if UU s (k / 2 + 30 * s) then 2 else 0 := by
  unfold Tn
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;> split_ifs <;>
    first | exact Finset.card_le_two | simp

theorem card6 {a b c d e f : ℕ} (h : [a, b, c, d, e, f].Nodup) : ({a, b, c, d, e, f} : Finset ℕ).card = 6 := by
  have := List.toFinset_card_of_nodup h
  simpa using this
theorem card4 {a b c d : ℕ} (h : [a, b, c, d].Nodup) : ({a, b, c, d} : Finset ℕ).card = 4 := by
  have := List.toFinset_card_of_nodup h
  simpa using this

theorem c1' (hs : 1 ≤ s) {k l : ℕ} (hk : k < 60 * s) (h2 : k ≠ 20 * s) (hl : l + k = 40 * s ∨ l + 40 * s = k) :
    cos (k * u (10 * s)) + cos (l * u (10 * s)) ∈ A (10 * s) k := by
  have := co1 (m := 10 * s) (by omega) (k := k) (by omega) (by omega)
  rwa [show l1 (10 * s) k = l by unfold l1; split_ifs <;> omega] at this
theorem c2' (hs : 1 ≤ s) {k l : ℕ} (hk : k < 60 * s) (h2 : k ≠ 40 * s) (h : (k < 20 * s ∧ l = k + 40 * s) ∨ (20 * s ≤ k ∧ l + k = 80 * s)) :
    cos (k * u (10 * s)) + cos (l * u (10 * s)) ∈ A (10 * s) k := by
  have := co2 (m := 10 * s) (by omega) (k := k) (by omega) (by omega)
  rwa [show l2 (10 * s) k = l by unfold l2; split_ifs <;> omega] at this

/-- classes at 36, 72, 108, 144 degrees that get four tangents -/
theorem s36 (hs : 1 ≤ s) : (D (10 * s) (12 * s)).card ≤ 60 * s - 8 := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := vals hs
  have := size hs (k := 12 * s) {28 * s, 52 * s, 48 * s, 30 * s, 40 * s, 36 * s} (by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by omega, c1' hs (by omega) (by omega) (by omega)⟩, ⟨by omega, c2' hs (by omega) (by omega) (by omega)⟩,
      ⟨by omega, ?_⟩, ⟨by omega, co4 hs (by omega) (by omega)⟩,
      ⟨by omega, gold hs (j := 24 * s) (by omega) (by rw [v1, v5]; ring)⟩,
      ⟨by omega, gold hs (j := 20 * s) (by omega) (by rw [v1, v2, v4]; ring)⟩⟩
    have := co3 hs (k := 12 * s) (by omega) (by omega) (by omega)
    rwa [show 60 * s - 12 * s = 48 * s by omega] at this)
  rw [card6 (by simp; omega), if_pos (by omega)] at this; omega
theorem s108 (hs : 1 ≤ s) : (D (10 * s) (36 * s)).card ≤ 60 * s - 8 := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := vals hs
  have := size hs (k := 36 * s) {4 * s, 44 * s, 24 * s, 30 * s, 40 * s, 12 * s} (by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by omega, c1' hs (by omega) (by omega) (by omega)⟩, ⟨by omega, c2' hs (by omega) (by omega) (by omega)⟩,
      ⟨by omega, ?_⟩, ⟨by omega, co4 hs (by omega) (by omega)⟩,
      ⟨by omega, gold hs (j := 48 * s) (by omega) (by rw [v3, v1, v2, v5]; ring)⟩,
      ⟨by omega, gold hs (j := 20 * s) (by omega) (by rw [v1, v2, v4]; ring)⟩⟩
    have := co3 hs (k := 36 * s) (by omega) (by omega) (by omega)
    rwa [show 60 * s - 36 * s = 24 * s by omega] at this)
  rw [card6 (by simp; omega), if_pos (by omega)] at this; omega

theorem gen4 (hs : 1 ≤ s) {k : ℕ} (hk : k < 60 * s) (he : k % 2 = 0) (h0 : k ≠ 0) (h1 : k ≠ 10 * s)
    (h2 : k ≠ 20 * s) (h3 : k ≠ 30 * s) (h4 : k ≠ 40 * s) (h5 : k ≠ 50 * s) :
    (D (10 * s) k).card ≤ 60 * s - 6 := by
  obtain ⟨a, ha⟩ : ∃ a, a + k = 40 * s ∨ a + 40 * s = k := by
    rcases le_total k (40 * s) with h | h
    · exact ⟨40 * s - k, by omega⟩
    · exact ⟨k - 40 * s, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, (k < 20 * s ∧ b = k + 40 * s) ∨ (20 * s ≤ k ∧ b + k = 80 * s) := by
    rcases lt_or_ge k (20 * s) with h | h
    · exact ⟨k + 40 * s, by omega⟩
    · exact ⟨80 * s - k, by omega⟩
  have := size hs (k := k) {a, b, 60 * s - k, 30 * s} (by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by omega, c1' hs hk h2 ha⟩, ⟨by omega, c2' hs hk h4 hb⟩,
      ⟨by omega, co3 hs (by omega) hk he⟩, ⟨by omega, co4 hs (by omega) hk⟩⟩)
  rw [card4 (by simp; omega), if_pos (by omega)] at this; omega

theorem s60 (hs : 1 ≤ s) : (D (10 * s) (20 * s)).card ≤ 60 * s - 6 := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := vals hs
  have := size hs (k := 20 * s) {40 * s, 30 * s, 24 * s, 48 * s} (by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, co4 hs (by omega) (by omega)⟩,
      ⟨by omega, gold hs (j := 12 * s) (by omega) (by rw [v1, v4])⟩,
      ⟨by omega, gold hs (j := 36 * s) (by omega) (by rw [v3, v1, v2, v4]; ring)⟩⟩
    have := co3 hs (k := 20 * s) (by omega) (by omega) (by omega)
    rwa [show 60 * s - 20 * s = 40 * s by omega] at this)
  rw [card4 (by simp; omega), if_pos (by omega)] at this; omega

theorem card_symm (hs : 1 ≤ s) {k : ℕ} (hk : k ≤ 60 * s) :
    (D (10 * s) (60 * s - k)).card = (D (10 * s) k).card := by
  have : D (10 * s) (60 * s - k) = (D (10 * s) k).image fun v => v - cos (k * u (10 * s)) := by
    ext v
    have := D_symm (m := 10 * s) (by omega) (k := k) (by omega) (v + cos (k * u (10 * s)))
    rw [add_sub_cancel_right, show 6 * (10 * s) - k = 60 * s - k by omega] at this
    rw [this, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h, by ring⟩
    · rintro ⟨w, h, rfl⟩; rwa [sub_add_cancel]
  rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]

theorem card_30 (hs : 1 ≤ s) : (S1 s (30 * s)).card ≤ 30 * s - 1 := by
  have := card_D (m := 10 * s) (k := 30 * s) (J (10 * s) (30 * s)) (fun _ h => h) (by
    intro l hl; rw [show 30 * s = 3 * (10 * s) by ring, c3 (by omega), zero_add, show 3 * (10 * s) = 30 * s by ring]
    exact Finset.mem_image_of_mem _ hl)
  rw [card_J' hs, if_pos (by omega)] at this
  rw [S1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; omega

theorem card_odd (hs : 1 ≤ s) {k : ℕ} (hk : k < 60 * s) (ho : k % 2 = 1) (h1 : k ≠ 1) :
    (((D (10 * s) k).erase (del s k)).erase (cos (k * u (10 * s)) - del s k)).card ≤ 60 * s - 4 := by
  have hm : 2 ≤ 10 * s := by omega
  have hg := gi_spec hs hk ho h1
  have hA : del s k ∈ A (10 * s) k := by
    unfold del
    exact mA hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hD : del s k ∈ D (10 * s) k := mem_D.2 (Or.inl hA)
  have hne : cos (k * u (10 * s)) - del s k ≠ del s k := by
    intro h; exact sep hs hk ho h1 (z := 2 * gi s k - k) (by omega) h.symm
  have := size hs (k := k) {l1 (10 * s) k, l2 (10 * s) k} (by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact ⟨by unfold l1; split_ifs <;> omega, co1 hm (by omega) (by omega)⟩
    · exact ⟨by unfold l2; split_ifs <;> omega, co2 hm (by omega) (by omega)⟩)
  rw [Finset.card_pair (by unfold l1 l2; split_ifs <;> omega), if_neg (by omega)] at this
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, (D_h hm _).2 hD⟩), Finset.card_erase_of_mem hD]
  omega

theorem card_S1 (hs : 1 ≤ s) {k : ℕ} (hk : k < 60 * s) : (S1 s k).card ≤ 60 * s - 4 := by
  have hm : 2 ≤ 10 * s := by omega
  by_cases h3 : k = 30 * s
  · rw [h3]; have := card_30 hs; omega
  unfold S1
  split_ifs with h0 h1 ho
  · subst h0
    have := size hs (k := 0) {40 * s} (by
      intro l hl
      rw [Finset.mem_singleton.1 hl]
      exact ⟨by omega, c1' hs (by omega) (by omega) (by omega)⟩)
    rw [Finset.card_singleton, if_pos rfl] at this
    rw [Finset.card_erase_of_mem]
    · omega
    · exact mem_D.2 (Or.inl (mem_A.2 ⟨2 * (10 * s), by omega, cos_two_m hm⟩))
  · simp
  · exact card_odd hs hk ho (by omega)
  · have hT := card_T s k
    have hU := Finset.card_union_le (D (10 * s) k) (Tn s k)
    have key : (D (10 * s) k).card + ((if UU s (k / 2) then 2 else 0) + if UU s (k / 2 + 30 * s) then 2 else 0)
        ≤ 60 * s - 4 := by
      by_cases q : k = 10 * s ∨ k = 50 * s
      · rw [if_neg (by unfold UU; omega), if_neg (by unfold UU; omega)]
        have := size hs (k := k) {30 * s, 60 * s - k} (by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact ⟨by omega, co4 hs (by omega) hk⟩
          · exact ⟨by omega, co3 hs (by omega) hk (by omega)⟩)
        rw [Finset.card_pair (by omega), if_pos (by omega)] at this
        omega
      by_cases q1 : k = 12 * s
      · subst q1; have := s36 hs; split_ifs <;> omega
      by_cases q2 : k = 36 * s
      · subst q2; have := s108 hs; split_ifs <;> omega
      by_cases q3 : k = 48 * s
      · subst q3; have := s36 hs
        rw [← card_symm hs (by omega), show 60 * s - 12 * s = 48 * s by omega] at this
        split_ifs <;> omega
      have g : (D (10 * s) k).card ≤ 60 * s - 6 := by
        by_cases r1 : k = 20 * s
        · subst r1; exact s60 hs
        by_cases r2 : k = 40 * s
        · subst r2; have := s60 hs
          rwa [← card_symm hs (by omega), show 60 * s - 20 * s = 40 * s by omega] at this
        exact gen4 hs hk (by omega) h0 (by omega) r1 h3 r2 (by omega)
      have : ¬ (UU s (k / 2) ∧ UU s (k / 2 + 30 * s)) := by unfold UU; omega
      by_cases x : UU s (k / 2)
      · rw [if_pos x, if_neg (fun y => this ⟨x, y⟩)]; omega
      · rw [if_neg x]; split_ifs <;> omega
    omega

end Od57
#print axioms Od57.card_S1
