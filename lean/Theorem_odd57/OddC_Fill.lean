import Main_Set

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
