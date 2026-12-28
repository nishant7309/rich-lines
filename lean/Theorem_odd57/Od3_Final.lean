import Od3_Star
import Poly
import Mathlib.Tactic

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

#print axioms rich_lines_three
#print axioms rich_lines_three'
