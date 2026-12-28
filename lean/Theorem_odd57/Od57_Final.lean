import Od57_Size
import Od57_Max
import Od57_Join
import Mathlib.Tactic

/-! Theorem: for `n ≡ 57 (mod 60)` there are `n²` points and `3n + 4` lines with exactly `n` of them, and
no line has more. Dual picture: two regular `N`-gons, `N = n + 3 = 60 s`, on unit circles through each
other's centres; tangents and joins `a_i b_{i+N/2}` replace deleted chords. -/

open Real Matrix

namespace Od57
open RL OddC Od3
variable {s : ℕ}

/-! ### The set of points -/

noncomputable def Jn (s : ℕ) : Finset (Fin 3 → ℝ) := ((Finset.range (60 * s)).filter (WW s)).image (wv s)
noncomputable def All (s : ℕ) (T : ℕ → Finset ℝ) : Finset (Fin 3 → ℝ) := Pts (10 * s) T ∪ Jn s

theorem mem_Jn (hs : 1 ≤ s) {q : Fin 3 → ℝ} : q ∈ Jn s ↔ ∃ i, WW s i ∧ Ok s i ∧ q = wv s i := by
  simp only [Jn, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨i, h2, WW_ok hs h1 h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i, ⟨h2.1, h1⟩, rfl⟩

theorem card_W (hs : 1 ≤ s) : ((Finset.range (60 * s)).filter (WW s)).card ≤ 30 * s - 3 := by
  have hsub : (Finset.range (60 * s)).filter (WW s) ⊆
      (Finset.Icc (15 * s) (45 * s) \ {30 * s, 30 * s - 1, 30 * s + 1, 25 * s + 1, 35 * s - 1, 27 * s, 27 * s + 1, 24 * s}) ∪
        {1, 4 * s - 1, 50 * s + 1, 60 * s - 1} := by
    intro i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton, WW]
    omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ({1, 4 * s - 1, 50 * s + 1, 60 * s - 1} : Finset ℕ).card ≤ 4 := Finset.card_le_four
  have h3 : ({30 * s, 30 * s - 1, 30 * s + 1, 25 * s + 1, 35 * s - 1, 27 * s, 27 * s + 1, 24 * s} : Finset ℕ).card = 8 := by
    have : [30 * s, 30 * s - 1, 30 * s + 1, 25 * s + 1, 35 * s - 1, 27 * s, 27 * s + 1, 24 * s].Nodup := by
      simp; omega
    simpa using List.toFinset_card_of_nodup this
  rw [Finset.card_sdiff_of_subset, h3, Nat.card_Icc] at h1
  · omega
  · intro k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

theorem card_Jn (hs : 1 ≤ s) : (Jn s).card = ((Finset.range (60 * s)).filter (WW s)).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hi hj
  exact wv_wv hs (WW_ok hs hi.1 hi.2) (WW_ok hs hj.1 hj.2) (c := 1) (by rw [one_smul]; exact h.symm)

theorem disj (hs : 1 ≤ s) (T : ℕ → Finset ℝ) : Disjoint (Pts (10 * s) T) (Jn s) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  obtain ⟨i, _, hi, rfl⟩ := (mem_Jn hs).1 h2
  rcases mem_Pts.1 h1 with h | ⟨k, hk, q, _, h⟩
  · exact wv_org hs hi 1 (by rw [one_smul]; exact h)
  · exact wv_pt (k := k) hs hi (by omega) q 1 (by rw [one_smul]; exact h)

theorem All_ne (hs : 1 ≤ s) {T : ℕ → Finset ℝ} : ∀ p ∈ All s T, p ≠ 0 := by
  intro p hp
  rcases Finset.mem_union.1 hp with h | h
  · exact Pts_ne p h
  · obtain ⟨i, _, hi, rfl⟩ := (mem_Jn hs).1 h; exact wv_ne hs hi

theorem All_np (hs : 1 ≤ s) {T : ℕ → Finset ℝ} :
    ∀ p ∈ All s T, ∀ q ∈ All s T, p ≠ q → ∀ c : ℝ, q ≠ c • p := by
  intro p hp q hq hne c h
  rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
  · exact Pts_np (by omega) p hp q hq hne c h
  · obtain ⟨i, _, hi, rfl⟩ := (mem_Jn hs).1 hq
    rcases mem_Pts.1 hp with rfl | ⟨k, hk, x, _, rfl⟩
    · exact wv_org hs hi c h
    · exact wv_pt hs hi (by omega) x c h
  · obtain ⟨i, _, hi, rfl⟩ := (mem_Jn hs).1 hp
    rcases mem_Pts.1 hq with rfl | ⟨k, hk, x, _, rfl⟩
    · exact org_wv hs hi c h
    · exact pt_wv hs hi (by omega) x c h
  · obtain ⟨i, _, hi, rfl⟩ := (mem_Jn hs).1 hp
    obtain ⟨j, _, hj, rfl⟩ := (mem_Jn hs).1 hq
    exact hne (by rw [wv_wv hs hi hj h])

/-- joins on the line `v` -/
noncomputable def jc (s : ℕ) (v : Fin 3 → ℝ) : ℕ := {q | q ∈ Jn s ∧ v ⬝ᵥ q = 0}.ncard

theorem count_split (hs : 1 ≤ s) (T : ℕ → Finset ℝ) (v : Fin 3 → ℝ) :
    {q | q ∈ All s T ∧ v ⬝ᵥ q = 0}.ncard = {q | q ∈ Pts (10 * s) T ∧ v ⬝ᵥ q = 0}.ncard + jc s v := by
  unfold jc
  rw [← Set.ncard_union_eq]
  · congr 1; ext q
    simp only [All, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_union]; tauto
  · rw [Set.disjoint_left]
    rintro q ⟨h1, _⟩ ⟨h2, _⟩
    exact Finset.disjoint_left.1 (disj hs T) h1 h2

theorem jc_le (hs : 1 ≤ s) (v : Fin 3 → ℝ) : jc s v ≤ 30 * s - 3 := by
  have h1 : jc s v ≤ ((Jn s : Finset _) : Set (Fin 3 → ℝ)).ncard :=
    Set.ncard_le_ncard (fun q h => h.1) (Jn s).finite_toSet
  rw [Set.ncard_coe_finset, card_Jn hs] at h1
  exact h1.trans (card_W hs)

theorem jc_ax (hs : 1 ≤ s) {k : ℕ} (hk : k < 60 * s) {v : Fin 3 → ℝ} (hv : v ≠ 0) (h2 : v 2 = 0)
    (h : v 0 * cos (k * u (10 * s)) + v 1 * sin (k * u (10 * s)) = 0) : jc s v = 0 := by
  unfold jc
  rw [Set.ncard_eq_zero ((Jn s).finite_toSet.subset fun q h => h.1), Set.eq_empty_iff_forall_notMem]
  rintro q ⟨hq, h'⟩
  obtain ⟨i, _, hi, rfl⟩ := (mem_Jn hs).1 hq
  rw [Transfer.dot3, h2, zero_mul, add_zero] at h'
  have hn := no_class hs hi hk
  have e0 : v 0 * (wv s i 0 * sin (k * u (10 * s)) - wv s i 1 * cos (k * u (10 * s))) = 0 := by
    linear_combination sin (k * u (10 * s)) * h' - wv s i 1 * h
  have e1 : v 1 * (wv s i 0 * sin (k * u (10 * s)) - wv s i 1 * cos (k * u (10 * s))) = 0 := by
    linear_combination wv s i 0 * h - cos (k * u (10 * s)) * h'
  apply hv
  ext t; fin_cases t
  · exact (mul_eq_zero.1 e0).resolve_right hn
  · exact (mul_eq_zero.1 e1).resolve_right hn
  · exact h2

theorem jc_a (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) : jc s (ln (aP (10 * s) i)) = if WW s i then 1 else 0 := by
  have : {q | q ∈ Jn s ∧ ln (aP (10 * s) i) ⬝ᵥ q = 0} = if WW s i then {wv s i} else ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, mem_Jn hs]
    constructor
    · rintro ⟨⟨j, h1, h2, rfl⟩, h⟩
      obtain rfl := on_a hs h2 hi h
      rw [if_pos h1]; rfl
    · intro h
      split_ifs at h with hw
      · obtain rfl : q = wv s i := h
        exact ⟨⟨i, hw, WW_ok hs hi hw, rfl⟩, on_self i⟩
      · exact absurd h (Set.notMem_empty _)
  unfold jc; rw [this]
  split_ifs
  · exact Set.ncard_singleton _
  · exact Set.ncard_empty _

theorem jc_h (p : ℝ × ℝ) : jc s (ln (hP p)) = jc s (ln p) := by
  unfold jc
  congr 1; ext q
  refine and_congr_right fun hq => ?_
  simp only [Jn, Finset.mem_image] at hq
  obtain ⟨i, _, rfl⟩ := hq
  rw [on_h, neg_eq_zero]

theorem jc_other (hs : 1 ≤ s) {l : ℝ × ℝ} (hl : l ≠ Mid) : jc s (ln l) ≤ 1 := by
  unfold jc
  rw [Set.ncard_le_one_iff ((Jn s).finite_toSet.subset fun q h => h.1)]
  rintro p q ⟨hp, h1⟩ ⟨hq, h2⟩
  obtain ⟨i, _, hi, rfl⟩ := (mem_Jn hs).1 hp
  obtain ⟨j, _, hj, rfl⟩ := (mem_Jn hs).1 hq
  rw [two_joins hs hi hj hl h1 h2]

/-! ### Star points -/

theorem star_total (hs : 1 ≤ s) {l : ℝ × ℝ} (hl : l ∈ Od3.Star (10 * s)) :
    cnt (10 * s) (S1 s) l + jc s (ln l) = 60 * s - 3 := by
  obtain ⟨i, hi, rfl | rfl⟩ := (mem_Star (by omega)).1 hl
  · rw [count_a hs (by omega), jc_a hs (by omega)]; split_ifs <;> omega
  · rw [b_eq hs (by omega), cnt_h hs, jc_h, count_a hs (op_lt (by omega)), jc_a hs (op_lt (by omega))]
    split_ifs <;> omega

/-! ### Filling -/

def K (s : ℕ) : Finset ℕ := Finset.range (60 * s) \ {1, 30 * s, 60 * s - 1}
theorem mem_K {k : ℕ} : k ∈ K s ↔ k < 60 * s ∧ k ≠ 1 ∧ k ≠ 30 * s ∧ k ≠ 60 * s - 1 := by simp [K]
theorem K_sub (hs : 1 ≤ s) : ({1, 30 * s, 60 * s - 1} : Finset ℕ) ⊆ Finset.range (60 * s) := by
  intro k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
theorem card_K (hs : 1 ≤ s) : (K s).card = 60 * s - 3 := by
  rw [K, Finset.card_sdiff_of_subset (K_sub hs), Finset.card_range, Finset.card_insert_of_notMem,
    Finset.card_pair (by omega)]
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- number of free lines, put in class 1 -/
noncomputable def fr (s : ℕ) : ℕ := 30 * s - 3 - ((Finset.range (60 * s)).filter (WW s)).card

theorem exists_T (hs : 1 ≤ s) : ∃ T : ℕ → Finset ℝ,
    (∀ k ∈ K s, (T k).card = 60 * s - 4) ∧ (T 1).card = fr s ∧ (T (30 * s)).card = 30 * s - 1 ∧
    (T (60 * s - 1)).card = 0 ∧ (∀ l ∈ Od3.Star (10 * s), cnt (10 * s) T l = cnt (10 * s) (S1 s) l) ∧
    ∀ l, cnt (10 * s) T l = cnt (10 * s) (S1 s) l ∨ cnt (10 * s) T l ≤ 2 := by
  have hm2 : 2 ≤ 10 * s := by omega
  have e1 : S1 s 1 = ∅ := by rw [S1, if_neg one_ne_zero, if_pos (Or.inl rfl)]
  have e2 : S1 s (60 * s - 1) = ∅ := by rw [S1, if_neg (by omega), if_pos (Or.inr rfl)]
  obtain ⟨T1, a1, a2, a3⟩ := fill hm2 (K s) (60 * s - 4) (Od3.Star (10 * s)) _ (S1 s)
    (fun k hk => card_S1 hs (mem_K.1 hk).1) rfl
  have n1 : 1 ∉ K s := by simp [mem_K]
  have n2 : 30 * s ∉ K s := by simp [mem_K]
  have n3 : 60 * s - 1 ∉ K s := by simp [mem_K]
  obtain ⟨T2, b1, b2, b3⟩ := fill hm2 {1} (fr s) (Od3.Star (10 * s)) _ T1 (by
    intro k hk
    rw [Finset.mem_singleton.1 hk, a1 _ n1, e1]; simp) rfl
  obtain ⟨T, d1, d2, d3⟩ := fill hm2 {30 * s} (30 * s - 1) (Od3.Star (10 * s)) _ T2 (by
    intro k hk
    rw [Finset.mem_singleton.1 hk, b1 _ (by rw [Finset.mem_singleton]; omega), a1 _ n2]; exact card_30 hs) rfl
  refine ⟨T, ?_, ?_, d2 _ (by simp), ?_, ?_, ?_⟩
  · intro k hk
    have hk' := mem_K.1 hk
    rw [d1 k (by simp; omega), b1 k (by simp; omega), a2 k hk]
  · rw [d1 1 (by simp; omega), b2 1 (by simp)]
  · rw [d1 _ (by simp; omega), b1 _ (by simp; omega), a1 _ n3, e2]; rfl
  · intro l hl
    rcases d3 l with h | h
    · rcases b3 l with h' | h'
      · rcases a3 l with h'' | h''
        · rw [h, h', h'']
        · exact absurd hl h''.2
      · exact absurd hl h'.2
    · exact absurd hl h.2
  · intro l
    have := a3 l; have := b3 l; have := d3 l
    omega

theorem card_all (hs : 1 ≤ s) {T : ℕ → Finset ℝ} (h : ∀ k ∈ K s, (T k).card = 60 * s - 4)
    (h1 : (T 1).card = fr s) (h2 : (T (30 * s)).card = 30 * s - 1) (h3 : (T (60 * s - 1)).card = 0) :
    (All s T).card = (60 * s - 3) ^ 2 := by
  have e := Finset.sum_sdiff (f := fun k => (T k).card) (K_sub hs)
  rw [All, Finset.card_union_of_disjoint (disj hs T), card_Jn hs, card_Pts (by omega),
    show 6 * (10 * s) = 60 * s by ring, ← e,
    show Finset.range (60 * s) \ {1, 30 * s, 60 * s - 1} = K s from rfl,
    Finset.sum_congr rfl h, Finset.sum_const, card_K hs, Finset.sum_insert, Finset.sum_pair (by omega), h1, h2, h3]
  · have hw := card_W hs
    have : fr s + ((Finset.range (60 * s)).filter (WW s)).card = 30 * s - 3 := by unfold fr; omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    simp only [smul_eq_mul]
    rw [show 60 * (1 + t) - 3 = 60 * t + 57 by omega, show 60 * (1 + t) - 4 = 60 * t + 56 by omega]
    nlinarith [show 30 * (1 + t) - 1 = 30 * t + 29 by omega, show 30 * (1 + t) - 3 = 30 * t + 27 by omega]
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-! ### No longer line -/

theorem max_all (hs : 1 ≤ s) {T : ℕ → Finset ℝ} (h1 : ∀ k < 60 * s, (T k).card ≤ 60 * s - 4)
    (hst : ∀ l ∈ Od3.Star (10 * s), cnt (10 * s) T l = cnt (10 * s) (S1 s) l)
    (H : ∀ l, cnt (10 * s) T l = cnt (10 * s) (S1 s) l ∨ cnt (10 * s) T l ≤ 2) :
    ∀ v : Fin 3 → ℝ, v ≠ 0 → {q | q ∈ All s T ∧ v ⬝ᵥ q = 0}.ncard ≤ 60 * s - 3 := by
  have hm2 : 2 ≤ 10 * s := by omega
  have pts : ∀ l : ℝ × ℝ, {q | q ∈ All s T ∧ ln l ⬝ᵥ q = 0}.ncard ≤ 60 * s - 3 := by
    intro l
    rw [count_split hs, show {q | q ∈ Pts (10 * s) T ∧ ln l ⬝ᵥ q = 0}.ncard = cnt (10 * s) T l from ncard_ln hm2 T l]
    by_cases hl : l ∈ Od3.Star (10 * s)
    · rw [hst l hl]; exact (star_total hs hl).le
    · by_cases hM : l = Mid
      · subst hM
        have := maxM hs hl; have := jc_le hs (ln Mid); have := H Mid
        omega
      · have := max1 hs l hl; have := jc_other hs hM; have := H l
        omega
  intro v hv
  by_cases h2 : v 2 = 0
  · by_cases hk : ∃ k < 60 * s, v 0 * cos (k * u (10 * s)) + v 1 * sin (k * u (10 * s)) = 0
    · obtain ⟨k, hk, h⟩ := hk
      rw [count_split hs, ncard_ax hm2 T (by omega) v hv h2 h, jc_ax hs hk hv h2 h]
      have := h1 k hk; omega
    · have : {q | q ∈ Pts (10 * s) T ∧ v ⬝ᵥ q = 0} ⊆ {org} := by
        rintro q ⟨hp, h⟩
        rcases mem_Pts.1 hp with rfl | ⟨k, hk', q, _, rfl⟩
        · rfl
        · exact absurd ⟨k, by omega, by rw [Transfer.dot3, h2] at h; simpa [pt] using h⟩ hk
      have := Set.ncard_le_ncard this
      rw [Set.ncard_singleton] at this
      rw [count_split hs]
      have := jc_le hs v; omega
  · have : {q | q ∈ All s T ∧ v ⬝ᵥ q = 0} =
        {q | q ∈ All s T ∧ ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ q = 0} := by
      ext q
      refine and_congr_right fun _ => ?_
      have : v ⬝ᵥ q = -v 2 * (ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ q) := by
        rw [Transfer.dot3, Transfer.dot3]; simp [ln]; field_simp; ring
      rw [this, mul_eq_zero, or_iff_right (neg_ne_zero.2 h2)]
    rw [this]; exact pts _

/-! ### The rich lines -/

noncomputable def Co (s : ℕ) : Finset (Fin 3 → ℝ) := (K s).image (ax (10 * s)) ∪ (Od3.Star (10 * s)).image ln

theorem mem_Co {w : Fin 3 → ℝ} : w ∈ Co s ↔ (∃ k ∈ K s, w = ax (10 * s) k) ∨ ∃ l ∈ Od3.Star (10 * s), w = ln l := by
  simp only [Co, Finset.mem_union, Finset.mem_image, eq_comm]

theorem card_Co (hs : 1 ≤ s) : (Co s).card = 180 * s - 5 := by
  have hm : 2 ≤ 10 * s := by omega
  unfold Co
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injective, card_K hs,
    card_Star hm]
  · omega
  · intro l l' h; exact ln_ln (c := 1) (by rw [one_smul]; exact h.symm)
  · intro k hk k' hk' h
    have := (mem_K.1 hk).1; have := (mem_K.1 hk').1
    exact ax_ax hm (by omega) (by omega) (c := 1) (by rw [one_smul]; exact h.symm)
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨k, _, rfl⟩ l _ h
    exact (ax_ln k l 1).1 (by rw [one_smul]; exact h.symm)

theorem Co_ne : ∀ w ∈ Co s, w ≠ 0 := by
  intro w hw
  rcases mem_Co.1 hw with ⟨k, _, rfl⟩ | ⟨l, _, rfl⟩
  · exact ax_ne k
  · exact ln_ne l

theorem Co_np (hs : 1 ≤ s) : ∀ w ∈ Co s, ∀ z ∈ Co s, w ≠ z → ∀ c : ℝ, z ≠ c • w := by
  intro p hp p' hp' hne c h
  rcases mem_Co.1 hp with ⟨k, hk, rfl⟩ | ⟨l, _, rfl⟩ <;>
    rcases mem_Co.1 hp' with ⟨k', hk', rfl⟩ | ⟨l', _, rfl⟩
  · have := (mem_K.1 hk).1; have := (mem_K.1 hk').1
    exact hne (by rw [ax_ax (m := 10 * s) (by omega) (by omega) (by omega) h])
  · exact (ax_ln _ _ _).2 h
  · exact (ax_ln _ _ _).1 h
  · exact hne (by rw [ln_ln h])

end Od57

open RL Od57 in
/-- `n = 60 s - 3`, `s ≥ 1`. -/
theorem rich_lines_57 (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (hn : n = 60 * s - 3) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 4 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n := by
  have hm2 : 2 ≤ 10 * s := by omega
  obtain ⟨T, h, h1, h2, h3, hst, H⟩ := Od57.exists_T hs
  have hT : ∀ k < 60 * s, (T k).card ≤ 60 * s - 4 := by
    intro k hk
    by_cases hK : k ∈ Od57.K s
    · exact (h k hK).le
    · have : k = 1 ∨ k = 30 * s ∨ k = 60 * s - 1 := by rw [Od57.mem_K] at hK; omega
      rcases this with e | e | e <;> rw [e]
      · rw [h1]; unfold fr; omega
      · rw [h2]; omega
      · rw [h3]; omega
  obtain ⟨S, L, hS, hL, hc, hmax⟩ := Transfer.milestoneB_finset (All s T) (Od57.Co s) (All_ne hs) (All_np hs)
    Od57.Co_ne (Od57.Co_np hs) (60 * s - 3)
    (by
      intro w hw
      rcases Od57.mem_Co.1 hw with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
      · have hk' := (Od57.mem_K.1 hk).1
        rw [count_split hs, ncard_ax hm2 T (k := k) (by omega) (ax (10 * s) k) (ax_ne k) (by simp [ax]) (by simp [ax]; ring),
          jc_ax hs hk' (ax_ne k) (by simp [ax]) (by simp [ax]; ring), h k hk]
        omega
      · rw [count_split hs]
        exact (congrArg (· + jc s (ln l)) ((ncard_ln hm2 T l).trans (hst l hl))).trans (star_total hs hl))
    (Od57.max_all hs hT hst H)
  rw [← hn] at hc hmax
  exact ⟨S, L, by rw [hS, Od57.card_all hs h h1 h2 h3, hn], by rw [hL, Od57.card_Co hs]; omega, hc,
    fun a b c hab => hmax _ ⟨a, b, c, hab, rfl⟩⟩

/-- **Theorem**: `n ≡ 57 (mod 60)`. -/
theorem rich_lines_57' (n : ℕ) (hn : n % 60 = 57) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 4 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n :=
  rich_lines_57 ((n + 3) / 60) (by omega) n (by omega)

#print axioms rich_lines_57
#print axioms rich_lines_57'
