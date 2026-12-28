import Ev26_Join
import Od3_Final
import TwentySix
import Mathlib.Tactic

/-! Theorem: for `n ≡ 26 (mod 60)` there are `n²` points and `3n + 5` lines with exactly `n` of them,
and no line has more. Dual picture: two regular `N`-gons, `N = n + 4 = 30 s`, `s` odd, on unit circles
through each other's centres; the vertex `a (N/2)` is dropped. `n = 26` is taken from `TwentySix`. -/

open Real Matrix

namespace Ev26
open RL Od3 OddC
variable {m s : ℕ}

/-! ### Points that are not star points -/

theorem S0_sub (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {k : ℕ} {x : ℝ} (hx : x ∈ S0 m s k) :
    x ∈ D m k ∨ Fc s k := by
  have hm2 : 2 ≤ m := by omega
  by_cases hF : Fc s k
  · exact Or.inr hF
  left
  unfold S0 at hx
  split_ifs at hx with h0 h2 h4 h3 hT h1 h5
  · subst h0
    rcases Finset.mem_insert.1 hx with rfl | hx
    · refine mem_D.2 (Or.inr (mem_A.2 ⟨2, by omega, ?_⟩)); simp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [mem_W0] at hi
      exact mem_D.2 (Or.inl (mem_A.2 ⟨2 * i, by omega, rfl⟩))
  · rw [Finset.mem_singleton.1 hx]
    exact mem_D.2 (Or.inl (mem_A.2 ⟨2 * m + 2, by omega, rfl⟩))
  · simp at hx
  · exact hx
  · exact Finset.mem_of_mem_erase hx
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  · exact Finset.mem_of_mem_erase hx

theorem max0 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) : ∀ l ∉ Star m, cnt m (S0 m s) l + 2 ≤ 6 * m - 4 := by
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
  have hsub : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ S0 m s k) ⊆
      (((Finset.range (6 * m)).filter fun k => val m l k ∈ A m k) ∪
        ((Finset.range (6 * m)).filter fun k => val m (l.1 - 1, l.2) k ∈ A m k)) ∪
        {6 * s, 12 * s, 18 * s, 24 * s} := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases S0_sub hs hm hodd hk.2 with h | h
    · left
      rcases mem_D.1 h with h | h
      · exact Or.inl ⟨hk.1, h⟩
      · refine Or.inr ⟨hk.1, ?_⟩
        have : val m (l.1 - 1, l.2) k = val m l k - cos (k * u m) := by simp only [val]; ring
        rw [this]; exact h
    · right; rw [mem4]; exact h
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (((Finset.range (6 * m)).filter fun k => val m l k ∈ A m k) ∪
        ((Finset.range (6 * m)).filter fun k => val m (l.1 - 1, l.2) k ∈ A m k)) {6 * s, 12 * s, 18 * s, 24 * s}
  have h3 := Finset.card_union_le ((Finset.range (6 * m)).filter fun k => val m l k ∈ A m k)
        ((Finset.range (6 * m)).filter fun k => val m (l.1 - 1, l.2) k ∈ A m k)
  have h4 : ({6 * s, 12 * s, 18 * s, 24 * s} : Finset ℕ).card ≤ 4 := Finset.card_le_four
  unfold cnt; omega

/-! ### Filling -/

/-- classes whose point at infinity is rich -/
def K (m : ℕ) : Finset ℕ := Finset.range (6 * m) \ {0, 2 * m, 3 * m, 4 * m}
theorem mem_K {k : ℕ} : k ∈ K m ↔ k < 6 * m ∧ k ≠ 0 ∧ k ≠ 2 * m ∧ k ≠ 3 * m ∧ k ≠ 4 * m := by simp [K]
theorem K_sub (hm : 2 ≤ m) : ({0, 2 * m, 3 * m, 4 * m} : Finset ℕ) ⊆ Finset.range (6 * m) := by
  intro k; rw [Finset.mem_range, mem4]; omega
theorem card_poor (hm : 2 ≤ m) : ({0, 2 * m, 3 * m, 4 * m} : Finset ℕ).card = 4 := by
  apply card4 <;> omega
theorem card_K (hm : 2 ≤ m) : (K m).card = 6 * m - 4 := by
  rw [K, Finset.card_sdiff_of_subset (K_sub hm), Finset.card_range, card_poor hm]

/-- The star points that become rich. -/
noncomputable def St (m : ℕ) : Finset (ℝ × ℝ) := (Star m).erase (aP m (3 * m))

theorem exists_T (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) : ∃ T : ℕ → Finset ℝ,
    (∀ k ∈ K m, (T k).card = 6 * m - 5) ∧ (T 0).card = 3 * m - 8 ∧ (T (2 * m)).card = 1 ∧ (T (3 * m)).card = 3 * m ∧
    (T (4 * m)).card = 0 ∧ (∀ l ∈ St m, cnt m T l = cnt m (S0 m s) l) ∧ ∀ l ∉ St m, cnt m T l + 2 ≤ 6 * m - 4 := by
  have hm2 : 2 ≤ m := by omega
  have n0 : 0 ∉ K m := by simp [mem_K]
  have n2 : 2 * m ∉ K m := by simp [mem_K]
  have n3 : 3 * m ∉ K m := by simp [mem_K]
  have n4 : 4 * m ∉ K m := by simp [mem_K]
  obtain ⟨T1, a1, a2, a3⟩ := fill hm2 (K m) (6 * m - 5) (Star m) _ (S0 m s)
    (fun k hk => by
      obtain ⟨h, h0, h2, h3, h4⟩ := mem_K.1 hk
      exact card_S0 hs hm hodd h h0 h2 h3 h4) rfl
  obtain ⟨T2, b1, b2, b3⟩ := fill hm2 {0} (3 * m - 8) (Star m) _ T1 (by
    intro k hk; rw [Finset.mem_singleton.1 hk, a1 _ n0]; exact card_S0_zero (by omega) hm) rfl
  obtain ⟨T, d1, d2, d3⟩ := fill hm2 {3 * m} (3 * m) (Star m) _ T2 (by
    intro k hk
    rw [Finset.mem_singleton.1 hk, b1 _ (by simp; omega), a1 _ n3]; exact card_S0_three hm2 hodd) rfl
  have st : ∀ l ∈ Star m, cnt m T l = cnt m (S0 m s) l := by
    intro l hl
    rcases d3 l with h | h
    · rcases b3 l with h' | h'
      · rcases a3 l with h'' | h''
        · rw [h, h', h'']
        · exact absurd hl h''.2
      · exact absurd hl h'.2
    · exact absurd hl h.2
  refine ⟨T, ?_, ?_, ?_, d2 _ (by simp), ?_, fun l hl => st l (Finset.mem_of_mem_erase hl), ?_⟩
  · intro k hk
    have hk' := mem_K.1 hk
    rw [d1 k (by simp; omega), b1 k (by simp; omega), a2 k hk]
  · rw [d1 0 (by simp; omega), b2 0 (by simp)]
  · rw [d1 _ (by simp; omega), b1 _ (by simp; omega), a1 _ n2, card_S0_two hm2]
  · rw [d1 _ (by simp; omega), b1 _ (by simp; omega), a1 _ n4, card_S0_four hm2]
  · intro l hl
    by_cases hS : l ∈ Star m
    · have : l = aP m (3 * m) := by
        by_contra h; exact hl (Finset.mem_erase.2 ⟨h, hS⟩)
      rw [st l hS, this]; exact count_H hs hm hodd
    · have := max0 hs hm hodd l hS
      have := a3 l; have := b3 l; have := d3 l
      omega

theorem card_all (hm : 15 ≤ m) {T : ℕ → Finset ℝ} (h : ∀ k ∈ K m, (T k).card = 6 * m - 5)
    (h0 : (T 0).card = 3 * m - 8) (h2 : (T (2 * m)).card = 1) (h3 : (T (3 * m)).card = 3 * m)
    (h4 : (T (4 * m)).card = 0) : (Pts m T).card + 2 = (6 * m - 4) ^ 2 := by
  have hm2 : 2 ≤ m := by omega
  have e := Finset.sum_sdiff (f := fun k => (T k).card) (K_sub hm2)
  rw [card_Pts hm2, ← e, show Finset.range (6 * m) \ {0, 2 * m, 3 * m, 4 * m} = K m from rfl,
    Finset.sum_congr rfl h, Finset.sum_const, card_K hm2, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_pair (by omega), h0, h2, h3, h4]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [smul_eq_mul]
    rw [show 6 * (15 + t) - 4 = 6 * t + 86 by omega, show 6 * (15 + t) - 5 = 6 * t + 85 by omega,
      show 3 * (15 + t) - 8 = 3 * t + 37 by omega]
    ring
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]; omega

/-! ### The covectors -/

noncomputable def Co (m : ℕ) : Finset (Fin 3 → ℝ) := (K m).image (ax m) ∪ (St m).image ln

theorem mem_Co {w : Fin 3 → ℝ} : w ∈ Co m ↔ (∃ k ∈ K m, w = ax m k) ∨ ∃ l ∈ St m, w = ln l := by
  simp only [Co, Finset.mem_union, Finset.mem_image, eq_comm]

theorem card_Co (hm : 2 ≤ m) : (Co m).card = 18 * m - 7 := by
  unfold Co
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injective, card_K hm,
    St, Finset.card_erase_of_mem ((mem_Star hm).2 ⟨3 * m, by omega, Or.inl rfl⟩), card_Star hm]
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

/-! ### All points -/

/-- the points: `Pts m T` and the two joins -/
noncomputable def Q (m : ℕ) (T : ℕ → Finset ℝ) : Finset (Fin 3 → ℝ) :=
  insert (jv (aP m 1) (bP m (5 * m - 1))) (insert (jv (aP m (2 * m)) (bP m (5 * m))) (Pts m T))

theorem n1 (hm : 5 ≤ m) : Nd m (aP m 1) (bP m (5 * m - 1)) := join1 hm
theorem n2 (hm : 5 ≤ m) : Nd m (aP m (2 * m)) (bP m (5 * m)) := join2 (by omega)

theorem a_inj (hm : 2 ≤ m) {i j : ℕ} (hi : i < 6 * m) (hj : j < 6 * m) (h : aP m i = aP m j) : i = j := by
  simp only [aP, Prod.mk.injEq] at h
  exact ang_inj hm hi hj h.1 h.2
theorem b_inj (hm : 2 ≤ m) {i j : ℕ} (hi : i < 6 * m) (hj : j < 6 * m) (h : bP m i = bP m j) : i = j := by
  simp only [bP, Prod.mk.injEq] at h
  exact ang_inj hm hi hj (by linarith [h.1]) h.2

/-- the only common vertices are the two shared points -/
theorem a_ne_b (hm : 2 ≤ m) {i j : ℕ} (hj : j < 6 * m) (h2 : j ≠ 2 * m) (h4 : j ≠ 4 * m) : aP m i ≠ bP m j := by
  intro h
  simp only [bP, aP, Prod.mk.injEq] at h
  have p1 := sin_sq_add_cos_sq (((2 * i : ℕ) : ℝ) * u m)
  have p2 := sin_sq_add_cos_sq (((2 * j : ℕ) : ℝ) * u m)
  rw [h.1, h.2] at p1
  have hc : cos (((2 * j : ℕ) : ℝ) * u m) = cos ((4 * m : ℕ) * u m) := by
    rw [c4 hm]; nlinarith
  have := ceq hm (z := (2 * j : ℕ)) (w := (4 * m : ℕ)) (by omega) (by omega) (by omega) (by omega)
    (by simpa using hc)
  omega

theorem on1 (hm : 5 ≤ m) {l : ℝ × ℝ} (hl : l ∈ Star m) :
    ln l ⬝ᵥ jv (aP m 1) (bP m (5 * m - 1)) = 0 ↔ l = aP m 1 ∨ l = bP m (5 * m - 1) :=
  on_join (by omega) (by omega) (by omega) (n1 hm) hl
theorem on2 (hm : 5 ≤ m) {l : ℝ × ℝ} (hl : l ∈ Star m) :
    ln l ⬝ᵥ jv (aP m (2 * m)) (bP m (5 * m)) = 0 ↔ l = aP m (2 * m) ∨ l = bP m (5 * m) :=
  on_join (by omega) (by omega) (by omega) (n2 hm) hl

theorem jv_np (hm : 5 ≤ m) (c : ℝ) : jv (aP m 1) (bP m (5 * m - 1)) ≠ c • jv (aP m (2 * m)) (bP m (5 * m)) ∧
    jv (aP m (2 * m)) (bP m (5 * m)) ≠ c • jv (aP m 1) (bP m (5 * m - 1)) := by
  have hm2 : 2 ≤ m := by omega
  constructor <;> intro h
  · have s2 : aP m (2 * m) ∈ Star m := (mem_Star hm2).2 ⟨2 * m, by omega, Or.inl rfl⟩
    have e := (on2 hm s2).2 (Or.inl rfl)
    have : ln (aP m (2 * m)) ⬝ᵥ jv (aP m 1) (bP m (5 * m - 1)) = 0 := by rw [h, dotProduct_smul, e, smul_zero]
    rcases (on1 hm s2).1 this with h' | h'
    · have := a_inj hm2 (by omega) (by omega) h'; omega
    · exact a_ne_b hm2 (by omega) (by omega) (by omega) h'
  · have s1 : aP m 1 ∈ Star m := (mem_Star hm2).2 ⟨1, by omega, Or.inl rfl⟩
    have e := (on1 hm s1).2 (Or.inl rfl)
    have : ln (aP m 1) ⬝ᵥ jv (aP m (2 * m)) (bP m (5 * m)) = 0 := by rw [h, dotProduct_smul, e, smul_zero]
    rcases (on2 hm s1).1 this with h' | h'
    · have := a_inj hm2 (by omega) (by omega) h'; omega
    · exact a_ne_b hm2 (by omega) (by omega) (by omega) h'

theorem jv_Pts {p q : ℝ × ℝ} (h : Nd m p q) {T : ℕ → Finset ℝ} {x : Fin 3 → ℝ} (hx : x ∈ Pts m T) (c : ℝ) :
    x ≠ c • jv p q ∧ jv p q ≠ c • x := by
  rcases mem_Pts.1 hx with rfl | ⟨k, _, y, _, rfl⟩
  · exact jv_org h c
  · exact jv_pt h k y c

theorem jv_notMem {p q : ℝ × ℝ} (h : Nd m p q) (T : ℕ → Finset ℝ) : jv p q ∉ Pts m T := fun hx =>
  (jv_Pts h hx 1).1 (one_smul _ _).symm

theorem Q_ne (hm : 5 ≤ m) (T : ℕ → Finset ℝ) : ∀ x ∈ Q m T, x ≠ 0 := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact jv_ne (n1 hm)
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact jv_ne (n2 hm)
  exact Pts_ne x hx

theorem Q_np (hm : 5 ≤ m) (T : ℕ → Finset ℝ) : ∀ x ∈ Q m T, ∀ y ∈ Q m T, x ≠ y → ∀ c : ℝ, y ≠ c • x := by
  intro x hx y hy hne c
  rcases Finset.mem_insert.1 hx with rfl | hx
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hne
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (jv_np hm c).2
    · exact (jv_Pts (n1 hm) hy c).1
  rcases Finset.mem_insert.1 hx with rfl | hx
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (jv_np hm c).1
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hne
    · exact (jv_Pts (n2 hm) hy c).1
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (jv_Pts (n1 hm) hx c).2
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (jv_Pts (n2 hm) hx c).2
    · exact Pts_np (by omega) x hx y hy hne c

theorem jv12 (hm : 5 ≤ m) : jv (aP m 1) (bP m (5 * m - 1)) ≠ jv (aP m (2 * m)) (bP m (5 * m)) := fun h =>
  (jv_np hm 1).1 (h.trans (one_smul _ _).symm)

/-- a line through the point `I k` contains no join -/
theorem ax_jv {p q : ℝ × ℝ} (h : Nd m p q) (k : ℕ) : ax m k ⬝ᵥ jv p q ≠ 0 := by
  intro e
  rw [Transfer.dot3] at e
  simp only [ax, jv, cons_val_zero, cons_val_one, cons_val] at e
  apply h k; simp only [val]; linarith

open Classical in
theorem count_Q (hm : 5 ≤ m) (T : ℕ → Finset ℝ) (v : Fin 3 → ℝ) :
    {q | q ∈ Q m T ∧ v ⬝ᵥ q = 0}.ncard = {q | q ∈ Pts m T ∧ v ⬝ᵥ q = 0}.ncard +
      (if v ⬝ᵥ jv (aP m 1) (bP m (5 * m - 1)) = 0 then 1 else 0) +
      (if v ⬝ᵥ jv (aP m (2 * m)) (bP m (5 * m)) = 0 then 1 else 0) :=
  ncard_two _ (jv_notMem (n1 hm) T) (jv_notMem (n2 hm) T) (jv12 hm) v

theorem rich_star (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {T : ℕ → Finset ℝ}
    (h : ∀ l ∈ St m, cnt m T l = cnt m (S0 m s) l) {l : ℝ × ℝ} (hl : l ∈ St m) :
    {q | q ∈ Q m T ∧ ln l ⬝ᵥ q = 0}.ncard = 6 * m - 4 := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm5 : 5 ≤ m := by omega
  have hS := Finset.mem_of_mem_erase hl
  have hc : {q | q ∈ Pts m T ∧ ln l ⬝ᵥ q = 0}.ncard = cnt m (S0 m s) l := (ncard_ln hm2 T l).trans (h l hl)
  rw [count_Q hm5, hc]
  simp only [on1 hm5 hS, on2 hm5 hS]
  -- a vertex of the first polygon
  have key : ∀ i < 6 * m, i ≠ 3 * m → l = aP m i → cnt m (S0 m s) l +
      (if l = aP m 1 ∨ l = bP m (5 * m - 1) then 1 else 0) +
      (if l = aP m (2 * m) ∨ l = bP m (5 * m) then 1 else 0) = 6 * m - 4 := by
    rintro i hi i3 rfl
    have c := count_a hs hm hodd hi i3
    have e1 : (aP m i = aP m 1 ∨ aP m i = bP m (5 * m - 1)) ↔ i = 1 := by
      rw [or_iff_left (a_ne_b hm2 (by omega) (by omega) (by omega))]
      exact ⟨a_inj hm2 hi (by omega), fun h => by rw [h]⟩
    have e2 : (aP m i = aP m (2 * m) ∨ aP m i = bP m (5 * m)) ↔ i = 2 * m := by
      rw [or_iff_left (a_ne_b hm2 (by omega) (by omega) (by omega))]
      exact ⟨a_inj hm2 hi (by omega), fun h => by rw [h]⟩
    simp only [e1, e2]
    rw [← c]; split_ifs <;> omega
  obtain ⟨i, hi, e | e⟩ := (mem_Star hm2).1 hS
  · exact key i hi (fun h => (Finset.mem_erase.1 hl).1 (by rw [e, h])) e
  · by_cases i2 : i = 2 * m
    · exact key m (by omega) (by omega) (by rw [e, i2, (b_shared hm2).1])
    by_cases i4 : i = 4 * m
    · exact key (5 * m) (by omega) (by omega) (by rw [e, i4, (b_shared hm2).2])
    subst e
    have c := count_b hs hm hodd hi i2 i4
    have e1 : (bP m i = aP m 1 ∨ bP m i = bP m (5 * m - 1)) ↔ i = 5 * m - 1 := by
      rw [or_iff_right (fun h => a_ne_b hm2 hi i2 i4 h.symm)]
      exact ⟨b_inj hm2 hi (by omega), fun h => by rw [h]⟩
    have e2 : (bP m i = aP m (2 * m) ∨ bP m i = bP m (5 * m)) ↔ i = 5 * m := by
      rw [or_iff_right (fun h => a_ne_b hm2 hi i2 i4 h.symm)]
      exact ⟨b_inj hm2 hi (by omega), fun h => by rw [h]⟩
    simp only [e1, e2]
    rw [← c]; split_ifs <;> omega

/-- `v` with `v 2 ≠ 0` is a multiple of some `ln l` -/
theorem scale {v : Fin 3 → ℝ} (h2 : v 2 ≠ 0) (q : Fin 3 → ℝ) :
    v ⬝ᵥ q = 0 ↔ ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ q = 0 := by
  have : v ⬝ᵥ q = -v 2 * (ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ q) := by
    rw [Transfer.dot3, Transfer.dot3]; simp [ln]; field_simp; ring
  rw [this, mul_eq_zero, or_iff_right (neg_ne_zero.2 h2)]

theorem max_all (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {T : ℕ → Finset ℝ}
    (hT : ∀ k < 6 * m, (T k).card ≤ 6 * m - 5)
    (h : ∀ l ∈ St m, cnt m T l = cnt m (S0 m s) l) (h' : ∀ l ∉ St m, cnt m T l + 2 ≤ 6 * m - 4) :
    ∀ v : Fin 3 → ℝ, v ≠ 0 → {q | q ∈ Q m T ∧ v ⬝ᵥ q = 0}.ncard ≤ 6 * m - 4 := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm5 : 5 ≤ m := by omega
  intro v hv
  by_cases h2 : v 2 = 0
  · by_cases hk : ∃ k < 6 * m, v 0 * cos (k * u m) + v 1 * sin (k * u m) = 0
    · obtain ⟨k, hk, h⟩ := hk
      have nj : ∀ {p q : ℝ × ℝ}, Nd m p q → v ⬝ᵥ jv p q ≠ 0 := by
        intro p q hd e
        apply ax_jv hd k
        rw [Transfer.dot3, h2] at e
        rw [Transfer.dot3]
        simp only [ax, jv, cons_val_zero, cons_val_one, cons_val, zero_mul, add_zero] at e ⊢
        -- `v` is a multiple of `ax m k`
        have hs1 := sin_sq_add_cos_sq (k * u m)
        set κ := v 1 * cos (k * u m) - v 0 * sin (k * u m) with hκ
        have v0 : v 0 = -κ * sin (k * u m) := by
          rw [hκ]; linear_combination cos (k * u m) * h - v 0 * hs1
        have v1 : v 1 = κ * cos (k * u m) := by
          rw [hκ]; linear_combination sin (k * u m) * h - v 1 * hs1
        have hκ0 : κ ≠ 0 := by
          intro h0; apply hv; ext i; fin_cases i
          · simpa [h0] using v0
          · simpa [h0] using v1
          · exact h2
        apply mul_left_cancel₀ hκ0
        rw [v0, v1] at e; linear_combination e
      rw [count_Q hm5, if_neg (nj (n1 hm5)), if_neg (nj (n2 hm5)), ncard_ax hm2 T hk v hv h2 h]
      have := hT k hk; omega
    · have : {q | q ∈ Pts m T ∧ v ⬝ᵥ q = 0} ⊆ {org} := by
        rintro q ⟨hp, h⟩
        rcases mem_Pts.1 hp with rfl | ⟨k, hk', q, _, rfl⟩
        · rfl
        · exact absurd ⟨k, hk', by rw [Transfer.dot3, h2] at h; simpa [pt] using h⟩ hk
      have := Set.ncard_le_ncard this
      rw [Set.ncard_singleton] at this
      rw [count_Q hm5]; split_ifs <;> omega
  · set l : ℝ × ℝ := (-v 0 / v 2, -v 1 / v 2) with hl
    have : {q | q ∈ Q m T ∧ v ⬝ᵥ q = 0} = {q | q ∈ Q m T ∧ ln l ⬝ᵥ q = 0} := by
      ext q; exact and_congr_right fun _ => scale h2 q
    rw [this]
    by_cases hS : l ∈ St m
    · exact (rich_star hs hm hodd h hS).le
    · have e : {q | q ∈ Pts m T ∧ ln l ⬝ᵥ q = 0}.ncard = cnt m T l := ncard_ln hm2 T l
      have := h' l hS
      rw [count_Q hm5, e]; split_ifs <;> omega

end Ev26

open RL Ev26 in
/-- `n = 30 s - 4` with `s` odd, `s ≥ 3`. -/
theorem rich_lines_twentysix_big (s : ℕ) (hs : 3 ≤ s) (hs2 : s % 2 = 1) (n : ℕ) (hn : n = 30 * s - 4) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 5 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = 5 * s := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by omega
  have hm5 : 5 ≤ m := by omega
  have hodd : m % 2 = 1 := by omega
  have hn' : n = 6 * m - 4 := by omega
  obtain ⟨T, h, h0, h2, h3, h4, hst, hall⟩ := exists_T hs hm hodd
  have hT : ∀ k < 6 * m, (T k).card ≤ 6 * m - 5 := by
    intro k hk
    by_cases hK : k ∈ Ev26.K m
    · exact (h k hK).le
    · have : k = 0 ∨ k = 2 * m ∨ k = 3 * m ∨ k = 4 * m := by rw [Ev26.mem_K] at hK; omega
      rcases this with e | e | e | e <;> rw [e]
      · rw [h0]; omega
      · rw [h2]; omega
      · rw [h3]; omega
      · rw [h4]; omega
  obtain ⟨S, L, hS, hL, hc, hmax⟩ := Transfer.milestoneB_finset (Q m T) (Ev26.Co m) (Q_ne hm5 T) (Q_np hm5 T)
    Ev26.Co_ne (Ev26.Co_np hm2) (6 * m - 4)
    (by
      intro w hw
      rcases Ev26.mem_Co.1 hw with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
      · rw [count_Q hm5, if_neg (ax_jv (n1 hm5) k), if_neg (ax_jv (n2 hm5) k),
          ncard_ax hm2 T (Ev26.mem_K.1 hk).1 (ax m k) (ax_ne k) (by simp [ax]) (by simp [ax]; ring), h k hk]
        omega
      · exact rich_star hs hm hodd hst hl)
    (Ev26.max_all hs hm hodd hT hst hall)
  rw [← hn'] at hc hmax
  refine ⟨S, L, ?_, by rw [hL, Ev26.card_Co hm2]; omega, hc, fun a b c hab => hmax _ ⟨a, b, c, hab, rfl⟩⟩
  rw [hS, Q, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (jv_notMem (n2 hm5) T), hn',
    ← Ev26.card_all (by omega) h h0 h2 h3 h4]
  rw [Finset.mem_insert, not_or]
  exact ⟨jv12 hm5, jv_notMem (n1 hm5) T⟩

/-- **Theorem**: `n ≡ 26 (mod 60)`. -/
theorem rich_lines_twentysix (n : ℕ) (hn : n % 60 = 26) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 5 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n := by
  by_cases h : n = 26
  · subst h
    obtain ⟨S, hS, ⟨L, hL, hl⟩, hmax⟩ := TwentySix.main
    obtain ⟨L', hs, hc⟩ := Finset.exists_subset_card_eq (show 83 ≤ L.card by omega)
    have ne : ∀ a b : ℝ, (a, b) ≠ (0, 0) ↔ (a ≠ 0 ∨ b ≠ 0) := by
      intro a b; rw [ne_eq, Prod.mk.injEq, not_and_or]
    refine ⟨S, L', by rw [hS]; norm_num, by rw [hc], fun ℓ hℓ => ?_,
      fun a b c hab => hmax _ ⟨a, b, c, (ne a b).2 hab, rfl⟩⟩
    obtain ⟨⟨a, b, c, hab, e⟩, h⟩ := hl ℓ (hs hℓ)
    exact ⟨⟨a, b, c, (ne a b).1 hab, e⟩, h⟩
  · exact rich_lines_twentysix_big ((n + 4) / 30) (by omega) (by omega) n (by omega)

#print axioms rich_lines_twentysix_big
#print axioms rich_lines_twentysix
