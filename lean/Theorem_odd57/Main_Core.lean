import Main_Lines
import Transfer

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
