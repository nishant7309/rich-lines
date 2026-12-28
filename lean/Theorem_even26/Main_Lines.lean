import Main_Rings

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
