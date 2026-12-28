import Main_Core

/-! The `2 N + 1` lines not through the centre, the choice of `e`, and the counts. -/

open Real

namespace RL
variable {m : ℕ}

/-- Value of the line `l` on axis `k`. -/
noncomputable def val (m : ℕ) (l : ℝ × ℝ) (k : ℕ) : ℝ := l.1 * cos (k * u m) + l.2 * sin (k * u m)

noncomputable def starLine (m : ℕ) (s : ℝ) (g : ℕ) : ℝ × ℝ := (s * cos (g * u m), s * sin (g * u m))

theorem val_star (s : ℝ) (g k : ℕ) : val m (starLine m s g) k = s * cos (((k:ℝ) - g) * u m) := by
  rw [sub_mul, cos_sub]; simp only [val, starLine]; ring

noncomputable def star (m : ℕ) (s : ℝ) (c : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range (6 * m)).image fun i => starLine m s (2 * i + c)

/-- The line at infinity, the outer star, the inner star. -/
noncomputable def Lam (m : ℕ) : Finset (ℝ × ℝ) :=
  insert (0, 0) (star m 1 0 ∪ star m (1 / r m) ((m + 1) % 2))

theorem mem_star {s : ℝ} {c : ℕ} {l : ℝ × ℝ} :
    l ∈ star m s c ↔ ∃ i < 6 * m, l = starLine m s (2 * i + c) := by
  simp only [star, Finset.mem_image, Finset.mem_range, eq_comm]

theorem norm_star (s : ℝ) (g : ℕ) : (starLine m s g).1 ^ 2 + (starLine m s g).2 ^ 2 = s ^ 2 := by
  simp only [starLine]; linear_combination s ^ 2 * sin_sq_add_cos_sq (g * u m)

theorem card_star (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) {c : ℕ} : (star m s c).card = 6 * m := by
  unfold star
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only [starLine, Prod.mk.injEq, mul_eq_mul_left_iff, hs.ne', or_false] at h
  have hu := u_pos hm; have h6 := six_u hm
  have h1 : cos (((2 * i + c : ℕ):ℝ) * u m - ((2 * j + c : ℕ):ℝ) * u m) = 1 := by
    rw [cos_sub, h.1, h.2]; linear_combination sin_sq_add_cos_sq (((2 * j + c : ℕ):ℝ) * u m)
  have e : ((2 * i + c : ℕ):ℝ) * u m - ((2 * j + c : ℕ):ℝ) * u m = 2 * ((i:ℝ) - j) * u m := by
    push_cast; ring
  rw [e] at h1
  have hi' : (i:ℝ) + 1 ≤ 6 * m := by exact_mod_cast hi
  have hj' : (j:ℝ) + 1 ≤ 6 * m := by exact_mod_cast hj
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  rw [cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith), mul_eq_zero, or_iff_left hu.ne'] at h1
  have : (i:ℝ) = j := by linarith
  exact_mod_cast this

theorem rinv_gt (hm : 2 ≤ m) : 1 < 1 / r m := by rw [lt_div_iff₀ (r_pos hm)]; linarith [r_lt hm]

theorem card_Lam (hm : 2 ≤ m) : (Lam m).card = 12 * m + 1 := by
  have hr := rinv_gt hm
  unfold Lam
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint, card_star hm one_pos,
    card_star hm (by linarith)]
  · ring
  · rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨i, _, rfl⟩ := mem_star.1 h1
    obtain ⟨j, _, h⟩ := mem_star.1 h2
    have h3 := norm_star (m := m) 1 (2 * i + 0)
    rw [h, norm_star] at h3; nlinarith
  · rw [Finset.mem_union, mem_star, mem_star]
    rintro (⟨i, _, h⟩ | ⟨i, _, h⟩)
    · have := norm_star (m := m) 1 (2 * i + 0); rw [← h] at this; norm_num at this
    · have := norm_star (m := m) (1 / r m) (2 * i + (m + 1) % 2); rw [← h] at this
      simp only at this; nlinarith

theorem data (hm : 2 ≤ m) {e : ℝ} (he : e ∉ F m (1 + 3 * m)) (hl : ∀ l ∈ Lam m, val m l (1 + 3 * m) ≠ e) :
    Data m (T m e) (Lam m) where
  empty := by simp [T]
  axis k h := card_T hm he h
  cardL := card_Lam hm
  line l h := by
    change (Finset.filter (fun k : ℕ => val m l k ∈ T m e k) _).card = _
    have h' := hl l h
    have st : ∀ (s : ℝ) (g : ℕ), IsStar m s g → g < 12 * m → l = starLine m s g →
        (Finset.filter (fun k : ℕ => val m l k ∈ T m e k) (Finset.range (6 * m))).card = 6 * m - 2 := by
      rintro s g hs hg rfl
      simp only [val_star] at h' ⊢
      exact star_count hm hs hg h'.symm
    rw [Lam, Finset.mem_insert, Finset.mem_union, mem_star, mem_star] at h
    rcases h with rfl | ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
    · simp only [val, zero_mul, add_zero]
      exact inf_count hm (fun h0 => he (h0 ▸ zero_mem_F _))
    · exact st _ _ (Or.inl ⟨rfl, by omega⟩) (by omega) hh
    · exact st _ _ (Or.inr ⟨rfl, by omega⟩) (by omega) hh

/-- The value on axis `b = 1 + 3 m` of the line through `(k₁,q₁)` and `(k₂,q₂)`. -/
noncomputable def join (m : ℕ) (x y : Σ _ : ℕ, ℝ) : ℝ :=
  (x.2 * (sin (y.1 * u m) * cos ((1 + 3 * m : ℕ) * u m) - cos (y.1 * u m) * sin ((1 + 3 * m : ℕ) * u m))
    - y.2 * (sin (x.1 * u m) * cos ((1 + 3 * m : ℕ) * u m) - cos (x.1 * u m) * sin ((1 + 3 * m : ℕ) * u m)))
    / (sin (y.1 * u m) * cos (x.1 * u m) - cos (y.1 * u m) * sin (x.1 * u m))

theorem join_eq (hm : 2 ≤ m) (l : ℝ × ℝ) {k k' : ℕ} (hk : k < 6 * m) (hk' : k' < 6 * m) (h : k ≠ k') :
    val m l (1 + 3 * m) = join m ⟨k, val m l k⟩ ⟨k', val m l k'⟩ := by
  unfold join
  rw [eq_div_iff (sin_diff_ne hm hk' hk h.symm)]
  simp only [val]; ring

/-- A suitable `e` exists: finitely many values are excluded. -/
theorem exists_e (m : ℕ) : ∃ e : ℝ, e ∉ F m (1 + 3 * m) ∧ (∀ l ∈ Lam m, val m l (1 + 3 * m) ≠ e) ∧
    ∀ x ∈ (Finset.range (6 * m)).sigma (F m), ∀ y ∈ (Finset.range (6 * m)).sigma (F m), join m x y ≠ e := by
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F m (1 + 3 * m) ∪
    ((Lam m).image (fun l => val m l (1 + 3 * m)) ∪
    (((Finset.range (6 * m)).sigma (F m)) ×ˢ ((Finset.range (6 * m)).sigma (F m))).image
      fun z => join m z.1 z.2))
  simp only [Finset.mem_union, not_or] at he
  refine ⟨e, he.1, fun l hl h => he.2.1 (Finset.mem_image.2 ⟨l, hl, h⟩), fun x hx y hy h => he.2.2 ?_⟩
  exact Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, h⟩

theorem T_sub {e x : ℝ} {k : ℕ} (hx : x ∈ T m e k) (h : k = 1 + 3 * m → x ≠ e) : x ∈ F m k := by
  unfold T at hx
  split_ifs at hx with h1 h2
  · simp at hx
  · rcases Finset.mem_insert.1 hx with h3 | h3
    · exact absurd h3 (h h2)
    · exact Finset.mem_of_mem_erase h3
  · exact hx

open Classical in
/-- Axes on which `l` passes through a double point of the star with normals of parity `c`. -/
noncomputable def Hit (m c : ℕ) (l : ℝ × ℝ) : Finset ℕ :=
  (Finset.range (6 * m)).filter fun k : ℕ => ∃ j ∈ Js m (k + c), val m l k = cos (j * u m)

theorem mem_Hit {c k : ℕ} {l : ℝ × ℝ} :
    k ∈ Hit m c l ↔ k < 6 * m ∧ ∃ j ∈ Js m (k + c), val m l k = cos (j * u m) := by simp [Hit]

/-- The one-star lemma: a line outside the star (normals of parity `c`), not at infinity, contains
at most `2 N / 5` double points of the star. -/
def Few (m : ℕ) (c : ℕ) : Prop := ∀ l : ℝ × ℝ, l ≠ (0, 0) → (∀ g : ℕ, g % 2 = c % 2 → l ≠ starLine m 1 g) →
  5 * (Hit m c l).card ≤ 12 * m

theorem star_period (hm : 2 ≤ m) (s : ℝ) (g : ℕ) : starLine m s (g % (12 * m)) = starLine m s g := by
  have h := Nat.div_add_mod g (12 * m)
  have h6 := six_u hm
  have : (g:ℝ) * u m = ((g % (12 * m) : ℕ):ℝ) * u m + (g / (12 * m) : ℕ) * (2 * π) := by
    conv_lhs => rw [← h]
    push_cast; rw [← h6]; ring
  simp only [starLine]
  rw [this, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

theorem not_star (hm : 2 ≤ m) {s : ℝ} {c g : ℕ} {l : ℝ × ℝ} (hc : c < 2) (hg : g % 2 = c)
    (hl : l ∉ star m s c) : l ≠ starLine m s g := by
  rintro rfl
  apply hl
  rw [← star_period hm]
  have := Nat.mod_lt g (by omega : 0 < 12 * m)
  have h2 : g % (12 * m) % 2 = g % 2 := Nat.mod_mod_of_dvd _ ⟨6 * m, by ring⟩
  exact mem_star.2 ⟨g % (12 * m) / 2, by omega, by congr 1; omega⟩

theorem max_count (hm : 2 ≤ m) (h0 : Few m 0) (h1 : Few m (m + 1)) {e : ℝ}
    (he : ∀ x ∈ (Finset.range (6 * m)).sigma (F m), ∀ y ∈ (Finset.range (6 * m)).sigma (F m), join m x y ≠ e)
    (l : ℝ × ℝ) (hl : l ∉ Lam m) :
    ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ T m e k).card ≤ 6 * m - 2 := by
  have hr := r_pos hm
  rw [Lam, Finset.mem_insert, Finset.mem_union, not_or, not_or] at hl
  obtain ⟨hz, hs0, hs1⟩ := hl
  by_cases hb : val m l (1 + 3 * m) = e
  · have : (((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ T m e k).erase (1 + 3 * m)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k hk k' hk'
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk hk'
      by_contra hne
      refine he ⟨k, val m l k⟩ ?_ ⟨k', val m l k'⟩ ?_ ?_
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨hk.2.1, T_sub hk.2.2 fun h => absurd h hk.1⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨hk'.2.1, T_sub hk'.2.2 fun h => absurd h hk'.1⟩
      · rw [← join_eq hm l hk.2.1 hk'.2.1 hne, hb]
    have h3 := Finset.pred_card_le_card_erase
      (s := (Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ T m e k) (a := 1 + 3 * m)
    omega
  · have hr' : ((r m * l.1, r m * l.2) : ℝ × ℝ) ≠ (0, 0) := by
      intro h
      simp only [Prod.mk.injEq, mul_eq_zero, hr.ne', false_or] at h
      exact hz (Prod.ext h.1 h.2)
    have c0 := h0 l hz (fun g hg => not_star hm (by omega) (by simpa using hg) hs0)
    have c1 := h1 (r m * l.1, r m * l.2) hr' (by
      intro g hg h
      apply not_star hm (s := 1 / r m) (g := g) (by omega) hg hs1
      simp only [starLine, Prod.mk.injEq, one_mul] at h ⊢
      ext
      · rw [← h.1]; field_simp
      · rw [← h.2]; field_simp)
    have cz : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k hk k' hk'
      rw [Finset.mem_filter, Finset.mem_range] at hk hk'
      simp only [val] at hk hk'
      by_contra hne
      have hd := sin_diff_ne hm hk.1 hk'.1 hne
      apply hz
      ext
      · apply (mul_eq_zero.1 (?_ : l.1 * _ = 0)).resolve_right hd
        linear_combination sin (k * u m) * hk'.2 - sin (k' * u m) * hk.2
      · apply (mul_eq_zero.1 (?_ : l.2 * _ = 0)).resolve_right hd
        linear_combination cos (k' * u m) * hk.2 - cos (k * u m) * hk'.2
    have sub : ((Finset.range (6 * m)).filter fun k : ℕ => val m l k ∈ T m e k) ⊆
        ((Finset.range (6 * m)).filter fun k : ℕ => val m l k = 0) ∪
        (Hit m 0 l ∪ Hit m (m + 1) (r m * l.1, r m * l.2)) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      have hk1 := Finset.mem_range.1 hk.1
      simp only [Finset.mem_union, Finset.mem_filter, mem_Hit, hk.1, hk1, true_and]
      rcases (mem_F_iff k _).1 (T_sub hk.2 (by rintro rfl; exact hb)) with h | h | ⟨j, hj, h⟩
      · left; exact h
      · right; left; exact h
      · right; right; refine ⟨j, hj, ?_⟩
        rw [eq_div_iff hr.ne'] at h
        rw [← h]; simp only [val]; ring
    have := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega

end RL
