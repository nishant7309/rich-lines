import Twenty_ChkA
import Twenty_ChkB
import Twenty_ChkC
import Twenty_ChkD
import Twenty_ChkE

/-!
# 400 points and 65 lines of twenty

There are 400 points of the real plane and 65 lines that contain exactly 20 of them each, while no
line contains more than 20 (`Twenty.main`). So `3 n + 3 = 63` is not the maximum for `n = 20`.
The method is described in `Twenty_Data`.
-/

namespace Twenty

/-- At most 20 points are collinear with two points of the same block. -/
lemma chkBlock : ∀ b < 20, ∀ i < 20, ∀ j < i,
    Nat.ble (cnt (colI (20*b+i) (20*b+j)) 400) 20 = true := by
  intro b hb
  interval_cases b
  · exact chkBlock0
  · exact chkBlock1
  · exact chkBlock2
  · exact chkBlock3
  · exact chkBlock4
  · exact chkBlock5
  · exact chkBlock6
  · exact chkBlock7
  · exact chkBlock8
  · exact chkBlock9
  · exact chkBlock10
  · exact chkBlock11
  · exact chkBlock12
  · exact chkBlock13
  · exact chkBlock14
  · exact chkBlock15
  · exact chkBlock16
  · exact chkBlock17
  · exact chkBlock18
  · exact chkBlock19


lemma card_cnt (f : ℕ → Bool) (n : ℕ) : ((Finset.range n).filter (fun k => f k = true)).card = cnt f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, cnt]
    cases h : f n
    · simpa using ih
    · simp [ih]

/-! ### The points -/

noncomputable def X (i : ℕ) : ℝ := φ (pt i).1
noncomputable def Y (i : ℕ) : ℝ := φ (pt i).2.1
noncomputable def Z (i : ℕ) : ℝ := φ (pt i).2.2
noncomputable def P (i : ℕ) : ℝ × ℝ := (X i / Z i, Y i / Z i)

lemma tab {i : ℕ} (hi : i < 400) : ψ (pt i).2.2 * (ent wT i : ZMod p) = 1 ∧
    ψ (pt i).1 * (ent wT i : ZMod p) = ent xT i ∧ ψ (pt i).2.1 * (ent wT i : ZMod p) = ent yT i := by
  have h := chkTab_eq
  simp only [chkTab, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma Z_ne {i : ℕ} (hi : i < 400) : Z i ≠ 0 := by
  intro h
  have h1 := (tab hi).1
  rw [ψ_zero h, zero_mul] at h1
  have : ((0:ℕ) : ZMod p) = ((1:ℕ) : ZMod p) := by exact_mod_cast h1
  rw [ZMod.natCast_eq_natCast_iff'] at this
  revert this; decide +kernel

lemma ent_lt : ∀ i < 400, ent xT i < p ∧ ent yT i < p := by decide +kernel

lemma P_inj {i j : ℕ} (hi : i < 400) (hj : j < 400) (h : P i = P j) : i = j := by
  have key : ∀ u v : Q2, φ u / Z i = φ v / Z j →
      ψ u * (ent wT i : ZMod p) = ψ v * (ent wT j : ZMod p) := by
    intro u v h
    rw [div_eq_div_iff (Z_ne hi) (Z_ne hj)] at h
    have h0 : φ ((u.mul (pt j).2.2).sub (v.mul (pt i).2.2)) = 0 := by
      rw [φ_sub, φ_mul, φ_mul]; exact sub_eq_zero.mpr h
    have h1 := ψ_zero h0
    rw [ψ_sub, ψ_mul, ψ_mul] at h1
    linear_combination (ent wT i : ZMod p) * (ent wT j : ZMod p) * h1
      - ψ u * (ent wT i : ZMod p) * (tab hj).1 + ψ v * (ent wT j : ZMod p) * (tab hi).1
  have hx := key _ _ (congrArg Prod.fst h)
  have hy := key _ _ (congrArg Prod.snd h)
  rw [(tab hi).2.1, (tab hj).2.1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ent_lt i hi).1,
    Nat.mod_eq_of_lt (ent_lt j hj).1] at hx
  rw [(tab hi).2.2, (tab hj).2.2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ent_lt i hi).2,
    Nat.mod_eq_of_lt (ent_lt j hj).2] at hy
  rcases lt_trichotomy i j with hl | hl | hl
  · rcases chkDist j hj i hl with h | h
    · exact absurd hx.symm h
    · exact absurd hy.symm h
  · exact hl
  · rcases chkDist i hi j hl with h | h
    · exact absurd hx h
    · exact absurd hy h

/-- Three of the points on a real line are collinear modulo `p`. -/
lemma col_of_line {a b c : ℝ} (hab : (a, b) ≠ (0, 0)) {i j k : ℕ} (hi : i < 400) (hj : j < 400)
    (hk : k < 400) (h1 : a * (P i).1 + b * (P i).2 = c) (h2 : a * (P j).1 + b * (P j).2 = c)
    (h3 : a * (P k).1 + b * (P k).2 = c) : colI i j k = true := by
  have hom : ∀ {i}, i < 400 → a * (P i).1 + b * (P i).2 = c → a * X i + b * Y i = c * Z i := by
    intro i hi h
    have := Z_ne hi
    rw [← h]; simp only [P]; field_simp
  replace h1 := hom hi h1
  replace h2 := hom hj h2
  replace h3 := hom hk h3
  have hdet : X i * (Y j * Z k - Y k * Z j) - X j * (Y i * Z k - Y k * Z i)
      + X k * (Y i * Z j - Y j * Z i) = 0 := by
    have ha : a * (X i * (Y j * Z k - Y k * Z j) - X j * (Y i * Z k - Y k * Z i)
      + X k * (Y i * Z j - Y j * Z i)) = 0 := by
      linear_combination (Y j * Z k - Y k * Z j) * h1 - (Y i * Z k - Y k * Z i) * h2
        + (Y i * Z j - Y j * Z i) * h3
    have hb : b * (X i * (Y j * Z k - Y k * Z j) - X j * (Y i * Z k - Y k * Z i)
      + X k * (Y i * Z j - Y j * Z i)) = 0 := by
      linear_combination -(X j * Z k - X k * Z j) * h1 + (X i * Z k - X k * Z i) * h2
        - (X i * Z j - X j * Z i) * h3
    rcases mul_eq_zero.mp ha with ha | ha
    · rcases mul_eq_zero.mp hb with hb | hb
      · exact absurd (by rw [ha, hb]) hab
      · exact hb
    · exact ha
  simp only [X, Y, Z, ← φ_mul, ← φ_sub, ← φ_add] at hdet
  have h := ψ_zero hdet
  simp only [ψ_mul, ψ_sub, ψ_add] at h
  obtain ⟨i1, i2, i3⟩ := tab hi
  obtain ⟨j1, j2, j3⟩ := tab hj
  obtain ⟨k1, k2, k3⟩ := tab hk
  have hm : (((ent xT i * ent yT j + ent xT j * ent yT k + ent xT k * ent yT i : ℕ)) : ZMod p)
      = ((ent xT j * ent yT i + ent xT k * ent yT j + ent xT i * ent yT k : ℕ) : ZMod p) := by
    push_cast
    rw [← i2, ← i3, ← j2, ← j3, ← k2, ← k3]
    generalize (ent wT i : ZMod p) = wi at *
    generalize (ent wT j : ZMod p) = wj at *
    generalize (ent wT k : ZMod p) = wk at *
    generalize ψ (pt i).1 = xi at *
    generalize ψ (pt i).2.1 = yi at *
    generalize ψ (pt i).2.2 = zi at *
    generalize ψ (pt j).1 = xj at *
    generalize ψ (pt j).2.1 = yj at *
    generalize ψ (pt j).2.2 = zj at *
    generalize ψ (pt k).1 = xk at *
    generalize ψ (pt k).2.1 = yk at *
    generalize ψ (pt k).2.2 = zk at *
    linear_combination wi * wj * wk * h - (xi*wi*yj*wj - xj*wj*yi*wi) * k1
      - (xj*wj*yk*wk - xk*wk*yj*wj) * i1 - (xk*wk*yi*wi - xi*wi*yk*wk) * j1
  rw [ZMod.natCast_eq_natCast_iff'] at hm
  simp only [colI, col]
  rw [hm]; exact Nat.beq_refl _

/-! ### The theorem -/

/-- A line of the real plane: the solutions of `a x + b y = c`, with `(a, b) ≠ (0, 0)`. -/
def IsLine (l : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a, b) ≠ (0, 0) ∧ l = {q | a * q.1 + b * q.2 = c}

open Classical in
/-- The indices of the points on `l`. -/
noncomputable def on (l : Set (ℝ × ℝ)) : Finset ℕ := (Finset.range 400).filter (fun i => P i ∈ l)

lemma on_le {l : Set (ℝ × ℝ)} (hl : IsLine l) : (on l).card ≤ 20 := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  by_contra hc
  push Not at hc
  have mem : ∀ i ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c},
      i < 400 ∧ a * (P i).1 + b * (P i).2 = c := by
    intro i hi; simpa [on] using hi
  obtain ⟨i, hi, j, hj, hij, hb⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.range 20) (f := fun i => i / 20) (by simpa using hc)
    (by intro i hi; have := (mem i hi).1; simp; omega)
  wlog hlt : j < i generalizing i j
  · exact this j hj i hi hij.symm hb.symm (by omega)
  obtain ⟨hi1, hi2⟩ := mem i hi
  obtain ⟨hj1, hj2⟩ := mem j hj
  have hb' : i / 20 = j / 20 := hb
  have h := chkBlock (i/20) (by omega) (i%20) (by omega) (j%20) (by omega)
  rw [show 20*(i/20) + i%20 = i by omega, show 20*(i/20) + j%20 = j by omega] at h
  have h := Nat.le_of_ble_eq_true h
  rw [← card_cnt] at h
  have hs : on {q : ℝ × ℝ | a * q.1 + b * q.2 = c} ⊆
      (Finset.range 400).filter (fun k => colI i j k = true) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, col_of_line hab hi1 hj1 hk1 hi2 hj2 hk2⟩
  exact absurd (Finset.card_le_card hs) (by omega)

/-- The 65 lines. -/
noncomputable def line (j : ℕ) : Set (ℝ × ℝ) :=
  {q | φ (ln j).1 * q.1 + φ (ln j).2.1 * q.2 = φ (ln j).2.2}

lemma line_isLine {j : ℕ} (hj : j < 65) : IsLine (line j) := by
  refine ⟨_, _, _, ?_, rfl⟩
  intro h
  rw [Prod.mk.injEq] at h
  rcases chkLn j hj with h' | h'
  · exact h' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (ψ_zero h.1))
  · exact h' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (ψ_zero h.2))

lemma idx_sub {j : ℕ} (hj : j < 65) : (idx j).toFinset ⊆ on (line j) := by
  intro k hk
  rw [List.mem_toFinset] at hk
  have hk1 := (chkIdx j hj).2.2 k hk
  have h := chkInc_eq
  simp only [chkInc, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have h := congrArg φ (h j hj k hk)
  rw [φ_add, φ_mul, φ_mul, φ_mul] at h
  have hz := Z_ne hk1
  have : P k ∈ line j := by
    simp only [line, Set.mem_ofPred_eq, P]
    simp only [X, Y, Z] at hz ⊢
    field_simp
    linarith
  simpa [on] using ⟨hk1, this⟩

lemma on_line {j : ℕ} (hj : j < 65) : on (line j) = (idx j).toFinset ∧ (on (line j)).card = 20 := by
  have hc : (idx j).toFinset.card = 20 := by
    rw [List.toFinset_card_of_nodup (chkIdx j hj).1, (chkIdx j hj).2.1]
  have h := Finset.eq_of_subset_of_card_le (idx_sub hj) (by rw [hc]; exact on_le (line_isLine hj))
  exact ⟨h.symm, by rw [← h, hc]⟩

lemma line_inj {i j : ℕ} (hi : i < 65) (hj : j < 65) (h : line i = line j) : i = j := by
  apply chkIdxInj i hi j hj
  intro k hk
  have : k ∈ (idx j).toFinset := by
    rw [← (on_line hj).1, ← h, (on_line hi).1]; exact List.mem_toFinset.mpr hk
  exact List.mem_toFinset.mp this

/-- The set of 400 points. -/
noncomputable def S : Finset (ℝ × ℝ) := (Finset.range 400).image P

lemma P_injOn : Set.InjOn P (Finset.range 400 : Finset ℕ) := by
  intro i hi j hj h
  exact P_inj (by simpa using hi) (by simpa using hj) h

lemma ncard_eq (l : Set (ℝ × ℝ)) : ((S : Set (ℝ × ℝ)) ∩ l).ncard = (on l).card := by
  have : (S : Set (ℝ × ℝ)) ∩ l = P '' (on l : Set ℕ) := by
    ext q
    simp only [S, on, Set.mem_inter_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hq⟩; exact ⟨i, ⟨hi, hq⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hq⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hq⟩
  have hsub : (on l : Set ℕ) ⊆ (Finset.range 400 : Finset ℕ) := by
    intro i hi
    simp only [on, Finset.mem_coe, Finset.mem_filter] at hi
    exact hi.1
  rw [this, (P_injOn.mono hsub).ncard_image, Set.ncard_coe_finset]

/-- There are 400 points in the real plane and 65 distinct lines that contain exactly 20 of the
points each, and no line contains more than 20 of the points. -/
theorem main : ∃ S : Finset (ℝ × ℝ), S.card = 400 ∧
    (∃ L : Finset (Set (ℝ × ℝ)), L.card = 65 ∧
      ∀ l ∈ L, IsLine l ∧ ((S : Set (ℝ × ℝ)) ∩ l).ncard = 20) ∧
    ∀ l, IsLine l → ((S : Set (ℝ × ℝ)) ∩ l).ncard ≤ 20 := by
  classical
  refine ⟨S, ?_, ⟨(Finset.range 65).image line, ?_, ?_⟩, ?_⟩
  · rw [S, Finset.card_image_of_injOn P_injOn, Finset.card_range]
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact line_inj (by simpa using hi) (by simpa using hj) h
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    have hj := Finset.mem_range.mp hj
    exact ⟨line_isLine hj, by rw [ncard_eq]; exact (on_line hj).2⟩
  · intro l hl
    rw [ncard_eq]; exact on_le hl

end Twenty

#print axioms Twenty.main
