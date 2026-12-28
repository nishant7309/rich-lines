import TwentySix_ChkA
import TwentySix_ChkB
import TwentySix_ChkC
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Pigeonhole

/-!
# 676 points and 85 lines of 26

There are 676 points of the real plane and 85 lines that contain exactly 26 of them each, while no
line contains more than 26 (`TwentySix.main`).

* The 85 * 26 incidences are exact, in the ring `ℤ[2 cos 6°]` (`TwentySix_Ring`).
* Collinear points stay collinear modulo `p = 1048681`; modulo `p` each of the 85 lines has at most
  26 of the points.
* 26 of the lines pass through point 0 and cover all but 25 of the points. A line with more than 26
  points that is not one of them has at most one point on each, so it contains two of the 25 points,
  or one of them and a point on each of the 26 lines. Both cases are excluded modulo `p`.
All computations are done by the kernel.
-/

namespace TwentySix

lemma card_cnt (f : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun k => f k = true)).card = cnt f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, cnt]
    cases h : f n
    · simpa using ih
    · simp [ih]

lemma dvd_eq {a : ℤ} : dvd a = true ↔ ((a : ℤ) : ZMod p) = 0 := by
  rw [dvd, decide_eq_true_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

/-! ### The points -/

noncomputable def φ (x : Q8) : ℝ := ev cr x
def ψ (x : Q8) : ZMod p := ev cz x
lemma φ_add (x y : Q8) : φ (x.add y) = φ x + φ y := ev_add x y
lemma φ_sub (x y : Q8) : φ (x.sub y) = φ x - φ y := ev_sub x y
lemma φ_mul (x y : Q8) : φ (x.mul y) = φ x * φ y := ev_mul cr_root x y
lemma ψ_add (x y : Q8) : ψ (x.add y) = ψ x + ψ y := ev_add x y
lemma ψ_sub (x y : Q8) : ψ (x.sub y) = ψ x - ψ y := ev_sub x y
lemma ψ_mul (x y : Q8) : ψ (x.mul y) = ψ x * ψ y := ev_mul cz_root x y
lemma ψ_zero {x : Q8} (h : φ x = 0) : ψ x = 0 := ev_zero h

noncomputable def X (i : ℕ) : ℝ := φ (crd pT i 0)
noncomputable def Y (i : ℕ) : ℝ := φ (crd pT i 1)
noncomputable def Z (i : ℕ) : ℝ := φ (crd pT i 2)
noncomputable def P (i : ℕ) : ℝ × ℝ := (X i / Z i, Y i / Z i)

lemma tab {i : ℕ} (hi : i < 676) : ψ (crd pT i 2) * (ent wT i : ZMod p) = 1 ∧
    ψ (crd pT i 0) * (ent wT i : ZMod p) = ent xT i ∧
    ψ (crd pT i 1) * (ent wT i : ZMod p) = ent yT i := by
  have h := chkPt_all i hi
  simp only [chkPt, Bool.and_eq_true, dvd_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  push_cast [evz_cast] at h1 h2 h3
  exact ⟨(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm, (sub_eq_zero.mp h3).symm⟩

lemma tabL {j : ℕ} (hj : j < 85) : ψ (crd lT j 0) = ent aT j ∧ ψ (crd lT j 1) = ent bT j ∧
    ψ (crd lT j 2) = ent cT j ∧ ¬ (ψ (crd lT j 0) = 0 ∧ ψ (crd lT j 1) = 0) := by
  have h := chkLn_all j hj
  simp only [chkLn, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, dvd_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  push_cast [evz_cast] at h1 h2 h3 h4
  have h1 := (sub_eq_zero.mp h1).symm
  have h2 := (sub_eq_zero.mp h2).symm
  refine ⟨h1, h2, (sub_eq_zero.mp h3).symm, ?_⟩
  rintro ⟨h5, h6⟩
  exact h4 ⟨h1.symm.trans h5, h2.symm.trans h6⟩

lemma Z_ne {i : ℕ} (hi : i < 676) : Z i ≠ 0 := by
  intro h
  have h1 := (tab hi).1
  rw [ψ_zero h, zero_mul] at h1
  exact zero_ne_one h1

/-! ### Distinct points -/

def key (i : ℕ) : ℕ := 16777216 * ent xT i + ent yT i

lemma key_mono : ∀ n < 676, ∀ m < n, key (ent permT m) < key (ent permT n) := by
  intro n
  induction n with
  | zero => intro _ m hm; omega
  | succ n ih =>
    intro hn m hm
    have h := Nat.le_of_ble_eq_true (chkSort n (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h1 | rfl
    · exact (ih (by omega) m h1).trans h
    · exact h

lemma key_inj {i j : ℕ} (hi : i < 676) (hj : j < 676) (h : key i = key j) : i = j := by
  obtain ⟨hi1, hi2⟩ := chkRank i hi
  obtain ⟨hj1, hj2⟩ := chkRank j hj
  rw [← hi2, ← hj2] at h
  rcases lt_trichotomy (ent rankT i) (ent rankT j) with hl | hl | hl
  · exact absurd h (key_mono _ hj1 _ hl).ne
  · rw [← hi2, ← hj2, hl]
  · exact absurd h (key_mono _ hi1 _ hl).ne'

lemma P_inj {i j : ℕ} (hi : i < 676) (hj : j < 676) (h : P i = P j) : i = j := by
  have key' : ∀ u v : Q8, φ u / Z i = φ v / Z j →
      ψ u * (ent wT i : ZMod p) = ψ v * (ent wT j : ZMod p) := by
    intro u v h
    rw [div_eq_div_iff (Z_ne hi) (Z_ne hj)] at h
    have h0 : φ ((u.mul (crd pT j 2)).sub (v.mul (crd pT i 2))) = 0 := by
      rw [φ_sub, φ_mul, φ_mul]; exact sub_eq_zero.mpr h
    have h1 := ψ_zero h0
    rw [ψ_sub, ψ_mul, ψ_mul] at h1
    linear_combination (ent wT i : ZMod p) * (ent wT j : ZMod p) * h1
      - ψ u * (ent wT i : ZMod p) * (tab hj).1 + ψ v * (ent wT j : ZMod p) * (tab hi).1
  have hx := key' _ _ (congrArg Prod.fst h)
  have hy := key' _ _ (congrArg Prod.snd h)
  rw [(tab hi).2.1, (tab hj).2.1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ent_lt i hi).1,
    Nat.mod_eq_of_lt (ent_lt j hj).1] at hx
  rw [(tab hi).2.2, (tab hj).2.2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ent_lt i hi).2,
    Nat.mod_eq_of_lt (ent_lt j hj).2] at hy
  exact key_inj hi hj (by rw [key, key, hx, hy])

/-! ### Collinearity modulo `p` -/

lemma hom {a b c : ℝ} {i : ℕ} (hi : i < 676) (h : a * (P i).1 + b * (P i).2 = c) :
    a * X i + b * Y i = c * Z i := by
  have := Z_ne hi
  rw [← h]; simp only [P]; field_simp

/-- Three of the points on a real line are collinear modulo `p`. -/
lemma col_of_line {a b c : ℝ} (hab : (a, b) ≠ (0, 0)) {i j k : ℕ} (hi : i < 676) (hj : j < 676)
    (hk : k < 676) (h1 : a * (P i).1 + b * (P i).2 = c) (h2 : a * (P j).1 + b * (P j).2 = c)
    (h3 : a * (P k).1 + b * (P k).2 = c) : col i j k = true := by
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
    generalize ψ (crd pT i 0) = xi at *
    generalize ψ (crd pT i 1) = yi at *
    generalize ψ (crd pT i 2) = zi at *
    generalize ψ (crd pT j 0) = xj at *
    generalize ψ (crd pT j 1) = yj at *
    generalize ψ (crd pT j 2) = zj at *
    generalize ψ (crd pT k 0) = xk at *
    generalize ψ (crd pT k 1) = yk at *
    generalize ψ (crd pT k 2) = zk at *
    linear_combination wi * wj * wk * h - (xi*wi*yj*wj - xj*wj*yi*wi) * k1
      - (xj*wj*yk*wk - xk*wk*yj*wj) * i1 - (xk*wk*yi*wi - xi*wi*yk*wk) * j1
  rw [ZMod.natCast_eq_natCast_iff'] at hm
  simp only [col]
  rw [hm]; exact Nat.beq_refl _

/-! ### The lines -/

/-- A line of the real plane: the solutions of `a x + b y = c`, with `(a, b) ≠ (0, 0)`. -/
def IsLine (l : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a, b) ≠ (0, 0) ∧ l = {q | a * q.1 + b * q.2 = c}

open Classical in
/-- The indices of the points on `l`. -/
noncomputable def on (l : Set (ℝ × ℝ)) : Finset ℕ := (Finset.range 676).filter (fun i => P i ∈ l)

lemma mem_on {l : Set (ℝ × ℝ)} {i : ℕ} : i ∈ on l ↔ i < 676 ∧ P i ∈ l := by simp [on]

/-- The 85 lines. -/
noncomputable def line (j : ℕ) : Set (ℝ × ℝ) :=
  {q | φ (crd lT j 0) * q.1 + φ (crd lT j 1) * q.2 = -φ (crd lT j 2)}

lemma line_ne {j : ℕ} (hj : j < 85) : (φ (crd lT j 0), φ (crd lT j 1)) ≠ (0, 0) := by
  intro h
  rw [Prod.mk.injEq] at h
  exact (tabL hj).2.2.2 ⟨ψ_zero h.1, ψ_zero h.2⟩

lemma line_isLine {j : ℕ} (hj : j < 85) : IsLine (line j) := ⟨_, _, _, line_ne hj, rfl⟩

lemma on_line_le {j : ℕ} (hj : j < 85) : (on (line j)).card ≤ 26 := by
  have h := Nat.le_of_ble_eq_true (chkOn_all j hj)
  rw [← card_cnt] at h
  refine (Finset.card_le_card ?_).trans h
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_on.mp hk
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, ?_⟩
  have h1 := hom hk1 hk2
  have h0 : φ ((((crd lT j 0).mul (crd pT k 0)).add ((crd lT j 1).mul (crd pT k 1))).add
      ((crd lT j 2).mul (crd pT k 2))) = 0 := by
    simp only [φ_add, φ_mul]; simp only [X, Y, Z] at h1; linarith
  have h2 := ψ_zero h0
  simp only [ψ_add, ψ_mul] at h2
  obtain ⟨i1, i2, i3⟩ := tab hk1
  obtain ⟨l1, l2, l3, -⟩ := tabL hj
  rw [l1, l2, l3] at h2
  have hm : ((ent aT j * ent xT k + ent bT j * ent yT k + ent cT j : ℕ) : ZMod p)
      = ((0:ℕ) : ZMod p) := by
    push_cast
    rw [← i2, ← i3]
    linear_combination (ent wT k : ZMod p) * h2 - (ent cT j : ZMod p) * i1
  rw [ZMod.natCast_eq_natCast_iff'] at hm
  simp only [onp]
  rw [hm]; rfl

lemma idx_sub {j : ℕ} (hj : j < 85) : (idx j).toFinset ⊆ on (line j) := by
  intro k hk
  rw [List.mem_toFinset] at hk
  have hk1 := (chkIdx j hj).2.2 k hk
  have h := chkInc_all j hj
  simp only [chkInc, List.all_eq_true, inc, decide_eq_true_eq] at h
  have h := congrArg φ (h k hk)
  rw [φ_add, φ_add, φ_mul, φ_mul, φ_mul, show φ zero = 0 by simp [φ, ev, zero]] at h
  have hz := Z_ne hk1
  refine mem_on.mpr ⟨hk1, ?_⟩
  simp only [line, Set.mem_ofPred_eq, P]
  simp only [X, Y, Z] at hz ⊢
  field_simp
  linarith

lemma on_line {j : ℕ} (hj : j < 85) : on (line j) = (idx j).toFinset ∧ (on (line j)).card = 26 := by
  have hc : (idx j).toFinset.card = 26 := by
    rw [List.toFinset_card_of_nodup (chkIdx j hj).1, (chkIdx j hj).2.1]
  have h := Finset.eq_of_subset_of_card_le (idx_sub hj) (by rw [hc]; exact on_line_le hj)
  exact ⟨h.symm, by rw [← h, hc]⟩

lemma line_inj {i j : ℕ} (hi : i < 85) (hj : j < 85) (h : line i = line j) : i = j := by
  apply chkIdxInj i hi j hj
  intro k hk
  have : k ∈ (idx j).toFinset := by
    rw [← (on_line hj).1, ← h, (on_line hi).1]; exact List.mem_toFinset.mpr hk
  exact List.mem_toFinset.mp this

/-! ### No longer line -/

/-- Two different points determine a line. -/
lemma line_unique {a b c a' b' c' : ℝ} (h0 : (a, b) ≠ (0, 0))
    {u v : ℝ × ℝ} (huv : u ≠ v) (h1 : a * u.1 + b * u.2 = c) (h2 : a * v.1 + b * v.2 = c)
    (h3 : a' * u.1 + b' * u.2 = c') (h4 : a' * v.1 + b' * v.2 = c') {q : ℝ × ℝ}
    (hq : a * q.1 + b * q.2 = c) : a' * q.1 + b' * q.2 = c' := by
  have hd : a * b' - a' * b = 0 := by
    by_contra hd
    apply huv
    ext
    · have : (a * b' - a' * b) * (u.1 - v.1) = 0 := by
        linear_combination b' * (h1 - h2) - b * (h3 - h4)
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd)
    · have : (a * b' - a' * b) * (u.2 - v.2) = 0 := by
        linear_combination a * (h3 - h4) - a' * (h1 - h2)
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd)
  have ha : a * (a' * q.1 + b' * q.2 - c') = 0 := by
    linear_combination a' * (hq - h1) + (q.2 - u.2) * hd + a * h3
  have hb : b * (a' * q.1 + b' * q.2 - c') = 0 := by
    linear_combination b' * (hq - h1) - (q.1 - u.1) * hd + b * h3
  rcases mul_eq_zero.mp ha with ha | ha
  · rcases mul_eq_zero.mp hb with hb | hb
    · exact absurd (by rw [ha, hb]) h0
    · linarith
  · linarith

lemma pair_le {i j : ℕ} (h1 : 651 ≤ j) (h2 : j < i) (h3 : i < 676) :
    ((Finset.range 676).filter (fun k => col i j k = true)).card ≤ 26 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (h1.trans h2.le)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have h := chkPair_all i (by omega) j (by omega)
  rw [chkPair] at h
  rw [card_cnt]
  exact Nat.le_of_ble_eq_true h

lemma on_le {l : Set (ℝ × ℝ)} (hl : IsLine l) : (on l).card ≤ 26 := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  by_contra hc
  push Not at hc
  have mem : ∀ {i}, i ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c} →
      i < 676 ∧ a * (P i).1 + b * (P i).2 = c := fun hi => mem_on.mp hi
  -- at most one of the last 25 points
  have pair : ∀ i ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c},
      ∀ j ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c}, 651 ≤ j → j < i → False := by
    intro i hi j hj h1 h2
    obtain ⟨hi1, hi2⟩ := mem hi
    obtain ⟨hj1, hj2⟩ := mem hj
    have h := pair_le h1 h2 hi1
    refine absurd ((Finset.card_le_card ?_).trans h) (not_le.mpr hc)
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, col_of_line hab hi1 hj1 hk1 hi2 hj2 hk2⟩
  -- at most one point of each block
  have inj : Set.InjOn (fun i => (i - 1) / 25)
      (on {q : ℝ × ℝ | a * q.1 + b * q.2 = c} : Set ℕ) := by
    intro i hi j hj hij
    have hi := Finset.mem_coe.mp hi
    have hj := Finset.mem_coe.mp hj
    replace hij : (i - 1) / 25 = (j - 1) / 25 := hij
    by_contra hne
    obtain ⟨hi1, hi2⟩ := mem hi
    obtain ⟨hj1, hj2⟩ := mem hj
    by_cases h : i < 651
    · have hs : (i - 1) / 25 < 26 := by omega
      have hP : ∀ {i}, i < 651 → P i ∈ line ((i - 1) / 25) := by
        intro i h
        have := chkBlock i h
        exact (mem_on.mp (idx_sub (by omega) (List.mem_toFinset.mpr (List.elem_iff.mp this)))).2
      have h3 := hP h
      have h4 := hP (i := j) (by omega)
      rw [← hij] at h4
      refine absurd ((Finset.card_le_card ?_).trans
        (on_line_le (j := (i - 1) / 25) (by omega))) (not_le.mpr hc)
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem hk
      exact mem_on.mpr ⟨hk1, line_unique hab
        (fun h => hne (P_inj hi1 hj1 h)) hi2 hj2 h3 h4 hk2⟩
    · rcases lt_or_gt_of_ne hne with h' | h'
      · exact pair j hj i hi (by omega) h'
      · exact pair i hi j hj (by omega) h'
  -- so every block has a point
  have im : (on {q : ℝ × ℝ | a * q.1 + b * q.2 = c}).image (fun i => (i - 1) / 25)
      = Finset.range 27 := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      have := (mem hi).1
      simp only [Finset.mem_range]; omega
    · rw [Finset.card_image_of_injOn inj, Finset.card_range]; omega
  have ex : ∀ m < 27, ∃ i ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c}, (i - 1) / 25 = m := by
    intro m hm
    exact Finset.mem_image.mp (by rw [im]; exact Finset.mem_range.mpr hm)
  obtain ⟨q, hq, hq'⟩ := ex 26 (by norm_num)
  obtain ⟨i, hi, hi'⟩ := ex 1 (by norm_num)
  obtain ⟨hq1, hq2⟩ := mem hq
  obtain ⟨hi1, hi2⟩ := mem hi
  have h := chkWit_all (q - 651) (by omega) (i - 26) (by omega)
  simp only [chkWit, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  rw [show 651 + (q - 651) = q by omega, show 26 + (i - 26) = i by omega] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  obtain ⟨k, hk, hk'⟩ := ex (wit (q - 651) (i - 26)) (by omega)
  obtain ⟨hk1, hk2⟩ := mem hk
  have h4 := h3 (k - 1 - 25 * wit (q - 651) (i - 26)) (by omega)
  rw [show 25 * wit (q - 651) (i - 26) + 1 + (k - 1 - 25 * wit (q - 651) (i - 26)) = k by omega,
    col_of_line hab hq1 hi1 hk1 hq2 hi2 hk2] at h4
  exact absurd h4 (by decide)

/-! ### The theorem -/

/-- The set of 676 points. -/
noncomputable def S : Finset (ℝ × ℝ) := (Finset.range 676).image P

lemma P_injOn : Set.InjOn P (Finset.range 676 : Finset ℕ) := by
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
  have hsub : (on l : Set ℕ) ⊆ (Finset.range 676 : Finset ℕ) := by
    intro i hi
    simp only [on, Finset.mem_coe, Finset.mem_filter] at hi
    exact hi.1
  rw [this, (P_injOn.mono hsub).ncard_image, Set.ncard_coe_finset]

/-- There are 676 points in the real plane and 85 distinct lines that contain exactly 26 of the
points each, and no line contains more than 26 of the points. -/
theorem main : ∃ S : Finset (ℝ × ℝ), S.card = 676 ∧
    (∃ L : Finset (Set (ℝ × ℝ)), L.card = 85 ∧
      ∀ l ∈ L, IsLine l ∧ ((S : Set (ℝ × ℝ)) ∩ l).ncard = 26) ∧
    ∀ l, IsLine l → ((S : Set (ℝ × ℝ)) ∩ l).ncard ≤ 26 := by
  classical
  refine ⟨S, ?_, ⟨(Finset.range 85).image line, ?_, ?_⟩, ?_⟩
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

end TwentySix

#print axioms TwentySix.main
