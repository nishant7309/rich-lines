import Od57_Gal
import Od3_Final
import Mathlib.Tactic

/-! `m = 10 s`, `u = π / (60 s)`. The kept offsets `S1` in every class and the count at the star points.
In each odd class one chord of each polygon is deleted (`gi` is one end of the chord of the first polygon;
only four classes differ from the chord of two neighbours); in the even classes tangents are added. -/

open Real

namespace Od57
open RL OddC Od3
variable {s : ℕ}

def gi (s k : ℕ) : ℕ :=
  if k = 50 * s + 1 then 0 else if k = 10 * s - 1 then 6 * s else if k = 54 * s + 1 then 54 * s
  else if k = 48 * s - 1 then 48 * s else if k < 30 * s then (k - 1) / 2 + 30 * s else (k - 1) / 2
/-- vertices whose tangent is added -/
def UU (s i : ℕ) : Prop :=
  (15 * s < i ∧ i < 45 * s ∧ i ≠ 25 * s ∧ i ≠ 30 * s ∧ i ≠ 35 * s) ∨ i = 6 * s ∨ i = 48 * s ∨ i = 54 * s
/-- vertices `a_i` that are joined to `b_{i+30s}` -/
def WW (s i : ℕ) : Prop :=
  (15 * s ≤ i ∧ i ≤ 45 * s ∧ i ≠ 30 * s ∧ i ≠ 30 * s - 1 ∧ i ≠ 30 * s + 1 ∧ i ≠ 25 * s + 1 ∧
    i ≠ 35 * s - 1 ∧ i ≠ 27 * s ∧ i ≠ 27 * s + 1 ∧ i ≠ 24 * s - 1 ∧ i ≠ 24 * s) ∨
  i = 1 ∨ i = 4 * s - 1 ∨ i = 50 * s + 1 ∨ i = 60 * s - 1
instance (s i : ℕ) : Decidable (UU s i) := by unfold UU; infer_instance
instance (s i : ℕ) : Decidable (WW s i) := by unfold WW; infer_instance

noncomputable def del (s k : ℕ) : ℝ := cos ((2 * gi s k - k : ℤ) * u (10 * s))
noncomputable def Tn (s k : ℕ) : Finset ℝ :=
  (if UU s (k / 2) then {1, cos (k * u (10 * s)) - 1} else ∅) ∪
  (if UU s (k / 2 + 30 * s) then {-1, cos (k * u (10 * s)) - -1} else ∅)
noncomputable def S1 (s k : ℕ) : Finset ℝ :=
  if k = 0 then (D (10 * s) k).erase (1 / 2)
  else if k = 1 ∨ k = 60 * s - 1 then ∅
  else if k % 2 = 1 then ((D (10 * s) k).erase (del s k)).erase (cos (k * u (10 * s)) - del s k)
  else if k = 30 * s then D (10 * s) k
  else D (10 * s) k ∪ Tn s k

theorem halfval (hs : 1 ≤ s) {z : ℤ} (h1 : -(120 * s) < z) (h2 : z < 120 * s)
    (h : cos (z * u (10 * s)) = 1 / 2) : z = 20 * s ∨ z = -(20 * s) ∨ z = 100 * s ∨ z = -(100 * s) := by
  rw [← cos_two_m (m := 10 * s) (by omega)] at h
  have := ceq (m := 10 * s) (by omega) (z := z) (w := (2 * (10 * s) : ℕ)) (by omega) (by omega) (by omega)
    (by omega) (by rw [h]; simp)
  omega

theorem in_D (hs : 1 ≤ s) {i k : ℕ} (hi : i < 60 * s) (hk : k < 60 * s) :
    val (10 * s) (aP (10 * s) i) k ∈ D (10 * s) k ↔
      (2 * i ≠ k ∧ 2 * i ≠ k + 60 * s) ∨ (i = 0 ∧ k = 0) ∨ (i = 10 * s ∧ k = 20 * s) ∨
        (i = 50 * s ∧ k = 40 * s) := by
  have hm : 2 ≤ 10 * s := by omega
  rw [val_a]
  constructor
  · intro h
    by_cases h1 : 2 * i = k
    · right
      have e : cos ((2 * i - k : ℤ) * u (10 * s)) = 1 := by
        rw [show (2 * i - k : ℤ) = 0 by omega]; simp
      rw [e] at h
      rcases mem_D.1 h with h | h
      · exact absurd (A_lt hm h).2 (lt_irrefl _)
      · have hl := (A_lt hm h).2
        obtain ⟨j, hj, e⟩ := mem_A.1 h
        rcases lem5 hm (a := k) (b := j) (by rw [e]; ring) with h | h | h
        · linarith
        · rw [← cos_two_m hm] at h
          have := inj' hm (by omega) (by omega) h; omega
        · have := inj' hm (i := k) (j := 0) (by omega) (by omega) (by rw [h]; simp); omega
    by_cases h2 : 2 * i = k + 60 * s
    · right
      have e : cos ((2 * i - k : ℤ) * u (10 * s)) = -1 := by
        rw [show (2 * i - k : ℤ) = (6 * (10 * s) : ℕ) by omega, ← c6 hm]; simp
      rw [e] at h
      rcases mem_D.1 h with h | h
      · exact absurd (A_lt hm h).1 (lt_irrefl _)
      · have hl := (A_lt hm h).1
        obtain ⟨j, hj, e⟩ := mem_A.1 h
        have t1 := cos_neg' hm (by omega : k + (6 * (10 * s) - k) = 6 * (10 * s))
        have t2 := cos_neg' hm (by omega : j + (6 * (10 * s) - j) = 6 * (10 * s))
        rcases lem5 hm (a := 6 * (10 * s) - k) (b := 6 * (10 * s) - j) (by rw [← t1, ← t2, e]; ring)
          with h | h | h
        · linarith
        · rw [← cos_two_m hm] at h
          have := inj' hm (by omega) (by omega) h; omega
        · have := inj' hm (i := 6 * (10 * s) - k) (j := 0) (by omega) (by omega) (by rw [h]; simp); omega
    exact Or.inl ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mem_D.2 (Or.inl (mA hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    · refine mem_D.2 (Or.inr (mem_A.2 ⟨3 * (10 * s), by omega, ?_⟩))
      rw [c3 hm]; simp
    · refine mem_D.2 (Or.inr (mem_A.2 ⟨2 * (10 * s), by omega, ?_⟩))
      rw [show (2 * ((10 * s : ℕ) : ℤ) - (20 * s : ℕ) : ℤ) = 0 by push_cast; ring,
        show 20 * s = 2 * (10 * s) by ring, cos_two_m hm]; simp; norm_num
    · refine mem_D.2 (Or.inr (mem_A.2 ⟨4 * (10 * s), by omega, ?_⟩))
      rw [show (2 * ((50 * s : ℕ) : ℤ) - (40 * s : ℕ) : ℤ) = (6 * (10 * s) : ℕ) by push_cast; ring, Int.cast_natCast,
        c6 hm, show 40 * s = 4 * (10 * s) by ring, c4 hm]; norm_num

/-- the chord with end `gi` in class `k` -/
theorem gi_spec (hs : 1 ≤ s) {k : ℕ} (hk : k < 60 * s) (h1 : k % 2 = 1) (_h2 : k ≠ 1) :
    (k = 50 * s + 1 ∧ gi s k = 0) ∨ (k = 10 * s - 1 ∧ gi s k = 6 * s) ∨ (k = 54 * s + 1 ∧ gi s k = 54 * s) ∨
    (k = 48 * s - 1 ∧ gi s k = 48 * s) ∨
    (k ≠ 50 * s + 1 ∧ k ≠ 10 * s - 1 ∧ k ≠ 54 * s + 1 ∧ k ≠ 48 * s - 1 ∧
      ((k < 30 * s ∧ 2 * gi s k + 1 = k + 60 * s) ∨ (30 * s < k ∧ 2 * gi s k + 1 = k))) := by
  unfold gi; split_ifs <;> omega

theorem sep (hs : 1 ≤ s) {k : ℕ} (hk : k < 60 * s) (h1 : k % 2 = 1) (h2 : k ≠ 1) {z : ℤ} (hz : z % 2 = 1) :
    cos (z * u (10 * s)) ≠ cos (k * u (10 * s)) - del s k := by
  intro h
  have hg := gi_spec hs hk h1 h2
  rcases lem4 (m := 10 * s) (by omega) (by omega) (a := z) (b := 2 * gi s k - k) (c := k) hz (by omega)
    (by omega) (by rw [h]; unfold del; push_cast; ring) with h | h
  · have := halfval hs (by omega) (by omega) h; omega
  · have := halfval hs (by omega) (by omega) h; omega

def Good (s i k : ℕ) : Prop :=
  k ≠ 1 ∧ k ≠ 60 * s - 1 ∧ (k = 0 → i ≠ 10 * s ∧ i ≠ 50 * s) ∧
  (k % 2 = 1 → i ≠ gi s k ∧ i + gi s k ≠ k ∧ i + gi s k ≠ k + 60 * s) ∧
  (2 * i = k ∨ 2 * i = k + 60 * s → i = 0 ∨ i = 10 * s ∨ i = 50 * s ∨ UU s i)

theorem mem_Tn (hs : 1 ≤ s) {k : ℕ} (h0 : k ≠ 0) (hk : k < 60 * s) (h3 : k ≠ 30 * s) :
    ∀ e : ℝ, (e = 1 ∨ e = -1) → (e ∈ Tn s k ↔ (e = 1 ∧ UU s (k / 2)) ∨ (e = -1 ∧ UU s (k / 2 + 30 * s))) := by
  have hm : 2 ≤ 10 * s := by omega
  intro e he
  have c0 : cos (k * u (10 * s)) ≠ 0 := by
    intro h; rw [← c3 hm] at h; have := inj' hm (by omega) (by omega) h; omega
  have c1 := cos_lt_one hm (by omega : 0 < k) (by omega)
  have c2 := neg_one_lt_cos hm (by omega : 0 < k) (by omega)
  unfold Tn
  have x1 : (1 : ℝ) ≠ cos (k * u (10 * s)) - 1 := by intro h; linarith
  have x2 : (1 : ℝ) ≠ cos (k * u (10 * s)) - -1 := by intro h; apply c0; linarith
  have x3 : (-1 : ℝ) ≠ cos (k * u (10 * s)) - 1 := by intro h; apply c0; linarith
  have x4 : (-1 : ℝ) ≠ cos (k * u (10 * s)) - -1 := by intro h; linarith
  have x5 : (1 : ℝ) ≠ -1 := by norm_num
  by_cases g1 : UU s (k / 2) <;> by_cases g2 : UU s (k / 2 + 30 * s) <;> rcases he with rfl | rfl <;>
    simp only [g1, g2, if_true, if_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, x1, x2, x3, x4, x5, x5.symm] <;> simp

set_option maxHeartbeats 1000000 in
theorem in_S1 (hs : 1 ≤ s) {i k : ℕ} (hi : i < 60 * s) (hk : k < 60 * s) :
    val (10 * s) (aP (10 * s) i) k ∈ S1 s k ↔ Good s i k := by
  have hm : 2 ≤ 10 * s := by omega
  have hD := in_D hs hi hk
  unfold S1 Good
  by_cases h0 : k = 0
  · subst h0
    rw [if_pos rfl, Finset.mem_erase, hD, val_a]
    have : cos ((2 * i - (0 : ℕ) : ℤ) * u (10 * s)) = 1 / 2 ↔ i = 10 * s ∨ i = 50 * s := by
      constructor
      · intro h
        have := halfval hs (by omega) (by omega) h; omega
      · rintro (rfl | rfl)
        · rw [← cos_two_m hm]; congr 1
        · rw [← cos_two_m hm, ← cos_two_pi_sub, ← six_u hm]; congr 1; push_cast; ring
    rw [ne_eq, this]; unfold UU; omega
  rw [if_neg h0]
  by_cases h1 : k = 1 ∨ k = 60 * s - 1
  · rw [if_pos h1]; exact iff_of_false (by simp) (by omega)
  rw [if_neg h1]
  by_cases ho : k % 2 = 1
  · rw [if_pos ho, Finset.mem_erase, Finset.mem_erase, hD, val_a]
    have hg := gi_spec hs hk ho (by omega)
    have t : cos ((2 * i - k : ℤ) * u (10 * s)) = del s k ↔
        i = gi s k ∨ i + gi s k = k ∨ i + gi s k = k + 60 * s := by
      unfold del
      constructor
      · intro h
        have := ceq hm (z := 2 * i - k) (w := 2 * gi s k - k) (by omega) (by omega) (by omega) (by omega) h
        omega
      · rintro (h | h | h)
        · rw [← h]
        · rw [← cos_neg]; congr 1
          have : (i : ℝ) + gi s k = k := by exact_mod_cast h
          push_cast; linear_combination (-2 * u (10 * s)) * this
        · rw [← cos_two_pi_sub, ← six_u hm]; congr 1
          have : (i : ℝ) + gi s k = k + 60 * s := by exact_mod_cast h
          push_cast; linear_combination (-2 * u (10 * s)) * this
    rw [ne_eq, ne_eq, t, and_iff_right (sep hs hk ho (by omega) (by omega))]
    clear t hD hg; omega
  rw [if_neg ho]
  by_cases h3 : k = 30 * s
  · rw [if_pos h3, hD]; unfold UU; omega
  rw [if_neg h3, Finset.mem_union, hD]
  have hv := mem_Tn hs h0 (by omega : k < 60 * s) h3
  by_cases a1 : 2 * i = k
  · have e : val (10 * s) (aP (10 * s) i) k = 1 := by
      rw [val_a, show (2 * i - k : ℤ) = 0 by omega]; simp
    rw [e, hv 1 (Or.inl rfl), show k / 2 = i by omega]
    have : (1 : ℝ) ≠ -1 := by norm_num
    simp only [this, false_and, or_false, true_and]
    by_cases g : UU s i <;> simp only [g] <;> simp <;> omega
  by_cases a2 : 2 * i = k + 60 * s
  · have e : val (10 * s) (aP (10 * s) i) k = -1 := by
      rw [val_a, show (2 * i - k : ℤ) = (6 * (10 * s) : ℕ) by omega, ← c6 hm]; simp
    rw [e, hv _ (Or.inr rfl), show k / 2 + 30 * s = i by omega]
    have : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [this, false_and, false_or, true_and]
    by_cases g : UU s i <;> simp only [g] <;> simp <;> omega
  · exact iff_of_true (Or.inl (Or.inl ⟨a1, a2⟩)) (by omega)


/-! ### Counting -/

theorem four {m x y z w : ℕ} (P : ℕ → Prop) [DecidablePred P] (hx : x < 6 * m) (hy : y < 6 * m)
    (hz : z < 6 * m) (hw : w < 6 * m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxw : x ≠ w) (hyw : y ≠ w)
    (hzw : z ≠ w) (h : ∀ k < 6 * m, P k ↔ k ≠ x ∧ k ≠ y ∧ k ≠ z ∧ k ≠ w) :
    ((Finset.range (6 * m)).filter P).card = 6 * m - 4 := by
  have : (Finset.range (6 * m)).filter P = Finset.range (6 * m) \ {x, y, z, w} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine and_congr_right fun hk => ?_
    rw [h k hk]; tauto
  rw [this, Finset.card_sdiff_of_subset, Finset.card_range]
  · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]), Finset.card_insert_of_notMem (by simp [hyz, hyw]),
      Finset.card_pair hzw]
  · intro k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega

theorem cnt3 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (hW : ¬ WW s i) (x : ℕ) (h1 : x < 60 * s) (h2 : x ≠ 1)
    (h3 : x ≠ 60 * s - 1) (h : ∀ k < 60 * s, Good s i k ↔ k ≠ 1 ∧ k ≠ 60 * s - 1 ∧ k ≠ x) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  classical
  rw [if_neg hW]
  unfold cnt
  rw [three (x := 1) (y := 60 * s - 1) (z := x) _ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun k hk => by rw [in_S1 hs hi (by omega)]; exact h k (by omega))]
  omega

theorem cnt4 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (hW : WW s i) (x y : ℕ) (h1 : x < 60 * s) (h2 : x ≠ 1)
    (h3 : x ≠ 60 * s - 1) (g1 : y < 60 * s) (g2 : y ≠ 1) (g3 : y ≠ 60 * s - 1) (hxy : x ≠ y)
    (h : ∀ k < 60 * s, Good s i k ↔ k ≠ 1 ∧ k ≠ 60 * s - 1 ∧ k ≠ x ∧ k ≠ y) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  classical
  rw [if_pos hW]
  unfold cnt
  rw [four (x := 1) (y := 60 * s - 1) (z := x) (w := y) _ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun k hk => by rw [in_S1 hs hi (by omega)]; exact h k (by omega))]
  omega

end Od57
