import Ev26_Set
import Mathlib.Tactic

/-! Which classes a star point misses. -/

open Real

namespace Ev26
open RL Od3 OddC
variable {m s : ℕ}

theorem val_b (i k : ℕ) : val m (bP m i) k = cos (k * u m) + cos ((2 * i - k : ℤ) * u m) := by
  push_cast; rw [sub_mul, cos_sub]; simp only [val, bP]; push_cast; ring

/-- equal cosines, the second index in `[0, 6m]` -/
theorem ci (hm : 2 ≤ m) {z : ℤ} {j : ℕ} (h1 : -(12 * m) < z) (h2 : z < 12 * m) (hj : j ≤ 6 * m) :
    cos (z * u m) = cos (j * u m) ↔ z = j ∨ z = -j ∨ z = 12 * m - j ∨ z = j - 12 * m := by
  obtain ⟨i, hi, e, c⟩ := fold hm h1 h2
  constructor
  · intro h; have := inj' hm hi hj (by rw [← e, h]); omega
  · intro h
    rw [e]; congr 2; have : i = j := by omega
    exact_mod_cast this

/-- a vertex of the first polygon and the reflected offset -/
theorem a_refl (hm : 2 ≤ m) {i k : ℕ} (hi : i < 6 * m) (hk : k < 6 * m) :
    val m (aP m i) k = -cos (k * u m) ↔ i = 3 * m ∨ i + 3 * m = k ∨ i = k + 3 * m := by
  rw [val_a, cos_neg' hm (by omega : k + (6 * m - k) = 6 * m), ci hm (by omega) (by omega) (by omega)]
  omega

/-- no vertex of the second polygon has the reflected offset -/
theorem b_refl (hm : 2 ≤ m) (hodd : m % 2 = 1) {i k : ℕ} (hi : i < 6 * m) (hk : k < 6 * m)
    (h2 : k ≠ 2 * m) (h3 : k ≠ 3 * m) (h4 : k ≠ 4 * m) : val m (bP m i) k ≠ -cos (k * u m) := by
  intro h
  rw [val_b] at h
  obtain ⟨j, hj, e, c⟩ := fold hm (z := 2 * i - k) (by omega) (by omega)
  rw [e] at h
  rcases no_refl hm hodd (j := j) (k := k) (by omega) (by linarith) with h0 | h0
  · rw [← c3 hm] at h0; have := inj' hm (by omega) (by omega) h0; omega
  · have : (cos (k * u m) - 1 / 2) * (cos (k * u m) + 1 / 2) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 this with h' | h'
    · have := inj' hm (i := k) (j := 2 * m) (by omega) (by omega) (by rw [cos_two_m hm]; linarith); omega
    · have := inj' hm (i := k) (j := 4 * m) (by omega) (by omega) (by rw [c4 hm]; linarith); omega

theorem D_a (hm : 2 ≤ m) (hodd : m % 2 = 1) {i k : ℕ} (hi : i < 6 * m) (hk : k < 6 * m)
    (h2 : k ≠ 2 * m) (h4 : k ≠ 4 * m) : val m (aP m i) k ∈ D m k ↔ 2 * i ≠ k ∧ 2 * i ≠ k + 6 * m := by
  rw [in_D hm hodd hi hk]; omega

theorem D_b (hm : 2 ≤ m) (hodd : m % 2 = 1) {j k : ℕ} (hj : j < 6 * m) (hk : k < 6 * m) (h0 : k ≠ 0)
    (h2 : k ≠ 2 * m) (h4 : k ≠ 4 * m) : val m (bP m j) k ∈ D m k ↔ 2 * j ≠ k ∧ 2 * j ≠ k + 6 * m := by
  have h6 := six_u hm
  obtain ⟨i, hi, hij, e⟩ : ∃ i < 6 * m, (i + j = 3 * m ∨ i + j = 9 * m) ∧ bP m j = sP (aP m i) := by
    by_cases h : j ≤ 3 * m
    · refine ⟨3 * m - j, by omega, by omega, ?_⟩
      have e : ((2 * (3 * m - j) : ℕ) : ℝ) * u m = π - (2 * j : ℕ) * u m := by
        rw [← h6]; push_cast [Nat.cast_sub h]; ring
      simp only [bP, sP, aP]; rw [e, cos_pi_sub, sin_pi_sub, sub_neg_eq_add]
    · refine ⟨9 * m - j, by omega, by omega, ?_⟩
      have e : ((2 * (9 * m - j) : ℕ) : ℝ) * u m = π - (2 * j : ℕ) * u m + 2 * π := by
        rw [← h6]; push_cast [Nat.cast_sub (by omega : j ≤ 9 * m)]; ring
      simp only [bP, sP, aP]; rw [e, cos_add_two_pi, sin_add_two_pi, cos_pi_sub, sin_pi_sub, sub_neg_eq_add]
  have hv := val_s hm (aP m i) (k := 6 * m - k) (by omega)
  have hD := D_symm hm (k := 6 * m - k) (by omega) (val m (aP m i) (6 * m - k))
  rw [← hv, show 6 * m - (6 * m - k) = k by omega, ← e] at hD
  rw [hD, in_D hm hodd hi (by omega)]; omega

/-! ### The first polygon -/

/-- indices repaired in class `0` -/
def Wc (s i : ℕ) : Prop := i ≠ 0 ∧ i ≠ 3 * s ∧ i ≠ 6 * s ∧ i ≠ 9 * s ∧ i ≠ 12 * s ∧ i ≠ 15 * s ∧
  i ≠ 18 * s ∧ i ≠ 21 * s ∧ i ≠ 24 * s ∧ i ≠ 27 * s ∧ i ≠ 5 * s ∧ i ≠ 10 * s ∧ i ≠ 20 * s ∧ i ≠ 25 * s ∧
  i ≠ 1 ∧ i ≠ 10 * s + 1 ∧ i + 1 ≠ 30 * s ∧ i + 1 ≠ 20 * s

theorem a0 (hs : 3 ≤ s) (hm : m = 5 * s) {i : ℕ} (hi : i < 6 * m) :
    val m (aP m i) 0 ∈ S0 m s 0 ↔ Wc s i := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_pos rfl, Finset.mem_insert, Finset.mem_image, val_a]
  have h1 : cos ((2 * i - (0 : ℕ) : ℤ) * u m) ≠ 1 + cos ((2 : ℕ) * u m) := by
    have := cos_le_one ((2 * i - (0 : ℕ) : ℤ) * u m); have := miss4 (m := m) (by omega); intro h; linarith
  rw [or_iff_right h1]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [mem_W0] at hj
    rw [eq_comm, ci hm2 (by omega) (by omega) (by omega)] at h
    unfold Wc
    have : i = j ∨ i + j = 30 * s := by omega
    obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ := hj
    clear h h1
    rcases this with rfl | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro h
    obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, j15, j16, j17⟩ := h
    by_cases hl : i < 15 * s
    · refine ⟨i, mem_W0.2 ⟨hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      any_goals omega
      push_cast; ring_nf
    · refine ⟨30 * s - i, mem_W0.2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      any_goals omega
      rw [eq_comm, ci hm2 (by omega) (by omega) (by omega)]; omega

theorem a2 (hm3 : 3 ≤ m) {i : ℕ} (hi : i < 6 * m) :
    val m (aP m i) (2 * m) ∈ S0 m s (2 * m) ↔ i = 2 * m + 1 ∨ i + 1 = 6 * m := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_neg (by omega), if_pos rfl, Finset.mem_singleton, val_a, ci hm2 (by omega) (by omega) (by omega)]
  omega

theorem s4 (hm : 2 ≤ m) (x : ℝ) : x ∉ S0 m s (4 * m) := by
  rw [S0, if_neg (by omega), if_neg (by omega), if_pos rfl]; simp

theorem a3 (hm : 2 ≤ m) (hodd : m % 2 = 1) {i : ℕ} (hi : i < 6 * m) :
    val m (aP m i) (3 * m) ∈ S0 m s (3 * m) := by
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, D_a hm hodd hi (by omega) (by omega) (by omega)]
  omega

theorem aT (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {i : ℕ} (hi : i < 6 * m) :
    val m (aP m i) (m - 1) ∈ S0 m s (m - 1) ↔ 2 * i ≠ m - 1 ∧ 2 * i ≠ m - 1 + 6 * m := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, Finset.mem_erase,
    D_a hm2 hodd hi (by omega) (by omega) (by omega), and_iff_right]
  have := miss3 (m := m) (by omega)
  rw [val_a]
  have := cos_le_one ((2 * i - (m - 1 : ℕ) : ℤ) * u m)
  intro h; linarith

theorem a1 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {i : ℕ} (hi : i < 6 * m) :
    val m (aP m i) m ∈ S0 m s m ↔ i ≠ 3 * m ∧ i ≠ 4 * m ∧ i ≠ m ∧ i ≠ 0 ∧ i ≠ 2 * m ∧ i ≠ 5 * m := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
    Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, D_a hm2 hodd hi (by omega) (by omega) (by omega),
    ne_eq, ne_eq, ne_eq, a_refl hm2 hi (by omega), val_a, ci hm2 (by omega) (by omega) (by omega), ← c3 hm2,
    ci hm2 (by omega) (by omega) (by omega)]
  omega

theorem a5 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {i : ℕ} (hi : i < 6 * m) :
    val m (aP m i) (5 * m) ∈ S0 m s (5 * m) ↔ i ≠ 3 * m ∧ i ≠ 2 * m := by
  have hm2 : 2 ≤ m := by omega
  have t := neg_one_le_cos ((2 * i - (5 * m : ℕ) : ℤ) * u m)
  have t1 := miss2 (m := m) (by omega)
  have t2 := miss2' (m := m) (by omega)
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, D_a hm2 hodd hi (by omega) (by omega) (by omega),
    ne_eq, ne_eq, ne_eq, a_refl hm2 hi (by omega), val_a, and_iff_right (by intro h; linarith),
    and_iff_right (by intro h; linarith)]
  omega

theorem aF (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {i k : ℕ} (hi : i < 6 * m) (hk : Fc s k) :
    val m (aP m i) k ∈ S0 m s k ↔ i ≠ 3 * m ∧ i + 3 * m ≠ k ∧ i ≠ k + 3 * m := by
  have hm2 : 2 ≤ m := by omega
  have hk' := hk; unfold Fc at hk'
  have e1 : val m (aP m i) k = 1 ↔ 2 * i = k := by
    rw [val_a, show (1 : ℝ) = cos ((0 : ℕ) * u m) by simp, ci hm2 (by omega) (by omega) (by omega)]; omega
  have e2 : val m (aP m i) k = -1 ↔ 2 * i = k + 6 * m := by
    rw [val_a, ← c6 hm2, ci hm2 (by omega) (by omega) (by omega)]; omega
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos hk, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, e1, e2,
    D_a hm2 hodd hi (by omega) (by omega) (by omega), ne_eq, a_refl hm2 hi (by omega)]
  clear e1 e2 hk
  omega

theorem aG (hm : 2 ≤ m) (hodd : m % 2 = 1) {i k : ℕ} (hi : i < 6 * m) (hk : k < 6 * m) (k0 : k ≠ 0)
    (k2 : k ≠ 2 * m) (k4 : k ≠ 4 * m) (k3 : k ≠ 3 * m) (kT : k ≠ m - 1) (k1 : k ≠ m) (k5 : k ≠ 5 * m)
    (kF : ¬ Fc s k) :
    val m (aP m i) k ∈ S0 m s k ↔ 2 * i ≠ k ∧ 2 * i ≠ k + 6 * m ∧ i ≠ 3 * m ∧ i + 3 * m ≠ k ∧ i ≠ k + 3 * m := by
  rw [S0, if_neg k0, if_neg k2, if_neg k4, if_neg k3, if_neg kT, if_neg k1, if_neg k5, if_neg kF, Finset.mem_erase,
    D_a hm hodd hi hk k2 k4, ne_eq, a_refl hm hi hk]
  omega

/-! ### The second polygon -/

theorem b0 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) :
    val m (bP m j) 0 ∈ S0 m s 0 ↔ j = 1 ∨ j + 1 = 6 * m := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_pos rfl, Finset.mem_insert, Finset.mem_image, val_b]
  have h1 : cos ((0 : ℕ) * u m) + cos ((2 * j - (0 : ℕ) : ℤ) * u m) = 1 + cos ((2 : ℕ) * u m) ↔ j = 1 ∨ j + 1 = 6 * m := by
    rw [Nat.cast_zero, zero_mul, cos_zero, add_right_inj, ci hm2 (by omega) (by omega) (by omega)]; omega
  rw [h1, or_iff_left]
  rintro ⟨i, hi, h⟩
  rw [mem_W0] at hi
  -- `cos (2i u) + cos ((6m - 2j) u) = 1`
  obtain ⟨l, hl, e, c⟩ := fold hm2 (z := 2 * j - (0 : ℕ)) (by omega) (by omega)
  rw [e, cos_refl hm2 (by omega : l + (6 * m - l) = 6 * m)] at h
  have := sum_one hm2 hodd (a := i) (b := 3 * m - l / 2) (by
    rw [show (i : ℝ) * (2 * u m) = (2 * i : ℕ) * u m by push_cast; ring,
      show ((3 * m - l / 2 : ℕ) : ℝ) * (2 * u m) = (6 * m - l : ℕ) * u m by
        rw [show 6 * m - l = 2 * (3 * m - l / 2) by omega]; push_cast; ring, h]
    simp)
  rw [← cos_two_m hm2, show (i : ℝ) * (2 * u m) = (2 * i : ℕ) * u m by push_cast; ring] at this
  have := inj' hm2 (by omega) (by omega) this
  omega

theorem b2 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) :
    val m (bP m j) (2 * m) ∉ S0 m s (2 * m) := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_neg (by omega), if_pos rfl, Finset.mem_singleton, val_b, cos_two_m hm2]
  exact miss1 (by omega) hodd (by omega) (by omega) (by omega)

theorem b3 (hm : 2 ≤ m) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) :
    val m (bP m j) (3 * m) ∈ S0 m s (3 * m) := by
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
    D_b hm hodd hj (by omega) (by omega) (by omega) (by omega)]
  omega

theorem bT (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) :
    val m (bP m j) (m - 1) ∈ S0 m s (m - 1) ↔
      2 * j ≠ m - 1 ∧ 2 * j ≠ m - 1 + 6 * m ∧ j ≠ m ∧ j + 1 ≠ 6 * m := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, Finset.mem_erase,
    D_b hm2 hodd hj (by omega) (by omega) (by omega) (by omega), val_b, ne_eq, add_right_inj,
    ci hm2 (by omega) (by omega) (by omega)]
  omega

theorem b1 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) (j2 : j ≠ 2 * m)
    (j4 : j ≠ 4 * m) : val m (bP m j) m ∈ S0 m s m ↔ j ≠ 5 * m ∧ j ≠ 3 * m := by
  have hm2 : 2 ≤ m := by omega
  have e1 : val m (bP m j) m = cos (m * u m) ↔ cos ((2 * j - m : ℤ) * u m) = cos ((3 * m : ℕ) * u m) := by
    rw [val_b, c3 hm2]; constructor <;> intro h <;> linarith
  have e2 : val m (bP m j) m = 0 ↔ cos ((2 * j - m : ℤ) * u m) = cos ((5 * m : ℕ) * u m) := by
    rw [val_b, c5 hm2]; constructor <;> intro h <;> linarith
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
    Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, D_b hm2 hodd hj (by omega) (by omega) (by omega) (by omega),
    ne_eq, ne_eq, and_iff_right (b_refl hm2 hodd hj (by omega) (by omega) (by omega) (by omega)), e1, e2,
    ci hm2 (by omega) (by omega) (by omega), ci hm2 (by omega) (by omega) (by omega)]
  omega

theorem b5 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) (j2 : j ≠ 2 * m)
    (j4 : j ≠ 4 * m) :
    val m (bP m j) (5 * m) ∈ S0 m s (5 * m) ↔ j ≠ 5 * m ∧ j ≠ 0 ∧ j + 1 ≠ 5 * m ∧ j ≠ 1 := by
  have hm2 : 2 ≤ m := by omega
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, D_b hm2 hodd hj (by omega) (by omega) (by omega) (by omega),
    ne_eq, ne_eq, and_iff_right (b_refl hm2 hodd hj (by omega) (by omega) (by omega) (by omega)), val_b, two_mul (cos _),
    add_right_inj, add_right_inj,
    ci hm2 (by omega) (by omega) (by omega), ci hm2 (by omega) (by omega) (by omega)]
  omega

theorem bF (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j k : ℕ} (hj : j < 6 * m) (hk : Fc s k) :
    val m (bP m j) k ∈ S0 m s k ↔ 2 * j ≠ k ∧ 2 * j ≠ k + 6 * m := by
  have hm2 : 2 ≤ m := by omega
  have hk' := hk; unfold Fc at hk'
  have nh : ∀ i ≤ 3 * m, cos (i * (2 * u m)) = 1 / 2 → i = m := by
    intro i hi h
    rw [← cos_two_m hm2, show (i : ℝ) * (2 * u m) = (2 * i : ℕ) * u m by push_cast; ring] at h
    have := inj' hm2 (by omega) (by omega) h; omega
  have db : ∀ i : ℕ, i % 2 = 0 → ((i / 2 : ℕ) : ℝ) * (2 * u m) = i * u m := by
    intro i hi
    have : (i : ℝ) = 2 * (i / 2 : ℕ) := by exact_mod_cast (by omega : i = 2 * (i / 2))
    rw [this]; push_cast; ring_nf
  obtain ⟨l, hl, e, c⟩ := fold hm2 (z := 2 * j - k) (by omega) (by omega)
  have e1 : val m (bP m j) k ≠ 1 := by
    rw [val_b, e]; intro h
    have := nh (k / 2) (by omega) (sum_one hm2 hodd (b := l / 2) (by rw [db k (by omega), db l (by omega)]; exact h))
    omega
  have e2 : val m (bP m j) k ≠ -1 := by
    rw [val_b, e]; intro h
    have := nh ((6 * m - k) / 2) (by omega) (sum_one hm2 hodd (b := (6 * m - l) / 2) (by
      rw [db (6 * m - k) (by omega), db (6 * m - l) (by omega), ← cos_neg' hm2 (by omega : k + (6 * m - k) = 6 * m),
        ← cos_neg' hm2 (by omega : l + (6 * m - l) = 6 * m)]; linarith))
    omega
  rw [S0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos hk, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, or_iff_right e1, or_iff_right e2,
    D_b hm2 hodd hj (by omega) (by omega) (by omega) (by omega),
    and_iff_right (b_refl hm2 hodd hj (by omega) (by omega) (by omega) (by omega))]

theorem bG (hm : 2 ≤ m) (hodd : m % 2 = 1) {j k : ℕ} (hj : j < 6 * m) (hk : k < 6 * m) (k0 : k ≠ 0)
    (k2 : k ≠ 2 * m) (k4 : k ≠ 4 * m) (k3 : k ≠ 3 * m) (kT : k ≠ m - 1) (k1 : k ≠ m) (k5 : k ≠ 5 * m)
    (kF : ¬ Fc s k) : val m (bP m j) k ∈ S0 m s k ↔ 2 * j ≠ k ∧ 2 * j ≠ k + 6 * m := by
  rw [S0, if_neg k0, if_neg k2, if_neg k4, if_neg k3, if_neg kT, if_neg k1, if_neg k5, if_neg kF, Finset.mem_erase,
    D_b hm hodd hj hk k0 k2 k4, and_iff_right (b_refl hm hodd hj hk k2 k3 k4)]

end Ev26
