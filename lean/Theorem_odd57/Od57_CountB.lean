import Od57_CountA
import Mathlib.Tactic

/-! The same count for the second polygon. -/

open Real

namespace Od57
open RL OddC Od3
variable {s : ℕ}

/-! ### The half-turn about `(1/2, 0)`, which exchanges the polygons and keeps every class -/

def hP (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1, -p.2)

theorem val_h (m : ℕ) (p : ℝ × ℝ) (k : ℕ) : val m (hP p) k = cos (k * u m) - val m p k := by
  simp only [val, hP]; ring

theorem D_h {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (v : ℝ) : cos (k * u m) - v ∈ D m k ↔ v ∈ D m k := by
  rw [mem_D, mem_D, show cos (k * u m) - v - cos (k * u m) = -v by ring, A_neg hm,
    ← A_neg hm (x := cos (k * u m) - v), neg_sub]; exact or_comm

theorem pair_h {c e v : ℝ} : c - v ∈ ({e, c - e} : Finset ℝ) ↔ v ∈ ({e, c - e} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (h | h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

theorem S1_h (hs : 1 ≤ s) {k : ℕ} (v : ℝ) : cos (k * u (10 * s)) - v ∈ S1 s k ↔ v ∈ S1 s k := by
  have hD := D_h (m := 10 * s) (by omega) (k := k) v
  unfold S1
  split_ifs with h0 h1 h2 h3
  · subst h0
    rw [Finset.mem_erase, Finset.mem_erase, hD]
    refine and_congr_left fun _ => not_congr ?_
    simp only [Nat.cast_zero, zero_mul, cos_zero]
    constructor <;> intro h <;> linarith
  · simp
  · simp only [Finset.mem_erase, hD, ← and_assoc]
    refine and_congr_left fun _ => ?_
    rw [and_comm]
    refine and_congr (not_congr ?_) (not_congr ?_) <;> constructor <;> intro h <;> linarith
  · exact hD
  · rw [Finset.mem_union, Finset.mem_union, hD]
    refine or_congr_right ?_
    unfold Tn
    split_ifs <;> simp only [Finset.mem_union, pair_h, Finset.notMem_empty]

theorem cnt_h (hs : 1 ≤ s) (p : ℝ × ℝ) : cnt (10 * s) (S1 s) (hP p) = cnt (10 * s) (S1 s) p := by
  classical
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [val_h, S1_h hs]

/-- index of the opposite vertex -/
def op (s i : ℕ) : ℕ := if i < 30 * s then i + 30 * s else i - 30 * s
theorem op_lt {i : ℕ} (hi : i < 60 * s) : op s i < 60 * s := by unfold op; split_ifs <;> omega
theorem op_op {i : ℕ} (hi : i < 60 * s) : op s (op s i) = i := by unfold op; split_ifs <;> omega

theorem b_eq (hs : 1 ≤ s) {j : ℕ} (_hj : j < 60 * s) : bP (10 * s) j = hP (aP (10 * s) (op s j)) := by
  have h6 := six_u (m := 10 * s) (by omega)
  have key : ∀ i j : ℕ, i = j + 30 * s → cos ((2 * i : ℕ) * u (10 * s)) = -cos ((2 * j : ℕ) * u (10 * s)) ∧
      sin ((2 * i : ℕ) * u (10 * s)) = -sin ((2 * j : ℕ) * u (10 * s)) := by
    rintro i j rfl
    have : ((2 * (j + 30 * s) : ℕ) : ℝ) * u (10 * s) = (2 * j : ℕ) * u (10 * s) + π := by
      rw [← h6]; push_cast; ring
    rw [this, cos_add_pi, sin_add_pi]; exact ⟨rfl, rfl⟩
  unfold op
  split_ifs with h
  · obtain ⟨a, b⟩ := key (j + 30 * s) j rfl
    simp only [bP, hP, aP]; rw [a, b]; simp
  · obtain ⟨a, b⟩ := key j (j - 30 * s) (by omega)
    simp only [bP, hP, aP]; rw [a, b]; simp; ring

theorem count_b (hs : 1 ≤ s) {j : ℕ} (hj : j < 60 * s) :
    cnt (10 * s) (S1 s) (bP (10 * s) j) = if WW s (op s j) then 60 * s - 4 else 60 * s - 3 := by
  rw [b_eq hs hj, cnt_h hs, count_a hs (op_lt hj)]

end Od57
