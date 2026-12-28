import Od3_Final
import Ev26_Count
import Mathlib.Tactic

/-! The two joins as vectors, and how many points of the set `Pts` with two more points are on a line. -/

open Real Matrix

namespace Ev26
open RL Od3 OddC
variable {m s : ℕ}

/-- the point common to the lines `p`, `q` (dually: the join of the points) -/
def jv (p q : ℝ × ℝ) : Fin 3 → ℝ := ![q.2 - p.2, p.1 - q.1, p.1 * q.2 - p.2 * q.1]

theorem ln_jv (l p q : ℝ × ℝ) : ln l ⬝ᵥ jv p q = 0 ↔
    (l.1 - p.1) * (q.2 - p.2) = (l.2 - p.2) * (q.1 - p.1) := by
  rw [Transfer.dot3]; simp [ln, jv]; constructor <;> intro h <;> linarith

/-- the points `p`, `q` are not on a line of a class -/
def Nd (m : ℕ) (p q : ℝ × ℝ) : Prop := ∀ k : ℕ, val m p k ≠ val m q k

theorem jv_ne {p q : ℝ × ℝ} (h : Nd m p q) : jv p q ≠ 0 := by
  intro e
  have h0 := congrFun e 0; have h1 := congrFun e 1
  simp [jv] at h0 h1
  apply h 0; simp only [val]; rw [sub_eq_zero.1 h0, sub_eq_zero.1 h1]

theorem jv_org {p q : ℝ × ℝ} (h : Nd m p q) (c : ℝ) : org ≠ c • jv p q ∧ jv p q ≠ c • org := by
  constructor <;> intro e
  · have h0 := congrFun e 0; have h1 := congrFun e 1; have h2 := congrFun e 2
    simp only [jv, org, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val] at h0 h1 h2
    have hc : c ≠ 0 := by rintro rfl; norm_num at h2
    have a0 := (mul_eq_zero.1 h0.symm).resolve_left hc
    have a1 := (mul_eq_zero.1 h1.symm).resolve_left hc
    apply h 0; simp only [val]; rw [sub_eq_zero.1 a0, sub_eq_zero.1 a1]
  · have h0 := congrFun e 0; have h1 := congrFun e 1
    simp [jv, org] at h0 h1
    apply h 0; simp only [val]; rw [sub_eq_zero.1 h0, sub_eq_zero.1 h1]

theorem jv_pt {p q : ℝ × ℝ} (h : Nd m p q) (k : ℕ) (x c : ℝ) : pt m k x ≠ c • jv p q ∧ jv p q ≠ c • pt m k x := by
  constructor <;> intro e
  · have h0 := congrFun e 0; have h1 := congrFun e 1
    simp only [jv, pt, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one] at h0 h1
    have hc : c ≠ 0 := by rintro rfl; exact sc_ne _ ⟨by simpa using h0, by simpa using h1⟩
    apply h k; apply mul_left_cancel₀ hc
    simp only [val]; rw [h0, h1]; ring
  · have h0 := congrFun e 0; have h1 := congrFun e 1
    simp only [jv, pt, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one] at h0 h1
    apply h k; simp only [val]
    linear_combination cos (k * u m) * h1 - sin (k * u m) * h0

/-- points of one polygon: if a third vertex is on the join, the join is in a class -/
theorem same_class (hm : 2 ≤ m) {i j : ℕ} (hi : i < 6 * m) (hj : j < 6 * m) :
    ∃ k : ℕ, val m (aP m i) k = val m (aP m j) k ∧ val m (bP m i) k = val m (bP m j) k := by
  refine ⟨i + j, ?_⟩
  have e : val m (aP m i) (i + j) = val m (aP m j) (i + j) := by
    rw [val_a, val_a, show (2 * i - (i + j : ℕ) : ℤ) = -(2 * j - (i + j : ℕ)) by push_cast; ring]
    push_cast; rw [neg_mul, cos_neg]
  refine ⟨e, ?_⟩
  simp only [val, aP, bP] at e ⊢; linarith

theorem third {l p q : ℝ × ℝ} (hd : Nd m p q) (h : ln l ⬝ᵥ jv p q = 0) {k : ℕ} (hk : val m l k = val m p k) : l = p := by
  rw [ln_jv] at h
  have h0 := hd k
  simp only [val] at hk h0
  have hx : (l.1 - p.1) * ((q.1 - p.1) * cos (k * u m) + (q.2 - p.2) * sin (k * u m)) = 0 := by
    linear_combination (q.1 - p.1) * hk + sin (k * u m) * h
  have hy : (l.2 - p.2) * ((q.1 - p.1) * cos (k * u m) + (q.2 - p.2) * sin (k * u m)) = 0 := by
    linear_combination (q.2 - p.2) * hk - cos (k * u m) * h
  have hn : (q.1 - p.1) * cos (k * u m) + (q.2 - p.2) * sin (k * u m) ≠ 0 := by
    intro e; apply h0; linarith
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_right hn))
    (sub_eq_zero.1 ((mul_eq_zero.1 hy).resolve_right hn))

theorem jv_symm (l p q : ℝ × ℝ) : ln l ⬝ᵥ jv p q = 0 ↔ ln l ⬝ᵥ jv q p = 0 := by
  rw [ln_jv, ln_jv]; constructor <;> intro h <;> linarith

/-- A join of a vertex of each polygon that is in no class contains no other vertex. -/
theorem on_join (hm : 2 ≤ m) {i j : ℕ} (hi : i < 6 * m) (hj : j < 6 * m) (hd : Nd m (aP m i) (bP m j))
    {l : ℝ × ℝ} (hl : l ∈ Star m) : ln l ⬝ᵥ jv (aP m i) (bP m j) = 0 ↔ l = aP m i ∨ l = bP m j := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl | rfl⟩ := (mem_Star hm).1 hl
    · obtain ⟨k, hk, -⟩ := same_class hm hg hi
      exact Or.inl (third hd h hk)
    · obtain ⟨k, -, hk⟩ := same_class hm hg hj
      exact Or.inr (third (fun k e => hd k e.symm) ((jv_symm _ _ _).1 h) hk)
  · rintro (rfl | rfl) <;> rw [ln_jv] <;> ring

/-- adding two points -/
theorem ncard_two (P : Finset (Fin 3 → ℝ)) {x y : Fin 3 → ℝ} (hx : x ∉ P) (hy : y ∉ P) (hxy : x ≠ y)
    (v : Fin 3 → ℝ) [Decidable (v ⬝ᵥ x = 0)] [Decidable (v ⬝ᵥ y = 0)] :
    {q | q ∈ insert x (insert y P) ∧ v ⬝ᵥ q = 0}.ncard = {q | q ∈ P ∧ v ⬝ᵥ q = 0}.ncard +
      (if v ⬝ᵥ x = 0 then 1 else 0) + (if v ⬝ᵥ y = 0 then 1 else 0) := by
  classical
  have e : ∀ Q : Finset (Fin 3 → ℝ), {q | q ∈ Q ∧ v ⬝ᵥ q = 0} = ((Q.filter fun q => v ⬝ᵥ q = 0 : Finset _) : Set _) := by
    intro Q; ext q; simp
  rw [e, e, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.filter_insert, Finset.filter_insert]
  have hx' : x ∉ insert y P := by simp [hx, hxy]
  by_cases h1 : v ⬝ᵥ x = 0 <;> by_cases h2 : v ⬝ᵥ y = 0 <;> simp [h1, h2, hx, hy, hxy]

end Ev26
