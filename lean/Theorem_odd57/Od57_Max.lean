import Od57_CountB
import Mathlib.Tactic

/-! Points that are not star points: at most `2N/5` chords of each polygon and two tangents of each. -/

open Real

namespace Od57
open RL OddC Od3
variable {s : ℕ}

/-- at most two tangents of the unit circle, one per direction, through a point -/
theorem tan2 (hs : 1 ≤ s) (l : ℝ × ℝ) :
    ((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) l k = 1 ∨ val (10 * s) l k = -1).card ≤ 2 := by
  have hm : 2 ≤ 10 * s := by omega
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 hc)
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb hc
  have nab := sin_diff_ne hm ha.1 hb.1 hab
  have nac := sin_diff_ne hm ha.1 hc.1 hac
  have nbc := sin_diff_ne hm hb.1 hc.1 hbc
  have pa := sin_sq_add_cos_sq (a * u (10 * s))
  have pb := sin_sq_add_cos_sq (b * u (10 * s))
  have pc := sin_sq_add_cos_sq (c * u (10 * s))
  replace ha := ha.2; replace hb := hb.2; replace hc := hc.2
  simp only [val] at ha hb hc
  generalize cos (a * u (10 * s)) = x1 at *
  generalize sin (a * u (10 * s)) = y1 at *
  generalize cos (b * u (10 * s)) = x2 at *
  generalize sin (b * u (10 * s)) = y2 at *
  generalize cos (c * u (10 * s)) = x3 at *
  generalize sin (c * u (10 * s)) = y3 at *
  -- normalise the signs
  have sg : ∀ {x y : ℝ}, (l.1 * x + l.2 * y = 1 ∨ l.1 * x + l.2 * y = -1) →
      ∃ e : ℝ, e ^ 2 = 1 ∧ l.1 * (e * x) + l.2 * (e * y) = 1 := by
    rintro x y (h | h)
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  obtain ⟨e1, q1, f1⟩ := sg ha
  obtain ⟨e2, q2, f2⟩ := sg hb
  obtain ⟨e3, q3, f3⟩ := sg hc
  have h0 : ∀ e : ℝ, e ^ 2 = 1 → e ≠ 0 := by rintro e h rfl; norm_num at h
  -- the cross products of the three unit vectors
  have n12 := mul_ne_zero (mul_ne_zero (h0 _ q1) (h0 _ q2)) nab
  have n13 := mul_ne_zero (mul_ne_zero (h0 _ q1) (h0 _ q3)) nac
  have n23 := mul_ne_zero (mul_ne_zero (h0 _ q2) (h0 _ q3)) nbc
  have r1 : (e1 * x1) ^ 2 + (e1 * y1) ^ 2 = 1 := by rw [mul_pow, mul_pow, q1]; linarith
  have r2 : (e2 * x2) ^ 2 + (e2 * y2) ^ 2 = 1 := by rw [mul_pow, mul_pow, q2]; linarith
  have r3 : (e3 * x3) ^ 2 + (e3 * y3) ^ 2 = 1 := by rw [mul_pow, mul_pow, q3]; linarith
  have n12' : (e1 * y1) * (e2 * x2) - (e1 * x1) * (e2 * y2) ≠ 0 := by convert n12 using 1; ring
  have n13' : (e1 * y1) * (e3 * x3) - (e1 * x1) * (e3 * y3) ≠ 0 := by convert n13 using 1; ring
  have n23' : (e2 * y2) * (e3 * x3) - (e2 * x2) * (e3 * y3) ≠ 0 := by convert n23 using 1; ring
  generalize e1 * x1 = X1 at *
  generalize e1 * y1 = Y1 at *
  generalize e2 * x2 = X2 at *
  generalize e2 * y2 = Y2 at *
  generalize e3 * x3 = X3 at *
  generalize e3 * y3 = Y3 at *
  -- `(X_j - X_1, Y_j - Y_1) = t_j (-l.2, l.1)`
  have hl : l.1 ^ 2 + l.2 ^ 2 ≠ 0 := by
    intro h
    have a1 : l.1 = 0 := by nlinarith [sq_nonneg l.1, sq_nonneg l.2]
    have a2 : l.2 = 0 := by nlinarith [sq_nonneg l.1, sq_nonneg l.2]
    rw [a1, a2] at f1; norm_num at f1
  have par : ∀ X Y : ℝ, l.1 * X + l.2 * Y = 1 → X ^ 2 + Y ^ 2 = 1 → Y1 * X - X1 * Y ≠ 0 →
      (l.1 ^ 2 + l.2 ^ 2) * X = 2 * l.1 - (l.1 ^ 2 + l.2 ^ 2) * X1 ∧
      (l.1 ^ 2 + l.2 ^ 2) * Y = 2 * l.2 - (l.1 ^ 2 + l.2 ^ 2) * Y1 := by
    intro X Y h1 h2 h3
    -- both points have the same distance along the line from the foot of the perpendicular
    have k1 : (l.1 * Y - l.2 * X) ^ 2 = (l.1 * Y1 - l.2 * X1) ^ 2 := by
      have e1 : (l.1 * Y - l.2 * X) ^ 2 = (l.1 ^ 2 + l.2 ^ 2) * (X ^ 2 + Y ^ 2) - (l.1 * X + l.2 * Y) ^ 2 := by ring
      have e2 : (l.1 * Y1 - l.2 * X1) ^ 2 = (l.1 ^ 2 + l.2 ^ 2) * (X1 ^ 2 + Y1 ^ 2) - (l.1 * X1 + l.2 * Y1) ^ 2 := by ring
      rw [e1, e2, h1, h2, f1, r1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 k1 with k | k
    · exfalso; apply h3
      have x0 : (l.1 ^ 2 + l.2 ^ 2) * (X - X1) = 0 := by linear_combination l.1 * h1 - l.1 * f1 - l.2 * k
      have y0 : (l.1 ^ 2 + l.2 ^ 2) * (Y - Y1) = 0 := by linear_combination l.2 * h1 - l.2 * f1 + l.1 * k
      have x1 := sub_eq_zero.1 ((mul_eq_zero.1 x0).resolve_left hl)
      have y1 := sub_eq_zero.1 ((mul_eq_zero.1 y0).resolve_left hl)
      rw [x1, y1]; ring
    · constructor
      · linear_combination l.1 * h1 + l.1 * f1 - l.2 * k
      · linear_combination l.2 * h1 + l.2 * f1 + l.1 * k
  obtain ⟨u2, v2⟩ := par X2 Y2 f2 r2 n12'
  obtain ⟨u3, v3⟩ := par X3 Y3 f3 r3 n13'
  apply n23'
  rw [mul_left_cancel₀ hl (u2.trans u3.symm), mul_left_cancel₀ hl (v2.trans v3.symm)]; ring

theorem S1_sub {k : ℕ} {v : ℝ} (h : v ∈ S1 s k) :
    v ∈ A (10 * s) k ∨ v - cos (k * u (10 * s)) ∈ A (10 * s) k ∨ (v = 1 ∨ v = -1) ∨
      (cos (k * u (10 * s)) - v = 1 ∨ cos (k * u (10 * s)) - v = -1) := by
  have key : v ∈ D (10 * s) k ∨ v ∈ Tn s k := by
    unfold S1 at h
    split_ifs at h
    · exact Or.inl (Finset.mem_of_mem_erase h)
    · simp at h
    · exact Or.inl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    · exact Or.inl h
    · exact Finset.mem_union.1 h
  rcases key with h | h
  · rcases mem_D.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    unfold Tn at h
    rcases Finset.mem_union.1 h with h | h
    · split_ifs at h
      · rcases Finset.mem_insert.1 h with h | h
        · exact Or.inl (Or.inl h)
        · right; left; rw [Finset.mem_singleton.1 h]; ring
      · simp at h
    · split_ifs at h
      · rcases Finset.mem_insert.1 h with h | h
        · exact Or.inl (Or.inr h)
        · right; right; rw [Finset.mem_singleton.1 h]; ring
      · simp at h

theorem cnt_le (hs : 1 ≤ s) (l : ℝ × ℝ) : cnt (10 * s) (S1 s) l ≤
    ((Finset.range (6 * (10 * s))).filter fun k : ℕ =>
      val (10 * s) l k ∈ A (10 * s) k ∨ val (10 * s) l k - cos (k * u (10 * s)) ∈ A (10 * s) k).card + 4 := by
  classical
  have t1 := tan2 hs l
  have t2 := tan2 hs (hP l)
  have : ((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) l k ∈ S1 s k) ⊆
      ((Finset.range (6 * (10 * s))).filter fun k : ℕ =>
        val (10 * s) l k ∈ A (10 * s) k ∨ val (10 * s) l k - cos (k * u (10 * s)) ∈ A (10 * s) k) ∪
      (((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) l k = 1 ∨ val (10 * s) l k = -1) ∪
      ((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) (hP l) k = 1 ∨ val (10 * s) (hP l) k = -1)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    simp only [Finset.mem_union, Finset.mem_filter, val_h]
    have := S1_sub hk.2
    tauto
  have := Finset.card_le_card this
  have h1 := Finset.card_union_le ((Finset.range (6 * (10 * s))).filter fun k : ℕ =>
        val (10 * s) l k ∈ A (10 * s) k ∨ val (10 * s) l k - cos (k * u (10 * s)) ∈ A (10 * s) k)
      (((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) l k = 1 ∨ val (10 * s) l k = -1) ∪
      ((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) (hP l) k = 1 ∨ val (10 * s) (hP l) k = -1))
  have h2 := Finset.card_union_le ((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) l k = 1 ∨ val (10 * s) l k = -1)
      ((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) (hP l) k = 1 ∨ val (10 * s) (hP l) k = -1)
  unfold cnt; omega

theorem max1 (hs : 1 ≤ s) : ∀ l ∉ Od3.Star (10 * s), cnt (10 * s) (S1 s) l ≤ 48 * s + 4 := by
  classical
  have hm2 : 2 ≤ 10 * s := by omega
  have h6 := six_u hm2
  intro l hl
  rw [mem_Star hm2] at hl; push Not at hl
  have a0 : aP (10 * s) 0 = (1, 0) := by simp [aP]
  have b3 : bP (10 * s) (3 * (10 * s)) = (0, 0) := by
    have : ((2 * (3 * (10 * s)) : ℕ) : ℝ) * u (10 * s) = π := by rw [← h6]; push_cast; ring
    simp only [bP]; rw [this]; simp
  have f1 := few hm2 (l := l) (by rw [← b3]; exact (hl (3 * (10 * s)) (by omega)).2) (fun i hi => (hl i hi).1)
  have f2 := few hm2 (l := (l.1 - 1, l.2)) (by
      intro h; apply (hl 0 (by omega)).1; rw [a0]
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by simp; linarith [h.1]) h.2) (by
      intro i hi h; apply (hl i hi).2
      simp only [aP, bP, Prod.mk.injEq] at h ⊢
      exact Prod.ext (by simp only; linarith [h.1]) h.2)
  have e : ∀ k : ℕ, val (10 * s) (l.1 - 1, l.2) k = val (10 * s) l k - cos (k * u (10 * s)) := by
    intro k; simp only [val]; ring
  simp only [e] at f2
  have h := cnt_le hs l
  rw [Finset.filter_or] at h
  have := Finset.card_union_le ((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) l k ∈ A (10 * s) k)
    ((Finset.range (6 * (10 * s))).filter fun k : ℕ => val (10 * s) l k - cos (k * u (10 * s)) ∈ A (10 * s) k)
  omega

/-- the centre of the half-turn -/
noncomputable def Mid : ℝ × ℝ := (1 / 2, 0)

theorem maxM (hs : 1 ≤ s) (h : Mid ∉ Od3.Star (10 * s)) : cnt (10 * s) (S1 s) Mid ≤ 24 * s + 4 := by
  classical
  have hm2 : 2 ≤ 10 * s := by omega
  rw [mem_Star hm2] at h; push Not at h
  have f1 := few hm2 (l := Mid) (by simp [Mid]) (fun i hi => (h i hi).1)
  have h := cnt_le hs Mid
  have e : ∀ k : ℕ, (val (10 * s) Mid k ∈ A (10 * s) k ∨ val (10 * s) Mid k - cos (k * u (10 * s)) ∈ A (10 * s) k) ↔
      val (10 * s) Mid k ∈ A (10 * s) k := by
    intro k
    have : val (10 * s) Mid k - cos (k * u (10 * s)) = -val (10 * s) Mid k := by simp only [val, Mid]; ring
    rw [this, A_neg hm2, or_self]
  simp only [e] at h
  omega

end Od57
#print axioms Od57.max1
#print axioms Od57.maxM
