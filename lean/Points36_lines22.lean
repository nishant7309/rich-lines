import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# 36 points with 22 lines of six (Theorem 1.4, "Thirty-six points, by hand")

There are 36 points of `ℝ × ℝ` and 22 distinct lines with exactly six of the points on each,
and no line contains more than six of the points.

Numbers `u.1 + u.2 φ` of `ℤ[φ]`, `φ` the golden ratio, are pairs of integers. Points are given by
homogeneous coordinates `(X, Y, Z)`, lines `a X + b Y = c Z` by `(a, b, c)`. `rawPts`, `rawLines`
are the points and lines of the paper; `pts`, `lns` are their images under the projective map
`(X, Y, Z) ↦ (X, Y, Y + Z)`, which makes all 36 points finite.
-/

namespace ThirtySix

/-- `(a, b)` stands for `a + b φ`. -/
abbrev Zp := ℤ × ℤ
/-- Homogeneous coordinates. -/
abbrev Tr := Zp × Zp × Zp

def mul (u v : Zp) : Zp := (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)
def add (u v : Zp) : Zp := (u.1 + v.1, u.2 + v.2)
def sub (u v : Zp) : Zp := (u.1 - v.1, u.2 - v.2)
def cross (p q : Tr) : Tr :=
  (sub (mul p.2.1 q.2.2) (mul p.2.2 q.2.1), sub (mul p.2.2 q.1) (mul p.1 q.2.2),
    sub (mul p.1 q.2.1) (mul p.2.1 q.1))
def dot (p q : Tr) : Zp := add (add (mul p.1 q.1) (mul p.2.1 q.2.1)) (mul p.2.2 q.2.2)
/-- The line `l` passes through the point `p`. -/
def on (l p : Tr) : Prop := add (mul l.1 p.1) (mul l.2.1 p.2.1) = mul l.2.2 p.2.2
instance (l p : Tr) : Decidable (on l p) := by unfold on; infer_instance

/-- The 36 points of the paper; the last six are at infinity. -/
def rawPts : List Tr :=
  [((0, 0), (0, 0), (1, 0)) /- O -/,
   ((1, 0), (1, 0), (1, 0)) /- A -/,
   ((1, 0), (2, 0), (1, 0)) /- B -/,
   ((3, 0), (1, 0), (1, 0)) /- C -/,
   ((2, 1), (0, 0), (1, 0)) /- F -/,
   ((0, 1), (1, 0), (1, 0)) /- G -/,
   ((2, 2), (1, 0), (1, 0)) /- H -/,
   ((1, 0), (-1, 1), (1, 0)) /- J -/,
   ((1, 0), (1, 2), (1, 0)) /- K -/,
   ((1, 1), (0, 1), (1, 0)) /- L -/,
   ((2, 0), (1, 1), (1, 0)) /- M -/,
   ((2, 1), (2, 1), (1, 0)) /- N -/,
   ((2, 1), (2, 1), (2, 0)) /- P -/,
   ((2, -1), (0, 1), (1, 0)) /- Q -/,
   ((0, 1), (-2, 1), (1, 0)) /- R -/,
   ((0, -1), (1, 1), (1, 0)) /- S -/,
   ((2, 3), (0, -1), (1, 0)) /- T -/,
   ((3, -1), (0, 0), (1, 0)) /- F' -/,
   ((1, -1), (1, 0), (1, 0)) /- G' -/,
   ((4, -2), (1, 0), (1, 0)) /- H' -/,
   ((1, 0), (0, -1), (1, 0)) /- J' -/,
   ((1, 0), (3, -2), (1, 0)) /- K' -/,
   ((2, -1), (1, -1), (1, 0)) /- L' -/,
   ((2, 0), (2, -1), (1, 0)) /- M' -/,
   ((3, -1), (3, -1), (1, 0)) /- N' -/,
   ((3, -1), (3, -1), (2, 0)) /- P' -/,
   ((1, 1), (1, -1), (1, 0)) /- Q' -/,
   ((1, -1), (-1, -1), (1, 0)) /- R' -/,
   ((-1, 1), (2, -1), (1, 0)) /- S' -/,
   ((5, -3), (-1, 1), (1, 0)) /- T' -/,
   ((1, 0), (2, 0), (0, 0)) /- U -/,
   ((2, 0), (-1, 0), (0, 0)) /- V -/,
   ((1, 0), (0, -1), (0, 0)) /- D -/,
   ((1, 0), (-1, 1), (0, 0)) /- D' -/,
   ((1, 0), (3, -2), (0, 0)) /- W -/,
   ((1, 0), (1, 2), (0, 0)) /- W' -/]

/-- The 22 lines of the paper; the fourth is the line at infinity. -/
def rawLines : List Tr :=
  [((1, 0), (0, 0), (1, 0)),
   ((0, 0), (1, 0), (1, 0)),
   ((1, 0), (-1, 0), (0, 0)),
   ((0, 0), (0, 0), (1, 0)),
   ((1, 0), (-1, 1), (2, 1)),
   ((1, 0), (0, -1), (2, 1)),
   ((1, 0), (0, -1), (1, -2)),
   ((1, 0), (0, -1), (0, 0)),
   ((1, 0), (2, 0), (2, 1)),
   ((2, 0), (-1, 0), (2, 1)),
   ((1, 0), (1, 2), (0, 0)),
   ((1, 0), (1, 2), (2, 1)),
   ((1, 0), (1, 2), (3, 4)),
   ((1, 0), (0, -1), (3, -1)),
   ((1, 0), (-1, 1), (3, -1)),
   ((1, 0), (-1, 1), (-1, 2)),
   ((1, 0), (-1, 1), (0, 0)),
   ((1, 0), (2, 0), (3, -1)),
   ((2, 0), (-1, 0), (3, -1)),
   ((1, 0), (3, -2), (0, 0)),
   ((1, 0), (3, -2), (3, -1)),
   ((1, 0), (3, -2), (7, -4))]

/-- The points after the projective map. -/
def pts : List Tr :=
  [((0, 0), (0, 0), (1, 0)),
   ((1, 0), (1, 0), (2, 0)),
   ((1, 0), (2, 0), (3, 0)),
   ((3, 0), (1, 0), (2, 0)),
   ((2, 1), (0, 0), (1, 0)),
   ((0, 1), (1, 0), (2, 0)),
   ((2, 2), (1, 0), (2, 0)),
   ((1, 0), (-1, 1), (0, 1)),
   ((1, 0), (1, 2), (2, 2)),
   ((1, 1), (0, 1), (1, 1)),
   ((2, 0), (1, 1), (2, 1)),
   ((2, 1), (2, 1), (3, 1)),
   ((2, 1), (2, 1), (4, 1)),
   ((2, -1), (0, 1), (1, 1)),
   ((0, 1), (-2, 1), (-1, 1)),
   ((0, -1), (1, 1), (2, 1)),
   ((2, 3), (0, -1), (1, -1)),
   ((3, -1), (0, 0), (1, 0)),
   ((1, -1), (1, 0), (2, 0)),
   ((4, -2), (1, 0), (2, 0)),
   ((1, 0), (0, -1), (1, -1)),
   ((1, 0), (3, -2), (4, -2)),
   ((2, -1), (1, -1), (2, -1)),
   ((2, 0), (2, -1), (3, -1)),
   ((3, -1), (3, -1), (4, -1)),
   ((3, -1), (3, -1), (5, -1)),
   ((1, 1), (1, -1), (2, -1)),
   ((1, -1), (-1, -1), (0, -1)),
   ((-1, 1), (2, -1), (3, -1)),
   ((5, -3), (-1, 1), (0, 1)),
   ((1, 0), (2, 0), (2, 0)),
   ((2, 0), (-1, 0), (-1, 0)),
   ((1, 0), (0, -1), (0, -1)),
   ((1, 0), (-1, 1), (-1, 1)),
   ((1, 0), (3, -2), (3, -2)),
   ((1, 0), (1, 2), (1, 2))]

/-- The lines after the projective map. -/
def lns : List Tr :=
  [((1, 0), (1, 0), (1, 0)),
   ((0, 0), (2, 0), (1, 0)),
   ((1, 0), (-1, 0), (0, 0)),
   ((0, 0), (1, 0), (1, 0)),
   ((1, 0), (1, 2), (2, 1)),
   ((1, 0), (2, 0), (2, 1)),
   ((1, 0), (1, -3), (1, -2)),
   ((1, 0), (0, -1), (0, 0)),
   ((1, 0), (4, 1), (2, 1)),
   ((2, 0), (1, 1), (2, 1)),
   ((1, 0), (1, 2), (0, 0)),
   ((1, 0), (3, 3), (2, 1)),
   ((1, 0), (4, 6), (3, 4)),
   ((1, 0), (3, -2), (3, -1)),
   ((1, 0), (2, 0), (3, -1)),
   ((1, 0), (-2, 3), (-1, 2)),
   ((1, 0), (-1, 1), (0, 0)),
   ((1, 0), (5, -1), (3, -1)),
   ((2, 0), (2, -1), (3, -1)),
   ((1, 0), (3, -2), (0, 0)),
   ((1, 0), (6, -3), (3, -1)),
   ((1, 0), (10, -6), (7, -4))]

/-! ### Finite checks in `ℤ[φ]`, evaluated by the kernel -/

/-- `pts` is the image of the points of the paper under `(X, Y, Z) ↦ (X, Y, Y + Z)`. -/
theorem pts_eq : pts = rawPts.map fun p => (p.1, p.2.1, add p.2.1 p.2.2) := by decide +kernel
/-- `lns` is the image of the lines of the paper under the same map. -/
theorem lns_eq : lns = rawLines.map fun l => (l.1, add l.2.1 l.2.2, l.2.2) := by decide +kernel
theorem pts_finite : ∀ p ∈ pts, p.2.2 ≠ (0, 0) := by decide +kernel
theorem pts_distinct : ∀ p ∈ pts, ∀ q ∈ pts,
    mul p.1 q.2.2 = mul q.1 p.2.2 → mul p.2.1 q.2.2 = mul q.2.1 p.2.2 → p = q := by
  decide +kernel
theorem pts_card : pts.toFinset.card = 36 := by decide +kernel
theorem lns_card : lns.toFinset.card = 22 := by decide +kernel
theorem lns_proper : ∀ l ∈ lns, l.1 ≠ (0, 0) ∨ l.2.1 ≠ (0, 0) := by decide +kernel
theorem lns_six : ∀ l ∈ lns, (pts.toFinset.filter (on l)).card = 6 := by decide +kernel
theorem lns_distinct : ∀ l ∈ lns, ∀ m ∈ lns, (∀ p ∈ pts, on l p → on m p) → l = m := by
  decide +kernel
/-- At most six of the points are collinear with `p` and any other given point. -/
def Good (p : Tr) : Prop := ∀ q ∈ pts, p ≠ q →
    (pts.filter fun r => dot (cross p q) r = (0, 0)).length ≤ 6
instance (p : Tr) : Decidable (Good p) := by unfold Good; infer_instance

/-! One check for each of the 36 points, to keep the memory use of the kernel small. -/
theorem good0 : Good pts[0] := by decide +kernel
theorem good1 : Good pts[1] := by decide +kernel
theorem good2 : Good pts[2] := by decide +kernel
theorem good3 : Good pts[3] := by decide +kernel
theorem good4 : Good pts[4] := by decide +kernel
theorem good5 : Good pts[5] := by decide +kernel
theorem good6 : Good pts[6] := by decide +kernel
theorem good7 : Good pts[7] := by decide +kernel
theorem good8 : Good pts[8] := by decide +kernel
theorem good9 : Good pts[9] := by decide +kernel
theorem good10 : Good pts[10] := by decide +kernel
theorem good11 : Good pts[11] := by decide +kernel
theorem good12 : Good pts[12] := by decide +kernel
theorem good13 : Good pts[13] := by decide +kernel
theorem good14 : Good pts[14] := by decide +kernel
theorem good15 : Good pts[15] := by decide +kernel
theorem good16 : Good pts[16] := by decide +kernel
theorem good17 : Good pts[17] := by decide +kernel
theorem good18 : Good pts[18] := by decide +kernel
theorem good19 : Good pts[19] := by decide +kernel
theorem good20 : Good pts[20] := by decide +kernel
theorem good21 : Good pts[21] := by decide +kernel
theorem good22 : Good pts[22] := by decide +kernel
theorem good23 : Good pts[23] := by decide +kernel
theorem good24 : Good pts[24] := by decide +kernel
theorem good25 : Good pts[25] := by decide +kernel
theorem good26 : Good pts[26] := by decide +kernel
theorem good27 : Good pts[27] := by decide +kernel
theorem good28 : Good pts[28] := by decide +kernel
theorem good29 : Good pts[29] := by decide +kernel
theorem good30 : Good pts[30] := by decide +kernel
theorem good31 : Good pts[31] := by decide +kernel
theorem good32 : Good pts[32] := by decide +kernel
theorem good33 : Good pts[33] := by decide +kernel
theorem good34 : Good pts[34] := by decide +kernel
theorem good35 : Good pts[35] := by decide +kernel

theorem pairs_six : ∀ p ∈ pts, Good p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have h36 : i < 36 := hi
  interval_cases i
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35

/-! ### The embedding of `ℤ[φ]` in `ℝ` -/

open Real in
/-- The real number `a + b φ`. -/
noncomputable def ev (u : Zp) : ℝ := u.1 + u.2 * goldenRatio

theorem ev_add (u v : Zp) : ev (add u v) = ev u + ev v := by
  simp only [ev, add]; push_cast; ring
theorem ev_sub (u v : Zp) : ev (sub u v) = ev u - ev v := by
  simp only [ev, sub]; push_cast; ring
theorem ev_mul (u v : Zp) : ev (mul u v) = ev u * ev v := by
  simp only [ev, mul]; push_cast
  linear_combination (-(u.2 : ℝ) * v.2) * Real.goldenRatio_sq
theorem ev_zero : ev (0, 0) = 0 := by simp [ev]

theorem ev_eq_zero {u : Zp} (h : ev u = 0) : u = (0, 0) := by
  obtain ⟨a, b⟩ := u
  simp only [ev] at h
  have hb : b = 0 := by
    by_contra hb
    exact ((Real.goldenRatio_irrational.intCast_mul hb).intCast_add a).ne_zero h
  subst hb
  simpa using h

theorem ev_inj {u v : Zp} (h : ev u = ev v) : u = v := by
  have h0 := ev_eq_zero (u := sub u v) (by rw [ev_sub, h, sub_self])
  simp only [sub, Prod.mk.injEq] at h0
  exact Prod.ext (by omega) (by omega)

/-! ### The points and lines in the real plane -/

/-- The affine point with homogeneous coordinates `p`. -/
noncomputable def pt (p : Tr) : ℝ × ℝ := (ev p.1 / ev p.2.2, ev p.2.1 / ev p.2.2)

/-- The line `a x + b y = c`. -/
def line (a b c : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}

/-- A line of the real plane. -/
def IsLine (l : Set (ℝ × ℝ)) : Prop := ∃ a b c : ℝ, (a, b) ≠ (0, 0) ∧ l = line a b c

noncomputable def ln (l : Tr) : Set (ℝ × ℝ) := line (ev l.1) (ev l.2.1) (ev l.2.2)

theorem ev_ne {p : Tr} (hp : p ∈ pts) : ev p.2.2 ≠ 0 := fun h => pts_finite p hp (ev_eq_zero h)

theorem pt_mem_line {p : Tr} (hp : p ∈ pts) (a b c : ℝ) :
    pt p ∈ line a b c ↔ a * ev p.1 + b * ev p.2.1 = c * ev p.2.2 := by
  have h := ev_ne hp
  simp only [line, pt, Set.mem_ofPred_eq]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]

theorem pt_mem_ln {p : Tr} (hp : p ∈ pts) (l : Tr) : pt p ∈ ln l ↔ on l p := by
  rw [ln, pt_mem_line hp, on, ← ev_mul, ← ev_mul, ← ev_mul, ← ev_add]
  exact ⟨ev_inj, fun h => by rw [h]⟩

theorem pt_inj : Set.InjOn pt (pts.toFinset : Set Tr) := by
  intro p hp q hq h
  have hp : p ∈ pts := by simpa using hp
  have hq : q ∈ pts := by simpa using hq
  simp only [pt, Prod.mk.injEq] at h
  rw [div_eq_div_iff (ev_ne hp) (ev_ne hq), div_eq_div_iff (ev_ne hp) (ev_ne hq)] at h
  simp only [← ev_mul] at h
  exact pts_distinct p hp q hq (ev_inj h.1) (ev_inj h.2)

open Classical in
/-- The set of 36 points. -/
noncomputable def S : Finset (ℝ × ℝ) := pts.toFinset.image pt

theorem S_card : S.card = 36 := by
  rw [S, Finset.card_image_of_injOn pt_inj, pts_card]

open Classical in
theorem S_inter (l : Set (ℝ × ℝ)) :
    ((S : Set (ℝ × ℝ)) ∩ l).ncard = (pts.toFinset.filter fun p => pt p ∈ l).card := by
  have h : (S : Set (ℝ × ℝ)) ∩ l = ((pts.toFinset.filter fun p => pt p ∈ l).image pt : Finset _) := by
    ext x
    simp only [S, Finset.coe_image, Finset.coe_filter, Set.mem_inter_iff, Set.mem_image,
      Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩; exact ⟨p, ⟨hp, hx⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hx⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hx⟩
  rw [h, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  exact pt_inj.mono (by intro p hp; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1)

theorem ln_isLine {l : Tr} (hl : l ∈ lns) : IsLine (ln l) := by
  refine ⟨_, _, _, ?_, rfl⟩
  intro h
  rw [Prod.mk.injEq] at h
  rcases lns_proper l hl with h' | h'
  · exact h' (ev_eq_zero h.1)
  · exact h' (ev_eq_zero h.2)

theorem ln_six {l : Tr} (hl : l ∈ lns) : ((S : Set (ℝ × ℝ)) ∩ ln l).ncard = 6 := by
  classical
  rw [S_inter, ← lns_six l hl]
  congr 1
  ext p
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact and_congr_right fun hp => pt_mem_ln hp l

theorem ln_inj : Set.InjOn ln (lns.toFinset : Set Tr) := by
  intro l hl m hm h
  refine lns_distinct l (by simpa using hl) m (by simpa using hm) fun p hp hlp => ?_
  rw [← pt_mem_ln hp] at hlp ⊢
  rwa [← h]

/-- Three points on a real line have determinant zero. -/
theorem collinear {a b c : ℝ} (h0 : (a, b) ≠ (0, 0)) {p q r : Tr}
    (hp : p ∈ pts) (hq : q ∈ pts) (hr : r ∈ pts)
    (p1 : pt p ∈ line a b c) (q1 : pt q ∈ line a b c) (r1 : pt r ∈ line a b c) :
    dot (cross p q) r = (0, 0) := by
  rw [pt_mem_line hp] at p1
  rw [pt_mem_line hq] at q1
  rw [pt_mem_line hr] at r1
  apply ev_eq_zero
  simp only [dot, cross, ev_add, ev_mul, ev_sub]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => h0 (by rw [ha, hb])
    apply (mul_eq_zero.1 (?_ : b * _ = 0)).resolve_left hb
    linear_combination (ev q.2.2 * ev r.1 - ev q.1 * ev r.2.2) * p1
      + (ev p.1 * ev r.2.2 - ev p.2.2 * ev r.1) * q1
      + (ev p.2.2 * ev q.1 - ev p.1 * ev q.2.2) * r1
  · apply (mul_eq_zero.1 (?_ : a * _ = 0)).resolve_left ha
    linear_combination (ev q.2.1 * ev r.2.2 - ev q.2.2 * ev r.2.1) * p1
      + (ev p.2.2 * ev r.2.1 - ev p.2.1 * ev r.2.2) * q1
      + (ev p.2.1 * ev q.2.2 - ev p.2.2 * ev q.2.1) * r1

theorem line_le_six {l : Set (ℝ × ℝ)} (hl : IsLine l) : ((S : Set (ℝ × ℝ)) ∩ l).ncard ≤ 6 := by
  classical
  obtain ⟨a, b, c, h0, rfl⟩ := hl
  rw [S_inter]
  by_contra hlt
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 <
    (pts.toFinset.filter fun p => pt p ∈ line a b c).card)
  simp only [Finset.mem_filter, List.mem_toFinset] at hp hq
  apply hlt
  calc _ ≤ (pts.filter fun r => dot (cross p q) r = (0, 0)).toFinset.card := by
        apply Finset.card_le_card
        intro r hr
        simp only [Finset.mem_filter, List.mem_toFinset] at hr
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hr.1, collinear h0 hp.1 hq.1 hr.1 hp.2 hq.2 hr.2⟩
    _ ≤ _ := List.toFinset_card_le _
    _ ≤ 6 := pairs_six p hp.1 q hq.1 hpq

/-- **Theorem 1.4.** There are 36 points of the real plane and 22 distinct lines that contain
exactly six of the points each, and no line contains more than six of the points. -/
theorem thirtySix : ∃ S : Finset (ℝ × ℝ), S.card = 36 ∧
    (∃ L : Finset (Set (ℝ × ℝ)), L.card = 22 ∧
      ∀ l ∈ L, IsLine l ∧ ((S : Set (ℝ × ℝ)) ∩ l).ncard = 6) ∧
    ∀ l, IsLine l → ((S : Set (ℝ × ℝ)) ∩ l).ncard ≤ 6 := by
  classical
  refine ⟨S, S_card, ⟨lns.toFinset.image ln, ?_, ?_⟩, fun l hl => line_le_six hl⟩
  · rw [Finset.card_image_of_injOn ln_inj, lns_card]
  · intro l hl
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hl
    rw [List.mem_toFinset] at hm
    exact ⟨ln_isLine hm, ln_six hm⟩

end ThirtySix

#print axioms ThirtySix.thirtySix

#print axioms ThirtySix.thirtySix
#check @ThirtySix.thirtySix
