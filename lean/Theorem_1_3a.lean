import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic
section S_Transfer

/-!
# From projective incidences to the affine plane

Points are nonzero vectors `P i : Fin 3 → ℝ`, lines are nonzero covectors `u l : Fin 3 → ℝ`,
and `P i` lies on `u l` iff `u l ⬝ᵥ P i = 0`. All statements live in `namespace Transfer`.

Usage.
* Milestone A: `milestoneA P u hP hPP hu huu n hn` with
  `hP : ∀ i, P i ≠ 0`, `hPP : NonProp P`, `hu : ∀ l, u l ≠ 0`, `huu : NonProp u`,
  `hn : ∀ l, {i | u l ⬝ᵥ P i = 0}.ncard = n`.
  It gives `S : Finset (ℝ × ℝ)` with `Nat.card ι` points and `L : Finset (Set (ℝ × ℝ))` with
  `Nat.card κ` (distinct) lines, each with exactly `n` points of `S`.
* Milestone B: `milestoneB`, with the further input
  `hmax : ∀ v ≠ 0, {i | v ⬝ᵥ P i = 0}.ncard ≤ n`; then no affine line has more than `n` points.
* `milestoneA_finset`, `milestoneB_finset`: the same for finsets of vectors and covectors.
* To get `NonProp` from a nonzero 2 x 2 minor use `nonProp_of_minor`;
  to unfold a dot product use `dot3`.
* `exists_affine_chart` is the underlying map, if the coordinates themselves are needed.
-/

open Matrix

namespace Transfer

/-- `a x + b y = c` as a set of points. -/
def lineSet (a b c : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}

/-- A line of the affine plane. -/
def IsLine (ℓ : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}

/-- The members of the family are pairwise non-proportional. -/
def NonProp {ι : Type*} (P : ι → Fin 3 → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ c : ℝ, P j ≠ c • P i

theorem dot3 (u v : Fin 3 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- A nonzero 2 x 2 minor for each pair gives non-proportionality. -/
theorem nonProp_of_minor {ι : Type*} (P : ι → Fin 3 → ℝ)
    (h : ∀ i j, i ≠ j → ∃ r s, P i r * P j s ≠ P i s * P j r) : NonProp P := by
  intro i j hij c hc
  obtain ⟨r, s, hrs⟩ := h i j hij
  apply hrs
  rw [hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- For a nonzero vector `v`, only finitely many planes `(1, t, t^2)` contain `v`. -/
theorem finite_bad (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    {t : ℝ | v 0 + t * v 1 + t ^ 2 * v 2 = 0}.Finite := by
  classical
  let p : Polynomial ℝ :=
    Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X + Polynomial.C (v 2) * Polynomial.X ^ 2
  have hp : p ≠ 0 := by
    intro h
    apply hv
    have h0 := congrArg (fun q => Polynomial.coeff q 0) h
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h
    have h2 := congrArg (fun q => Polynomial.coeff q 2) h
    simp [p, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1 h2
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  refine (p.roots.toFinset.finite_toSet).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hp]
  simp only [Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  linarith

/-- Every covector kills some nonzero vector. -/
theorem exists_orth (u : Fin 3 → ℝ) : ∃ q : Fin 3 → ℝ, q ≠ 0 ∧ u ⬝ᵥ q = 0 := by
  by_cases h : u 0 = 0 ∧ u 1 = 0
  · refine ⟨![1, 0, 0], fun e => ?_, ?_⟩
    · simpa using congrFun e 0
    · rw [dot3]; simp [h.1]
  · refine ⟨![u 1, -u 0, 0], fun e => h ⟨?_, ?_⟩, ?_⟩
    · simpa using congrFun e 1
    · simpa using congrFun e 0
    · rw [dot3]; simp; ring

/-- Key step: some plane `(1, t, t^2)` through 0 misses all given nonzero vectors and is
not proportional to any of the given covectors. -/
theorem exists_plane {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hu : ∀ l, u l ≠ 0) :
    ∃ t : ℝ, (∀ i, P i 0 + t * P i 1 + t ^ 2 * P i 2 ≠ 0) ∧
      ∀ l, u l 1 - u l 0 * t ≠ 0 ∨ u l 2 - u l 0 * t ^ 2 ≠ 0 := by
  choose q hq0 hq using fun l => exists_orth (u l)
  have hf := (Set.finite_iUnion fun i => finite_bad (P i) (hP i)).union
    (Set.finite_iUnion fun l => finite_bad (q l) (hq0 l))
  obtain ⟨t, ht⟩ := hf.exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at ht
  refine ⟨t, ht.1, fun l => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have e := hq l
  rw [dot3] at e
  have e' : u l 0 * (q l 0 + t * q l 1 + t ^ 2 * q l 2) = 0 := by
    linear_combination e - q l 1 * h1 - q l 2 * h2
  rcases mul_eq_zero.1 e' with h0 | h0
  · apply hu l
    funext i
    rw [h0] at h1 h2
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · exact ht.2 l h0

/-- Equal affine lines have proportional equations. -/
theorem lineSet_eq {a b c a' b' c' : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h' : a' ≠ 0 ∨ b' ≠ 0)
    (e : lineSet a b c = lineSet a' b' c') :
    ∃ k : ℝ, k ≠ 0 ∧ a' = k * a ∧ b' = k * b ∧ c' = k * c := by
  have hd : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases h with h | h <;> positivity
  have m1 : ((a * c / (a ^ 2 + b ^ 2), b * c / (a ^ 2 + b ^ 2)) : ℝ × ℝ) ∈ lineSet a b c := by
    simp only [lineSet, Set.mem_ofPred_eq]; field_simp
  have m2 : ((a * c / (a ^ 2 + b ^ 2) - b, b * c / (a ^ 2 + b ^ 2) + a) : ℝ × ℝ)
      ∈ lineSet a b c := by
    simp only [lineSet, Set.mem_ofPred_eq]; field_simp; ring
  rw [e] at m1 m2
  simp only [lineSet, Set.mem_ofPred_eq] at m1 m2
  have hx : a * b' = b * a' := by linear_combination m2 - m1
  have ha : a' = (a * a' + b * b') / (a ^ 2 + b ^ 2) * a := by
    field_simp; linear_combination (-b) * hx
  have hb : b' = (a * a' + b * b') / (a ^ 2 + b ^ 2) * b := by
    field_simp; linear_combination a * hx
  refine ⟨(a * a' + b * b') / (a ^ 2 + b ^ 2), ?_, ha, hb, ?_⟩
  · intro h0
    rw [h0, zero_mul] at ha hb
    exact h'.elim (fun k => k ha) (fun k => k hb)
  · rw [← m1]; field_simp

/-- The affine chart. `f` sends points to `ℝ × ℝ`, and `a l x + b l y = c l` is the image of
line `l`. The last clause pulls an arbitrary affine line back to a projective line. -/
theorem exists_affine_chart {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hPP : NonProp P)
    (hu : ∀ l, u l ≠ 0) (huu : NonProp u) :
    ∃ (f : ι → ℝ × ℝ) (a b c : κ → ℝ), Function.Injective f ∧
      (∀ l, a l ≠ 0 ∨ b l ≠ 0) ∧
      Function.Injective (fun l => lineSet (a l) (b l) (c l)) ∧
      (∀ l i, a l * (f i).1 + b l * (f i).2 = c l ↔ u l ⬝ᵥ P i = 0) ∧
      (∀ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) → ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ i, a' * (f i).1 + b' * (f i).2 = c' ↔ v ⬝ᵥ P i = 0) := by
  obtain ⟨t, ht, hl⟩ := exists_plane P u hP hu
  refine ⟨fun i => (P i 1 / (P i 0 + t * P i 1 + t ^ 2 * P i 2),
      P i 2 / (P i 0 + t * P i 1 + t ^ 2 * P i 2)),
    fun l => u l 1 - u l 0 * t, fun l => u l 2 - u l 0 * t ^ 2, fun l => -u l 0,
    ?_, hl, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hi := ht i
    have hj := ht j
    simp only [Prod.mk.injEq] at hij
    obtain ⟨h1, h2⟩ := hij
    rw [div_eq_div_iff hi hj] at h1 h2
    refine hPP i j hne ((P j 0 + t * P j 1 + t ^ 2 * P j 2) /
      (P i 0 + t * P i 1 + t ^ 2 * P i 2)) ?_
    funext r
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    fin_cases r
    · simp only [Fin.zero_eta]
      linear_combination t * h1 + t ^ 2 * h2
    · simp only [Fin.mk_one]
      linear_combination -h1
    · simp only [Fin.reduceFinMk]
      linear_combination -h2
  · intro l m hlm
    by_contra hne
    obtain ⟨k, -, h1, h2, h3⟩ := lineSet_eq (hl l) (hl m) hlm
    refine huu l m hne k ?_
    funext r
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases r
    · simp only [Fin.zero_eta]
      linear_combination -h3
    · simp only [Fin.mk_one]
      linear_combination h1 - t * h3
    · simp only [Fin.reduceFinMk]
      linear_combination h2 - t ^ 2 * h3
  · intro l i
    have hi := ht i
    rw [dot3]
    simp only
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hi]
    constructor <;> intro h <;> linear_combination h
  · intro a b c hab
    refine ⟨![-c, a - c * t, b - c * t ^ 2], fun e => ?_, fun i => ?_⟩
    · have h0 : c = 0 := by simpa using congrFun e 0
      have h1 : a - c * t = 0 := by simpa using congrFun e 1
      have h2 : b - c * t ^ 2 = 0 := by simpa using congrFun e 2
      rw [h0] at h1 h2
      exact hab.elim (fun k => k (by linarith)) (fun k => k (by linarith))
    · have hi := ht i
      rw [dot3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hi]
      constructor <;> intro h <;> linear_combination h

/-- Counting form. The numbers of points and lines are kept, line `l` keeps its number of points,
and any bound `m` valid for all projective lines is valid for all affine lines. -/
theorem transfer {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hPP : NonProp P)
    (hu : ∀ l, u l ≠ 0) (huu : NonProp u) :
    ∃ (S : Finset (ℝ × ℝ)) (g : κ → Set (ℝ × ℝ)), S.card = Nat.card ι ∧
      Function.Injective g ∧ (∀ l, IsLine (g l)) ∧
      (∀ l, ((S : Set (ℝ × ℝ)) ∩ g l).ncard = {i | u l ⬝ᵥ P i = 0}.ncard) ∧
      (∀ m : ℕ, (∀ v : Fin 3 → ℝ, v ≠ 0 → {i | v ⬝ᵥ P i = 0}.ncard ≤ m) →
        ∀ ℓ, IsLine ℓ → ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard ≤ m) := by
  classical
  obtain ⟨f, a, b, c, hf, hab, hinj, hinc, hback⟩ := exists_affine_chart P u hP hPP hu huu
  have hfin : (Set.range f).Finite := Set.finite_range f
  have key : ∀ (ℓ : Set (ℝ × ℝ)) (v : Fin 3 → ℝ), (∀ i, f i ∈ ℓ ↔ v ⬝ᵥ P i = 0) →
      ((hfin.toFinset : Set (ℝ × ℝ)) ∩ ℓ).ncard = {i | v ⬝ᵥ P i = 0}.ncard := by
    intro ℓ v h
    rw [← Set.ncard_image_of_injective _ hf]
    congr 1
    ext p
    simp only [Set.Finite.coe_toFinset, Set.mem_inter_iff, Set.mem_range, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, (h i).1 hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (h i).2 hi⟩
  refine ⟨hfin.toFinset, fun l => lineSet (a l) (b l) (c l), ?_, hinj,
    fun l => ⟨a l, b l, c l, hab l, rfl⟩, fun l => key _ _ (hinc l), ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Set.image_univ,
      Set.ncard_image_of_injective _ hf, Set.ncard_univ]
  · rintro m hm ℓ ⟨a', b', c', h', rfl⟩
    obtain ⟨v, hv, hvi⟩ := hback a' b' c' h'
    rw [key _ v hvi]
    exact hm v hv

/-- `Nat.card κ` projective lines with exactly `n` points each, and no projective line with more
than `n`, give the same in the affine plane. -/
theorem milestoneB {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hPP : NonProp P)
    (hu : ∀ l, u l ≠ 0) (huu : NonProp u) (n : ℕ)
    (hn : ∀ l, {i | u l ⬝ᵥ P i = 0}.ncard = n)
    (hmax : ∀ v : Fin 3 → ℝ, v ≠ 0 → {i | v ⬝ᵥ P i = 0}.ncard ≤ n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = Nat.card ι ∧ L.card = Nat.card κ ∧
      (∀ ℓ ∈ L, IsLine ℓ ∧ ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard = n) ∧
      ∀ ℓ, IsLine ℓ → ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard ≤ n := by
  classical
  obtain ⟨S, g, hS, hg, hline, hcard, hle⟩ := transfer P u hP hPP hu huu
  have hfin : (Set.range g).Finite := Set.finite_range g
  refine ⟨S, hfin.toFinset, hS, ?_, ?_, hle n hmax⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Set.image_univ,
      Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  · intro ℓ hℓ
    obtain ⟨l, rfl⟩ := hfin.mem_toFinset.1 hℓ
    exact ⟨hline l, (hcard l).trans (hn l)⟩

/-- `Nat.card κ` projective lines with exactly `n` of the `Nat.card ι` points each give the same
in the affine plane. -/
theorem milestoneA {ι κ : Type*} [Finite ι] [Finite κ] (P : ι → Fin 3 → ℝ)
    (u : κ → Fin 3 → ℝ) (hP : ∀ i, P i ≠ 0) (hPP : NonProp P)
    (hu : ∀ l, u l ≠ 0) (huu : NonProp u) (n : ℕ)
    (hn : ∀ l, {i | u l ⬝ᵥ P i = 0}.ncard = n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = Nat.card ι ∧ L.card = Nat.card κ ∧
      ∀ ℓ ∈ L, IsLine ℓ ∧ ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard = n := by
  classical
  obtain ⟨S, g, hS, hg, hline, hcard, -⟩ := transfer P u hP hPP hu huu
  have hfin : (Set.range g).Finite := Set.finite_range g
  refine ⟨S, hfin.toFinset, hS, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Set.image_univ,
      Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  · intro ℓ hℓ
    obtain ⟨l, rfl⟩ := hfin.mem_toFinset.1 hℓ
    exact ⟨hline l, (hcard l).trans (hn l)⟩

theorem ncard_subtype (T : Finset (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    {i : T | v ⬝ᵥ (i : Fin 3 → ℝ) = 0}.ncard = {p | p ∈ T ∧ v ⬝ᵥ p = 0}.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext p
  simp [and_comm]

/-- `milestoneB` for finsets `T` of points and `U` of covectors. -/
theorem milestoneB_finset (T U : Finset (Fin 3 → ℝ)) (hT : ∀ p ∈ T, p ≠ 0)
    (hTT : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ c : ℝ, q ≠ c • p) (hU : ∀ w ∈ U, w ≠ 0)
    (hUU : ∀ w ∈ U, ∀ z ∈ U, w ≠ z → ∀ c : ℝ, z ≠ c • w) (n : ℕ)
    (hn : ∀ w ∈ U, {p | p ∈ T ∧ w ⬝ᵥ p = 0}.ncard = n)
    (hmax : ∀ v : Fin 3 → ℝ, v ≠ 0 → {p | p ∈ T ∧ v ⬝ᵥ p = 0}.ncard ≤ n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))), S.card = T.card ∧ L.card = U.card ∧
      (∀ ℓ ∈ L, IsLine ℓ ∧ ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard = n) ∧
      ∀ ℓ, IsLine ℓ → ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard ≤ n := by
  have := milestoneB (fun i : T => (i : Fin 3 → ℝ)) (fun l : U => (l : Fin 3 → ℝ))
    (fun i => hT _ i.2) (fun i j h => hTT _ i.2 _ j.2 fun e => h (Subtype.ext e))
    (fun l => hU _ l.2) (fun i j h => hUU _ i.2 _ j.2 fun e => h (Subtype.ext e)) n
    (fun l => (ncard_subtype T l).trans (hn _ l.2))
    (fun v hv => (ncard_subtype T v).trans_le (hmax v hv))
  simpa using this

/-- `milestoneA` for finsets `T` of points and `U` of covectors. -/
theorem milestoneA_finset (T U : Finset (Fin 3 → ℝ)) (hT : ∀ p ∈ T, p ≠ 0)
    (hTT : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ c : ℝ, q ≠ c • p) (hU : ∀ w ∈ U, w ≠ 0)
    (hUU : ∀ w ∈ U, ∀ z ∈ U, w ≠ z → ∀ c : ℝ, z ≠ c • w) (n : ℕ)
    (hn : ∀ w ∈ U, {p | p ∈ T ∧ w ⬝ᵥ p = 0}.ncard = n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))), S.card = T.card ∧ L.card = U.card ∧
      ∀ ℓ ∈ L, IsLine ℓ ∧ ((S : Set (ℝ × ℝ)) ∩ ℓ).ncard = n := by
  have := milestoneA (fun i : T => (i : Fin 3 → ℝ)) (fun l : U => (l : Fin 3 → ℝ))
    (fun i => hT _ i.2) (fun i j h => hTT _ i.2 _ j.2 fun e => h (Subtype.ext e))
    (fun l => hU _ l.2) (fun i j h => hUU _ i.2 _ j.2 fun e => h (Subtype.ext e)) n
    (fun l => (ncard_subtype T l).trans (hn _ l.2))
  simpa using this

end Transfer
end S_Transfer
section S_Poly

namespace Poly
open Real Finset

/-- Monotonicity, `P` inside the circle. -/
lemma cos_in {ρ x x' a a' : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (e : ρ * cos x = cos a)
    (e' : ρ * cos x' = cos a') (sa : 0 < sin a) (sa' : 0 < sin a') (hx : sin (x - x') ≠ 0) :
    cos (x - x') < cos (a - a') := by
  have hη : 0 < 1 - ρ ^ 2 := by nlinarith
  have p1 := sin_sq_add_cos_sq x
  have p2 := sin_sq_add_cos_sq x'
  have q1 : sin a ^ 2 = sin x ^ 2 + (1 - ρ ^ 2) * cos x ^ 2 := by
    have := sin_sq_add_cos_sq a; rw [← e] at this; linarith
  have q2 : sin a' ^ 2 = sin x' ^ 2 + (1 - ρ ^ 2) * cos x' ^ 2 := by
    have := sin_sq_add_cos_sq a'; rw [← e'] at this; linarith
  have key : (sin a * sin a') ^ 2 = (sin x * sin x' + (1 - ρ ^ 2) * (cos x * cos x')) ^ 2
      + (1 - ρ ^ 2) * sin (x - x') ^ 2 := by
    rw [mul_pow, q1, q2, sin_sub]; ring
  have hpos : 0 < (1 - ρ ^ 2) * sin (x - x') ^ 2 := by positivity
  have h : sin x * sin x' + (1 - ρ ^ 2) * (cos x * cos x') < sin a * sin a' :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
  rw [cos_sub, cos_sub, ← e, ← e']
  nlinarith

/-- Monotonicity, `P` outside the circle. -/
lemma cos_out {ρ x x' a a' : ℝ} (h1 : 1 < ρ) (e : ρ * cos x = cos a)
    (e' : ρ * cos x' = cos a') (sa : 0 < sin a) (sa' : 0 < sin a') (sx : 0 < sin x)
    (sx' : 0 < sin x') (hx : sin (x - x') ≠ 0) :
    cos (a - a') < cos (x - x') := by
  have hη : 0 < ρ ^ 2 - 1 := by nlinarith
  have q1 : sin a ^ 2 = sin x ^ 2 - (ρ ^ 2 - 1) * cos x ^ 2 := by
    have := sin_sq_add_cos_sq a; rw [← e] at this; linarith [sin_sq_add_cos_sq x]
  have q2 : sin a' ^ 2 = sin x' ^ 2 - (ρ ^ 2 - 1) * cos x' ^ 2 := by
    have := sin_sq_add_cos_sq a'; rw [← e'] at this; linarith [sin_sq_add_cos_sq x']
  have key : (sin a * sin a') ^ 2 = (sin x * sin x' - (ρ ^ 2 - 1) * (cos x * cos x')) ^ 2
      - (ρ ^ 2 - 1) * sin (x - x') ^ 2 := by
    rw [mul_pow, q1, q2, sin_sub]; ring
  have hpos : 0 < (ρ ^ 2 - 1) * sin (x - x') ^ 2 := by positivity
  have r1 : (ρ ^ 2 - 1) * cos x ^ 2 < sin x ^ 2 := by nlinarith [pow_pos sa 2]
  have r2 : (ρ ^ 2 - 1) * cos x' ^ 2 < sin x' ^ 2 := by nlinarith [pow_pos sa' 2]
  have hp : 0 < sin x * sin x' - (ρ ^ 2 - 1) * (cos x * cos x') := by
    have : ((ρ ^ 2 - 1) * (cos x * cos x')) ^ 2 < (sin x * sin x') ^ 2 := by
      have := mul_lt_mul'' r1 r2 (by positivity) (by positivity)
      calc _ = (ρ ^ 2 - 1) * cos x ^ 2 * ((ρ ^ 2 - 1) * cos x' ^ 2) := by ring
        _ < _ := this
        _ = _ := by ring
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) this]
  have h : sin a * sin a' < sin x * sin x' - (ρ ^ 2 - 1) * (cos x * cos x') :=
    lt_of_pow_lt_pow_left₀ 2 hp.le (by linarith)
  rw [cos_sub, cos_sub, ← e, ← e']
  nlinarith

lemma cos_le_of_between {N : ℕ} (hN : 0 < N) {m r : ℤ} (h0 : 0 ≤ m) (h1 : m ≤ r)
    (h2 : r ≤ 2 * N - m) : cos (π * r / N) ≤ cos (π * m / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have a0 : (0 : ℝ) ≤ m := by exact_mod_cast h0
  have a1 : (m : ℝ) ≤ r := by exact_mod_cast h1
  have a2 : (r : ℝ) ≤ 2 * N - m := by exact_mod_cast h2
  have hp := pi_pos
  rcases le_total (r : ℝ) N with h | h
  · apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hN']; nlinarith
    · gcongr
  · have : cos (π * r / N) = cos (π * (2 * N - r) / N) := by
      rw [← cos_two_pi_sub]; congr 1; field_simp
    rw [this]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hN']; nlinarith
    · gcongr; linarith

lemma cos_int_mod {N : ℕ} (hN : 0 < N) (D : ℤ) :
    cos (π * (D % (2 * N) : ℤ) / N) = cos (π * D / N) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h : (D : ℝ) = (D % (2 * N) : ℤ) + 2 * N * (D / (2 * N) : ℤ) := by
    exact_mod_cast (Int.emod_add_mul_ediv D (2 * N)).symm
  have : π * D / N = π * (D % (2 * N) : ℤ) / N + (D / (2 * N) : ℤ) * (2 * π) := by
    conv_lhs => rw [h]
    field_simp
  rw [this, cos_add_int_mul_two_pi]

/-- (C) for odd `D`. -/
lemma cos_odd {N : ℕ} (hN : 0 < N) {D : ℤ} (h : D % 2 = 1) :
    cos (π * D / N) ≤ cos (π * (1 : ℤ) / N) := by
  rw [← cos_int_mod hN D]
  have a := Int.emod_nonneg D (b := 2 * N) (by omega)
  have b := Int.emod_lt_of_pos D (b := 2 * N) (by omega)
  have c : D % (2 * N) % 2 = 1 := by rw [Int.emod_emod_of_dvd _ (dvd_mul_right 2 (N : ℤ))]; exact h
  exact cos_le_of_between hN (by omega) (by omega) (by omega)

/-- (C) for even `D`. -/
lemma cos_even {N : ℕ} (hN : 0 < N) {D : ℤ} (h : D % 2 = 0) (h0 : D % (2 * N) ≠ 0) :
    cos (π * D / N) ≤ cos (π * (2 : ℤ) / N) := by
  rw [← cos_int_mod hN D]
  have a := Int.emod_nonneg D (b := 2 * N) (by omega)
  have b := Int.emod_lt_of_pos D (b := 2 * N) (by omega)
  have c : D % (2 * N) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (dvd_mul_right 2 (N : ℤ))]; exact h
  exact cos_le_of_between hN (by omega) (by omega) (by omega)

lemma sin_d {N : ℕ} {d : ℤ} (h0 : 0 < d) (h1 : d < N) : 0 < sin (π * d / N) := by
  have a0 : (0 : ℝ) < d := by exact_mod_cast h0
  have a1 : (d : ℝ) < N := by exact_mod_cast h1
  have hN : (0 : ℝ) < N := a0.trans a1
  have hp := pi_pos
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hN]; nlinarith

/-- `sin (D π / N) ≠ 0` unless `N ∣ D`. -/
lemma sin_ne {N : ℕ} (hN : 0 < N) {D : ℤ} (h : ¬ (N : ℤ) ∣ D) : sin (π * D / N) ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
  have hN' : (N : ℝ) ≠ 0 := by positivity
  apply h
  refine ⟨n, ?_⟩
  have : (D : ℝ) = N * n := by
    field_simp at hn
    linarith
  exact_mod_cast this

lemma cos_d_inj {N : ℕ} {d d' : ℤ} (h0 : 0 < d) (h1 : d < N) (h0' : 0 < d') (h1' : d' < N)
    (h : cos (π * d / N) = cos (π * d' / N)) : d = d' := by
  have a0 : (0 : ℝ) < d := by exact_mod_cast h0
  have a1 : (d : ℝ) < N := by exact_mod_cast h1
  have b0 : (0 : ℝ) < d' := by exact_mod_cast h0'
  have b1 : (d' : ℝ) < N := by exact_mod_cast h1'
  have hN : (0 : ℝ) < N := a0.trans a1
  have hp := pi_pos
  have := injOn_cos ⟨by positivity, by rw [div_le_iff₀ hN]; nlinarith⟩
    ⟨by positivity, by rw [div_le_iff₀ hN]; nlinarith⟩ h
  field_simp at this
  exact_mod_cast this

/-- Condition (*). -/
def Sol (N : ℕ) (ρ α : ℝ) (k d : ℤ) : Prop :=
  0 < d ∧ d < N ∧ (k - d) % 2 = 0 ∧ ρ * cos (α + π * k / N) = cos (π * d / N)

lemma Sol.shift {N : ℕ} {ρ α : ℝ} {k d : ℤ} (h : Sol N ρ α k d) :
    Sol N ρ α (k + N) (N - d) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  refine ⟨by omega, by omega, by omega, ?_⟩
  have e1 : α + π * ((k + N : ℤ) : ℝ) / N = α + π * k / N + π := by push_cast; field_simp; ring
  have e2 : π * ((N - d : ℤ) : ℝ) / N = π - π * d / N := by push_cast; field_simp
  rw [e1, e2, cos_add_pi, cos_pi_sub, ← h3]; ring

lemma Sol.shift' {N : ℕ} {ρ α : ℝ} {k d : ℤ} (h : Sol N ρ α (k + N) d) :
    Sol N ρ α k (N - d) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  refine ⟨by omega, by omega, by omega, ?_⟩
  have e1 : α + π * ((k + N : ℤ) : ℝ) / N = α + π * k / N + π := by push_cast; field_simp; ring
  have e2 : π * ((N - d : ℤ) : ℝ) / N = π - π * d / N := by push_cast; field_simp
  rw [e1, cos_add_pi] at h3
  rw [e2, cos_pi_sub, ← h3]; ring

lemma sub_eq (N : ℕ) (α : ℝ) (k k' : ℤ) :
    (α + π * k / N) - (α + π * k' / N) = π * ((k - k' : ℤ) : ℝ) / N := by push_cast; ring
lemma sub_eq' (N : ℕ) (k k' : ℤ) :
    π * k / N - π * k' / N = π * ((k - k' : ℤ) : ℝ) / N := by push_cast; ring

lemma in_lt {N : ℕ} {ρ α : ℝ} (hr0 : 0 ≤ ρ) (hr : ρ < 1) {k d k' d' : ℤ} (h : Sol N ρ α k d)
    (h' : Sol N ρ α k' d') (hk : ¬ (N : ℤ) ∣ k - k') :
    cos (π * ((k - k' : ℤ) : ℝ) / N) < cos (π * ((d - d' : ℤ) : ℝ) / N) := by
  have hN : 0 < N := by have := h.1; have := h.2.1; omega
  have := cos_in hr0 hr h.2.2.2 h'.2.2.2 (sin_d h.1 h.2.1) (sin_d h'.1 h'.2.1)
    (by rw [sub_eq]; exact sin_ne hN hk)
  rwa [sub_eq, sub_eq'] at this

lemma in_one {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 ≤ ρ) (hr : ρ < 1) {k d d' : ℤ}
    (h : Sol N ρ α (k + 1) d) (h' : Sol N ρ α k d') : False := by
  have e : k + 1 - k = 1 := by ring
  have := in_lt hr0 hr h h' (by rw [e]; intro hd; have := Int.le_of_dvd (by norm_num) hd; omega)
  rw [e] at this
  have h2 := cos_odd (N := N) (by omega) (D := d - d')
    (by have := h.2.2.1; have := h'.2.2.1; omega)
  linarith

lemma in_two {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 ≤ ρ) (hr : ρ < 1) {k d d' : ℤ}
    (h : Sol N ρ α (k + 2) d) (h' : Sol N ρ α k d') : d = d' := by
  by_contra hne
  have e : k + 2 - k = 2 := by ring
  have := in_lt hr0 hr h h' (by rw [e]; intro hd; have := Int.le_of_dvd (by norm_num) hd; omega)
  rw [e] at this
  obtain ⟨a1, a2, a3, -⟩ := h
  obtain ⟨b1, b2, b3, -⟩ := h'
  have h2 := cos_even (N := N) (by omega) (D := d - d') (by omega) (by
    intro h0
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
    have : q = 0 := by
      by_contra hq0
      rcases lt_or_gt_of_ne hq0 with h | h
      · nlinarith
      · nlinarith
    subst this; omega)
  linarith

lemma in_three {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 < ρ) (hr : ρ < 1) {k d d' d'' : ℤ}
    (h : Sol N ρ α k d) (h' : Sol N ρ α (k + 2) d') (h'' : Sol N ρ α (k + 4) d'') : False := by
  have e1 := in_two hN hr0.le hr h' h
  have e2 := in_two (k := k + 2) hN hr0.le hr (by rw [show k + 2 + 2 = k + 4 by ring]; exact h'') h'
  subst e2; subst e1
  have hN' : (0 : ℝ) < N := by positivity
  set x := α + π * ((k + 2 : ℤ) : ℝ) / N with hx
  set v := π * ((2 : ℤ) : ℝ) / N with hv
  have f1 : α + π * (k : ℝ) / N = x - v := by rw [hx, hv]; push_cast; ring
  have f2 : α + π * ((k + 4 : ℤ) : ℝ) / N = x + v := by rw [hx, hv]; push_cast; ring
  have g1 := h.2.2.2
  have g2 := h'.2.2.2
  have g3 := h''.2.2.2
  rw [f1] at g1; rw [f2] at g3
  have c1 : cos (x - v) = cos x := mul_left_cancel₀ hr0.ne' (g1.trans g2.symm)
  have c3 : cos (x + v) = cos x := mul_left_cancel₀ hr0.ne' (g3.trans g2.symm)
  rw [cos_sub] at c1; rw [cos_add] at c3
  have sv : 0 < sin v := sin_d (by norm_num) (by omega)
  have z1 : sin x = 0 := by
    have : sin x * sin v = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right sv.ne'
  have z2 : cos x = 0 := by
    have : cos x * (1 - cos v) = 0 := by linarith
    refine (mul_eq_zero.1 this).resolve_right ?_
    intro hc
    have := sin_sq_add_cos_sq v
    rw [show cos v = 1 by linarith] at this
    nlinarith
  have := sin_sq_add_cos_sq x
  rw [z1, z2] at this; norm_num at this

/-- Outside: normalised solutions have `d`-gaps at least 3. -/
lemma out_gap {N : ℕ} {ρ α : ℝ} (hr : 1 < ρ) {k d k' d' : ℤ} (h : Sol N ρ α k d)
    (h' : Sol N ρ α k' d') (s : 0 < sin (α + π * k / N)) (s' : 0 < sin (α + π * k' / N))
    (hk : ¬ (N : ℤ) ∣ k - k') : 3 ≤ |d - d'| := by
  have hN : 0 < N := by have := h.1; have := h.2.1; omega
  have := cos_out hr h.2.2.2 h'.2.2.2 (sin_d h.1 h.2.1) (sin_d h'.1 h'.2.1) s s'
    (by rw [sub_eq]; exact sin_ne hN hk)
  rw [sub_eq, sub_eq'] at this
  have p1 := h.2.2.1
  have p2 := h'.2.2.1
  by_contra hlt
  have hc : cos (π * ((d - d' : ℤ) : ℝ) / N) = cos (π * ((|d - d'| : ℤ) : ℝ) / N) := by
    rcases abs_choice (d - d') with e | e <;> rw [e]
    rw [← cos_neg]; congr 1; push_cast; ring
  rw [hc] at this
  have h3 : |d - d'| = 0 ∨ |d - d'| = 1 ∨ |d - d'| = 2 := by
    have := abs_nonneg (d - d'); omega
  have habs : |d - d'| % 2 = (d - d') % 2 := by
    rcases abs_choice (d - d') with e | e <;> rw [e]; omega
  rcases h3 with e | e | e <;> rw [e] at this habs
  · simp only [Int.cast_zero, mul_zero, zero_div, cos_zero] at this
    linarith [cos_le_one (π * ((k - k' : ℤ) : ℝ) / N)]
  · linarith [cos_odd hN (D := k - k') (by omega)]
  · linarith [cos_even hN (D := k - k') (by omega)
      (fun h0 => hk ((dvd_mul_left (N : ℤ) 2).trans (Int.dvd_of_emod_eq_zero h0)))]

/-! ### Counting -/

lemma sum_shift {N : ℕ} (f : ℕ → ℕ) (hf : ∀ k, f (k + N) = f k) (i : ℕ) :
    ∑ k ∈ range N, f (k + i) = ∑ k ∈ range N, f k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun k => f (k + i)) N
    have h2 := sum_range_succ' (fun k => f (k + i)) N
    have h3 : f (N + i) = f (0 + i) := by rw [add_comm N i, hf, zero_add]
    have h4 : ∑ k ∈ range N, f (k + (i + 1)) = ∑ k ∈ range N, f (k + 1 + i) :=
      sum_congr rfl fun k _ => by congr 1; ring
    omega

/-- A periodic set with no two neighbours and no `k, k+2, k+4` has density at most 2/5. -/
lemma window {N : ℕ} (p : ℕ → Prop) [DecidablePred p] (hp : ∀ k, p (k + N) ↔ p k)
    (h1 : ∀ k, p k → ¬ p (k + 1)) (h2 : ∀ k, p k → p (k + 2) → ¬ p (k + 4)) :
    5 * #{k ∈ range N | p k} ≤ 2 * N := by
  set f : ℕ → ℕ := fun k => if p k then 1 else 0 with hf
  have hper : ∀ k, f (k + N) = f k := fun k => by simp only [hf, hp]
  have hw : ∀ k, f (k + 0) + f (k + 1) + f (k + 2) + f (k + 3) + f (k + 4) ≤ 2 := by
    intro k
    have a0 := h1 k
    have a1 := h1 (k + 1)
    have a2 := h1 (k + 2)
    have a3 := h1 (k + 3)
    have b := h2 k
    simp only [hf, add_zero]
    simp only [add_assoc, Nat.reduceAdd] at a1 a2 a3
    split_ifs <;> first | omega | (exfalso; tauto)
  have hs := sum_le_sum fun k (_ : k ∈ range N) => hw k
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hs
  rw [sum_shift f hper, sum_shift f hper, sum_shift f hper, sum_shift f hper,
    sum_shift f hper] at hs
  rw [card_filter]
  change 5 * ∑ k ∈ range N, f k ≤ 2 * N
  omega

lemma good_in {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 < ρ) (hr : ρ < 1) (G : Finset ℕ)
    (hG : ∀ k ∈ G, k < N ∧ ∃ d, Sol N ρ α k d) : 5 * #G ≤ 2 * N := by
  classical
  have := window (N := N) (fun k : ℕ => ∃ d, Sol N ρ α k d)
    (fun k => ⟨fun ⟨d, h⟩ => ⟨N - d, by push_cast at h; exact h.shift'⟩,
      fun ⟨d, h⟩ => ⟨N - d, by push_cast; exact h.shift⟩⟩)
    (fun k ⟨d, h⟩ ⟨d', h'⟩ => in_one hN hr0.le hr (by push_cast at h'; exact h') h)
    (fun k ⟨d, h⟩ ⟨d', h'⟩ ⟨d'', h''⟩ => in_three hN hr0 hr h (by push_cast at h'; exact h')
      (by push_cast at h''; exact h''))
  have hsub : G ⊆ {k ∈ range N | ∃ d, Sol N ρ α ((k : ℕ) : ℤ) d} := fun k hk => by
    rw [mem_filter, mem_range]; exact hG k hk
  have := card_le_card hsub
  omega

lemma good_out {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr : 1 < ρ) (G : Finset ℕ)
    (hG : ∀ k ∈ G, k < N ∧ ∃ d, Sol N ρ α k d) : 5 * #G ≤ 2 * N := by
  classical
  have hnorm : ∀ k ∈ G, ∃ k' d : ℤ, Sol N ρ α k' d ∧ 0 < sin (α + π * k' / N) ∧
      (k' = k ∨ k' = k + N) := by
    intro k hk
    obtain ⟨-, d, h⟩ := hG k hk
    have hs0 : sin (α + π * ((k : ℤ) : ℝ) / N) ≠ 0 := by
      intro h0
      have a := sin_sq_add_cos_sq (α + π * ((k : ℤ) : ℝ) / N)
      have b := sin_sq_add_cos_sq (π * (d : ℝ) / N)
      rw [← h.2.2.2] at b
      rw [h0] at a
      rw [mul_pow, show cos (α + π * ((k : ℤ) : ℝ) / N) ^ 2 = 1 by linarith, mul_one] at b
      nlinarith [sq_nonneg (sin (π * (d : ℝ) / N))]
    rcases lt_or_gt_of_ne hs0 with hs | hs
    · refine ⟨k + N, N - d, h.shift, ?_, Or.inr rfl⟩
      have hN' : (N : ℝ) ≠ 0 := by positivity
      have e1 : α + π * (((k : ℤ) + N : ℤ) : ℝ) / N = α + π * ((k : ℤ) : ℝ) / N + π := by
        push_cast; field_simp; ring
      rw [e1, sin_add_pi]; linarith
    · exact ⟨k, d, h, hs, Or.inl rfl⟩
  choose! K D hK using hnorm
  have hmaps : ∀ k ∈ G, ((D k - 1) / 3).toNat ∈ range ((N + 1) / 3) := by
    intro k hk
    obtain ⟨⟨a, b, -⟩, -⟩ := hK k hk
    rw [mem_range]; omega
  have hinj : Set.InjOn (fun k => ((D k - 1) / 3).toNat) (G : Set ℕ) := by
    intro k hk k' hk' he
    by_contra hne
    have hk := mem_coe.1 hk
    have hk' := mem_coe.1 hk'
    obtain ⟨h, s, c⟩ := hK k hk
    obtain ⟨h', s', c'⟩ := hK k' hk'
    have l := (hG k hk).1
    have l' := (hG k' hk').1
    have g := out_gap hr h h' s s' (by
      rintro ⟨q, hq⟩
      have hd : (N : ℤ) ∣ (k : ℤ) - k' := by
        rcases c with c | c <;> rcases c' with c' | c' <;> rw [c, c'] at hq
        · exact ⟨q, hq⟩
        · exact ⟨q + 1, by linarith⟩
        · exact ⟨q - 1, by linarith⟩
        · exact ⟨q, by linarith⟩
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega)
    have a := h.1
    have a' := h'.1
    simp only at he
    rcases abs_choice (D k - D k') with e | e <;> rw [e] at g <;> omega
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at this
  omega

lemma no_good_one {N : ℕ} {α : ℝ} (hv : ∀ e : ℤ, cos (α + 2 * π * e / N) ≠ 1) {k d : ℤ}
    (h : Sol N 1 α k d) : False := by
  obtain ⟨-, -, h2, h3⟩ := h
  rw [one_mul, Real.cos_eq_cos_iff] at h3
  obtain ⟨n, hn | hn⟩ := h3
  · obtain ⟨e, he⟩ : ∃ e, k = d + 2 * e := ⟨(k - d) / 2, by omega⟩
    apply hv e
    have : α + 2 * π * e / N = ((-n : ℤ) : ℝ) * (2 * π) := by
      rw [he] at hn; push_cast at hn ⊢
      have : π * ((d : ℝ) + 2 * e) / N = π * d / N + 2 * π * e / N := by ring
      linarith
    rw [this, cos_int_mul_two_pi]
  · obtain ⟨e, he⟩ : ∃ e, k = 2 * e - d := ⟨(k + d) / 2, by omega⟩
    apply hv e
    have : α + 2 * π * e / N = (n : ℝ) * (2 * π) := by
      rw [he] at hn; push_cast at hn ⊢
      have : π * (2 * (e : ℝ) - d) / N = 2 * π * e / N - π * d / N := by ring
      linarith
    rw [this, cos_int_mul_two_pi]

/-- Dual form: at most `2N/5` chords of a regular `N`-gon pass through a point that is neither
the centre nor a vertex. -/
theorem pairs_bound {N : ℕ} {ρ α : ℝ} (hN : 5 ≤ N) (hr0 : 0 < ρ)
    (hv : ρ = 1 → ∀ e : ℤ, cos (α + 2 * π * e / N) ≠ 1) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ q ∈ Q, q.1 < q.2 ∧ q.2 < N ∧
      ρ * cos (α + π * (q.1 + q.2) / N) = cos (π * (q.2 - q.1) / N)) :
    5 * #Q ≤ 2 * N := by
  classical
  have hS : ∀ q ∈ Q, Sol N ρ α ((q.1 : ℤ) + q.2) ((q.2 : ℤ) - q.1) := by
    intro q hq
    obtain ⟨a, b, c⟩ := hQ q hq
    refine ⟨by omega, by omega, by omega, ?_⟩
    push_cast; exact c
  have hinj : Set.InjOn (fun q : ℕ × ℕ => (q.1 + q.2) % N) (Q : Set (ℕ × ℕ)) := by
    have aux : ∀ q ∈ Q, ∀ q' ∈ Q, q.1 + q.2 = q'.1 + q'.2 + N → False := by
      intro q hq q' hq' he
      obtain ⟨a, b, -⟩ := hQ q hq
      obtain ⟨a', b', -⟩ := hQ q' hq'
      have h := hS q hq
      have h' := (hS q' hq').shift
      rw [show (q.1 : ℤ) + q.2 = q'.1 + q'.2 + N by exact_mod_cast he] at h
      have := cos_d_inj h.1 h.2.1 h'.1 h'.2.1 (h.2.2.2.symm.trans h'.2.2.2)
      omega
    intro q hq q' hq' he
    have hq := mem_coe.1 hq
    have hq' := mem_coe.1 hq'
    obtain ⟨a, b, -⟩ := hQ q hq
    obtain ⟨a', b', -⟩ := hQ q' hq'
    simp only at he
    have hsum : q.1 + q.2 = q'.1 + q'.2 := by
      have c1 : (q.1 + q.2) % N = if q.1 + q.2 < N then q.1 + q.2 else q.1 + q.2 - N := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have c2 : (q'.1 + q'.2) % N =
          if q'.1 + q'.2 < N then q'.1 + q'.2 else q'.1 + q'.2 - N := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [c1, c2] at he
      split_ifs at he
      · exact he
      · exact (aux q' hq' q hq (by omega)).elim
      · exact (aux q hq q' hq' (by omega)).elim
      · omega
    have h := hS q hq
    have h' := hS q' hq'
    rw [show (q.1 : ℤ) + q.2 = q'.1 + q'.2 by exact_mod_cast hsum] at h
    have := cos_d_inj h.1 h.2.1 h'.1 h'.2.1 (h.2.2.2.symm.trans h'.2.2.2)
    ext <;> omega
  rw [← card_image_of_injOn hinj]
  have hG : ∀ k ∈ Q.image (fun q : ℕ × ℕ => (q.1 + q.2) % N),
      k < N ∧ ∃ d, Sol N ρ α ((k : ℕ) : ℤ) d := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
    obtain ⟨a, b, -⟩ := hQ q hq
    have h := hS q hq
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    by_cases hlt : q.1 + q.2 < N
    · simp only [Nat.mod_eq_of_lt hlt]
      exact ⟨_, by push_cast; exact h⟩
    · have e : (q.1 + q.2) % N = q.1 + q.2 - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [e]
      refine ⟨_, Sol.shift' (d := (q.2 : ℤ) - q.1) ?_⟩
      rw [show ((q.1 + q.2 - N : ℕ) : ℤ) + N = q.1 + q.2 by omega]
      exact h
  rcases lt_trichotomy ρ 1 with h | h | h
  · exact good_in hN hr0 h _ hG
  · subst h
    have : Q.image (fun q : ℕ × ℕ => (q.1 + q.2) % N) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨-, d, hd⟩ := hG k hk
      exact no_good_one (hv rfl) hd
    rw [this]; simp
  · exact good_out hN h _ hG

/-! ### The statement for lines -/

/-- Direction of the `i`-th normal. -/
noncomputable def ang (N : ℕ) (φ : ℝ) (i : ℕ) : ℝ := φ + 2 * π * i / N

/-- A point `(X : Y : Z)` on star lines `i < j` is `w (cos s, sin s, cos δ / r)`. -/
lemma meet {N i j : ℕ} {φ r X Y Z : ℝ} (hij : i < j) (hj : j < N) (hr : r ≠ 0)
    (h1 : cos (ang N φ i) * X + sin (ang N φ i) * Y = r * Z)
    (h2 : cos (ang N φ j) * X + sin (ang N φ j) * Y = r * Z) :
    ∃ w, X = w * cos (φ + π * (i + j) / N) ∧ Y = w * sin (φ + π * (i + j) / N) ∧
      Z = w * (cos (π * (j - i) / N) / r) := by
  have hs : 0 < sin (π * ((j : ℝ) - i) / N) := by
    have := sin_d (N := N) (d := (j : ℤ) - i) (by omega) (by omega)
    push_cast at this; exact this
  set s := φ + π * ((i : ℝ) + j) / N with hsdef
  set δ := π * ((j : ℝ) - i) / N with hd
  have e1 : ang N φ i = s - δ := by rw [ang, hsdef, hd]; ring
  have e2 : ang N φ j = s + δ := by rw [ang, hsdef, hd]; ring
  rw [e1, cos_sub, sin_sub] at h1
  rw [e2, cos_add s δ, sin_add s δ] at h2
  have k1 : cos s * Y - sin s * X = 0 := by
    have : sin δ * (cos s * Y - sin s * X) = 0 := by linear_combination (h2 - h1) / 2
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  have k2 : (cos s * X + sin s * Y) * cos δ = r * Z := by linear_combination (h2 + h1) / 2
  have p := sin_sq_add_cos_sq s
  refine ⟨cos s * X + sin s * Y, ?_, ?_, ?_⟩
  · linear_combination (-X) * p - sin s * k1
  · linear_combination (-Y) * p + cos s * k1
  · field_simp; linarith

/-- **Lemma 3.3** (homogeneous form, points at infinity allowed). The star consists of the
`N ≥ 5` lines `cos θ_i x + sin θ_i y = r z`, `θ_i = φ + 2πi/N`. The line `a x + b y = c z` is not
the line at infinity, does not pass through `O = (0:0:1)` and is not a line of the star. Then at
most `2N/5` of its points lie on two lines of the star. -/
theorem star_bound {ι : Type*} {N : ℕ} (hN : 5 ≤ N) {φ r a b c : ℝ} (hr : r ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0)
    (hl : ∀ i < N, ¬ ∃ t : ℝ, a = t * cos (ang N φ i) ∧ b = t * sin (ang N φ i) ∧ c = t * r)
    (T : Finset ι) (X Y Z : ι → ℝ)
    (hne : ∀ p ∈ T, X p ≠ 0 ∨ Y p ≠ 0 ∨ Z p ≠ 0)
    (hdiff : ∀ p ∈ T, ∀ q ∈ T,
      (∃ t : ℝ, X q = t * X p ∧ Y q = t * Y p ∧ Z q = t * Z p) → p = q)
    (hon : ∀ p ∈ T, a * X p + b * Y p = c * Z p)
    (hT : ∀ p ∈ T, ∃ i < N, ∃ j < N, i ≠ j ∧
      cos (ang N φ i) * X p + sin (ang N φ i) * Y p = r * Z p ∧
      cos (ang N φ j) * X p + sin (ang N φ j) * Y p = r * Z p) :
    5 * #T ≤ 2 * N := by
  classical
  -- polar form of the pole of the line
  set P : ℂ := ⟨r * a / c, r * b / c⟩ with hP
  have hP0 : P ≠ 0 := by
    intro h
    have h1 : r * a / c = 0 := congrArg Complex.re h
    have h2 : r * b / c = 0 := congrArg Complex.im h
    rcases hab with h | h
    · exact div_ne_zero (mul_ne_zero hr h) hc h1
    · exact div_ne_zero (mul_ne_zero hr h) hc h2
  set ρ := ‖P‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hP0
  have hA : r * a / c = ρ * cos P.arg := (Complex.norm_mul_cos_arg P).symm
  have hB : r * b / c = ρ * sin P.arg := (Complex.norm_mul_sin_arg P).symm
  set ψ := P.arg
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hv : ρ = 1 → ∀ e : ℤ, cos (φ - ψ + 2 * π * e / N) ≠ 1 := by
    intro h1 e he
    rw [h1, one_mul] at hA hB
    have m0 := Int.emod_nonneg e (b := (N : ℤ)) (by omega)
    have m1 := Int.emod_lt_of_pos e (b := (N : ℤ)) (by omega)
    obtain ⟨i, hie⟩ := Int.eq_ofNat_of_zero_le m0
    have hdm : (e : ℝ) = i + N * (e / N : ℤ) := by
      have := Int.emod_add_mul_ediv e N
      rw [hie] at this
      exact_mod_cast this.symm
    have e1 : φ - ψ + 2 * π * e / N = (ang N φ i - ψ) + (e / N : ℤ) * (2 * π) := by
      rw [ang, hdm]; field_simp; ring
    rw [e1, cos_add_int_mul_two_pi, cos_sub] at he
    have p1 := sin_sq_add_cos_sq (ang N φ i)
    have p2 := sin_sq_add_cos_sq ψ
    have hz : (cos (ang N φ i) - cos ψ) ^ 2 + (sin (ang N φ i) - sin ψ) ^ 2 = 0 := by
      linear_combination p1 + p2 - 2 * he
    have c1 : cos ψ = cos (ang N φ i) := by
      nlinarith [sq_nonneg (cos (ang N φ i) - cos ψ), sq_nonneg (sin (ang N φ i) - sin ψ)]
    have c2 : sin ψ = sin (ang N φ i) := by
      nlinarith [sq_nonneg (cos (ang N φ i) - cos ψ), sq_nonneg (sin (ang N φ i) - sin ψ)]
    refine hl i (by omega) ⟨c / r, ?_, ?_, ?_⟩
    · rw [← c1, ← hA]; field_simp
    · rw [← c2, ← hB]; field_simp
    · field_simp
  have hT' : ∀ p ∈ T, ∃ i j : ℕ, ∃ w : ℝ, i < j ∧ j < N ∧ w ≠ 0 ∧
      X p = w * cos (φ + π * (i + j) / N) ∧ Y p = w * sin (φ + π * (i + j) / N) ∧
      Z p = w * (cos (π * (j - i) / N) / r) := by
    intro p hp
    have fin : ∀ i j : ℕ, i < j → j < N →
        cos (ang N φ i) * X p + sin (ang N φ i) * Y p = r * Z p →
        cos (ang N φ j) * X p + sin (ang N φ j) * Y p = r * Z p → ∃ w, i < j ∧ j < N ∧ w ≠ 0 ∧
        X p = w * cos (φ + π * (i + j) / N) ∧ Y p = w * sin (φ + π * (i + j) / N) ∧
        Z p = w * (cos (π * (j - i) / N) / r) := by
      intro i j hij hj h1 h2
      obtain ⟨w, x, y, z⟩ := meet hij hj hr h1 h2
      refine ⟨w, hij, hj, ?_, x, y, z⟩
      rintro rfl
      rw [zero_mul] at x y z
      rcases hne p hp with h | h | h
      exacts [h x, h y, h z]
    obtain ⟨i, hi, j, hj, hij, h1, h2⟩ := hT p hp
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, fin i j h hj h1 h2⟩
    · exact ⟨j, i, fin j i h hi h2 h1⟩
  choose! I J w hIJ hJ hw hX hY hZ using hT'
  have hinj : Set.InjOn (fun p => (I p, J p)) (T : Set ι) := by
    intro p hp q hq he
    have hp := mem_coe.1 hp
    have hq := mem_coe.1 hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    have w0 := hw p hp
    refine hdiff p hp q hq ⟨w q / w p, ?_, ?_, ?_⟩
    · rw [hX p hp, hX q hq, e1, e2]; field_simp
    · rw [hY p hp, hY q hq, e1, e2]; field_simp
    · rw [hZ p hp, hZ q hq, e1, e2]; field_simp
  rw [← card_image_of_injOn hinj]
  apply pairs_bound (α := φ - ψ) hN hρ0 hv
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
  refine ⟨hIJ p hp, hJ p hp, ?_⟩
  have h := hon p hp
  rw [hX p hp, hY p hp, hZ p hp] at h
  simp only
  set s := φ + π * ((I p : ℝ) + J p) / N with hs
  set C := cos (π * ((J p : ℝ) - I p) / N)
  have h' : a * cos s + b * sin s = c * (C / r) :=
    mul_left_cancel₀ (hw p hp) (by linear_combination h)
  have e : φ - ψ + π * ((I p : ℝ) + J p) / N = s - ψ := by rw [hs]; ring
  rw [e, cos_sub]
  calc ρ * (cos s * cos ψ + sin s * sin ψ)
      = (ρ * cos ψ) * cos s + (ρ * sin ψ) * sin s := by ring
    _ = r / c * (a * cos s + b * sin s) := by rw [← hA, ← hB]; ring
    _ = C := by rw [h']; field_simp

/-- Affine form: finite points only. -/
theorem star_bound_affine {N : ℕ} (hN : 5 ≤ N) {φ r a b c : ℝ} (hr : r ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0)
    (hl : ∀ i < N, ¬ ∃ t : ℝ, a = t * cos (ang N φ i) ∧ b = t * sin (ang N φ i) ∧ c = t * r)
    (T : Finset (ℝ × ℝ)) (hon : ∀ p ∈ T, a * p.1 + b * p.2 = c)
    (hT : ∀ p ∈ T, ∃ i < N, ∃ j < N, i ≠ j ∧
      cos (ang N φ i) * p.1 + sin (ang N φ i) * p.2 = r ∧
      cos (ang N φ j) * p.1 + sin (ang N φ j) * p.2 = r) :
    5 * #T ≤ 2 * N := by
  refine star_bound hN hr hab hc hl T Prod.fst Prod.snd (fun _ => 1)
    (fun _ _ => Or.inr (Or.inr one_ne_zero)) ?_ (fun p hp => by rw [mul_one]; exact hon p hp)
    (fun p hp => by simpa only [mul_one] using hT p hp)
  rintro p - q - ⟨t, h1, h2, h3⟩
  have : t = 1 := by linarith
  subst this
  ext <;> linarith

/-- Blueprint form (`Main_Few`): a point is (axis `k`, signed inverse distance `q`), the line is
`q = A cos ku + B sin ku`, `u = π/N`, and the star of normal parity `c ∈ {0,1}` at distance `R` has
on axis `k` the double points `q = cos (ju) / R` with `0 < j < N`, `j ≡ k + c mod 2`. A line that is
not the line at infinity and not a star line meets at most `2N/5` axes in such a point. -/
theorem axes_bound {N c : ℕ} (hN : 5 ≤ N) (hc : c < 2) {R A B : ℝ} (hR : R ≠ 0)
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (hl : ∀ g : ℤ, g % 2 = c → ¬ (A = cos (π * g / N) / R ∧ B = sin (π * g / N) / R))
    (G : Finset ℕ) (hG : ∀ k ∈ G, k < N ∧ ∃ j : ℕ, 0 < j ∧ j < N ∧ j % 2 = (k + c) % 2 ∧
      A * cos (π * k / N) + B * sin (π * k / N) = cos (π * j / N) / R) :
    5 * #G ≤ 2 * N := by
  classical
  set P : ℂ := ⟨R * A, R * B⟩ with hP
  have hP0 : P ≠ 0 := by
    intro h
    have h1 : R * A = 0 := congrArg Complex.re h
    have h2 : R * B = 0 := congrArg Complex.im h
    rcases hAB with h | h
    · exact mul_ne_zero hR h h1
    · exact mul_ne_zero hR h h2
  set ρ := ‖P‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hP0
  have hA : R * A = ρ * cos P.arg := (Complex.norm_mul_cos_arg P).symm
  have hB : R * B = ρ * sin P.arg := (Complex.norm_mul_sin_arg P).symm
  set ψ := P.arg
  set α := -ψ - π * c / N with hα
  have hS : ∀ k ∈ G, ∃ d, Sol N ρ α ((k : ℤ) + c) d := by
    intro k hk
    obtain ⟨-, j, j0, j1, j2, h⟩ := hG k hk
    refine ⟨j, by omega, by omega, by omega, ?_⟩
    have e : α + π * (((k : ℤ) + c : ℤ) : ℝ) / N = π * k / N - ψ := by
      rw [hα]; push_cast; ring
    rw [e, cos_sub]
    push_cast
    calc ρ * (cos (π * k / N) * cos ψ + sin (π * k / N) * sin ψ)
        = (ρ * cos ψ) * cos (π * k / N) + (ρ * sin ψ) * sin (π * k / N) := by ring
      _ = R * (A * cos (π * k / N) + B * sin (π * k / N)) := by rw [← hA, ← hB]; ring
      _ = cos (π * j / N) := by rw [h]; field_simp
  set f : ℕ → ℕ := fun k => if k + c < N then k + c else k + c - N with hf
  have hinj : Set.InjOn f (G : Set ℕ) := by
    intro k hk k' hk' he
    have l := (hG k (mem_coe.1 hk)).1
    have l' := (hG k' (mem_coe.1 hk')).1
    simp only [hf] at he
    split_ifs at he <;> omega
  rw [← card_image_of_injOn hinj]
  have hG' : ∀ k ∈ G.image f, k < N ∧ ∃ d, Sol N ρ α ((k : ℕ) : ℤ) d := by
    intro k hk
    obtain ⟨k, hkG, rfl⟩ := mem_image.1 hk
    have l := (hG k hkG).1
    obtain ⟨d, h⟩ := hS k hkG
    simp only [hf]
    split_ifs with hlt
    · exact ⟨hlt, d, by push_cast; exact h⟩
    · refine ⟨by omega, N - d, Sol.shift' ?_⟩
      rw [show ((k + c - N : ℕ) : ℤ) + N = k + c by omega]
      exact h
  rcases lt_trichotomy ρ 1 with h | h | h
  · exact good_in hN hρ0 h _ hG'
  · have hv : ∀ e : ℤ, cos (α + 2 * π * e / N) ≠ 1 := by
      intro e he
      rw [h, one_mul] at hA hB
      have e1 : α + 2 * π * e / N = π * ((2 * e - c : ℤ) : ℝ) / N - ψ := by
        rw [hα]; push_cast; ring
      rw [e1, cos_sub] at he
      set t := π * ((2 * e - c : ℤ) : ℝ) / N
      have p1 := sin_sq_add_cos_sq t
      have p2 := sin_sq_add_cos_sq ψ
      have hz : (cos t - cos ψ) ^ 2 + (sin t - sin ψ) ^ 2 = 0 := by
        linear_combination p1 + p2 - 2 * he
      have c1 : cos ψ = cos t := by
        nlinarith [sq_nonneg (cos t - cos ψ), sq_nonneg (sin t - sin ψ)]
      have c2 : sin ψ = sin t := by
        nlinarith [sq_nonneg (cos t - cos ψ), sq_nonneg (sin t - sin ψ)]
      refine hl (2 * e - c) (by omega) ⟨?_, ?_⟩
      · change A = cos t / R
        rw [← c1, ← hA]; field_simp
      · change B = sin t / R
        rw [← c2, ← hB]; field_simp
    have : G.image f = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨-, d, hd⟩ := hG' k hk
      rw [h] at hd
      exact no_good_one hv hd
    rw [this]; simp
  · exact good_out hN h _ hG'

/-- `axes_bound` in the notation of `Main_Rings` (`N = 6m`, `u = π / (6m)`): at most `N/2 - 2`. -/
theorem axes_bound_u {m c : ℕ} (hm : 2 ≤ m) (hc : c < 2) {u R A B : ℝ} (hu : u = π / (6 * m))
    (hR : R ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hl : ∀ g : ℤ, g % 2 = c → ¬ (A = cos (g * u) / R ∧ B = sin (g * u) / R))
    (G : Finset ℕ) (hG : ∀ k ∈ G, k < 6 * m ∧ ∃ j : ℕ, 0 < j ∧ j < 6 * m ∧ j % 2 = (k + c) % 2 ∧
      A * cos (k * u) + B * sin (k * u) = cos (j * u) / R) :
    #G ≤ 3 * m - 2 := by
  have e : ∀ x : ℝ, π * x / ((6 * m : ℕ) : ℝ) = x * u := by
    intro x; rw [hu]; push_cast; ring
  have := axes_bound (N := 6 * m) (c := c) (by omega) hc hR hAB
    (fun g hg => by rw [e]; exact hl g hg) G
    (fun k hk => by
      obtain ⟨h1, j, h2, h3, h4, h5⟩ := hG k hk
      exact ⟨h1, j, h2, h3, h4, by rw [e, e]; exact h5⟩)
  omega

/-- The two-star count of the main theorem: `N = 6m ≥ 12` gives at most `N - 4` in total. -/
lemma two_stars {m x y : ℕ} (hm : 2 ≤ m) (hx : 5 * x ≤ 2 * (6 * m)) (hy : 5 * y ≤ 2 * (6 * m)) :
    x ≤ 3 * m - 2 ∧ y ≤ 3 * m - 2 ∧ x + y ≤ 6 * m - 4 := by
  have h1 : x ≤ 3 * m - 2 := by omega
  have h2 : y ≤ 3 * m - 2 := by omega
  omega

end Poly

end S_Poly
section S_OddA_Trig

/-! Theorem 1.3(a), part 1: the angle `u = π / N` for general `N ≥ 8`, the ring values of the two
stars at distances `cos u`, `cos 3u`, their number on each axis, and the feet. -/

open Real

namespace OddA

/-- The angle `π / N`. -/
noncomputable def u (N : ℕ) : ℝ := π / N

variable {N : ℕ}

theorem u_pos (hN : 8 ≤ N) : 0 < u N := by
  unfold u; have : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  positivity
theorem N_u (hN : 8 ≤ N) : N * u N = π := by
  unfold u; have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp
theorem u_le (hN : 8 ≤ N) : 8 * u N ≤ π := by
  have h := N_u hN; have h2 : (8:ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [u_pos hN]

theorem ang_mem (hN : 8 ≤ N) {j : ℕ} (h : j ≤ N) : (j:ℝ) * u N ∈ Set.Icc 0 π := by
  have h1 : (j:ℝ) ≤ N := by exact_mod_cast h
  have := u_pos hN
  exact ⟨by positivity, by rw [← N_u hN]; nlinarith⟩

theorem cos_lt (hN : 8 ≤ N) {i j : ℕ} (hij : i < j) (hj : j ≤ N) : cos (j * u N) < cos (i * u N) := by
  apply strictAntiOn_cos (ang_mem hN (by omega)) (ang_mem hN hj)
  have : (i:ℝ) < j := by exact_mod_cast hij
  have := u_pos hN; nlinarith

theorem cos_refl (hN : 8 ≤ N) {i j : ℕ} (h : i + j = N) : cos (i * u N) = - cos (j * u N) := by
  have h1 : (i:ℝ) + j = N := by exact_mod_cast h
  rw [← cos_pi_sub, ← N_u hN, ← h1]; congr 1; ring

theorem cos_lt_one (hN : 8 ≤ N) {j : ℕ} (h0 : 0 < j) (hj : j < N) : cos (j * u N) < 1 := by
  simpa using cos_lt hN h0 hj.le
theorem neg_one_lt_cos (hN : 8 ≤ N) {j : ℕ} (h0 : 0 < j) (hj : j < N) : -1 < cos (j * u N) := by
  rw [cos_refl hN (by omega : j + (N - j) = N)]
  linarith [cos_lt_one hN (by omega : 0 < N - j) (by omega)]

/-- The distances of the two stars. -/
noncomputable def d1 (N : ℕ) : ℝ := cos ((1:ℕ) * u N)
noncomputable def d3 (N : ℕ) : ℝ := cos ((3:ℕ) * u N)

theorem d3_pos (hN : 8 ≤ N) : 0 < d3 N := by
  have := u_le hN; have := u_pos hN
  apply cos_pos_of_mem_Ioo; push_cast; constructor <;> linarith
theorem d3_lt (hN : 8 ≤ N) : d3 N < d1 N := cos_lt hN (by omega) (by omega)
theorem d1_pos (hN : 8 ≤ N) : 0 < d1 N := (d3_pos hN).trans (d3_lt hN)
theorem d1_lt (hN : 8 ≤ N) : d1 N < 1 := cos_lt_one hN (by omega) (by omega)

/-- `j` with `0 < j < N` and the parity of `p`. -/
def Js (N p : ℕ) : Finset ℕ := (Finset.range N).filter fun j => 0 < j ∧ j % 2 = p % 2
theorem mem_Js {p j : ℕ} : j ∈ Js N p ↔ j < N ∧ 0 < j ∧ j % 2 = p % 2 := by simp [Js]

/-- Ring values on axis `k` of the star at distance `d` with even normals (`0` = infinity). -/
noncomputable def Rg (N : ℕ) (d : ℝ) (k : ℕ) : Finset ℝ := (Js N k).image fun j : ℕ => cos (j * u N) / d
/-- All ring values on axis `k`. -/
noncomputable def R (N k : ℕ) : Finset ℝ := Rg N (d1 N) k ∪ Rg N (d3 N) k

theorem mem_Rg {d x : ℝ} {k : ℕ} : x ∈ Rg N d k ↔ ∃ j ∈ Js N k, x = cos (j * u N) / d := by
  simp only [Rg, Finset.mem_image, eq_comm]

/-- At most `N - 2` ring values on each axis. -/
theorem card_R (hN : 8 ≤ N) (h2 : N % 2 = 0) (k : ℕ) : (R N k).card ≤ N - 2 := by
  have c (d : ℝ) : (Rg N d k).card ≤ (Js N k).card := Finset.card_image_le
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have : (Js N k).card ≤ N / 2 - 1 := by
      have h : Js N k ⊆ (Finset.range (N / 2 - 1)).image fun i => 2 * i + 2 := by
        intro j hj; rw [mem_Js] at hj; rw [Finset.mem_image]
        exact ⟨j / 2 - 1, by rw [Finset.mem_range]; omega, by omega⟩
      exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
    have := Finset.card_union_le (Rg N (d1 N) k) (Rg N (d3 N) k)
    have := c (d1 N); have := c (d3 N)
    unfold R; omega
  · have h0 : (Js N k).card ≤ N / 2 := by
      have h : Js N k ⊆ (Finset.range (N / 2)).image fun i => 2 * i + 1 := by
        intro j hj; rw [mem_Js] at hj; rw [Finset.mem_image]
        exact ⟨j / 2, by rw [Finset.mem_range]; omega, by omega⟩
      exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
    have hsub : ({3, N - 3} : Finset ℕ) ⊆ Js N k := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rw [mem_Js]; omega
    have h1 : (Js N k \ {3, N - 3}).card ≤ N / 2 - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (by omega)]; omega
    have hs : R N k ⊆ Rg N (d1 N) k ∪ (Js N k \ {3, N - 3}).image fun j : ℕ => cos (j * u N) / d3 N := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨j, hj, rfl⟩ := mem_Rg.1 h
        have e1 := (d1_pos hN).ne'; have e3 := (d3_pos hN).ne'
        by_cases a : j = 3
        · refine Finset.mem_union_left _ (mem_Rg.2 ⟨1, mem_Js.2 (by omega), ?_⟩)
          subst a; exact (div_self e3).trans (div_self e1).symm
        by_cases b : j = N - 3
        · refine Finset.mem_union_left _ (mem_Rg.2 ⟨N - 1, mem_Js.2 (by omega), ?_⟩)
          rw [cos_refl hN (by omega : j + 3 = N), cos_refl hN (by omega : (N - 1) + 1 = N)]
          rw [neg_div, neg_div]
          exact congrArg Neg.neg ((div_self e3).trans (div_self e1).symm)
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, ?_, rfl⟩)
          simp [hj, a, b]
    have := Finset.card_le_card hs
    have := Finset.card_union_le (Rg N (d1 N) k)
      ((Js N k \ {3, N - 3}).image fun j : ℕ => cos (j * u N) / d3 N)
    have h3 : ((Js N k \ {3, N - 3}).image fun j : ℕ => cos (j * u N) / d3 N).card ≤ _ :=
      Finset.card_image_le
    have := c (d1 N)
    omega

/-- The one coincidence that has to be excluded for the feet. -/
theorem foot_aux (hN : 8 ≤ N) {j : ℕ} (hj : j < N) (h0 : 0 < j) (he : j % 2 = 0) :
    d1 N * cos (j * u N) ≠ d3 N := by
  have e : cos ((j + 1 : ℕ) * u N) + cos ((j - 1 : ℕ) * u N) = 2 * (d1 N * cos (j * u N)) := by
    have a : ((j + 1 : ℕ):ℝ) * u N = j * u N + (1:ℕ) * u N := by push_cast; ring
    have b : ((j - 1 : ℕ):ℝ) * u N = j * u N - (1:ℕ) * u N := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [a, b, cos_add, cos_sub]; unfold d1; ring
  intro h
  rw [h] at e
  rcases (by omega : j = 2 ∨ 4 ≤ j) with rfl | h4
  · have := d3_lt hN
    unfold d1 d3 at *; norm_num at *; linarith
  · have h1 : cos ((j + 1 : ℕ) * u N) < d3 N := cos_lt hN (by omega) (by omega)
    have h2 : cos ((j - 1 : ℕ) * u N) ≤ d3 N := by
      rcases (by omega : j - 1 = 3 ∨ 3 < j - 1) with h | h
      · rw [h]; rfl
      · exact (cos_lt hN h (by omega)).le
    linarith

/-- The feet `± 1/d` on an even axis are not ring values. -/
theorem foot_notMem (hN : 8 ≤ N) (h2 : N % 2 = 0) {k : ℕ} (hk : k % 2 = 0) {x d : ℝ}
    (hd : d = d1 N ∨ d = d3 N) (hx : x ^ 2 = 1) : x / d ∉ R N k := by
  have p1 := d1_pos hN; have p3 := d3_pos hN; have l := d3_lt hN
  intro h
  have key : ∃ j ∈ Js N k, ∃ d', (d' = d1 N ∨ d' = d3 N) ∧ x / d = cos (j * u N) / d' := by
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨j, hj, h⟩ := mem_Rg.1 h; exact ⟨j, hj, _, Or.inl rfl, h⟩
    · obtain ⟨j, hj, h⟩ := mem_Rg.1 h; exact ⟨j, hj, _, Or.inr rfl, h⟩
  obtain ⟨j, hj, d', hd', h⟩ := key
  rw [mem_Js] at hj
  have a := cos_lt_one hN hj.2.1 hj.1
  have b := neg_one_lt_cos hN hj.2.1 hj.1
  have f1 := foot_aux hN hj.1 hj.2.1 (by omega)
  have f2 := foot_aux hN (by omega : N - j < N) (by omega) (by omega)
  rw [cos_refl hN (by omega : (N - j) + j = N)] at f2
  have hxx : x = 1 ∨ x = -1 := by simpa using hx
  rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;>
    rw [div_eq_div_iff (by positivity) (by positivity)] at h <;>
    rcases hxx with rfl | rfl
  all_goals first
    | (apply f1; linarith)
    | (apply f2; linarith)
    | nlinarith

end OddA
end S_OddA_Trig
section S_OddA_Core

/-! Theorem 1.3(a), part 2: from the `(k,q)` description to vectors in `ℝ³`.
This is `Main_Core.lean` with `6 m` replaced by a general `N ≥ 8`, and with all `N` axes used. -/

open Real Matrix

namespace OddA
variable {N : ℕ}

theorem sin_diff_ne (hN : 8 ≤ N) {k k' : ℕ} (hk : k < N) (hk' : k' < N) (h : k ≠ k') :
    sin (k * u N) * cos (k' * u N) - cos (k * u N) * sin (k' * u N) ≠ 0 := by
  rw [← sin_sub]
  have hu := u_pos hN
  have h1 := ang_mem hN hk.le; have h2 := ang_mem hN hk'.le
  have l1 : (k:ℝ) * u N < π := by
    rw [← N_u hN]; have : (k:ℝ) < N := by exact_mod_cast hk
    nlinarith
  have l2 : (k':ℝ) * u N < π := by
    rw [← N_u hN]; have : (k':ℝ) < N := by exact_mod_cast hk'
    nlinarith
  rw [ne_eq, sin_eq_zero_iff_of_lt_of_lt (by linarith [h1.1, h2.1]) (by linarith [h1.1, h2.1]), ← sub_mul,
    mul_eq_zero, not_or]
  exact ⟨by rw [sub_eq_zero]; exact_mod_cast h, hu.ne'⟩

noncomputable def pt (N k : ℕ) (q : ℝ) : Fin 3 → ℝ := ![cos (k * u N), sin (k * u N), q]
def org : Fin 3 → ℝ := ![0, 0, 1]
noncomputable def ax (N k : ℕ) : Fin 3 → ℝ := ![-sin (k * u N), cos (k * u N), 0]
def ln (l : ℝ × ℝ) : Fin 3 → ℝ := ![l.1, l.2, -1]

theorem pt_inj (hN : 8 ≤ N) {k k' : ℕ} {q q' c : ℝ} (hk : k < N) (hk' : k' < N)
    (h : pt N k' q' = c • pt N k q) : k = k' ∧ (c = 1 ∧ q' = q) := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [pt] at h0 h1 h2
  have : k = k' := by
    by_contra hne
    apply sin_diff_ne hN hk hk' hne
    rw [h0, h1]; ring
  subst this
  have hc : c = 1 := by
    have := sin_sq_add_cos_sq (k * u N)
    have e : c * (sin (k * u N) ^ 2 + cos (k * u N) ^ 2) = 1 := by
      linear_combination this - sin (k * u N) * h1 - cos (k * u N) * h0
    rw [this] at e; linarith
  exact ⟨rfl, hc, by rw [h2, hc, one_mul]⟩

theorem sc_ne (x : ℝ) : ¬ (cos x = 0 ∧ sin x = 0) := by
  rintro ⟨h1, h2⟩; have := sin_sq_add_cos_sq x; rw [h1, h2] at this; norm_num at this

/-- The set of points as vectors. -/
noncomputable def Pts (N : ℕ) (S : ℕ → Finset ℝ) : Finset (Fin 3 → ℝ) :=
  insert org (((Finset.range N).sigma S).image fun x => pt N x.1 x.2)

theorem mem_Pts {S : ℕ → Finset ℝ} {p : Fin 3 → ℝ} :
    p ∈ Pts N S ↔ p = org ∨ ∃ k < N, ∃ q ∈ S k, p = pt N k q := by
  simp only [Pts, Finset.mem_insert, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Sigma.exists]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, q, ⟨hk, hq⟩, rfl⟩; exact ⟨k, hk, q, hq, rfl⟩
  · rintro ⟨k, hk, q, hq, rfl⟩; exact ⟨k, q, ⟨hk, hq⟩, rfl⟩

theorem org_ne_pt (k : ℕ) (q c : ℝ) : org ≠ c • pt N k q ∧ pt N k q ≠ c • org := by
  constructor <;> intro h
  · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp [pt, org] at h0 h1 h2
    rcases h0 with h0 | h0
    · simp [h0] at h2
    · rcases h1 with h1 | h1
      · simp [h1] at h2
      · exact sc_ne _ ⟨h0, h1⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [pt, org] at h0 h1
    exact sc_ne _ ⟨h0, h1⟩

theorem card_Pts (hN : 8 ≤ N) (S : ℕ → Finset ℝ) :
    (Pts N S).card = ∑ k ∈ Finset.range N, (S k).card + 1 := by
  unfold Pts
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_sigma]
  · rintro ⟨k, q⟩ hx ⟨k', q'⟩ hy h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at hx hy
    obtain ⟨rfl, -, rfl⟩ := pt_inj hN hx.1 hy.1 (c := 1) (by rw [one_smul]; exact h.symm)
    rfl
  · simp only [Finset.mem_image, not_exists, not_and]
    intro x _ h
    exact (org_ne_pt x.1 x.2 1).1 (by rw [one_smul]; exact h.symm)

theorem ln_org (l : ℝ × ℝ) : ln l ⬝ᵥ org ≠ 0 := by rw [Transfer.dot3]; simp [ln, org]
theorem ln_pt (l : ℝ × ℝ) (k : ℕ) (q : ℝ) :
    ln l ⬝ᵥ pt N k q = 0 ↔ l.1 * cos (k * u N) + l.2 * sin (k * u N) = q := by
  rw [Transfer.dot3]; simp [ln, pt]; constructor <;> intro h <;> linarith

/-- Number of points on a line not through the centre. -/
theorem ncard_ln (hN : 8 ≤ N) (S : ℕ → Finset ℝ) (l : ℝ × ℝ) :
    {p | p ∈ Pts N S ∧ ln l ⬝ᵥ p = 0}.ncard =
      ((Finset.range N).filter fun k : ℕ => l.1 * cos (k * u N) + l.2 * sin (k * u N) ∈ S k).card := by
  have : {p | p ∈ Pts N S ∧ ln l ⬝ᵥ p = 0} =
      (((Finset.range N).filter fun k : ℕ => l.1 * cos (k * u N) + l.2 * sin (k * u N) ∈ S k).image
        fun k : ℕ => pt N k (l.1 * cos (k * u N) + l.2 * sin (k * u N)) : Finset _) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_Pts, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨rfl | ⟨k, hk, q, hq, rfl⟩, h⟩
      · exact absurd h (ln_org l)
      · rw [ln_pt] at h; subst h; exact ⟨k, ⟨hk, hq⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hq⟩, rfl⟩
      exact ⟨Or.inr ⟨k, hk, _, hq, rfl⟩, (ln_pt _ _ _).2 rfl⟩
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro k hk k' hk' h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk hk'
  exact (pt_inj hN hk.1 hk'.1 (c := 1) (by rw [one_smul]; exact h.symm)).1

/-- A line through the centre with a point on axis `k` contains the points of axis `k` and the centre. -/
theorem ncard_ax (hN : 8 ≤ N) (S : ℕ → Finset ℝ) {k : ℕ} (hk : k < N) (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (h2 : v 2 = 0) (hvk : v 0 * cos (k * u N) + v 1 * sin (k * u N) = 0) :
    {p | p ∈ Pts N S ∧ v ⬝ᵥ p = 0}.ncard = (S k).card + 1 := by
  have only : ∀ k' < N, v 0 * cos (k' * u N) + v 1 * sin (k' * u N) = 0 → k' = k := by
    intro k' hk' h
    by_contra hne
    have hd := sin_diff_ne hN hk' hk hne
    have e0 : v 0 * (sin (k' * u N) * cos (k * u N) - cos (k' * u N) * sin (k * u N)) = 0 := by
      linear_combination sin (k' * u N) * hvk - sin (k * u N) * h
    have e1 : v 1 * (sin (k' * u N) * cos (k * u N) - cos (k' * u N) * sin (k * u N)) = 0 := by
      linear_combination cos (k * u N) * h - cos (k' * u N) * hvk
    apply hv
    ext i; fin_cases i
    · exact (mul_eq_zero.1 e0).resolve_right hd
    · exact (mul_eq_zero.1 e1).resolve_right hd
    · exact h2
  have dp : ∀ k' q, v ⬝ᵥ pt N k' q = v 0 * cos (k' * u N) + v 1 * sin (k' * u N) := by
    intro k' q; rw [Transfer.dot3, h2]; simp [pt]
  have : {p | p ∈ Pts N S ∧ v ⬝ᵥ p = 0} = (insert org ((S k).image (pt N k)) : Finset _) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_Pts, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨rfl | ⟨k', hk', q, hq, rfl⟩, h⟩
      · left; rfl
      · rw [dp] at h; obtain rfl := only k' hk' h; right; exact ⟨q, hq, rfl⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨Or.inl rfl, by rw [Transfer.dot3, h2]; simp [org]⟩
      · exact ⟨Or.inr ⟨k, hk, q, hq, rfl⟩, by rw [dp, hvk]⟩
  rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro q q' h
    have := congrFun h 2
    simpa [pt] using this
  · simp only [Finset.mem_image, not_exists, not_and]
    intro q _ h
    exact (org_ne_pt k q 1).1 (by rw [one_smul]; exact h.symm)

/-- Covectors: the `N` axes and the lines `(A,B) ∈ Λ`. -/
noncomputable def Cov (N : ℕ) (Λ : Finset (ℝ × ℝ)) : Finset (Fin 3 → ℝ) :=
  ((Finset.range N).image (ax N)) ∪ Λ.image ln

theorem ax_ne (k : ℕ) : ax N k ≠ 0 := by
  intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [ax] at h0 h1; exact sc_ne _ ⟨h1, h0⟩
theorem ln_ne (l : ℝ × ℝ) : ln l ≠ 0 := by
  intro h; have h2 := congrFun h 2; simp [ln] at h2

theorem ax_ax (hN : 8 ≤ N) {k k' : ℕ} {c : ℝ} (hk : k < N) (hk' : k' < N)
    (h : ax N k' = c • ax N k) : k = k' := by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [ax] at h0 h1
  by_contra hne
  apply sin_diff_ne hN hk hk' hne
  rw [h1, h0]; ring
theorem ln_ln {l l' : ℝ × ℝ} {c : ℝ} (h : ln l' = c • ln l) : l = l' := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [ln] at h0 h1 h2
  subst h2
  ext <;> simp [h0, h1]
theorem ax_ln (k : ℕ) (l : ℝ × ℝ) (c : ℝ) : ax N k ≠ c • ln l ∧ ln l ≠ c • ax N k := by
  constructor <;> intro h
  · have h2 := congrFun h 2
    simp [ax, ln] at h2
    exact ax_ne k (by rw [h, h2, zero_smul])
  · have h2 := congrFun h 2
    simp [ax, ln] at h2

theorem card_Cov (hN : 8 ≤ N) (Λ : Finset (ℝ × ℝ)) : (Cov N Λ).card = N + Λ.card := by
  unfold Cov
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_range]
  · intro l l' h; exact ln_ln (c := 1) (by rw [one_smul]; exact h.symm)
  · intro k hk k' hk' h
    simp at hk hk'
    exact ax_ax hN hk hk' (c := 1) (by rw [one_smul]; exact h.symm)
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨k, _, rfl⟩ l _ h
    exact (ax_ln k l 1).1 (by rw [one_smul]; exact h.symm)

theorem mem_Cov {Λ : Finset (ℝ × ℝ)} {w : Fin 3 → ℝ} :
    w ∈ Cov N Λ ↔ (∃ k < N, w = ax N k) ∨ ∃ l ∈ Λ, w = ln l := by
  simp only [Cov, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h, rfl⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h, rfl⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h, rfl⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h, rfl⟩

/-- What the `(k,q)` description has to provide. -/
structure Data (N : ℕ) (S : ℕ → Finset ℝ) (Λ : Finset (ℝ × ℝ)) : Prop where
  axis : ∀ k < N, (S k).card = N - 2
  line : ∀ l ∈ Λ, ((Finset.range N).filter
    fun k : ℕ => l.1 * cos (k * u N) + l.2 * sin (k * u N) ∈ S k).card = N - 1

theorem Data.cardP (hN : 8 ≤ N) {S : ℕ → Finset ℝ} {Λ : Finset (ℝ × ℝ)} (D : Data N S Λ) :
    (Pts N S).card = (N - 1) ^ 2 := by
  rw [card_Pts hN, Finset.sum_congr rfl (fun k hk => D.axis k (Finset.mem_range.1 hk)),
    Finset.sum_const, Finset.card_range]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 8 + t - 1 = t + 7 by omega, show 8 + t - 2 = t + 6 by omega, smul_eq_mul]
  ring

theorem Data.count (hN : 8 ≤ N) {S : ℕ → Finset ℝ} {Λ : Finset (ℝ × ℝ)} (D : Data N S Λ) :
    ∀ w ∈ Cov N Λ, {p | p ∈ Pts N S ∧ w ⬝ᵥ p = 0}.ncard = N - 1 := by
  intro w hw
  rcases mem_Cov.1 hw with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
  · rw [ncard_ax hN S hk (ax N k) (ax_ne k) (by simp [ax]) (by simp [ax]; ring), D.axis k hk]; omega
  · rw [ncard_ln hN, D.line l hl]

theorem Pts_ne {S : ℕ → Finset ℝ} : ∀ p ∈ Pts N S, p ≠ 0 := by
  intro p hp h
  rcases mem_Pts.1 hp with rfl | ⟨k, _, q, _, rfl⟩
  · exact (org_ne_pt (N := N) 0 0 0).1 (by rw [h, zero_smul])
  · exact (org_ne_pt k q 0).2 (by rw [h, zero_smul])

theorem Pts_np (hN : 8 ≤ N) {S : ℕ → Finset ℝ} :
    ∀ p ∈ Pts N S, ∀ q ∈ Pts N S, p ≠ q → ∀ c : ℝ, q ≠ c • p := by
  intro p hp p' hp' hne c h
  rcases mem_Pts.1 hp with rfl | ⟨k, hk, q, _, rfl⟩ <;>
    rcases mem_Pts.1 hp' with rfl | ⟨k', hk', q', _, rfl⟩
  · exact hne rfl
  · exact (org_ne_pt _ _ _).2 h
  · exact (org_ne_pt _ _ _).1 h
  · obtain ⟨rfl, -, rfl⟩ := pt_inj hN hk hk' h; exact hne rfl

theorem Cov_ne {Λ : Finset (ℝ × ℝ)} : ∀ w ∈ Cov N Λ, w ≠ 0 := by
  intro w hw
  rcases mem_Cov.1 hw with ⟨k, _, rfl⟩ | ⟨l, _, rfl⟩
  · exact ax_ne k
  · exact ln_ne l

theorem Cov_np (hN : 8 ≤ N) {Λ : Finset (ℝ × ℝ)} :
    ∀ w ∈ Cov N Λ, ∀ z ∈ Cov N Λ, w ≠ z → ∀ c : ℝ, z ≠ c • w := by
  intro p hp p' hp' hne c h
  rcases mem_Cov.1 hp with ⟨k, hk, rfl⟩ | ⟨l, _, rfl⟩ <;>
    rcases mem_Cov.1 hp' with ⟨k', hk', rfl⟩ | ⟨l', _, rfl⟩
  · exact hne (by rw [ax_ax hN hk hk' h])
  · exact (ax_ln _ _ _).2 h
  · exact (ax_ln _ _ _).1 h
  · exact hne (by rw [ln_ln h])

theorem Data.max (hN : 8 ≤ N) {S : ℕ → Finset ℝ} {Λ : Finset (ℝ × ℝ)} (D : Data N S Λ)
    (H : ∀ l ∉ Λ, ((Finset.range N).filter
      fun k : ℕ => l.1 * cos (k * u N) + l.2 * sin (k * u N) ∈ S k).card ≤ N - 1) :
    ∀ v : Fin 3 → ℝ, v ≠ 0 → {p | p ∈ Pts N S ∧ v ⬝ᵥ p = 0}.ncard ≤ N - 1 := by
  intro v hv
  by_cases h2 : v 2 = 0
  · by_cases hk : ∃ k < N, v 0 * cos (k * u N) + v 1 * sin (k * u N) = 0
    · obtain ⟨k, hk, h⟩ := hk
      rw [ncard_ax hN S hk v hv h2 h, D.axis k hk]; omega
    · have : {p | p ∈ Pts N S ∧ v ⬝ᵥ p = 0} ⊆ {org} := by
        rintro p ⟨hp, h⟩
        rcases mem_Pts.1 hp with rfl | ⟨k, hk', q, _, rfl⟩
        · rfl
        · exact absurd ⟨k, hk', by rw [Transfer.dot3, h2] at h; simpa [pt] using h⟩ hk
      have := Set.ncard_le_ncard this
      rw [Set.ncard_singleton] at this; omega
  · have : {p | p ∈ Pts N S ∧ v ⬝ᵥ p = 0} =
        {p | p ∈ Pts N S ∧ ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ p = 0} := by
      ext p
      refine and_congr_right fun _ => ?_
      have : v ⬝ᵥ p = -v 2 * (ln (-v 0 / v 2, -v 1 / v 2) ⬝ᵥ p) := by
        rw [Transfer.dot3, Transfer.dot3]; simp [ln]; field_simp; ring
      rw [this, mul_eq_zero, or_iff_right (neg_ne_zero.2 h2)]
    rw [this, ncard_ln hN]
    by_cases hl : (-v 0 / v 2, -v 1 / v 2) ∈ Λ
    · exact (D.line _ hl).le
    · exact H _ hl

end OddA
end S_OddA_Core
section S_OddA_Generic

/-! Theorem 1.3(a), part 3: completing the axes by generic points, one at a time. -/

open Real

namespace OddA
variable {N : ℕ}

/-- Value of the line `l` on axis `k`. -/
noncomputable def val (N : ℕ) (l : ℝ × ℝ) (k : ℕ) : ℝ := l.1 * cos (k * u N) + l.2 * sin (k * u N)

/-- The axes on which `l` meets the set given by `P`. -/
noncomputable def on (N : ℕ) (P : ℕ → Finset ℝ) (l : ℝ × ℝ) : Finset ℕ :=
  (Finset.range N).filter fun k : ℕ => val N l k ∈ P k

theorem mem_on {P : ℕ → Finset ℝ} {l : ℝ × ℝ} {k : ℕ} : k ∈ on N P l ↔ k < N ∧ val N l k ∈ P k := by
  simp [on]

/-- The value on axis `b` of the line through `(k₁,q₁)` and `(k₂,q₂)`. -/
noncomputable def join (N b : ℕ) (x y : Σ _ : ℕ, ℝ) : ℝ :=
  (x.2 * (sin (y.1 * u N) * cos (b * u N) - cos (y.1 * u N) * sin (b * u N))
    - y.2 * (sin (x.1 * u N) * cos (b * u N) - cos (x.1 * u N) * sin (b * u N)))
    / (sin (y.1 * u N) * cos (x.1 * u N) - cos (y.1 * u N) * sin (x.1 * u N))

theorem join_eq (hN : 8 ≤ N) (l : ℝ × ℝ) (b : ℕ) {k k' : ℕ} (hk : k < N) (hk' : k' < N) (h : k ≠ k') :
    val N l b = join N b ⟨k, val N l k⟩ ⟨k', val N l k'⟩ := by
  unfold join
  rw [eq_div_iff (sin_diff_ne hN hk' hk h.symm)]
  simp only [val]; ring

/-- `P` is `P₀` with some generic points added: none has a value in `B`, and a line through one of
them meets the set on at most two axes. -/
structure Good (N : ℕ) (P₀ : ℕ → Finset ℝ) (B : Finset ℝ) (P : ℕ → Finset ℝ) : Prop where
  sub : ∀ k, P₀ k ⊆ P k
  card : ∀ k < N, (P k).card ≤ N - 2
  new : ∀ k, ∀ x ∈ P k, x ∉ P₀ k → x ∉ B
  two : ∀ l, ∀ k < N, val N l k ∈ P k → val N l k ∉ P₀ k → (on N P l).card ≤ 2

theorem Good.step (hN : 8 ≤ N) {P₀ P : ℕ → Finset ℝ} {B : Finset ℝ} (G : Good N P₀ B P) {b : ℕ}
    (hb : b < N) (hc : (P b).card < N - 2) :
    ∃ e, e ∉ P b ∧ Good N P₀ B (Function.update P b (insert e (P b))) := by
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (P b ∪ (B ∪
    (((Finset.range N).sigma P) ×ˢ ((Finset.range N).sigma P)).image fun z => join N b z.1 z.2))
  simp only [Finset.mem_union, not_or] at he
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨e, h1, ?_⟩
  have mem : ∀ k x, x ∈ Function.update P b (insert e (P b)) k ↔ x ∈ P k ∨ (k = b ∧ x = e) := by
    intro k x
    by_cases h : k = b
    · subst h; simp [or_comm]
    · simp [h]
  have hon : ∀ l, val N l b ≠ e → on N (Function.update P b (insert e (P b))) l = on N P l := by
    intro l hl; ext k; rw [mem_on, mem_on, mem]
    refine and_congr_right fun _ => or_iff_left ?_
    rintro ⟨rfl, h⟩; exact hl h
  have hon2 : ∀ l, val N l b = e → (on N (Function.update P b (insert e (P b))) l).card ≤ 2 := by
    intro l hl
    have : ((on N (Function.update P b (insert e (P b))) l).erase b).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k hk k' hk'
      rw [Finset.mem_erase, mem_on, mem] at hk hk'
      by_contra hne
      apply h3
      refine Finset.mem_image.2 ⟨(⟨k, val N l k⟩, ⟨k', val N l k'⟩), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_sigma, Finset.mem_range]
        exact ⟨⟨hk.2.1, hk.2.2.resolve_right fun h => hk.1 h.1⟩,
          ⟨hk'.2.1, hk'.2.2.resolve_right fun h => hk'.1 h.1⟩⟩
      · exact (join_eq hN l b hk.2.1 hk'.2.1 hne).symm.trans hl
    have h := Finset.pred_card_le_card_erase
      (s := on N (Function.update P b (insert e (P b))) l) (a := b)
    omega
  constructor
  · intro k x hx; rw [mem]; exact Or.inl (G.sub k hx)
  · intro k hk
    by_cases h : k = b
    · subst h; rw [Function.update_self, Finset.card_insert_of_notMem h1]; omega
    · rw [Function.update_of_ne h]; exact G.card k hk
  · intro k x hx hx0
    rcases (mem k x).1 hx with h | ⟨-, rfl⟩
    · exact G.new k x h hx0
    · exact h2
  · intro l k hk hx hx0
    by_cases h : val N l b = e
    · exact hon2 l h
    · rw [hon l h]
      rcases (mem _ _).1 hx with h' | ⟨rfl, h'⟩
      · exact G.two l k hk h' hx0
      · exact absurd h' h

/-- Every axis can be completed to exactly `N - 2` points. -/
theorem complete (hN : 8 ≤ N) (P₀ : ℕ → Finset ℝ) (B : Finset ℝ) (h0 : ∀ k < N, (P₀ k).card ≤ N - 2) :
    ∃ P, Good N P₀ B P ∧ ∀ k < N, (P k).card = N - 2 := by
  have main : ∀ d : ℕ, ∀ P, Good N P₀ B P → ∑ k ∈ Finset.range N, (N - 2 - (P k).card) = d →
      ∃ P, Good N P₀ B P ∧ ∀ k < N, (P k).card = N - 2 := by
    intro d
    induction d with
    | zero =>
      intro P G h
      refine ⟨P, G, fun k hk => ?_⟩
      have := (Finset.sum_eq_zero_iff.1 h) k (Finset.mem_range.2 hk)
      have := G.card k hk; omega
    | succ d ih =>
      intro P G h
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ Finset.range N, N - 2 - (P b).card ≠ 0 := by
        by_contra hc; push Not at hc
        rw [Finset.sum_eq_zero hc] at h; omega
      obtain ⟨e, he, G'⟩ := G.step hN (Finset.mem_range.1 hb) (by omega)
      apply ih _ G'
      rw [← Finset.add_sum_erase _ _ hb] at h ⊢
      rw [Finset.sum_congr rfl (g := fun k => N - 2 - (P k).card) (fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]), Function.update_self,
        Finset.card_insert_of_notMem he]
      omega
  exact main _ P₀ ⟨fun _ => subset_rfl, h0, fun k x h h' => absurd h h', fun l k _ h h' => absurd h h'⟩ rfl

end OddA
end S_OddA_Generic
section S_OddA_Few

/-! Theorem 1.3(a), part 4: the star lines, and the one-star bound from `Poly.star_bound`. -/

open Real

namespace OddA
variable {N : ℕ}

noncomputable def starLine (N : ℕ) (d : ℝ) (i : ℕ) : ℝ × ℝ :=
  (cos ((2 * i : ℕ) * u N) / d, sin ((2 * i : ℕ) * u N) / d)

theorem val_star (d : ℝ) (i k : ℕ) : val N (starLine N d i) k = cos (((k:ℝ) - (2 * i : ℕ)) * u N) / d := by
  rw [sub_mul, cos_sub]; simp only [val, starLine]; ring

theorem ang_eq (_hN : 8 ≤ N) (i : ℕ) : Poly.ang N 0 i = (2 * i : ℕ) * u N := by
  rw [Poly.ang]; push_cast; unfold u; ring

theorem normal (hN : 8 ≤ N) (g : ℤ) (hg : g % 2 = 0) :
    ∃ i < N, (i : ℤ) = (g / 2) % N ∧ cos (Poly.ang N 0 i) = cos (g * u N) ∧
      sin (Poly.ang N 0 i) = sin (g * u N) := by
  have hN0 : (0:ℤ) < N := by omega
  have h0 := Int.emod_nonneg (g / 2) hN0.ne'
  have h1 := Int.emod_lt_of_pos (g / 2) hN0
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨i, by omega, hi.symm, ?_⟩
  have h2 := Int.emod_add_mul_ediv (g / 2) N
  have h3 : g = 2 * (i + N * (g / 2 / N)) := by rw [hi] at h2; rw [h2]; omega
  generalize g / 2 / (N:ℤ) = z at h3
  have h4 : (g:ℝ) = 2 * (i + N * z) := by exact_mod_cast h3
  have h5 : (g:ℝ) * u N = Poly.ang N 0 i + z * (2 * π) := by
    rw [ang_eq hN, h4, ← N_u hN]; push_cast; ring
  rw [h5, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- A line that is not at infinity and not in the star at distance `d` contains at most `2 N / 5`
double points of that star. -/
theorem few (hN : 8 ≤ N) (h2 : N % 2 = 0) {d : ℝ} (hd : 0 < d) (l : ℝ × ℝ) (hl : l ≠ (0, 0))
    (hs : ∀ i < N, l ≠ starLine N d i) : 5 * (on N (Rg N d) l).card ≤ 2 * N := by
  refine Poly.star_bound (N := N) (by omega) (φ := 0) (r := d) (a := l.1) (b := l.2) (c := 1)
    hd.ne' (by by_contra h; push Not at h; exact hl (Prod.ext h.1 h.2)) one_ne_zero
    ?_ (on N (Rg N d) l) (fun k => cos (k * u N)) (fun k => sin (k * u N)) (fun k => val N l k) ?_ ?_ ?_ ?_
  · rintro i hi ⟨t, h1, h2, h3⟩
    apply hs i hi
    rw [ang_eq hN] at h1 h2
    have ht : t = 1 / d := by rw [eq_div_iff hd.ne']; exact h3.symm
    ext
    · rw [h1, ht]; simp only [starLine]; ring
    · rw [h2, ht]; simp only [starLine]; ring
  · intro k _
    by_contra h; push Not at h; exact sc_ne _ ⟨h.1, h.2.1⟩
  · rintro k hk k' hk' ⟨t, h1, h2, h3⟩
    refine (pt_inj hN (mem_on.1 hk).1 (mem_on.1 hk').1 (q := val N l k) (q' := val N l k') (c := t) ?_).1
    ext i; fin_cases i
    · simpa [pt] using h1
    · simpa [pt] using h2
    · simpa [pt] using h3
  · intro k _; simp [val]
  · intro k hk
    obtain ⟨hk, h⟩ := mem_on.1 hk
    obtain ⟨j, hj, h⟩ := mem_Rg.1 h
    rw [mem_Js] at hj
    obtain ⟨i, hi, hi', c1, s1⟩ := normal hN ((k:ℤ) + j) (by omega)
    obtain ⟨i', hi2, hi2', c2, s2⟩ := normal hN ((k:ℤ) - j) (by omega)
    refine ⟨i, hi, i', hi2, ?_, ?_, ?_⟩
    · rintro rfl
      rw [hi'] at hi2'
      have hd := Int.ModEq.dvd hi2'.symm
      have hd' : ((k:ℤ) + j) / 2 - ((k:ℤ) - j) / 2 = j := by omega
      rw [hd'] at hd
      have := Int.le_of_dvd (by omega) hd
      omega
    · rw [c1, s1, h, mul_div_cancel₀ _ hd.ne', ← cos_sub]; congr 1; push_cast; ring
    · rw [c2, s2, h, mul_div_cancel₀ _ hd.ne', ← cos_sub, ← cos_neg]; congr 1; push_cast; ring

/-- On every axis other than its normal a star line has a ring value. -/
theorem star_mem (hN : 8 ≤ N) (h2 : N % 2 = 0) (d : ℝ) {i k : ℕ} (hi : i < N) (hk : k < N)
    (h : k ≠ 2 * i % N) : val N (starLine N d i) k ∈ Rg N d k := by
  rw [val_star, mem_Rg]
  have hg : 2 * i % N = if 2 * i < N then 2 * i else 2 * i - N := by
    split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hg] at h
  have hNu := N_u hN
  rcases le_total (2 * i) k with hle | hle
  · refine ⟨k - 2 * i, mem_Js.2 (by split_ifs at h <;> omega), ?_⟩
    rw [Nat.cast_sub hle]
  · rcases lt_or_ge (2 * i - k) N with h1 | h1
    · refine ⟨2 * i - k, mem_Js.2 (by split_ifs at h <;> omega), ?_⟩
      rw [Nat.cast_sub hle, ← cos_neg]; congr 2; ring
    · refine ⟨2 * N - (2 * i - k), mem_Js.2 (by split_ifs at h <;> omega), ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_sub hle, ← cos_add_two_pi]
      congr 2; push_cast; linarith

/-- On the axis of its normal it has its foot, which is not a ring value. -/
theorem star_notMem (hN : 8 ≤ N) (h2 : N % 2 = 0) {d : ℝ} (hd : d = d1 N ∨ d = d3 N) {i k : ℕ}
    (hi : i < N) (h : k = 2 * i % N) : val N (starLine N d i) k ∉ R N k := by
  rw [val_star]
  have hNu := N_u hN
  rcases lt_or_ge (2 * i) N with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    apply foot_notMem hN h2 (by omega) hd
    rw [h]; simp
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
    apply foot_notMem hN h2 (by omega) hd
    have : ((k:ℝ) - (2 * i : ℕ)) * u N = -π := by
      rw [h, Nat.cast_sub h1, ← hNu]; ring
    rw [this]; simp

end OddA
end S_OddA_Few
section S_OddA_Final

/-! Theorem 1.3(a): for odd `n ≥ 7`, `n²` points and `3n + 3` lines with exactly `n` of them,
no line with more. -/

open Real

namespace OddA
variable {N : ℕ}

noncomputable def star (N : ℕ) (d : ℝ) : Finset (ℝ × ℝ) := (Finset.range N).image (starLine N d)
/-- The `2 N` star lines. -/
noncomputable def Lam (N : ℕ) : Finset (ℝ × ℝ) := star N (d1 N) ∪ star N (d3 N)

theorem mem_star {d : ℝ} {l : ℝ × ℝ} : l ∈ star N d ↔ ∃ i < N, l = starLine N d i := by
  simp only [star, Finset.mem_image, Finset.mem_range, eq_comm]

theorem mem_Lam {l : ℝ × ℝ} : l ∈ Lam N ↔ ∃ d, (d = d1 N ∨ d = d3 N) ∧ ∃ i < N, l = starLine N d i := by
  rw [Lam, Finset.mem_union, mem_star, mem_star]
  constructor
  · rintro (h | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  · rintro ⟨d, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h

theorem norm_star (d : ℝ) (i : ℕ) : (starLine N d i).1 ^ 2 + (starLine N d i).2 ^ 2 = (1 / d) ^ 2 := by
  simp only [starLine]; linear_combination (1 / d) ^ 2 * sin_sq_add_cos_sq ((2 * i : ℕ) * u N)

theorem card_star (hN : 8 ≤ N) {d : ℝ} (hd : 0 < d) : (star N d).card = N := by
  unfold star
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only [starLine, Prod.mk.injEq, div_left_inj' hd.ne'] at h
  have hu := u_pos hN; have h6 := N_u hN
  have h1 : cos (((2 * i : ℕ):ℝ) * u N - ((2 * j : ℕ):ℝ) * u N) = 1 := by
    rw [cos_sub, h.1, h.2]; linear_combination sin_sq_add_cos_sq (((2 * j : ℕ):ℝ) * u N)
  have e : ((2 * i : ℕ):ℝ) * u N - ((2 * j : ℕ):ℝ) * u N = 2 * ((i:ℝ) - j) * u N := by
    push_cast; ring
  rw [e] at h1
  have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  have hj' : (j:ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  rw [cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith), mul_eq_zero, or_iff_left hu.ne'] at h1
  have : (i:ℝ) = j := by linarith
  exact_mod_cast this

theorem card_Lam (hN : 8 ≤ N) : (Lam N).card = 2 * N := by
  have p1 := d1_pos hN; have p3 := d3_pos hN; have l := d3_lt hN
  unfold Lam
  rw [Finset.card_union_of_disjoint, card_star hN p1, card_star hN p3]
  · ring
  · rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨i, _, rfl⟩ := mem_star.1 h1
    obtain ⟨j, _, h⟩ := mem_star.1 h2
    have h3 := norm_star (N := N) (d1 N) i
    rw [h, norm_star, sq_eq_sq₀ (by positivity) (by positivity)] at h3
    have := one_div_lt_one_div_of_lt p3 l
    linarith

/-- Values the generic points must avoid: all values of the star lines. -/
noncomputable def Bad (N : ℕ) : Finset ℝ := (Lam N ×ˢ Finset.range N).image fun z => val N z.1 z.2

theorem star_count (hN : 8 ≤ N) (h2 : N % 2 = 0) {P : ℕ → Finset ℝ} (G : Good N (R N) (Bad N) P)
    {l : ℝ × ℝ} (hl : l ∈ Lam N) : (on N P l).card = N - 1 := by
  obtain ⟨d, hd, i, hi, rfl⟩ := mem_Lam.1 hl
  have hlt := Nat.mod_lt (2 * i) (by omega : 0 < N)
  have key : on N P (starLine N d i) = (Finset.range N).erase (2 * i % N) := by
    ext k
    rw [mem_on, Finset.mem_erase, Finset.mem_range, and_comm]
    refine and_congr_left fun hk => ⟨?_, ?_⟩
    · intro h hki
      exact G.new k _ h (star_notMem hN h2 hd hi hki)
        (Finset.mem_image.2 ⟨(starLine N d i, k), Finset.mem_product.2 ⟨hl, Finset.mem_range.2 hk⟩, rfl⟩)
    · intro h
      have := star_mem hN h2 d hi hk h
      apply G.sub k
      rcases hd with rfl | rfl
      · exact Finset.mem_union_left _ this
      · exact Finset.mem_union_right _ this
  rw [key, Finset.card_erase_of_mem (Finset.mem_range.2 hlt), Finset.card_range]

theorem max_count (hN : 8 ≤ N) (h2 : N % 2 = 0) {P : ℕ → Finset ℝ} (G : Good N (R N) (Bad N) P)
    {l : ℝ × ℝ} (hl : l ∉ Lam N) : (on N P l).card ≤ N - 1 := by
  by_cases hg : ∃ k < N, val N l k ∈ P k ∧ val N l k ∉ R N k
  · obtain ⟨k, hk, h, h'⟩ := hg
    have := G.two l k hk h h'; omega
  push Not at hg
  have sub : on N P l ⊆ on N (Rg N (d1 N)) l ∪ on N (Rg N (d3 N)) l := by
    intro k hk
    rw [mem_on] at hk
    rw [Finset.mem_union, mem_on, mem_on]
    rcases Finset.mem_union.1 (hg k hk.1 hk.2) with h | h
    · exact Or.inl ⟨hk.1, h⟩
    · exact Or.inr ⟨hk.1, h⟩
  by_cases hz : l = (0, 0)
  · -- the line at infinity misses axis `k` if `k` and `N / 2` have different parity
    have hk : (N / 2 + 1) % 2 ∉ on N P l := by
      intro h
      have hR := hg _ (mem_on.1 h).1 (mem_on.1 h).2
      have v : val N l ((N / 2 + 1) % 2) = 0 := by simp [val, hz]
      rw [v] at hR
      have : ∃ j ∈ Js N ((N / 2 + 1) % 2), cos (j * u N) = 0 := by
        have p1 := d1_pos hN; have p3 := d3_pos hN
        rcases Finset.mem_union.1 hR with h | h
        · obtain ⟨j, hj, h⟩ := mem_Rg.1 h
          exact ⟨j, hj, (div_eq_zero_iff.1 h.symm).resolve_right p1.ne'⟩
        · obtain ⟨j, hj, h⟩ := mem_Rg.1 h
          exact ⟨j, hj, (div_eq_zero_iff.1 h.symm).resolve_right p3.ne'⟩
      obtain ⟨j, hj, h⟩ := this
      rw [mem_Js] at hj
      have hm := cos_refl hN (by omega : N / 2 + N / 2 = N)
      rcases lt_trichotomy j (N / 2) with h1 | h1 | h1
      · have := cos_lt hN h1 (by omega); linarith
      · omega
      · have := cos_lt hN h1 (by omega); linarith
    have hs : on N P l ⊆ (Finset.range N).erase ((N / 2 + 1) % 2) := by
      intro k h
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 (mem_on.1 h).1⟩
      rintro rfl; exact hk h
    have := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at this
    exact this
  · have f1 := few hN h2 (d1_pos hN) l hz fun i hi h => hl (mem_Lam.2 ⟨_, Or.inl rfl, i, hi, h⟩)
    have f3 := few hN h2 (d3_pos hN) l hz fun i hi h => hl (mem_Lam.2 ⟨_, Or.inr rfl, i, hi, h⟩)
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega

end OddA

/-- Theorem 1.3(a). For every odd `n ≥ 7` there are a set `S` of `n²` points of the plane and a set
`L` of `3n + 3` distinct lines `{p | a x + b y = c}`, each containing exactly `n` points of `S`,
and no line of the plane contains more than `n` points of `S`. -/
theorem rich_lines_odd (n : ℕ) (hn : n % 2 = 1) (h7 : 7 ≤ n) :
    ∃ (S : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))),
      S.card = n ^ 2 ∧ L.card = 3 * n + 3 ∧
      (∀ ℓ ∈ L, (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}) ∧
        {p | p ∈ S ∧ p ∈ ℓ}.ncard = n) ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → {p | p ∈ S ∧ a * p.1 + b * p.2 = c}.ncard ≤ n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N - 1 := ⟨n + 1, by omega⟩
  have hN : 8 ≤ N := by omega
  have h2 : N % 2 = 0 := by omega
  obtain ⟨P, G, hP⟩ := OddA.complete hN (OddA.R N) (OddA.Bad N) fun k _ => OddA.card_R hN h2 k
  have D : OddA.Data N P (OddA.Lam N) := ⟨hP, fun l hl => OddA.star_count hN h2 G hl⟩
  obtain ⟨S, L, hS, hL, h, hmax⟩ := Transfer.milestoneB_finset (OddA.Pts N P)
    (OddA.Cov N (OddA.Lam N)) OddA.Pts_ne (OddA.Pts_np hN) OddA.Cov_ne (OddA.Cov_np hN) (N - 1)
    (D.count hN) (D.max hN fun l hl => OddA.max_count hN h2 G hl)
  exact ⟨S, L, hS.trans (D.cardP hN), by rw [hL, OddA.card_Cov hN, OddA.card_Lam hN]; omega, h,
    fun a b c hab => hmax _ ⟨a, b, c, hab, rfl⟩⟩

end S_OddA_Final
#print axioms rich_lines_odd
#check @rich_lines_odd
