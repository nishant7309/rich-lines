import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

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
