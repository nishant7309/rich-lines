import Od57_Star
import Mathlib.Tactic

/-! Counting, case by case: which classes miss the vertex `a_i`. -/

open Real

set_option linter.unusedVariables false

namespace Od57
open RL OddC Od3
variable {s : ℕ}

theorem goodT (hs : 1 ≤ s) {i : ℕ} (hU : UU s i) (Q : ℕ → Prop)
    (h1 : ¬ Q 1) (h2 : ¬ Q (60 * s - 1)) (h0 : ∀ k < 60 * s, k % 2 = 0 → (Q k ↔ (k = 0 → i ≠ 10 * s ∧ i ≠ 50 * s)))
    (g1 : Q (50 * s + 1) ↔ i ≠ 0 ∧ i ≠ 50 * s + 1) (g2 : Q (10 * s - 1) ↔ i ≠ 6 * s ∧ i ≠ 4 * s - 1)
    (g3 : Q (54 * s + 1) ↔ i ≠ 54 * s ∧ i ≠ 1) (g4 : Q (48 * s - 1) ↔ i ≠ 48 * s ∧ i ≠ 60 * s - 1)
    (g5 : ∀ k < 30 * s, k % 2 = 1 → k ≠ 1 → k ≠ 10 * s - 1 →
      (Q k ↔ 2 * i ≠ k + 60 * s - 1 ∧ 2 * i ≠ k + 60 * s + 1))
    (g6 : ∀ k < 60 * s, 30 * s < k → k % 2 = 1 → k ≠ 60 * s - 1 → k ≠ 50 * s + 1 → k ≠ 54 * s + 1 → k ≠ 48 * s - 1 →
      (Q k ↔ 2 * i ≠ k - 1 ∧ 2 * i ≠ k + 1)) (hi : i < 60 * s) :
    ∀ k < 60 * s, Good s i k ↔ Q k := by
  intro k hk
  have hG : Good s i k ↔ k ≠ 1 ∧ k ≠ 60 * s - 1 ∧ (k = 0 → i ≠ 10 * s ∧ i ≠ 50 * s) ∧
      (k % 2 = 1 → i ≠ gi s k ∧ i + gi s k ≠ k ∧ i + gi s k ≠ k + 60 * s) := by
    unfold Good; simp only [hU, or_true, imp_true_iff, and_true]
  rw [hG]
  clear hG hU
  by_cases ho : k % 2 = 0
  · rw [h0 k hk ho]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  by_cases e1 : k = 1
  · subst e1; exact iff_of_false (fun h => h.1 rfl) h1
  by_cases e2 : k = 60 * s - 1
  · subst e2; exact iff_of_false (fun h => h.2.1 rfl) h2
  rcases gi_spec hs hk (by omega) e1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨n1, n2, n3, n4, h⟩
  · rw [g1, h]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  · rw [g2, h]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  · rw [g3, h]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  · rw [g4, h]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  · rcases h with ⟨a, h⟩ | ⟨a, h⟩
    · rw [g5 k a (by omega) e1 n2]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
    · rw [g6 k hk a (by omega) e2 n1 n3 n4]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega

theorem goodF (hs : 1 ≤ s) {i : ℕ} (hU : ¬ UU s i) (Q : ℕ → Prop)
    (h1 : ¬ Q 1) (h2 : ¬ Q (60 * s - 1)) (h0 : ∀ k < 60 * s, k % 2 = 0 → (Q k ↔ (k = 0 → i ≠ 10 * s ∧ i ≠ 50 * s) ∧
      (2 * i = k ∨ 2 * i = k + 60 * s → i = 0 ∨ i = 10 * s ∨ i = 50 * s)))
    (g1 : Q (50 * s + 1) ↔ i ≠ 0 ∧ i ≠ 50 * s + 1) (g2 : Q (10 * s - 1) ↔ i ≠ 6 * s ∧ i ≠ 4 * s - 1)
    (g3 : Q (54 * s + 1) ↔ i ≠ 54 * s ∧ i ≠ 1) (g4 : Q (48 * s - 1) ↔ i ≠ 48 * s ∧ i ≠ 60 * s - 1)
    (g5 : ∀ k < 30 * s, k % 2 = 1 → k ≠ 1 → k ≠ 10 * s - 1 →
      (Q k ↔ 2 * i ≠ k + 60 * s - 1 ∧ 2 * i ≠ k + 60 * s + 1))
    (g6 : ∀ k < 60 * s, 30 * s < k → k % 2 = 1 → k ≠ 60 * s - 1 → k ≠ 50 * s + 1 → k ≠ 54 * s + 1 → k ≠ 48 * s - 1 →
      (Q k ↔ 2 * i ≠ k - 1 ∧ 2 * i ≠ k + 1)) (hi : i < 60 * s) :
    ∀ k < 60 * s, Good s i k ↔ Q k := by
  intro k hk
  have hG : Good s i k ↔ k ≠ 1 ∧ k ≠ 60 * s - 1 ∧ (k = 0 → i ≠ 10 * s ∧ i ≠ 50 * s) ∧
      (k % 2 = 1 → i ≠ gi s k ∧ i + gi s k ≠ k ∧ i + gi s k ≠ k + 60 * s) ∧
      (2 * i = k ∨ 2 * i = k + 60 * s → i = 0 ∨ i = 10 * s ∨ i = 50 * s) := by
    unfold Good; simp only [hU, or_false]
  rw [hG]
  clear hG hU
  by_cases ho : k % 2 = 0
  · rw [h0 k hk ho]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  by_cases e1 : k = 1
  · subst e1; exact iff_of_false (fun h => h.1 rfl) h1
  by_cases e2 : k = 60 * s - 1
  · subst e2; exact iff_of_false (fun h => h.2.1 rfl) h2
  rcases gi_spec hs hk (by omega) e1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨n1, n2, n3, n4, h⟩
  · rw [g1, h]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  · rw [g2, h]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  · rw [g3, h]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  · rw [g4, h]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
  · rcases h with ⟨a, h⟩ | ⟨a, h⟩
    · rw [g5 k a (by omega) e1 n2]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega
    · rw [g6 k hk a (by omega) e2 n1 n3 n4]; clear h0 g1 g2 g3 g4 g5 g6 h1 h2; omega

theorem c_e1 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 0) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (50 * s + 1) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e2 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 10 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (0) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e3 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 50 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (0) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e4 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 6 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (10 * s - 1) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e5 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 4 * s - 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (10 * s - 1) (8 * s - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e6 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 54 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (54 * s + 1) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e7 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (54 * s + 1) (2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e8 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 48 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (48 * s - 1) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e9 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 60 * s - 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (48 * s - 1) (60 * s - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e10 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 50 * s + 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (50 * s + 1) (40 * s + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e11 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 15 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (30 * s + 1) (30 * s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e12 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 45 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (30 * s - 1) (30 * s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e13 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 25 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (50 * s - 1) (50 * s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e14 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 25 * s + 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (50 * s + 3) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e15 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 35 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (10 * s + 1) (10 * s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e16 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 35 * s - 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (10 * s - 3) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e17 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 27 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (54 * s - 1) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e18 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 27 * s + 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (54 * s + 3) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e19 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 24 * s - 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (48 * s - 3) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e20 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 24 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (48 * s + 1) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e21 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 30 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (0) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e22 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 30 * s - 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (60 * s - 3) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_e23 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (h : i = 30 * s + 1) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (3) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_f1 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (n0 : ¬ (i = 0)) (n1 : ¬ (i = 10 * s)) (n2 : ¬ (i = 50 * s)) (n3 : ¬ (i = 6 * s)) (n4 : ¬ (i = 4 * s - 1)) (n5 : ¬ (i = 54 * s)) (n6 : ¬ (i = 1)) (n7 : ¬ (i = 48 * s)) (n8 : ¬ (i = 60 * s - 1)) (n9 : ¬ (i = 50 * s + 1)) (n10 : ¬ (i = 15 * s)) (n11 : ¬ (i = 45 * s)) (n12 : ¬ (i = 25 * s)) (n13 : ¬ (i = 25 * s + 1)) (n14 : ¬ (i = 35 * s)) (n15 : ¬ (i = 35 * s - 1)) (n16 : ¬ (i = 27 * s)) (n17 : ¬ (i = 27 * s + 1)) (n18 : ¬ (i = 24 * s - 1)) (n19 : ¬ (i = 24 * s)) (n20 : ¬ (i = 30 * s)) (n21 : ¬ (i = 30 * s - 1)) (n22 : ¬ (i = 30 * s + 1)) (h : 15 * s < i ∧ i < 30 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (2 * i + 1) (2 * i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_f2 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (n0 : ¬ (i = 0)) (n1 : ¬ (i = 10 * s)) (n2 : ¬ (i = 50 * s)) (n3 : ¬ (i = 6 * s)) (n4 : ¬ (i = 4 * s - 1)) (n5 : ¬ (i = 54 * s)) (n6 : ¬ (i = 1)) (n7 : ¬ (i = 48 * s)) (n8 : ¬ (i = 60 * s - 1)) (n9 : ¬ (i = 50 * s + 1)) (n10 : ¬ (i = 15 * s)) (n11 : ¬ (i = 45 * s)) (n12 : ¬ (i = 25 * s)) (n13 : ¬ (i = 25 * s + 1)) (n14 : ¬ (i = 35 * s)) (n15 : ¬ (i = 35 * s - 1)) (n16 : ¬ (i = 27 * s)) (n17 : ¬ (i = 27 * s + 1)) (n18 : ¬ (i = 24 * s - 1)) (n19 : ¬ (i = 24 * s)) (n20 : ¬ (i = 30 * s)) (n21 : ¬ (i = 30 * s - 1)) (n22 : ¬ (i = 30 * s + 1)) (h : 30 * s < i ∧ i < 45 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt4 hs hi (by unfold WW; omega) (2 * i + 1 - 60 * s) (2 * i - 1 - 60 * s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (goodT hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_f3 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (n0 : ¬ (i = 0)) (n1 : ¬ (i = 10 * s)) (n2 : ¬ (i = 50 * s)) (n3 : ¬ (i = 6 * s)) (n4 : ¬ (i = 4 * s - 1)) (n5 : ¬ (i = 54 * s)) (n6 : ¬ (i = 1)) (n7 : ¬ (i = 48 * s)) (n8 : ¬ (i = 60 * s - 1)) (n9 : ¬ (i = 50 * s + 1)) (n10 : ¬ (i = 15 * s)) (n11 : ¬ (i = 45 * s)) (n12 : ¬ (i = 25 * s)) (n13 : ¬ (i = 25 * s + 1)) (n14 : ¬ (i = 35 * s)) (n15 : ¬ (i = 35 * s - 1)) (n16 : ¬ (i = 27 * s)) (n17 : ¬ (i = 27 * s + 1)) (n18 : ¬ (i = 24 * s - 1)) (n19 : ¬ (i = 24 * s)) (n20 : ¬ (i = 30 * s)) (n21 : ¬ (i = 30 * s - 1)) (n22 : ¬ (i = 30 * s + 1)) (h : i < 30 * s) (h' : ¬ (15 * s < i ∧ i < 30 * s)) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (2 * i) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem c_f4 (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) (n0 : ¬ (i = 0)) (n1 : ¬ (i = 10 * s)) (n2 : ¬ (i = 50 * s)) (n3 : ¬ (i = 6 * s)) (n4 : ¬ (i = 4 * s - 1)) (n5 : ¬ (i = 54 * s)) (n6 : ¬ (i = 1)) (n7 : ¬ (i = 48 * s)) (n8 : ¬ (i = 60 * s - 1)) (n9 : ¬ (i = 50 * s + 1)) (n10 : ¬ (i = 15 * s)) (n11 : ¬ (i = 45 * s)) (n12 : ¬ (i = 25 * s)) (n13 : ¬ (i = 25 * s + 1)) (n14 : ¬ (i = 35 * s)) (n15 : ¬ (i = 35 * s - 1)) (n16 : ¬ (i = 27 * s)) (n17 : ¬ (i = 27 * s + 1)) (n18 : ¬ (i = 24 * s - 1)) (n19 : ¬ (i = 24 * s)) (n20 : ¬ (i = 30 * s)) (n21 : ¬ (i = 30 * s - 1)) (n22 : ¬ (i = 30 * s + 1)) (h : ¬ i < 30 * s) (h' : ¬ (30 * s < i ∧ i < 45 * s)) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  refine cnt3 hs hi (by unfold WW; omega) (2 * i - 60 * s) (by omega) (by omega) (by omega)
    (goodF hs (by unfold UU; omega) _ (by omega) (by omega) (by intro k _ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by intro k _ _ _ _; omega) (by intro k _ _ _ _ _ _ _; omega) hi)

theorem count_a (hs : 1 ≤ s) {i : ℕ} (hi : i < 60 * s) :
    cnt (10 * s) (S1 s) (aP (10 * s) i) = if WW s i then 60 * s - 4 else 60 * s - 3 := by
  by_cases e1 : i = 0
  · exact c_e1 hs hi e1
  by_cases e2 : i = 10 * s
  · exact c_e2 hs hi e2
  by_cases e3 : i = 50 * s
  · exact c_e3 hs hi e3
  by_cases e4 : i = 6 * s
  · exact c_e4 hs hi e4
  by_cases e5 : i = 4 * s - 1
  · exact c_e5 hs hi e5
  by_cases e6 : i = 54 * s
  · exact c_e6 hs hi e6
  by_cases e7 : i = 1
  · exact c_e7 hs hi e7
  by_cases e8 : i = 48 * s
  · exact c_e8 hs hi e8
  by_cases e9 : i = 60 * s - 1
  · exact c_e9 hs hi e9
  by_cases e10 : i = 50 * s + 1
  · exact c_e10 hs hi e10
  by_cases e11 : i = 15 * s
  · exact c_e11 hs hi e11
  by_cases e12 : i = 45 * s
  · exact c_e12 hs hi e12
  by_cases e13 : i = 25 * s
  · exact c_e13 hs hi e13
  by_cases e14 : i = 25 * s + 1
  · exact c_e14 hs hi e14
  by_cases e15 : i = 35 * s
  · exact c_e15 hs hi e15
  by_cases e16 : i = 35 * s - 1
  · exact c_e16 hs hi e16
  by_cases e17 : i = 27 * s
  · exact c_e17 hs hi e17
  by_cases e18 : i = 27 * s + 1
  · exact c_e18 hs hi e18
  by_cases e19 : i = 24 * s - 1
  · exact c_e19 hs hi e19
  by_cases e20 : i = 24 * s
  · exact c_e20 hs hi e20
  by_cases e21 : i = 30 * s
  · exact c_e21 hs hi e21
  by_cases e22 : i = 30 * s - 1
  · exact c_e22 hs hi e22
  by_cases e23 : i = 30 * s + 1
  · exact c_e23 hs hi e23
  by_cases f1 : 15 * s < i ∧ i < 30 * s
  · exact c_f1 hs hi e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 f1
  by_cases f2 : 30 * s < i ∧ i < 45 * s
  · exact c_f2 hs hi e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 f2
  by_cases f3 : i < 30 * s
  · exact c_f3 hs hi e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 f3 f1
  · exact c_f4 hs hi e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 f3 f2

end Od57
