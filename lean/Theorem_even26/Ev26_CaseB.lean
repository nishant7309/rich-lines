import Ev26_Master
import Mathlib.Tactic

/-! Case checks for the counts of `Ev26_Count` (one vertex or one kind of vertex each). -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Real

namespace Ev26
open RL Od3 OddC
variable {m s : ℕ}

theorem cnt_b5m (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (bP m (5 * m)) = 6 * m - 5 := by
  have key := master_b hs hm hodd (j := 5 * m) (by omega) (by omega) (by omega) {0, 2 * m, 4 * m, m, 5 * m}
    (by intro k hk; rw [mem5] at hk; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5
      rw [mem5]
      constructor
      · rintro ⟨p1, p2⟩ (h|h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
          | exact p2 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
      · intro hE
        refine ⟨?_, ?_⟩
        all_goals intro e
        all_goals first
          | (clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))))
          | exact hE (Or.inr (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5; omega))))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
  rw [key, card5 ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_b5m1 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (bP m (5 * m - 1)) = 6 * m - 5 := by
  have key := master_b hs hm hodd (j := 5 * m - 1) (by omega) (by omega) (by omega) {4 * m - 2, 0, 2 * m, 4 * m, 5 * m}
    (by intro k hk; rw [mem5] at hk; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5
      rw [mem5]
      constructor
      · rintro ⟨p1, p2⟩ (h|h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
          | exact p2 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
      · intro hE
        refine ⟨?_, ?_⟩
        all_goals intro e
        all_goals first
          | (clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))))
          | exact hE (Or.inr (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5; omega))))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
  rw [key, card5 ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_b00 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (bP m (0)) = 6 * m - 4 := by
  have key := master_b hs hm hodd (j := 0) (by omega) (by omega) (by omega) {0, 2 * m, 4 * m, 5 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5
      rw [mem4]
      constructor
      · rintro ⟨p1, p2⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
          | exact p2 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
      · intro hE
        refine ⟨?_, ?_⟩
        all_goals intro e
        all_goals first
          | (clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_b3m (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (bP m (3 * m)) = 6 * m - 4 := by
  have key := master_b hs hm hodd (j := 3 * m) (by omega) (by omega) (by omega) {0, 2 * m, 4 * m, m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5
      rw [mem4]
      constructor
      · rintro ⟨p1, p2⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
          | exact p2 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
      · intro hE
        refine ⟨?_, ?_⟩
        all_goals intro e
        all_goals first
          | (clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_b1m (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (bP m (m)) = 6 * m - 4 := by
  have key := master_b hs hm hodd (j := m) (by omega) (by omega) (by omega) {0, 2 * m, 4 * m, m - 1}
    (by intro k hk; rw [mem4] at hk; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5
      rw [mem4]
      constructor
      · rintro ⟨p1, p2⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
          | exact p2 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
      · intro hE
        refine ⟨?_, ?_⟩
        all_goals intro e
        all_goals first
          | (clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_b01 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (bP m (1)) = 6 * m - 4 := by
  have key := master_b hs hm hodd (j := 1) (by omega) (by omega) (by omega) {2, 2 * m, 4 * m, 5 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5
      rw [mem4]
      constructor
      · rintro ⟨p1, p2⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
          | exact p2 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
      · intro hE
        refine ⟨?_, ?_⟩
        all_goals intro e
        all_goals first
          | (clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_bm1 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (bP m (6 * m - 1)) = 6 * m - 4 := by
  have key := master_b hs hm hodd (j := 6 * m - 1) (by omega) (by omega) (by omega) {6 * m - 2, 2 * m, 4 * m, m - 1}
    (by intro k hk; rw [mem4] at hk; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5
      rw [mem4]
      constructor
      · rintro ⟨p1, p2⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
          | exact p2 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5; omega)
      · intro hE
        refine ⟨?_, ?_⟩
        all_goals intro e
        all_goals first
          | (clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_bG (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {j : ℕ} (hj : j < 6 * m) (j2 : j ≠ 2 * m)
    (j4 : j ≠ 4 * m) (hq : j ≠ 5 * m) (h' : j ≠ 5 * m - 1) (h1 : j ≠ 0) (h2 : j ≠ 3 * m) (h3 : j ≠ m) (h4 : j ≠ 1)
    (h5 : j ≠ 6 * m - 1) : cnt m (S0 m s) (bP m j) = 6 * m - 4 := by
  obtain ⟨g, hg, hg'⟩ := red (m := m) (2 * j) (by omega)
  have g0 : g ≠ 0 := by clear j2 j4 hq h' h3 h4 h5; omega
  have g2 : g ≠ 2 * m := by clear j2 hq h' h1 h2 h4 h5; omega
  have g4 : g ≠ 4 * m := by clear j4 h' h1 h2 h3 h4 h5; omega
  have g3 : g ≠ 3 * m := by clear j2 j4 hq h' h1 h2 h3 h4 h5; omega
  have g1 : g ≠ m := by clear j2 j4 hq h' h1 h2 h3 h4 h5; omega
  have g5 : g ≠ 5 * m := by clear j2 j4 hq h' h1 h2 h3 h4 h5; omega
  have e5 : j + 1 ≠ 6 * m := fun e => h5 (by omega)
  have e' : j + 1 ≠ 5 * m := fun e => h' (by omega)
  have key := master_b hs hm hodd hj j2 j4 {g, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; clear g0 g2 g4 g3 g1 g5 e5 e' j2 j4 hq h' h1 h2 h3 h4 h5; omega)
    (iff_of_false (by rintro (e | e); exacts [h4 e, e5 e]) (by simp)) (by simp) (by simp)
    (by rw [mem4]; rintro (e | e | e | e); exacts [g3 e.symm, by omega, by omega, by omega])
    (by
      rw [mem4]; constructor
      · rintro ⟨q1, q2, -, -⟩ (e | e | e | e)
        all_goals clear g0 g2 g4 g3 g1 g5 e5 e' j2 j4 hq h' h1 h2 h3 h4 h5; omega
      · intro hE
        refine ⟨fun e => hE (Or.inl ?_), fun e => hE (Or.inl ?_), h3, e5⟩
        all_goals clear hE g0 g2 g4 g3 g1 g5 e5 e' j2 j4 hq h' h1 h2 h3 h4 h5; omega)
    (iff_of_true ⟨hq, h2⟩ (by rw [mem4]; rintro (e | e | e | e); exacts [g1 e.symm, by omega, by omega, by omega]))
    (iff_of_true ⟨hq, h1, e', h4⟩ (by rw [mem4]; rintro (e | e | e | e); exacts [g5 e.symm, by omega, by omega, by omega]))
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5
      rw [mem4]
      constructor
      · rintro ⟨p1, p2⟩ (h|h|h|h)
        all_goals first
          | exact hg'.elim (fun e => p1 (by rw [h]; exact e)) (fun e => p2 (by rw [h]; exact e))
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
          | exact p2 (by clear p1 p2 k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
      · intro hE
        refine ⟨?_, ?_⟩
        all_goals intro e
        all_goals first
          | (clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 j2 j4 hq h1 h2 h3 h4 h5 h' g0 g2 g4 g3 g1 g5 e5 e'; omega))
  rw [key, card4 g0 g2 g4 (by omega) (by omega) (by omega)]

end Ev26
