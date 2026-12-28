import Ev26_Master
import Mathlib.Tactic

/-! Case checks for the counts of `Ev26_Count` (one vertex or one kind of vertex each). -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Real

namespace Ev26
open RL Od3 OddC
variable {m s : ℕ}

theorem cnt_T3 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (3 * s)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 3 * s) (by omega) {18 * s, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by unfold Wc; rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem4] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact kF (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_T6 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (6 * s)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 6 * s) (by omega) {21 * s, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by unfold Wc; rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem4] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact kF (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_T9 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (9 * s)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 9 * s) (by omega) {24 * s, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by unfold Wc; rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem4] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact kF (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_T12 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (12 * s)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 12 * s) (by omega) {27 * s, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by unfold Wc; rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem4] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact kF (Or.inr (Or.inr (Or.inr (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_T18 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (18 * s)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 18 * s) (by omega) {3 * s, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by unfold Wc; rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem4] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact kF (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_T21 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (21 * s)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 21 * s) (by omega) {6 * s, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by unfold Wc; rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem4] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact kF (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_T24 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (24 * s)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 24 * s) (by omega) {9 * s, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by unfold Wc; rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem4] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact kF (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_T27 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (27 * s)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 27 * s) (by omega) {12 * s, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; omega)
    (by unfold Wc; rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rw [mem4]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem4] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact kF (Or.inr (Or.inr (Or.inr (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- the vertices with a tangent -/
theorem count_T (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {i : ℕ}
    (h : i = 3 * s ∨ i = 6 * s ∨ i = 9 * s ∨ i = 12 * s ∨ i = 18 * s ∨ i = 21 * s ∨ i = 24 * s ∨ i = 27 * s) :
    cnt m (S0 m s) (aP m i) = 6 * m - 4 := by
  rcases h with h | h | h | h | h | h | h | h <;> rw [h]
  · exact cnt_T3 hs hm hodd
  · exact cnt_T6 hs hm hodd
  · exact cnt_T9 hs hm hodd
  · exact cnt_T12 hs hm hodd
  · exact cnt_T18 hs hm hodd
  · exact cnt_T21 hs hm hodd
  · exact cnt_T24 hs hm hodd
  · exact cnt_T27 hs hm hodd

end Ev26
