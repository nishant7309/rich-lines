import Ev26_Master
import Mathlib.Tactic

/-! Case checks for the counts of `Ev26_Count` (one vertex or one kind of vertex each). -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Real

namespace Ev26
open RL Od3 OddC
variable {m s : ℕ}

theorem cnt_a1 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (1)) = 6 * m - 5 := by
  have key := master_a hs hm hodd (i := 1) (by omega) {2, 3 * m + 1, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem5] at hk; omega)
    (by unfold Wc; rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem5] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem5]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h|h)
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
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact hE (Or.inr (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card5 ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_a2m (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (2 * m)) = 6 * m - 5 := by
  have key := master_a hs hm hodd (i := 2 * m) (by omega) {5 * m, m, 0, 2 * m, 4 * m}
    (by intro k hk; rw [mem5] at hk; omega)
    (by unfold Wc; rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rw [mem5]; omega)
    (by rintro k (rfl | rfl | rfl | rfl) <;> rw [mem5] <;> omega)
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem5]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h|h)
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
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)))))
          | exact hE (Or.inr (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF; omega))
  rw [key, card5 ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cnt_a2m1 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (2 * m + 1)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 2 * m + 1) (by omega) {4 * m + 2, 5 * m + 1, 0, 4 * m}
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

theorem cnt_am1 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (6 * m - 1)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 6 * m - 1) (by omega) {6 * m - 2, 3 * m - 1, 0, 4 * m}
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

theorem cnt_a4m1 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (4 * m - 1)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 4 * m - 1) (by omega) {2 * m - 2, 0, 2 * m, 4 * m}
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

theorem cnt_a00 (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (0)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 0) (by omega) {0, 2 * m, 4 * m, m}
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

theorem cnt_a1m (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (m)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := m) (by omega) {0, 2 * m, 4 * m, m}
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

theorem cnt_a4m (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (4 * m)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 4 * m) (by omega) {0, 2 * m, 4 * m, m}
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

theorem cnt_a5m (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) :
    cnt m (S0 m s) (aP m (5 * m)) = 6 * m - 4 := by
  have key := master_a hs hm hodd (i := 5 * m) (by omega) {0, 2 * m, 4 * m, m}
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

theorem count_W (hs : 3 ≤ s) (hm : m = 5 * s) (hodd : m % 2 = 1) {i : ℕ} (hi : i < 6 * m) (hW : Wc s i) :
    cnt m (S0 m s) (aP m i) = 6 * m - 4 := by
  have i0 : i ≠ 0 := hW.1
  have i3 : i ≠ 3 * m := fun e => hW.2.2.2.2.2.1 (by omega)
  have i1 : i ≠ m := fun e => hW.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have i2 : i ≠ 2 * m := fun e => hW.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have i4 : i ≠ 4 * m := fun e => hW.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have i5 : i ≠ 5 * m := fun e => hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have i6 : i ≠ 2 * m + 1 := fun e => hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have i7 : i + 1 ≠ 6 * m := fun e => hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have i8 : i + 1 ≠ 4 * m := fun e => hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)
  have mul : ∀ _ : ℕ, i = 3 * s ∨ i = 6 * s ∨ i = 9 * s ∨ i = 12 * s ∨ i = 18 * s ∨ i = 21 * s ∨ i = 24 * s ∨ i = 27 * s → False := by
    rintro - (e | e | e | e | e | e | e | e)
    exacts [hW.2.1 e, hW.2.2.1 e, hW.2.2.2.1 e, hW.2.2.2.2.1 e, hW.2.2.2.2.2.2.1 e, hW.2.2.2.2.2.2.2.1 e,
      hW.2.2.2.2.2.2.2.2.1 e, hW.2.2.2.2.2.2.2.2.2.1 e]
  obtain ⟨g, hg, hg'⟩ := red (m := m) (2 * i) (by clear i0 i3 i1 i2 i4 i5 i6 i7 i8; omega)
  obtain ⟨r, hr, hr'⟩ := red (m := m) (i + 3 * m) (by clear i0 i3 i1 i2 i4 i5 i6 i7 i8; omega)
  have g0 : g ≠ 0 := by clear i1 i2 i4 i5 i6 i7 i8 hr hr'; omega
  have g2 : g ≠ 2 * m := by clear i0 i3 i2 i5 i6 i7 i8 hr hr'; omega
  have g4 : g ≠ 4 * m := by clear i0 i3 i1 i4 i6 i7 i8 hr hr'; omega
  have g3 : g ≠ 3 * m := by clear i0 i3 i1 i2 i4 i5 i6 i7 i8 hr hr'; omega
  have g1 : g ≠ m := by clear i0 i3 i1 i2 i4 i5 i6 i7 i8 hr hr'; omega
  have g5 : g ≠ 5 * m := by clear i0 i3 i1 i2 i4 i5 i6 i7 i8 hr hr'; omega
  have r0 : r ≠ 0 := by clear i0 i1 i2 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 hg hg'; omega
  have r2 : r ≠ 2 * m := by clear i0 i3 i1 i2 i4 i6 i7 i8 g0 g2 g4 g3 g1 g5 hg hg'; omega
  have r4 : r ≠ 4 * m := by clear i0 i3 i2 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 hg hg'; omega
  have r3 : r ≠ 3 * m := by clear i3 i1 i2 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 hg hg'; omega
  have r1 : r ≠ m := by clear i0 i3 i1 i2 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 hg hg'; omega
  have r5 : r ≠ 5 * m := by clear i0 i3 i1 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 hg hg'; omega
  have rT : r ≠ m - 1 := by clear i0 i3 i1 i2 i4 i5 i6 i7 g0 g2 g4 g3 g1 g5 hg hg'; omega
  have gr : g ≠ r := by clear i0 i1 i2 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT; omega
  have key := master_a hs hm hodd hi {g, r, 2 * m, 4 * m}
    (by intro k hk; rw [mem4] at hk; clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
    (iff_of_true hW (by rw [mem4]; rintro (e | e | e | e); exacts [g0 e.symm, r0 e.symm, by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega, by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega]))
    (iff_of_false (by rintro (e | e); exacts [i6 e, i7 e]) (by simp)) (by simp)
    (by rw [mem4]; rintro (e | e | e | e); exacts [g3 e.symm, r3 e.symm, by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega, by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega])
    (by
      rw [mem4]; constructor
      · rintro ⟨q1, q2⟩ (e | e | e | e)
        · clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega
        · exact rT e.symm
        · clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega
        · clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega
      · intro hE
        refine ⟨fun e => hE (Or.inl ?_), fun e => hE (Or.inl ?_)⟩
        all_goals clear hE; clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
    (iff_of_true ⟨i3, i4, i1, i0, i2, i5⟩ (by
      rw [mem4]; rintro (e | e | e | e); exacts [g1 e.symm, r1 e.symm, by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega, by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega]))
    (iff_of_true ⟨i3, i2⟩ (by
      rw [mem4]; rintro (e | e | e | e); exacts [g5 e.symm, r5 e.symm, by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega, by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega]))
    (by
      intro k hk
      rw [mem4]; constructor
      · rintro ⟨-, q2, q3⟩ (e | e | e | e)
        · apply mul 0; unfold Fc at hk; clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; clear q2 q3 hr hr'; omega
        · clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; unfold Fc at hk; clear hk; omega
        · clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; unfold Fc at hk; omega
        · clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; unfold Fc at hk; omega
      · intro hE
        refine ⟨i3, fun e => hE (Or.inr (Or.inl ?_)), fun e => hE (Or.inr (Or.inl ?_))⟩
        all_goals (unfold Fc at hk; clear hE; clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega))
    (by
      intro k hk k0 k2 k4 k3 kT k1 k5 kF
      rw [mem4]
      constructor
      · rintro ⟨p1, p2, p3, p4, p5⟩ (h|h|h|h)
        all_goals first
          | exact hg'.elim (fun e => p1 (by rw [h]; exact e)) (fun e => p2 (by rw [h]; exact e))
          | exact hr'.elim (fun e => p4 (by rw [h]; exact e)) (fun e => p5 (by rw [h]; clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega))
          | exact k0 h
          | exact k2 h
          | exact k4 h
          | exact k1 h
          | exact k5 h
          | exact kT h
          | exact p1 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact p2 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact p3 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact p4 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact p5 (by clear p1 p2 p3 p4 p5 k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
      · intro hE
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals intro e
        all_goals first
          | exact i3 e
          | (clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact hE (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega))
          | exact hE (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)))
          | exact hE (Or.inr (Or.inr (Or.inl (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega))))
          | exact hE (Or.inr (Or.inr (Or.inr ((by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)))))
          | exact k0 (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact k2 (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact k4 (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact k3 (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact k1 (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact k5 (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)
          | exact kT (by clear hE k0 k2 k4 k3 kT k1 k5 kF hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega))
  rw [key, card4 gr g2 g4 r2 r4 (by clear hW mul i0 i1 i2 i3 i4 i5 i6 i7 i8 g0 g2 g4 g3 g1 g5 r0 r2 r4 r3 r1 r5 rT gr; omega)]

end Ev26
