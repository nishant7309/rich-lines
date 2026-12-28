import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Pigeonhole

/-!
# 100 points and 36 lines of ten

There are 100 points of the real plane and 36 lines that contain exactly ten of them each, while no
line contains more than ten (`Hundred.main`). So `3 n + 3` is not the maximum for `n = 10`.

The points have coordinates in `ℚ(√2, √3)`.
* Incidences are checked exactly, with integer coordinates in the basis `1, √2, √3, √6`.
* For the upper bound the points are reduced modulo a number `p` in which 2 and 3 are squares.
  Collinear points stay collinear modulo `p`. Eleven of 100 points contain two in the same block of
  ten consecutive indices, so it is enough to count, for the 450 pairs in a common block, the points
  that are collinear with the pair modulo `p`.
All computations are done by the kernel.
-/

namespace Hundred

/-- `⟨a, b, c, d⟩` stands for `a + b √2 + c √3 + d √6`. -/
structure Q4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Q4
def mul (x y : Q4) : Q4 :=
  ⟨x.a*y.a + 2*(x.b*y.b) + 3*(x.c*y.c) + 6*(x.d*y.d), x.a*y.b + x.b*y.a + 3*(x.c*y.d) + 3*(x.d*y.c),
   x.a*y.c + x.c*y.a + 2*(x.b*y.d) + 2*(x.d*y.b), x.a*y.d + x.d*y.a + x.b*y.c + x.c*y.b⟩
def add (x y : Q4) : Q4 := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def sub (x y : Q4) : Q4 := ⟨x.a-y.a, x.b-y.b, x.c-y.c, x.d-y.d⟩
end Q4

/-- Homogeneous coordinates `(X, Y, Z)` of the 100 points. -/
def ptList : List (Q4 × Q4 × Q4) := [
  (⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨-1,0,1,0⟩, ⟨-1,0,1,0⟩, ⟨-3,0,4,0⟩),
  (⟨2,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨6,0,-1,0⟩),
  (⟨-2,0,1,0⟩, ⟨1,0,0,0⟩, ⟨2,0,1,0⟩),
  (⟨1,0,-1,0⟩, ⟨-1,0,1,0⟩, ⟨-1,0,2,0⟩),
  (⟨-1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨6,0,-3,0⟩),
  (⟨1,0,-1,0⟩, ⟨1,0,-1,0⟩, ⟨5,0,-4,0⟩),
  (⟨-2,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨-4,0,1,0⟩),
  (⟨2,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,-1,0⟩),
  (⟨-1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨3,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨-4,0,3,0⟩),
  (⟨4,0,-2,0⟩, ⟨0,0,0,0⟩, ⟨5,0,-2,0⟩),
  (⟨-3,0,2,0⟩, ⟨2,0,-1,0⟩, ⟨4,0,-1,0⟩),
  (⟨2,0,-1,0⟩, ⟨-3,0,2,0⟩, ⟨-6,0,5,0⟩),
  (⟨0,0,0,0⟩, ⟨4,0,-2,0⟩, ⟨13,0,-6,0⟩),
  (⟨-2,0,1,0⟩, ⟨-3,0,2,0⟩, ⟨-10,0,7,0⟩),
  (⟨3,0,-2,0⟩, ⟨2,0,-1,0⟩, ⟨10,0,-5,0⟩),
  (⟨-4,0,2,0⟩, ⟨0,0,0,0⟩, ⟨-3,0,2,0⟩),
  (⟨3,0,-2,0⟩, ⟨-2,0,1,0⟩, ⟨-2,0,1,0⟩),
  (⟨-2,0,1,0⟩, ⟨3,0,-2,0⟩, ⟨8,0,-5,0⟩),
  (⟨0,0,0,0⟩, ⟨-4,0,2,0⟩, ⟨-11,0,6,0⟩),
  (⟨2,0,-1,0⟩, ⟨3,0,-2,0⟩, ⟨12,0,-7,0⟩),
  (⟨-3,0,2,0⟩, ⟨-2,0,1,0⟩, ⟨-8,0,5,0⟩),
  (⟨0,0,2,0⟩, ⟨0,0,0,0⟩, ⟨3,0,2,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨6,0,3,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,0,0⟩, ⟨12,0,1,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,2,0⟩, ⟨3,0,6,0⟩),
  (⟨0,0,-1,0⟩, ⟨3,0,0,0⟩, ⟨12,0,-1,0⟩),
  (⟨-3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,3,0⟩),
  (⟨0,0,-2,0⟩, ⟨0,0,0,0⟩, ⟨3,0,-2,0⟩),
  (⟨-3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,-3,0⟩),
  (⟨0,0,-1,0⟩, ⟨-3,0,0,0⟩, ⟨-6,0,-1,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,-2,0⟩, ⟨3,0,-6,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,0,0⟩, ⟨-6,0,1,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨6,0,-3,0⟩),
  (⟨3,0,-1,0⟩, ⟨3,0,-1,0⟩, ⟨15,0,-4,0⟩),
  (⟨-3,0,2,0⟩, ⟨0,0,1,0⟩, ⟨0,0,5,0⟩),
  (⟨3,0,-2,0⟩, ⟨0,0,1,0⟩, ⟨6,0,1,0⟩),
  (⟨-3,0,1,0⟩, ⟨3,0,-1,0⟩, ⟨9,0,-2,0⟩),
  (⟨0,0,-1,0⟩, ⟨-3,0,2,0⟩, ⟨-6,0,5,0⟩),
  (⟨-3,0,1,0⟩, ⟨-3,0,1,0⟩, ⟨-9,0,4,0⟩),
  (⟨3,0,-2,0⟩, ⟨0,0,-1,0⟩, ⟨6,0,-5,0⟩),
  (⟨-3,0,2,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,-1,0⟩),
  (⟨3,0,-1,0⟩, ⟨-3,0,1,0⟩, ⟨-3,0,2,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,-2,0⟩, ⟨12,0,-5,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨5,0,0,0⟩),
  (⟨-1,0,1,0⟩, ⟨1,0,1,0⟩, ⟨4,0,4,0⟩),
  (⟨1,0,-1,0⟩, ⟨1,0,1,0⟩, ⟨6,0,2,0⟩),
  (⟨-1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨3,0,0,0⟩),
  (⟨-1,0,-1,0⟩, ⟨-1,0,1,0⟩, ⟨-2,0,2,0⟩),
  (⟨-1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-3,0,0,0⟩),
  (⟨1,0,-1,0⟩, ⟨-1,0,-1,0⟩, ⟨0,0,-4,0⟩),
  (⟨-1,0,1,0⟩, ⟨-1,0,-1,0⟩, ⟨-2,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-1,0,0,0⟩),
  (⟨1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨6,0,-2,0⟩),
  (⟨-1,0,1,0⟩, ⟨0,0,0,0⟩, ⟨0,0,1,0⟩),
  (⟨3,0,-1,0⟩, ⟨-1,0,1,0⟩, ⟨2,0,2,0⟩),
  (⟨-1,0,1,0⟩, ⟨3,0,-1,0⟩, ⟨10,0,-2,0⟩),
  (⟨0,0,0,0⟩, ⟨-1,0,1,0⟩, ⟨-2,0,3,0⟩),
  (⟨1,0,-1,0⟩, ⟨3,0,-1,0⟩, ⟨12,0,-4,0⟩),
  (⟨-3,0,1,0⟩, ⟨-1,0,1,0⟩, ⟨-4,0,4,0⟩),
  (⟨1,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨2,0,-1,0⟩),
  (⟨-3,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨2,0,-2,0⟩),
  (⟨1,0,-1,0⟩, ⟨-3,0,1,0⟩, ⟨-6,0,2,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,-1,0⟩, ⟨4,0,-3,0⟩),
  (⟨-1,0,1,0⟩, ⟨-3,0,1,0⟩, ⟨-8,0,4,0⟩),
  (⟨3,0,-1,0⟩, ⟨1,0,-1,0⟩, ⟨8,0,-4,0⟩),
  (⟨2,0,0,0⟩, ⟨0,0,0,0⟩, ⟨3,0,0,0⟩),
  (⟨0,0,1,0⟩, ⟨1,0,0,0⟩, ⟨4,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨2,0,3,0⟩),
  (⟨0,0,0,0⟩, ⟨2,0,0,0⟩, ⟨7,0,0,0⟩),
  (⟨-1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,3,0⟩),
  (⟨0,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨4,0,-1,0⟩),
  (⟨-2,0,0,0⟩, ⟨0,0,0,0⟩, ⟨-1,0,0,0⟩),
  (⟨0,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨-2,0,-1,0⟩),
  (⟨-1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,-3,0⟩),
  (⟨0,0,0,0⟩, ⟨-2,0,0,0⟩, ⟨-5,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨2,0,-3,0⟩),
  (⟨0,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨-2,0,1,0⟩),
  (⟨1,0,1,0⟩, ⟨1,0,1,0⟩, ⟨5,0,4,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨8,0,3,0⟩),
  (⟨-1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨6,0,3,0⟩),
  (⟨-1,0,-1,0⟩, ⟨1,0,1,0⟩, ⟨3,0,2,0⟩),
  (⟨-2,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨2,0,-1,0⟩),
  (⟨-1,0,-1,0⟩, ⟨-1,0,-1,0⟩, ⟨-3,0,-4,0⟩),
  (⟨-1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨-6,0,-3,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨-4,0,-3,0⟩),
  (⟨1,0,1,0⟩, ⟨-1,0,-1,0⟩, ⟨-1,0,-2,0⟩),
  (⟨2,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨3,0,3,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨4,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨1,0,3,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨7,0,3,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨3,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨1,0,-3,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-2,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨3,0,-3,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨-5,0,3,0⟩),
  (⟨0,1000003,0,-1000003⟩, ⟨0,1000003,0,1000003⟩, ⟨3600004,4000012,0,2000006⟩)]

/-- Coefficients `(A, B, C)` of the 36 lines `A x + B y = C`. -/
def lnList : List (Q4 × Q4 × Q4) := [
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨6,0,1,0⟩, ⟨2,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨8,0,1,0⟩, ⟨2,0,0,0⟩),
  (⟨13,0,0,0⟩, ⟨20,0,-5,0⟩, ⟨8,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨14,0,-7,0⟩, ⟨4,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨4,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨13,0,0,0⟩, ⟨28,0,-7,0⟩, ⟨8,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨-5,0,-4,0⟩, ⟨-1,0,-1,0⟩),
  (⟨1,0,0,0⟩, ⟨6,0,1,0⟩, ⟨2,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-7,0⟩, ⟨0,0,-2,0⟩),
  (⟨3,0,0,0⟩, ⟨9,0,-2,0⟩, ⟨3,0,-1,0⟩),
  (⟨1,0,0,0⟩, ⟨14,0,7,0⟩, ⟨4,0,2,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-5,0⟩, ⟨0,0,-2,0⟩),
  (⟨3,0,0,0⟩, ⟨8,0,1,0⟩, ⟨2,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,-2,0⟩, ⟨-1,0,-1,0⟩),
  (⟨0,0,0,0⟩, ⟨3,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨6,0,-1,0⟩, ⟨2,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨4,0,-1,0⟩, ⟨2,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨10,0,5,0⟩, ⟨4,0,2,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨9,0,-4,0⟩, ⟨3,0,-1,0⟩),
  (⟨3,0,0,0⟩, ⟨6,0,-1,0⟩, ⟨2,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨10,0,-5,0⟩, ⟨4,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨4,0,-1,0⟩, ⟨2,0,0,0⟩),
  (⟨2,0,0,0⟩, ⟨3,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨3,0,0,0⟩, ⟨1,0,0,0⟩)]

/-- The indices of the ten points on each of the 36 lines. -/
def idxList : List (List ℕ) := [
  [0, 1, 6, 35, 40, 45, 50, 79, 84, 91],
  [0, 2, 7, 36, 41, 46, 51, 80, 85, 93],
  [0, 3, 8, 37, 42, 47, 52, 81, 86, 99],
  [0, 4, 9, 38, 43, 48, 53, 82, 87, 96],
  [0, 5, 10, 39, 44, 49, 54, 83, 88, 98],
  [0, 11, 17, 23, 29, 55, 61, 67, 73, 89],
  [0, 12, 18, 24, 30, 56, 62, 68, 74, 90],
  [0, 13, 19, 25, 31, 57, 63, 69, 75, 92],
  [0, 14, 20, 26, 32, 58, 64, 70, 76, 94],
  [0, 15, 21, 27, 33, 59, 65, 71, 77, 95],
  [0, 16, 22, 28, 34, 60, 66, 72, 78, 97],
  [1, 2, 24, 26, 47, 67, 71, 82, 88, 97],
  [1, 5, 14, 15, 36, 38, 57, 60, 68, 73],
  [1, 8, 11, 22, 43, 56, 65, 69, 76, 93],
  [1, 23, 25, 46, 54, 70, 78, 81, 87, 95],
  [2, 3, 25, 27, 45, 48, 68, 72, 83, 89],
  [2, 9, 11, 12, 35, 44, 57, 66, 70, 77],
  [2, 15, 16, 37, 39, 58, 61, 69, 74, 91],
  [3, 4, 26, 28, 46, 49, 69, 73, 79, 90],
  [3, 6, 16, 17, 38, 59, 62, 70, 75, 93],
  [3, 10, 12, 13, 36, 55, 58, 71, 78, 96],
  [4, 5, 27, 29, 47, 70, 74, 80, 84, 92],
  [4, 7, 17, 18, 39, 40, 60, 63, 71, 76],
  [4, 13, 14, 35, 37, 56, 59, 67, 72, 98],
  [5, 8, 18, 19, 41, 61, 64, 72, 77, 96],
  [5, 28, 30, 48, 50, 71, 75, 81, 85, 94],
  [6, 7, 30, 32, 52, 73, 77, 83, 87, 97],
  [6, 10, 20, 21, 41, 43, 63, 66, 67, 74],
  [6, 29, 31, 49, 51, 72, 76, 82, 86, 95],
  [7, 8, 31, 33, 50, 53, 74, 78, 88, 89],
  [7, 21, 22, 42, 44, 55, 64, 68, 75, 91],
  [8, 9, 32, 34, 51, 54, 67, 75, 84, 90],
  [9, 10, 23, 33, 52, 68, 76, 79, 85, 92],
  [9, 19, 20, 40, 42, 62, 65, 73, 78, 98],
  [10, 24, 34, 45, 53, 69, 77, 80, 86, 94],
  [89, 90, 91, 92, 93, 94, 95, 96, 97, 98]]

/-- The modulus, and square roots of 2 and 3 modulo it. -/
abbrev p : ℕ := 1048583
def r2 : ℤ := 459062
def r3 : ℤ := 118674

/-- Packed tables (24 bits per entry): inverses of `Z`, and affine coordinates, modulo `p`. -/
def wT : ℕ := 6447639725702289162626954185698804658719644686082351444006214268191263511983039130295479808772776283879080661284392273847887444546950766336105134687867788189092034314904999539358423060303199630727156049474889953028196261808697747727699696291587155971468844890194967788101329875789494931303578864517194526626153971029802082113701055234879410264107253468240900652878549595543457531758522991560855879020794579104310992194199227742478251968033726879942959932528304285545470941938104643627498259850895031297329764193562971093992969875000821841933729593462477535268773861967201042467044551614786280258978854211636932860759009163019346037001482824462433507154671469186328369724522300607244879071138033377427997135414670452064257
def xT : ℕ := 4426231814902832410918227961341222612947974554765863286711353698251080001374611319044741230715529188686342634993553885544286818819184199847401792041263558011700211571585137045075280587223606915433083159574199050989175179470610059493874956349027264698029842751504875736061807311698292988592736071325961499070735147795054343401622566560796000851058785056793226864024261022576446186462712495825615335457714494636423537761784509246394875598108588407717844155917045816949261408613730689740184211677187121408040792929036001485882967606644875083648046361297006254114112843259216485080997010451246781977140089990908166717011164129911125352955807542833668676726183300368947635126000608966478495926740397513914208500792740448043008
def yT : ℕ := 16052070528890664695854180231618804853689930763048169588154407647389535229933644562487010209306177811305742970325849393515774759641992099244943905009788796864667199395943304519001303109237488887495476770284246100802334010449110303116144303374918213856057788906710434669984530027125308185912305027091034578331578424188030865043122894783054364180523923805152639848724745482774792095925428398666953104547615792734521358564142025755655776856575129707081326097166406335571440247760239478635126449693436880893382708057867408595391215964985658340367077634896016115459727223512775321364352178745395537150892005637140557538214787258897802056973162616054425721620590140069287874895913480227155066245846289334990946541785962610950144

/-! ### The real embedding -/

noncomputable def φ (x : Q4) : ℝ := x.a + x.b * √2 + x.c * √3 + x.d * (√2 * √3)

lemma s2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
lemma s3 : √3 * √3 = (3:ℝ) := Real.mul_self_sqrt (by norm_num)

lemma φ_mul (x y : Q4) : φ (x.mul y) = φ x * φ y := by
  simp only [φ, Q4.mul]; push_cast
  linear_combination (-(x.b*y.b : ℝ) - x.b*y.d*√3 - x.d*y.b*√3 - x.d*y.d*(√3*√3)) * s2
    + (-(x.c*y.c : ℝ) - x.c*y.d*√2 - x.d*y.c*√2 - 2*x.d*y.d) * s3
lemma φ_add (x y : Q4) : φ (x.add y) = φ x + φ y := by simp only [φ, Q4.add]; push_cast; ring
lemma φ_sub (x y : Q4) : φ (x.sub y) = φ x - φ y := by simp only [φ, Q4.sub]; push_cast; ring

/-- `u² = m v²` in integers forces `u = v = 0` when `√m` is irrational. -/
lemma sq_eq {m : ℕ} (hm : Irrational √(m:ℝ)) {u v : ℤ} (h : u^2 = m * v^2) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hv
    have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
    apply hm
    refine ⟨|(u:ℚ) / v|, ?_⟩
    have h' : (u:ℝ)^2 = m * (v:ℝ)^2 := by exact_mod_cast h
    have : (m:ℝ) = ((u:ℝ)/v)^2 := by field_simp; linarith
    rw [this, Real.sqrt_sq_eq_abs]; push_cast; rfl
  subst hv
  exact ⟨by simpa using h, rfl⟩

lemma irr2 : Irrational √((2:ℕ):ℝ) := Nat.Prime.irrational_sqrt (by norm_num)
lemma irr3 : Irrational √((3:ℕ):ℝ) := Nat.Prime.irrational_sqrt (by norm_num)
lemma irr6 : Irrational √((6:ℕ):ℝ) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have : r < 3 := by nlinarith
  interval_cases r <;> omega

/-- `1, √2, √3, √6` are independent over the integers. -/
lemma φ_inj0 {x : Q4} (h : φ x = 0) : x = ⟨0,0,0,0⟩ := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [φ] at h
  have h1 : ((a^2 + 2*b^2 - 3*c^2 - 6*d^2 : ℤ):ℝ) + ((2*a*b - 6*c*d : ℤ):ℝ) * √2 = 0 := by
    push_cast
    linear_combination (a + b*√2 - √3*(c + d*√2)) * h - (b^2 - 3*d^2 : ℝ) * s2
      + (c + d*√2 : ℝ)^2 * s3
  have h2 : (2*a*b - 6*c*d : ℤ) = 0 ∧ (a^2 + 2*b^2 - 3*c^2 - 6*d^2 : ℤ) = 0 := by
    generalize (2*a*b - 6*c*d : ℤ) = v at *
    generalize (a^2 + 2*b^2 - 3*c^2 - 6*d^2 : ℤ) = u at *
    have : u^2 = (2:ℕ) * v^2 := by
      have : (u:ℝ)^2 = 2 * (v:ℝ)^2 := by
        linear_combination (u - v*√2 : ℝ) * h1 + (v:ℝ)^2 * s2
      exact_mod_cast this
    exact (sq_eq irr2 this).symm
  obtain ⟨h2, h3⟩ := h2
  have h4 : (a^2 - 3*c^2) * (a^2 - 6*d^2) = 0 := by
    have e1 : a*b = 3*(c*d) := by linarith
    have e2 : 2*b^2 = 3*c^2 + 6*d^2 - a^2 := by linarith
    have e3 : a^2 * (2*b^2) = 18*(c*d)^2 := by
      calc a^2 * (2*b^2) = 2*(a*b)^2 := by ring
        _ = _ := by rw [e1]; ring
    rw [e2] at e3; linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · obtain ⟨rfl, rfl⟩ := sq_eq irr3 (u := a) (v := c) (by push_cast; linarith)
    have h : (b:ℝ) + d * √3 = 0 := by
      have : √2 * ((b:ℝ) + d * √3) = 0 := by push_cast at h; linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have : (b:ℝ)^2 = 3 * (d:ℝ)^2 := by linear_combination (b - d*√3 : ℝ) * h + (d:ℝ)^2 * s3
    obtain ⟨rfl, rfl⟩ := sq_eq irr3 (u := b) (v := d) (by exact_mod_cast this)
    rfl
  · obtain ⟨rfl, rfl⟩ := sq_eq irr6 (u := a) (v := d) (by push_cast; linarith)
    have h : (2*b:ℝ) + c * (√2 * √3) = 0 := by
      push_cast at h
      linear_combination √2 * h - (b:ℝ) * s2
    have : ((2*b:ℤ):ℝ)^2 = 6 * (c:ℝ)^2 := by
      push_cast
      linear_combination (2*b - c*(√2*√3) : ℝ) * h + (c:ℝ)^2 * (√3*√3) * s2 + 2*(c:ℝ)^2 * s3
    obtain ⟨hb, rfl⟩ := sq_eq irr6 (u := 2*b) (v := c) (by exact_mod_cast this)
    obtain rfl : b = 0 := by omega
    rfl

/-! ### Reduction modulo `p` -/

def ψz (x : Q4) : ℤ := x.a + x.b * r2 + x.c * r3 + x.d * (r2 * r3)
def ψ (x : Q4) : ZMod p := (ψz x : ℤ)

lemma t2 : (r2 : ZMod p) * r2 = 2 := by
  have : ((r2 * r2 : ℤ) : ZMod p) = ((2:ℤ) : ZMod p) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; decide +kernel
  exact_mod_cast this
lemma t3 : (r3 : ZMod p) * r3 = 3 := by
  have : ((r3 * r3 : ℤ) : ZMod p) = ((3:ℤ) : ZMod p) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; decide +kernel
  exact_mod_cast this

lemma ψ_mul (x y : Q4) : ψ (x.mul y) = ψ x * ψ y := by
  simp only [ψ, ψz, Q4.mul]; push_cast
  linear_combination (-(x.b*y.b : ZMod p) - x.b*y.d*r3 - x.d*y.b*r3 - x.d*y.d*(r3*r3)) * t2
    + (-(x.c*y.c : ZMod p) - x.c*y.d*r2 - x.d*y.c*r2 - 2*x.d*y.d) * t3
lemma ψ_add (x y : Q4) : ψ (x.add y) = ψ x + ψ y := by
  simp only [ψ, ψz, Q4.add]; push_cast; ring
lemma ψ_sub (x y : Q4) : ψ (x.sub y) = ψ x - ψ y := by
  simp only [ψ, ψz, Q4.sub]; push_cast; ring

lemma ψ_zero {x : Q4} (h : φ x = 0) : ψ x = 0 := by
  rw [φ_inj0 h]; simp [ψ, ψz]

/-! ### Tables and kernel checks -/

def zero : Q4 := ⟨0,0,0,0⟩
def pt (i : ℕ) : Q4 × Q4 × Q4 := ptList.getD i (zero, zero, zero)
def ln (j : ℕ) : Q4 × Q4 × Q4 := lnList.getD j (zero, zero, zero)
def idx (j : ℕ) : List ℕ := idxList.getD j []
/-- Entry `i` of a packed table. -/
def ent (T i : ℕ) : ℕ := (T / 2^(24*i)) % 16777216

def chkTab : Bool := (List.range 100).all fun i =>
  decide ((p:ℤ) ∣ 1 - ψz (pt i).2.2 * (ent wT i : ℤ)) &&
  decide ((p:ℤ) ∣ (ent xT i : ℤ) - ψz (pt i).1 * (ent wT i : ℤ)) &&
  decide ((p:ℤ) ∣ (ent yT i : ℤ) - ψz (pt i).2.1 * (ent wT i : ℤ))
lemma chkTab_eq : chkTab = true := by decide +kernel

def chkInc : Bool := (List.range 36).all fun j => (idx j).all fun k =>
  decide (((ln j).1.mul (pt k).1).add ((ln j).2.1.mul (pt k).2.1) = (ln j).2.2.mul (pt k).2.2)
lemma chkInc_eq : chkInc = true := by decide +kernel

lemma chkLn : ∀ j < 36, (ln j).1 ≠ zero ∨ (ln j).2.1 ≠ zero := by decide +kernel
lemma chkIdx : ∀ j < 36, (idx j).Nodup ∧ (idx j).length = 10 ∧ ∀ k ∈ idx j, k < 100 := by
  decide +kernel
lemma chkIdxInj : ∀ i < 36, ∀ j < 36, (∀ k ∈ idx i, k ∈ idx j) → i = j := by decide +kernel

/-- Collinearity modulo `p`. -/
def col (xi yi xj yj xk yk : ℕ) : Bool :=
  Nat.beq ((xi*yj + xj*yk + xk*yi) % p) ((xj*yi + xk*yj + xi*yk) % p)
/-- The number of `k < n` with `f k`. -/
def cnt (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bif f n then cnt f n + 1 else cnt f n
def colI (i j k : ℕ) : Bool := col (ent xT i) (ent yT i) (ent xT j) (ent yT j) (ent xT k) (ent yT k)

lemma chkDist : ∀ i < 100, ∀ j < i, ent xT i ≠ ent xT j ∨ ent yT i ≠ ent yT j := by decide +kernel
/-- At most ten points are collinear with two points of the same block. -/
lemma chkBlock : ∀ b < 10, ∀ i < 10, ∀ j < i, Nat.ble (cnt (colI (10*b+i) (10*b+j)) 100) 10 = true := by
  decide +kernel

lemma card_cnt (f : ℕ → Bool) (n : ℕ) : ((Finset.range n).filter (fun k => f k = true)).card = cnt f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, cnt]
    cases h : f n
    · simpa using ih
    · simp [ih]

/-! ### The points -/

noncomputable def X (i : ℕ) : ℝ := φ (pt i).1
noncomputable def Y (i : ℕ) : ℝ := φ (pt i).2.1
noncomputable def Z (i : ℕ) : ℝ := φ (pt i).2.2
noncomputable def P (i : ℕ) : ℝ × ℝ := (X i / Z i, Y i / Z i)

lemma tab {i : ℕ} (hi : i < 100) : ψ (pt i).2.2 * (ent wT i : ZMod p) = 1 ∧
    ψ (pt i).1 * (ent wT i : ZMod p) = ent xT i ∧ ψ (pt i).2.1 * (ent wT i : ZMod p) = ent yT i := by
  have h := chkTab_eq
  simp only [chkTab, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma Z_ne {i : ℕ} (hi : i < 100) : Z i ≠ 0 := by
  intro h
  have h1 := (tab hi).1
  rw [ψ_zero h, zero_mul] at h1
  have : ((0:ℕ) : ZMod p) = ((1:ℕ) : ZMod p) := by exact_mod_cast h1
  rw [ZMod.natCast_eq_natCast_iff'] at this
  revert this; decide +kernel

lemma ent_lt : ∀ i < 100, ent xT i < p ∧ ent yT i < p := by decide +kernel

lemma P_inj {i j : ℕ} (hi : i < 100) (hj : j < 100) (h : P i = P j) : i = j := by
  have key : ∀ u v : Q4, φ u / Z i = φ v / Z j →
      ψ u * (ent wT i : ZMod p) = ψ v * (ent wT j : ZMod p) := by
    intro u v h
    rw [div_eq_div_iff (Z_ne hi) (Z_ne hj)] at h
    have h0 : φ ((u.mul (pt j).2.2).sub (v.mul (pt i).2.2)) = 0 := by
      rw [φ_sub, φ_mul, φ_mul]; exact sub_eq_zero.mpr h
    have h1 := ψ_zero h0
    rw [ψ_sub, ψ_mul, ψ_mul] at h1
    linear_combination (ent wT i : ZMod p) * (ent wT j : ZMod p) * h1
      - ψ u * (ent wT i : ZMod p) * (tab hj).1 + ψ v * (ent wT j : ZMod p) * (tab hi).1
  have hx := key _ _ (congrArg Prod.fst h)
  have hy := key _ _ (congrArg Prod.snd h)
  rw [(tab hi).2.1, (tab hj).2.1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ent_lt i hi).1,
    Nat.mod_eq_of_lt (ent_lt j hj).1] at hx
  rw [(tab hi).2.2, (tab hj).2.2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ent_lt i hi).2,
    Nat.mod_eq_of_lt (ent_lt j hj).2] at hy
  rcases lt_trichotomy i j with hl | hl | hl
  · rcases chkDist j hj i hl with h | h
    · exact absurd hx.symm h
    · exact absurd hy.symm h
  · exact hl
  · rcases chkDist i hi j hl with h | h
    · exact absurd hx h
    · exact absurd hy h

/-- Three of the points on a real line are collinear modulo `p`. -/
lemma col_of_line {a b c : ℝ} (hab : (a, b) ≠ (0, 0)) {i j k : ℕ} (hi : i < 100) (hj : j < 100)
    (hk : k < 100) (h1 : a * (P i).1 + b * (P i).2 = c) (h2 : a * (P j).1 + b * (P j).2 = c)
    (h3 : a * (P k).1 + b * (P k).2 = c) : colI i j k = true := by
  have hom : ∀ {i}, i < 100 → a * (P i).1 + b * (P i).2 = c → a * X i + b * Y i = c * Z i := by
    intro i hi h
    have := Z_ne hi
    rw [← h]; simp only [P]; field_simp
  replace h1 := hom hi h1
  replace h2 := hom hj h2
  replace h3 := hom hk h3
  have hdet : X i * (Y j * Z k - Y k * Z j) - X j * (Y i * Z k - Y k * Z i)
      + X k * (Y i * Z j - Y j * Z i) = 0 := by
    have ha : a * (X i * (Y j * Z k - Y k * Z j) - X j * (Y i * Z k - Y k * Z i)
      + X k * (Y i * Z j - Y j * Z i)) = 0 := by
      linear_combination (Y j * Z k - Y k * Z j) * h1 - (Y i * Z k - Y k * Z i) * h2
        + (Y i * Z j - Y j * Z i) * h3
    have hb : b * (X i * (Y j * Z k - Y k * Z j) - X j * (Y i * Z k - Y k * Z i)
      + X k * (Y i * Z j - Y j * Z i)) = 0 := by
      linear_combination -(X j * Z k - X k * Z j) * h1 + (X i * Z k - X k * Z i) * h2
        - (X i * Z j - X j * Z i) * h3
    rcases mul_eq_zero.mp ha with ha | ha
    · rcases mul_eq_zero.mp hb with hb | hb
      · exact absurd (by rw [ha, hb]) hab
      · exact hb
    · exact ha
  simp only [X, Y, Z, ← φ_mul, ← φ_sub, ← φ_add] at hdet
  have h := ψ_zero hdet
  simp only [ψ_mul, ψ_sub, ψ_add] at h
  obtain ⟨i1, i2, i3⟩ := tab hi
  obtain ⟨j1, j2, j3⟩ := tab hj
  obtain ⟨k1, k2, k3⟩ := tab hk
  have hm : (((ent xT i * ent yT j + ent xT j * ent yT k + ent xT k * ent yT i : ℕ)) : ZMod p)
      = ((ent xT j * ent yT i + ent xT k * ent yT j + ent xT i * ent yT k : ℕ) : ZMod p) := by
    push_cast
    rw [← i2, ← i3, ← j2, ← j3, ← k2, ← k3]
    generalize (ent wT i : ZMod p) = wi at *
    generalize (ent wT j : ZMod p) = wj at *
    generalize (ent wT k : ZMod p) = wk at *
    generalize ψ (pt i).1 = xi at *
    generalize ψ (pt i).2.1 = yi at *
    generalize ψ (pt i).2.2 = zi at *
    generalize ψ (pt j).1 = xj at *
    generalize ψ (pt j).2.1 = yj at *
    generalize ψ (pt j).2.2 = zj at *
    generalize ψ (pt k).1 = xk at *
    generalize ψ (pt k).2.1 = yk at *
    generalize ψ (pt k).2.2 = zk at *
    linear_combination wi * wj * wk * h - (xi*wi*yj*wj - xj*wj*yi*wi) * k1
      - (xj*wj*yk*wk - xk*wk*yj*wj) * i1 - (xk*wk*yi*wi - xi*wi*yk*wk) * j1
  rw [ZMod.natCast_eq_natCast_iff'] at hm
  simp only [colI, col]
  rw [hm]; exact Nat.beq_refl _

/-! ### The theorem -/

/-- A line of the real plane: the solutions of `a x + b y = c`, with `(a, b) ≠ (0, 0)`. -/
def IsLine (l : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a, b) ≠ (0, 0) ∧ l = {q | a * q.1 + b * q.2 = c}

open Classical in
/-- The indices of the points on `l`. -/
noncomputable def on (l : Set (ℝ × ℝ)) : Finset ℕ := (Finset.range 100).filter (fun i => P i ∈ l)

lemma on_le {l : Set (ℝ × ℝ)} (hl : IsLine l) : (on l).card ≤ 10 := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  by_contra hc
  push Not at hc
  have mem : ∀ i ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c},
      i < 100 ∧ a * (P i).1 + b * (P i).2 = c := by
    intro i hi; simpa [on] using hi
  obtain ⟨i, hi, j, hj, hij, hb⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.range 10) (f := fun i => i / 10) (by simpa using hc)
    (by intro i hi; have := (mem i hi).1; simp; omega)
  wlog hlt : j < i generalizing i j
  · exact this j hj i hi hij.symm hb.symm (by omega)
  obtain ⟨hi1, hi2⟩ := mem i hi
  obtain ⟨hj1, hj2⟩ := mem j hj
  have hb' : i / 10 = j / 10 := hb
  have h := chkBlock (i/10) (by omega) (i%10) (by omega) (j%10) (by omega)
  rw [show 10*(i/10) + i%10 = i by omega, show 10*(i/10) + j%10 = j by omega] at h
  have h := Nat.le_of_ble_eq_true h
  rw [← card_cnt] at h
  have hs : on {q : ℝ × ℝ | a * q.1 + b * q.2 = c} ⊆
      (Finset.range 100).filter (fun k => colI i j k = true) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, col_of_line hab hi1 hj1 hk1 hi2 hj2 hk2⟩
  exact absurd (Finset.card_le_card hs) (by omega)

/-- The 36 lines. -/
noncomputable def line (j : ℕ) : Set (ℝ × ℝ) :=
  {q | φ (ln j).1 * q.1 + φ (ln j).2.1 * q.2 = φ (ln j).2.2}

lemma line_isLine {j : ℕ} (hj : j < 36) : IsLine (line j) := by
  refine ⟨_, _, _, ?_, rfl⟩
  intro h
  rw [Prod.mk.injEq] at h
  rcases chkLn j hj with h' | h'
  · exact h' (φ_inj0 h.1)
  · exact h' (φ_inj0 h.2)

lemma idx_sub {j : ℕ} (hj : j < 36) : (idx j).toFinset ⊆ on (line j) := by
  intro k hk
  rw [List.mem_toFinset] at hk
  have hk1 := (chkIdx j hj).2.2 k hk
  have h := chkInc_eq
  simp only [chkInc, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have h := congrArg φ (h j hj k hk)
  rw [φ_add, φ_mul, φ_mul, φ_mul] at h
  have hz := Z_ne hk1
  have : P k ∈ line j := by
    simp only [line, Set.mem_ofPred_eq, P]
    simp only [X, Y, Z] at hz ⊢
    field_simp
    linarith
  simpa [on] using ⟨hk1, this⟩

lemma on_line {j : ℕ} (hj : j < 36) : on (line j) = (idx j).toFinset ∧ (on (line j)).card = 10 := by
  have hc : (idx j).toFinset.card = 10 := by
    rw [List.toFinset_card_of_nodup (chkIdx j hj).1, (chkIdx j hj).2.1]
  have h := Finset.eq_of_subset_of_card_le (idx_sub hj) (by rw [hc]; exact on_le (line_isLine hj))
  exact ⟨h.symm, by rw [← h, hc]⟩

lemma line_inj {i j : ℕ} (hi : i < 36) (hj : j < 36) (h : line i = line j) : i = j := by
  apply chkIdxInj i hi j hj
  intro k hk
  have : k ∈ (idx j).toFinset := by
    rw [← (on_line hj).1, ← h, (on_line hi).1]; exact List.mem_toFinset.mpr hk
  exact List.mem_toFinset.mp this

/-- The set of 100 points. -/
noncomputable def S : Finset (ℝ × ℝ) := (Finset.range 100).image P

lemma P_injOn : Set.InjOn P (Finset.range 100 : Finset ℕ) := by
  intro i hi j hj h
  exact P_inj (by simpa using hi) (by simpa using hj) h

lemma ncard_eq (l : Set (ℝ × ℝ)) : ((S : Set (ℝ × ℝ)) ∩ l).ncard = (on l).card := by
  have : (S : Set (ℝ × ℝ)) ∩ l = P '' (on l : Set ℕ) := by
    ext q
    simp only [S, on, Set.mem_inter_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hq⟩; exact ⟨i, ⟨hi, hq⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hq⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hq⟩
  have hsub : (on l : Set ℕ) ⊆ (Finset.range 100 : Finset ℕ) := by
    intro i hi
    simp only [on, Finset.mem_coe, Finset.mem_filter] at hi
    exact hi.1
  rw [this, (P_injOn.mono hsub).ncard_image, Set.ncard_coe_finset]

/-- There are 100 points in the real plane and 36 distinct lines that contain exactly ten of the
points each, and no line contains more than ten of the points. -/
theorem main : ∃ S : Finset (ℝ × ℝ), S.card = 100 ∧
    (∃ L : Finset (Set (ℝ × ℝ)), L.card = 36 ∧
      ∀ l ∈ L, IsLine l ∧ ((S : Set (ℝ × ℝ)) ∩ l).ncard = 10) ∧
    ∀ l, IsLine l → ((S : Set (ℝ × ℝ)) ∩ l).ncard ≤ 10 := by
  classical
  refine ⟨S, ?_, ⟨(Finset.range 36).image line, ?_, ?_⟩, ?_⟩
  · rw [S, Finset.card_image_of_injOn P_injOn, Finset.card_range]
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact line_inj (by simpa using hi) (by simpa using hj) h
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    have hj := Finset.mem_range.mp hj
    exact ⟨line_isLine hj, by rw [ncard_eq]; exact (on_line hj).2⟩
  · intro l hl
    rw [ncard_eq]; exact on_le hl

end Hundred

#print axioms Hundred.main

#print axioms Hundred.main
#check @Hundred.main
