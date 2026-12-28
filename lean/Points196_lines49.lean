import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

section S_Fourteen

/-!
# 196 points and 49 lines of fourteen

There are 196 points of the real plane and 49 lines that contain exactly 14 of them each, while no
line contains more than 14 (`Fourteen.main`). So `3 n + 6 = 48` is not the maximum for `n = 14`.

The points have coordinates in `ℚ(√2, √3)`.
* Incidences are checked exactly, with integer coordinates in the basis `1, √2, √3, √6`.
* For the upper bound the points are reduced modulo a number `p` in which 2 and 3 are squares.
  Collinear points stay collinear modulo `p`. Fifteen of 196 points contain two in the same block of
  14 consecutive indices, so it is enough to count, for the 1274 pairs in a common block, the points
  that are collinear with the pair modulo `p`.
All computations are done by the kernel.
-/

namespace Fourteen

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

/-- Homogeneous coordinates `(X, Y, Z)` of the 196 points. -/
def ptList : List (Q4 × Q4 × Q4) := [
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨9,0,-4,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨3,0,4,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨5,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨1,0,4,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨9,0,4,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨4,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨-7,0,-4,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨1,0,-4,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-3,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨3,0,-4,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨-7,0,4,0⟩),
  (⟨3,0,1,0⟩, ⟨0,0,0,0⟩, ⟨9,0,1,0⟩),
  (⟨2,0,1,0⟩, ⟨1,0,0,0⟩, ⟨12,0,1,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨9,0,4,0⟩),
  (⟨3,0,1,0⟩, ⟨3,0,1,0⟩, ⟨27,0,5,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,0,0⟩, ⟨18,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨15,0,4,0⟩),
  (⟨0,0,0,0⟩, ⟨3,0,1,0⟩, ⟨18,0,4,0⟩),
  (⟨0,0,-1,0⟩, ⟨3,0,2,0⟩, ⟨18,0,7,0⟩),
  (⟨-3,0,-2,0⟩, ⟨6,0,3,0⟩, ⟨27,0,10,0⟩),
  (⟨6,0,3,0⟩, ⟨-3,0,-2,0⟩, ⟨0,0,-5,0⟩),
  (⟨3,0,2,0⟩, ⟨0,0,-1,0⟩, ⟨9,0,-2,0⟩),
  (⟨3,0,2,0⟩, ⟨0,0,0,0⟩, ⟨6,0,2,0⟩),
  (⟨3,0,2,0⟩, ⟨0,0,1,0⟩, ⟨9,0,6,0⟩),
  (⟨3,0,3,0⟩, ⟨3,0,1,0⟩, ⟨27,0,7,0⟩),
  (⟨1,0,1,0⟩, ⟨1,0,1,0⟩, ⟨11,0,5,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,2,0⟩, ⟨24,0,9,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,1,0⟩, ⟨3,0,4,0⟩),
  (⟨-1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨13,0,4,0⟩),
  (⟨-3,0,-1,0⟩, ⟨3,0,3,0⟩, ⟨21,0,11,0⟩),
  (⟨-3,0,-1,0⟩, ⟨3,0,1,0⟩, ⟨15,0,3,0⟩),
  (⟨-6,0,-3,0⟩, ⟨3,0,2,0⟩, ⟨12,0,5,0⟩),
  (⟨-3,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨3,0,-1,0⟩),
  (⟨-3,0,-2,0⟩, ⟨0,0,-1,0⟩, ⟨3,0,-6,0⟩),
  (⟨-6,0,-3,0⟩, ⟨-3,0,-2,0⟩, ⟨-12,0,-11,0⟩),
  (⟨3,0,2,0⟩, ⟨6,0,3,0⟩, ⟨33,0,14,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,2,0⟩, ⟨18,0,9,0⟩),
  (⟨0,0,-1,0⟩, ⟨3,0,0,0⟩, ⟨18,0,-1,0⟩),
  (⟨-3,0,-1,0⟩, ⟨3,0,1,0⟩, ⟨21,0,3,0⟩),
  (⟨-3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨3,0,4,0⟩),
  (⟨-2,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨8,0,-1,0⟩),
  (⟨0,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨3,0,-1,0⟩),
  (⟨-3,0,-2,0⟩, ⟨0,0,-1,0⟩, ⟨9,0,-6,0⟩),
  (⟨-3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨3,0,-4,0⟩),
  (⟨-1,0,-1,0⟩, ⟨-1,0,-1,0⟩, ⟨1,0,-5,0⟩),
  (⟨-3,0,-1,0⟩, ⟨-3,0,-3,0⟩, ⟨-3,0,-13,0⟩),
  (⟨0,0,-1,0⟩, ⟨-3,0,-2,0⟩, ⟨-6,0,-9,0⟩),
  (⟨0,0,0,0⟩, ⟨-3,0,-2,0⟩, ⟨-9,0,-8,0⟩),
  (⟨-3,0,-3,0⟩, ⟨3,0,1,0⟩, ⟨21,0,1,0⟩),
  (⟨-3,0,-2,0⟩, ⟨0,0,0,0⟩, ⟨0,0,-2,0⟩),
  (⟨-3,0,-3,0⟩, ⟨-3,0,-1,0⟩, ⟨-3,0,-7,0⟩),
  (⟨0,0,-1,0⟩, ⟨-3,0,0,0⟩, ⟨-6,0,-1,0⟩),
  (⟨0,0,-1,0⟩, ⟨-3,0,-2,0⟩, ⟨0,0,-9,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨3,0,-4,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨-1,0,-4,0⟩),
  (⟨3,0,1,0⟩, ⟨-3,0,-3,0⟩, ⟨3,0,-11,0⟩),
  (⟨3,0,1,0⟩, ⟨-3,0,-1,0⟩, ⟨-3,0,-3,0⟩),
  (⟨-3,0,-1,0⟩, ⟨-3,0,-1,0⟩, ⟨-9,0,-5,0⟩),
  (⟨-1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨-3,0,-4,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,-2,0⟩, ⟨0,0,-7,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,0,0⟩, ⟨-6,0,1,0⟩),
  (⟨1,0,1,0⟩, ⟨-1,0,-1,0⟩, ⟨3,0,-3,0⟩),
  (⟨3,0,3,0⟩, ⟨-3,0,-1,0⟩, ⟨3,0,-1,0⟩),
  (⟨0,0,1,0⟩, ⟨0,0,0,0⟩, ⟨3,0,1,0⟩),
  (⟨3,0,1,0⟩, ⟨3,0,1,0⟩, ⟨21,0,5,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,-2,0⟩, ⟨-6,0,-7,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨9,0,-4,0⟩),
  (⟨3,0,2,0⟩, ⟨0,0,-1,0⟩, ⟨15,0,-2,0⟩),
  (⟨0,0,1,0⟩, ⟨0,0,0,0⟩, ⟨6,0,1,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,2,0⟩, ⟨-6,0,9,0⟩),
  (⟨0,0,1,0⟩, ⟨1,0,0,0⟩, ⟨10,0,1,0⟩),
  (⟨0,0,1,0⟩, ⟨0,0,1,0⟩, ⟨6,0,5,0⟩),
  (⟨0,0,1,0⟩, ⟨0,0,-1,0⟩, ⟨6,0,-3,0⟩),
  (⟨0,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨2,0,1,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,-2,0⟩, ⟨18,0,-7,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨4,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨15,0,4,0⟩),
  (⟨3,0,-1,0⟩, ⟨3,0,-1,0⟩, ⟨21,0,-5,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨7,0,4,0⟩),
  (⟨3,0,-1,0⟩, ⟨3,0,1,0⟩, ⟨27,0,3,0⟩),
  (⟨3,0,1,0⟩, ⟨-3,0,1,0⟩, ⟨3,0,5,0⟩),
  (⟨3,0,1,0⟩, ⟨3,0,-1,0⟩, ⟨27,0,-3,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,0,0⟩, ⟨24,0,1,0⟩),
  (⟨-3,0,2,0⟩, ⟨0,0,1,0⟩, ⟨3,0,6,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨7,0,0,0⟩),
  (⟨-3,0,1,0⟩, ⟨3,0,1,0⟩, ⟨21,0,5,0⟩),
  (⟨0,0,-1,0⟩, ⟨0,0,-1,0⟩, ⟨6,0,-5,0⟩),
  (⟨-1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨5,0,-4,0⟩),
  (⟨3,0,-2,0⟩, ⟨0,0,-1,0⟩, ⟨9,0,-6,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨6,0,-4,0⟩),
  (⟨-3,0,2,0⟩, ⟨0,0,-1,0⟩, ⟨3,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨7,0,-4,0⟩),
  (⟨-3,0,1,0⟩, ⟨-3,0,-1,0⟩, ⟨-3,0,-3,0⟩),
  (⟨0,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-1,0,0,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,0,0⟩, ⟨0,0,1,0⟩),
  (⟨3,0,-1,0⟩, ⟨-3,0,1,0⟩, ⟨-3,0,3,0⟩),
  (⟨3,0,-1,0⟩, ⟨-3,0,-1,0⟩, ⟨3,0,-5,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨15,0,-4,0⟩),
  (⟨-3,0,2,0⟩, ⟨0,0,0,0⟩, ⟨0,0,2,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,2,0⟩, ⟨0,0,9,0⟩),
  (⟨-1,0,1,0⟩, ⟨-1,0,1,0⟩, ⟨1,0,5,0⟩),
  (⟨3,0,-1,0⟩, ⟨-3,0,3,0⟩, ⟨3,0,11,0⟩),
  (⟨-3,0,3,0⟩, ⟨-3,0,1,0⟩, ⟨-3,0,7,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨-1,0,4,0⟩),
  (⟨-9,0,6,0⟩, ⟨0,0,-1,0⟩, ⟨-3,0,2,0⟩),
  (⟨3,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨9,0,-1,0⟩),
  (⟨0,0,0,0⟩, ⟨-3,0,1,0⟩, ⟨-6,0,4,0⟩),
  (⟨2,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨4,0,-1,0⟩),
  (⟨-3,0,2,0⟩, ⟨-6,0,3,0⟩, ⟨-21,0,14,0⟩),
  (⟨3,0,-1,0⟩, ⟨-3,0,1,0⟩, ⟨3,0,3,0⟩),
  (⟨6,0,-3,0⟩, ⟨3,0,-2,0⟩, ⟨24,0,-11,0⟩),
  (⟨6,0,-1,0⟩, ⟨3,0,0,0⟩, ⟨24,0,-1,0⟩),
  (⟨9,0,-4,0⟩, ⟨6,0,-3,0⟩, ⟨39,0,-16,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨15,0,-4,0⟩),
  (⟨-3,0,3,0⟩, ⟨3,0,-1,0⟩, ⟨21,0,-1,0⟩),
  (⟨3,0,-1,0⟩, ⟨3,0,-3,0⟩, ⟨27,0,-13,0⟩),
  (⟨-1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨9,0,-3,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,-2,0⟩, ⟨24,0,-7,0⟩),
  (⟨3,0,0,0⟩, ⟨6,0,1,0⟩, ⟨33,0,4,0⟩),
  (⟨-3,0,1,0⟩, ⟨-3,0,-3,0⟩, ⟨-9,0,-11,0⟩),
  (⟨3,0,-1,0⟩, ⟨3,0,-1,0⟩, ⟨18,0,-5,0⟩),
  (⟨-3,0,2,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,-2,0⟩),
  (⟨-1,0,2,0⟩, ⟨4,0,-1,0⟩, ⟨21,0,-2,0⟩),
  (⟨0,0,3,0⟩, ⟨9,0,-2,0⟩, ⟨48,0,-5,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,-6,0⟩, ⟨24,0,-23,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,-3,0⟩, ⟨15,0,-12,0⟩),
  (⟨9,0,-3,0⟩, ⟨9,0,-5,0⟩, ⟨57,0,-23,0⟩),
  (⟨-9,0,7,0⟩, ⟨3,0,-3,0⟩, ⟨15,0,-5,0⟩),
  (⟨3,0,1,0⟩, ⟨3,0,-1,0⟩, ⟨39,0,-3,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨11,0,0,0⟩),
  (⟨1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨17,0,-3,0⟩),
  (⟨3,0,3,0⟩, ⟨-3,0,-5,0⟩, ⟨15,0,-17,0⟩),
  (⟨1,0,1,0⟩, ⟨-1,0,1,0⟩, ⟨9,0,5,0⟩),
  (⟨0,0,1,0⟩, ⟨0,0,1,0⟩, ⟨12,0,5,0⟩),
  (⟨-1,0,1,0⟩, ⟨1,0,1,0⟩, ⟨15,0,5,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,1,0⟩, ⟨6,0,4,0⟩),
  (⟨-5,0,5,0⟩, ⟨5,0,-3,0⟩, ⟨27,0,-7,0⟩),
  (⟨1,0,-1,0⟩, ⟨-1,0,-1,0⟩, ⟨9,0,-5,0⟩),
  (⟨3,0,-1,0⟩, ⟨-3,0,-1,0⟩, ⟨15,0,-5,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨3,0,0,0⟩),
  (⟨5,0,-1,0⟩, ⟨7,0,-5,0⟩, ⟨45,0,-21,0⟩),
  (⟨-1,0,1,0⟩, ⟨-1,0,-1,0⟩, ⟨7,0,-3,0⟩),
  (⟨0,0,1,0⟩, ⟨0,0,-1,0⟩, ⟨12,0,-3,0⟩),
  (⟨3,0,2,0⟩, ⟨3,0,0,0⟩, ⟨27,0,2,0⟩),
  (⟨3,0,3,0⟩, ⟨3,0,1,0⟩, ⟨39,0,7,0⟩),
  (⟨1,0,1,0⟩, ⟨3,0,1,0⟩, ⟨25,0,5,0⟩),
  (⟨3,0,2,0⟩, ⟨-3,0,-2,0⟩, ⟨-3,0,-6,0⟩),
  (⟨-3,0,1,0⟩, ⟨3,0,5,0⟩, ⟨21,0,21,0⟩),
  (⟨3,0,0,0⟩, ⟨3,0,-2,0⟩, ⟨21,0,-8,0⟩),
  (⟨9,0,5,0⟩, ⟨3,0,1,0⟩, ⟨33,0,9,0⟩),
  (⟨0,0,0,0⟩, ⟨3,0,1,0⟩, ⟨24,0,4,0⟩),
  (⟨-9,0,-5,0⟩, ⟨3,0,1,0⟩, ⟨15,0,-1,0⟩),
  (⟨0,0,2,0⟩, ⟨3,0,1,0⟩, ⟨24,0,6,0⟩),
  (⟨5,0,1,0⟩, ⟨3,0,1,0⟩, ⟨29,0,5,0⟩),
  (⟨-3,0,-1,0⟩, ⟨-1,0,-1,0⟩, ⟨5,0,-5,0⟩),
  (⟨-3,0,-1,0⟩, ⟨-3,0,-3,0⟩, ⟨9,0,-13,0⟩),
  (⟨0,0,0,0⟩, ⟨-1,0,-1,0⟩, ⟨2,0,-4,0⟩),
  (⟨-3,0,4,0⟩, ⟨-6,0,-1,0⟩, ⟨-15,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨7,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨21,0,-4,0⟩),
  (⟨1,0,0,0⟩, ⟨3,0,0,0⟩, ⟨19,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨-3,0,-4,0⟩, ⟨9,0,-16,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨9,0,-4,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨13,0,-4,0⟩),
  (⟨3,0,3,0⟩, ⟨3,0,-1,0⟩, ⟨33,0,-1,0⟩),
  (⟨0,0,1,0⟩, ⟨0,0,0,0⟩, ⟨9,0,1,0⟩),
  (⟨0,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨8,0,1,0⟩),
  (⟨1,0,1,0⟩, ⟨2,0,1,0⟩, ⟨12,0,5,0⟩),
  (⟨3,0,7,0⟩, ⟨9,0,3,0⟩, ⟨75,0,19,0⟩),
  (⟨0,0,1,0⟩, ⟨1,0,0,0⟩, ⟨16,0,1,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,0,0⟩, ⟨30,0,1,0⟩),
  (⟨3,0,2,0⟩, ⟨0,0,-3,0⟩, ⟨21,0,-10,0⟩),
  (⟨9,0,5,0⟩, ⟨15,0,7,0⟩, ⟨81,0,33,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,-1,0⟩, ⟨18,0,-3,0⟩),
  (⟨3,0,0,0⟩, ⟨3,0,2,0⟩, ⟨15,0,8,0⟩),
  (⟨9,0,4,0⟩, ⟨6,0,-1,0⟩, ⟨99,0,0,0⟩),
  (⟨6,0,1,0⟩, ⟨-3,0,-6,0⟩, ⟨60,0,-23,0⟩),
  (⟨6,0,5,0⟩, ⟨3,0,-4,0⟩, ⟨96,0,-11,0⟩),
  (⟨9,0,14,0⟩, ⟨24,0,7,0⟩, ⟨183,0,42,0⟩),
  (⟨3,0,6,0⟩, ⟨6,0,1,0⟩, ⟨93,0,10,0⟩),
  (⟨3,0,4,0⟩, ⟨12,0,3,0⟩, ⟨129,0,16,0⟩),
  (⟨3,0,2,0⟩, ⟨0,0,-1,0⟩, ⟨21,0,-2,0⟩),
  (⟨-3,0,16,0⟩, ⟨-6,0,-1,0⟩, ⟨39,0,12,0⟩),
  (⟨21,0,2,0⟩, ⟨3,0,-6,0⟩, ⟨99,0,-22,0⟩),
  (⟨1,0,0,0⟩, ⟨6,0,3,0⟩, ⟨25,0,12,0⟩),
  (⟨3,0,5,0⟩, ⟨-3,0,-5,0⟩, ⟨57,0,-15,0⟩),
  (⟨9,0,1,0⟩, ⟨-15,0,-19,0⟩, ⟨27,0,-75,0⟩),
  (⟨27,0,-1,0⟩, ⟨3,0,-5,0⟩, ⟨105,0,-21,0⟩),
  (⟨3,0,27,0⟩, ⟨-3,0,-5,0⟩, ⟨123,0,7,0⟩),
  (⟨27,0,21,0⟩, ⟨3,0,-5,0⟩, ⟨171,0,1,0⟩),
  (⟨0,0,1,0⟩, ⟨-15,0,-10,0⟩, ⟨-48,0,-39,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,-4,0⟩, ⟨24,0,-15,0⟩),
  (⟨6,0,1,0⟩, ⟨-3,0,-6,0⟩, ⟨27,0,-23,0⟩),
  (⟨6,0,5,0⟩, ⟨3,0,-4,0⟩, ⟨57,0,-11,0⟩)]

/-- Coefficients `(A, B, C)` of the 49 lines `A x + B y = C`. -/
def lnList : List (Q4 × Q4 × Q4) := [
  (⟨1,0,0,0⟩, ⟨4,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨10,0,-2,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨4,0,-2,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨13,0,0,0⟩, ⟨1,0,-3,0⟩, ⟨4,0,1,0⟩),
  (⟨4,0,0,0⟩, ⟨1,0,3,0⟩, ⟨1,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨4,0,0,0⟩, ⟨4,0,-3,0⟩, ⟨1,0,0,0⟩),
  (⟨2,0,0,0⟩, ⟨-1,0,1,0⟩, ⟨-1,0,1,0⟩),
  (⟨13,0,0,0⟩, ⟨7,0,-5,0⟩, ⟨4,0,-1,0⟩),
  (⟨1,0,0,0⟩, ⟨-11,0,-5,0⟩, ⟨-2,0,-1,0⟩),
  (⟨11,0,0,0⟩, ⟨-16,0,10,0⟩, ⟨-1,0,2,0⟩),
  (⟨4,0,0,0⟩, ⟨4,0,-1,0⟩, ⟨1,0,0,0⟩),
  (⟨7,0,0,0⟩, ⟨4,0,-2,0⟩, ⟨1,0,0,0⟩),
  (⟨26,0,0,0⟩, ⟨-1,0,3,0⟩, ⟨-1,0,3,0⟩),
  (⟨2,0,0,0⟩, ⟨-13,0,9,0⟩, ⟨-1,0,1,0⟩),
  (⟨2,0,0,0⟩, ⟨11,0,-6,0⟩, ⟨2,0,-1,0⟩),
  (⟨13,0,0,0⟩, ⟨46,0,-21,0⟩, ⟨10,0,-4,0⟩),
  (⟨11,0,0,0⟩, ⟨-4,0,8,0⟩, ⟨-1,0,2,0⟩),
  (⟨7,0,0,0⟩, ⟨4,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨47,0,0,0⟩, ⟨-4,0,16,0⟩, ⟨-1,0,4,0⟩),
  (⟨13,0,0,0⟩, ⟨31,0,-11,0⟩, ⟨4,0,-1,0⟩),
  (⟨2,0,0,0⟩, ⟨-1,0,-5,0⟩, ⟨-1,0,-1,0⟩),
  (⟨2,0,0,0⟩, ⟨5,0,-2,0⟩, ⟨2,0,-1,0⟩),
  (⟨23,0,0,0⟩, ⟨5,0,19,0⟩, ⟨2,0,3,0⟩),
  (⟨4,0,0,0⟩, ⟨4,0,1,0⟩, ⟨1,0,0,0⟩),
  (⟨26,0,0,0⟩, ⟨-7,0,21,0⟩, ⟨-1,0,3,0⟩),
  (⟨13,0,0,0⟩, ⟨25,0,3,0⟩, ⟨4,0,1,0⟩),
  (⟨11,0,0,0⟩, ⟨8,0,6,0⟩, ⟨-1,0,2,0⟩),
  (⟨2,0,0,0⟩, ⟨-7,0,7,0⟩, ⟨-1,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨-5,0,-1,0⟩, ⟨-2,0,-1,0⟩),
  (⟨4,0,0,0⟩, ⟨7,0,5,0⟩, ⟨1,0,1,0⟩),
  (⟨2,0,0,0⟩, ⟨5,0,2,0⟩, ⟨2,0,1,0⟩),
  (⟨13,0,0,0⟩, ⟨37,0,-19,0⟩, ⟨4,0,-1,0⟩),
  (⟨11,0,0,0⟩, ⟨-22,0,22,0⟩, ⟨-1,0,2,0⟩),
  (⟨2,0,0,0⟩, ⟨-19,0,11,0⟩, ⟨-1,0,1,0⟩),
  (⟨26,0,0,0⟩, ⟨-25,0,23,0⟩, ⟨-1,0,3,0⟩),
  (⟨11,0,0,0⟩, ⟨32,0,-13,0⟩, ⟨5,0,-1,0⟩),
  (⟨23,0,0,0⟩, ⟨-40,0,37,0⟩, ⟨-4,0,6,0⟩)]

/-- The indices of the 14 points on each of the 49 lines. -/
def idxList : List (List ℕ) := [
  [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 176, 186],
  [0, 2, 13, 24, 34, 43, 51, 65, 70, 77, 100, 107, 160, 167],
  [0, 16, 26, 40, 50, 81, 87, 147, 151, 152, 153, 154, 155, 170],
  [0, 23, 35, 45, 68, 74, 88, 89, 90, 91, 92, 93, 106, 173],
  [1, 2, 14, 25, 35, 44, 71, 83, 101, 115, 130, 134, 151, 177],
  [1, 13, 52, 82, 88, 99, 108, 117, 139, 140, 141, 142, 150, 185],
  [1, 23, 24, 36, 47, 55, 59, 60, 61, 62, 63, 64, 127, 133],
  [2, 3, 15, 26, 36, 45, 52, 72, 78, 116, 146, 156, 171, 181],
  [2, 4, 16, 27, 46, 59, 66, 73, 79, 88, 102, 122, 131, 135],
  [2, 5, 17, 37, 47, 53, 80, 84, 89, 103, 147, 157, 172, 182],
  [2, 6, 18, 28, 38, 48, 54, 60, 81, 85, 90, 94, 136, 139],
  [2, 7, 19, 29, 49, 55, 86, 91, 95, 108, 137, 152, 158, 164],
  [2, 8, 20, 30, 56, 61, 67, 87, 92, 98, 109, 123, 140, 143],
  [2, 9, 21, 31, 39, 57, 62, 93, 96, 110, 117, 165, 178, 194],
  [2, 10, 32, 40, 58, 63, 74, 97, 111, 118, 141, 144, 148, 187],
  [2, 11, 22, 33, 41, 50, 64, 68, 75, 99, 104, 112, 161, 168],
  [2, 12, 23, 42, 69, 76, 82, 105, 119, 132, 153, 179, 183, 195],
  [3, 14, 46, 77, 89, 109, 118, 132, 138, 139, 161, 164, 165, 166],
  [3, 25, 53, 59, 65, 75, 82, 92, 94, 95, 96, 97, 129, 184],
  [4, 15, 53, 71, 90, 105, 107, 108, 109, 110, 111, 112, 113, 114],
  [4, 19, 30, 34, 35, 36, 37, 38, 39, 40, 41, 42, 120, 174],
  [4, 26, 47, 70, 83, 91, 94, 104, 117, 128, 132, 143, 144, 145],
  [5, 15, 48, 55, 66, 76, 77, 83, 93, 97, 98, 99, 155, 193],
  [5, 16, 54, 78, 91, 111, 119, 125, 130, 140, 160, 165, 174, 175],
  [5, 27, 60, 72, 95, 105, 118, 124, 134, 143, 167, 168, 169, 170],
  [6, 14, 26, 37, 49, 57, 63, 65, 66, 67, 68, 69, 113, 169],
  [6, 17, 55, 79, 92, 100, 112, 115, 116, 117, 118, 119, 120, 121],
  [6, 76, 106, 114, 122, 123, 124, 125, 126, 127, 128, 129, 138, 142],
  [7, 17, 38, 62, 67, 70, 71, 72, 73, 74, 75, 76, 154, 175],
  [7, 18, 56, 80, 93, 105, 115, 127, 131, 141, 160, 161, 162, 163],
  [7, 28, 61, 84, 96, 101, 119, 126, 135, 144, 168, 171, 192, 193],
  [8, 19, 57, 74, 81, 84, 99, 107, 116, 129, 130, 131, 132, 133],
  [8, 21, 32, 42, 43, 44, 45, 46, 47, 48, 49, 50, 121, 192],
  [8, 29, 62, 85, 97, 100, 101, 102, 103, 104, 105, 106, 149, 159],
  [9, 19, 28, 64, 69, 73, 83, 146, 147, 148, 149, 150, 162, 191],
  [9, 20, 29, 58, 68, 71, 77, 78, 79, 80, 81, 82, 128, 189],
  [9, 30, 63, 75, 86, 102, 115, 132, 136, 142, 167, 171, 172, 173],
  [10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 124, 145],
  [10, 31, 64, 70, 82, 87, 103, 116, 134, 135, 136, 137, 138, 190],
  [11, 23, 32, 39, 65, 72, 79, 83, 84, 85, 86, 87, 114, 166],
  [11, 34, 44, 57, 61, 88, 94, 148, 153, 156, 157, 158, 159, 163],
  [12, 17, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 125, 180],
  [12, 22, 35, 46, 51, 52, 53, 54, 55, 56, 57, 58, 126, 188],
  [16, 37, 48, 72, 92, 107, 144, 158, 161, 176, 177, 178, 179, 180],
  [21, 30, 68, 70, 85, 131, 148, 152, 177, 181, 182, 183, 184, 185],
  [36, 46, 65, 90, 99, 143, 151, 157, 178, 183, 187, 189, 190, 191],
  [38, 49, 61, 79, 93, 104, 130, 147, 167, 179, 181, 186, 187, 188],
  [66, 74, 121, 123, 145, 163, 166, 174, 176, 185, 188, 189, 194, 195],
  [67, 83, 120, 122, 133, 159, 170, 173, 180, 184, 186, 190, 192, 195]]

/-- The modulus, and square roots of 2 and 3 modulo it. -/
abbrev p : ℕ := 1048583
def r2 : ℤ := 459062
def r3 : ℤ := 118674

/-- Packed tables (24 bits per entry): inverses of `Z`, and affine coordinates, modulo `p`. -/
def wT : ℕ := 61368958794171244555926256894718213080435646452490462646125087532120981076331650054979178181681068191163646642491616238489622242710693769884665157436627627807950864260130826223891847033340097770633125827537697894156923229284897631556312770859727503255402154254800595389415537370666400925800409347395592119181052352319554512593812791716545859009869516800438387514972488610501990675331263127088980173267416760342423256631610651713398877087880436670055811385793547594361410151201687132409194966706274297411231319604823633431435166400133381733551698598538196152291342415881689465763613076355377668161484158474948511654899813668821625457356961150698527055598870212392415092637127787860549435542112817895181240533023180848519843381603911507143802927317149163399824322909109747765242391534428653654068507128715267093440540595881203052720701973493704750367603114421796017437678717913176184026510984672684362294911868123915809832040768554317703109634567390434522519015366111824499942210047420040062296991238413452222264441374584527016540622000205291154291079892609534283689396031090528287017928488583041891922233388749268705870081329543469676235346672846720609299855067741048382282725816100068222716064700576036015688717500721225877975285121895906829761953658769576228679032334624640187806444491114620646068560660623099652317387566091846843940568369805253864137381005885655084670224036892638205299610214819757477138542886913
def xT : ℕ := 35624343766300099103199681454417298000438435606537712873290698359947269100196275365249058806290388324038278152624924833397109159707723047727950957435478079254819147247633952473547247116039519886771726540979316293574294752601192860940115848256268840853469938881525507894568182610802490346321153346102687561387724480047483766908395748467694364042071648970533198345938038532442626583105631573051994029651570592743548925528831253064401132732659452339717420367847321156318158491896729583900846200295699994499321599482048397214245175278893644018154911582620095383728398902293097582774568107111608068074649124667509359741244951550541134376189614583663425497546861029326524289000421757096175017438482350866408060906068821782829946893898946575113816124398058201978669331147014848064417927884015064398333801297862535269518943319488433173820243041260681307086657534316195394580071127108068426403944108778337437390775726881138136547440142321859321662978736467150340537467430572845172731288599218077220150236169011951595763109334238721664921566519036905841958364189072617275237712853289214003568538350638598986790646463347818661352862237885897400887981028099547992985913208086955064722909685112224813072755221103951276080071415315664369523573100254304788700709589040172570430417105826262014089650228870238070787905289649413659033369330864514846085263079584090365857857774905217232187379678612987507357906831204195706588939419649
def yT : ℕ := 34139656909946205002103125852681502645212512634604876573529045839042650612081388692014920118236290073301596694499580958079215626960848327437090183599403248421082637415792706932135785241409082772527167169752332038002472373795305515211962842492586175337424222296998469082522597193030026943898744003649605674403571052482949967020063473288215547363671394808182154934399172491665515228869696715664950945441374137409262605013591531208775370053224635739915975004050859125071443805910554999792565527823049005080617018723725687073068907552772279180139441393669761797285927249106732288478418016926350856718980980748164631841913183605909582242324687734794972405559024005860339856653468746881457396654050055086778788562530938651637611541747931386296709634516034654586553041054579216284238578293156788857638883639642429887659711121361647485946671341651072553708555712298092268639488403568205091469242245923907303498505669012104790817148110438390970467201421012113638655912484723415327035136360916198910601975593170106376932993065255843405608000064680730267903358125628686698988640298602013067162097506618564230424855767211474376233704139824757880849920852984743929101124713620552622917745792368504773490563456550303840188990032069172114448834163985533451846253390783686803732479939433190369701502458533413216839110684417214355782245983582237326645055970853570260629494143722151837198346889408803305813263329212917280627098648576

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

def chkTab : Bool := (List.range 196).all fun i =>
  decide ((p:ℤ) ∣ 1 - ψz (pt i).2.2 * (ent wT i : ℤ)) &&
  decide ((p:ℤ) ∣ (ent xT i : ℤ) - ψz (pt i).1 * (ent wT i : ℤ)) &&
  decide ((p:ℤ) ∣ (ent yT i : ℤ) - ψz (pt i).2.1 * (ent wT i : ℤ))
lemma chkTab_eq : chkTab = true := by decide +kernel

def chkInc : Bool := (List.range 49).all fun j => (idx j).all fun k =>
  decide (((ln j).1.mul (pt k).1).add ((ln j).2.1.mul (pt k).2.1) = (ln j).2.2.mul (pt k).2.2)
lemma chkInc_eq : chkInc = true := by decide +kernel

lemma chkLn : ∀ j < 49, (ln j).1 ≠ zero ∨ (ln j).2.1 ≠ zero := by decide +kernel
lemma chkIdx : ∀ j < 49, (idx j).Nodup ∧ (idx j).length = 14 ∧ ∀ k ∈ idx j, k < 196 := by
  decide +kernel
lemma chkIdxInj : ∀ i < 49, ∀ j < 49, (∀ k ∈ idx i, k ∈ idx j) → i = j := by decide +kernel

/-- Collinearity modulo `p`. -/
def col (xi yi xj yj xk yk : ℕ) : Bool :=
  Nat.beq ((xi*yj + xj*yk + xk*yi) % p) ((xj*yi + xk*yj + xi*yk) % p)
/-- The number of `k < n` with `f k`. -/
def cnt (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bif f n then cnt f n + 1 else cnt f n
def colI (i j k : ℕ) : Bool := col (ent xT i) (ent yT i) (ent xT j) (ent yT j) (ent xT k) (ent yT k)

lemma chkDist : ∀ i < 196, ∀ j < i, ent xT i ≠ ent xT j ∨ ent yT i ≠ ent yT j := by decide +kernel
lemma chkBlock0 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*0+i) (14*0+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock1 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*1+i) (14*1+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock2 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*2+i) (14*2+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock3 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*3+i) (14*3+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock4 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*4+i) (14*4+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock5 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*5+i) (14*5+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock6 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*6+i) (14*6+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock7 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*7+i) (14*7+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock8 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*8+i) (14*8+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock9 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*9+i) (14*9+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock10 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*10+i) (14*10+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock11 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*11+i) (14*11+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock12 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*12+i) (14*12+j)) 196) 14 = true := by
  decide +kernel
lemma chkBlock13 : ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*13+i) (14*13+j)) 196) 14 = true := by
  decide +kernel
/-- At most 14 points are collinear with two points of the same block. -/
lemma chkBlock : ∀ b < 14, ∀ i < 14, ∀ j < i, Nat.ble (cnt (colI (14*b+i) (14*b+j)) 196) 14 = true := by
  intro b hb
  interval_cases b
  · exact chkBlock0
  · exact chkBlock1
  · exact chkBlock2
  · exact chkBlock3
  · exact chkBlock4
  · exact chkBlock5
  · exact chkBlock6
  · exact chkBlock7
  · exact chkBlock8
  · exact chkBlock9
  · exact chkBlock10
  · exact chkBlock11
  · exact chkBlock12
  · exact chkBlock13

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

lemma tab {i : ℕ} (hi : i < 196) : ψ (pt i).2.2 * (ent wT i : ZMod p) = 1 ∧
    ψ (pt i).1 * (ent wT i : ZMod p) = ent xT i ∧ ψ (pt i).2.1 * (ent wT i : ZMod p) = ent yT i := by
  have h := chkTab_eq
  simp only [chkTab, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma Z_ne {i : ℕ} (hi : i < 196) : Z i ≠ 0 := by
  intro h
  have h1 := (tab hi).1
  rw [ψ_zero h, zero_mul] at h1
  have : ((0:ℕ) : ZMod p) = ((1:ℕ) : ZMod p) := by exact_mod_cast h1
  rw [ZMod.natCast_eq_natCast_iff'] at this
  revert this; decide +kernel

lemma ent_lt : ∀ i < 196, ent xT i < p ∧ ent yT i < p := by decide +kernel

lemma P_inj {i j : ℕ} (hi : i < 196) (hj : j < 196) (h : P i = P j) : i = j := by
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
lemma col_of_line {a b c : ℝ} (hab : (a, b) ≠ (0, 0)) {i j k : ℕ} (hi : i < 196) (hj : j < 196)
    (hk : k < 196) (h1 : a * (P i).1 + b * (P i).2 = c) (h2 : a * (P j).1 + b * (P j).2 = c)
    (h3 : a * (P k).1 + b * (P k).2 = c) : colI i j k = true := by
  have hom : ∀ {i}, i < 196 → a * (P i).1 + b * (P i).2 = c → a * X i + b * Y i = c * Z i := by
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
noncomputable def on (l : Set (ℝ × ℝ)) : Finset ℕ := (Finset.range 196).filter (fun i => P i ∈ l)

lemma on_le {l : Set (ℝ × ℝ)} (hl : IsLine l) : (on l).card ≤ 14 := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  by_contra hc
  push Not at hc
  have mem : ∀ i ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c},
      i < 196 ∧ a * (P i).1 + b * (P i).2 = c := by
    intro i hi; simpa [on] using hi
  obtain ⟨i, hi, j, hj, hij, hb⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.range 14) (f := fun i => i / 14) (by simpa using hc)
    (by intro i hi; have := (mem i hi).1; simp; omega)
  wlog hlt : j < i generalizing i j
  · exact this j hj i hi hij.symm hb.symm (by omega)
  obtain ⟨hi1, hi2⟩ := mem i hi
  obtain ⟨hj1, hj2⟩ := mem j hj
  have hb' : i / 14 = j / 14 := hb
  have h := chkBlock (i/14) (by omega) (i%14) (by omega) (j%14) (by omega)
  rw [show 14*(i/14) + i%14 = i by omega, show 14*(i/14) + j%14 = j by omega] at h
  have h := Nat.le_of_ble_eq_true h
  rw [← card_cnt] at h
  have hs : on {q : ℝ × ℝ | a * q.1 + b * q.2 = c} ⊆
      (Finset.range 196).filter (fun k => colI i j k = true) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, col_of_line hab hi1 hj1 hk1 hi2 hj2 hk2⟩
  exact absurd (Finset.card_le_card hs) (by omega)

/-- The 49 lines. -/
noncomputable def line (j : ℕ) : Set (ℝ × ℝ) :=
  {q | φ (ln j).1 * q.1 + φ (ln j).2.1 * q.2 = φ (ln j).2.2}

lemma line_isLine {j : ℕ} (hj : j < 49) : IsLine (line j) := by
  refine ⟨_, _, _, ?_, rfl⟩
  intro h
  rw [Prod.mk.injEq] at h
  rcases chkLn j hj with h' | h'
  · exact h' (φ_inj0 h.1)
  · exact h' (φ_inj0 h.2)

lemma idx_sub {j : ℕ} (hj : j < 49) : (idx j).toFinset ⊆ on (line j) := by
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

lemma on_line {j : ℕ} (hj : j < 49) : on (line j) = (idx j).toFinset ∧ (on (line j)).card = 14 := by
  have hc : (idx j).toFinset.card = 14 := by
    rw [List.toFinset_card_of_nodup (chkIdx j hj).1, (chkIdx j hj).2.1]
  have h := Finset.eq_of_subset_of_card_le (idx_sub hj) (by rw [hc]; exact on_le (line_isLine hj))
  exact ⟨h.symm, by rw [← h, hc]⟩

lemma line_inj {i j : ℕ} (hi : i < 49) (hj : j < 49) (h : line i = line j) : i = j := by
  apply chkIdxInj i hi j hj
  intro k hk
  have : k ∈ (idx j).toFinset := by
    rw [← (on_line hj).1, ← h, (on_line hi).1]; exact List.mem_toFinset.mpr hk
  exact List.mem_toFinset.mp this

/-- The set of 196 points. -/
noncomputable def S : Finset (ℝ × ℝ) := (Finset.range 196).image P

lemma P_injOn : Set.InjOn P (Finset.range 196 : Finset ℕ) := by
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
  have hsub : (on l : Set ℕ) ⊆ (Finset.range 196 : Finset ℕ) := by
    intro i hi
    simp only [on, Finset.mem_coe, Finset.mem_filter] at hi
    exact hi.1
  rw [this, (P_injOn.mono hsub).ncard_image, Set.ncard_coe_finset]

/-- There are 196 points in the real plane and 49 distinct lines that contain exactly 14 of the
points each, and no line contains more than 14 of the points. -/
theorem main : ∃ S : Finset (ℝ × ℝ), S.card = 196 ∧
    (∃ L : Finset (Set (ℝ × ℝ)), L.card = 49 ∧
      ∀ l ∈ L, IsLine l ∧ ((S : Set (ℝ × ℝ)) ∩ l).ncard = 14) ∧
    ∀ l, IsLine l → ((S : Set (ℝ × ℝ)) ∩ l).ncard ≤ 14 := by
  classical
  refine ⟨S, ?_, ⟨(Finset.range 49).image line, ?_, ?_⟩, ?_⟩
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

end Fourteen


end S_Fourteen

#print axioms Fourteen.main
#check @Fourteen.main
