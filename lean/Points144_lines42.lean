import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

section S_Twelve

/-!
# 144 points and 42 lines of twelve

There are 144 points of the real plane and 42 lines that contain exactly twelve of them each, while no
line contains more than twelve (`Twelve.main`). So `3 n + 3` is not the maximum for `n = 12`.

The points have coordinates in `ℚ(√2, √3)`.
* Incidences are checked exactly, with integer coordinates in the basis `1, √2, √3, √6`.
* For the upper bound the points are reduced modulo a number `p` in which 2 and 3 are squares.
  Collinear points stay collinear modulo `p`. Thirteen of 144 points contain two in the same block of
  twelve consecutive indices, so it is enough to count, for the 792 pairs in a common block, the points
  that are collinear with the pair modulo `p`.
All computations are done by the kernel.
-/

namespace Twelve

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

/-- Homogeneous coordinates `(X, Y, Z)` of the 144 points. -/
def ptList : List (Q4 × Q4 × Q4) := [
  (⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨2,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨3,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨4,0,0,0⟩),
  (⟨-2,0,1,0⟩, ⟨0,0,0,0⟩, ⟨-3,0,2,0⟩),
  (⟨1,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨4,0,-2,0⟩),
  (⟨0,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨3,0,-2,0⟩),
  (⟨-1,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨0,0,-2,0⟩),
  (⟨0,0,1,0⟩, ⟨0,0,0,0⟩, ⟨3,0,2,0⟩),
  (⟨-1,0,1,0⟩, ⟨0,0,0,0⟩, ⟨0,0,2,0⟩),
  (⟨2,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨5,0,-2,0⟩),
  (⟨-1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨-1,0,0,0⟩),
  (⟨3,0,-1,0⟩, ⟨5,0,-3,0⟩, ⟨23,0,-11,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨-4,0,3,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨-2,0,3,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨0,0,3,0⟩),
  (⟨0,0,-1,0⟩, ⟨-3,0,2,0⟩, ⟨-3,0,4,0⟩),
  (⟨-1,0,-1,0⟩, ⟨-1,0,1,0⟩, ⟨-1,0,1,0⟩),
  (⟨2,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨3,0,2,0⟩),
  (⟨-1,0,-1,0⟩, ⟨-1,0,1,0⟩, ⟨3,0,1,0⟩),
  (⟨-2,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,-2,0⟩),
  (⟨1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨9,0,-1,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,-2,0⟩, ⟨15,0,-4,0⟩),
  (⟨-1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨6,0,-3,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨-4,0,-3,0⟩),
  (⟨2,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨3,0,-2,0⟩),
  (⟨3,0,-2,0⟩, ⟨0,0,1,0⟩, ⟨12,0,-1,0⟩),
  (⟨1,0,-1,0⟩, ⟨1,0,1,0⟩, ⟨9,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨-2,0,-3,0⟩),
  (⟨3,0,-1,0⟩, ⟨-3,0,-1,0⟩, ⟨9,0,-5,0⟩),
  (⟨-1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨6,0,3,0⟩),
  (⟨-1,0,1,0⟩, ⟨-1,0,-1,0⟩, ⟨-1,0,-1,0⟩),
  (⟨-3,0,2,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,1,0⟩),
  (⟨-2,0,1,0⟩, ⟨1,0,0,0⟩, ⟨3,0,2,0⟩),
  (⟨-2,0,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,2,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨2,0,3,0⟩),
  (⟨2,0,-1,0⟩, ⟨-3,0,2,0⟩, ⟨-3,0,4,0⟩),
  (⟨1,0,-1,0⟩, ⟨-3,0,1,0⟩, ⟨-3,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨4,0,3,0⟩),
  (⟨0,0,-1,0⟩, ⟨-3,0,0,0⟩, ⟨-3,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨6,0,3,0⟩),
  (⟨-1,0,-1,0⟩, ⟨-3,0,-1,0⟩, ⟨-7,0,-5,0⟩),
  (⟨0,0,1,0⟩, ⟨3,0,0,0⟩, ⟨15,0,2,0⟩),
  (⟨-1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,-3,0⟩),
  (⟨-1,0,1,0⟩, ⟨3,0,-1,0⟩, ⟨11,0,-1,0⟩),
  (⟨-2,0,1,0⟩, ⟨3,0,-2,0⟩, ⟨7,0,-4,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨6,0,3,0⟩),
  (⟨3,0,-2,0⟩, ⟨-2,0,1,0⟩, ⟨2,0,-1,0⟩),
  (⟨3,0,-1,0⟩, ⟨-1,0,1,0⟩, ⟨7,0,1,0⟩),
  (⟨0,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨-1,0,-2,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨12,0,3,0⟩),
  (⟨0,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨1,0,-2,0⟩),
  (⟨3,0,1,0⟩, ⟨1,0,1,0⟩, ⟨13,0,5,0⟩),
  (⟨-3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,-3,0⟩),
  (⟨0,0,1,0⟩, ⟨1,0,0,0⟩, ⟨5,0,2,0⟩),
  (⟨-3,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨1,0,-1,0⟩),
  (⟨-3,0,2,0⟩, ⟨2,0,-1,0⟩, ⟨2,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-1,0,0,0⟩),
  (⟨3,0,-1,0⟩, ⟨-3,0,1,0⟩, ⟨3,0,1,0⟩),
  (⟨1,0,-1,0⟩, ⟨-1,0,1,0⟩, ⟨1,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨-1,0,-1,0⟩, ⟨1,0,1,0⟩, ⟨3,0,1,0⟩),
  (⟨0,0,-1,0⟩, ⟨0,0,1,0⟩, ⟨6,0,1,0⟩),
  (⟨1,0,1,0⟩, ⟨-1,0,-1,0⟩, ⟨1,0,-1,0⟩),
  (⟨-1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨5,0,-1,0⟩),
  (⟨-1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨3,0,0,0⟩),
  (⟨-1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨3,0,-1,0⟩),
  (⟨-3,0,1,0⟩, ⟨3,0,-1,0⟩, ⟨9,0,-1,0⟩),
  (⟨-1,0,0,0⟩, ⟨4,0,1,0⟩, ⟨12,0,3,0⟩),
  (⟨1,0,2,0⟩, ⟨-2,0,-1,0⟩, ⟨-2,0,1,0⟩),
  (⟨-3,0,-1,0⟩, ⟨-7,0,-3,0⟩, ⟨-23,0,-11,0⟩),
  (⟨3,0,-3,0⟩, ⟨1,0,-3,0⟩, ⟨13,0,-15,0⟩),
  (⟨0,0,-2,0⟩, ⟨3,0,-1,0⟩, ⟨15,0,-7,0⟩),
  (⟨3,0,-3,0⟩, ⟨-1,0,3,0⟩, ⟨7,0,3,0⟩),
  (⟨9,0,-1,0⟩, ⟨3,0,-1,0⟩, ⟨39,0,-5,0⟩),
  (⟨0,0,-2,0⟩, ⟨-3,0,1,0⟩, ⟨-3,0,-1,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨5,0,0,0⟩),
  (⟨-1,0,1,0⟩, ⟨-1,0,1,0⟩, ⟨-3,0,5,0⟩),
  (⟨-3,0,1,0⟩, ⟨-3,0,1,0⟩, ⟨-9,0,5,0⟩),
  (⟨-1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-3,0,0,0⟩),
  (⟨1,0,1,0⟩, ⟨1,0,1,0⟩, ⟨7,0,5,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨9,0,0,0⟩),
  (⟨0,0,-1,0⟩, ⟨0,0,-1,0⟩, ⟨6,0,-5,0⟩),
  (⟨-1,0,-1,0⟩, ⟨-1,0,-1,0⟩, ⟨-3,0,-5,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨7,0,0,0⟩),
  (⟨3,0,-1,0⟩, ⟨3,0,-1,0⟩, ⟨21,0,-5,0⟩),
  (⟨1,0,-1,0⟩, ⟨1,0,-1,0⟩, ⟨7,0,-5,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨2,0,-3,0⟩),
  (⟨-1,0,1,0⟩, ⟨-3,0,1,0⟩, ⟨-7,0,5,0⟩),
  (⟨-2,0,1,0⟩, ⟨-3,0,2,0⟩, ⟨-11,0,8,0⟩),
  (⟨-1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,3,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,0,0⟩, ⟨-3,0,2,0⟩),
  (⟨-1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨2,0,3,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨6,0,-3,0⟩),
  (⟨0,0,-1,0⟩, ⟨3,0,0,0⟩, ⟨15,0,-2,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨4,0,-3,0⟩),
  (⟨2,0,-1,0⟩, ⟨3,0,-2,0⟩, ⟨15,0,-8,0⟩),
  (⟨1,0,-1,0⟩, ⟨3,0,-1,0⟩, ⟨15,0,-5,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨6,0,-3,0⟩),
  (⟨3,0,-2,0⟩, ⟨2,0,-1,0⟩, ⟨14,0,-7,0⟩),
  (⟨0,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨-1,0,2,0⟩),
  (⟨-3,0,1,0⟩, ⟨-1,0,1,0⟩, ⟨-5,0,5,0⟩),
  (⟨-3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,3,0⟩),
  (⟨3,0,1,0⟩, ⟨-1,0,-1,0⟩, ⟨7,0,-1,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨12,0,-3,0⟩),
  (⟨0,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨7,0,-2,0⟩),
  (⟨3,0,-1,0⟩, ⟨1,0,-1,0⟩, ⟨13,0,-5,0⟩),
  (⟨0,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨5,0,-2,0⟩),
  (⟨-3,0,2,0⟩, ⟨-2,0,1,0⟩, ⟨-10,0,7,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨8,0,-3,0⟩),
  (⟨-1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨-6,0,3,0⟩),
  (⟨0,0,1,0⟩, ⟨-3,0,2,0⟩, ⟨-3,0,8,0⟩),
  (⟨1,0,1,0⟩, ⟨-1,0,1,0⟩, ⟨3,0,5,0⟩),
  (⟨-2,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨-5,0,-2,0⟩),
  (⟨-3,0,-1,0⟩, ⟨-3,0,1,0⟩, ⟨-3,0,1,0⟩),
  (⟨3,0,1,0⟩, ⟨3,0,-1,0⟩, ⟨27,0,-1,0⟩),
  (⟨2,0,1,0⟩, ⟨1,0,0,0⟩, ⟨9,0,2,0⟩),
  (⟨-1,0,-1,0⟩, ⟨1,0,-1,0⟩, ⟨5,0,-5,0⟩),
  (⟨0,0,-1,0⟩, ⟨3,0,-2,0⟩, ⟨15,0,-8,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨10,0,-3,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨8,0,3,0⟩),
  (⟨-2,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨-5,0,2,0⟩),
  (⟨-2,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨-3,0,2,0⟩),
  (⟨-3,0,2,0⟩, ⟨0,0,1,0⟩, ⟨0,0,7,0⟩),
  (⟨-1,0,1,0⟩, ⟨1,0,1,0⟩, ⟨5,0,5,0⟩),
  (⟨-1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨-6,0,-3,0⟩),
  (⟨3,0,-1,0⟩, ⟨3,0,1,0⟩, ⟨27,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨10,0,3,0⟩),
  (⟨1,0,-1,0⟩, ⟨-1,0,-1,0⟩, ⟨3,0,-5,0⟩),
  (⟨3,0,-2,0⟩, ⟨0,0,-1,0⟩, ⟨12,0,-7,0⟩),
  (⟨2,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨9,0,-2,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨3,0,0,0⟩),
  (⟨0,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨-5,0,3,0⟩),
  (⟨0,0,0,0⟩, ⟨-1,0,1,0⟩, ⟨-1,0,3,0⟩),
  (⟨0,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-2,0,0,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,1,0⟩, ⟨3,0,3,0⟩),
  (⟨0,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨-1,0,0,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨5,0,0,0⟩),
  (⟨0,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨3,0,-3,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨4,0,0,0⟩),
  (⟨0,0,0,0⟩, ⟨1,0,-1,0⟩, ⟨5,0,-3,0⟩),
  (⟨0,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨7,0,-3,0⟩),
  (⟨-4,0,0,0⟩, ⟨-2,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨-3,0,0,0⟩, ⟨-4,0,0,0⟩, ⟨1,0,0,0⟩)]

/-- Coefficients `(A, B, C)` of the 42 lines `A x + B y = C`. -/
def lnList : List (Q4 × Q4 × Q4) := [
  (⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨2,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,-1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨-2,0,1,0⟩, ⟨0,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩),
  (⟨2,0,0,0⟩, ⟨3,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨2,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨2,0,0,0⟩, ⟨5,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨1,0,-1,0⟩, ⟨1,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨5,0,1,0⟩, ⟨1,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨3,0,1,0⟩, ⟨1,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨3,0,-1,0⟩, ⟨1,0,0,0⟩),
  (⟨4,0,0,0⟩, ⟨3,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨4,0,0,0⟩, ⟨5,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨4,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-2,0⟩, ⟨0,0,-1,0⟩),
  (⟨3,0,0,0⟩, ⟨0,0,-4,0⟩, ⟨0,0,-1,0⟩),
  (⟨2,0,0,0⟩, ⟨-7,0,-5,0⟩, ⟨-1,0,-1,0⟩),
  (⟨2,0,0,0⟩, ⟨-5,0,-3,0⟩, ⟨-1,0,-1,0⟩),
  (⟨2,0,0,0⟩, ⟨1,0,-1,0⟩, ⟨-1,0,-1,0⟩),
  (⟨1,0,0,0⟩, ⟨4,0,2,0⟩, ⟨2,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨8,0,4,0⟩, ⟨2,0,1,0⟩),
  (⟨6,0,0,0⟩, ⟨3,0,-1,0⟩, ⟨3,0,1,0⟩),
  (⟨6,0,0,0⟩, ⟨15,0,7,0⟩, ⟨3,0,1,0⟩),
  (⟨1,0,0,0⟩, ⟨8,0,-4,0⟩, ⟨2,0,-1,0⟩),
  (⟨1,0,0,0⟩, ⟨4,0,-2,0⟩, ⟨2,0,-1,0⟩),
  (⟨6,0,0,0⟩, ⟨9,0,-1,0⟩, ⟨3,0,-1,0⟩),
  (⟨6,0,0,0⟩, ⟨9,0,-5,0⟩, ⟨3,0,-1,0⟩),
  (⟨13,0,0,0⟩, ⟨8,0,-2,0⟩, ⟨4,0,-1,0⟩),
  (⟨13,0,0,0⟩, ⟨16,0,-4,0⟩, ⟨4,0,-1,0⟩),
  (⟨1,0,0,0⟩, ⟨1,0,-1,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨3,0,1,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨3,0,-1,0⟩, ⟨1,0,0,0⟩),
  (⟨1,0,0,0⟩, ⟨5,0,1,0⟩, ⟨1,0,0,0⟩),
  (⟨0,0,0,0⟩, ⟨3,0,0,0⟩, ⟨1,0,0,0⟩)]

/-- The indices of the twelve points on each of the 42 lines. -/
def idxList : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34],
  [0, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45],
  [0, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56],
  [0, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67],
  [0, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86],
  [0, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97],
  [0, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108],
  [0, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119],
  [0, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130],
  [0, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141],
  [1, 13, 24, 35, 46, 57, 76, 87, 98, 109, 120, 131],
  [1, 18, 25, 39, 49, 60, 79, 91, 100, 113, 121, 136],
  [1, 20, 34, 42, 54, 65, 84, 94, 107, 116, 130, 137],
  [2, 12, 14, 37, 49, 58, 86, 96, 106, 109, 129, 132],
  [2, 13, 26, 36, 48, 59, 74, 85, 97, 107, 119, 141],
  [2, 18, 27, 40, 50, 61, 77, 90, 98, 112, 130, 135],
  [2, 21, 25, 43, 46, 66, 83, 93, 104, 116, 128, 138],
  [3, 14, 28, 38, 50, 60, 84, 95, 104, 119, 127, 131],
  [3, 21, 27, 44, 48, 57, 73, 81, 103, 115, 126, 137],
  [3, 29, 41, 52, 71, 74, 76, 88, 106, 112, 128, 136],
  [4, 16, 24, 37, 47, 59, 73, 78, 90, 101, 121, 134],
  [4, 34, 43, 55, 67, 71, 86, 97, 99, 118, 120, 139],
  [5, 16, 26, 38, 49, 75, 76, 89, 99, 110, 130, 133],
  [5, 19, 27, 41, 51, 62, 70, 79, 92, 101, 114, 120],
  [5, 23, 25, 45, 47, 57, 72, 95, 107, 118, 129, 140],
  [6, 17, 28, 39, 51, 61, 86, 87, 107, 110, 128, 134],
  [6, 23, 27, 35, 49, 59, 83, 94, 105, 117, 127, 139],
  [7, 13, 29, 37, 51, 60, 75, 82, 93, 103, 117, 140],
  [7, 17, 40, 52, 62, 72, 84, 97, 105, 109, 126, 133],
  [8, 12, 21, 30, 42, 63, 77, 87, 100, 119, 124, 139],
  [8, 14, 31, 35, 54, 66, 70, 80, 91, 112, 125, 134],
  [9, 14, 34, 36, 56, 57, 69, 90, 100, 111, 123, 133],
  [9, 22, 32, 43, 54, 64, 76, 96, 108, 119, 121, 140],
  [10, 15, 25, 38, 48, 58, 77, 88, 108, 111, 120, 134],
  [10, 22, 24, 44, 56, 66, 68, 85, 95, 106, 130, 139],
  [11, 13, 32, 45, 55, 66, 78, 88, 100, 110, 122, 132],
  [11, 17, 34, 38, 46, 59, 80, 92, 102, 113, 124, 135],
  [11, 20, 31, 53, 63, 69, 86, 95, 98, 117, 121, 138],
  [11, 23, 33, 44, 54, 67, 77, 89, 101, 109, 123, 141],
  [23, 30, 43, 53, 65, 68, 79, 90, 102, 110, 125, 131]]

/-- The modulus, and square roots of 2 and 3 modulo it. -/
abbrev p : ℕ := 1048583
def r2 : ℤ := 459062
def r3 : ℤ := 118674

/-- Packed tables (24 bits per entry): inverses of `Z`, and affine coordinates, modulo `p`. -/
def wT : ℕ := 13644107885611509492917853804672535215640498760192822661074313864317460479725730877802396096538119130821656361951204394800645143819550749809979178553572697570134337522985814469869562064659420657830376546373343176885924413626188754805920979087319908279628197731469434254227164330229368128693227648932945412977050152832109670439628155411489622137088950437014918890599376913170571358017607444620472354957929963446256349150486658805299120326824903716389527595667759782117170267662298317197224536976349087923966509719149503588616502727157368333192885914178504724648463589277254186784432326798135291574149145670258139337679423899512085289261252450877660424859705068408890326786234343282139243218889224903088547765672245443711870971695419482968953790209299033568413065184490547193436901940474918495012332839555448673990550822427984426418428022854812370147426803015249029291010465851349046477225265013423580532475314654738094775440257421314961514208987625832535824761295161655481897086678311595981294186348759971375308188733147640522753441793
def xT : ℕ := 14306938643448508874886912616861363509400327435695252430768087374424027192005187527229398037120960539159047714483531799434368255695200820398503710204295536570488859820210205571596492206163629933620370368177042398156655936352677780666179155833416918092299685409928565801301292424917785250571711555431175530986017762057874136483613777512676373761814970123945035943593080525589956478338760311722335377358016603160790005931159317111910804515335623417426259722241305506394194077770209698788086714746236895454643535922834898266911026809437331332291951473872994293372068718731529093887903594036682574190148074677627079692963376573316910596404116388536577895245579796029953969971979909102437122465769786666186826264184007603961097630664469548929638966232884627377402968500914109766265991061041252154339743044338587337746223536523263174149689557005768021658128357204667524062707287251834893724730081559122900337393513742150918730743134119853786703221692671270733471011356405543309735502297155941098123247277895616312794934497839808713553585383669760
def yT : ℕ := 14306924999343082025957238962793257691774308180513241900414263556061304814719897802962194562861556887415802653753487899686275973332453124486290445927014913820092430212902031750091844524600024967001090084587637485039982314537731057225620440412036977848944352602556143393367933694776301248845282713915853535432544797373209507448830366330265893583046092912689794885108367109333751907192047473804659369095876164164379260404829226562025417657076965392436040123750337819504770056522021673990964621140460925312815813824481183046610979019636056076434443497790673674610692468644072829107697933629199396713746201395488665182328468516813068891409757545536677274968023175652643405670261543161362569783605636120368993261016612621696196253588406452925732452781276211424643432304218798384654074446106702574578345096595443905311616369681566052202982507604593825427308898826877306180958633952967641664378656346330349683340131993469773515651973946858709945606111671717102342312629299902863502168108087985386791487857594956879078097862761740239045715598245888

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

def chkTab : Bool := (List.range 144).all fun i =>
  decide ((p:ℤ) ∣ 1 - ψz (pt i).2.2 * (ent wT i : ℤ)) &&
  decide ((p:ℤ) ∣ (ent xT i : ℤ) - ψz (pt i).1 * (ent wT i : ℤ)) &&
  decide ((p:ℤ) ∣ (ent yT i : ℤ) - ψz (pt i).2.1 * (ent wT i : ℤ))
lemma chkTab_eq : chkTab = true := by decide +kernel

def chkInc : Bool := (List.range 42).all fun j => (idx j).all fun k =>
  decide (((ln j).1.mul (pt k).1).add ((ln j).2.1.mul (pt k).2.1) = (ln j).2.2.mul (pt k).2.2)
lemma chkInc_eq : chkInc = true := by decide +kernel

lemma chkLn : ∀ j < 42, (ln j).1 ≠ zero ∨ (ln j).2.1 ≠ zero := by decide +kernel
lemma chkIdx : ∀ j < 42, (idx j).Nodup ∧ (idx j).length = 12 ∧ ∀ k ∈ idx j, k < 144 := by
  decide +kernel
lemma chkIdxInj : ∀ i < 42, ∀ j < 42, (∀ k ∈ idx i, k ∈ idx j) → i = j := by decide +kernel

/-- Collinearity modulo `p`. -/
def col (xi yi xj yj xk yk : ℕ) : Bool :=
  Nat.beq ((xi*yj + xj*yk + xk*yi) % p) ((xj*yi + xk*yj + xi*yk) % p)
/-- The number of `k < n` with `f k`. -/
def cnt (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bif f n then cnt f n + 1 else cnt f n
def colI (i j k : ℕ) : Bool := col (ent xT i) (ent yT i) (ent xT j) (ent yT j) (ent xT k) (ent yT k)

lemma chkDist : ∀ i < 144, ∀ j < i, ent xT i ≠ ent xT j ∨ ent yT i ≠ ent yT j := by decide +kernel
/-- At most twelve points are collinear with two points of the same block. -/
lemma chkBlock : ∀ b < 12, ∀ i < 12, ∀ j < i, Nat.ble (cnt (colI (12*b+i) (12*b+j)) 144) 12 = true := by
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

lemma tab {i : ℕ} (hi : i < 144) : ψ (pt i).2.2 * (ent wT i : ZMod p) = 1 ∧
    ψ (pt i).1 * (ent wT i : ZMod p) = ent xT i ∧ ψ (pt i).2.1 * (ent wT i : ZMod p) = ent yT i := by
  have h := chkTab_eq
  simp only [chkTab, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma Z_ne {i : ℕ} (hi : i < 144) : Z i ≠ 0 := by
  intro h
  have h1 := (tab hi).1
  rw [ψ_zero h, zero_mul] at h1
  have : ((0:ℕ) : ZMod p) = ((1:ℕ) : ZMod p) := by exact_mod_cast h1
  rw [ZMod.natCast_eq_natCast_iff'] at this
  revert this; decide +kernel

lemma ent_lt : ∀ i < 144, ent xT i < p ∧ ent yT i < p := by decide +kernel

lemma P_inj {i j : ℕ} (hi : i < 144) (hj : j < 144) (h : P i = P j) : i = j := by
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
lemma col_of_line {a b c : ℝ} (hab : (a, b) ≠ (0, 0)) {i j k : ℕ} (hi : i < 144) (hj : j < 144)
    (hk : k < 144) (h1 : a * (P i).1 + b * (P i).2 = c) (h2 : a * (P j).1 + b * (P j).2 = c)
    (h3 : a * (P k).1 + b * (P k).2 = c) : colI i j k = true := by
  have hom : ∀ {i}, i < 144 → a * (P i).1 + b * (P i).2 = c → a * X i + b * Y i = c * Z i := by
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
noncomputable def on (l : Set (ℝ × ℝ)) : Finset ℕ := (Finset.range 144).filter (fun i => P i ∈ l)

lemma on_le {l : Set (ℝ × ℝ)} (hl : IsLine l) : (on l).card ≤ 12 := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  by_contra hc
  push Not at hc
  have mem : ∀ i ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c},
      i < 144 ∧ a * (P i).1 + b * (P i).2 = c := by
    intro i hi; simpa [on] using hi
  obtain ⟨i, hi, j, hj, hij, hb⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.range 12) (f := fun i => i / 12) (by simpa using hc)
    (by intro i hi; have := (mem i hi).1; simp; omega)
  wlog hlt : j < i generalizing i j
  · exact this j hj i hi hij.symm hb.symm (by omega)
  obtain ⟨hi1, hi2⟩ := mem i hi
  obtain ⟨hj1, hj2⟩ := mem j hj
  have hb' : i / 12 = j / 12 := hb
  have h := chkBlock (i/12) (by omega) (i%12) (by omega) (j%12) (by omega)
  rw [show 12*(i/12) + i%12 = i by omega, show 12*(i/12) + j%12 = j by omega] at h
  have h := Nat.le_of_ble_eq_true h
  rw [← card_cnt] at h
  have hs : on {q : ℝ × ℝ | a * q.1 + b * q.2 = c} ⊆
      (Finset.range 144).filter (fun k => colI i j k = true) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, col_of_line hab hi1 hj1 hk1 hi2 hj2 hk2⟩
  exact absurd (Finset.card_le_card hs) (by omega)

/-- The 42 lines. -/
noncomputable def line (j : ℕ) : Set (ℝ × ℝ) :=
  {q | φ (ln j).1 * q.1 + φ (ln j).2.1 * q.2 = φ (ln j).2.2}

lemma line_isLine {j : ℕ} (hj : j < 42) : IsLine (line j) := by
  refine ⟨_, _, _, ?_, rfl⟩
  intro h
  rw [Prod.mk.injEq] at h
  rcases chkLn j hj with h' | h'
  · exact h' (φ_inj0 h.1)
  · exact h' (φ_inj0 h.2)

lemma idx_sub {j : ℕ} (hj : j < 42) : (idx j).toFinset ⊆ on (line j) := by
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

lemma on_line {j : ℕ} (hj : j < 42) : on (line j) = (idx j).toFinset ∧ (on (line j)).card = 12 := by
  have hc : (idx j).toFinset.card = 12 := by
    rw [List.toFinset_card_of_nodup (chkIdx j hj).1, (chkIdx j hj).2.1]
  have h := Finset.eq_of_subset_of_card_le (idx_sub hj) (by rw [hc]; exact on_le (line_isLine hj))
  exact ⟨h.symm, by rw [← h, hc]⟩

lemma line_inj {i j : ℕ} (hi : i < 42) (hj : j < 42) (h : line i = line j) : i = j := by
  apply chkIdxInj i hi j hj
  intro k hk
  have : k ∈ (idx j).toFinset := by
    rw [← (on_line hj).1, ← h, (on_line hi).1]; exact List.mem_toFinset.mpr hk
  exact List.mem_toFinset.mp this

/-- The set of 144 points. -/
noncomputable def S : Finset (ℝ × ℝ) := (Finset.range 144).image P

lemma P_injOn : Set.InjOn P (Finset.range 144 : Finset ℕ) := by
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
  have hsub : (on l : Set ℕ) ⊆ (Finset.range 144 : Finset ℕ) := by
    intro i hi
    simp only [on, Finset.mem_coe, Finset.mem_filter] at hi
    exact hi.1
  rw [this, (P_injOn.mono hsub).ncard_image, Set.ncard_coe_finset]

/-- There are 144 points in the real plane and 42 distinct lines that contain exactly twelve of the
points each, and no line contains more than twelve of the points. -/
theorem main : ∃ S : Finset (ℝ × ℝ), S.card = 144 ∧
    (∃ L : Finset (Set (ℝ × ℝ)), L.card = 42 ∧
      ∀ l ∈ L, IsLine l ∧ ((S : Set (ℝ × ℝ)) ∩ l).ncard = 12) ∧
    ∀ l, IsLine l → ((S : Set (ℝ × ℝ)) ∩ l).ncard ≤ 12 := by
  classical
  refine ⟨S, ?_, ⟨(Finset.range 42).image line, ?_, ?_⟩, ?_⟩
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

end Twelve


end S_Twelve

#print axioms Twelve.main
#check @Twelve.main
