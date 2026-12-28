import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

section S_Eight

/-!
# 64 points and 28 lines of eight

There are 64 points of the real plane and 28 lines that contain exactly eight of them each, while no
line contains more than eight (`Eight.main`). So `3 n + 3` is not the maximum for `n = 8`.

The points have coordinates in `ℚ(√3)`: 63 points of a layout, and one more point (the last one).
* Incidences are checked exactly, with integer coordinates in the basis `1, √3`.
* For the upper bound the points are reduced modulo a number `p` in which 3 is a square.
  Collinear points stay collinear modulo `p`. Nine of 64 points contain two in the same block of
  eight consecutive indices, so it is enough to count, for the 224 pairs in a common block, the
  points that are collinear with the pair modulo `p`.
All computations are done by the kernel.
-/

namespace Eight

/-- `⟨a, b⟩` stands for `a + b √3`. -/
structure Q3 where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace Q3
def mul (x y : Q3) : Q3 := ⟨x.a*y.a + 3*(x.b*y.b), x.a*y.b + x.b*y.a⟩
def add (x y : Q3) : Q3 := ⟨x.a+y.a, x.b+y.b⟩
def sub (x y : Q3) : Q3 := ⟨x.a-y.a, x.b-y.b⟩
end Q3

/-- Homogeneous coordinates `(X, Y, Z)` of the 64 points. -/
def ptList : List (Q3 × Q3 × Q3) := [
  (⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩),
  (⟨1,0⟩, ⟨0,0⟩, ⟨2,0⟩),
  (⟨1,0⟩, ⟨0,0⟩, ⟨3,0⟩),
  (⟨1,0⟩, ⟨0,0⟩, ⟨5,0⟩),
  (⟨-3,0⟩, ⟨0,0⟩, ⟨-5,0⟩),
  (⟨3,0⟩, ⟨0,0⟩, ⟨7,0⟩),
  (⟨-1,0⟩, ⟨0,0⟩, ⟨1,0⟩),
  (⟨-1,0⟩, ⟨0,0⟩, ⟨-1,0⟩),
  (⟨-4,0⟩, ⟨3,-3⟩, ⟨10,-12⟩),
  (⟨-12,0⟩, ⟨1,-1⟩, ⟨-18,-4⟩),
  (⟨10,0⟩, ⟨1,-1⟩, ⟨28,-4⟩),
  (⟨-10,0⟩, ⟨-1,1⟩, ⟨-20,4⟩),
  (⟨2,0⟩, ⟨1,-1⟩, ⟨8,-4⟩),
  (⟨2,0⟩, ⟨1,-1⟩, ⟨12,-4⟩),
  (⟨2,0⟩, ⟨1,-1⟩, ⟨20,-4⟩),
  (⟨-2,0⟩, ⟨-1,1⟩, ⟨-6,4⟩),
  (⟨-2,0⟩, ⟨-1,1⟩, ⟨4,4⟩),
  (⟨-2,0⟩, ⟨-1,1⟩, ⟨0,4⟩),
  (⟨-2,0⟩, ⟨-1,1⟩, ⟨-4,4⟩),
  (⟨-1,0⟩, ⟨-1,1⟩, ⟨-1,4⟩),
  (⟨-1,0⟩, ⟨-1,1⟩, ⟨-5,4⟩),
  (⟨-8,0⟩, ⟨1,-1⟩, ⟨-10,-4⟩),
  (⟨8,0⟩, ⟨-1,1⟩, ⟨14,4⟩),
  (⟨14,0⟩, ⟨-1,1⟩, ⟨28,4⟩),
  (⟨-14,0⟩, ⟨1,-1⟩, ⟨-20,-4⟩),
  (⟨-7,0⟩, ⟨1,-1⟩, ⟨-7,-4⟩),
  (⟨-4,0⟩, ⟨-1,1⟩, ⟨-10,4⟩),
  (⟨4,0⟩, ⟨1,-1⟩, ⟨14,-4⟩),
  (⟨-5,0⟩, ⟨1,-1⟩, ⟨-1,-4⟩),
  (⟨-5,0⟩, ⟨1,-1⟩, ⟨-5,-4⟩),
  (⟨3,0⟩, ⟨-1,1⟩, ⟨3,4⟩),
  (⟨-3,0⟩, ⟨1,-1⟩, ⟨1,-4⟩),
  (⟨-3,0⟩, ⟨-1,1⟩, ⟨-7,4⟩),
  (⟨-8,0⟩, ⟨-1,1⟩, ⟨-18,4⟩),
  (⟨1,0⟩, ⟨-1,1⟩, ⟨1,4⟩),
  (⟨-1,0⟩, ⟨1,-1⟩, ⟨3,-4⟩),
  (⟨-10,0⟩, ⟨1,-1⟩, ⟨-12,-4⟩),
  (⟨-6,0⟩, ⟨-1,1⟩, ⟨-12,4⟩),
  (⟨12,0⟩, ⟨-3,3⟩, ⟨14,12⟩),
  (⟨-4,0⟩, ⟨1,-1⟩, ⟨6,-4⟩),
  (⟨4,0⟩, ⟨-1,1⟩, ⟨6,4⟩),
  (⟨-4,0⟩, ⟨1,-1⟩, ⟨2,-4⟩),
  (⟨4,0⟩, ⟨-1,1⟩, ⟨10,4⟩),
  (⟨-4,0⟩, ⟨1,-1⟩, ⟨0,-4⟩),
  (⟨-4,0⟩, ⟨1,-1⟩, ⟨-2,-4⟩),
  (⟨6,0⟩, ⟨-1,1⟩, ⟨8,4⟩),
  (⟨-6,0⟩, ⟨1,-1⟩, ⟨4,-4⟩),
  (⟨6,0⟩, ⟨-1,1⟩, ⟨12,4⟩),
  (⟨-6,0⟩, ⟨1,-1⟩, ⟨-6,-4⟩),
  (⟨-6,0⟩, ⟨1,-1⟩, ⟨0,-4⟩),
  (⟨-6,0⟩, ⟨1,-1⟩, ⟨-4,-4⟩),
  (⟨6,0⟩, ⟨-1,1⟩, ⟨20,4⟩),
  (⟨2,0⟩, ⟨-1,1⟩, ⟨0,4⟩),
  (⟨-2,0⟩, ⟨1,-1⟩, ⟨4,-4⟩),
  (⟨2,0⟩, ⟨-1,1⟩, ⟨4,4⟩),
  (⟨8,0⟩, ⟨-3,3⟩, ⟨10,12⟩),
  (⟨0,0⟩, ⟨-1,1⟩, ⟨6,4⟩),
  (⟨0,0⟩, ⟨3,-3⟩, ⟨14,-12⟩),
  (⟨0,0⟩, ⟨-1,1⟩, ⟨2,4⟩),
  (⟨0,0⟩, ⟨-1,1⟩, ⟨-2,4⟩),
  (⟨0,0⟩, ⟨1,-1⟩, ⟨6,-4⟩),
  (⟨0,0⟩, ⟨1,-1⟩, ⟨10,-4⟩),
  (⟨0,0⟩, ⟨-1,1⟩, ⟨0,4⟩),
  (⟨1,0⟩, ⟨1,0⟩, ⟨1,0⟩)]

/-- Coefficients `(A, B, C)` of the 28 lines `A x + B y = C`. -/
def lnList : List (Q3 × Q3 × Q3) := [
  (⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩),
  (⟨1,0⟩, ⟨1,1⟩, ⟨0,0⟩),
  (⟨1,0⟩, ⟨-2,-2⟩, ⟨0,0⟩),
  (⟨1,0⟩, ⟨-3,-3⟩, ⟨0,0⟩),
  (⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩),
  (⟨2,0⟩, ⟨3,-1⟩, ⟨1,0⟩),
  (⟨2,0⟩, ⟨2,-2⟩, ⟨1,0⟩),
  (⟨2,0⟩, ⟨6,2⟩, ⟨1,0⟩),
  (⟨2,0⟩, ⟨5,1⟩, ⟨1,0⟩),
  (⟨3,0⟩, ⟨7,3⟩, ⟨1,0⟩),
  (⟨3,0⟩, ⟨5,1⟩, ⟨1,0⟩),
  (⟨3,0⟩, ⟨3,-1⟩, ⟨1,0⟩),
  (⟨3,0⟩, ⟨-1,-5⟩, ⟨1,0⟩),
  (⟨3,0⟩, ⟨1,-3⟩, ⟨1,0⟩),
  (⟨5,0⟩, ⟨1,-3⟩, ⟨1,0⟩),
  (⟨5,0⟩, ⟨15,3⟩, ⟨3,0⟩),
  (⟨5,0⟩, ⟨13,1⟩, ⟨3,0⟩),
  (⟨5,0⟩, ⟨11,-1⟩, ⟨3,0⟩),
  (⟨7,0⟩, ⟨11,-1⟩, ⟨3,0⟩),
  (⟨1,0⟩, ⟨-5,-1⟩, ⟨-1,0⟩),
  (⟨1,0⟩, ⟨-7,-3⟩, ⟨-1,0⟩),
  (⟨1,0⟩, ⟨-9,-5⟩, ⟨-1,0⟩),
  (⟨1,0⟩, ⟨9,5⟩, ⟨1,0⟩),
  (⟨1,0⟩, ⟨1,-3⟩, ⟨1,0⟩),
  (⟨1,0⟩, ⟨3,-1⟩, ⟨1,0⟩),
  (⟨1,0⟩, ⟨4,0⟩, ⟨1,0⟩),
  (⟨1,0⟩, ⟨7,3⟩, ⟨1,0⟩),
  (⟨1,0⟩, ⟨6,2⟩, ⟨1,0⟩)]

/-- The indices of the eight points on each of the 28 lines. -/
def idxList : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7],
  [0, 12, 13, 14, 15, 16, 17, 18],
  [0, 38, 39, 40, 41, 42, 43, 44],
  [0, 45, 46, 47, 48, 49, 50, 51],
  [0, 56, 57, 58, 59, 60, 61, 62],
  [1, 8, 9, 21, 27, 44, 48, 60],
  [1, 10, 13, 24, 36, 43, 50, 53],
  [1, 11, 18, 23, 37, 47, 54, 62],
  [1, 15, 22, 26, 33, 40, 55, 59],
  [2, 10, 18, 19, 26, 32, 51, 58],
  [2, 12, 20, 27, 34, 42, 54, 59],
  [2, 13, 30, 35, 40, 47, 52, 60],
  [2, 14, 21, 23, 25, 28, 41, 50],
  [2, 22, 29, 31, 44, 45, 53, 61],
  [3, 8, 14, 42, 51, 52, 55, 61],
  [4, 9, 30, 32, 37, 38, 45, 59],
  [4, 11, 20, 21, 24, 26, 29, 52],
  [4, 12, 25, 33, 35, 36, 44, 57],
  [5, 10, 22, 23, 27, 38, 52, 57],
  [6, 8, 17, 19, 35, 39, 53, 59],
  [6, 16, 31, 34, 41, 46, 52, 58],
  [6, 28, 30, 44, 49, 54, 55, 56],
  [7, 9, 16, 22, 24, 42, 47, 56],
  [7, 11, 13, 27, 33, 39, 46, 61],
  [7, 12, 26, 37, 41, 49, 53, 60],
  [7, 15, 20, 28, 31, 32, 35, 43],
  [7, 17, 21, 36, 40, 45, 54, 58],
  [7, 19, 25, 29, 30, 34, 48, 62]]

/-- The modulus, and a square root of 3 modulo it. -/
abbrev p : ℕ := 1048583
def r3 : ℤ := 118674

/-- Packed tables (24 bits per entry): inverses of `Z`, and affine coordinates, modulo `p`. -/
def wT : ℕ := 148240088186645156571699967822833893788166623460632750754722740129028888472221826773742655046854124025243556095396186426834941314751189506350609144733152927229214201119744626478018299878719369279144691326083071185503714016125668600553395878561853707690777956102314417399494662279533580696647605345213644396390510728242447160573958274760281008374097665351089929833511928553159074328748699690666743081067853249604868147157999005956401731609897514880406126593
def xT : ℕ := 143665816004337822710282600285310394341474369045835093575921708623230042980128112769603449286486067295683702253411643205904956121439610652319365496782420450298558212918822368015807966308779600821513832044177982330499547183046818097428429974618587664009701620724782310236283952851789474073629884066356945293394065044903265550707524444116927680246261372887208343805269414130974924390142261709095150295774474679351522348725399856502677662664844599007066980352
def yT : ℕ := 150315513339758885173348549092193283461595247889510563361986809100023674498841504656003297042343590525573650203906958579776946464458852657867512778146742604809091200758447824521051522187005833066740818126813253631356674852098134107316524825274278961647627176171880295501427312499247460086888784568823026619061550995767926539899929255826112112254700728926558579384936186978094437374797241234019909319434635896001260224017118758898047682557108150634475945984

/-! ### The real embedding -/

noncomputable def φ (x : Q3) : ℝ := x.a + x.b * √3

lemma s3 : √3 * √3 = (3:ℝ) := Real.mul_self_sqrt (by norm_num)

lemma φ_mul (x y : Q3) : φ (x.mul y) = φ x * φ y := by
  simp only [φ, Q3.mul]; push_cast
  linear_combination (-(x.b*y.b : ℝ)) * s3
lemma φ_add (x y : Q3) : φ (x.add y) = φ x + φ y := by simp only [φ, Q3.add]; push_cast; ring
lemma φ_sub (x y : Q3) : φ (x.sub y) = φ x - φ y := by simp only [φ, Q3.sub]; push_cast; ring

lemma irr3 : Irrational √((3:ℕ):ℝ) := Nat.Prime.irrational_sqrt (by norm_num)

/-- `1, √3` are independent over the integers. -/
lemma φ_inj0 {x : Q3} (h : φ x = 0) : x = ⟨0,0⟩ := by
  obtain ⟨a, b⟩ := x
  simp only [φ] at h
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    apply irr3
    refine ⟨-(a:ℚ) / b, ?_⟩
    push_cast
    field_simp
    linarith
  subst hb
  have : a = 0 := by simpa using h
  subst this; rfl

/-! ### Reduction modulo `p` -/

def ψz (x : Q3) : ℤ := x.a + x.b * r3
def ψ (x : Q3) : ZMod p := (ψz x : ℤ)

lemma t3 : (r3 : ZMod p) * r3 = 3 := by
  have : ((r3 * r3 : ℤ) : ZMod p) = ((3:ℤ) : ZMod p) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; decide +kernel
  exact_mod_cast this

lemma ψ_mul (x y : Q3) : ψ (x.mul y) = ψ x * ψ y := by
  simp only [ψ, ψz, Q3.mul]; push_cast
  linear_combination (-(x.b*y.b : ZMod p)) * t3
lemma ψ_add (x y : Q3) : ψ (x.add y) = ψ x + ψ y := by
  simp only [ψ, ψz, Q3.add]; push_cast; ring
lemma ψ_sub (x y : Q3) : ψ (x.sub y) = ψ x - ψ y := by
  simp only [ψ, ψz, Q3.sub]; push_cast; ring

lemma ψ_zero {x : Q3} (h : φ x = 0) : ψ x = 0 := by
  rw [φ_inj0 h]; simp [ψ, ψz]

/-! ### Tables and kernel checks -/

def zero : Q3 := ⟨0,0⟩
def pt (i : ℕ) : Q3 × Q3 × Q3 := ptList.getD i (zero, zero, zero)
def ln (j : ℕ) : Q3 × Q3 × Q3 := lnList.getD j (zero, zero, zero)
def idx (j : ℕ) : List ℕ := idxList.getD j []
/-- Entry `i` of a packed table. -/
def ent (T i : ℕ) : ℕ := (T / 2^(24*i)) % 16777216

def chkTab : Bool := (List.range 64).all fun i =>
  decide ((p:ℤ) ∣ 1 - ψz (pt i).2.2 * (ent wT i : ℤ)) &&
  decide ((p:ℤ) ∣ (ent xT i : ℤ) - ψz (pt i).1 * (ent wT i : ℤ)) &&
  decide ((p:ℤ) ∣ (ent yT i : ℤ) - ψz (pt i).2.1 * (ent wT i : ℤ))
lemma chkTab_eq : chkTab = true := by decide +kernel

def chkInc : Bool := (List.range 28).all fun j => (idx j).all fun k =>
  decide (((ln j).1.mul (pt k).1).add ((ln j).2.1.mul (pt k).2.1) = (ln j).2.2.mul (pt k).2.2)
lemma chkInc_eq : chkInc = true := by decide +kernel

lemma chkLn : ∀ j < 28, (ln j).1 ≠ zero ∨ (ln j).2.1 ≠ zero := by decide +kernel
lemma chkIdx : ∀ j < 28, (idx j).Nodup ∧ (idx j).length = 8 ∧ ∀ k ∈ idx j, k < 64 := by
  decide +kernel
lemma chkIdxInj : ∀ i < 28, ∀ j < 28, (∀ k ∈ idx i, k ∈ idx j) → i = j := by decide +kernel

/-- Collinearity modulo `p`. -/
def col (xi yi xj yj xk yk : ℕ) : Bool :=
  Nat.beq ((xi*yj + xj*yk + xk*yi) % p) ((xj*yi + xk*yj + xi*yk) % p)
/-- The number of `k < n` with `f k`. -/
def cnt (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bif f n then cnt f n + 1 else cnt f n
def colI (i j k : ℕ) : Bool := col (ent xT i) (ent yT i) (ent xT j) (ent yT j) (ent xT k) (ent yT k)

lemma chkDist : ∀ i < 64, ∀ j < i, ent xT i ≠ ent xT j ∨ ent yT i ≠ ent yT j := by decide +kernel
/-- At most eight points are collinear with two points of the same block. -/
lemma chkBlock : ∀ b < 8, ∀ i < 8, ∀ j < i, Nat.ble (cnt (colI (8*b+i) (8*b+j)) 64) 8 = true := by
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

lemma tab {i : ℕ} (hi : i < 64) : ψ (pt i).2.2 * (ent wT i : ZMod p) = 1 ∧
    ψ (pt i).1 * (ent wT i : ZMod p) = ent xT i ∧ ψ (pt i).2.1 * (ent wT i : ZMod p) = ent yT i := by
  have h := chkTab_eq
  simp only [chkTab, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma Z_ne {i : ℕ} (hi : i < 64) : Z i ≠ 0 := by
  intro h
  have h1 := (tab hi).1
  rw [ψ_zero h, zero_mul] at h1
  have : ((0:ℕ) : ZMod p) = ((1:ℕ) : ZMod p) := by exact_mod_cast h1
  rw [ZMod.natCast_eq_natCast_iff'] at this
  revert this; decide +kernel

lemma ent_lt : ∀ i < 64, ent xT i < p ∧ ent yT i < p := by decide +kernel

lemma P_inj {i j : ℕ} (hi : i < 64) (hj : j < 64) (h : P i = P j) : i = j := by
  have key : ∀ u v : Q3, φ u / Z i = φ v / Z j →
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
lemma col_of_line {a b c : ℝ} (hab : (a, b) ≠ (0, 0)) {i j k : ℕ} (hi : i < 64) (hj : j < 64)
    (hk : k < 64) (h1 : a * (P i).1 + b * (P i).2 = c) (h2 : a * (P j).1 + b * (P j).2 = c)
    (h3 : a * (P k).1 + b * (P k).2 = c) : colI i j k = true := by
  have hom : ∀ {i}, i < 64 → a * (P i).1 + b * (P i).2 = c → a * X i + b * Y i = c * Z i := by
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
noncomputable def on (l : Set (ℝ × ℝ)) : Finset ℕ := (Finset.range 64).filter (fun i => P i ∈ l)

lemma on_le {l : Set (ℝ × ℝ)} (hl : IsLine l) : (on l).card ≤ 8 := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  by_contra hc
  push Not at hc
  have mem : ∀ i ∈ on {q : ℝ × ℝ | a * q.1 + b * q.2 = c},
      i < 64 ∧ a * (P i).1 + b * (P i).2 = c := by
    intro i hi; simpa [on] using hi
  obtain ⟨i, hi, j, hj, hij, hb⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.range 8) (f := fun i => i / 8) (by simpa using hc)
    (by intro i hi; have := (mem i hi).1; simp; omega)
  wlog hlt : j < i generalizing i j
  · exact this j hj i hi hij.symm hb.symm (by omega)
  obtain ⟨hi1, hi2⟩ := mem i hi
  obtain ⟨hj1, hj2⟩ := mem j hj
  have hb' : i / 8 = j / 8 := hb
  have h := chkBlock (i/8) (by omega) (i%8) (by omega) (j%8) (by omega)
  rw [show 8*(i/8) + i%8 = i by omega, show 8*(i/8) + j%8 = j by omega] at h
  have h := Nat.le_of_ble_eq_true h
  rw [← card_cnt] at h
  have hs : on {q : ℝ × ℝ | a * q.1 + b * q.2 = c} ⊆
      (Finset.range 64).filter (fun k => colI i j k = true) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, col_of_line hab hi1 hj1 hk1 hi2 hj2 hk2⟩
  exact absurd (Finset.card_le_card hs) (by omega)

/-- The 28 lines. -/
noncomputable def line (j : ℕ) : Set (ℝ × ℝ) :=
  {q | φ (ln j).1 * q.1 + φ (ln j).2.1 * q.2 = φ (ln j).2.2}

lemma line_isLine {j : ℕ} (hj : j < 28) : IsLine (line j) := by
  refine ⟨_, _, _, ?_, rfl⟩
  intro h
  rw [Prod.mk.injEq] at h
  rcases chkLn j hj with h' | h'
  · exact h' (φ_inj0 h.1)
  · exact h' (φ_inj0 h.2)

lemma idx_sub {j : ℕ} (hj : j < 28) : (idx j).toFinset ⊆ on (line j) := by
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

lemma on_line {j : ℕ} (hj : j < 28) : on (line j) = (idx j).toFinset ∧ (on (line j)).card = 8 := by
  have hc : (idx j).toFinset.card = 8 := by
    rw [List.toFinset_card_of_nodup (chkIdx j hj).1, (chkIdx j hj).2.1]
  have h := Finset.eq_of_subset_of_card_le (idx_sub hj) (by rw [hc]; exact on_le (line_isLine hj))
  exact ⟨h.symm, by rw [← h, hc]⟩

lemma line_inj {i j : ℕ} (hi : i < 28) (hj : j < 28) (h : line i = line j) : i = j := by
  apply chkIdxInj i hi j hj
  intro k hk
  have : k ∈ (idx j).toFinset := by
    rw [← (on_line hj).1, ← h, (on_line hi).1]; exact List.mem_toFinset.mpr hk
  exact List.mem_toFinset.mp this

/-- The set of 64 points. -/
noncomputable def S : Finset (ℝ × ℝ) := (Finset.range 64).image P

lemma P_injOn : Set.InjOn P (Finset.range 64 : Finset ℕ) := by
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
  have hsub : (on l : Set ℕ) ⊆ (Finset.range 64 : Finset ℕ) := by
    intro i hi
    simp only [on, Finset.mem_coe, Finset.mem_filter] at hi
    exact hi.1
  rw [this, (P_injOn.mono hsub).ncard_image, Set.ncard_coe_finset]

/-- There are 64 points in the real plane and 28 distinct lines that contain exactly eight of the
points each, and no line contains more than eight of the points. -/
theorem main : ∃ S : Finset (ℝ × ℝ), S.card = 64 ∧
    (∃ L : Finset (Set (ℝ × ℝ)), L.card = 28 ∧
      ∀ l ∈ L, IsLine l ∧ ((S : Set (ℝ × ℝ)) ∩ l).ncard = 8) ∧
    ∀ l, IsLine l → ((S : Set (ℝ × ℝ)) ∩ l).ncard ≤ 8 := by
  classical
  refine ⟨S, ?_, ⟨(Finset.range 28).image line, ?_, ?_⟩, ?_⟩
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

end Eight


end S_Eight

#print axioms Eight.main
#check @Eight.main
