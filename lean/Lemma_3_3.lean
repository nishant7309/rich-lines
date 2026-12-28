import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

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

section S_Poly3

/-! At most `(N+1)/3` points of a line lie on two of the `N ≥ 3` lines of a star. -/

namespace Poly3
open Real Finset Poly

/-- Two solutions at distance less than `N`. -/
lemma step_lt {N : ℕ} {ρ α : ℝ} (hr0 : 0 ≤ ρ) (hr : ρ < 1) {k d k' d' : ℤ} (h : Sol N ρ α k d)
    (h' : Sol N ρ α k' d') (h1 : k < k') (h2 : k' < k + N) : |d' - d| + 2 ≤ k' - k := by
  have hN : 0 < N := by omega
  have hlt := in_lt hr0 hr h' h (by
    intro hd
    have := Int.le_of_dvd (by omega) hd
    omega)
  have a := h.1
  have b := h.2.1
  have p := h.2.2.1
  have a' := h'.1
  have b' := h'.2.1
  have p' := h'.2.2.1
  have hc : cos (π * ((d' - d : ℤ) : ℝ) / N) = cos (π * ((|d' - d| : ℤ) : ℝ) / N) := by
    rcases abs_choice (d' - d) with e | e <;> rw [e]
    rw [← cos_neg]; congr 1; push_cast; ring
  rw [hc] at hlt
  by_contra hcon
  have hab : |d' - d| < N := by rw [abs_lt]; constructor <;> omega
  have hge : k' - k ≤ |d' - d| := by
    rcases abs_choice (d' - d) with e | e <;> rw [e] at hcon ⊢ <;> omega
  have := cos_le_of_between hN (m := k' - k) (r := |d' - d|) (by omega) hge (by omega)
  linarith

lemma sol_unique {N : ℕ} {ρ α : ℝ} {k d d' : ℤ} (h : Sol N ρ α k d) (h' : Sol N ρ α k d') :
    d = d' :=
  cos_d_inj h.1 h.2.1 h'.1 h'.2.1 (h.2.2.2.symm.trans h'.2.2.2)

/-- Two solutions at distance at most `N`. -/
lemma step_le {N : ℕ} {ρ α : ℝ} (hr0 : 0 ≤ ρ) (hr : ρ < 1) {k d k' d' : ℤ} (h : Sol N ρ α k d)
    (h' : Sol N ρ α k' d') (h1 : k < k') (h2 : k' ≤ k + N) : |d' - d| + 2 ≤ k' - k := by
  rcases h2.lt_or_eq with h3 | h3
  · exact step_lt hr0 hr h h' h1 h3
  · subst h3
    have e := sol_unique h' h.shift
    have a := h.1
    have b := h.2.1
    rcases abs_choice (d' - d) with c | c <;> rw [c] <;> omega

/-- Chain estimate: `|D m - D k| + 2 #{good i, k ≤ i < m} ≤ m - k`. -/
lemma chain {N : ℕ} {ρ α : ℝ} (hr0 : 0 ≤ ρ) (hr : ρ < 1) (p : ℕ → Prop) [DecidablePred p]
    (D : ℕ → ℤ) (hD : ∀ k, p k → Sol N ρ α k (D k)) (hp : ∀ k, p k → p (k + N)) :
    ∀ n k m : ℕ, m - k = n → k < m → p k → p m →
      |D m - D k| + 2 * (#{i ∈ Ico k m | p i} : ℤ) ≤ (m : ℤ) - k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k m hn hkm pk pm
    by_cases hj : ∃ j, k < j ∧ j < m ∧ p j
    · obtain ⟨j, h1, h2, pj⟩ := hj
      have a := ih (j - k) (by omega) k j rfl h1 pk pj
      have b := ih (m - j) (by omega) j m rfl h2 pj pm
      have hc : #{i ∈ Ico k m | p i} = #{i ∈ Ico k j | p i} + #{i ∈ Ico j m | p i} := by
        rw [← Ico_union_Ico_eq_Ico h1.le h2.le, filter_union, card_union_of_disjoint]
        exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive k j m)
      have t := abs_sub_le (D m) (D j) (D k)
      rw [hc]; push_cast; linarith
    · have hc : #{i ∈ Ico k m | p i} = 1 := by
        rw [card_eq_one]
        refine ⟨k, ?_⟩
        ext i
        simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_contra hne
          exact hj ⟨i, by omega, h2, h3⟩
        · rintro rfl
          exact ⟨⟨le_rfl, hkm⟩, pk⟩
      have hle : m ≤ k + N := by
        by_contra hlt
        have := (hD k pk).1
        have := (hD k pk).2.1
        exact hj ⟨k + N, by omega, by omega, hp k pk⟩
      have := step_le hr0 hr (hD k pk) (hD m pm) (by omega) (by omega)
      rw [hc]; push_cast; linarith

/-- A value of `d` belongs to at most two directions. -/
lemma three {N : ℕ} {ρ α : ℝ} (hr0 : 0 < ρ) {k1 k2 k3 d : ℤ} (h1 : Sol N ρ α k1 d)
    (h2 : Sol N ρ α k2 d) (h3 : Sol N ρ α k3 d) (a : ¬ (2 * N : ℤ) ∣ k1 - k2)
    (b : ¬ (2 * N : ℤ) ∣ k1 - k3) : (2 * N : ℤ) ∣ k2 - k3 := by
  have hN : (N : ℝ) ≠ 0 := by
    have := h1.1; have := h1.2.1
    have : 0 < N := by omega
    positivity
  have hp := pi_ne_zero
  have key : ∀ k : ℤ, Sol N ρ α k d → ¬ (2 * N : ℤ) ∣ k1 - k →
      ∃ n : ℤ, 2 * α * N + π * (k1 + k) = 2 * n * π * N := by
    intro k h hk
    have e : cos (α + π * k1 / N) = cos (α + π * k / N) :=
      mul_left_cancel₀ hr0.ne' (h1.2.2.2.trans h.2.2.2.symm)
    obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.1 e
    · exfalso
      apply hk
      refine ⟨-n, ?_⟩
      field_simp at hn
      have : (k1 : ℝ) - k = 2 * N * (-n) := by
        apply mul_left_cancel₀ hp
        linarith
      exact_mod_cast this
    · refine ⟨n, ?_⟩
      field_simp at hn
      linarith
  obtain ⟨n, hn⟩ := key k2 h2 a
  obtain ⟨m, hm⟩ := key k3 h3 b
  refine ⟨n - m, ?_⟩
  have : (k2 : ℝ) - k3 = 2 * N * (n - m) := by
    apply mul_left_cancel₀ hp
    linear_combination hn - hm
  exact_mod_cast this

lemma good_in3 {N : ℕ} {ρ α : ℝ} (hN : 2 ≤ N) (hr0 : 0 < ρ) (hr : ρ < 1) (G : Finset ℕ)
    (hG : ∀ k ∈ G, k < N ∧ ∃ d, Sol N ρ α k d) : 3 * #G ≤ N + 1 := by
  classical
  set p : ℕ → Prop := fun k => ∃ d, Sol N ρ α (k : ℤ) d with hpdef
  have hp : ∀ k, p (k + N) ↔ p k := fun k =>
    ⟨fun ⟨d, h⟩ => ⟨N - d, by push_cast at h; exact h.shift'⟩,
      fun ⟨d, h⟩ => ⟨N - d, by push_cast; exact h.shift⟩⟩
  have hex : ∀ k, ∃ d, p k → Sol N ρ α (k : ℤ) d := fun k => by
    by_cases h : p k
    · obtain ⟨d, hd⟩ := h
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose D hD using hex
  have hp2 : ∀ k, p (k + 2 * N) ↔ p k := fun k => by
    rw [two_mul, ← add_assoc, hp, hp]
  have hD2 : ∀ k, p k → D (k + 2 * N) = D k := fun k hk => by
    have a := hD _ ((hp2 k).2 hk)
    have b := (hD k hk).shift.shift
    rw [show (k : ℤ) + N + N = ((k + 2 * N : ℕ) : ℤ) by push_cast; ring] at b
    have := sol_unique a b
    omega
  have ch := chain hr0.le hr p D hD (fun k => (hp k).2)
  -- the `2x` directed chords
  set K : Finset ℕ := {k ∈ range (2 * N) | p k} with hK
  have hKc : 2 * #G ≤ #K := by
    have h1 : G ∪ G.image (· + N) ⊆ K := by
      intro k hk
      rw [hK, mem_filter, mem_range]
      rcases mem_union.1 hk with h | h
      · exact ⟨by have := (hG k h).1; omega, (hG k h).2⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
        exact ⟨by have := (hG j hj).1; omega, (hp j).2 (hG j hj).2⟩
    have h2 : Disjoint G (G.image (· + N)) := by
      rw [disjoint_left]
      intro k hk h
      obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      have := (hG _ hk).1
      omega
    have h3 := card_le_card h1
    rw [card_union_of_disjoint h2, card_image_of_injective _ (add_left_injective N)] at h3
    omega
  have hKp : ∀ k ∈ K, k < 2 * N ∧ p k := fun k hk => by
    rw [hK, mem_filter, mem_range] at hk; exact hk
  rcases K.eq_empty_or_nonempty with h0 | hne
  · rw [h0, card_empty] at hKc; omega
  obtain ⟨a, ha, hmin⟩ := exists_min_image K D hne
  obtain ⟨b, hb, hmax⟩ := exists_max_image K D hne
  -- every value at most twice
  have hfib : ∀ d ∈ K.image D, #{k ∈ K | D k = d} ≤ 2 := by
    intro d _
    by_contra hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 (not_le.1 hlt)
    rw [mem_filter] at hx hy hz
    have s1 := hD x (hKp x hx.1).2
    have s2 := hD y (hKp y hy.1).2
    have s3 := hD z (hKp z hz.1).2
    rw [hx.2] at s1; rw [hy.2] at s2; rw [hz.2] at s3
    have lx := (hKp x hx.1).1
    have ly := (hKp y hy.1).1
    have lz := (hKp z hz.1).1
    have nd : ∀ u v : ℕ, u < 2 * N → v < 2 * N → u ≠ v → ¬ (2 * N : ℤ) ∣ (u : ℤ) - v := by
      intro u v hu hv huv hd
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega
    exact nd y z ly lz hyz (three hr0 s1 s2 s3 (nd x y lx ly hxy) (nd x z lx lz hxz))
  have hc1 : #K ≤ 2 * #(K.image D) := card_le_mul_card_image K 2 hfib
  have hc2 : #(K.image D) ≤ (D b + 1 - D a).toNat := by
    rw [← Int.card_Ico]
    apply card_le_card
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hd
    rw [mem_Ico]
    exact ⟨hmin k hk, by have := hmax k hk; omega⟩
  have hab := hmin b hb
  have pa := (hKp a ha).2
  have pb := (hKp b hb).2
  have la := (hKp a ha).1
  have lb := (hKp b hb).1
  -- the two arcs between the minimum and the maximum
  have arcs : ∀ u v : ℕ, u < v → v < 2 * N → p u → p v →
      |D v - D u| + |D u - D v| + 2 * (#K : ℤ) ≤ 2 * N := by
    intro u v huv hv pu pv
    have c1 := ch _ u v rfl huv pu pv
    have c2 := ch _ v (u + 2 * N) rfl (by omega) pv ((hp2 u).2 pu)
    rw [hD2 u pu] at c2
    have hc : #{i ∈ Ico u (u + 2 * N) | p i} =
        #{i ∈ Ico u v | p i} + #{i ∈ Ico v (u + 2 * N) | p i} := by
      rw [← Ico_union_Ico_eq_Ico huv.le (show v ≤ u + 2 * N by omega), filter_union,
        card_union_of_disjoint]
      exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
    have hper : #{i ∈ Ico u (u + 2 * N) | p i} = #K := by
      rw [Nat.filter_Ico_card_eq_of_periodic u (2 * N) p (fun k => propext (hp2 k)),
        Nat.count_eq_card_filter_range]
    rw [← hper, hc]; push_cast at c2 ⊢; linarith
  rcases lt_trichotomy a b with h | h | h
  · have c := arcs a b h lb pa pb
    rw [abs_of_nonneg (by omega : 0 ≤ D b - D a), abs_of_nonpos (by omega : D a - D b ≤ 0)] at c
    omega
  · subst h; omega
  · have c := arcs b a h la pb pa
    rw [abs_of_nonneg (by omega : 0 ≤ D b - D a), abs_of_nonpos (by omega : D a - D b ≤ 0)] at c
    omega

lemma good_out3 {N : ℕ} {ρ α : ℝ} (hN : 2 ≤ N) (hr : 1 < ρ) (G : Finset ℕ)
    (hG : ∀ k ∈ G, k < N ∧ ∃ d, Sol N ρ α k d) : 3 * #G ≤ N + 1 := by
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

/-- Dual form: at most `(N+1)/3` chords of a regular `N`-gon pass through a point that is neither
the centre nor a vertex. -/
theorem pairs_bound3 {N : ℕ} {ρ α : ℝ} (hN : 3 ≤ N) (hr0 : 0 < ρ)
    (hv : ρ = 1 → ∀ e : ℤ, cos (α + 2 * π * e / N) ≠ 1) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ q ∈ Q, q.1 < q.2 ∧ q.2 < N ∧
      ρ * cos (α + π * (q.1 + q.2) / N) = cos (π * (q.2 - q.1) / N)) :
    3 * #Q ≤ N + 1 := by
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
  · exact good_in3 (by omega) hr0 h _ hG
  · subst h
    have : Q.image (fun q : ℕ × ℕ => (q.1 + q.2) % N) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨-, d, hd⟩ := hG k hk
      exact no_good_one (hv rfl) hd
    rw [this]; simp
  · exact good_out3 (by omega) h _ hG


/-- **Lemma 3.3** (homogeneous form, points at infinity allowed). The star consists of the
`N ≥ 3` lines `cos θ_i x + sin θ_i y = r z`, `θ_i = φ + 2πi/N`. The line `a x + b y = c z` is not
the line at infinity, does not pass through `O = (0:0:1)` and is not a line of the star. Then at
most `(N+1)/3` of its points lie on two lines of the star. -/
theorem star_bound3 {ι : Type*} {N : ℕ} (hN : 3 ≤ N) {φ r a b c : ℝ} (hr : r ≠ 0)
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
    3 * #T ≤ N + 1 := by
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
  apply pairs_bound3 (α := φ - ψ) hN hρ0 hv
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
theorem star_bound3_affine {N : ℕ} (hN : 3 ≤ N) {φ r a b c : ℝ} (hr : r ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0)
    (hl : ∀ i < N, ¬ ∃ t : ℝ, a = t * cos (ang N φ i) ∧ b = t * sin (ang N φ i) ∧ c = t * r)
    (T : Finset (ℝ × ℝ)) (hon : ∀ p ∈ T, a * p.1 + b * p.2 = c)
    (hT : ∀ p ∈ T, ∃ i < N, ∃ j < N, i ≠ j ∧
      cos (ang N φ i) * p.1 + sin (ang N φ i) * p.2 = r ∧
      cos (ang N φ j) * p.1 + sin (ang N φ j) * p.2 = r) :
    3 * #T ≤ N + 1 := by
  refine star_bound3 hN hr hab hc hl T Prod.fst Prod.snd (fun _ => 1)
    (fun _ _ => Or.inr (Or.inr one_ne_zero)) ?_ (fun p hp => by rw [mul_one]; exact hon p hp)
    (fun p hp => by simpa only [mul_one] using hT p hp)
  rintro p - q - ⟨t, h1, h2, h3⟩
  have : t = 1 := by linarith
  subst this
  ext <;> linarith

/-- Blueprint form (`Main_Few`): a point is (axis `k`, signed inverse distance `q`), the line is
`q = A cos ku + B sin ku`, `u = π/N`, and the star of normal parity `c ∈ {0,1}` at distance `R` has
on axis `k` the double points `q = cos (ju) / R` with `0 < j < N`, `j ≡ k + c mod 2`. A line that is
not the line at infinity and not a star line meets at most `(N+1)/3` axes in such a point. -/
theorem axes_bound3 {N c : ℕ} (hN : 3 ≤ N) (hc : c < 2) {R A B : ℝ} (hR : R ≠ 0)
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (hl : ∀ g : ℤ, g % 2 = c → ¬ (A = cos (π * g / N) / R ∧ B = sin (π * g / N) / R))
    (G : Finset ℕ) (hG : ∀ k ∈ G, k < N ∧ ∃ j : ℕ, 0 < j ∧ j < N ∧ j % 2 = (k + c) % 2 ∧
      A * cos (π * k / N) + B * sin (π * k / N) = cos (π * j / N) / R) :
    3 * #G ≤ N + 1 := by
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
  · exact good_in3 (by omega) hρ0 h _ hG'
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
  · exact good_out3 (by omega) h _ hG'

end Poly3


end S_Poly3

#print axioms Poly3.star_bound3
#check @Poly3.star_bound3
