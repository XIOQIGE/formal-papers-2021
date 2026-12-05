module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2107_00688.Darboux
public import Papers.arxiv_2107_00688.KdvAlgebra
public import Papers.arxiv_2107_00688.KdvPotentialsDecay
public import Papers.arxiv_2107_00688.ThetaPotentials

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2107_00688.OperatorAlgebra

/-!
# KdV Master Symmetries Evaluated on the Rational Potentials `V₃`–`V₆`

Formalization of the concrete master symmetry evaluations in Section 4 (`main.tex` lines 776–791)
of `arXiv:2107.00688`, connecting the abstract KdV hierarchy of `KdvAlgebra.lean` and the decay
and antiderivative results of `KdvPotentialsDecay.lean` with the bispectral rational potentials
`V₃`–`V₆` of `ThetaPotentials.lean` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_00688.A₆`, `A₆_def`, `A₆_apply`, `invD_tau1_V₆`, `invD_tau1_V₆_def`,
  `invD_tau1_V₆_apply`, `hasDerivAt_invD_tau1_V₆`, `tendsto_invD_tau1_V₆_atTop`,
  `rightAntideriv_kdvMaster_one_V₆`.
* `kdvMaster_one_V₃`, `kdvMaster_zero_V₃`, `kdvMaster_one_V₄`, `kdvMaster_one_V₅`,
  `kdvMaster_two_V₆`, `kdvMaster_potentials_hypotheses_inhabited`.

## Source correspondence

* Section 4 of `main.tex` (`arXiv:2107.00688`), lines 776–791.
-/

public section

namespace Papers.arxiv_2107_00688

open scoped Topology ContDiff
open Filter MeasureTheory Set

/-! ### 1. Sharded `x`-Exponent `GPoly` Engine and Rational Derivative Calculus -/

/-- Non-dependent polynomial sharded by `x`-exponent `g : ℕ`, keeping each `SPoly` bucket in
`(t₁, t₂, t₃)` small so kernel reductions stay shallow. -/
private abbrev GPoly := List (ℕ × SPoly)

private noncomputable def gEvalR (x t₁ t₂ t₃ : ℝ) : GPoly → ℝ
  | [] => 0
  | (g, s) :: xs => x ^ g * spEvalR 1 t₁ t₂ t₃ s + gEvalR x t₁ t₂ t₃ xs

private def gAddAux (g₁ : ℕ) (s₁ : SPoly) (t₁ : GPoly) (rec_t₁ : GPoly → GPoly) : GPoly → GPoly
  | [] => (g₁, s₁) :: t₁
  | (g₂, s₂) :: t₂ =>
    match compare g₁ g₂ with
    | .lt => (g₁, s₁) :: rec_t₁ ((g₂, s₂) :: t₂)
    | .gt => (g₂, s₂) :: gAddAux g₁ s₁ t₁ rec_t₁ t₂
    | .eq =>
      match spAddFast s₁ s₂ with
      | [] => rec_t₁ t₂
      | s => (g₁, s) :: rec_t₁ t₂

private def gAdd : GPoly → GPoly → GPoly
  | [], b => b
  | (g₁, s₁) :: t₁, b => gAddAux g₁ s₁ t₁ (gAdd t₁) b

private lemma gEvalR_gAddAux (x t₁ t₂ t₃ : ℝ) (g₁ : ℕ) (s₁ : SPoly) (l₁ : GPoly)
    {rec_l₁ : GPoly → GPoly}
    (hrec : ∀ l₂, gEvalR x t₁ t₂ t₃ (rec_l₁ l₂) = gEvalR x t₁ t₂ t₃ l₁ + gEvalR x t₁ t₂ t₃ l₂) :
    ∀ l₂ : GPoly,
      gEvalR x t₁ t₂ t₃ (gAddAux g₁ s₁ l₁ rec_l₁ l₂) =
        x ^ g₁ * spEvalR 1 t₁ t₂ t₃ s₁ + gEvalR x t₁ t₂ t₃ l₁ + gEvalR x t₁ t₂ t₃ l₂
  | [] => by simp [gAddAux, gEvalR]
  | (g₂, s₂) :: l₂ => by
    dsimp only [gAddAux]
    cases hcmp : compare g₁ g₂
    · simp only [gEvalR, hrec]; ring
    · have hg : g₁ = g₂ := Nat.compare_eq_eq.mp hcmp
      subst hg
      have hs := spEvalR_add 1 t₁ t₂ t₃ s₁ s₂
      cases hadd : spAddFast s₁ s₂
      · rw [hadd, spEvalR_nil] at hs
        have h0 : x ^ g₁ * spEvalR 1 t₁ t₂ t₃ s₁ + x ^ g₁ * spEvalR 1 t₁ t₂ t₃ s₂ = 0 := by
          rw [← mul_add, ← hs, mul_zero]
        simp only [gEvalR, hrec]; linarith
      · simp only [gEvalR, hrec, ← hadd, hs]; ring
    · simp only [gEvalR, gEvalR_gAddAux x t₁ t₂ t₃ g₁ s₁ l₁ hrec l₂]; ring

private lemma gEvalR_gAdd (x t₁ t₂ t₃ : ℝ) :
    ∀ a b : GPoly, gEvalR x t₁ t₂ t₃ (gAdd a b) = gEvalR x t₁ t₂ t₃ a + gEvalR x t₁ t₂ t₃ b
  | [], b => by simp [gAdd, gEvalR]
  | (g₁, s₁) :: l₁, b => by
    simpa [gAdd, gEvalR, add_assoc] using
      gEvalR_gAddAux x t₁ t₂ t₃ g₁ s₁ l₁ (gEvalR_gAdd x t₁ t₂ t₃ l₁) b

private def gScale (c : ℤ) (p : GPoly) : GPoly :=
  if c = 0 then [] else p.map fun (g, s) ↦ (g, SPoly.scale c s)

private lemma gEvalR_gScale (x t₁ t₂ t₃ : ℝ) (c : ℤ) (p : GPoly) :
    gEvalR x t₁ t₂ t₃ (gScale c p) = (c : ℝ) * gEvalR x t₁ t₂ t₃ p := by
  dsimp only [gScale]; split_ifs with hc
  · simp [hc, gEvalR]
  · induction p with
    | nil => simp [gEvalR]
    | cons hd tl ih =>
      rcases hd with ⟨g, s⟩
      simp only [List.map_cons, gEvalR, spEvalR_scale, ih]; ring

private def gSub (a b : GPoly) : GPoly := gAdd a (gScale (-1) b)

private lemma gEvalR_gSub (x t₁ t₂ t₃ : ℝ) (a b : GPoly) :
    gEvalR x t₁ t₂ t₃ (gSub a b) = gEvalR x t₁ t₂ t₃ a - gEvalR x t₁ t₂ t₃ b := by
  simp [gSub, gEvalR_gAdd, gEvalR_gScale]; ring

private def gMulTerm (g₁ : ℕ) (s₁ : SPoly) : GPoly → GPoly
  | [] => []
  | (g₂, s₂) :: l₂ =>
    match spMulFast s₁ s₂ with
    | [] => gMulTerm g₁ s₁ l₂
    | s => (g₁ + g₂, s) :: gMulTerm g₁ s₁ l₂

private lemma gEvalR_gMulTerm (x t₁ t₂ t₃ : ℝ) (g₁ : ℕ) (s₁ : SPoly) :
    ∀ l₂ : GPoly,
      gEvalR x t₁ t₂ t₃ (gMulTerm g₁ s₁ l₂) =
        (x ^ g₁ * spEvalR 1 t₁ t₂ t₃ s₁) * gEvalR x t₁ t₂ t₃ l₂
  | [] => by simp [gMulTerm, gEvalR]
  | (g₂, s₂) :: l₂ => by
    dsimp only [gMulTerm]
    have hm := spEvalR_mul 1 t₁ t₂ t₃ s₁ s₂
    cases h : spMulFast s₁ s₂
    · rw [h, spEvalR_nil] at hm
      simp only [gEvalR, gEvalR_gMulTerm x t₁ t₂ t₃ g₁ s₁ l₂]
      have h0 : x ^ g₁ * spEvalR 1 t₁ t₂ t₃ s₁ * (x ^ g₂ * spEvalR 1 t₁ t₂ t₃ s₂) = 0 := by
        calc
          _ = x ^ g₁ * x ^ g₂ * (spEvalR 1 t₁ t₂ t₃ s₁ * spEvalR 1 t₁ t₂ t₃ s₂) := by ring
          _ = 0 := by rw [← hm, mul_zero]
      linarith
    · simp only [gEvalR, ← h, hm, gEvalR_gMulTerm x t₁ t₂ t₃ g₁ s₁ l₂, pow_add]; ring

private def gMulCore (p q : GPoly) : GPoly :=
  p.foldl (fun acc (g, s) ↦ gAdd acc (gMulTerm g s q)) []

private def gMul (p q : GPoly) : GPoly :=
  if p.length ≤ q.length then gMulCore p q else gMulCore q p

private lemma gEvalR_gMulCore_foldl (x t₁ t₂ t₃ : ℝ) (q : GPoly) :
    ∀ (p acc : GPoly),
      gEvalR x t₁ t₂ t₃ (p.foldl (fun acc (g, s) ↦ gAdd acc (gMulTerm g s q)) acc) =
        gEvalR x t₁ t₂ t₃ acc + gEvalR x t₁ t₂ t₃ p * gEvalR x t₁ t₂ t₃ q
  | [], acc => by simp [gEvalR]
  | (g, s) :: xs, acc => by
    simp only [List.foldl_cons, gEvalR_gMulCore_foldl x t₁ t₂ t₃ q xs, gEvalR_gAdd,
      gEvalR_gMulTerm, gEvalR]
    ring

private lemma gEvalR_gMul (x t₁ t₂ t₃ : ℝ) (p q : GPoly) :
    gEvalR x t₁ t₂ t₃ (gMul p q) = gEvalR x t₁ t₂ t₃ p * gEvalR x t₁ t₂ t₃ q := by
  dsimp only [gMul]; split_ifs <;>
    simp [gMulCore, gEvalR_gMulCore_foldl, gEvalR, mul_comm]

private def gMulX (p : GPoly) : GPoly := p.map fun (g, s) ↦ (g + 1, s)

private lemma gEvalR_gMulX (x t₁ t₂ t₃ : ℝ) (p : GPoly) :
    gEvalR x t₁ t₂ t₃ (gMulX p) = x * gEvalR x t₁ t₂ t₃ p := by
  induction p with
  | nil => simp [gMulX, gEvalR]
  | cons hd tl ih =>
    rcases hd with ⟨g, s⟩
    change gEvalR x t₁ t₂ t₃ ((g + 1, s) :: gMulX tl) = _
    rw [gEvalR, ih, gEvalR, pow_succ']; ring

private def gDerivG (p : GPoly) : GPoly :=
  p.filterMap fun (g, s) ↦
    if g = 0 then none else
      match SPoly.scale (g : ℤ) s with
      | [] => none
      | r => some (g - 1, r)

private lemma hasDerivAt_gEvalR_g (x t₁ t₂ t₃ : ℝ) :
    ∀ p : GPoly, HasDerivAt (fun s ↦ gEvalR s t₁ t₂ t₃ p) (gEvalR x t₁ t₂ t₃ (gDerivG p)) x
  | [] => by simpa [gDerivG, gEvalR] using hasDerivAt_const x (0 : ℝ)
  | (g, s) :: xs => by
    have hterm := (hasDerivAt_pow g x).mul_const (spEvalR 1 t₁ t₂ t₃ s)
    have hfn : (fun t ↦ gEvalR t t₁ t₂ t₃ ((g, s) :: xs)) =
        fun t ↦ t ^ g * spEvalR 1 t₁ t₂ t₃ s + gEvalR t t₁ t₂ t₃ xs := rfl
    rw [hfn]
    refine (hterm.add (hasDerivAt_gEvalR_g x t₁ t₂ t₃ xs)).congr_deriv ?_
    dsimp only [gDerivG, List.filterMap_cons]
    split_ifs with hg
    · simp only [hg, Nat.cast_zero, zero_mul, zero_add]
    · cases hs : SPoly.scale (g : ℤ) s
      · have h0 := (spEvalR_scale 1 t₁ t₂ t₃ (g : ℤ) s).symm
        rw [hs, spEvalR_nil, Int.cast_natCast, mul_eq_zero, Nat.cast_eq_zero] at h0
        simp [h0.resolve_left hg]
      · simp only [gEvalR, ← hs, spEvalR_scale, Int.cast_natCast]; ring

private def spToGPoly : SPoly → GPoly
  | [] => []
  | (m, c) :: xs =>
    if c = 0 then spToGPoly xs else gAdd [(m.g, [(⟨0, m.t, m.p₁, m.p₂⟩, c)])] (spToGPoly xs)

private lemma gEvalR_spToGPoly (x t₁ t₂ t₃ : ℝ) :
    ∀ p : SPoly, gEvalR x t₁ t₂ t₃ (spToGPoly p) = spEvalR x t₁ t₂ t₃ p
  | [] => by simp [spToGPoly, gEvalR, spEvalR_nil]
  | (m, c) :: xs => by
    dsimp only [spToGPoly]; split_ifs with hc
    · rw [gEvalR_spToGPoly x t₁ t₂ t₃ xs, spEvalR_cons, hc]; simp
    · rw [gEvalR_gAdd, gEvalR_spToGPoly x t₁ t₂ t₃ xs, gEvalR, gEvalR, add_zero,
        spEvalR_cons, spEvalR_nil, add_zero, spEvalR_cons]
      simp only [pow_zero, one_mul]; ring

private lemma gEvalR_eq_of_sub_eq_nil {p q : GPoly} (h : gSub p q = []) (x t₁ t₂ t₃ : ℝ) :
    gEvalR x t₁ t₂ t₃ p = gEvalR x t₁ t₂ t₃ q := by
  apply sub_eq_zero.mp
  rw [← gEvalR_gSub, h, gEvalR]

private def gRatDerivNum (Q P : GPoly) (a b : ℕ) : GPoly :=
  gSub (gMul (gMulX Q) (gDerivG P))
    (gMul (gAdd (gScale (a : ℤ) Q) (gScale (b : ℤ) (gMulX (gDerivG Q)))) P)

private def gRatDerivNumIter (Q P : GPoly) (a b : ℕ) : ℕ → GPoly
  | 0 => P
  | m + 1 => gRatDerivNum Q (gRatDerivNumIter Q P a b m) (a + m) (b + m)

private lemma nat_mul_pow_pred (n : ℕ) (y : ℝ) : (n : ℝ) * y ^ (n - 1) * y = (n : ℝ) * y ^ n := by
  cases n with
  | zero => simp
  | succ k => simp [pow_succ']; ring

private lemma hasDerivAt_gRatTerm (Q P : GPoly) (c : ℤ) (a b : ℕ) (t₁ t₂ t₃ : ℝ) {x : ℝ}
    (hx : x ≠ 0) (hQ : gEvalR x t₁ t₂ t₃ Q ≠ 0) (hc : c ≠ 0) :
    HasDerivAt
      (fun t ↦ gEvalR t t₁ t₂ t₃ P / ((c : ℝ) * t ^ a * gEvalR t t₁ t₂ t₃ Q ^ b))
      (gEvalR x t₁ t₂ t₃ (gRatDerivNum Q P a b) /
        ((c : ℝ) * x ^ (a + 1) * gEvalR x t₁ t₂ t₃ Q ^ (b + 1))) x := by
  have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hP := hasDerivAt_gEvalR_g x t₁ t₂ t₃ P
  have hQ_d := hasDerivAt_gEvalR_g x t₁ t₂ t₃ Q
  set q := gEvalR x t₁ t₂ t₃ Q
  set q' := gEvalR x t₁ t₂ t₃ (gDerivG Q)
  set p := gEvalR x t₁ t₂ t₃ P
  set p' := gEvalR x t₁ t₂ t₃ (gDerivG P)
  have hden_d : HasDerivAt (fun t ↦ (c : ℝ) * t ^ a * gEvalR t t₁ t₂ t₃ Q ^ b)
      ((c : ℝ) * ((a : ℝ) * x ^ (a - 1) * q ^ b + x ^ a * ((b : ℝ) * q ^ (b - 1) * q'))) x := by
    refine (((hasDerivAt_pow a x).const_mul (c : ℝ)).fun_mul (hQ_d.fun_pow b)).congr_deriv ?_
    dsimp only [q, q']; ring
  have hden_nz : (c : ℝ) * x ^ a * q ^ b ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc' (pow_ne_zero a hx)) (pow_ne_zero b hQ)
  have hden2_nz : (c : ℝ) * x ^ (a + 1) * q ^ (b + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc' (pow_ne_zero (a + 1) hx)) (pow_ne_zero (b + 1) hQ)
  refine (hP.fun_div hden_d hden_nz).congr_deriv ?_
  simp only [gRatDerivNum, gEvalR_gSub, gEvalR_gMul, gEvalR_gAdd, gEvalR_gScale, gEvalR_gMulX]
  change (p' * ((c : ℝ) * x ^ a * q ^ b) -
      p * ((c : ℝ) * ((a : ℝ) * x ^ (a - 1) * q ^ b + x ^ a * ((b : ℝ) * q ^ (b - 1) * q')))) /
      ((c : ℝ) * x ^ a * q ^ b) ^ 2 =
    (x * q * p' - ((a : ℝ) * q + (b : ℝ) * (x * q')) * p) / ((c : ℝ) * x ^ (a + 1) * q ^ (b + 1))
  rw [div_eq_div_iff (pow_ne_zero 2 hden_nz) hden2_nz]
  have ha := nat_mul_pow_pred a x
  have hb := nat_mul_pow_pred b q
  have hden_mul : (c : ℝ) * ((a : ℝ) * x ^ (a - 1) * q ^ b +
      x ^ a * ((b : ℝ) * q ^ (b - 1) * q')) * (x * q) =
      (c : ℝ) * x ^ a * q ^ b * ((a : ℝ) * q + (b : ℝ) * (x * q')) := by
    linear_combination (c : ℝ) * q * q ^ b * ha + (c : ℝ) * x ^ a * x * q' * hb
  rw [pow_succ x a, pow_succ q b]
  linear_combination -p * ((c : ℝ) * x ^ a * q ^ b) * hden_mul

private lemma iteratedDeriv_gRatTerm (R : ℝ) (f : ℝ → ℝ) (Q P : GPoly) (c : ℤ) (a b : ℕ)
    (t₁ t₂ t₃ : ℝ) (hR : 0 ≤ R) (hc : c ≠ 0)
    (hQ : ∀ t : ℝ, R < t → gEvalR t t₁ t₂ t₃ Q ≠ 0)
    (hf : Set.EqOn f
      (fun t ↦ gEvalR t t₁ t₂ t₃ P / ((c : ℝ) * t ^ a * gEvalR t t₁ t₂ t₃ Q ^ b))
      (Set.Ioi R)) :
    ∀ (m : ℕ) {x : ℝ}, R < x →
      iteratedDeriv m f x =
        gEvalR x t₁ t₂ t₃ (gRatDerivNumIter Q P a b m) /
          ((c : ℝ) * x ^ (a + m) * gEvalR x t₁ t₂ t₃ Q ^ (b + m))
  | 0, x, hx => by simpa [gRatDerivNumIter] using hf hx
  | m + 1, x, hx => by
    have hev : iteratedDeriv m f =ᶠ[𝓝 x]
        fun t ↦ gEvalR t t₁ t₂ t₃ (gRatDerivNumIter Q P a b m) /
          ((c : ℝ) * t ^ (a + m) * gEvalR t t₁ t₂ t₃ Q ^ (b + m)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact iteratedDeriv_gRatTerm R f Q P c a b t₁ t₂ t₃ hR hc hQ hf m ht
    have hd := hasDerivAt_gRatTerm Q (gRatDerivNumIter Q P a b m) c (a + m) (b + m) t₁ t₂ t₃
      (lt_of_le_of_lt hR hx).ne' (hQ x hx) hc
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]; rfl

private lemma hasDerivAt_div_sq {P Q : ℝ → ℝ} {P' Q' c t : ℝ} (hc : c ≠ 0)
    (hQt : Q t ≠ 0) (hP : HasDerivAt P P' t) (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s ↦ P s / (c * Q s ^ 2))
      ((P' * Q t - 2 * P t * Q') / (c * Q t ^ 3)) t := by
  refine (hP.fun_div ((hQ.fun_pow 2).const_mul c) (mul_ne_zero hc (pow_ne_zero 2 hQt))).congr_deriv
    ?_
  field_simp [hc, hQt]; ring

/-! ### 2. Explicit `rightAntideriv (kdvMaster 1 (V₆ t₃ t₄ t₅))` -/

private def a₆SP : SPoly :=
  [(⟨1, 4, 1, 0⟩, 84854809873612800), (⟨3, 5, 0, 0⟩, 2227438759182336000),
   (⟨5, 2, 2, 0⟩, 27274760316518400), (⟨5, 3, 0, 1⟩, -45457933860864000),
   (⟨7, 3, 1, 0⟩, -795513842565120000), (⟨9, 0, 3, 0⟩, -17533774489190400),
   (⟨9, 1, 1, 1⟩, 14611478740992000), (⟨9, 4, 0, 0⟩, -4437475653058560000),
   (⟨11, 1, 2, 0⟩, -127850438983680000), (⟨11, 2, 0, 1⟩, 85233625989120000),
   (⟨13, 2, 1, 0⟩, -55934567055360000), (⟨15, 3, 0, 0⟩, 293656477040640000),
   (⟨17, 0, 2, 0⟩, -11985978654720000), (⟨17, 1, 0, 1⟩, 4994157772800000),
   (⟨19, 1, 1, 0⟩, -59430477496320000), (⟨21, 2, 0, 0⟩, -63090258739200000),
   (⟨25, 0, 1, 0⟩, -2048385024000000), (⟨27, 1, 0, 0⟩, -5377010688000000)]

/-- Exact degree-27 polynomial numerator `A₆(t₃, t₄, t₅, x)` such that
`\partial_x^{-1}(\tau_1(V₆)) = A₆ / \theta₆^2`. -/
noncomputable def A₆ (t₃ t₄ t₅ x : ℝ) : ℝ :=
  1296540 * t₃ ^ 5 * x ^ 3 + 49392 * t₃ ^ 4 * t₄ * x -
    (82654425 / 32 : ℝ) * t₃ ^ 4 * x ^ 9 - 463050 * t₃ ^ 3 * t₄ * x ^ 7 -
    26460 * t₃ ^ 3 * t₅ * x ^ 5 + (43758225 / 256 : ℝ) * t₃ ^ 3 * x ^ 15 +
    15876 * t₃ ^ 2 * t₄ ^ 2 * x ^ 5 - (2083725 / 64 : ℝ) * t₃ ^ 2 * t₄ * x ^ 13 +
    (99225 / 2 : ℝ) * t₃ ^ 2 * t₅ * x ^ 11 - (2406702375 / 65536 : ℝ) * t₃ ^ 2 * x ^ 21 -
    (297675 / 4 : ℝ) * t₃ * t₄ ^ 2 * x ^ 11 + 8505 * t₃ * t₄ * t₅ * x ^ 9 -
    (35423325 / 1024 : ℝ) * t₃ * t₄ * x ^ 19 + (1488375 / 512 : ℝ) * t₃ * t₅ * x ^ 17 -
    (3281866875 / 1048576 : ℝ) * t₃ * x ^ 27 - 10206 * t₄ ^ 3 * x ^ 9 -
    (893025 / 128 : ℝ) * t₄ ^ 2 * x ^ 17 - (156279375 / 131072 : ℝ) * t₄ * x ^ 25

theorem A₆_def (t₃ t₄ t₅ : ℝ) :
    A₆ t₃ t₄ t₅ = fun x ↦
      1296540 * t₃ ^ 5 * x ^ 3 + 49392 * t₃ ^ 4 * t₄ * x -
        (82654425 / 32 : ℝ) * t₃ ^ 4 * x ^ 9 - 463050 * t₃ ^ 3 * t₄ * x ^ 7 -
        26460 * t₃ ^ 3 * t₅ * x ^ 5 + (43758225 / 256 : ℝ) * t₃ ^ 3 * x ^ 15 +
        15876 * t₃ ^ 2 * t₄ ^ 2 * x ^ 5 - (2083725 / 64 : ℝ) * t₃ ^ 2 * t₄ * x ^ 13 +
        (99225 / 2 : ℝ) * t₃ ^ 2 * t₅ * x ^ 11 - (2406702375 / 65536 : ℝ) * t₃ ^ 2 * x ^ 21 -
        (297675 / 4 : ℝ) * t₃ * t₄ ^ 2 * x ^ 11 + 8505 * t₃ * t₄ * t₅ * x ^ 9 -
        (35423325 / 1024 : ℝ) * t₃ * t₄ * x ^ 19 + (1488375 / 512 : ℝ) * t₃ * t₅ * x ^ 17 -
        (3281866875 / 1048576 : ℝ) * t₃ * x ^ 27 - 10206 * t₄ ^ 3 * x ^ 9 -
        (893025 / 128 : ℝ) * t₄ ^ 2 * x ^ 17 - (156279375 / 131072 : ℝ) * t₄ * x ^ 25 := by
  ext x; simp [A₆]

@[simp]
theorem A₆_apply (t₃ t₄ t₅ x : ℝ) :
    A₆ t₃ t₄ t₅ x =
      1296540 * t₃ ^ 5 * x ^ 3 + 49392 * t₃ ^ 4 * t₄ * x -
        (82654425 / 32 : ℝ) * t₃ ^ 4 * x ^ 9 - 463050 * t₃ ^ 3 * t₄ * x ^ 7 -
        26460 * t₃ ^ 3 * t₅ * x ^ 5 + (43758225 / 256 : ℝ) * t₃ ^ 3 * x ^ 15 +
        15876 * t₃ ^ 2 * t₄ ^ 2 * x ^ 5 - (2083725 / 64 : ℝ) * t₃ ^ 2 * t₄ * x ^ 13 +
        (99225 / 2 : ℝ) * t₃ ^ 2 * t₅ * x ^ 11 - (2406702375 / 65536 : ℝ) * t₃ ^ 2 * x ^ 21 -
        (297675 / 4 : ℝ) * t₃ * t₄ ^ 2 * x ^ 11 + 8505 * t₃ * t₄ * t₅ * x ^ 9 -
        (35423325 / 1024 : ℝ) * t₃ * t₄ * x ^ 19 + (1488375 / 512 : ℝ) * t₃ * t₅ * x ^ 17 -
        (3281866875 / 1048576 : ℝ) * t₃ * x ^ 27 - 10206 * t₄ ^ 3 * x ^ 9 -
        (893025 / 128 : ℝ) * t₄ ^ 2 * x ^ 17 - (156279375 / 131072 : ℝ) * t₄ * x ^ 25 := by
  simp [A₆]

private lemma spEvalR_a₆ (t₃ t₄ t₅ x : ℝ) :
    spEvalR x t₃ t₄ t₅ a₆SP = 1310720 ^ 2 * A₆ t₃ t₄ t₅ x := by
  simp only [a₆SP, spEvalR_cons, spEvalR_nil, A₆_apply]; ring

/-- Closed-form right-normalized antiderivative `\partial_x^{-1}(\tau_1(V₆)) = A₆ / \theta₆^2`. -/
noncomputable def invD_tau1_V₆ (t₃ t₄ t₅ x : ℝ) : ℝ :=
  A₆ t₃ t₄ t₅ x / theta₆ t₃ t₄ t₅ x ^ 2

theorem invD_tau1_V₆_def (t₃ t₄ t₅ : ℝ) :
    invD_tau1_V₆ t₃ t₄ t₅ = fun x ↦ A₆ t₃ t₄ t₅ x / theta₆ t₃ t₄ t₅ x ^ 2 := by
  ext x; simp [invD_tau1_V₆]

@[simp]
theorem invD_tau1_V₆_apply (t₃ t₄ t₅ x : ℝ) :
    invD_tau1_V₆ t₃ t₄ t₅ x = A₆ t₃ t₄ t₅ x / theta₆ t₃ t₄ t₅ x ^ 2 := by
  simp [invD_tau1_V₆]

private def gRightAntiEven (Q : SPoly) : GPoly :=
  let q := spToGPoly Q
  gSub q (gScale 8 (gMulX (gDerivG q)))

private def gRightAntiOdd (Q : SPoly) : GPoly :=
  let q := spToGPoly Q
  gSub (gScale (-3) q) (gScale 8 (gMulX (gDerivG q)))

private lemma gEvalR_gRightAntiEven {t₁ t₂ t₃ x : ℝ} (c : ℝ) (hc : c ≠ 0) (Q : SPoly)
    (F F' : ℝ → ℝ) (hder : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hQ_eq : ∀ t : ℝ, spEvalR t t₁ t₂ t₃ Q = c * F t) (hx0 : x ≠ 0) (hFx : F x ≠ 0) :
    1 / (4 * x) - 2 * F' x / F x =
      gEvalR x t₁ t₂ t₃ (gRightAntiEven Q) / (4 * x * gEvalR x t₁ t₂ t₃ (spToGPoly Q)) := by
  have hd : gEvalR x t₁ t₂ t₃ (gDerivG (spToGPoly Q)) = c * F' x :=
    (hasDerivAt_gEvalR_g x t₁ t₂ t₃ (spToGPoly Q)).unique
      (((hder x).const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; rw [gEvalR_spToGPoly, hQ_eq s]))
  simp only [gRightAntiEven, gEvalR_gSub, gEvalR_gScale, gEvalR_gMulX, hd, gEvalR_spToGPoly,
    hQ_eq x]
  field_simp [hx0, hc, hFx]; ring

private lemma gEvalR_gRightAntiOdd {t₁ t₂ t₃ x : ℝ} (c : ℝ) (hc : c ≠ 0) (Q : SPoly)
    (F F' : ℝ → ℝ) (hder : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hQ_eq : ∀ t : ℝ, spEvalR t t₁ t₂ t₃ Q = c * F t) (hx0 : x ≠ 0) (hFx : F x ≠ 0) :
    -3 / (4 * x) - 2 * F' x / F x =
      gEvalR x t₁ t₂ t₃ (gRightAntiOdd Q) / (4 * x * gEvalR x t₁ t₂ t₃ (spToGPoly Q)) := by
  have hd : gEvalR x t₁ t₂ t₃ (gDerivG (spToGPoly Q)) = c * F' x :=
    (hasDerivAt_gEvalR_g x t₁ t₂ t₃ (spToGPoly Q)).unique
      (((hder x).const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; rw [gEvalR_spToGPoly, hQ_eq s]))
  simp only [gRightAntiOdd, gEvalR_gSub, gEvalR_gScale, gEvalR_gMulX, hd, gEvalR_spToGPoly,
    hQ_eq x]
  field_simp [hx0, hc, hFx]; ring

private def kdvMaster1Num (Q P R : GPoly) : GPoly :=
  let P₁ := gRatDerivNum Q P 2 2
  let P₂ := gRatDerivNum Q P₁ 3 3
  let P₃ := gRatDerivNum Q P₂ 4 4
  let head := gAdd (gScale (-2) P₃) (gScale 3 (gMul P P₁))
  let tail := gAdd (gScale (-8) P₂) (gAdd (gMul P₁ R) (gScale 4 (gMul P P)))
  gAdd head (gMul Q tail)

private lemma kdvMaster_one_gRat {R₀ x t₁ t₂ t₃ : ℝ} {V : ℝ → ℝ} (Q P R : GPoly)
    (hR : 0 ≤ R₀) (hx : R₀ < x) (hV : SmoothRightDecay R₀ V)
    (hQ : ∀ t : ℝ, R₀ < t → gEvalR t t₁ t₂ t₃ Q ≠ 0)
    (hEq : Set.EqOn V
      (fun t ↦ gEvalR t t₁ t₂ t₃ P / (4 * t ^ 2 * gEvalR t t₁ t₂ t₃ Q ^ 2)) (Set.Ioi R₀))
    (hAD : rightAntideriv V x = gEvalR x t₁ t₂ t₃ R / (4 * x * gEvalR x t₁ t₂ t₃ Q)) :
    kdvMaster 1 V x =
      gEvalR x t₁ t₂ t₃ (kdvMaster1Num Q P R) / (16 * x ^ 4 * gEvalR x t₁ t₂ t₃ Q ^ 5) := by
  have hx0 : 0 < x := lt_of_le_of_lt hR hx
  have hqx : gEvalR x t₁ t₂ t₃ Q ≠ 0 := hQ x hx
  have h1 := iteratedDeriv_gRatTerm R₀ V Q P 4 2 2 t₁ t₂ t₃ hR (by norm_num) hQ hEq 1 hx
  have h2 := iteratedDeriv_gRatTerm R₀ V Q P 4 2 2 t₁ t₂ t₃ hR (by norm_num) hQ hEq 2 hx
  have h3 := iteratedDeriv_gRatTerm R₀ V Q P 4 2 2 t₁ t₂ t₃ hR (by norm_num) hQ hEq 3 hx
  dsimp only [gRatDerivNumIter] at h1 h2 h3
  rw [kdvMaster_one_eq hV hx, ← iteratedDeriv_one (f := V), hEq hx, h1, h2, h3, hAD]
  simp only [kdvMaster1Num, gEvalR_gAdd, gEvalR_gScale, gEvalR_gMul]
  field_simp [hx0.ne', hqx]; ring

private lemma invD_tau1_V₆_eq_gRat (t₃ t₄ t₅ x : ℝ) :
    invD_tau1_V₆ t₃ t₄ t₅ x =
      gEvalR x t₃ t₄ t₅ (spToGPoly a₆SP) / gEvalR x t₃ t₄ t₅ (spToGPoly q₆SP) ^ 2 := by
  simp only [invD_tau1_V₆_apply, gEvalR_spToGPoly, spEvalR_a₆, spEvalR_q₆, mul_pow]
  have hnz : (1310720 : ℝ) ^ 2 ≠ 0 := by norm_num
  field_simp [hnz]

private lemma rightAntideriv_V₆_gRat (t₃ t₄ t₅ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₆ t₃ t₄ t₅ t ≠ 0) (hx : R < x) :
    rightAntideriv (V₆ t₃ t₄ t₅) x =
      gEvalR x t₃ t₄ t₅ (gRightAntiEven q₆SP) / (4 * x * gEvalR x t₃ t₄ t₅ (spToGPoly q₆SP)) := by
  rw [rightAntideriv_V₆ t₃ t₄ t₅ hR hθ hx]
  exact gEvalR_gRightAntiEven 1310720 (by norm_num) q₆SP (theta₆ t₃ t₄ t₅) _
    (hasDerivAt_theta₆ t₃ t₄ t₅) (spEvalR_q₆ t₃ t₄ t₅) (lt_of_le_of_lt hR hx).ne' (hθ x hx)

private lemma q₆_gEval_ne_zero (t₃ t₄ t₅ : ℝ) {R : ℝ} (hθ : ∀ t : ℝ, R < t → theta₆ t₃ t₄ t₅ t ≠ 0)
    (t : ℝ) (ht : R < t) : gEvalR t t₃ t₄ t₅ (spToGPoly q₆SP) ≠ 0 := by
  rw [gEvalR_spToGPoly, spEvalR_q₆]; exact mul_ne_zero (by norm_num) (hθ t ht)

private lemma V₆_eqOn_gRat (t₃ t₄ t₅ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₆ t₃ t₄ t₅ t ≠ 0) :
    Set.EqOn (V₆ t₃ t₄ t₅) (fun t ↦ gEvalR t t₃ t₄ t₅ (spToGPoly p₆SP) /
      (4 * t ^ 2 * gEvalR t t₃ t₄ t₅ (spToGPoly q₆SP) ^ 2)) (Set.Ioi R) := fun t ht ↦ by
  simp only [gEvalR_spToGPoly]
  exact spEvalR_p₆_V₆ t₃ t₄ t₅ (lt_of_le_of_lt hR ht) (hθ t ht)

private lemma invD_tau1_V₆_deriv_check :
    let q := spToGPoly q₆SP
    let p := spToGPoly p₆SP
    let a := spToGPoly a₆SP
    gSub (gMul [(4, [(⟨0, 0, 0, 0⟩, 16)])]
        (gMul (gMul q q) (gSub (gMul (gDerivG a) q) (gScale 2 (gMul a (gDerivG q))))))
      (kdvMaster1Num q p (gRightAntiEven q₆SP)) = [] := by
  rfl

/-- `invD_tau1_V₆` differentiates to `kdvMaster 1 (V₆ t₃ t₄ t₅)` on `(R, +∞)`. -/
theorem hasDerivAt_invD_tau1_V₆ (t₃ t₄ t₅ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₆ t₃ t₄ t₅ t ≠ 0) (hx : R < x) :
    HasDerivAt (invD_tau1_V₆ t₃ t₄ t₅) (kdvMaster 1 (V₆ t₃ t₄ t₅) x) x := by
  have hx0 : 0 < x := lt_of_le_of_lt hR hx
  have hq := q₆_gEval_ne_zero t₃ t₄ t₅ hθ
  have hkdv := kdvMaster_one_gRat (spToGPoly q₆SP) (spToGPoly p₆SP) (gRightAntiEven q₆SP) hR hx
    (smoothRightDecay_V₆ t₃ t₄ t₅ hR hθ) hq (V₆_eqOn_gRat t₃ t₄ t₅ hR hθ)
    (rightAntideriv_V₆_gRat t₃ t₄ t₅ hR hθ hx)
  have hfn : invD_tau1_V₆ t₃ t₄ t₅ = fun s ↦ gEvalR s t₃ t₄ t₅ (spToGPoly a₆SP) /
      (1 * gEvalR s t₃ t₄ t₅ (spToGPoly q₆SP) ^ 2) := by
    ext s; rw [invD_tau1_V₆_eq_gRat, one_mul]
  have hdiv : HasDerivAt (invD_tau1_V₆ t₃ t₄ t₅)
      ((gEvalR x t₃ t₄ t₅ (gDerivG (spToGPoly a₆SP)) * gEvalR x t₃ t₄ t₅ (spToGPoly q₆SP) -
          2 * gEvalR x t₃ t₄ t₅ (spToGPoly a₆SP) *
            gEvalR x t₃ t₄ t₅ (gDerivG (spToGPoly q₆SP))) /
        (1 * gEvalR x t₃ t₄ t₅ (spToGPoly q₆SP) ^ 3)) x := by
    rw [hfn]
    exact hasDerivAt_div_sq one_ne_zero (hq x hx)
      (hasDerivAt_gEvalR_g x t₃ t₄ t₅ (spToGPoly a₆SP))
      (hasDerivAt_gEvalR_g x t₃ t₄ t₅ (spToGPoly q₆SP))
  refine hdiv.congr_deriv ?_
  rw [hkdv]
  have hid := gEvalR_eq_of_sub_eq_nil invD_tau1_V₆_deriv_check x t₃ t₄ t₅
  simp only [gEvalR_gMul, gEvalR_gSub, gEvalR_gScale] at hid
  have hX4 : gEvalR x t₃ t₄ t₅ [(4, [(⟨0, 0, 0, 0⟩, 16)])] = 16 * x ^ 4 := by
    simp only [gEvalR, spEvalR_cons, spEvalR_nil]; ring
  rw [hX4] at hid
  rw [div_eq_div_iff (mul_ne_zero one_ne_zero (pow_ne_zero 3 (hq x hx)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hx0.ne')) (pow_ne_zero 5 (hq x hx)))]
  linear_combination (gEvalR x t₃ t₄ t₅ (spToGPoly q₆SP)) ^ 3 * hid

/-- `invD_tau1_V₆(t₃, t₄, t₅, x) → 0` as `x → +∞`. -/
theorem tendsto_invD_tau1_V₆_atTop (t₃ t₄ t₅ : ℝ) :
    Tendsto (invD_tau1_V₆ t₃ t₄ t₅) atTop (𝓝 0) := by
  have hfn : invD_tau1_V₆ t₃ t₄ t₅ =
      fun x ↦ (spToPoly t₃ t₄ t₅ a₆SP).eval x / (spToPoly t₃ t₄ t₅ q₆SP ^ 2).eval x := by
    ext x
    rw [invD_tau1_V₆_eq_gRat, gEvalR_spToGPoly, gEvalR_spToGPoly, Polynomial.eval_pow,
      eval_spToPoly, eval_spToPoly]
  rw [hfn]
  obtain ⟨hQ, hd⟩ := spToPoly_q₆_props t₃ t₄ t₅
  have hQ2deg : (spToPoly t₃ t₄ t₅ q₆SP ^ 2).natDegree = 36 := by
    rw [sq, Polynomial.natDegree_mul hQ hQ, hd]
  have hAdeg : (spToPoly t₃ t₄ t₅ a₆SP).natDegree ≤ 27 :=
    (natDegree_spToPoly_le t₃ t₄ t₅ a₆SP).trans (by decide)
  exact tendsto_rat_zero_atTop _ _ (pow_ne_zero 2 hQ) (by omega)

/-- Exact evaluation `\partial_x^{-1}(\tau_1(V₆)) = invD_tau1_V₆` on `(R, +∞)`. -/
theorem rightAntideriv_kdvMaster_one_V₆ (t₃ t₄ t₅ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₆ t₃ t₄ t₅ t ≠ 0) (hx : R < x) :
    rightAntideriv (kdvMaster 1 (V₆ t₃ t₄ t₅)) x = invD_tau1_V₆ t₃ t₄ t₅ x := by
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ hasDerivAt_invD_tau1_V₆ t₃ t₄ t₅ hR hθ (lt_of_lt_of_le hx ht))
    (((smoothRightDecay_V₆ t₃ t₄ t₅ hR hθ).kdvMaster 1).integrableOn_Ioi hx)
    (tendsto_invD_tau1_V₆_atTop t₃ t₄ t₅)
  rw [rightAntideriv_apply, hint]; ring

/-! ### 3. Master Symmetry Evaluations on `V₃`–`V₆` (`main.tex` L778–791) -/

private lemma deriv_param_div_sq {Vparam Pparam Qparam : ℝ → ℝ} {dP dQ t₀ x : ℝ}
    (hx0 : 0 < x) (hq0 : Qparam t₀ ≠ 0)
    (hEq : ∀ s, Qparam s ≠ 0 → Vparam s = Pparam s / (4 * x ^ 2 * Qparam s ^ 2))
    (hP : HasDerivAt Pparam dP t₀) (hQ : HasDerivAt Qparam dQ t₀) :
    deriv Vparam t₀ =
      (dP * Qparam t₀ - 2 * Pparam t₀ * dQ) / (4 * x ^ 2 * Qparam t₀ ^ 3) := by
  have hev : Vparam =ᶠ[𝓝 t₀] fun s ↦ Pparam s / (4 * x ^ 2 * Qparam s ^ 2) := by
    filter_upwards [hQ.continuousAt.eventually_ne hq0] with s hs
    exact hEq s hs
  rw [hev.deriv_eq, (hasDerivAt_div_sq (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0.ne'))
    hq0 hP hQ).deriv]

private lemma kdvMaster_one_V₃_check :
    kdvMaster1Num (spToGPoly q₃SP) (spToGPoly p₃SP) (gRightAntiOdd q₃SP) = [] := by
  rfl

/-- `\tau_1(V₃) = 0` (`main.tex` L778). -/
theorem kdvMaster_one_V₃ (t₂ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₃ t₂ t ≠ 0) (hx : R < x) :
    kdvMaster 1 (V₃ t₂) x = 0 := by
  have hx0 : 0 < x := lt_of_le_of_lt hR hx
  have hq : ∀ t : ℝ, R < t → gEvalR t t₂ 0 0 (spToGPoly q₃SP) ≠ 0 := fun t ht ↦ by
    rw [gEvalR_spToGPoly]; exact (theta₃_ne_zero_iff_sp t₂ (lt_of_le_of_lt hR ht)).mp (hθ t ht)
  have hEq : Set.EqOn (V₃ t₂) (fun t ↦ gEvalR t t₂ 0 0 (spToGPoly p₃SP) /
      (4 * t ^ 2 * gEvalR t t₂ 0 0 (spToGPoly q₃SP) ^ 2)) (Set.Ioi R) := fun t ht ↦ by
    simp only [gEvalR_spToGPoly]
    exact spEvalR_p₃_V₃ t₂ (lt_of_le_of_lt hR ht) (hθ t ht)
  have hAD : rightAntideriv (V₃ t₂) x =
      gEvalR x t₂ 0 0 (gRightAntiOdd q₃SP) / (4 * x * gEvalR x t₂ 0 0 (spToGPoly q₃SP)) := by
    have hred : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx0).mp (hθ x hx)
    rw [rightAntideriv_V₃ t₂ hR hθ hx, show -3 / (4 * x) - 6 * x ^ 3 / redTheta₃ t₂ x =
      -3 / (4 * x) - 2 * (3 * x ^ 3) / redTheta₃ t₂ x by ring]
    exact gEvalR_gRightAntiOdd 4 (by norm_num) q₃SP (redTheta₃ t₂) (fun t ↦ 3 * t ^ 3)
      (hasDerivAt_redTheta₃ t₂) (spEvalR_q₃ t₂) hx0.ne' hred
  rw [kdvMaster_one_gRat (spToGPoly q₃SP) (spToGPoly p₃SP) (gRightAntiOdd q₃SP) hR hx
    (smoothRightDecay_V₃ t₂ hR hθ) hq hEq hAD, kdvMaster_one_V₃_check, gEvalR, zero_div]

private lemma kdvMaster_zero_V₃_check :
    let q := spToGPoly q₃SP
    let p := spToGPoly p₃SP
    gSub (gAdd (gRatDerivNum q p 2 2) (gScale 2 (gMul q p)))
      (gScale (-4) (gMul [(0, [(⟨0, 1, 0, 0⟩, 1)])]
        (gSub (gMul (spToGPoly (spDerivT p₃SP)) q)
          (gScale 2 (gMul p (spToGPoly (spDerivT q₃SP))))))) = [] := by
  rfl

/-- `\tau_0(V₃) = -2 t₂ \partial_{t₂} V₃` (`main.tex` L780). -/
theorem kdvMaster_zero_V₃ (t₂ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₃ t₂ t ≠ 0) (hx : R < x) :
    kdvMaster 0 (V₃ t₂) x = -2 * t₂ * deriv (fun s ↦ V₃ s x) t₂ := by
  have hx0 : 0 < x := lt_of_le_of_lt hR hx
  have hq : ∀ t : ℝ, R < t → gEvalR t t₂ 0 0 (spToGPoly q₃SP) ≠ 0 := fun t ht ↦ by
    rw [gEvalR_spToGPoly]; exact (theta₃_ne_zero_iff_sp t₂ (lt_of_le_of_lt hR ht)).mp (hθ t ht)
  have hEq : Set.EqOn (V₃ t₂) (fun t ↦ gEvalR t t₂ 0 0 (spToGPoly p₃SP) /
      (4 * t ^ 2 * gEvalR t t₂ 0 0 (spToGPoly q₃SP) ^ 2)) (Set.Ioi R) := fun t ht ↦ by
    simp only [gEvalR_spToGPoly]
    exact spEvalR_p₃_V₃ t₂ (lt_of_le_of_lt hR ht) (hθ t ht)
  have hV1 := iteratedDeriv_gRatTerm R (V₃ t₂) (spToGPoly q₃SP) (spToGPoly p₃SP) 4 2 2
    t₂ 0 0 hR (by norm_num) hq hEq 1 hx
  rw [iteratedDeriv_one] at hV1
  have hqx : spEvalR x t₂ 0 0 q₃SP ≠ 0 := by simpa only [gEvalR_spToGPoly] using hq x hx
  have hder := deriv_param_div_sq hx0 hqx
    (fun s hs ↦ spEvalR_p₃_V₃ s hx0 ((theta₃_ne_zero_iff_sp s hx0).mpr hs))
    (hasDerivAt_spEvalR_t x t₂ 0 0 p₃SP) (hasDerivAt_spEvalR_t x t₂ 0 0 q₃SP)
  rw [kdvMaster_zero_eq, hV1, hEq hx, hder]
  have hid := gEvalR_eq_of_sub_eq_nil kdvMaster_zero_V₃_check x t₂ 0 0
  simp only [gEvalR_gAdd, gEvalR_gScale, gEvalR_gMul, gEvalR_gSub, gEvalR_spToGPoly] at hid
  have hT : gEvalR x t₂ 0 0 [(0, [(⟨0, 1, 0, 0⟩, 1)])] = t₂ := by
    simp only [gEvalR, spEvalR_cons, spEvalR_nil]; ring
  rw [hT] at hid
  rw [show gRatDerivNumIter (spToGPoly q₃SP) (spToGPoly p₃SP) 2 2 1 =
      gRatDerivNum (spToGPoly q₃SP) (spToGPoly p₃SP) 2 2 from rfl]
  simp only [gEvalR_spToGPoly]
  have hP₁ : gEvalR x t₂ 0 0 (gRatDerivNum (spToGPoly q₃SP) (spToGPoly p₃SP) 2 2) =
      -4 * t₂ * (spEvalR x t₂ 0 0 (spDerivT p₃SP) * spEvalR x t₂ 0 0 q₃SP -
        2 * spEvalR x t₂ 0 0 p₃SP * spEvalR x t₂ 0 0 (spDerivT q₃SP)) -
      2 * spEvalR x t₂ 0 0 q₃SP * spEvalR x t₂ 0 0 p₃SP := by linear_combination hid
  rw [hP₁]
  field_simp [hx0.ne', hqx]; ring

private lemma kdvMaster_one_V₄_check :
    let q := spToGPoly q₄SP
    let p := spToGPoly p₄SP
    gSub (kdvMaster1Num q p (gRightAntiEven q₄SP))
      (gMul [(2, [(⟨0, 1, 0, 0⟩, -480)])]
        (gMul (gMul q q)
          (gSub (gMul (spToGPoly (spDerivP1 p₄SP)) q)
            (gScale 2 (gMul p (spToGPoly (spDerivP1 q₄SP))))))) = [] := by
  rfl

/-- `\tau_1(V₄) = -120 t₂ \partial_{t₃} V₄` (`main.tex` L786). -/
theorem kdvMaster_one_V₄ (t₂ t₃ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₄ t₂ t₃ t ≠ 0) (hx : R < x) :
    kdvMaster 1 (V₄ t₂ t₃) x = -120 * t₂ * deriv (fun s ↦ V₄ t₂ s x) t₃ := by
  have hx0 : 0 < x := lt_of_le_of_lt hR hx
  have hq : ∀ t : ℝ, R < t → gEvalR t t₂ t₃ 0 (spToGPoly q₄SP) ≠ 0 := fun t ht ↦ by
    rw [gEvalR_spToGPoly]; exact (theta₄_ne_zero_iff_sp t₂ t₃ (lt_of_le_of_lt hR ht)).mp (hθ t ht)
  have hEq : Set.EqOn (V₄ t₂ t₃) (fun t ↦ gEvalR t t₂ t₃ 0 (spToGPoly p₄SP) /
      (4 * t ^ 2 * gEvalR t t₂ t₃ 0 (spToGPoly q₄SP) ^ 2)) (Set.Ioi R) := fun t ht ↦ by
    simp only [gEvalR_spToGPoly]
    exact spEvalR_p₄_V₄ t₂ t₃ (lt_of_le_of_lt hR ht) (hθ t ht)
  have hAD : rightAntideriv (V₄ t₂ t₃) x =
      gEvalR x t₂ t₃ 0 (gRightAntiEven q₄SP) / (4 * x * gEvalR x t₂ t₃ 0 (spToGPoly q₄SP)) := by
    rw [rightAntideriv_V₄ t₂ t₃ hR hθ hx]
    exact gEvalR_gRightAntiEven 32 (by norm_num) q₄SP (theta₄ t₂ t₃) _
      (hasDerivAt_theta₄ t₂ t₃) (spEvalR_q₄ t₂ t₃) hx0.ne' (hθ x hx)
  have hkdv := kdvMaster_one_gRat (spToGPoly q₄SP) (spToGPoly p₄SP) (gRightAntiEven q₄SP) hR hx
    (smoothRightDecay_V₄ t₂ t₃ hR hθ) hq hEq hAD
  have hqx : spEvalR x t₂ t₃ 0 q₄SP ≠ 0 := by simpa only [gEvalR_spToGPoly] using hq x hx
  have hder := deriv_param_div_sq hx0 hqx
    (fun s hs ↦ spEvalR_p₄_V₄ t₂ s hx0 ((theta₄_ne_zero_iff_sp t₂ s hx0).mpr hs))
    (hasDerivAt_spEvalR_p1 x t₂ t₃ 0 p₄SP) (hasDerivAt_spEvalR_p1 x t₂ t₃ 0 q₄SP)
  rw [hkdv, hder]
  have hid := gEvalR_eq_of_sub_eq_nil kdvMaster_one_V₄_check x t₂ t₃ 0
  simp only [gEvalR_gMul, gEvalR_gSub, gEvalR_gScale, gEvalR_spToGPoly] at hid
  have hM : gEvalR x t₂ t₃ 0 [(2, [(⟨0, 1, 0, 0⟩, -480)])] = -480 * x ^ 2 * t₂ := by
    simp only [gEvalR, spEvalR_cons, spEvalR_nil]; ring
  rw [hM] at hid
  simp only [gEvalR_spToGPoly]
  rw [mul_div_assoc', div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hx0.ne')) (pow_ne_zero 5 hqx))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0.ne')) (pow_ne_zero 3 hqx)), hid]
  ring

private lemma kdvMaster_one_V₅_check :
    let q := spToGPoly q₅SP
    let p := spToGPoly p₅SP
    gSub (kdvMaster1Num q p (gRightAntiOdd q₅SP))
      (gMul [(2, [(⟨0, 1, 0, 0⟩, -1680)])]
        (gMul (gMul q q)
          (gSub (gMul (spToGPoly (spDerivP1 p₅SP)) q)
            (gScale 2 (gMul p (spToGPoly (spDerivP1 q₅SP))))))) = [] := by
  rfl

/-- `\tau_1(V₅) = -420 t₃ \partial_{t₄} V₅` (`main.tex` L788). -/
theorem kdvMaster_one_V₅ (t₃ t₄ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₅ t₃ t₄ t ≠ 0) (hx : R < x) :
    kdvMaster 1 (V₅ t₃ t₄) x = -420 * t₃ * deriv (fun s ↦ V₅ t₃ s x) t₄ := by
  have hx0 : 0 < x := lt_of_le_of_lt hR hx
  have hq : ∀ t : ℝ, R < t → gEvalR t t₃ t₄ 0 (spToGPoly q₅SP) ≠ 0 := fun t ht ↦ by
    rw [gEvalR_spToGPoly]; exact (theta₅_ne_zero_iff_sp t₃ t₄ (lt_of_le_of_lt hR ht)).mp (hθ t ht)
  have hEq : Set.EqOn (V₅ t₃ t₄) (fun t ↦ gEvalR t t₃ t₄ 0 (spToGPoly p₅SP) /
      (4 * t ^ 2 * gEvalR t t₃ t₄ 0 (spToGPoly q₅SP) ^ 2)) (Set.Ioi R) := fun t ht ↦ by
    simp only [gEvalR_spToGPoly]
    exact spEvalR_p₅_V₅ t₃ t₄ (lt_of_le_of_lt hR ht) (hθ t ht)
  have hAD : rightAntideriv (V₅ t₃ t₄) x =
      gEvalR x t₃ t₄ 0 (gRightAntiOdd q₅SP) / (4 * x * gEvalR x t₃ t₄ 0 (spToGPoly q₅SP)) := by
    have hred : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx0).mp (hθ x hx)
    rw [rightAntideriv_V₅ t₃ t₄ hR hθ hx]
    exact gEvalR_gRightAntiOdd 6144 (by norm_num) q₅SP (redTheta₅ t₃ t₄) _
      (hasDerivAt_redTheta₅ t₃ t₄) (spEvalR_q₅ t₃ t₄) hx0.ne' hred
  have hkdv := kdvMaster_one_gRat (spToGPoly q₅SP) (spToGPoly p₅SP) (gRightAntiOdd q₅SP) hR hx
    (smoothRightDecay_V₅ t₃ t₄ hR hθ) hq hEq hAD
  have hqx : spEvalR x t₃ t₄ 0 q₅SP ≠ 0 := by simpa only [gEvalR_spToGPoly] using hq x hx
  have hder := deriv_param_div_sq hx0 hqx
    (fun s hs ↦ spEvalR_p₅_V₅ t₃ s hx0 ((theta₅_ne_zero_iff_sp t₃ s hx0).mpr hs))
    (hasDerivAt_spEvalR_p1 x t₃ t₄ 0 p₅SP) (hasDerivAt_spEvalR_p1 x t₃ t₄ 0 q₅SP)
  rw [hkdv, hder]
  have hid := gEvalR_eq_of_sub_eq_nil kdvMaster_one_V₅_check x t₃ t₄ 0
  simp only [gEvalR_gMul, gEvalR_gSub, gEvalR_gScale, gEvalR_spToGPoly] at hid
  have hM : gEvalR x t₃ t₄ 0 [(2, [(⟨0, 1, 0, 0⟩, -1680)])] = -1680 * x ^ 2 * t₃ := by
    simp only [gEvalR, spEvalR_cons, spEvalR_nil]; ring
  rw [hM] at hid
  simp only [gEvalR_spToGPoly]
  rw [mul_div_assoc', div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hx0.ne')) (pow_ne_zero 5 hqx))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0.ne')) (pow_ne_zero 3 hqx)), hid]
  ring

private def kdvMaster2NextNum (Q P A : GPoly) : GPoly :=
  let P₁ := gRatDerivNum Q P 2 2
  let B₀ := gSub (gMul (gDerivG A) Q) (gScale 2 (gMul A (gDerivG Q)))
  let B₁ := gRatDerivNum Q B₀ 0 3
  let B₂ := gRatDerivNum Q B₁ 1 4
  gAdd (gMul [(1, [(⟨0, 0, 0, 0⟩, 2)])] (gSub (gMul P B₀) B₂)) (gMul P₁ A)

private lemma kdvMaster_two_gRat_next {R₀ x t₁ t₂ t₃ : ℝ} {V : ℝ → ℝ} (Q P A : GPoly)
    (hR : 0 ≤ R₀) (hx : R₀ < x) (_hV : SmoothRightDecay R₀ V)
    (hQ : ∀ t : ℝ, R₀ < t → gEvalR t t₁ t₂ t₃ Q ≠ 0)
    (hEq : Set.EqOn V
      (fun t ↦ gEvalR t t₁ t₂ t₃ P / (4 * t ^ 2 * gEvalR t t₁ t₂ t₃ Q ^ 2)) (Set.Ioi R₀))
    (hAD1 : rightAntideriv (kdvMaster 1 V) x = gEvalR x t₁ t₂ t₃ A / gEvalR x t₁ t₂ t₃ Q ^ 2)
    (hKdv1 : Set.EqOn (kdvMaster 1 V)
      (fun t ↦ gEvalR t t₁ t₂ t₃ (gSub (gMul (gDerivG A) Q) (gScale 2 (gMul A (gDerivG Q)))) /
        (1 * t ^ 0 * gEvalR t t₁ t₂ t₃ Q ^ 3)) (Set.Ioi R₀)) :
    kdvMaster 2 V x =
      gEvalR x t₁ t₂ t₃ (kdvMaster2NextNum Q P A) / (2 * x ^ 3 * gEvalR x t₁ t₂ t₃ Q ^ 5) := by
  have hx0 : 0 < x := lt_of_le_of_lt hR hx
  have hqx : gEvalR x t₁ t₂ t₃ Q ≠ 0 := hQ x hx
  let B₀ := gSub (gMul (gDerivG A) Q) (gScale 2 (gMul A (gDerivG Q)))
  have hV1 := iteratedDeriv_gRatTerm R₀ V Q P 4 2 2 t₁ t₂ t₃ hR (by norm_num) hQ hEq 1 hx
  have hB2 := iteratedDeriv_gRatTerm R₀ (kdvMaster 1 V) Q B₀ 1 0 3 t₁ t₂ t₃ hR one_ne_zero
    hQ (by simpa only [Int.cast_one] using hKdv1) 2 hx
  dsimp only [gRatDerivNumIter] at hV1 hB2
  rw [kdvMaster_succ 1 V, kdvNext_apply, hB2, hEq hx, hKdv1 hx, ← iteratedDeriv_one (f := V),
    hV1, hAD1]
  have hX1 : gEvalR x t₁ t₂ t₃ [(1, [(⟨0, 0, 0, 0⟩, 2)])] = 2 * x := by
    simp only [gEvalR, spEvalR_cons, spEvalR_nil]; ring
  simp only [kdvMaster2NextNum, B₀, gEvalR_gAdd, gEvalR_gSub, gEvalR_gScale, gEvalR_gMul, hX1]
  field_simp [hx0.ne', hqx]; ring

private lemma kdvMaster_two_V₆_check :
    let q := spToGPoly q₆SP
    let p := spToGPoly p₆SP
    let a := spToGPoly a₆SP
    let q2 := gMul q q
    gSub (kdvMaster2NextNum q p a)
      (gMul [(1, [(⟨0, 1, 0, 0⟩, -52920)])]
        (gMul q2
          (gSub (gMul (spToGPoly (spDerivP2 p₆SP)) q)
            (gScale 2 (gMul p (spToGPoly (spDerivP2 q₆SP))))))) = [] := by
  rfl

/-- `\tau_2(V₆) = -105840 t₃ \partial_{t₅} V₆` (`main.tex` L790). -/
theorem kdvMaster_two_V₆ (t₃ t₄ t₅ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₆ t₃ t₄ t₅ t ≠ 0) (hx : R < x) :
    kdvMaster 2 (V₆ t₃ t₄ t₅) x = -105840 * t₃ * deriv (fun s ↦ V₆ t₃ t₄ s x) t₅ := by
  have hx0 : 0 < x := lt_of_le_of_lt hR hx
  have hq := q₆_gEval_ne_zero t₃ t₄ t₅ hθ
  have hfn : invD_tau1_V₆ t₃ t₄ t₅ = fun s ↦ gEvalR s t₃ t₄ t₅ (spToGPoly a₆SP) /
      (1 * gEvalR s t₃ t₄ t₅ (spToGPoly q₆SP) ^ 2) := by
    ext s; rw [invD_tau1_V₆_eq_gRat, one_mul]
  have hKdv1 : Set.EqOn (kdvMaster 1 (V₆ t₃ t₄ t₅))
      (fun t ↦ gEvalR t t₃ t₄ t₅ (gSub (gMul (gDerivG (spToGPoly a₆SP)) (spToGPoly q₆SP))
          (gScale 2 (gMul (spToGPoly a₆SP) (gDerivG (spToGPoly q₆SP))))) /
        (1 * t ^ 0 * gEvalR t t₃ t₄ t₅ (spToGPoly q₆SP) ^ 3)) (Set.Ioi R) := fun t ht ↦ by
    have hd1 := hasDerivAt_invD_tau1_V₆ t₃ t₄ t₅ hR hθ ht
    have hd2 := hasDerivAt_div_sq
      (P := fun s ↦ gEvalR s t₃ t₄ t₅ (spToGPoly a₆SP))
      (Q := fun s ↦ gEvalR s t₃ t₄ t₅ (spToGPoly q₆SP)) one_ne_zero (hq t ht)
      (hasDerivAt_gEvalR_g t t₃ t₄ t₅ (spToGPoly a₆SP))
      (hasDerivAt_gEvalR_g t t₃ t₄ t₅ (spToGPoly q₆SP))
    rw [← hfn] at hd2
    rw [hd1.unique hd2]
    simp only [gEvalR_gSub, gEvalR_gMul, gEvalR_gScale, pow_zero, mul_one]; push_cast; ring
  have hAD1 : rightAntideriv (kdvMaster 1 (V₆ t₃ t₄ t₅)) x =
      gEvalR x t₃ t₄ t₅ (spToGPoly a₆SP) / gEvalR x t₃ t₄ t₅ (spToGPoly q₆SP) ^ 2 := by
    rw [rightAntideriv_kdvMaster_one_V₆ t₃ t₄ t₅ hR hθ hx, invD_tau1_V₆_eq_gRat]
  have hkdv := kdvMaster_two_gRat_next (spToGPoly q₆SP) (spToGPoly p₆SP) (spToGPoly a₆SP) hR hx
    (smoothRightDecay_V₆ t₃ t₄ t₅ hR hθ) hq (V₆_eqOn_gRat t₃ t₄ t₅ hR hθ) hAD1 hKdv1
  have hqx : spEvalR x t₃ t₄ t₅ q₆SP ≠ 0 := by simpa only [gEvalR_spToGPoly] using hq x hx
  have hder := deriv_param_div_sq hx0 hqx
    (fun s hs ↦ spEvalR_p₆_V₆ t₃ t₄ s hx0 ((theta₆_ne_zero_iff_sp t₃ t₄ s hx0).mpr hs))
    (hasDerivAt_spEvalR_p2 x t₃ t₄ t₅ p₆SP) (hasDerivAt_spEvalR_p2 x t₃ t₄ t₅ q₆SP)
  rw [hkdv, hder]
  have hid := gEvalR_eq_of_sub_eq_nil kdvMaster_two_V₆_check x t₃ t₄ t₅
  simp only [gEvalR_gMul, gEvalR_gSub, gEvalR_gScale, gEvalR_spToGPoly] at hid
  have hM : gEvalR x t₃ t₄ t₅ [(1, [(⟨0, 1, 0, 0⟩, -52920)])] = -52920 * x * t₃ := by
    simp only [gEvalR, spEvalR_cons, spEvalR_nil]; ring
  rw [hM] at hid
  simp only [gEvalR_spToGPoly]
  rw [mul_div_assoc', div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx0.ne')) (pow_ne_zero 5 hqx))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0.ne')) (pow_ne_zero 3 hqx)), hid]
  ring

/-- Non-vacuity witness: at `t₂ = t₃ = t₄ = t₅ = 1` and `R = 4`, all four functions
`θ₃, θ₄, θ₅, θ₆` are nonvanishing on `(4, +∞)`, so all hypotheses of the master symmetry
evaluations hold simultaneously at concrete nonzero parameters. -/
theorem kdvMaster_potentials_hypotheses_inhabited :
    ∃ (t₂ t₃ t₄ t₅ R : ℝ),
      t₂ ≠ 0 ∧ t₃ ≠ 0 ∧ t₄ ≠ 0 ∧ t₅ ≠ 0 ∧ 0 ≤ R ∧
      (∀ x : ℝ, R < x → theta₃ t₂ x ≠ 0) ∧
      (∀ x : ℝ, R < x → theta₄ t₂ t₃ x ≠ 0) ∧
      (∀ x : ℝ, R < x → theta₅ t₃ t₄ x ≠ 0) ∧
      (∀ x : ℝ, R < x → theta₆ t₃ t₄ t₅ x ≠ 0) := by
  refine ⟨1, 1, 1, 1, 4, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, by norm_num,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (theta₃_ne_zero_iff 1 (by linarith)).mpr ?_
    rw [redTheta₃_apply]; positivity
  · rw [theta₄_apply]
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hx4 : 1 ≤ x ^ 4 := by nlinarith
    have hx8 : 1 ≤ x ^ 8 := by nlinarith
    nlinarith
  · refine (theta₅_ne_zero_iff 1 1 (by linarith)).mpr ?_
    rw [redTheta₅_apply]
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hx4 : 1 ≤ x ^ 4 := by nlinarith
    have hx6 : 1 ≤ x ^ 6 := by nlinarith
    have hx12 : 1 ≤ x ^ 12 := by nlinarith
    nlinarith
  · rw [theta₆_apply]
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hx4 : x ^ 2 ≤ x ^ 4 := by nlinarith
    have hx6 : x ^ 4 ≤ x ^ 6 := by nlinarith
    have h16 : 1 ≤ x ^ 6 := by nlinarith
    have hx12 : (4 : ℝ) ^ 12 ≤ x ^ 12 := pow_le_pow_left₀ (by norm_num) (by linarith) 12
    have hx18 : (4 : ℝ) ^ 12 * x ^ 6 ≤ x ^ 18 := by
      rw [show (18 : ℕ) = 12 + 6 by rfl, pow_add]
      exact mul_le_mul_of_nonneg_right hx12 (by positivity)
    have hx8 : 0 ≤ x ^ 8 := by positivity
    have hx10 : 0 ≤ x ^ 10 := by positivity
    have hx12p : 0 ≤ x ^ 12 := by positivity
    nlinarith

end Papers.arxiv_2107_00688
