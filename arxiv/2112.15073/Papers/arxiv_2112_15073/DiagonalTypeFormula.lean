module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2112_15073.ConvolutionLocal
public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.DiagonalType
public import Papers.arxiv_2112_15073.MetricIntegral
public import Papers.arxiv_2112_15073.MetricTheta
public import Papers.arxiv_2112_15073.Technical

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integral Formula for the `μ`-Norm of Diagonal-Type Operators

This module formalizes Section 7.2 and Section 9.3 of Dmitry Treschev's paper "$\mu$-norm of an
operator", establishing the symbol distribution family `L_a`, equicontinuity and continuity of
`a ↦ ρ(L_a)`, local convolution approximation of diagonal-type operators, the exact integral
formula `‖W‖_μ² = ∫ a, ρ(L_a) dμ`, and the theory of `τ`-periodic Fourier matrices:

* `Papers.«arxiv-2112.15073».symbolCoeff`, `Papers.«arxiv-2112.15073».symbolConvOp`,
  `Papers.«arxiv-2112.15073».symbolRhoInterval`, `Papers.«arxiv-2112.15073».symbolRho`:
  Fourier multipliers `w_l(a) = ∑' j, W_{l, j} e^{i (l - j) a}`, the convolution operator
  `Conv_{L_a}`, and the quadratic means `ρ_I(L_a)` and `ρ(L_a)`.
* `Papers.«arxiv-2112.15073».equicontinuous_symbolRhoInterval` (`lem:equicont`) and
  `Papers.«arxiv-2112.15073».continuous_symbolRho` (`lem:rhoLa`): uniform equicontinuity of
  `{a ↦ ρ_I(L_a)}_I` and continuity of `a ↦ ρ(L_a)` when `W ∈ 𝒟𝒯`.
* `Papers.«arxiv-2112.15073».norm_sub_symbolConvOp_le` (`lem:Wf-L*f`): uniform local approximation
  `‖W f - Conv_{L_a} f‖ ≤ 3 σ ‖f‖` for `f` supported in `B_ε(a)`.
* `Papers.«arxiv-2112.15073».thetaFn_eq_symbolRho`,
  `Papers.«arxiv-2112.15073».conditionC1_of_isDiagonalType`,
  `Papers.«arxiv-2112.15073».conditionC2_of_isDiagonalType`, and
  `Papers.«arxiv-2112.15073».muNormSq_of_isDiagonalType` (`prop:diagonal`): verification of
  Conditions **C1** and **C2** and the formula `‖W‖_μ² = ∫ a, ρ(L_a) ∂haarAddCircle`.
* `Papers.«arxiv-2112.15073».IsPeriodicMatrix` and
  `Papers.«arxiv-2112.15073».periodicDiagonalStarSubalgebra`: closure of `τ`-periodic matrices
  under adjoint, composition, linear combinations, and norm limits in `DiagonalTypeOp` (forming a
  closed unital Banach `*`-subalgebra of `DiagonalTypeOp`; note that the `C*`-identity fails on
  `DiagonalTypeOp` as recorded in `Errata.lean`), together with Example `exa:Wperiodic` for
  general `τ > 0` and for `τ = 1`.

All statements and proofs hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set Filter ContinuousLinearMap AddCircle
open scoped ENNReal ComplexInnerProductSpace Topology

local instance instFactTwoPiPosDTF : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section SymbolDistributions

private lemma norm_fourier_eq_one (n : ℤ) (a : AddCircle (2 * Real.pi)) :
    ‖fourier n a‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private lemma norm_fourier_sub_le_dist (n : ℤ) (a b : AddCircle (2 * Real.pi)) :
    ‖fourier n a - fourier n b‖ ≤ ‖n‖ * dist a b := by
  have hmul : fourier n a - fourier n b = (fourier n (a - b) - 1) * fourier n b := by
    have h1 : fourier n (a - b) * fourier n b = fourier n a := by
      simp only [← TauCeti.fourierAddChar_apply, ← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [sub_mul, one_mul, h1]
  rw [hmul, norm_mul, norm_fourier_eq_one, mul_one, dist_eq_norm]
  exact norm_fourier_sub_one_le n (a - b)

/-- Diagonal slice multiplier `Λ_k` of `W`, whose `j`-th Fourier coefficient is `W_{k + j, j}`
(`\label{Lambda_k}`). -/
def diagSliceCoeff (W : L2T →L[ℂ] L2T) (k j : ℤ) : ℂ :=
  matElem W (k + j) j

theorem diagSliceCoeff_def (W : L2T →L[ℂ] L2T) :
    diagSliceCoeff W = fun k j ↦ matElem W (k + j) j := by
  ext k j; rw [diagSliceCoeff]

@[simp]
theorem diagSliceCoeff_apply (W : L2T →L[ℂ] L2T) (k j : ℤ) :
    diagSliceCoeff W k j = matElem W (k + j) j := by rw [diagSliceCoeff]

theorem norm_diagSliceCoeff_le (W : L2T →L[ℂ] L2T) (k j : ℤ) :
    ‖diagSliceCoeff W k j‖ ≤ diagBound W k := by
  simpa only [diagSliceCoeff_apply, add_sub_cancel_right] using
    norm_matElem_le_diagBound W (k + j) j

/-- Bounded convolution operator `Conv_{Λ_k}` associated with the `k`-th diagonal of `W`
(`\label{ConvLambda}`). -/
def diagSliceConvOp (W : L2T →L[ℂ] L2T) (k : ℤ) : L2T →L[ℂ] L2T :=
  convOp (T := 2 * Real.pi) (diagSliceCoeff W k) ⟨diagBound W k, norm_diagSliceCoeff_le W k⟩

theorem diagSliceConvOp_def (W : L2T →L[ℂ] L2T) (k : ℤ) :
    diagSliceConvOp W k =
      convOp (T := 2 * Real.pi) (diagSliceCoeff W k)
        ⟨diagBound W k, norm_diagSliceCoeff_le W k⟩ := by rw [diagSliceConvOp]

/-- Equation `(\ref{ConvLambda})`: `‖Conv_{Λ_k}‖ = c_k = diagBound W k`. -/
@[simp]
theorem norm_diagSliceConvOp (W : L2T →L[ℂ] L2T) (k : ℤ) :
    ‖diagSliceConvOp W k‖ = diagBound W k := by
  rw [diagSliceConvOp_def, norm_convOp_eq_iSup, diagBound_def]
  simp only [diagSliceCoeff_apply]

/-- Symbol Fourier coefficient `w_l(a) = ∑' j : ℤ, W_{l, j} e^{i (l - j) a}` from
`\label{w(a)}`. -/
def symbolCoeff (W : L2T →L[ℂ] L2T) (l : ℤ) (a : AddCircle (2 * Real.pi)) : ℂ :=
  ∑' j : ℤ, matElem W l j * fourier (l - j) a

theorem symbolCoeff_def (W : L2T →L[ℂ] L2T) (l : ℤ) (a : AddCircle (2 * Real.pi)) :
    symbolCoeff W l a = ∑' j : ℤ, matElem W l j * fourier (l - j) a := by rw [symbolCoeff]

/-- Absolute summability of the series defining `symbolCoeff W l a` when `W ∈ 𝒟𝒯`. -/
theorem summable_norm_symbolCoeff_term {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (l : ℤ)
    (a : AddCircle (2 * Real.pi)) :
    Summable fun j : ℤ ↦ ‖matElem W l j * fourier (l - j) a‖ := by
  have hshift : Summable fun j : ℤ ↦ diagBound W (l - j) :=
    (Equiv.subLeft l).summable_iff.2 ((isDiagonalType_def W).1 hW)
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hshift
  rw [norm_mul, norm_fourier_eq_one, mul_one]
  exact norm_matElem_le_diagBound W l j

theorem summable_symbolCoeff_term {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (l : ℤ)
    (a : AddCircle (2 * Real.pi)) :
    Summable fun j : ℤ ↦ matElem W l j * fourier (l - j) a :=
  (summable_norm_symbolCoeff_term hW l a).of_norm

/-- Change of summation index `k = l - j`: `w_l(a) = ∑' k, W_{l, l - k} e^{i k a}`. -/
theorem symbolCoeff_eq_tsum_diag (W : L2T →L[ℂ] L2T) (l : ℤ) (a : AddCircle (2 * Real.pi)) :
    symbolCoeff W l a = ∑' k : ℤ, matElem W l (l - k) * fourier k a := by
  rw [symbolCoeff_def]
  refine ((Equiv.subLeft l).tsum_eq (fun j ↦ matElem W l j * fourier (l - j) a)).symm.trans ?_
  exact tsum_congr fun k ↦ by simp [Equiv.subLeft]

/-- Continuity of `a ↦ w_l(a)` on `AddCircle (2π)` when `W ∈ 𝒟𝒯`. -/
theorem continuous_symbolCoeff {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (l : ℤ) :
    Continuous (symbolCoeff W l) := by
  rw [show symbolCoeff W l = fun a ↦ ∑' j : ℤ, matElem W l j * fourier (l - j) a from
    funext (symbolCoeff_def W l)]
  have hshift : Summable fun j : ℤ ↦ diagBound W (l - j) :=
    (Equiv.subLeft l).summable_iff.2 ((isDiagonalType_def W).1 hW)
  refine continuous_tsum (fun j ↦ continuous_const.mul (fourier (l - j)).continuous) hshift ?_
  intro j a
  rw [norm_mul, norm_fourier_eq_one, mul_one]
  exact norm_matElem_le_diagBound W l j

/-- Equation `(\ref{|w|})`: `‖w_l(a)‖ ≤ ∑' j, ‖W_{l, j}‖ ≤ ‖W‖_{𝒟𝒯}`. -/
theorem norm_symbolCoeff_le_tsum {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (l : ℤ)
    (a : AddCircle (2 * Real.pi)) :
    ‖symbolCoeff W l a‖ ≤ ∑' j : ℤ, ‖matElem W l j‖ := by
  rw [symbolCoeff_def]
  refine (norm_tsum_le_tsum_norm (summable_norm_symbolCoeff_term hW l a)).trans_eq ?_
  exact tsum_congr fun j ↦ by rw [norm_mul, norm_fourier_eq_one, mul_one]

/-- Equation `(\ref{|w|})`: `‖w_l(a)‖ ≤ ‖W‖_{𝒟𝒯}` for all `l ∈ ℤ` and `a ∈ 𝕋`. -/
theorem norm_symbolCoeff_le_dtNorm {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (l : ℤ)
    (a : AddCircle (2 * Real.pi)) :
    ‖symbolCoeff W l a‖ ≤ dtNorm W := by
  have hc_sum : Summable (diagBound W) := (isDiagonalType_def W).1 hW
  have hshift : Summable fun j : ℤ ↦ diagBound W (l - j) :=
    (Equiv.subLeft l).summable_iff.2 hc_sum
  have hsum_mat : Summable fun j : ℤ ↦ ‖matElem W l j‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_matElem_le_diagBound W l) hshift
  calc
    ‖symbolCoeff W l a‖ ≤ ∑' j : ℤ, ‖matElem W l j‖ := norm_symbolCoeff_le_tsum hW l a
    _ ≤ ∑' j : ℤ, diagBound W (l - j) :=
      hsum_mat.tsum_le_tsum (norm_matElem_le_diagBound W l) hshift
    _ = ∑' s : ℤ, diagBound W s := (Equiv.subLeft l).tsum_eq (diagBound W)
    _ = dtNorm W := (dtNorm_def W).symm

/-- Convolution operator `Conv_{L_a}` associated with the symbol sequence `l ↦ w_l(a)`
(`\label{|Conv|}`). -/
def symbolConvOp (W : L2T →L[ℂ] L2T) (hW : IsDiagonalType W)
    (a : AddCircle (2 * Real.pi)) : L2T →L[ℂ] L2T :=
  convOp (T := 2 * Real.pi) (fun l ↦ symbolCoeff W l a)
    ⟨dtNorm W, fun l ↦ norm_symbolCoeff_le_dtNorm hW l a⟩

theorem symbolConvOp_def (W : L2T →L[ℂ] L2T) (hW : IsDiagonalType W)
    (a : AddCircle (2 * Real.pi)) :
    symbolConvOp W hW a =
      convOp (T := 2 * Real.pi) (fun l ↦ symbolCoeff W l a)
        ⟨dtNorm W, fun l ↦ norm_symbolCoeff_le_dtNorm hW l a⟩ := by rw [symbolConvOp]

@[simp]
theorem fourierCoeff_symbolConvOp (W : L2T →L[ℂ] L2T) (hW : IsDiagonalType W)
    (a : AddCircle (2 * Real.pi)) (f : L2T) (l : ℤ) :
    fourierCoeff (symbolConvOp W hW a f) l = symbolCoeff W l a * fourierCoeff f l := by
  rw [symbolConvOp_def, fourierCoeff_convOp]

/-- Equation `(\ref{|Conv|})`: `‖Conv_{L_a}‖ ≤ ‖W‖_{𝒟𝒯}`. -/
theorem norm_symbolConvOp_le_dtNorm (W : L2T →L[ℂ] L2T) (hW : IsDiagonalType W)
    (a : AddCircle (2 * Real.pi)) :
    ‖symbolConvOp W hW a‖ ≤ dtNorm W := by
  rw [symbolConvOp_def]
  exact norm_convOp_le _ fun l ↦ norm_symbolCoeff_le_dtNorm hW l a

/-- Finite-interval quadratic mean `ρ_I(L_a) = (#I)⁻¹ ∑_{l ∈ I} ‖w_l(a)‖²` (`\label{rho(L)}`). -/
def symbolRhoInterval (W : L2T →L[ℂ] L2T) (a : AddCircle (2 * Real.pi)) (I : IntInterval) : ℝ :=
  rhoInterval (fun l ↦ symbolCoeff W l a) I

theorem symbolRhoInterval_def (W : L2T →L[ℂ] L2T) (a : AddCircle (2 * Real.pi))
    (I : IntInterval) :
    symbolRhoInterval W a I = rhoInterval (fun l ↦ symbolCoeff W l a) I := by
  rw [symbolRhoInterval]

/-- Asymptotic quadratic mean `ρ(L_a) = limsup_{#I → ∞} ρ_I(L_a)` (`\label{rho(L)}`). -/
def symbolRho (W : L2T →L[ℂ] L2T) (a : AddCircle (2 * Real.pi)) : ℝ :=
  rho (fun l ↦ symbolCoeff W l a)

theorem symbolRho_def (W : L2T →L[ℂ] L2T) (a : AddCircle (2 * Real.pi)) :
    symbolRho W a = rho (fun l ↦ symbolCoeff W l a) := by rw [symbolRho]

theorem symbolRho_nonneg {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (a : AddCircle (2 * Real.pi)) :
    0 ≤ symbolRho W a := by
  rw [symbolRho_def]
  exact rho_nonneg fun l ↦ norm_symbolCoeff_le_dtNorm hW l a

theorem symbolRho_le_dtNorm_sq {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (a : AddCircle (2 * Real.pi)) :
    symbolRho W a ≤ dtNorm W ^ 2 := by
  rw [symbolRho_def]
  exact rho_le_of_norm_le (fun l ↦ norm_symbolCoeff_le_dtNorm hW l a) (dtNorm_nonneg W)

end SymbolDistributions

section EquicontinuityAndContinuity

private lemma abs_norm_sq_symbolCoeff_sub_le {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (l : ℤ) (a b : AddCircle (2 * Real.pi)) :
    |‖symbolCoeff W l a‖ ^ 2 - ‖symbolCoeff W l b‖ ^ 2| ≤
      ∑' p : ℤ × ℤ, diagBound W p.1 * diagBound W p.2 *
        ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖ := by
  let c := diagBound W
  have hc_sum : Summable c := (isDiagonalType_def W).1 hW
  have hc_nonneg : ∀ s, 0 ≤ c s := diagBound_nonneg W
  have hprod_c : Summable fun p : ℤ × ℤ ↦ c p.1 * c p.2 :=
    Summable.mul_of_nonneg hc_sum hc_sum hc_nonneg hc_nonneg
  have hprod_rhs : Summable fun p : ℤ × ℤ ↦
      c p.1 * c p.2 * ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖ := by
    refine .of_nonneg_of_le
      (fun p ↦ mul_nonneg (mul_nonneg (hc_nonneg _) (hc_nonneg _)) (norm_nonneg _))
      (fun p ↦ ?_) (hprod_c.mul_right 2)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc_nonneg _) (hc_nonneg _))
    exact (norm_sub_le _ _).trans
      (by rw [norm_fourier_eq_one, norm_fourier_eq_one]; norm_num)
  have hexpand : ∀ x : AddCircle (2 * Real.pi),
      ((‖symbolCoeff W l x‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : ℤ × ℤ,
          matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) *
            fourier (p.1 - p.2) x := by
    intro x
    let f : ℤ → ℂ := fun k ↦ matElem W l (l - k) * fourier k x
    let g : ℤ → ℂ := fun m ↦ starRingEnd ℂ (matElem W l (l - m) * fourier m x)
    have hf_norm : Summable fun k : ℤ ↦ ‖f k‖ := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hc_sum
      change ‖matElem W l (l - k) * fourier k x‖ ≤ c k
      rw [norm_mul, norm_fourier_eq_one, mul_one]
      simpa only [sub_sub_cancel] using norm_matElem_le_diagBound W l (l - k)
    have hg_norm : Summable fun m : ℤ ↦ ‖g m‖ := by
      refine hf_norm.congr fun m ↦ ?_
      change ‖matElem W l (l - m) * fourier m x‖ =
        ‖starRingEnd ℂ (matElem W l (l - m) * fourier m x)‖
      rw [RingHomIsometric.norm_map]
    have hfg_prod : Summable fun p : ℤ × ℤ ↦ f p.1 * g p.2 :=
      summable_mul_of_summable_norm hf_norm hg_norm
    calc
      ((‖symbolCoeff W l x‖ ^ 2 : ℝ) : ℂ)
          = symbolCoeff W l x * starRingEnd ℂ (symbolCoeff W l x) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      _ = (∑' k : ℤ, f k) * starRingEnd ℂ (∑' m : ℤ, f m) := by
        rw [symbolCoeff_eq_tsum_diag W l x]
      _ = (∑' k : ℤ, f k) * (∑' m : ℤ, g m) := by
        rw [← Complex.conj_tsum]
      _ = ∑' p : ℤ × ℤ, f p.1 * g p.2 :=
        hf_norm.of_norm.tsum_mul_tsum hg_norm.of_norm hfg_prod
      _ = ∑' p : ℤ × ℤ,
            matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) *
              fourier (p.1 - p.2) x := by
        refine tsum_congr fun p ↦ ?_
        have hconj : starRingEnd ℂ (fourier p.2 x) = fourier (-p.2) x :=
          fourier_neg.symm
        change (matElem W l (l - p.1) * fourier p.1 x) *
            starRingEnd ℂ (matElem W l (l - p.2) * fourier p.2 x) =
          matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) *
            fourier (p.1 - p.2) x
        rw [map_mul, hconj]
        have hfour : fourier p.1 x * fourier (-p.2) x = fourier (p.1 - p.2) x := by
          rw [← fourier_add, ← sub_eq_add_neg]
        calc
          (matElem W l (l - p.1) * fourier p.1 x) *
              (starRingEnd ℂ (matElem W l (l - p.2)) * fourier (-p.2) x)
              = matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) *
                  (fourier p.1 x * fourier (-p.2) x) := by ring
          _ = matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) *
                fourier (p.1 - p.2) x := by rw [hfour]
  let term : AddCircle (2 * Real.pi) → ℤ × ℤ → ℂ := fun x p ↦
    matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) * fourier (p.1 - p.2) x
  have hterm_sum : ∀ x, Summable (term x) := fun x ↦ by
    refine .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod_c)
    change ‖matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) *
        fourier (p.1 - p.2) x‖ ≤ c p.1 * c p.2
    rw [norm_mul, norm_mul, RingHomIsometric.norm_map, norm_fourier_eq_one, mul_one]
    exact mul_le_mul
      (by simpa only [sub_sub_cancel] using norm_matElem_le_diagBound W l (l - p.1))
      (by simpa only [sub_sub_cancel] using norm_matElem_le_diagBound W l (l - p.2))
      (norm_nonneg _) (hc_nonneg _)
  have hterm_diff_le : ∀ p : ℤ × ℤ,
      ‖term a p - term b p‖ ≤ c p.1 * c p.2 * ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖ := by
    intro p
    change ‖matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) *
          fourier (p.1 - p.2) a -
        matElem W l (l - p.1) * starRingEnd ℂ (matElem W l (l - p.2)) *
          fourier (p.1 - p.2) b‖ ≤
      c p.1 * c p.2 * ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖
    rw [← mul_sub, norm_mul, norm_mul, RingHomIsometric.norm_map]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul
      (by simpa only [sub_sub_cancel] using norm_matElem_le_diagBound W l (l - p.1))
      (by simpa only [sub_sub_cancel] using norm_matElem_le_diagBound W l (l - p.2))
      (norm_nonneg _) (hc_nonneg _)
  have hdiff_sum : Summable fun p : ℤ × ℤ ↦ ‖term a p - term b p‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_diff_le hprod_rhs
  calc
    |‖symbolCoeff W l a‖ ^ 2 - ‖symbolCoeff W l b‖ ^ 2|
        = ‖((‖symbolCoeff W l a‖ ^ 2 - ‖symbolCoeff W l b‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑' p : ℤ × ℤ, (term a p - term b p)‖ := by
          rw [Complex.ofReal_sub, hexpand a, hexpand b, ← (hterm_sum a).tsum_sub (hterm_sum b)]
    _ ≤ ∑' p : ℤ × ℤ, ‖term a p - term b p‖ := norm_tsum_le_tsum_norm hdiff_sum
    _ ≤ ∑' p : ℤ × ℤ, c p.1 * c p.2 * ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖ :=
          hdiff_sum.tsum_le_tsum hterm_diff_le hprod_rhs

private lemma exists_symm_tail_lt {c : ℤ → ℝ} (hc_sum : Summable c) (hc_nonneg : ∀ n, 0 ≤ c n)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 0 < M ∧ Summable (((IntInterval.symm M).toFinset : Set ℤ)ᶜ.indicator c) ∧
      ∑' n : ℤ, ((IntInterval.symm M).toFinset : Set ℤ)ᶜ.indicator c n < η := by
  classical
  obtain ⟨S, hS⟩ := (hc_sum.hasSum.eventually (Ioi_mem_nhds (sub_lt_self (∑' n, c n) hη))).exists
  let M : ℕ := max (S.sup Int.natAbs) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let IM : Finset ℤ := (IntInterval.symm M).toFinset
  have hS_sub : S ⊆ IM := fun n hn ↦ by
    rw [IntInterval.mem_toFinset_iff, IntInterval.symm_lo, IntInterval.symm_hi]
    have hle : n.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hn).trans (le_max_left _ _)
    omega
  have hind_sum : Summable ((IM : Set ℤ).indicator c) :=
    .of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nonneg _) n)
      (fun n ↦ by by_cases hn : n ∈ (IM : Set ℤ) <;> simp [hn, hc_nonneg n]) hc_sum
  have htail_sum : Summable ((IM : Set ℤ)ᶜ.indicator c) :=
    .of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nonneg _) n)
      (fun n ↦ by by_cases hn : n ∈ (IM : Set ℤ) <;> simp [hn, hc_nonneg n]) hc_sum
  refine ⟨M, hM_pos, htail_sum, ?_⟩
  have hfin : ∑ n ∈ IM, c n = ∑' n : ℤ, (IM : Set ℤ).indicator c n :=
    (Finset.sum_congr rfl fun n hn ↦ (Set.indicator_of_mem hn c).symm).trans
      (tsum_eq_sum fun n hn ↦ Set.indicator_of_notMem hn c).symm
  have hsplit : (∑' n : ℤ, c n) = (∑ n ∈ IM, c n) + ∑' n : ℤ, (IM : Set ℤ)ᶜ.indicator c n := by
    rw [hfin, ← hind_sum.tsum_add htail_sum]
    exact tsum_congr fun n ↦ by by_cases hn : n ∈ (IM : Set ℤ) <;> simp [hn]
  have hsum_ge : ∑ n ∈ S, c n ≤ ∑ n ∈ IM, c n :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ hc_nonneg _
  linarith

/-- **Lemma `lem:equicont`**: if `W ∈ 𝒟𝒯`, then the family of interval means
`{a ↦ ρ_I(L_a)}_{I : IntInterval}` is uniformly equicontinuous on `AddCircle (2π)`: for every
`σ > 0`, there exists `δ > 0` independent of `I`, `a`, and `b` such that `dist a b < δ` implies
`|ρ_I(L_a) - ρ_I(L_b)| < σ`. -/
theorem equicontinuous_symbolRhoInterval {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ > 0, ∀ (I : IntInterval) (a b : AddCircle (2 * Real.pi)),
      dist a b < δ → |symbolRhoInterval W a I - symbolRhoInterval W b I| < σ := by
  classical
  let c := diagBound W
  let bc := dtNorm W
  have hc_sum : Summable c := (isDiagonalType_def W).1 hW
  have hc_nonneg : ∀ s, 0 ≤ c s := diagBound_nonneg W
  have hbc_nonneg : 0 ≤ bc := dtNorm_nonneg W
  have hbc_eq : bc = ∑' s : ℤ, c s := dtNorm_def W
  have hprod_c : Summable fun p : ℤ × ℤ ↦ c p.1 * c p.2 :=
    Summable.mul_of_nonneg hc_sum hc_sum hc_nonneg hc_nonneg
  have hprod_tsum : (∑' p : ℤ × ℤ, c p.1 * c p.2) = bc ^ 2 := by
    rw [sq, hbc_eq, ← hc_sum.tsum_mul_tsum hc_sum hprod_c]
  obtain ⟨M, _, htailC_sum, hσ₀_lt⟩ :=
    exists_symm_tail_lt hc_sum hc_nonneg (show 0 < σ / (8 * (bc + 1)) by positivity)
  let tailC : ℤ → ℝ := ((IntInterval.symm M).toFinset : Set ℤ)ᶜ.indicator c
  let K : ℕ := 2 * M + 1
  have hK_pos : (0 : ℝ) < K := by dsimp [K]; positivity
  let δ : ℝ := σ / (2 * (bc ^ 2 + 1) * (K : ℝ))
  have hδ_pos : 0 < δ := div_pos hσ (by positivity)
  refine ⟨δ, hδ_pos, fun I a b hab ↦ ?_⟩
  let g : ℤ × ℤ → ℝ := fun p ↦ c p.1 * c p.2 * ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦
    mul_nonneg (mul_nonneg (hc_nonneg _) (hc_nonneg _)) (norm_nonneg _)
  have hg_sum : Summable g := by
    refine .of_nonneg_of_le hg_nonneg (fun p ↦ ?_) (hprod_c.mul_right 2)
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by rw [norm_fourier_eq_one, norm_fourier_eq_one]; norm_num))
      (mul_nonneg (hc_nonneg _) (hc_nonneg _))
  let Near : Set (ℤ × ℤ) := {p | ‖p.1 - p.2‖ ≤ (K : ℝ)}
  have hSigma1_sum : Summable (Near.indicator g) :=
    .of_nonneg_of_le (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nonneg _) p)
      (fun p ↦ by by_cases hp : p ∈ Near <;> simp [hp, hg_nonneg p]) hg_sum
  have hSigma2_sum : Summable (Nearᶜ.indicator g) :=
    .of_nonneg_of_le (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nonneg _) p)
      (fun p ↦ by by_cases hp : p ∈ Near <;> simp [hp, hg_nonneg p]) hg_sum
  have hg_split : (∑' p : ℤ × ℤ, g p) =
      (∑' p : ℤ × ℤ, Near.indicator g p) + ∑' p : ℤ × ℤ, Nearᶜ.indicator g p := by
    rw [← hSigma1_sum.tsum_add hSigma2_sum]
    exact tsum_congr fun p ↦ by by_cases hp : p ∈ Near <;> simp [hp]
  have hSigma1_le : ∑' p : ℤ × ℤ, Near.indicator g p < σ / 2 := by
    have hpt : ∀ p : ℤ × ℤ, Near.indicator g p ≤ ((K : ℝ) * dist a b) * (c p.1 * c p.2) :=
      fun p ↦ by
        by_cases hp : p ∈ Near
        · rw [Set.indicator_of_mem hp]
          change c p.1 * c p.2 * ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖ ≤
            ((K : ℝ) * dist a b) * (c p.1 * c p.2)
          have hfour : ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖ ≤ (K : ℝ) * dist a b :=
            (norm_fourier_sub_le_dist (p.1 - p.2) a b).trans
              (mul_le_mul_of_nonneg_right hp dist_nonneg)
          linarith [mul_le_mul_of_nonneg_left hfour (mul_nonneg (hc_nonneg p.1) (hc_nonneg p.2))]
        · rw [Set.indicator_of_notMem hp]
          exact mul_nonneg (mul_nonneg hK_pos.le dist_nonneg)
            (mul_nonneg (hc_nonneg _) (hc_nonneg _))
    calc
      ∑' p : ℤ × ℤ, Near.indicator g p
          ≤ ∑' p : ℤ × ℤ, ((K : ℝ) * dist a b) * (c p.1 * c p.2) :=
        hSigma1_sum.tsum_le_tsum hpt (hprod_c.mul_left _)
      _ = (K : ℝ) * dist a b * ∑' p : ℤ × ℤ, c p.1 * c p.2 := tsum_mul_left
      _ = bc ^ 2 * (K : ℝ) * dist a b := by rw [hprod_tsum]; ring
      _ ≤ bc ^ 2 * (K : ℝ) * δ :=
        mul_le_mul_of_nonneg_left hab.le (mul_nonneg (sq_nonneg bc) hK_pos.le)
      _ < (bc ^ 2 + 1) * (K : ℝ) * δ :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one _) hK_pos) hδ_pos
      _ = σ / 2 := by dsimp [δ]; field_simp
  have hSigma2_le : ∑' p : ℤ × ℤ, Nearᶜ.indicator g p < σ / 2 := by
    let maj : ℤ × ℤ → ℝ := fun p ↦ 2 * (tailC p.1 * c p.2 + c p.1 * tailC p.2)
    have hp1 : Summable fun p : ℤ × ℤ ↦ tailC p.1 * c p.2 :=
      Summable.mul_of_nonneg htailC_sum hc_sum
        (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nonneg _) n) hc_nonneg
    have hp2 : Summable fun p : ℤ × ℤ ↦ c p.1 * tailC p.2 :=
      Summable.mul_of_nonneg hc_sum htailC_sum hc_nonneg
        (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nonneg _) n)
    have hmaj_sum : Summable maj := (hp1.add hp2).mul_left 2
    have hpt : ∀ p : ℤ × ℤ, Nearᶜ.indicator g p ≤ maj p := fun p ↦ by
      have htail_nonneg : ∀ n, 0 ≤ tailC n := fun n ↦
        Set.indicator_nonneg (fun _ _ ↦ hc_nonneg _) n
      have hmaj_nonneg : 0 ≤ maj p := by
        dsimp [maj]
        exact mul_nonneg zero_le_two
          (add_nonneg (mul_nonneg (htail_nonneg p.1) (hc_nonneg p.2))
            (mul_nonneg (hc_nonneg p.1) (htail_nonneg p.2)))
      by_cases hp : p ∈ Nearᶜ
      · rw [Set.indicator_of_mem hp]
        have hgt : (K : ℝ) < ‖p.1 - p.2‖ := not_le.1 hp
        rw [Int.norm_eq_abs] at hgt
        have hfar : p.1 ∉ ((IntInterval.symm M).toFinset : Set ℤ) ∨
            p.2 ∉ ((IntInterval.symm M).toFinset : Set ℤ) := by
          by_contra hboth
          push Not at hboth
          rcases hboth with ⟨h1, h2⟩
          rw [Finset.mem_coe, IntInterval.mem_toFinset_iff, IntInterval.symm_lo,
            IntInterval.symm_hi] at h1 h2
          have habs : |p.1 - p.2| ≤ 2 * (M : ℤ) := abs_le.2 ⟨by omega, by omega⟩
          rw [← Int.cast_abs] at hgt
          have hgt' : (2 * M + 1 : ℤ) < |p.1 - p.2| := by exact_mod_cast hgt
          omega
        have hfour : ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖ ≤ 2 :=
          (norm_sub_le _ _).trans
            (by rw [norm_fourier_eq_one, norm_fourier_eq_one]; norm_num)
        have hg_bd : g p ≤ 2 * (c p.1 * c p.2) := by
          have hmul := mul_le_mul_of_nonneg_left hfour
            (mul_nonneg (hc_nonneg p.1) (hc_nonneg p.2))
          change c p.1 * c p.2 * ‖fourier (p.1 - p.2) a - fourier (p.1 - p.2) b‖ ≤
            2 * (c p.1 * c p.2)
          linarith
        rcases hfar with h1 | h2
        · have ht1 : tailC p.1 = c p.1 := Set.indicator_of_mem h1 c
          dsimp [maj]
          rw [ht1]
          linarith [mul_nonneg (hc_nonneg p.1) (htail_nonneg p.2)]
        · have ht2 : tailC p.2 = c p.2 := Set.indicator_of_mem h2 c
          dsimp [maj]
          rw [ht2]
          linarith [mul_nonneg (htail_nonneg p.1) (hc_nonneg p.2)]
      · rw [Set.indicator_of_notMem hp]
        exact hmaj_nonneg
    have hmaj_tsum : ∑' p : ℤ × ℤ, maj p = 4 * bc * ∑' n : ℤ, tailC n := by
      dsimp [maj]
      rw [tsum_mul_left, (hp1.tsum_add hp2),
        ← htailC_sum.tsum_mul_tsum hc_sum hp1, ← hc_sum.tsum_mul_tsum htailC_sum hp2,
        ← hbc_eq]
      ring
    calc
      ∑' p : ℤ × ℤ, Nearᶜ.indicator g p ≤ ∑' p : ℤ × ℤ, maj p :=
        hSigma2_sum.tsum_le_tsum hpt hmaj_sum
      _ = 4 * bc * ∑' n : ℤ, tailC n := hmaj_tsum
      _ ≤ 4 * (bc + 1) * ∑' n : ℤ, tailC n := by
        refine mul_le_mul_of_nonneg_right (by linarith) ?_
        exact tsum_nonneg fun n ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nonneg _) n
      _ < 4 * (bc + 1) * (σ / (8 * (bc + 1))) :=
        mul_lt_mul_of_pos_left hσ₀_lt (by positivity)
      _ = σ / 2 := by field_simp; ring
  have hg_lt : ∑' p : ℤ × ℤ, g p < σ := by
    rw [hg_split]
    linarith
  have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.2 I.card_pos
  rw [symbolRhoInterval_def, symbolRhoInterval_def, rhoInterval_def, rhoInterval_def,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hI_pos), ← Finset.sum_sub_distrib]
  calc
    (I.card : ℝ)⁻¹ * |∑ l ∈ I.toFinset, (‖symbolCoeff W l a‖ ^ 2 - ‖symbolCoeff W l b‖ ^ 2)|
        ≤ (I.card : ℝ)⁻¹ *
            ∑ l ∈ I.toFinset, |‖symbolCoeff W l a‖ ^ 2 - ‖symbolCoeff W l b‖ ^ 2| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hI_pos.le)
    _ ≤ (I.card : ℝ)⁻¹ * ∑ _l ∈ I.toFinset, ∑' p : ℤ × ℤ, g p :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l _ ↦ abs_norm_sq_symbolCoeff_sub_le hW l a b)
        (inv_nonneg.2 hI_pos.le)
    _ = ∑' p : ℤ × ℤ, g p := by
      rw [Finset.sum_const, IntInterval.toFinset_card, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hI_pos.ne', one_mul]
    _ < σ := hg_lt

/-- **Lemma `lem:rhoLa`**: if `W ∈ 𝒟𝒯`, then `a ↦ ρ(L_a)` is continuous on `AddCircle (2π)`
(proved directly from `equicontinuous_symbolRhoInterval` as in Section 9.3). -/
theorem continuous_symbolRho {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    Continuous (symbolRho W) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  let σ : ℝ := ε / 3
  have hσ : 0 < σ := by positivity
  obtain ⟨δ, hδ_pos, hequi⟩ := equicontinuous_symbolRhoInterval hW hσ
  refine ⟨δ, hδ_pos, fun b hba ↦ ?_⟩
  have hab : dist a b < δ := by rwa [dist_comm]
  have hbound : ∀ x y : AddCircle (2 * Real.pi), dist x y < δ →
      symbolRho W x - ε < symbolRho W y := by
    intro x y hxy
    obtain ⟨N, hN⟩ := eventually_rhoInterval_le
      (fun l ↦ norm_symbolCoeff_le_dtNorm hW l y) hσ
    obtain ⟨I, hIN, hIx⟩ := frequently_lt_rhoInterval
      ⟨dtNorm W, fun l ↦ norm_symbolCoeff_le_dtNorm hW l x⟩ hσ N
    have hIy : symbolRhoInterval W y I ≤ symbolRho W y + σ := by
      simpa only [symbolRhoInterval_def, symbolRho_def] using hN I hIN
    have hIx' : symbolRho W x - σ < symbolRhoInterval W x I := by
      simpa only [symbolRhoInterval_def, symbolRho_def] using hIx
    have hdiff := (abs_lt.1 (hequi I x y hxy)).2
    dsimp [σ] at hIy hIx' hdiff
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hbound a b hab], by linarith [hbound b a hba]⟩

end EquicontinuityAndContinuity

section LocalApproximation

private lemma hasSum_diagSlice_apply {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (f : L2T) :
    HasSum (fun k : ℤ ↦ fourierLp (T := 2 * Real.pi) ∞ k • diagSliceConvOp W k f) (W f) := by
  have hc_sum : Summable (diagBound W) := (isDiagonalType_def W).1 hW
  have hterm_norm : ∀ k : ℤ,
      ‖fourierLp (T := 2 * Real.pi) ∞ k • diagSliceConvOp W k f‖ ≤ diagBound W k * ‖f‖ := by
    intro k
    rw [norm_fourierLp_smul]
    exact (diagSliceConvOp W k).le_opNorm f |>.trans_eq (by rw [norm_diagSliceConvOp])
  have hsum_vec : Summable fun k : ℤ ↦
      fourierLp (T := 2 * Real.pi) ∞ k • diagSliceConvOp W k f :=
    .of_norm_bounded (hc_sum.mul_right ‖f‖) hterm_norm
  obtain ⟨g, hg⟩ := hsum_vec
  suffices hg_eq : g = W f by rwa [← hg_eq]
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective
  ext l
  let φ : L2T →L[ℂ] ℂ := innerSL ℂ (fourierBasis (T := 2 * Real.pi) l)
  have hφ : ∀ h : L2T, φ h = fourierCoeff h l := fun h ↦ by
    simp only [φ, innerSL_apply_apply, ← fourierBasis_repr, HilbertBasis.repr_apply_apply]
  have hsum_coeff := φ.hasSum hg
  rw [hφ g] at hsum_coeff
  have hcongr : (fun k : ℤ ↦ φ (fourierLp (T := 2 * Real.pi) ∞ k • diagSliceConvOp W k f)) =
      fun k : ℤ ↦ matElem W l (l - k) * fourierCoeff f (l - k) := by
    ext k
    rw [hφ, TauCeti.fourierCoeff_fourierLp_smul, diagSliceConvOp_def, fourierCoeff_convOp,
      diagSliceCoeff_apply, add_sub_cancel]
  rw [hcongr] at hsum_coeff
  rw [fourierBasis_repr, fourierBasis_repr, hsum_coeff.tsum_eq.symm,
    fourierCoeff_apply_eq_tsum_matElem]
  exact (Equiv.subLeft l).tsum_eq (fun j ↦ matElem W l j * fourierCoeff f j)

private lemma hasSum_symbolConvOp_apply {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (a : AddCircle (2 * Real.pi)) (f : L2T) :
    HasSum (fun k : ℤ ↦
        fourierLp (T := 2 * Real.pi) ∞ k •
          diagSliceConvOp W k (fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f)))
      (symbolConvOp W hW a f) := by
  have hc_sum : Summable (diagBound W) := (isDiagonalType_def W).1 hW
  have hterm_norm : ∀ k : ℤ,
      ‖fourierLp (T := 2 * Real.pi) ∞ k •
        diagSliceConvOp W k (fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f))‖ ≤
        diagBound W k * ‖f‖ := by
    intro k
    rw [norm_fourierLp_smul]
    calc
      ‖diagSliceConvOp W k (fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f))‖
          ≤ ‖diagSliceConvOp W k‖ * ‖fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f)‖ :=
        (diagSliceConvOp W k).le_opNorm _
      _ = diagBound W k * ‖f‖ := by
        rw [norm_diagSliceConvOp, norm_fourierLp_smul, norm_smul, norm_fourier_eq_one, one_mul]
  have hsum_vec : Summable fun k : ℤ ↦
      fourierLp (T := 2 * Real.pi) ∞ k •
        diagSliceConvOp W k (fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f)) :=
    .of_norm_bounded (hc_sum.mul_right ‖f‖) hterm_norm
  obtain ⟨g, hg⟩ := hsum_vec
  suffices hg_eq : g = symbolConvOp W hW a f by rwa [← hg_eq]
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective
  ext l
  let φ : L2T →L[ℂ] ℂ := innerSL ℂ (fourierBasis (T := 2 * Real.pi) l)
  have hφ : ∀ h : L2T, φ h = fourierCoeff h l := fun h ↦ by
    simp only [φ, innerSL_apply_apply, ← fourierBasis_repr, HilbertBasis.repr_apply_apply]
  have hsum_coeff := φ.hasSum hg
  rw [hφ g] at hsum_coeff
  have hfc_smul : ∀ (c : ℂ) (h : L2T) (m : ℤ),
      fourierCoeff (c • h) m = c * fourierCoeff h m := fun c h m ↦ by
    rw [← fourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      fourierBasis_repr]
  have hcongr : (fun k : ℤ ↦ φ (fourierLp (T := 2 * Real.pi) ∞ k •
        diagSliceConvOp W k (fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f)))) =
      fun k : ℤ ↦ (matElem W l (l - k) * fourier k a) * fourierCoeff f l := by
    ext k
    rw [hφ, TauCeti.fourierCoeff_fourierLp_smul, diagSliceConvOp_def, fourierCoeff_convOp,
      diagSliceCoeff_apply, TauCeti.fourierCoeff_fourierLp_smul, hfc_smul,
      add_sub_cancel, sub_neg_eq_add, sub_add_cancel]
    ring
  rw [hcongr] at hsum_coeff
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_symbolConvOp,
    symbolCoeff_eq_tsum_diag W l a, ← tsum_mul_right, hsum_coeff.tsum_eq]

private lemma norm_sub_finset_sum_le_tail {IK : Finset ℤ} {c : ℤ → ℝ} (hc_sum : Summable c)
    (hc_nonneg : ∀ k, 0 ≤ c k) {w : ℤ → L2T} {S : L2T} (hw_has : HasSum w S) {M : ℝ}
    (hM0 : 0 ≤ M) (hw_norm : ∀ k, ‖w k‖ ≤ c k * M) :
    ‖S - ∑ k ∈ IK, w k‖ ≤ (∑' k : ℤ, ((IK : Set ℤ)ᶜ).indicator c k) * M := by
  let tailC : ℤ → ℝ := ((IK : Set ℤ)ᶜ).indicator c
  have htailC_sum : Summable tailC :=
    .of_nonneg_of_le (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nonneg _) k)
      (fun k ↦ by by_cases hk : k ∈ (IK : Set ℤ) <;> simp [tailC, hk, hc_nonneg k]) hc_sum
  have hfin_eq : ∑ k ∈ IK, (IK : Set ℤ).indicator w k = ∑ k ∈ IK, w k :=
    Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem hk w
  have hfin : HasSum ((IK : Set ℤ).indicator w) (∑ k ∈ IK, w k) := by
    rw [← hfin_eq]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ Set.indicator_of_notMem hk w
  have hrem : HasSum (((IK : Set ℤ)ᶜ).indicator w) (S - ∑ k ∈ IK, w k) :=
    (hw_has.sub hfin).congr_fun fun k ↦ by by_cases hk : k ∈ (IK : Set ℤ) <;> simp [hk]
  have hpt : ∀ k : ℤ, ‖((IK : Set ℤ)ᶜ).indicator w k‖ ≤ tailC k * M := fun k ↦ by
    by_cases hk : k ∈ (IK : Set ℤ)ᶜ
    · rw [Set.indicator_of_mem hk, show tailC k = c k from Set.indicator_of_mem hk c]
      exact hw_norm k
    · rw [Set.indicator_of_notMem hk, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hc_nonneg _) k) hM0
  have hrem_norm : Summable fun k : ℤ ↦ ‖((IK : Set ℤ)ᶜ).indicator w k‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (htailC_sum.mul_right M)
  rw [← hrem.tsum_eq]
  calc
    ‖∑' k : ℤ, ((IK : Set ℤ)ᶜ).indicator w k‖
        ≤ ∑' k : ℤ, ‖((IK : Set ℤ)ᶜ).indicator w k‖ := norm_tsum_le_tsum_norm hrem_norm
    _ ≤ ∑' k : ℤ, tailC k * M := hrem_norm.tsum_le_tsum hpt (htailC_sum.mul_right M)
    _ = (∑' k : ℤ, tailC k) * M := tsum_mul_right

/-- **Lemma `lem:Wf-L*f` (`\label{Wf-L*f}`)** on closed balls: if `W ∈ 𝒟𝒯` and `σ > 0`, there
exists `ε₀ > 0` depending only on `W` and `σ` (independent of `a` and `Y`) such that for any
`0 ≤ ε ≤ ε₀`, any `a ∈ 𝕋`, any measurable `Y ⊆ Metric.closedBall a ε`, and any `f ∈ L²(𝕋)` with
`π_Y f = f`, one has `‖W f - Conv_{L_a} f‖ ≤ 3 σ ‖f‖`. -/
theorem norm_sub_symbolConvOp_le_closedBall {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      ∀ (a : AddCircle (2 * Real.pi)) {Y : Set (AddCircle (2 * Real.pi))}
        (hY : MeasurableSet Y), Y ⊆ Metric.closedBall a ε →
        ∀ {f : L2T}, projSet AddCircle.haarAddCircle hY f = f →
          ‖W f - symbolConvOp W hW a f‖ ≤ 3 * σ * ‖f‖ := by
  classical
  let c := diagBound W
  let bc := dtNorm W
  have hc_sum : Summable c := (isDiagonalType_def W).1 hW
  have hc_nonneg : ∀ s, 0 ≤ c s := diagBound_nonneg W
  have hbc_nonneg : 0 ≤ bc := dtNorm_nonneg W
  have hbc_eq : bc = ∑' s : ℤ, c s := dtNorm_def W
  obtain ⟨K, hK_nat_pos, _, htail_lt⟩ := exists_symm_tail_lt hc_sum hc_nonneg hσ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK_nat_pos
  let IK : Finset ℤ := (IntInterval.symm K).toFinset
  have htail_le : ∑' k : ℤ, ((IK : Set ℤ)ᶜ).indicator c k ≤ σ := htail_lt.le
  let ε₀ : ℝ := σ / ((K : ℝ) * (bc + 1))
  have hε₀_pos : 0 < ε₀ := div_pos hσ (by positivity)
  refine ⟨ε₀, hε₀_pos, fun {ε} hε0 hε a {Y} hY hYsub {f} hf ↦ ?_⟩
  let u : ℤ → L2T := fun k ↦ fourierLp (T := 2 * Real.pi) ∞ k • diagSliceConvOp W k f
  let v : ℤ → L2T := fun k ↦
    fourierLp (T := 2 * Real.pi) ∞ k •
      diagSliceConvOp W k (fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f))
  let WK : L2T := ∑ k ∈ IK, u k
  let LaK : L2T := ∑ k ∈ IK, v k
  have hcutoff1 : ‖W f - WK‖ ≤ σ * ‖f‖ :=
    (norm_sub_finset_sum_le_tail hc_sum hc_nonneg (hasSum_diagSlice_apply hW f) (norm_nonneg f)
      fun k ↦ by
        change ‖fourierLp (T := 2 * Real.pi) ∞ k • diagSliceConvOp W k f‖ ≤ c k * ‖f‖
        rw [norm_fourierLp_smul]
        exact (diagSliceConvOp W k).le_opNorm f |>.trans_eq (by rw [norm_diagSliceConvOp])).trans
      (mul_le_mul_of_nonneg_right htail_le (norm_nonneg f))
  have hcutoff2 : ‖LaK - symbolConvOp W hW a f‖ ≤ σ * ‖f‖ := by
    rw [norm_sub_rev]
    refine (norm_sub_finset_sum_le_tail hc_sum hc_nonneg (hasSum_symbolConvOp_apply hW a f)
      (norm_nonneg f) fun k ↦ ?_).trans (mul_le_mul_of_nonneg_right htail_le (norm_nonneg f))
    change ‖fourierLp (T := 2 * Real.pi) ∞ k •
      diagSliceConvOp W k (fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f))‖ ≤ c k * ‖f‖
    rw [norm_fourierLp_smul]
    exact ((diagSliceConvOp W k).le_opNorm _).trans_eq
      (by rw [norm_diagSliceConvOp, norm_fourierLp_smul, norm_smul, norm_fourier_eq_one, one_mul])
  have hmid : ‖WK - LaK‖ ≤ σ * ‖f‖ := by
    have hterm_le : ∀ k ∈ IK, ‖u k - v k‖ ≤ c k * ((K : ℝ) * ε * ‖f‖) := by
      intro k hk
      rw [IntInterval.mem_toFinset_iff, IntInterval.symm_lo, IntInterval.symm_hi] at hk
      have hk_norm : ‖k‖ ≤ (K : ℝ) := by
        rw [Int.norm_eq_abs, abs_le]
        exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      have hdiff_eq : u k - v k = fourierLp (T := 2 * Real.pi) ∞ k •
          diagSliceConvOp W k (f - fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f)) := by
        dsimp only [u, v]
        rw [← Lp.multiplicationOperator_apply (E := ℂ) (fourierLp (T := 2 * Real.pi) ∞ k),
          ← Lp.multiplicationOperator_apply (E := ℂ) (fourierLp (T := 2 * Real.pi) ∞ k),
          ← Lp.multiplicationOperator_apply (E := ℂ) (fourierLp (T := 2 * Real.pi) ∞ k),
          ← map_sub, ← map_sub]
      rw [hdiff_eq, norm_fourierLp_smul]
      have hloc := norm_sub_fourier_translate_le hε0 hY hYsub hf (-k)
      rw [neg_neg, norm_neg] at hloc
      calc
        ‖diagSliceConvOp W k (f - fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f))‖
            ≤ c k * ‖f - fourierLp (T := 2 * Real.pi) ∞ (-k) • (fourier k a • f)‖ :=
          ((diagSliceConvOp W k).le_opNorm _).trans_eq (by rw [norm_diagSliceConvOp])
        _ ≤ c k * (‖k‖ * ε * ‖f‖) := mul_le_mul_of_nonneg_left hloc (hc_nonneg k)
        _ ≤ c k * ((K : ℝ) * ε * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hk_norm hε0) (norm_nonneg f))
            (hc_nonneg k)
    have hsum_c : ∑ k ∈ IK, c k ≤ bc := hbc_eq ▸ hc_sum.sum_le_tsum IK fun _ _ ↦ hc_nonneg _
    have hεK_bc : bc * ((K : ℝ) * ε) ≤ σ := by
      calc
        bc * ((K : ℝ) * ε) ≤ (bc + 1) * ((K : ℝ) * ε₀) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one)
            (mul_le_mul_of_nonneg_left hε hK_pos.le) (by positivity) (by positivity)
        _ = σ := by dsimp [ε₀]; field_simp
    calc
      ‖WK - LaK‖ = ‖∑ k ∈ IK, (u k - v k)‖ := by dsimp [WK, LaK]; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ k ∈ IK, ‖u k - v k‖ := norm_sum_le IK _
      _ ≤ ∑ k ∈ IK, c k * ((K : ℝ) * ε * ‖f‖) := Finset.sum_le_sum hterm_le
      _ = (∑ k ∈ IK, c k) * ((K : ℝ) * ε * ‖f‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ bc * ((K : ℝ) * ε * ‖f‖) := mul_le_mul_of_nonneg_right hsum_c (by positivity)
      _ = (bc * ((K : ℝ) * ε)) * ‖f‖ := by ring
      _ ≤ σ * ‖f‖ := mul_le_mul_of_nonneg_right hεK_bc (norm_nonneg f)
  calc
    ‖W f - symbolConvOp W hW a f‖
        = ‖(W f - WK) + (WK - LaK) + (LaK - symbolConvOp W hW a f)‖ := by abel_nf
    _ ≤ (‖W f - WK‖ + ‖WK - LaK‖) + ‖LaK - symbolConvOp W hW a f‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ σ * ‖f‖ + σ * ‖f‖ + σ * ‖f‖ := add_le_add (add_le_add hcutoff1 hmid) hcutoff2
    _ = 3 * σ * ‖f‖ := by ring

/-- **Lemma `lem:Wf-L*f` (`\label{Wf-L*f}`)**: if `W ∈ 𝒟𝒯` and `σ > 0`, there exists `ε₀ > 0`
depending only on `W` and `σ` (independent of `a` and `Y`) such that for any `0 < ε ≤ ε₀`, any
`a ∈ 𝕋`, any measurable `Y ⊆ Metric.ball a ε`, and any `f ∈ L²(𝕋)` with `π_Y f = f`, one has
`‖W f - Conv_{L_a} f‖ ≤ 3 σ ‖f‖`. -/
theorem norm_sub_symbolConvOp_le {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (a : AddCircle (2 * Real.pi)) {Y : Set (AddCircle (2 * Real.pi))}
        (hY : MeasurableSet Y), Y ⊆ Metric.ball a ε →
        ∀ {f : L2T}, projSet AddCircle.haarAddCircle hY f = f →
          ‖W f - symbolConvOp W hW a f‖ ≤ 3 * σ * ‖f‖ := by
  obtain ⟨ε₀, hε₀_pos, hbd⟩ := norm_sub_symbolConvOp_le_closedBall hW hσ
  exact ⟨ε₀, hε₀_pos, fun hε_pos hε a Y hY hYsub f hf ↦
    hbd hε_pos.le hε a hY (hYsub.trans Metric.ball_subset_closedBall) hf⟩

end LocalApproximation

section DiagonalFormula

private lemma abs_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E] (u v : E) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have h1 : |‖u‖ ^ 2 - ‖v‖ ^ 2| = (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| := by
    rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) from by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v)
    (add_nonneg (norm_nonneg u) (norm_nonneg v))

/-- For any diagonal-type operator `W`, the local concentration function `θ(a)` on `AddCircle (2π)`
coincides pointwise with `ρ(L_a)`. -/
theorem thetaFn_eq_symbolRho {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    thetaFn (AddCircle.haarAddCircle (T := 2 * Real.pi)) W = symbolRho W := by
  ext a
  have htend_W : Tendsto
      (thetaEps (AddCircle.haarAddCircle (T := 2 * Real.pi)) W a)
      (𝓝[>] 0)
      (𝓝 (thetaFn (AddCircle.haarAddCircle (T := 2 * Real.pi)) W a)) :=
    tendsto_thetaEps_nhdsGT _ W a
  refine tendsto_nhds_unique htend_W ?_
  have htend_La : Tendsto
      (fun ε : ℝ ↦ ‖symbolConvOp W hW a ∘L
        projSet (AddCircle.haarAddCircle (T := 2 * Real.pi))
          (measurableSet_ball (x := a) (ε := ε))‖ ^ 2)
      (𝓝[>] 0)
      (𝓝 (symbolRho W a)) := by
    simp only [symbolConvOp_def, symbolRho_def]
    exact tendsto_norm_convOp_projSet_ball_sq (fun l ↦ symbolCoeff W l a) _ a
  rw [Metric.tendsto_nhdsWithin_nhds] at htend_La ⊢
  intro δ hδ
  let M : ℝ := 2 * dtNorm W + 1
  have hM_pos : 0 < M := by linarith [dtNorm_nonneg W]
  let σ : ℝ := δ / (6 * M)
  have hσ_pos : 0 < σ := by positivity
  obtain ⟨ε₁, hε₁_pos, hLa⟩ := htend_La (δ / 2) (half_pos hδ)
  obtain ⟨ε₂, hε₂_pos, happrox⟩ := norm_sub_symbolConvOp_le hW hσ_pos
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun {ε} hε_pos hdist ↦ ?_⟩
  have hε0 : 0 < ε := hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hdist
  have hdist₁ : dist ε 0 < ε₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact hdist.trans_le (min_le_left _ _)
  have hε_le₂ : ε ≤ ε₂ := hdist.le.trans (min_le_right _ _)
  let P := projSet (AddCircle.haarAddCircle (T := 2 * Real.pi))
    (measurableSet_ball (x := a) (ε := ε))
  let A := W ∘L P
  let B := symbolConvOp W hW a ∘L P
  have hop_diff : ‖A - B‖ ≤ 3 * σ := by
    refine opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hfix : P (P f) = P f :=
      congrArg (· f) (isIdempotentElem_projSet _ (measurableSet_ball (x := a) (ε := ε)))
    calc
      ‖(A - B) f‖ = ‖W (P f) - symbolConvOp W hW a (P f)‖ := by simp [A, B]
      _ ≤ 3 * σ * ‖P f‖ := happrox hε0 hε_le₂ a measurableSet_ball Subset.rfl hfix
      _ ≤ 3 * σ * ‖f‖ := mul_le_mul_of_nonneg_left
        (norm_projSet_apply_le _ _ f) (by positivity)
  have hA_le : ‖A‖ ≤ dtNorm W :=
    (norm_comp_projSet_le _ W _).trans (norm_le_dtNorm hW)
  have hB_le : ‖B‖ ≤ dtNorm W :=
    (norm_comp_projSet_le _ (symbolConvOp W hW a) _).trans (norm_symbolConvOp_le_dtNorm W hW a)
  have hsq_diff : |‖A‖ ^ 2 - ‖B‖ ^ 2| < δ / 2 := by
    calc
      |‖A‖ ^ 2 - ‖B‖ ^ 2| ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := abs_norm_sq_sub_le A B
      _ ≤ (2 * dtNorm W) * (3 * σ) :=
        mul_le_mul (by linarith) hop_diff (norm_nonneg _) (by linarith [dtNorm_nonneg W])
      _ < M * (3 * σ) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (by positivity)
      _ = δ / 2 := by dsimp [σ]; field_simp; ring
  have hB_rho := hLa hε_pos hdist₁
  rw [Real.dist_eq] at hB_rho ⊢
  rw [thetaEps_def]
  change |‖A‖ ^ 2 - symbolRho W a| < δ
  calc
    |‖A‖ ^ 2 - symbolRho W a|
        = |(‖A‖ ^ 2 - ‖B‖ ^ 2) + (‖B‖ ^ 2 - symbolRho W a)| := by ring_nf
    _ ≤ |‖A‖ ^ 2 - ‖B‖ ^ 2| + |‖B‖ ^ 2 - symbolRho W a| := abs_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hsq_diff hB_rho
    _ = δ := add_halves δ

/-- Every diagonal-type operator on `L²(𝕋)` satisfies Condition **C1**. -/
theorem conditionC1_of_isDiagonalType {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    ConditionC1 (AddCircle.haarAddCircle (T := 2 * Real.pi)) W := by
  rw [conditionC1_iff, thetaFn_eq_symbolRho hW]
  exact continuous_symbolRho hW

/-- Every diagonal-type operator on `L²(𝕋)` satisfies Condition **C2**. -/
theorem conditionC2_of_isDiagonalType {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    ConditionC2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) W := by
  rw [conditionC2_iff]
  let S : ℝ → Set ℝ := fun ε ↦
    {η : ℝ | 0 ≤ η ∧
      ∀ ⦃O : Set (AddCircle (2 * Real.pi))⦄, (hO : IsOpen O) → Metric.diam O ≤ ε →
        ∀ x ∈ O, ∃ f : L2T,
          projSet AddCircle.haarAddCircle hO.measurableSet f = f ∧
          (∀ᵐ y ∂AddCircle.haarAddCircle, y ∈ O → (1 / 2 : ℝ) < ‖f y‖ ∧ ‖f y‖ < (1 / 2 : ℝ)⁻¹) ∧
          |‖W f‖ ^ 2 - symbolRho W x * ‖f‖ ^ 2| ≤ η * ‖f‖ ^ 2}
  have hS_ne : ∀ ε : ℝ, (S ε).Nonempty := fun ε ↦ by
    refine ⟨dtNorm W ^ 2, sq_nonneg _, fun O hO _ x _ ↦ ?_⟩
    let f : L2T := indicatorConstLp 2 hO.measurableSet
      (measure_ne_top (AddCircle.haarAddCircle (T := 2 * Real.pi)) O) (1 : ℂ)
    have hf_proj : projSet AddCircle.haarAddCircle hO.measurableSet f = f :=
      projSet_apply_indicatorConstLp _ hO.measurableSet hO.measurableSet Subset.rfl (1 : ℂ)
    have hWf_sq : ‖W f‖ ^ 2 ≤ dtNorm W ^ 2 * ‖f‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_dtNorm hW f) 2).trans_eq (mul_pow _ _ 2)
    have hrho_sq : symbolRho W x * ‖f‖ ^ 2 ≤ dtNorm W ^ 2 * ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (symbolRho_le_dtNorm_sq hW x) (sq_nonneg _)
    refine ⟨f, hf_proj, ?_, ?_⟩
    · filter_upwards [indicatorConstLp_coeFn
          (μ := AddCircle.haarAddCircle (T := 2 * Real.pi)) (p := 2) (hs := hO.measurableSet)
          (hμs := measure_ne_top _ O) (c := (1 : ℂ))] with y hy hyO
      rw [hy, Set.indicator_of_mem hyO, norm_one]
      norm_num
    · rw [abs_le]
      exact ⟨by linarith [sq_nonneg ‖W f‖],
        by linarith [mul_nonneg (symbolRho_nonneg hW x) (sq_nonneg ‖f‖)]⟩
  have hS_bdd : ∀ ε : ℝ, BddBelow (S ε) := fun _ ↦ ⟨0, fun _ h ↦ h.1⟩
  let γ : ℝ → ℝ := fun ε ↦ sInf (S ε) + max ε 0
  refine ⟨1 / 2, by norm_num, γ, ?_, fun {ε} hε {O} hO hO_diam x hxO ↦ ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    let M : ℝ := 2 * dtNorm W + 1
    have hM_pos : 0 < M := by linarith [dtNorm_nonneg W]
    let σ : ℝ := δ / (12 * M)
    have hσ_pos : 0 < σ := by positivity
    obtain ⟨ε_app, hε_app_pos, happrox⟩ := norm_sub_symbolConvOp_le_closedBall hW hσ_pos
    have hconv_pt : ∀ z : AddCircle (2 * Real.pi),
        ∃ ε_z > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε_z →
          ∀ {Y : Set (AddCircle (2 * Real.pi))} (hY : MeasurableSet Y),
            Y ⊆ Metric.closedBall z ε →
            ∀ {f : L2T}, projSet AddCircle.haarAddCircle hY f = f →
              ‖symbolConvOp W hW z f‖ ^ 2 ≤ (symbolRho W z + δ / 8) * ‖f‖ ^ 2 := by
      intro z
      obtain ⟨ε_z, hε_z_pos, hbd⟩ := norm_convOp_projSet_sq_le_closedBall
        (fun l ↦ symbolCoeff W l z) ⟨dtNorm W, fun l ↦ norm_symbolCoeff_le_dtNorm hW l z⟩
        (show 0 < δ / 8 by positivity)
      refine ⟨ε_z, hε_z_pos, fun hε0 hε Y hY hYsub f hf ↦ ?_⟩
      simpa only [symbolConvOp_def, symbolRho_def] using hbd hε0 hε z hY hYsub hf
    choose r hr_pos hr_ub using hconv_pt
    obtain ⟨δ_rho, hδ_rho_pos, hrho_cont⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (continuous_symbolRho hW))
      (δ / 8) (by positivity)
    let rad : AddCircle (2 * Real.pi) → ℝ := fun z ↦ min (r z / 2) (min δ_rho ε_app)
    have hrad_pos : ∀ z, 0 < rad z := fun z ↦
      lt_min (half_pos (hr_pos z)) (lt_min hδ_rho_pos hε_app_pos)
    obtain ⟨t, htcov⟩ := isCompact_univ.elim_finite_subcover
      (fun z : AddCircle (2 * Real.pi) ↦ Metric.ball z (rad z / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos (hrad_pos x))⟩)
    have ht_ne : t.Nonempty := by
      have hmem := htcov (Set.mem_univ (0 : AddCircle (2 * Real.pi)))
      obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.1 hmem
      exact ⟨z, hz⟩
    obtain ⟨z₀, _, hz₀_min⟩ := t.exists_min_image (fun z ↦ rad z / 2) ht_ne
    let ε_cov : ℝ := rad z₀ / 2
    have hε_cov_pos : 0 < ε_cov := half_pos (hrad_pos z₀)
    let ε_lim : ℝ := min ε_app (min ε_cov (δ / 2))
    have hε_lim_pos : 0 < ε_lim := lt_min hε_app_pos (lt_min hε_cov_pos (half_pos hδ))
    refine ⟨ε_lim, hε_lim_pos, fun {ε} hε_pos hdist ↦ ?_⟩
    have hε0 : 0 < ε := hε_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hdist
    have hε_le_app : ε ≤ ε_app := hdist.le.trans (min_le_left _ _)
    have hε_le_cov : ε ≤ ε_cov := hdist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε_lt_half : ε < δ / 2 := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmem_S : δ / 2 ∈ S ε := by
      refine ⟨by positivity, fun O hO hO_diam x hxO ↦ ?_⟩
      have hO_pos : 0 < AddCircle.haarAddCircle O :=
        hO.measure_pos AddCircle.haarAddCircle ⟨x, hxO⟩
      obtain ⟨q, hq_lb⟩ := exists_mod_indicator_norm_convOp_sq_ge (T := 2 * Real.pi)
        (fun l ↦ symbolCoeff W l x) ⟨dtNorm W, fun l ↦ norm_symbolCoeff_le_dtNorm hW l x⟩
        hO.measurableSet hO_pos (show 0 < δ / 4 by positivity)
      let f : L2T := fourierLp (T := 2 * Real.pi) ∞ q •
        indicatorConstLp 2 hO.measurableSet
          (measure_ne_top (AddCircle.haarAddCircle (T := 2 * Real.pi)) O) (1 : ℂ)
      have hf_proj : projSet AddCircle.haarAddCircle hO.measurableSet f = f :=
        projSet_fourierLp_smul_indicatorConstLp hO.measurableSet q (1 : ℂ)
      have hLax_lb : (symbolRho W x - δ / 4) * ‖f‖ ^ 2 ≤ ‖symbolConvOp W hW x f‖ ^ 2 := by
        simpa only [symbolConvOp_def, symbolRho_def] using hq_lb
      have hO_sub_x : O ⊆ Metric.closedBall x ε := fun y hy ↦ by
        rw [Metric.mem_closedBall]
        have hbd : Bornology.IsBounded O := isCompact_univ.isBounded.subset (Set.subset_univ O)
        exact (Metric.dist_le_diam_of_mem hbd hy hxO).trans hO_diam
      obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.1 (htcov (Set.mem_univ x))
      have hrad_ge : ε_cov ≤ rad z / 2 := hz₀_min z hzt
      have hxz_lt : dist x z < rad z / 2 := Metric.mem_ball.1 hxz
      have hO_sub_radz : O ⊆ Metric.closedBall z (rad z) := fun y hy ↦ by
        rw [Metric.mem_closedBall]
        have hyx : dist y x ≤ ε := Metric.mem_closedBall.1 (hO_sub_x hy)
        have h1 : ε ≤ rad z / 2 := hε_le_cov.trans hrad_ge
        linarith [dist_triangle y x z]
      have hrad_le_rz : rad z ≤ r z :=
        (min_le_left _ _).trans (half_le_self (hr_pos z).le)
      have hrad_le_app : rad z ≤ ε_app :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hLaz_ub : ‖symbolConvOp W hW z f‖ ^ 2 ≤ (symbolRho W z + δ / 8) * ‖f‖ ^ 2 :=
        hr_ub z (hrad_pos z).le hrad_le_rz hO.measurableSet hO_sub_radz hf_proj
      have hxz_rho : |symbolRho W z - symbolRho W x| < δ / 8 := by
        have hlt : dist z x < δ_rho := by
          rw [dist_comm]
          exact hxz_lt.trans_le
            ((half_le_self (hrad_pos z).le).trans ((min_le_right _ _).trans (min_le_left _ _)))
        simpa [Real.dist_eq] using hrho_cont hlt
      have hLaz_ub' : ‖symbolConvOp W hW z f‖ ^ 2 ≤ (symbolRho W x + δ / 4) * ‖f‖ ^ 2 := by
        have hrho_le : symbolRho W z + δ / 8 ≤ symbolRho W x + δ / 4 := by
          linarith [(abs_lt.1 hxz_rho).2]
        exact hLaz_ub.trans (mul_le_mul_of_nonneg_right hrho_le (sq_nonneg _))
      have hWf_le : ‖W f‖ ≤ dtNorm W * ‖f‖ := norm_apply_le_dtNorm hW f
      have hLay_le : ∀ y, ‖symbolConvOp W hW y f‖ ≤ dtNorm W * ‖f‖ := fun y ↦
        (symbolConvOp W hW y).le_opNorm f |>.trans
          (mul_le_mul_of_nonneg_right (norm_symbolConvOp_le_dtNorm W hW y) (norm_nonneg f))
      have h3σM : M * (3 * σ) = δ / 4 := by dsimp [σ]; field_simp; ring
      have hdiff_sq_y : ∀ y {r_y : ℝ}, 0 ≤ r_y → r_y ≤ ε_app → O ⊆ Metric.closedBall y r_y →
          |‖W f‖ ^ 2 - ‖symbolConvOp W hW y f‖ ^ 2| ≤ (δ / 4) * ‖f‖ ^ 2 := by
        intro y r_y hry0 hry hO_y
        have h1 := happrox hry0 hry y hO.measurableSet hO_y hf_proj
        calc
          |‖W f‖ ^ 2 - ‖symbolConvOp W hW y f‖ ^ 2|
              ≤ (‖W f‖ + ‖symbolConvOp W hW y f‖) * ‖W f - symbolConvOp W hW y f‖ :=
            abs_norm_sq_sub_le _ _
          _ ≤ (2 * dtNorm W * ‖f‖) * (3 * σ * ‖f‖) :=
            mul_le_mul (by linarith [hLay_le y]) h1 (norm_nonneg _)
              (mul_nonneg (by linarith [dtNorm_nonneg W]) (norm_nonneg f))
          _ ≤ (M * ‖f‖) * (3 * σ * ‖f‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg f)
          _ = (M * (3 * σ)) * ‖f‖ ^ 2 := by ring
          _ = (δ / 4) * ‖f‖ ^ 2 := by rw [h3σM]
      have hdiff_x : |‖W f‖ ^ 2 - ‖symbolConvOp W hW x f‖ ^ 2| ≤ (δ / 4) * ‖f‖ ^ 2 :=
        hdiff_sq_y x hε0.le hε_le_app hO_sub_x
      have hdiff_z : |‖W f‖ ^ 2 - ‖symbolConvOp W hW z f‖ ^ 2| ≤ (δ / 4) * ‖f‖ ^ 2 :=
        hdiff_sq_y z (hrad_pos z).le hrad_le_app hO_sub_radz
      refine ⟨f, hf_proj, ?_, ?_⟩
      · filter_upwards [ae_norm_fourierLp_smul_indicatorConstLp (T := 2 * Real.pi)
            hO.measurableSet q (1 : ℂ)] with y hy hyO
        rw [hy hyO, norm_one]
        norm_num
      · rw [abs_le]
        constructor
        · have hx1 := (abs_le.1 hdiff_x).1
          linarith
        · have hz2 := (abs_le.1 hdiff_z).2
          linarith
    have hinf_le : sInf (S ε) ≤ δ / 2 := csInf_le (hS_bdd ε) hmem_S
    have hinf_nonneg : 0 ≤ sInf (S ε) := Real.sInf_nonneg fun _ h ↦ h.1
    have hγ_pos : 0 < γ ε := by
      dsimp [γ]
      rw [max_eq_left hε0.le]
      exact add_pos_of_nonneg_of_pos hinf_nonneg hε0
    have hγ_lt : γ ε < δ := by
      dsimp [γ]
      rw [max_eq_left hε0.le]
      linarith
    rwa [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
  · have hmax_pos : 0 < max ε 0 := lt_max_of_lt_left hε
    obtain ⟨η, hη_mem, hη_lt⟩ := exists_lt_of_csInf_lt (hS_ne ε)
      (lt_add_of_pos_right (sInf (S ε)) hmax_pos)
    obtain ⟨f, hf_proj, hf_mod, hf_est⟩ := hη_mem.2 hO hO_diam x hxO
    refine ⟨f, hf_proj, hf_mod, ?_⟩
    rw [congrArg (· x) (thetaFn_eq_symbolRho hW)]
    exact hf_est.trans (mul_le_mul_of_nonneg_right hη_lt.le (sq_nonneg _))

/-- **Proposition `prop:diagonal` (`\label{dimdiag}`)**: for any operator `W ∈ 𝒟𝒯` of diagonal
type on `L²(𝕋)`, `‖W‖_μ² = ∫ a, ρ(L_a) ∂haarAddCircle`. -/
theorem muNormSq_of_isDiagonalType {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    muNormSq (AddCircle.haarAddCircle (T := 2 * Real.pi)) W =
      ∫ a, symbolRho W a ∂AddCircle.haarAddCircle := by
  rw [muNormSq_eq_integral_thetaFn _ W (conditionC1_of_isDiagonalType hW)
      (conditionC2_of_isDiagonalType hW),
    thetaFn_eq_symbolRho hW]

/-- Square-root form of Proposition `prop:diagonal`:
`‖W‖_μ = √(∫ a, ρ(L_a) ∂haarAddCircle)` for `W ∈ 𝒟𝒯`. -/
theorem muNorm_of_isDiagonalType {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    muNorm (AddCircle.haarAddCircle (T := 2 * Real.pi)) W =
      Real.sqrt (∫ a, symbolRho W a ∂AddCircle.haarAddCircle) := by
  rw [muNorm_def, muNormSq_of_isDiagonalType hW]

end DiagonalFormula

section PeriodicMatrices

/-- Definition `(\ref{periodic})`: a bounded operator `W` on `L²(𝕋)` has a `τ`-periodic Fourier
matrix (`τ ∈ ℕ`) if `W_{k + τ, j + τ} = W_{k, j}` for all `j, k ∈ ℤ`. -/
def IsPeriodicMatrix (W : L2T →L[ℂ] L2T) (τ : ℕ) : Prop :=
  ∀ j k : ℤ, matElem W (k + τ) (j + τ) = matElem W k j

theorem isPeriodicMatrix_def (W : L2T →L[ℂ] L2T) (τ : ℕ) :
    IsPeriodicMatrix W τ = ∀ j k : ℤ, matElem W (k + τ) (j + τ) = matElem W k j := by
  rw [IsPeriodicMatrix]

@[simp]
theorem isPeriodicMatrix_iff (W : L2T →L[ℂ] L2T) (τ : ℕ) :
    IsPeriodicMatrix W τ ↔ ∀ j k : ℤ, matElem W (k + τ) (j + τ) = matElem W k j :=
  Iff.rfl

theorem isPeriodicMatrix_zero (τ : ℕ) : IsPeriodicMatrix (0 : L2T →L[ℂ] L2T) τ := fun _ _ ↦ by simp

theorem isPeriodicMatrix_one (τ : ℕ) : IsPeriodicMatrix (1 : L2T →L[ℂ] L2T) τ := fun _ _ ↦ by simp

theorem isPeriodicMatrix_id (τ : ℕ) : IsPeriodicMatrix (ContinuousLinearMap.id ℂ L2T) τ :=
  isPeriodicMatrix_one τ

theorem IsPeriodicMatrix.neg {W : L2T →L[ℂ] L2T} {τ : ℕ} (hW : IsPeriodicMatrix W τ) :
    IsPeriodicMatrix (-W) τ := fun j k ↦ by simp [hW j k]

theorem IsPeriodicMatrix.add {W₁ W₂ : L2T →L[ℂ] L2T} {τ : ℕ}
    (h₁ : IsPeriodicMatrix W₁ τ) (h₂ : IsPeriodicMatrix W₂ τ) :
    IsPeriodicMatrix (W₁ + W₂) τ := fun j k ↦ by simp [h₁ j k, h₂ j k]

theorem IsPeriodicMatrix.sub {W₁ W₂ : L2T →L[ℂ] L2T} {τ : ℕ}
    (h₁ : IsPeriodicMatrix W₁ τ) (h₂ : IsPeriodicMatrix W₂ τ) :
    IsPeriodicMatrix (W₁ - W₂) τ := fun j k ↦ by simp [h₁ j k, h₂ j k]

theorem IsPeriodicMatrix.smul (c : ℂ) {W : L2T →L[ℂ] L2T} {τ : ℕ} (hW : IsPeriodicMatrix W τ) :
    IsPeriodicMatrix (c • W) τ := fun j k ↦ by simp [hW j k]

/-- Closure of `τ`-periodic matrices under linear combinations `a' W' + a'' W''`. -/
theorem IsPeriodicMatrix.linearComb (c₁ c₂ : ℂ) {W₁ W₂ : L2T →L[ℂ] L2T} {τ : ℕ}
    (h₁ : IsPeriodicMatrix W₁ τ) (h₂ : IsPeriodicMatrix W₂ τ) :
    IsPeriodicMatrix (c₁ • W₁ + c₂ • W₂) τ :=
  (h₁.smul c₁).add (h₂.smul c₂)

/-- Closure of `τ`-periodic matrices under Hilbert-space adjoint `W*`. -/
theorem IsPeriodicMatrix.adjoint {W : L2T →L[ℂ] L2T} {τ : ℕ} (hW : IsPeriodicMatrix W τ) :
    IsPeriodicMatrix (ContinuousLinearMap.adjoint W) τ := fun j k ↦ by simp [hW k j]

/-- Closure of `τ`-periodic matrices under operator composition `W₁ ∘L W₂`. -/
theorem IsPeriodicMatrix.comp {W₁ W₂ : L2T →L[ℂ] L2T} {τ : ℕ}
    (h₁ : IsPeriodicMatrix W₁ τ) (h₂ : IsPeriodicMatrix W₂ τ) :
    IsPeriodicMatrix (W₁ ∘L W₂) τ := by
  intro j k
  rw [matElem_comp, matElem_comp]
  refine ((Equiv.addRight (τ : ℤ)).tsum_eq
    (fun m ↦ matElem W₁ (k + τ) m * matElem W₂ m (j + τ))).symm.trans ?_
  refine tsum_congr fun m ↦ ?_
  change matElem W₁ (k + τ) (m + τ) * matElem W₂ (m + τ) (j + τ) = matElem W₁ k m * matElem W₂ m j
  rw [h₁ m k, h₂ j m]

theorem IsPeriodicMatrix.mul {W₁ W₂ : L2T →L[ℂ] L2T} {τ : ℕ}
    (h₁ : IsPeriodicMatrix W₁ τ) (h₂ : IsPeriodicMatrix W₂ τ) :
    IsPeriodicMatrix (W₁ * W₂) τ :=
  h₁.comp h₂

theorem isPeriodicMatrix_algebraMap (c : ℂ) (τ : ℕ) :
    IsPeriodicMatrix (algebraMap ℂ (L2T →L[ℂ] L2T) c) τ := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (isPeriodicMatrix_one τ).smul c

/-- The unital `*`-subalgebra of `DiagonalTypeOp` consisting of diagonal-type operators with
`τ`-periodic Fourier matrices. Equipped with the `DiagonalTypeOp` norm `dtNorm`, its carrier is
closed (`isClosed_periodicDiagonalStarSubalgebra`), so it forms a complete unital Banach
`*`-subalgebra of `DiagonalTypeOp`. (Note: the source states `C*`-subalgebra, but the `C*`-identity
fails on `DiagonalTypeOp` as documented in `DiagonalType.lean`.) -/
def periodicDiagonalStarSubalgebra (τ : ℕ) : StarSubalgebra ℂ DiagonalTypeOp where
  carrier := {x : DiagonalTypeOp | IsPeriodicMatrix x.toOp τ}
  mul_mem' {x y} hx hy := hx.mul hy
  one_mem' := isPeriodicMatrix_one τ
  add_mem' {x y} hx hy := hx.add hy
  zero_mem' := isPeriodicMatrix_zero τ
  algebraMap_mem' c := by
    change IsPeriodicMatrix (algebraMap ℂ DiagonalTypeOp c).toOp τ
    rw [DiagonalTypeOp.toOp_algebraMap]
    exact isPeriodicMatrix_algebraMap c τ
  star_mem' {x} hx := hx.adjoint

@[simp]
theorem mem_periodicDiagonalStarSubalgebra_iff (τ : ℕ) (x : DiagonalTypeOp) :
    x ∈ periodicDiagonalStarSubalgebra τ ↔ IsPeriodicMatrix x.toOp τ :=
  Iff.rfl

/-- `periodicDiagonalStarSubalgebra τ` is closed in `DiagonalTypeOp` with respect to `dtNorm`,
hence a `CompleteSpace` (unital Banach `*`-subalgebra of `DiagonalTypeOp`). -/
theorem isClosed_periodicDiagonalStarSubalgebra (τ : ℕ) :
    IsClosed (periodicDiagonalStarSubalgebra τ : Set DiagonalTypeOp) := by
  have h_eq : (periodicDiagonalStarSubalgebra τ : Set DiagonalTypeOp) =
      ⋂ j : ℤ, ⋂ k : ℤ,
        {x : DiagonalTypeOp | matElem x.toOp (k + τ) (j + τ) = matElem x.toOp k j} := by
    ext x; simp [IsPeriodicMatrix]
  rw [h_eq]
  have hcont_mat : ∀ j k : ℤ, Continuous (fun x : DiagonalTypeOp ↦ matElem x.toOp j k) :=
    fun j k ↦ continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦
      ⟨ε, hε, fun {y} hxy ↦ by
        calc
          dist (matElem y.toOp j k) (matElem x.toOp j k)
              = ‖matElem (y - x).toOp j k‖ := by
                rw [dist_eq_norm, DiagonalTypeOp.toOp_sub, matElem_sub]
          _ ≤ ‖(y - x).toOp‖ := norm_matElem_le _ j k
          _ ≤ ‖y - x‖ := DiagonalTypeOp.opNorm_toOp_le (y - x)
          _ = dist y x := (dist_eq_norm y x).symm
          _ < ε := hxy⟩
  exact isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
    isClosed_eq (hcont_mat (k + τ) (j + τ)) (hcont_mat k j)

instance instCompleteSpacePeriodicDiagonalStarSubalgebra (τ : ℕ) :
    CompleteSpace (periodicDiagonalStarSubalgebra τ) :=
  (isClosed_periodicDiagonalStarSubalgebra τ).completeSpace_coe

private lemma periodic_add_zsmul {α : Type*} (g : ℤ → α) {τ : ℕ} (hper : ∀ l : ℤ, g (l + τ) = g l)
    (l m : ℤ) : g (l + m * (τ : ℤ)) = g l := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show l + ((n : ℤ) + 1) * (τ : ℤ) = (l + (n : ℤ) * (τ : ℤ)) + τ by ring, hper, ih]
  | pred n ih =>
    have hstep := hper (l + (-(n : ℤ) - 1) * (τ : ℤ))
    rw [show l + (-(n : ℤ) - 1) * (τ : ℤ) + (τ : ℤ) = l + (-(n : ℤ)) * (τ : ℤ) by ring, ih]
      at hstep
    exact hstep.symm

/-- **Example `exa:Wperiodic` (periodicity of `w_l(a)`)**: if `(W_{k, j})` is `τ`-periodic, then
`w_{l + τ}(a) = w_l(a)` for all `l ∈ ℤ` and `a ∈ 𝕋`. -/
theorem symbolCoeff_periodic {W : L2T →L[ℂ] L2T} {τ : ℕ} (hper : IsPeriodicMatrix W τ)
    (l : ℤ) (a : AddCircle (2 * Real.pi)) :
    symbolCoeff W (l + τ) a = symbolCoeff W l a := by
  rw [symbolCoeff_eq_tsum_diag, symbolCoeff_eq_tsum_diag]
  refine tsum_congr fun k ↦ ?_
  rw [show l + (τ : ℤ) - k = (l - k) + τ by ring, hper (l - k) l]

theorem symbolCoeff_add_zsmul_periodic {W : L2T →L[ℂ] L2T} {τ : ℕ}
    (hper : IsPeriodicMatrix W τ) (l m : ℤ) (a : AddCircle (2 * Real.pi)) :
    symbolCoeff W (l + m * (τ : ℤ)) a = symbolCoeff W l a :=
  periodic_add_zsmul (fun r ↦ symbolCoeff W r a) (fun r ↦ symbolCoeff_periodic hper r a) l m

private lemma tendsto_rhoInterval_periodic {E : Type*} [NormedAddCommGroup E] (lam : ℤ → E)
    {τ : ℕ} (hτ : 0 < τ) (hper : ∀ l : ℤ, lam (l + τ) = lam l) :
    Tendsto (rhoInterval lam) IntInterval.atCardTop
      (𝓝 ((τ : ℝ)⁻¹ * ∑ r ∈ Finset.Ico (0 : ℤ) τ, ‖lam r‖ ^ 2)) := by
  have hτ_int : (0 : ℤ) < τ := Nat.cast_pos.2 hτ
  have hτ_real : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have hper_z : ∀ l m : ℤ, lam (l + m * (τ : ℤ)) = lam l := periodic_add_zsmul lam hper
  let P : ℝ := ∑ r ∈ Finset.Ico (0 : ℤ) τ, ‖lam r‖ ^ 2
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP_range : P = ∑ r ∈ Finset.range τ, ‖lam r‖ ^ 2 := by
    refine Finset.sum_bij (fun r _ ↦ r.toNat) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr; exact Finset.mem_range.2 ((Int.toNat_lt hr.1).2 hr.2)
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_Ico] at hr₁ hr₂
      simpa [Int.toNat_of_nonneg hr₁.1, Int.toNat_of_nonneg hr₂.1] using congrArg Int.ofNat h
    · intro n hn
      exact ⟨n, Finset.mem_Ico.2 ⟨Nat.cast_nonneg n, Nat.cast_lt.2 (Finset.mem_range.1 hn)⟩,
        Int.toNat_natCast n⟩
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Int.toNat_of_nonneg hr.1]
  have hunit_range : ∀ b : ℤ, ∑ n ∈ Finset.range τ, ‖lam (b + n)‖ ^ 2 = P := by
    intro b
    rw [hP_range]
    refine Finset.sum_bij (fun n _ ↦ ((b + n) % (τ : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro n _
      exact Finset.mem_range.2
        ((Int.toNat_lt (Int.emod_nonneg _ hτ_int.ne')).2 (Int.emod_lt_of_pos _ hτ_int))
    · intro n₁ hn₁ n₂ hn₂ hmod
      rw [Finset.mem_range] at hn₁ hn₂
      have hmod' : (b + n₁) % (τ : ℤ) = (b + n₂) % (τ : ℤ) := by
        simpa [Int.toNat_of_nonneg (Int.emod_nonneg _ hτ_int.ne')] using congrArg Int.ofNat hmod
      obtain ⟨m, hm⟩ := Int.ModEq.dvd (Eq.symm hmod')
      have hlt1 : (n₁ : ℤ) - n₂ < τ := by omega
      have hlt2 : -(τ : ℤ) < (n₁ : ℤ) - n₂ := by omega
      have hdiff : (n₁ : ℤ) - n₂ = (τ : ℤ) * m := by linarith
      have hm0 : m = 0 := by nlinarith
      exact Nat.cast_injective (by rw [hm0] at hdiff; linarith : (n₁ : ℤ) = n₂)
    · intro r hr
      rw [Finset.mem_range] at hr
      let d : ℤ := ((r : ℤ) - b) % τ
      have hd0 : 0 ≤ d := Int.emod_nonneg _ hτ_int.ne'
      have hdlt : d < τ := Int.emod_lt_of_pos _ hτ_int
      refine ⟨d.toNat, Finset.mem_range.2 ((Int.toNat_lt hd0).2 hdlt), ?_⟩
      rw [Int.toNat_of_nonneg hd0]
      have hdiv := Int.mul_ediv_add_emod ((r : ℤ) - b) τ
      have heq : b + d = (r : ℤ) + (-(((r : ℤ) - b) / τ)) * τ := by dsimp [d]; linarith
      rw [heq, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.2 hr), Int.toNat_natCast]
    · intro n _
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hτ_int.ne')]
      have hdiv := Int.mul_ediv_add_emod (b + n) τ
      have hk_div : b + (n : ℤ) = (b + n) % (τ : ℤ) + ((b + n) / (τ : ℤ)) * (τ : ℤ) := by linarith
      conv_lhs => rw [hk_div, hper_z]
  have hblock_range : ∀ a : ℤ, ∀ q : ℕ,
      ∑ n ∈ Finset.range (q * τ), ‖lam (a + n)‖ ^ 2 = (q : ℝ) * P := by
    intro a q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      have hshift : (∑ x ∈ Finset.range τ, ‖lam (a + ↑(q * τ + x))‖ ^ 2) =
          ∑ x ∈ Finset.range τ, ‖lam ((a + (q * τ : ℕ)) + x)‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by push_cast; ring_nf
      rw [hshift, hunit_range]
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [IntInterval.eventually_atCardTop_iff]
  let N : ℕ := Nat.ceil ((P + 1) / ε) + 1
  refine ⟨N, fun I hIN ↦ ?_⟩
  let q : ℕ := I.card / τ
  let rem : ℕ := I.card % τ
  have hcard_div : I.card = q * τ + rem := by
    have h := Nat.div_add_mod I.card τ; dsimp [q, rem]; linarith [mul_comm τ (I.card / τ)]
  have hrem_lt : rem < τ := Nat.mod_lt I.card hτ
  have hI_sum : ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2 =
      ∑ n ∈ Finset.range I.card, ‖lam (I.lo + n)‖ ^ 2 := by
    have hcard_int : (I.card : ℤ) = I.hi - I.lo + 1 := by
      rw [IntInterval.card_def]; exact Int.toNat_of_nonneg (by linarith [I.hle])
    refine Finset.sum_bij (fun k _ ↦ (k - I.lo).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [IntInterval.mem_toFinset_iff] at hk
      exact Finset.mem_range.2 ((Int.toNat_lt (by omega)).2 (by omega))
    · intro k₁ hk₁ k₂ hk₂ h
      rw [IntInterval.mem_toFinset_iff] at hk₁ hk₂
      have h' := congrArg Int.ofNat h
      simp only [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k₁ - I.lo),
        Int.toNat_of_nonneg (by omega : 0 ≤ k₂ - I.lo)] at h'
      omega
    · intro n hn
      rw [Finset.mem_range] at hn
      exact ⟨I.lo + n, (IntInterval.mem_toFinset_iff I _).2 ⟨by omega, by omega⟩, by simp⟩
    · intro k hk
      rw [IntInterval.mem_toFinset_iff] at hk
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
  have hsum_bounds : (q : ℝ) * P ≤ ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2 ∧
      ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2 ≤ ((q : ℝ) + 1) * P := by
    rw [hI_sum, hcard_div, Finset.sum_range_add, hblock_range I.lo q]
    have hrem_le_P : ∑ x ∈ Finset.range rem, ‖lam (I.lo + ↑(q * τ + x))‖ ^ 2 ≤ P := by
      have hshift : (∑ x ∈ Finset.range rem, ‖lam (I.lo + ↑(q * τ + x))‖ ^ 2) =
          ∑ x ∈ Finset.range rem, ‖lam ((I.lo + (q * τ : ℕ)) + x)‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by push_cast; ring_nf
      rw [hshift, ← hunit_range (I.lo + (q * τ : ℕ))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrem_lt.le)
        fun _ _ _ ↦ sq_nonneg _
    exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), by linarith⟩
  have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.2 I.card_pos
  have hcard_real : (I.card : ℝ) = (q : ℝ) * τ + rem := by exact_mod_cast hcard_div
  have hdiff_abs : |rhoInterval lam I - (τ : ℝ)⁻¹ * P| ≤ P / (I.card : ℝ) := by
    rw [rhoInterval_def, abs_le]
    have hrem_le : (rem : ℝ) ≤ τ := by exact_mod_cast hrem_lt.le
    constructor
    · have hmul_lb : ((τ : ℝ)⁻¹ * P - P / (I.card : ℝ)) * (I.card : ℝ) ≤ (q : ℝ) * P := by
        have hid : ((τ : ℝ)⁻¹ * P - P / (I.card : ℝ)) * (I.card : ℝ) =
            (q : ℝ) * P + P * ((rem : ℝ) / τ - 1) := by
          rw [sub_mul, div_mul_cancel₀ _ hI_pos.ne', hcard_real]; field_simp; ring
        have hfrac : (rem : ℝ) / τ - 1 ≤ 0 := by linarith [(div_le_one hτ_real).2 hrem_le]
        linarith [mul_nonpos_of_nonneg_of_nonpos hP_nonneg hfrac]
      have h2 := mul_le_mul_of_nonneg_left (hmul_lb.trans hsum_bounds.1) (inv_nonneg.2 hI_pos.le)
      have hlhs : (I.card : ℝ)⁻¹ * (((τ : ℝ)⁻¹ * P - P / (I.card : ℝ)) * (I.card : ℝ)) =
          (τ : ℝ)⁻¹ * P - P / (I.card : ℝ) := by field_simp
      linarith
    · have hmul_ub : ((q : ℝ) + 1) * P ≤
          ((τ : ℝ)⁻¹ * P + P / (I.card : ℝ)) * (I.card : ℝ) := by
        have hid : ((τ : ℝ)⁻¹ * P + P / (I.card : ℝ)) * (I.card : ℝ) =
            (q : ℝ) * P + (τ : ℝ)⁻¹ * P * rem + P := by
          rw [add_mul, div_mul_cancel₀ _ hI_pos.ne', hcard_real]; field_simp
        linarith [show 0 ≤ (τ : ℝ)⁻¹ * P * rem by positivity]
      have h2 := mul_le_mul_of_nonneg_left (hsum_bounds.2.trans hmul_ub) (inv_nonneg.2 hI_pos.le)
      have hlhs : (I.card : ℝ)⁻¹ * (((τ : ℝ)⁻¹ * P + P / (I.card : ℝ)) * (I.card : ℝ)) =
          (τ : ℝ)⁻¹ * P + P / (I.card : ℝ) := by field_simp
      linarith
  have hPN : P / (I.card : ℝ) < ε := by
    have hgt : (P + 1) / ε < (I.card : ℝ) := by
      have hceil : (P + 1) / ε ≤ (Nat.ceil ((P + 1) / ε) : ℝ) := Nat.le_ceil _
      have hN_le : (N : ℝ) ≤ I.card := Nat.cast_le.2 hIN
      push_cast [N] at hN_le
      linarith
    rw [div_lt_iff₀ hI_pos]
    linarith [(div_lt_iff₀ hε).1 hgt, mul_comm (I.card : ℝ) ε]
  rw [Real.dist_eq]
  exact hdiff_abs.trans_lt hPN

/-- **Example `exa:Wperiodic` (`\label{exa:Wperiodic}`)**: if `W` is `τ`-periodic (`τ > 0`), then
`ρ(L_a) = τ⁻¹ ∑_{l = 0}^{τ - 1} ‖w_l(a)‖²`. -/
theorem symbolRho_periodic {W : L2T →L[ℂ] L2T} {τ : ℕ} (hτ : 0 < τ)
    (hper : IsPeriodicMatrix W τ) (a : AddCircle (2 * Real.pi)) :
    symbolRho W a = (τ : ℝ)⁻¹ * ∑ l ∈ Finset.Ico (0 : ℤ) τ, ‖symbolCoeff W l a‖ ^ 2 := by
  rw [symbolRho_def, rho_def]
  exact (tendsto_rhoInterval_periodic (fun l ↦ symbolCoeff W l a) hτ
    (fun l ↦ symbolCoeff_periodic hper l a)).limsup_eq

/-- Integral formula for `‖W‖_μ²` of a `τ`-periodic diagonal-type operator (`τ > 0`). -/
theorem muNormSq_of_isDiagonalType_periodic {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    {τ : ℕ} (hτ : 0 < τ) (hper : IsPeriodicMatrix W τ) :
    muNormSq (AddCircle.haarAddCircle (T := 2 * Real.pi)) W =
      ∫ a, ((τ : ℝ)⁻¹ * ∑ l ∈ Finset.Ico (0 : ℤ) τ, ‖symbolCoeff W l a‖ ^ 2)
        ∂AddCircle.haarAddCircle := by
  rw [muNormSq_of_isDiagonalType hW]
  exact integral_congr_ae (Eventually.of_forall fun a ↦ symbolRho_periodic hτ hper a)

/-- **Example `exa:Wperiodic` (`τ = 1`, constancy of `w_l`)**: if `(W_{k, j})` is `1`-periodic,
then `w_l(a) = w_0(a)` for every `l ∈ ℤ`. -/
theorem symbolCoeff_periodic_one {W : L2T →L[ℂ] L2T} (hper : IsPeriodicMatrix W 1)
    (l : ℤ) (a : AddCircle (2 * Real.pi)) :
    symbolCoeff W l a = symbolCoeff W 0 a := by
  simpa using symbolCoeff_add_zsmul_periodic hper 0 l a

/-- **Example `exa:Wperiodic` (`τ = 1`, `ρ(L_a) = ‖w_0(a)‖²`)**: for a `1`-periodic operator `W`,
`ρ(L_a) = ‖w_0(a)‖²`. -/
theorem symbolRho_periodic_one {W : L2T →L[ℂ] L2T} (hper : IsPeriodicMatrix W 1)
    (a : AddCircle (2 * Real.pi)) :
    symbolRho W a = ‖symbolCoeff W 0 a‖ ^ 2 := by
  rw [symbolRho_periodic zero_lt_one hper a]
  have hIco : Finset.Ico (0 : ℤ) (1 : ℕ) = {0} := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hIco, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]

/-- **Example `exa:Wperiodic` (`τ = 1`, `W` is multiplication by `w_0`)**: if `W ∈ 𝒟𝒯` is
`1`-periodic, then `w_0` is continuous and `W` equals the multiplication operator by `w_0`. -/
theorem eq_multiplicationOperator_of_isPeriodicMatrix_one {W : L2T →L[ℂ] L2T}
    (hW : IsDiagonalType W) (hper : IsPeriodicMatrix W 1) :
    W = Lp.multiplicationOperator (E := ℂ)
      (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
        ⟨symbolCoeff W 0, continuous_symbolCoeff hW 0⟩) := by
  let w₀ : C(AddCircle (2 * Real.pi), ℂ) := ⟨symbolCoeff W 0, continuous_symbolCoeff hW 0⟩
  have hper_toeplitz : ∀ j k : ℤ, matElem W j k = matElem W (j - k) 0 := fun j k ↦ by
    have hshift : ∀ r : ℤ, matElem W (j - k + r) r = matElem W (j - k) 0 := fun r ↦ by
      have h := periodic_add_zsmul (fun m : ℤ ↦ matElem W (j - k + m) m)
        (fun m ↦ by
          have hm := hper m (j - k + m)
          rw [Nat.cast_one] at hm ⊢
          rwa [← add_assoc]) 0 r
      simpa using h
    simpa [sub_add_cancel] using hshift k
  have hhas_w₀ : HasSum (fun s : ℤ ↦ matElem W s 0 • fourier (T := 2 * Real.pi) s) w₀ := by
    have hc_sum : Summable (diagBound W) := (isDiagonalType_def W).1 hW
    have hnorm_sum : Summable fun s : ℤ ↦ ‖matElem W s 0 • fourier (T := 2 * Real.pi) s‖ := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hc_sum
      rw [norm_smul]
      have hfour_norm : ‖fourier (T := 2 * Real.pi) s‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).2 fun a ↦ (norm_fourier_eq_one s a).le
      exact (mul_le_mul (norm_matElem_le_diagBound W s 0) hfour_norm (norm_nonneg _)
        (diagBound_nonneg W _)).trans_eq (by simp)
    obtain ⟨g, hg⟩ := hnorm_sum.of_norm
    suffices hg_eq : g = w₀ by rwa [← hg_eq]
    ext a
    have hpt := (ContinuousMap.evalCLM ℂ a).hasSum hg
    have hw_a : w₀ a = ∑' s : ℤ, matElem W s 0 * fourier s a := by
      change symbolCoeff W 0 a = _
      rw [symbolCoeff_eq_tsum_diag W 0 a]
      exact tsum_congr fun s ↦ by rw [zero_sub, hper_toeplitz 0 (-s), zero_sub, neg_neg]
    rw [hw_a]
    exact hpt.tsum_eq.symm.trans (tsum_congr fun s ↦ by simp [smul_eq_mul])
  refine ext_matElem fun j k ↦ ?_
  rw [matElem_multiplicationOperator, fourierCoeff_toLp_infty, hper_toeplitz j k]
  let L : C(AddCircle (2 * Real.pi), ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (fourierBasis (T := 2 * Real.pi) (j - k))).comp
      (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ)
  have hL_apply : ∀ F : C(AddCircle (2 * Real.pi), ℂ), L F = fourierCoeff (⇑F) (j - k) :=
    fun F ↦ by
      change ⟪fourierBasis (T := 2 * Real.pi) (j - k),
          ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ F⟫ =
        fourierCoeff (⇑F) (j - k)
      rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_toLp]
  have hL := L.hasSum hhas_w₀
  rw [hL_apply w₀] at hL
  have hterm : ∀ s : ℤ,
      L (matElem W s 0 • fourier (T := 2 * Real.pi) s) =
        if s = j - k then matElem W (j - k) 0 else 0 := by
    intro s
    rw [map_smul, hL_apply, fourierCoeff_fourier, Pi.single_apply, smul_eq_mul]
    by_cases hs : s = j - k
    · subst hs; simp
    · have hne : j - k ≠ s := Ne.symm hs
      simp [hs, hne]
  have hsum_single : HasSum (fun s : ℤ ↦ if s = j - k then matElem W (j - k) 0 else 0)
      (matElem W (j - k) 0) :=
    hasSum_ite_eq (j - k) (matElem W (j - k) 0)
  exact (hsum_single.congr_fun hterm).unique hL

/-- **Example `exa:Wperiodic` (`τ = 1`, integral formula)**: if `W ∈ 𝒟𝒯` has a `1`-periodic
Fourier matrix, then `‖W‖_μ² = ∫ a, ‖w_0(a)‖² ∂haarAddCircle`. -/
theorem muNormSq_of_isDiagonalType_periodic_one {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W)
    (hper : IsPeriodicMatrix W 1) :
    muNormSq (AddCircle.haarAddCircle (T := 2 * Real.pi)) W =
      ∫ a, ‖symbolCoeff W 0 a‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [muNormSq_of_isDiagonalType hW]
  exact integral_congr_ae (Eventually.of_forall fun a ↦ symbolRho_periodic_one hper a)

/-- **Example `exa:Wperiodic` (`τ = 1`, `L²`-norm form)**: if `W ∈ 𝒟𝒯` has a `1`-periodic
Fourier matrix, then `‖W‖_μ² = ‖w_0‖_{L²(𝕋)}²`. -/
theorem muNormSq_of_isDiagonalType_periodic_one_eq_norm_sq {W : L2T →L[ℂ] L2T}
    (hW : IsDiagonalType W) (hper : IsPeriodicMatrix W 1) :
    muNormSq (AddCircle.haarAddCircle (T := 2 * Real.pi)) W =
      ‖ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
        ⟨symbolCoeff W 0, continuous_symbolCoeff hW 0⟩‖ ^ 2 := by
  let w₀ : C(AddCircle (2 * Real.pi), ℂ) := ⟨symbolCoeff W 0, continuous_symbolCoeff hW 0⟩
  rw [muNormSq_of_isDiagonalType_periodic_one hW hper,
    ← Lp.integral_norm_sq_eq_norm_sq (ContinuousMap.toLp (E := ℂ) 2
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ w₀)]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp
    (p := 2) (μ := AddCircle.haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℂ) w₀] with a ha
  rw [ha]
  rfl

end PeriodicMatrices

end Papers.arxiv_2112_15073
