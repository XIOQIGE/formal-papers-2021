module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Peter Mathé, "The degree of
   ill-posedness of composite linear ill-posed problems with focus on the impact of the
   non-compact Hausdorff moment operator", arXiv:2111.01036, https://arxiv.org/abs/2111.01036,
   DOI: https://doi.org/10.1553/etna_vol57s1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreBasis
public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.FractionalOperator
public import PaperLib.Analysis.Sobolev.IntervalHilbert
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Canonical Function Spaces and Operators on $(0, 1)$

This module formalizes the canonical Hilbert spaces and linear operators introduced in Section 1
(`\label{sec:intro}`, lines 145–221) and Appendix A (`\label{eq:BJ}`, line 1120) of Hofmann and
Mathé (`arXiv:2111.01036`), together with their singular-value bounds and algebraic identities.

## Main declarations

- `Papers.«arxiv-2111.01036».L2Unit`, `Papers.«arxiv-2111.01036».SeqL2`,
  `Papers.«arxiv-2111.01036».SobolevUnit`: canonical Hilbert spaces $L^2(0, 1)$,
  $\ell^2(\mathbb{N})$, and $H^k(0, 1) = W^{k,2}(0, 1)$ equipped with the 1D Hilbert structure.
- `Papers.«arxiv-2111.01036».integrationOp`,
  `Papers.«arxiv-2111.01036».singularValue_integrationOp`,
  `Papers.«arxiv-2111.01036».one_div_pi_mul_le_singularValue_integrationOp`,
  `Papers.«arxiv-2111.01036».singularValue_integrationOp_le_two_div`: Volterra integration
  operator $J : L^2(0, 1) \to L^2(0, 1)$ (`\label{eq:J}`), its exact singular values
  $\sigma_n(J) = ((n + \tfrac{1}{2})\pi)^{-1}$ via half-integer trigonometric Hilbert bases, and
  the two-sided asymptotic equivalence (`\label{eq:SVDcon}`).
- `Papers.«arxiv-2111.01036».sobolevEmbeddingOp`,
  `Papers.«arxiv-2111.01036».singularValue_sobolevEmbeddingOp_le`,
  `Papers.«arxiv-2111.01036».le_singularValue_sobolevEmbeddingOp`: Sobolev embedding
  $\mathcal{E}^{(k)} : H^k(0, 1) \hookrightarrow L^2(0, 1)$ (`\label{eq:embk}`) with upper and
  lower $O(n^{-k})$ singular-value bounds.
- `Papers.«arxiv-2111.01036».multiplicationOp`: bounded multiplication operator
  $B^{(M)} : L^2(0, 1) \to L^2(0, 1)$ (`\label{eq:multioperator}`).
- `Papers.«arxiv-2111.01036».hausdorffMomentOp`,
  `Papers.«arxiv-2111.01036».norm_hausdorffMomentOp_le_sqrt_pi`,
  `Papers.«arxiv-2111.01036».injective_hausdorffMomentOp`,
  `Papers.«arxiv-2111.01036».not_isClosed_range_hausdorffMomentOp`,
  `Papers.«arxiv-2111.01036».singularValue_comp_integrationOp_le`,
  `Papers.«arxiv-2111.01036».singularValue_hausdorff_comp_integrationOp_le_sqrt_pi`,
  `Papers.«arxiv-2111.01036».hausdorffMomentOp_comp_integrationOp_apply`: Hausdorff moment
  operator $B^{(H)} : L^2(0, 1) \to \ell^2(\mathbb{N})$ (`\label{eq:Haus}`), Schur norm bound
  $\|B^{(H)}\| \le \sqrt{\pi}$ (`\label{rem:comp-bound}`), injectivity and non-closed range,
  Remark 1 singular-value comparison, and integration-by-parts formula (`\label{eq:BJ}`).

## Source correspondence

- `HM-arxiv.tex`, Section 1 (`\label{sec:intro}`, lines 145–221)
  and Appendix A (line 1120): `\label{eq:J}`, `\label{eq:embk}`, `\label{eq:multioperator}`,
  `\label{eq:Haus}`, `\label{eq:SVDcon}`, Remark 1, and `\label{eq:BJ}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_01036

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial Real

section Carriers

/-- The Hilbert space $L^2(0, 1)$ with respect to Lebesgue measure restricted to $(0, 1)$. -/
abbrev L2Unit : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- The sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The one-dimensional $L^2$-Sobolev Hilbert space $H^k(0, 1) = W^{k,2}(0, 1)$. -/
abbrev SobolevUnit (k : ℕ) : Type :=
  TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 k

private abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_integral_unit (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma norm_l2Unit_sq_eq_intervalIntegral (x : L2Unit) :
    ‖x‖ ^ 2 = ∫ t in (0 : ℝ)..1, (x t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, sq]

private lemma inner_l2Unit_eq_intervalIntegral (x y : L2Unit) :
    ⟪x, y⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * y t := by
  rw [L2.inner_def, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integrable_continuousOn_mul_l2Unit {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (x : L2Unit) : Integrable (fun t ↦ f t * x t) unitMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ((Lp.memLp x).integrable one_le_two).bdd_mul (c := C)
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

/-- Squared-norm recursion for `SobolevUnit (k + 2)` under the 1D Hilbert structure. -/
theorem sobolevUnit_norm_sq_succ_succ (k : ℕ) (u : SobolevUnit (k + 2)) :
    ‖u‖ ^ 2 =
      ‖TauCeti.Wkp.lowerOrder (k + 1) u‖ ^ 2 + ‖TauCeti.Wkp.iteratedGradient (k + 1) u‖ ^ 2 :=
  TauCeti.Wkp.norm_sq_succ_succ_oneD MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ k u

end Carriers

section IntegrationOperator

/-- The Volterra integration operator $[J x](s) = \int_0^s x(t)\,dt$ on $L^2(0, 1)$
(`\label{eq:J}`). -/
@[expose] def integrationOp : L2Unit →L[ℝ] L2Unit :=
  TaylorSobolev.volterraIntCLM

/-- Definitional equation for `integrationOp`. -/
theorem integrationOp_def : integrationOp = TaylorSobolev.volterraIntCLM := rfl

/-- Almost-everywhere evaluation of `integrationOp x` on $(0, 1)$. -/
theorem integrationOp_coeFn_ae (x : L2Unit) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      integrationOp x s = ∫ t in Set.Ioo (0 : ℝ) s, x t :=
  TaylorSobolev.volterraIntCLM_coeFn_ae x

/-- Pointwise operator bound `‖integrationOp x‖ ≤ ‖x‖`. -/
theorem norm_integrationOp_apply_le (x : L2Unit) : ‖integrationOp x‖ ≤ ‖x‖ :=
  TaylorSobolev.norm_volterraIntCLM_le x

/-- Operator norm bound `‖integrationOp‖ ≤ 1`. -/
theorem norm_integrationOp_le : ‖integrationOp‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_integrationOp_apply_le x

private def cosHalfPiFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t)

private def sinHalfPiFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t)

/-- The half-integer cosine mode $c_n(t) = \sqrt{2}\cos((n + \tfrac{1}{2})\pi t)$ in $L^2(0, 1)$. -/
def cosHalfPiLp (n : ℕ) : L2Unit :=
  (Polynomial.memLp_of_continuousOn_Icc
    (by unfold cosHalfPiFun; fun_prop : Continuous (cosHalfPiFun n)).continuousOn).toLp
    (cosHalfPiFun n)

/-- The half-integer sine mode $s_n(t) = \sqrt{2}\sin((n + \tfrac{1}{2})\pi t)$ in $L^2(0, 1)$. -/
def sinHalfPiLp (n : ℕ) : L2Unit :=
  (Polynomial.memLp_of_continuousOn_Icc
    (by unfold sinHalfPiFun; fun_prop : Continuous (sinHalfPiFun n)).continuousOn).toLp
    (sinHalfPiFun n)

private lemma cosHalfPiLp_coeFn_ae (n : ℕ) :
    ∀ᵐ t ∂unitMeasure, cosHalfPiLp n t = cosHalfPiFun n t :=
  (Polynomial.memLp_of_continuousOn_Icc
    (by unfold cosHalfPiFun; fun_prop : Continuous (cosHalfPiFun n)).continuousOn).coeFn_toLp

private lemma sinHalfPiLp_coeFn_ae (n : ℕ) :
    ∀ᵐ t ∂unitMeasure, sinHalfPiLp n t = sinHalfPiFun n t :=
  (Polynomial.memLp_of_continuousOn_Icc
    (by unfold sinHalfPiFun; fun_prop : Continuous (sinHalfPiFun n)).continuousOn).coeFn_toLp

private lemma integral_cos_int_mul_pi (d : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.cos ((d : ℝ) * Real.pi * t) = if d = 0 then 1 else 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [hd, ↓reduceIte]
    set c : ℝ := (d : ℝ) * Real.pi
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hd) Real.pi_ne_zero
    have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := Real.cos) c
    have hmul : c * ∫ t in (0 : ℝ)..1, Real.cos ((d : ℝ) * Real.pi * t) = 0 := by
      have h1 : (∫ t in (0 : ℝ)..1, Real.cos ((d : ℝ) * Real.pi * t)) =
          ∫ t in (0 : ℝ)..1, Real.cos (c * t) :=
        intervalIntegral.integral_congr fun t _ ↦ by simp only [c, mul_assoc]
      rw [h1, hcomp, mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero]
      exact Real.sin_int_mul_pi d
    exact (mul_eq_zero.1 hmul).resolve_left hc

private lemma integral_halfPi_trig_prod (s : ℝ) (m n : ℕ) :
    ∫ t in (0 : ℝ)..1,
      (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t) +
        s * Real.cos (((m + n + 1 : ℕ) : ℝ) * Real.pi * t)) =
      if m = n then 1 else 0 := by
  have hc1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hc2 : IntervalIntegrable
      (fun t : ℝ ↦ s * Real.cos (((m + n + 1 : ℕ) : ℝ) * Real.pi * t)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_pi ((m : ℤ) - n)]
  have hpos : ((m + n + 1 : ℕ) : ℝ) = (((m + n + 1 : ℕ) : ℤ) : ℝ) := by norm_cast
  rw [hpos, integral_cos_int_mul_pi ((m + n + 1 : ℕ) : ℤ)]
  have hne : (m : ℤ) + n + 1 ≠ 0 := by omega
  have hdiff : (m : ℤ) - n = 0 ↔ m = n := by omega
  by_cases hmn : m = n
  · subst hmn; simp [hne]
  · have hd : (m : ℤ) - n ≠ 0 := fun h ↦ hmn (hdiff.1 h)
    simp [hmn, hd, hne]

/-- Orthonormality of the half-integer cosine modes $c_n$ in $L^2(0, 1)$. -/
theorem orthonormal_cosHalfPiLp : Orthonormal ℝ cosHalfPiLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
  have hae : (fun t ↦ cosHalfPiLp m t * cosHalfPiLp n t) =ᵐ[unitMeasure]
      fun t ↦ cosHalfPiFun m t * cosHalfPiFun n t := by
    filter_upwards [cosHalfPiLp_coeFn_ae m, cosHalfPiLp_coeFn_ae n] with t hm hn
    rw [hm, hn]
  rw [integral_congr_ae hae, ← intervalIntegral_eq_integral_unit]
  have hfun : (fun t ↦ cosHalfPiFun m t * cosHalfPiFun n t) =
      fun t ↦ Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t) +
        (1 : ℝ) * Real.cos (((m + n + 1 : ℕ) : ℝ) * Real.pi * t) := by
    ext t
    dsimp only [cosHalfPiFun]
    have h2 := Real.two_mul_cos_mul_cos
      (((m : ℝ) + 1 / 2) * Real.pi * t) (((n : ℝ) + 1 / 2) * Real.pi * t)
    have h1 : ((m : ℝ) + 1 / 2) * Real.pi * t - ((n : ℝ) + 1 / 2) * Real.pi * t =
        (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t := by push_cast; ring
    have h3 : ((m : ℝ) + 1 / 2) * Real.pi * t + ((n : ℝ) + 1 / 2) * Real.pi * t =
        ((m + n + 1 : ℕ) : ℝ) * Real.pi * t := by push_cast; ring
    rw [h1, h3] at h2
    calc Real.sqrt 2 * Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t) *
          (Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t))
        = (Real.sqrt 2 ^ 2) *
            (Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t) *
              Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t)) := by ring
      _ = 2 * (Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t) *
            Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t)) := by
            rw [Real.sq_sqrt (by norm_num)]
      _ = Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t) +
            (1 : ℝ) * Real.cos (((m + n + 1 : ℕ) : ℝ) * Real.pi * t) := by linarith
  rw [hfun]
  exact integral_halfPi_trig_prod 1 m n

/-- Orthonormality of the half-integer sine modes $s_n$ in $L^2(0, 1)$. -/
theorem orthonormal_sinHalfPiLp : Orthonormal ℝ sinHalfPiLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
  have hae : (fun t ↦ sinHalfPiLp m t * sinHalfPiLp n t) =ᵐ[unitMeasure]
      fun t ↦ sinHalfPiFun m t * sinHalfPiFun n t := by
    filter_upwards [sinHalfPiLp_coeFn_ae m, sinHalfPiLp_coeFn_ae n] with t hm hn
    rw [hm, hn]
  rw [integral_congr_ae hae, ← intervalIntegral_eq_integral_unit]
  have hfun : (fun t ↦ sinHalfPiFun m t * sinHalfPiFun n t) =
      fun t ↦ Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t) +
        (-1 : ℝ) * Real.cos (((m + n + 1 : ℕ) : ℝ) * Real.pi * t) := by
    ext t
    dsimp only [sinHalfPiFun]
    have h2 := Real.two_mul_sin_mul_sin
      (((m : ℝ) + 1 / 2) * Real.pi * t) (((n : ℝ) + 1 / 2) * Real.pi * t)
    have h1 : ((m : ℝ) + 1 / 2) * Real.pi * t - ((n : ℝ) + 1 / 2) * Real.pi * t =
        (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t := by push_cast; ring
    have h3 : ((m : ℝ) + 1 / 2) * Real.pi * t + ((n : ℝ) + 1 / 2) * Real.pi * t =
        ((m + n + 1 : ℕ) : ℝ) * Real.pi * t := by push_cast; ring
    rw [h1, h3] at h2
    calc Real.sqrt 2 * Real.sin (((m : ℝ) + 1 / 2) * Real.pi * t) *
          (Real.sqrt 2 * Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t))
        = (Real.sqrt 2 ^ 2) *
            (Real.sin (((m : ℝ) + 1 / 2) * Real.pi * t) *
              Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t)) := by ring
      _ = 2 * (Real.sin (((m : ℝ) + 1 / 2) * Real.pi * t) *
            Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t)) := by
            rw [Real.sq_sqrt (by norm_num)]
      _ = Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t) +
            (-1 : ℝ) * Real.cos (((m + n + 1 : ℕ) : ℝ) * Real.pi * t) := by linarith
  rw [hfun]
  exact integral_halfPi_trig_prod (-1) m n

/-- Action of `integrationOp` on the cosine basis: $J c_n = \frac{1}{(n + 1/2)\pi} s_n$. -/
theorem integrationOp_cosHalfPiLp_eq (n : ℕ) :
    integrationOp (cosHalfPiLp n) = (1 / (((n : ℝ) + 1 / 2) * Real.pi)) • sinHalfPiLp n := by
  apply Lp.ext
  filter_upwards [integrationOp_coeFn_ae (cosHalfPiLp n),
    Lp.coeFn_smul (1 / (((n : ℝ) + 1 / 2) * Real.pi)) (sinHalfPiLp n),
    sinHalfPiLp_coeFn_ae n, ae_restrict_mem measurableSet_Ioo] with s hs_int hs_smul hs_sin hsI
  rw [hs_int, hs_smul, Pi.smul_apply, smul_eq_mul, hs_sin]
  have hsub : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1, ht.2.trans hsI.2⟩
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (cosHalfPiLp_coeFn_ae n)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsI.1.le]
  set ω : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
  have hω : ω ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun u : ℝ ↦ (Real.sqrt 2 / ω) * Real.sin (ω * u)) (cosHalfPiFun n t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 := ((Real.hasDerivAt_sin (ω * t)).comp t h1).const_mul (Real.sqrt 2 / ω)
    refine h2.congr_deriv ?_
    dsimp only [cosHalfPiFun, ω]
    field_simp [hω]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by unfold cosHalfPiFun; fun_prop) 0 s)]
  dsimp only [sinHalfPiFun]
  simp only [mul_zero, Real.sin_zero, sub_zero]
  ring

private lemma cos_half_mul_cos_pow_mem_span (k : ℕ) :
    (fun t : ℝ ↦ Real.cos (Real.pi * t / 2) * (Real.cos (Real.pi * t)) ^ k) ∈
      Submodule.span ℝ (Set.range fun m : ℕ ↦ fun t : ℝ ↦
        Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t)) := by
  let S := Submodule.span ℝ (Set.range fun m : ℕ ↦ fun t : ℝ ↦
    Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t))
  induction k with
  | zero =>
    refine Submodule.subset_span ⟨0, ?_⟩
    ext t
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    congr 1; ring
  | succ k ih =>
    have hmul : (fun t : ℝ ↦ Real.cos (Real.pi * t / 2) * (Real.cos (Real.pi * t)) ^ (k + 1)) =
        fun t : ℝ ↦ Real.cos (Real.pi * t) *
          (Real.cos (Real.pi * t / 2) * (Real.cos (Real.pi * t)) ^ k) := by
      ext t; rw [pow_succ']; ring
    rw [hmul]
    refine Submodule.span_induction (p := fun f _ ↦ (fun t ↦ Real.cos (Real.pi * t) * f t) ∈ S)
      ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨m, rfl⟩
      have hlin : (fun t : ℝ ↦ Real.cos (Real.pi * t) *
          Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t)) =
          (1 / 2 : ℝ) • (fun t : ℝ ↦ Real.cos ((((m + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * t)) +
            (1 / 2 : ℝ) • (fun t : ℝ ↦ Real.cos ((((m - 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * t)) := by
        ext t
        have h2 := Real.two_mul_cos_mul_cos (Real.pi * t) (((m : ℝ) + 1 / 2) * Real.pi * t)
        have hadd : Real.pi * t + ((m : ℝ) + 1 / 2) * Real.pi * t =
            (((m + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * t := by push_cast; ring
        have hsub : Real.cos (Real.pi * t - ((m : ℝ) + 1 / 2) * Real.pi * t) =
            Real.cos ((((m - 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * t) := by
          cases m with
          | zero => congr 1; push_cast; ring
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            rw [show Real.pi * t - ((m' + 1 : ℕ) + 1 / 2 : ℝ) * Real.pi * t =
              -((((m' : ℕ) : ℝ) + 1 / 2) * Real.pi * t) by push_cast; ring, Real.cos_neg]
        rw [hadd, hsub] at h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hlin]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + 1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m - 1, rfl⟩))
    · have hz : (fun t : ℝ ↦ Real.cos (Real.pi * t) * (0 : ℝ → ℝ) t) = 0 := by ext t; simp
      rw [hz]; exact Submodule.zero_mem _
    · intro f g _ _ hf hg
      have ha : (fun t : ℝ ↦ Real.cos (Real.pi * t) * (f + g) t) =
          (fun t : ℝ ↦ Real.cos (Real.pi * t) * f t) +
            (fun t : ℝ ↦ Real.cos (Real.pi * t) * g t) := by ext t; simp [mul_add]
      rw [ha]; exact Submodule.add_mem _ hf hg
    · intro c f _ hf
      have hs : (fun t : ℝ ↦ Real.cos (Real.pi * t) * (c • f) t) =
          c • (fun t : ℝ ↦ Real.cos (Real.pi * t) * f t) := by ext t; simp; ring
      rw [hs]; exact Submodule.smul_mem _ _ hf

/-- Completeness of the half-integer cosine modes $c_n$ in $L^2(0, 1)$. -/
theorem orthogonalComplement_span_cosHalfPiLp_eq_bot :
    (Submodule.span ℝ (Set.range cosHalfPiLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have horth_cos : ∀ m : ℕ,
      ∫ t in (0 : ℝ)..1, Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t) * x t = 0 := by
    intro m
    have hm0 : ⟪cosHalfPiLp m, x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hx (cosHalfPiLp m) (Submodule.subset_span ⟨m, rfl⟩)
    rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit] at hm0
    have hae : (fun t ↦ cosHalfPiLp m t * x t) =ᵐ[unitMeasure]
        fun t ↦ Real.sqrt 2 * (Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t) * x t) := by
      filter_upwards [cosHalfPiLp_coeFn_ae m] with t ht
      rw [ht]; dsimp only [cosHalfPiFun]; ring
    rw [integral_congr_ae hae, integral_const_mul, ← intervalIntegral_eq_integral_unit] at hm0
    exact (mul_eq_zero.1 hm0).resolve_left (Real.sqrt_ne_zero'.2 (by norm_num))
  have horth_pow : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..1,
        Real.cos (Real.pi * t / 2) * (Real.cos (Real.pi * t)) ^ k * x t = 0 := by
    intro k
    have hcont : ∀ f ∈ Submodule.span ℝ (Set.range fun m : ℕ ↦ fun t : ℝ ↦
        Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t)), Continuous f := by
      intro f hf
      refine Submodule.span_induction (p := fun g _ ↦ Continuous g) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨m, rfl⟩; fun_prop
      · exact continuous_zero
      · intro _ _ _ _ hf hg; exact hf.add hg
      · intro _ _ _ hf; exact continuous_const.mul hf
    refine Submodule.span_induction (p := fun f _ ↦ ∫ t in (0 : ℝ)..1, f t * x t = 0)
      ?_ ?_ ?_ ?_ (cos_half_mul_cos_pow_mem_span k)
    · rintro _ ⟨m, rfl⟩; exact horth_cos m
    · simp
    · intro f g hmf hmg hf hg
      have hint_f : IntervalIntegrable (fun t ↦ f t * x t) MeasureTheory.volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact integrable_continuousOn_mul_l2Unit (hcont f hmf).continuousOn x
      have hint_g : IntervalIntegrable (fun t ↦ g t * x t) MeasureTheory.volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact integrable_continuousOn_mul_l2Unit (hcont g hmg).continuousOn x
      have hadd : (fun t ↦ (f + g) t * x t) = fun t ↦ f t * x t + g t * x t := by
        ext t; simp [add_mul]
      rw [hadd, intervalIntegral.integral_add hint_f hint_g, hf, hg, add_zero]
    · intro c f _ hf
      have hsmul : (fun t ↦ (c • f) t * x t) = fun t ↦ c * (f t * x t) := by
        ext t; simp [mul_assoc]
      rw [hsmul, intervalIntegral.integral_const_mul, hf, mul_zero]
  let φ₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ Real.cos (Real.pi * (t : ℝ)), by fun_prop⟩
  let A : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    Algebra.adjoin ℝ ({φ₀} : Set C(Set.Icc (0 : ℝ) 1, ℝ))
  have hA_top : A.topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A
      fun t₁ t₂ hne ↦ ?_
    refine ⟨φ₀, ⟨φ₀, Algebra.subset_adjoin rfl, rfl⟩, fun heq ↦ hne ?_⟩
    have ht1 : Real.pi * (t₁ : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le t₁.2.1, mul_le_of_le_one_right Real.pi_pos.le t₁.2.2⟩
    have ht2 : Real.pi * (t₂ : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le t₂.2.1, mul_le_of_le_one_right Real.pi_pos.le t₂.2.2⟩
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos ht1 ht2 heq))
  let extI : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  have hextI_cont : Continuous extI := continuous_projIcc
  have horth_poly : ∀ P : ℝ[X],
      ∫ t in (0 : ℝ)..1,
        Real.cos (Real.pi * t / 2) * (Polynomial.aeval φ₀ P) (extI t) * x t = 0 := by
    intro P
    have haeval : (fun t ↦ Real.cos (Real.pi * t / 2) * (Polynomial.aeval φ₀ P) (extI t) * x t) =
        fun t ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (Real.cos (Real.pi * t / 2) * (φ₀ (extI t)) ^ k * x t) := by
      ext t
      rw [Polynomial.aeval_eq_sum_range]
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [ContinuousMap.coe_smul, ContinuousMap.coe_pow, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul]
      ring
    rw [haeval, intervalIntegral.integral_finsetSum fun k _ ↦ ?_]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      have hcongr : ∫ t in (0 : ℝ)..1,
          Real.cos (Real.pi * t / 2) * (φ₀ (extI t)) ^ k * x t =
          ∫ t in (0 : ℝ)..1,
            Real.cos (Real.pi * t / 2) * (Real.cos (Real.pi * t)) ^ k * x t := by
        rw [intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hproj : (extI t : ℝ) = t :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))
        simp only [φ₀, ContinuousMap.coe_mk, hproj]
      rw [hcongr, horth_pow k, mul_zero]
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hcos : Continuous fun t : ℝ ↦ Real.cos (Real.pi * t / 2) :=
        Real.continuous_cos.comp (by fun_prop)
      have hc : Continuous fun t : ℝ ↦
          P.coeff k * (Real.cos (Real.pi * t / 2) * (φ₀ (extI t)) ^ k) :=
        continuous_const.mul (hcos.mul ((φ₀.continuous.comp hextI_cont).pow k))
      exact (integrable_continuousOn_mul_l2Unit hc.continuousOn x).congr
        (Filter.Eventually.of_forall fun t ↦ by ring)
  have horth_cont : ∀ g : C(Set.Icc (0 : ℝ) 1, ℝ),
      ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t / 2) * g (extI t) * x t = 0 := by
    intro g
    have hg_mem : g ∈ closure (A : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe, hA_top]; trivial
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq, sub_zero]
    obtain ⟨p, hpA, hdist⟩ := Metric.mem_closure_iff.1 hg_mem (ε / (‖x‖ + 1)) (by positivity)
    change p ∈ Algebra.adjoin ℝ ({φ₀} : Set C(Set.Icc (0 : ℝ) 1, ℝ)) at hpA
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hpA
    rcases hpA with ⟨P, rfl⟩
    have hdiff : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t / 2) * g (extI t) * x t =
        ∫ t in (0 : ℝ)..1,
          Real.cos (Real.pi * t / 2) * (g (extI t) - (Polynomial.aeval φ₀ P) (extI t)) * x t := by
      have hint1 : IntervalIntegrable
          (fun t ↦ Real.cos (Real.pi * t / 2) * g (extI t) * x t) MeasureTheory.volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact integrable_continuousOn_mul_l2Unit
          ((by fun_prop : Continuous fun t ↦ Real.cos (Real.pi * t / 2)).mul
            (g.continuous.comp hextI_cont)).continuousOn x
      have hint2 : IntervalIntegrable
          (fun t ↦ Real.cos (Real.pi * t / 2) * (Polynomial.aeval φ₀ P) (extI t) * x t)
          MeasureTheory.volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact integrable_continuousOn_mul_l2Unit
          ((by fun_prop : Continuous fun t ↦ Real.cos (Real.pi * t / 2)).mul
            ((Polynomial.aeval φ₀ P).continuous.comp hextI_cont)).continuousOn x
      rw [← sub_zero (∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t / 2) * g (extI t) * x t)]
      conv_lhs => rhs; rw [← horth_poly P]
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hdiff, intervalIntegral_eq_integral_unit]
    have habs_le : ‖∫ t, Real.cos (Real.pi * t / 2) *
        (g (extI t) - (Polynomial.aeval φ₀ P) (extI t)) * x t ∂unitMeasure‖ ≤
        ∫ t, (ε / (‖x‖ + 1)) * ‖x t‖ ∂unitMeasure := by
      refine norm_integral_le_of_norm_le
        (((Lp.memLp x).integrable one_le_two).norm.const_mul _) ?_
      filter_upwards with t
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hpg : |g (extI t) - (Polynomial.aeval φ₀ P) (extI t)| ≤ ε / (‖x‖ + 1) := by
        rw [abs_sub_comm]
        exact (ContinuousMap.norm_coe_le_norm (Polynomial.aeval φ₀ P - g) (extI t)).trans
          (by simpa [dist_eq_norm, norm_sub_rev] using hdist.le)
      calc |Real.cos (Real.pi * t / 2)| * |g (extI t) - (Polynomial.aeval φ₀ P) (extI t)| * ‖x t‖
          ≤ 1 * (ε / (‖x‖ + 1)) * ‖x t‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (Real.abs_cos_le_one _) hpg (abs_nonneg _) zero_le_one) (norm_nonneg _)
        _ = (ε / (‖x‖ + 1)) * ‖x t‖ := by rw [one_mul]
    rw [Real.norm_eq_abs] at habs_le
    refine habs_le.trans ?_
    rw [integral_const_mul]
    have hx_l1 : ∫ t, ‖x t‖ ∂unitMeasure ≤ ‖x‖ := by
      have hcs := abs_real_inner_le_norm
        ((memLp_const (p := 2) (μ := unitMeasure) (1 : ℝ)).toLp (fun _ ↦ 1))
        ((Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖))
      have h1 : ‖(memLp_const (p := 2) (μ := unitMeasure) (1 : ℝ)).toLp (fun _ ↦ 1)‖ = 1 := by
        have hsq :
            ‖(memLp_const (p := 2) (μ := unitMeasure) (1 : ℝ)).toLp (fun _ ↦ 1)‖ ^ 2 = 1 := by
          rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
          have hae1 : (fun t ↦ ((memLp_const (p := 2) (μ := unitMeasure) (1 : ℝ)).toLp
              (fun _ ↦ 1)) t ^ 2) =ᵐ[unitMeasure] fun _ ↦ (1 : ℝ) :=
            (memLp_const (p := 2) (μ := unitMeasure) (1 : ℝ)).coeFn_toLp.mono fun _ ht ↦ by
              dsimp only; rw [ht, one_pow]
          rw [integral_congr_ae hae1, setIntegral_const, Measure.real,
            Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one]
        nlinarith [norm_nonneg ((memLp_const (p := 2) (μ := unitMeasure) (1 : ℝ)).toLp (fun _ ↦ 1))]
      have h2 : ‖(Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖)‖ = ‖x‖ := by
        have hsq : ‖(Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_l2Unit_sq_eq_intervalIntegral, norm_l2Unit_sq_eq_intervalIntegral,
            intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit]
          refine integral_congr_ae ((Lp.memLp x).norm.coeFn_toLp.mono fun t ht ↦ ?_)
          dsimp only
          rw [ht]
          dsimp only
          rw [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg ((Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖)), norm_nonneg x]
      have h3 : inner ℝ ((memLp_const (p := 2) (μ := unitMeasure) (1 : ℝ)).toLp (fun _ ↦ 1))
          ((Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖)) = ∫ t, ‖x t‖ ∂unitMeasure := by
        rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
        refine integral_congr_ae (((memLp_const (p := 2) (μ := unitMeasure) (1 : ℝ)).coeFn_toLp.and
          (Lp.memLp x).norm.coeFn_toLp).mono fun t ⟨ht1, ht2⟩ ↦ ?_)
        dsimp only; rw [ht1, ht2, one_mul]
      rw [h1, h2, h3, one_mul] at hcs
      exact (le_abs_self _).trans hcs
    calc (ε / (‖x‖ + 1)) * ∫ t, ‖x t‖ ∂unitMeasure
        ≤ (ε / (‖x‖ + 1)) * ‖x‖ := mul_le_mul_of_nonneg_left hx_l1 (by positivity)
      _ ≤ (ε / (‖x‖ + 1)) * (‖x‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hsq_zero : ∫ t, Real.cos (Real.pi * t / 2) * (x t) ^ 2 ∂unitMeasure = 0 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq, sub_zero]
    have hd := BoundedContinuousFunction.toLp_denseRange ℝ unitMeasure ℝ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    obtain ⟨h, hh⟩ := Metric.denseRange_iff.1 hd x (ε / (‖x‖ + 1)) (by positivity)
    let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun y ↦ h (y : ℝ), h.continuous.comp continuous_subtype_val⟩
    have hg0 := horth_cont g
    rw [intervalIntegral_eq_integral_unit] at hg0
    let hLp : L2Unit := BoundedContinuousFunction.toLp 2 unitMeasure ℝ h
    have hdiff : ∫ t, Real.cos (Real.pi * t / 2) * (x t) ^ 2 ∂unitMeasure =
        ∫ t, Real.cos (Real.pi * t / 2) * (x - hLp) t * x t ∂unitMeasure := by
      have hint1 : Integrable (fun t ↦ Real.cos (Real.pi * t / 2) * (x t) ^ 2) unitMeasure := by
        refine ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)).bdd_mul
          (c := 1)
          (by fun_prop : Continuous fun t ↦ Real.cos (Real.pi * t / 2)).aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun t ↦ Real.abs_cos_le_one _
      have hint2 : Integrable (fun t ↦ Real.cos (Real.pi * t / 2) * g (extI t) * x t) unitMeasure :=
        integrable_continuousOn_mul_l2Unit
          ((by fun_prop : Continuous fun t ↦ Real.cos (Real.pi * t / 2)).mul
            (g.continuous.comp hextI_cont)).continuousOn x
      rw [← sub_zero (∫ t, Real.cos (Real.pi * t / 2) * (x t) ^ 2 ∂unitMeasure)]
      conv_lhs => rhs; rw [← hg0]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub x hLp, BoundedContinuousFunction.coeFn_toLp 2 unitMeasure ℝ h,
        ae_restrict_mem measurableSet_Ioo] with t hsub hh_ae ht
      have hproj : (extI t : ℝ) = t :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))
      have hg_val : g (extI t) = h t := by simp only [g, ContinuousMap.coe_mk, hproj]
      rw [hsub, Pi.sub_apply, hh_ae, hg_val]; ring
    rw [hdiff]
    have habs_le : |∫ t, Real.cos (Real.pi * t / 2) * (x - hLp) t * x t ∂unitMeasure| ≤
        ∫ t, ‖(x - hLp) t‖ * ‖x t‖ ∂unitMeasure := by
      have hnorm_le := norm_integral_le_of_norm_le
        (f := fun t : ℝ ↦ Real.cos (Real.pi * t / 2) * (x - hLp) t * x t)
        (g := fun t : ℝ ↦ ‖(x - hLp) t‖ * ‖x t‖)
        (((Lp.memLp (x - hLp)).integrable_mul (Lp.memLp x)).norm.congr
          (Filter.Eventually.of_forall fun t ↦ norm_mul _ _))
        (Filter.Eventually.of_forall fun t ↦ ?_)
      · simpa only [Real.norm_eq_abs] using hnorm_le
      · rw [norm_mul, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)
    refine habs_le.trans ?_
    have hcs := abs_real_inner_le_norm
      ((Lp.memLp (x - hLp)).norm.toLp (fun t ↦ ‖(x - hLp) t‖))
      ((Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖))
    have h1 : ‖(Lp.memLp (x - hLp)).norm.toLp (fun t ↦ ‖(x - hLp) t‖)‖ = ‖x - hLp‖ := by
      have hsq : ‖(Lp.memLp (x - hLp)).norm.toLp (fun t ↦ ‖(x - hLp) t‖)‖ ^ 2 = ‖x - hLp‖ ^ 2 := by
        rw [norm_l2Unit_sq_eq_intervalIntegral, norm_l2Unit_sq_eq_intervalIntegral,
          intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit]
        exact integral_congr_ae ((Lp.memLp (x - hLp)).norm.coeFn_toLp.mono fun t ht ↦ by
          dsimp only; rw [ht]; dsimp only; rw [Real.norm_eq_abs, sq_abs])
      nlinarith [norm_nonneg ((Lp.memLp (x - hLp)).norm.toLp (fun t ↦ ‖(x - hLp) t‖)),
        norm_nonneg (x - hLp)]
    have h2 : ‖(Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖)‖ = ‖x‖ := by
      have hsq : ‖(Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_l2Unit_sq_eq_intervalIntegral, norm_l2Unit_sq_eq_intervalIntegral,
          intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit]
        exact integral_congr_ae ((Lp.memLp x).norm.coeFn_toLp.mono fun t ht ↦ by
          dsimp only; rw [ht]; dsimp only; rw [Real.norm_eq_abs, sq_abs])
      nlinarith [norm_nonneg ((Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖)), norm_nonneg x]
    have h3 : inner ℝ ((Lp.memLp (x - hLp)).norm.toLp (fun t ↦ ‖(x - hLp) t‖))
        ((Lp.memLp x).norm.toLp (fun t ↦ ‖x t‖)) = ∫ t, ‖(x - hLp) t‖ * ‖x t‖ ∂unitMeasure := by
      rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
      refine integral_congr_ae (((Lp.memLp (x - hLp)).norm.coeFn_toLp.and
        (Lp.memLp x).norm.coeFn_toLp).mono fun t ⟨ht1, ht2⟩ ↦ ?_)
      dsimp only; rw [ht1, ht2]
    rw [h1, h2, h3] at hcs
    have hh_norm : ‖x - hLp‖ < ε / (‖x‖ + 1) := by simpa [dist_eq_norm, hLp] using hh
    calc ∫ t, ‖(x - hLp) t‖ * ‖x t‖ ∂unitMeasure
        ≤ ‖x - hLp‖ * ‖x‖ := (le_abs_self _).trans hcs
      _ ≤ (ε / (‖x‖ + 1)) * (‖x‖ + 1) :=
          mul_le_mul hh_norm.le (by linarith) (norm_nonneg _) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hint_pos : Integrable (fun t ↦ Real.cos (Real.pi * t / 2) * (x t) ^ 2) unitMeasure := by
    refine ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)).bdd_mul
      (c := 1)
      (by fun_prop : Continuous fun t ↦ Real.cos (Real.pi * t / 2)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t ↦ Real.abs_cos_le_one _
  have hnonneg : 0 ≤ᵐ[unitMeasure] fun t ↦ Real.cos (Real.pi * t / 2) * (x t) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hcos_pos : 0 < Real.cos (Real.pi * t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.1, ht.2],
        by nlinarith [Real.pi_pos, ht.1, ht.2]⟩
    exact mul_nonneg hcos_pos.le (sq_nonneg _)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_pos).1 hsq_zero
  apply Lp.ext
  filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_zero ℝ 2 unitMeasure] with t ht_zero ht h0
  rw [h0]
  have hcos_pos : 0 < Real.cos (Real.pi * t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.1, ht.2],
      by nlinarith [Real.pi_pos, ht.1, ht.2]⟩
  exact sq_eq_zero_iff.1 ((mul_eq_zero.1 ht_zero).resolve_left hcos_pos.ne')

/-- Orthonormal Hilbert basis $\{c_n\}_{n \ge 0}$ of $L^2(0, 1)$ formed by the half-integer
cosine modes $c_n(t) = \sqrt{2}\cos((n + \tfrac{1}{2})\pi t)$. -/
def hilbertBasisCosHalfPi : HilbertBasis ℕ ℝ L2Unit :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_cosHalfPiLp
    orthogonalComplement_span_cosHalfPiLp_eq_bot

@[simp]
theorem hilbertBasisCosHalfPi_apply (n : ℕ) :
    hilbertBasisCosHalfPi n = cosHalfPiLp n :=
  congr_fun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_cosHalfPiLp
    orthogonalComplement_span_cosHalfPiLp_eq_bot) n

/-- **Exact singular values of the Volterra integration operator $J$** (`\label{eq:SVDcon}`):
$\sigma_n(J) = \frac{1}{(n + \tfrac{1}{2})\pi}$ for every $n \in \mathbb{N}$ ($0$-indexed). -/
theorem singularValue_integrationOp (n : ℕ) :
    (integrationOp.singularValue n : ℝ) = 1 / (((n : ℝ) + 1 / 2) * Real.pi) := by
  have hpair : Pairwise (fun i j ↦ ⟪integrationOp (hilbertBasisCosHalfPi i),
      integrationOp (hilbertBasisCosHalfPi j)⟫_ℝ = 0) := by
    intro i j hij
    simp only [hilbertBasisCosHalfPi_apply, integrationOp_cosHalfPiLp_eq, inner_smul_left,
      inner_smul_right, orthonormal_sinHalfPiLp.inner_eq_zero hij, mul_zero, mul_zero]
  have hnorm : ∀ i : ℕ, ‖integrationOp (hilbertBasisCosHalfPi i)‖ =
      1 / (((i : ℝ) + 1 / 2) * Real.pi) := by
    intro i
    have hpos : 0 < 1 / (((i : ℝ) + 1 / 2) * Real.pi) := by positivity
    rw [hilbertBasisCosHalfPi_apply, integrationOp_cosHalfPiLp_eq, norm_smul,
      Real.norm_of_nonneg hpos.le, orthonormal_sinHalfPiLp.norm_eq_one, mul_one]
  set c : ℝ≥0 := ⟨1 / (((n : ℝ) + 1 / 2) * Real.pi), by positivity⟩
  have hle : (integrationOp.singularValue n : ℝ) ≤ (c : ℝ) := by
    have hle_nn : integrationOp.singularValue n ≤ c :=
      hilbertBasisCosHalfPi.singularValue_le_of_pairwise_inner_eq_zero hpair
        (s := Finset.range n) (by simp) fun i hi ↦ by
          change ‖integrationOp (hilbertBasisCosHalfPi i)‖ ≤ 1 / (((n : ℝ) + 1 / 2) * Real.pi)
          rw [hnorm i]
          have hni : n ≤ i := Nat.not_lt.1 (by simpa using hi)
          gcongr
    exact_mod_cast hle_nn
  have hge : (c : ℝ) ≤ (integrationOp.singularValue n : ℝ) := by
    have hge_nn : c ≤ integrationOp.singularValue n :=
      hilbertBasisCosHalfPi.le_singularValue_of_pairwise_inner_eq_zero hpair
        (s := Finset.range (n + 1)) (by simp) fun i hi ↦ by
          change 1 / (((n : ℝ) + 1 / 2) * Real.pi) ≤ ‖integrationOp (hilbertBasisCosHalfPi i)‖
          rw [hnorm i]
          have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          gcongr
    exact_mod_cast hge_nn
  exact le_antisymm hle hge

/-- Lower asymptotic bound $\frac{1}{\pi(n + 1)} \le \sigma_n(J)$ (`\label{eq:SVDcon}`). -/
theorem one_div_pi_mul_le_singularValue_integrationOp (n : ℕ) :
    1 / (Real.pi * ((n : ℝ) + 1)) ≤ (integrationOp.singularValue n : ℝ) := by
  rw [singularValue_integrationOp]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  nlinarith [Real.pi_pos]

/-- Upper asymptotic bound $\sigma_n(J) \le \frac{2}{\pi(n + 1)}$ (`\label{eq:SVDcon}`). -/
theorem singularValue_integrationOp_le_two_div (n : ℕ) :
    (integrationOp.singularValue n : ℝ) ≤ 2 / (Real.pi * ((n : ℝ) + 1)) := by
  rw [singularValue_integrationOp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

end IntegrationOperator

section SobolevEmbedding

/-- The natural compact Sobolev embedding $\mathcal{E}^{(k)} : H^k(0, 1) \hookrightarrow L^2(0, 1)$
(`\label{eq:embk}`). -/
@[expose] def sobolevEmbeddingOp (k : ℕ) : SobolevUnit k →L[ℝ] L2Unit :=
  TauCeti.Wkp.valueL k

/-- Definitional equation for `sobolevEmbeddingOp`. -/
theorem sobolevEmbeddingOp_def (k : ℕ) : sobolevEmbeddingOp k = TauCeti.Wkp.valueL k := rfl

/-- Pointwise evaluation of `sobolevEmbeddingOp k`. -/
@[simp]
theorem sobolevEmbeddingOp_apply (k : ℕ) (u : SobolevUnit k) :
    sobolevEmbeddingOp k u = TauCeti.Wkp.value k u :=
  TauCeti.Wkp.valueL_apply k u

/-- Injectivity of $\mathcal{E}^{(k)} : H^k(0, 1) \hookrightarrow L^2(0, 1)$. -/
theorem injective_sobolevEmbeddingOp (k : ℕ) : Function.Injective (sobolevEmbeddingOp k) :=
  TauCeti.Wkp.injective_valueL k

/-- Dense range of $\mathcal{E}^{(k)} : H^k(0, 1) \hookrightarrow L^2(0, 1)$. -/
theorem denseRange_sobolevEmbeddingOp (k : ℕ) : DenseRange (sobolevEmbeddingOp k) :=
  TauCeti.Wkp.denseRange_valueL_interval zero_lt_one k

/-- For $1 \le k$, the range of $\mathcal{E}^{(k)}$ is not closed in $L^2(0, 1)$. -/
theorem not_isClosed_range_sobolevEmbeddingOp {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsClosed (Set.range (sobolevEmbeddingOp k)) :=
  TauCeti.Wkp.not_isClosed_range_valueL_interval zero_lt_one hk

/-- **Upper singular-value bound for $\mathcal{E}^{(k)}$**:
$\sigma_n(\mathcal{E}^{(k)}) \le \frac{k^k}{n^k}$ for all $1 \le k$ and $1 \le n$. -/
theorem singularValue_sobolevEmbeddingOp_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    ((sobolevEmbeddingOp k).singularValue n : ℝ) ≤ (k : ℝ) ^ k / (n : ℝ) ^ k := by
  let R : SobolevUnit k →L[ℝ] L2Unit :=
    (Polynomial.legendreProjL n).comp (sobolevEmbeddingOp k)
  have hR_rank : R.rank ≤ n := by
    have hsub : LinearMap.range (R : SobolevUnit k →ₗ[ℝ] L2Unit) ≤
        LinearMap.range (Polynomial.legendreProjL n : L2Unit →ₗ[ℝ] L2Unit) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨sobolevEmbeddingOp k u, rfl⟩
    exact (Submodule.rank_mono hsub).trans (Polynomial.rank_legendreProjL_le n)
  have hle : ((sobolevEmbeddingOp k).singularValue n : ℝ) ≤ ‖sobolevEmbeddingOp k - R‖ := by
    exact_mod_cast (sobolevEmbeddingOp k).singularValue_le_nnnorm_sub hR_rank
  refine hle.trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_)
  have hwkp := Polynomial.norm_sub_legendreProjL_le_of_wkp k u hn
  have hpow : ((k : ℝ) ^ k) * (n : ℝ) ^ (-(k : ℤ)) = (k : ℝ) ^ k / (n : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hsub_apply : (sobolevEmbeddingOp k - R) u =
      TauCeti.Wkp.value k u - Polynomial.legendreProjL n (TauCeti.Wkp.value k u) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, sobolevEmbeddingOp_apply, R]
  rw [hsub_apply]
  exact hwkp.trans_eq (by rw [hpow])

/-- **Lower singular-value bound for $\mathcal{E}^{(k)}$**:
$(\sqrt{k + 1})^{-1} \pi^{-k} (n + 1)^{-k} \le \sigma_n(\mathcal{E}^{(k)})$. -/
theorem le_singularValue_sobolevEmbeddingOp (k n : ℕ) :
    (Real.sqrt ((k : ℝ) + 1))⁻¹ * Real.pi ^ (-(k : ℤ)) * ((n : ℝ) + 1) ^ (-(k : ℤ)) ≤
      ((sobolevEmbeddingOp k).singularValue n : ℝ) := by
  have h := TauCeti.Wkp.le_singularValue_valueL_unitInterval k (n + 1) (Nat.succ_pos n)
  simpa only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, sobolevEmbeddingOp_def] using h

end SobolevEmbedding

section MultiplicationOperator

private lemma memLp_mul_of_memLp_top {m : ℝ → ℝ} (hm : MemLp m ⊤ unitMeasure) (x : L2Unit) :
    MemLp (fun t ↦ m t * x t) 2 unitMeasure :=
  hm.mul (Lp.memLp x)

private noncomputable def multiplicationLinearMap (m : ℝ → ℝ)
    (hm : MemLp m ⊤ unitMeasure) : L2Unit →ₗ[ℝ] L2Unit where
  toFun x := (memLp_mul_of_memLp_top hm x).toLp (fun t ↦ m t * x t)
  map_add' x y := Lp.ext <| by
    filter_upwards [(memLp_mul_of_memLp_top hm (x + y)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_of_memLp_top hm x).toLp (fun t ↦ m t * x t))
        ((memLp_mul_of_memLp_top hm y).toLp (fun t ↦ m t * y t)),
      (memLp_mul_of_memLp_top hm x).coeFn_toLp,
      (memLp_mul_of_memLp_top hm y).coeFn_toLp,
      Lp.coeFn_add x y] with t h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' r x := Lp.ext <| by
    filter_upwards [(memLp_mul_of_memLp_top hm (r • x)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_mul_of_memLp_top hm x).toLp (fun t ↦ m t * x t)),
      (memLp_mul_of_memLp_top hm x).coeFn_toLp, Lp.coeFn_smul r x] with t h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]; ring

/-- The bounded multiplication operator $[B^{(M)} x](t) = m(t) x(t)$ on $L^2(0, 1)$ for
$m \in L^\infty(0, 1)$ (`\label{eq:multioperator}`). -/
def multiplicationOp (m : ℝ → ℝ)
    (hm : MemLp m ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    L2Unit →L[ℝ] L2Unit :=
  LinearMap.mkContinuous (multiplicationLinearMap m hm) (eLpNorm m ⊤ unitMeasure).toReal fun x ↦ by
    have hL : multiplicationLinearMap m hm x =
        (memLp_mul_of_memLp_top hm x).toLp (fun t ↦ m t * x t) := rfl
    rw [hL, Lp.norm_def, eLpNorm_congr_ae (memLp_mul_of_memLp_top hm x).coeFn_toLp]
    have hcomm : (fun t ↦ m t * x t) = (x : ℝ → ℝ) • m := by ext t; simp [mul_comm]
    rw [hcomm]
    have hmul := eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top (2 : ℝ≥0∞) hm.aestronglyMeasurable
      (φ := (x : ℝ → ℝ))
    have hne : eLpNorm (x : ℝ → ℝ) 2 unitMeasure * eLpNorm m ⊤ unitMeasure ≠ ⊤ :=
      ENNReal.mul_ne_top (Lp.memLp x).eLpNorm_ne_top hm.eLpNorm_ne_top
    calc (eLpNorm ((x : ℝ → ℝ) • m) 2 unitMeasure).toReal
        ≤ (eLpNorm (x : ℝ → ℝ) 2 unitMeasure * eLpNorm m ⊤ unitMeasure).toReal :=
          ENNReal.toReal_mono hne hmul
      _ = (eLpNorm (x : ℝ → ℝ) 2 unitMeasure).toReal * (eLpNorm m ⊤ unitMeasure).toReal :=
          ENNReal.toReal_mul
      _ = (eLpNorm m ⊤ unitMeasure).toReal * ‖x‖ := by rw [mul_comm, ← Lp.norm_def]

/-- Almost-everywhere evaluation of `multiplicationOp m hm x` on $(0, 1)$. -/
theorem multiplicationOp_coeFn_ae (m : ℝ → ℝ)
    (hm : MemLp m ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) (x : L2Unit) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      multiplicationOp m hm x t = m t * x t :=
  (memLp_mul_of_memLp_top hm x).coeFn_toLp

/-- Operator norm bound `‖multiplicationOp m hm‖ ≤ (eLpNorm m ⊤ _).toReal`. -/
theorem norm_multiplicationOp_le (m : ℝ → ℝ)
    (hm : MemLp m ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖multiplicationOp m hm‖ ≤
      (eLpNorm m ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal :=
  LinearMap.mkContinuous_norm_le (multiplicationLinearMap m hm) ENNReal.toReal_nonneg _

end MultiplicationOperator

section HausdorffMomentOperator

private lemma integral_one_div_one_sub_mul_sqrt {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∫ t in (0 : ℝ)..(1 : ℝ), 1 / ((1 - s * t) * Real.sqrt (t * (1 - t))) =
      Real.pi / Real.sqrt (1 - s) := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp only [zero_mul, sub_zero, one_mul, Real.sqrt_one, div_one]
    have h0 :=
      TauCeti.integral_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one
    simpa only [sub_zero] using h0
  · have ha : 0 < 1 - s := sub_pos.2 hs1
    have hab : 1 - s < 1 := by linarith
    have hbase := TauCeti.integral_one_div_mul_sqrt_mul_sub_mul_sub ha hab
    rw [mul_one] at hbase
    have hcomp1 := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ 1 / (y * Real.sqrt ((y - (1 - s)) * (1 - y)))) (1 : ℝ) (a := (0 : ℝ)) (b := s)
    simp only [sub_zero] at hcomp1
    have hcomp2 := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun u : ℝ ↦ 1 / ((1 - u) * Real.sqrt (((1 - u) - (1 - s)) * (1 - (1 - u))))) s
    simp only [mul_zero, mul_one] at hcomp2
    rw [← hbase, ← hcomp1, ← hcomp2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp
      · have hprod : ((1 - s * t) - (1 - s)) * (1 - (1 - s * t)) = s ^ 2 * (t * (1 - t)) := by
          ring
        rw [hprod, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
        have hne1 : 1 - s * t ≠ 0 := by nlinarith
        have hne2 : Real.sqrt (t * (1 - t)) ≠ 0 :=
          (Real.sqrt_pos.2 (mul_pos ht0 (sub_pos.2 ht1))).ne'
        field_simp [hs_pos.ne', hne1, hne2]

private lemma integrable_inv_sqrt_unit :
    Integrable (fun t : ℝ ↦ 1 / Real.sqrt (t * (1 - t))) unitMeasure := by
  have h : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sqrt ((t - 0) * (1 - t)))
      MeasureTheory.volume 0 1 :=
    TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub
  have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h
  exact h2.congr (Filter.Eventually.of_forall fun t ↦ by simp)

private lemma sum_range_hausdorff_sq_le (z : L2Unit) (N : ℕ) :
    ∑ m ∈ Finset.range N, (∫ t in (0 : ℝ)..1, t ^ m * z t) ^ 2 ≤ Real.pi * ‖z‖ ^ 2 := by
  let g₀ : ℝ → ℝ := (Lp.aestronglyMeasurable z).mk (z : ℝ → ℝ)
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable z).stronglyMeasurable_mk.measurable
  have hg₀_ae : (z : ℝ → ℝ) =ᵐ[unitMeasure] g₀ := (Lp.aestronglyMeasurable z).ae_eq_mk
  let K : ℝ → ℝ → ℝ := fun s t ↦ ∑ m ∈ Finset.range N, (s * t) ^ m
  let w : ℝ → ℝ := fun t ↦ Real.sqrt (t * (1 - t))
  have hprod_eq : unitMeasure.prod unitMeasure =
      (MeasureTheory.volume.prod MeasureTheory.volume).restrict
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    Measure.prod_restrict _ _
  have hint_m : ∀ m : ℕ, Integrable (fun t : ℝ ↦ t ^ m * g₀ t) unitMeasure := fun m ↦
    (integrable_continuousOn_mul_l2Unit (continuous_pow m).continuousOn z).congr
      (hg₀_ae.mono fun t ht ↦ by dsimp only; rw [ht])
  have hsum_eq : ∑ m ∈ Finset.range N, (∫ t in (0 : ℝ)..1, t ^ m * z t) ^ 2 =
      ∫ q : ℝ × ℝ, K q.1 q.2 * (g₀ q.1 * g₀ q.2) ∂(unitMeasure.prod unitMeasure) := by
    have hterm : ∀ m ∈ Finset.range N, (∫ t in (0 : ℝ)..1, t ^ m * z t) ^ 2 =
        ∫ q : ℝ × ℝ, (q.1 * q.2) ^ m * (g₀ q.1 * g₀ q.2) ∂(unitMeasure.prod unitMeasure) := by
      intro m _
      have hz_eq : ∫ t in (0 : ℝ)..1, t ^ m * z t = ∫ t, t ^ m * g₀ t ∂unitMeasure := by
        rw [intervalIntegral_eq_integral_unit]
        exact integral_congr_ae (hg₀_ae.mono fun t ht ↦ by dsimp only; rw [ht])
      rw [hz_eq, sq,
        ← MeasureTheory.integral_prod_mul (fun s ↦ s ^ m * g₀ s) (fun t ↦ t ^ m * g₀ t)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only; rw [mul_pow]; ring
    rw [Finset.sum_congr rfl hterm,
      ← MeasureTheory.integral_finsetSum (Finset.range N) fun m _ ↦ ?_]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only [K]; rw [Finset.sum_mul]
    · exact ((hint_m m).mul_prod (hint_m m)).congr (Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [mul_pow]; ring)
  obtain ⟨G₀, hG₀_def⟩ : ∃ G₀ : ℝ × ℝ → ℝ,
      ∀ q : ℝ × ℝ, G₀ q = K q.1 q.2 * (g₀ q.1) ^ 2 * (w q.1 / w q.2) := ⟨_, fun _ ↦ rfl⟩
  have hG₀_int : Integrable G₀ (unitMeasure.prod unitMeasure) := by
    have hg₀_sq : Integrable (fun s : ℝ ↦ (N : ℝ) * (g₀ s) ^ 2) unitMeasure :=
      (((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)).congr
        (hg₀_ae.mono fun s hs ↦ by dsimp only; rw [hs])).const_mul _
    have hdom := hg₀_sq.mul_prod integrable_inv_sqrt_unit
    have hmeas : AEStronglyMeasurable G₀ (unitMeasure.prod unitMeasure) := by
      have hG₀_eq : G₀ = fun q : ℝ × ℝ ↦ K q.1 q.2 * (g₀ q.1) ^ 2 * (w q.1 / w q.2) :=
        funext hG₀_def
      rw [hG₀_eq]
      have hK_cont : Continuous fun q : ℝ × ℝ ↦ K q.1 q.2 :=
        continuous_finsetSum _ fun m _ ↦ (continuous_fst.mul continuous_snd).pow m
      have hw1 : Measurable fun q : ℝ × ℝ ↦ w q.1 :=
        Measurable.sqrt (measurable_fst.mul (measurable_const.sub measurable_fst))
      have hw2 : Measurable fun q : ℝ × ℝ ↦ w q.2 :=
        Measurable.sqrt (measurable_snd.mul (measurable_const.sub measurable_snd))
      exact ((hK_cont.measurable.mul ((hg₀_meas.comp measurable_fst).pow_const 2)).mul
        (hw1.div hw2)).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae_box : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
        q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
      rw [hprod_eq]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae_box] with q ⟨hq1, hq2⟩
    have hK_nn : 0 ≤ K q.1 q.2 := Finset.sum_nonneg fun m _ ↦
      pow_nonneg (mul_nonneg hq1.1.le hq2.1.le) m
    have hK_le : K q.1 q.2 ≤ (N : ℝ) := by
      calc K q.1 q.2 ≤ ∑ _m ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ ↦
              pow_le_one₀ (mul_nonneg hq1.1.le hq2.1.le) (by nlinarith [hq1.1, hq1.2, hq2.1, hq2.2])
        _ = (N : ℝ) := by simp
    have hw1_nn : 0 ≤ w q.1 := Real.sqrt_nonneg _
    have hw1_le : w q.1 ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [hq1.1, hq1.2])
    have hw2_nn : 0 ≤ w q.2 := Real.sqrt_nonneg _
    rw [hG₀_def q,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg hK_nn (sq_nonneg _)) (div_nonneg hw1_nn hw2_nn)),
      div_eq_mul_inv, one_div]
    calc K q.1 q.2 * g₀ q.1 ^ 2 * (w q.1 * (w q.2)⁻¹)
        ≤ ((N : ℝ) * g₀ q.1 ^ 2) * (1 * (w q.2)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK_le (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hw1_le (inv_nonneg.2 hw2_nn))
            (mul_nonneg hw1_nn (inv_nonneg.2 hw2_nn)) (by positivity)
      _ = (N : ℝ) * g₀ q.1 ^ 2 * (w q.2)⁻¹ := by ring
  have hmp_swap := Measure.measurePreserving_swap (μ := unitMeasure) (ν := unitMeasure)
  have hG₀_swap : Integrable (fun q : ℝ × ℝ ↦ G₀ (q.2, q.1)) (unitMeasure.prod unitMeasure) :=
    (hmp_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hG₀_int
  have hsymm : ∫ q : ℝ × ℝ, G₀ (q.2, q.1) ∂(unitMeasure.prod unitMeasure) =
      ∫ q : ℝ × ℝ, G₀ q ∂(unitMeasure.prod unitMeasure) := by
    rw [MeasureTheory.integral_prod (fun q : ℝ × ℝ ↦ G₀ (q.2, q.1)) hG₀_swap,
      MeasureTheory.integral_prod_symm G₀ hG₀_int]
  have hpt : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
      K q.1 q.2 * (g₀ q.1 * g₀ q.2) ≤ (1 / 2 : ℝ) * G₀ q + (1 / 2 : ℝ) * G₀ (q.2, q.1) := by
    have hae_box : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
        q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
      rw [hprod_eq]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae_box] with q ⟨hq1, hq2⟩
    have hw1_pos : 0 < w q.1 := Real.sqrt_pos.2 (mul_pos hq1.1 (sub_pos.2 hq1.2))
    have hw2_pos : 0 < w q.2 := Real.sqrt_pos.2 (mul_pos hq2.1 (sub_pos.2 hq2.2))
    have hK_nn : 0 ≤ K q.1 q.2 := Finset.sum_nonneg fun m _ ↦
      pow_nonneg (mul_nonneg hq1.1.le hq2.1.le) m
    have hK_symm : K q.2 q.1 = K q.1 q.2 := by
      dsimp only [K]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hamgm : 2 * (g₀ q.1 * g₀ q.2) ≤
        (g₀ q.1) ^ 2 * (w q.1 / w q.2) + (g₀ q.2) ^ 2 * (w q.2 / w q.1) := by
      have hs1 := Real.mul_self_sqrt (div_nonneg hw1_pos.le hw2_pos.le)
      have hs2 := Real.mul_self_sqrt (div_nonneg hw2_pos.le hw1_pos.le)
      have hprod_rt : Real.sqrt (w q.1 / w q.2) * Real.sqrt (w q.2 / w q.1) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg hw1_pos.le hw2_pos.le),
          div_mul_div_cancel₀ hw2_pos.ne', div_self hw1_pos.ne', Real.sqrt_one]
      have hexp : (g₀ q.1 * Real.sqrt (w q.1 / w q.2) - g₀ q.2 * Real.sqrt (w q.2 / w q.1)) ^ 2 =
          (g₀ q.1) ^ 2 * (Real.sqrt (w q.1 / w q.2) * Real.sqrt (w q.1 / w q.2)) +
          (g₀ q.2) ^ 2 * (Real.sqrt (w q.2 / w q.1) * Real.sqrt (w q.2 / w q.1)) -
          2 * (g₀ q.1 * g₀ q.2) * (Real.sqrt (w q.1 / w q.2) * Real.sqrt (w q.2 / w q.1)) := by
        ring
      rw [hs1, hs2, hprod_rt] at hexp
      linarith [sq_nonneg (g₀ q.1 * Real.sqrt (w q.1 / w q.2) - g₀ q.2 * Real.sqrt (w q.2 / w q.1))]
    rw [hG₀_def q, hG₀_def (q.2, q.1), hK_symm]
    calc K q.1 q.2 * (g₀ q.1 * g₀ q.2)
        ≤ K q.1 q.2 * ((1 / 2 : ℝ) * ((g₀ q.1) ^ 2 * (w q.1 / w q.2) +
            (g₀ q.2) ^ 2 * (w q.2 / w q.1))) :=
          mul_le_mul_of_nonneg_left (by linarith) hK_nn
      _ = (1 / 2 : ℝ) * (K q.1 q.2 * g₀ q.1 ^ 2 * (w q.1 / w q.2)) +
            (1 / 2 : ℝ) * (K q.1 q.2 * g₀ q.2 ^ 2 * (w q.2 / w q.1)) := by ring
  have hmono : ∫ q : ℝ × ℝ, K q.1 q.2 * (g₀ q.1 * g₀ q.2) ∂(unitMeasure.prod unitMeasure) ≤
      ∫ q : ℝ × ℝ, G₀ q ∂(unitMeasure.prod unitMeasure) := by
    have hint_lhs : Integrable (fun q : ℝ × ℝ ↦ K q.1 q.2 * (g₀ q.1 * g₀ q.2))
        (unitMeasure.prod unitMeasure) := by
      have hsum_int := MeasureTheory.integrable_finsetSum (Finset.range N) fun m _ ↦
        ((hint_m m).mul_prod (hint_m m)).congr
          (g := fun q : ℝ × ℝ ↦ (q.1 * q.2) ^ m * (g₀ q.1 * g₀ q.2))
          (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [mul_pow]; ring)
      exact hsum_int.congr (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [K]; rw [Finset.sum_mul])
    have hadd_eq : ((fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * G₀ x) +
        fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * G₀ (x.2, x.1)) =
        fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * G₀ x + (1 / 2 : ℝ) * G₀ (x.2, x.1) := rfl
    refine (integral_mono_ae hint_lhs
      ((hG₀_int.const_mul _).add (hG₀_swap.const_mul _)) hpt).trans_eq ?_
    rw [hadd_eq, integral_add (hG₀_int.const_mul _) (hG₀_swap.const_mul _),
      integral_const_mul, integral_const_mul, hsymm]
    ring
  rw [hsum_eq]
  refine hmono.trans ?_
  rw [MeasureTheory.integral_prod G₀ hG₀_int]
  have houter : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (∫ t, G₀ (s, t) ∂unitMeasure) ≤ Real.pi * (g₀ s) ^ 2 := by
    intro s hs
    have hpull : (∫ t, G₀ (s, t) ∂unitMeasure) =
        (g₀ s) ^ 2 * (w s * ∫ t, K s t / w t ∂unitMeasure) := by
      rw [← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [hG₀_def (s, t)]; ring
    rw [hpull]
    have hinner : ∫ t, K s t / w t ∂unitMeasure ≤ Real.pi / Real.sqrt (1 - s) := by
      rw [← intervalIntegral_eq_integral_unit,
        ← integral_one_div_one_sub_mul_sqrt hs.1.le hs.2,
        intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit]
      have hint_K : Integrable (fun t : ℝ ↦ K s t / w t) unitMeasure := by
        refine (integrable_inv_sqrt_unit.const_mul (N : ℝ)).mono'
          (((continuous_finsetSum _ fun m _ ↦
            (continuous_const.mul continuous_id).pow m).measurable.div
              (Measurable.sqrt
                (measurable_id.mul (measurable_const.sub measurable_id)))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hw_pos : 0 < w t := Real.sqrt_pos.2 (mul_pos ht.1 (sub_pos.2 ht.2))
        have hK_nn : 0 ≤ K s t := Finset.sum_nonneg fun m _ ↦
          pow_nonneg (mul_nonneg hs.1.le ht.1.le) m
        have hK_le : K s t ≤ (N : ℝ) := by
          calc K s t ≤ ∑ _m ∈ Finset.range N, (1 : ℝ) :=
                Finset.sum_le_sum fun m _ ↦
                  pow_le_one₀ (mul_nonneg hs.1.le ht.1.le) (by nlinarith [hs.1, hs.2, ht.1, ht.2])
            _ = (N : ℝ) := by simp
        rw [Real.norm_of_nonneg (div_nonneg hK_nn hw_pos.le), div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right hK_le (inv_nonneg.2 hw_pos.le)
      have hint_lim : Integrable (fun t : ℝ ↦ 1 / ((1 - s * t) * w t)) unitMeasure := by
        refine (integrable_inv_sqrt_unit.const_mul ((1 - s)⁻¹)).mono'
          ((measurable_const.div ((measurable_const.sub (measurable_const.mul measurable_id)).mul
            (Measurable.sqrt
              (measurable_id.mul (measurable_const.sub measurable_id))))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hw_pos : 0 < w t := Real.sqrt_pos.2 (mul_pos ht.1 (sub_pos.2 ht.2))
        have h1st : 0 < 1 - s * t := by nlinarith [hs.1, hs.2, ht.1, ht.2]
        rw [Real.norm_of_nonneg (by positivity), one_div, mul_inv]
        change (1 - s * t)⁻¹ * (w t)⁻¹ ≤ (1 - s)⁻¹ * (1 / w t)
        rw [one_div, mul_comm ((1 - s * t)⁻¹), mul_comm ((1 - s)⁻¹)]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.2 hs.2) (by nlinarith [hs.1, ht.2]))
          (inv_nonneg.2 hw_pos.le)
      refine integral_mono_ae hint_K hint_lim ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hw_pos : 0 < w t := Real.sqrt_pos.2 (mul_pos ht.1 (sub_pos.2 ht.2))
      have h1st : 0 < 1 - s * t := by nlinarith [hs.1, hs.2, ht.1, ht.2]
      have hgeom : K s t ≤ 1 / (1 - s * t) := by
        rw [le_div_iff₀ h1st]
        have htel : K s t * (1 - s * t) = 1 - (s * t) ^ N := by
          dsimp only [K]; linarith [geom_sum_mul (s * t) N]
        rw [htel]
        linarith [pow_nonneg (mul_nonneg hs.1.le ht.1.le) N]
      calc K s t / w t ≤ (1 / (1 - s * t)) / w t := div_le_div_of_nonneg_right hgeom hw_pos.le
        _ = 1 / ((1 - s * t) * w t) := by rw [div_div]
    have hw_bound : w s * (Real.pi / Real.sqrt (1 - s)) ≤ Real.pi := by
      have h1s_pos : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.2 (sub_pos.2 hs.2)
      have hws_le : w s ≤ Real.sqrt (1 - s) := Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2])
      calc w s * (Real.pi / Real.sqrt (1 - s))
          ≤ Real.sqrt (1 - s) * (Real.pi / Real.sqrt (1 - s)) :=
            mul_le_mul_of_nonneg_right hws_le (by positivity)
        _ = Real.pi := mul_div_cancel₀ _ h1s_pos.ne'
    calc (g₀ s) ^ 2 * (w s * ∫ t, K s t / w t ∂unitMeasure)
        ≤ (g₀ s) ^ 2 * (w s * (Real.pi / Real.sqrt (1 - s))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)) (sq_nonneg _)
      _ ≤ (g₀ s) ^ 2 * Real.pi := mul_le_mul_of_nonneg_left hw_bound (sq_nonneg _)
      _ = Real.pi * (g₀ s) ^ 2 := mul_comm _ _
  have hint_pi : Integrable (fun s : ℝ ↦ Real.pi * (g₀ s) ^ 2) unitMeasure :=
    (((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)).congr
      (hg₀_ae.mono fun s hs ↦ by dsimp only; rw [hs])).const_mul _
  refine (integral_mono_ae hG₀_int.integral_prod_left hint_pi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact houter s hs
  · rw [integral_const_mul, norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
    congr 1
    exact integral_congr_ae (hg₀_ae.symm.mono fun s hs ↦ by dsimp only; rw [hs])

private lemma memEll2_hausdorff (z : L2Unit) :
    Memℓp (fun m : ℕ ↦ ∫ t in (0 : ℝ)..1, t ^ m * z t) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
    (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (sum_range_hausdorff_sq_le z))

private noncomputable def hausdorffMomentLinearMap : L2Unit →ₗ[ℝ] SeqL2 where
  toFun z := ⟨fun m : ℕ ↦ ∫ t in (0 : ℝ)..1, t ^ m * z t, memEll2_hausdorff z⟩
  map_add' x y := by
    ext m
    simp only [lp.coeFn_add, Pi.add_apply]
    have hint_x : IntervalIntegrable (fun t : ℝ ↦ t ^ m * x t) MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact integrable_continuousOn_mul_l2Unit (continuous_pow m).continuousOn x
    have hint_y : IntervalIntegrable (fun t : ℝ ↦ t ^ m * y t) MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact integrable_continuousOn_mul_l2Unit (continuous_pow m).continuousOn y
    have hae : (fun t : ℝ ↦ t ^ m * (x + y) t) =ᵐ[unitMeasure]
        fun t : ℝ ↦ t ^ m * x t + t ^ m * y t := by
      filter_upwards [Lp.coeFn_add x y] with t ht
      rw [ht, Pi.add_apply, mul_add]
    rw [intervalIntegral_eq_integral_unit, integral_congr_ae hae,
      ← intervalIntegral_eq_integral_unit, intervalIntegral.integral_add hint_x hint_y]
  map_smul' r x := by
    ext m
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hae : (fun t : ℝ ↦ t ^ m * (r • x) t) =ᵐ[unitMeasure]
        fun t : ℝ ↦ r * (t ^ m * x t) := by
      filter_upwards [Lp.coeFn_smul r x] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul]; ring
    rw [intervalIntegral_eq_integral_unit, integral_congr_ae hae,
      integral_const_mul, ← intervalIntegral_eq_integral_unit]

/-- The Hausdorff moment operator $[B^{(H)} z]_m = \int_0^1 t^m z(t)\,dt$ from $L^2(0, 1)$
into $\ell^2(\mathbb{N})$ (`\label{eq:Haus}`). -/
def hausdorffMomentOp : L2Unit →L[ℝ] SeqL2 :=
  LinearMap.mkContinuous hausdorffMomentLinearMap (Real.sqrt Real.pi) fun z ↦ by
    have hsq : ‖hausdorffMomentLinearMap z‖ ^ 2 ≤ (Real.sqrt Real.pi * ‖z‖) ^ 2 := by
      have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (hausdorffMomentLinearMap z)
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
      rw [hlp, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      exact Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) (sum_range_hausdorff_sq_le z)
    have hmul_nn : 0 ≤ Real.sqrt Real.pi * ‖z‖ := by positivity
    nlinarith [norm_nonneg (hausdorffMomentLinearMap z)]

/-- Coordinate evaluation of `hausdorffMomentOp z` at $m \in \mathbb{N}$ (`\label{eq:Haus}`). -/
@[simp]
theorem hausdorffMomentOp_apply (z : L2Unit) (m : ℕ) :
    hausdorffMomentOp z m = ∫ t in (0 : ℝ)..1, t ^ m * z t := by
  rw [hausdorffMomentOp, LinearMap.mkContinuous_apply]
  rfl

/-- **Schur norm bound for the Hausdorff moment operator** (Remark 1, `\label{rem:comp-bound}`):
$\|B^{(H)}\|_{L^2(0, 1) \to \ell^2} \le \sqrt{\pi}$. -/
theorem norm_hausdorffMomentOp_le_sqrt_pi : ‖hausdorffMomentOp‖ ≤ Real.sqrt Real.pi :=
  LinearMap.mkContinuous_norm_le hausdorffMomentLinearMap (Real.sqrt_nonneg _) _

/-- Injectivity of the Hausdorff moment operator $B^{(H)} : L^2(0, 1) \to \ell^2(\mathbb{N})$. -/
theorem injective_hausdorffMomentOp : Function.Injective hausdorffMomentOp := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hm_zero : ∀ m : ℕ, ∫ t in (0 : ℝ)..1, t ^ m * z t = 0 := fun m ↦ by
    have h := congr_fun (congrArg Subtype.val hz) m
    simpa only [hausdorffMomentOp_apply, lp.coeFn_zero, Pi.zero_apply] using h
  have hpoly_zero : ∀ P : ℝ[X], ∫ t in (0 : ℝ)..1, P.eval t * z t = 0 := by
    intro P
    have hev : (fun t : ℝ ↦ P.eval t * z t) =
        fun t : ℝ ↦ ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (t ^ m * z t) := by
      ext t
      rw [Polynomial.eval_eq_sum_range (p := P),
        Finset.sum_mul (s := Finset.range (P.natDegree + 1))
          (f := fun m ↦ P.coeff m * t ^ m) (a := z t)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hev, intervalIntegral.integral_finsetSum fun m _ ↦ ?_]
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, hm_zero m, mul_zero]
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact (integrable_continuousOn_mul_l2Unit
        ((continuous_pow m).const_mul (P.coeff m)).continuousOn z).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
  have hz_orth : z ∈ (Submodule.span ℝ (Set.range Polynomial.shiftedLegendreLp))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hu
    rintro _ ⟨m, rfl⟩
    rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
    let Q : ℝ[X] := Polynomial.C (Real.sqrt (2 * (m : ℝ) + 1)) *
      (Polynomial.legendre m).comp (2 * Polynomial.X - 1)
    have hae : (fun t ↦ Polynomial.shiftedLegendreLp m t * z t) =ᵐ[unitMeasure]
        fun t ↦ Q.eval t * z t := by
      filter_upwards [Polynomial.shiftedLegendreLp_apply_ae m] with t ht
      rw [ht, Polynomial.shiftedLegendreOrthonormal_apply]
      simp [Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [integral_congr_ae hae, ← intervalIntegral_eq_integral_unit]
    exact hpoly_zero Q
  rw [Polynomial.orthogonalComplement_span_shiftedLegendreLp_eq_bot] at hz_orth
  exact (Submodule.mem_bot ℝ).1 hz_orth

/-- The Hausdorff moment operator $B^{(H)} : L^2(0, 1) \to \ell^2(\mathbb{N})$ does NOT have
closed range. -/
theorem not_isClosed_range_hausdorffMomentOp : ¬ IsClosed (Set.range hausdorffMomentOp) := by
  intro hclosed
  let R : Submodule ℝ SeqL2 := LinearMap.range (hausdorffMomentOp : L2Unit →ₗ[ℝ] SeqL2)
  have hR_eq : (R : Set SeqL2) = Set.range hausdorffMomentOp := rfl
  have hR_closed : IsClosed (R : Set SeqL2) := hR_eq ▸ hclosed
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let T : L2Unit →L[ℝ] R := hausdorffMomentOp.codRestrict R fun z ↦ ⟨z, rfl⟩
  have hT_inj : LinearMap.ker (T : L2Unit →ₗ[ℝ] R) = ⊥ :=
    LinearMap.ker_eq_bot.2 fun x y hxy ↦
      injective_hausdorffMomentOp (congrArg Subtype.val hxy)
  have hT_surj : LinearMap.range (T : L2Unit →ₗ[ℝ] R) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let e := ContinuousLinearEquiv.ofBijective T hT_inj hT_surj
  let C : ℝ := ‖(e.symm : R →L[ℝ] L2Unit)‖
  have hcoerc : ∀ z : L2Unit, ‖z‖ ≤ C * ‖hausdorffMomentOp z‖ := by
    intro z
    calc ‖z‖ = ‖(e.symm : R →L[ℝ] L2Unit) (T z)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.ofBijective_symm_apply_apply]
      _ ≤ C * ‖T z‖ := (e.symm : R →L[ℝ] L2Unit).le_opNorm (T z)
      _ = C * ‖hausdorffMomentOp z‖ := rfl
  let N : ℕ := Nat.ceil (2 * C ^ 2) + 2
  let b : ℝ := 1 / (N : ℝ)
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by
    have : (2 : ℕ) ≤ N := by dsimp only [N]; omega
    exact_mod_cast this
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < 1 := by
    dsimp only [b]; rw [div_lt_one (by positivity)]; linarith
  let f : ℝ → ℝ := (Set.Ioo 0 b).indicator fun _ ↦ Real.sqrt (N : ℝ)
  have hf_mem : MemLp f 2 unitMeasure :=
    (memLp_const (Real.sqrt (N : ℝ))).indicator measurableSet_Ioo.nullMeasurableSet
  let z : L2Unit := hf_mem.toLp f
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
        integral_congr_ae (hf_mem.coeFn_toLp.mono fun t ht ↦ congrArg (· ^ 2) ht)]
      have hsq_ind : ∀ t : ℝ, (f t) ^ 2 = ((Set.Ioo 0 b).indicator fun _ ↦ (N : ℝ)) t := by
        intro t; by_cases ht : t ∈ Set.Ioo 0 b <;> simp [f, ht]
      have hsq_eq : ∫ t, (f t) ^ 2 ∂unitMeasure =
          ∫ t, ((Set.Ioo 0 b).indicator fun _ ↦ (N : ℝ)) t ∂unitMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall hsq_ind)
      have hinter1 : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) b = Set.Ioo (0 : ℝ) b :=
        Set.inter_eq_right.2 fun t ht ↦ ⟨ht.1, ht.2.trans hb_lt⟩
      rw [hsq_eq]
      change ∫ t in Set.Ioo (0 : ℝ) 1, ((Set.Ioo 0 b).indicator fun _ ↦ (N : ℝ)) t = 1
      rw [setIntegral_indicator measurableSet_Ioo, hinter1,
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hb_pos.le, smul_eq_mul]
      dsimp only [b]
      field_simp [show (N : ℝ) ≠ 0 by positivity]
    nlinarith [norm_nonneg z]
  have hm_bound : ∀ m : ℕ, (hausdorffMomentOp z m) ^ 2 ≤ (N : ℝ)⁻¹ * (b ^ 2) ^ m := by
    intro m
    rw [hausdorffMomentOp_apply, intervalIntegral_eq_integral_unit]
    have hae : (fun t : ℝ ↦ t ^ m * z t) =ᵐ[unitMeasure]
        (Set.Ioo 0 b).indicator fun t : ℝ ↦ t ^ m * Real.sqrt (N : ℝ) := by
      filter_upwards [hf_mem.coeFn_toLp] with t ht
      rw [ht]; by_cases htb : t ∈ Set.Ioo 0 b <;> simp [f, htb]
    have hinter2 : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) b = Set.Ioo (0 : ℝ) b :=
      Set.inter_eq_right.2 fun t ht ↦ ⟨ht.1, ht.2.trans hb_lt⟩
    rw [integral_congr_ae hae]
    change (∫ t in Set.Ioo (0 : ℝ) 1,
      ((Set.Ioo 0 b).indicator fun t : ℝ ↦ t ^ m * Real.sqrt (N : ℝ)) t) ^ 2 ≤ _
    rw [setIntegral_indicator measurableSet_Ioo, hinter2]
    have hnonneg : 0 ≤ ∫ t in Set.Ioo 0 b, t ^ m * Real.sqrt (N : ℝ) :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (pow_nonneg ht.1.le m) (Real.sqrt_nonneg _)
    have hle_b :
        ∫ t in Set.Ioo 0 b, t ^ m * Real.sqrt (N : ℝ) ≤ b ^ (m + 1) * Real.sqrt (N : ℝ) := by
      have hdom : IntegrableOn (fun _ : ℝ ↦ b ^ m * Real.sqrt (N : ℝ))
          (Set.Ioo 0 b) MeasureTheory.volume :=
        integrableOn_const (by simp [Real.volume_Ioo])
      calc ∫ t in Set.Ioo 0 b, t ^ m * Real.sqrt (N : ℝ)
          ≤ ∫ _t in Set.Ioo 0 b, b ^ m * Real.sqrt (N : ℝ) := by
            refine setIntegral_mono_on ?_ hdom measurableSet_Ioo fun t ht ↦ ?_
            · exact (((continuous_pow m).mul
                (continuous_const (y := Real.sqrt (N : ℝ)))).intervalIntegrable 0 b).1.mono_set
                Ioo_subset_Ioc_self
            · exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ ht.1.le ht.2.le m) (Real.sqrt_nonneg _)
        _ = b ^ (m + 1) * Real.sqrt (N : ℝ) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal hb_pos.le, smul_eq_mul, pow_succ']; ring
    have hsq_le : (∫ t in Set.Ioo 0 b, t ^ m * Real.sqrt (N : ℝ)) ^ 2 ≤
        (b ^ (m + 1) * Real.sqrt (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hnonneg hle_b 2
    refine hsq_le.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N), pow_succ']
    dsimp only [b]
    simp only [one_div, inv_pow, ← pow_mul]
    field_simp [show (N : ℝ) ≠ 0 by positivity]
    ring
  have hnorm_op_sq : ‖hausdorffMomentOp z‖ ^ 2 ≤ 2 * (N : ℝ)⁻¹ := by
    have hlp :=
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (hausdorffMomentOp z)
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
    have hgeom0 : Summable (fun m : ℕ ↦ (b ^ 2) ^ m) :=
      summable_geometric_of_lt_one (sq_nonneg b) (by nlinarith)
    have hgeom : Summable (fun m : ℕ ↦ (N : ℝ)⁻¹ * (b ^ 2) ^ m) :=
      Summable.mul_left (N : ℝ)⁻¹ hgeom0
    have hlhs_sum : Summable (fun m : ℕ ↦ (hausdorffMomentOp z m) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hm_bound hgeom
    rw [hlp]
    refine (hlhs_sum.tsum_le_tsum hm_bound hgeom).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg b) (by nlinarith)]
    have hb2 : b ^ 2 ≤ (1 / 2 : ℝ) := by
      have : b ≤ 1 / 2 := by
        dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hinv : (1 - b ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc (N : ℝ)⁻¹ * (1 - b ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * (N : ℝ)⁻¹ := mul_comm _ _
  have hcontra := hcoerc z
  rw [hz_norm] at hcontra
  have h1 : 1 ≤ (C * ‖hausdorffMomentOp z‖) ^ 2 := by
    simpa using pow_le_pow_left₀ zero_le_one hcontra 2
  have h2 : (C * ‖hausdorffMomentOp z‖) ^ 2 ≤ C ^ 2 * (2 * (N : ℝ)⁻¹) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hnorm_op_sq (sq_nonneg _)
  have hN_gt : 2 * C ^ 2 < (N : ℝ) := by
    have hceil := Nat.le_ceil (2 * C ^ 2)
    have hlt : Nat.ceil (2 * C ^ 2) < N := by dsimp only [N]; omega
    exact lt_of_le_of_lt hceil (by exact_mod_cast hlt)
  have hlt1 : C ^ 2 * (2 * (N : ℝ)⁻¹) < 1 := by
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_lt_one (by positivity)]; linarith
  linarith

/-- **Remark 1 (`\label{rem:comp-bound}`)**: for any bounded linear operator
$B : L^2(0, 1) \to Y$, $\sigma_n(B \circ J) \le \|B\| \sigma_n(J)$. -/
theorem singularValue_comp_integrationOp_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : L2Unit →L[ℝ] Y) (n : ℕ) :
    ((B.comp integrationOp).singularValue n : ℝ) ≤ ‖B‖ * (integrationOp.singularValue n : ℝ) := by
  exact_mod_cast B.singularValue_comp_le_left integrationOp n

/-- **Remark 1 (`\label{rem:comp-bound}`)**:
$\sigma_n(B^{(H)} \circ J) \le \sqrt{\pi} \sigma_n(J)$. -/
theorem singularValue_hausdorff_comp_integrationOp_le_sqrt_pi (n : ℕ) :
    ((hausdorffMomentOp.comp integrationOp).singularValue n : ℝ) ≤
      Real.sqrt Real.pi * (integrationOp.singularValue n : ℝ) :=
  (singularValue_comp_integrationOp_le hausdorffMomentOp n).trans
    (mul_le_mul_of_nonneg_right norm_hausdorffMomentOp_le_sqrt_pi (NNReal.coe_nonneg _))

/-- **Integration-by-parts formula for $B^{(H)} \circ J$** (`\label{eq:BJ}`, Appendix A):
$[B^{(H)} J x]_m = \frac{1}{m + 1} \int_0^1 (1 - t^{m + 1}) x(t)\,dt$. -/
theorem hausdorffMomentOp_comp_integrationOp_apply (x : L2Unit) (m : ℕ) :
    (hausdorffMomentOp.comp integrationOp) x m =
      (1 / ((m : ℝ) + 1)) * ∫ t in (0 : ℝ)..1, (1 - t ^ (m + 1)) * x t := by
  rw [ContinuousLinearMap.comp_apply, hausdorffMomentOp_apply, intervalIntegral_eq_integral_unit]
  have hae : (fun s : ℝ ↦ s ^ m * integrationOp x s) =ᵐ[unitMeasure]
      fun s : ℝ ↦ s ^ m * ∫ t in Set.Ioo (0 : ℝ) s, x t := by
    filter_upwards [integrationOp_coeFn_ae x] with s hs
    rw [hs]
  rw [integral_congr_ae hae]
  let g₀ : ℝ → ℝ := (Lp.aestronglyMeasurable x).mk (x : ℝ → ℝ)
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
  have hg₀_ae : (x : ℝ → ℝ) =ᵐ[unitMeasure] g₀ := (Lp.aestronglyMeasurable x).ae_eq_mk
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let F : ℝ × ℝ → ℝ := S.indicator fun q ↦ q.1 ^ m * g₀ q.2
  have hprod_eq : unitMeasure.prod unitMeasure =
      (MeasureTheory.volume.prod MeasureTheory.volume).restrict
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    Measure.prod_restrict _ _
  have hF_int : Integrable F (unitMeasure.prod unitMeasure) := by
    have hdom := (integrable_const (μ := unitMeasure) (1 : ℝ)).mul_prod
      (((Lp.memLp x).integrable one_le_two).norm.congr (hg₀_ae.fun_comp norm))
    have hmeas : AEStronglyMeasurable F (unitMeasure.prod unitMeasure) :=
      (((measurable_fst.pow_const m).mul
        (hg₀_meas.comp measurable_snd)).indicator hS).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae_box : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
        q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
      rw [hprod_eq]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae_box] with q ⟨hq1, _⟩
    by_cases hqS : q ∈ S
    · simp only [F, Set.indicator_of_mem hqS, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hq1.1.le m), one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq1.1.le hq1.2.le)
    · simp [F, hqS]
  have houter : (fun s : ℝ ↦ s ^ m * ∫ t in Set.Ioo (0 : ℝ) s, x t) =ᵐ[unitMeasure]
      fun s : ℝ ↦ ∫ t, F (s, t) ∂unitMeasure := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsub : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
    have hx_eq : ∫ t in Set.Ioo (0 : ℝ) s, x t = ∫ t in Set.Ioo (0 : ℝ) s, g₀ t :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hg₀_ae)
    rw [hx_eq, ← integral_const_mul]
    have hsec : (fun t : ℝ ↦ F (s, t)) = (Set.Iio s).indicator fun t : ℝ ↦ s ^ m * g₀ t := by
      ext t; by_cases hts : t < s <;> simp [F, S, Set.indicator, hts]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio s = Set.Ioo (0 : ℝ) s := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]; constructor
      · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hs.2⟩, h2⟩
    rw [hsec, setIntegral_indicator measurableSet_Iio, hinter]
  rw [integral_congr_ae houter, ← MeasureTheory.integral_prod F hF_int,
    MeasureTheory.integral_prod_symm F hF_int, intervalIntegral_eq_integral_unit,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hg₀_ae] with t ht hxt
  have hsec : (fun s : ℝ ↦ F (s, t)) = (Set.Ioi t).indicator fun s : ℝ ↦ s ^ m * g₀ t := by
    ext s; by_cases hts : t < s <;> simp [F, S, Set.indicator, hts]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi t = Set.Ioo t 1 := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]; constructor
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨ht.1.trans h1, h2⟩, h1⟩
  rw [hsec, setIntegral_indicator measurableSet_Ioi, hinter, integral_mul_const,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.2.le, integral_pow, one_pow, hxt]
  ring

end HausdorffMomentOperator

end Papers.arxiv_2111_01036
