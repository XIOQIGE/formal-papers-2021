module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Justin Krueger, Honghu Liu,
   "Least-Squares Finite Element Method for Ordinary Differential Equations", arXiv:2109.15133,
   https://arxiv.org/abs/2109.15133. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.PiecewiseLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2109_15133.AuxiliaryEstimates
public import Papers.arxiv_2109_15133.Formulation
public import Papers.arxiv_2109_15133.Variations

import PaperLib.NumericalAnalysis.FiniteElement.NonsingularApprox
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Optimal `L²` Error Estimates for Piecewise Linear LSFEM on Nonlinear ODEs

This module formalizes the remaining Section 3 error analysis of Chung–Krueger–Liu
(`arXiv:2109.15133v1`) for continuous piecewise linear (`P₁`) least-squares finite element
approximations of first-order nonlinear ODE systems on `[0, T]`:
`H²` regularity of the Jacobian Volterra operator `gammaOp` and its second-derivative bound,
the right-hand-side Euler–Lagrange projection estimate, the
left-hand-side Neumann-series invertibility lemma, the
auxiliary energy-norm error bound, the uniform `H²` bound on
the auxiliary exact solution, the Grönwall-free integral
contraction, and the optimal `O(h²)` `L²` error estimate.

## Main declarations

* `H²` regularity and RHS estimate: `gammaOp_mem_intervalH2Submodule`,
  `secondWeakDeriv_gammaOp_ae_eq`, `norm_secondWeakDeriv_gammaOp_le`,
  `el_identity_rhs_estimate`.
* LHS invertibility and auxiliary energy error bound: `el_identity_lhs_existsUnique`,
  `prop_errest_part1`.
* Uniform auxiliary `H²` bound and main optimal `L²` error estimate: `secondWeakDeriv_auxSol_le`,
  `norm_toL2L_sub_auxSol_le`, `optimal_lsfem_error_estimate_of_ball`,
  `optimal_lsfem_error_estimate_of_ac`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Section 3 (`\label{Sect_theory_err_estimates}`, lines 358–408, 454–730): Assumptions `(A1)` and
  `(A2)`, Lemma `\label{Lem_EL_identity_RHS}`, Lemma `\label{Lem_EL_identity_LHS}`, Proposition
  `\label{Prop_errest_part1}`, Lemma `\label{Corr_errest_part1}`, estimate `\label{Eq_errest2}`,
  and Theorem `\label{Thm_errest}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral FiniteElement
  FiniteElement.IntervalEnergySpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2109_15133

section PrivateHelpers

private lemma isFiniteMeasure_Ioo (T : ℝ) : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne

private lemma lp_norm_toLp_norm {H : Type*} [NormedAddCommGroup H] {μ : Measure ℝ}
    (g : Lp H 2 μ) :
    ‖(Lp.memLp g).norm.toLp _‖ = ‖g‖ := by
  have hsq : ‖(Lp.memLp g).norm.toLp _‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ((Lp.memLp g).norm.coeFn_toLp.mono fun t ht ↦ ?_)
    dsimp only; rw [ht, Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg ((Lp.memLp g).norm.toLp _), norm_nonneg g]

private lemma lp_norm_le_add_of_ae_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure ℝ} {f : Lp E 2 μ} {g₁ : Lp F 2 μ}
    {g₂ : Lp G 2 μ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ c₁ * ‖g₁ t‖ + c₂ * ‖g₂ t‖) :
    ‖f‖ ≤ c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by
  let φ₁ : Lp ℝ 2 μ := (Lp.memLp g₁).norm.toLp _
  let φ₂ : Lp ℝ 2 μ := (Lp.memLp g₂).norm.toLp _
  let u : Lp ℝ 2 μ := c₁ • φ₁ + c₂ • φ₂
  have hfu : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖u t‖ := by
    filter_upwards [h, Lp.coeFn_add (c₁ • φ₁) (c₂ • φ₂), Lp.coeFn_smul c₁ φ₁, Lp.coeFn_smul c₂ φ₂,
      (Lp.memLp g₁).norm.coeFn_toLp, (Lp.memLp g₂).norm.coeFn_toLp] with t ht hadd hs1 hs2 h1 h2
    rw [hadd, Pi.add_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply, h1, h2]
    have hu_nn : 0 ≤ c₁ * ‖g₁ t‖ + c₂ * ‖g₂ t‖ := by positivity
    simpa only [smul_eq_mul, Real.norm_of_nonneg hu_nn] using ht
  have hf_le_u : ‖f‖ ≤ ‖u‖ := by
    have hsq : ‖f‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_mono_ae ((Lp.memLp f).integrable_norm_pow two_ne_zero)
        ((Lp.memLp u).integrable_norm_pow two_ne_zero)
        (hfu.mono fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) ht 2)
    nlinarith [norm_nonneg f, norm_nonneg u]
  calc ‖f‖ ≤ ‖u‖ := hf_le_u
    _ ≤ ‖c₁ • φ₁‖ + ‖c₂ • φ₂‖ := norm_add_le _ _
    _ = c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
        dsimp only [φ₁, φ₂]
        rw [lp_norm_toLp_norm g₁, lp_norm_toLp_norm g₂]

end PrivateHelpers

/-! ### 1. `H²` Regularity of `gammaOp` and Lemma `\label{Lem_EL_identity_RHS}` -/

section GammaH2AndRhsEstimate

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

private def inlStateL2 (d : ℕ) : State d →L[ℝ] WithLp 2 (State d × State d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (State d) (State d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (State d) (State d))

private def inrStateL2 (d : ℕ) : State d →L[ℝ] WithLp 2 (State d × State d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (State d) (State d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (State d) (State d))

private lemma inlStateL2_apply (x : State d) : inlStateL2 d x = WithLp.toLp 2 (x, (0 : State d)) :=
  rfl

private lemma inrStateL2_apply (x : State d) : inrStateL2 d x = WithLp.toLp 2 ((0 : State d), x) :=
  rfl

private def pairDerivLp (y v : EnergySpace d T) :
    Lp (WithLp 2 (State d × State d)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (inlStateL2 d).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (weakDerivL y) +
    (inrStateL2 d).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (weakDerivL v)

private lemma pairDerivLp_ae_eq (y v : EnergySpace d T) :
    (pairDerivLp y v : ℝ → WithLp 2 (State d × State d)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ WithLp.toLp 2 (weakDerivL y t, weakDerivL v t) := by
  dsimp only [pairDerivLp]
  filter_upwards [Lp.coeFn_add ((inlStateL2 d).compLpL 2 _ (weakDerivL y))
      ((inrStateL2 d).compLpL 2 _ (weakDerivL v)),
    (inlStateL2 d).coeFn_compLpL (weakDerivL y),
    (inrStateL2 d).coeFn_compLpL (weakDerivL v)] with t hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2, inlStateL2_apply, inrStateL2_apply]
  apply WithLp.ofLp_injective; ext <;> simp

private def pairEnergy (y v : EnergySpace d T) :
    IntervalEnergySpace (WithLp 2 (State d × State d)) 0 T :=
  volterraPrimitiveLIE (WithLp.toLp 2 (pairDerivLp y v, WithLp.toLp 2 (evalLeftL y, evalLeftL v)))

private lemma weakDerivL_pairEnergy_ae_eq (y v : EnergySpace d T) :
    (weakDerivL (pairEnergy y v) : ℝ → WithLp 2 (State d × State d)) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ WithLp.toLp 2 (weakDerivL y t, weakDerivL v t) := by
  rw [pairEnergy, weakDerivL_volterraPrimitiveLIE]
  exact pairDerivLp_ae_eq y v

private lemma toContinuousMapL_pairEnergy_apply (y v : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    toContinuousMapL (pairEnergy y v) t = WithLp.toLp 2 (evalAtL t y, evalAtL t v) := by
  rw [pairEnergy, toContinuousMapL_volterraPrimitiveLIE_apply]
  change WithLp.toLp 2 (evalLeftL y, evalLeftL v) +
      ∫ s in (0 : ℝ)..(t : ℝ), pairDerivLp y v s =
    WithLp.toLp 2 (evalAtL t y, evalAtL t v)
  have hint : ∫ s in (0 : ℝ)..(t : ℝ), pairDerivLp y v s =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (inlStateL2 d (weakDerivL y s) + inrStateL2 d (weakDerivL v s)) := by
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        (pairDerivLp_ae_eq y v)).mono fun s hs ↦ ?_)
    dsimp only at hs ⊢
    rw [hs, inlStateL2_apply, inrStateL2_apply]
    apply WithLp.ofLp_injective; ext <;> simp
  have hy_int : IntervalIntegrable (weakDerivL y) volume 0 (t : ℝ) := by
    simpa only [coe_leftEndpoint] using intervalIntegrable_weakDerivL y (leftEndpoint 0 T) t
  have hv_int : IntervalIntegrable (weakDerivL v) volume 0 (t : ℝ) := by
    simpa only [coe_leftEndpoint] using intervalIntegrable_weakDerivL v (leftEndpoint 0 T) t
  have h1_int : IntervalIntegrable (fun s ↦ inlStateL2 d (weakDerivL y s)) volume 0 (t : ℝ) :=
    ⟨(inlStateL2 d).integrable_comp hy_int.1, (inlStateL2 d).integrable_comp hy_int.2⟩
  have h2_int : IntervalIntegrable (fun s ↦ inrStateL2 d (weakDerivL v s)) volume 0 (t : ℝ) :=
    ⟨(inrStateL2 d).integrable_comp hv_int.1, (inrStateL2 d).integrable_comp hv_int.2⟩
  rw [hint, intervalIntegral.integral_add h1_int h2_int,
    ContinuousLinearMap.intervalIntegral_comp_comm (inlStateL2 d) hy_int,
    ContinuousLinearMap.intervalIntegral_comp_comm (inrStateL2 d) hv_int,
    inlStateL2_apply, inrStateL2_apply]
  rw [evalAtL_eq_evalLeftL_add_integral y t, evalAtL_eq_evalLeftL_add_integral v t]
  apply WithLp.ofLp_injective; ext <;> simp

private def jacEvalPhi (F : State d → State d) (p : WithLp 2 (State d × State d)) : State d :=
  fderiv ℝ F p.ofLp.1 p.ofLp.2

private lemma contDiff_jacEvalPhi {F : State d → State d} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (jacEvalPhi F) := by
  let e : WithLp 2 (State d × State d) →L[ℝ] State d × State d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (State d) (State d)).toContinuousLinearMap
  have he : ContDiff ℝ 1 e := e.contDiff
  have h1 : ContDiff ℝ 1 fun p : WithLp 2 (State d × State d) ↦ fderiv ℝ F (e p).1 :=
    (hF.fderiv_right (by norm_num)).comp (ContDiff.fst he)
  have h2 : ContDiff ℝ 1 fun p : WithLp 2 (State d × State d) ↦ (e p).2 := ContDiff.snd he
  exact h1.clm_apply h2

private lemma fderiv_jacEvalPhi {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (p q : WithLp 2 (State d × State d)) :
    fderiv ℝ (jacEvalPhi F) p q =
      fderiv ℝ (fderiv ℝ F) p.ofLp.1 q.ofLp.1 p.ofLp.2 + fderiv ℝ F p.ofLp.1 q.ofLp.2 := by
  let e : WithLp 2 (State d × State d) →L[ℝ] State d × State d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (State d) (State d)).toContinuousLinearMap
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hfst : HasFDerivAt (fun x : WithLp 2 (State d × State d) ↦ (e x).1)
      ((ContinuousLinearMap.fst ℝ (State d) (State d)).comp e) p :=
    (ContinuousLinearMap.fst ℝ (State d) (State d)).hasFDerivAt.comp p e.hasFDerivAt
  have hsnd : HasFDerivAt (fun x : WithLp 2 (State d × State d) ↦ (e x).2)
      ((ContinuousLinearMap.snd ℝ (State d) (State d)).comp e) p :=
    (ContinuousLinearMap.snd ℝ (State d) (State d)).hasFDerivAt.comp p e.hasFDerivAt
  have hDFp : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p.ofLp.1) p.ofLp.1 :=
    (hDF.differentiable one_ne_zero p.ofLp.1).hasFDerivAt
  have hc : HasFDerivAt (fun x : WithLp 2 (State d × State d) ↦ fderiv ℝ F (e x).1)
      ((fderiv ℝ (fderiv ℝ F) p.ofLp.1).comp
        ((ContinuousLinearMap.fst ℝ (State d) (State d)).comp e)) p :=
    hDFp.comp p hfst
  have hclm := hc.clm_apply hsnd
  have heq : (fun x ↦ fderiv ℝ F (e x).1 (e x).2) = jacEvalPhi F := rfl
  rw [heq] at hclm
  rw [hclm.fderiv]
  change (fderiv ℝ F (e p).1) (e q).2 +
      ((fderiv ℝ (fderiv ℝ F) p.ofLp.1) (e q).1) (e p).2 =
    fderiv ℝ (fderiv ℝ F) p.ofLp.1 q.ofLp.1 p.ofLp.2 + fderiv ℝ F p.ofLp.1 q.ofLp.2
  rw [add_comm]
  rfl

private lemma gammaOp_eq_volterra_compContDiff {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (y v : EnergySpace d T) :
    gammaOp F y v =
      volterraPrimitiveLIE
        (WithLp.toLp 2 (toL2L (compContDiff (pairEnergy y v) (contDiff_jacEvalPhi hF)), 0)) := by
  have hT : (0 : ℝ) < T := Fact.out
  apply (energyJetLIE (H := State d) (a := (0 : ℝ)) (b := T)).injective
  apply WithLp.ofLp_injective
  rw [energyJetLIE_apply, energyJetLIE_apply]
  ext1
  · change weakDerivL (gammaOp F y v) =
      weakDerivL (volterraPrimitiveLIE (WithLp.toLp 2
        (toL2L (compContDiff (pairEnergy y v) (contDiff_jacEvalPhi hF)), 0)))
    rw [weakDerivL_volterraPrimitiveLIE]
    apply Lp.ext
    filter_upwards [weakDerivL_gammaOp_ae_eq (hF.of_le (by norm_num)) y v,
      toL2L_ae_eq_toContinuousMapL (compContDiff (pairEnergy y v) (contDiff_jacEvalPhi hF)),
      ae_restrict_mem measurableSet_Ioo] with t hgam hcomp ht_mem
    change weakDerivL (gammaOp F y v) t =
      (toL2L (compContDiff (pairEnergy y v) (contDiff_jacEvalPhi hF))) t
    rw [hgam, hcomp, toContinuousMapL_compContDiff_apply, toContinuousMapL_pairEnergy_apply]
    dsimp only [jacEvalPhi]
    rw [evalExt_def, evalExt_def, projIcc_of_mem hT.le (Ioo_subset_Icc_self ht_mem)]
  · change evalLeftL (gammaOp F y v) =
      evalLeftL (volterraPrimitiveLIE (WithLp.toLp 2
        (toL2L (compContDiff (pairEnergy y v) (contDiff_jacEvalPhi hF)), 0)))
    rw [evalLeftL_gammaOp, evalLeftL_volterraPrimitiveLIE]
    rfl

/-- `H²` regularity `gammaOp F yh vh ∈ intervalH2Submodule (State d) 0 T` for `C²` vector
fields `F`. -/
theorem gammaOp_mem_intervalH2Submodule {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (yh vh : EnergySpace d T) :
    gammaOp F yh vh ∈ intervalH2Submodule (State d) 0 T := by
  rw [gammaOp_eq_volterra_compContDiff hF yh vh]
  exact (volterraPrimitive_toL2L_mem_intervalH2Submodule
    (compContDiff (pairEnergy yh vh) (contDiff_jacEvalPhi hF)) 0).1

/-- Almost-everywhere formula for `secondWeakDeriv (gammaOp F yh vh)` when `F` is `C²`:
`Γ''(t; vh) = D²F(yh(t)) (yh'(t)) (vh(t)) + DF(yh(t)) (vh'(t))`. -/
theorem secondWeakDeriv_gammaOp_ae_eq {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (yh vh : EnergySpace d T) :
    (secondWeakDeriv (gammaOp F yh vh) : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ fderiv ℝ (fderiv ℝ F) (evalExt yh t) (weakDerivL yh t) (evalExt vh t) +
        fderiv ℝ F (evalExt yh t) (weakDerivL vh t) := by
  have hT : (0 : ℝ) < T := Fact.out
  have hsec : secondWeakDeriv (gammaOp F yh vh) =
      weakDerivL (compContDiff (pairEnergy yh vh) (contDiff_jacEvalPhi hF)) := by
    rw [gammaOp_eq_volterra_compContDiff hF yh vh]
    exact (volterraPrimitive_toL2L_mem_intervalH2Submodule
      (compContDiff (pairEnergy yh vh) (contDiff_jacEvalPhi hF)) 0).2
  rw [hsec]
  filter_upwards [weakDerivL_compContDiff_ae_eq (pairEnergy yh vh) (contDiff_jacEvalPhi hF),
    weakDerivL_pairEnergy_ae_eq yh vh, ae_restrict_mem measurableSet_Ioo] with t hc hp ht_mem
  rw [hc, hp, toContinuousMapL_pairEnergy_apply, fderiv_jacEvalPhi hF,
    evalExt_def, evalExt_def, projIcc_of_mem hT.le (Ioo_subset_Icc_self ht_mem)]

/-- Second-derivative `L²` bound for `gammaOp F yh vh` (`\eqref{Eq_Gamma_est5}`):
`‖Γ''(·; vh)‖_{L²} ≤ (embContConst * supFDeriv2On F B * (r + ‖yStar‖) + supFDerivOn F B) * ‖vh‖`
for any `yh ∈ Metric.ball yStar r`. -/
theorem norm_secondWeakDeriv_gammaOp_le [NeZero d] {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {yStar yh : EnergySpace d T} {r : ℝ} (hyh : yh ∈ Metric.ball yStar r) (vh : EnergySpace d T) :
    ‖secondWeakDeriv (gammaOp F yh vh)‖ ≤
      (embContConst d T * supFDeriv2On F (tubeSet yStar r) * (r + ‖yStar‖) +
        supFDerivOn F (tubeSet yStar r)) * ‖vh‖ := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let M₁ : ℝ := supFDerivOn F (tubeSet yStar r)
  let M₂ : ℝ := supFDeriv2On F (tubeSet yStar r)
  have hM₁_nn : 0 ≤ M₁ := supFDerivOn_nonneg F (tubeSet yStar r)
  have hM₂_nn : 0 ≤ M₂ := supFDeriv2On_nonneg F (tubeSet yStar r)
  have hyh_ball : ‖yh - yStar‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hyh
  have hyh_norm : ‖yh‖ ≤ r + ‖yStar‖ := by
    calc ‖yh‖ = ‖(yh - yStar) + yStar‖ := by abel_nf
      _ ≤ ‖yh - yStar‖ + ‖yStar‖ := norm_add_le _ _
      _ ≤ r + ‖yStar‖ := by linarith
  have hc₁_nn : 0 ≤ embContConst d T * M₂ * ‖vh‖ :=
    mul_nonneg (mul_nonneg embContConst_nonneg hM₂_nn) (norm_nonneg vh)
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ‖secondWeakDeriv (gammaOp F yh vh) t‖ ≤
        (embContConst d T * M₂ * ‖vh‖) * ‖weakDerivL yh t‖ + M₁ * ‖weakDerivL vh t‖ := by
    filter_upwards [secondWeakDeriv_gammaOp_ae_eq hF yh vh] with t hsec
    rw [hsec]
    have hmem : evalExt yh t ∈ tubeSet yStar r := evalExt_mem_tubeSet_of_mem_ball hyh t
    have hD2 : ‖fderiv ℝ (fderiv ℝ F) (evalExt yh t)‖ ≤ M₂ :=
      norm_fderiv2_le_supFDeriv2On_tubeSet hF hmem
    have hD1 : ‖fderiv ℝ F (evalExt yh t)‖ ≤ M₁ := norm_fderiv_le_supFDerivOn_tubeSet hF1 hmem
    have hA : ‖fderiv ℝ (fderiv ℝ F) (evalExt yh t) (weakDerivL yh t) (evalExt vh t)‖ ≤
        (embContConst d T * M₂ * ‖vh‖) * ‖weakDerivL yh t‖ := by
      calc ‖fderiv ℝ (fderiv ℝ F) (evalExt yh t) (weakDerivL yh t) (evalExt vh t)‖
          ≤ ‖fderiv ℝ (fderiv ℝ F) (evalExt yh t) (weakDerivL yh t)‖ * ‖evalExt vh t‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ F) (evalExt yh t)‖ * ‖weakDerivL yh t‖) * ‖evalExt vh t‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M₂ * ‖weakDerivL yh t‖) * (embContConst d T * ‖vh‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hD2 (norm_nonneg _))
              (norm_evalExt_le_embContConst vh t) (norm_nonneg _)
              (mul_nonneg hM₂_nn (norm_nonneg _))
        _ = (embContConst d T * M₂ * ‖vh‖) * ‖weakDerivL yh t‖ := by ring
    have hB : ‖fderiv ℝ F (evalExt yh t) (weakDerivL vh t)‖ ≤ M₁ * ‖weakDerivL vh t‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hD1 (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add hA hB)
  calc ‖secondWeakDeriv (gammaOp F yh vh)‖
      ≤ (embContConst d T * M₂ * ‖vh‖) * ‖weakDerivL yh‖ + M₁ * ‖weakDerivL vh‖ :=
        lp_norm_le_add_of_ae_le hc₁_nn hM₁_nn hae
    _ ≤ (embContConst d T * M₂ * ‖vh‖) * (r + ‖yStar‖) + M₁ * ‖vh‖ :=
        add_le_add (mul_le_mul_of_nonneg_left ((norm_weakDerivL_le yh).trans hyh_norm) hc₁_nn)
          (mul_le_mul_of_nonneg_left (norm_weakDerivL_le vh) hM₁_nn)
    _ = (embContConst d T * M₂ * (r + ‖yStar‖) + M₁) * ‖vh‖ := by ring

/-- **Lemma `\label{Lem_EL_identity_RHS}` (`\eqref{Eq_Gamma_est_goal}`).** For `yh ∈ p1Submodule`
inside `Metric.ball yStar r`, the right-hand side of `\eqref{Eq_EL_identity_rearranged}` satisfies
`|⟪Π_h^⊥ γ, Π_h^⊥ Γ(·; vh)⟫_X| ≤ C * ‖(w_*[y_*^h])''‖_{L²} * ‖vh‖ * P.mesh ^ 2`
for every `vh ∈ p1Submodule P hP`, with a constant `C > 0` independent of `P` and `yh`. -/
theorem el_identity_rhs_estimate [NeZero d] {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (fH1 : EnergySpace d T) (g : State d) (yStar : EnergySpace d T) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts) (yh : EnergySpace d T),
      yh ∈ p1Submodule P hP → yh ∈ Metric.ball yStar r → ∀ vh ∈ p1Submodule P hP,
        |⟪(yh - auxSol F (toL2L fH1) g yh) -
              ((p1Submodule P hP).starProjection (yh - auxSol F (toL2L fH1) g yh) :
                EnergySpace d T),
            gammaOp F yh vh -
              ((p1Submodule P hP).starProjection (gammaOp F yh vh) : EnergySpace d T)⟫_ℝ| ≤
          C * ‖secondWeakDeriv (auxSol F (toL2L fH1) g yh)‖ * ‖vh‖ * P.mesh ^ 2 := by
  let K : ℝ := embContConst d T * supFDeriv2On F (tubeSet yStar r) * (r + ‖yStar‖) +
    supFDerivOn F (tubeSet yStar r)
  have hK_nn : 0 ≤ K := by
    have := embContConst_nonneg (d := d) (T := T)
    have := supFDeriv2On_nonneg F (tubeSet yStar r)
    have := supFDerivOn_nonneg F (tubeSet yStar r)
    have : 0 ≤ r + ‖yStar‖ := add_nonneg hr.le (norm_nonneg yStar)
    positivity
  refine ⟨K + 1, by linarith, fun P hP yh hyh_V hyh_ball vh _ ↦ ?_⟩
  let w : EnergySpace d T := auxSol F (toL2L fH1) g yh
  let γ : EnergySpace d T := yh - w
  have hγ_proj : γ - ((p1Submodule P hP).starProjection γ : EnergySpace d T) =
      -(w - ((p1Submodule P hP).starProjection w : EnergySpace d T)) := by
    have hyh_proj : ((p1Submodule P hP).starProjection yh : EnergySpace d T) = yh := by
      rw [Submodule.starProjection_eq_self_iff]
      exact hyh_V
    dsimp only [γ]
    rw [map_sub, hyh_proj]
    abel
  have hγ_norm : ‖γ - ((p1Submodule P hP).starProjection γ : EnergySpace d T)‖ ≤
      P.mesh * ‖secondWeakDeriv w‖ := by
    rw [hγ_proj, norm_neg]
    exact norm_sub_starProjection_p1Submodule_le P hP
      (auxSol_mem_intervalH2Submodule (hF.of_le (by norm_num)) fH1 g yh)
  have hΓ_norm : ‖gammaOp F yh vh -
      ((p1Submodule P hP).starProjection (gammaOp F yh vh) : EnergySpace d T)‖ ≤
      K * ‖vh‖ * P.mesh := by
    calc ‖gammaOp F yh vh -
            ((p1Submodule P hP).starProjection (gammaOp F yh vh) : EnergySpace d T)‖
        ≤ P.mesh * ‖secondWeakDeriv (gammaOp F yh vh)‖ :=
          norm_sub_starProjection_p1Submodule_le P hP (gammaOp_mem_intervalH2Submodule hF yh vh)
      _ ≤ P.mesh * (K * ‖vh‖) :=
          mul_le_mul_of_nonneg_left (norm_secondWeakDeriv_gammaOp_le hF hyh_ball vh) P.mesh_nonneg
      _ = K * ‖vh‖ * P.mesh := by ring
  calc |⟪γ - ((p1Submodule P hP).starProjection γ : EnergySpace d T),
          gammaOp F yh vh -
            ((p1Submodule P hP).starProjection (gammaOp F yh vh) : EnergySpace d T)⟫_ℝ|
      ≤ ‖γ - ((p1Submodule P hP).starProjection γ : EnergySpace d T)‖ *
          ‖gammaOp F yh vh -
            ((p1Submodule P hP).starProjection (gammaOp F yh vh) : EnergySpace d T)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (P.mesh * ‖secondWeakDeriv w‖) * (K * ‖vh‖ * P.mesh) :=
        mul_le_mul hγ_norm hΓ_norm (norm_nonneg _) (mul_nonneg P.mesh_nonneg (norm_nonneg _))
    _ = K * ‖secondWeakDeriv w‖ * ‖vh‖ * P.mesh ^ 2 := by ring
    _ ≤ (K + 1) * ‖secondWeakDeriv w‖ * ‖vh‖ * P.mesh ^ 2 := by
        have hnn : 0 ≤ ‖secondWeakDeriv w‖ * ‖vh‖ * P.mesh ^ 2 := by positivity
        nlinarith

end GammaH2AndRhsEstimate

/-! ### 2. Lemma `\label{Lem_EL_identity_LHS}` and Proposition `\label{Prop_errest_part1}` -/

section LhsAndPropErrestPart1

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- **Lemma `\label{Lem_EL_identity_LHS}` (`\eqref{Eq_vh_choice}`, `\eqref{Eq_vhat_est}`).**
When `embL2Const d T * supFDerivOn F (tubeSet yStar r) < 1` and `yh ∈ V ∩ Metric.ball yStar r`,
there exists a unique `vHat ∈ V` solving `vHat - Π_V Γ(·; vHat) = yh - w^h_*[yh]`, and it
satisfies `‖vHat‖ ≤ (1 / (1 - embL2Const d T * supFDerivOn F B)) * ‖yh - w^h_*[yh]‖`. -/
theorem el_identity_lhs_existsUnique [NeZero d] {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (g : State d) (yStar : EnergySpace d T) {r : ℝ}
    {V : Submodule ℝ (EnergySpace d T)} [CompleteSpace V] {yh : EnergySpace d T}
    (hyh_V : yh ∈ V) (hyh_ball : yh ∈ Metric.ball yStar r)
    (hsmall : embL2Const d T * supFDerivOn F (tubeSet yStar r) < 1) :
    (∃! vHat : EnergySpace d T,
      vHat ∈ V ∧
        vHat - (V.starProjection (gammaOp F yh vHat) : EnergySpace d T) =
          yh - auxLsfemSol F f g V yh) ∧
    ∀ vHat ∈ V,
      vHat - (V.starProjection (gammaOp F yh vHat) : EnergySpace d T) =
        yh - auxLsfemSol F f g V yh →
      ‖vHat‖ ≤
        (1 / (1 - embL2Const d T * supFDerivOn F (tubeSet yStar r))) *
          ‖yh - auxLsfemSol F f g V yh‖ := by
  let ψ : V →L[ℝ] V :=
    V.orthogonalProjectionOnto.comp ((gammaCLM F hF yh).comp V.subtypeL)
  let B : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - ψ
  have hψ_norm : ‖ψ‖ ≤ embL2Const d T * supFDerivOn F (tubeSet yStar r) := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg embL2Const_nonneg (supFDerivOn_nonneg F (tubeSet yStar r))) fun x ↦ ?_
    calc ‖ψ x‖ = ‖V.orthogonalProjectionOnto (gammaCLM F hF yh (x : EnergySpace d T))‖ := rfl
      _ ≤ ‖V.orthogonalProjectionOnto‖ * ‖gammaCLM F hF yh (x : EnergySpace d T)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖gammaCLM F hF yh (x : EnergySpace d T)‖ :=
          mul_le_mul_of_nonneg_right V.orthogonalProjectionOnto_norm_le (norm_nonneg _)
      _ = ‖gammaOp F yh (x : EnergySpace d T)‖ := by rw [one_mul, gammaCLM_apply]
      _ ≤ supFDerivOn F (tubeSet yStar r) * embL2Const d T * ‖(x : EnergySpace d T)‖ :=
          norm_gammaOp_le hF hyh_ball x
      _ = (embL2Const d T * supFDerivOn F (tubeSet yStar r)) * ‖x‖ := by
          change supFDerivOn F (tubeSet yStar r) * embL2Const d T * ‖x‖ = _; ring
  have hpert : ‖B - (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap‖ *
      ‖(ContinuousLinearEquiv.refl ℝ V).symm.toContinuousLinearMap‖ < 1 := by
    have hsub : B - (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap = -ψ := by
      dsimp only [B]; ext x; simp
    rw [hsub, norm_neg ψ]
    have hid_le : ‖(ContinuousLinearEquiv.refl ℝ V).symm.toContinuousLinearMap‖ ≤ 1 := by
      change ‖ContinuousLinearMap.id ℝ V‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    calc ‖ψ‖ * ‖(ContinuousLinearEquiv.refl ℝ V).symm.toContinuousLinearMap‖
        ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hid_le (norm_nonneg ψ)
      _ = ‖ψ‖ := mul_one _
      _ ≤ embL2Const d T * supFDerivOn F (tubeSet yStar r) := hψ_norm
      _ < 1 := hsmall
  let E := neumannPerturbEquiv (ContinuousLinearEquiv.refl ℝ V) B hpert
  let rhs : V := ⟨yh - auxLsfemSol F f g V yh, V.sub_mem hyh_V (auxLsfemSol_mem F f g V yh)⟩
  let v0 : V := E.symm rhs
  have hB_coe : ∀ x : V,
      ((B x : V) : EnergySpace d T) =
        (x : EnergySpace d T) - (V.starProjection (gammaOp F yh x) : EnergySpace d T) := fun x ↦ by
    dsimp only [B, ψ]
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_sub, Submodule.coe_subtypeL,
      Submodule.coe_subtype, gammaCLM_apply, Submodule.starProjection_apply]
  have hE_eq : (v0 : EnergySpace d T) -
      (V.starProjection (gammaOp F yh (v0 : EnergySpace d T)) : EnergySpace d T) =
      yh - auxLsfemSol F f g V yh := by
    have h2 : B v0 = rhs := by
      simpa only [E, neumannPerturbEquiv_apply] using E.apply_symm_apply rhs
    exact (hB_coe v0).symm.trans (congrArg Subtype.val h2)
  have hden_pos : 0 < 1 - embL2Const d T * supFDerivOn F (tubeSet yStar r) := sub_pos.mpr hsmall
  refine ⟨⟨(v0 : EnergySpace d T), ⟨v0.2, hE_eq⟩, fun w ⟨hwV, hw_eq⟩ ↦ ?_⟩,
      fun w hwV hw_eq ↦ ?_⟩
  · have hEw : E ⟨w, hwV⟩ = rhs := by
      simpa only [E, neumannPerturbEquiv_apply] using Subtype.ext ((hB_coe ⟨w, hwV⟩).trans hw_eq)
    exact congrArg Subtype.val (E.eq_symm_apply.mpr hEw)
  · let wSub : V := ⟨w, hwV⟩
    have hBw : B wSub = rhs := Subtype.ext ((hB_coe wSub).trans hw_eq)
    have hlb : (1 - embL2Const d T * supFDerivOn F (tubeSet yStar r)) * ‖wSub‖ ≤ ‖B wSub‖ := by
      have hψ_w : ‖ψ wSub‖ ≤ (embL2Const d T * supFDerivOn F (tubeSet yStar r)) * ‖wSub‖ :=
        (ContinuousLinearMap.le_opNorm ψ wSub).trans
          (mul_le_mul_of_nonneg_right hψ_norm (norm_nonneg wSub))
      have htri : ‖wSub‖ - ‖ψ wSub‖ ≤ ‖wSub - ψ wSub‖ := norm_sub_norm_le wSub (ψ wSub)
      change (1 - embL2Const d T * supFDerivOn F (tubeSet yStar r)) * ‖wSub‖ ≤ ‖wSub - ψ wSub‖
      linarith
    rw [hBw] at hlb
    have h1 := (le_div_iff₀' hden_pos).mpr hlb
    change ‖wSub‖ ≤ (1 / (1 - embL2Const d T * supFDerivOn F (tubeSet yStar r))) * ‖rhs‖
    simpa only [one_div, inv_mul_eq_div] using h1

/-- **Proposition `\label{Prop_errest_part1}` (`\eqref{Eq_errest_part1_goal}`).**
For any local `lsfem` minimizer `yh` of `J` on `p1Submodule P hP` lying in `Metric.ball yStar r`,
`‖yh - w^h_*[yh]‖_X ≤ (C * ‖(w_*[yh])''‖_{L²} / (1 - embL2Const * supFDerivOn F B)) * P.mesh ^ 2`.
-/
theorem prop_errest_part1 [NeZero d] {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (fH1 : EnergySpace d T) (g : State d) (yStar : EnergySpace d T) {r : ℝ} (hr : 0 < r)
    (hsmall : embL2Const d T * supFDerivOn F (tubeSet yStar r) < 1) :
    ∃ C > 0, ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts) (yh : EnergySpace d T),
      IsLocalLsfemMinimizer F (toL2L fH1) g (p1Submodule P hP) yh →
        yh ∈ Metric.ball yStar r →
        ‖yh - auxLsfemSol F (toL2L fH1) g (p1Submodule P hP) yh‖ ≤
          (C * ‖secondWeakDeriv (auxSol F (toL2L fH1) g yh)‖ /
              (1 - embL2Const d T * supFDerivOn F (tubeSet yStar r))) *
            P.mesh ^ 2 := by
  obtain ⟨C, hC_pos, hRHS⟩ := el_identity_rhs_estimate hF fH1 g yStar hr
  refine ⟨C, hC_pos, fun P hP yh hyh_min hyh_ball ↦ ?_⟩
  have hyh_V : yh ∈ p1Submodule P hP :=
    ((isLocalLsfemMinimizer_def F (toL2L fH1) g (p1Submodule P hP) yh).mp hyh_min).1
  obtain ⟨⟨vHat, ⟨hvHat_V, hvHat_eq⟩, _⟩, hvHat_bnd⟩ :=
    el_identity_lhs_existsUnique (hF.of_le (by norm_num)) (toL2L fH1) g yStar hyh_V hyh_ball
      hsmall
  have hvHat_norm := hvHat_bnd vHat hvHat_V hvHat_eq
  let V : Submodule ℝ (EnergySpace d T) := p1Submodule P hP
  let w : EnergySpace d T := auxSol F (toL2L fH1) g yh
  let wh : EnergySpace d T := auxLsfemSol F (toL2L fH1) g V yh
  have horth_wh : ⟪wh - w, yh - wh⟫_ℝ = 0 := by
    have hmem : w - wh ∈ Vᗮ := by
      dsimp only [wh]; rw [auxLsfemSol_def]
      exact V.sub_starProjection_mem_orthogonal w
    have h1 := hmem (yh - wh) (V.sub_mem hyh_V (auxLsfemSol_mem F (toL2L fH1) g V yh))
    rw [real_inner_comm] at h1
    simpa only [← neg_sub w wh, inner_neg_left, neg_eq_zero] using h1
  have hlhs_sq : ⟪yh - w, vHat - (V.starProjection (gammaOp F yh vHat) : EnergySpace d T)⟫_ℝ =
      ‖yh - wh‖ ^ 2 := by
    rw [hvHat_eq]
    have hsplit : yh - w = (yh - wh) + (wh - w) := by abel
    rw [hsplit, inner_add_left, horth_wh, add_zero, real_inner_self_eq_norm_sq]
  have hrearr := geometric_orthogonality_rearranged (hF.of_le (by norm_num)) hyh_min vHat hvHat_V
  have hrhs_le := hRHS P hP yh hyh_V hyh_ball vHat hvHat_V
  have hsq_le : ‖yh - wh‖ ^ 2 ≤
      (C * ‖secondWeakDeriv w‖ / (1 - embL2Const d T * supFDerivOn F (tubeSet yStar r))) *
        P.mesh ^ 2 * ‖yh - wh‖ := by
    calc ‖yh - wh‖ ^ 2
        = ⟪yh - w, vHat - (V.starProjection (gammaOp F yh vHat) : EnergySpace d T)⟫_ℝ :=
          hlhs_sq.symm
      _ = ⟪(yh - w) - (V.starProjection (yh - w) : EnergySpace d T),
            gammaOp F yh vHat - (V.starProjection (gammaOp F yh vHat) : EnergySpace d T)⟫_ℝ :=
          hrearr
      _ ≤ |⟪(yh - w) - (V.starProjection (yh - w) : EnergySpace d T),
            gammaOp F yh vHat - (V.starProjection (gammaOp F yh vHat) : EnergySpace d T)⟫_ℝ| :=
          le_abs_self _
      _ ≤ C * ‖secondWeakDeriv w‖ * ‖vHat‖ * P.mesh ^ 2 := hrhs_le
      _ ≤ C * ‖secondWeakDeriv w‖ *
            ((1 / (1 - embL2Const d T * supFDerivOn F (tubeSet yStar r))) * ‖yh - wh‖) *
            P.mesh ^ 2 := by gcongr
      _ = (C * ‖secondWeakDeriv w‖ / (1 - embL2Const d T * supFDerivOn F (tubeSet yStar r))) *
            P.mesh ^ 2 * ‖yh - wh‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg (yh - wh)) with hz | hpos
  · change ‖yh - wh‖ ≤ _
    rw [← hz]
    have hden_pos : 0 < 1 - embL2Const d T * supFDerivOn F (tubeSet yStar r) := sub_pos.mpr hsmall
    positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq_le) hpos

end LhsAndPropErrestPart1

/-! ### 3. Lemma `\label{Corr_errest_part1}`, Contraction, and Theorem `\label{Thm_errest}` -/

section UniformH2AndMainTheorem

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- **Lemma `\label{Corr_errest_part1}` (`\eqref{Eq_errest_part1_goal2}`).** Uniform `H²` norm
bound on the auxiliary exact solution `w_*[yh]` for `yh ∈ Metric.ball yStar r`:
`‖(w_*[yh])''‖_{L²} ≤ ‖(w_*[y_*])''‖_{L²} + supFDerivOn F B * (r + 2 * ‖yStar‖)`. -/
theorem secondWeakDeriv_auxSol_le [NeZero d] {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (fH1 : EnergySpace d T) (g : State d) {yStar yh : EnergySpace d T} {r : ℝ}
    (hyh : yh ∈ Metric.ball yStar r) :
    ‖secondWeakDeriv (auxSol F (toL2L fH1) g yh)‖ ≤
      ‖secondWeakDeriv (auxSol F (toL2L fH1) g yStar)‖ +
        supFDerivOn F (tubeSet yStar r) * (r + 2 * ‖yStar‖) := by
  let M : ℝ := supFDerivOn F (tubeSet yStar r)
  have hM_nn : 0 ≤ M := supFDerivOn_nonneg F (tubeSet yStar r)
  have hr_pos : 0 < r := by linarith [Metric.mem_ball.mp hyh, dist_nonneg (x := yh) (y := yStar)]
  have hyh_ball : ‖yh - yStar‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hyh
  have hyh_norm : ‖yh‖ ≤ r + ‖yStar‖ := by
    calc ‖yh‖ = ‖(yh - yStar) + yStar‖ := by abel_nf
      _ ≤ ‖yh - yStar‖ + ‖yStar‖ := norm_add_le _ _
      _ ≤ r + ‖yStar‖ := by linarith
  let w_yh := auxSol F (toL2L fH1) g yh
  let w_yStar := auxSol F (toL2L fH1) g yStar
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ‖(secondWeakDeriv w_yh - secondWeakDeriv w_yStar) t‖ ≤
        M * ‖weakDerivL yh t‖ + M * ‖weakDerivL yStar t‖ := by
    filter_upwards [Lp.coeFn_sub (secondWeakDeriv w_yh) (secondWeakDeriv w_yStar),
      secondWeakDeriv_auxSol_ae_eq hF fH1 g yh,
      secondWeakDeriv_auxSol_ae_eq hF fH1 g yStar] with t hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, add_sub_add_right_eq_sub]
    have hDF_yh : ‖fderiv ℝ F (evalExt yh t)‖ ≤ M :=
      norm_fderiv_le_supFDerivOn_tubeSet hF (evalExt_mem_tubeSet_of_mem_ball hyh t)
    have hDF_yStar : ‖fderiv ℝ F (evalExt yStar t)‖ ≤ M := by
      rw [evalExt_def]
      exact norm_fderiv_le_supFDerivOn_tubeSet hF (evalAtL_mem_tubeSet_self yStar hr_pos _)
    calc ‖fderiv ℝ F (evalExt yh t) (weakDerivL yh t) -
            fderiv ℝ F (evalExt yStar t) (weakDerivL yStar t)‖
        ≤ ‖fderiv ℝ F (evalExt yh t) (weakDerivL yh t)‖ +
            ‖fderiv ℝ F (evalExt yStar t) (weakDerivL yStar t)‖ := norm_sub_le _ _
      _ ≤ ‖fderiv ℝ F (evalExt yh t)‖ * ‖weakDerivL yh t‖ +
            ‖fderiv ℝ F (evalExt yStar t)‖ * ‖weakDerivL yStar t‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ M * ‖weakDerivL yh t‖ + M * ‖weakDerivL yStar t‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hDF_yh (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hDF_yStar (norm_nonneg _))
  have hdiff_le : ‖secondWeakDeriv w_yh - secondWeakDeriv w_yStar‖ ≤ M * (r + 2 * ‖yStar‖) := by
    calc ‖secondWeakDeriv w_yh - secondWeakDeriv w_yStar‖
        ≤ M * ‖weakDerivL yh‖ + M * ‖weakDerivL yStar‖ := lp_norm_le_add_of_ae_le hM_nn hM_nn hae
      _ ≤ M * (r + ‖yStar‖) + M * ‖yStar‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ((norm_weakDerivL_le yh).trans hyh_norm) hM_nn)
            (mul_le_mul_of_nonneg_left (norm_weakDerivL_le yStar) hM_nn)
      _ = M * (r + 2 * ‖yStar‖) := by ring
  calc ‖secondWeakDeriv w_yh‖
      = ‖(secondWeakDeriv w_yh - secondWeakDeriv w_yStar) + secondWeakDeriv w_yStar‖ := by abel_nf
    _ ≤ ‖secondWeakDeriv w_yh - secondWeakDeriv w_yStar‖ + ‖secondWeakDeriv w_yStar‖ :=
        norm_add_le _ _
    _ ≤ ‖secondWeakDeriv w_yStar‖ + M * (r + 2 * ‖yStar‖) := by linarith

/-- Integral contraction (`\eqref{Eq_errest2}`): when `yStar` is a strong solution, `F` is
`L`-Lipschitz on `tubeSet yStar r`, and `yh ∈ Metric.ball yStar r`,
`‖toL2L yStar - toL2L (auxSol F f g yh)‖ ≤ (L * T / √2) * ‖toL2L yStar - toL2L yh‖`. -/
theorem norm_toL2L_sub_auxSol_le [NeZero d] {F : State d → State d}
    {f : StateL2 d T} {g : State d} {yStar yh : EnergySpace d T} {r : ℝ} {L : ℝ≥0}
    (hyStar : IsStrongSolution F f g yStar) (hLip : LipschitzOnWith L F (tubeSet yStar r))
    (hyh : yh ∈ Metric.ball yStar r) :
    ‖toL2L yStar - toL2L (auxSol F f g yh)‖ ≤
      ((L : ℝ) * T / Real.sqrt 2) * ‖toL2L yStar - toL2L yh‖ := by
  have hT : (0 : ℝ) < T := Fact.out
  have hr_pos : 0 < r := by linarith [Metric.mem_ball.mp hyh, dist_nonneg (x := yh) (y := yStar)]
  have hmem_yStar : ∀ s, evalExt yStar s ∈ tubeSet yStar r := fun s ↦ by
    rw [evalExt_def]; exact evalAtL_mem_tubeSet_self yStar hr_pos _
  have hmem_yh : ∀ s, evalExt yh s ∈ tubeSet yStar r := evalExt_mem_tubeSet_of_mem_ball hyh
  have hae_yStar : (composeL2 F yStar : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun s ↦ F (evalExt yStar s) := by
    have hcont : Continuous fun s ↦ F (evalExt yStar s) :=
      hLip.continuousOn.comp_continuous (continuous_evalExt yStar) hmem_yStar
    have h : MemLp (fun s ↦ F (evalExt yStar s)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
      memLp_two_Ioo_of_continuousOn_Icc hcont.continuousOn
    rw [composeL2_eq_toLp h]; exact h.coeFn_toLp
  have hae_yh : (composeL2 F yh : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun s ↦ F (evalExt yh s) := by
    have hcont : Continuous fun s ↦ F (evalExt yh s) :=
      hLip.continuousOn.comp_continuous (continuous_evalExt yh) hmem_yh
    have h : MemLp (fun s ↦ F (evalExt yh s)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
      memLp_two_Ioo_of_continuousOn_Icc hcont.continuousOn
    rw [composeL2_eq_toLp h]; exact h.coeFn_toLp
  let e : EnergySpace d T := yStar - auxSol F f g yh
  obtain ⟨hyStar_init, hyStar_wd⟩ := (isStrongSolution_def F f g yStar).mp hyStar
  have he_left : evalLeftL e = 0 := by rw [map_sub, hyStar_init, evalLeftL_auxSol, sub_self]
  have he_wd : weakDerivL e = composeL2 F yStar - composeL2 F yh := by
    rw [map_sub, hyStar_wd, weakDerivL_auxSol, add_sub_add_right_eq_sub]
  have hwe_ae : (fun s ↦ ‖weakDerivL e s‖) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun s ↦ (L : ℝ) * ‖toL2L (yStar - yh) s‖ := by
    rw [he_wd]
    filter_upwards [Lp.coeFn_sub (composeL2 F yStar) (composeL2 F yh), hae_yStar, hae_yh,
      toL2L_ae_eq_evalExt (yStar - yh)] with s hsub h1 h2 hdiff
    rw [hsub, Pi.sub_apply, h1, h2, hdiff, evalExt_sub]
    simpa only [dist_eq_norm] using hLip.dist_le_mul _ (hmem_yStar s) _ (hmem_yh s)
  rw [show toL2L yStar - toL2L (auxSol F f g yh) = toL2L e from (map_sub toL2L yStar _).symm]
  let C0 : ℝ := (L : ℝ) ^ 2 * ‖toL2L yStar - toL2L yh‖ ^ 2
  have hpt : ∀ t : Icc (0 : ℝ) T, ‖evalAtL t e‖ ^ 2 ≤ C0 * (t : ℝ) := fun t ↦ by
    have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_right t.2.2
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := isFiniteMeasure_Ioo t
    have hwe_sub : MemLp (weakDerivL e : ℝ → State d) 2
        (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := by
      have h := (Lp.memLp (weakDerivL e)).restrict (Ioo (0 : ℝ) (t : ℝ))
      rwa [Measure.restrict_restrict_of_subset hsub] at h
    have hy_sub : MemLp (toL2L (yStar - yh) : ℝ → State d) 2
        (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := by
      have h := (Lp.memLp (toL2L (yStar - yh))).restrict (Ioo (0 : ℝ) (t : ℝ))
      rwa [Measure.restrict_restrict_of_subset hsub] at h
    have hnorm_le : ‖evalAtL t e‖ ≤
        (L : ℝ) * ∫ s in Ioo (0 : ℝ) (t : ℝ), ‖toL2L (yStar - yh) s‖ := by
      calc ‖evalAtL t e‖
          = ‖∫ s in Ioo (0 : ℝ) (t : ℝ), weakDerivL e s‖ := by
            rw [evalAtL_eq_evalLeftL_add_integral e t, he_left, zero_add,
              intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
        _ ≤ ∫ s in Ioo (0 : ℝ) (t : ℝ), ‖weakDerivL e s‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioo (0 : ℝ) (t : ℝ), (L : ℝ) * ‖toL2L (yStar - yh) s‖ :=
            MeasureTheory.integral_mono_ae (hwe_sub.norm.integrable one_le_two)
              ((hy_sub.norm.integrable one_le_two).const_mul _)
              (ae_restrict_of_ae_restrict_of_subset hsub hwe_ae)
        _ = (L : ℝ) * ∫ s in Ioo (0 : ℝ) (t : ℝ), ‖toL2L (yStar - yh) s‖ :=
            MeasureTheory.integral_const_mul _ _
    have hcs : (∫ s in Ioo (0 : ℝ) (t : ℝ), ‖toL2L (yStar - yh) s‖) ^ 2 ≤
        (t : ℝ) * ∫ s in Ioo (0 : ℝ) (t : ℝ), ‖toL2L (yStar - yh) s‖ ^ 2 := by
      have hcs0 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (μ := volume.restrict (Ioo (0 : ℝ) (t : ℝ)))
        (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ ‖toL2L (yStar - yh) s‖) (memLp_const 1) hy_sub.norm
      simpa only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le t.2.1, sub_zero] using hcs0
    have hint_mono : ∫ s in Ioo (0 : ℝ) (t : ℝ), ‖toL2L (yStar - yh) s‖ ^ 2 ≤
        ‖toL2L yStar - toL2L yh‖ ^ 2 := by
      rw [← map_sub toL2L yStar yh, ← Lp.integral_norm_sq_eq_norm_sq]
      exact setIntegral_mono_set ((Lp.memLp (toL2L (yStar - yh))).integrable_norm_pow two_ne_zero)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hsub)
    calc ‖evalAtL t e‖ ^ 2
        ≤ ((L : ℝ) * ∫ s in Ioo (0 : ℝ) (t : ℝ), ‖toL2L (yStar - yh) s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (L : ℝ) ^ 2 * (∫ s in Ioo (0 : ℝ) (t : ℝ), ‖toL2L (yStar - yh) s‖) ^ 2 := by ring
      _ ≤ (L : ℝ) ^ 2 * ((t : ℝ) * ∫ s in Ioo (0 : ℝ) (t : ℝ), ‖toL2L (yStar - yh) s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (L : ℝ) ^ 2 * ((t : ℝ) * ‖toL2L yStar - toL2L yh‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_mono t.2.1) (sq_nonneg _)
      _ = C0 * (t : ℝ) := by dsimp only [C0]; ring
  have hsq_le : ‖toL2L e‖ ^ 2 ≤
      (((L : ℝ) * T / Real.sqrt 2) * ‖toL2L yStar - toL2L yh‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun t ↦ ‖toL2L e t‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ ‖evalExt e t‖ ^ 2 :=
      (toL2L_ae_eq_evalExt e).mono fun t ht ↦ by dsimp only; rw [ht]
    rw [MeasureTheory.integral_congr_ae hae]
    have hint1 : IntegrableOn (fun t ↦ ‖evalExt e t‖ ^ 2) (Ioo (0 : ℝ) T) :=
      (((continuous_evalExt e).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun t : ℝ ↦ C0 * t) (Ioo (0 : ℝ) T) :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hcalc : ∫ t in Ioo (0 : ℝ) T, C0 * t = C0 * (T ^ 2 / 2) := by
      have hid : ∫ t in (0 : ℝ)..T, t = T ^ 2 / 2 := by
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
            (hasDerivAt_pow 2 x).div_const (2 : ℝ)
          have h2 : (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = x := by
            rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]; ring
          rwa [h2] at h1
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (continuous_id.intervalIntegrable 0 T)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_const_mul, hid]
    calc ∫ t in Ioo (0 : ℝ) T, ‖evalExt e t‖ ^ 2
        ≤ ∫ t in Ioo (0 : ℝ) T, C0 * t :=
          setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun t ht ↦ by
            have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
            rw [evalExt_of_mem e htIcc]; exact hpt ⟨t, htIcc⟩
      _ = C0 * (T ^ 2 / 2) := hcalc
      _ = (((L : ℝ) * T / Real.sqrt 2) * ‖toL2L yStar - toL2L yh‖) ^ 2 := by
          dsimp only [C0]
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
  have hrhs_nn : 0 ≤ ((L : ℝ) * T / Real.sqrt 2) * ‖toL2L yStar - toL2L yh‖ := by positivity
  nlinarith [norm_nonneg (toL2L e)]

/-- **Theorem `\label{Thm_errest}` (`\eqref{Eq_errest_goal}`, ball/H¹ version).**
Under `F ∈ C³`, `f = toL2L fH1`, strong solution `yStar`, local Lipschitz constant
`L * T / √2 < 1` on `tubeSet yStar r`, and Jacobian bound `supFDerivOn F B < 1 / embL2Const d T`,
every local `P₁`-`lsfem` minimizer `yh ∈ Metric.ball yStar r` satisfies
`‖toL2L yh - toL2L yStar‖ ≤ C * P.mesh ^ 2` for a constant `C > 0` independent of `P` and `yh`. -/
theorem optimal_lsfem_error_estimate_of_ball [NeZero d] {F : State d → State d}
    (hF : ContDiff ℝ 3 F) (fH1 : EnergySpace d T) (g : State d) {yStar : EnergySpace d T}
    (hyStar : IsStrongSolution F (toL2L fH1) g yStar) {r : ℝ} (hr : 0 < r) {L : ℝ≥0}
    (hLip : LipschitzOnWith L F (tubeSet yStar r))
    (hLip_small : (L : ℝ) * T / Real.sqrt 2 < 1)
    (hDF_small : supFDerivOn F (tubeSet yStar r) < 1 / embL2Const d T) :
    ∃ C > 0, ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts) (yh : EnergySpace d T),
      IsLocalLsfemMinimizer F (toL2L fH1) g (p1Submodule P hP) yh →
        yh ∈ Metric.ball yStar r → ‖toL2L yh - toL2L yStar‖ ≤ C * P.mesh ^ 2 := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hsmall : embL2Const d T * supFDerivOn F (tubeSet yStar r) < 1 := by
    have hc_pos : 0 < embL2Const d T := embL2Const_pos
    calc embL2Const d T * supFDerivOn F (tubeSet yStar r)
        < embL2Const d T * (1 / embL2Const d T) := mul_lt_mul_of_pos_left hDF_small hc_pos
      _ = 1 := mul_one_div_cancel hc_pos.ne'
  obtain ⟨C₁, hC₁_pos, hpart1⟩ := prop_errest_part1 hF2 fH1 g yStar hr hsmall
  let M_w : ℝ := ‖secondWeakDeriv (auxSol F (toL2L fH1) g yStar)‖ +
    supFDerivOn F (tubeSet yStar r) * (r + 2 * ‖yStar‖)
  have hM_w_nn : 0 ≤ M_w := by
    have := supFDerivOn_nonneg F (tubeSet yStar r)
    positivity
  let den_DF : ℝ := 1 - embL2Const d T * supFDerivOn F (tubeSet yStar r)
  have hden_DF_pos : 0 < den_DF := sub_pos.mpr hsmall
  let den_Lip : ℝ := 1 - (L : ℝ) * T / Real.sqrt 2
  have hden_Lip_pos : 0 < den_Lip := sub_pos.mpr hLip_small
  let Ctilde : ℝ := (1 + embL2Const d T * C₁ / den_DF) * M_w
  let C : ℝ := Ctilde / den_Lip + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ Ctilde / den_Lip := div_nonneg
      (mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg embL2Const_nonneg hC₁_pos.le)
        hden_DF_pos.le)) hM_w_nn) hden_Lip_pos.le
    linarith
  refine ⟨C, hC_pos, fun P hP yh hyh_min hyh_ball ↦ ?_⟩
  let w : EnergySpace d T := auxSol F (toL2L fH1) g yh
  let wh : EnergySpace d T := auxLsfemSol F (toL2L fH1) g (p1Submodule P hP) yh
  have hterm1 : ‖toL2L yStar - toL2L w‖ ≤ ((L : ℝ) * T / Real.sqrt 2) * ‖toL2L yStar - toL2L yh‖ :=
    norm_toL2L_sub_auxSol_le hyStar hLip hyh_ball
  have hw_h2_le : ‖secondWeakDeriv w‖ ≤ M_w := secondWeakDeriv_auxSol_le hF1 fH1 g hyh_ball
  have hterm2 : ‖toL2L w - toL2L wh‖ ≤ M_w * P.mesh ^ 2 := by
    calc ‖toL2L w - toL2L wh‖
        ≤ P.mesh ^ 2 * ‖secondWeakDeriv w‖ :=
          norm_toL2L_auxSol_sub_auxLsfemSol_le hF1 fH1 g yh P hP
      _ ≤ P.mesh ^ 2 * M_w := mul_le_mul_of_nonneg_left hw_h2_le (sq_nonneg _)
      _ = M_w * P.mesh ^ 2 := by ring
  have hterm3 : ‖toL2L wh - toL2L yh‖ ≤ (embL2Const d T * C₁ / den_DF) * M_w * P.mesh ^ 2 := by
    have h1 : ‖yh - wh‖ ≤ (C₁ * ‖secondWeakDeriv w‖ / den_DF) * P.mesh ^ 2 :=
      hpart1 P hP yh hyh_min hyh_ball
    have h2 : ‖yh - wh‖ ≤ (C₁ * M_w / den_DF) * P.mesh ^ 2 :=
      h1.trans (by gcongr)
    calc ‖toL2L wh - toL2L yh‖
        = ‖toL2L (yh - wh)‖ := by rw [map_sub, norm_sub_rev]
      _ ≤ embL2Const d T * ‖yh - wh‖ := norm_toL2L_le_embL2Const (yh - wh)
      _ ≤ embL2Const d T * ((C₁ * M_w / den_DF) * P.mesh ^ 2) :=
          mul_le_mul_of_nonneg_left h2 embL2Const_nonneg
      _ = (embL2Const d T * C₁ / den_DF) * M_w * P.mesh ^ 2 := by ring
  have htri : ‖toL2L yStar - toL2L yh‖ ≤
      ‖toL2L yStar - toL2L w‖ + ‖toL2L w - toL2L wh‖ + ‖toL2L wh - toL2L yh‖ := by
    have hsplit : toL2L yStar - toL2L yh =
        (toL2L yStar - toL2L w) + (toL2L w - toL2L wh) + (toL2L wh - toL2L yh) := by abel
    rw [hsplit]
    calc ‖(toL2L yStar - toL2L w) + (toL2L w - toL2L wh) + (toL2L wh - toL2L yh)‖
        ≤ ‖(toL2L yStar - toL2L w) + (toL2L w - toL2L wh)‖ + ‖toL2L wh - toL2L yh‖ :=
          norm_add_le _ _
      _ ≤ (‖toL2L yStar - toL2L w‖ + ‖toL2L w - toL2L wh‖) + ‖toL2L wh - toL2L yh‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖toL2L yStar - toL2L w‖ + ‖toL2L w - toL2L wh‖ + ‖toL2L wh - toL2L yh‖ := by ring
  have hcomb : den_Lip * ‖toL2L yStar - toL2L yh‖ ≤ Ctilde * P.mesh ^ 2 := by
    dsimp only [den_Lip, Ctilde]
    linarith
  have hfinal : ‖toL2L yStar - toL2L yh‖ ≤ (Ctilde / den_Lip) * P.mesh ^ 2 := by
    have h1 := (le_div_iff₀' hden_Lip_pos).mpr hcomb
    rwa [div_mul_eq_mul_div]
  rw [norm_sub_rev]
  calc ‖toL2L yStar - toL2L yh‖
      ≤ (Ctilde / den_Lip) * P.mesh ^ 2 := hfinal
    _ ≤ C * P.mesh ^ 2 := by
        have hnn : 0 ≤ P.mesh ^ 2 := sq_nonneg _
        dsimp only [C]
        nlinarith

/-- **Theorem `\label{Thm_errest}` (`\eqref{Eq_errest_goal}`, Assumption `(A1)` AC forcing form).**
Given `fFun : [0, T] → ℝ^d` absolutely continuous with `deriv fFun ∈ L²(0, T; ℝ^d)`, `F ∈ C³`,
strong solution `yStar`, local Lipschitz constant `L * T / √2 < 1` on `tubeSet yStar r`, and
`supFDerivOn F (tubeSet yStar r) < 1 / embL2Const d T`, every local `P₁`-`lsfem` minimizer
`yh ∈ Metric.ball yStar r` satisfies `‖toL2L yh - toL2L yStar‖ ≤ C * P.mesh ^ 2`. -/
theorem optimal_lsfem_error_estimate_of_ac [NeZero d] {F : State d → State d}
    (hF : ContDiff ℝ 3 F) {fFun : ℝ → State d}
    (hf : AbsolutelyContinuousOnInterval fFun 0 T)
    (hderiv : MemLp (deriv fFun) 2 (volume.restrict (Ioo (0 : ℝ) T))) (g : State d)
    (yStar : EnergySpace d T) :
    let hf_mem := memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)
    let fLp : StateL2 d T := hf_mem.toLp fFun
    IsStrongSolution F fLp g yStar → ∀ {r : ℝ}, 0 < r → ∀ {L : ℝ≥0},
      LipschitzOnWith L F (tubeSet yStar r) → (L : ℝ) * T / Real.sqrt 2 < 1 →
      supFDerivOn F (tubeSet yStar r) < 1 / embL2Const d T →
      ∃ C > 0, ∀ (P : IntervalSubdivision 0 T) (hP : StrictMono P.pts) (yh : EnergySpace d T),
        IsLocalLsfemMinimizer F fLp g (p1Submodule P hP) yh →
          yh ∈ Metric.ball yStar r → ‖toL2L yh - toL2L yStar‖ ≤ C * P.mesh ^ 2 := by
  dsimp only
  intro hyStar r hr L hLip hLip_small hDF_small
  let fH1 : EnergySpace d T := ofAbsolutelyContinuous hf hderiv
  have hf_eq : toL2L fH1 =
      (memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)).toLp fFun :=
    toL2L_ofAbsolutelyContinuous hf hderiv
  rw [← hf_eq] at hyStar ⊢
  exact optimal_lsfem_error_estimate_of_ball hF fH1 g hyStar hr hLip hLip_small hDF_small

end UniformH2AndMainTheorem

end Papers.arxiv_2109_15133
