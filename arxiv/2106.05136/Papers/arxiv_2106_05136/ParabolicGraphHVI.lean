module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, Anand Srivastav, "Hemivariational Inequalities on Graphs",
   arXiv:2106.05136, https://arxiv.org/abs/2106.05136. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05136.EllipticGraphHVI
public import Papers.arxiv_2106_05136.ParabolicSuperpotentialBounds
public import Papers.arxiv_2106_05136.ParabolicTimeDerivative

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Parabolic Hemivariational Inequalities on Locally Finite Graphs (Theorem 5.3)

This module completes the formalization of Section 5 ("Existence Result for parabolic problem")
of Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav,
*Hemivariational Inequalities on Graphs* (`arXiv:2106.05136v1`, `main.tex`, lines 645–777).

## Main declarations

- `Papers.arxiv_2106_05136.timeGraphLaplacianDualLp`,
  `Papers.arxiv_2106_05136.timeGraphLaplacianOp`,
  `Papers.arxiv_2106_05136.parabolicAffineOp`: Bochner–Sobolev realization of
  $\mathscr{L}_{\gamma,\kappa}^{\mathsf{G}}$ on $\mathcal{W}_0$ and the shifted affine operator
  $\Lambda\phi = \mathscr{L}_{\gamma,\kappa}^{\mathsf{G}}(\phi + \tilde\phi_0)$
  (`main.tex`, lines 671–688).
- `Papers.arxiv_2106_05136.timePivotDual`: pivot dual embedding of a source trajectory
  $\mathsf{f} \in \mathcal{W}_0$ into $\mathcal{W}_0^*$.
- `Papers.arxiv_2106_05136.IsParabolicWeakSol`,
  `Papers.arxiv_2106_05136.parabolicOperator`,
  `Papers.arxiv_2106_05136.IsParabolicInclusionSol`: weak solution predicate for `\eqref{para0}`,
  multivalued operator $\Lambda + \partial\mathsf{J}(\cdot + \tilde\phi_0)$, and inclusion
  problem `\eqref{prob00}` (`main.tex`, lines 646–660, 699, 758–763).
- `Papers.arxiv_2106_05136.isBoundedMultivaluedOp_parabolicOperator`,
  `Papers.arxiv_2106_05136.isLPseudomonotoneOp_parabolicOperator`: Claim 1
  (`main.tex`, lines 699–740).
- `Papers.arxiv_2106_05136.isCoerciveOp_parabolicOperator`,
  `Papers.arxiv_2106_05136.isCoerciveOp_parabolicOperator_of_inv`,
  `Papers.arxiv_2106_05136.counterexample_parabolic_weightBounds_coercivity`: Claim 2 and its
  single-vertex counterexample under literal `(G_2)` (`main.tex`, lines 454, 665, 741–753).
- `Papers.arxiv_2106_05136.isParabolicWeakSol_add_const_of_isParabolicInclusionSol`: Claim 3
  (`main.tex`, lines 764–774).
- `Papers.arxiv_2106_05136.exists_parabolicInclusionSol`,
  `Papers.arxiv_2106_05136.exists_parabolicWeakSol`, and `_of_inv` / `_of_timeAlphaJ` /
  `_of_alphaJ` / `_of_timeGraphW0` corollaries: Theorem 5.3 (``, lines 664–666).

## Source correspondence

- Section 5 (`main.tex`, lines 646–660): `IsParabolicWeakSol`.
- Theorem 5.3 (`main.tex`, lines 664–777, ``, ``, Claims 1–3):
  `parabolicAffineOp`, `parabolicOperator`, `IsParabolicInclusionSol`,
  `isBoundedMultivaluedOp_parabolicOperator`, `isLPseudomonotoneOp_parabolicOperator`,
  `isCoerciveOp_parabolicOperator`, `isParabolicWeakSol_add_const_of_isParabolicInclusionSol`,
  `exists_parabolicInclusionSol`, `exists_parabolicWeakSol`.

## Formalization Notes

- Statement discrepancy in Sections 4–5 (`main.tex`, lines 454, 510–516, 665, `arXiv:2106.05136v1`):
  under literal `(G_2)` (`αMuLow * κ v ≤ G.μ v ≤ αMuHigh * κ v`), the coercivity constant of
  `timeGraphLaplacianOp` and `parabolicAffineOp` is `min (αGammaLow / 2) αMuHigh⁻¹` rather than
  `min (αGammaLow / 2) αMuLow`, and coercivity of `parabolicOperator` fails under
  `alphaJ G α_j < min (αGammaLow / 2) αMuLow` (`counterexample_parabolic_weightBounds_coercivity`);
  both the sharp literal `(G_2)` form and the ratio-inverted `HasGraphWeightBoundsInv` form
  matching lines 510–516 and 665 are proved.

Formalization notes:

- In `IsParabolicWeakSol` (`main.tex`, lines 655–659), the time-derivative pairing uses the
  Gelfand-triple duality `φ.timeDeriv t (ψ t - φ.value t)` and the elliptic pairing uses the
  discrete Green form `graphLaplacianBilinear γ κ (φ.value t) (ψ t - φ.value t)` (matching
  lines 671–688 and 505), while `f : StrongDual ℝ (TimeGraphW0 G T)` generalizes the source
  term (with `timePivotDual` embedding `TimeGraphW0 G T` via the `ℓ²(V, μ)` pivot).
- In Claim 2 (`main.tex`, line 746), the cross term `⟨L(tildePhi0), φ⟩` is bounded using the
  operator norm `‖timeGraphLaplacianOp hG T (constTimeGraphW0 G T φ₀)‖` rather than the
  coercivity lower bound; the linear growth in `‖φ‖` still yields coercivity for
  `α_j < min (αGammaLow / 2) αMuHigh⁻¹`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

universe u

namespace Papers.arxiv_2106_05136

section TimeGraphOperators

variable {V : Type u} {G : WeightedDigraph V} [Fact G.IsLocallyFinite]

private lemma hG_αGammaLow_pos {V : Type u} {G : WeightedDigraph V} {γ : G.edgeSet → ℝ}
    {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) : 0 < αGammaLow :=
  ((hasGraphWeightBounds_def G γ κ αGammaLow αGammaHigh αMuLow αMuHigh).mp hG).1

private lemma hG_αGammaHigh_pos {V : Type u} {G : WeightedDigraph V} {γ : G.edgeSet → ℝ}
    {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) : 0 < αGammaHigh :=
  ((hasGraphWeightBounds_def G γ κ αGammaLow αGammaHigh αMuLow αMuHigh).mp hG).2.1

private lemma hG_αMuHigh_pos {V : Type u} {G : WeightedDigraph V} {γ : G.edgeSet → ℝ}
    {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) : 0 < αMuHigh :=
  ((hasGraphWeightBounds_def G γ κ αGammaLow αGammaHigh αMuLow αMuHigh).mp hG).2.2.2.2.1

private lemma integrableOn_graphLaplacianBilinear {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (T : ℝ) (φ ψ : TimeGraphW0 G T) :
    IntegrableOn (fun t ↦ graphLaplacianBilinear γ κ (φ t) (ψ t)) (Set.Ioo 0 T) := by
  have hpair : AEStronglyMeasurable (fun t ↦ (graphLaplacianDualOp hG (φ t), ψ t))
      (volume.restrict (Set.Ioo 0 T)) :=
    ((graphLaplacianDualOp hG).comp_memLp φ).aestronglyMeasurable.prodMk
      (Lp.aestronglyMeasurable ψ)
  have hmeas : AEStronglyMeasurable (fun t ↦ graphLaplacianBilinear γ κ (φ t) (ψ t))
      (volume.restrict (Set.Ioo 0 T)) :=
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable hpair).congr
      (ae_of_all _ fun t ↦ graphLaplacianDualOp_apply hG (φ t) (ψ t))
  refine (((Lp.memLp φ).norm.integrable_mul (Lp.memLp ψ).norm).const_mul
    (max (αGammaHigh / 2) αMuLow⁻¹)).mono' hmeas (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  change |graphLaplacianBilinear γ κ (φ t) (ψ t)| ≤
    max (αGammaHigh / 2) αMuLow⁻¹ * (‖φ t‖ * ‖ψ t‖)
  simpa only [mul_assoc] using abs_graphLaplacianBilinear_le hG (φ t) (ψ t)

/-- Bochner `L²(0, T; W₀*)`-valued elliptic operator induced pointwise by `graphLaplacianDualOp hG`.
-/
def timeGraphLaplacianDualLp {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ) :
    TimeGraphW0 G T →L[ℝ]
      MeasureTheory.Lp (StrongDual ℝ (GraphW0 G)) 2 (volume.restrict (Set.Ioo 0 T)) :=
  (graphLaplacianDualOp hG).compLpL 2 (volume.restrict (Set.Ioo 0 T))

/-- Continuous linear elliptic operator `TimeGraphW0 G T →L[ℝ] StrongDual ℝ (TimeGraphW0 G T)`. -/
def timeGraphLaplacianOp {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ) :
    TimeGraphW0 G T →L[ℝ] StrongDual ℝ (TimeGraphW0 G T) :=
  (timeDualCLM (GraphW0 G) T).comp (timeGraphLaplacianDualLp hG T)

/-- Evaluation formula for `timeGraphLaplacianOp`. -/
@[simp] theorem timeGraphLaplacianOp_apply {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ ψ : TimeGraphW0 G T) :
    timeGraphLaplacianOp hG T φ ψ =
      ∫ t in Set.Ioo 0 T, graphLaplacianBilinear γ κ (φ t) (ψ t) := by
  unfold timeGraphLaplacianOp timeGraphLaplacianDualLp
  rw [ContinuousLinearMap.comp_apply, timeDualCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [(graphLaplacianDualOp hG).coeFn_compLpL φ] with t ht
  rw [ht, graphLaplacianDualOp_apply]

/-- Interval-integral evaluation formula for `timeGraphLaplacianOp` when `0 ≤ T`. -/
theorem timeGraphLaplacianOp_apply_interval {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    {T : ℝ} (hT : 0 ≤ T) (φ ψ : TimeGraphW0 G T) :
    timeGraphLaplacianOp hG T φ ψ =
      ∫ t in (0 : ℝ)..T, graphLaplacianBilinear γ κ (φ t) (ψ t) := by
  rw [timeGraphLaplacianOp_apply, intervalIntegral.integral_of_le hT,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Dual operator norm bound for `timeGraphLaplacianOp` (`main.tex`, lines 673–679). -/
theorem norm_timeGraphLaplacianOp_le {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ : TimeGraphW0 G T) :
    ‖timeGraphLaplacianOp hG T φ‖ ≤ max (αGammaHigh / 2) αMuLow⁻¹ * ‖φ‖ := by
  set C : ℝ := max (αGammaHigh / 2) αMuLow⁻¹
  have hC_nn : 0 ≤ C :=
    le_trans (div_nonneg (hG_αGammaHigh_pos hG).le (by norm_num)) (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_nn (norm_nonneg φ)) fun ψ ↦ ?_
  rw [Real.norm_eq_abs, timeGraphLaplacianOp_apply]
  have h1 : |∫ t in Set.Ioo 0 T, graphLaplacianBilinear γ κ (φ t) (ψ t)| ≤
      ∫ t in Set.Ioo 0 T, |graphLaplacianBilinear γ κ (φ t) (ψ t)| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun t ↦ graphLaplacianBilinear γ κ (φ t) (ψ t))
  have h2 : (∫ t in Set.Ioo 0 T, |graphLaplacianBilinear γ κ (φ t) (ψ t)|) ≤
      ∫ t in Set.Ioo 0 T, C * (‖φ t‖ * ‖ψ t‖) :=
    integral_mono_ae (integrableOn_graphLaplacianBilinear hG T φ ψ).norm
      (((Lp.memLp φ).norm.integrable_mul (Lp.memLp ψ).norm).const_mul C)
      (ae_of_all _ fun t ↦ by
        simpa only [mul_assoc] using abs_graphLaplacianBilinear_le hG (φ t) (ψ t))
  rw [MeasureTheory.integral_const_mul] at h2
  exact h1.trans (h2.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_timeGraphW0_norm_mul_le φ ψ) hC_nn))

/-- Strong monotonicity of `timeGraphLaplacianOp` (`main.tex`, lines 680–688). -/
theorem strongMonotone_timeGraphLaplacianOp {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ₁ φ₂ : TimeGraphW0 G T) :
    min (αGammaLow / 2) αMuHigh⁻¹ * ‖φ₁ - φ₂‖ ^ 2 ≤
      (timeGraphLaplacianOp hG T φ₁ - timeGraphLaplacianOp hG T φ₂) (φ₁ - φ₂) := by
  rw [← (timeGraphLaplacianOp hG T).map_sub, timeGraphLaplacianOp_apply]
  set A : ℝ := min (αGammaLow / 2) αMuHigh⁻¹
  calc A * ‖φ₁ - φ₂‖ ^ 2
      = A * ∫ t in Set.Ioo 0 T, ‖(φ₁ - φ₂) t‖ ^ 2 := by rw [integral_timeGraphW0_norm_sq]
    _ = ∫ t in Set.Ioo 0 T, A * ‖(φ₁ - φ₂) t‖ ^ 2 := (MeasureTheory.integral_const_mul _ _).symm
    _ ≤ ∫ t in Set.Ioo 0 T, graphLaplacianBilinear γ κ ((φ₁ - φ₂) t) ((φ₁ - φ₂) t) :=
        integral_mono_ae
          (((Lp.memLp (φ₁ - φ₂)).integrable_norm_pow two_ne_zero).const_mul A)
          (integrableOn_graphLaplacianBilinear hG T (φ₁ - φ₂) (φ₁ - φ₂))
          (ae_of_all _ fun t ↦ coercive_graphLaplacianBilinear hG ((φ₁ - φ₂) t))

/-- Shifted affine elliptic operator `Λ φ = timeGraphLaplacianOp hG T (φ + constTimeGraphW0 G T φ₀)`
(`main.tex`, line 671). -/
def parabolicAffineOp {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ₀ : GraphW0 G) (φ : TimeGraphW0 G T) : StrongDual ℝ (TimeGraphW0 G T) :=
  timeGraphLaplacianOp hG T (φ + constTimeGraphW0 G T φ₀)

/-- Definitional unfolding of `parabolicAffineOp`. -/
theorem parabolicAffineOp_def {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ₀ : GraphW0 G) (φ : TimeGraphW0 G T) :
    parabolicAffineOp hG T φ₀ φ = timeGraphLaplacianOp hG T (φ + constTimeGraphW0 G T φ₀) := by
  unfold parabolicAffineOp; rfl

/-- Evaluation formula for `parabolicAffineOp` as an interval integral when `0 ≤ T`. -/
theorem parabolicAffineOp_apply_interval {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    {T : ℝ} (hT : 0 ≤ T) (φ₀ : GraphW0 G) (φ ψ : TimeGraphW0 G T) :
    parabolicAffineOp hG T φ₀ φ ψ =
      ∫ t in (0 : ℝ)..T, graphLaplacianBilinear γ κ (φ t + φ₀) (ψ t) := by
  rw [parabolicAffineOp_def, timeGraphLaplacianOp_apply_interval hG hT,
    intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add φ (constTimeGraphW0 G T φ₀), constTimeGraphW0_ae G T φ₀] with
    t hadd hc
  have hsum : (φ + constTimeGraphW0 G T φ₀) t = φ t + φ₀ := by
    rw [hadd, Pi.add_apply, hc]
  rw [hsum]

/-- Difference identity `parabolicAffineOp hG T φ₀ φ₁ - parabolicAffineOp hG T φ₀ φ₂ =
timeGraphLaplacianOp hG T (φ₁ - φ₂)`. -/
theorem parabolicAffineOp_sub {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ₀ : GraphW0 G) (φ₁ φ₂ : TimeGraphW0 G T) :
    parabolicAffineOp hG T φ₀ φ₁ - parabolicAffineOp hG T φ₀ φ₂ =
      timeGraphLaplacianOp hG T (φ₁ - φ₂) := by
  rw [parabolicAffineOp_def, parabolicAffineOp_def, ← (timeGraphLaplacianOp hG T).map_sub,
    add_sub_add_right_eq_sub]

/-- Norm bound `‖Λ φ‖ ≤ max (αGammaHigh / 2) αMuLow⁻¹ * (‖φ‖ + ‖constTimeGraphW0 G T φ₀‖)`
(`main.tex`, line 679). -/
theorem norm_parabolicAffineOp_le {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ₀ : GraphW0 G) (φ : TimeGraphW0 G T) :
    ‖parabolicAffineOp hG T φ₀ φ‖ ≤
      max (αGammaHigh / 2) αMuLow⁻¹ * (‖φ‖ + ‖constTimeGraphW0 G T φ₀‖) := by
  rw [parabolicAffineOp_def]
  have hC_nn : 0 ≤ max (αGammaHigh / 2) αMuLow⁻¹ :=
    le_trans (div_nonneg (hG_αGammaHigh_pos hG).le (by norm_num)) (le_max_left _ _)
  exact (norm_timeGraphLaplacianOp_le hG T _).trans
    (mul_le_mul_of_nonneg_left (norm_add_le φ (constTimeGraphW0 G T φ₀)) hC_nn)

/-- Strong monotonicity of `parabolicAffineOp` (`main.tex`, lines 680–688). -/
theorem strongMonotone_parabolicAffineOp {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ₀ : GraphW0 G) (φ₁ φ₂ : TimeGraphW0 G T) :
    min (αGammaLow / 2) αMuHigh⁻¹ * ‖φ₁ - φ₂‖ ^ 2 ≤
      (parabolicAffineOp hG T φ₀ φ₁ - parabolicAffineOp hG T φ₀ φ₂) (φ₁ - φ₂) := by
  rw [parabolicAffineOp_sub, ← sub_zero (timeGraphLaplacianOp hG T (φ₁ - φ₂)),
    ← (timeGraphLaplacianOp hG T).map_zero, ← sub_zero (φ₁ - φ₂)]
  simpa only [sub_zero] using strongMonotone_timeGraphLaplacianOp hG T (φ₁ - φ₂) 0

end TimeGraphOperators

section TimePivotDual

variable {V : Type u}

/-- Continuous linear Gelfand-pivot embedding `TimeGraphW0 G T →L[ℝ] StrongDual ℝ (TimeGraphW0 G T)`
identifying a source `f₀ ∈ L²(0, T; W₀)` with its `L²(0, T; ℓ²(V, μ))` pairing functional. -/
def timePivotDual (G : WeightedDigraph V) [Fact G.IsLocallyFinite] (T : ℝ) :
    TimeGraphW0 G T →L[ℝ] StrongDual ℝ (TimeGraphW0 G T) :=
  (timeDualCLM (GraphW0 G) T).comp
    (((w0ToVertexL2 G).gelfandDual.comp (w0ToVertexL2 G)).compLpL 2 (volume.restrict (Set.Ioo 0 T)))

/-- Integral representation of `timePivotDual G T f₀ ψ` for `0 ≤ T`. -/
theorem timePivotDual_apply {G : WeightedDigraph V} [Fact G.IsLocallyFinite] {T : ℝ}
    (hT : 0 ≤ T) (f₀ ψ : TimeGraphW0 G T) :
    timePivotDual G T f₀ ψ =
      ∫ t in (0 : ℝ)..T, ∑' v : V, G.μ v * (f₀ t).1 v * (ψ t).1 v := by
  unfold timePivotDual
  rw [ContinuousLinearMap.comp_apply, timeDualCLM_apply, intervalIntegral.integral_of_le hT,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [((w0ToVertexL2 G).gelfandDual.comp (w0ToVertexL2 G)).coeFn_compLpL f₀]
    with t ht
  rw [ht, ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    weightedL2_inner_eq]
  simp only [graphW1p0ToVertexLp_apply]

end TimePivotDual

section ParabolicProblemFormulations

variable {V : Type u} {G : WeightedDigraph V} [Fact G.IsLocallyFinite]

/-- Weak solution predicate for the parabolic hemivariational inequality `\eqref{para0}`
(`main.tex`, lines 654–660). -/
def IsParabolicWeakSol {T : ℝ} (hT : 0 < T) (γ : G.edgeSet → ℝ) (κ : V → ℝ)
    (j : ℝ → ℝ → ℝ) (φ₀ : GraphW0 G) (f : StrongDual ℝ (TimeGraphW0 G T))
    (φ : TimeGraphM0 G T) : Prop :=
  m0ToContinuousVertexL2 G hT φ ⟨0, le_rfl, hT.le⟩ = w0ToVertexL2 G φ₀ ∧
  ∀ ψ : TimeGraphW0 G T,
    f (ψ - φ.value) ≤
      (∫ t in (0 : ℝ)..T, φ.timeDeriv t (ψ t - φ.value t)) +
      (∫ t in (0 : ℝ)..T, graphLaplacianBilinear γ κ (φ.value t) (ψ t - φ.value t)) +
      ∫ t in (0 : ℝ)..T,
        ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv (j t) ((φ.value t).1 v)
          ((ψ t).1 v - (φ.value t).1 v)

/-- Definitional unfolding of `IsParabolicWeakSol`. -/
theorem isParabolicWeakSol_def {T : ℝ} (hT : 0 < T) (γ : G.edgeSet → ℝ) (κ : V → ℝ)
    (j : ℝ → ℝ → ℝ) (φ₀ : GraphW0 G) (f : StrongDual ℝ (TimeGraphW0 G T))
    (φ : TimeGraphM0 G T) :
    IsParabolicWeakSol hT γ κ j φ₀ f φ ↔
      m0ToContinuousVertexL2 G hT φ ⟨0, le_rfl, hT.le⟩ = w0ToVertexL2 G φ₀ ∧
      ∀ ψ : TimeGraphW0 G T,
        f (ψ - φ.value) ≤
          (∫ t in (0 : ℝ)..T, φ.timeDeriv t (ψ t - φ.value t)) +
          (∫ t in (0 : ℝ)..T, graphLaplacianBilinear γ κ (φ.value t) (ψ t - φ.value t)) +
          ∫ t in (0 : ℝ)..T,
            ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv (j t) ((φ.value t).1 v)
              ((ψ t).1 v - (φ.value t).1 v) :=
  Iff.rfl

/-- Multivalued operator `Λ + ∂J(· + tildePhi0)` on `TimeGraphW0 G T` (`main.tex`, line 699). -/
def parabolicOperator {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ₀ : GraphW0 G) (j : ℝ → ℝ → ℝ) : MultivaluedOp (TimeGraphW0 G T) := fun u ↦
  {parabolicAffineOp hG T φ₀ u + ξ |
    ξ ∈ TauCeti.clarkeSubdiff
      (fun w : TimeGraphW0 G T ↦ timeSumFunctional G T j (w0ToTimeVertexL2 G T w))
      (u + constTimeGraphW0 G T φ₀)}

/-- Definitional unfolding of `parabolicOperator`. -/
theorem parabolicOperator_def {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (T : ℝ)
    (φ₀ : GraphW0 G) (j : ℝ → ℝ → ℝ) (u : TimeGraphW0 G T) :
    parabolicOperator hG T φ₀ j u =
      {parabolicAffineOp hG T φ₀ u + ξ |
        ξ ∈ TauCeti.clarkeSubdiff
          (fun w : TimeGraphW0 G T ↦ timeSumFunctional G T j (w0ToTimeVertexL2 G T w))
          (u + constTimeGraphW0 G T φ₀)} := by
  unfold parabolicOperator; rfl

/-- Shifted inclusion problem `\eqref{prob00}` on `timeDerivSubmodule G hT`
(`main.tex`, lines 758–763): `L χ + uStar = f` for some `uStar ∈ parabolicOperator hG T φ₀ j χ`. -/
def IsParabolicInclusionSol {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    {T : ℝ} (hT : 0 < T) (φ₀ : GraphW0 G) (j : ℝ → ℝ → ℝ)
    (f : StrongDual ℝ (TimeGraphW0 G T)) (χ : timeDerivSubmodule G hT) : Prop :=
  ∃ uStar ∈ parabolicOperator hG T φ₀ j (χ : TimeGraphW0 G T),
    timeDerivDualOp G hT χ + uStar = f

/-- Definitional unfolding of `IsParabolicInclusionSol`. -/
theorem isParabolicInclusionSol_def {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    {T : ℝ} (hT : 0 < T) (φ₀ : GraphW0 G) (j : ℝ → ℝ → ℝ)
    (f : StrongDual ℝ (TimeGraphW0 G T)) (χ : timeDerivSubmodule G hT) :
    IsParabolicInclusionSol hG hT φ₀ j f χ ↔
      ∃ uStar ∈ parabolicOperator hG T φ₀ j (χ : TimeGraphW0 G T),
        timeDerivDualOp G hT χ + uStar = f :=
  Iff.rfl

end ParabolicProblemFormulations

section ParabolicExistence

variable {V : Type u} {G : WeightedDigraph V} [Fact G.IsLocallyFinite]

private lemma opNorm_w0ToTimeVertexL2_le_one (T : ℝ) : ‖w0ToTimeVertexL2 G T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_w0ToTimeVertexL2_le G T u

private lemma dual_norm_le_timeSqrt_of_mem_clarkeSubdiff_comp
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (u : TimeGraphW0 G T)
    {ξ : StrongDual ℝ (TimeGraphW0 G T)}
    (hξ : ξ ∈ TauCeti.clarkeSubdiff
      (fun w : TimeGraphW0 G T ↦ timeSumFunctional G T j (w0ToTimeVertexL2 G T w)) u) :
    ‖ξ‖ ≤ α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖u‖) := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_mem_clarkeSubdiff_timeSumFunctional_comp hμ hT hj u hξ
  have hζ_norm := norm_le_timeSqrt_of_mem_clarkeSubdiff hμ hT hj (w0ToTimeVertexL2 G T u) hζ
  have hα_nn := hj.pos.le
  have hu_le := norm_w0ToTimeVertexL2_le G T u
  calc ‖ζ.comp (w0ToTimeVertexL2 G T)‖
      ≤ ‖ζ‖ * ‖w0ToTimeVertexL2 G T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left (opNorm_w0ToTimeVertexL2_le_one T) (norm_nonneg ζ)
    _ = ‖ζ‖ := mul_one _
    _ ≤ α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖w0ToTimeVertexL2 G T u‖) := hζ_norm
    _ ≤ α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖u‖) := by gcongr

/-- Boundedness part of Claim 1 (`main.tex`, lines 699–706): `parabolicOperator hG T φ₀ j` maps
bounded subsets of `TimeGraphW0 G T` into bounded subsets of `StrongDual ℝ (TimeGraphW0 G T)`. -/
theorem isBoundedMultivaluedOp_parabolicOperator (hμ : G.HasFiniteVertexMeasure)
    {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ₀ : GraphW0 G) :
    IsBoundedMultivaluedOp (parabolicOperator hG T φ₀ j) := by
  intro B hB
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  set C_L : ℝ := max (αGammaHigh / 2) αMuLow⁻¹
  have hCL_nn : 0 ≤ C_L :=
    le_trans (div_nonneg (hG_αGammaHigh_pos hG).le (by norm_num)) (le_max_left _ _)
  set C₀ : ℝ := ‖constTimeGraphW0 G T φ₀‖
  set S₀ : ℝ := Real.sqrt ((∑' v : V, G.μ v) * T)
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨C_L * (R' + C₀) + α_j * (S₀ + R' + C₀), ?_⟩
  rintro η hη
  rcases Set.mem_iUnion₂.mp hη with ⟨u, hu, ξ, hξ, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hu_le : ‖u‖ ≤ R' := (hR u hu).trans (le_max_left R 0)
  have hΛ_le : ‖parabolicAffineOp hG T φ₀ u‖ ≤ C_L * (R' + C₀) :=
    (norm_parabolicAffineOp_le hG T φ₀ u).trans
      (mul_le_mul_of_nonneg_left (add_le_add hu_le le_rfl) hCL_nn)
  have hξ_le : ‖ξ‖ ≤ α_j * (S₀ + R' + C₀) := by
    refine (dual_norm_le_timeSqrt_of_mem_clarkeSubdiff_comp hμ hT hj _ hξ).trans ?_
    have hadd : ‖u + constTimeGraphW0 G T φ₀‖ ≤ R' + C₀ :=
      (norm_add_le _ _).trans (add_le_add hu_le le_rfl)
    have hadd' : S₀ + ‖u + constTimeGraphW0 G T φ₀‖ ≤ S₀ + R' + C₀ :=
      (add_le_add le_rfl hadd).trans_eq (add_assoc S₀ R' C₀).symm
    exact mul_le_mul_of_nonneg_left hadd' hj.pos.le
  exact (norm_add_le _ _).trans (add_le_add hΛ_le hξ_le)

private lemma isFiniteDimWeakUSCOp_const_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₀ : StrongDual ℝ E) {A : MultivaluedOp E} (hA : IsFiniteDimWeakUSCOp A) :
    IsFiniteDimWeakUSCOp (fun u ↦ (fun η ↦ c₀ + η) '' A u) := by
  intro F _ W hW
  let shift : WeakSpace ℝ (StrongDual ℝ E) → WeakSpace ℝ (StrongDual ℝ E) :=
    fun w ↦ toWeakSpace ℝ (StrongDual ℝ E) c₀ + w
  have hshift_cont : Continuous shift := continuous_const.add continuous_id
  have heq : {x : F | ((fun η ↦ c₀ + η) '' A (x : E)) ⊆ toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' W} =
      {x : F | A (x : E) ⊆ toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' (shift ⁻¹' W)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.image_subset_iff, Set.preimage_preimage]
    rfl
  rw [heq]
  exact hA F (shift ⁻¹' W) (hW.preimage hshift_cont)

private lemma limsup_strongMonotone_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {x₀ : E} {η S' : ℕ → StrongDual ℝ E} {S₀ : StrongDual ℝ E} {M₀ c_L R : ℝ}
    (hcL_pos : 0 < c_L) (hx_norm : ∀ n, ‖x n‖ ≤ R) (hη_bd : ∀ n, ‖η n‖ ≤ M₀)
    (hM₀_nn : 0 ≤ M₀)
    (hsm : ∀ n, c_L * ‖x n - x₀‖ ^ 2 ≤ (S' n - S₀) (x n - x₀))
    (hlimsup : Filter.limsup (fun n ↦ η n (x n - x₀)) atTop ≤ 0)
    (hrest_tend0 : Tendsto (fun n ↦ (η n - S' n) (x n - x₀) + S₀ (x n - x₀)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 x₀) := by
  set B₀ : ℝ := M₀ * (R + ‖x₀‖)
  have hη_abs (n : ℕ) : |η n (x n - x₀)| ≤ B₀ := by
    rw [← Real.norm_eq_abs]
    exact ((η n).le_opNorm _).trans (mul_le_mul (hη_bd n)
      ((norm_sub_le _ _).trans (add_le_add (hx_norm n) le_rfl)) (norm_nonneg _) hM₀_nn)
  have hbd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ η n (x n - x₀)) :=
    Filter.isBoundedUnder_of_eventually_ge (a := -B₀)
      (Eventually.of_forall fun n ↦ (abs_le.mp (hη_abs n)).1)
  have hbd_le : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ η n (x n - x₀)) :=
    Filter.isBoundedUnder_of_eventually_le (a := B₀)
      (Eventually.of_forall fun n ↦ (abs_le.mp (hη_abs n)).2)
  have hS_limsup : Filter.limsup (fun n ↦ (S' n - S₀) (x n - x₀)) atTop ≤ 0 := by
    have h_id : (fun n ↦ (S' n - S₀) (x n - x₀)) =
        fun n ↦ η n (x n - x₀) + -((η n - S' n) (x n - x₀) + S₀ (x n - x₀)) := by
      ext n; simp only [sub_apply]; ring
    have hbd_tail := hrest_tend0.neg.isBoundedUnder_le
    have hcob_tail := hrest_tend0.neg.isBoundedUnder_ge.isCoboundedUnder_le
    have hadd_lim := limsup_add_le (f := atTop) (u := fun n ↦ η n (x n - x₀))
      (v := fun n ↦ -((η n - S' n) (x n - x₀) + S₀ (x n - x₀)))
      hbd_ge hbd_le hcob_tail hbd_tail
    have hlim0 : Filter.limsup
        (fun n ↦ -((η n - S' n) (x n - x₀) + S₀ (x n - x₀))) atTop = 0 := by
      simpa only [neg_zero] using hrest_tend0.neg.limsup_eq
    rw [h_id]; exact hadd_lim.trans (by rw [hlim0]; linarith)
  have hbd_le_S : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ (S' n - S₀) (x n - x₀)) := by
    obtain ⟨B₂, hB₂⟩ := hrest_tend0.neg.isBoundedUnder_le
    rw [Filter.eventually_map] at hB₂
    refine ⟨B₀ + B₂, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hB₂] with n hn
    have h1 := (abs_le.mp (hη_abs n)).2
    simp only [sub_apply] at hn ⊢
    linarith
  have hsq_tend0 : Tendsto (fun n ↦ ‖x n - x₀‖ ^ 2) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (Filter.eventually_lt_of_limsup_lt
      (hS_limsup.trans_lt (mul_pos hcL_pos hε)) hbd_le_S).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnorm_lt : ‖x n - x₀‖ ^ 2 < ε :=
      (mul_lt_mul_iff_right₀ hcL_pos).mp ((hsm n).trans_lt (hN n hn))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact hnorm_lt
  have hnorm0 : Tendsto (fun n ↦ ‖x n - x₀‖) atTop (𝓝 0) :=
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend0).congr'
      (Eventually.of_forall fun n ↦ Real.sqrt_sq (norm_nonneg _))).trans_eq
      (congrArg 𝓝 Real.sqrt_zero)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

private lemma tendsto_w0ToTimeVertexL2_of_weak_timeDeriv
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T)
    {u : ℕ → timeDerivSubmodule G hT} {u₀ : timeDerivSubmodule G hT}
    {R_W R_D : ℝ} (hu_norm : ∀ n, ‖(u n : TimeGraphW0 G T)‖ ≤ R_W)
    (hLu_bd : ∀ n, ‖timeDerivDualOp G hT (u n)‖ ≤ R_D)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (TimeGraphW0 G T) (u n : TimeGraphW0 G T))
      atTop (𝓝 (toWeakSpace ℝ (TimeGraphW0 G T) (u₀ : TimeGraphW0 G T)))) :
    Tendsto (fun n ↦ w0ToTimeVertexL2 G T (u n : TimeGraphW0 G T)) atTop
      (𝓝 (w0ToTimeVertexL2 G T (u₀ : TimeGraphW0 G T))) := by
  have hm_norm (n : ℕ) : ‖timeDerivLift G hT (u n)‖ ≤ R_W + R_D := by
    have h1 := norm_le_timeGraphM0SumNorm (timeDerivLift G hT (u n))
    rw [timeGraphM0SumNorm_def, timeDerivLift_value, norm_timeDeriv_eq_opNorm_timeDerivDualOp]
      at h1
    exact h1.trans (add_le_add (hu_norm n) (hLu_bd n))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨ψ, hψ_mono, hψ_far⟩ := Filter.extraction_of_frequently_atTop hnot
  obtain ⟨y, σ, hσ_mono, hy_lim⟩ :=
    (isCompactOperator_m0ToTimeVertexL2 G htail T).exists_subseq_tendsto
      (u := fun k ↦ timeDerivLift G hT (u (ψ k))) fun k ↦ hm_norm (ψ k)
  have hy_lim' : Tendsto (fun k ↦ w0ToTimeVertexL2 G T (u (ψ (σ k)) : TimeGraphW0 G T)) atTop
      (𝓝 y) := by
    refine hy_lim.congr fun k ↦ ?_
    change (m0ToTimeVertexL2 G T) (timeDerivLift G hT (u (ψ (σ k)))) = _
    rw [m0ToTimeVertexL2_apply, timeDerivLift_value]
  have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ (TimeVertexL2 G T)
        (w0ToTimeVertexL2 G T (u (ψ (σ k)) : TimeGraphW0 G T))) atTop
      (𝓝 (toWeakSpace ℝ (TimeVertexL2 G T)
        (w0ToTimeVertexL2 G T (u₀ : TimeGraphW0 G T)))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
        (g.comp (w0ToTimeVertexL2 G T))).comp (hψ_mono.comp hσ_mono).tendsto_atTop
  have hy_eq : y = w0ToTimeVertexL2 G T (u₀ : TimeGraphW0 G T) :=
    (toWeakSpace ℝ (TimeVertexL2 G T)).injective
      (tendsto_nhds_unique (((toWeakSpaceCLM ℝ (TimeVertexL2 G T)).continuous.tendsto y).comp
        hy_lim') hy_weak)
  subst hy_eq; obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hy_lim' ε hε).exists
  exact hψ_far (σ k) hk

private lemma tendsto_clarkeSubdiff_pairing_zero
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (tildePhi0 : TimeGraphW0 G T)
    {u : ℕ → TimeGraphW0 G T} {u₀ : TimeGraphW0 G T} {R_W : ℝ}
    (hu_norm : ∀ n, ‖u n‖ ≤ R_W)
    (hw_strong : Tendsto (fun n ↦ w0ToTimeVertexL2 G T (u n)) atTop
      (𝓝 (w0ToTimeVertexL2 G T u₀)))
    {ξ : ℕ → StrongDual ℝ (TimeGraphW0 G T)}
    (hξ : ∀ n, ξ n ∈ TauCeti.clarkeSubdiff
      (fun w : TimeGraphW0 G T ↦ timeSumFunctional G T j (w0ToTimeVertexL2 G T w))
      (u n + tildePhi0)) :
    Tendsto (fun n ↦ ξ n (u n - u₀)) atTop (𝓝 0) := by
  set S₀ : ℝ := Real.sqrt ((∑' v : V, G.μ v) * T)
  set M_ζ : ℝ := α_j * (S₀ + R_W + ‖tildePhi0‖)
  refine squeeze_zero_norm
    (a := fun n ↦ M_ζ * ‖w0ToTimeVertexL2 G T (u n) - w0ToTimeVertexL2 G T u₀‖)
    (fun n ↦ ?_)
    (by simpa only [Function.comp_apply, sub_self, norm_zero, mul_zero] using (tendsto_norm.comp
      (hw_strong.sub_const (w0ToTimeVertexL2 G T u₀))).const_mul M_ζ)
  obtain ⟨ζ, hζ, hξζ⟩ := exists_mem_clarkeSubdiff_timeSumFunctional_comp hμ hT hj
    (u n + tildePhi0) (hξ n)
  have hζ_le : ‖ζ‖ ≤ M_ζ := by
    refine (norm_le_timeSqrt_of_mem_clarkeSubdiff hμ hT hj _ hζ).trans ?_
    have h1 : ‖w0ToTimeVertexL2 G T (u n + tildePhi0)‖ ≤ R_W + ‖tildePhi0‖ :=
      (norm_w0ToTimeVertexL2_le G T _).trans ((norm_add_le _ _).trans
        (add_le_add (hu_norm n) le_rfl))
    have h1' : S₀ + ‖w0ToTimeVertexL2 G T (u n + tildePhi0)‖ ≤ S₀ + R_W + ‖tildePhi0‖ :=
      (add_le_add le_rfl h1).trans_eq (add_assoc S₀ R_W ‖tildePhi0‖).symm
    exact mul_le_mul_of_nonneg_left h1' hj.pos.le
  have hsub_eq : ξ n (u n - u₀) =
      ζ (w0ToTimeVertexL2 G T (u n) - w0ToTimeVertexL2 G T u₀) := by
    have hmap : w0ToTimeVertexL2 G T (u n - u₀) =
        w0ToTimeVertexL2 G T (u n) - w0ToTimeVertexL2 G T u₀ :=
      (w0ToTimeVertexL2 G T).map_sub (u n) u₀
    rw [hξζ]; exact congrArg ζ hmap
  rw [hsub_eq, Real.norm_eq_abs]
  exact (ζ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hζ_le (norm_nonneg _))

private lemma isLPseudomonotoneOp_parabolicOperator_lim_aux
    (hμ : G.HasFiniteVertexMeasure) (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T)
    {j : ℝ → ℝ → ℝ} {α_j : ℝ} (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ₀ : GraphW0 G)
    {u : ℕ → timeDerivSubmodule G hT} {uStar : ℕ → StrongDual ℝ (TimeGraphW0 G T)}
    {u₀ : timeDerivSubmodule G hT} {uStar₀ : StrongDual ℝ (TimeGraphW0 G T)}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (TimeGraphW0 G T) (u n : TimeGraphW0 G T)) atTop
      (𝓝 (toWeakSpace ℝ (TimeGraphW0 G T) (u₀ : TimeGraphW0 G T))))
    (hLu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ (TimeGraphW0 G T))
      (timeDerivDualOp G hT (u n))) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ (TimeGraphW0 G T)) (timeDerivDualOp G hT u₀))))
    (huStar_mem : ∀ n, uStar n ∈ parabolicOperator hG T φ₀ j (u n : TimeGraphW0 G T))
    (huStar_weak : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ (TimeGraphW0 G T)) (uStar n))
      atTop (𝓝 (toWeakSpace ℝ (StrongDual ℝ (TimeGraphW0 G T)) uStar₀)))
    (hlimsup : Filter.limsup (fun n ↦ (uStar n) ((u n : TimeGraphW0 G T) -
      (u₀ : TimeGraphW0 G T))) atTop ≤ 0) :
    uStar₀ ∈ parabolicOperator hG T φ₀ j (u₀ : TimeGraphW0 G T) ∧
      Tendsto (fun n ↦ (uStar n) (u n : TimeGraphW0 G T)) atTop
        (𝓝 (uStar₀ (u₀ : TimeGraphW0 G T))) := by
  let F : TimeGraphW0 G T → ℝ := fun w ↦ timeSumFunctional G T j (w0ToTimeVertexL2 G T w)
  have hF_lip : LocallyLipschitz F :=
    locallyLipschitz_comp_continuousLinearMap (locallyLipschitz_timeSumFunctional hμ hT.le hj)
      (w0ToTimeVertexL2 G T)
  have hrefl := timeGraphW0_surjective_inclusionInDoubleDual (G := G) T
  let tildePhi0 : TimeGraphW0 G T := constTimeGraphW0 G T φ₀
  choose ξ hξ huStar_eq using huStar_mem
  obtain ⟨RW₀, hRW₀⟩ := hu_weak.isBounded_range_of_toWeakSpace.exists_norm_le
  obtain ⟨RD₀, hRD₀⟩ := hLu_weak.isBounded_range_of_toWeakSpace.exists_norm_le
  let R_W : ℝ := max RW₀ 0
  let R_D : ℝ := max RD₀ 0
  have hu_norm (n : ℕ) : ‖(u n : TimeGraphW0 G T)‖ ≤ R_W :=
    (hRW₀ (u n : TimeGraphW0 G T) ⟨n, rfl⟩).trans (le_max_left RW₀ 0)
  have hLu_bd (n : ℕ) : ‖timeDerivDualOp G hT (u n)‖ ≤ R_D :=
    (hRD₀ (timeDerivDualOp G hT (u n)) ⟨n, rfl⟩).trans (le_max_left RD₀ 0)
  have hw_strong :=
    tendsto_w0ToTimeVertexL2_of_weak_timeDeriv htail hT hu_norm hLu_bd hu_weak
  let S₀ : ℝ := Real.sqrt ((∑' v : V, G.μ v) * T)
  let M_ζ : ℝ := α_j * (S₀ + R_W + ‖tildePhi0‖)
  have hMζ_nn : 0 ≤ M_ζ := mul_nonneg hj.pos.le (by positivity)
  have hξ_norm (n : ℕ) : ‖ξ n‖ ≤ M_ζ := by
    refine (dual_norm_le_timeSqrt_of_mem_clarkeSubdiff_comp hμ hT.le hj _ (hξ n)).trans ?_
    have hadd : ‖(u n : TimeGraphW0 G T) + tildePhi0‖ ≤ R_W + ‖tildePhi0‖ :=
      (norm_add_le _ _).trans (add_le_add (hu_norm n) le_rfl)
    have hadd' : S₀ + ‖(u n : TimeGraphW0 G T) + tildePhi0‖ ≤ S₀ + R_W + ‖tildePhi0‖ :=
      (add_le_add le_rfl hadd).trans_eq (add_assoc S₀ R_W ‖tildePhi0‖).symm
    exact mul_le_mul_of_nonneg_left hadd' hj.pos.le
  have hξ_diff0 : Tendsto (fun n ↦ ξ n ((u n : TimeGraphW0 G T) - (u₀ : TimeGraphW0 G T)))
      atTop (𝓝 0) :=
    tendsto_clarkeSubdiff_pairing_zero hμ hT.le hj tildePhi0 hu_norm hw_strong hξ
  have hΛ₀_diff0 : Tendsto (fun n ↦ parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T)
        ((u n : TimeGraphW0 G T) - (u₀ : TimeGraphW0 G T))) atTop (𝓝 0) := by
    let L_u₀ : StrongDual ℝ (TimeGraphW0 G T) :=
      parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T)
    have htend : Tendsto (fun n ↦ L_u₀ (u n : TimeGraphW0 G T) - L_u₀ (u₀ : TimeGraphW0 G T))
        atTop (𝓝 0) :=
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak L_u₀).sub_const
        (L_u₀ (u₀ : TimeGraphW0 G T))).trans_eq (congrArg 𝓝 (sub_self _))
    refine htend.congr fun n ↦ ?_
    exact (L_u₀.map_sub (u n : TimeGraphW0 G T) (u₀ : TimeGraphW0 G T)).symm
  let C_L : ℝ := max (αGammaHigh / 2) αMuLow⁻¹
  have hCL_nn : 0 ≤ C_L :=
    le_trans (div_nonneg (hG_αGammaHigh_pos hG).le (by norm_num)) (le_max_left _ _)
  let M_tot : ℝ := C_L * (R_W + ‖tildePhi0‖) + M_ζ
  have hMtot_nn : 0 ≤ M_tot := by positivity
  have huStar_bd (n : ℕ) : ‖uStar n‖ ≤ M_tot := by
    rw [← huStar_eq n]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_parabolicAffineOp_le hG T φ₀ (u n : TimeGraphW0 G T)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hu_norm n) le_rfl) hCL_nn)) (hξ_norm n))
  have hrest_tend0 : Tendsto (fun n ↦ (uStar n - parabolicAffineOp hG T φ₀ (u n : TimeGraphW0 G T))
        ((u n : TimeGraphW0 G T) - (u₀ : TimeGraphW0 G T)) +
        parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T)
          ((u n : TimeGraphW0 G T) - (u₀ : TimeGraphW0 G T))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ξ n ((u n : TimeGraphW0 G T) - (u₀ : TimeGraphW0 G T)) +
        parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T)
          ((u n : TimeGraphW0 G T) - (u₀ : TimeGraphW0 G T))) atTop (𝓝 0) := by
      simpa only [add_zero] using hξ_diff0.add hΛ₀_diff0
    refine hsum.congr fun n ↦ ?_
    have hsub : uStar n - parabolicAffineOp hG T φ₀ (u n : TimeGraphW0 G T) = ξ n :=
      (eq_sub_of_add_eq' (huStar_eq n)).symm
    rw [hsub]
  let c_L : ℝ := min (αGammaLow / 2) αMuHigh⁻¹
  have hcL_pos : 0 < c_L :=
    lt_min (div_pos (hG_αGammaLow_pos hG) two_pos) (inv_pos.mpr (hG_αMuHigh_pos hG))
  have hu_strong : Tendsto (fun n ↦ (u n : TimeGraphW0 G T)) atTop
      (𝓝 (u₀ : TimeGraphW0 G T)) :=
    limsup_strongMonotone_tendsto hcL_pos hu_norm huStar_bd hMtot_nn
      (fun n ↦ strongMonotone_parabolicAffineOp hG T φ₀
        (u n : TimeGraphW0 G T) (u₀ : TimeGraphW0 G T))
      hlimsup hrest_tend0
  have hΛ_strong : Tendsto (fun n ↦ parabolicAffineOp hG T φ₀ (u n : TimeGraphW0 G T)) atTop
      (𝓝 (parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T))) := by
    have hcont : Continuous (fun w : TimeGraphW0 G T ↦ parabolicAffineOp hG T φ₀ w) := by
      simp_rw [parabolicAffineOp_def]
      exact (timeGraphLaplacianOp hG T).continuous.comp (continuous_id.add continuous_const)
    exact (hcont.tendsto (u₀ : TimeGraphW0 G T)).comp hu_strong
  have hξ_weak : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ (TimeGraphW0 G T)) (ξ n)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ (TimeGraphW0 G T))
        (uStar₀ - parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T)))) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun Φ ↦ ?_
    have hΦ₁ : Tendsto (fun n ↦ Φ (uStar n)) atTop (𝓝 (Φ uStar₀)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp huStar_weak Φ
    have hΦ₂ : Tendsto (fun n ↦ Φ (parabolicAffineOp hG T φ₀ (u n : TimeGraphW0 G T)))
        atTop (𝓝 (Φ (parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T)))) :=
      (Φ.continuous.tendsto _).comp hΛ_strong
    have hsub := hΦ₁.sub hΦ₂
    have hlim : Φ uStar₀ - Φ (parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T)) =
        Φ (uStar₀ - parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T)) :=
      (Φ.map_sub uStar₀ (parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T))).symm
    rw [hlim] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [(Φ.map_sub (uStar n) (parabolicAffineOp hG T φ₀ (u n : TimeGraphW0 G T))).symm,
      (eq_sub_of_add_eq' (huStar_eq n)).symm]
  have hξ₀_mem : uStar₀ - parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T) ∈
      TauCeti.clarkeSubdiff F ((u₀ : TimeGraphW0 G T) + tildePhi0) :=
    mem_clarkeSubdiff_of_tendsto_weakDual hF_lip (hu_strong.add_const tildePhi0) hξ
      (((weakSpaceStrongDualEquivWeakDual hrefl).continuous.tendsto _).comp hξ_weak)
  refine ⟨⟨uStar₀ - parabolicAffineOp hG T φ₀ (u₀ : TimeGraphW0 G T),
    hξ₀_mem, add_sub_cancel _ _⟩, ?_⟩
  have hdiff0 : Tendsto (fun n ↦ (uStar n) ((u n : TimeGraphW0 G T) - (u₀ : TimeGraphW0 G T)))
      atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n ↦ M_tot * ‖(u n : TimeGraphW0 G T) - (u₀ : TimeGraphW0 G T)‖)
      (fun n ↦ ((uStar n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (huStar_bd n) (norm_nonneg _)))
      (((tendsto_iff_norm_sub_tendsto_zero.mp hu_strong).const_mul M_tot).trans_eq
        (congrArg 𝓝 (mul_zero M_tot)))
  have hev_u₀ : Tendsto (fun n ↦ (uStar n) (u₀ : TimeGraphW0 G T)) atTop
      (𝓝 (uStar₀ (u₀ : TimeGraphW0 G T))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp huStar_weak
      (NormedSpace.inclusionInDoubleDual ℝ (TimeGraphW0 G T) (u₀ : TimeGraphW0 G T))
  have hsum : Tendsto (fun n ↦ (uStar n) (u n : TimeGraphW0 G T)) atTop
      (𝓝 (0 + uStar₀ (u₀ : TimeGraphW0 G T))) :=
    (hdiff0.add hev_u₀).congr fun n ↦ by rw [(uStar n).map_sub]; ring
  exact hsum.trans_eq (congrArg 𝓝 (zero_add _))

/-- `L`-pseudomonotonicity part of Claim 1 (`main.tex`, lines 699–740):
`parabolicOperator hG T φ₀ j` is pseudomonotone with respect to `timeDerivSubmodule G hT` (`D(L)`)
and `timeDerivDualOp G hT`. -/
theorem isLPseudomonotoneOp_parabolicOperator (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ₀ : GraphW0 G) :
    IsLPseudomonotoneOp (timeDerivSubmodule G hT) (timeDerivDualOp G hT)
      (parabolicOperator hG T φ₀ j) := by
  let F : TimeGraphW0 G T → ℝ := fun w ↦ timeSumFunctional G T j (w0ToTimeVertexL2 G T w)
  have hF_lip : LocallyLipschitz F :=
    locallyLipschitz_comp_continuousLinearMap (locallyLipschitz_timeSumFunctional hμ hT.le hj)
      (w0ToTimeVertexL2 G T)
  have hrefl := timeGraphW0_surjective_inclusionInDoubleDual (G := G) T
  let tildePhi0 : TimeGraphW0 G T := constTimeGraphW0 G T φ₀
  refine ⟨fun u ↦ ?_, ?_, fun u uStar u₀ uStar₀ hu_weak hLu_weak huStar_mem huStar_weak hlimsup ↦
    isLPseudomonotoneOp_parabolicOperator_lim_aux hμ htail hT hj hG φ₀ hu_weak hLu_weak
      huStar_mem huStar_weak hlimsup⟩
  · have hne := TauCeti.nonempty_clarkeSubdiff isOpen_univ hF_lip.locallyLipschitzOn
      (mem_univ (u + tildePhi0))
    have hcl : IsClosed (parabolicOperator hG T φ₀ j u) := by
      have himg : parabolicOperator hG T φ₀ j u =
          (Homeomorph.addLeft (parabolicAffineOp hG T φ₀ u)) ''
            TauCeti.clarkeSubdiff F (u + tildePhi0) := by
        ext η; rfl
      rw [himg]
      exact (Homeomorph.addLeft _).isClosed_image.mpr
        (TauCeti.isClosed_clarkeSubdiff F (u + tildePhi0))
    have hconv : Convex ℝ (parabolicOperator hG T φ₀ j u) := by
      have himg : parabolicOperator hG T φ₀ j u =
          (fun ξ ↦ parabolicAffineOp hG T φ₀ u + ξ) ''
            TauCeti.clarkeSubdiff F (u + tildePhi0) := rfl
      rw [himg]
      simpa only [add_comm] using (TauCeti.convex_clarkeSubdiff F (u + tildePhi0)).translate _
    exact ⟨hne.image _, hcl, hconv⟩
  · have heq_op : parabolicOperator hG T φ₀ j =
        fun u ↦ (fun η ↦ timeGraphLaplacianOp hG T tildePhi0 + η) ''
          {timeGraphLaplacianOp hG T u + ξ | ξ ∈ TauCeti.clarkeSubdiff F (u + tildePhi0)} := by
      ext u η
      simp only [parabolicOperator_def, Set.mem_image, Set.mem_ofPred_eq,
        parabolicAffineOp_def, (timeGraphLaplacianOp hG T).map_add]
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        exact ⟨timeGraphLaplacianOp hG T u + ξ, ⟨ξ, hξ, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
        exact ⟨ξ, hξ, by abel⟩
    rw [heq_op]
    exact isFiniteDimWeakUSCOp_const_add (timeGraphLaplacianOp hG T tildePhi0)
      (isFiniteDimWeakUSCOp_add_clarkeSubdiff_translate hrefl hF_lip
        (timeGraphLaplacianOp hG T) tildePhi0)

/-- Claim 2 (`main.tex`, lines 741–753): coercivity of `parabolicOperator hG T φ₀ j` under
`HasGraphWeightBounds` when `α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem isCoerciveOp_parabolicOperator (hμ : G.HasFiniteVertexMeasure)
    {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuHigh⁻¹) (φ₀ : GraphW0 G) :
    IsCoerciveOp (parabolicOperator hG T φ₀ j) := by
  set A : ℝ := min (αGammaLow / 2) αMuHigh⁻¹
  set c₀ : ℝ := A - α_j
  set tildePhi0 : TimeGraphW0 G T := constTimeGraphW0 G T φ₀
  set L0 : StrongDual ℝ (TimeGraphW0 G T) := timeGraphLaplacianOp hG T tildePhi0
  set C₀ : ℝ := ‖L0‖ + α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖tildePhi0‖)
  refine ⟨fun r ↦ c₀ * r - C₀,
    (tendsto_id.const_mul_atTop' (sub_pos.mpr hsmall)).atTop_add tendsto_const_nhds, ?_⟩
  rintro u _ ⟨ξ, hξ, rfl⟩
  have hLu : A * ‖u‖ ^ 2 ≤ timeGraphLaplacianOp hG T u u := by
    have hsm := strongMonotone_timeGraphLaplacianOp hG T u 0
    rw [sub_zero, (timeGraphLaplacianOp hG T).map_zero, sub_zero] at hsm
    exact hsm
  have hL0 : -‖L0‖ * ‖u‖ ≤ L0 u := by
    have h1 : |L0 u| ≤ ‖L0‖ * ‖u‖ := L0.le_opNorm u
    linarith [(abs_le.mp h1).1]
  have hξ_norm : ‖ξ‖ ≤ α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖tildePhi0‖) + α_j * ‖u‖ := by
    refine (dual_norm_le_timeSqrt_of_mem_clarkeSubdiff_comp hμ hT hj _ hξ).trans ?_
    have hadd : ‖u + tildePhi0‖ ≤ ‖tildePhi0‖ + ‖u‖ :=
      (norm_add_le u tildePhi0).trans_eq (add_comm ‖u‖ ‖tildePhi0‖)
    have hα := hj.pos.le
    calc α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖u + tildePhi0‖)
        ≤ α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + (‖tildePhi0‖ + ‖u‖)) := by gcongr
      _ = α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖tildePhi0‖) + α_j * ‖u‖ := by ring
  have hξ_lo : -(α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖tildePhi0‖) * ‖u‖ +
      α_j * ‖u‖ ^ 2) ≤ ξ u := by
    have h1 : |ξ u| ≤ ‖ξ‖ * ‖u‖ := ξ.le_opNorm u
    have h2 : ‖ξ‖ * ‖u‖ ≤
        (α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖tildePhi0‖) + α_j * ‖u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hξ_norm (norm_nonneg u)
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hΛ_eq : parabolicAffineOp hG T φ₀ u u = timeGraphLaplacianOp hG T u u + L0 u := by
    rw [parabolicAffineOp_def, (timeGraphLaplacianOp hG T).map_add, add_apply]
  rw [add_apply, hΛ_eq]
  calc (c₀ * ‖u‖ - C₀) * ‖u‖
      = (A * ‖u‖ ^ 2 - ‖L0‖ * ‖u‖) -
          (α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖tildePhi0‖) * ‖u‖ + α_j * ‖u‖ ^ 2) := by
        dsimp [c₀, C₀]; ring
    _ ≤ timeGraphLaplacianOp hG T u u + L0 u + ξ u := by linarith

/-- Claim 2 under `HasGraphWeightBoundsInv` when `α_j < min (αGammaLow / 2) αMuLow`
(`main.tex`, lines 454, 665, 741–753). -/
theorem isCoerciveOp_parabolicOperator_of_inv (hμ : G.HasFiniteVertexMeasure)
    {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuLow) (φ₀ : GraphW0 G) :
    IsCoerciveOp (parabolicOperator hG.toBounds T φ₀ j) :=
  isCoerciveOp_parabolicOperator hμ hT hj hG.toBounds (by simpa only [inv_inv] using hsmall) φ₀

/-- Parabolic counterexample to literal `(G_2)` (`main.tex`, lines 454, 665): on a single-vertex
loopless graph (`μ () = 1`, `κ () = 1 / 100`, `T = 1`, `φ₀ = 0`, `j(t, s) = -(1/2) s^2`), both
literal `HasGraphWeightBounds` (`αGammaLow = αGammaHigh = 20`, `αMuLow = 10`, `αMuHigh = 200`) and
`HasTimeSublinearClarkeGrowth 1 j 1` hold with `timeAlphaJ G 1 1 < min (20 / 2) 10` and
`alphaJ G 1 < min (20 / 2) 10`, yet coercivity of `parabolicOperator` fails. -/
theorem counterexample_parabolic_weightBounds_coercivity :
    ∃ (G : WeightedDigraph Unit) (_ : Fact G.IsLocallyFinite) (γ : G.edgeSet → ℝ)
      (κ : Unit → ℝ) (j : ℝ → ℝ → ℝ),
      G.edgeSet = ∅ ∧ (∀ v, G.μ v = 1) ∧ (∀ v, κ v = 1 / 100) ∧
      (∀ t s, j t s = -(1 / 2 : ℝ) * s ^ 2) ∧
      ∃ (hG : HasGraphWeightBounds G γ κ 20 20 10 200),
        HasTimeSublinearClarkeGrowth 1 j 1 ∧
        timeAlphaJ G 1 1 < min ((20 : ℝ) / 2) 10 ∧
        alphaJ G 1 < min ((20 : ℝ) / 2) 10 ∧
        ¬ IsCoerciveOp (parabolicOperator hG 1 0 j) := by
  let G₀ : WeightedDigraph Unit :=
    { edgeSet := ∅
      ρ := fun e ↦ False.elim e.2
      μ := fun _ ↦ 1
      ρ_pos := fun e ↦ False.elim e.2
      μ_pos := fun _ ↦ zero_lt_one
      ρ_symm := fun he _ ↦ False.elim he }
  have : IsEmpty G₀.edgeSet := ⟨fun e ↦ e.2⟩
  have : Fact G₀.IsLocallyFinite := ⟨⟨fun _ ↦ Summable.of_finite, fun _ ↦ Summable.of_finite⟩⟩
  let γ₀ : G₀.edgeSet → ℝ := fun e ↦ False.elim e.2
  let κ₀ : Unit → ℝ := fun _ ↦ 1 / 100
  let j₀ : ℝ → ℝ → ℝ := fun _ s ↦ -(1 / 2 : ℝ) * s ^ 2
  have hG : HasGraphWeightBounds G₀ γ₀ κ₀ 20 20 10 200 :=
    (hasGraphWeightBounds_def G₀ γ₀ κ₀ 20 20 10 200).mpr
      ⟨by norm_num, by norm_num, fun e ↦ False.elim e.2, by norm_num, by norm_num,
        fun _ ↦ by dsimp [G₀, κ₀]; norm_num⟩
  have hj_dir (s d : ℝ) :
      TauCeti.clarkeDirDeriv (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) s d = -s * d := by
    have hlim : Tendsto (fun p : ℝ × ℝ ↦
        (-(1 / 2 : ℝ) * (p.1 + p.2 • d) ^ 2 - -(1 / 2 : ℝ) * p.1 ^ 2) / p.2)
        (𝓝 s ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-s * d)) := by
      have h1 : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝 s ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 s) := tendsto_fst
      have h2 : Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝 s ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_snd.mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
      have hcont := (h1.neg.mul_const d).sub ((h2.const_mul (1 / 2 : ℝ)).mul_const (d ^ 2))
      rw [show -s * d - (1 / 2 : ℝ) * 0 * d ^ 2 = -s * d by ring] at hcont
      refine hcont.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with
        p ⟨_, hp2⟩
      have hp0 : p.2 ≠ 0 := ne_of_gt hp2
      rw [smul_eq_mul]; field_simp [hp0]; ring
    rw [TauCeti.clarkeDirDeriv_def, hlim.limsup_eq]
  have hj_time : HasTimeSublinearClarkeGrowth 1 j₀ 1 := by
    refine (hasTimeSublinearClarkeGrowth_def 1 j₀ 1).mpr
      ⟨zero_lt_one, fun _ ↦ measurable_const,
        integrableOn_const (hs := measure_Ioo_lt_top.ne), ae_of_all _ fun _ ↦ ⟨?_, ?_⟩⟩
    · intro x
      refine ⟨‖x‖₊ + 1, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
        LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
      have ha' : |a| ≤ |x| + 1 := by
        have hd : |a - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ha
        linarith [abs_sub_abs_le_abs_sub a x]
      have hb' : |b| ≤ |x| + 1 := by
        have hd : |b - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hb
        linarith [abs_sub_abs_le_abs_sub b x]
      rw [Real.dist_eq, Real.dist_eq,
        show j₀ 0 a - j₀ 0 b = (-(a + b) / 2) * (a - b) by dsimp [j₀]; ring, abs_mul]
      have hab : |-(a + b) / 2| ≤ |x| + 1 := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        linarith [abs_add_le a b]
      calc |-(a + b) / 2| * |a - b|
          ≤ (|x| + 1) * |a - b| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
        _ = ((‖x‖₊ + 1 : ℝ≥0) : ℝ) * |a - b| := by push_cast; rfl
    · intro s ζ hζ
      have h1 := hζ 1; have h2 := hζ (-1)
      change ζ 1 ≤ TauCeti.clarkeDirDeriv (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) s 1 at h1
      change ζ (-1) ≤ TauCeti.clarkeDirDeriv (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) s (-1) at h2
      rw [hj_dir] at h1 h2
      have hs1 : ζ (-1) = -(ζ 1) := by rw [← neg_one_smul ℝ (1 : ℝ), ζ.map_smul]; ring
      rw [hs1] at h2; rw [abs_le]
      exact ⟨by linarith [le_abs_self s], by linarith [neg_le_abs s]⟩
  have hμ_tot : (∑' v : Unit, G₀.μ v) = 1 := by
    rw [tsum_fintype, Fintype.sum_unique]
  have htimeAlpha_lt : timeAlphaJ G₀ 1 1 < min ((20 : ℝ) / 2) 10 := by
    rw [timeAlphaJ_def, hμ_tot, one_mul, one_mul, Real.sqrt_one, max_self]; norm_num
  have halphaJ_lt : alphaJ G₀ 1 < min ((20 : ℝ) / 2) 10 := by
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [alphaJ_def, hμ_tot, max_self, mul_one, mul_one]
    exact hsqrt_lt.trans (by norm_num)
  let u₁ : GraphW0 G₀ := finsuppToW0 G₀ (Finsupp.single () 1)
  have hu₁_val : u₁.1 () = 1 := by simp [u₁]
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [w0_norm_sq_eq, weightedL2_norm_sq_eq, weightedL2_norm_sq_eq, tsum_fintype,
        Fintype.sum_unique, tsum_empty]
      change G₀.μ () * (w0ToVertexL2 G₀ u₁ ()) ^ 2 + 0 = 1
      rw [graphW1p0ToVertexLp_apply, hu₁_val]
      change (1 : ℝ) * 1 ^ 2 + 0 = 1; norm_num
    nlinarith [norm_nonneg u₁]
  let φ : TimeGraphW0 G₀ 1 := constTimeGraphW0 G₀ 1 u₁
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_constTimeGraphW0 (G := G₀) (T := 1) zero_le_one u₁, Real.sqrt_one, hu₁_norm, mul_one]
  have hL_pair (r : ℝ) : timeGraphLaplacianOp hG 1 (r • φ) (r • φ) = (1 / 100 : ℝ) * r ^ 2 := by
    rw [timeGraphLaplacianOp_apply_interval hG zero_le_one]
    have hcongr : (∫ t in (0 : ℝ)..1,
        graphLaplacianBilinear γ₀ κ₀ ((r • φ) t) ((r • φ) t)) =
        ∫ _ in (0 : ℝ)..1, (1 / 100 : ℝ) * r ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul r φ, constTimeGraphW0_ae G₀ 1 u₁] with t hsm hc
      have htv : ((r • φ) t).1 () = r := by
        have h1 : (r • φ) t = r • u₁ := by rw [hsm, Pi.smul_apply, hc]
        rw [h1, ← graphW1p0ToVertexLp_apply, (w0ToVertexL2 G₀).map_smul, WeightedLp.smul_apply,
          graphW1p0ToVertexLp_apply, hu₁_val, mul_one]
      rw [graphLaplacianBilinear_def, tsum_empty, tsum_fintype, Fintype.sum_unique, htv]
      change (1 / 2 : ℝ) * 0 + (1 / 100 : ℝ) * r * r = (1 / 100 : ℝ) * r ^ 2; ring
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  let ξ_of (w : TimeGraphW0 G₀ 1) : StrongDual ℝ (TimeGraphW0 G₀ 1) :=
    -(InnerProductSpace.toDual ℝ (TimeGraphW0 G₀ 1) w)
  have hconst0 : constTimeGraphW0 G₀ 1 (0 : GraphW0 G₀) = 0 := by
    apply Lp.ext
    filter_upwards [constTimeGraphW0_ae G₀ 1 (0 : GraphW0 G₀),
      Lp.coeFn_zero (GraphW0 G₀) 2 (volume.restrict (Set.Ioo 0 1))] with t h1 h2
    rw [h1, h2]; rfl
  have hξ_mem (w : TimeGraphW0 G₀ 1) :
      ξ_of w ∈ TauCeti.clarkeSubdiff
        (fun z : TimeGraphW0 G₀ 1 ↦ timeSumFunctional G₀ 1 j₀ (w0ToTimeVertexL2 G₀ 1 z))
        (w + constTimeGraphW0 G₀ 1 0) := by
    rw [hconst0, add_zero]
    have hJ_eq (z : TimeGraphW0 G₀ 1) :
        timeSumFunctional G₀ 1 j₀ (w0ToTimeVertexL2 G₀ 1 z) = -(1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      rw [timeSumFunctional_def, tsum_fintype, Fintype.sum_unique]
      have hz_sq : ‖z‖ ^ 2 = ∫ t in (0 : ℝ)..1, (z t).1 () ^ 2 := by
        rw [← integral_timeGraphW0_norm_sq z, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [w0_norm_sq_eq, weightedL2_norm_sq_eq, weightedL2_norm_sq_eq, tsum_fintype,
          Fintype.sum_unique, tsum_empty]
        change (1 : ℝ) * (w0ToVertexL2 G₀ (z t) ()) ^ 2 + 0 = (z t).1 () ^ 2
        rw [graphW1p0ToVertexLp_apply, one_mul, add_zero]
      rw [hz_sq, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp_rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_w0ToTimeVertexL2 G₀ 1 z] with t ht
      change (1 : ℝ) * (-(1 / 2 : ℝ) * (w0ToTimeVertexL2 G₀ 1 z t ()) ^ 2) =
        -(1 / 2 : ℝ) * (z t).1 () ^ 2
      rw [ht, graphW1p0ToVertexLp_apply, one_mul]
    have hdir (ψ : TimeGraphW0 G₀ 1) :
        TauCeti.clarkeDirDeriv
          (fun z : TimeGraphW0 G₀ 1 ↦ timeSumFunctional G₀ 1 j₀ (w0ToTimeVertexL2 G₀ 1 z)) w ψ =
          -⟪w, ψ⟫_ℝ := by
      have hlim : Tendsto (fun p : TimeGraphW0 G₀ 1 × ℝ ↦
          (-(1 / 2 : ℝ) * ‖p.1 + p.2 • ψ‖ ^ 2 - -(1 / 2 : ℝ) * ‖p.1‖ ^ 2) / p.2)
          (𝓝 w ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-⟪w, ψ⟫_ℝ)) := by
        have h1 : Tendsto (fun p : TimeGraphW0 G₀ 1 × ℝ ↦ p.1)
            (𝓝 w ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 w) := tendsto_fst
        have h2 : Tendsto (fun p : TimeGraphW0 G₀ 1 × ℝ ↦ p.2)
            (𝓝 w ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_snd.mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
        have hcont : Tendsto (fun p : TimeGraphW0 G₀ 1 × ℝ ↦
            -⟪p.1, ψ⟫_ℝ - (1 / 2 : ℝ) * p.2 * ‖ψ‖ ^ 2)
            (𝓝 w ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-⟪w, ψ⟫_ℝ - (1 / 2 : ℝ) * 0 * ‖ψ‖ ^ 2)) :=
          ((h1.inner tendsto_const_nhds).neg).sub
            ((h2.const_mul (1 / 2 : ℝ)).mul_const (‖ψ‖ ^ 2))
        rw [show -⟪w, ψ⟫_ℝ - (1 / 2 : ℝ) * 0 * ‖ψ‖ ^ 2 = -⟪w, ψ⟫_ℝ by ring] at hcont
        refine hcont.congr' ?_
        filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with
          p ⟨_, hp2⟩
        have hp0 : p.2 ≠ 0 := ne_of_gt hp2
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hp2, inner_smul_right]
        field_simp [hp0]; ring
      rw [show (fun z : TimeGraphW0 G₀ 1 ↦ timeSumFunctional G₀ 1 j₀ (w0ToTimeVertexL2 G₀ 1 z)) =
          fun z ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2 from funext hJ_eq,
        TauCeti.clarkeDirDeriv_def, hlim.limsup_eq]
    intro ψ
    rw [hdir ψ]
    change -(InnerProductSpace.toDual ℝ (TimeGraphW0 G₀ 1) w ψ) ≤ -⟪w, ψ⟫_ℝ
    rw [InnerProductSpace.toDual_apply_apply]
  have hnot_coerc : ¬ IsCoerciveOp (parabolicOperator hG 1 0 j₀) := by
    rintro ⟨c, hc_top, hc_le⟩
    obtain ⟨R, hR⟩ := (tendsto_atTop.mp hc_top 1).exists_forall_of_atTop
    set r : ℝ := max R 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hr_norm : ‖r • φ‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hφ_norm, mul_one]
    have hmem_op : parabolicAffineOp hG 1 0 (r • φ) + ξ_of (r • φ) ∈
        parabolicOperator hG 1 0 j₀ (r • φ) := ⟨ξ_of (r • φ), hξ_mem (r • φ), rfl⟩
    have h1 := hc_le (r • φ) _ hmem_op
    have hΛ_eq : parabolicAffineOp hG 1 0 (r • φ) (r • φ) = (1 / 100 : ℝ) * r ^ 2 := by
      rw [parabolicAffineOp_def, hconst0, add_zero, hL_pair r]
    have hξ_eq : ξ_of (r • φ) (r • φ) = -r ^ 2 := by
      change -(InnerProductSpace.toDual ℝ (TimeGraphW0 G₀ 1) (r • φ) (r • φ)) = -r ^ 2
      rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, hr_norm]
    rw [add_apply, hΛ_eq, hξ_eq, hr_norm] at h1
    have hc_ge : 1 ≤ c r := hR r (le_max_left R 1)
    nlinarith
  exact ⟨G₀, inferInstance, γ₀, κ₀, j₀, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    hG, hj_time, htimeAlpha_lt, halphaJ_lt, hnot_coerc⟩

/-- Claim 3 (`main.tex`, lines 764–774): any solution `χ ∈ D(L)` of the shifted inclusion
`\eqref{prob00}` yields a weak solution `φ = χ + tildePhi0` of `\eqref{para0}`. -/
theorem isParabolicWeakSol_add_const_of_isParabolicInclusionSol
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    {φ₀ : GraphW0 G} {f : StrongDual ℝ (TimeGraphW0 G T)} {χ : timeDerivSubmodule G hT}
    (hsol : IsParabolicInclusionSol hG hT φ₀ j f χ) :
    IsParabolicWeakSol hT γ κ j φ₀ f (timeDerivLift G hT χ + constTimeGraphM0 G hT φ₀) := by
  obtain ⟨uStar, ⟨ξ, hξ, rfl⟩, heq_f⟩ := hsol
  set φ : TimeGraphM0 G T := timeDerivLift G hT χ + constTimeGraphM0 G hT φ₀
  have hφ_val : φ.value = (χ : TimeGraphW0 G T) + constTimeGraphW0 G T φ₀ := by
    simp [φ, GelfandEvolution.value_add, timeDerivLift_value, constTimeGraphM0_value]
  have hφ_deriv : φ.timeDeriv = (timeDerivLift G hT χ).timeDeriv := by
    simp [φ, GelfandEvolution.timeDeriv_add, constTimeGraphM0_timeDeriv]
  refine ⟨?_, fun ψ ↦ ?_⟩
  · simp [φ, (m0ToContinuousVertexL2 G hT).map_add, ContinuousMap.add_apply,
      m0ToContinuousVertexL2_timeDerivLift_zero, m0ToContinuousVertexL2_constTimeGraphM0]
  · have hf_split : f (ψ - φ.value) =
        timeDerivDualOp G hT χ (ψ - φ.value) +
          parabolicAffineOp hG T φ₀ (χ : TimeGraphW0 G T) (ψ - φ.value) +
          ξ (ψ - φ.value) := by
      rw [← heq_f, add_apply, add_apply]; ring
    have ht_eq : timeDerivDualOp G hT χ (ψ - φ.value) =
        ∫ t in (0 : ℝ)..T, φ.timeDeriv t (ψ t - φ.value t) := by
      rw [timeDerivDualOp_apply_interval, intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ψ φ.value] with t ht
      rw [hφ_deriv, ht, Pi.sub_apply]
    have hL_eq : parabolicAffineOp hG T φ₀ (χ : TimeGraphW0 G T) (ψ - φ.value) =
        ∫ t in (0 : ℝ)..T, graphLaplacianBilinear γ κ (φ.value t) (ψ t - φ.value t) := by
      rw [parabolicAffineOp_def, ← hφ_val, timeGraphLaplacianOp_apply_interval hG hT.le,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ψ φ.value] with t ht
      rw [ht, Pi.sub_apply]
    have hξ_le : ξ (ψ - φ.value) ≤
        ∫ t in (0 : ℝ)..T,
          ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv (j t) ((φ.value t).1 v)
            ((ψ t).1 v - (φ.value t).1 v) := by
      have hξ' : ξ ∈ TauCeti.clarkeSubdiff
          (fun w : TimeGraphW0 G T ↦ timeSumFunctional G T j (w0ToTimeVertexL2 G T w)) φ.value := by
        rwa [hφ_val]
      have hdir := (hξ' (ψ - φ.value)).trans
        ((clarkeDirDeriv_comp_continuousLinearMap_le
          (locallyLipschitz_timeSumFunctional hμ hT.le hj) (w0ToTimeVertexL2 G T) φ.value
          (ψ - φ.value)).trans
          (clarkeDirDeriv_timeSumFunctional_le hμ hT.le hj (w0ToTimeVertexL2 G T φ.value)
            (w0ToTimeVertexL2 G T (ψ - φ.value))))
      rw [tsum_clarkeDirDeriv_timeSumFunctional_eq_integral hμ hT.le hj] at hdir
      refine hdir.trans_eq ?_
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_w0ToTimeVertexL2 G T φ.value,
        coeFn_w0ToTimeVertexL2 G T (ψ - φ.value), Lp.coeFn_sub ψ φ.value] with t h1 h2 hsub
      congr 1; ext v
      have hv1 : w0ToTimeVertexL2 G T φ.value t v = (φ.value t).1 v := by
        rw [h1, graphW1p0ToVertexLp_apply]
      have hv2 : w0ToTimeVertexL2 G T (ψ - φ.value) t v = (ψ t).1 v - (φ.value t).1 v := by
        rw [h2, graphW1p0ToVertexLp_apply, hsub, Pi.sub_apply, ← graphW1p0ToVertexLp_apply,
          (w0ToVertexL2 G).map_sub, WeightedLp.sub_apply, graphW1p0ToVertexLp_apply,
          graphW1p0ToVertexLp_apply]
      rw [hv1, hv2]
    linarith

/-- Existence of a solution `χ ∈ D(L)` to the shifted inclusion problem `\eqref{prob00}` under
`HasGraphWeightBounds` when `α_j < min (αGammaLow / 2) αMuHigh⁻¹` (Theorem 5.3). -/
theorem exists_parabolicInclusionSol (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuHigh⁻¹) (φ₀ : GraphW0 G)
    (f : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ χ : timeDerivSubmodule G hT, IsParabolicInclusionSol hG hT φ₀ j f χ :=
  surjective_add_of_isLPseudomonotoneOp
    (timeGraphW0_surjective_inclusionInDoubleDual T)
    (isMaximalMonotoneOp_timeDerivDualOp G hT)
    (isBoundedMultivaluedOp_parabolicOperator hμ hT.le hj hG φ₀)
    (isCoerciveOp_parabolicOperator hμ hT.le hj hG hsmall φ₀)
    (isLPseudomonotoneOp_parabolicOperator hμ htail hT hj hG φ₀)
    f

/-- Theorem 5.3 (``, lines 664–666): existence of a weak solution to `\eqref{para0}`
under `HasGraphWeightBounds` when `α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem exists_parabolicWeakSol (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuHigh⁻¹) (φ₀ : GraphW0 G)
    (f : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ φ : TimeGraphM0 G T, IsParabolicWeakSol hT γ κ j φ₀ f φ := by
  obtain ⟨χ, hsol⟩ := exists_parabolicInclusionSol hμ htail hT hj hG hsmall φ₀ f
  exact ⟨_, isParabolicWeakSol_add_const_of_isParabolicInclusionSol hμ hT hj hG hsol⟩

/-- Existence of a solution `χ ∈ D(L)` to `\eqref{prob00}` under `HasGraphWeightBoundsInv` when
`α_j < min (αGammaLow / 2) αMuLow` (Theorem 5.3). -/
theorem exists_parabolicInclusionSol_of_inv (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuLow) (φ₀ : GraphW0 G)
    (f : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ χ : timeDerivSubmodule G hT, IsParabolicInclusionSol hG.toBounds hT φ₀ j f χ :=
  exists_parabolicInclusionSol hμ htail hT hj hG.toBounds
    (by simpa only [inv_inv] using hsmall) φ₀ f

/-- Theorem 5.3 (``, lines 664–666) under `HasGraphWeightBoundsInv` when
`α_j < min (αGammaLow / 2) αMuLow`. -/
theorem exists_parabolicWeakSol_of_inv (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuLow) (φ₀ : GraphW0 G)
    (f : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ φ : TimeGraphM0 G T, IsParabolicWeakSol hT γ κ j φ₀ f φ :=
  exists_parabolicWeakSol hμ htail hT hj hG.toBounds (by simpa only [inv_inv] using hsmall) φ₀ f

omit [Fact G.IsLocallyFinite] in
private lemma le_timeAlphaJ {T : ℝ} {α_j : ℝ} (hα : 0 < α_j) :
    α_j ≤ timeAlphaJ G T α_j := by
  rw [timeAlphaJ_def]
  exact le_mul_of_one_le_right hα.le (le_max_right _ 1)

omit [Fact G.IsLocallyFinite] in
private lemma le_alphaJ {α_j : ℝ} (hα : 0 < α_j) : α_j ≤ alphaJ G α_j := by
  rw [alphaJ_def]
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 * max (∑' v : V, G.μ v) 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * max (∑' v : V, G.μ v) 1) :=
          Real.sqrt_le_sqrt (by linarith [le_max_right (∑' v : V, G.μ v) (1 : ℝ)])
  exact le_mul_of_one_le_left hα.le h1

/-- Theorem 5.3 under `HasGraphWeightBounds` with Proposition 5.1 constant `timeAlphaJ G T α_j <
min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem exists_parabolicWeakSol_of_timeAlphaJ (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : timeAlphaJ G T α_j < min (αGammaLow / 2) αMuHigh⁻¹) (φ₀ : GraphW0 G)
    (f : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ φ : TimeGraphM0 G T, IsParabolicWeakSol hT γ κ j φ₀ f φ :=
  exists_parabolicWeakSol hμ htail hT hj hG ((le_timeAlphaJ hj.pos).trans_lt hsmall) φ₀ f

/-- Theorem 5.3 under `HasGraphWeightBoundsInv` with Proposition 5.1 constant `timeAlphaJ G T α_j <
min (αGammaLow / 2) αMuLow`. -/
theorem exists_parabolicWeakSol_of_timeAlphaJ_inv (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : timeAlphaJ G T α_j < min (αGammaLow / 2) αMuLow) (φ₀ : GraphW0 G)
    (f : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ φ : TimeGraphM0 G T, IsParabolicWeakSol hT γ κ j φ₀ f φ :=
  exists_parabolicWeakSol_of_inv hμ htail hT hj hG ((le_timeAlphaJ hj.pos).trans_lt hsmall) φ₀ f

/-- Theorem 5.3 under `HasGraphWeightBounds` with `alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹`
(matching `\alpha_J` in `main.tex`, line 665). -/
theorem exists_parabolicWeakSol_of_alphaJ (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹) (φ₀ : GraphW0 G)
    (f : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ φ : TimeGraphM0 G T, IsParabolicWeakSol hT γ κ j φ₀ f φ :=
  exists_parabolicWeakSol hμ htail hT hj hG ((le_alphaJ hj.pos).trans_lt hsmall) φ₀ f

/-- Theorem 5.3 under `HasGraphWeightBoundsInv` with `alphaJ G α_j < min (αGammaLow / 2) αMuLow`
(matching `\alpha_J` in `main.tex`, line 665). -/
theorem exists_parabolicWeakSol_of_alphaJ_inv (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuLow) (φ₀ : GraphW0 G)
    (f : StrongDual ℝ (TimeGraphW0 G T)) :
    ∃ φ : TimeGraphM0 G T, IsParabolicWeakSol hT γ κ j φ₀ f φ :=
  exists_parabolicWeakSol_of_inv hμ htail hT hj hG ((le_alphaJ hj.pos).trans_lt hsmall) φ₀ f

/-- Theorem 5.3 for a source `f₀ ∈ TimeGraphW0 G T` embedded via `timePivotDual` under
`HasGraphWeightBounds` (`main.tex`, line 665). -/
theorem exists_parabolicWeakSol_of_timeGraphW0 (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹) (φ₀ : GraphW0 G)
    (f₀ : TimeGraphW0 G T) :
    ∃ φ : TimeGraphM0 G T, IsParabolicWeakSol hT γ κ j φ₀ (timePivotDual G T f₀) φ :=
  exists_parabolicWeakSol_of_alphaJ hμ htail hT hj hG hsmall φ₀ (timePivotDual G T f₀)

/-- Theorem 5.3 for a source `f₀ ∈ TimeGraphW0 G T` embedded via `timePivotDual` under
`HasGraphWeightBoundsInv` (`main.tex`, line 665). -/
theorem exists_parabolicWeakSol_of_timeGraphW0_inv (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {T : ℝ} (hT : 0 < T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuLow) (φ₀ : GraphW0 G)
    (f₀ : TimeGraphW0 G T) :
    ∃ φ : TimeGraphM0 G T, IsParabolicWeakSol hT γ κ j φ₀ (timePivotDual G T f₀) φ :=
  exists_parabolicWeakSol_of_alphaJ_inv hμ htail hT hj hG hsmall φ₀ (timePivotDual G T f₀)

end ParabolicExistence

end Papers.arxiv_2106_05136
