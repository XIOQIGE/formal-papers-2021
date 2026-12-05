module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Core Definitions, Equilibria, Algorithms, and Stochastic Assumptions (`arxiv-2108.07356`)

Foundational mathematical predicates, equilibrium fixed-point theory, proximal stochastic gradient
algorithms, stochastic drift/noise assumptions, and one-step descent lemmas for Joshua Cutler,
Dmitriy Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023).

## Main declarations

* `isProper_of_inGamma0`, `IsSmoothStronglyConvex`, `compMinimizer`, `compMinVal`,
  `existsUnique_isMin_erealCompositeObj`: regularity (via `VariationalAnalysis.InGamma0`), unique
  composite minimizers, and quadratic growth on real Hilbert spaces.
* `mul_norm_compMinimizer_sub_le` (Lemma 1 / `lem:grad_vs_dist`): minimizer vs. gradient drift.
* `eqMap`, `eqMap_contractingWith`, `eqPoint`, `eqPoint_spec` (Assumption 6 / `assmp:spacegradvar`,
  Lemma 12 / `lem:eqpoint`): existence, uniqueness, and linear convergence of equilibrium points
  under `γ < μ`.
* `gradDrift`, `IsGradDriftBdd`, `abs_sub_sub_sub_le_gradDrift` (Lemma 13 / `lem:funcgap`):
  function gap variation.
* `IsPSGRun`, `IsAvgPSGRun`, `IsStochasticFramework`, `futSigma`, `HasBoundedSecondMoments`,
  `HasSubgaussianDriftNoise`, `HasFuncGapSecondMoments`, `HasFuncGapSubgaussian` (Algorithms 1–4
  and Assumptions 1–11).
* `one_step_improvement_at`, `IsPSGRun.one_step_improvement` (Lemma 2 / `lem:onestep0` and
  Lemma 23 / `lem:onestep1`), `eq_one_step_improvement_at`, `IsPSGRun.eq_one_step_improvement`
  (Lemma 14 / `lem:onestep0dec` and Lemma 24 / `lem:onestep0dec2`), and
  `IsPSGRun.memLp_two_sub_eqPoint`.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 2: standing regularity, Algorithm 1 (`alg:sgd`), Assumption 1 (`assmp:stochfram`),
  Lemma 1 (`lem:grad_vs_dist`).
* Section 3: Lemma 2 (`lem:onestep0`), Assumption 2 (`assump:sec_moment`),
  Assumption 3 (`assumpt_light`).
* Section 4: Algorithm 2 (`alg:sgdavg`), Assumption 4 (`assmp:funcgap0`),
  Assumption 5 (`assmp:funcgap2`).
* Section 5.1: Assumption 6 (`assmp:spacegradvar`), Lemma 12 (`lem:eqpoint`),
  Algorithm 3 (`alg:decsgd`), Assumption 7 (`assmp:stochframdec`).
* Sections 5.2–5.3 & 6.1: Lemma 13 (`lem:funcgap`), Lemma 14 (`lem:onestep0dec`),
  Assumption 8 (`assump:sec_moment_dec`), Assumption 9 (`assumpt_light_dec`),
  Algorithm 4 (`alg:decsgdavg`), Assumption 10 (`assmp:funcgap0dec`),
  Assumption 11 (`assmp:funcgap2dec`), Lemma 23 (`lem:onestep1`), Lemma 24 (`lem:onestep0dec2`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Standing Regularity, Composite Minimizers, and Lemma 1 (`lem:grad_vs_dist`) -/

section DeterministicSetup

section RegularizerDefs

variable {H : Type*} [AddCommMonoid H] [SMul ℝ H] [TopologicalSpace H]

/-- Bridge from `VariationalAnalysis.InGamma0` to `TauCeti.IsProper`. -/
theorem isProper_of_inGamma0 {r : H → EReal} (hr : InGamma0 r) : TauCeti.IsProper r :=
  TauCeti.isProper_iff.2 ⟨hr.ne_bot, hr.exists_ne_top⟩

end RegularizerDefs

section SmoothSCDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real-valued objective `f : H → ℝ` is `μ`-strongly convex and `C¹`-smooth with `L`-Lipschitz
gradient `gradf : H → H` for strictly positive parameters `μ, L > 0`. -/
def IsSmoothStronglyConvex (μ L : ℝ) (f : H → ℝ) (gradf : H → H) : Prop :=
  0 < μ ∧ 0 < L ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f gradf

/-- Unfolding identity for `IsSmoothStronglyConvex`. -/
theorem isSmoothStronglyConvex_def (μ L : ℝ) (f : H → ℝ) (gradf : H → H) :
    IsSmoothStronglyConvex μ L f gradf =
      (0 < μ ∧ 0 < L ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f gradf) :=
  rfl

/-- Logical characterization of `IsSmoothStronglyConvex`. -/
@[simp, grind =]
theorem isSmoothStronglyConvex_iff {μ L : ℝ} {f : H → ℝ} {gradf : H → H} :
    IsSmoothStronglyConvex μ L f gradf ↔
      0 < μ ∧ 0 < L ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f gradf :=
  Iff.rfl

namespace IsSmoothStronglyConvex

/-- Positivity of the strong convexity parameter `μ`. -/
theorem pos_mu {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) : 0 < μ := hf.1

/-- Positivity of the smoothness parameter `L`. -/
theorem pos_L {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) : 0 < L := hf.2.1

/-- Strong convexity of `f` on `Set.univ`. -/
theorem strongConvexOn {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) : StrongConvexOn univ μ f := hf.2.2.1

/-- Coordinate-free `L`-smoothness of `(f, gradf)`. -/
theorem hasLipschitzGrad {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) : TauCeti.HasLipschitzGrad L f gradf := hf.2.2.2

/-- Global convexity of `f` on `Set.univ`. -/
theorem convexOn {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) : ConvexOn ℝ univ f :=
  hf.strongConvexOn.convexOn fun r ↦ mul_nonneg (div_nonneg hf.pos_mu.le two_pos.le) (sq_nonneg r)

/-- On any nontrivial real Hilbert space, `μ ≤ L`. -/
theorem mu_le_L [Nontrivial H] {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) : μ ≤ L :=
  hf.strongConvexOn.le_of_hasLipschitzGrad hf.hasLipschitzGrad

end IsSmoothStronglyConvex

/-- Composite objective `f + r` is `μ`-strongly convex in the extended-real sense when `f` is
`μ`-strongly convex and `r` is a regularizer. -/
theorem isStrongConvexEReal_erealCompositeObj {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    {r : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf) (hr : InGamma0 r) :
    TauCeti.IsStrongConvexEReal μ (TauCeti.erealCompositeObj f r) := by
  refine ⟨TauCeti.erealCompositeObj_ne_bot hr.ne_bot, ?_⟩
  have hdom : {x : H | TauCeti.erealCompositeObj f r x ≠ ⊤} = {x : H | r x ≠ ⊤} := by
    ext x
    simp [TauCeti.erealCompositeObj_eq_top_iff]
  rw [hdom]
  have hS : Convex ℝ {x : H | r x ≠ ⊤} := TauCeti.convex_setOf_ne_top hr.convex_epigraph
  have hsub : ConvexOn ℝ {x : H | r x ≠ ⊤} (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) :=
    (strongConvexOn_iff_convex.1 hf.strongConvexOn).subset (subset_univ _) hS
  have hadd : ConvexOn ℝ {x : H | r x ≠ ⊤}
      (fun x ↦ (f x - μ / 2 * ‖x‖ ^ 2) + (r x).toReal) :=
    hsub.add (TauCeti.convexOn_toReal hr.convex_epigraph hr.ne_bot)
  have hcongr : ConvexOn ℝ {x : H | r x ≠ ⊤}
      (fun x ↦ (TauCeti.erealCompositeObj f r x).toReal - μ / 2 * ‖x‖ ^ 2) := by
    refine ⟨hadd.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a • x + b • y ∈ {z : H | r z ≠ ⊤} := hS hx hy ha hb hab
    have hpt (z : H) (hz : r z ≠ ⊤) :
        (TauCeti.erealCompositeObj f r z).toReal - μ / 2 * ‖z‖ ^ 2 =
          (f z - μ / 2 * ‖z‖ ^ 2) + (r z).toReal := by
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hr.ne_bot z) hz, EReal.toReal_coe,
        TauCeti.compositeObj_def]
      ring
    dsimp only
    rw [hpt x hx, hpt y hy, hpt (a • x + b • y) hxy]
    exact hadd.2 hx hy ha hb hab
  exact strongConvexOn_iff_convex.2 hcongr

end SmoothSCDefs

section CompMinDefs

variable {H : Type*} [Zero H]

/-- Canonical minimizer of `TauCeti.erealCompositeObj f r`, returning `0` if no minimizer exists. -/
def compMinimizer (f : H → ℝ) (r : H → EReal) : H := by
  classical
  exact if h : ∃ xStar : H,
      ∀ z : H, TauCeti.erealCompositeObj f r xStar ≤ TauCeti.erealCompositeObj f r z
    then h.choose else 0

/-- Defining `dite` expression for `compMinimizer`. -/
theorem compMinimizer_def (f : H → ℝ) (r : H → EReal) :
    compMinimizer f r =
      @dite H (∃ xStar : H, ∀ z : H, TauCeti.erealCompositeObj f r xStar ≤
        TauCeti.erealCompositeObj f r z) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

/-- Canonical minimum value `TauCeti.compositeObj f r (compMinimizer f r)`. -/
def compMinVal (f : H → ℝ) (r : H → EReal) : ℝ :=
  TauCeti.compositeObj f r (compMinimizer f r)

/-- Unfolding formula for `compMinVal`. -/
theorem compMinVal_def (f : H → ℝ) (r : H → EReal) :
    compMinVal f r = TauCeti.compositeObj f r (compMinimizer f r) := rfl

end CompMinDefs

section CompMinTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness and existence of the global minimizer of `TauCeti.erealCompositeObj f r` when `f`
is `μ`-strongly convex and `L`-smooth and `r` is a regularizer. -/
theorem existsUnique_isMin_erealCompositeObj [CompleteSpace H] {μ L : ℝ} {f : H → ℝ}
    {gradf : H → H} {r : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hr : InGamma0 r) :
    ∃! xStar : H, ∀ z : H,
      TauCeti.erealCompositeObj f r xStar ≤ TauCeti.erealCompositeObj f r z := by
  by_cases hsub : Subsingleton H
  · refine ⟨0, fun z ↦ ?_, fun y _ ↦ Subsingleton.elim y 0⟩
    rw [Subsingleton.elim z 0]
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hf.mu_le_L
    set η : ℝ≥0 := ⟨(L : ℝ)⁻¹, inv_nonneg.2 hf.pos_L.le⟩
    have hη_pos : 0 < η := by
      change (0 : ℝ) < L⁻¹
      exact inv_pos.2 hf.pos_L
    have hη_le : (η : ℝ) ≤ 2 / (μ + L) := by
      change L⁻¹ ≤ 2 / (μ + L)
      have hpos : 0 < μ + L := add_pos hf.pos_mu hf.pos_L
      rw [inv_eq_one_div, div_le_div_iff₀ hf.pos_L hpos]
      linarith
    have hμ_η : μ * (η : ℝ) ≤ 1 := by
      change μ * L⁻¹ ≤ 1
      rw [← div_eq_mul_inv, div_le_one hf.pos_L]
      exact hμL
    have hgradLip : LipschitzWith (Real.toNNReal (1 - μ * (η : ℝ)))
        (fun x ↦ x - (η : ℝ) • gradf x) :=
      TauCeti.lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad
        hf.pos_mu hf.pos_L hf.strongConvexOn hf.hasLipschitzGrad hη_pos.le hη_le hμ_η
    have hproxLip : LipschitzWith 1 (TauCeti.proximalMap r η) :=
      TauCeti.lipschitzWith_proximalMap (isProper_of_inGamma0 hr) hr.convex_epigraph
        hr.lowerSemicontinuous hη_pos
    have hcompLip : LipschitzWith (1 * Real.toNNReal (1 - μ * (η : ℝ)))
        (TauCeti.proxGradStep gradf r η) :=
      hproxLip.comp hgradLip
    have hK_lt : (Real.toNNReal (1 - μ * (η : ℝ)) : ℝ) < 1 := by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hμ_η)]
      have hpos_prod : 0 < μ * (η : ℝ) := mul_pos hf.pos_mu hη_pos
      linarith
    have hcontr : ContractingWith (Real.toNNReal (1 - μ * (η : ℝ)))
        (TauCeti.proxGradStep gradf r η) := by
      refine ⟨?_, by simpa only [one_mul] using hcompLip⟩
      exact_mod_cast hK_lt
    set xStar : H := hcontr.fixedPoint (TauCeti.proxGradStep gradf r η)
    have hfix : TauCeti.proxGradStep gradf r η xStar = xStar := hcontr.fixedPoint_isFixedPt
    have hmin : ∀ z : H, TauCeti.erealCompositeObj f r xStar ≤ TauCeti.erealCompositeObj f r z :=
      (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
        (isProper_of_inGamma0 hr) hr.lowerSemicontinuous hr.convex_epigraph hη_pos hf.convexOn
        hf.hasLipschitzGrad.hasFDerivAt xStar).1 hfix
    refine ⟨xStar, hmin, fun y hy ↦ ?_⟩
    have hy_fix : TauCeti.proxGradStep gradf r η y = y :=
      (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
        (isProper_of_inGamma0 hr) hr.lowerSemicontinuous hr.convex_epigraph hη_pos hf.convexOn
        hf.hasLipschitzGrad.hasFDerivAt y).2 hy
    exact hcontr.fixedPoint_unique hy_fix

/-- `compMinimizer f r` globally minimizes `TauCeti.erealCompositeObj f r`. -/
theorem compMinimizer_isMin [CompleteSpace H] {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    {r : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf) (hr : InGamma0 r) (z : H) :
    TauCeti.erealCompositeObj f r (compMinimizer f r) ≤ TauCeti.erealCompositeObj f r z := by
  classical
  have hex : ∃ xStar : H,
      ∀ w : H, TauCeti.erealCompositeObj f r xStar ≤ TauCeti.erealCompositeObj f r w :=
    (existsUnique_isMin_erealCompositeObj hf hr).exists
  simp only [compMinimizer_def, hex, ↓reduceDIte]
  exact hex.choose_spec z

/-- Any global minimizer of `TauCeti.erealCompositeObj f r` equals `compMinimizer f r`. -/
theorem eq_compMinimizer_of_isMin [CompleteSpace H] {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    {r : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf) (hr : InGamma0 r) {x : H}
    (hx : ∀ z : H, TauCeti.erealCompositeObj f r x ≤ TauCeti.erealCompositeObj f r z) :
    x = compMinimizer f r :=
  (existsUnique_isMin_erealCompositeObj hf hr).unique hx (compMinimizer_isMin hf hr)

/-- The regularizer `r` is finite (`≠ ⊤`) at `compMinimizer f r`. -/
theorem regularizer_compMinimizer_ne_top [CompleteSpace H] {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    {r : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf) (hr : InGamma0 r) :
    r (compMinimizer f r) ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hr.exists_ne_top
  have hle := compMinimizer_isMin hf hr z₀
  have hz₀' : TauCeti.erealCompositeObj f r z₀ ≠ ⊤ :=
    mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).1 hz₀
  have htop : TauCeti.erealCompositeObj f r (compMinimizer f r) ≠ ⊤ :=
    ne_top_of_le_ne_top hz₀' hle
  exact (TauCeti.erealCompositeObj_eq_top_iff (f := f)).not.1 htop

/-- First-order subdifferential optimality `-gradf (compMinimizer f r) ∈ ∂r (compMinimizer f r)`. -/
theorem neg_grad_compMinimizer_mem_subdifferential [CompleteSpace H] {μ L : ℝ} {f : H → ℝ}
    {gradf : H → H} {r : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf)
    (hr : InGamma0 r) :
    -gradf (compMinimizer f r) ∈
      TauCeti.subdifferential (innerₗ H) r (compMinimizer f r) :=
  (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le (isProper_of_inGamma0 hr)
    hr.convex_epigraph hf.convexOn hf.hasLipschitzGrad.hasFDerivAt (compMinimizer f r)).2
    (compMinimizer_isMin hf hr)

/-- Quadratic growth at the composite minimizer:
`(μ / 2) * ‖u - compMinimizer f r‖ ^ 2 ≤ TauCeti.compositeObj f r u - compMinVal f r`. -/
theorem half_mul_norm_sub_compMinimizer_sq_le [CompleteSpace H] {μ L : ℝ} {f : H → ℝ}
    {gradf : H → H} {r : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf)
    (hr : InGamma0 r) {u : H} (hu : r u ≠ ⊤) :
    (μ / 2) * ‖u - compMinimizer f r‖ ^ 2 ≤ TauCeti.compositeObj f r u - compMinVal f r := by
  set xStar := compMinimizer f r
  have hsub_r : (r xStar).toReal + ⟪u - xStar, -gradf xStar⟫_ℝ ≤ (r u).toReal :=
    TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
      (neg_grad_compMinimizer_mem_subdifferential hf hr) hu
  rw [inner_neg_right] at hsub_r
  have hf_sc := hf.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt
    (hf.hasLipschitzGrad.hasFDerivAt xStar) u
  have hcomm : ⟪u - xStar, gradf xStar⟫_ℝ = ⟪gradf xStar, u - xStar⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at hsub_r
  simp only [compMinVal_def, TauCeti.compositeObj_def]
  linarith

/-- Minimizer optimality in real-valued form on `{u | r u ≠ ⊤}`. -/
theorem compMinVal_le_compositeObj [CompleteSpace H] {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    {r : H → EReal} (hf : IsSmoothStronglyConvex μ L f gradf) (hr : InGamma0 r) {u : H}
    (hu : r u ≠ ⊤) :
    compMinVal f r ≤ TauCeti.compositeObj f r u := by
  have hgrowth := half_mul_norm_sub_compMinimizer_sq_le hf hr hu
  have hnn : 0 ≤ (μ / 2) * ‖u - compMinimizer f r‖ ^ 2 :=
    mul_nonneg (div_nonneg hf.pos_mu.le two_pos.le) (sq_nonneg _)
  linarith

/-- **Lemma 1 (Minimizer vs. gradient drift, `lem:grad_vs_dist`)**: when two smooth strongly
convex objectives `f₁, f₂` share the same regularizer `r`, their composite minimizers `x₁, x₂`
satisfy `μ₁ * ‖x₁ - x₂‖ ≤ ‖gradf₁ x₂ - gradf₂ x₂‖`. -/
theorem mul_norm_compMinimizer_sub_le [CompleteSpace H] {μ₁ L₁ μ₂ L₂ : ℝ} {f₁ f₂ : H → ℝ}
    {gradf₁ gradf₂ : H → H} {r : H → EReal}
    (hf₁ : IsSmoothStronglyConvex μ₁ L₁ f₁ gradf₁)
    (hf₂ : IsSmoothStronglyConvex μ₂ L₂ f₂ gradf₂) (hr : InGamma0 r) :
    μ₁ * ‖compMinimizer f₁ r - compMinimizer f₂ r‖ ≤
      ‖gradf₁ (compMinimizer f₂ r) - gradf₂ (compMinimizer f₂ r)‖ := by
  set x₁ := compMinimizer f₁ r
  set x₂ := compMinimizer f₂ r
  have hx₁_top : r x₁ ≠ ⊤ := regularizer_compMinimizer_ne_top hf₁ hr
  have hx₂_top : r x₂ ≠ ⊤ := regularizer_compMinimizer_ne_top hf₂ hr
  have h₁ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (neg_grad_compMinimizer_mem_subdifferential hf₁ hr) hx₂_top
  have h₂ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (neg_grad_compMinimizer_mem_subdifferential hf₂ hr) hx₁_top
  rw [innerₗ_apply_apply, inner_neg_right] at h₁ h₂
  have hmon : μ₁ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradf₁ x₁ - gradf₁ x₂, x₁ - x₂⟫_ℝ :=
    TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf₁.strongConvexOn
      hf₁.hasLipschitzGrad.hasFDerivAt x₁ x₂
  have hdiff_in : ⟪gradf₁ x₁ - gradf₂ x₂, x₁ - x₂⟫_ℝ ≤ 0 := by
    have h₁' : (r x₁).toReal - (r x₂).toReal ≤ ⟪x₂ - x₁, gradf₁ x₁⟫_ℝ := by linarith
    have h₂' : (r x₂).toReal - (r x₁).toReal ≤ ⟪x₁ - x₂, gradf₂ x₂⟫_ℝ := by linarith
    have hneg : ⟪x₂ - x₁, gradf₁ x₁⟫_ℝ = -⟪x₁ - x₂, gradf₁ x₁⟫_ℝ := by
      rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_left]
    rw [hneg] at h₁'
    rw [inner_sub_left]
    linarith [real_inner_comm (x₁ - x₂) (gradf₁ x₁), real_inner_comm (x₁ - x₂) (gradf₂ x₂)]
  have hsq : μ₁ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradf₂ x₂ - gradf₁ x₂, x₁ - x₂⟫_ℝ := by
    have heq : ⟪gradf₁ x₁ - gradf₁ x₂, x₁ - x₂⟫_ℝ =
        ⟪gradf₁ x₁ - gradf₂ x₂, x₁ - x₂⟫_ℝ + ⟪gradf₂ x₂ - gradf₁ x₂, x₁ - x₂⟫_ℝ := by
      rw [← inner_add_left]
      congr 1
      abel
    linarith
  have hcs : ⟪gradf₂ x₂ - gradf₁ x₂, x₁ - x₂⟫_ℝ ≤ ‖gradf₁ x₂ - gradf₂ x₂‖ * ‖x₁ - x₂‖ := by
    calc ⟪gradf₂ x₂ - gradf₁ x₂, x₁ - x₂⟫_ℝ
        ≤ ‖gradf₂ x₂ - gradf₁ x₂‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
      _ = ‖gradf₁ x₂ - gradf₂ x₂‖ * ‖x₁ - x₂‖ := by rw [norm_sub_rev]
  by_cases hzero : ‖x₁ - x₂‖ = 0
  · rw [hzero, mul_zero]
    exact norm_nonneg _
  · have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq.trans hcs) hpos

end CompMinTheory

/-! ### Decision-Dependent Equilibrium Map, Lemma 12 (`lem:eqpoint`), and Lemma 13
(`lem:funcgap`) -/

section EqMapDefs

variable {H : Type*} [Zero H]

/-- Decoupled best-response map `S(x) = argmin_u (f x u + r u)` for a decision-dependent family
`{f_x}`. -/
def eqMap (f : H → H → ℝ) (r : H → EReal) (x : H) : H :=
  compMinimizer (f x) r

/-- Unfolding formula for `eqMap`. -/
theorem eqMap_def (f : H → H → ℝ) (r : H → EReal) (x : H) :
    eqMap f r x = compMinimizer (f x) r := rfl

/-- Canonical equilibrium point of a decision-dependent family `f`, defined as a fixed point of
`eqMap f r` (returning `0` if none exists). -/
def eqPoint (f : H → H → ℝ) (r : H → EReal) : H := by
  classical
  exact if h : ∃ xBar : H, eqMap f r xBar = xBar then h.choose else 0

/-- Defining `dite` formula for `eqPoint`. -/
theorem eqPoint_def (f : H → H → ℝ) (r : H → EReal) :
    eqPoint f r = @dite H (∃ xBar : H, eqMap f r xBar = xBar) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

end EqMapDefs

section EqMapTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lipschitz property of `eqMap`: if `f_x` is `μ`-strongly convex and `L`-smooth for each `x`,
`r` is a regularizer, and `‖gradf x u - gradf y u‖ ≤ γ * ‖x - y‖`, then `eqMap f r` is
`(γ / μ)`-Lipschitz. -/
theorem norm_eqMap_sub_le {μ L γ : ℝ} {f : H → H → ℝ} {gradf : H → H → H} {r : H → EReal}
    (hf : ∀ x, IsSmoothStronglyConvex μ L (f x) (gradf x)) (hr : InGamma0 r)
    (hγ : ∀ x y u, ‖gradf x u - gradf y u‖ ≤ γ * ‖x - y‖) (x y : H) :
    ‖eqMap f r x - eqMap f r y‖ ≤ (γ / μ) * ‖x - y‖ := by
  have h1 := mul_norm_compMinimizer_sub_le (hf x) (hf y) hr
  have h2 := h1.trans (hγ x y (compMinimizer (f y) r))
  have hμ := (hf x).pos_mu
  rw [eqMap_def, eqMap_def]
  calc ‖compMinimizer (f x) r - compMinimizer (f y) r‖
      = (μ * ‖compMinimizer (f x) r - compMinimizer (f y) r‖) / μ := by
          field_simp [hμ.ne']
    _ ≤ (γ * ‖x - y‖) / μ := div_le_div_of_nonneg_right h2 hμ.le
    _ = (γ / μ) * ‖x - y‖ := by ring

/-- **Lemma 12 (Existence of equilibrium, `lem:eqpoint`)**: under `0 ≤ γ < μ`, `eqMap f r` is a
`(γ / μ)`-contraction on `H`. -/
theorem eqMap_contractingWith {μ L γ : ℝ} {f : H → H → ℝ} {gradf : H → H → H}
    {r : H → EReal} (hf : ∀ x, IsSmoothStronglyConvex μ L (f x) (gradf x))
    (hr : InGamma0 r) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ x y u, ‖gradf x u - gradf y u‖ ≤ γ * ‖x - y‖) :
    ContractingWith (Real.toNNReal (γ / μ)) (eqMap f r) := by
  have hμ : 0 < μ := (hf 0).pos_mu
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · have hlt : γ / μ < 1 := (div_lt_one hμ).2 hγμ
    exact_mod_cast (Real.coe_toNNReal (γ / μ) (div_nonneg hγ0 hμ.le)).symm ▸ hlt
  · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hγ0 hμ.le)]
    exact norm_eqMap_sub_le hf hr hγ x y

/-- Uniqueness, fixed-point property, and linear convergence of repeated minimization
`y_{k+1} = eqMap f r y_k` to `eqPoint f r` (**Lemma 12 / `lem:eqpoint`**). -/
theorem eqPoint_spec {μ L γ : ℝ} {f : H → H → ℝ} {gradf : H → H → H} {r : H → EReal}
    (hf : ∀ x, IsSmoothStronglyConvex μ L (f x) (gradf x)) (hr : InGamma0 r)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ x y u, ‖gradf x u - gradf y u‖ ≤ γ * ‖x - y‖) :
    Function.IsFixedPt (eqMap f r) (eqPoint f r) ∧
      (∀ y, Function.IsFixedPt (eqMap f r) y → y = eqPoint f r) ∧
      (∀ y₀ : H, Tendsto (fun k ↦ (eqMap f r)^[k] y₀) atTop (𝓝 (eqPoint f r))) ∧
      (∀ y₀ : H, ∀ k : ℕ,
        ‖(eqMap f r)^[k] y₀ - eqPoint f r‖ ≤
          ‖y₀ - eqMap f r y₀‖ * (γ / μ) ^ k / (1 - γ / μ)) := by
  classical
  have hμ : 0 < μ := (hf 0).pos_mu
  have hc := eqMap_contractingWith hf hr hγ0 hγμ hγ
  have hex : ∃ xBar : H, eqMap f r xBar = xBar :=
    ⟨hc.fixedPoint (eqMap f r), hc.fixedPoint_isFixedPt⟩
  have hfix : eqMap f r (eqPoint f r) = eqPoint f r := by
    simp only [eqPoint_def, hex, ↓reduceDIte]
    exact hex.choose_spec
  have huniq : ∀ y, Function.IsFixedPt (eqMap f r) y → y = eqPoint f r := fun y hy ↦
    (hc.fixedPoint_unique hy).trans (hc.fixedPoint_unique hfix).symm
  have heq_fp : eqPoint f r = hc.fixedPoint (eqMap f r) := hc.fixedPoint_unique hfix
  refine ⟨hfix, huniq, fun y₀ ↦ ?_, fun y₀ k ↦ ?_⟩
  · simpa only [heq_fp] using hc.tendsto_iterate_fixedPoint y₀
  · have hdist := hc.apriori_dist_iterate_fixedPoint_le y₀ k
    rw [← heq_fp, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hγ0 hμ.le)] at hdist
    exact hdist

/-- `eqPoint f r` equals `compMinimizer (f (eqPoint f r)) r`. -/
theorem eqPoint_eq_compMinimizer {μ L γ : ℝ} {f : H → H → ℝ} {gradf : H → H → H}
    {r : H → EReal} (hf : ∀ x, IsSmoothStronglyConvex μ L (f x) (gradf x))
    (hr : InGamma0 r) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ x y u, ‖gradf x u - gradf y u‖ ≤ γ * ‖x - y‖) :
    eqPoint f r = compMinimizer (f (eqPoint f r)) r :=
  ((eqPoint_spec hf hr hγ0 hγμ hγ).1).symm

end EqMapTheory

section GradDriftSection

variable {H : Type*} [NormedAddCommGroup H]

/-- Temporal gradient drift `Ḡ_{i,t} = sup_{u,x} ‖gradf i x u - gradf t x u‖` in `ℝ`.
Use together with `IsGradDriftBdd` so `iSup` is never evaluated on an unbounded set. -/
def gradDrift (gradf : ℕ → H → H → H) (i t : ℕ) : ℝ :=
  ⨆ p : H × H, ‖gradf i p.1 p.2 - gradf t p.1 p.2‖

/-- Boundedness condition ensuring the supremum defining `gradDrift` is finite. -/
def IsGradDriftBdd (gradf : ℕ → H → H → H) (i t : ℕ) : Prop :=
  BddAbove (Set.range fun p : H × H ↦ ‖gradf i p.1 p.2 - gradf t p.1 p.2‖)

/-- Unfolding identity for `gradDrift`. -/
theorem gradDrift_def (gradf : ℕ → H → H → H) (i t : ℕ) :
    gradDrift gradf i t = ⨆ p : H × H, ‖gradf i p.1 p.2 - gradf t p.1 p.2‖ := rfl

/-- At equal times `i = t`, `IsGradDriftBdd` always holds. -/
theorem isGradDriftBdd_self (gradf : ℕ → H → H → H) (t : ℕ) :
    IsGradDriftBdd gradf t t :=
  ⟨0, by rintro _ ⟨p, rfl⟩; simp⟩

/-- At equal times `i = t`, `gradDrift gradf t t = 0`. -/
@[simp, grind =]
theorem gradDrift_self (gradf : ℕ → H → H → H) (t : ℕ) :
    gradDrift gradf t t = 0 := by
  simp [gradDrift_def]

/-- Symmetry `gradDrift gradf i t = gradDrift gradf t i`. -/
theorem gradDrift_comm (gradf : ℕ → H → H → H) (i t : ℕ) :
    gradDrift gradf i t = gradDrift gradf t i := by
  simp only [gradDrift_def, norm_sub_rev]

/-- `IsGradDriftBdd` is symmetric in `i` and `t`. -/
theorem isGradDriftBdd_comm (gradf : ℕ → H → H → H) (i t : ℕ) :
    IsGradDriftBdd gradf i t ↔ IsGradDriftBdd gradf t i := by
  simp only [IsGradDriftBdd, norm_sub_rev]

/-- Nonnegativity of `gradDrift gradf i t`. -/
theorem gradDrift_nonneg (gradf : ℕ → H → H → H) (i t : ℕ) : 0 ≤ gradDrift gradf i t := by
  by_cases hbdd : IsGradDriftBdd gradf i t
  · exact (norm_nonneg _).trans (le_ciSup hbdd (0, 0))
  · rw [gradDrift_def, Real.iSup_of_not_bddAbove hbdd]

/-- Pointwise gradient difference bound `‖gradf i x u - gradf t x u‖ ≤ gradDrift gradf i t`. -/
theorem norm_grad_sub_le_gradDrift {gradf : ℕ → H → H → H} {i t : ℕ}
    (hbdd : IsGradDriftBdd gradf i t) (x u : H) :
    ‖gradf i x u - gradf t x u‖ ≤ gradDrift gradf i t :=
  le_ciSup hbdd (x, u)

/-- **Lemma 13 (Function gap variation, `lem:funcgap`)**:
`|(f i x u - f i x v) - (f t y u - f t y v)| ≤ (gradDrift gradf i t + γ * ‖x - y‖) * ‖u - v‖`. -/
theorem abs_sub_sub_sub_le_gradDrift [InnerProductSpace ℝ H] {γ : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H}
    (hderiv : ∀ k z u, HasFDerivAt (f k z) (innerSL ℝ (gradf k z u)) u)
    (hγ : ∀ t x y u, ‖gradf t x u - gradf t y u‖ ≤ γ * ‖x - y‖)
    {i t : ℕ} (hbdd : IsGradDriftBdd gradf i t) (x y u v : H) :
    |(f i x u - f i x v) - (f t y u - f t y v)| ≤
      (gradDrift gradf i t + γ * ‖x - y‖) * ‖u - v‖ := by
  let path : ℝ → H := fun τ ↦ v + τ • (u - v)
  let φ : ℝ → ℝ := fun τ ↦ f i x (path τ) - f t y (path τ)
  let φ' : ℝ → ℝ := fun τ ↦ ⟪gradf i x (path τ) - gradf t y (path τ), u - v⟫_ℝ
  have hpath : ∀ τ : ℝ, HasDerivAt path (u - v) τ := fun τ ↦
    ((hasDerivAt_id τ).smul_const (u - v)).congr_deriv (one_smul ℝ (u - v)) |>.const_add v
  have hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' τ) (Icc (0 : ℝ) 1) τ := fun τ _ ↦ by
    have hd1 := (hderiv i x (path τ)).comp_hasDerivAt τ (hpath τ)
    have hd2 := (hderiv t y (path τ)).comp_hasDerivAt τ (hpath τ)
    exact ((hd1.sub hd2).congr_deriv (by
      simp only [φ', innerSL_apply_apply, inner_sub_left])).hasDerivWithinAt
  have hbd : ∀ τ ∈ Ico (0 : ℝ) 1, ‖φ' τ‖ ≤ (gradDrift gradf i t + γ * ‖x - y‖) * ‖u - v‖ := by
    intro τ _
    have hcs : ‖φ' τ‖ ≤ ‖gradf i x (path τ) - gradf t y (path τ)‖ * ‖u - v‖ := by
      simpa only [φ', Real.norm_eq_abs] using
        abs_real_inner_le_norm (gradf i x (path τ) - gradf t y (path τ)) (u - v)
    have htri : ‖gradf i x (path τ) - gradf t y (path τ)‖ ≤ gradDrift gradf i t + γ * ‖x - y‖ := by
      have hsub : gradf i x (path τ) - gradf t y (path τ) =
          (gradf i x (path τ) - gradf t x (path τ)) +
            (gradf t x (path τ) - gradf t y (path τ)) := by
        abel
      calc ‖gradf i x (path τ) - gradf t y (path τ)‖
          ≤ ‖gradf i x (path τ) - gradf t x (path τ)‖ +
              ‖gradf t x (path τ) - gradf t y (path τ)‖ := by rw [hsub]; exact norm_add_le _ _
        _ ≤ gradDrift gradf i t + γ * ‖x - y‖ :=
            add_le_add (norm_grad_sub_le_gradDrift hbdd x (path τ)) (hγ t x y (path τ))
    exact hcs.trans (mul_le_mul_of_nonneg_right htri (norm_nonneg _))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hφ hbd
  have hφ1 : φ 1 = f i x u - f t y u := by simp [φ, path]
  have hφ0 : φ 0 = f i x v - f t y v := by simp [φ, path]
  rw [hφ1, hφ0, Real.norm_eq_abs] at hmvt
  simpa only [show (f i x u - f t y u) - (f i x v - f t y v) =
    (f i x u - f i x v) - (f t y u - f t y v) by ring] using hmvt

/-- Same-time special case of Lemma 13 (`i = t`), requiring no boundedness hypothesis. -/
theorem abs_sub_sub_sub_le_self [InnerProductSpace ℝ H] {γ : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H}
    (hderiv : ∀ k z u, HasFDerivAt (f k z) (innerSL ℝ (gradf k z u)) u)
    (hγ : ∀ t x y u, ‖gradf t x u - gradf t y u‖ ≤ γ * ‖x - y‖)
    (t : ℕ) (x y u v : H) :
    |(f t x u - f t x v) - (f t y u - f t y v)| ≤ (γ * ‖x - y‖) * ‖u - v‖ := by
  simpa only [gradDrift_self, zero_add] using
    abs_sub_sub_sub_le_gradDrift hderiv hγ (isGradDriftBdd_self gradf t) x y u v

end GradDriftSection

end DeterministicSetup

/-! ### Algorithms 1–4 and One-Step Improvement (Lemmas 2, 14, 23, 24) -/

section AlgorithmsAndOneStep

section AlgDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A trajectory `(x, g)` generated by Online Proximal Stochastic Gradient (Algorithm 1 / `alg:sgd`
or Decision-Dependent PSG / Algorithm 3 / `alg:decsgd`) with step sizes `η : ℕ → ℝ` and
regularizers `r : ℕ → H → EReal`. -/
def IsPSGRun (r : ℕ → H → EReal) (η : ℕ → ℝ) (g x : ℕ → H) : Prop :=
  ∀ t, 0 < η t ∧ x (t + 1) =
    TauCeti.proximalMap (r t) (Real.toNNReal (η t)) (x t - η t • g t)

/-- Unfolding identity for `IsPSGRun`. -/
theorem isPSGRun_def (r : ℕ → H → EReal) (η : ℕ → ℝ) (g x : ℕ → H) :
    IsPSGRun r η g x =
      ∀ t, 0 < η t ∧ x (t + 1) =
        TauCeti.proximalMap (r t) (Real.toNNReal (η t)) (x t - η t • g t) :=
  rfl

/-- Logical characterization of `IsPSGRun`. -/
@[simp, grind =]
theorem isPSGRun_iff {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H} :
    IsPSGRun r η g x ↔
      ∀ t, 0 < η t ∧ x (t + 1) =
        TauCeti.proximalMap (r t) (Real.toNNReal (η t)) (x t - η t • g t) :=
  Iff.rfl

namespace IsPSGRun

/-- Positivity of the step size `η t` along a PSG trajectory. -/
theorem pos_step {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H}
    (hrun : IsPSGRun r η g x) (t : ℕ) : 0 < η t :=
  (hrun t).1

/-- Proximal step identity `x (t + 1) = prox_{η_t r_t}(x_t - η_t g_t)`. -/
theorem eq_proximalMap {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H}
    (hrun : IsPSGRun r η g x) (t : ℕ) :
    x (t + 1) = TauCeti.proximalMap (r t) (Real.toNNReal (η t)) (x t - η t • g t) :=
  (hrun t).2

/-- Every updated iterate `x (t + 1)` lies in the effective domain of `r t`. -/
theorem r_succ_ne_top [CompleteSpace H]
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H}
    (hrun : IsPSGRun r η g x) {t : ℕ} (hr : InGamma0 (r t)) :
    r t (x (t + 1)) ≠ ⊤ := by
  rw [hrun.eq_proximalMap t]
  exact TauCeti.apply_proximalMap_ne_top (isProper_of_inGamma0 hr) hr.convex_epigraph
    hr.lowerSemicontinuous (Real.toNNReal_pos.2 (hrun.pos_step t)) (x t - η t • g t)

end IsPSGRun

/-- Averaged Online / Decision-Dependent Proximal Stochastic Gradient (Algorithm 2 / `alg:sgdavg`
and Algorithm 4 / `alg:decsgdavg`), where `μHat = μ - 2γ` and `γ = 0` recovers Algorithm 2. -/
def IsAvgPSGRun (μHat μ : ℝ) (r : ℕ → H → EReal) (η : ℕ → ℝ) (g x xhat : ℕ → H) : Prop :=
  IsPSGRun r η g x ∧ xhat 0 = x 0 ∧
    ∀ t, xhat (t + 1) =
      (1 - μHat * η t / (2 - μ * η t)) • xhat t +
        (μHat * η t / (2 - μ * η t)) • x (t + 1)

/-- Unfolding identity for `IsAvgPSGRun`. -/
theorem isAvgPSGRun_def (μHat μ : ℝ) (r : ℕ → H → EReal) (η : ℕ → ℝ) (g x xhat : ℕ → H) :
    IsAvgPSGRun μHat μ r η g x xhat =
      (IsPSGRun r η g x ∧ xhat 0 = x 0 ∧
        ∀ t, xhat (t + 1) =
          (1 - μHat * η t / (2 - μ * η t)) • xhat t +
            (μHat * η t / (2 - μ * η t)) • x (t + 1)) :=
  rfl

/-- Logical characterization of `IsAvgPSGRun`. -/
@[simp, grind =]
theorem isAvgPSGRun_iff {μHat μ : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x xhat : ℕ → H} :
    IsAvgPSGRun μHat μ r η g x xhat ↔
      IsPSGRun r η g x ∧ xhat 0 = x 0 ∧
        ∀ t, xhat (t + 1) =
          (1 - μHat * η t / (2 - μ * η t)) • xhat t +
            (μHat * η t / (2 - μ * η t)) • x (t + 1) :=
  Iff.rfl

namespace IsAvgPSGRun

/-- Underlying PSG trajectory of an averaged PSG run. -/
theorem isPSGRun {μHat μ : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x xhat : ℕ → H}
    (h : IsAvgPSGRun μHat μ r η g x xhat) : IsPSGRun r η g x :=
  h.1

/-- Initial condition `xhat 0 = x 0`. -/
theorem xhat_zero {μHat μ : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x xhat : ℕ → H}
    (h : IsAvgPSGRun μHat μ r η g x xhat) : xhat 0 = x 0 :=
  h.2.1

/-- Averaging update at step `t`. -/
theorem xhat_succ {μHat μ : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x xhat : ℕ → H}
    (h : IsAvgPSGRun μHat μ r η g x xhat) (t : ℕ) :
    xhat (t + 1) =
      (1 - μHat * η t / (2 - μ * η t)) • xhat t +
        (μHat * η t / (2 - μ * η t)) • x (t + 1) :=
  h.2.2 t

end IsAvgPSGRun

end AlgDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-step proximal improvement (Lemmas 2 & 23 / `lem:onestep0`, `lem:onestep1`)** at a single
proximal gradient step `x' = prox_{η r}(x_cur - η g_cur)` with `η < 1 / L` and reference
point `x` in the effective domain of `r`. -/
theorem one_step_improvement_at {μ L η : ℝ} {f : H → ℝ} {gradf : H → H} {r : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hr : InGamma0 r)
    (hη_pos : 0 < η) (hη_lt : η < 1 / L)
    {x_cur x' g_cur z_cur x : H}
    (hx' : x' = TauCeti.proximalMap r (Real.toNNReal η) (x_cur - η • g_cur))
    (hz : z_cur = gradf x_cur - g_cur) (hx_dom : r x ≠ ⊤) :
    2 * η * (TauCeti.compositeObj f r x' - TauCeti.compositeObj f r x) ≤
      (1 - μ * η) * ‖x_cur - x‖ ^ 2 - ‖x' - x‖ ^ 2 +
        2 * η * ⟪z_cur, x_cur - x⟫_ℝ + (η ^ 2 / (1 - L * η)) * ‖z_cur‖ ^ 2 := by
  have hτ_pos : 0 < Real.toNNReal η := Real.toNNReal_pos.2 hη_pos
  have hτ_coe : (Real.toNNReal η : ℝ) = η := Real.coe_toNNReal η hη_pos.le
  have h1L : 0 < 1 - L * η := by
    rw [sub_pos, mul_comm]
    exact (lt_div_iff₀ hf.pos_L).1 hη_lt
  have hprox_sub := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (isProper_of_inGamma0 hr) hr.convex_epigraph hr.lowerSemicontinuous hτ_pos (x_cur - η • g_cur)
  rw [← hx', hτ_coe] at hprox_sub
  have hr_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hprox_sub hx_dom
  rw [innerₗ_apply_apply, inner_smul_right,
    show x_cur - η • g_cur - x' = (x_cur - x') - η • g_cur by abel,
    inner_sub_right, inner_smul_right] at hr_ineq
  have hmul_r : 2 * η * (r x').toReal + 2 * ⟪x - x', x_cur - x'⟫_ℝ -
      2 * η * ⟪x - x', g_cur⟫_ℝ ≤ 2 * η * (r x).toReal := by
    have h1 := mul_le_mul_of_nonneg_left hr_ineq (mul_pos two_pos hη_pos).le
    have hcancel : 2 * η * (η⁻¹ * (⟪x - x', x_cur - x'⟫_ℝ - η * ⟪x - x', g_cur⟫_ℝ)) =
        2 * ⟪x - x', x_cur - x'⟫_ℝ - 2 * η * ⟪x - x', g_cur⟫_ℝ := by
      field_simp [hη_pos.ne']
    linarith [h1, hcancel]
  have hpol : 2 * ⟪x - x', x_cur - x'⟫_ℝ =
      ‖x' - x‖ ^ 2 + ‖x' - x_cur‖ ^ 2 - ‖x_cur - x‖ ^ 2 := by
    have hsq := norm_sub_sq_real (x_cur - x') (x - x')
    have hsub : (x_cur - x') - (x - x') = x_cur - x := by abel
    rw [hsub, real_inner_comm] at hsq
    rw [norm_sub_rev x' x_cur, norm_sub_rev x' x]
    linarith
  have hsmooth := hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x_cur x'
  have hsc := hf.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt
    (hf.hasLipschitzGrad.hasFDerivAt x_cur) x
  have hgrad_in : ⟪gradf x_cur, x' - x_cur⟫_ℝ - ⟪gradf x_cur, x - x_cur⟫_ℝ +
      ⟪x - x', g_cur⟫_ℝ = ⟪z_cur, x' - x_cur⟫_ℝ + ⟪z_cur, x_cur - x⟫_ℝ := by
    have h1 : ⟪gradf x_cur, x' - x_cur⟫_ℝ - ⟪gradf x_cur, x - x_cur⟫_ℝ =
        ⟪gradf x_cur, x' - x⟫_ℝ := by
      rw [← inner_sub_right, show (x' - x_cur) - (x - x_cur) = x' - x by abel]
    have h2 : ⟪x - x', g_cur⟫_ℝ = -⟪g_cur, x' - x⟫_ℝ := by
      rw [real_inner_comm g_cur (x - x'), show x - x' = -(x' - x) by abel, inner_neg_right]
    have h3 : ⟪gradf x_cur, x' - x⟫_ℝ - ⟪g_cur, x' - x⟫_ℝ = ⟪z_cur, x' - x⟫_ℝ := by
      rw [← inner_sub_left, hz]
    have h4 : ⟪z_cur, x' - x⟫_ℝ = ⟪z_cur, x' - x_cur⟫_ℝ + ⟪z_cur, x_cur - x⟫_ℝ := by
      rw [← inner_add_right, show (x' - x_cur) + (x_cur - x) = x' - x by abel]
    linarith [h1, h2, h3, h4]
  have ha_pos : 0 < (1 - L * η) / η := div_pos h1L hη_pos
  have hcsq : 0 ≤ ‖((1 - L * η) / η) • (x' - x_cur) - z_cur‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ha_pos.le, real_inner_smul_left,
    real_inner_comm z_cur (x' - x_cur)] at hcsq
  have hyoung : 2 * η * ⟪z_cur, x' - x_cur⟫_ℝ ≤
      (1 - L * η) * ‖x' - x_cur‖ ^ 2 + (η ^ 2 / (1 - L * η)) * ‖z_cur‖ ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : 2 * ((1 - L * η) / η) * ⟪z_cur, x' - x_cur⟫_ℝ ≤
        (((1 - L * η) / η) * ‖x' - x_cur‖) ^ 2 + ‖z_cur‖ ^ 2) ha_pos.le
    have hlhs : 2 * ((1 - L * η) / η) * ⟪z_cur, x' - x_cur⟫_ℝ / ((1 - L * η) / η) =
        2 * ⟪z_cur, x' - x_cur⟫_ℝ := by
      field_simp [ha_pos.ne']
    have hrhs : ((((1 - L * η) / η) * ‖x' - x_cur‖) ^ 2 + ‖z_cur‖ ^ 2) / ((1 - L * η) / η) =
        ((1 - L * η) / η) * ‖x' - x_cur‖ ^ 2 + (η / (1 - L * η)) * ‖z_cur‖ ^ 2 := by
      field_simp [ha_pos.ne', h1L.ne', hη_pos.ne']
    rw [hlhs, hrhs] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hη_pos.le
    have hlhs' : η * (2 * ⟪z_cur, x' - x_cur⟫_ℝ) = 2 * η * ⟪z_cur, x' - x_cur⟫_ℝ := by ring
    have hrhs' : η * (((1 - L * η) / η) * ‖x' - x_cur‖ ^ 2 + (η / (1 - L * η)) * ‖z_cur‖ ^ 2) =
        (1 - L * η) * ‖x' - x_cur‖ ^ 2 + (η ^ 2 / (1 - L * η)) * ‖z_cur‖ ^ 2 := by
      field_simp [hη_pos.ne', h1L.ne']
    linarith
  have hcombine : 2 * η * (f x' - f x) + 2 * η * ((r x').toReal - (r x).toReal) ≤
      (1 - μ * η) * ‖x_cur - x‖ ^ 2 - ‖x' - x‖ ^ 2 +
        (L * η - 1) * ‖x' - x_cur‖ ^ 2 +
        2 * η * (⟪z_cur, x' - x_cur⟫_ℝ + ⟪z_cur, x_cur - x⟫_ℝ) := by
    have hf_step : f x' - f x ≤
        ⟪gradf x_cur, x' - x_cur⟫_ℝ - ⟪gradf x_cur, x - x_cur⟫_ℝ +
          (L / 2) * ‖x' - x_cur‖ ^ 2 - (μ / 2) * ‖x - x_cur‖ ^ 2 := by
      linarith
    have h2η := mul_le_mul_of_nonneg_left hf_step (mul_pos two_pos hη_pos).le
    rw [norm_sub_rev x x_cur] at h2η
    have hf_mul : 2 * η * (f x' - f x) ≤
        2 * η * (⟪gradf x_cur, x' - x_cur⟫_ℝ - ⟪gradf x_cur, x - x_cur⟫_ℝ) +
          L * η * ‖x' - x_cur‖ ^ 2 - μ * η * ‖x_cur - x‖ ^ 2 := by
      linarith [h2η, show 2 * η * (⟪gradf x_cur, x' - x_cur⟫_ℝ - ⟪gradf x_cur, x - x_cur⟫_ℝ +
          L / 2 * ‖x' - x_cur‖ ^ 2 - μ / 2 * ‖x_cur - x‖ ^ 2) =
        2 * η * (⟪gradf x_cur, x' - x_cur⟫_ℝ - ⟪gradf x_cur, x - x_cur⟫_ℝ) +
          L * η * ‖x' - x_cur‖ ^ 2 - μ * η * ‖x_cur - x‖ ^ 2 by ring]
    have hgrad_mul : 2 * η * (⟪gradf x_cur, x' - x_cur⟫_ℝ - ⟪gradf x_cur, x - x_cur⟫_ℝ) +
        2 * η * ⟪x - x', g_cur⟫_ℝ =
        2 * η * (⟪z_cur, x' - x_cur⟫_ℝ + ⟪z_cur, x_cur - x⟫_ℝ) := by
      linear_combination (2 * η) * hgrad_in
    rw [sub_mul, one_mul, sub_mul, one_mul]
    linarith [hf_mul, hmul_r, hpol, hgrad_mul]
  simp only [TauCeti.compositeObj_def]
  rw [sub_mul, one_mul] at hyoung hcombine ⊢
  linarith [hyoung, hcombine, show 2 * η * (f x' + (r x').toReal - (f x + (r x).toReal)) =
      2 * η * (f x' - f x) + 2 * η * ((r x').toReal - (r x).toReal) by ring,
    show 2 * η * (⟪z_cur, x' - x_cur⟫_ℝ + ⟪z_cur, x_cur - x⟫_ℝ) =
      2 * η * ⟪z_cur, x' - x_cur⟫_ℝ + 2 * η * ⟪z_cur, x_cur - x⟫_ℝ by ring]

/-- **One-step improvement along a PSG trajectory (Lemmas 2 & 23 / `lem:onestep0`,
`lem:onestep1`)**:
for any `t : ℕ` with `η t < 1 / L` and `r t x ≠ ⊤`. -/
theorem IsPSGRun.one_step_improvement {μ L : ℝ} {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {g xSeq z : ℕ → H}
    (hrun : IsPSGRun r η g xSeq) {t : ℕ}
    (hf : IsSmoothStronglyConvex μ L (f t (xSeq t)) (gradf t (xSeq t)))
    (hr : InGamma0 (r t)) (hη : η t < 1 / L)
    (hz : z t = gradf t (xSeq t) (xSeq t) - g t) {x : H} (hx_dom : r t x ≠ ⊤) :
    2 * η t *
        (TauCeti.compositeObj (f t (xSeq t)) (r t) (xSeq (t + 1)) -
          TauCeti.compositeObj (f t (xSeq t)) (r t) x) ≤
      (1 - μ * η t) * ‖xSeq t - x‖ ^ 2 - ‖xSeq (t + 1) - x‖ ^ 2 +
        2 * η t * ⟪z t, xSeq t - x⟫_ℝ + (η t ^ 2 / (1 - L * η t)) * ‖z t‖ ^ 2 :=
  one_step_improvement_at hf hr (hrun.pos_step t) hη (hrun.eq_proximalMap t) hz hx_dom

/-- Minimizer stability with respect to temporal and decision drift when the regularizer `r` is
shared: `(μ - γ) * ‖eqPoint (f i) r - eqPoint (f t) r‖ ≤ gradDrift gradf i t`. -/
theorem mul_norm_eqPoint_sub_le_gradDrift {μ L γ : ℝ} {f : ℕ → H → H → ℝ}
    {gradf : ℕ → H → H → H} {r : H → EReal}
    (hf : ∀ k x, IsSmoothStronglyConvex μ L (f k x) (gradf k x))
    (hr : InGamma0 r) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ k x y u, ‖gradf k x u - gradf k y u‖ ≤ γ * ‖x - y‖)
    {i t : ℕ} (hbdd : IsGradDriftBdd gradf i t) :
    (μ - γ) * ‖eqPoint (f i) r - eqPoint (f t) r‖ ≤ gradDrift gradf i t := by
  set x₁ := eqPoint (f i) r
  set x₂ := eqPoint (f t) r
  have hx₁ : x₁ = compMinimizer (f i x₁) r := eqPoint_eq_compMinimizer (hf i) hr hγ0 hγμ (hγ i)
  have hx₂ : x₂ = compMinimizer (f t x₂) r := eqPoint_eq_compMinimizer (hf t) hr hγ0 hγμ (hγ t)
  have hlem1 := mul_norm_compMinimizer_sub_le (hf i x₁) (hf t x₂) hr
  rw [← hx₁, ← hx₂] at hlem1
  have htri : ‖gradf i x₁ x₂ - gradf t x₂ x₂‖ ≤
      γ * ‖x₁ - x₂‖ + gradDrift gradf i t := by
    have heq : gradf i x₁ x₂ - gradf t x₂ x₂ =
        (gradf i x₁ x₂ - gradf i x₂ x₂) + (gradf i x₂ x₂ - gradf t x₂ x₂) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans
      (add_le_add (hγ i x₁ x₂ x₂) (norm_grad_sub_le_gradDrift hbdd x₂ x₂))
  linarith [hlem1, htri]

/-- **Equilibrium one-step improvement (Lemmas 14 & 24 / `lem:onestep0dec`, `lem:onestep0dec2`)**
along a single decision-dependent PSG step `x_{t+1} = prox_{η_t r_t}(x_t - η_t g_t)` with
`η_t < 1 / L` and `xBar = eqPoint (f t) (r t)`. -/
theorem eq_one_step_improvement_at {μ L γ η : ℝ} {f : H → H → ℝ} {gradf : H → H → H}
    {r : H → EReal}
    (hf : ∀ x, IsSmoothStronglyConvex μ L (f x) (gradf x))
    (hr : InGamma0 r) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ x y u, ‖gradf x u - gradf y u‖ ≤ γ * ‖x - y‖)
    (hη_pos : 0 < η) (hη_lt : η < 1 / L)
    {x_cur x' g_cur z_cur : H}
    (hx' : x' = TauCeti.proximalMap r (Real.toNNReal η) (x_cur - η • g_cur))
    (hz : z_cur = gradf x_cur x_cur - g_cur) :
    let xBar := eqPoint f r
    2 * η * (TauCeti.compositeObj (f xBar) r x' - compMinVal (f xBar) r) ≤
      (1 - (μ - γ) * η) * ‖x_cur - xBar‖ ^ 2 - (1 - γ * η) * ‖x' - xBar‖ ^ 2 +
        2 * η * ⟪z_cur, x_cur - xBar⟫_ℝ + (η ^ 2 / (1 - L * η)) * ‖z_cur‖ ^ 2 := by
  intro xBar
  have hxBar_eq : xBar = compMinimizer (f xBar) r := eqPoint_eq_compMinimizer hf hr hγ0 hγμ hγ
  have hxBar_dom : r xBar ≠ ⊤ := by
    rw [hxBar_eq]
    exact regularizer_compMinimizer_ne_top (hf xBar) hr
  have hx'_dom : r x' ≠ ⊤ := by
    rw [hx']
    exact TauCeti.apply_proximalMap_ne_top (isProper_of_inGamma0 hr) hr.convex_epigraph
      hr.lowerSemicontinuous (Real.toNNReal_pos.2 hη_pos) (x_cur - η • g_cur)
  have h1 := one_step_improvement_at (hf x_cur) hr hη_pos hη_lt hx' hz hxBar_dom
  have hgap := abs_sub_sub_sub_le_self (f := fun (_ : ℕ) ↦ f) (gradf := fun (_ : ℕ) ↦ gradf)
    (fun _ z u ↦ (hf z).hasLipschitzGrad.hasFDerivAt u) (fun _ ↦ hγ) 0 xBar x_cur x' xBar
  have hgap_le : TauCeti.compositeObj (f xBar) r x' - TauCeti.compositeObj (f xBar) r xBar -
      (TauCeti.compositeObj (f x_cur) r x' - TauCeti.compositeObj (f x_cur) r xBar) ≤
      γ * ‖x_cur - xBar‖ * ‖x' - xBar‖ := by
    have hle := (abs_le.1 hgap).2
    rw [norm_sub_rev xBar x_cur] at hle
    simp only [TauCeti.compositeObj_def]
    linarith
  have hyoung : 2 * γ * ‖x_cur - xBar‖ * ‖x' - xBar‖ ≤
      γ * ‖x_cur - xBar‖ ^ 2 + γ * ‖x' - xBar‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x_cur - xBar‖ - ‖x' - xBar‖), hγ0]
  have hyoung_mul : 2 * η * (γ * ‖x_cur - xBar‖ * ‖x' - xBar‖) ≤
      γ * η * ‖x_cur - xBar‖ ^ 2 + γ * η * ‖x' - xBar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hyoung hη_pos.le
    linarith
  have hgap_mul := mul_le_mul_of_nonneg_left hgap_le (mul_pos two_pos hη_pos).le
  have hmin : TauCeti.compositeObj (f xBar) r xBar = compMinVal (f xBar) r := by
    rw [compMinVal_def, ← hxBar_eq]
  rw [← hmin]
  linarith

/-- **Equilibrium one-step improvement along a PSG trajectory (Lemmas 14 & 24 / `lem:onestep0dec`,
`lem:onestep0dec2`)**. -/
theorem IsPSGRun.eq_one_step_improvement {μ L γ : ℝ} {f : ℕ → H → H → ℝ}
    {gradf : ℕ → H → H → H} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g xSeq z : ℕ → H}
    (hrun : IsPSGRun r η g xSeq) {t : ℕ}
    (hf : ∀ x, IsSmoothStronglyConvex μ L (f t x) (gradf t x))
    (hr : InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ x y u, ‖gradf t x u - gradf t y u‖ ≤ γ * ‖x - y‖)
    (hη : η t < 1 / L) (hz : z t = gradf t (xSeq t) (xSeq t) - g t) :
    let xBar := eqPoint (f t) (r t)
    2 * η t * (TauCeti.compositeObj (f t xBar) (r t) (xSeq (t + 1)) -
        compMinVal (f t xBar) (r t)) ≤
      (1 - (μ - γ) * η t) * ‖xSeq t - xBar‖ ^ 2 - (1 - γ * η t) * ‖xSeq (t + 1) - xBar‖ ^ 2 +
        2 * η t * ⟪z t, xSeq t - xBar⟫_ℝ + (η t ^ 2 / (1 - L * η t)) * ‖z t‖ ^ 2 :=
  eq_one_step_improvement_at hf hr hγ0 hγμ hγ (hrun.pos_step t) hη (hrun.eq_proximalMap t) hz

end AlgorithmsAndOneStep

/-! ### Stochastic Framework and Assumptions 1–11 -/

section StochasticAssumptions

section StochFramework

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Stochastic framework (Assumptions 1 & 7 / `assmp:stochfram`, `assmp:stochframdec`)**:
filtration `ℱ` has trivial initial `σ`-algebra `ℱ 0 = ⊥`, `x_t` and `xBar_t` are `ℱ_t`-measurable,
and the gradient noise `(z_t)` is a martingale-difference sequence with respect to `(ℱ, P)`. -/
def IsStochasticFramework (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (x xBar z : ℕ → Ω → H) : Prop :=
  ℱ 0 = ⊥ ∧ (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
    (∀ t, StronglyMeasurable[ℱ t] (xBar t)) ∧ IsMartingaleDifference z ℱ P

/-- Unfolding identity for `IsStochasticFramework`. -/
theorem isStochasticFramework_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (x xBar z : ℕ → Ω → H) :
    IsStochasticFramework P ℱ x xBar z =
      (ℱ 0 = ⊥ ∧ (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
        (∀ t, StronglyMeasurable[ℱ t] (xBar t)) ∧ IsMartingaleDifference z ℱ P) :=
  rfl

/-- Logical characterization of `IsStochasticFramework`. -/
@[simp, grind =]
theorem isStochasticFramework_iff {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {x xBar z : ℕ → Ω → H} :
    IsStochasticFramework P ℱ x xBar z ↔
      ℱ 0 = ⊥ ∧ (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
        (∀ t, StronglyMeasurable[ℱ t] (xBar t)) ∧ IsMartingaleDifference z ℱ P :=
  Iff.rfl

namespace IsStochasticFramework

/-- Initial `σ`-algebra `ℱ 0 = ⊥`. -/
theorem filtration_zero {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {x xBar z : ℕ → Ω → H}
    (h : IsStochasticFramework P ℱ x xBar z) : ℱ 0 = ⊥ := h.1

/-- `x t` is strongly `ℱ t`-measurable. -/
theorem stronglyMeasurable_x {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {x xBar z : ℕ → Ω → H}
    (h : IsStochasticFramework P ℱ x xBar z) (t : ℕ) : StronglyMeasurable[ℱ t] (x t) := h.2.1 t

/-- `xBar t` is strongly `ℱ t`-measurable. -/
theorem stronglyMeasurable_xBar {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {x xBar z : ℕ → Ω → H}
    (h : IsStochasticFramework P ℱ x xBar z) (t : ℕ) : StronglyMeasurable[ℱ t] (xBar t) :=
  h.2.2.1 t

/-- `z` is a martingale-difference sequence for `(ℱ, P)`. -/
theorem isMartingaleDifference {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {x xBar z : ℕ → Ω → H}
    (h : IsStochasticFramework P ℱ x xBar z) : IsMartingaleDifference z ℱ P := h.2.2.2

/-- `x t - xBar t` is strongly `ℱ t`-measurable. -/
theorem stronglyMeasurable_sub {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {x xBar z : ℕ → Ω → H}
    (h : IsStochasticFramework P ℱ x xBar z) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ x t ω - xBar t ω) :=
  (h.stronglyMeasurable_x t).sub (h.stronglyMeasurable_xBar t)

/-- `x t - xBar t` is `P`-a.e. strongly measurable with respect to the ambient `σ`-algebra `mΩ`. -/
theorem aeStronglyMeasurable_sub {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {x xBar z : ℕ → Ω → H}
    (h : IsStochasticFramework P ℱ x xBar z) (t : ℕ) :
    AEStronglyMeasurable (fun ω ↦ x t ω - xBar t ω) P :=
  ((h.stronglyMeasurable_sub t).mono (ℱ.le t)).aestronglyMeasurable

/-- At time `t = 0`, `x 0 - xBar 0` is deterministic (`P`-almost surely constant), hence in `L²`. -/
theorem memLp_two_sub_zero {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {x xBar z : ℕ → Ω → H} (h : IsStochasticFramework P ℱ x xBar z) :
    MemLp (fun ω ↦ x 0 ω - xBar 0 ω) 2 P := by
  have hx0 := h.stronglyMeasurable_x 0
  have hb0 := h.stronglyMeasurable_xBar 0
  rw [h.filtration_zero] at hx0 hb0
  obtain ⟨c₁, hc₁⟩ := stronglyMeasurable_bot_iff.1 hx0
  obtain ⟨c₂, hc₂⟩ := stronglyMeasurable_bot_iff.1 hb0
  have hconst : (fun ω ↦ x 0 ω - xBar 0 ω) = fun _ ↦ c₁ - c₂ := by
    ext ω
    simp [hc₁, hc₂]
  rw [hconst]
  exact memLp_const (c₁ - c₂)

end IsStochasticFramework

end StochFramework

section FutSigma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [MeasurableSpace H]

/-- Enlarged `σ`-algebra `ℱ_{i,t} = σ(ℱ_i, xBar_t)` used for function-gap high-probability
assumptions (Section 4.2 & 5.3). -/
@[instance_reducible]
def futSigma (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ)
    (xBar : ℕ → Ω → H) (i t : ℕ) : MeasurableSpace Ω :=
  ℱ i ⊔ MeasurableSpace.comap (xBar t) inferInstance

/-- Unfolding identity for `futSigma`. -/
theorem futSigma_def (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ)
    (xBar : ℕ → Ω → H) (i t : ℕ) :
    futSigma mΩ ℱ xBar i t = ℱ i ⊔ MeasurableSpace.comap (xBar t) inferInstance :=
  rfl

/-- `futSigma mΩ ℱ xBar i t` is a sub-`σ`-algebra of `mΩ` whenever `xBar t` is
`mΩ`-measurable. -/
theorem futSigma_le {ℱ : Filtration ℕ mΩ} {xBar : ℕ → Ω → H} {i t : ℕ}
    (hxBar : Measurable (xBar t)) :
    futSigma mΩ ℱ xBar i t ≤ mΩ :=
  sup_le (ℱ.le i) hxBar.comap_le

/-- `futSigma mΩ ℱ xBar i t` is monotone in `i` for fixed `t`. -/
theorem futSigma_mono (ℱ : Filtration ℕ mΩ) (xBar : ℕ → Ω → H)
    {i j : ℕ} (hij : i ≤ j) (t : ℕ) :
    futSigma mΩ ℱ xBar i t ≤ futSigma mΩ ℱ xBar j t :=
  sup_le_sup_right (ℱ.mono hij) _

/-- `x_i` is strongly `ℱ_{i,t}`-measurable whenever `x_i` is strongly `ℱ_i`-measurable. -/
theorem stronglyMeasurable_futSigma_left [TopologicalSpace H] {ℱ : Filtration ℕ mΩ}
    {xBar : ℕ → Ω → H} {g : Ω → H} {i t : ℕ} (hg : StronglyMeasurable[ℱ i] g) :
    StronglyMeasurable[futSigma mΩ ℱ xBar i t] g :=
  hg.mono le_sup_left

/-- `xBar_t` is strongly `ℱ_{i,t}`-measurable in separable Borel Hilbert spaces. -/
theorem stronglyMeasurable_xBar_futSigma [TopologicalSpace H]
    [TopologicalSpace.PseudoMetrizableSpace H]
    [BorelSpace H] [SecondCountableTopology H] (ℱ : Filtration ℕ mΩ)
    (xBar : ℕ → Ω → H) (i t : ℕ) :
    StronglyMeasurable[futSigma mΩ ℱ xBar i t] (xBar t) :=
  Measurable.stronglyMeasurable (Measurable.mono (comap_measurable (xBar t)) le_sup_right le_rfl)

end FutSigma

section MomentsAndSubgaussian

variable {H : Type*} [NormedAddCommGroup H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Bounded second moments on drift and noise (Assumptions 2 & 8 / `assump:sec_moment`,
`assump:sec_moment_dec`)**: `0 < ΔBar`, `0 < σ`, and for all `t`, both `‖xBar_t - xBar_{t+1}‖^2`
and `‖z_t‖^2` are integrable with `𝔼[‖xBar_t - xBar_{t+1}‖^2] ≤ ΔBar^2` and
`𝔼[‖z_t‖^2] ≤ σ^2`. -/
def HasBoundedSecondMoments (P : Measure Ω) (xBar z : ℕ → Ω → H) (ΔBar σ : ℝ) : Prop :=
  0 < ΔBar ∧ 0 < σ ∧
    ∀ t, Integrable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P ∧
      ∫ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ∂P ≤ ΔBar ^ 2 ∧
      Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2

/-- Unfolding identity for `HasBoundedSecondMoments`. -/
theorem hasBoundedSecondMoments_def (P : Measure Ω) (xBar z : ℕ → Ω → H) (ΔBar σ : ℝ) :
    HasBoundedSecondMoments P xBar z ΔBar σ =
      (0 < ΔBar ∧ 0 < σ ∧
        ∀ t, Integrable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P ∧
          ∫ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ∂P ≤ ΔBar ^ 2 ∧
          Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2) :=
  rfl

/-- Logical characterization of `HasBoundedSecondMoments`. -/
@[simp, grind =]
theorem hasBoundedSecondMoments_iff {P : Measure Ω} {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ} :
    HasBoundedSecondMoments P xBar z ΔBar σ ↔
      0 < ΔBar ∧ 0 < σ ∧
        ∀ t, Integrable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P ∧
          ∫ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ∂P ≤ ΔBar ^ 2 ∧
          Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2 :=
  Iff.rfl

namespace HasBoundedSecondMoments

/-- Positivity of `ΔBar`. -/
theorem pos_drift {P : Measure Ω} {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ}
    (h : HasBoundedSecondMoments P xBar z ΔBar σ) : 0 < ΔBar := h.1

/-- Positivity of `σ`. -/
theorem pos_noise {P : Measure Ω} {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ}
    (h : HasBoundedSecondMoments P xBar z ΔBar σ) : 0 < σ := h.2.1

/-- Integrability of `‖xBar t - xBar (t + 1)‖ ^ 2`. -/
theorem integrable_drift_sq {P : Measure Ω} {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ}
    (h : HasBoundedSecondMoments P xBar z ΔBar σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P := (h.2.2 t).1

/-- Second moment bound `𝔼[‖xBar t - xBar (t + 1)‖ ^ 2] ≤ ΔBar ^ 2`. -/
theorem integral_drift_sq_le {P : Measure Ω} {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ}
    (h : HasBoundedSecondMoments P xBar z ΔBar σ) (t : ℕ) :
    ∫ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ∂P ≤ ΔBar ^ 2 := (h.2.2 t).2.1

/-- Integrability of `‖z t‖ ^ 2`. -/
theorem integrable_noise_sq {P : Measure Ω} {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ}
    (h : HasBoundedSecondMoments P xBar z ΔBar σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P := (h.2.2 t).2.2.1

/-- Second moment bound `𝔼[‖z t‖ ^ 2] ≤ σ ^ 2`. -/
theorem integral_noise_sq_le {P : Measure Ω} {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ}
    (h : HasBoundedSecondMoments P xBar z ΔBar σ) (t : ℕ) :
    ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2 := (h.2.2 t).2.2.2

/-- `z t ∈ L²(P)` under `IsStochasticFramework` and `HasBoundedSecondMoments`. -/
theorem memLp_two_noise [NormedSpace ℝ H] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {x xBar z : ℕ → Ω → H} {ΔBar σ : ℝ} (hsf : IsStochasticFramework P ℱ x xBar z)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ) (t : ℕ) :
    MemLp (z t) 2 P :=
  (memLp_two_iff_integrable_sq_norm
    (((hsf.isMartingaleDifference.stronglyMeasurable_succ t).mono
      (ℱ.le (t + 1))).aestronglyMeasurable)).2 (hmom.integrable_noise_sq t)

/-- `xBar t - xBar (t + 1) ∈ L²(P)` under `IsStochasticFramework` and
`HasBoundedSecondMoments`. -/
theorem memLp_two_drift [NormedSpace ℝ H] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {x xBar z : ℕ → Ω → H} {ΔBar σ : ℝ} (hsf : IsStochasticFramework P ℱ x xBar z)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ) (t : ℕ) :
    MemLp (fun ω ↦ xBar t ω - xBar (t + 1) ω) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ xBar t ω - xBar (t + 1) ω) P :=
    (((hsf.stronglyMeasurable_xBar t).mono (ℱ.le t)).sub
      ((hsf.stronglyMeasurable_xBar (t + 1)).mono (ℱ.le (t + 1)))).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 (hmom.integrable_drift_sq t)

end HasBoundedSecondMoments

/-- **Sub-Gaussian drift and norm sub-Gaussian noise (Assumptions 3 & 9 / `assumpt_light`,
`assumpt_light_dec`)**: conditioned on `ℱ_t`, `‖xBar_t - xBar_{t+1}‖^2` is sub-exponential with
parameter `ΔBar^2` and `z_t` is norm sub-Gaussian with parameter `σ / 2`. -/
def HasSubgaussianDriftNoise (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (xBar z : ℕ → Ω → H) (ΔBar σ : ℝ) : Prop :=
  0 < ΔBar ∧ 0 < σ ∧
    (∀ t, ∀ s : ℝ, 0 ≤ s → s ≤ (ΔBar ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * ‖xBar t ω - xBar (t + 1) ω‖ ^ 2)) P ∧
      P[fun ω ↦ Real.exp (s * ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp (s * ΔBar ^ 2)) ∧
    (∀ t, ∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ ‖z t ω‖}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2))

/-- Unfolding identity for `HasSubgaussianDriftNoise`. -/
theorem hasSubgaussianDriftNoise_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (xBar z : ℕ → Ω → H) (ΔBar σ : ℝ) :
    HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ =
      (0 < ΔBar ∧ 0 < σ ∧
        (∀ t, ∀ s : ℝ, 0 ≤ s → s ≤ (ΔBar ^ 2)⁻¹ →
          Integrable (fun ω ↦ Real.exp (s * ‖xBar t ω - xBar (t + 1) ω‖ ^ 2)) P ∧
          P[fun ω ↦ Real.exp (s * ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) | ℱ t] ≤ᵐ[P]
            fun _ ↦ Real.exp (s * ΔBar ^ 2)) ∧
        (∀ t, ∀ τ : ℝ, 0 < τ →
          P[{ω | τ ≤ ‖z t ω‖}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ≤ᵐ[P]
            fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2))) :=
  rfl

/-- Logical characterization of `HasSubgaussianDriftNoise`. -/
@[simp, grind =]
theorem hasSubgaussianDriftNoise_iff {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ} :
    HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ ↔
      0 < ΔBar ∧ 0 < σ ∧
        (∀ t, ∀ s : ℝ, 0 ≤ s → s ≤ (ΔBar ^ 2)⁻¹ →
          Integrable (fun ω ↦ Real.exp (s * ‖xBar t ω - xBar (t + 1) ω‖ ^ 2)) P ∧
          P[fun ω ↦ Real.exp (s * ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) | ℱ t] ≤ᵐ[P]
            fun _ ↦ Real.exp (s * ΔBar ^ 2)) ∧
        (∀ t, ∀ τ : ℝ, 0 < τ →
          P[{ω | τ ≤ ‖z t ω‖}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ≤ᵐ[P]
            fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2)) :=
  Iff.rfl

end MomentsAndSubgaussian

section L2IterateControl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **L² control of tracking error along any PSG run**: under `IsStochasticFramework` and
`HasBoundedSecondMoments`, `x_t - xBar_t ∈ L²(P)` for every `t : ℕ`. -/
theorem IsPSGRun.memLp_two_sub_eqPoint {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal} {η : ℕ → ℝ}
    {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t))
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ) (t : ℕ) :
    MemLp (fun ω ↦ x t ω - xBar t ω) 2 P := by
  induction t with
  | zero => exact hsf.memLp_two_sub_zero
  | succ t ih =>
      have hmeas : AEStronglyMeasurable (fun ω ↦ x (t + 1) ω - xBar (t + 1) ω) P :=
        hsf.aeStronglyMeasurable_sub (t + 1)
      set c := 1 + η t * (γ + L)
      have hbd : ∀ ω, ‖x (t + 1) ω - xBar (t + 1) ω‖ ≤
          c * ‖x t ω - xBar t ω‖ + η t * ‖z t ω‖ + ‖xBar t ω - xBar (t + 1) ω‖ := by
        intro ω
        have hη_pos : 0 < η t := (hrun ω).pos_step t
        have hτ_pos : 0 < Real.toNNReal (η t) := Real.toNNReal_pos.2 hη_pos
        have hτ_coe : (Real.toNNReal (η t) : ℝ) = η t := Real.coe_toNNReal (η t) hη_pos.le
        have hxBar_eq : xBar t ω = compMinimizer (f ω t (xBar t ω)) (r t) := by
          simpa only [hxBar t ω] using
            eqPoint_eq_compMinimizer (hf ω t) (hr t) hγ0 hγμ (hγ ω t)
        have hsubdiff := neg_grad_compMinimizer_mem_subdifferential (hf ω t (xBar t ω)) (hr t)
        rw [← hxBar_eq] at hsubdiff
        have hxBar_prox : xBar t ω = TauCeti.proximalMap (r t) (Real.toNNReal (η t))
            (xBar t ω - η t • gradf ω t (xBar t ω) (xBar t ω)) := by
          rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_of_inGamma0 (hr t))
            (hr t).convex_epigraph (hr t).lowerSemicontinuous hτ_pos,
            TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_of_inGamma0 (hr t))
            (hr t).convex_epigraph hτ_pos, hτ_coe]
          have heq : (η t)⁻¹ •
              ((xBar t ω - η t • gradf ω t (xBar t ω) (xBar t ω)) - xBar t ω) =
              -gradf ω t (xBar t ω) (xBar t ω) := by
            rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]
          rwa [heq]
        have hprox_lip := (TauCeti.lipschitzWith_proximalMap (isProper_of_inGamma0 (hr t))
          (hr t).convex_epigraph (hr t).lowerSemicontinuous hτ_pos).norm_sub_le
          (x t ω - η t • g t ω) (xBar t ω - η t • gradf ω t (xBar t ω) (xBar t ω))
        rw [NNReal.coe_one, one_mul, ← (hrun ω).eq_proximalMap t, ← hxBar_prox] at hprox_lip
        have hdiff_eq : (x t ω - η t • g t ω) -
            (xBar t ω - η t • gradf ω t (xBar t ω) (xBar t ω)) =
            (x t ω - xBar t ω) -
              η t • (gradf ω t (x t ω) (x t ω) - gradf ω t (xBar t ω) (x t ω)) -
              η t • (gradf ω t (xBar t ω) (x t ω) - gradf ω t (xBar t ω) (xBar t ω)) +
              η t • z t ω := by
          rw [hz_eq t ω]
          simp only [smul_sub]
          abel
        have hlip1 : ‖gradf ω t (x t ω) (x t ω) - gradf ω t (xBar t ω) (x t ω)‖ ≤
            γ * ‖x t ω - xBar t ω‖ :=
          hγ ω t (x t ω) (xBar t ω) (x t ω)
        have hlip2 : ‖gradf ω t (xBar t ω) (x t ω) - gradf ω t (xBar t ω) (xBar t ω)‖ ≤
            L * ‖x t ω - xBar t ω‖ :=
          (hf ω t (xBar t ω)).hasLipschitzGrad.lipschitz (x t ω) (xBar t ω)
        have hstep1 : ‖x (t + 1) ω - xBar t ω‖ ≤
            c * ‖x t ω - xBar t ω‖ + η t * ‖z t ω‖ := by
          refine hprox_lip.trans ?_
          rw [hdiff_eq]
          have htri := norm_add_le
            ((x t ω - xBar t ω) -
              η t • (gradf ω t (x t ω) (x t ω) - gradf ω t (xBar t ω) (x t ω)) -
              η t • (gradf ω t (xBar t ω) (x t ω) - gradf ω t (xBar t ω) (xBar t ω)))
            (η t • z t ω)
          have htri2 := norm_sub_le
            ((x t ω - xBar t ω) -
              η t • (gradf ω t (x t ω) (x t ω) - gradf ω t (xBar t ω) (x t ω)))
            (η t • (gradf ω t (xBar t ω) (x t ω) - gradf ω t (xBar t ω) (xBar t ω)))
          have htri3 := norm_sub_le (x t ω - xBar t ω)
            (η t • (gradf ω t (x t ω) (x t ω) - gradf ω t (xBar t ω) (x t ω)))
          rw [norm_smul, Real.norm_of_nonneg hη_pos.le] at htri htri2 htri3
          have hm1 : η t * ‖gradf ω t (x t ω) (x t ω) - gradf ω t (xBar t ω) (x t ω)‖ ≤
              η t * (γ * ‖x t ω - xBar t ω‖) :=
            mul_le_mul_of_nonneg_left hlip1 hη_pos.le
          have hm2 : η t * ‖gradf ω t (xBar t ω) (x t ω) - gradf ω t (xBar t ω) (xBar t ω)‖ ≤
              η t * (L * ‖x t ω - xBar t ω‖) :=
            mul_le_mul_of_nonneg_left hlip2 hη_pos.le
          have hlin : c * ‖x t ω - xBar t ω‖ + η t * ‖z t ω‖ =
              ‖x t ω - xBar t ω‖ + η t * (γ * ‖x t ω - xBar t ω‖) +
                η t * (L * ‖x t ω - xBar t ω‖) + η t * ‖z t ω‖ := by
            simp only [c]; ring
          linarith
        have htri_fin := norm_sub_le_norm_sub_add_norm_sub (x (t + 1) ω) (xBar t ω) (xBar (t + 1) ω)
        linarith
      have hG : MemLp (fun ω ↦
          c * ‖x t ω - xBar t ω‖ + η t * ‖z t ω‖ + ‖xBar t ω - xBar (t + 1) ω‖) 2 P :=
        ((ih.norm.const_mul c).add ((hmom.memLp_two_noise hsf t).norm.const_mul (η t))).add
          (hmom.memLp_two_drift hsf t).norm
      exact hG.mono' hmeas (Filter.Eventually.of_forall hbd)

end L2IterateControl

section FuncGapAssumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Function-gap bounded second moments (Assumptions 4 & 10 / `assmp:funcgap0`,
`assmp:funcgap0dec`)**: for shared regularizer `r_t ≡ r`,
`𝔼[gradDrift_{i,t}^2] ≤ (μHat ΔBar (t - i))^2`, `𝔼[‖z_i‖^2] ≤ σ^2`, and
`𝔼[⟪z_i, xBar_t⟫] = 0` for all `i < t`. -/
def HasFuncGapSecondMoments (P : Measure Ω) (gradf : Ω → ℕ → H → H → H)
    (z xBar : ℕ → Ω → H) (μHat ΔBar σ : ℝ) : Prop :=
  0 < μHat ∧ 0 < ΔBar ∧ 0 < σ ∧
    (∀ (ω : Ω) (i t : ℕ), i < t → IsGradDriftBdd (gradf ω) i t) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2) ∧
    (∀ (i t : ℕ), i < t →
      Integrable (fun ω ↦ gradDrift (gradf ω) i t ^ 2) P ∧
      ∫ ω, gradDrift (gradf ω) i t ^ 2 ∂P ≤ (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2 ∧
      Integrable (fun ω ↦ ⟪z i ω, xBar t ω⟫_ℝ) P ∧
      ∫ ω, ⟪z i ω, xBar t ω⟫_ℝ ∂P = 0)

/-- Unfolding identity for `HasFuncGapSecondMoments`. -/
theorem hasFuncGapSecondMoments_def (P : Measure Ω) (gradf : Ω → ℕ → H → H → H)
    (z xBar : ℕ → Ω → H) (μHat ΔBar σ : ℝ) :
    HasFuncGapSecondMoments P gradf z xBar μHat ΔBar σ =
      (0 < μHat ∧ 0 < ΔBar ∧ 0 < σ ∧
        (∀ (ω : Ω) (i t : ℕ), i < t → IsGradDriftBdd (gradf ω) i t) ∧
        (∀ t : ℕ, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2) ∧
        (∀ (i t : ℕ), i < t →
          Integrable (fun ω ↦ gradDrift (gradf ω) i t ^ 2) P ∧
          ∫ ω, gradDrift (gradf ω) i t ^ 2 ∂P ≤ (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2 ∧
          Integrable (fun ω ↦ ⟪z i ω, xBar t ω⟫_ℝ) P ∧
          ∫ ω, ⟪z i ω, xBar t ω⟫_ℝ ∂P = 0)) :=
  rfl

/-- Logical characterization of `HasFuncGapSecondMoments`. -/
@[simp, grind =]
theorem hasFuncGapSecondMoments_iff {P : Measure Ω} {gradf : Ω → ℕ → H → H → H}
    {z xBar : ℕ → Ω → H} {μHat ΔBar σ : ℝ} :
    HasFuncGapSecondMoments P gradf z xBar μHat ΔBar σ ↔
      0 < μHat ∧ 0 < ΔBar ∧ 0 < σ ∧
        (∀ (ω : Ω) (i t : ℕ), i < t → IsGradDriftBdd (gradf ω) i t) ∧
        (∀ t : ℕ, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2) ∧
        (∀ (i t : ℕ), i < t →
          Integrable (fun ω ↦ gradDrift (gradf ω) i t ^ 2) P ∧
          ∫ ω, gradDrift (gradf ω) i t ^ 2 ∂P ≤ (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2 ∧
          Integrable (fun ω ↦ ⟪z i ω, xBar t ω⟫_ℝ) P ∧
          ∫ ω, ⟪z i ω, xBar t ω⟫_ℝ ∂P = 0) :=
  Iff.rfl

namespace HasFuncGapSecondMoments

/-- For shared regularizer `r_t ≡ r`, Assumption 4 / Assumption 10 implies Assumption 2 /
Assumption 8 (`HasBoundedSecondMoments`) with the same constants `(ΔBar, σ)`. -/
theorem hasBoundedSecondMoments [CompleteSpace H] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {μ L γ μHat ΔBar σ : ℝ} {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r₀ : H → EReal} {x xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : InGamma0 r₀) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hμHat : μHat ≤ μ - γ)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀)
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (h : HasFuncGapSecondMoments P gradf z xBar μHat ΔBar σ) :
    HasBoundedSecondMoments P xBar z ΔBar σ := by
  rcases h with ⟨hμHat_pos, hΔ_pos, hσ_pos, hbdd, hnoise, hdrift⟩
  refine ⟨hΔ_pos, hσ_pos, fun t ↦ ?_⟩
  have hlt : t < t + 1 := Nat.lt_succ_self t
  rcases hdrift t (t + 1) hlt with ⟨hG_int, hG_bd, _, _⟩
  have hpt : ∀ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ≤
      gradDrift (gradf ω) t (t + 1) ^ 2 / μHat ^ 2 := fun ω ↦ by
    have hmul : μHat * ‖xBar t ω - xBar (t + 1) ω‖ ≤ gradDrift (gradf ω) t (t + 1) := by
      have h1 : (μ - γ) * ‖eqPoint (f ω t) r₀ - eqPoint (f ω (t + 1)) r₀‖ ≤
          gradDrift (gradf ω) t (t + 1) :=
        mul_norm_eqPoint_sub_le_gradDrift (hf ω) hr hγ0 hγμ (hγ ω) (hbdd ω t (t + 1) hlt)
      rw [← hxBar t ω, ← hxBar (t + 1) ω] at h1
      exact (mul_le_mul_of_nonneg_right hμHat (norm_nonneg _)).trans h1
    have hdiv : ‖xBar t ω - xBar (t + 1) ω‖ ≤ gradDrift (gradf ω) t (t + 1) / μHat :=
      (le_div_iff₀ hμHat_pos).2 (by simpa only [mul_comm] using hmul)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiv 2
    simpa only [div_pow] using hsq
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P :=
    ((((hsf.stronglyMeasurable_xBar t).mono (ℱ.le t)).sub
      ((hsf.stronglyMeasurable_xBar (t + 1)).mono (ℱ.le (t + 1)))).norm.pow 2).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P := by
    refine (hG_int.div_const (μHat ^ 2)).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω
  have hint_le : ∫ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ∂P ≤ ΔBar ^ 2 := by
    calc ∫ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ∂P
        ≤ ∫ ω, gradDrift (gradf ω) t (t + 1) ^ 2 / μHat ^ 2 ∂P :=
          integral_mono hint (hG_int.div_const _) hpt
      _ = (∫ ω, gradDrift (gradf ω) t (t + 1) ^ 2 ∂P) / μHat ^ 2 := integral_div _ _
      _ ≤ (μHat * ΔBar * ((↑(t + 1) : ℝ) - (t : ℝ))) ^ 2 / μHat ^ 2 :=
          div_le_div_of_nonneg_right hG_bd (sq_nonneg _)
      _ = ΔBar ^ 2 := by
          push_cast
          field_simp [hμHat_pos.ne']
          ring
  exact ⟨hint, hint_le, (hnoise t).1, (hnoise t).2⟩

end HasFuncGapSecondMoments

/-- **Function-gap sub-Gaussian drift and noise (Assumptions 5 & 11 / `assmp:funcgap2`,
`assmp:funcgap2dec`)**: for shared regularizer `r_t ≡ r`, `gradDrift_{i,t}^2` is unconditionally
sub-exponential with parameter `(μHat ΔBar (t - i))^2`, while `z_i` is mean-zero norm
sub-Gaussian conditioned on `ℱ_{i,t} = σ(ℱ_i, xBar_t)` with parameter `σ / 2`. -/
def HasFuncGapSubgaussian (P : Measure Ω) [MeasurableSpace H] (ℱ : Filtration ℕ mΩ)
    (gradf : Ω → ℕ → H → H → H) (z xBar : ℕ → Ω → H) (μHat ΔBar σ : ℝ) : Prop :=
  0 < μHat ∧ 0 < ΔBar ∧ 0 < σ ∧
    (∀ (ω : Ω) (i t : ℕ), i < t → IsGradDriftBdd (gradf ω) i t) ∧
    (∀ (i t : ℕ), i < t → ∀ s : ℝ, 0 ≤ s → s ≤ ((μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
      ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
        Real.exp (s * (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)) ∧
    (∀ (i t : ℕ), i < t →
      Integrable (z i) P ∧
      P[z i | futSigma mΩ ℱ xBar i t] =ᵐ[P] 0 ∧
      ∀ τ : ℝ, 0 < τ →
        P[{ω | τ ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i t] ≤ᵐ[P]
          fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2))

/-- Unfolding identity for `HasFuncGapSubgaussian`. -/
theorem hasFuncGapSubgaussian_def (P : Measure Ω) [MeasurableSpace H] (ℱ : Filtration ℕ mΩ)
    (gradf : Ω → ℕ → H → H → H) (z xBar : ℕ → Ω → H) (μHat ΔBar σ : ℝ) :
    HasFuncGapSubgaussian P ℱ gradf z xBar μHat ΔBar σ =
      (0 < μHat ∧ 0 < ΔBar ∧ 0 < σ ∧
        (∀ (ω : Ω) (i t : ℕ), i < t → IsGradDriftBdd (gradf ω) i t) ∧
        (∀ (i t : ℕ), i < t → ∀ s : ℝ, 0 ≤ s →
          s ≤ ((μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
          Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
          ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
            Real.exp (s * (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)) ∧
        (∀ (i t : ℕ), i < t →
          Integrable (z i) P ∧
          P[z i | futSigma mΩ ℱ xBar i t] =ᵐ[P] 0 ∧
          ∀ τ : ℝ, 0 < τ →
            P[{ω | τ ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i t] ≤ᵐ[P]
              fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2))) :=
  rfl

/-- Logical characterization of `HasFuncGapSubgaussian`. -/
@[simp, grind =]
theorem hasFuncGapSubgaussian_iff {P : Measure Ω} [MeasurableSpace H] {ℱ : Filtration ℕ mΩ}
    {gradf : Ω → ℕ → H → H → H} {z xBar : ℕ → Ω → H} {μHat ΔBar σ : ℝ} :
    HasFuncGapSubgaussian P ℱ gradf z xBar μHat ΔBar σ ↔
      0 < μHat ∧ 0 < ΔBar ∧ 0 < σ ∧
        (∀ (ω : Ω) (i t : ℕ), i < t → IsGradDriftBdd (gradf ω) i t) ∧
        (∀ (i t : ℕ), i < t → ∀ s : ℝ, 0 ≤ s →
          s ≤ ((μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
          Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
          ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
            Real.exp (s * (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)) ∧
        (∀ (i t : ℕ), i < t →
          Integrable (z i) P ∧
          P[z i | futSigma mΩ ℱ xBar i t] =ᵐ[P] 0 ∧
          ∀ τ : ℝ, 0 < τ →
            P[{ω | τ ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i t] ≤ᵐ[P]
              fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2)) :=
  Iff.rfl

end FuncGapAssumptions

end StochasticAssumptions

end Papers.arxiv_2108_07356


