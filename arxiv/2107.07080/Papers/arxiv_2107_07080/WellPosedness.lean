module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.OptimalTest.Mixed
public import Papers.arxiv_2107_07080.OptimalTestCharacterizations

/-!
# Definiteness, Optimal-Test Well-Posedness, and Intended-Domain Witnesses

This module establishes definiteness, Banach–Nečas–Babuška well-posedness under the optimal test
norm, $L^2(\Omega)$ weak solvability, ideal Petrov–Galerkin best approximation, and concrete
intended-domain joint satisfiability witnesses for the nonlocal convection-dominated diffusion
model of `arXiv:2107.07080v1` under standard Lean axioms:

1. **Coercivity, definiteness, and transpose inf–sup stability**: energy and Poincaré lower bounds
   on $b(v, v)$, coercivity for fixed $\varepsilon > 0$, adjoint nondegeneracy
   (`IsAdjointNondegenerate`), trivial trial kernel (`B.ker = ⊥`), and transpose inf–sup stability
   (`B.flip.SatisfiesInfSupWith ε`) under both `IsCentralVelocity` and
   `IsHemisphericalUpwindVelocity`.
2. **Banach–Nečas–Babuška well-posedness and ideal Petrov–Galerkin optimality**: Hilbert
   completeness of `OptimalTestSpace B`, $\varepsilon$-independent exact unit inf–sup constant
   $\alpha = 1$ (`optimalTestBilin.SatisfiesInfSupWith 1`), isometric dual equivalence
   $S_\delta(\Omega) \simeq_{\mathrm{iso}} V_{\mathrm{opt}}^*$, norm-preserving unique solvability
   for arbitrary dual data and $L^2(\Omega)$ source functions (`confusionL2ForcingFunctional`),
   and exact best approximation in the energy norm for the ideal Petrov–Galerkin method.
3. **Intended-domain 1D joint satisfiability witnesses**: simultaneous instantiation of all domain,
   kernel, horizon ($\delta = 1/2$), velocity ($b \equiv 1$), and convection-dominated diffusion
   ($\varepsilon = 1/100$) hypotheses on $\Omega = (0, 1) \subset \mathbb{R}$ in both the central
   ($\eta = 1$) and hemispherical upwind ($\eta = 1/2$) regimes, exhibiting nontrivial unique weak
   solutions $u \neq 0$.

## Main declarations

* `Papers.arxiv_2107_07080.confusionBilin_self_ge_of_central`,
  `Papers.arxiv_2107_07080.confusionBilin_self_ge_of_upwind`,
  `Papers.arxiv_2107_07080.confusionBilin_isCoercive_of_central`,
  `Papers.arxiv_2107_07080.confusionBilin_isCoercive_of_upwind`,
  `Papers.arxiv_2107_07080.confusionBilin_isAdjointNondegenerate_of_central`,
  `Papers.arxiv_2107_07080.confusionBilin_isAdjointNondegenerate_of_upwind`,
  `Papers.arxiv_2107_07080.confusionBilin_ker_eq_bot_of_central`,
  `Papers.arxiv_2107_07080.confusionBilin_ker_eq_bot_of_upwind`,
  `Papers.arxiv_2107_07080.confusionBilin_flip_satisfiesInfSupWith_of_central`,
  `Papers.arxiv_2107_07080.confusionBilin_flip_satisfiesInfSupWith_of_upwind`.
* `Papers.arxiv_2107_07080.confusion_completeSpace_optimalTestSpace_of_central`,
  `Papers.arxiv_2107_07080.confusion_completeSpace_optimalTestSpace_of_upwind`,
  `Papers.arxiv_2107_07080.confusion_optimalTestBilin_satisfiesInfSupWith_one_of_central`,
  `Papers.arxiv_2107_07080.confusion_optimalTestBilin_satisfiesInfSupWith_one_of_upwind`,
  `Papers.arxiv_2107_07080.confusion_optimalTestDualEquiv_of_central`,
  `Papers.arxiv_2107_07080.confusion_optimalTestDualEquiv_of_upwind`,
  `Papers.arxiv_2107_07080.confusion_wellPosed_optimalTestNorm_of_central`,
  `Papers.arxiv_2107_07080.confusion_wellPosed_optimalTestNorm_of_upwind`,
  `Papers.arxiv_2107_07080.confusionL2ForcingFunctional`,
  `Papers.arxiv_2107_07080.confusion_wellPosed_L2_of_central`,
  `Papers.arxiv_2107_07080.confusion_wellPosed_L2_of_upwind`,
  `Papers.arxiv_2107_07080.confusion_idealPG_best_approx_of_central`,
  `Papers.arxiv_2107_07080.confusion_idealPG_best_approx_of_upwind`.
* `Papers.arxiv_2107_07080.witnessCentral_wellPosed_and_nontrivial`,
  `Papers.arxiv_2107_07080.isNonlocalConvKernel_two_mul_constConvKernel1D`,
  `Papers.arxiv_2107_07080.witnessUpwind_wellPosed_and_nontrivial`.

## Source correspondence

* `main.tex` (`arXiv:2107.07080v1`, Section 2 & Section 3.4,
  lines 229–248 and 571–645):
  - Lemma 3.7, Equation (34):
    `confusionBilin_self_ge_of_central`, `confusionBilin_self_ge_poincare_of_central`,
    `confusionBilin_self_ge_of_upwind`, `confusionBilin_self_ge_poincare_of_upwind`,
    `confusionBilin_isAdjointNondegenerate_of_central`,
    `confusionBilin_isAdjointNondegenerate_of_upwind`.
  - Theorem 3.8 (`main.tex:632–644`):
    `confusion_optimalTestBilin_satisfiesInfSupWith_one_of_central`,
    `confusion_optimalTestBilin_satisfiesInfSupWith_one_of_upwind`,
    `confusion_optimalTestDualEquiv_of_central`, `confusion_optimalTestDualEquiv_of_upwind`,
    `confusion_wellPosed_optimalTestNorm_of_central`,
    `confusion_wellPosed_optimalTestNorm_of_upwind`,
    `confusion_wellPosed_L2_of_central`, `confusion_wellPosed_L2_of_upwind`.
  - Ideal Petrov–Galerkin best approximation (`main.tex:229–236`, `248`):
    `confusion_idealPG_best_approx_of_central`, `confusion_idealPG_best_approx_of_upwind`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set NonlocalPDE ContinuousLinearMap Module
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Coercivity, Definiteness, Kernel Triviality, and Transpose Inf–Sup -/

section DefinitenessAndCoercivity

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ η : ℝ) (γ_conv γ_diff : ℝ → ℝ) (H : E → Set E) (b : E → E)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ_diff)]

/-- Exact diagonal identity $b(v, v) = \varepsilon \|v\|^2$ under `IsCentralVelocity`. -/
theorem confusionBilin_self_eq_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) (ε : ℝ)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε v v = ε * ‖v‖ ^ 2 := by
  rw [confusionBilin_apply,
    confusionBilin_convect_self_eq_zero_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent v,
    add_zero, NonlocalEnergySpace.norm_sq_eq_nonlocalEnergyForm]

/-- Diagonal energy lower bound $\varepsilon \|v\|^2 \le b(v, v)$ under `IsCentralVelocity`. -/
theorem confusionBilin_self_ge_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) (ε : ℝ)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    ε * ‖v‖ ^ 2 ≤ confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε v v :=
  (confusionBilin_self_eq_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent ε v).ge

/-- Diagonal $L^2$-Poincaré lower bound
$\varepsilon C_P \|v\|_{L^2(\Omega)}^2 \le b(v, v)$ for $\varepsilon \ge 0$ under
`IsCentralVelocity`. -/
theorem confusionBilin_self_ge_poincare_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 ≤ ε)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    ε * NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff * ‖v.toLp‖ ^ 2 ≤
      confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
        hcent.memLp_top ε v v := by
  have hp := mul_le_mul_of_nonneg_left
    (NonlocalEnergySpace.nonlocalPoincareConst_mul_norm_toLp_sq_le E Ω δ γ_diff v) hε
  calc ε * NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff * ‖v.toLp‖ ^ 2
      = ε * (NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff * ‖v.toLp‖ ^ 2) := by ring
    _ ≤ ε * ‖v‖ ^ 2 := hp
    _ ≤ _ := confusionBilin_self_ge_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent ε v

/-- Diagonal energy lower bound $\varepsilon \|v\|^2 \le b(v, v)$ under
`IsHemisphericalUpwindVelocity`. -/
theorem confusionBilin_self_ge_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) (ε : ℝ)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    ε * ‖v‖ ^ 2 ≤ confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε v v := by
  rw [confusionBilin_apply, ← NonlocalEnergySpace.norm_sq_eq_nonlocalEnergyForm]
  linarith [confusionBilin_convect_self_nonneg_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw v]

/-- Diagonal $L^2$-Poincaré lower bound
$\varepsilon C_P \|v\|_{L^2(\Omega)}^2 \le b(v, v)$ for $\varepsilon \ge 0$ under
`IsHemisphericalUpwindVelocity`. -/
theorem confusionBilin_self_ge_poincare_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 ≤ ε)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    ε * NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff * ‖v.toLp‖ ^ 2 ≤
      confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
        hupw.memLp_top ε v v := by
  have hp := mul_le_mul_of_nonneg_left
    (NonlocalEnergySpace.nonlocalPoincareConst_mul_norm_toLp_sq_le E Ω δ γ_diff v) hε
  calc ε * NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff * ‖v.toLp‖ ^ 2
      = ε * (NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff * ‖v.toLp‖ ^ 2) := by ring
    _ ≤ ε * ‖v‖ ^ 2 := hp
    _ ≤ _ := confusionBilin_self_ge_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw ε v

/-- Coercivity of `confusionBilin` on $S_\delta(\Omega)$ for fixed $\varepsilon > 0$ under
`IsCentralVelocity`. -/
theorem confusionBilin_isCoercive_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε) :
    IsCoercive (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε) := by
  refine ⟨ε, hε, fun v ↦ ?_⟩
  have h := confusionBilin_self_ge_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent ε v
  nlinarith

/-- Coercivity of `confusionBilin` on $S_\delta(\Omega)$ for fixed $\varepsilon > 0$ under
`IsHemisphericalUpwindVelocity`. -/
theorem confusionBilin_isCoercive_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε) :
    IsCoercive (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε) := by
  refine ⟨ε, hε, fun v ↦ ?_⟩
  have h := confusionBilin_self_ge_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw ε v
  nlinarith

/-- Adjoint nondegeneracy (definiteness: $(\forall u,\, b(u, v) = 0) \Rightarrow v = 0$) for
$\varepsilon > 0$ under `IsCentralVelocity`. -/
theorem confusionBilin_isAdjointNondegenerate_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε).IsAdjointNondegenerate := by
  rw [isAdjointNondegenerate_iff]
  intro v hv
  have hge := confusionBilin_self_ge_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent ε v
  rw [hv v] at hge
  have hsq0 : ‖v‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hge hε) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Adjoint nondegeneracy (definiteness: $(\forall u,\, b(u, v) = 0) \Rightarrow v = 0$) for
$\varepsilon > 0$ under `IsHemisphericalUpwindVelocity`. -/
theorem confusionBilin_isAdjointNondegenerate_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε).IsAdjointNondegenerate := by
  rw [isAdjointNondegenerate_iff]
  intro v hv
  have hge := confusionBilin_self_ge_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw ε v
  rw [hv v] at hge
  have hsq0 : ‖v‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hge hε) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Trivial trial kernel `B.ker = ⊥` for $\varepsilon > 0$ under `IsCentralVelocity`. -/
theorem confusionBilin_ker_eq_bot_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have huu : confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε u u = 0 := by
    simpa using DFunLike.congr_fun hu u
  have hge := confusionBilin_self_ge_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent ε u
  rw [huu] at hge
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hge hε) (sq_nonneg _)))

/-- Trivial trial kernel `B.ker = ⊥` for $\varepsilon > 0$ under `IsHemisphericalUpwindVelocity`. -/
theorem confusionBilin_ker_eq_bot_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have huu : confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε u u = 0 := by
    simpa using DFunLike.congr_fun hu u
  have hge := confusionBilin_self_ge_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw ε u
  rw [huu] at hge
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hge hε) (sq_nonneg _)))

/-- Transpose inf–sup stability `B.flip.SatisfiesInfSupWith ε` for $\varepsilon > 0$ under
`IsCentralVelocity`. -/
theorem confusionBilin_flip_satisfiesInfSupWith_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε).flip.SatisfiesInfSupWith ε := by
  rw [satisfiesInfSupWith_iff]
  refine ⟨hε, fun v ↦ ?_⟩
  rw [← optimalTestNorm_apply]
  exact le_confusionOptimalTestNorm_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent ε v

/-- Transpose inf–sup stability `B.flip.SatisfiesInfSupWith ε` for $\varepsilon > 0$ under
`IsHemisphericalUpwindVelocity`. -/
theorem confusionBilin_flip_satisfiesInfSupWith_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε).flip.SatisfiesInfSupWith ε := by
  rw [satisfiesInfSupWith_iff]
  refine ⟨hε, fun v ↦ ?_⟩
  rw [← optimalTestNorm_apply]
  exact le_confusionOptimalTestNorm_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw hε v

end DefinitenessAndCoercivity

/-! ### 2. Optimal-Test Well-Posedness, $L^2(\Omega)$ Solvability, and Ideal PG Optimality -/

section WellPosednessAndPG

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ η : ℝ) (γ_conv γ_diff : ℝ → ℝ) (H : E → Set E) (b : E → E)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ_diff)]

/-- Hilbert completeness of `OptimalTestSpace (confusionBilin ... ε)` for $\varepsilon > 0$ under
`IsCentralVelocity`. -/
theorem confusion_completeSpace_optimalTestSpace_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_central E Ω δ η γ_conv γ_diff H b hη hrel
        hcent hε⟩
    CompleteSpace (OptimalTestSpace B) := by
  intro B _
  exact completeSpace_optimalTestSpace_of_flip B
    (confusionBilin_flip_satisfiesInfSupWith_of_central E Ω δ η γ_conv γ_diff H b hη hrel
      hcent hε)

/-- Hilbert completeness of `OptimalTestSpace (confusionBilin ... ε)` for $\varepsilon > 0$ under
`IsHemisphericalUpwindVelocity`. -/
theorem confusion_completeSpace_optimalTestSpace_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
        hupw hε⟩
    CompleteSpace (OptimalTestSpace B) := by
  intro B _
  exact completeSpace_optimalTestSpace_of_flip B
    (confusionBilin_flip_satisfiesInfSupWith_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
      hupw hε)

/-- $\varepsilon$-uniform exact unit inf–sup stability `B.optimalTestBilin.SatisfiesInfSupWith 1`
for $\varepsilon > 0$ under `IsCentralVelocity`. -/
theorem confusion_optimalTestBilin_satisfiesInfSupWith_one_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_central E Ω δ η γ_conv γ_diff H b hη hrel
        hcent hε⟩
    B.optimalTestBilin.SatisfiesInfSupWith 1 := by
  intro B _
  exact B.optimalTestBilin_satisfiesInfSupWith_one
    (confusionBilin_ker_eq_bot_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent hε)

/-- $\varepsilon$-uniform exact unit inf–sup stability `B.optimalTestBilin.SatisfiesInfSupWith 1`
for $\varepsilon > 0$ under `IsHemisphericalUpwindVelocity`. -/
theorem confusion_optimalTestBilin_satisfiesInfSupWith_one_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
        hupw hε⟩
    B.optimalTestBilin.SatisfiesInfSupWith 1 := by
  intro B _
  exact B.optimalTestBilin_satisfiesInfSupWith_one
    (confusionBilin_ker_eq_bot_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw hε)

/-- Isometric dual equivalence $S_\delta(\Omega) \simeq_{\mathrm{iso}} V_{\mathrm{opt}}^*$ for
$\varepsilon > 0$ under `IsCentralVelocity`. -/
def confusion_optimalTestDualEquiv_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_central E Ω δ η γ_conv γ_diff H b hη hrel
        hcent hε⟩
    NonlocalEnergySpace E Ω δ γ_diff ≃ₗᵢ[ℝ] StrongDual ℝ (OptimalTestSpace B) :=
  let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
    hcent.memLp_top ε
  let _ : Fact B.IsAdjointNondegenerate :=
    ⟨confusionBilin_isAdjointNondegenerate_of_central E Ω δ η γ_conv γ_diff H b hη hrel
      hcent hε⟩
  B.optimalTestDualEquivOfFlip
    (confusionBilin_flip_satisfiesInfSupWith_of_central E Ω δ η γ_conv γ_diff H b hη hrel
      hcent hε)
    (confusionBilin_ker_eq_bot_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent hε)

/-- Isometric dual equivalence $S_\delta(\Omega) \simeq_{\mathrm{iso}} V_{\mathrm{opt}}^*$ for
$\varepsilon > 0$ under `IsHemisphericalUpwindVelocity`. -/
def confusion_optimalTestDualEquiv_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
        hupw hε⟩
    NonlocalEnergySpace E Ω δ γ_diff ≃ₗᵢ[ℝ] StrongDual ℝ (OptimalTestSpace B) :=
  let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
    hupw.memLp_top ε
  let _ : Fact B.IsAdjointNondegenerate :=
    ⟨confusionBilin_isAdjointNondegenerate_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
      hupw hε⟩
  B.optimalTestDualEquivOfFlip
    (confusionBilin_flip_satisfiesInfSupWith_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
      hupw hε)
    (confusionBilin_ker_eq_bot_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw hε)

/-- Well-posedness of the nonlocal convection-diffusion weak problem under `IsCentralVelocity`:
for every $\varepsilon > 0$ and dual forcing $f_\delta \in V_{\mathrm{opt}}^*$, there exists a
unique $u \in S_\delta(\Omega)$ solving $b(u, v) = f_\delta(v)$ for all $v \in V_{\mathrm{opt}}$,
with exact norm preservation $\|u\|_{S_\delta(\Omega)} = \|f_\delta\|_{V_{\mathrm{opt}}^*}$. -/
theorem confusion_wellPosed_optimalTestNorm_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_central E Ω δ η γ_conv γ_diff H b hη hrel
        hcent hε⟩
    ∀ f_δ : StrongDual ℝ (OptimalTestSpace B),
      ∃! u : NonlocalEnergySpace E Ω δ γ_diff,
        (∀ v : OptimalTestSpace B, B u v.val = f_δ v) ∧ ‖u‖ = ‖f_δ‖ := by
  intro B _ f_δ
  exact B.existsUnique_of_optimalTestNorm_of_flip
    (confusionBilin_flip_satisfiesInfSupWith_of_central E Ω δ η γ_conv γ_diff H b hη hrel
      hcent hε)
    (confusionBilin_ker_eq_bot_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent hε)
    f_δ

/-- Well-posedness of the nonlocal convection-diffusion weak problem under
`IsHemisphericalUpwindVelocity`: for every $\varepsilon > 0$ and dual forcing
$f_\delta \in V_{\mathrm{opt}}^*$, there exists a unique $u \in S_\delta(\Omega)$ solving
$b(u, v) = f_\delta(v)$ for all $v \in V_{\mathrm{opt}}$, with exact norm preservation
$\|u\|_{S_\delta(\Omega)} = \|f_\delta\|_{V_{\mathrm{opt}}^*}$. -/
theorem confusion_wellPosed_optimalTestNorm_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
        hupw hε⟩
    ∀ f_δ : StrongDual ℝ (OptimalTestSpace B),
      ∃! u : NonlocalEnergySpace E Ω δ γ_diff,
        (∀ v : OptimalTestSpace B, B u v.val = f_δ v) ∧ ‖u‖ = ‖f_δ‖ := by
  intro B _ f_δ
  exact B.existsUnique_of_optimalTestNorm_of_flip
    (confusionBilin_flip_satisfiesInfSupWith_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
      hupw hε)
    (confusionBilin_ker_eq_bot_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw hε)
    f_δ

/-- Continuous linear functional on `OptimalTestSpace B` induced by an $L^2(\Omega)$ source
function $f_\delta \in L^2(\Omega)$ via $v \mapsto (f_\delta, v)_{L^2(\Omega)}$, whenever $B^\top$
satisfies the inf–sup condition. -/
def confusionL2ForcingFunctional
    (B : NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] {α : ℝ} (hflip : B.flip.SatisfiesInfSupWith α)
    (f_δ : Lp ℝ 2 (volume.restrict Ω)) : StrongDual ℝ (OptimalTestSpace B) :=
  (innerSL ℝ f_δ).comp
    ((NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff).comp (OptimalTestSpace.toVOfFlip B hflip))

/-- Definitional formula for `confusionL2ForcingFunctional`. -/
lemma confusionL2ForcingFunctional_def
    (B : NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] {α : ℝ} (hflip : B.flip.SatisfiesInfSupWith α)
    (f_δ : Lp ℝ 2 (volume.restrict Ω)) :
    confusionL2ForcingFunctional E Ω δ γ_diff B hflip f_δ =
      (innerSL ℝ f_δ).comp ((NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff).comp
        (OptimalTestSpace.toVOfFlip B hflip)) := by rfl

/-- Evaluation of `confusionL2ForcingFunctional` as the $L^2(\Omega)$ inner product
$\int_\Omega f_\delta(x) v(x) \, dx$. -/
@[simp, grind =]
theorem confusionL2ForcingFunctional_apply
    (B : NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] {α : ℝ} (hflip : B.flip.SatisfiesInfSupWith α)
    (f_δ : Lp ℝ 2 (volume.restrict Ω)) (v : OptimalTestSpace B) :
    confusionL2ForcingFunctional E Ω δ γ_diff B hflip f_δ v =
      ∫ x in Ω, f_δ x * v.val.toLp x := by
  rw [confusionL2ForcingFunctional_def]
  simp only [comp_apply, OptimalTestSpace.toVOfFlip_apply, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ((NonlocalEnergySpace.toL2OmegaCLM_ae E Ω δ γ_diff v.val).mono
    fun x hx ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Concrete $L^2(\Omega)$ weak well-posedness under `IsCentralVelocity`: for every
$\varepsilon > 0$ and $f_\delta \in L^2(\Omega)$, there exists a unique
$u \in S_\delta(\Omega)$ solving $b(u, v) = \int_\Omega f_\delta v \, dx$ for all
$v \in S_\delta(\Omega)$ with $\|u\| = \|f_\delta\|_{V_{\mathrm{opt}}^*}$. -/
theorem confusion_wellPosed_L2_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε)
    (f_δ : Lp ℝ 2 (volume.restrict Ω)) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_central E Ω δ η γ_conv γ_diff H b hη hrel
        hcent hε⟩
    let hflip := confusionBilin_flip_satisfiesInfSupWith_of_central E Ω δ η γ_conv γ_diff H b
      hη hrel hcent hε
    ∃! u : NonlocalEnergySpace E Ω δ γ_diff,
      (∀ v : NonlocalEnergySpace E Ω δ γ_diff, B u v = ∫ x in Ω, f_δ x * v.toLp x) ∧
        ‖u‖ = ‖confusionL2ForcingFunctional E Ω δ γ_diff B hflip f_δ‖ := by
  intro B _ hflip
  let ℓ := confusionL2ForcingFunctional E Ω δ γ_diff B hflip f_δ
  obtain ⟨u, ⟨hu_eq, hu_norm⟩, hu_uniq⟩ :=
    confusion_wellPosed_optimalTestNorm_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent hε ℓ
  refine ⟨u, ⟨fun v ↦ ?_, hu_norm⟩, fun u' ⟨hu'_eq, hu'_norm⟩ ↦ hu_uniq u' ⟨fun w ↦ ?_, hu'_norm⟩⟩
  · exact (hu_eq (OptimalTestSpace.of v)).trans
      (confusionL2ForcingFunctional_apply E Ω δ γ_diff B hflip f_δ (OptimalTestSpace.of v))
  · exact (hu'_eq w.val).trans
      (confusionL2ForcingFunctional_apply E Ω δ γ_diff B hflip f_δ w).symm

/-- Concrete $L^2(\Omega)$ weak well-posedness under `IsHemisphericalUpwindVelocity`: for every
$\varepsilon > 0$ and $f_\delta \in L^2(\Omega)$, there exists a unique
$u \in S_\delta(\Omega)$ solving $b(u, v) = \int_\Omega f_\delta v \, dx$ for all
$v \in S_\delta(\Omega)$ with $\|u\| = \|f_\delta\|_{V_{\mathrm{opt}}^*}$. -/
theorem confusion_wellPosed_L2_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε)
    (f_δ : Lp ℝ 2 (volume.restrict Ω)) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
        hupw hε⟩
    let hflip := confusionBilin_flip_satisfiesInfSupWith_of_upwind E Ω δ η γ_conv γ_diff H b
      hη hrel hupw hε
    ∃! u : NonlocalEnergySpace E Ω δ γ_diff,
      (∀ v : NonlocalEnergySpace E Ω δ γ_diff, B u v = ∫ x in Ω, f_δ x * v.toLp x) ∧
        ‖u‖ = ‖confusionL2ForcingFunctional E Ω δ γ_diff B hflip f_δ‖ := by
  intro B _ hflip
  let ℓ := confusionL2ForcingFunctional E Ω δ γ_diff B hflip f_δ
  obtain ⟨u, ⟨hu_eq, hu_norm⟩, hu_uniq⟩ :=
    confusion_wellPosed_optimalTestNorm_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw hε ℓ
  refine ⟨u, ⟨fun v ↦ ?_, hu_norm⟩, fun u' ⟨hu'_eq, hu'_norm⟩ ↦ hu_uniq u' ⟨fun w ↦ ?_, hu'_norm⟩⟩
  · exact (hu_eq (OptimalTestSpace.of v)).trans
      (confusionL2ForcingFunctional_apply E Ω δ γ_diff B hflip f_δ (OptimalTestSpace.of v))
  · exact (hu'_eq w.val).trans
      (confusionL2ForcingFunctional_apply E Ω δ γ_diff B hflip f_δ w).symm

/-- Exact energy-norm best approximation (`‖u - u_h‖ ≤ ‖u - w_h‖`, constant `1`) for the ideal
Petrov–Galerkin method on any complete trial subspace $U_h \subseteq S_\delta(\Omega)$ under
`IsCentralVelocity` and $\varepsilon > 0$. -/
theorem confusion_idealPG_best_approx_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε)
    (U_h : Submodule ℝ (NonlocalEnergySpace E Ω δ γ_diff)) [CompleteSpace U_h]
    (u : NonlocalEnergySpace E Ω δ γ_diff) {w_h : NonlocalEnergySpace E Ω δ γ_diff}
    (hw_h : w_h ∈ U_h) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_central E Ω δ η γ_conv γ_diff H b hη hrel
        hcent hε⟩
    let _ : CompleteSpace (OptimalTestSpace B) :=
      confusion_completeSpace_optimalTestSpace_of_central E Ω δ η γ_conv γ_diff H b hη hrel
        hcent hε
    let hker := confusionBilin_ker_eq_bot_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent hε
    let Bopt := B.optimalTestBilin
    let V_h := U_h.map (Bopt.trialToTest :
      NonlocalEnergySpace E Ω δ γ_diff →ₗ[ℝ] OptimalTestSpace B)
    let hβ := B.optimalTestBilin_satisfiesInfSupWith_one hker
    let _ : CompleteSpace V_h := Bopt.completeSpace_map_trialToTest U_h hβ
    let u_h := Bopt.petrovGalerkinProjector U_h V_h
      (Bopt.satisfiesInfSupWith_idealTest U_h hβ) (Bopt.isAdjointNondegenerate_idealTest U_h) u
    ‖u - u_h‖ ≤ ‖u - w_h‖ := by
  intro B _ _ hker
  exact idealPG_best_approx_optimalTest B hker U_h u hw_h

/-- Exact energy-norm best approximation (`‖u - u_h‖ ≤ ‖u - w_h‖`, constant `1`) for the ideal
Petrov–Galerkin method on any complete trial subspace $U_h \subseteq S_\delta(\Omega)$ under
`IsHemisphericalUpwindVelocity` and $\varepsilon > 0$. -/
theorem confusion_idealPG_best_approx_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε)
    (U_h : Submodule ℝ (NonlocalEnergySpace E Ω δ γ_diff)) [CompleteSpace U_h]
    (u : NonlocalEnergySpace E Ω δ γ_diff) {w_h : NonlocalEnergySpace E Ω δ γ_diff}
    (hw_h : w_h ∈ U_h) :
    let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε
    let _ : Fact B.IsAdjointNondegenerate :=
      ⟨confusionBilin_isAdjointNondegenerate_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
        hupw hε⟩
    let _ : CompleteSpace (OptimalTestSpace B) :=
      confusion_completeSpace_optimalTestSpace_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
        hupw hε
    let hker := confusionBilin_ker_eq_bot_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw hε
    let Bopt := B.optimalTestBilin
    let V_h := U_h.map (Bopt.trialToTest :
      NonlocalEnergySpace E Ω δ γ_diff →ₗ[ℝ] OptimalTestSpace B)
    let hβ := B.optimalTestBilin_satisfiesInfSupWith_one hker
    let _ : CompleteSpace V_h := Bopt.completeSpace_map_trialToTest U_h hβ
    let u_h := Bopt.petrovGalerkinProjector U_h V_h
      (Bopt.satisfiesInfSupWith_idealTest U_h hβ) (Bopt.isAdjointNondegenerate_idealTest U_h) u
    ‖u - u_h‖ ≤ ‖u - w_h‖ := by
  intro B _ _ hker
  exact idealPG_best_approx_optimalTest B hker U_h u hw_h

end WellPosednessAndPG

/-! ### 3. Concrete Intended-Domain 1D Non-Vacuity Witnesses (Central & Hemispherical Upwind) -/

section IntendedDomainWitnesses

private lemma ne_zero_of_weak_sol_self_toL2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {Ω : Set E} {δ : ℝ} {γ_diff : ℝ → ℝ}
    [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
    [Fact (IsNonlocalDiffKernel E γ_diff)]
    (B : NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] ℝ)
    {w₀ u : NonlocalEnergySpace E Ω δ γ_diff} (hw₀ : w₀ ≠ 0)
    (hu : B u w₀ =
      ∫ x in Ω, (NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff w₀) x * w₀.toLp x) :
    u ≠ 0 := by
  intro hu0
  rw [hu0, map_zero, zero_apply] at hu
  let f_δ := NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff w₀
  have hnorm_eq : ‖f_δ‖ ^ 2 = ∫ x in Ω, f_δ x * w₀.toLp x := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((NonlocalEnergySpace.toL2OmegaCLM_ae E Ω δ γ_diff w₀).mono
      fun x hx ↦ ?_)
    dsimp only [f_δ]
    rw [RCLike.inner_apply, conj_trivial, hx]
  have hlp0 : w₀.toLp = 0 := by
    have hf0 : ‖f_δ‖ = 0 := sq_eq_zero_iff.mp (hnorm_eq.trans hu.symm)
    rw [NonlocalEnergySpace.norm_toL2OmegaCLM_apply] at hf0
    exact norm_eq_zero.mp hf0
  exact hw₀ (NonlocalEnergySpace.toLp_injective (hlp0.trans NonlocalEnergySpace.toLp_zero.symm))

/-- Concrete 1D intended-domain joint satisfiability witness for `IsCentralVelocity` on
$\Omega = (0, 1) \subset \mathbb{R}$ with horizon $\delta = 1/2$, viscosity factor $\eta = 1$,
normalized kernels `constDiffKernel1D` and `constConvKernel1D`, unit velocity $b \equiv 1$, and
convection-dominated diffusion coefficient $\varepsilon = 1/100$: all model hypotheses hold
simultaneously on a nontrivial energy space, and the nonzero forcing
$f_\delta = \mathbf{1}_{(1/4, 3/4)}|_\Omega$ admits a unique weak solution $u \neq 0$. -/
theorem witnessCentral_wellPosed_and_nontrivial :
    let Ω : Set ℝ := Set.Ioo 0 1
    let δ : ℝ := 1 / 2
    let η : ℝ := 1
    let ε : ℝ := 1 / 100
    let H : ℝ → Set ℝ := fun x ↦ Metric.ball x δ
    let b : ℝ → ℝ := fun _ ↦ 1
    let _ : Fact (MeasurableSet Ω) := ⟨measurableSet_Ioo⟩
    let _ : Fact (Bornology.IsBounded Ω) := ⟨Metric.isBounded_Ioo 0 1⟩
    let _ : Fact (0 < δ) := ⟨by norm_num⟩
    let _ : Fact (IsNonlocalDiffKernel ℝ constDiffKernel1D) :=
      ⟨isNonlocalDiffKernel_constDiffKernel1D⟩
    IsNonlocalDiffKernel ℝ constDiffKernel1D ∧
      IsNonlocalConvKernel ℝ η constConvKernel1D ∧
      (∀ r, 0 ≤ r → constConvKernel1D r = (r / η) * constDiffKernel1D r) ∧
      IsCentralVelocity δ H b ∧
      (∀ x : ℝ, volume.real (H x) / volume.real (Metric.ball x δ) = η) ∧
      Nontrivial (NonlocalEnergySpace ℝ Ω δ constDiffKernel1D) ∧
      ∃ (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → constConvKernel1D r = (r / η) * constDiffKernel1D r)
        (hcent : IsCentralVelocity δ H b),
        let B := confusionBilin ℝ Ω δ η constConvKernel1D constDiffKernel1D H b hη hrel
          hcent.isInfluenceRegion hcent.memLp_top ε
        let f_δ := NonlocalEnergySpace.toL2OmegaCLM ℝ Ω δ constDiffKernel1D indicatorIoo
        ∃ u : NonlocalEnergySpace ℝ Ω δ constDiffKernel1D,
          u ≠ 0 ∧ (∀ v, B u v = ∫ x in Ω, f_δ x * v.toLp x) ∧
            ∀ u', (∀ v, B u' v = ∫ x in Ω, f_δ x * v.toLp x) → u' = u := by
  intro Ω δ η ε H b _ _ _ _
  have hη : 0 < η := one_pos
  have hδ : 0 < δ := by norm_num
  have hε : 0 < ε := by norm_num
  have hrel : ∀ r, 0 ≤ r → constConvKernel1D r = (r / η) * constDiffKernel1D r := fun r hr ↦ by
    dsimp only [η]
    rw [constConvKernel1D_def, constDiffKernel1D_def, abs_of_nonneg hr, div_one]
    split_ifs <;> ring
  have hcent : IsCentralVelocity δ H b := isCentralVelocity_iff.mpr ⟨⟨1, rfl⟩, fun _ ↦ rfl⟩
  refine ⟨isNonlocalDiffKernel_constDiffKernel1D, isNonlocalConvKernel_constConvKernel1D, hrel,
    hcent, fun x ↦ hcent.volume_ratio_eq_one hδ x, nontrivial_nonlocalEnergySpace_Ioo,
    hη, hrel, hcent, ?_⟩
  let B := confusionBilin ℝ Ω δ η constConvKernel1D constDiffKernel1D H b hη hrel
    hcent.isInfluenceRegion hcent.memLp_top ε
  let _ : Fact B.IsAdjointNondegenerate :=
    ⟨confusionBilin_isAdjointNondegenerate_of_central ℝ Ω δ η constConvKernel1D
      constDiffKernel1D H b hη hrel hcent hε⟩
  let f_δ := NonlocalEnergySpace.toL2OmegaCLM ℝ Ω δ constDiffKernel1D indicatorIoo
  obtain ⟨u, ⟨hu_eq, _⟩, _⟩ :=
    confusion_wellPosed_L2_of_central ℝ Ω δ η constConvKernel1D constDiffKernel1D H b hη hrel
      hcent hε f_δ
  have hu_ne : u ≠ 0 :=
    ne_zero_of_weak_sol_self_toL2 B indicatorIoo_ne_zero (hu_eq indicatorIoo)
  refine ⟨u, hu_ne, hu_eq, fun u' hu' ↦ ?_⟩
  have hdiff_ker : u' - u ∈ B.ker := by
    rw [LinearMap.mem_ker]
    ext v
    rw [map_sub, sub_apply]
    exact sub_eq_zero.mpr ((hu' v).trans (hu_eq v).symm)
  rw [confusionBilin_ker_eq_bot_of_central ℝ Ω δ η constConvKernel1D constDiffKernel1D H b
    hη hrel hcent hε] at hdiff_ker
  exact sub_eq_zero.mp hdiff_ker

/-- `fun r ↦ 2 * constConvKernel1D r` is a normalized convective nonlocal kernel on $\mathbb{R}$
for the hemispherical upwind viscosity parameter $\eta = 1 / 2$. -/
theorem isNonlocalConvKernel_two_mul_constConvKernel1D :
    IsNonlocalConvKernel ℝ (1 / 2) (fun r ↦ 2 * constConvKernel1D r) := by
  refine isNonlocalConvKernel_of_isNonlocalDiffKernel (by norm_num : (0 : ℝ) < 1 / 2)
    (fun r hr ↦ ?_) (fun r _ ↦ mul_nonneg zero_le_two (constConvKernel1D_nonneg r))
    isNonlocalDiffKernel_constDiffKernel1D
  rw [constConvKernel1D_def, constDiffKernel1D_def, abs_of_nonneg hr]
  split_ifs <;> ring

/-- Concrete 1D intended-domain joint satisfiability witness for `IsHemisphericalUpwindVelocity`
on $\Omega = (0, 1) \subset \mathbb{R}$ with horizon $\delta = 1/2$, viscosity factor
$\eta = 1/2$, diffusive kernel `constDiffKernel1D`, rescaled convective kernel
`fun r ↦ 2 * constConvKernel1D r`, unit velocity $b \equiv 1$, upwind half-interval stencil
$\mathcal{H}_{1/2}(x) = (x - 1/2, x)$, and $\varepsilon = 1/100$: all model hypotheses hold
simultaneously on a nontrivial energy space, and the nonzero forcing
$f_\delta = \mathbf{1}_{(1/4, 3/4)}|_\Omega$ admits a unique weak solution $u \neq 0$. -/
theorem witnessUpwind_wellPosed_and_nontrivial :
    let Ω : Set ℝ := Set.Ioo 0 1
    let δ : ℝ := 1 / 2
    let η : ℝ := 1 / 2
    let ε : ℝ := 1 / 100
    let γ_conv : ℝ → ℝ := fun r ↦ 2 * constConvKernel1D r
    let H : ℝ → Set ℝ := fun x ↦ {y ∈ Metric.ball x δ | 0 < -⟪(1 : ℝ), y - x⟫_ℝ}
    let b : ℝ → ℝ := fun _ ↦ 1
    let _ : Fact (MeasurableSet Ω) := ⟨measurableSet_Ioo⟩
    let _ : Fact (Bornology.IsBounded Ω) := ⟨Metric.isBounded_Ioo 0 1⟩
    let _ : Fact (0 < δ) := ⟨by norm_num⟩
    let _ : Fact (IsNonlocalDiffKernel ℝ constDiffKernel1D) :=
      ⟨isNonlocalDiffKernel_constDiffKernel1D⟩
    IsNonlocalDiffKernel ℝ constDiffKernel1D ∧
      IsNonlocalConvKernel ℝ η γ_conv ∧
      (∀ r, 0 ≤ r → γ_conv r = (r / η) * constDiffKernel1D r) ∧
      IsHemisphericalUpwindVelocity Ω γ_conv δ H b ∧
      (∀ x : ℝ, volume.real (H x) / volume.real (Metric.ball x δ) = η) ∧
      Nontrivial (NonlocalEnergySpace ℝ Ω δ constDiffKernel1D) ∧
      ∃ (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * constDiffKernel1D r)
        (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b),
        let B := confusionBilin ℝ Ω δ η γ_conv constDiffKernel1D H b hη hrel
          hupw.isInfluenceRegion hupw.memLp_top ε
        let f_δ := NonlocalEnergySpace.toL2OmegaCLM ℝ Ω δ constDiffKernel1D indicatorIoo
        ∃ u : NonlocalEnergySpace ℝ Ω δ constDiffKernel1D,
          u ≠ 0 ∧ (∀ v, B u v = ∫ x in Ω, f_δ x * v.toLp x) ∧
            ∀ u', (∀ v, B u' v = ∫ x in Ω, f_δ x * v.toLp x) → u' = u := by
  intro Ω δ η ε γ_conv H b _ _ _ _
  have hη : 0 < η := by norm_num
  have hδ : 0 < δ := by norm_num
  have hε : 0 < ε := by norm_num
  have hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * constDiffKernel1D r := fun r hr ↦ by
    dsimp only [γ_conv, η]
    rw [constConvKernel1D_def, constDiffKernel1D_def, abs_of_nonneg hr]
    split_ifs <;> ring
  have hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b :=
    isHemisphericalUpwindVelocity_of_const Ω γ_conv (1 : ℝ) fun _ ↦ rfl
  refine ⟨isNonlocalDiffKernel_constDiffKernel1D, isNonlocalConvKernel_two_mul_constConvKernel1D,
    hrel, hupw, fun x ↦ hupw.volume_ratio_eq_half hδ one_ne_zero,
    nontrivial_nonlocalEnergySpace_Ioo, hη, hrel, hupw, ?_⟩
  let B := confusionBilin ℝ Ω δ η γ_conv constDiffKernel1D H b hη hrel
    hupw.isInfluenceRegion hupw.memLp_top ε
  let _ : Fact B.IsAdjointNondegenerate :=
    ⟨confusionBilin_isAdjointNondegenerate_of_upwind ℝ Ω δ η γ_conv
      constDiffKernel1D H b hη hrel hupw hε⟩
  let f_δ := NonlocalEnergySpace.toL2OmegaCLM ℝ Ω δ constDiffKernel1D indicatorIoo
  obtain ⟨u, ⟨hu_eq, _⟩, _⟩ :=
    confusion_wellPosed_L2_of_upwind ℝ Ω δ η γ_conv constDiffKernel1D H b hη hrel hupw hε f_δ
  have hu_ne : u ≠ 0 :=
    ne_zero_of_weak_sol_self_toL2 B indicatorIoo_ne_zero (hu_eq indicatorIoo)
  refine ⟨u, hu_ne, hu_eq, fun u' hu' ↦ ?_⟩
  have hdiff_ker : u' - u ∈ B.ker := by
    rw [LinearMap.mem_ker]
    ext v
    rw [map_sub, sub_apply]
    exact sub_eq_zero.mpr ((hu' v).trans (hu_eq v).symm)
  rw [confusionBilin_ker_eq_bot_of_upwind ℝ Ω δ η γ_conv constDiffKernel1D H b
    hη hrel hupw hε] at hdiff_ker
  exact sub_eq_zero.mp hdiff_ker

end IntendedDomainWitnesses

end Papers.arxiv_2107_07080

end
