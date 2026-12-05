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

public import PaperLib.NumericalAnalysis.FiniteElement.OptimalTest.Norm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2107_07080.WeakForm

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2107_07080.Adjoints

/-!
# Optimal Test Norm Characterizations and Convection Sign Structure

This module establishes the finiteness, explicit Riesz and quadratic representations, convection
skew-symmetry / upwind nonnegativity, and norm definiteness of the optimal test norm for the
nonlocal convection-dominated diffusion bilinear form `confusionBilin` in `arXiv:2107.07080v1`
under standard Lean axioms:

1. **Variational inverse negative nonlocal diffusion (`invNegL`)**: Hilbert-space adjoint of
   `toL2OmegaCLM`, solving $\mathcal{E}_{\delta,\gamma}((-\mathcal{L}_\delta)^{-1} g, w) =
   (g, w)_{L^2(\Omega)}$ with nonnegative self-pairing
   $\int_\Omega g \, (-\mathcal{L}_\delta)^{-1} g = \|(-\mathcal{L}_\delta)^{-1} g\|^2 \ge 0$.
2. **Optimal test Riesz map and finiteness (`confusionBilin_optimalTestRiesz_eq`,
   `confusionOptimalTestNorm_le`, `confusionOptimalTestNorm_bdd`,
   `confusionOptimalTestNorm_sq_eq`)**: explicit Riesz representative
   $\psi = \varepsilon v - (-\mathcal{L}_\delta)^{-1}\mathcal{D}_\delta(\mathbf{b} v)$, continuity
   bound, boundedness of the unit-ratio supremum, and general norm-squared expansion.
3. **Central skew-symmetry and hemispherical upwind decomposition
   (`confusionBilin_convect_self_eq_zero_of_central`, `nlConvectInner_self_eq_upwind_decomp`,
   `confusionBilin_convect_self_nonneg_of_upwind`)**: exact vanishing
   $(\mathbf{b} \cdot \mathcal{G}_\delta v, v) = 0$ under `IsCentralVelocity` and exact two-term
   nonnegative decomposition under `IsHemisphericalUpwindVelocity`.
4. **Explicit optimal test norm formulas and definiteness
   (`confusionOptimalTestNorm_sq_eq_of_central`, `confusionOptimalTestNorm_sq_eq_of_upwind`,
   `le_confusionOptimalTestNorm_of_central`, `le_confusionOptimalTestNorm_of_upwind`,
   `confusionOptimalTestNorm_eq_zero_iff_of_central`,
   `confusionOptimalTestNorm_eq_zero_iff_of_upwind`)**: closed-form squared norms, uniform
   $\varepsilon \|v\|$ lower bounds, and norm definiteness for $\varepsilon > 0$.

## Main declarations

* `Papers.arxiv_2107_07080.invNegL`, `Papers.arxiv_2107_07080.inner_invNegL`,
  `Papers.arxiv_2107_07080.nonlocalEnergyForm_invNegL`,
  `Papers.arxiv_2107_07080.neg_nlDiffusion_invNegL_inner`,
  `Papers.arxiv_2107_07080.invNegL_self_inner_eq`,
  `Papers.arxiv_2107_07080.invNegL_self_inner_nonneg`.
* `Papers.arxiv_2107_07080.confusionBilin_optimalTestRiesz_eq`,
  `Papers.arxiv_2107_07080.confusionOptimalTestNorm_le`,
  `Papers.arxiv_2107_07080.confusionOptimalTestNorm_bdd`,
  `Papers.arxiv_2107_07080.confusionOptimalTestNorm_sq_eq`.
* `Papers.arxiv_2107_07080.confusionBilin_convect_self_eq_zero_of_central`,
  `Papers.arxiv_2107_07080.nlConvectInner_self_eq_upwind_decomp`,
  `Papers.arxiv_2107_07080.confusionBilin_convect_self_nonneg_of_upwind`.
* `Papers.arxiv_2107_07080.confusionOptimalTestNorm_sq_eq_of_central`,
  `Papers.arxiv_2107_07080.confusionOptimalTestNorm_sq_eq_of_upwind`,
  `Papers.arxiv_2107_07080.le_confusionOptimalTestNorm_of_central`,
  `Papers.arxiv_2107_07080.le_confusionOptimalTestNorm_of_upwind`,
  `Papers.arxiv_2107_07080.confusionOptimalTestNorm_eq_zero_iff_of_central`,
  `Papers.arxiv_2107_07080.confusionOptimalTestNorm_eq_zero_iff_of_upwind`.

## Source correspondence

* `main.tex` (`arXiv:2107.07080v1`, Section 3.3–3.4, lines 482–628):
  - Equation (28), Lemma 3.5: `confusionOptimalTestNorm_le`,
    `confusionOptimalTestNorm_bdd`.
  - Equations (31)–(33): `invNegL`, `confusionBilin_optimalTestRiesz_eq`,
    `confusionOptimalTestNorm_sq_eq`.
  - Equation (35): `confusionBilin_convect_self_eq_zero_of_central`.
  - Equation (36): `nlConvectInner_self_eq_upwind_decomp`,
    `confusionBilin_convect_self_nonneg_of_upwind`.
  - Lemma 3.6, Equations (29)–(30):
    `confusionOptimalTestNorm_sq_eq_of_central`, `confusionOptimalTestNorm_sq_eq_of_upwind`,
    `le_confusionOptimalTestNorm_of_central`, `le_confusionOptimalTestNorm_of_upwind`,
    `confusionOptimalTestNorm_eq_zero_iff_of_central`,
    `confusionOptimalTestNorm_eq_zero_iff_of_upwind`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set NonlocalPDE ContinuousLinearMap Module
open scoped ENNReal InnerProductSpace NNReal Topology

section InverseNegativeDiffusion

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ : ℝ) (γ_diff : ℝ → ℝ)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ_diff)]

/-- Variational inverse negative nonlocal diffusion operator
$(-\mathcal{L}_\delta)^{-1} : L^2(\Omega) \to S_\delta(\Omega)$, realized as the Hilbert-space
adjoint of the $L^2(\Omega)$ restriction embedding `toL2OmegaCLM`. -/
def invNegL : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] NonlocalEnergySpace E Ω δ γ_diff :=
  (NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff).adjoint

/-- Definitional formula for `invNegL`. -/
lemma invNegL_def :
    invNegL E Ω δ γ_diff = (NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff).adjoint := by rfl

/-- Fundamental inner-product identity for `invNegL`:
$\langle (-\mathcal{L}_\delta)^{-1} g, w \rangle = (g, w)_{L^2(\Omega)}$. -/
theorem inner_invNegL (g : Lp ℝ 2 (volume.restrict Ω))
    (w : NonlocalEnergySpace E Ω δ γ_diff) :
    ⟪invNegL E Ω δ γ_diff g, w⟫_ℝ = ∫ x in Ω, g x * w.toLp x := by
  rw [invNegL_def, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  refine integral_congr_ae ((NonlocalEnergySpace.toL2OmegaCLM_ae E Ω δ γ_diff w).mono
    fun x hx ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Energy-form characterization of `invNegL`: $u = (-\mathcal{L}_\delta)^{-1} g$ solves
$\mathcal{E}_{\delta,\gamma}(u, w) = (g, w)_{L^2(\Omega)}$ for every $w \in S_\delta(\Omega)$. -/
theorem nonlocalEnergyForm_invNegL (g : Lp ℝ 2 (volume.restrict Ω))
    (w : NonlocalEnergySpace E Ω δ γ_diff) :
    nonlocalEnergyForm (invNegL E Ω δ γ_diff g) w = ∫ x in Ω, g x * w.toLp x := by
  rw [← NonlocalEnergySpace.inner_eq_nonlocalEnergyForm, inner_invNegL]

/-- Nonlocal diffusion operator characterization of `invNegL`:
$(-\mathcal{L}_\delta ((-\mathcal{L}_\delta)^{-1} g), w)_{L^2(\Omega)} =
(g, w)_{L^2(\Omega)}$. -/
theorem neg_nlDiffusion_invNegL_inner (g : Lp ℝ 2 (volume.restrict Ω))
    (w : NonlocalEnergySpace E Ω δ γ_diff) :
    -(∫ x in Ω, nlDiffusion γ_diff δ (invNegL E Ω δ γ_diff g).toLp x * w.toLp x) =
      ∫ x in Ω, g x * w.toLp x := by
  rw [← nonlocalEnergyForm_eq_neg_nlDiffusion Fact.out Fact.out Fact.out Fact.out,
    nonlocalEnergyForm_invNegL]

/-- Self-pairing norm identity
$\|(-\mathcal{L}_\delta)^{-1} g\|^2 = \int_\Omega g \, (-\mathcal{L}_\delta)^{-1} g$. -/
theorem invNegL_self_inner_eq (g : Lp ℝ 2 (volume.restrict Ω)) :
    ‖invNegL E Ω δ γ_diff g‖ ^ 2 = ∫ x in Ω, g x * (invNegL E Ω δ γ_diff g).toLp x := by
  rw [← real_inner_self_eq_norm_sq, inner_invNegL]

/-- Nonnegativity of the inverse negative diffusion pairing
$\int_\Omega g \, (-\mathcal{L}_\delta)^{-1} g \ge 0$. -/
theorem invNegL_self_inner_nonneg (g : Lp ℝ 2 (volume.restrict Ω)) :
    0 ≤ ∫ x in Ω, g x * (invNegL E Ω δ γ_diff g).toLp x := by
  rw [← invNegL_self_inner_eq]; exact sq_nonneg _

end InverseNegativeDiffusion

section OptimalTestNormAndConvection

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ η : ℝ) (γ_conv γ_diff : ℝ → ℝ) (H : E → Set E) (b : E → E)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ_diff)]

/-- Explicit Riesz representative of the optimal test functional $u \mapsto b(u, v)$:
$\psi = \varepsilon v - (-\mathcal{L}_\delta)^{-1} \mathcal{D}_\delta(\mathbf{b} v)$. -/
theorem confusionBilin_optimalTestRiesz_eq (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (ε : ℝ) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε).optimalTestRiesz v =
      ε • v - invNegL E Ω δ γ_diff (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb v) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_optimalTestRiesz, confusionBilin_apply, inner_sub_left, inner_smul_left,
    NonlocalEnergySpace.inner_eq_nonlocalEnergyForm, nonlocalEnergyForm_comm v u, inner_invNegL,
    nlConvectInner_eq_neg_nlDivProd Fact.out Fact.out Fact.out hη Fact.out hrel hH hb u v]
  simp only [conj_trivial, sub_eq_add_neg]
  congr 2
  refine integral_congr_ae ((nlDivProdLp_ae E Ω δ η γ_conv γ_diff H b hη hrel hH hb v).mono
    fun x hx ↦ ?_)
  dsimp only; rw [hx, mul_comm]

/-- Continuity upper bound for the optimal test norm:
$\|v\|_{\mathrm{opt}, V} \le (|\varepsilon| + \|\mathbf{b}\|_{L^\infty}
\sqrt{C_{\mathrm{sm}}} C_P^{-1/2}) \|v\|$. -/
theorem confusionOptimalTestNorm_le (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (ε : ℝ) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε).optimalTestNorm v ≤
      (|ε| + essSupBound b * Real.sqrt (nlConvSecondMomentConst E δ η γ_diff) *
        (Real.sqrt (NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff))⁻¹) * ‖v‖ := by
  rw [optimalTestNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg
    (mul_nonneg (essSupBound_nonneg b) (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (norm_nonneg v)) fun u ↦ ?_
  rw [Real.norm_eq_abs, flip_apply, confusionBilin_apply]
  have h1 : |ε * nonlocalEnergyForm u v| ≤ |ε| * ‖u‖ * ‖v‖ := by
    rw [← NonlocalEnergySpace.inner_eq_nonlocalEnergyForm, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg _)
  have h2 : |∫ x in Ω, nlConvectField γ_conv δ H b u.toLp x * v.toLp x| ≤
      essSupBound b * Real.sqrt (nlConvSecondMomentConst E δ η γ_diff) *
        (Real.sqrt (NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff))⁻¹ * ‖v‖ * ‖u‖ := by
    have heq : ∫ x in Ω, nlConvectField γ_conv δ H b u.toLp x * v.toLp x =
        ⟪nlConvectCLM E Ω δ η γ_conv γ_diff H b hη hrel hH hb u,
          NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff v⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [nlConvectCLM_ae E Ω δ η γ_conv γ_diff H b hη hrel hH hb u,
        NonlocalEnergySpace.toL2OmegaCLM_ae E Ω δ γ_diff v] with x h1x h2x
      rw [h1x, h2x, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [heq]
    calc |⟪nlConvectCLM _ _ _ _ _ _ _ _ _ _ _ _ u, _⟫_ℝ|
        ≤ ‖nlConvectCLM E Ω δ η γ_conv γ_diff H b hη hrel hH hb u‖ *
            ‖NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff v‖ := abs_real_inner_le_norm _ _
      _ ≤ (essSupBound b * Real.sqrt (nlConvSecondMomentConst E δ η γ_diff) * ‖u‖) *
            ((Real.sqrt (NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff))⁻¹ * ‖v‖) := by
          refine mul_le_mul (norm_nlConvectCLM_le E Ω δ η γ_conv γ_diff H b hη hrel hH hb u)
            ((NonlocalEnergySpace.norm_toL2OmegaCLM_apply E Ω δ γ_diff v).symm ▸
              NonlocalEnergySpace.norm_toLp_le_poincare E Ω δ γ_diff v)
            (norm_nonneg _) (mul_nonneg (mul_nonneg (essSupBound_nonneg b) (Real.sqrt_nonneg _))
              (norm_nonneg u))
      _ = _ := by ring
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Supremum boundedness of $\{|b(u, v)| / \|u\| : u \neq 0\}$ for every
$v \in S_\delta(\Omega)$. -/
theorem confusionOptimalTestNorm_bdd (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (ε : ℝ) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    BddAbove ((fun u : {u : NonlocalEnergySpace E Ω δ γ_diff // u ≠ 0} ↦
        |confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε u.1 v| / ‖u.1‖) ''
      Set.univ) := by
  let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε
  refine ⟨B.optimalTestNorm v, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  rw [div_le_iff₀ (norm_pos_iff.mpr u.2), optimalTestNorm_apply]
  simpa only [Real.norm_eq_abs, flip_apply] using (B.flip v).le_opNorm u.1

/-- General quadratic expansion of the squared optimal test norm:
$\|v\|_{\mathrm{opt}, V}^2 = \varepsilon^2 \|v\|^2 + 2\varepsilon (\mathbf{b} \cdot
\mathcal{G}_\delta v, v)_{L^2(\Omega)} + (\mathcal{D}_\delta(\mathbf{b} v),
(-\mathcal{L}_\delta)^{-1}\mathcal{D}_\delta(\mathbf{b} v))_{L^2(\Omega)}$. -/
theorem confusionOptimalTestNorm_sq_eq (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (ε : ℝ) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε).optimalTestNorm v ^ 2 =
      ε ^ 2 * ‖v‖ ^ 2 + 2 * ε * (∫ x in Ω, nlConvectField γ_conv δ H b v.toLp x * v.toLp x) +
        ∫ x in Ω, (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb v) x *
          (invNegL E Ω δ γ_diff
            (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb v)).toLp x := by
  rw [← norm_optimalTestRiesz_eq, confusionBilin_optimalTestRiesz_eq]
  set div_v := nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb v
  set w := invNegL E Ω δ γ_diff div_v
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, invNegL_self_inner_eq,
    inner_invNegL, real_inner_comm w v, inner_invNegL]
  have hpair : ∫ x in Ω, div_v x * v.toLp x =
      -(∫ x in Ω, nlConvectField γ_conv δ H b v.toLp x * v.toLp x) := by
    rw [nlConvectInner_eq_neg_nlDivProd Fact.out Fact.out Fact.out hη Fact.out hrel hH hb v v,
      neg_neg]
    refine integral_congr_ae ((nlDivProdLp_ae E Ω δ η γ_conv γ_diff H b hη hrel hH hb
      v).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, mul_comm]
  simp only [conj_trivial, hpair]
  ring

omit [Nontrivial E] in
/-- Convection skew-symmetry under `IsCentralVelocity`:
$(\mathbf{b} \cdot \mathcal{G}_\delta v, v)_{L^2(\Omega)} = 0$ for every
$v \in S_\delta(\Omega)$. -/
theorem confusionBilin_convect_self_eq_zero_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    ∫ x in Ω, nlConvectField γ_conv δ H b v.toLp x * v.toLp x = 0 := by
  have hΩ_meas : MeasurableSet Ω := Fact.out
  have hΩ_bdd : Bornology.IsBounded Ω := Fact.out
  have hδ : 0 < δ := Fact.out
  have hγd : IsNonlocalDiffKernel E γ_diff := Fact.out
  have hH := hcent.isInfluenceRegion
  have hb := hcent.memLp_top
  obtain ⟨⟨b₀, rfl⟩, hH_ball⟩ := isCentralVelocity_iff.mp hcent
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  let v₀ := Ω.indicator v.toLp
  let W₁ := convWeightL γ_conv δ H (fun _ ↦ b₀)
  obtain ⟨hW1_m, _, hW_bdd⟩ := convWeights_meas_and_bdd (Ω := Ω) hδ hη hγd hrel hH hb
  have hA₁_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) v v Prod.snd Prod.fst (Or.inr rfl) (Or.inl rfl)
  have hA₂_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) v v Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
  have hterm1 : ∫ z : E × E, W₁ z * v₀ z.2 * v₀ z.1 ∂ν = 0 := by
    have hswap : ∫ z : E × E, W₁ z * v₀ z.2 * v₀ z.1 ∂ν =
        -(∫ z : E × E, W₁ z * v₀ z.2 * v₀ z.1 ∂ν) := by
      conv_lhs => rw [← integral_prod_swap (fun z : E × E ↦ W₁ z * v₀ z.2 * v₀ z.1)]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [W₁]
      rw [convWeightL_def, convWeightL_def]
      have hsym : (H z.2).indicator (fun _ ↦ (1 : ℝ)) z.1 =
          (H z.1).indicator (fun _ ↦ (1 : ℝ)) z.2 := by
        have heq : z.1 ∈ H z.2 ↔ z.2 ∈ H z.1 := by
          rw [hH_ball z.1, hH_ball z.2, Metric.mem_ball, Metric.mem_ball, dist_comm]
        by_cases h : z.1 ∈ H z.2
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (heq.mp h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt heq.mpr h)]
      rw [Prod.fst_swap, Prod.snd_swap, hsym, norm_sub_rev,
        show unitVec (z.1 - z.2) = -unitVec (z.2 - z.1) by rw [← neg_sub z.2 z.1, unitVec_neg],
        inner_neg_right]; ring
    linarith
  have hterm2 : ∫ z : E × E, W₁ z * v₀ z.1 * v₀ z.1 ∂ν = 0 := by
    rw [integral_prod _ hA₂_int, integral_ext_omega_eq hΩ_meas hA₂_int.integral_prod_left
      fun x hx ↦ by
        have heq : (fun y ↦ W₁ (x, y) * v₀ x * v₀ x) = fun _ ↦ 0 := by
          ext y; simp [v₀, Set.indicator_of_notMem hx]
        rw [heq, integral_zero]]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hmul : ∫ y, W₁ (x, y) * v₀ x * v₀ x ∂μ_ext =
        (∫ y, W₁ (x, y) ∂μ_ext) * (v₀ x * v₀ x) := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hmul]
    have hinner0 : ∫ y, W₁ (x, y) ∂μ_ext = 0 := by
      let φ : E → ℝ := fun s ↦ ⟪b₀, unitVec s⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖s‖
      have hcongr : (fun y ↦ W₁ (x, y)) = (H x).indicator (fun z ↦ φ (z - x)) := by
        ext y; dsimp only [W₁]; rw [convWeightL_def]
        by_cases hy : y ∈ H x <;> simp [φ, hy]
      have hHx_null : NullMeasurableSet (H x) μ_ext :=
        ((isInfluenceRegion_iff.mp hH).2.1 x).mono_ac
          Measure.restrict_le_self.absolutelyContinuous
      change ∫ y, W₁ (x, y) ∂μ_ext = 0
      rw [hcongr, integral_indicator₀ hHx_null, Measure.restrict_restrict₀ hHx_null,
        Set.inter_eq_left.mpr (((isInfluenceRegion_iff.mp hH).1 x).trans
          (ball_subset_extendedDomain hx)), hH_ball x,
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      have hind : (fun y : E ↦ (Metric.ball x δ).indicator (fun z ↦ φ (z - x)) y) =
          fun y : E ↦ (Metric.ball (0 : E) δ).indicator φ (y - x) := by
        ext y; by_cases hy : y ∈ Metric.ball x δ
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
            (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
            (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
      rw [hind]
      have hshift : ∫ y, (Metric.ball (0 : E) δ).indicator φ (y - x) =
          ∫ s, (Metric.ball (0 : E) δ).indicator φ s := by
        simpa [sub_eq_add_neg] using integral_add_right_eq_self (μ := (volume : Measure E))
          (fun s ↦ (Metric.ball (0 : E) δ).indicator φ s) (-x)
      rw [hshift]
      have hneg : ∫ s, (Metric.ball (0 : E) δ).indicator φ s =
          -(∫ s, (Metric.ball (0 : E) δ).indicator φ s) := by
        conv_lhs => rw [← integral_neg_eq_self (μ := (volume : Measure E))
          (fun s ↦ (Metric.ball (0 : E) δ).indicator φ s)]
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        by_cases hs : s ∈ Metric.ball (0 : E) δ
        · have hns : -s ∈ Metric.ball (0 : E) δ := by simpa [Metric.mem_ball] using hs
          rw [Set.indicator_of_mem hns, Set.indicator_of_mem hs]
          dsimp only [φ]; rw [unitVec_neg, norm_neg, inner_neg_right]; ring
        · have hns : -s ∉ Metric.ball (0 : E) δ := by simpa [Metric.mem_ball] using hs
          rw [Set.indicator_of_notMem hns, Set.indicator_of_notMem hs, neg_zero]
      linarith
    rw [hinner0, zero_mul]
  rw [nlConvectInner_eq_prod hΩ_meas hΩ_bdd hδ hη hγd hrel hH hb v v,
    integral_sub hA₁_int hA₂_int, hterm1, hterm2, sub_zero]

omit [Nontrivial E] in
/-- Exact upwind convection energy decomposition: for any admissible influence region and
$L^\infty$ velocity field, $(\mathbf{b} \cdot \mathcal{G}_\delta v, v)_{L^2(\Omega)}$ splits into
$-\frac{1}{2} \int_\Omega v(x)^2 \mathcal{D}_\delta(\mathbf{b})(x) \, dx$ plus the jump-dissipation
integral $\frac{1}{2} \int_{\widetilde{\Omega}_\delta \times \widetilde{\Omega}_\delta}
(v(y) - v(x))^2 (-W_1(x, y)) \, dx \, dy$. -/
theorem nlConvectInner_self_eq_upwind_decomp (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (∫ x in Ω, nlConvectField γ_conv δ H b v.toLp x * v.toLp x) =
      -(1 / 2 : ℝ) * (∫ x in Ω, (v.toLp x) ^ 2 * nlDivergence γ_conv δ H b x) +
        (1 / 2 : ℝ) * ∫ z : E × E,
          (v.toLp z.2 - v.toLp z.1) ^ 2 * (-convWeightL γ_conv δ H b z)
          ∂((volume.restrict (extendedDomain Ω δ)).prod
            (volume.restrict (extendedDomain Ω δ))) := by
  have hΩ_meas : MeasurableSet Ω := Fact.out
  have hΩ_bdd : Bornology.IsBounded Ω := Fact.out
  have hδ : 0 < δ := Fact.out
  have hγd : IsNonlocalDiffKernel E γ_diff := Fact.out
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  let v₀ := Ω.indicator v.toLp
  let W₁ := convWeightL γ_conv δ H b
  let W₂ := convWeightR γ_conv δ H b
  obtain ⟨hW1_m, hW2_m, hW_bdd⟩ := convWeights_meas_and_bdd (Ω := Ω) hδ hη hγd hrel hH hb
  have hW1_21 := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) v v Prod.snd Prod.fst (Or.inr rfl) (Or.inl rfl)
  have hW1_11 := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) v v Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
  have hW2_21 := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW2_m
    (hW_bdd.mono fun _ h ↦ h.2) v v Prod.snd Prod.fst (Or.inr rfl) (Or.inl rfl)
  have hW2_11 := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW2_m
    (hW_bdd.mono fun _ h ↦ h.2) v v Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
  have hW2_12 := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW2_m
    (hW_bdd.mono fun _ h ↦ h.2) v v Prod.fst Prod.snd (Or.inl rfl) (Or.inr rfl)
  have hW2_22 := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW2_m
    (hW_bdd.mono fun _ h ↦ h.2) v v Prod.snd Prod.snd (Or.inr rfl) (Or.inr rfl)
  have hLHS : (∫ x in Ω, nlConvectField γ_conv δ H b v.toLp x * v.toLp x) =
      -(∫ z : E × E, W₁ z * v₀ z.1 * v₀ z.1 + W₂ z * v₀ z.1 * v₀ z.2 ∂ν) := by
    rw [nlConvectInner_eq_neg_nlDivProd hΩ_meas hΩ_bdd hδ hη hγd hrel hH hb v v,
      nlDivProdInner_eq_prod hΩ_meas hΩ_bdd hδ hη hγd hrel hH hb v v]
  have havg : -(∫ z : E × E, W₁ z * v₀ z.1 * v₀ z.1 + W₂ z * v₀ z.1 * v₀ z.2 ∂ν) =
      (1 / 2 : ℝ) * ∫ z : E × E, (v₀ z.2 - v₀ z.1) * (W₁ z * v₀ z.1 + W₂ z * v₀ z.2) ∂ν := by
    have hswap_neg : -(∫ z : E × E, W₁ z * v₀ z.1 * v₀ z.1 + W₂ z * v₀ z.1 * v₀ z.2 ∂ν) =
        ∫ z : E × E, (W₁ z * v₀ z.1 + W₂ z * v₀ z.2) * v₀ z.2 ∂ν := by
      rw [← integral_prod_swap (fun z : E × E ↦ (W₁ z * v₀ z.1 + W₂ z * v₀ z.2) * v₀ z.2),
        ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [W₁, W₂]
      rw [Prod.fst_swap, Prod.snd_swap, (convWeight_swap γ_conv δ H b z).1,
        (convWeight_swap γ_conv δ H b z).2]; ring
    have hS1 : Integrable (fun z : E × E ↦
        -(W₁ z * v₀ z.1 * v₀ z.1 + W₂ z * v₀ z.1 * v₀ z.2)) ν :=
      (hW1_11.add hW2_12).neg
    have hS2 : Integrable (fun z : E × E ↦ (W₁ z * v₀ z.1 + W₂ z * v₀ z.2) * v₀ z.2) ν :=
      (hW1_21.add hW2_22).congr (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.add_apply, v₀, W₁, W₂]; ring)
    have hsum : 2 * -(∫ z : E × E, W₁ z * v₀ z.1 * v₀ z.1 + W₂ z * v₀ z.1 * v₀ z.2 ∂ν) =
        ∫ z : E × E, (v₀ z.2 - v₀ z.1) * (W₁ z * v₀ z.1 + W₂ z * v₀ z.2) ∂ν := by
      calc 2 * -(∫ z : E × E, W₁ z * v₀ z.1 * v₀ z.1 + W₂ z * v₀ z.1 * v₀ z.2 ∂ν)
          = (∫ z : E × E, (W₁ z * v₀ z.1 + W₂ z * v₀ z.2) * v₀ z.2 ∂ν) +
              (∫ z : E × E, -(W₁ z * v₀ z.1 * v₀ z.1 + W₂ z * v₀ z.1 * v₀ z.2) ∂ν) := by
            rw [← hswap_neg, integral_neg]; ring
        _ = ∫ z : E × E, (v₀ z.2 - v₀ z.1) * (W₁ z * v₀ z.1 + W₂ z * v₀ z.2) ∂ν := by
            rw [← integral_add hS2 hS1]
            exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
    linarith
  have hInt_sym : Integrable (fun z : E × E ↦ v₀ z.2 * v₀ z.1 * (W₁ z + W₂ z)) ν :=
    (hW1_21.add hW2_21).congr (Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, v₀, W₁, W₂]; ring)
  have hInt_div : Integrable (fun z : E × E ↦ (v₀ z.1) ^ 2 * (W₁ z + W₂ z)) ν :=
    (hW1_11.add hW2_11).congr (Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, v₀, W₁, W₂]; ring)
  have hInt_sq : Integrable (fun z : E × E ↦ (v₀ z.2 - v₀ z.1) ^ 2 * W₂ z) ν :=
    ((hW2_22.sub (hW2_21.const_mul 2)).add hW2_11).congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, v₀, W₂]; ring)
  have hsplit : ∫ z : E × E, (v₀ z.2 - v₀ z.1) * (W₁ z * v₀ z.1 + W₂ z * v₀ z.2) ∂ν =
      ((∫ z : E × E, v₀ z.2 * v₀ z.1 * (W₁ z + W₂ z) ∂ν) -
        ∫ z : E × E, (v₀ z.1) ^ 2 * (W₁ z + W₂ z) ∂ν) +
        ∫ z : E × E, (v₀ z.2 - v₀ z.1) ^ 2 * W₂ z ∂ν := by
    have hInt_diff : Integrable (fun z : E × E ↦
        v₀ z.2 * v₀ z.1 * (W₁ z + W₂ z) - (v₀ z.1) ^ 2 * (W₁ z + W₂ z)) ν :=
      hInt_sym.sub hInt_div
    have heq : (fun z : E × E ↦ (v₀ z.2 - v₀ z.1) * (W₁ z * v₀ z.1 + W₂ z * v₀ z.2)) =
        fun z : E × E ↦ (v₀ z.2 * v₀ z.1 * (W₁ z + W₂ z) - (v₀ z.1) ^ 2 * (W₁ z + W₂ z)) +
          (v₀ z.2 - v₀ z.1) ^ 2 * W₂ z := by
      ext z; ring
    rw [heq, integral_add hInt_diff hInt_sq, integral_sub hInt_sym hInt_div]
  have hsym_zero : ∫ z : E × E, v₀ z.2 * v₀ z.1 * (W₁ z + W₂ z) ∂ν = 0 := by
    have hswap : ∫ z : E × E, v₀ z.2 * v₀ z.1 * (W₁ z + W₂ z) ∂ν =
        -(∫ z : E × E, v₀ z.2 * v₀ z.1 * (W₁ z + W₂ z) ∂ν) := by
      conv_lhs => rw [← integral_prod_swap (fun z : E × E ↦ v₀ z.2 * v₀ z.1 * (W₁ z + W₂ z))]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [W₁, W₂]
      rw [Prod.fst_swap, Prod.snd_swap, (convWeight_swap γ_conv δ H b z).1,
        (convWeight_swap γ_conv δ H b z).2]; ring
    linarith
  have hsq_swap : ∫ z : E × E, (v₀ z.2 - v₀ z.1) ^ 2 * W₂ z ∂ν =
      ∫ z : E × E, (v.toLp z.2 - v.toLp z.1) ^ 2 * (-W₁ z) ∂ν := by
    rw [← integral_prod_swap (fun z : E × E ↦ (v₀ z.2 - v₀ z.1) ^ 2 * W₂ z)]
    have hv_ae := indicator_ae_eq_toLp hΩ_meas v
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv_ae,
      Measure.quasiMeasurePreserving_snd.ae hv_ae] with z hz1 hz2
    dsimp only [v₀, W₁, W₂]
    rw [Prod.fst_swap, Prod.snd_swap, (convWeight_swap γ_conv δ H b z).2, hz1, hz2]; ring
  have hdiv_eq := nlDivergence_inner_sq_eq_prod hΩ_meas hΩ_bdd hδ hη hγd hrel hH hb v
  rw [hLHS, havg, hsplit, hsym_zero, hsq_swap, ← hdiv_eq]
  ring

omit [Nontrivial E] in
/-- Convection nonnegativity under `IsHemisphericalUpwindVelocity`:
$0 \le (\mathbf{b} \cdot \mathcal{G}_\delta v, v)_{L^2(\Omega)}$ for every
$v \in S_\delta(\Omega)$. -/
theorem confusionBilin_convect_self_nonneg_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    0 ≤ ∫ x in Ω, nlConvectField γ_conv δ H b v.toLp x * v.toLp x := by
  have hγd : IsNonlocalDiffKernel E γ_diff := Fact.out
  rw [nlConvectInner_self_eq_upwind_decomp E Ω δ η γ_conv γ_diff H b hη hrel
    hupw.isInfluenceRegion hupw.memLp_top v]
  have hdiv_le : ∫ x in Ω, (v.toLp x) ^ 2 * nlDivergence γ_conv δ H b x ≤ 0 := by
    have hnn : 0 ≤ ∫ x in Ω, -((v.toLp x) ^ 2 * nlDivergence γ_conv δ H b x) :=
      integral_nonneg_of_ae (hupw.nlDivergence_nonpos.mono fun x hx ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx))
    rw [integral_neg] at hnn
    linarith
  have hjump_nn : 0 ≤ ∫ z : E × E,
      (v.toLp z.2 - v.toLp z.1) ^ 2 * (-convWeightL γ_conv δ H b z)
      ∂((volume.restrict (extendedDomain Ω δ)).prod
        (volume.restrict (extendedDomain Ω δ))) := by
    refine integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) ?_
    rw [convWeightL_def]
    by_cases hz : z.2 ∈ H z.1
    · have hup : 0 < -⟪b z.1, z.2 - z.1⟫_ℝ := ((hupw.stencil_eq z.1) ▸ hz).2
      have hinner_le : ⟪b z.1, unitVec (z.2 - z.1)⟫_ℝ ≤ 0 := by
        rw [unitVec_def, real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (neg_pos.mp hup).le
      have hK_nn := nonlocalConvKernelScaled_nonneg_of_rel hη hγd hrel (δ := δ)
        (norm_nonneg (z.2 - z.1))
      rw [Set.indicator_of_mem hz, one_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hinner_le hK_nn)
    · simp [Set.indicator_of_notMem hz]
  linarith

/-! ### Explicit Optimal Test Norm Formulas and Definiteness -/

/-- Explicit squared optimal test norm under `IsCentralVelocity`:
$\|v\|_{\mathrm{opt}, V}^2 = \varepsilon^2 \|v\|^2 + (\mathcal{D}_\delta(\mathbf{b} v),
(-\mathcal{L}_\delta)^{-1}\mathcal{D}_\delta(\mathbf{b} v))_{L^2(\Omega)}$. -/
theorem confusionOptimalTestNorm_sq_eq_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) (ε : ℝ)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε).optimalTestNorm v ^ 2 =
      ε ^ 2 * ‖v‖ ^ 2 +
        ∫ x in Ω, (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
          hcent.memLp_top v) x *
          (invNegL E Ω δ γ_diff (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel
            hcent.isInfluenceRegion hcent.memLp_top v)).toLp x := by
  rw [confusionOptimalTestNorm_sq_eq,
    confusionBilin_convect_self_eq_zero_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent v,
    mul_zero, add_zero]

/-- Explicit squared optimal test norm under `IsHemisphericalUpwindVelocity`:
$\|v\|_{\mathrm{opt}, V}^2 = \varepsilon^2 \|v\|^2 + 2\varepsilon (\mathbf{b} \cdot
\mathcal{G}_\delta v, v)_{L^2(\Omega)} + (\mathcal{D}_\delta(\mathbf{b} v),
(-\mathcal{L}_\delta)^{-1}\mathcal{D}_\delta(\mathbf{b} v))_{L^2(\Omega)}$. -/
theorem confusionOptimalTestNorm_sq_eq_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) (ε : ℝ)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε).optimalTestNorm v ^ 2 =
      ε ^ 2 * ‖v‖ ^ 2 +
        2 * ε * (∫ x in Ω, nlConvectField γ_conv δ H b v.toLp x * v.toLp x) +
        ∫ x in Ω, (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
          hupw.memLp_top v) x *
          (invNegL E Ω δ γ_diff (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel
            hupw.isInfluenceRegion hupw.memLp_top v)).toLp x :=
  confusionOptimalTestNorm_sq_eq E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
    hupw.memLp_top ε v

/-- Coercive lower bound $\varepsilon \|v\| \le \|v\|_{\mathrm{opt}, V}$ under
`IsCentralVelocity`. -/
theorem le_confusionOptimalTestNorm_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) (ε : ℝ)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    ε * ‖v‖ ≤ (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε).optimalTestNorm v := by
  let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
    hcent.memLp_top ε
  have hsq : (ε * ‖v‖) ^ 2 ≤ B.optimalTestNorm v ^ 2 := by
    rw [mul_pow, confusionOptimalTestNorm_sq_eq_of_central E Ω δ η γ_conv γ_diff H b hη hrel
      hcent ε v]
    linarith [invNegL_self_inner_nonneg E Ω δ γ_diff
      (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion hcent.memLp_top v)]
  exact le_of_sq_le_sq hsq (B.optimalTestNorm_nonneg v)

/-- Coercive lower bound $\varepsilon \|v\| \le \|v\|_{\mathrm{opt}, V}$ for $\varepsilon > 0$
under `IsHemisphericalUpwindVelocity`. -/
theorem le_confusionOptimalTestNorm_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    ε * ‖v‖ ≤ (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε).optimalTestNorm v := by
  let B := confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
    hupw.memLp_top ε
  have hconv := confusionBilin_convect_self_nonneg_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
    hupw v
  have hinv := invNegL_self_inner_nonneg E Ω δ γ_diff
    (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion hupw.memLp_top v)
  have hsq : (ε * ‖v‖) ^ 2 ≤ B.optimalTestNorm v ^ 2 := by
    rw [mul_pow, confusionOptimalTestNorm_sq_eq_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel
      hupw ε v]
    nlinarith
  exact le_of_sq_le_sq hsq (B.optimalTestNorm_nonneg v)

/-- Norm definiteness $\|v\|_{\mathrm{opt}, V} = 0 \iff v = 0$ for $\varepsilon > 0$ under
`IsCentralVelocity`. -/
theorem confusionOptimalTestNorm_eq_zero_iff_of_central (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hcent : IsCentralVelocity δ H b) {ε : ℝ} (hε : 0 < ε)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hcent.isInfluenceRegion
      hcent.memLp_top ε).optimalTestNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [hv, optimalTestNorm_apply]⟩
  have hle := le_confusionOptimalTestNorm_of_central E Ω δ η γ_conv γ_diff H b hη hrel hcent ε v
  rw [h0] at hle
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hε) (norm_nonneg v))

/-- Norm definiteness $\|v\|_{\mathrm{opt}, V} = 0 \iff v = 0$ for $\varepsilon > 0$ under
`IsHemisphericalUpwindVelocity`. -/
theorem confusionOptimalTestNorm_eq_zero_iff_of_upwind (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hupw : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {ε : ℝ} (hε : 0 < ε)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hupw.isInfluenceRegion
      hupw.memLp_top ε).optimalTestNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [hv, optimalTestNorm_apply]⟩
  have hle := le_confusionOptimalTestNorm_of_upwind E Ω δ η γ_conv γ_diff H b hη hrel hupw hε v
  rw [h0] at hle
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hε) (norm_nonneg v))

end OptimalTestNormAndConvection

end Papers.arxiv_2107_07080

end
