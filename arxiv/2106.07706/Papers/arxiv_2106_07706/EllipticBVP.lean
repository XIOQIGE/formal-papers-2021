module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2106_07706.Defs

import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
import Papers.arxiv_2106_07706.MatrixRandomField
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Deterministic Linear Elasticity Boundary Value Problem and Voigt Contractions

Deterministic Hilbert-space strain geometry on `ℋ = H¹₀(Ω; ℝ³)`, Korn-Poincaré coercivity,
vanishing mean weak strain on bounded open domains, fourth-order Voigt-tensor contraction
identities, Frobenius/Voigt norm equivalences, the canonical affine boundary displacement lift
`ũ₀^{ℓ r} ∈ H¹(Ω; ℝ³)`, and continuous elastic bilinear and linear forms for heterogeneous
`6 × 6` Voigt matrix fields in Sections 5.1, 5.3, and 5.4 of Christian Soize, *Stochastic elliptic
operators defined by non-gaussian random fields with uncertain spectrum* (`arXiv:2106.07706v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.strainInner`, `Papers.arxiv_2106_07706.strainNorm`,
  `Papers.arxiv_2106_07706.strainInner_eq_integral_frobeniusInner`,
  `Papers.arxiv_2106_07706.strainNorm_korn_poincare_coercive`,
  `Papers.arxiv_2106_07706.strain_integral_sobolevSymmStrainL_eq_zero`:
  strain inner product and norm on `ℋ = H¹₀(Ω; ℝ³)`, Frobenius integral representations,
  Korn-Poincaré coercivity, definiteness, and vanishing mean strain on bounded domains.
* `Papers.arxiv_2106_07706.voigt_tensor_contraction`,
  `Papers.arxiv_2106_07706.voigt_row_contraction`,
  `Papers.arxiv_2106_07706.frobeniusNorm_sq_le_norm_strainVoigtVec_sq`,
  `Papers.arxiv_2106_07706.norm_strainVoigtVec_sq_le_two_mul_frobeniusNorm_sq`,
  `Papers.arxiv_2106_07706.sum_elasticityTensorOfMatrix_sq_le`:
  Voigt-tensor contractions and norm equivalences between fourth-order elasticity tensors and
  `6 × 6` Voigt matrices.
* `Papers.arxiv_2106_07706.affineBoundaryFun`,
  `Papers.arxiv_2106_07706.affineBoundaryStrainMatrix`,
  `Papers.arxiv_2106_07706.affineBoundaryDisp`,
  `Papers.arxiv_2106_07706.sum_elasticityTensor_mul_affineStrain`:
  canonical affine boundary displacement lift `ũ₀^{ℓ r}` in `H¹(Ω; ℝ³)` with constant symmetric
  strain `ε_{pq}(ũ₀^{ℓ r}) = (δ_{pℓ} δ_{qr} + δ_{pr} δ_{qℓ}) / 2`.
* `Papers.arxiv_2106_07706.elasticBilinearFormOfField`,
  `Papers.arxiv_2106_07706.elasticLinearFormOfField`,
  `Papers.arxiv_2106_07706.elasticBilinearFormOfField_strain_coercive`,
  `Papers.arxiv_2106_07706.elasticBilinearFormOfField_eq_elasticLinearFormOfField_iff`,
  `Papers.arxiv_2106_07706.elasticFormOfField_diff_strainNorm_le`:
  continuous elastic bilinear and linear forms, Rayleigh coercivity, inhomogeneous-to-homogeneous
  variational equivalence, and strain-norm perturbation stability.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 929–1113):
  Sections 5.1, 5.3, and 5.4, and row Frobenius inequalities (lines 1072–1073).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes in other modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Bornology Filter MeasureTheory Real Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Hilbert Space `ℋ = H¹₀(Ω; ℝ³)`, Strain Inner Product, Korn, and Zero-Mean Strain -/

private abbrev StrainLp (Ω : Opens Space3) : Type :=
  PiLp 2 fun _ : Fin 3 ↦ PiLp 2 fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Ω : Set Space3))

/-- Strain inner product `⟨u, v⟩_ℋ = ⟨ε(u), ε(v)⟩_{L²(Ω; ℝ^{3×3})}` on `ℋ = H¹₀(Ω; ℝ³)`. -/
def strainInner (Ω : Opens Space3) (u v : TauCeti.PDE.SobolevH10Vec Ω) : ℝ :=
  ⟪TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u),
    TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v)⟫_ℝ

theorem strainInner_def (Ω : Opens Space3) (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainInner Ω u v =
      ⟪TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u),
        TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v)⟫_ℝ := by
  unfold strainInner; rfl

/-- Symmetry `⟨u, v⟩_ℋ = ⟨v, u⟩_ℋ` of the strain inner product. -/
theorem strainInner_symm (Ω : Opens Space3) (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainInner Ω u v = strainInner Ω v u :=
  real_inner_comm _ _

/-- Strain norm `‖v‖_ℋ = ‖ε(v)‖_{L²(Ω; ℝ^{3×3})}` on `ℋ = H¹₀(Ω; ℝ³)`. -/
def strainNorm (Ω : Opens Space3) (v : TauCeti.PDE.SobolevH10Vec Ω) : ℝ :=
  ‖TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v)‖

theorem strainNorm_def (Ω : Opens Space3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainNorm Ω v = ‖TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v)‖ := by
  unfold strainNorm; rfl

/-- Nonnegativity `0 ≤ ‖v‖_ℋ` of the strain norm. -/
theorem strainNorm_nonneg (Ω : Opens Space3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    0 ≤ strainNorm Ω v := norm_nonneg _

/-- Quadratic identity `‖v‖_ℋ² = ⟨v, v⟩_ℋ` relating the strain norm and strain inner product. -/
theorem strainNorm_sq_eq_strainInner (Ω : Opens Space3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainNorm Ω v ^ 2 = strainInner Ω v v := (real_inner_self_eq_norm_sq _).symm

@[simp]
theorem strainNorm_zero (Ω : Opens Space3) : strainNorm Ω 0 = 0 := by simp [strainNorm_def]

/-- Invariance `‖-v‖_ℋ = ‖v‖_ℋ` of the strain norm under negation. -/
theorem strainNorm_neg (Ω : Opens Space3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainNorm Ω (-v) = strainNorm Ω v := by simp [strainNorm_def]

private theorem strainLp_inner_eq_integral {Ω : Opens Space3} (E₁ E₂ : StrainLp Ω) :
    ⟪E₁, E₂⟫_ℝ = ∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q : Fin 3, E₁ p q x * E₂ p q x := by
  have hint : ∀ p q : Fin 3,
      Integrable (fun x ↦ E₁ p q x * E₂ p q x) (volume.restrict (Ω : Set Space3)) :=
    fun p q ↦ (Lp.memLp (E₁ p q)).integrable_mul (Lp.memLp (E₂ p q))
  have h1 : ⟪E₁, E₂⟫_ℝ = ∑ p : Fin 3, ∑ q : Fin 3, ⟪E₁ p q, E₂ p q⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun p _ ↦ PiLp.inner_apply (E₁ p) (E₂ p)
  have h2 : ∀ p q : Fin 3, ⟪E₁ p q, E₂ p q⟫_ℝ = ∫ x in (Ω : Set Space3), E₁ p q x * E₂ p q x := by
    intro p q; rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1]; simp_rw [h2]
  have hp : ∀ p : Fin 3, (∑ q : Fin 3, ∫ x in (Ω : Set Space3), E₁ p q x * E₂ p q x) =
      ∫ x in (Ω : Set Space3), ∑ q : Fin 3, E₁ p q x * E₂ p q x := fun p ↦
    (integral_finsetSum Finset.univ fun q _ ↦ hint p q).symm
  simp_rw [hp]
  exact (integral_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ hint p q).symm

private theorem strainLp_inner_eq_frobenius {Ω : Opens Space3} (E₁ E₂ : StrainLp Ω) :
    ⟪E₁, E₂⟫_ℝ = ∫ x in (Ω : Set Space3),
      frobeniusInner (Matrix.of fun p q ↦ E₁ p q x) (Matrix.of fun p q ↦ E₂ p q x) := by
  rw [strainLp_inner_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [frobeniusInner_apply, Matrix.of_apply]

private theorem strainLp_norm_sq_eq_frobenius {Ω : Opens Space3} (E : StrainLp Ω) :
    ‖E‖ ^ 2 = ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun p q ↦ E p q x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, strainLp_inner_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [frobeniusNorm_sq]; simp_rw [Matrix.of_apply, sq]

/-- Coordinate integral representation `⟨u, v⟩_ℋ = ∫_Ω ∑_{p,q} ε_{pq}(u)(x) ε_{pq}(v)(x) dx`. -/
theorem strainInner_eq_integral_sum (Ω : Opens Space3) (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainInner Ω u v =
      ∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q : Fin 3,
        TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q x *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) p q x :=
  strainLp_inner_eq_integral _ _

/-- Frobenius integral representation `⟨u, v⟩_ℋ = ∫_Ω ⟨[ε(u)(x)], [ε(v)(x)]⟩_F dx`. -/
theorem strainInner_eq_integral_frobeniusInner (Ω : Opens Space3)
    (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainInner Ω u v =
      ∫ x in (Ω : Set Space3),
        frobeniusInner
          (Matrix.of fun p q ↦
            TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q x)
          (Matrix.of fun p q ↦
            TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) p q x) :=
  strainLp_inner_eq_frobenius _ _

/-- Frobenius integral representation `‖v‖_ℋ² = ∫_Ω ‖[ε(v)(x)]‖_F² dx`. -/
theorem strainNorm_sq_eq_integral_frobeniusNorm_sq (Ω : Opens Space3)
    (v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainNorm Ω v ^ 2 =
      ∫ x in (Ω : Set Space3),
        frobeniusNorm
          (Matrix.of fun p q ↦
            TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) p q x) ^ 2 :=
  strainLp_norm_sq_eq_frobenius _

/-- Continuous embedding bound `‖v‖_ℋ ≤ ‖v‖_{H¹₀}` for all `v ∈ H¹₀(Ω; ℝ³)`. -/
theorem strainNorm_le_norm (Ω : Opens Space3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    strainNorm Ω v ≤ ‖v‖ := by
  rw [strainNorm_def]
  refine (TauCeti.PDE.norm_sobolevSymmStrainL_le_norm_sobolevGradL _).trans
    (le_of_sq_le_sq ?_ (norm_nonneg v))
  have hsq := TauCeti.PDE.norm_sobolevH1Vec_sq_eq (TauCeti.PDE.sobolevH10VecInclL v)
  rw [TauCeti.PDE.norm_sobolevH10VecInclL] at hsq
  linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL v)‖]

/-- Korn-Poincaré coercivity on bounded `Ω ⊆ ℝ³`: `∃ C > 0, ∀ v, C ‖v‖_{H¹₀}² ≤ ‖v‖_ℋ²`. -/
theorem strainNorm_korn_poincare_coercive (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : TauCeti.PDE.SobolevH10Vec Ω, C * ‖v‖ ^ 2 ≤ strainNorm Ω v ^ 2 := by
  simpa only [strainNorm_def] using TauCeti.PDE.korn_poincare_coercive_H10 (Ω := Ω) hΩ

/-- Definiteness of `strainNorm` on bounded open sets `Ω ⊆ ℝ³`: `‖v‖_ℋ = 0 ↔ v = 0`. -/
theorem strainNorm_eq_zero_iff (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (v : TauCeti.PDE.SobolevH10Vec Ω) : strainNorm Ω v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by subst hv; exact strainNorm_zero Ω⟩
  obtain ⟨C, hC, hK⟩ := strainNorm_korn_poincare_coercive Ω hΩ
  have hle := hK v; rw [h0, zero_pow two_ne_zero] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hC) (sq_nonneg ‖v‖)))

/-- Every `w ∈ W^{1,2}_0(Ω)` on bounded `Ω ⊆ ℝ³` has zero-mean weak partial derivatives. -/
theorem strain_integral_w1pPartialDerivL_w1p0_eq_zero (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (j : Fin 3) (w : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set Space3), TauCeti.PDE.w1pPartialDerivL j (w : TauCeti.W1p volume Ω 2) x = 0 := by
  have hfin : volume (Ω : Set Space3) < ⊤ := hΩ.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := ⟨by simpa using hfin⟩
  let μ := volume.restrict (Ω : Set Space3); let oneLp : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hinner : ∀ f : Lp ℝ 2 μ, ⟪f, oneLp⟫_ℝ = ∫ x in (Ω : Set Space3), f x := fun f ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx; rw [hx]; simp [RCLike.inner_apply]
  rw [← hinner]
  have hs : IsClosed {u : TauCeti.W1p volume Ω 2 |
      ⟪TauCeti.PDE.w1pPartialDerivL j u, oneLp⟫_ℝ = 0} :=
    isClosed_eq (Continuous.inner (TauCeti.PDE.w1pPartialDerivL j).continuous continuous_const)
      continuous_const
  refine TauCeti.w1p0Submodule_subset_of_isClosed hs (fun φ ↦ ?_) w.2
  dsimp only [mem_ofPred_eq]; rw [hinner]
  let ej : Space3 := EuclideanSpace.single j (1 : ℝ)
  let c1 : TauCeti.W1p volume Ω 2 := TauCeti.PDE.constW1p hfin (1 : ℝ)
  have hibp := (TauCeti.mem_w1pSubmodule_iff c1.1).mp c1.2 φ ej
  have hgrad0 : TauCeti.Sobolev1JetLp.gradient c1.1 = 0 := by
    rw [← TauCeti.W1p.gradient_coe]; exact TauCeti.PDE.gradient_constW1p hfin (1 : ℝ)
  have hval1 : TauCeti.Sobolev1JetLp.value c1.1 =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    rw [← TauCeti.W1p.value_coe]; exact TauCeti.PDE.value_constW1p_ae hfin (1 : ℝ)
  refine (integral_congr_ae ?_).trans hibp
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j
      (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ),
    TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ, hval1,
    hgrad0 ▸ Lp.coeFn_zero Space3 2 μ] with x hx1 hx2 h2 h3
  rw [hx1, TauCeti.W1p.gradient_ofTestFunctionₗ, hx2,
    TauCeti.Sobolev1JetLp.candidateWeakFDeriv_apply, h2, h3]
  have hdiff : DifferentiableAt ℝ (φ : Space3 → ℝ) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hgrad : ⟪∇ (φ : Space3 → ℝ) x, ej⟫_ℝ = fderiv ℝ (φ : Space3 → ℝ) x ej := by
    have h := congrArg (fun L : StrongDual ℝ Space3 ↦ L ej)
      (toDual_gradient (f := (φ : Space3 → ℝ)) (x := x))
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  rw [hgrad, hdiff.lineDeriv_eq_fderiv]; simp

/-- Zero-mean weak strain theorem: on bounded `Ω ⊆ ℝ³`, every `v ∈ H¹₀(Ω; ℝ³)` satisfies
`∫_Ω ε_{pq}(v)(x) dx = 0` for all `p, q ∈ Fin 3`. -/
theorem strain_integral_sobolevSymmStrainL_eq_zero (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (v : TauCeti.PDE.SobolevH10Vec Ω) (p q : Fin 3) :
    ∫ x, TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) p q x
      ∂(volume.restrict (Ω : Set Space3)) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := ⟨by simpa using hΩ.measure_lt_top⟩
  let μ := volume.restrict (Ω : Set Space3); let oneLp : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hinner : ∀ f : Lp ℝ 2 μ, ⟪f, oneLp⟫_ℝ = ∫ x, f x ∂μ := fun f ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx; rw [hx]; simp [RCLike.inner_apply]
  rw [← hinner, TauCeti.PDE.sobolevSymmStrainL_apply, inner_smul_left, inner_add_left]
  simp only [TauCeti.PDE.sobolevH10VecInclL_apply, RCLike.conj_to_real]
  rw [hinner, hinner, strain_integral_w1pPartialDerivL_w1p0_eq_zero Ω hΩ q (v p),
    strain_integral_w1pPartialDerivL_w1p0_eq_zero Ω hΩ p (v q)]; ring

/-! ### 2. Voigt-Tensor Contraction Identities and Strain/Matrix Norm Equivalences -/

/-- Entrywise bound `|A_{ij}| ≤ ‖A‖_F` by the Frobenius norm. -/
theorem abs_entry_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ frobeniusNorm A := by
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (frobeniusNorm_nonneg A)]
  refine Real.sqrt_le_sqrt ?_; rw [sq_abs, frobeniusNorm_sq]
  exact (Finset.single_le_sum (f := fun b : n ↦ A i b ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a : m ↦ ∑ b : n, A a b ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

@[simp]
theorem frobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℝ) = 0 := by
  rw [frobeniusNorm_def, frobeniusInner_apply]; simp

/-- Continuity of the Frobenius norm on finite-dimensional real matrix spaces. -/
theorem continuous_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (frobeniusNorm : Matrix m n ℝ → ℝ) := by
  have heq : (frobeniusNorm : Matrix m n ℝ → ℝ) =
      fun A ↦ √(∑ i : m, ∑ j : n, A i j * A i j) := by
    ext A; rw [frobeniusNorm_def, frobeniusInner_apply]
  rw [heq]; fun_prop

/-- Pointwise symmetry of the `3 × 3` symmetric strain matrix evaluated at any `x ∈ ℝ³`. -/
theorem strain_matrix_isSymm {Ω : Opens Space3} (u : TauCeti.PDE.SobolevH1Vec Ω) (x : Space3) :
    (Matrix.of fun p q ↦ TauCeti.PDE.sobolevSymmStrainL u p q x).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [TauCeti.PDE.sobolevSymmStrainL_symm u q p]

private theorem voigtPair_eq_iff (i j : Fin 3) (k : Fin 6) :
    voigtPair i j = k ↔
      (i = (voigtEquiv.symm k).1.1 ∧ j = (voigtEquiv.symm k).1.2) ∨
      (i = (voigtEquiv.symm k).1.2 ∧ j = (voigtEquiv.symm k).1.1) := by
  rw [voigtPair_def, ← Equiv.eq_symm_apply, Subtype.ext_iff, Prod.ext_iff]
  have hle : (voigtEquiv.symm k).1.1 ≤ (voigtEquiv.symm k).1.2 := (voigtEquiv.symm k).2
  change (min i j = (voigtEquiv.symm k).1.1 ∧ max i j = (voigtEquiv.symm k).1.2) ↔ _
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
    refine ⟨Or.inl, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · have hle' : j ≤ i := h1 ▸ h2 ▸ hle
      have heq : i = j := le_antisymm hij hle'
      exact ⟨heq.trans h2, heq.symm.trans h1⟩
  · rw [min_eq_right hji, max_eq_left hji]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hle' : i ≤ j := h1 ▸ h2 ▸ hle
      have heq : j = i := le_antisymm hji hle'
      exact ⟨heq.trans h1, heq.symm.trans h2⟩
    · exact ⟨h2, h1⟩

private theorem voigt_fiber_sum {g : Fin 3 → Fin 3 → ℝ} (hg : ∀ i j, g j i = g i j) :
    ∑ i : Fin 3, ∑ j : Fin 3, g i j =
      ∑ k : Fin 6,
        (if (voigtEquiv.symm k).1.1 = (voigtEquiv.symm k).1.2 then (1 : ℝ) else 2) *
          g (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2 := by
  have hfiber : ∀ k : Fin 6,
      (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ voigtPair p.1 p.2 = k), g p.1 p.2) =
        (if (voigtEquiv.symm k).1.1 = (voigtEquiv.symm k).1.2 then (1 : ℝ) else 2) *
          g (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2 := by
    intro k; let a := (voigtEquiv.symm k).1.1; let b := (voigtEquiv.symm k).1.2
    have hset : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ voigtPair p.1 p.2 = k) =
        ({(a, b), (b, a)} : Finset (Fin 3 × Fin 3)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      exact voigtPair_eq_iff i j k
    rw [hset]
    by_cases heq : a = b
    · have hpair : ({(a, b), (b, a)} : Finset (Fin 3 × Fin 3)) = {(a, b)} := by ext p; simp [heq]
      rw [hpair, Finset.sum_singleton]; simp [a, b, heq]
    · rw [Finset.sum_pair (fun h ↦ heq (congrArg Prod.fst h)), hg a b]
      change g a b + g a b = (if a = b then (1 : ℝ) else 2) * g a b
      rw [ite_eq_right heq]; ring
  calc ∑ i : Fin 3, ∑ j : Fin 3, g i j
      = ∑ p : Fin 3 × Fin 3, g p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 ↦ g p.1 p.2)).symm
    _ = ∑ k : Fin 6,
          ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ voigtPair p.1 p.2 = k), g p.1 p.2 :=
        (Finset.sum_fiberwise_of_maps_to (g := fun p : Fin 3 × Fin 3 ↦ voigtPair p.1 p.2)
          (fun _ _ ↦ Finset.mem_univ _) (fun p : Fin 3 × Fin 3 ↦ g p.1 p.2)).symm
    _ = _ := Finset.sum_congr rfl fun k _ ↦ hfiber k

/-- Fundamental Voigt summation identity for symmetric `3 × 3` matrices. -/
theorem voigt_sum_mul_symm (f : Fin 6 → ℝ) {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) :
    ∑ i : Fin 3, ∑ j : Fin 3, f (voigtPair i j) * E i j =
      ∑ k : Fin 6, f k * strainVoigtVec E k := by
  have hsymm : ∀ i j : Fin 3, f (voigtPair j i) * E j i = f (voigtPair i j) * E i j := fun i j ↦ by
    rw [voigtPair_comm j i, show E j i = E i j from by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hE i) j]
  rw [voigt_fiber_sum hsymm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : voigtPair (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2 = k := by
    rw [voigtPair_of_le (voigtEquiv.symm k).2]; exact voigtEquiv.apply_symm_apply k
  rw [hk, strainVoigtVec_apply]; split_ifs <;> ring

/-- Fourth-order Voigt-tensor contraction identity:
`∑_{i,j,p,q} ℂ_{ijpq} E_{pq} E'_{ij} = ⟨[M] ω(E), ω(E')⟩₂`. -/
theorem voigt_tensor_contraction (M : Matrix (Fin 6) (Fin 6) ℝ)
    {E E' : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) (hE' : E'.IsSymm) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix M i j p q * E p q * E' i j =
      ⟪M.toEuclideanLin (strainVoigtVec E), strainVoigtVec E'⟫_ℝ := by
  have h1 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix M i j p q * E p q * E' i j =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (∑ b : Fin 6, M (voigtPair i j) b * strainVoigtVec E b) * E' i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hpull : (∑ p : Fin 3, ∑ q : Fin 3,
          elasticityTensorOfMatrix M i j p q * E p q * E' i j) =
        (∑ p : Fin 3, ∑ q : Fin 3, elasticityTensorOfMatrix M i j p q * E p q) * E' i j := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hpull]; congr 1; simp_rw [elasticityTensorOfMatrix_apply]
    exact voigt_sum_mul_symm (fun b ↦ M (voigtPair i j) b) hE
  rw [h1, voigt_sum_mul_symm (fun a ↦ ∑ b : Fin 6, M a b * strainVoigtVec E b) hE',
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, mul_comm]

/-- Row Voigt contraction for a general `6 × 6` matrix `M` and symmetric `3 × 3` matrix `E`. -/
theorem voigt_row_contraction_general (M : Matrix (Fin 6) (Fin 6) ℝ) (ℓ r : Fin 3)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) :
    ∑ i : Fin 3, ∑ j : Fin 3, elasticityTensorOfMatrix M ℓ r i j * E i j =
      ⟪M.toEuclideanLin (strainVoigtVec E), EuclideanSpace.single (voigtPair ℓ r) 1⟫_ℝ := by
  simp_rw [elasticityTensorOfMatrix_apply]
  rw [voigt_sum_mul_symm (fun k ↦ M (voigtPair ℓ r) k) hE, EuclideanSpace.inner_single_right]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Row Voigt contraction for a symmetric `6 × 6` matrix `M` and symmetric `3 × 3` matrix `E`. -/
theorem voigt_row_contraction {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.IsSymm) (ℓ r : Fin 3)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) :
    ∑ i : Fin 3, ∑ j : Fin 3, elasticityTensorOfMatrix M ℓ r i j * E i j =
      ⟪M.toEuclideanLin (EuclideanSpace.single (voigtPair ℓ r) 1), strainVoigtVec E⟫_ℝ := by
  rw [voigt_row_contraction_general M ℓ r hE, real_inner_comm,
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM, real_inner_comm]

/-- Lower norm comparison `‖E‖_F² ≤ ‖ω(E)‖₂²` for symmetric `3 × 3` strain matrices `E`. -/
theorem frobeniusNorm_sq_le_norm_strainVoigtVec_sq {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) :
    frobeniusNorm E ^ 2 ≤ ‖strainVoigtVec E‖ ^ 2 := by
  have hsymm : ∀ i j : Fin 3, E j i ^ 2 = E i j ^ 2 := fun i j ↦ by
    rw [show E j i = E i j from by simpa [Matrix.transpose_apply] using congrFun (congrFun hE i) j]
  rw [frobeniusNorm_sq, voigt_fiber_sum hsymm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, strainVoigtVec_apply]
  split_ifs <;> nlinarith [sq_nonneg (E (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2)]

/-- Upper norm comparison `‖ω(E)‖₂² ≤ 2 ‖E‖_F²` for symmetric `3 × 3` strain matrices `E`. -/
theorem norm_strainVoigtVec_sq_le_two_mul_frobeniusNorm_sq {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : E.IsSymm) : ‖strainVoigtVec E‖ ^ 2 ≤ 2 * frobeniusNorm E ^ 2 := by
  have hsymm : ∀ i j : Fin 3, E j i ^ 2 = E i j ^ 2 := fun i j ↦ by
    rw [show E j i = E i j from by simpa [Matrix.transpose_apply] using congrFun (congrFun hE i) j]
  rw [frobeniusNorm_sq, voigt_fiber_sum hsymm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, strainVoigtVec_apply]
  split_ifs <;> nlinarith [sq_nonneg (E (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2)]

/-- Row Frobenius bound `∑_{i,j} ℂ_{ℓ r i j}² ≤ 2 ∑_k [ℂ]_{voigt(ℓ,r), k}² ≤ 2 ‖[ℂ]‖_F²`. -/
theorem sum_elasticityTensorOfMatrix_sq_le (M : Matrix (Fin 6) (Fin 6) ℝ) (ℓ r : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, (elasticityTensorOfMatrix M ℓ r i j) ^ 2 ≤
      2 * ∑ k : Fin 6, (M (voigtPair ℓ r) k) ^ 2) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (elasticityTensorOfMatrix M ℓ r i j) ^ 2 ≤
      2 * frobeniusNorm M ^ 2) := by
  have hrow : ∑ i : Fin 3, ∑ j : Fin 3, (elasticityTensorOfMatrix M ℓ r i j) ^ 2 ≤
      2 * ∑ k : Fin 6, (M (voigtPair ℓ r) k) ^ 2 := by
    rw [voigt_fiber_sum (fun i j ↦ by rw [elasticityTensorOfMatrix_swap_right]), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : voigtPair (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2 = k := by
      rw [voigtPair_of_le (voigtEquiv.symm k).2]; exact voigtEquiv.apply_symm_apply k
    rw [elasticityTensorOfMatrix_apply, hk]
    split_ifs <;> nlinarith [sq_nonneg (M (voigtPair ℓ r) k)]
  refine ⟨hrow, hrow.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)⟩
  rw [frobeniusNorm_sq]
  exact Finset.single_le_sum (f := fun a : Fin 6 ↦ ∑ k : Fin 6, (M a k) ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (voigtPair ℓ r))

/-! ### 3. Affine Boundary Displacement Lift `ũ₀^{ℓ r}` -/

/-- Pointwise linear boundary displacement `ũ₀^{ℓ r}(x)_j = (δ_{jℓ} x_r + δ_{jr} x_ℓ) / 2`. -/
def affineBoundaryFun (ℓ r : Fin 3) (x : Space3) : Space3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ ((if j = ℓ then x r else 0) + (if j = r then x ℓ else 0)) / 2

theorem affineBoundaryFun_def (ℓ r : Fin 3) (x : Space3) :
    affineBoundaryFun ℓ r x = WithLp.toLp 2 fun j : Fin 3 ↦
      ((if j = ℓ then x r else 0) + (if j = r then x ℓ else 0)) / 2 := by
  unfold affineBoundaryFun; rfl

@[simp]
theorem affineBoundaryFun_apply (ℓ r : Fin 3) (x : Space3) (j : Fin 3) :
    affineBoundaryFun ℓ r x j = ((if j = ℓ then x r else 0) + (if j = r then x ℓ else 0)) / 2 := by
  unfold affineBoundaryFun; rfl

/-- Index symmetry `ũ₀^{r ℓ}(x) = ũ₀^{ℓ r}(x)` of the affine boundary displacement function. -/
theorem affineBoundaryFun_symm (ℓ r : Fin 3) (x : Space3) :
    affineBoundaryFun r ℓ x = affineBoundaryFun ℓ r x := by
  ext j; simp [affineBoundaryFun_apply, add_comm]

/-- Constant symmetric `3 × 3` strain `ε_{pq}(ũ₀^{ℓ r}) = (δ_{pℓ} δ_{qr} + δ_{pr} δ_{qℓ}) / 2`. -/
def affineBoundaryStrainMatrix (ℓ r : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun p q ↦ ((if p = ℓ ∧ q = r then (1 : ℝ) else 0) + (if p = r ∧ q = ℓ then (1 : ℝ) else 0)) / 2

theorem affineBoundaryStrainMatrix_def (ℓ r : Fin 3) :
    affineBoundaryStrainMatrix ℓ r = fun p q ↦
      ((if p = ℓ ∧ q = r then (1 : ℝ) else 0) + (if p = r ∧ q = ℓ then (1 : ℝ) else 0)) / 2 := by
  unfold affineBoundaryStrainMatrix; rfl

@[simp]
theorem affineBoundaryStrainMatrix_apply (ℓ r p q : Fin 3) :
    affineBoundaryStrainMatrix ℓ r p q =
      ((if p = ℓ ∧ q = r then (1 : ℝ) else 0) + (if p = r ∧ q = ℓ then (1 : ℝ) else 0)) / 2 := by
  unfold affineBoundaryStrainMatrix; rfl

/-- Index symmetry `ε(ũ₀^{r ℓ}) = ε(ũ₀^{ℓ r})` in `(ℓ, r)`. -/
theorem affineBoundaryStrainMatrix_symm (ℓ r : Fin 3) :
    affineBoundaryStrainMatrix r ℓ = affineBoundaryStrainMatrix ℓ r := by
  ext p q; simp [affineBoundaryStrainMatrix_apply, add_comm]

/-- Matrix symmetry `(affineBoundaryStrainMatrix ℓ r)ᵀ = affineBoundaryStrainMatrix ℓ r`. -/
theorem affineBoundaryStrainMatrix_isSymm (ℓ r : Fin 3) :
    (affineBoundaryStrainMatrix ℓ r).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, affineBoundaryStrainMatrix_apply]
  have h1 : (q = ℓ ∧ p = r) ↔ (p = r ∧ q = ℓ) := and_comm
  have h2 : (q = r ∧ p = ℓ) ↔ (p = ℓ ∧ q = r) := and_comm
  simp only [h1, h2, add_comm]

private theorem sum_ite_and_pair {α : Type*} [Fintype α] [DecidableEq α] (g : α → α → ℝ)
    (a b : α) :
    (∑ p : α, ∑ q : α, g p q * (if p = a ∧ q = b then (1 : ℝ) else 0)) = g a b := by
  have hinner : ∀ p : α, (∑ q : α, g p q * (if p = a ∧ q = b then (1 : ℝ) else 0)) =
      if p = a then g a b else 0 := fun p ↦ by
    by_cases hp : p = a
    · subst hp
      simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
    · simp [hp]
  simp_rw [hinner]; simp

/-- The Voigt vector of `affineBoundaryStrainMatrix ℓ r` equals the standard basis vector
`EuclideanSpace.single (voigtPair ℓ r) 1`. -/
theorem affineBoundaryStrainMatrix_strainVoigtVec (ℓ r : Fin 3) :
    strainVoigtVec (affineBoundaryStrainMatrix ℓ r) =
      EuclideanSpace.single (voigtPair ℓ r) 1 := by
  refine PiLp.ext fun k ↦ ?_
  have hsum := voigt_sum_mul_symm (fun m : Fin 6 ↦ if m = k then (1 : ℝ) else 0)
    (affineBoundaryStrainMatrix_isSymm ℓ r)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  rw [← hsum]
  have hsplit : (∑ p : Fin 3, ∑ q : Fin 3,
      if voigtPair p q = k then affineBoundaryStrainMatrix ℓ r p q else 0) =
      ((∑ p : Fin 3, ∑ q : Fin 3,
          (if voigtPair p q = k then (1 : ℝ) else 0) * (if p = ℓ ∧ q = r then (1 : ℝ) else 0)) +
        ∑ p : Fin 3, ∑ q : Fin 3,
          (if voigtPair p q = k then (1 : ℝ) else 0) *
            (if p = r ∧ q = ℓ then (1 : ℝ) else 0)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [affineBoundaryStrainMatrix_apply]; split_ifs <;> ring
  rw [hsplit, sum_ite_and_pair (fun p q ↦ if voigtPair p q = k then (1 : ℝ) else 0) ℓ r,
    sum_ite_and_pair (fun p q ↦ if voigtPair p q = k then (1 : ℝ) else 0) r ℓ,
    voigtPair_comm r ℓ, PiLp.single_apply]
  by_cases h : k = voigtPair ℓ r
  · subst h; simp
  · have h' : voigtPair ℓ r ≠ k := Ne.symm h; simp [h, h']

/-- Contracting a major-symmetric elasticity tensor `ℂ_{ijpq}` against `affineBoundaryStrainMatrix`
extracts `ℂ_{ℓ r i j}`. -/
theorem sum_elasticityTensor_mul_affineStrain {M : Matrix (Fin 6) (Fin 6) ℝ}
    (hM : M.IsSymm) (i j ℓ r : Fin 3) :
    ∑ p : Fin 3, ∑ q : Fin 3,
      elasticityTensorOfMatrix M i j p q * affineBoundaryStrainMatrix ℓ r p q =
        elasticityTensorOfMatrix M ℓ r i j := by
  have hsplit : ∑ p : Fin 3, ∑ q : Fin 3,
      elasticityTensorOfMatrix M i j p q * affineBoundaryStrainMatrix ℓ r p q =
      ((∑ p : Fin 3, ∑ q : Fin 3,
          elasticityTensorOfMatrix M i j p q * (if p = ℓ ∧ q = r then (1 : ℝ) else 0)) +
        ∑ p : Fin 3, ∑ q : Fin 3,
          elasticityTensorOfMatrix M i j p q * (if p = r ∧ q = ℓ then (1 : ℝ) else 0)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [affineBoundaryStrainMatrix_apply]; ring
  rw [hsplit, sum_ite_and_pair (elasticityTensorOfMatrix M i j) ℓ r,
    sum_ite_and_pair (elasticityTensorOfMatrix M i j) r ℓ,
    elasticityTensorOfMatrix_swap_right M i j ℓ r,
    elasticityTensorOfMatrix_major_symm hM ℓ r i j]; ring

/-- Coordinate function `x ↦ x_k` represented in `W^{1,2}(Ω)` on bounded `Ω ⊆ ℝ³`. -/
def affineCoordW1p (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (k : Fin 3) : TauCeti.W1p volume Ω 2 :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
    hΩ (EuclideanSpace.proj (𝕜 := ℝ) k)).choose

theorem affineCoordW1p_def (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (k : Fin 3) :
    affineCoordW1p Ω hΩ k =
      (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
        (p := 2) hΩ (EuclideanSpace.proj (𝕜 := ℝ) k)).choose := by
  unfold affineCoordW1p; rfl

private theorem affineCoordW1p_partialDeriv_ae (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (k q : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.PDE.w1pPartialDerivL q (affineCoordW1p Ω hΩ k) x = if k = q then (1 : ℝ) else 0 := by
  have hg := (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := Ω) (p := 2) hΩ (EuclideanSpace.proj (𝕜 := ℝ) k)).choose_spec.2
  have hdual : (InnerProductSpace.toDual ℝ Space3).symm (EuclideanSpace.proj (𝕜 := ℝ) k) =
      EuclideanSpace.single k (1 : ℝ) := by
    refine (InnerProductSpace.toDual ℝ Space3).injective ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae q (affineCoordW1p Ω hΩ k), hg]
    with x hx1 hx2
  rw [hx1]
  have hx2' : TauCeti.W1p.gradient (affineCoordW1p Ω hΩ k) x = EuclideanSpace.single k (1 : ℝ) := by
    simpa [affineCoordW1p, hdual] using hx2
  rw [hx2', EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, one_mul, PiLp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Canonical Sobolev lift `ũ₀^{ℓ r} ∈ H¹(Ω; ℝ³)` of the affine boundary displacement on bounded
open subsets `Ω ⊆ ℝ³`. -/
def affineBoundaryDisp (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (ℓ r : Fin 3) : TauCeti.PDE.SobolevH1Vec Ω :=
  WithLp.toLp 2 fun j : Fin 3 ↦ (1 / 2 : ℝ) •
    ((if j = ℓ then affineCoordW1p Ω hΩ r else 0) + (if j = r then affineCoordW1p Ω hΩ ℓ else 0))

theorem affineBoundaryDisp_def (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (ℓ r : Fin 3) :
    affineBoundaryDisp Ω hΩ ℓ r = WithLp.toLp 2 fun j : Fin 3 ↦ (1 / 2 : ℝ) •
      ((if j = ℓ then affineCoordW1p Ω hΩ r else 0) +
        (if j = r then affineCoordW1p Ω hΩ ℓ else 0)) := by
  unfold affineBoundaryDisp; rfl

/-- Index symmetry `ũ₀^{r ℓ} = ũ₀^{ℓ r}` in `H¹(Ω; ℝ³)`. -/
theorem affineBoundaryDisp_symm (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (ℓ r : Fin 3) : affineBoundaryDisp Ω hΩ r ℓ = affineBoundaryDisp Ω hΩ ℓ r := by
  refine PiLp.ext fun j ↦ ?_
  change (1 / 2 : ℝ) • ((if j = r then affineCoordW1p Ω hΩ ℓ else 0) +
      (if j = ℓ then affineCoordW1p Ω hΩ r else 0)) =
    (1 / 2 : ℝ) • ((if j = ℓ then affineCoordW1p Ω hΩ r else 0) +
      (if j = r then affineCoordW1p Ω hΩ ℓ else 0))
  rw [add_comm]

/-- Almost everywhere on `Ω`, component `j` of `affineBoundaryDisp Ω hΩ ℓ r` equals
`affineBoundaryFun ℓ r x j`. -/
theorem affineBoundaryDisp_value_ae (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (ℓ r j : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.W1p.value (affineBoundaryDisp Ω hΩ ℓ r j) x = affineBoundaryFun ℓ r x j := by
  let a : TauCeti.W1p volume Ω 2 := if j = ℓ then affineCoordW1p Ω hΩ r else 0
  let b : TauCeti.W1p volume Ω 2 := if j = r then affineCoordW1p Ω hΩ ℓ else 0
  have hval0 : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) x = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set Space3))
  have hcoord : ∀ k : Fin 3, ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.W1p.value (affineCoordW1p Ω hΩ k) x = x k := fun k ↦
    (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
      (p := 2) hΩ (EuclideanSpace.proj (𝕜 := ℝ) k)).choose_spec.1
  have ha : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.W1p.value a x = if j = ℓ then x r else 0 := by
    by_cases hj : j = ℓ <;> simp only [a, hj, ↓reduceIte]
    · exact hcoord r
    · exact hval0
  have hb : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.W1p.value b x = if j = r then x ℓ else 0 := by
    by_cases hj : j = r <;> simp only [b, hj, ↓reduceIte]
    · exact hcoord ℓ
    · exact hval0
  change ∀ᵐ x ∂volume.restrict (Ω : Set Space3), TauCeti.W1p.value ((1 / 2 : ℝ) • (a + b)) x = _
  filter_upwards [TauCeti.W1p.value_smul_ae (1 / 2 : ℝ) (a + b),
    TauCeti.W1p.value_add_ae a b, ha, hb] with x hsmul hadd hax hbx
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hax, hbx, smul_eq_mul, affineBoundaryFun_apply]
  ring

private theorem affineBoundaryDisp_partialDeriv_ae (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (ℓ r p q : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.PDE.w1pPartialDerivL q (affineBoundaryDisp Ω hΩ ℓ r p) x =
        affineBoundaryStrainMatrix ℓ r p q := by
  let a : TauCeti.W1p volume Ω 2 := if p = ℓ then affineCoordW1p Ω hΩ r else 0
  let b : TauCeti.W1p volume Ω 2 := if p = r then affineCoordW1p Ω hΩ ℓ else 0
  have hbranch : ∀ (c d : Fin 3),
      ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
        TauCeti.PDE.w1pPartialDerivL q (if p = c then affineCoordW1p Ω hΩ d else 0) x =
          if p = c ∧ q = d then (1 : ℝ) else 0 := fun c d ↦ by
    by_cases hp : p = c
    · simp only [hp, ↓reduceIte, true_and]
      filter_upwards [affineCoordW1p_partialDeriv_ae Ω hΩ d q] with x hx
      rw [hx]; exact if_congr eq_comm rfl rfl
    · simp only [hp, ↓reduceIte, false_and, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set Space3))
  have hcomp : TauCeti.PDE.w1pPartialDerivL q (affineBoundaryDisp Ω hΩ ℓ r p) =
      (1 / 2 : ℝ) • (TauCeti.PDE.w1pPartialDerivL q a + TauCeti.PDE.w1pPartialDerivL q b) := by
    change TauCeti.PDE.w1pPartialDerivL q ((1 / 2 : ℝ) • (a + b)) = _; rw [map_smul, map_add]
  rw [hcomp]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
      (TauCeti.PDE.w1pPartialDerivL q a + TauCeti.PDE.w1pPartialDerivL q b),
    Lp.coeFn_add (TauCeti.PDE.w1pPartialDerivL q a) (TauCeti.PDE.w1pPartialDerivL q b),
    hbranch ℓ r, hbranch r ℓ] with x hsmul hadd hax hbx
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hax, hbx, smul_eq_mul,
    affineBoundaryStrainMatrix_apply]; ring

/-- Almost everywhere on `Ω`, the symmetric strain of `affineBoundaryDisp Ω hΩ ℓ r` equals
`affineBoundaryStrainMatrix ℓ r`. -/
theorem affineBoundaryDisp_strain_ae (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (ℓ r p q : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.PDE.sobolevSymmStrainL (affineBoundaryDisp Ω hΩ ℓ r) p q x =
        affineBoundaryStrainMatrix ℓ r p q := by
  rw [TauCeti.PDE.sobolevSymmStrainL_apply]
  have hsymm := congrFun (congrFun (affineBoundaryStrainMatrix_isSymm ℓ r) p) q
  simp only [Matrix.transpose_apply] at hsymm
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
      (TauCeti.PDE.w1pPartialDerivL q (affineBoundaryDisp Ω hΩ ℓ r p) +
        TauCeti.PDE.w1pPartialDerivL p (affineBoundaryDisp Ω hΩ ℓ r q)),
    Lp.coeFn_add (TauCeti.PDE.w1pPartialDerivL q (affineBoundaryDisp Ω hΩ ℓ r p))
      (TauCeti.PDE.w1pPartialDerivL p (affineBoundaryDisp Ω hΩ ℓ r q)),
    affineBoundaryDisp_partialDeriv_ae Ω hΩ ℓ r p q,
    affineBoundaryDisp_partialDeriv_ae Ω hΩ ℓ r q p] with x hsmul hadd hpq hqp
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hpq, hqp, hsymm, smul_eq_mul]; ring

/-- Almost everywhere on `Ω`, the Voigt strain vector of `affineBoundaryDisp Ω hΩ ℓ r` equals
`EuclideanSpace.single (voigtPair ℓ r) 1`. -/
theorem affineBoundaryDisp_strainVoigtVec_ae (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (ℓ r : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      strainVoigtVec (Matrix.of fun p q ↦
          TauCeti.PDE.sobolevSymmStrainL (affineBoundaryDisp Ω hΩ ℓ r) p q x) =
        EuclideanSpace.single (voigtPair ℓ r) 1 := by
  filter_upwards [ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q : Fin 3 ↦
    affineBoundaryDisp_strain_ae Ω hΩ ℓ r p q] with x hx
  have hmat : (Matrix.of fun p q ↦
        TauCeti.PDE.sobolevSymmStrainL (affineBoundaryDisp Ω hΩ ℓ r) p q x) =
      affineBoundaryStrainMatrix ℓ r := by ext p q; exact hx p q
  rw [hmat, affineBoundaryStrainMatrix_strainVoigtVec]

/-! ### 4. General Elastic Bilinear and Linear Forms on `L²`-Strains and `ℋ` -/

private theorem aestronglyMeasurable_matrix_of_entries {α m n : Type*} [MeasurableSpace α]
    {μ : Measure α} [Finite m] [Finite n] {f : α → Matrix m n ℝ}
    (hf : ∀ i j, AEStronglyMeasurable (fun x ↦ f x i j) μ) : AEStronglyMeasurable f μ :=
  (continuous_matrix fun i j ↦
    (continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
        (hf i j).aemeasurable).aestronglyMeasurable

private theorem integrable_strainLp_bilinear_term (Ω : Opens Space3)
    {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (E₁ E₂ : StrainLp Ω) (i j p q : Fin 3) :
    Integrable (fun x ↦ elasticityTensorOfMatrix (c x) i j p q * E₁ p q x * E₂ i j x)
      (volume.restrict (Ω : Set Space3)) := by
  obtain ⟨M, hM⟩ := hc_bdd
  have hcm : AEStronglyMeasurable (fun x ↦ elasticityTensorOfMatrix (c x) i j p q)
      (volume.restrict (Ω : Set Space3)) := by
    simp only [elasticityTensorOfMatrix_apply]
    exact (continuous_id.matrix_elem (voigtPair i j) (voigtPair p q)).comp_aestronglyMeasurable
      hc_meas
  have hcb : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      ‖elasticityTensorOfMatrix (c x) i j p q‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, elasticityTensorOfMatrix_apply]
    exact (abs_entry_le_frobeniusNorm (c x) _ _).trans ((hM x hx).trans (le_max_left M 0))
  have hint := ((Lp.memLp (E₁ p q)).integrable_mul (Lp.memLp (E₂ i j))).bdd_mul hcm hcb
  exact hint.congr (Eventually.of_forall fun x ↦ by dsimp; ring)

private theorem integrable_strainLp_linear_term (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (E : StrainLp Ω) (ℓ r i j : Fin 3) :
    Integrable (fun x ↦ elasticityTensorOfMatrix (c x) ℓ r i j * E i j x)
      (volume.restrict (Ω : Set Space3)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := ⟨by simpa using hΩ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hc_bdd
  have hcm : AEStronglyMeasurable (fun x ↦ elasticityTensorOfMatrix (c x) ℓ r i j)
      (volume.restrict (Ω : Set Space3)) := by
    simp only [elasticityTensorOfMatrix_apply]
    exact (continuous_id.matrix_elem (voigtPair ℓ r) (voigtPair i j)).comp_aestronglyMeasurable
      hc_meas
  have hcb : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      ‖elasticityTensorOfMatrix (c x) ℓ r i j‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, elasticityTensorOfMatrix_apply]
    exact (abs_entry_le_frobeniusNorm (c x) _ _).trans ((hM x hx).trans (le_max_left M 0))
  exact ((Lp.memLp (E i j)).integrable one_le_two).bdd_mul hcm hcb

/-- Integrability of `x ↦ ℂ_{ℓ r p q}(x) ε_{pq}(u)(x)` over bounded `Ω ⊆ ℝ³` for any `u ∈ H¹(Ω; ℝ³)`
and measurable bounded `6 × 6` Voigt matrix field `c`. -/
theorem integrable_elasticityTensor_mul_strain (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (u : TauCeti.PDE.SobolevH1Vec Ω) (ℓ r p q : Fin 3) :
    Integrable
      (fun x ↦ elasticityTensorOfMatrix (c x) ℓ r p q * TauCeti.PDE.sobolevSymmStrainL u p q x)
      (volume.restrict (Ω : Set Space3)) :=
  integrable_strainLp_linear_term Ω hΩ hc_meas hc_bdd (TauCeti.PDE.sobolevSymmStrainL u) ℓ r p q

/-- Integrability of `x ↦ ℂ_{i j p q}(x) ε_{pq}(u)(x) ε_{ij}(v)(x)` over `Ω ⊆ ℝ³` for any
`u, v ∈ H¹(Ω; ℝ³)` and measurable bounded `6 × 6` Voigt matrix field `c`. -/
theorem integrable_elasticityTensor_mul_strain_mul_strain (Ω : Opens Space3)
    {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (u v : TauCeti.PDE.SobolevH1Vec Ω) (i j p q : Fin 3) :
    Integrable
      (fun x ↦ elasticityTensorOfMatrix (c x) i j p q *
        TauCeti.PDE.sobolevSymmStrainL u p q x * TauCeti.PDE.sobolevSymmStrainL v i j x)
      (volume.restrict (Ω : Set Space3)) :=
  integrable_strainLp_bilinear_term Ω hc_meas hc_bdd
    (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) i j p q

private theorem memLp_frobeniusNorm_strainLp (Ω : Opens Space3) (E : StrainLp Ω) :
    MemLp (fun x ↦ frobeniusNorm (Matrix.of fun p q ↦ E p q x))
      2 (volume.restrict (Ω : Set Space3)) ∧
    ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun p q ↦ E p q x) ^ 2 = ‖E‖ ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x ↦ frobeniusNorm (Matrix.of fun p q ↦ E p q x))
      (volume.restrict (Ω : Set Space3)) :=
    continuous_frobeniusNorm.comp_aestronglyMeasurable
      (aestronglyMeasurable_matrix_of_entries fun p q ↦ (Lp.memLp (E p q)).aestronglyMeasurable)
  have hsq_eq : (fun x ↦ frobeniusNorm (Matrix.of fun p q ↦ E p q x) ^ 2) =
      fun x ↦ ∑ p : Fin 3, ∑ q : Fin 3, (E p q x) ^ 2 := by
    ext x; rw [frobeniusNorm_sq]; rfl
  have hsq_int : Integrable (fun x ↦ frobeniusNorm (Matrix.of fun p q ↦ E p q x) ^ 2)
      (volume.restrict (Ω : Set Space3)) := by
    rw [hsq_eq]
    exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
      ((Lp.memLp (E p q)).norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  exact ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq_int, (strainLp_norm_sq_eq_frobenius E).symm⟩

private theorem integral_frobeniusNorm_strainLp_mul_le (Ω : Opens Space3) (E₁ E₂ : StrainLp Ω) :
    ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun p q ↦ E₁ p q x) *
      frobeniusNorm (Matrix.of fun i j ↦ E₂ i j x) ≤ ‖E₁‖ * ‖E₂‖ := by
  let μ := volume.restrict (Ω : Set Space3)
  obtain ⟨hf1, hf1_sq⟩ := memLp_frobeniusNorm_strainLp Ω E₁
  obtain ⟨hf2, hf2_sq⟩ := memLp_frobeniusNorm_strainLp Ω E₂
  let U : Lp ℝ 2 μ := hf1.toLp _; let V : Lp ℝ 2 μ := hf2.toLp _
  have hinner : ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun p q ↦ E₁ p q x) *
      frobeniusNorm (Matrix.of fun i j ↦ E₂ i j x) = ⟪U, V⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf1.coeFn_toLp, hf2.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hU_norm : ‖U‖ = ‖E₁‖ := by
    have hsq : ‖U‖ ^ 2 = ‖E₁‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq U, ← hf1_sq]; refine integral_congr_ae ?_
      filter_upwards [hf1.coeFn_toLp] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hV_norm : ‖V‖ = ‖E₂‖ := by
    have hsq : ‖V‖ ^ 2 = ‖E₂‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq V, ← hf2_sq]; refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  rw [hinner, ← hU_norm, ← hV_norm]; exact real_inner_le_norm U V

private theorem symm_contract_eq (C : Matrix (Fin 6) (Fin 6) ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix C i j p q * A p q * B i j =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix C i j p q * ((A p q + A q p) / 2) * ((B i j + B j i) / 2) := by
  have hsym : ∀ (f : Fin 3 → Fin 3 → ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ), (∀ a b, f b a = f a b) →
      ∑ a : Fin 3, ∑ b : Fin 3, f a b * X a b =
        ∑ a : Fin 3, ∑ b : Fin 3, f a b * ((X a b + X b a) / 2) := fun f X hf ↦ by
    have hswap : ∑ a : Fin 3, ∑ b : Fin 3, f a b * X b a =
        ∑ a : Fin 3, ∑ b : Fin 3, f a b * X a b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hf a b]
    have hsplit : (∑ a : Fin 3, ∑ b : Fin 3, f a b * ((X a b + X b a) / 2)) =
        ((∑ a : Fin 3, ∑ b : Fin 3, f a b * X a b) +
          ∑ a : Fin 3, ∑ b : Fin 3, f a b * X b a) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsplit, hswap]; ring
  have hpull : ∀ (X Y : Fin 3 → Fin 3 → ℝ),
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          elasticityTensorOfMatrix C i j p q * X p q * Y i j) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (∑ p : Fin 3, ∑ q : Fin 3, elasticityTensorOfMatrix C i j p q * X p q) * Y i j :=
    fun X Y ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hpull (fun p q ↦ A p q) (fun i j ↦ B i j),
    hpull (fun p q ↦ (A p q + A q p) / 2) (fun i j ↦ (B i j + B j i) / 2),
    hsym (fun i j ↦ ∑ p : Fin 3, ∑ q : Fin 3, elasticityTensorOfMatrix C i j p q * A p q) B
      (fun i j ↦ Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [elasticityTensorOfMatrix_swap_left])]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; exact hsym (elasticityTensorOfMatrix C i j) A (elasticityTensorOfMatrix_swap_right C i j)

private theorem strainLp_bilinear_bound_of_le (Ω : Opens Space3)
    {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    {M : ℝ} (hM0 : 0 ≤ M) (hc_bdd : ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (E₁ E₂ : StrainLp Ω) :
    |∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q * E₁ p q x * E₂ i j x| ≤ 2 * M * ‖E₁‖ * ‖E₂‖ := by
  let S₁ : Space3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ Matrix.of fun p q ↦ (E₁ p q x + E₁ q p x) / 2
  let S₂ : Space3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ (E₂ i j x + E₂ j i x) / 2
  obtain ⟨hf1, _⟩ := memLp_frobeniusNorm_strainLp Ω E₁
  obtain ⟨hf2, _⟩ := memLp_frobeniusNorm_strainLp Ω E₂
  have hsymm_frob : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      frobeniusNorm (Matrix.of fun i j ↦ (A i j + A j i) / 2) ≤ frobeniusNorm A := fun A ↦ by
    refine le_of_sq_le_sq ?_ (frobeniusNorm_nonneg A); rw [frobeniusNorm_sq, frobeniusNorm_sq]
    have h1 : (∑ i : Fin 3, ∑ j : Fin 3, ((A i j + A j i) / 2) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ((A i j ^ 2 + A j i ^ 2) / 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_nonneg (A i j - A j i)]
    refine h1.trans_eq ?_; simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j ↦ A j i ^ 2)]; ring
  have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          elasticityTensorOfMatrix (c x) i j p q * E₁ p q x * E₂ i j x‖ ≤
        2 * M * (frobeniusNorm (Matrix.of fun p q ↦ E₁ p q x) *
          frobeniusNorm (Matrix.of fun i j ↦ E₂ i j x)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hS1s : (S₁ x).IsSymm := by ext p q; simp [S₁, Matrix.transpose_apply, add_comm]
    have hS2s : (S₂ x).IsSymm := by ext i j; simp [S₂, Matrix.transpose_apply, add_comm]
    have hcon := symm_contract_eq (c x) (Matrix.of fun p q ↦ E₁ p q x)
      (Matrix.of fun i j ↦ E₂ i j x)
    simp only [Matrix.of_apply] at hcon; rw [Real.norm_eq_abs, hcon]
    change |∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q * S₁ x p q * S₂ x i j| ≤ _
    rw [voigt_tensor_contraction (c x) hS1s hS2s]
    have h1 := (abs_inner_toEuclideanLin_le_matrixOpNorm (c x)
      (strainVoigtVec (S₁ x)) (strainVoigtVec (S₂ x))).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (matrixOpNorm_le_frobeniusNorm (c x)) (norm_nonneg _))
        (norm_nonneg _)
    have hnu : ‖strainVoigtVec (S₁ x)‖ ≤ √2 * frobeniusNorm (Matrix.of fun p q ↦ E₁ p q x) := by
      refine (le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) (frobeniusNorm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hsymm_frob _) (Real.sqrt_nonneg 2))
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      exact norm_strainVoigtVec_sq_le_two_mul_frobeniusNorm_sq hS1s
    have hnv : ‖strainVoigtVec (S₂ x)‖ ≤ √2 * frobeniusNorm (Matrix.of fun i j ↦ E₂ i j x) := by
      refine (le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) (frobeniusNorm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hsymm_frob _) (Real.sqrt_nonneg 2))
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      exact norm_strainVoigtVec_sq_le_two_mul_frobeniusNorm_sq hS2s
    have h2 := mul_le_mul (mul_le_mul (hc_bdd x hx) hnu (norm_nonneg _) hM0) hnv (norm_nonneg _)
      (mul_nonneg hM0 (mul_nonneg (Real.sqrt_nonneg 2) (frobeniusNorm_nonneg _)))
    refine h1.trans (h2.trans_eq ?_)
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    calc M * (√2 * frobeniusNorm (Matrix.of fun p q ↦ E₁ p q x)) *
            (√2 * frobeniusNorm (Matrix.of fun i j ↦ E₂ i j x))
        = (√2 * √2) * M * (frobeniusNorm (Matrix.of fun p q ↦ E₁ p q x) *
            frobeniusNorm (Matrix.of fun i j ↦ E₂ i j x)) := by ring
      _ = _ := by rw [hsq2]
  have hint : Integrable (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q * E₁ p q x * E₂ i j x)
      (volume.restrict (Ω : Set Space3)) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
        integrable_strainLp_bilinear_term Ω hc_meas ⟨M, hc_bdd⟩ E₁ E₂ i j p q
  rw [← Real.norm_eq_abs]
  calc ‖∫ x in (Ω : Set Space3), _‖
      ≤ ∫ x in (Ω : Set Space3), ‖_‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set Space3), 2 * M * (frobeniusNorm (Matrix.of fun p q ↦ E₁ p q x) *
          frobeniusNorm (Matrix.of fun i j ↦ E₂ i j x)) :=
        integral_mono_ae hint.norm ((hf1.integrable_mul hf2).const_mul (2 * M)) hpt
    _ = 2 * M * ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun p q ↦ E₁ p q x) *
          frobeniusNorm (Matrix.of fun i j ↦ E₂ i j x) := integral_const_mul _ _
    _ ≤ 2 * M * (‖E₁‖ * ‖E₂‖) :=
        mul_le_mul_of_nonneg_left (integral_frobeniusNorm_strainLp_mul_le Ω E₁ E₂) (by positivity)
    _ = 2 * M * ‖E₁‖ * ‖E₂‖ := by ring

private theorem strainLp_bilinear_symm (Ω : Opens Space3) {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_symm : ∀ x ∈ (Ω : Set Space3), (c x).IsSymm) (E₁ E₂ : StrainLp Ω) :
    (∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q * E₁ p q x * E₂ i j x) =
      ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q * E₂ p q x * E₁ i j x := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have h1 : ∀ f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, f i j p q) =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, f i j p q := fun f ↦ by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, f i j p q)
        = ∑ i : Fin 3, ∑ p : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3, f i j p q :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ p : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3, f i j p q := Finset.sum_comm
      _ = ∑ p : Fin 3, ∑ i : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, f i j p q :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, f i j p q :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
  rw [h1 (fun i j p q ↦ elasticityTensorOfMatrix (c x) i j p q * E₁ p q x * E₂ i j x)]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [elasticityTensorOfMatrix_major_symm (hc_symm x hx) p q i j]; ring

private def strainLpBilinearForm (Ω : Opens Space3) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M) :
    StrainLp Ω →L[ℝ] StrainLp Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun E₁ ↦
        { toFun := fun E₂ ↦ ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3,
            ∑ q : Fin 3, elasticityTensorOfMatrix (c x) i j p q * E₁ p q x * E₂ i j x
          map_add' := fun E₂ E₂' ↦ by
            have h1 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
              fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
                integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ
                  fun q _ ↦ integrable_strainLp_bilinear_term Ω hc_meas hc_bdd E₁ E₂ i j p q
            have h2 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
              fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
                integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ
                  fun q _ ↦ integrable_strainLp_bilinear_term Ω hc_meas hc_bdd E₁ E₂' i j p q
            rw [← integral_add h1 h2]; refine integral_congr_ae ?_
            filter_upwards [ae_all_iff.mpr fun i : Fin 3 ↦ ae_all_iff.mpr fun j : Fin 3 ↦
              Lp.coeFn_add (E₂ i j) (E₂' i j)] with x hx
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            change _ * _ * ((E₂ i j + E₂' i j) x) = _; rw [hx i j, Pi.add_apply]; ring
          map_smul' := fun a E₂ ↦ by
            simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [ae_all_iff.mpr fun i : Fin 3 ↦ ae_all_iff.mpr fun j : Fin 3 ↦
              Lp.coeFn_smul a (E₂ i j)] with x hx
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            change _ * _ * ((a • E₂ i j) x) = _; rw [hx i j, Pi.smul_apply, smul_eq_mul]; ring }
      map_add' := fun E₁ E₁' ↦ LinearMap.ext fun E₂ ↦ by
        have h1 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
          fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ
              fun q _ ↦ integrable_strainLp_bilinear_term Ω hc_meas hc_bdd E₁ E₂ i j p q
        have h2 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
          fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ
              fun q _ ↦ integrable_strainLp_bilinear_term Ω hc_meas hc_bdd E₁' E₂ i j p q
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add h1 h2]; refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q : Fin 3 ↦
          Lp.coeFn_add (E₁ p q) (E₁' p q)] with x hx
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        change _ * ((E₁ p q + E₁' p q) x) * _ = _; rw [hx p q, Pi.add_apply]; ring
      map_smul' := fun a E₁ ↦ LinearMap.ext fun E₂ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q : Fin 3 ↦
          Lp.coeFn_smul a (E₁ p q)] with x hx
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        change _ * ((a • E₁ p q) x) * _ = _; rw [hx p q, Pi.smul_apply, smul_eq_mul]; ring }
    (2 * max hc_bdd.choose 0) fun E₁ E₂ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs]
      exact strainLp_bilinear_bound_of_le Ω hc_meas (le_max_right _ _)
        (fun x hx ↦ (hc_bdd.choose_spec x hx).trans (le_max_left _ _)) E₁ E₂

/-- Continuous elastic bilinear form `b_c : ℋ →L[ℝ] ℋ →L[ℝ] ℝ` associated with a measurable
bounded `6 × 6` Voigt matrix field `c` on `Ω`. -/
def elasticBilinearFormOfField (Ω : Opens Space3) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M) :
    TauCeti.PDE.SobolevH10Vec Ω →L[ℝ] TauCeti.PDE.SobolevH10Vec Ω →L[ℝ] ℝ :=
  (strainLpBilinearForm Ω c hc_meas hc_bdd).bilinearComp
    (TauCeti.PDE.sobolevSymmStrainL.comp TauCeti.PDE.sobolevH10VecInclL)
    (TauCeti.PDE.sobolevSymmStrainL.comp TauCeti.PDE.sobolevH10VecInclL)

@[simp]
theorem elasticBilinearFormOfField_apply (Ω : Opens Space3) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    elasticBilinearFormOfField Ω c hc_meas hc_bdd u v =
      ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q x *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) i j x := by rfl

/-- Strain-norm continuity bound `|b_c(u, v)| ≤ 2 M ‖u‖_ℋ ‖v‖_ℋ` whenever `‖c(x)‖_F ≤ M` on `Ω`. -/
theorem elasticBilinearFormOfField_abs_le (Ω : Opens Space3)
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    |elasticBilinearFormOfField Ω c hc_meas hc_bdd u v| ≤
      2 * M * strainNorm Ω u * strainNorm Ω v :=
  strainLp_bilinear_bound_of_le Ω hc_meas hM0 hM _ _

/-- Symmetry of `elasticBilinearFormOfField` when `c(x)` is symmetric on `Ω`. -/
theorem elasticBilinearFormOfField_symm (Ω : Opens Space3)
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (hc_symm : ∀ x ∈ (Ω : Set Space3), (c x).IsSymm)
    (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    elasticBilinearFormOfField Ω c hc_meas hc_bdd u v =
      elasticBilinearFormOfField Ω c hc_meas hc_bdd v u :=
  strainLp_bilinear_symm Ω hc_symm _ _

private theorem strainLp_coercive_of_rayleigh (Ω : Opens Space3)
    {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    {α : ℝ} (hα : 0 ≤ α)
    (hray : ∀ x ∈ (Ω : Set Space3), ∀ ω : VoigtVec, α * ‖ω‖ ^ 2 ≤ ⟪(c x).toEuclideanLin ω, ω⟫_ℝ)
    (E : StrainLp Ω) (hEsymm : ∀ x : Space3, (Matrix.of fun p q ↦ E p q x).IsSymm) :
    α * ‖E‖ ^ 2 ≤ ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q * E p q x * E i j x := by
  obtain ⟨hfE, hfE_sq⟩ := memLp_frobeniusNorm_strainLp Ω E
  have hint_rhs := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
    fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ
        fun q _ ↦ integrable_strainLp_bilinear_term Ω hc_meas hc_bdd E E i j p q
  rw [← hfE_sq, ← integral_const_mul]
  refine integral_mono_ae ((hfE.integrable_sq).const_mul α) hint_rhs ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hmat := hEsymm x
  have hcon := voigt_tensor_contraction (c x) hmat hmat
  simp only [Matrix.of_apply] at hcon; rw [hcon]
  exact (mul_le_mul_of_nonneg_left (frobeniusNorm_sq_le_norm_strainVoigtVec_sq hmat) hα).trans
    (hray x hx (strainVoigtVec (Matrix.of fun p q ↦ E p q x)))

/-- Pointwise Rayleigh lower bounds `α ‖ω‖₂² ≤ ⟨c(x) ω, ω⟩₂` on `Ω` imply strain-norm coercivity
`α ‖v‖_ℋ² ≤ b_c(v, v)` on `H¹₀(Ω; ℝ³)`. -/
theorem elasticBilinearFormOfField_strain_coercive (Ω : Opens Space3)
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    {α : ℝ} (hα : 0 ≤ α)
    (hray : ∀ x ∈ (Ω : Set Space3), ∀ ω : VoigtVec, α * ‖ω‖ ^ 2 ≤ ⟪(c x).toEuclideanLin ω, ω⟫_ℝ)
    (v : TauCeti.PDE.SobolevH10Vec Ω) :
    α * strainNorm Ω v ^ 2 ≤ elasticBilinearFormOfField Ω c hc_meas hc_bdd v v :=
  strainLp_coercive_of_rayleigh Ω hc_meas hc_bdd hα hray _
    (strain_matrix_isSymm (TauCeti.PDE.sobolevH10VecInclL v))

private theorem strainLp_linear_bound_of_le (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    {M : ℝ} (hM0 : 0 ≤ M) (hc_bdd : ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (ℓ r : Fin 3) (E : StrainLp Ω) :
    |-∫ x in (Ω : Set Space3),
        ∑ i : Fin 3, ∑ j : Fin 3, elasticityTensorOfMatrix (c x) ℓ r i j * E i j x| ≤
      √2 * √((volume (Ω : Set Space3)).toReal) * M * ‖E‖ := by
  let μ := volume.restrict (Ω : Set Space3)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ.measure_lt_top⟩
  obtain ⟨hfE, hfE_sq⟩ := memLp_frobeniusNorm_strainLp Ω E
  have hpt : ∀ᵐ x ∂μ,
      ‖∑ i : Fin 3, ∑ j : Fin 3, elasticityTensorOfMatrix (c x) ℓ r i j * E i j x‖ ≤
        √2 * M * frobeniusNorm (Matrix.of fun i j ↦ E i j x) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    let Cmat : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ elasticityTensorOfMatrix (c x) ℓ r i j
    have hcs : (∑ i : Fin 3, ∑ j : Fin 3, Cmat i j * E i j x) ^ 2 ≤
        frobeniusNorm Cmat ^ 2 * frobeniusNorm (Matrix.of fun i j ↦ E i j x) ^ 2 := by
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, Cmat i j * E i j x) =
          ∑ p : Fin 3 × Fin 3, Cmat p.1 p.2 * E p.1 p.2 x :=
        (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 ↦ Cmat p.1 p.2 * E p.1 p.2 x)).symm
      rw [h1, frobeniusNorm_sq, frobeniusNorm_sq,
        ← Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 ↦ Cmat p.1 p.2 ^ 2),
        ← Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 ↦ (Matrix.of fun i j ↦ E i j x) p.1 p.2 ^ 2)]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin 3 × Fin 3 ↦ Cmat p.1 p.2) (fun p : Fin 3 × Fin 3 ↦ E p.1 p.2 x)
    have hCsq : frobeniusNorm Cmat ^ 2 ≤ 2 * M ^ 2 := by
      rw [frobeniusNorm_sq]
      exact (sum_elasticityTensorOfMatrix_sq_le (c x) ℓ r).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (hc_bdd x hx) 2)
          zero_le_two)
    refine le_of_sq_le_sq ?_
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hM0) (frobeniusNorm_nonneg _))
    rw [sq_abs]
    calc (∑ i : Fin 3, ∑ j : Fin 3, Cmat i j * E i j x) ^ 2
        ≤ frobeniusNorm Cmat ^ 2 * frobeniusNorm (Matrix.of fun i j ↦ E i j x) ^ 2 := hcs
      _ ≤ (2 * M ^ 2) * frobeniusNorm (Matrix.of fun i j ↦ E i j x) ^ 2 :=
          mul_le_mul_of_nonneg_right hCsq (sq_nonneg _)
      _ = (√2 * M * frobeniusNorm (Matrix.of fun i j ↦ E i j x)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  have hint := integrable_finsetSum (μ := μ) Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_strainLp_linear_term Ω hΩ hc_meas ⟨M, hc_bdd⟩ E ℓ r i j
  let oneLp : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ); let V : Lp ℝ 2 μ := hfE.toLp _
  have hint_fE : ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun i j ↦ E i j x) ≤
      √((volume (Ω : Set Space3)).toReal) * ‖E‖ := by
    have hinner : ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun i j ↦ E i j x) =
        ⟪oneLp, V⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ), hfE.coeFn_toLp] with x h1 hvx
      change _ = ⟪oneLp x, V x⟫_ℝ
      rw [h1, hvx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
    have hone_norm : ‖oneLp‖ = √((volume (Ω : Set Space3)).toReal) := by
      rw [← Real.sqrt_sq (norm_nonneg oneLp)]; congr 1; rw [← Lp.integral_norm_sq_eq_norm_sq oneLp]
      have hae : (fun x ↦ ‖oneLp x‖ ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
        rw [hx, Function.const_apply, norm_one, one_pow]
      rw [integral_congr_ae hae, integral_const, Measure.real_def, Measure.restrict_apply_univ,
        smul_eq_mul, mul_one]
    have hV_norm : ‖V‖ = ‖E‖ := by
      have hsq : ‖V‖ ^ 2 = ‖E‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq V, ← hfE_sq]; refine integral_congr_ae ?_
        filter_upwards [hfE.coeFn_toLp] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
      exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    rw [hinner, ← hone_norm, ← hV_norm]; exact real_inner_le_norm oneLp V
  rw [abs_neg, ← Real.norm_eq_abs]
  calc ‖∫ x in (Ω : Set Space3), _‖
      ≤ ∫ x in (Ω : Set Space3), ‖_‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set Space3), √2 * M * frobeniusNorm (Matrix.of fun i j ↦ E i j x) :=
        integral_mono_ae hint.norm ((hfE.integrable one_le_two).const_mul (√2 * M)) hpt
    _ = √2 * M * ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun i j ↦ E i j x) :=
        integral_const_mul _ _
    _ ≤ √2 * M * (√((volume (Ω : Set Space3)).toReal) * ‖E‖) :=
        mul_le_mul_of_nonneg_left hint_fE (by positivity)
    _ = √2 * √((volume (Ω : Set Space3)).toReal) * M * ‖E‖ := by ring

private def strainLpLinearForm (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (ℓ r : Fin 3) : StrongDual ℝ (StrainLp Ω) :=
  LinearMap.mkContinuous
    { toFun := fun E ↦ -∫ x in (Ω : Set Space3),
        ∑ i : Fin 3, ∑ j : Fin 3, elasticityTensorOfMatrix (c x) ℓ r i j * E i j x
      map_add' := fun E₁ E₂ ↦ by
        have h1 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
          fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
            integrable_strainLp_linear_term Ω hΩ hc_meas hc_bdd E₁ ℓ r i j
        have h2 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
          fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
            integrable_strainLp_linear_term Ω hΩ hc_meas hc_bdd E₂ ℓ r i j
        rw [← neg_add, ← integral_add h1 h2]; congr 1; refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr fun i : Fin 3 ↦ ae_all_iff.mpr fun j : Fin 3 ↦
          Lp.coeFn_add (E₁ i j) (E₂ i j)] with x hx
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        change _ * ((E₁ i j + E₂ i j) x) = _; rw [hx i j, Pi.add_apply]; ring
      map_smul' := fun a E ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; rw [mul_neg, ← integral_const_mul]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr fun i : Fin 3 ↦ ae_all_iff.mpr fun j : Fin 3 ↦
          Lp.coeFn_smul a (E i j)] with x hx
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        change _ * ((a • E i j) x) = _; rw [hx i j, Pi.smul_apply, smul_eq_mul]; ring }
    (√2 * √((volume (Ω : Set Space3)).toReal) * max hc_bdd.choose 0) fun E ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs]
      exact strainLp_linear_bound_of_le Ω hΩ hc_meas (le_max_right _ _)
        (fun x hx ↦ (hc_bdd.choose_spec x hx).trans (le_max_left _ _)) ℓ r E

/-- Continuous elastic linear form `ℒ_c^{ℓ r} ∈ ℋ'` on bounded open subsets `Ω ⊆ ℝ³`. -/
def elasticLinearFormOfField (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (ℓ r : Fin 3) : StrongDual ℝ (TauCeti.PDE.SobolevH10Vec Ω) :=
  (strainLpLinearForm Ω hΩ c hc_meas hc_bdd ℓ r).comp
    (TauCeti.PDE.sobolevSymmStrainL.comp TauCeti.PDE.sobolevH10VecInclL)

@[simp]
theorem elasticLinearFormOfField_apply (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (ℓ r : Fin 3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    elasticLinearFormOfField Ω hΩ c hc_meas hc_bdd ℓ r v =
      -∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3,
        elasticityTensorOfMatrix (c x) ℓ r i j *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) i j x := by rfl

/-- Index symmetry `ℒ_c^{r ℓ} = ℒ_c^{ℓ r}` in `(ℓ, r)`. -/
theorem elasticLinearFormOfField_symm (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M) (ℓ r : Fin 3) :
    elasticLinearFormOfField Ω hΩ c hc_meas hc_bdd r ℓ =
      elasticLinearFormOfField Ω hΩ c hc_meas hc_bdd ℓ r := by
  ext v; simp only [elasticLinearFormOfField_apply]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp_rw [elasticityTensorOfMatrix_swap_left (c x) ℓ r]

/-- Strain-norm continuity bound `|ℒ_c^{ℓ r}(v)| ≤ √2 |Ω|^{1/2} M ‖v‖_ℋ`. -/
theorem elasticLinearFormOfField_abs_le (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (ℓ r : Fin 3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    |elasticLinearFormOfField Ω hΩ c hc_meas hc_bdd ℓ r v| ≤
      √2 * √((volume (Ω : Set Space3)).toReal) * M * strainNorm Ω v :=
  strainLp_linear_bound_of_le Ω hΩ hc_meas hM0 hM ℓ r _

private theorem strainLp_linear_const_eq_zero (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (M₀ : Matrix (Fin 6) (Fin 6) ℝ) (ℓ r : Fin 3)
    (E : StrainLp Ω) (hzero : ∀ i j : Fin 3, ∫ x in (Ω : Set Space3), E i j x = 0) :
    -∫ x in (Ω : Set Space3),
        ∑ i : Fin 3, ∑ j : Fin 3, elasticityTensorOfMatrix M₀ ℓ r i j * E i j x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := ⟨by simpa using hΩ.measure_lt_top⟩
  rw [neg_eq_zero, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((Lp.memLp (E i j)).integrable one_le_two).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ ((Lp.memLp (E i j)).integrable one_le_two).const_mul _]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hzero i j, mul_zero]

/-- For any spatially constant elasticity matrix `M₀`, `ℒ_{M₀}^{ℓ r} = 0` on bounded `Ω`. -/
theorem elasticLinearFormOfField_const_eq_zero (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (M₀ : Matrix (Fin 6) (Fin 6) ℝ) (ℓ r : Fin 3) :
    elasticLinearFormOfField Ω hΩ (fun _ ↦ M₀) aestronglyMeasurable_const
        ⟨frobeniusNorm M₀, fun _ _ ↦ le_rfl⟩ ℓ r = 0 :=
  ContinuousLinearMap.ext fun v ↦
    strainLp_linear_const_eq_zero Ω hΩ M₀ ℓ r _ (strain_integral_sobolevSymmStrainL_eq_zero Ω hΩ v)

private theorem strainLp_nonhomog_eq_zero_iff (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (hc_symm : ∀ x ∈ (Ω : Set Space3), (c x).IsSymm) (ℓ r : Fin 3)
    (E₀ Eu Ev Etot : StrainLp Ω) (hEtot : Etot = Eu + E₀)
    (hE₀ : ∀ p q : Fin 3, ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      E₀ p q x = affineBoundaryStrainMatrix ℓ r p q) :
    ((∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q * Eu p q x * Ev i j x) =
      -∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3,
        elasticityTensorOfMatrix (c x) ℓ r i j * Ev i j x) ↔
      (∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q * Etot p q x * Ev i j x) = 0 := by
  subst hEtot
  have hintB := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
    fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ
        fun q _ ↦ integrable_strainLp_bilinear_term Ω hc_meas hc_bdd Eu Ev i j p q
  have hintL := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ
    fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_strainLp_linear_term Ω hΩ hc_meas hc_bdd Ev ℓ r i j
  have hdecomp : (∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q * (Eu + E₀) p q x * Ev i j x) =
      (∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q * Eu p q x * Ev i j x) +
      (∫ x in (Ω : Set Space3),
        ∑ i : Fin 3, ∑ j : Fin 3, elasticityTensorOfMatrix (c x) ℓ r i j * Ev i j x) := by
    rw [← integral_add hintB hintL]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q : Fin 3 ↦ Lp.coeFn_add (Eu p q) (E₀ p q),
      ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q : Fin 3 ↦ hE₀ p q] with x hx hadd haff
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hrow : elasticityTensorOfMatrix (c x) ℓ r i j * Ev i j x =
        ∑ p : Fin 3, ∑ q : Fin 3, elasticityTensorOfMatrix (c x) i j p q *
          affineBoundaryStrainMatrix ℓ r p q * Ev i j x := by
      rw [← sum_elasticityTensor_mul_affineStrain (hc_symm x hx) i j ℓ r, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
    rw [hrow]; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    change _ * ((Eu p q + E₀ p q) x) * _ = _; rw [hadd p q, Pi.add_apply, haff p q]; ring
  rw [hdecomp, eq_neg_iff_add_eq_zero]

/-- Variational identity equating `b_c(u, v) = ℒ_c^{ℓ r}(v)` with vanishing weak virtual work of
the lifted displacement `u + ũ₀^{ℓ r}` against a test displacement `v ∈ H¹₀(Ω; ℝ³)`. -/
theorem elasticBilinearFormOfField_eq_elasticLinearFormOfField_iff (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (hc_symm : ∀ x ∈ (Ω : Set Space3), (c x).IsSymm) (ℓ r : Fin 3)
    (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    (elasticBilinearFormOfField Ω c hc_meas hc_bdd u v =
        elasticLinearFormOfField Ω hΩ c hc_meas hc_bdd ℓ r v) ↔
      ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q *
          TauCeti.PDE.sobolevSymmStrainL
            (TauCeti.PDE.sobolevH10VecInclL u + affineBoundaryDisp Ω hΩ ℓ r) p q x *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) i j x = 0 :=
  strainLp_nonhomog_eq_zero_iff Ω hΩ c hc_meas hc_bdd hc_symm ℓ r
    (TauCeti.PDE.sobolevSymmStrainL (affineBoundaryDisp Ω hΩ ℓ r))
    (TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u))
    (TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v))
    (TauCeti.PDE.sobolevSymmStrainL
      (TauCeti.PDE.sobolevH10VecInclL u + affineBoundaryDisp Ω hΩ ℓ r))
    (map_add _ _ _)
    (affineBoundaryDisp_strain_ae Ω hΩ ℓ r)

private theorem strainLp_linear_sub (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    {c₁ c₂ : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc₁m : AEStronglyMeasurable c₁ (volume.restrict (Ω : Set Space3)))
    (hc₁b : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c₁ x) ≤ M)
    (hc₂m : AEStronglyMeasurable c₂ (volume.restrict (Ω : Set Space3)))
    (hc₂b : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c₂ x) ≤ M)
    (ℓ r : Fin 3) (E : StrainLp Ω) :
    (-∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3,
        elasticityTensorOfMatrix (c₁ x) ℓ r i j * E i j x) -
      (-∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3,
        elasticityTensorOfMatrix (c₂ x) ℓ r i j * E i j x) =
      -∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3,
        elasticityTensorOfMatrix (c₁ x - c₂ x) ℓ r i j * E i j x := by
  have h1 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_strainLp_linear_term Ω hΩ hc₁m hc₁b E ℓ r i j
  have h2 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_strainLp_linear_term Ω hΩ hc₂m hc₂b E ℓ r i j
  rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← integral_sub h1 h2]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [elasticityTensorOfMatrix_apply, sub_mul]

private theorem strainLp_bilinear_sub (Ω : Opens Space3)
    {c₁ c₂ : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc₁m : AEStronglyMeasurable c₁ (volume.restrict (Ω : Set Space3)))
    (hc₁b : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c₁ x) ≤ M)
    (hc₂m : AEStronglyMeasurable c₂ (volume.restrict (Ω : Set Space3)))
    (hc₂b : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c₂ x) ≤ M)
    (E₁ E₂ : StrainLp Ω) :
    (∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ k : Fin 3,
        elasticityTensorOfMatrix (c₁ x) i j p k * E₁ p k x * E₂ i j x) -
      (∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ k : Fin 3,
        elasticityTensorOfMatrix (c₂ x) i j p k * E₁ p k x * E₂ i j x) =
      ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ k : Fin 3,
        elasticityTensorOfMatrix (c₁ x - c₂ x) i j p k * E₁ p k x * E₂ i j x := by
  have h1 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_strainLp_bilinear_term Ω hc₁m hc₁b E₁ E₂ i j p k
  have h2 := integrable_finsetSum (μ := volume.restrict (Ω : Set Space3)) Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_strainLp_bilinear_term Ω hc₂m hc₂b E₁ E₂ i j p k
  rw [← integral_sub h1 h2]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [elasticityTensorOfMatrix_apply, sub_mul]

/-- Strain-norm perturbation stability between weak solutions associated with two elasticity matrix
fields `c₁, c₂` satisfying `‖c₁(x) - c₂(x)‖_F ≤ M` on bounded `Ω ⊆ ℝ³`. -/
theorem elasticFormOfField_diff_strainNorm_le (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3))
    {c₁ c₂ : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc₁m : AEStronglyMeasurable c₁ (volume.restrict (Ω : Set Space3)))
    (hc₁b : ∃ B₁ : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c₁ x) ≤ B₁)
    (hc₂m : AEStronglyMeasurable c₂ (volume.restrict (Ω : Set Space3)))
    (hc₂b : ∃ B₂ : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c₂ x) ≤ B₂)
    (hc_sub_m : AEStronglyMeasurable (fun x ↦ c₁ x - c₂ x) (volume.restrict (Ω : Set Space3)))
    {α M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c₁ x - c₂ x) ≤ M)
    (hcoer₁ : ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
      α * strainNorm Ω v ^ 2 ≤ elasticBilinearFormOfField Ω c₁ hc₁m hc₁b v v)
    (ℓ r : Fin 3) {u₁ u₂ : TauCeti.PDE.SobolevH10Vec Ω}
    (hu₁ : ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
      elasticBilinearFormOfField Ω c₁ hc₁m hc₁b u₁ v =
        elasticLinearFormOfField Ω hΩ c₁ hc₁m hc₁b ℓ r v)
    (hu₂ : ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
      elasticBilinearFormOfField Ω c₂ hc₂m hc₂b u₂ v =
        elasticLinearFormOfField Ω hΩ c₂ hc₂m hc₂b ℓ r v) :
    α * strainNorm Ω (u₁ - u₂) ≤
      (√2 * √((volume (Ω : Set Space3)).toReal) + 2 * strainNorm Ω u₂) * M := by
  let w := u₁ - u₂
  have hcoer := hcoer₁ w
  have hlin_sub : elasticBilinearFormOfField Ω c₁ hc₁m hc₁b w w =
      (elasticLinearFormOfField Ω hΩ c₁ hc₁m hc₁b ℓ r w -
        elasticLinearFormOfField Ω hΩ c₂ hc₂m hc₂b ℓ r w) -
      (elasticBilinearFormOfField Ω c₁ hc₁m hc₁b u₂ w -
        elasticBilinearFormOfField Ω c₂ hc₂m hc₂b u₂ w) := by
    have h1 : elasticBilinearFormOfField Ω c₁ hc₁m hc₁b (u₁ - u₂) w =
        elasticBilinearFormOfField Ω c₁ hc₁m hc₁b u₁ w -
          elasticBilinearFormOfField Ω c₁ hc₁m hc₁b u₂ w :=
      congrFun (congrArg DFunLike.coe
        ((elasticBilinearFormOfField Ω c₁ hc₁m hc₁b).map_sub u₁ u₂)) w
    have h2 : elasticBilinearFormOfField Ω c₁ hc₁m hc₁b w w =
        elasticBilinearFormOfField Ω c₁ hc₁m hc₁b (u₁ - u₂) w := rfl
    linarith [h1, h2, hu₁ w, hu₂ w]
  have hL_diff : elasticLinearFormOfField Ω hΩ c₁ hc₁m hc₁b ℓ r w -
      elasticLinearFormOfField Ω hΩ c₂ hc₂m hc₂b ℓ r w =
      elasticLinearFormOfField Ω hΩ (fun x ↦ c₁ x - c₂ x) hc_sub_m ⟨M, hM⟩ ℓ r w :=
    strainLp_linear_sub Ω hΩ hc₁m hc₁b hc₂m hc₂b ℓ r _
  have hB_diff : elasticBilinearFormOfField Ω c₁ hc₁m hc₁b u₂ w -
      elasticBilinearFormOfField Ω c₂ hc₂m hc₂b u₂ w =
      elasticBilinearFormOfField Ω (fun x ↦ c₁ x - c₂ x) hc_sub_m ⟨M, hM⟩ u₂ w :=
    strainLp_bilinear_sub Ω hc₁m hc₁b hc₂m hc₂b _ _
  have hbound : elasticBilinearFormOfField Ω c₁ hc₁m hc₁b w w ≤
      (√2 * √((volume (Ω : Set Space3)).toReal) + 2 * strainNorm Ω u₂) * M * strainNorm Ω w := by
    have h1 := (le_abs_self _).trans
      (elasticLinearFormOfField_abs_le Ω hΩ (fun x ↦ c₁ x - c₂ x) hc_sub_m ⟨M, hM⟩ hM0 hM ℓ r w)
    have h2 := (neg_le_abs _).trans
      (elasticBilinearFormOfField_abs_le Ω (fun x ↦ c₁ x - c₂ x) hc_sub_m ⟨M, hM⟩ hM0 hM u₂ w)
    linarith [hlin_sub, hL_diff, hB_diff, h1, h2]
  by_cases hw0 : strainNorm Ω w = 0
  · change α * strainNorm Ω w ≤ _
    rw [hw0, mul_zero]; exact mul_nonneg (add_nonneg (by positivity)
      (mul_nonneg zero_le_two (strainNorm_nonneg Ω u₂))) hM0
  · have hw_pos : 0 < strainNorm Ω w := lt_of_le_of_ne (strainNorm_nonneg Ω w) (Ne.symm hw0)
    have hmul : (α * strainNorm Ω w) * strainNorm Ω w ≤
        ((√2 * √((volume (Ω : Set Space3)).toReal) + 2 * strainNorm Ω u₂) * M) *
          strainNorm Ω w := by
      have hsq : (α * strainNorm Ω w) * strainNorm Ω w = α * strainNorm Ω w ^ 2 := by ring
      rw [hsq]; exact hcoer.trans hbound
    exact le_of_mul_le_mul_right hmul hw_pos

end Papers.arxiv_2106_07706

end
