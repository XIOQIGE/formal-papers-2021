module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities", arXiv:2102.13403 (v1),
   https://arxiv.org/abs/2102.13403, DOI: https://doi.org/10.1016/j.cma.2021.114378. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2102_13403.GaussianProcessRegression

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Multi-Fidelity Gaussian Process Regression and AR(1)-Cokriging

Formalization of Section 2.2 (multi-fidelity Gaussian process regression, linear model of
coregionalization, and AR(1)-cokriging) of Mengwu Guo, Andrea Manzoni, Maurice Amendt, Paolo
Conti, and Jan S. Hesthaven, *Multi-fidelity regression using artificial neural networks: efficient
approximation of parameter-dependent output quantities* (`arXiv:2102.13403 (v1)`).

## Main declarations

* `ProbabilityTheory.lmcProcess`, `ProbabilityTheory.lmcKernel`,
  `ProbabilityTheory.lmcScalarKernel`: linear model of coregionalization (LMC) multi-output
  Gaussian process, matrix-valued kernel, scalarized covariance kernel, mean, and cross-covariance.
* `ProbabilityTheory.exists_nontrivial_lmc_stochastic_witness`: stochastic joint-hypothesis
  non-vacuity witness for `D = 2` LMC on a product Gaussian probability space.
* `ProbabilityTheory.arOneCoregMatrix`, `ProbabilityTheory.arOneCoregMatrix_col_zero`,
  `ProbabilityTheory.arOneCoregMatrix_col_one`: two-level AR(1)-cokriging coregionalization matrix
  and closed-form auto/cross-covariance entries.
* `ProbabilityTheory.arOneCokrigingMean`, `ProbabilityTheory.arOneCokrigingCov`,
  `ProbabilityTheory.isCovarianceKernel_arOneCokrigingCov`,
  `ProbabilityTheory.arOneCokrigingMean_noiseless_exact`,
  `ProbabilityTheory.arOneCokrigingCov_noiseless_exact`: AR(1)-cokriging posterior mean and
  covariance kernel, and exact noiseless decompositions under nested low- and high-fidelity
  designs.
* `ProbabilityTheory.exists_nontrivial_arOneCokriging_fin_two`,
  `ProbabilityTheory.exists_nontrivial_arOneCokriging_correlated_witness`: concrete `Fin 2` and
  spatially correlated non-subsingleton AR(1)-cokriging non-vacuity witnesses.

## Source correspondence

From `main.tex` (`arXiv:2102.13403 (v1)`):

* Section 2.2 Multi-fidelity GPR, Eq. (6) (`\label{vvgpr}`, `main.tex:201-203`):
  `ProbabilityTheory.lmcProcess`.
* Section 2.2 Multi-fidelity GPR, Eq. (7) (`main.tex:205-207`): `ProbabilityTheory.lmcKernel`,
  `ProbabilityTheory.lmcScalarKernel`, `ProbabilityTheory.isCovarianceKernel_lmcScalarKernel`,
  `ProbabilityTheory.isGaussianProcess_lmcProcess`, `ProbabilityTheory.integral_lmcProcess`,
  `ProbabilityTheory.covariance_lmcProcess`,
  `ProbabilityTheory.exists_nontrivial_lmc_stochastic_witness`.
* Section 2.2 AR(1)-cokriging, Eq. (8) (`main.tex:210-215`): `ProbabilityTheory.arOneCoregMatrix`,
  `ProbabilityTheory.arOneCoregMatrix_col_zero`, `ProbabilityTheory.arOneCoregMatrix_col_one`,
  `ProbabilityTheory.lmcProcess_arOne_high`, `ProbabilityTheory.lmcProcess_arOne_low`,
  `ProbabilityTheory.lmcKernel_arOne_zero_zero`, `ProbabilityTheory.lmcKernel_arOne_zero_one`,
  `ProbabilityTheory.lmcKernel_arOne_one_zero`, `ProbabilityTheory.lmcKernel_arOne_one_one`,
  `ProbabilityTheory.arOneCokrigingMean`, `ProbabilityTheory.arOneCokrigingCov`,
  `ProbabilityTheory.isCovarianceKernel_arOneCokrigingCov`,
  `ProbabilityTheory.arOneCokrigingMean_noiseless_exact`,
  `ProbabilityTheory.arOneCokrigingCov_noiseless_exact`,
  `ProbabilityTheory.exists_nontrivial_arOneCokriging_fin_two`,
  `ProbabilityTheory.exists_nontrivial_arOneCokriging_correlated_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_13403

open _root_.ProbabilityTheory

namespace ProbabilityTheory

open scoped Matrix
open MeasureTheory Finset

section MultiFidelityLMC

/-- Linear Model of Coregionalization (LMC) multi-output process (Eq. (6))
$f_i(\mathbf{x}) = \sum_{j=0}^{D-1} a_{ij} u_j(\mathbf{x})$. -/
def lmcProcess {D : ℕ} {T Ω : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    (u : Fin D → T → Ω → ℝ) (i : Fin D) (x : T) (ω : Ω) : ℝ :=
  ∑ j : Fin D, a i j * u j x ω

lemma lmcProcess_def {D : ℕ} {T Ω : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    (u : Fin D → T → Ω → ℝ) (i : Fin D) (x : T) (ω : Ω) :
    lmcProcess a u i x ω = ∑ j : Fin D, a i j * u j x ω := rfl

@[simp, grind =]
lemma lmcProcess_zero_matrix {D : ℕ} {T Ω : Type*} (u : Fin D → T → Ω → ℝ) (i : Fin D) (x : T)
    (ω : Ω) :
    lmcProcess (0 : Matrix (Fin D) (Fin D) ℝ) u i x ω = 0 := by
  simp [lmcProcess_def]

/-- LMC matrix-valued kernel (Eq. (7))
$\mathcal{K}(\mathbf{x}, \mathbf{x}') = \sum_{j=0}^{D-1} \mathbf{a}_j \mathbf{a}_j^{\mathrm{T}}
\kappa_j(\mathbf{x}, \mathbf{x}')$. -/
def lmcKernel {D : ℕ} {T : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    (κ : Fin D → T → T → ℝ) (x x' : T) : Matrix (Fin D) (Fin D) ℝ :=
  ∑ j : Fin D, κ j x x' • Matrix.vecMulVec (fun i ↦ a i j) (fun i' ↦ a i' j)

lemma lmcKernel_def {D : ℕ} {T : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    (κ : Fin D → T → T → ℝ) (x x' : T) :
    lmcKernel a κ x x' =
      ∑ j : Fin D, κ j x x' • Matrix.vecMulVec (fun i ↦ a i j) (fun i' ↦ a i' j) := rfl

@[simp, grind =]
lemma lmcKernel_apply {D : ℕ} {T : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    (κ : Fin D → T → T → ℝ) (x x' : T) (i i' : Fin D) :
    lmcKernel a κ x x' i i' = ∑ j : Fin D, a i j * a i' j * κ j x x' := by
  simp only [lmcKernel_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Scalarized kernel on `Fin D × T` associated with `lmcKernel` (Eq. (7)):
$\mathcal{K}_{\mathrm{scalar}}((i, \mathbf{x}), (i', \mathbf{x}')) =
(\mathcal{K}(\mathbf{x}, \mathbf{x}'))_{i, i'}$. -/
def lmcScalarKernel {D : ℕ} {T : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    (κ : Fin D → T → T → ℝ) (p q : Fin D × T) : ℝ :=
  lmcKernel a κ p.2 q.2 p.1 q.1

lemma lmcScalarKernel_def {D : ℕ} {T : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    (κ : Fin D → T → T → ℝ) (p q : Fin D × T) :
    lmcScalarKernel a κ p q = lmcKernel a κ p.2 q.2 p.1 q.1 := rfl

@[simp, grind =]
lemma lmcScalarKernel_apply {D : ℕ} {T : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    (κ : Fin D → T → T → ℝ) (i i' : Fin D) (x x' : T) :
    lmcScalarKernel a κ (i, x) (i', x') = ∑ j : Fin D, a i j * a i' j * κ j x x' := by
  rw [lmcScalarKernel_def, lmcKernel_apply]

/-- If each component kernel `κ j` is a covariance kernel, then `lmcScalarKernel a κ` is a
covariance kernel on `Fin D × T`. -/
theorem isCovarianceKernel_lmcScalarKernel {D : ℕ} {T : Type*} (a : Matrix (Fin D) (Fin D) ℝ)
    {κ : Fin D → T → T → ℝ} (hκ : ∀ j : Fin D, IsCovarianceKernel (κ j)) :
    IsCovarianceKernel (lmcScalarKernel a κ) := by
  classical
  intro I
  have hsum : (Matrix.of fun p q : I ↦ lmcScalarKernel a κ p.1 q.1) =
      ∑ j : Fin D, Matrix.of fun p q : I ↦ a p.1.1 j * κ j p.1.2 q.1.2 * a q.1.1 j := by
    ext p q
    simp only [Matrix.of_apply, Matrix.sum_apply, lmcScalarKernel_def, lmcKernel_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  have hκj : (Matrix.of fun p q : I ↦ κ j p.1.2 q.1.2).PosSemidef := by
    have hsub := (hκ j (I.image Prod.snd)).submatrix
      (fun p : I ↦ (⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩ : ↥(I.image Prod.snd)))
    have heq : (Matrix.of fun p q : I ↦ κ j p.1.2 q.1.2) =
        (Matrix.of fun x y : ↥(I.image Prod.snd) ↦ κ j x.1 y.1).submatrix
          (fun p : I ↦ ⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩)
          (fun p : I ↦ ⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩) := rfl
    rwa [heq]
  have hHerm : (Matrix.of fun p q : I ↦ a p.1.1 j * κ j p.1.2 q.1.2 * a q.1.1 j).IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q ↦ ?_
    simp only [Matrix.of_apply, star_trivial]
    rw [(hκ j).symm q.1.2 p.1.2]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun c ↦ ?_
  let d : I → ℝ := fun p ↦ a p.1.1 j * c p
  have hquad : star c ⬝ᵥ
      ((Matrix.of fun p q : I ↦ a p.1.1 j * κ j p.1.2 q.1.2 * a q.1.1 j) *ᵥ c) =
      star d ⬝ᵥ ((Matrix.of fun p q : I ↦ κ j p.1.2 q.1.2) *ᵥ d) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, d,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hquad]
  exact hκj.dotProduct_mulVec_nonneg d

/-- When the latent Gaussian processes `u j` are independent (`iIndepFun`), the multi-output LMC
process `(i, x) ↦ lmcProcess a u i x` is jointly a Gaussian process. -/
theorem isGaussianProcess_lmcProcess {D : ℕ} {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (a : Matrix (Fin D) (Fin D) ℝ) {u : Fin D → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin D, IsGaussianProcess (u j) P)
    (hu_indep : iIndepFun (fun j ω x ↦ u j x ω) P) :
    IsGaussianProcess (fun (p : Fin D × T) ω ↦ lmcProcess a u p.1 p.2 ω) P := by
  have : IsProbabilityMeasure P := hu_indep.isProbabilityMeasure
  classical
  have hjoint : IsGaussianProcess (fun (q : Fin D × T) ω ↦ u q.1 q.2 ω) P := by
    refine ⟨fun J ↦ ?_⟩
    let TJ : Finset T := J.image Prod.snd
    have hcomp : ∀ j : Fin D, HasGaussianLaw (fun ω (t : TJ) ↦ u j t.1 ω) P :=
      fun j ↦ (hu_gp j).hasGaussianLaw TJ
    have hindJ : iIndepFun (fun j ω (t : TJ) ↦ u j t.1 ω) P :=
      hu_indep.comp (fun _ (f : T → ℝ) (t : TJ) ↦ f t.1)
        (fun _ ↦ Measurable.of_eval fun t ↦ measurable_pi_apply t.1)
    let L : (Fin D → TJ → ℝ) →L[ℝ] (J → ℝ) :=
      { toFun g q := g q.1.1 ⟨q.1.2, Finset.mem_image_of_mem _ q.2⟩
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    have heq : (fun ω ↦ J.restrict (fun q : Fin D × T ↦ u q.1 q.2 ω)) =
        L ∘ (fun ω j (t : TJ) ↦ u j t.1 ω) := rfl
    rw [heq]
    exact (hindJ.hasGaussianLaw hcomp).map L
  refine hjoint.of_isGaussianProcess fun p ↦ ?_
  let J : Finset (Fin D × T) := Finset.univ.image (fun j : Fin D ↦ (j, p.2))
  let L : (J → ℝ) →L[ℝ] ℝ :=
    { toFun z := ∑ j : Fin D, a p.1 j * z ⟨(j, p.2), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      map_add' z₁ z₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' c z := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  refine ⟨J, L, fun ω ↦ ?_⟩
  rfl

/-- Mean of `lmcProcess a u i x` is `0` whenever each latent process `u j` has mean `0`. -/
theorem integral_lmcProcess {D : ℕ} {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (a : Matrix (Fin D) (Fin D) ℝ) {u : Fin D → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin D, IsGaussianProcess (u j) P)
    (hu_mean : ∀ j : Fin D, ∀ x : T, ∫ ω, u j x ω ∂P = 0) (i : Fin D) (x : T) :
    ∫ ω, lmcProcess a u i x ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hu_gp i).isProbabilityMeasure
  have hint : ∀ j : Fin D, Integrable (fun ω ↦ a i j * u j x ω) P := fun j ↦
    ((hu_gp j).hasGaussianLaw_eval x).integrable.const_mul (a i j)
  have hsum : (fun ω ↦ lmcProcess a u i x ω) = fun ω ↦ ∑ j : Fin D, a i j * u j x ω := rfl
  rw [hsum, integral_finsetSum _ fun j _ ↦ hint j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, hu_mean j x, mul_zero]

/-- Cross-covariance of `lmcProcess a u` between `(i, x)` and `(i', x')` equals
`lmcKernel a κ x x' i i'`. -/
theorem covariance_lmcProcess {D : ℕ} {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (a : Matrix (Fin D) (Fin D) ℝ) {u : Fin D → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin D, IsGaussianProcess (u j) P)
    (hu_indep : iIndepFun (fun j ω x ↦ u j x ω) P)
    {κ : Fin D → T → T → ℝ} (hu_cov : ∀ j : Fin D, ∀ x x' : T, cov[u j x, u j x'; P] = κ j x x')
    (i i' : Fin D) (x x' : T) :
    cov[lmcProcess a u i x, lmcProcess a u i' x'; P] = lmcKernel a κ x x' i i' := by
  have : IsProbabilityMeasure P := hu_indep.isProbabilityMeasure
  have hu_mem : ∀ j : Fin D, ∀ t : T, MemLp (u j t) 2 P :=
    fun j t ↦ ((hu_gp j).hasGaussianLaw_eval t).memLp_two
  rw [show lmcProcess a u i x = fun ω ↦ ∑ j : Fin D, a i j * u j x ω from rfl,
    show lmcProcess a u i' x' = fun ω ↦ ∑ j' : Fin D, a i' j' * u j' x' ω from rfl,
    covariance_fun_sum_fun_sum (fun j ↦ (hu_mem j x).const_mul (a i j))
      (fun j' ↦ (hu_mem j' x').const_mul (a i' j')),
    lmcKernel_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [covariance_const_mul_left, covariance_const_mul_right, hu_cov j x x']; ring
  · intro j' _ hj'
    have hind : IndepFun (u j x) (u j' x') P :=
      (hu_indep.indepFun hj'.symm).comp (measurable_pi_apply x) (measurable_pi_apply x')
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hind.covariance_eq_zero (hu_mem j x) (hu_mem j' x'), mul_zero, mul_zero]
  · intro hj_not
    exact False.elim (hj_not (Finset.mem_univ j))

private lemma isGaussianProcess_comp_measurePreserving {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {κ : T → T → ℝ} {hκ : IsCovarianceKernel κ} {π : Ω → T → ℝ}
    (hπ : MeasurePreserving π P (gaussianProcessLaw 0 κ hκ)) :
    IsGaussianProcess (fun t ω ↦ π ω t) P := by
  refine ⟨fun I ↦ ?_⟩
  have hm : AEMeasurable (fun ω ↦ I.restrict (fun t ↦ π ω t)) P :=
    (Finset.measurable_restrict I).comp_aemeasurable hπ.measurable.aemeasurable
  have hmap : P.map (fun ω ↦ I.restrict (fun t ↦ π ω t)) = gaussianProjectiveFamily 0 κ I := by
    change P.map (I.restrict ∘ π) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable
      hπ.measurable.aemeasurable, hπ.map_eq, map_restrict_gaussianProcessLaw]
  have : IsGaussian (P.map (fun ω ↦ I.restrict (fun t ↦ π ω t))) := by
    rw [hmap]; infer_instance
  exact IsGaussian.hasGaussianLaw hm

private lemma integral_comp_measurePreserving {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {κ : T → T → ℝ} {hκ : IsCovarianceKernel κ} {π : Ω → T → ℝ}
    (hπ : MeasurePreserving π P (gaussianProcessLaw 0 κ hκ)) (t : T) :
    ∫ ω, π ω t ∂P = 0 := by
  have hlaw : HasLaw (fun ω ↦ π ω t) (gaussianReal 0 (κ t t).toNNReal) P :=
    (hasLaw_eval_gaussianProcessLaw 0 κ hκ t).comp hπ.hasLaw
  rw [hlaw.integral_eq, integral_id_gaussianReal]

private lemma covariance_comp_measurePreserving {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {κ : T → T → ℝ} {hκ : IsCovarianceKernel κ} {π : Ω → T → ℝ}
    (hπ : MeasurePreserving π P (gaussianProcessLaw 0 κ hκ)) (s t : T) :
    cov[fun ω ↦ π ω s, fun ω ↦ π ω t; P] = κ s t :=
  (hπ.hasLaw.covariance_fun_comp (f := fun ω' : T → ℝ ↦ ω' s) (g := fun ω' : T → ℝ ↦ ω' t)
    (measurable_pi_apply s).aemeasurable (measurable_pi_apply t).aemeasurable).trans
    (covariance_eval_gaussianProcessLaw 0 κ hκ s t)

/-- Concrete stochastic joint-hypothesis non-vacuity witness for `D = 2` Linear Model of
Coregionalization (LMC) on the product Gaussian space `Fin 2 → (ℝ → ℝ)`: realizes two independent
zero-mean Gaussian processes `u 0`, `u 1` with genuinely correlated kernels
`κ 0 s t = 1 + s * t` and `κ 1 s t = 1 + 2 * s * t`, verifying all joint hypotheses and conclusions
of `isGaussianProcess_lmcProcess`, `integral_lmcProcess`, and `covariance_lmcProcess`, together with
nontrivial off-diagonal cross-covariance `cov[lmcProcess a u 0 1, lmcProcess a u 1 2; P] = 11`. -/
theorem exists_nontrivial_lmc_stochastic_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (a : Matrix (Fin 2) (Fin 2) ℝ)
      (κ : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 2 → ℝ → Ω → ℝ),
      (∀ j : Fin 2, IsCovarianceKernel (κ j)) ∧
      κ 0 1 2 ≠ 0 ∧ κ 1 1 2 ≠ 0 ∧
      IsCovarianceKernel (lmcScalarKernel a κ) ∧
      (∀ j : Fin 2, IsGaussianProcess (u j) P) ∧
      iIndepFun (fun j ω x ↦ u j x ω) P ∧
      (∀ j : Fin 2, ∀ x : ℝ, ∫ ω, u j x ω ∂P = 0) ∧
      (∀ j : Fin 2, ∀ x x' : ℝ, cov[u j x, u j x'; P] = κ j x x') ∧
      IsGaussianProcess (fun (p : Fin 2 × ℝ) ω ↦ lmcProcess a u p.1 p.2 ω) P ∧
      (∀ i : Fin 2, ∀ x : ℝ, ∫ ω, lmcProcess a u i x ω ∂P = 0) ∧
      (∀ i i' : Fin 2, ∀ x x' : ℝ,
        cov[lmcProcess a u i x, lmcProcess a u i' x'; P] = lmcKernel a κ x x' i i') ∧
      cov[lmcProcess a u 0 1, lmcProcess a u 1 2; P] = 11 := by
  have hinner : IsCovarianceKernel (fun s t : ℝ ↦ s * t) := by
    simpa [mul_comm] using isCovarianceKernel_inner (fun x : ℝ ↦ x)
  let κ : Fin 2 → ℝ → ℝ → ℝ := fun j s t ↦ 1 + ((j : ℕ) + 1 : ℝ) * (s * t)
  have hκ : ∀ j : Fin 2, IsCovarianceKernel (κ j) := fun j ↦
    (isCovarianceKernel_const zero_le_one).add (hinner.smul (by positivity))
  let P : Measure (Fin 2 → ℝ → ℝ) := Measure.pi fun j : Fin 2 ↦ gaussianProcessLaw 0 (κ j) (hκ j)
  let u : Fin 2 → ℝ → (Fin 2 → ℝ → ℝ) → ℝ := fun j x ω ↦ ω j x
  let a : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
  have hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P := fun j ↦
    isGaussianProcess_comp_measurePreserving
      (measurePreserving_eval (fun j ↦ gaussianProcessLaw 0 (κ j) (hκ j)) j)
  have hu_indep : iIndepFun (fun j ω x ↦ u j x ω) P :=
    iIndepFun_pi (X := fun _ (f : ℝ → ℝ) ↦ f) fun _ ↦ aemeasurable_id
  have hu_mean : ∀ j : Fin 2, ∀ x : ℝ, ∫ ω, u j x ω ∂P = 0 := fun j ↦
    integral_comp_measurePreserving
      (measurePreserving_eval (fun j ↦ gaussianProcessLaw 0 (κ j) (hκ j)) j)
  have hu_cov : ∀ j : Fin 2, ∀ x x' : ℝ, cov[u j x, u j x'; P] = κ j x x' := fun j ↦
    covariance_comp_measurePreserving
      (measurePreserving_eval (fun j ↦ gaussianProcessLaw 0 (κ j) (hκ j)) j)
  have hcov_off : cov[lmcProcess a u 0 1, lmcProcess a u 1 2; P] = 11 := by
    rw [covariance_lmcProcess a hu_gp hu_indep hu_cov]
    simp [lmcKernel_apply, Fin.sum_univ_two, a, κ]
    norm_num
  refine ⟨Fin 2 → ℝ → ℝ, inferInstance, inferInstance, P, inferInstance, a, κ, u,
    hκ, by norm_num [κ], by norm_num [κ], isCovarianceKernel_lmcScalarKernel a hκ,
    hu_gp, hu_indep, hu_mean, hu_cov,
    isGaussianProcess_lmcProcess a hu_gp hu_indep,
    integral_lmcProcess a hu_gp hu_mean,
    covariance_lmcProcess a hu_gp hu_indep hu_cov,
    hcov_off⟩

end MultiFidelityLMC

section AR1Cokriging

/-- Two-level AR(1)-cokriging coregionalization matrix (Eq. (8)) with columns
$(\rho, 1)^{\mathrm{T}}$ and $(1, 0)^{\mathrm{T}}$:
$\begin{pmatrix} \rho & 1 \\ 1 & 0 \end{pmatrix}$. -/
def arOneCoregMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ρ
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

lemma arOneCoregMatrix_def (ρ : ℝ) :
    arOneCoregMatrix ρ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => ρ
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 0 := rfl

@[simp, grind =]
lemma arOneCoregMatrix_zero_zero (ρ : ℝ) : arOneCoregMatrix ρ 0 0 = ρ := rfl

@[simp, grind =]
lemma arOneCoregMatrix_zero_one (ρ : ℝ) : arOneCoregMatrix ρ 0 1 = 1 := rfl

@[simp, grind =]
lemma arOneCoregMatrix_one_zero (ρ : ℝ) : arOneCoregMatrix ρ 1 0 = 1 := rfl

@[simp, grind =]
lemma arOneCoregMatrix_one_one (ρ : ℝ) : arOneCoregMatrix ρ 1 1 = 0 := rfl

/-- First column of `arOneCoregMatrix ρ` is `![ρ, 1]`. -/
theorem arOneCoregMatrix_col_zero (ρ : ℝ) :
    (arOneCoregMatrix ρ).col 0 = ![ρ, 1] := by
  ext i; fin_cases i <;> rfl

/-- Second column of `arOneCoregMatrix ρ` is `![1, 0]`. -/
theorem arOneCoregMatrix_col_one (ρ : ℝ) :
    (arOneCoregMatrix ρ).col 1 = ![1, 0] := by
  ext i; fin_cases i <;> rfl

/-- Evaluation of the high-fidelity component ($i = 0$) of the AR(1) LMC process:
$f_H(\mathbf{x}) = \rho u_0(\mathbf{x}) + u_1(\mathbf{x})$. -/
theorem lmcProcess_arOne_high {T Ω : Type*} (ρ : ℝ) (u : Fin 2 → T → Ω → ℝ) (x : T) (ω : Ω) :
    lmcProcess (arOneCoregMatrix ρ) u 0 x ω = ρ * u 0 x ω + u 1 x ω := by
  simp [lmcProcess_def, Fin.sum_univ_two]

/-- Evaluation of the low-fidelity component ($i = 1$) of the AR(1) LMC process:
$f_L(\mathbf{x}) = u_0(\mathbf{x})$. -/
theorem lmcProcess_arOne_low {T Ω : Type*} (ρ : ℝ) (u : Fin 2 → T → Ω → ℝ) (x : T) (ω : Ω) :
    lmcProcess (arOneCoregMatrix ρ) u 1 x ω = u 0 x ω := by
  simp [lmcProcess_def, Fin.sum_univ_two]

/-- Closed-form AR(1) high-fidelity auto-covariance entry:
$\mathcal{K}_{0,0}(\mathbf{x}, \mathbf{x}') = \rho^2 \kappa_1(\mathbf{x}, \mathbf{x}') +
\kappa_2(\mathbf{x}, \mathbf{x}')$. -/
theorem lmcKernel_arOne_zero_zero {T : Type*} (ρ : ℝ) (κ₁ κ₂ : T → T → ℝ) (x x' : T) :
    lmcKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)) x x' 0 0 =
      ρ ^ 2 * κ₁ x x' + κ₂ x x' := by
  simp only [lmcKernel_apply, Fin.sum_univ_two, Fin.cases_zero, arOneCoregMatrix_zero_zero,
    arOneCoregMatrix_zero_one]
  change ρ * ρ * κ₁ x x' + 1 * 1 * κ₂ x x' = ρ ^ 2 * κ₁ x x' + κ₂ x x'
  ring

/-- Closed-form AR(1) high-low cross-covariance entry:
$\mathcal{K}_{0,1}(\mathbf{x}, \mathbf{x}') = \rho \kappa_1(\mathbf{x}, \mathbf{x}')$. -/
theorem lmcKernel_arOne_zero_one {T : Type*} (ρ : ℝ) (κ₁ κ₂ : T → T → ℝ) (x x' : T) :
    lmcKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)) x x' 0 1 = ρ * κ₁ x x' := by
  simp [lmcKernel_apply, Fin.sum_univ_two]

/-- Closed-form AR(1) low-high cross-covariance entry:
$\mathcal{K}_{1,0}(\mathbf{x}, \mathbf{x}') = \rho \kappa_1(\mathbf{x}, \mathbf{x}')$. -/
theorem lmcKernel_arOne_one_zero {T : Type*} (ρ : ℝ) (κ₁ κ₂ : T → T → ℝ) (x x' : T) :
    lmcKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)) x x' 1 0 = ρ * κ₁ x x' := by
  simp [lmcKernel_apply, Fin.sum_univ_two]

/-- Closed-form AR(1) low-fidelity auto-covariance entry:
$\mathcal{K}_{1,1}(\mathbf{x}, \mathbf{x}') = \kappa_1(\mathbf{x}, \mathbf{x}')$. -/
theorem lmcKernel_arOne_one_one {T : Type*} (ρ : ℝ) (κ₁ κ₂ : T → T → ℝ) (x x' : T) :
    lmcKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)) x x' 1 1 = κ₁ x x' := by
  simp [lmcKernel_apply, Fin.sum_univ_two]

/-- Two-level AR(1)-cokriging posterior predictive mean for the high-fidelity component ($i = 0$)
given high-fidelity training pairs `(X_H, y_H)` and low-fidelity training pairs `(X_L, y_L)`. -/
noncomputable def arOneCokrigingMean {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] (ρ : ℝ) (κ₁ κ₂ : T → T → ℝ)
    (XH : nH → T) (XL : nL → T) (yH : nH → ℝ) (yL : nL → ℝ) (χ : ℝ) (s : T) : ℝ :=
  gprPosteriorMean (lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)))
    (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j)))
    (Sum.elim yH yL) χ ((0 : Fin 2), s)

lemma arOneCokrigingMean_def {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] (ρ : ℝ) (κ₁ κ₂ : T → T → ℝ)
    (XH : nH → T) (XL : nL → T) (yH : nH → ℝ) (yL : nL → ℝ) (χ : ℝ) (s : T) :
    arOneCokrigingMean ρ κ₁ κ₂ XH XL yH yL χ s =
      gprPosteriorMean (lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)))
        (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j)))
        (Sum.elim yH yL) χ ((0 : Fin 2), s) := rfl

/-- Two-level AR(1)-cokriging posterior predictive covariance for the high-fidelity component
($i = 0$). -/
noncomputable def arOneCokrigingCov {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] (ρ : ℝ) (κ₁ κ₂ : T → T → ℝ)
    (XH : nH → T) (XL : nL → T) (χ : ℝ) (s s' : T) : ℝ :=
  gprPosteriorCov (lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)))
    (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j)))
    χ ((0 : Fin 2), s) ((0 : Fin 2), s')

lemma arOneCokrigingCov_def {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] (ρ : ℝ) (κ₁ κ₂ : T → T → ℝ)
    (XH : nH → T) (XL : nL → T) (χ : ℝ) (s s' : T) :
    arOneCokrigingCov ρ κ₁ κ₂ XH XL χ s s' =
      gprPosteriorCov (lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)))
        (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j)))
        χ ((0 : Fin 2), s) ((0 : Fin 2), s') := rfl

/-- The AR(1)-cokriging posterior predictive covariance `arOneCokrigingCov` is a valid covariance
kernel whenever `κ₁` and `κ₂` are covariance kernels and the joint noisy Gram matrix is positive
definite. -/
theorem isCovarianceKernel_arOneCokrigingCov {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] (ρ : ℝ) {κ₁ κ₂ : T → T → ℝ}
    (hκ₁ : IsCovarianceKernel κ₁) (hκ₂ : IsCovarianceKernel κ₂)
    (XH : nH → T) (XL : nL → T) {χ : ℝ}
    (hKy : (gprNoiseMatrix (lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)))
      (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))) χ).PosDef) :
    IsCovarianceKernel (arOneCokrigingCov ρ κ₁ κ₂ XH XL χ) := by
  have hLMC : IsCovarianceKernel
      (lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂))) :=
    isCovarianceKernel_lmcScalarKernel (arOneCoregMatrix ρ) fun j ↦ by
      fin_cases j <;> assumption
  exact (isCovarianceKernel_gprPosteriorCov hLMC hKy).comp (fun s ↦ ((0 : Fin 2), s))

private lemma arOneJointGram_mulVec_sol {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] (ρ : ℝ) {κ₁ κ₂ : T → T → ℝ}
    {XH : nH → T} {XL : nL → T} (ι : nH → nL) (hXH : XH = XL ∘ ι)
    (hG₁ : (kernelGramMatrix κ₁ XL).PosDef) (hG₂ : (kernelGramMatrix κ₂ XH).PosDef)
    (yH : nH → ℝ) (yL : nL → ℝ) :
    let K := lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂))
    let Xjoint : nH ⊕ nL → Fin 2 × T :=
      Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))
    let αL : nL → ℝ := (kernelGramMatrix κ₁ XL)⁻¹ *ᵥ yL
    let αδ : nH → ℝ := (kernelGramMatrix κ₂ XH)⁻¹ *ᵥ (fun i ↦ yH i - ρ * yL (ι i))
    let c : nH ⊕ nL → ℝ :=
      Sum.elim αδ (fun j ↦ αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0)
    kernelGramMatrix K Xjoint *ᵥ c = Sum.elim yH yL := by
  intro K Xjoint αL αδ c
  let G₁ := kernelGramMatrix κ₁ XL
  let G₂ := kernelGramMatrix κ₂ XH
  let δy : nH → ℝ := fun i ↦ yH i - ρ * yL (ι i)
  have hG₁αL : G₁ *ᵥ αL = yL := by
    rw [show αL = G₁⁻¹ *ᵥ yL from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv G₁ hG₁.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hG₂αδ : G₂ *ᵥ αδ = δy := by
    rw [show αδ = G₂⁻¹ *ᵥ δy from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv G₂ hG₂.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hP_αL : ∀ i : nH, (∑ j : nL, κ₁ (XH i) (XL j) * αL j) = yL (ι i) := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, G₁, hXH] using congrFun hG₁αL (ι i)
  have hpush_sum : ∀ j : nL,
      (∑ i : nH, κ₁ (XL j) (XH i) * αδ i) =
      ∑ k : nL, κ₁ (XL j) (XL k) * (∑ i : nH, αδ i * if ι i = k then 1 else 0) := fun j ↦ by
    have h1 : ∀ i : nH, κ₁ (XL j) (XH i) * αδ i =
        ∑ k : nL, κ₁ (XL j) (XL k) * (αδ i * if ι i = k then 1 else 0) := fun i ↦ by
      rw [Finset.sum_eq_single (ι i)]
      · simp [hXH]
      · intro k _ hk; simp [hk.symm]
      · intro hi_not; exact False.elim (hi_not (Finset.mem_univ _))
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.mul_sum]
  have hpush_sum' : ∀ i' : nH,
      (∑ j : nL, κ₁ (XH i') (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0)) =
      ∑ i : nH, κ₁ (XH i') (XH i) * αδ i := fun i' ↦ by
    have h1 : ∀ i : nH,
        (∑ j : nL, κ₁ (XH i') (XL j) * (αδ i * if ι i = j then 1 else 0)) =
        κ₁ (XH i') (XH i) * αδ i := fun i ↦ by
      rw [Finset.sum_eq_single (ι i)]
      · simp [hXH]
      · intro j _ hj; simp [hj.symm]
      · intro hi_not; exact False.elim (hi_not (Finset.mem_univ _))
    calc
      (∑ j : nL, κ₁ (XH i') (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0))
          = ∑ j : nL, ∑ i : nH, κ₁ (XH i') (XL j) * (αδ i * if ι i = j then 1 else 0) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : nH, ∑ j : nL, κ₁ (XH i') (XL j) * (αδ i * if ι i = j then 1 else 0) :=
        Finset.sum_comm
      _ = ∑ i : nH, κ₁ (XH i') (XH i) * αδ i := Finset.sum_congr rfl fun i _ ↦ h1 i
  ext u
  cases u with
  | inl i' =>
    simp only [Matrix.mulVec, dotProduct, kernelGramMatrix_apply, Fintype.sum_sum_type,
      Xjoint, Sum.elim_inl, Sum.elim_inr, K, lmcScalarKernel_apply, Fin.sum_univ_two,
      Fin.cases_zero, arOneCoregMatrix_zero_zero, arOneCoregMatrix_zero_one,
      arOneCoregMatrix_one_zero, arOneCoregMatrix_one_one, c]
    change (∑ i : nH, (ρ * ρ * κ₁ (XH i') (XH i) + 1 * 1 * κ₂ (XH i') (XH i)) * αδ i) +
      (∑ j : nL, (ρ * 1 * κ₁ (XH i') (XL j) + 1 * 0 * κ₂ (XH i') (XL j)) *
        (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0)) = yH i'
    have hsub1 :
        (∑ i : nH, (ρ * ρ * κ₁ (XH i') (XH i) + 1 * 1 * κ₂ (XH i') (XH i)) * αδ i) =
        ρ ^ 2 * (∑ i : nH, κ₁ (XH i') (XH i) * αδ i) + (G₂ *ᵥ αδ) i' := by
      simp only [Matrix.mulVec, dotProduct, G₂, kernelGramMatrix_apply]
      calc
        (∑ i : nH, (ρ * ρ * κ₁ (XH i') (XH i) + 1 * 1 * κ₂ (XH i') (XH i)) * αδ i)
            = ∑ i : nH, (ρ ^ 2 * (κ₁ (XH i') (XH i) * αδ i) + κ₂ (XH i') (XH i) * αδ i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hsub2 :
        (∑ j : nL, (ρ * 1 * κ₁ (XH i') (XL j) + 1 * 0 * κ₂ (XH i') (XL j)) *
          (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0)) =
        ρ * (∑ j : nL, κ₁ (XH i') (XL j) * αL j) -
        ρ ^ 2 * (∑ j : nL, κ₁ (XH i') (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0)) := by
      calc
        (∑ j : nL, (ρ * 1 * κ₁ (XH i') (XL j) + 1 * 0 * κ₂ (XH i') (XL j)) *
            (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0))
            = ∑ j : nL, (ρ * (κ₁ (XH i') (XL j) * αL j) -
              ρ ^ 2 * (κ₁ (XH i') (XL j) *
                (∑ i : nH, αδ i * if ι i = j then 1 else 0))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpull : (∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0) =
              ρ * ∑ i : nH, αδ i * if ι i = j then 1 else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hpull]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [hsub1, hsub2, hG₂αδ, hP_αL i', hpush_sum' i']; dsimp [δy]; ring
  | inr j' =>
    simp only [Matrix.mulVec, dotProduct, kernelGramMatrix_apply, Fintype.sum_sum_type,
      Xjoint, Sum.elim_inl, Sum.elim_inr, K, lmcScalarKernel_apply, Fin.sum_univ_two,
      Fin.cases_zero, arOneCoregMatrix_zero_zero, arOneCoregMatrix_zero_one,
      arOneCoregMatrix_one_zero, arOneCoregMatrix_one_one, c]
    change (∑ i : nH, (1 * ρ * κ₁ (XL j') (XH i) + 0 * 1 * κ₂ (XL j') (XH i)) * αδ i) +
      (∑ j : nL, (1 * 1 * κ₁ (XL j') (XL j) + 0 * 0 * κ₂ (XL j') (XL j)) *
        (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0)) = yL j'
    have hsub1 : (∑ i : nH, (1 * ρ * κ₁ (XL j') (XH i) + 0 * 1 * κ₂ (XL j') (XH i)) * αδ i) =
        ρ * (∑ i : nH, κ₁ (XL j') (XH i) * αδ i) := by
      calc
        (∑ i : nH, (1 * ρ * κ₁ (XL j') (XH i) + 0 * 1 * κ₂ (XL j') (XH i)) * αδ i)
            = ∑ i : nH, ρ * (κ₁ (XL j') (XH i) * αδ i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [← Finset.mul_sum]
    have hsub2 : (∑ j : nL, (1 * 1 * κ₁ (XL j') (XL j) + 0 * 0 * κ₂ (XL j') (XL j)) *
          (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0)) =
        (G₁ *ᵥ αL) j' -
        ρ * (∑ j : nL, κ₁ (XL j') (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0)) := by
      simp only [Matrix.mulVec, dotProduct, G₁, kernelGramMatrix_apply]
      calc
        (∑ j : nL, (1 * 1 * κ₁ (XL j') (XL j) + 0 * 0 * κ₂ (XL j') (XL j)) *
            (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0))
            = ∑ j : nL, ((κ₁ (XL j') (XL j) * αL j) -
              ρ * (κ₁ (XL j') (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpull : (∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0) =
              ρ * ∑ i : nH, αδ i * if ι i = j then 1 else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hpull]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub1, hsub2, hG₁αL, hpush_sum j']; ring

private lemma arOneJointGram_posDef_quad {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nL] (ρ : ℝ) {κ₁ : T → T → ℝ} (hκ₁ : IsCovarianceKernel κ₁)
    {XH : nH → T} {XL : nL → T} (ι : nH → nL) (hXH : XH = XL ∘ ι)
    (vH : nH → ℝ) (vL : nL → ℝ) :
    let w : nL → ℝ := fun j ↦ vL j + ρ * ∑ i : nH, if ι i = j then vH i else 0
    w ⬝ᵥ (kernelGramMatrix κ₁ XL *ᵥ w) =
      (∑ j : nL, vL j * ∑ j' : nL, κ₁ (XL j) (XL j') * vL j') +
      2 * ρ * (∑ i : nH, vH i * ∑ j' : nL, κ₁ (XH i) (XL j') * vL j') +
      ρ ^ 2 * (∑ i : nH, vH i * ∑ i' : nH, κ₁ (XH i) (XH i') * vH i') := by
  intro w
  let G₁ := kernelGramMatrix κ₁ XL
  have hw_sum : ∀ x : T,
      (∑ j : nL, κ₁ x (XL j) * w j) =
      (∑ j : nL, κ₁ x (XL j) * vL j) + ρ * ∑ i : nH, κ₁ x (XH i) * vH i := fun x ↦ by
    have h1 : (∑ j : nL, κ₁ x (XL j) * w j) =
        (∑ j : nL, κ₁ x (XL j) * vL j) +
        ρ * ∑ j : nL, κ₁ x (XL j) * ∑ i : nH, if ι i = j then vH i else 0 := by
      simp only [w, mul_add, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]; congr 2
    have h2 : ∀ i : nH, (∑ j : nL, κ₁ x (XL j) * if ι i = j then vH i else 0) =
        κ₁ x (XH i) * vH i := fun i ↦ by
      rw [Finset.sum_eq_single (ι i)]
      · simp [hXH]
      · intro j _ hj; simp [hj.symm]
      · intro hi_not; exact False.elim (hi_not (Finset.mem_univ _))
    calc
      (∑ j : nL, κ₁ x (XL j) * ∑ i : nH, if ι i = j then vH i else 0)
          = ∑ j : nL, ∑ i : nH, κ₁ x (XL j) * if ι i = j then vH i else 0 :=
        Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : nH, ∑ j : nL, κ₁ x (XL j) * if ι i = j then vH i else 0 := Finset.sum_comm
      _ = ∑ i : nH, κ₁ x (XH i) * vH i := Finset.sum_congr rfl fun i _ ↦ h2 i
  have hL : ∀ j : nL, (G₁ *ᵥ w) j =
      (∑ j' : nL, κ₁ (XL j) (XL j') * vL j') +
      ρ * ∑ i' : nH, κ₁ (XL j) (XH i') * vH i' := fun j ↦ by
    simpa [Matrix.mulVec, dotProduct, G₁] using hw_sum (XL j)
  have hswap : (∑ j : nL, vL j * ∑ i' : nH, κ₁ (XL j) (XH i') * vH i') =
      ∑ i' : nH, vH i' * ∑ j : nL, κ₁ (XH i') (XL j) * vL j := by
    calc
      (∑ j : nL, vL j * ∑ i' : nH, κ₁ (XL j) (XH i') * vH i')
          = ∑ j : nL, ∑ i' : nH, vL j * (κ₁ (XL j) (XH i') * vH i') :=
        Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i' : nH, ∑ j : nL, vH i' * (κ₁ (XH i') (XL j) * vL j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hκ₁.symm (XL j) (XH i')]; ring
      _ = ∑ i' : nH, vH i' * ∑ j : nL, κ₁ (XH i') (XL j) * vL j :=
        Finset.sum_congr rfl fun i' _ ↦ (Finset.mul_sum _ _ _).symm
  have hsplit_w : w ⬝ᵥ (G₁ *ᵥ w) =
      (∑ j : nL, vL j * (G₁ *ᵥ w) j) + ρ * ∑ i : nH, vH i * (G₁ *ᵥ w) (ι i) := by
    simp only [dotProduct, w, add_mul, Finset.sum_add_distrib]
    congr 1
    have h3 : ∀ i : nH, (∑ j : nL, (ρ * if ι i = j then vH i else 0) * (G₁ *ᵥ w) j) =
        ρ * (vH i * (G₁ *ᵥ w) (ι i)) := fun i ↦ by
      rw [Finset.sum_eq_single (ι i)]
      · simp; ring
      · intro j _ hj; simp [hj.symm]
      · intro hi_not; exact False.elim (hi_not (Finset.mem_univ _))
    calc
      (∑ j : nL, (ρ * ∑ i : nH, if ι i = j then vH i else 0) * (G₁ *ᵥ w) j)
          = ∑ j : nL, ∑ i : nH, (ρ * if ι i = j then vH i else 0) * (G₁ *ᵥ w) j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : nH, ∑ j : nL, (ρ * if ι i = j then vH i else 0) * (G₁ *ᵥ w) j := Finset.sum_comm
      _ = ∑ i : nH, ρ * (vH i * (G₁ *ᵥ w) (ι i)) := Finset.sum_congr rfl fun i _ ↦ h3 i
      _ = ρ * ∑ i : nH, vH i * (G₁ *ᵥ w) (ι i) := (Finset.mul_sum _ _ _).symm
  rw [hsplit_w]
  simp_rw [hL]
  have hXH_eval : ∀ i : nH, XL (ι i) = XH i := fun i ↦ congrFun hXH.symm i
  have hXH_sum : (∑ i : nH, vH i * (∑ j' : nL, κ₁ (XL (ι i)) (XL j') * vL j' +
        ρ * ∑ i' : nH, κ₁ (XL (ι i)) (XH i') * vH i')) =
      (∑ i : nH, vH i * ∑ j' : nL, κ₁ (XH i) (XL j') * vL j') +
      ρ * (∑ i : nH, vH i * ∑ i' : nH, κ₁ (XH i) (XH i') * vH i') := by
    calc
      (∑ i : nH, vH i * (∑ j' : nL, κ₁ (XL (ι i)) (XL j') * vL j' +
            ρ * ∑ i' : nH, κ₁ (XL (ι i)) (XH i') * vH i'))
          = ∑ i : nH, (vH i * ∑ j' : nL, κ₁ (XH i) (XL j') * vL j' +
            ρ * (vH i * ∑ i' : nH, κ₁ (XH i) (XH i') * vH i')) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hXH_eval i]; ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hL_sum : (∑ x : nL, vL x * (∑ j' : nL, κ₁ (XL x) (XL j') * vL j' +
        ρ * ∑ i' : nH, κ₁ (XL x) (XH i') * vH i')) =
      (∑ x : nL, vL x * ∑ j' : nL, κ₁ (XL x) (XL j') * vL j') +
      ρ * (∑ x : nL, vL x * ∑ i' : nH, κ₁ (XL x) (XH i') * vH i') := by
    calc
      (∑ x : nL, vL x * (∑ j' : nL, κ₁ (XL x) (XL j') * vL j' +
            ρ * ∑ i' : nH, κ₁ (XL x) (XH i') * vH i'))
          = ∑ x : nL, (vL x * ∑ j' : nL, κ₁ (XL x) (XL j') * vL j' +
            ρ * (vL x * ∑ i' : nH, κ₁ (XL x) (XH i') * vH i')) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hXH_sum, hL_sum, hswap]; ring

private lemma arOneJointGram_posDef {T nH nL : Type*} (hFH : Fintype nH) (hFL : Fintype nL)
    (ρ : ℝ) {κ₁ κ₂ : T → T → ℝ}
    (hκ₁ : IsCovarianceKernel κ₁) (hκ₂ : IsCovarianceKernel κ₂)
    {XH : nH → T} {XL : nL → T} (ι : nH → nL) (hXH : XH = XL ∘ ι)
    (hG₁ : (kernelGramMatrix κ₁ XL).PosDef) (hG₂ : (kernelGramMatrix κ₂ XH).PosDef) :
    (kernelGramMatrix (lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂)))
      (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j)))).PosDef := by
  classical
  let K := lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂))
  let Xjoint : nH ⊕ nL → Fin 2 × T :=
    Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))
  let Gjoint : Matrix (nH ⊕ nL) (nH ⊕ nL) ℝ := kernelGramMatrix K Xjoint
  let G₁ := kernelGramMatrix κ₁ XL
  let G₂ := kernelGramMatrix κ₂ XH
  have hK_cov : IsCovarianceKernel K :=
    isCovarianceKernel_lmcScalarKernel (arOneCoregMatrix ρ) fun j ↦ by
      fin_cases j <;> assumption
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_kernelGramMatrix hK_cov Xjoint).isHermitian fun v hv ↦ ?_
  let vH : nH → ℝ := fun i ↦ v (Sum.inl i)
  let vL : nL → ℝ := fun j ↦ v (Sum.inr j)
  let w : nL → ℝ := fun j ↦ vL j + ρ * ∑ i : nH, if ι i = j then vH i else 0
  have hGjoint_expand : star v ⬝ᵥ (Gjoint *ᵥ v) = w ⬝ᵥ (G₁ *ᵥ w) + vH ⬝ᵥ (G₂ *ᵥ vH) := by
    rw [arOneJointGram_posDef_quad ρ hκ₁ ι hXH vH vL]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type,
      Gjoint, kernelGramMatrix_apply, Xjoint, Sum.elim_inl, Sum.elim_inr, K,
      lmcScalarKernel_apply, Fin.sum_univ_two, Fin.cases_zero,
      arOneCoregMatrix_zero_zero, arOneCoregMatrix_zero_one, arOneCoregMatrix_one_zero,
      arOneCoregMatrix_one_one, G₂, vH, vL]
    change (∑ i : nH, v (Sum.inl i) *
        ((∑ i' : nH, (ρ * ρ * κ₁ (XH i) (XH i') + 1 * 1 * κ₂ (XH i) (XH i')) * v (Sum.inl i')) +
        (∑ j : nL, (ρ * 1 * κ₁ (XH i) (XL j) + 1 * 0 * κ₂ (XH i) (XL j)) * v (Sum.inr j)))) +
      (∑ j : nL, v (Sum.inr j) *
        ((∑ i : nH, (1 * ρ * κ₁ (XL j) (XH i) + 0 * 1 * κ₂ (XL j) (XH i)) * v (Sum.inl i)) +
        (∑ j' : nL, (1 * 1 * κ₁ (XL j) (XL j') + 0 * 0 * κ₂ (XL j) (XL j')) * v (Sum.inr j')))) =
      (∑ j : nL, v (Sum.inr j) * ∑ j' : nL, κ₁ (XL j) (XL j') * v (Sum.inr j')) +
      2 * ρ * (∑ i : nH, v (Sum.inl i) * ∑ j' : nL, κ₁ (XH i) (XL j') * v (Sum.inr j')) +
      ρ ^ 2 * (∑ i : nH, v (Sum.inl i) * ∑ i' : nH, κ₁ (XH i) (XH i') * v (Sum.inl i')) +
      ∑ i : nH, v (Sum.inl i) * ∑ i' : nH, κ₂ (XH i) (XH i') * v (Sum.inl i')
    have hcross : (∑ j : nL, v (Sum.inr j) * ∑ i : nH,
          (1 * ρ * κ₁ (XL j) (XH i) + 0 * 1 * κ₂ (XL j) (XH i)) * v (Sum.inl i)) =
        ρ * (∑ i : nH, v (Sum.inl i) * ∑ j : nL, κ₁ (XH i) (XL j) * v (Sum.inr j)) := by
      calc
        (∑ j : nL, v (Sum.inr j) * ∑ i : nH,
            (1 * ρ * κ₁ (XL j) (XH i) + 0 * 1 * κ₂ (XL j) (XH i)) * v (Sum.inl i))
            = ∑ j : nL, ∑ i : nH, ρ * (v (Sum.inl i) * (κ₁ (XH i) (XL j) * v (Sum.inr j))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hκ₁.symm (XL j) (XH i)]; ring
        _ = ∑ i : nH, ∑ j : nL, ρ * (v (Sum.inl i) * (κ₁ (XH i) (XL j) * v (Sum.inr j))) :=
          Finset.sum_comm
        _ = ρ * ∑ i : nH, v (Sum.inl i) * ∑ j : nL, κ₁ (XH i) (XL j) * v (Sum.inr j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
    have hLH : (∑ i : nH, v (Sum.inl i) * ∑ j : nL,
          (ρ * 1 * κ₁ (XH i) (XL j) + 1 * 0 * κ₂ (XH i) (XL j)) * v (Sum.inr j)) =
        ρ * (∑ i : nH, v (Sum.inl i) * ∑ j : nL, κ₁ (XH i) (XL j) * v (Sum.inr j)) := by
      calc
        (∑ i : nH, v (Sum.inl i) * ∑ j : nL,
            (ρ * 1 * κ₁ (XH i) (XL j) + 1 * 0 * κ₂ (XH i) (XL j)) * v (Sum.inr j))
            = ∑ i : nH, ρ * (v (Sum.inl i) * ∑ j : nL, κ₁ (XH i) (XL j) * v (Sum.inr j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinner : (∑ j : nL, (ρ * 1 * κ₁ (XH i) (XL j) + 1 * 0 * κ₂ (XH i) (XL j)) *
                v (Sum.inr j)) = ρ * ∑ j : nL, κ₁ (XH i) (XL j) * v (Sum.inr j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hinner]; ring
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hHH : (∑ i : nH, v (Sum.inl i) * ∑ i' : nH,
          (ρ * ρ * κ₁ (XH i) (XH i') + 1 * 1 * κ₂ (XH i) (XH i')) * v (Sum.inl i')) =
        ρ ^ 2 * (∑ i : nH, v (Sum.inl i) * ∑ i' : nH, κ₁ (XH i) (XH i') * v (Sum.inl i')) +
        ∑ i : nH, v (Sum.inl i) * ∑ i' : nH, κ₂ (XH i) (XH i') * v (Sum.inl i') := by
      calc
        (∑ i : nH, v (Sum.inl i) * ∑ i' : nH,
            (ρ * ρ * κ₁ (XH i) (XH i') + 1 * 1 * κ₂ (XH i) (XH i')) * v (Sum.inl i'))
            = ∑ i : nH,
                (ρ ^ 2 * (v (Sum.inl i) * ∑ i' : nH, κ₁ (XH i) (XH i') * v (Sum.inl i')) +
                v (Sum.inl i) * ∑ i' : nH, κ₂ (XH i) (XH i') * v (Sum.inl i')) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinner : (∑ i' : nH, (ρ * ρ * κ₁ (XH i) (XH i') +
                1 * 1 * κ₂ (XH i) (XH i')) * v (Sum.inl i')) =
              ρ ^ 2 * (∑ i' : nH, κ₁ (XH i) (XH i') * v (Sum.inl i')) +
              ∑ i' : nH, κ₂ (XH i) (XH i') * v (Sum.inl i') := by
            calc
              (∑ i' : nH, (ρ * ρ * κ₁ (XH i) (XH i') +
                  1 * 1 * κ₂ (XH i) (XH i')) * v (Sum.inl i'))
                  = ∑ i' : nH, (ρ ^ 2 * (κ₁ (XH i) (XH i') * v (Sum.inl i')) +
                    κ₂ (XH i) (XH i') * v (Sum.inl i')) :=
                Finset.sum_congr rfl fun i' _ ↦ by ring
              _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
          rw [hinner]; ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hLL : (∑ j : nL, v (Sum.inr j) * ∑ j' : nL,
          (1 * 1 * κ₁ (XL j) (XL j') + 0 * 0 * κ₂ (XL j) (XL j')) * v (Sum.inr j')) =
        ∑ j : nL, v (Sum.inr j) * ∑ j' : nL, κ₁ (XL j) (XL j') * v (Sum.inr j') := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun j' _ ↦ by ring
    simp_rw [mul_add, Finset.sum_add_distrib, hHH, hLH, hcross, hLL]; ring
  rw [hGjoint_expand]
  have hw_nn : 0 ≤ star w ⬝ᵥ (G₁ *ᵥ w) := hG₁.posSemidef.dotProduct_mulVec_nonneg w
  have hvH_nn : 0 ≤ star vH ⬝ᵥ (G₂ *ᵥ vH) := hG₂.posSemidef.dotProduct_mulVec_nonneg vH
  rw [star_trivial] at hw_nn hvH_nn
  by_cases hvH0 : vH = 0
  · have hvL_ne : vL ≠ 0 := by
      intro hvL0; apply hv; ext x
      cases x with | inl i => exact congrFun hvH0 i | inr j => exact congrFun hvL0 j
    have hw_eq_vL : w = vL := by ext j; simp [w, hvH0]
    rw [hw_eq_vL]
    have hpos1 : 0 < star vL ⬝ᵥ (G₁ *ᵥ vL) := hG₁.dotProduct_mulVec_pos hvL_ne
    rw [star_trivial] at hpos1; linarith
  · have hpos2 : 0 < star vH ⬝ᵥ (G₂ *ᵥ vH) := hG₂.dotProduct_mulVec_pos hvH0
    rw [star_trivial] at hpos2; linarith

/-- Noiseless exact recovery for nested AR(1)-cokriging: when `XH = XL ∘ ι`, the Gram matrices
`kernelGramMatrix κ₁ XL` and `kernelGramMatrix κ₂ XH` are positive definite, and `fL` and `δ`
are the respective single-fidelity GP interpolants on `(XL, yL)` and `(XH, yH - ρ • yL ∘ ι)`, the
AR(1)-cokriging posterior mean equals `ρ * fL s + δ s` for all `s : T`. -/
theorem arOneCokrigingMean_noiseless_exact {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] (ρ : ℝ) {κ₁ κ₂ : T → T → ℝ}
    (hκ₁ : IsCovarianceKernel κ₁) (hκ₂ : IsCovarianceKernel κ₂)
    {XH : nH → T} {XL : nL → T} (ι : nH → nL) (hXH : XH = XL ∘ ι)
    (hG₁ : (kernelGramMatrix κ₁ XL).PosDef) (hG₂ : (kernelGramMatrix κ₂ XH).PosDef)
    (yH : nH → ℝ) (yL : nL → ℝ) (s : T) :
    arOneCokrigingMean ρ κ₁ κ₂ XH XL yH yL 0 s =
      ρ * gprPosteriorMean κ₁ XL yL 0 s +
        gprPosteriorMean κ₂ XH (fun i ↦ yH i - ρ * yL (ι i)) 0 s := by
  let K := lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂))
  let Xjoint : nH ⊕ nL → Fin 2 × T :=
    Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))
  let Gjoint : Matrix (nH ⊕ nL) (nH ⊕ nL) ℝ := kernelGramMatrix K Xjoint
  let αL : nL → ℝ := (kernelGramMatrix κ₁ XL)⁻¹ *ᵥ yL
  let αδ : nH → ℝ := (kernelGramMatrix κ₂ XH)⁻¹ *ᵥ (fun i ↦ yH i - ρ * yL (ι i))
  let c : nH ⊕ nL → ℝ :=
    Sum.elim αδ (fun j ↦ αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0)
  have hGc := arOneJointGram_mulVec_sol ρ ι hXH hG₁ hG₂ yH yL
  have hGjoint_pd := arOneJointGram_posDef inferInstance inferInstance ρ hκ₁ hκ₂ ι hXH hG₁ hG₂
  have hGjoint_inv : Gjoint⁻¹ * Gjoint = 1 :=
    Matrix.nonsing_inv_mul Gjoint hGjoint_pd.det_pos.ne'.isUnit
  have hdot_main :
      dotProduct (kernelCrossVec K Xjoint ((0 : Fin 2), s)) (Gjoint⁻¹ *ᵥ Sum.elim yH yL) =
      dotProduct (kernelCrossVec K Xjoint ((0 : Fin 2), s)) c := by
    rw [← hGc, Matrix.mulVec_mulVec, hGjoint_inv, Matrix.one_mulVec]
  rw [arOneCokrigingMean_def, gprPosteriorMean_def, gprNoiseMatrix_zero]
  rw [show kernelGramMatrix K Xjoint = Gjoint from rfl, hdot_main]
  simp only [dotProduct, Fintype.sum_sum_type, kernelCrossVec_apply, Xjoint, Sum.elim_inl,
    Sum.elim_inr, K, lmcScalarKernel_apply, Fin.sum_univ_two, Fin.cases_zero,
    arOneCoregMatrix_zero_zero, arOneCoregMatrix_zero_one, arOneCoregMatrix_one_zero,
    arOneCoregMatrix_one_one, c]
  have h1 : (∑ i : nH, (ρ * ρ * κ₁ s (XH i) + 1 * 1 * κ₂ s (XH i)) * αδ i) =
      ρ ^ 2 * (∑ i : nH, κ₁ s (XH i) * αδ i) + ∑ i : nH, κ₂ s (XH i) * αδ i := by
    calc
      (∑ i : nH, (ρ * ρ * κ₁ s (XH i) + 1 * 1 * κ₂ s (XH i)) * αδ i)
          = ∑ i : nH, (ρ ^ 2 * (κ₁ s (XH i) * αδ i) + κ₂ s (XH i) * αδ i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : (∑ j : nL, (ρ * 1 * κ₁ s (XL j) + 1 * 0 * κ₂ s (XL j)) *
        (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0)) =
      ρ * (∑ j : nL, κ₁ s (XL j) * αL j) -
      ρ ^ 2 * (∑ j : nL, κ₁ s (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0)) := by
    calc
      (∑ j : nL, (ρ * 1 * κ₁ s (XL j) + 1 * 0 * κ₂ s (XL j)) *
          (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0))
          = ∑ j : nL, (ρ * (κ₁ s (XL j) * αL j) -
            ρ ^ 2 * (κ₁ s (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpull : (∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0) =
            ρ * ∑ i : nH, αδ i * if ι i = j then 1 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hpull]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  have h3 : (∑ j : nL, κ₁ s (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0)) =
      ∑ i : nH, κ₁ s (XH i) * αδ i := by
    have hi_eq : ∀ i : nH,
        (∑ j : nL, κ₁ s (XL j) * (αδ i * if ι i = j then 1 else 0)) = κ₁ s (XH i) * αδ i := by
      intro i
      rw [Finset.sum_eq_single (ι i)]
      · simp [hXH]
      · intro j _ hj; simp [hj.symm]
      · intro hi_not; exact False.elim (hi_not (Finset.mem_univ _))
    calc
      (∑ j : nL, κ₁ s (XL j) * (∑ i : nH, αδ i * if ι i = j then 1 else 0))
          = ∑ j : nL, ∑ i : nH, κ₁ s (XL j) * (αδ i * if ι i = j then 1 else 0) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : nH, ∑ j : nL, κ₁ s (XL j) * (αδ i * if ι i = j then 1 else 0) := Finset.sum_comm
      _ = ∑ i : nH, κ₁ s (XH i) * αδ i := Finset.sum_congr rfl fun i _ ↦ hi_eq i
  change (∑ i : nH, (ρ * ρ * κ₁ s (XH i) + 1 * 1 * κ₂ s (XH i)) * αδ i) +
      (∑ j : nL, (ρ * 1 * κ₁ s (XL j) + 1 * 0 * κ₂ s (XL j)) *
        (αL j - ∑ i : nH, ρ * αδ i * if ι i = j then 1 else 0)) = _
  rw [h1, h2, h3, gprPosteriorMean_def, gprPosteriorMean_def, gprNoiseMatrix_zero,
    gprNoiseMatrix_zero]
  change (ρ ^ 2 * ∑ i : nH, κ₁ s (XH i) * αδ i + ∑ i : nH, κ₂ s (XH i) * αδ i) +
      (ρ * ∑ j : nL, κ₁ s (XL j) * αL j - ρ ^ 2 * ∑ i : nH, κ₁ s (XH i) * αδ i) =
    ρ * (kernelCrossVec κ₁ XL s ⬝ᵥ αL) + kernelCrossVec κ₂ XH s ⬝ᵥ αδ
  simp only [dotProduct, kernelCrossVec_apply]
  ring

/-- Noiseless posterior covariance decomposition for nested AR(1)-cokriging: when `XH = XL ∘ ι`
and both `kernelGramMatrix κ₁ XL` and `kernelGramMatrix κ₂ XH` are positive definite,
`arOneCokrigingCov ρ κ₁ κ₂ XH XL 0 s s'` decomposes into `ρ ^ 2` times the low-fidelity
posterior covariance plus the discrepancy posterior covariance. -/
theorem arOneCokrigingCov_noiseless_exact {T nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] (ρ : ℝ) {κ₁ κ₂ : T → T → ℝ}
    (hκ₁ : IsCovarianceKernel κ₁) (hκ₂ : IsCovarianceKernel κ₂)
    {XH : nH → T} {XL : nL → T} (ι : nH → nL) (hXH : XH = XL ∘ ι)
    (hG₁ : (kernelGramMatrix κ₁ XL).PosDef) (hG₂ : (kernelGramMatrix κ₂ XH).PosDef)
    (s s' : T) :
    arOneCokrigingCov ρ κ₁ κ₂ XH XL 0 s s' =
      ρ ^ 2 * gprPosteriorCov κ₁ XL 0 s s' + gprPosteriorCov κ₂ XH 0 s s' := by
  let K := lmcScalarKernel (arOneCoregMatrix ρ) (Fin.cases κ₁ (fun _ ↦ κ₂))
  let Xjoint : nH ⊕ nL → Fin 2 × T :=
    Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))
  let yH : nH → ℝ := fun i ↦ ρ ^ 2 * κ₁ s' (XH i) + κ₂ s' (XH i)
  let yL : nL → ℝ := fun j ↦ ρ * κ₁ s' (XL j)
  have hcross_eq : kernelCrossVec K Xjoint ((0 : Fin 2), s') = Sum.elim yH yL := by
    ext u
    cases u with
    | inl i =>
      dsimp only [K, Xjoint]
      rw [kernelCrossVec_apply, Sum.elim_inl, lmcScalarKernel_def, lmcKernel_arOne_zero_zero]
      rfl
    | inr j =>
      dsimp only [K, Xjoint]
      rw [kernelCrossVec_apply, Sum.elim_inr, lmcScalarKernel_def, lmcKernel_arOne_zero_one]
      rfl
  have hyL_eq : yL = ρ • kernelCrossVec κ₁ XL s' := by
    ext j; simp [yL, kernelCrossVec_apply]
  have hyH_eq : (fun i ↦ yH i - ρ * yL (ι i)) = kernelCrossVec κ₂ XH s' := by
    ext i
    have hXi : XL (ι i) = XH i := congrFun hXH.symm i
    simp only [yH, yL, hXi, kernelCrossVec_apply]
    ring
  have hmean := arOneCokrigingMean_noiseless_exact ρ hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL s
  rw [arOneCokrigingMean_def, gprPosteriorMean_def, gprNoiseMatrix_zero, ← hcross_eq,
    gprPosteriorMean_def, gprPosteriorMean_def, gprNoiseMatrix_zero, gprNoiseMatrix_zero,
    hyH_eq, hyL_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hmean
  rw [arOneCokrigingCov_def, gprPosteriorCov_def, gprNoiseMatrix_zero]
  change K ((0 : Fin 2), s) ((0 : Fin 2), s') -
      dotProduct (kernelCrossVec K Xjoint ((0 : Fin 2), s))
        ((kernelGramMatrix K Xjoint)⁻¹ *ᵥ kernelCrossVec K Xjoint ((0 : Fin 2), s')) =
    ρ ^ 2 * gprPosteriorCov κ₁ XL 0 s s' + gprPosteriorCov κ₂ XH 0 s s'
  have hKss' : K ((0 : Fin 2), s) ((0 : Fin 2), s') = ρ ^ 2 * κ₁ s s' + κ₂ s s' := by
    dsimp only [K]
    rw [lmcScalarKernel_def, lmcKernel_arOne_zero_zero]
  rw [hKss', hmean, gprPosteriorCov_def, gprPosteriorCov_def, gprNoiseMatrix_zero,
    gprNoiseMatrix_zero]
  ring

/-- Concrete non-vacuity check on `Fin 2`: positive-definite Gram matrices, nontrivial
AR(1)-cokriging posterior covariance kernel, and exact noiseless multi-fidelity recovery with
`ρ = 2` on two low-fidelity nodes and one nested high-fidelity node. -/
theorem exists_nontrivial_arOneCokriging_fin_two :
    ∃ (κ₁ κ₂ : ℝ → ℝ → ℝ) (XL : Fin 2 → ℝ) (XH : Fin 1 → ℝ) (ι : Fin 1 → Fin 2)
      (yL : Fin 2 → ℝ) (yH : Fin 1 → ℝ),
      IsCovarianceKernel κ₁ ∧ IsCovarianceKernel κ₂ ∧
      Function.Injective ι ∧ XH = XL ∘ ι ∧
      (kernelGramMatrix κ₁ XL).PosDef ∧ (kernelGramMatrix κ₂ XH).PosDef ∧
      IsCovarianceKernel (arOneCokrigingCov 2 κ₁ κ₂ XH XL 1) ∧
      (∀ s, arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 s =
        2 * gprPosteriorMean κ₁ XL yL 0 s +
          gprPosteriorMean κ₂ XH (fun i ↦ yH i - 2 * yL (ι i)) 0 s) ∧
      arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 1 = 5 ∧
      arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 2 = 6 ∧
      arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 3 3 = 5 := by
  let κ₁ : ℝ → ℝ → ℝ := fun x y ↦ if x = y then 1 else 0
  let κ₂ : ℝ → ℝ → ℝ := fun x y ↦ if x = y then 1 else 0
  have hκ₁ : IsCovarianceKernel κ₁ := fun I ↦ by
    have heq : (Matrix.of fun i j : I ↦ κ₁ i.1 j.1) = (1 : Matrix I I ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [κ₁]
      · simp [κ₁, hij]
    exact heq ▸ Matrix.PosDef.one.posSemidef
  have hκ₂ : IsCovarianceKernel κ₂ := hκ₁
  let XL : Fin 2 → ℝ := ![1, 2]
  let XH : Fin 1 → ℝ := ![1]
  let ι : Fin 1 → Fin 2 := fun _ ↦ 0
  let yL : Fin 2 → ℝ := ![2, 3]
  let yH : Fin 1 → ℝ := ![5]
  have hι : Function.Injective ι := fun i j _ ↦ Subsingleton.elim i j
  have hXH : XH = XL ∘ ι := by
    ext i; fin_cases i; rfl
  have hG₁ : (kernelGramMatrix κ₁ XL).PosDef := by
    have heq : kernelGramMatrix κ₁ XL = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kernelGramMatrix_apply, κ₁, XL]
    exact heq ▸ Matrix.PosDef.one
  have hG₂ : (kernelGramMatrix κ₂ XH).PosDef := by
    have heq : kernelGramMatrix κ₂ XH = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [kernelGramMatrix_apply, κ₂, XH]
    exact heq ▸ Matrix.PosDef.one
  have hLMC : IsCovarianceKernel
      (lmcScalarKernel (arOneCoregMatrix 2) (Fin.cases κ₁ (fun _ ↦ κ₂))) :=
    isCovarianceKernel_lmcScalarKernel (arOneCoregMatrix 2) fun j ↦ by
      fin_cases j <;> exact hκ₁
  have hJointNoise : (gprNoiseMatrix
      (lmcScalarKernel (arOneCoregMatrix 2) (Fin.cases κ₁ (fun _ ↦ κ₂)))
      (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))) 1).PosDef :=
    posDef_gprNoiseMatrix hLMC _ one_ne_zero
  refine ⟨κ₁, κ₂, XL, XH, ι, yL, yH, hκ₁, hκ₂, hι, hXH, hG₁, hG₂,
    isCovarianceKernel_arOneCokrigingCov 2 hκ₁ hκ₂ XH XL hJointNoise, ?_, ?_, ?_, ?_⟩
  · intro s; exact arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL s
  · rw [arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL 1]
    have hL : gprPosteriorMean κ₁ XL yL 0 1 = 2 := by
      simpa [XL, yL] using gprPosteriorMean_noiseless_eq hκ₁ hG₁ yL 0
    have hδ : gprPosteriorMean κ₂ XH (fun i ↦ yH i - 2 * yL (ι i)) 0 1 = 1 := by
      have h0 : gprPosteriorMean κ₂ XH (fun i ↦ yH i - 2 * yL (ι i)) 0 (XH 0) =
          (fun i ↦ yH i - 2 * yL (ι i)) 0 :=
        gprPosteriorMean_noiseless_eq hκ₂ hG₂ (fun i ↦ yH i - 2 * yL (ι i)) 0
      have h0' : gprPosteriorMean κ₂ XH (fun i ↦ yH i - 2 * yL (ι i)) 0 (XH 0) = 1 := by
        rw [h0]; norm_num [yH, yL, ι]
      simpa [XH, yH, yL, ι] using h0'
    rw [hL, hδ]; norm_num
  · rw [arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL 2]
    have hL : gprPosteriorMean κ₁ XL yL 0 2 = 3 := by
      simpa [XL, yL] using gprPosteriorMean_noiseless_eq hκ₁ hG₁ yL 1
    have hδ : gprPosteriorMean κ₂ XH (fun i ↦ yH i - 2 * yL (ι i)) 0 2 = 0 := by
      rw [gprPosteriorMean_def, gprNoiseMatrix_zero]
      have hcross : kernelCrossVec κ₂ XH 2 = 0 := by
        ext i; fin_cases i; simp [kernelCrossVec_apply, κ₂, XH]
      rw [hcross, zero_dotProduct]
    rw [hL, hδ]; norm_num
  · rw [arOneCokrigingCov_def, gprPosteriorCov_def]
    have hcross : kernelCrossVec
        (lmcScalarKernel (arOneCoregMatrix 2) (Fin.cases κ₁ (fun _ ↦ κ₂)))
        (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))) ((0 : Fin 2), 3) =
        0 := by
      ext u
      cases u with
      | inl i =>
        fin_cases i
        rw [kernelCrossVec_apply, Sum.elim_inl, lmcScalarKernel_def, lmcKernel_arOne_zero_zero]
        simp [κ₁, κ₂, XH]
      | inr j =>
        fin_cases j
        · rw [kernelCrossVec_apply, Sum.elim_inr, lmcScalarKernel_def, lmcKernel_arOne_zero_one]
          simp [κ₁, XL]
        · rw [kernelCrossVec_apply, Sum.elim_inr, lmcScalarKernel_def, lmcKernel_arOne_zero_one]
          simp [κ₁, XL]
    rw [hcross, zero_dotProduct, sub_zero, lmcScalarKernel_def, lmcKernel_arOne_zero_zero]
    simp only [κ₁, κ₂, ↓reduceIte]
    norm_num

/-- Correlated non-subsingleton AR(1)-cokriging non-vacuity witness on nested designs
`XH = ![0, 1] : Fin 2 → ℝ` and `XL = ![0, 1, 2] : Fin 3 → ℝ` with spatially correlated kernels
`κ₁ s t = κ₂ s t = 1 + s * t + (if s = t then 1 else 0)`: verifies non-subsingleton HF domain,
positive-definite Gram matrices, exact noiseless recovery at HF sites, nontrivial LF-to-HF
information transfer at both the LF-only site `s = 2` and the completely unobserved site `s = 3`,
and strict variance reduction relative to both single-fidelity HF GPR and the prior variance. -/
theorem exists_nontrivial_arOneCokriging_correlated_witness :
    ∃ (κ₁ κ₂ : ℝ → ℝ → ℝ) (XL : Fin 3 → ℝ) (XH : Fin 2 → ℝ) (ι : Fin 2 → Fin 3)
      (yL yL' : Fin 3 → ℝ) (yH : Fin 2 → ℝ),
      Nontrivial (Fin 2) ∧ Function.Injective XH ∧ Function.Injective XL ∧
      Function.Injective ι ∧ XH = XL ∘ ι ∧
      IsCovarianceKernel κ₁ ∧ IsCovarianceKernel κ₂ ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → κ₁ s t ≠ 0) ∧
      (kernelGramMatrix κ₁ XL).PosDef ∧ (kernelGramMatrix κ₂ XH).PosDef ∧
      IsCovarianceKernel (arOneCokrigingCov 2 κ₁ κ₂ XH XL 0) ∧
      IsCovarianceKernel (arOneCokrigingCov 2 κ₁ κ₂ XH XL 1) ∧
      (∀ s, arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 s =
        2 * gprPosteriorMean κ₁ XL yL 0 s +
          gprPosteriorMean κ₂ XH (fun i ↦ yH i - 2 * yL (ι i)) 0 s) ∧
      (∀ i : Fin 2, arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 (XH i) = yH i) ∧
      (∀ i : Fin 2, arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 (XH i) (XH i) = 0) ∧
      (∀ i : Fin 2, yL' (ι i) = yL (ι i)) ∧
      arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 2 = 13 ∧
      arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL' 0 2 = 1 ∧
      arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 3 = 73 / 5 ∧
      arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL' 0 3 = 13 / 5 ∧
      arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 2 2 = 3 ∧
      arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 2 2 <
        gprPosteriorCov (fun x y ↦ 5 * κ₁ x y) XH 0 2 2 ∧
      arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 2 2 <
        lmcScalarKernel (arOneCoregMatrix 2) (Fin.cases κ₁ (fun _ ↦ κ₂)) (0, 2) (0, 2) ∧
      arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 3 3 = 16 ∧
      arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 3 3 <
        gprPosteriorCov (fun x y ↦ 5 * κ₁ x y) XH 0 3 3 ∧
      arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 3 3 <
        lmcScalarKernel (arOneCoregMatrix 2) (Fin.cases κ₁ (fun _ ↦ κ₂)) (0, 3) (0, 3) := by
  let κ₀ : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t
  have hκ₀ : IsCovarianceKernel κ₀ := by
    have hinner : IsCovarianceKernel (fun s t : ℝ ↦ s * t) := by
      simpa [mul_comm] using isCovarianceKernel_inner (fun x : ℝ ↦ x)
    exact (isCovarianceKernel_const zero_le_one).add hinner
  let δ : ℝ → ℝ → ℝ := fun s t ↦ if s = t then 1 else 0
  have hδ : IsCovarianceKernel δ := fun I ↦ by
    have heq : (Matrix.of fun i j : I ↦ δ i.1 j.1) = (1 : Matrix I I ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [δ]
      · simp [δ, hij]
    exact heq ▸ Matrix.PosDef.one.posSemidef
  let κ₁ : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t + (if s = t then 1 else 0)
  let κ₂ : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t + (if s = t then 1 else 0)
  have hκ₁ : IsCovarianceKernel κ₁ := hκ₀.add hδ
  have hκ₂ : IsCovarianceKernel κ₂ := hκ₁
  have hκ₁_ne : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → κ₁ s t ≠ 0 := by
    intro s t hs ht
    have hst : 0 ≤ s * t := mul_nonneg hs ht
    have hdel : (0 : ℝ) ≤ if s = t then 1 else 0 := by split_ifs <;> norm_num
    dsimp [κ₁]
    linarith
  let XL : Fin 3 → ℝ := ![0, 1, 2]
  let XH : Fin 2 → ℝ := ![0, 1]
  let ι : Fin 2 → Fin 3 := Fin.castSucc
  let yL : Fin 3 → ℝ := ![1, 2, 6]
  let yL' : Fin 3 → ℝ := ![1, 2, 0]
  let yH : Fin 2 → ℝ := ![2, 5]
  have hXH_inj : Function.Injective XH := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [XH] at hij ⊢
  have hXL_inj : Function.Injective XL := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [XL] at hij ⊢
  have hι_inj : Function.Injective ι := Fin.castSucc_injective 2
  have hXH : XH = XL ∘ ι := by
    ext i; fin_cases i <;> rfl
  have hG₁_eq : kernelGramMatrix κ₁ XL = nuggetMatrix (gpGramMatrix κ₀ XL) ((1 : ℝ) ^ 2) := by
    ext i j
    rw [kernelGramMatrix_apply, nuggetMatrix_apply, gpGramMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [κ₁, κ₀]
    · have hne : XL i ≠ XL j := hXL_inj.ne hij
      simp [κ₁, κ₀, hij, hne]
  have hG₂_eq : kernelGramMatrix κ₂ XH = nuggetMatrix (gpGramMatrix κ₀ XH) ((1 : ℝ) ^ 2) := by
    ext i j
    rw [kernelGramMatrix_apply, nuggetMatrix_apply, gpGramMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [κ₂, κ₀]
    · have hne : XH i ≠ XH j := hXH_inj.ne hij
      simp [κ₂, κ₀, hij, hne]
  have hG₁ : (kernelGramMatrix κ₁ XL).PosDef :=
    hG₁_eq ▸ posDef_nuggetMatrix_gpGramMatrix hκ₀ XL one_ne_zero
  have hG₂ : (kernelGramMatrix κ₂ XH).PosDef :=
    hG₂_eq ▸ posDef_nuggetMatrix_gpGramMatrix hκ₀ XH one_ne_zero
  have hLMC : IsCovarianceKernel
      (lmcScalarKernel (arOneCoregMatrix 2) (Fin.cases κ₁ (fun _ ↦ κ₂))) :=
    isCovarianceKernel_lmcScalarKernel (arOneCoregMatrix 2) fun j ↦ by
      fin_cases j <;> exact hκ₁
  have hJoint0 : (gprNoiseMatrix
      (lmcScalarKernel (arOneCoregMatrix 2) (Fin.cases κ₁ (fun _ ↦ κ₂)))
      (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))) 0).PosDef := by
    rw [gprNoiseMatrix_zero]
    exact arOneJointGram_posDef inferInstance inferInstance 2 hκ₁ hκ₂ ι hXH hG₁ hG₂
  have hJoint1 : (gprNoiseMatrix
      (lmcScalarKernel (arOneCoregMatrix 2) (Fin.cases κ₁ (fun _ ↦ κ₂)))
      (Sum.elim (fun i ↦ ((0 : Fin 2), XH i)) (fun j ↦ ((1 : Fin 2), XL j))) 1).PosDef :=
    posDef_gprNoiseMatrix hLMC _ one_ne_zero
  let G₁inv : Matrix (Fin 3) (Fin 3) ℝ :=
    !![3 / 5, -1 / 5, 0; -1 / 5, 11 / 15, -1 / 3; 0, -1 / 3, 1 / 3]
  have hG₁_mul : kernelGramMatrix κ₁ XL * G₁inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kernelGramMatrix_apply, G₁inv, Matrix.mul_apply, Fin.sum_univ_three, κ₁, XL] <;>
      norm_num
  have hG₁inv_eq : (kernelGramMatrix κ₁ XL)⁻¹ = G₁inv := by
    calc (kernelGramMatrix κ₁ XL)⁻¹
        = (kernelGramMatrix κ₁ XL)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (kernelGramMatrix κ₁ XL)⁻¹ * (kernelGramMatrix κ₁ XL * G₁inv) := by rw [hG₁_mul]
      _ = ((kernelGramMatrix κ₁ XL)⁻¹ * kernelGramMatrix κ₁ XL) * G₁inv :=
          (Matrix.mul_assoc _ _ _).symm
      _ = 1 * G₁inv := by rw [Matrix.nonsing_inv_mul _ hG₁.det_pos.ne'.isUnit]
      _ = G₁inv := Matrix.one_mul G₁inv
  let G₂inv : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -1 / 5; -1 / 5, 2 / 5]
  have hG₂_mul : kernelGramMatrix κ₂ XH * G₂inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kernelGramMatrix_apply, G₂inv, Matrix.mul_apply, Fin.sum_univ_two, κ₂, XH] <;>
      norm_num
  have hG₂inv_eq : (kernelGramMatrix κ₂ XH)⁻¹ = G₂inv := by
    calc (kernelGramMatrix κ₂ XH)⁻¹
        = (kernelGramMatrix κ₂ XH)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (kernelGramMatrix κ₂ XH)⁻¹ * (kernelGramMatrix κ₂ XH * G₂inv) := by rw [hG₂_mul]
      _ = ((kernelGramMatrix κ₂ XH)⁻¹ * kernelGramMatrix κ₂ XH) * G₂inv :=
          (Matrix.mul_assoc _ _ _).symm
      _ = 1 * G₂inv := by rw [Matrix.nonsing_inv_mul _ hG₂.det_pos.ne'.isUnit]
      _ = G₂inv := Matrix.one_mul G₂inv
  let κ5 : ℝ → ℝ → ℝ := fun x y ↦ 5 * κ₁ x y
  have hκ5_mat : kernelGramMatrix κ5 XH = (5 : ℝ) • kernelGramMatrix κ₂ XH := by
    ext i j; simp [κ5, κ₁, κ₂]
  have hG5_pos : 0 < (kernelGramMatrix κ5 XH).det := by
    rw [hκ5_mat, Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (by norm_num) hG₂.det_pos
  have hG5_mul : kernelGramMatrix κ5 XH * ((1 / 5 : ℝ) • G₂inv) = 1 := by
    rw [hκ5_mat, Matrix.smul_mul, Matrix.mul_smul, hG₂_mul, smul_smul]
    norm_num
  have hG5inv_eq : (kernelGramMatrix κ5 XH)⁻¹ = (1 / 5 : ℝ) • G₂inv := by
    calc (kernelGramMatrix κ5 XH)⁻¹
        = (kernelGramMatrix κ5 XH)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (kernelGramMatrix κ5 XH)⁻¹ * (kernelGramMatrix κ5 XH * ((1 / 5 : ℝ) • G₂inv)) := by
          rw [hG5_mul]
      _ = ((kernelGramMatrix κ5 XH)⁻¹ * kernelGramMatrix κ5 XH) * ((1 / 5 : ℝ) • G₂inv) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = 1 * ((1 / 5 : ℝ) • G₂inv) := by rw [Matrix.nonsing_inv_mul _ hG5_pos.ne'.isUnit]
      _ = (1 / 5 : ℝ) • G₂inv := Matrix.one_mul _
  have hmean_yL_2 : arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 2 = 13 := by
    rw [arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL 2,
      gprPosteriorMean_def, gprPosteriorMean_def, gprNoiseMatrix_zero, gprNoiseMatrix_zero,
      hG₁inv_eq, hG₂inv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, G₁inv, G₂inv, κ₁, κ₂, XL, XH,
      yL, yH, ι, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hmean_yL'_2 : arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL' 0 2 = 1 := by
    rw [arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL' 2,
      gprPosteriorMean_def, gprPosteriorMean_def, gprNoiseMatrix_zero, gprNoiseMatrix_zero,
      hG₁inv_eq, hG₂inv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, G₁inv, G₂inv, κ₁, κ₂, XL, XH,
      yL', yH, ι, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hmean_yL_3 : arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL 0 3 = 73 / 5 := by
    rw [arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL 3,
      gprPosteriorMean_def, gprPosteriorMean_def, gprNoiseMatrix_zero, gprNoiseMatrix_zero,
      hG₁inv_eq, hG₂inv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, G₁inv, G₂inv, κ₁, κ₂, XL, XH,
      yL, yH, ι, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hmean_yL'_3 : arOneCokrigingMean 2 κ₁ κ₂ XH XL yH yL' 0 3 = 13 / 5 := by
    rw [arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL' 3,
      gprPosteriorMean_def, gprPosteriorMean_def, gprNoiseMatrix_zero, gprNoiseMatrix_zero,
      hG₁inv_eq, hG₂inv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, G₁inv, G₂inv, κ₁, κ₂, XL, XH,
      yL', yH, ι, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hcov_2 : arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 2 2 = 3 := by
    rw [arOneCokrigingCov_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ 2 2,
      gprPosteriorCov_def, gprPosteriorCov_def, gprNoiseMatrix_zero, gprNoiseMatrix_zero,
      hG₁inv_eq, hG₂inv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, G₁inv, G₂inv, κ₁, κ₂, XL, XH,
      Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hcov5_2 : gprPosteriorCov κ5 XH 0 2 2 = 15 := by
    rw [gprPosteriorCov_def, gprNoiseMatrix_zero, hG5inv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, G₂inv, κ5, κ₁, XH,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hcov_3 : arOneCokrigingCov 2 κ₁ κ₂ XH XL 0 3 3 = 16 := by
    rw [arOneCokrigingCov_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ 3 3,
      gprPosteriorCov_def, gprPosteriorCov_def, gprNoiseMatrix_zero, gprNoiseMatrix_zero,
      hG₁inv_eq, hG₂inv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, G₁inv, G₂inv, κ₁, κ₂, XL, XH,
      Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hcov5_3 : gprPosteriorCov κ5 XH 0 3 3 = 28 := by
    rw [gprPosteriorCov_def, gprNoiseMatrix_zero, hG5inv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, G₂inv, κ5, κ₁, XH,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
    norm_num
  refine ⟨κ₁, κ₂, XL, XH, ι, yL, yL', yH, inferInstance, hXH_inj, hXL_inj, hι_inj, hXH,
    hκ₁, hκ₂, hκ₁_ne, hG₁, hG₂,
    isCovarianceKernel_arOneCokrigingCov 2 hκ₁ hκ₂ XH XL hJoint0,
    isCovarianceKernel_arOneCokrigingCov 2 hκ₁ hκ₂ XH XL hJoint1,
    fun s ↦ arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL s,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ by fin_cases i <;> rfl,
    hmean_yL_2, hmean_yL'_2, hmean_yL_3, hmean_yL'_3,
    hcov_2, ?_, ?_, hcov_3, ?_, ?_⟩
  · rw [arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ yH yL (XH i)]
    have hL : gprPosteriorMean κ₁ XL yL 0 (XH i) = yL (ι i) := by
      rw [congrFun hXH i]; exact gprPosteriorMean_noiseless_eq hκ₁ hG₁ yL (ι i)
    rw [hL, gprPosteriorMean_noiseless_eq hκ₂ hG₂ (fun k ↦ yH k - 2 * yL (ι k)) i]
    ring
  · rw [arOneCokrigingCov_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂ (XH i) (XH i)]
    have hL : gprPosteriorCov κ₁ XL 0 (XH i) (XH i) = 0 := by
      rw [congrFun hXH i]; exact gprPosteriorCov_noiseless_eq_zero hκ₁ hG₁ (ι i) (XL (ι i))
    rw [hL, gprPosteriorCov_noiseless_eq_zero hκ₂ hG₂ i (XH i)]
    ring
  · rw [hcov_2, hcov5_2]; norm_num
  · rw [hcov_2, lmcScalarKernel_def, lmcKernel_arOne_zero_zero]; norm_num [κ₁, κ₂]
  · rw [hcov_3, hcov5_3]; norm_num
  · rw [hcov_3, lmcScalarKernel_def, lmcKernel_arOne_zero_zero]; norm_num [κ₁, κ₂]

end AR1Cokriging

end ProbabilityTheory

end Papers.arxiv_2102_13403
