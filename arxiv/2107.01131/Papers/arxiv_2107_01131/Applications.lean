module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01131.Estimator
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Analytical Benchmarks and Scientific Applications of FLO

Formalizes the analytical benchmarks and Bayesian/dynamical applications of contrastive
Fenchel–Legendre optimization (`FLO`):

1. **$2d$-dimensional correlated Gaussian benchmark & exact pointwise mutual information (`PMI`)**:
   exact relative entropy and mutual information $-\frac{d}{2}\log(1 - \rho^2)$ for
   $\rho \in (-1, 1)$, closed-form Gaussian `PMI`, normalization of the conditional density ratio,
   inner-optimal `optimalFLOAux` drift invariance on `correlatedGaussianPMI`, and tightness of
   `floLowerBound`.
2. **Bayesian optimal experiment design (`BOED`) & stochastic `SIR` dynamics**: expected information
   gain as averaged posterior-to-prior (and likelihood-to-marginal) KL divergence, Bayesian
   posterior ratio recovery via `optimalFLOAux`, and exact drift conservation and diffusion
   covariance positive-semidefiniteness for the stochastic `SIR` epidemiological SDE.
3. **Non-vacuity witnesses**: concrete instantiations on correlated Gaussians ($d = 1, 2, 10$,
   $\rho = 0, 1/2$), Bayesian experiment designs, and `SIR` epidemiological parameters.

## Main declarations

* Correlated Gaussian benchmark & `PMI`:
  `Papers.arxiv_2107_01131.correlatedPairCov`,
  `Papers.arxiv_2107_01131.correlatedGaussianJoint`,
  `Papers.arxiv_2107_01131.correlatedGaussianProd`,
  `Papers.arxiv_2107_01131.correlatedGaussianPairMeasure`,
  `Papers.arxiv_2107_01131.toReal_klDiv_correlatedGaussianJoint_prod`,
  `Papers.arxiv_2107_01131.toReal_mutualInfo_correlatedGaussianPairMeasure`,
  `Papers.arxiv_2107_01131.correlatedGaussianPMI`,
  `Papers.arxiv_2107_01131.integral_exp_correlatedGaussianPMI`,
  `Papers.arxiv_2107_01131.optimalFLOAux_correlatedGaussianPMI`,
  `Papers.arxiv_2107_01131.floLowerBound_correlatedGaussianPMI`.
* Bayesian optimal experiment design (`BOED`) & stochastic `SIR`:
  `Papers.arxiv_2107_01131.boedEIG`,
  `Papers.arxiv_2107_01131.boed_mutualInfo_eq_expected_klDiv_likelihood`,
  `Papers.arxiv_2107_01131.boed_mutualInfo_eq_expected_klDiv_posterior`,
  `Papers.arxiv_2107_01131.boed_posterior_from_optimalFLOAux`,
  `Papers.arxiv_2107_01131.sirDrift`,
  `Papers.arxiv_2107_01131.sirDiffusion`,
  `Papers.arxiv_2107_01131.sirDrift_sum_add_recovery`,
  `Papers.arxiv_2107_01131.sirDiffusion_mul_transpose`,
  `Papers.arxiv_2107_01131.posSemidef_sirDiffusion_mul_transpose`.
* Non-vacuity witnesses:
  `Papers.arxiv_2107_01131.exists_correlatedGaussian_flo_tight_pos_and_zero`,
  `Papers.arxiv_2107_01131.sir_epidemic_witness`.

## Source correspondence

`FLO-neurips-2022-camera-ready.tex`: Section 3 (synthetic Gaussian
benchmark, `BOED`), Appendix F (Gaussian toy model & `PMI`), and Appendix K (`BOED` & stochastic
`SIR` SDE).

## Formalization notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2107_01131

section GaussianBenchmark

/-- Covariance matrix $\begin{pmatrix} 1 & \rho \\ \rho & 1 \end{pmatrix}$ of a bivariate
standard Gaussian pair with correlation $\rho \in (-1, 1)$. -/
noncomputable def correlatedPairCov (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.equicorr (Fin 2) ρ

/-- Definitional unfolding of `correlatedPairCov`. -/
theorem correlatedPairCov_def (ρ : ℝ) :
    correlatedPairCov ρ = Matrix.equicorr (Fin 2) ρ := (rfl)

/-- Entrywise evaluation of `correlatedPairCov`. -/
@[simp, grind =]
theorem correlatedPairCov_apply (ρ : ℝ) (i j : Fin 2) :
    correlatedPairCov ρ i j = if i = j then 1 else ρ :=
  Matrix.equicorr_apply ρ i j

private lemma posDef_correlatedPairCov {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (correlatedPairCov ρ).PosDef := by
  rw [correlatedPairCov_def]
  refine Matrix.posDef_equicorr_of_mem_Ioo (by simp) ?_
  rw [Fintype.card_fin]
  norm_num
  exact hρ

/-- Joint probability measure of $d$ independent correlated bivariate standard Gaussian pairs
$(X_i, Y_i)_{i=0}^{d-1}$ with pairwise correlation $\rho$ on
`Fin d → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def correlatedGaussianJoint (d : ℕ) (ρ : ℝ) :
    Measure (Fin d → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 (correlatedPairCov ρ)

/-- Definitional unfolding of `correlatedGaussianJoint`. -/
theorem correlatedGaussianJoint_def (d : ℕ) (ρ : ℝ) :
    correlatedGaussianJoint d ρ =
      Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 (correlatedPairCov ρ) := (rfl)

/-- Evaluation of `correlatedGaussianJoint` on sets. -/
@[simp, grind =]
theorem correlatedGaussianJoint_apply (d : ℕ) (ρ : ℝ)
    (s : Set (Fin d → EuclideanSpace ℝ (Fin 2))) :
    correlatedGaussianJoint d ρ s =
      (Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 (correlatedPairCov ρ)) s := (rfl)

/-- `correlatedGaussianJoint d ρ` is a probability measure. -/
scoped instance instIsProbabilityMeasureCorrelatedGaussianJoint (d : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (correlatedGaussianJoint d ρ) := by
  rw [correlatedGaussianJoint_def]
  infer_instance

/-- Reference product probability measure of $d$ independent standard bivariate Gaussian pairs
on `Fin d → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def correlatedGaussianProd (d : ℕ) :
    Measure (Fin d → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `correlatedGaussianProd`. -/
theorem correlatedGaussianProd_def (d : ℕ) :
    correlatedGaussianProd d =
      Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)

/-- Evaluation of `correlatedGaussianProd` on sets. -/
@[simp, grind =]
theorem correlatedGaussianProd_apply (d : ℕ)
    (s : Set (Fin d → EuclideanSpace ℝ (Fin 2))) :
    correlatedGaussianProd d s =
      (Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) s := (rfl)

/-- `correlatedGaussianProd d` is a probability measure. -/
scoped instance instIsProbabilityMeasureCorrelatedGaussianProd (d : ℕ) :
    IsProbabilityMeasure (correlatedGaussianProd d) := by
  rw [correlatedGaussianProd_def]
  infer_instance

private lemma klDiv_map_measurableEquiv' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma klDiv_pi_const {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ d : ℕ, klDiv (Measure.pi fun _ : Fin d ↦ μ) (Measure.pi fun _ : Fin d ↦ ν) =
      (d : ℝ≥0∞) * klDiv μ ν
  | 0 => by
    have heq : (Measure.pi fun _ : Fin 0 ↦ μ) = Measure.pi fun _ : Fin 0 ↦ ν := by
      ext s _
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    rw [heq, klDiv_self, Nat.cast_zero, zero_mul]
  | d + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ X) 0
    have hμ : (Measure.pi fun _ : Fin (d + 1) ↦ μ).map e =
        μ.prod (Measure.pi fun _ : Fin d ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0).map_eq
    have hν : (Measure.pi fun _ : Fin (d + 1) ↦ ν).map e =
        ν.prod (Measure.pi fun _ : Fin d ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ν) 0).map_eq
    rw [← klDiv_map_measurableEquiv' _ _ e, hμ, hν, TauCeti.klDiv_prod_prod, klDiv_pi_const μ ν d,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Closed-form Kullback–Leibler divergence between the $2d$-dimensional correlated Gaussian
joint distribution `correlatedGaussianJoint d ρ` and the independent standard Gaussian product
`correlatedGaussianProd d` for $\rho \in (-1, 1)$. -/
theorem toReal_klDiv_correlatedGaussianJoint_prod (d : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (klDiv (correlatedGaussianJoint d ρ) (correlatedGaussianProd d)).toReal =
      -((d : ℝ) / 2) * Real.log (1 - ρ ^ 2) := by
  have hpd := posDef_correlatedPairCov hρ
  have hne : klDiv (multivariateGaussian 0 (correlatedPairCov ρ))
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ ⊤ :=
    klDiv_multivariateGaussian_ne_top hpd Matrix.PosDef.one
  rw [correlatedGaussianJoint_def, correlatedGaussianProd_def, klDiv_pi_const,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, correlatedPairCov_def,
    toReal_klDiv_multivariateGaussian_equicorr_fin_two hρ]
  ring

private def pairBenchEquiv (d : ℕ) :
    (Fin d → EuclideanSpace ℝ (Fin 2)) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) where
  toFun z := (WithLp.toLp 2 (fun i ↦ z i 0), WithLp.toLp 2 (fun i ↦ z i 1))
  invFun p i := WithLp.toLp 2 ![p.1 i, p.2 i]
  left_inv z := by
    ext i j
    fin_cases j <;> rfl
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext i <;> rfl
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_ <;>
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun i ↦
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) _).measurable.comp
            (measurable_pi_apply i))
  measurable_invFun := by
    refine Measurable.of_eval fun i ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun j ↦ ?_)
    fin_cases j
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp measurable_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp measurable_snd

/-- Joint probability measure of the $2d$-dimensional correlated Gaussian pair $(X, Y)$ on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` with coordinatewise cross-correlation
$\rho$. -/
noncomputable def correlatedGaussianPairMeasure (d : ℕ) (ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (correlatedGaussianJoint d ρ).map
    fun z ↦ (WithLp.toLp 2 (fun i ↦ z i 0), WithLp.toLp 2 (fun i ↦ z i 1))

/-- Definitional unfolding of `correlatedGaussianPairMeasure`. -/
theorem correlatedGaussianPairMeasure_def (d : ℕ) (ρ : ℝ) :
    correlatedGaussianPairMeasure d ρ = (correlatedGaussianJoint d ρ).map
      fun z ↦ (WithLp.toLp 2 (fun i ↦ z i 0), WithLp.toLp 2 (fun i ↦ z i 1)) :=
  (rfl)

/-- Evaluation of `correlatedGaussianPairMeasure` on sets. -/
@[simp, grind =]
theorem correlatedGaussianPairMeasure_apply (d : ℕ) (ρ : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    correlatedGaussianPairMeasure d ρ s = ((correlatedGaussianJoint d ρ).map
      fun z ↦ (WithLp.toLp 2 (fun i ↦ z i 0), WithLp.toLp 2 (fun i ↦ z i 1))) s := (rfl)

/-- `correlatedGaussianPairMeasure d ρ` is a probability measure. -/
scoped instance instIsProbabilityMeasureCorrelatedGaussianPairMeasure (d : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (correlatedGaussianPairMeasure d ρ) := by
  rw [correlatedGaussianPairMeasure_def]
  change IsProbabilityMeasure ((correlatedGaussianJoint d ρ).map (pairBenchEquiv d))
  rw [Measure.isProbabilityMeasure_map_iff (pairBenchEquiv d).measurable.aemeasurable]
  infer_instance

private lemma map_coord_multivariateGaussian_fin_two {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (k : Fin 2) (hk : S k k = 1) :
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) =
      gaussianReal 0 1 := by
  have h1 := map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) hS (fun _ : Unit ↦ k)
  have hsub : S.submatrix (fun _ : Unit ↦ k) (fun _ : Unit ↦ k) = (1 : Matrix Unit Unit ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp [hk]
  have hm : (WithLp.toLp 2 fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 2)) k) =
      (0 : EuclideanSpace ℝ Unit) := by
    ext ⟨⟩
    rfl
  rw [hsub, hm, multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ Unit)] at h1
  have h2 := congrArg (fun ν : Measure (EuclideanSpace ℝ Unit) ↦ ν.map fun v ↦ v ()) h1
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  have hev : (Measure.pi fun _ : Unit ↦ gaussianReal (0 : ℝ) 1).map (fun f : Unit → ℝ ↦ f ()) =
      gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Unit ↦ gaussianReal (0 : ℝ) 1) ()).map_eq
  simpa [Function.comp_def] using h2.trans hev

private lemma fst_correlatedGaussianPairMeasure (d : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (correlatedGaussianPairMeasure d ρ).fst =
      multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hpd := posDef_correlatedPairCov hρ
  have hcoord : (multivariateGaussian 0 (correlatedPairCov ρ)).map
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = gaussianReal 0 1 :=
    map_coord_multivariateGaussian_fin_two hpd.posSemidef 0 (by simp)
  rw [correlatedGaussianPairMeasure_def, correlatedGaussianJoint_def, Measure.fst]
  change Measure.map Prod.fst ((Measure.pi fun _ : Fin d ↦
      multivariateGaussian 0 (correlatedPairCov ρ)).map (pairBenchEquiv d)) = _
  rw [Measure.map_map measurable_fst (pairBenchEquiv d).measurable]
  have hcomp : (Prod.fst ∘ pairBenchEquiv d) =
      (WithLp.toLp 2) ∘ (fun z : Fin d → EuclideanSpace ℝ (Fin 2) ↦ fun i ↦ z i 0) := rfl
  rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (by fun_prop),
    Measure.pi_map_pi (f := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0) (fun _ ↦ by fun_prop)]
  simp_rw [hcoord]
  rw [multivariateGaussian_one_eq_map_pi]
  simp only [PiLp.zero_apply]

private lemma snd_correlatedGaussianPairMeasure (d : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (correlatedGaussianPairMeasure d ρ).snd =
      multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hpd := posDef_correlatedPairCov hρ
  have hcoord : (multivariateGaussian 0 (correlatedPairCov ρ)).map
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) = gaussianReal 0 1 :=
    map_coord_multivariateGaussian_fin_two hpd.posSemidef 1 (by simp)
  rw [correlatedGaussianPairMeasure_def, correlatedGaussianJoint_def, Measure.snd]
  change Measure.map Prod.snd ((Measure.pi fun _ : Fin d ↦
      multivariateGaussian 0 (correlatedPairCov ρ)).map (pairBenchEquiv d)) = _
  rw [Measure.map_map measurable_snd (pairBenchEquiv d).measurable]
  have hcomp : (Prod.snd ∘ pairBenchEquiv d) =
      (WithLp.toLp 2) ∘ (fun z : Fin d → EuclideanSpace ℝ (Fin 2) ↦ fun i ↦ z i 1) := rfl
  rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (by fun_prop),
    Measure.pi_map_pi (f := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ x 1) (fun _ ↦ by fun_prop)]
  simp_rw [hcoord]
  rw [multivariateGaussian_one_eq_map_pi]
  simp only [PiLp.zero_apply]

private def prodProdCommEquiv (A B C D : Type*)
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] :
    (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.prodMk
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun := Measurable.prodMk
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma map_prodProdCommEquiv {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ₁ : Measure A) (μ₂ : Measure B) (ν₁ : Measure C) (ν₂ : Measure D)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map (prodProdCommEquiv A B C D) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (prodProdCommEquiv A B C D).measurable (hs.prod ht),
    Measure.prod_apply ((prodProdCommEquiv A B C D).measurable (hs.prod ht))]
  have hfiber : ∀ p : A × B,
      Prod.mk p ⁻¹' (prodProdCommEquiv A B C D ⁻¹' (s ×ˢ t)) =
        (Prod.mk p.1 ⁻¹' s) ×ˢ (Prod.mk p.2 ⁻¹' t) := fun p ↦ by
    ext q
    simp [prodProdCommEquiv]
  simp_rw [hfiber, Measure.prod_prod]
  have hm_s : Measurable (fun a : A ↦ ν₁ (Prod.mk a ⁻¹' s)) := measurable_measure_prodMk_left hs
  have hm_t : Measurable (fun b : B ↦ ν₂ (Prod.mk b ⁻¹' t)) := measurable_measure_prodMk_left ht
  rw [lintegral_prod (fun x : A × B ↦ ν₁ (Prod.mk x.1 ⁻¹' s) * ν₂ (Prod.mk x.2 ⁻¹' t))
    ((hm_s.comp measurable_fst).mul (hm_t.comp measurable_snd)).aemeasurable]
  have hinner : ∀ a : A,
      (∫⁻ b : B, ν₁ (Prod.mk a ⁻¹' s) * ν₂ (Prod.mk b ⁻¹' t) ∂μ₂) =
        ν₁ (Prod.mk a ⁻¹' s) * (μ₂.prod ν₂) t := fun a ↦ by
    rw [lintegral_const_mul _ hm_t, Measure.prod_apply ht]
  simp_rw [hinner, lintegral_mul_const _ hm_s, Measure.prod_apply hs]

private lemma pi_prod_map_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ d : ℕ, (Measure.pi fun _ : Fin d ↦ μ.prod ν).map
        (fun f : Fin d → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
      (Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ ν)
  | 0 => by
    ext s _
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hs : s = Set.univ := Subsingleton.eq_univ_of_nonempty hne
      have hp : IsProbabilityMeasure
          ((Measure.pi fun _ : Fin 0 ↦ μ.prod ν).map
            (fun f : Fin 0 → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2))) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      rw [hs, measure_univ, measure_univ]
  | d + 1 => by
    let split : (Fin (d + 1) → α × β) → (Fin (d + 1) → α) × (Fin (d + 1) → β) :=
      fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
    let split' : (Fin d → α × β) → (Fin d → α) × (Fin d → β) :=
      fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ α × β) 0
    let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ α) 0
    let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ β) 0
    let Φ := e₁.prodCongr e₂
    have he : (Measure.pi fun _ : Fin (d + 1) ↦ μ.prod ν).map e =
        (μ.prod ν).prod (Measure.pi fun _ : Fin d ↦ μ.prod ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ.prod ν) 0).map_eq
    have he₁ : (Measure.pi fun _ : Fin (d + 1) ↦ μ).map e₁ =
        μ.prod (Measure.pi fun _ : Fin d ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0).map_eq
    have he₂ : (Measure.pi fun _ : Fin (d + 1) ↦ ν).map e₂ =
        ν.prod (Measure.pi fun _ : Fin d ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ν) 0).map_eq
    have hsplit : (Φ ∘ split) =
        (prodProdCommEquiv α β (Fin d → α) (Fin d → β)) ∘ (Prod.map id split') ∘ e := by
      ext f <;> rfl
    have hmap_lhs : ((Measure.pi fun _ : Fin (d + 1) ↦ μ.prod ν).map split).map Φ =
        (μ.prod (Measure.pi fun _ : Fin d ↦ μ)).prod
          (ν.prod (Measure.pi fun _ : Fin d ↦ ν)) := by
      rw [Measure.map_map Φ.measurable (by fun_prop), hsplit,
        ← Measure.map_map (prodProdCommEquiv _ _ _ _).measurable (by fun_prop),
        ← Measure.map_map (by fun_prop) e.measurable, he,
        ← Measure.map_prod_map (μ.prod ν) (Measure.pi fun _ : Fin d ↦ μ.prod ν)
          measurable_id (by fun_prop),
        Measure.map_id, pi_prod_map_split μ ν d, map_prodProdCommEquiv]
    have hmap_rhs : ((Measure.pi fun _ : Fin (d + 1) ↦ μ).prod
        (Measure.pi fun _ : Fin (d + 1) ↦ ν)).map Φ =
        (μ.prod (Measure.pi fun _ : Fin d ↦ μ)).prod
          (ν.prod (Measure.pi fun _ : Fin d ↦ ν)) := by
      change ((Measure.pi fun _ : Fin (d + 1) ↦ μ).prod
          (Measure.pi fun _ : Fin (d + 1) ↦ ν)).map (Prod.map e₁ e₂) = _
      rw [← Measure.map_prod_map _ _ e₁.measurable e₂.measurable, he₁, he₂]
    have hinj := congrArg (Measure.map Φ.symm) (hmap_lhs.trans hmap_rhs.symm)
    simpa [Measure.map_map Φ.symm.measurable Φ.measurable, Φ.symm_comp_self,
      Measure.map_id] using hinj

private lemma map_pairBenchEquiv_correlatedGaussianProd (d : ℕ) :
    (correlatedGaussianProd d).map (pairBenchEquiv d) =
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).prod
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hpair2 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 2)),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [PiLp.zero_apply]
    let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
    have heq : (fun f : Fin 2 → ℝ ↦ ((WithLp.toLp 2 f) 0, (WithLp.toLp 2 f) 1)) =
        (Prod.map id (fun g : Fin 1 → ℝ ↦ g 0)) ∘ e2 := by
      ext f <;> rfl
    rw [Function.comp_def, heq, ← Measure.map_map (by fun_prop) e2.measurable,
      (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1) 0).map_eq,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1) 0).map_eq]
  let split : (Fin d → ℝ × ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)
  let coord : (Fin d → EuclideanSpace ℝ (Fin 2)) → (Fin d → ℝ × ℝ) :=
    fun z i ↦ (z i 0, z i 1)
  have hcomp : (pairBenchEquiv d : (Fin d → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =
      (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) ∘ split ∘ coord := by
    ext z <;> rfl
  have hp1 : (Measure.pi fun _ : Fin d ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        coord =
      Measure.pi fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1).prod (gaussianReal 0 1) := by
    have hpm : Measure.map coord
        (Measure.pi fun _ : Fin d ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Measure.pi fun _ : Fin d ↦
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
            (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) :=
      Measure.pi_map_pi (f := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ (x 0, x 1))
        (fun _ ↦ by fun_prop)
    rw [hpm]
    simp_rw [hpair2]
  rw [correlatedGaussianProd_def, hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hp1,
    pi_prod_map_split (gaussianReal (0 : ℝ) 1) (gaussianReal (0 : ℝ) 1) d,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d))]
  simp only [PiLp.zero_apply]

/-- Exact closed-form mutual information of the $2d$-dimensional correlated Gaussian benchmark
`correlatedGaussianPairMeasure d ρ`: for $\rho \in (-1, 1)$,
`I(X; Y) = -(d / 2) * log (1 - ρ ^ 2)`. -/
theorem toReal_mutualInfo_correlatedGaussianPairMeasure (d : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (mutualInfo (correlatedGaussianPairMeasure d ρ)).toReal =
      -((d : ℝ) / 2) * Real.log (1 - ρ ^ 2) := by
  have hdef : correlatedGaussianPairMeasure d ρ =
      (correlatedGaussianJoint d ρ).map (pairBenchEquiv d) := rfl
  rw [mutualInfo_def, fst_correlatedGaussianPairMeasure d hρ,
    snd_correlatedGaussianPairMeasure d hρ, ← map_pairBenchEquiv_correlatedGaussianProd d,
    hdef, klDiv_map_measurableEquiv' _ _ (pairBenchEquiv d),
    toReal_klDiv_correlatedGaussianJoint_prod d hρ]

/-- Exact pointwise mutual information (`PMI`) of the $2d$-dimensional correlated Gaussian pair
$(X, Y)$ with coordinatewise correlation $\rho$:
$\mathrm{PMI}(x, y) = -\frac{d}{2}\log(1-\rho^2) +
\frac{2\rho\langle x, y\rangle - \rho^2(\Vert x\Vert^2 + \Vert y\Vert^2)}{2(1-\rho^2)}$. -/
noncomputable def correlatedGaussianPMI (d : ℕ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -((d : ℝ) / 2) * Real.log (1 - ρ ^ 2) +
    (2 * ρ * ⟪x, y⟫ - ρ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - ρ ^ 2))

/-- Definitional unfolding of `correlatedGaussianPMI`. -/
theorem correlatedGaussianPMI_def (d : ℕ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    correlatedGaussianPMI d ρ x y =
      -((d : ℝ) / 2) * Real.log (1 - ρ ^ 2) +
        (2 * ρ * ⟪x, y⟫ - ρ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - ρ ^ 2)) := (rfl)

/-- Coordinate sum evaluation of `correlatedGaussianPMI`. -/
@[simp, grind =]
theorem correlatedGaussianPMI_apply (d : ℕ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    correlatedGaussianPMI d ρ x y =
      -((d : ℝ) / 2) * Real.log (1 - ρ ^ 2) +
        (2 * ρ * ∑ i : Fin d, x i * y i -
          ρ ^ 2 * (∑ i : Fin d, x i ^ 2 + ∑ i : Fin d, y i ^ 2)) / (2 * (1 - ρ ^ 2)) := by
  simp only [correlatedGaussianPMI_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  congr 4
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma measurable_correlatedGaussianPMI (d : ℕ) (ρ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      correlatedGaussianPMI d ρ p.1 p.2) := by
  simp_rw [correlatedGaussianPMI_apply]
  have h1 : ∀ i : Fin d, Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 i := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp measurable_fst
  have h2 : ∀ i : Fin d, Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2 i := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp measurable_snd
  refine Measurable.add measurable_const (Measurable.div_const (Measurable.sub ?_ ?_) _)
  · exact Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ (h1 i).mul (h2 i)) _
  · exact Measurable.const_mul
      ((Finset.measurable_sum _ fun i _ ↦ (h1 i).pow_const 2).add
        (Finset.measurable_sum _ fun i _ ↦ (h2 i).pow_const 2)) _

private lemma integral_exp_correlatedGaussianPMI_one (a ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1) 1) :
    ∫ u : ℝ, (1 / √(1 - ρ ^ 2)) *
        Real.exp ((2 * ρ * a * u - ρ ^ 2 * (a ^ 2 + u ^ 2)) / (2 * (1 - ρ ^ 2)))
      ∂gaussianReal 0 1 = 1 := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let v : ℝ≥0 := ⟨1 - ρ ^ 2, h1ρ.le⟩
  have hv : v ≠ 0 := by
    intro h
    exact h1ρ.ne' (congrArg NNReal.toReal h)
  let f : ℝ → ℝ := fun u ↦ (1 / √(1 - ρ ^ 2)) *
    Real.exp ((2 * ρ * a * u - ρ ^ 2 * (a ^ 2 + u ^ 2)) / (2 * (1 - ρ ^ 2)))
  have hprod_eq : ∀ u : ℝ, gaussianPDFReal 0 1 u * f u = gaussianPDFReal (ρ * a) v u := fun u ↦ by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [f, NNReal.coe_one, mul_one, sub_zero]
    have hsqrt : √(2 * π) * √(1 - ρ ^ 2) = √(2 * π * (1 - ρ ^ 2)) :=
      (Real.sqrt_mul (by positivity) (1 - ρ ^ 2)).symm
    have hexp : -(u ^ 2) / 2 + (2 * ρ * a * u - ρ ^ 2 * (a ^ 2 + u ^ 2)) / (2 * (1 - ρ ^ 2)) =
        -((u - ρ * a) ^ 2) / (2 * (1 - ρ ^ 2)) := by
      field_simp [h1ρ.ne']
      ring
    rw [mul_mul_mul_comm, ← Real.exp_add, hexp]
    congr 1
    calc (√(2 * π))⁻¹ * (1 / √(1 - ρ ^ 2))
        = (√(2 * π) * √(1 - ρ ^ 2))⁻¹ := by rw [one_div, mul_inv]
      _ = (√(2 * π * (v : ℝ)))⁻¹ := by rw [hsqrt]; rfl
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  change ∫ u : ℝ, gaussianPDFReal 0 1 u • f u = 1
  simp_rw [smul_eq_mul, hprod_eq]
  exact integral_gaussianPDFReal_eq_one (ρ * a) hv

/-- Normalization of the exact correlated Gaussian `PMI` ratio: for any $\rho \in (-1, 1)$ and
$x \in \mathbb{R}^d$, $\int \exp(\mathrm{PMI}(x, y')) \, \mathrm{d}\mathcal{N}(0, I_d)(y') = 1$. -/
theorem integral_exp_correlatedGaussianPMI (d : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y' : EuclideanSpace ℝ (Fin d), Real.exp (correlatedGaussianPMI d ρ x y')
      ∂multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hm_exp : Measurable (fun y' : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (correlatedGaussianPMI d ρ x y')) :=
    ((measurable_correlatedGaussianPMI d ρ).comp
      (measurable_const.prodMk measurable_id)).exp
  rw [multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d)),
    integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable hm_exp.aestronglyMeasurable]
  simp only [PiLp.zero_apply]
  have hexp : ∀ y' : Fin d → ℝ,
      Real.exp (correlatedGaussianPMI d ρ x (WithLp.toLp 2 y')) =
        ∏ i : Fin d, (1 / √(1 - ρ ^ 2)) *
          Real.exp ((2 * ρ * x i * y' i - ρ ^ 2 * (x i ^ 2 + y' i ^ 2)) /
            (2 * (1 - ρ ^ 2))) := fun y' ↦ by
    rw [correlatedGaussianPMI_apply]
    have hconst : Real.exp (-((d : ℝ) / 2) * Real.log (1 - ρ ^ 2)) =
        ∏ _i : Fin d, (1 / √(1 - ρ ^ 2)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow, one_div,
        ← Real.rpow_neg h1ρ.le, Real.rpow_def_of_pos h1ρ, ← Real.exp_nat_mul]
      congr 1
      ring
    have hsum : (2 * ρ * ∑ i : Fin d, x i * y' i -
          ρ ^ 2 * (∑ i : Fin d, x i ^ 2 + ∑ i : Fin d, y' i ^ 2)) / (2 * (1 - ρ ^ 2)) =
        ∑ i : Fin d, (2 * ρ * x i * y' i - ρ ^ 2 * (x i ^ 2 + y' i ^ 2)) /
          (2 * (1 - ρ ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [Real.exp_add, hsum, Real.exp_sum, hconst, Finset.prod_mul_distrib]
  rw [show (fun y' : Fin d → ℝ ↦ Real.exp (correlatedGaussianPMI d ρ x ((WithLp.toLp 2) y'))) =
      fun y' ↦ ∏ i : Fin d, (1 / √(1 - ρ ^ 2)) *
        Real.exp ((2 * ρ * x i * y' i - ρ ^ 2 * (x i ^ 2 + y' i ^ 2)) / (2 * (1 - ρ ^ 2)))
      from funext hexp,
    integral_fin_nat_prod_eq_prod (fun i (u : ℝ) ↦ (1 / √(1 - ρ ^ 2)) *
      Real.exp ((2 * ρ * x i * u - ρ ^ 2 * (x i ^ 2 + u ^ 2)) / (2 * (1 - ρ ^ 2))))]
  refine Finset.prod_eq_one fun i _ ↦ integral_exp_correlatedGaussianPMI_one (x i) ρ hρ

/-- Inner-optimal auxiliary critic on the $2d$-dimensional correlated Gaussian benchmark: for any
drift $c(x)$, `optimalFLOAux` on the marginal $\mathcal{N}(0, I_d)$ applied to
$g^*(x, y) = \mathrm{PMI}(x, y) + c(x)$ recovers $-\mathrm{PMI}(x, y)$. -/
theorem optimalFLOAux_correlatedGaussianPMI (d : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    optimalFLOAux (correlatedGaussianPairMeasure d ρ).snd
        (fun x' y' ↦ correlatedGaussianPMI d ρ x' y' + c x') x y =
      -correlatedGaussianPMI d ρ x y := by
  rw [snd_correlatedGaussianPairMeasure d hρ]
  have hopt := optimalFLOAux_of_rnDeriv
    (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
    (fun x' y' ↦ Real.exp (correlatedGaussianPMI d ρ x' y')) c x y
    (fun y' ↦ Real.exp_pos _) (integral_exp_correlatedGaussianPMI d hρ x)
  simpa [Real.log_exp] using hopt

/-- Exact tightness of `FLO` on the $2d$-dimensional correlated Gaussian benchmark with optimal
critics $g^*(x, y) = \mathrm{PMI}(x, y) + c(x)$ and $u^*(x, y) = -\mathrm{PMI}(x, y)$. -/
theorem floLowerBound_correlatedGaussianPMI (d : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    floLowerBound (correlatedGaussianPairMeasure d ρ)
        (fun x y ↦ correlatedGaussianPMI d ρ x y + c x)
        (fun x y ↦ -correlatedGaussianPMI d ρ x y) =
      (mutualInfo (correlatedGaussianPairMeasure d ρ)).toReal := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hnorm : ∀ x y : EuclideanSpace ℝ (Fin d),
      contrastNormalizer (correlatedGaussianPairMeasure d ρ).snd
          (fun x' y' ↦ correlatedGaussianPMI d ρ x' y' + c x') x y =
        (Real.exp (correlatedGaussianPMI d ρ x y))⁻¹ := fun x y ↦ by
    have hopt := optimalFLOAux_correlatedGaussianPMI d hρ c x y
    rw [optimalFLOAux_def] at hopt
    have hcon := congrArg Real.exp hopt
    have hpos : 0 < contrastNormalizer (correlatedGaussianPairMeasure d ρ).snd
        (fun x' y' ↦ correlatedGaussianPMI d ρ x' y' + c x') x y := by
      rw [snd_correlatedGaussianPairMeasure d hρ, contrastNormalizer_apply]
      have hdiv : (fun y' : EuclideanSpace ℝ (Fin d) ↦
          Real.exp ((correlatedGaussianPMI d ρ x y' + c x) -
            (correlatedGaussianPMI d ρ x y + c x))) =
          fun y' ↦ (Real.exp (correlatedGaussianPMI d ρ x y))⁻¹ *
            Real.exp (correlatedGaussianPMI d ρ x y') := by
        ext y'
        rw [show (correlatedGaussianPMI d ρ x y' + c x) - (correlatedGaussianPMI d ρ x y + c x) =
          correlatedGaussianPMI d ρ x y' - correlatedGaussianPMI d ρ x y from by ring,
          Real.exp_sub, div_eq_inv_mul]
      rw [hdiv, integral_const_mul, integral_exp_correlatedGaussianPMI d hρ x, mul_one]
      exact inv_pos.2 (Real.exp_pos _)
    rw [Real.exp_log hpos, Real.exp_neg] at hcon
    exact hcon
  have hint_fn : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      -((-correlatedGaussianPMI d ρ z.1 z.2) +
        Real.exp (-(-correlatedGaussianPMI d ρ z.1 z.2)) *
          contrastNormalizer (correlatedGaussianPairMeasure d ρ).snd
            (fun x' y' ↦ correlatedGaussianPMI d ρ x' y' + c x') z.1 z.2) =
      correlatedGaussianPMI d ρ z.1 z.2 - 1 := fun z ↦ by
    rw [hnorm z.1 z.2, neg_neg, mul_inv_cancel₀ (Real.exp_pos _).ne']
    ring
  simp_rw [floLowerBound_def, hint_fn]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -(ρ ^ 2) else ρ
  have hB : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ⟪v, B.toEuclideanLin v⟫
  have hq_eq : ∀ v : EuclideanSpace ℝ (Fin 2),
      q v = 2 * ρ * v 0 * v 1 - ρ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := fun v ↦ by
    simp only [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, B, Matrix.of_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hq_int : Integrable q (multivariateGaussian 0 (correlatedPairCov ρ)) := by
    have hmem : MemLp id 2 (multivariateGaussian 0 (correlatedPairCov ρ)) :=
      IsGaussian.memLp_two_id
    simpa [q] using integrable_inner_toEuclideanLin_sub_of_memLp_two hmem B 0
  have hq_zero : ∫ v : EuclideanSpace ℝ (Fin 2), q v
      ∂multivariateGaussian 0 (correlatedPairCov ρ) = 0 := by
    have hmem : MemLp id 2 (multivariateGaussian 0 (correlatedPairCov ρ)) :=
      IsGaussian.memLp_two_id
    have hid := integral_inner_toEuclideanLin_sub_eq_trace_add hmem hB 0
    have hpd := posDef_correlatedPairCov hρ
    rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian 0 hpd.posSemidef] at hid
    have htr : (B * correlatedPairCov ρ).trace = 0 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, B]
      ring
    have hid0 : ∫ v, q v ∂multivariateGaussian 0 (correlatedPairCov ρ) =
        (B * correlatedPairCov ρ).trace + ⟪(0 : EuclideanSpace ℝ (Fin 2)) - 0,
          B.toEuclideanLin ((0 : EuclideanSpace ℝ (Fin 2)) - 0)⟫ := by
      simpa [q] using hid
    rw [hid0, htr, sub_self, inner_zero_left, add_zero]
  have hpmi_eq : ∀ z : Fin d → EuclideanSpace ℝ (Fin 2),
      correlatedGaussianPMI d ρ (pairBenchEquiv d z).1 (pairBenchEquiv d z).2 =
        -((d : ℝ) / 2) * Real.log (1 - ρ ^ 2) +
          (∑ i : Fin d, q (z i)) / (2 * (1 - ρ ^ 2)) := fun z ↦ by
    rw [correlatedGaussianPMI_apply]
    congr 1
    simp_rw [hq_eq]
    have h0 : ∀ i : Fin d, (pairBenchEquiv d z).1 i = z i 0 := fun _ ↦ rfl
    have h1 : ∀ i : Fin d, (pairBenchEquiv d z).2 i = z i 1 := fun _ ↦ rfl
    simp_rw [h0, h1, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum_int : Integrable (fun z : Fin d → EuclideanSpace ℝ (Fin 2) ↦
      (∑ i : Fin d, q (z i)) / (2 * (1 - ρ ^ 2))) (correlatedGaussianJoint d ρ) := by
    rw [correlatedGaussianJoint_def]
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_comp_eval hq_int).div_const _
  have hpmi_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      correlatedGaussianPMI d ρ z.1 z.2) (correlatedGaussianPairMeasure d ρ) := by
    have hdef : correlatedGaussianPairMeasure d ρ =
        (correlatedGaussianJoint d ρ).map (pairBenchEquiv d) := rfl
    rw [hdef, integrable_map_measure (measurable_correlatedGaussianPMI d ρ).aestronglyMeasurable
      (pairBenchEquiv d).measurable.aemeasurable]
    simpa only [Function.comp_def, hpmi_eq, Pi.add_def] using
      Integrable.add (integrable_const (-((d : ℝ) / 2) * Real.log (1 - ρ ^ 2))) hsum_int
  have hpmi_integral :
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          correlatedGaussianPMI d ρ z.1 z.2 ∂(correlatedGaussianPairMeasure d ρ) =
        -((d : ℝ) / 2) * Real.log (1 - ρ ^ 2) := by
    have hdef : correlatedGaussianPairMeasure d ρ =
        (correlatedGaussianJoint d ρ).map (pairBenchEquiv d) := rfl
    rw [hdef, integral_map (pairBenchEquiv d).measurable.aemeasurable
      (measurable_correlatedGaussianPMI d ρ).aestronglyMeasurable]
    simp_rw [hpmi_eq]
    rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_div, integral_finsetSum Finset.univ fun i _ ↦ by
        rw [correlatedGaussianJoint_def]; exact integrable_comp_eval hq_int]
    have hzero_sum : ∑ i : Fin d, ∫ z : Fin d → EuclideanSpace ℝ (Fin 2), q (z i)
        ∂correlatedGaussianJoint d ρ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [correlatedGaussianJoint_def, integral_comp_eval hq_int.aestronglyMeasurable, hq_zero]
    rw [hzero_sum, zero_div, add_zero]
  rw [integral_sub hpmi_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    one_mul, hpmi_integral, toReal_mutualInfo_correlatedGaussianPairMeasure d hρ]
  ring

end GaussianBenchmark

section BayesianDesignAndSIR

/-- Expected information gain (`EIG`) in Bayesian optimal experiment design (`BOED`) for parameter
prior `prior : Measure Θ` and design-indexed observation kernel `likelihood : δ → Kernel Θ Y`:
`boedEIG prior likelihood d = mutualInfo (prior ⊗ₘ likelihood d)`. -/
noncomputable def boedEIG {Θ Y δ : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (prior : Measure Θ) (likelihood : δ → Kernel Θ Y) (d : δ) : ℝ≥0∞ :=
  mutualInfo (prior ⊗ₘ likelihood d)

/-- Definitional unfolding of `boedEIG`. -/
theorem boedEIG_def {Θ Y δ : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (prior : Measure Θ) (likelihood : δ → Kernel Θ Y) (d : δ) :
    boedEIG prior likelihood d = mutualInfo (prior ⊗ₘ likelihood d) := (rfl)

/-- Expected information gain written as the prior-averaged Kullback–Leibler divergence from the
observation likelihood $p(y \mid \theta, d)$ to the marginal data evidence $p(y \mid d)$. -/
theorem boed_mutualInfo_eq_expected_klDiv_likelihood {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated Θ Y]
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (likelihood : Kernel Θ Y) [IsMarkovKernel likelihood] :
    mutualInfo (prior ⊗ₘ likelihood) =
      ∫⁻ θ : Θ, klDiv (likelihood θ) (likelihood ∘ₘ prior) ∂prior := by
  rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right]
  rfl

/-- Posterior representation of the expected information gain in `BOED`:
$I(\Theta; Y) = \mathbb{E}_{p(y)}[\mathrm{KL}(p(\theta \mid y) \Vert p(\theta))]$. -/
theorem boed_mutualInfo_eq_expected_klDiv_posterior {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] [StandardBorelSpace Θ] [Nonempty Θ]
    (ρ : Measure (Θ × Y)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ =
      ∫⁻ y : Y, klDiv ((ρ.map Prod.swap).condKernel y) ρ.fst ∂ρ.snd := by
  rw [← mutualInfo_swap ρ, mutualInfo_def, Measure.fst_map_swap, Measure.snd_map_swap]
  conv_lhs => rw [← (ρ.map Prod.swap).disintegrate (ρ.map Prod.swap).condKernel]
  rw [Measure.fst_map_swap, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  rfl

/-- Posterior density ratio recovery in `BOED` via `FLO`: if $r(\theta, y) = p(y \mid \theta) /
p(y) = p(\theta \mid y) / p(\theta)$ is the positive likelihood ratio normalized under the marginal
data law $\rho_2$, then maximizing the `FLO` auxiliary critic against $g^*(\theta, y) =
\log r(\theta, y) + c(\theta)$ recovers $\exp(-u_{g^*}(\theta, y)) = r(\theta, y)$. -/
theorem boed_posterior_from_optimalFLOAux {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (ρ : Measure (Θ × Y)) (r : Θ → Y → ℝ) (c : Θ → ℝ) (θ : Θ) (y : Y)
    (hr_pos : ∀ y', 0 < r θ y') (hr_int : ∫ y', r θ y' ∂ρ.snd = 1) :
    Real.exp (-optimalFLOAux ρ.snd (fun θ' y' ↦ Real.log (r θ' y') + c θ') θ y) = r θ y := by
  rw [optimalFLOAux_of_rnDeriv ρ.snd r c θ y hr_pos hr_int, neg_neg, Real.exp_log (hr_pos y)]

/-- Drift vector field $\mathbf{f}_{\mathrm{SIR}}(S, I) =
(-\beta S I / N, \beta S I / N - \gamma I)$ of the stochastic `SIR` epidemic SDE with total
population $N$, infection rate $\beta$, and recovery rate $\gamma$. -/
noncomputable def sirDrift (N β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(β * (x 0 * x 1 / N)), β * (x 0 * x 1 / N) - γ * x 1]

/-- Definitional unfolding of `sirDrift`. -/
theorem sirDrift_def (N β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sirDrift N β γ x =
      WithLp.toLp 2 ![-(β * (x 0 * x 1 / N)), β * (x 0 * x 1 / N) - γ * x 1] := (rfl)

/-- Coordinate evaluation of `sirDrift`. -/
@[simp, grind =]
theorem sirDrift_apply (N β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sirDrift N β γ x i =
      ![-(β * (x 0 * x 1 / N)), β * (x 0 * x 1 / N) - γ * x 1] i := (rfl)

/-- Diffusion matrix $\mathbf{G}_{\mathrm{SIR}}(S, I)$ of the stochastic `SIR` epidemic SDE with
entries $-\sqrt{\beta S I / N}, 0$ in row 0 and $\sqrt{\beta S I / N}, -\sqrt{\gamma I}$ in row 1.
-/
noncomputable def sirDiffusion (N β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-√(β * (x 0 * x 1 / N)), 0], ![√(β * (x 0 * x 1 / N)), -√(γ * x 1)]]

/-- Definitional unfolding of `sirDiffusion`. -/
theorem sirDiffusion_def (N β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sirDiffusion N β γ x =
      ![![-√(β * (x 0 * x 1 / N)), 0], ![√(β * (x 0 * x 1 / N)), -√(γ * x 1)]] := (rfl)

/-- Entrywise evaluation of `sirDiffusion`. -/
@[simp, grind =]
theorem sirDiffusion_apply (N β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    sirDiffusion N β γ x i j =
      ![![-√(β * (x 0 * x 1 / N)), 0], ![√(β * (x 0 * x 1 / N)), -√(γ * x 1)]] i j := (rfl)

/-- Exact population conservation of the `SIR` drift field: adding the recovery drift $\gamma I$
cancels the sum of the susceptible and infected drifts. -/
theorem sirDrift_sum_add_recovery (N β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sirDrift N β γ x 0 + sirDrift N β γ x 1 + γ * x 1 = 0 := by
  simp only [sirDrift_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit entrywise computation of the `SIR` diffusion covariance matrix
$\mathbf{G}_{\mathrm{SIR}} \mathbf{G}_{\mathrm{SIR}}^T$ for nonnegative rates and states. -/
theorem sirDiffusion_mul_transpose {N β γ : ℝ} (hN : 0 < N) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    sirDiffusion N β γ x * (sirDiffusion N β γ x)ᵀ =
      ![![β * (x 0 * x 1 / N), -(β * (x 0 * x 1 / N))],
        ![-(β * (x 0 * x 1 / N)), β * (x 0 * x 1 / N) + γ * x 1]] := by
  have hinf : 0 ≤ β * (x 0 * x 1 / N) := by positivity
  have hrec : 0 ≤ γ * x 1 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, sirDiffusion_apply, Matrix.transpose_apply]
      dsimp
      simp only [neg_mul, mul_neg, neg_neg, neg_zero, zero_mul, mul_zero, add_zero,
        Real.mul_self_sqrt hinf, Real.mul_self_sqrt hrec]

/-- Positive-semidefiniteness of the `SIR` diffusion covariance matrix
$\mathbf{G}_{\mathrm{SIR}} \mathbf{G}_{\mathrm{SIR}}^T$. -/
theorem posSemidef_sirDiffusion_mul_transpose (N β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (sirDiffusion N β γ x * (sirDiffusion N β γ x)ᵀ).PosSemidef := by
  simpa using
    (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same
      (sirDiffusion N β γ x)ᵀ

end BayesianDesignAndSIR

section Witnesses

/-- Non-vacuity witness on the $2d$-dimensional correlated Gaussian benchmark:
1. For $d = 10$ and $\rho = 1/2$, `floLowerBound` evaluated at `(correlatedGaussianPMI 10 (1/2),
   -correlatedGaussianPMI 10 (1/2))` attains the strictly positive ground-truth mutual
   information $-5 \log(3/4) > 0$;
2. For $\rho = 0$, the `FLO` bound and mutual information both equal `0`. -/
theorem exists_correlatedGaussian_flo_tight_pos_and_zero :
    (0 < floLowerBound (correlatedGaussianPairMeasure 10 (1 / 2))
        (fun x y ↦ correlatedGaussianPMI 10 (1 / 2) x y)
        (fun x y ↦ -correlatedGaussianPMI 10 (1 / 2) x y) ∧
      floLowerBound (correlatedGaussianPairMeasure 10 (1 / 2))
          (fun x y ↦ correlatedGaussianPMI 10 (1 / 2) x y)
          (fun x y ↦ -correlatedGaussianPMI 10 (1 / 2) x y) =
        (mutualInfo (correlatedGaussianPairMeasure 10 (1 / 2))).toReal) ∧
      floLowerBound (correlatedGaussianPairMeasure 10 0)
          (fun x y ↦ correlatedGaussianPMI 10 0 x y)
          (fun x y ↦ -correlatedGaussianPMI 10 0 x y) = 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (-1) 1 := by constructor <;> norm_num
  have hzero : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by constructor <;> norm_num
  have htight_half :=
    floLowerBound_correlatedGaussianPMI 10 hhalf (fun _ ↦ 0)
  have htight_zero :=
    floLowerBound_correlatedGaussianPMI 10 hzero (fun _ ↦ 0)
  simp only [add_zero] at htight_half htight_zero
  refine ⟨⟨?_, htight_half⟩, ?_⟩
  · rw [htight_half, toReal_mutualInfo_correlatedGaussianPairMeasure 10 hhalf]
    have hlog : Real.log (1 - (1 / 2 : ℝ) ^ 2) < 0 := by
      refine Real.log_neg (by norm_num) (by norm_num)
    nlinarith
  · rw [htight_zero, toReal_mutualInfo_correlatedGaussianPairMeasure 10 hzero]
    simp

/-- Non-vacuity witness for the stochastic `SIR` epidemiological SDE using the paper's benchmark
parameters ($N = 100$, $\beta = 0.1$, $\gamma = 0.01$, $S = 90$, $I = 10$): exact drift
conservation, positive-semidefiniteness of the diffusion covariance, and explicit `(0, 0)`
infinitesimal variance `9 / 10`. -/
theorem sir_epidemic_witness :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![90, 10]
    sirDrift 100 (1 / 10) (1 / 100) x 0 + sirDrift 100 (1 / 10) (1 / 100) x 1 +
        (1 / 100) * x 1 = 0 ∧
      (sirDiffusion 100 (1 / 10) (1 / 100) x *
          (sirDiffusion 100 (1 / 10) (1 / 100) x)ᵀ).PosSemidef ∧
      (sirDiffusion 100 (1 / 10) (1 / 100) x *
          (sirDiffusion 100 (1 / 10) (1 / 100) x)ᵀ) 0 0 = 9 / 10 := by
  intro x
  refine ⟨sirDrift_sum_add_recovery 100 (1 / 10) (1 / 100) x,
    posSemidef_sirDiffusion_mul_transpose 100 (1 / 10) (1 / 100) x, ?_⟩
  rw [sirDiffusion_mul_transpose (by norm_num) (by norm_num) (by norm_num)
    (by simp [x]) (by simp [x])]
  simp [x]
  norm_num

end Witnesses

end Papers.arxiv_2107_01131
