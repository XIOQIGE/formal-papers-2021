module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities", arXiv:2102.13403,
   https://arxiv.org/abs/2102.13403, DOI: https://doi.org/10.1016/j.cma.2021.114378. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2102_13403.MultiFidelityCokriging

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Neural Network Architectures for Multi-Fidelity Regression

Formalization of Section 3 (artificial neural networks for multi-fidelity regression, all-in-one
architectures, multi-objective training loss, and multilevel multi-step architectures) and the
affine-correlation exactness property of Section 4.1 of Mengwu Guo, Andrea Manzoni, Maurice Amendt,
Paolo Conti, and Jan S. Hesthaven, *Multi-fidelity regression using artificial neural networks:
efficient approximation of parameter-dependent output quantities* (`arXiv:2102.13403v1`).

## Main declarations

* `NeuralNetwork.mengCorrelationDecomp`: Meng–Karniadakis convex correlation decomposition,
  endpoint specializations (`α = 1`, `α = 0`), interval bounds, and affine linearity at `α = 1`.
* `NeuralNetwork.intermediateBridge`, `NeuralNetwork.intermediateLF`,
  `NeuralNetwork.intermediateHF`, `NeuralNetwork.intermediateWeightSqNorm`: `"Intermediate"`
  bi-fidelity architecture, smoothness, `mLat = 0` bottleneck factorization, and `mLat = 1`
  `Real.tanh` expressivity separation witness.
* `NeuralNetwork.gpMimicHF`, `NeuralNetwork.gpMimicLF`, `NeuralNetwork.gpMimicWeightSqNorm`:
  `"GPmimic"` architecture and GPmimic–LMC prior equivalence (`lmcProcess`, `IsGaussianProcess`,
  `lmcKernel`, `gprPosteriorMean`, residual independence, and linear/measurable MSE optimality).
* `NeuralNetwork.sampleMse`, `NeuralNetwork.allInOneLoss`: empirical MSE, multi-objective weighted
  bi-fidelity loss, endpoint/balanced specializations, and strict Pareto optimality.
* `NeuralNetwork.motamedAugmentedHF`, `NeuralNetwork.twoStepEval`,
  `NeuralNetwork.threeStepLinEval`, `NeuralNetwork.threeStepEval`,
  `NeuralNetwork.ANNChain.collapseLinear`, `NeuralNetwork.affineCorrLinChain`: Motamed nested-design
  augmentation, `"2-step"` and `"3-step"` architectures, unactivated linear-network collapse, and
  exact zero-MSE affine-correlation recovery (including Benchmark Case 1).

## Source correspondence

From `main.tex` (`arXiv:2102.13403v1`, `\label{NNMFR}`):

* Section 3.1 (`\label{oneforall}`, `\label{decompose}`, Eq. (9)): `mengCorrelationDecomp`,
  `mengCorrelationDecomp_one`, `mengCorrelationDecomp_zero`, `min_le_mengCorrelationDecomp`,
  `mengCorrelationDecomp_le_max`, `mengCorrelationDecomp_mem_Icc`,
  `mengCorrelationDecomp_one_affine_comb`, `mengCorrelationDecomp_one_sub_eq_mul`.
* Section 3.1 item 1 & Section 3.2 (`"Intermediate"`, Fig. 1a): `intermediateBridge`,
  `intermediateLF`, `intermediateHF`, `intermediateWeightSqNorm`, `contDiff_intermediateLF_tanh`,
  `contDiff_intermediateHF_tanh`, `intermediateHF_eq_of_intermediateLF_eq_zero_latent`,
  `exists_intermediate_latent_separation`, `exists_intermediate_latent_separation_tanh`.
* Section 3.1 item 2 (`\label{GPmimicMF}`, Eq. (10), `"GPmimic"`, Fig. 1b): `gpMimicHF`,
  `gpMimicLF`, `gpMimicWeightSqNorm`, `gpMimicHF_eq_readout_eval`, `gpMimicLF_eq_readout_eval`,
  `gpMimicCentered_eq_lmcProcess`, `isGaussianProcess_gpMimicCentered`,
  `covariance_gpMimicCentered_eq_lmcKernel`, `gpMimic_posteriorMean_unit_eq_linear`,
  `indepFun_gpMimicResidual_lf`, `mse_gpMimicLinearPredictor_le`,
  `mse_gpMimicLinearPredictor_eq_iff`, `mse_gpMimicLinearPredictor_le_measurable`.
* Section 3.1, Eqs. (11)–(12): `sampleMse`, `allInOneLoss`, `allInOneLoss_nonneg`,
  `allInOneLoss_zero`, `allInOneLoss_one`, `allInOneLoss_half`,
  `pareto_optimal_of_isMinOn_scalarized`, `not_pareto_dominated_of_isMinOn_scalarized`,
  `pareto_optimal_of_isMinOn_allInOneLoss`.
* Section 3.2 & Section 4.1 (`\label{1dcase}`, Fig. 1c–d): `motamedAugmentedHF`,
  `motamed_design_union_diff`, `twoStepEval`, `contDiff_twoStepEval_tanh`, `threeStepLinEval`,
  `threeStepEval`, `contDiff_threeStepEval_tanh`, `ANNChain.collapseLinear`,
  `ANNChain.realize_id_eq_collapseLinear`, `threeStepLinEval_eq_affine`, `affineCorrLinChain`,
  `threeStepLinEval_affineCorrLinChain_eq`, `sampleMse_threeStepLinEval_affineCorrLinChain_eq_zero`,
  `benchmarkOne_threeStepLinEval_exact`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_13403

open _root_.NeuralNetwork _root_.ProbabilityTheory

namespace NeuralNetwork

open scoped Matrix
open MeasureTheory ProbabilityTheory Finset

/-! ### Section 3.1: Meng–Karniadakis Correlation Decomposition -/

section MengDecomposition

variable {X : Type*}

/-- Convex correlation decomposition $\alpha \mathcal{F}_l + (1 - \alpha) \mathcal{F}_{nl}$. -/
def mengCorrelationDecomp (α : ℝ) (Fl Fnl : X → ℝ → ℝ) (x : X) (yLF : ℝ) : ℝ :=
  α * Fl x yLF + (1 - α) * Fnl x yLF

lemma mengCorrelationDecomp_def (α : ℝ) (Fl Fnl : X → ℝ → ℝ) (x : X) (yLF : ℝ) :
    mengCorrelationDecomp α Fl Fnl x yLF = α * Fl x yLF + (1 - α) * Fnl x yLF := rfl

/-- At `α = 1`, `mengCorrelationDecomp` reduces to purely linear cross-fidelity correlation. -/
@[simp, grind =] theorem mengCorrelationDecomp_one (Fl Fnl : X → ℝ → ℝ) (x : X) (yLF : ℝ) :
    mengCorrelationDecomp 1 Fl Fnl x yLF = Fl x yLF := by simp [mengCorrelationDecomp_def]

/-- At `α = 0`, `mengCorrelationDecomp` reduces to purely nonlinear cross-fidelity correlation. -/
@[simp, grind =] theorem mengCorrelationDecomp_zero (Fl Fnl : X → ℝ → ℝ) (x : X) (yLF : ℝ) :
    mengCorrelationDecomp 0 Fl Fnl x yLF = Fnl x yLF := by simp [mengCorrelationDecomp_def]

@[simp, grind =] lemma mengCorrelationDecomp_self (α : ℝ) (F : X → ℝ → ℝ) (x : X) (yLF : ℝ) :
    mengCorrelationDecomp α F F x yLF = F x yLF := by rw [mengCorrelationDecomp_def]; ring

/-- Complementarity symmetry `α ↔ 1 - α` interchanging `Fl` and `Fnl`. -/
theorem mengCorrelationDecomp_one_sub (α : ℝ) (Fl Fnl : X → ℝ → ℝ) (x : X) (yLF : ℝ) :
    mengCorrelationDecomp (1 - α) Fl Fnl x yLF = mengCorrelationDecomp α Fnl Fl x yLF := by
  rw [mengCorrelationDecomp_def, mengCorrelationDecomp_def]; ring

/-- Lower convex-combination bound for `mengCorrelationDecomp` when `α ∈ Set.Icc 0 1`. -/
theorem min_le_mengCorrelationDecomp {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (Fl Fnl : X → ℝ → ℝ) (x : X) (yLF : ℝ) :
    min (Fl x yLF) (Fnl x yLF) ≤ mengCorrelationDecomp α Fl Fnl x yLF := by
  have hFl := mul_le_mul_of_nonneg_left (min_le_left (Fl x yLF) (Fnl x yLF)) hα.1
  have hFnl := mul_le_mul_of_nonneg_left (min_le_right (Fl x yLF) (Fnl x yLF))
    (sub_nonneg.mpr hα.2)
  rw [mengCorrelationDecomp_def]; linarith

/-- Upper convex-combination bound for `mengCorrelationDecomp` when `α ∈ Set.Icc 0 1`. -/
theorem mengCorrelationDecomp_le_max {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (Fl Fnl : X → ℝ → ℝ) (x : X) (yLF : ℝ) :
    mengCorrelationDecomp α Fl Fnl x yLF ≤ max (Fl x yLF) (Fnl x yLF) := by
  have hFl := mul_le_mul_of_nonneg_left (le_max_left (Fl x yLF) (Fnl x yLF)) hα.1
  have hFnl := mul_le_mul_of_nonneg_left (le_max_right (Fl x yLF) (Fnl x yLF))
    (sub_nonneg.mpr hα.2)
  rw [mengCorrelationDecomp_def]; linarith

/-- Interval preservation of `mengCorrelationDecomp` for `α ∈ Set.Icc 0 1`. -/
theorem mengCorrelationDecomp_mem_Icc {α a b : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {Fl Fnl : X → ℝ → ℝ} {x : X} {yLF : ℝ}
    (hFl : Fl x yLF ∈ Set.Icc a b) (hFnl : Fnl x yLF ∈ Set.Icc a b) :
    mengCorrelationDecomp α Fl Fnl x yLF ∈ Set.Icc a b :=
  ⟨le_trans (le_min hFl.1 hFnl.1) (min_le_mengCorrelationDecomp hα Fl Fnl x yLF),
    le_trans (mengCorrelationDecomp_le_max hα Fl Fnl x yLF) (max_le hFl.2 hFnl.2)⟩

/-- At `α = 1`, affine linearity of `yLF ↦ Fl x yLF` preserves affine combinations in `yLF`. -/
theorem mengCorrelationDecomp_one_affine_comb {Fl : X → ℝ → ℝ} (Fnl : X → ℝ → ℝ)
    {x : X} {a b : ℝ} (hAff : ∀ y : ℝ, Fl x y = a * y + b) (t y₁ y₂ : ℝ) :
    mengCorrelationDecomp 1 Fl Fnl x (t * y₁ + (1 - t) * y₂) =
      t * mengCorrelationDecomp 1 Fl Fnl x y₁ + (1 - t) * mengCorrelationDecomp 1 Fl Fnl x y₂ := by
  simp only [mengCorrelationDecomp_one, hAff]; ring

/-- At `α = 1`, affine `yLF ↦ Fl x yLF` yields linear increments `a * (y₁ - y₂)`. -/
theorem mengCorrelationDecomp_one_sub_eq_mul {Fl : X → ℝ → ℝ} (Fnl : X → ℝ → ℝ)
    {x : X} {a b : ℝ} (hAff : ∀ y : ℝ, Fl x y = a * y + b) (y₁ y₂ : ℝ) :
    mengCorrelationDecomp 1 Fl Fnl x y₁ - mengCorrelationDecomp 1 Fl Fnl x y₂ = a * (y₁ - y₂) := by
  simp only [mengCorrelationDecomp_one, hAff]; ring

end MengDecomposition

/-! ### Section 3.1: All-in-One Architecture 1 (`"Intermediate"` Network) -/

section IntermediateArchitecture

/-- Intermediate-layer bridge leaving neuron `0` unactivated and applying `ϕ` to latent neurons. -/
def intermediateBridge (ϕ : ℝ → ℝ) {mLat : ℕ} (z : Fin (1 + mLat) → ℝ) : Fin (1 + mLat) → ℝ :=
  fun i ↦ if i = 0 then z 0 else ϕ (z i)

lemma intermediateBridge_def (ϕ : ℝ → ℝ) {mLat : ℕ} (z : Fin (1 + mLat) → ℝ) :
    intermediateBridge ϕ z = fun i ↦ if i = 0 then z 0 else ϕ (z i) := rfl

@[simp, grind =] lemma intermediateBridge_zero (ϕ : ℝ → ℝ) {mLat : ℕ} (z : Fin (1 + mLat) → ℝ) :
    intermediateBridge ϕ z 0 = z 0 := by simp [intermediateBridge_def]

lemma intermediateBridge_of_ne_zero (ϕ : ℝ → ℝ) {mLat : ℕ} (z : Fin (1 + mLat) → ℝ)
    {i : Fin (1 + mLat)} (hi : i ≠ 0) : intermediateBridge ϕ z i = ϕ (z i) := by
  simp [intermediateBridge_def, hi]

@[simp, grind =] lemma intermediateBridge_id {mLat : ℕ} (z : Fin (1 + mLat) → ℝ) :
    intermediateBridge id z = z := by
  ext i; by_cases hi : i = 0 <;> simp [intermediateBridge_def, hi]

/-- With `mLat = 0` auxiliary latent neurons, `intermediateBridge ϕ` is the identity map. -/
@[simp, grind =] theorem intermediateBridge_zero_latent (ϕ : ℝ → ℝ) (z : Fin (1 + 0) → ℝ) :
    intermediateBridge ϕ z = z := by
  ext i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2); simp

/-- If `ϕ : ℝ → ℝ` is `ContDiff ℝ k`, then `intermediateBridge ϕ` is `ContDiff ℝ k`. -/
theorem contDiff_intermediateBridge {k : WithTop ℕ∞} {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ k ϕ) {mLat : ℕ} :
    ContDiff ℝ k (intermediateBridge ϕ (mLat := mLat)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    have heq : (fun z : Fin (1 + mLat) → ℝ ↦ intermediateBridge ϕ z 0) = fun z ↦ z 0 := by
      ext z; simp
    rw [heq]; exact contDiff_apply ℝ (fun _ : Fin (1 + mLat) ↦ ℝ) 0
  · have heq : (fun z : Fin (1 + mLat) → ℝ ↦ intermediateBridge ϕ z i) = fun z ↦ ϕ (z i) := by
      ext z; exact intermediateBridge_of_ne_zero ϕ z hi
    rw [heq]; exact hϕ.comp (contDiff_apply ℝ (fun _ : Fin (1 + mLat) ↦ ℝ) i)

section IntermediateDefs

variable {d mLat : ℕ}

/-- Low-fidelity scalar prediction extracted from neuron `0` of `enc : ANNChain d (1 + mLat)`. -/
def intermediateLF (enc : ANNChain d (1 + mLat)) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  enc.realize ϕ x 0

lemma intermediateLF_def (enc : ANNChain d (1 + mLat)) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) :
    intermediateLF enc ϕ x = enc.realize ϕ x 0 := rfl

/-- High-fidelity scalar prediction passing `intermediateBridge ϕ (enc.realize ϕ x)` into `dec`. -/
def intermediateHF (enc : ANNChain d (1 + mLat)) (dec : ANNChain (1 + mLat) 1)
    (ϕ : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  dec.realize ϕ (intermediateBridge ϕ (enc.realize ϕ x)) 0

lemma intermediateHF_def (enc : ANNChain d (1 + mLat)) (dec : ANNChain (1 + mLat) 1)
    (ϕ : ℝ → ℝ) (x : Fin d → ℝ) :
    intermediateHF enc dec ϕ x = dec.realize ϕ (intermediateBridge ϕ (enc.realize ϕ x)) 0 := rfl

/-- Total squared Frobenius weight norm $\|\mathbf{W}\|_2^2$ of an `"Intermediate"` network. -/
def intermediateWeightSqNorm (enc : ANNChain d (1 + mLat)) (dec : ANNChain (1 + mLat) 1) : ℝ :=
  ANNChain.weightSqNorm enc + ANNChain.weightSqNorm dec

lemma intermediateWeightSqNorm_def (enc : ANNChain d (1 + mLat)) (dec : ANNChain (1 + mLat) 1) :
    intermediateWeightSqNorm enc dec = ANNChain.weightSqNorm enc + ANNChain.weightSqNorm dec := rfl

/-- Nonnegativity of `intermediateWeightSqNorm`. -/
theorem intermediateWeightSqNorm_nonneg (enc : ANNChain d (1 + mLat))
    (dec : ANNChain (1 + mLat) 1) : 0 ≤ intermediateWeightSqNorm enc dec :=
  add_nonneg (ANNChain.weightSqNorm_nonneg enc) (ANNChain.weightSqNorm_nonneg dec)

/-- If `ϕ : ℝ → ℝ` is `ContDiff ℝ k`, then `intermediateLF enc ϕ` is `ContDiff ℝ k`. -/
theorem contDiff_intermediateLF (enc : ANNChain d (1 + mLat)) {k : WithTop ℕ∞}
    {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ k ϕ) : ContDiff ℝ k (intermediateLF enc ϕ) :=
  (contDiff_apply ℝ (fun _ : Fin (1 + mLat) ↦ ℝ) 0).comp (enc.contDiff_realize hϕ)

/-- If `ϕ : ℝ → ℝ` is `ContDiff ℝ k`, then `intermediateHF enc dec ϕ` is `ContDiff ℝ k`. -/
theorem contDiff_intermediateHF (enc : ANNChain d (1 + mLat)) (dec : ANNChain (1 + mLat) 1)
    {k : WithTop ℕ∞} {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ k ϕ) :
    ContDiff ℝ k (intermediateHF enc dec ϕ) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp ((dec.contDiff_realize hϕ).comp
    ((contDiff_intermediateBridge hϕ).comp (enc.contDiff_realize hϕ)))

/-- For `Real.tanh` activation, `intermediateLF` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_intermediateLF_tanh (enc : ANNChain d (1 + mLat)) :
    ContDiff ℝ ⊤ (intermediateLF enc Real.tanh) := contDiff_intermediateLF enc contDiff_tanh

/-- For `Real.tanh` activation, `intermediateHF` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_intermediateHF_tanh (enc : ANNChain d (1 + mLat)) (dec : ANNChain (1 + mLat) 1) :
    ContDiff ℝ ⊤ (intermediateHF enc dec Real.tanh) :=
  contDiff_intermediateHF enc dec contDiff_tanh

end IntermediateDefs

/-- When `mLat = 0`, `intermediateHF` factors strictly through `intermediateLF enc ϕ x`. -/
theorem intermediateHF_zero_latent_eq {d : ℕ} (enc : ANNChain d (1 + 0))
    (dec : ANNChain (1 + 0) 1) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) :
    intermediateHF enc dec ϕ x =
      dec.realize ϕ (fun _ : Fin (1 + 0) ↦ intermediateLF enc ϕ x) 0 := by
  rw [intermediateHF_def, intermediateBridge_zero_latent]
  congr 2; ext i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2); rfl

/-- Zero-extra-latent bottleneck (`mLat = 0`): `intermediateHF` depends on `x` solely through
`intermediateLF`. -/
theorem intermediateHF_eq_of_intermediateLF_eq_zero_latent {d : ℕ} (enc : ANNChain d (1 + 0))
    (dec : ANNChain (1 + 0) 1) (ϕ : ℝ → ℝ) {x₁ x₂ : Fin d → ℝ}
    (hLF : intermediateLF enc ϕ x₁ = intermediateLF enc ϕ x₂) :
    intermediateHF enc dec ϕ x₁ = intermediateHF enc dec ϕ x₂ := by
  rw [intermediateHF_zero_latent_eq, intermediateHF_zero_latent_eq, hLF]

/-- Positive-latent separation (`d = 1`, `mLat = 1`): when `ϕ 0 ≠ ϕ 1`, one extra latent neuron
separates `intermediateHF` at distinct inputs where `intermediateLF` agrees. -/
theorem exists_intermediate_latent_separation {ϕ : ℝ → ℝ} (hϕ : ϕ 0 ≠ ϕ 1) :
    ∃ (enc : ANNChain 1 (1 + 1)) (dec : ANNChain (1 + 1) 1) (x₁ x₂ : Fin 1 → ℝ),
      enc.HasPosDims ∧ dec.HasPosDims ∧ x₁ ≠ x₂ ∧
      intermediateLF enc ϕ x₁ = intermediateLF enc ϕ x₂ ∧
      intermediateHF enc dec ϕ x₁ ≠ intermediateHF enc dec ϕ x₂ := by
  let enc : ANNChain 1 (1 + 1) := ANNChain.single ⟨Matrix.of fun i _ ↦ if i = 0 then 0 else 1, 0⟩
  let dec : ANNChain (1 + 1) 1 := ANNChain.single ⟨Matrix.of fun _ j ↦ if j = 0 then 0 else 1, 0⟩
  refine ⟨enc, dec, fun _ ↦ 0, fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [enc, ANNChain.hasPosDims_single]
  · simp [dec, ANNChain.hasPosDims_single]
  · intro h; have h0 : (0 : ℝ) = 1 := congrFun h 0; norm_num at h0
  · simp [intermediateLF_def, enc, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  · have hHF : ∀ x : Fin 1 → ℝ, intermediateHF enc dec ϕ x = ϕ (x 0) := fun x ↦ by
      have hdec : dec.realize ϕ (intermediateBridge ϕ (enc.realize ϕ x)) 0 =
          intermediateBridge ϕ (enc.realize ϕ x) 1 := by
        simp [dec, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have henc : enc.realize ϕ x 1 = x 0 := by
        simp [enc, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      rw [intermediateHF_def, hdec,
        intermediateBridge_of_ne_zero ϕ _ (by decide : (1 : Fin (1 + 1)) ≠ 0), henc]
    rw [hHF, hHF]; exact hϕ

/-- Concrete `Real.tanh` expressivity witness (`d = 1`, `mLat = 1`) separating `intermediateHF` at
inputs with identical `intermediateLF`. -/
theorem exists_intermediate_latent_separation_tanh :
    ∃ (enc : ANNChain 1 (1 + 1)) (dec : ANNChain (1 + 1) 1) (x₁ x₂ : Fin 1 → ℝ),
      enc.HasPosDims ∧ dec.HasPosDims ∧ x₁ ≠ x₂ ∧
      intermediateLF enc Real.tanh x₁ = intermediateLF enc Real.tanh x₂ ∧
      intermediateHF enc dec Real.tanh x₁ ≠ intermediateHF enc dec Real.tanh x₂ := by
  refine exists_intermediate_latent_separation ?_
  rw [Real.tanh_zero, Real.tanh_eq_sinh_div_cosh]
  exact (div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)).ne

end IntermediateArchitecture

/-! ### Section 3.1: All-in-One Architecture 2 (`"GPmimic"` Network & LMC Prior Equivalence) -/

section GPmimicArchitecture

section GPmimicDefs

variable {d : ℕ}

/-- High-fidelity scalar output $W_{00} u_0(\mathbf{x}) + W_{01} u_1(\mathbf{x}) + b_0$ of
`"GPmimic"`. -/
def gpMimicHF (trunk : ANNChain d 2) (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  readout.weight 0 0 * trunk.realize ϕ x 0 + readout.weight 0 1 * trunk.realize ϕ x 1 +
    readout.bias 0

lemma gpMimicHF_def (trunk : ANNChain d 2) (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ)
    (x : Fin d → ℝ) : gpMimicHF trunk readout ϕ x = readout.weight 0 0 * trunk.realize ϕ x 0 +
      readout.weight 0 1 * trunk.realize ϕ x 1 + readout.bias 0 := rfl

/-- Low-fidelity scalar output $W_{10} u_0(\mathbf{x}) + W_{11} u_1(\mathbf{x}) + b_1$ of
`"GPmimic"`. -/
def gpMimicLF (trunk : ANNChain d 2) (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  readout.weight 1 0 * trunk.realize ϕ x 0 + readout.weight 1 1 * trunk.realize ϕ x 1 +
    readout.bias 1

lemma gpMimicLF_def (trunk : ANNChain d 2) (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ)
    (x : Fin d → ℝ) : gpMimicLF trunk readout ϕ x = readout.weight 1 0 * trunk.realize ϕ x 0 +
      readout.weight 1 1 * trunk.realize ϕ x 1 + readout.bias 1 := rfl

/-- Total squared Frobenius weight norm $\|\mathbf{W}\|_2^2$ of a `"GPmimic"` network. -/
def gpMimicWeightSqNorm (trunk : ANNChain d 2) (readout : AffineLayer 2 2) : ℝ :=
  ANNChain.weightSqNorm trunk + AffineLayer.weightSqNorm readout

lemma gpMimicWeightSqNorm_def (trunk : ANNChain d 2) (readout : AffineLayer 2 2) :
    gpMimicWeightSqNorm trunk readout =
      ANNChain.weightSqNorm trunk + AffineLayer.weightSqNorm readout := rfl

/-- Nonnegativity of `gpMimicWeightSqNorm`. -/
theorem gpMimicWeightSqNorm_nonneg (trunk : ANNChain d 2) (readout : AffineLayer 2 2) :
    0 ≤ gpMimicWeightSqNorm trunk readout :=
  add_nonneg (ANNChain.weightSqNorm_nonneg trunk)
    (AffineLayer.weightSqNorm_nonneg readout)

/-- Coordinate `0` of `readout.eval (trunk.realize ϕ x)` coincides with `gpMimicHF`. -/
@[simp, grind =] theorem gpMimicHF_eq_readout_eval (trunk : ANNChain d 2)
    (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) :
    gpMimicHF trunk readout ϕ x = readout.eval (trunk.realize ϕ x) 0 := by
  rw [gpMimicHF_def, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Coordinate `1` of `readout.eval (trunk.realize ϕ x)` coincides with `gpMimicLF`. -/
@[simp, grind =] theorem gpMimicLF_eq_readout_eval (trunk : ANNChain d 2)
    (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) :
    gpMimicLF trunk readout ϕ x = readout.eval (trunk.realize ϕ x) 1 := by
  rw [gpMimicLF_def, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- If `ϕ : ℝ → ℝ` is `ContDiff ℝ k`, then `gpMimicHF trunk readout ϕ` is `ContDiff ℝ k`. -/
theorem contDiff_gpMimicHF (trunk : ANNChain d 2) (readout : AffineLayer 2 2) {k : WithTop ℕ∞}
    {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ k ϕ) : ContDiff ℝ k (gpMimicHF trunk readout ϕ) := by
  rw [funext (gpMimicHF_eq_readout_eval trunk readout ϕ)]
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
    (readout.contDiff_eval.comp (trunk.contDiff_realize hϕ))

/-- If `ϕ : ℝ → ℝ` is `ContDiff ℝ k`, then `gpMimicLF trunk readout ϕ` is `ContDiff ℝ k`. -/
theorem contDiff_gpMimicLF (trunk : ANNChain d 2) (readout : AffineLayer 2 2) {k : WithTop ℕ∞}
    {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ k ϕ) : ContDiff ℝ k (gpMimicLF trunk readout ϕ) := by
  rw [funext (gpMimicLF_eq_readout_eval trunk readout ϕ)]
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
    (readout.contDiff_eval.comp (trunk.contDiff_realize hϕ))

/-- For `Real.tanh` activation, `gpMimicHF` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_gpMimicHF_tanh (trunk : ANNChain d 2) (readout : AffineLayer 2 2) :
    ContDiff ℝ ⊤ (gpMimicHF trunk readout Real.tanh) :=
  contDiff_gpMimicHF trunk readout contDiff_tanh

/-- For `Real.tanh` activation, `gpMimicLF` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_gpMimicLF_tanh (trunk : ANNChain d 2) (readout : AffineLayer 2 2) :
    ContDiff ℝ ⊤ (gpMimicLF trunk readout Real.tanh) :=
  contDiff_gpMimicLF trunk readout contDiff_tanh

end GPmimicDefs

/-- Centered GPmimic affine readout applied to a latent pair `u` equals `lmcProcess`. -/
theorem gpMimicCentered_eq_lmcProcess {T Ω : Type*} (readout : AffineLayer 2 2)
    (u : Fin 2 → T → Ω → ℝ) (i : Fin 2) (x : T) (ω : Ω) :
    readout.eval (fun j ↦ u j x ω) i - readout.bias i = lmcProcess readout.weight u i x ω := by
  rw [AffineLayer.eval_apply, add_sub_cancel_right, Matrix.mulVec, dotProduct, lmcProcess_def]

/-- Centered high-fidelity GPmimic output `gpMimicHF - b₀` equals `lmcProcess` at `0`. -/
theorem gpMimicHF_sub_bias_eq_lmcProcess {d : ℕ} {Ω : Type*} (trunk : Ω → ANNChain d 2)
    (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) (ω : Ω) :
    gpMimicHF (trunk ω) readout ϕ x - readout.bias 0 =
      lmcProcess readout.weight (fun j y ω' ↦ (trunk ω').realize ϕ y j) 0 x ω := by
  rw [gpMimicHF_eq_readout_eval]
  exact gpMimicCentered_eq_lmcProcess readout (fun j y ω' ↦ (trunk ω').realize ϕ y j) 0 x ω

/-- Centered low-fidelity GPmimic output `gpMimicLF - b₁` equals `lmcProcess` at `1`. -/
theorem gpMimicLF_sub_bias_eq_lmcProcess {d : ℕ} {Ω : Type*} (trunk : Ω → ANNChain d 2)
    (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) (ω : Ω) :
    gpMimicLF (trunk ω) readout ϕ x - readout.bias 1 =
      lmcProcess readout.weight (fun j y ω' ↦ (trunk ω').realize ϕ y j) 1 x ω := by
  rw [gpMimicLF_eq_readout_eval]
  exact gpMimicCentered_eq_lmcProcess readout (fun j y ω' ↦ (trunk ω').realize ϕ y j) 1 x ω

private lemma posDef_unit_gprNoiseMatrix_zero {T : Type*} (readout : AffineLayer 2 2)
    (κ : Fin 2 → T → T → ℝ) {x : T} (hpos : 0 < lmcKernel readout.weight κ x x 1 1) :
    (gprNoiseMatrix (lmcScalarKernel readout.weight κ)
      (fun _ : Unit ↦ ((1 : Fin 2), x)) 0).PosDef := by
  have hHerm : (gprNoiseMatrix (lmcScalarKernel readout.weight κ)
      (fun _ : Unit ↦ ((1 : Fin 2), x)) 0).IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by cases i; cases j; simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hv0 : v () ≠ 0 := fun h0 ↦ hv (by ext u; cases u; exact h0)
  simp only [dotProduct, Matrix.mulVec, Fintype.univ_punit, Finset.sum_singleton, Pi.star_apply,
    star_trivial, gprNoiseMatrix_zero, kernelGramMatrix_apply, lmcScalarKernel_def]
  have hsq : 0 < v () * v () := mul_self_pos.mpr hv0
  nlinarith

private lemma inv_unit_matrix_apply (M : Matrix Unit Unit ℝ) (hM : M () () ≠ 0) :
    M⁻¹ () () = (M () ())⁻¹ := by
  let N : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ (M () ())⁻¹
  have hmul : M * N = 1 := by
    ext i j; cases i; cases j; simp [N, Matrix.mul_apply, mul_inv_cancel₀ hM]
  rw [Matrix.inv_eq_right_inv hmul]; rfl

/-- Single-observation noiseless GPR posterior mean of `y_HF(x) - b_0` given `yLFc = y_LF(x) - b_1`
equals `(lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) * yLFc`. -/
theorem gpMimic_posteriorMean_unit_eq_linear {T : Type*} (readout : AffineLayer 2 2)
    (κ : Fin 2 → T → T → ℝ) {x : T} (hpos : 0 < lmcKernel readout.weight κ x x 1 1) (yLFc : ℝ) :
    gprPosteriorMean (lmcScalarKernel readout.weight κ)
      (fun _ : Unit ↦ ((1 : Fin 2), x)) (fun _ : Unit ↦ yLFc) 0 ((0 : Fin 2), x) =
      (lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) * yLFc := by
  let M := gprNoiseMatrix (lmcScalarKernel readout.weight κ) (fun _ : Unit ↦ ((1 : Fin 2), x)) 0
  have hM_val : M () () = lmcKernel readout.weight κ x x 1 1 := by
    simp [M, gprNoiseMatrix_zero, kernelGramMatrix_apply, lmcScalarKernel_def]
  have hMinv : M⁻¹ () () = (lmcKernel readout.weight κ x x 1 1)⁻¹ := by
    rw [inv_unit_matrix_apply M (hM_val ▸ hpos.ne'), hM_val]
  rw [gprPosteriorMean_def]
  simp only [dotProduct, Matrix.mulVec, Fintype.univ_punit, Finset.sum_singleton,
    kernelCrossVec_apply, lmcScalarKernel_def,
    show gprNoiseMatrix (lmcScalarKernel readout.weight κ)
      (fun _ : Unit ↦ ((1 : Fin 2), x)) 0 = M from rfl, hMinv]
  ring

section GPmimicPrior

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- GPmimic–LMC joint Gaussianity of centered bi-fidelity outputs for independent latent GPs. -/
theorem isGaussianProcess_gpMimicCentered (readout : AffineLayer 2 2) {u : Fin 2 → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P)
    (hu_indep : iIndepFun (fun j ω x ↦ u j x ω) P) :
    IsGaussianProcess
      (fun (p : Fin 2 × T) ω ↦ readout.eval (fun j ↦ u j p.2 ω) p.1 - readout.bias p.1) P := by
  have heq : (fun (p : Fin 2 × T) ω ↦ readout.eval (fun j ↦ u j p.2 ω) p.1 - readout.bias p.1) =
      fun (p : Fin 2 × T) ω ↦ lmcProcess readout.weight u p.1 p.2 ω := by
    ext p ω; exact gpMimicCentered_eq_lmcProcess readout u p.1 p.2 ω
  rw [heq]; exact isGaussianProcess_lmcProcess readout.weight hu_gp hu_indep

/-- Zero-mean property of centered GPmimic outputs when the latent processes have zero mean. -/
theorem integral_gpMimicCentered_eq_zero (readout : AffineLayer 2 2) {u : Fin 2 → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P)
    (hu_mean : ∀ j : Fin 2, ∀ x : T, ∫ ω, u j x ω ∂P = 0) (i : Fin 2) (x : T) :
    ∫ ω, (readout.eval (fun j ↦ u j x ω) i - readout.bias i) ∂P = 0 := by
  simp_rw [gpMimicCentered_eq_lmcProcess readout u i x]
  exact integral_lmcProcess readout.weight hu_gp hu_mean i x

/-- Exact `2 × 2` cross-covariance matrix of centered GPmimic outputs equals `lmcKernel`. -/
theorem covariance_gpMimicCentered_eq_lmcKernel (readout : AffineLayer 2 2)
    {u : Fin 2 → T → Ω → ℝ} (hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P)
    (hu_indep : iIndepFun (fun j ω x ↦ u j x ω) P)
    {κ : Fin 2 → T → T → ℝ} (hu_cov : ∀ j : Fin 2, ∀ x x' : T, cov[u j x, u j x'; P] = κ j x x')
    (i i' : Fin 2) (x x' : T) :
    cov[fun ω ↦ readout.eval (fun j ↦ u j x ω) i - readout.bias i,
      fun ω ↦ readout.eval (fun j ↦ u j x' ω) i' - readout.bias i'; P] =
      lmcKernel readout.weight κ x x' i i' := by
  rw [funext (gpMimicCentered_eq_lmcProcess readout u i x),
    funext (gpMimicCentered_eq_lmcProcess readout u i' x')]
  exact covariance_lmcProcess readout.weight hu_gp hu_indep hu_cov i i' x x'

/-- Under the GPmimic prior with `0 < lmcKernel readout.weight κ x x 1 1`, the linear regression
innovation residual of `y_HF(x) - b_0` given `y_LF(x) - b_1` is independent of `y_LF(x) - b_1`. -/
theorem indepFun_gpMimicResidual_lf (readout : AffineLayer 2 2) {u : Fin 2 → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P)
    (hu_indep : iIndepFun (fun j ω t ↦ u j t ω) P) {κ : Fin 2 → T → T → ℝ}
    (hu_cov : ∀ j : Fin 2, ∀ t t' : T, cov[u j t, u j t'; P] = κ j t t')
    {x : T} (hpos : 0 < lmcKernel readout.weight κ x x 1 1) :
    IndepFun
      (fun ω ↦ (readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        (lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) *
          (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1))
      (fun ω ↦ readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1) P := by
  have : IsProbabilityMeasure P := hu_indep.isProbabilityMeasure
  let f : Fin 2 × T → Ω → ℝ := fun p ω ↦ lmcProcess readout.weight u p.1 p.2 ω
  let ε : Unit → Ω → ℝ := fun _ _ ↦ 0
  let Xobs : Unit → Fin 2 × T := fun _ ↦ ((1 : Fin 2), x)
  have hf : IsGaussianProcess f P := isGaussianProcess_lmcProcess readout.weight hu_gp hu_indep
  have hf_cov : ∀ p q : Fin 2 × T, cov[f p, f q; P] = lmcScalarKernel readout.weight κ p q :=
    fun p q ↦ covariance_lmcProcess readout.weight hu_gp hu_indep hu_cov p.1 q.1 p.2 q.2
  have hε : IsGaussianProcess ε P := hf.of_isGaussianProcess fun _ ↦ ⟨∅, 0, fun _ ↦ rfl⟩
  have hε_cov : ∀ i j : Unit, cov[ε i, ε j; P] = (0 : ℝ) ^ 2 * (1 : Matrix Unit Unit ℝ) i j :=
    fun _ _ ↦ by simp [ε]
  have hind := indepFun_gprResidual_obs hf hf_cov hε hε_cov
    (indepFun_const_right (fun ω p ↦ f p ω) (0 : Unit → ℝ)) Xobs
    (posDef_unit_gprNoiseMatrix_zero readout κ hpos)
  refine (hind.comp (measurable_pi_apply ((0 : Fin 2), x)) (measurable_pi_apply ())).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall fun ω ↦ ?_)
  · change lmcProcess readout.weight u 0 x ω -
        gprPosteriorMean (lmcScalarKernel readout.weight κ) Xobs
          (fun _ ↦ lmcProcess readout.weight u 1 x ω + 0) 0 ((0 : Fin 2), x) =
      (readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        (lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) *
          (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)
    rw [add_zero, gpMimic_posteriorMean_unit_eq_linear readout κ hpos,
      gpMimicCentered_eq_lmcProcess readout u 0 x ω, gpMimicCentered_eq_lmcProcess readout u 1 x ω]
  · change lmcProcess readout.weight u 1 x ω + 0 =
      readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1
    rw [add_zero, gpMimicCentered_eq_lmcProcess readout u 1 x ω]

private lemma gpMimic_measurable_mse_eq (readout : AffineLayer 2 2) {u : Fin 2 → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P)
    (hu_mean : ∀ j : Fin 2, ∀ t : T, ∫ ω, u j t ω ∂P = 0)
    (hu_indep : iIndepFun (fun j ω t ↦ u j t ω) P) {κ : Fin 2 → T → T → ℝ}
    (hu_cov : ∀ j : Fin 2, ∀ t t' : T, cov[u j t, u j t'; P] = κ j t t')
    {x : T} (hpos : 0 < lmcKernel readout.weight κ x x 1 1) {g : ℝ → ℝ} (hg : Measurable g)
    (hg_mem : MemLp (fun ω ↦ g (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) 2 P) :
    ∫ ω, ((readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        g (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P =
      (∫ ω, ((readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
          (lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) *
            (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P) +
        ∫ ω, ((lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) *
            (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1) -
          g (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hu_indep.isProbabilityMeasure
  let β : ℝ := lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1
  let Y : Ω → ℝ := fun ω ↦ readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0
  let Z : Ω → ℝ := fun ω ↦ readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1
  let R : Ω → ℝ := fun ω ↦ Y ω - β * Z ω
  let D : Ω → ℝ := fun ω ↦ β * Z ω - g (Z ω)
  have hGP_c := isGaussianProcess_gpMimicCentered readout hu_gp hu_indep
  have hR_mem : MemLp R 2 P := (hGP_c.hasGaussianLaw_eval ((0 : Fin 2), x)).memLp_two.sub
    ((hGP_c.hasGaussianLaw_eval ((1 : Fin 2), x)).memLp_two.const_mul β)
  have hD_mem : MemLp D 2 P :=
    ((hGP_c.hasGaussianLaw_eval ((1 : Fin 2), x)).memLp_two.const_mul β).sub hg_mem
  have hR_mean : ∫ ω, R ω ∂P = 0 := by
    change ∫ ω, Y ω - β * Z ω ∂P = 0
    rw [integral_sub (hGP_c.hasGaussianLaw_eval ((0 : Fin 2), x)).integrable
        ((hGP_c.hasGaussianLaw_eval ((1 : Fin 2), x)).integrable.const_mul β),
      integral_const_mul, integral_gpMimicCentered_eq_zero readout hu_gp hu_mean 0 x,
      integral_gpMimicCentered_eq_zero readout hu_gp hu_mean 1 x, mul_zero, sub_zero]
  have hind_RD : IndepFun R D P := (indepFun_gpMimicResidual_lf readout hu_gp hu_indep hu_cov
    hpos).comp measurable_id ((measurable_const.mul measurable_id).sub hg)
  have hprod_zero : ∫ ω, R ω * D ω ∂P = 0 := by
    have hcov_eq := covariance_eq_sub hR_mem hD_mem
    rw [hR_mean, zero_mul, sub_zero] at hcov_eq
    exact hcov_eq.symm.trans (hind_RD.covariance_eq_zero hR_mem hD_mem)
  have hsq : (fun ω ↦ (Y ω - g (Z ω)) ^ 2) = fun ω ↦ (R ω ^ 2 + 2 * (R ω * D ω)) + D ω ^ 2 := by
    ext ω; dsimp [R, D]; ring
  have hR2_int : Integrable (fun ω ↦ R ω ^ 2) P := hR_mem.integrable_sq
  have hD2_int : Integrable (fun ω ↦ D ω ^ 2) P := hD_mem.integrable_sq
  have hRD_int : Integrable (fun ω ↦ 2 * (R ω * D ω)) P :=
    (hR_mem.integrable_mul hD_mem).const_mul 2
  change ∫ ω, (Y ω - g (Z ω)) ^ 2 ∂P = (∫ ω, R ω ^ 2 ∂P) + ∫ ω, D ω ^ 2 ∂P
  rw [hsq, integral_add (f := fun ω ↦ R ω ^ 2 + 2 * (R ω * D ω)) (g := fun ω ↦ D ω ^ 2)
      (hR2_int.add hRD_int) hD2_int,
    integral_add (f := fun ω ↦ R ω ^ 2) (g := fun ω ↦ 2 * (R ω * D ω)) hR2_int hRD_int,
    integral_const_mul, hprod_zero, mul_zero, add_zero]

/-- Full Bayes optimality over nonlinear predictors: under the GPmimic prior, the strictly linear
predictor `(K_{01}(x, x) / K_{11}(x, x)) * (y_LF(x) - b_1)` minimizes MSE among all
square-integrable Borel-measurable predictors `g(y_LF(x) - b_1)`. -/
theorem mse_gpMimicLinearPredictor_le_measurable (readout : AffineLayer 2 2)
    {u : Fin 2 → T → Ω → ℝ} (hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P)
    (hu_mean : ∀ j : Fin 2, ∀ t : T, ∫ ω, u j t ω ∂P = 0)
    (hu_indep : iIndepFun (fun j ω t ↦ u j t ω) P) {κ : Fin 2 → T → T → ℝ}
    (hu_cov : ∀ j : Fin 2, ∀ t t' : T, cov[u j t, u j t'; P] = κ j t t')
    {x : T} (hpos : 0 < lmcKernel readout.weight κ x x 1 1) {g : ℝ → ℝ} (hg : Measurable g)
    (hg_mem : MemLp (fun ω ↦ g (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) 2 P) :
    ∫ ω, ((readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        (lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) *
          (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P ≤
      ∫ ω, ((readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        g (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P := by
  rw [gpMimic_measurable_mse_eq readout hu_gp hu_mean hu_indep hu_cov hpos hg hg_mem]
  have hnn := integral_nonneg (μ := P) fun ω ↦ sq_nonneg
    ((lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) *
      (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1) -
        g (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1))
  linarith

/-- GPmimic linear minimum-MSE optimality among all linear predictors `c * (y_LF(x) - b_1)`. -/
theorem mse_gpMimicLinearPredictor_le (readout : AffineLayer 2 2) {u : Fin 2 → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P)
    (hu_mean : ∀ j : Fin 2, ∀ t : T, ∫ ω, u j t ω ∂P = 0)
    (hu_indep : iIndepFun (fun j ω t ↦ u j t ω) P) {κ : Fin 2 → T → T → ℝ}
    (hu_cov : ∀ j : Fin 2, ∀ t t' : T, cov[u j t, u j t'; P] = κ j t t')
    {x : T} (hpos : 0 < lmcKernel readout.weight κ x x 1 1) (c : ℝ) :
    ∫ ω, ((readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        (lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) *
          (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P ≤
      ∫ ω, ((readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        c * (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hu_indep.isProbabilityMeasure
  have hZ_mem := ((isGaussianProcess_gpMimicCentered readout hu_gp hu_indep).hasGaussianLaw_eval
    ((1 : Fin 2), x)).memLp_two
  exact mse_gpMimicLinearPredictor_le_measurable readout hu_gp hu_mean hu_indep hu_cov hpos
    (measurable_const.mul measurable_id) (hZ_mem.const_mul c)

/-- Uniqueness of the linear minimum-MSE slope under the GPmimic prior. -/
theorem mse_gpMimicLinearPredictor_eq_iff (readout : AffineLayer 2 2) {u : Fin 2 → T → Ω → ℝ}
    (hu_gp : ∀ j : Fin 2, IsGaussianProcess (u j) P)
    (hu_mean : ∀ j : Fin 2, ∀ t : T, ∫ ω, u j t ω ∂P = 0)
    (hu_indep : iIndepFun (fun j ω t ↦ u j t ω) P) {κ : Fin 2 → T → T → ℝ}
    (hu_cov : ∀ j : Fin 2, ∀ t t' : T, cov[u j t, u j t'; P] = κ j t t')
    {x : T} (hpos : 0 < lmcKernel readout.weight κ x x 1 1) (c : ℝ) :
    (∫ ω, ((readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        c * (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P =
      ∫ ω, ((readout.eval (fun j ↦ u j x ω) 0 - readout.bias 0) -
        (lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1) *
          (readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1)) ^ 2 ∂P) ↔
      c = lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1 := by
  have : IsProbabilityMeasure P := hu_indep.isProbabilityMeasure
  let β : ℝ := lmcKernel readout.weight κ x x 0 1 / lmcKernel readout.weight κ x x 1 1
  let Z : Ω → ℝ := fun ω ↦ readout.eval (fun j ↦ u j x ω) 1 - readout.bias 1
  have hZ_mem : MemLp Z 2 P := ((isGaussianProcess_gpMimicCentered readout hu_gp
    hu_indep).hasGaussianLaw_eval ((1 : Fin 2), x)).memLp_two
  rw [gpMimic_measurable_mse_eq readout hu_gp hu_mean hu_indep hu_cov hpos
      (g := fun z ↦ c * z) (measurable_const.mul measurable_id) (hZ_mem.const_mul c), add_eq_left]
  have hZ_sq : ∫ ω, Z ω ^ 2 ∂P = lmcKernel readout.weight κ x x 1 1 := by
    have hcov := covariance_eq_sub hZ_mem hZ_mem
    rw [integral_gpMimicCentered_eq_zero readout hu_gp hu_mean 1 x, mul_zero, sub_zero,
      covariance_gpMimicCentered_eq_lmcKernel readout hu_gp hu_indep hu_cov 1 1 x x] at hcov
    simpa only [Pi.mul_apply, sq] using hcov.symm
  have hdiff : (fun ω ↦ (β * Z ω - c * Z ω) ^ 2) = fun ω ↦ (β - c) ^ 2 * Z ω ^ 2 := by
    ext ω; ring
  change (∫ ω, (β * Z ω - c * Z ω) ^ 2 ∂P = 0) ↔ c = β
  rw [hdiff, integral_const_mul, hZ_sq, mul_eq_zero, or_iff_left hpos.ne', sq_eq_zero_iff,
    sub_eq_zero, eq_comm]

end GPmimicPrior

end GPmimicArchitecture

/-! ### Section 3.1: Empirical Training MSEs & Multi-Objective Weighted Loss -/

section MultiObjectiveTrainingLoss

/-- Empirical mean squared error of a scalar predictor `fPred` over a finite dataset. -/
noncomputable def sampleMse {ι X : Type*} [Fintype ι] (x : ι → X) (y : ι → ℝ)
    (fPred : X → ℝ) : ℝ := (∑ i : ι, (y i - fPred (x i)) ^ 2) / (Fintype.card ι : ℝ)

lemma sampleMse_def {ι X : Type*} [Fintype ι] (x : ι → X) (y : ι → ℝ) (fPred : X → ℝ) :
    sampleMse x y fPred = (∑ i : ι, (y i - fPred (x i)) ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Nonnegativity of `sampleMse`. -/
theorem sampleMse_nonneg {ι X : Type*} [Fintype ι] (x : ι → X) (y : ι → ℝ) (fPred : X → ℝ) :
    0 ≤ sampleMse x y fPred :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

@[simp, grind =] lemma sampleMse_self {ι X : Type*} [Fintype ι] (x : ι → X) (fPred : X → ℝ) :
    sampleMse x (fun i ↦ fPred (x i)) fPred = 0 := by simp [sampleMse_def]

/-- On a nonempty finite sample, `sampleMse` vanishes iff `fPred` interpolates `y` on `x`. -/
theorem sampleMse_eq_zero_iff {ι X : Type*} [Fintype ι] [Nonempty ι] (x : ι → X) (y : ι → ℝ)
    (fPred : X → ℝ) : sampleMse x y fPred = 0 ↔ ∀ i : ι, fPred (x i) = y i := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [sampleMse_def, div_eq_zero_iff, or_iff_left hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))).symm,
    fun h i _ ↦ by simp [h i]⟩

/-- Scalar-output (`dOut = 1`) `regularizedMseCost` equals `sampleMse + lam * weightSqNorm`. -/
theorem regularizedMseCost_one_eq_sampleMse {ι : Type*} [Fintype ι] {dIn : ℕ}
    (x : ι → Fin dIn → ℝ) (y : ι → Fin 1 → ℝ) (ϕ : ℝ → ℝ) (lam : ℝ) (c : ANNChain dIn 1) :
    regularizedMseCost x y ϕ lam c =
      sampleMse x (fun i ↦ y i 0) (fun v ↦ c.realize ϕ v 0) + lam * ANNChain.weightSqNorm c := by
  rw [regularizedMseCost_def, sampleMse_def]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ Fin.sum_univ_one _

section AllInOneLoss

variable {ιH ιL X : Type*} [Fintype ιH] [Fintype ιL]

/-- Multi-objective weighted training loss $\alpha\,\mathrm{MSE}_{\mathrm{HF}} +
(1 - \alpha)\,\mathrm{MSE}_{\mathrm{LF}} + \lambda \|\mathbf{W}\|_2^2$ for all-in-one regression. -/
noncomputable def allInOneLoss (α lam : ℝ) (xH : ιH → X) (yH : ιH → ℝ) (xL : ιL → X) (yL : ιL → ℝ)
    (fH fL : X → ℝ) (weightSq : ℝ) : ℝ :=
  α * sampleMse xH yH fH + (1 - α) * sampleMse xL yL fL + lam * weightSq

lemma allInOneLoss_def (α lam : ℝ) (xH : ιH → X) (yH : ιH → ℝ) (xL : ιL → X) (yL : ιL → ℝ)
    (fH fL : X → ℝ) (weightSq : ℝ) :
    allInOneLoss α lam xH yH xL yL fH fL weightSq =
      α * sampleMse xH yH fH + (1 - α) * sampleMse xL yL fL + lam * weightSq := rfl

/-- Nonnegativity of `allInOneLoss` when `α ∈ Set.Icc 0 1`, `0 ≤ lam`, and `0 ≤ weightSq`. -/
theorem allInOneLoss_nonneg {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 ≤ lam)
    (xH : ιH → X) (yH : ιH → ℝ) (xL : ιL → X) (yL : ιL → ℝ)
    (fH fL : X → ℝ) {weightSq : ℝ} (hw : 0 ≤ weightSq) :
    0 ≤ allInOneLoss α lam xH yH xL yL fH fL weightSq := by
  rw [allInOneLoss_def]
  exact add_nonneg (add_nonneg (mul_nonneg hα.1 (sampleMse_nonneg xH yH fH))
    (mul_nonneg (sub_nonneg.mpr hα.2) (sampleMse_nonneg xL yL fL))) (mul_nonneg hlam hw)

/-- Nonnegativity of `allInOneLoss` for the `"Intermediate"` architecture. -/
theorem allInOneLoss_intermediate_nonneg {d mLat : ℕ} {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 ≤ lam) (xH : ιH → Fin d → ℝ) (yH : ιH → ℝ) (xL : ιL → Fin d → ℝ) (yL : ιL → ℝ)
    (enc : ANNChain d (1 + mLat)) (dec : ANNChain (1 + mLat) 1) (ϕ : ℝ → ℝ) :
    0 ≤ allInOneLoss α lam xH yH xL yL (intermediateHF enc dec ϕ) (intermediateLF enc ϕ)
      (intermediateWeightSqNorm enc dec) :=
  allInOneLoss_nonneg hα hlam xH yH xL yL _ _ (intermediateWeightSqNorm_nonneg enc dec)

/-- Nonnegativity of `allInOneLoss` for the `"GPmimic"` architecture. -/
theorem allInOneLoss_gpMimic_nonneg {d : ℕ} {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 ≤ lam) (xH : ιH → Fin d → ℝ) (yH : ιH → ℝ) (xL : ιL → Fin d → ℝ) (yL : ιL → ℝ)
    (trunk : ANNChain d 2) (readout : AffineLayer 2 2) (ϕ : ℝ → ℝ) :
    0 ≤ allInOneLoss α lam xH yH xL yL (gpMimicHF trunk readout ϕ) (gpMimicLF trunk readout ϕ)
      (gpMimicWeightSqNorm trunk readout) :=
  allInOneLoss_nonneg hα hlam xH yH xL yL _ _ (gpMimicWeightSqNorm_nonneg trunk readout)

/-- Extreme case `α = 0`: single-fidelity regularized low-fidelity MSE. -/
@[simp, grind =] theorem allInOneLoss_zero (lam : ℝ) (xH : ιH → X) (yH : ιH → ℝ)
    (xL : ιL → X) (yL : ιL → ℝ) (fH fL : X → ℝ) (weightSq : ℝ) :
    allInOneLoss 0 lam xH yH xL yL fH fL weightSq = sampleMse xL yL fL + lam * weightSq := by
  simp [allInOneLoss_def]

/-- Extreme case `α = 1`: single-fidelity regularized high-fidelity MSE. -/
@[simp, grind =] theorem allInOneLoss_one (lam : ℝ) (xH : ιH → X) (yH : ιH → ℝ)
    (xL : ιL → X) (yL : ιL → ℝ) (fH fL : X → ℝ) (weightSq : ℝ) :
    allInOneLoss 1 lam xH yH xL yL fH fL weightSq = sampleMse xH yH fH + lam * weightSq := by
  simp [allInOneLoss_def]

/-- Balanced weighting `α = 1 / 2`: equal average of high- and low-fidelity MSEs plus penalty. -/
theorem allInOneLoss_half (lam : ℝ) (xH : ιH → X) (yH : ιH → ℝ) (xL : ιL → X) (yL : ιL → ℝ)
    (fH fL : X → ℝ) (weightSq : ℝ) :
    allInOneLoss (1 / 2) lam xH yH xL yL fH fL weightSq =
      (sampleMse xH yH fH + sampleMse xL yL fL) / 2 + lam * weightSq := by
  rw [allInOneLoss_def]; ring

end AllInOneLoss

/-- Strict Pareto optimality of interior convex-scalarized minimizers (`α ∈ Set.Ioo 0 1`). -/
theorem pareto_optimal_of_isMinOn_scalarized {Θ : Type*} {S : Set Θ} {J₁ J₂ : Θ → ℝ}
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {θStar : Θ}
    (hmin : IsMinOn (fun θ ↦ α * J₁ θ + (1 - α) * J₂ θ) S θStar)
    {θ : Θ} (hθ : θ ∈ S) (h1 : J₁ θ ≤ J₁ θStar) (h2 : J₂ θ ≤ J₂ θStar) :
    J₁ θ = J₁ θStar ∧ J₂ θ = J₂ θStar := by
  rcases hα with ⟨hα0, hα1⟩
  have hsub : 0 < 1 - α := sub_pos.mpr hα1
  have hge : α * J₁ θStar + (1 - α) * J₂ θStar ≤ α * J₁ θ + (1 - α) * J₂ θ := hmin hθ
  refine ⟨by_contra fun hne1 ↦ ?_, by_contra fun hne2 ↦ ?_⟩
  · have hm1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 hne1) hα0
    have hm2 := mul_le_mul_of_nonneg_left h2 hsub.le
    linarith
  · have hm1 := mul_le_mul_of_nonneg_left h1 hα0.le
    have hm2 := mul_lt_mul_of_pos_left (lt_of_le_of_ne h2 hne2) hsub
    linarith

/-- Non-dominance form of Pareto optimality for `α ∈ Set.Ioo 0 1`: no `θ ∈ S` satisfies
`J₁ θ ≤ J₁ θStar ∧ J₂ θ ≤ J₂ θStar` with either inequality strict. -/
theorem not_pareto_dominated_of_isMinOn_scalarized {Θ : Type*} {S : Set Θ} {J₁ J₂ : Θ → ℝ}
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {θStar : Θ}
    (hmin : IsMinOn (fun θ ↦ α * J₁ θ + (1 - α) * J₂ θ) S θStar) {θ : Θ} (hθ : θ ∈ S) :
    ¬ ((J₁ θ ≤ J₁ θStar ∧ J₂ θ ≤ J₂ θStar) ∧ (J₁ θ < J₁ θStar ∨ J₂ θ < J₂ θStar)) := by
  rintro ⟨⟨h1, h2⟩, hstrict⟩
  obtain ⟨heq1, heq2⟩ := pareto_optimal_of_isMinOn_scalarized hα hmin hθ h1 h2
  exact hstrict.elim (fun hlt1 ↦ lt_irrefl _ (heq1 ▸ hlt1)) (fun hlt2 ↦ lt_irrefl _ (heq2 ▸ hlt2))

/-- Minimizers of `allInOneLoss α lam` for `α ∈ Set.Ioo 0 1` over `S` are strictly Pareto-optimal
for `(MSE_HF + λ‖W‖₂², MSE_LF + λ‖W‖₂²)`. -/
theorem pareto_optimal_of_isMinOn_allInOneLoss {Θ ιH ιL X : Type*} [Fintype ιH] [Fintype ιL]
    {S : Set Θ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (lam : ℝ)
    (xH : ιH → X) (yH : ιH → ℝ) (xL : ιL → X) (yL : ιL → ℝ)
    (fH fL : Θ → X → ℝ) (wSq : Θ → ℝ) {θStar : Θ}
    (hmin : IsMinOn (fun θ ↦ allInOneLoss α lam xH yH xL yL (fH θ) (fL θ) (wSq θ)) S θStar) :
    ∀ θ ∈ S,
      ¬ ((sampleMse xH yH (fH θ) + lam * wSq θ ≤ sampleMse xH yH (fH θStar) + lam * wSq θStar ∧
          sampleMse xL yL (fL θ) + lam * wSq θ ≤ sampleMse xL yL (fL θStar) + lam * wSq θStar) ∧
        (sampleMse xH yH (fH θ) + lam * wSq θ < sampleMse xH yH (fH θStar) + lam * wSq θStar ∨
          sampleMse xL yL (fL θ) + lam * wSq θ <
            sampleMse xL yL (fL θStar) + lam * wSq θStar)) := by
  intro θ hθ
  have hscal : (fun θ ↦ α * (sampleMse xH yH (fH θ) + lam * wSq θ) +
        (1 - α) * (sampleMse xL yL (fL θ) + lam * wSq θ)) =
      fun θ ↦ allInOneLoss α lam xH yH xL yL (fH θ) (fL θ) (wSq θ) := by
    ext θ'; rw [allInOneLoss_def]; ring
  have hmin' : IsMinOn (fun θ ↦ α * (sampleMse xH yH (fH θ) + lam * wSq θ) +
      (1 - α) * (sampleMse xL yL (fL θ) + lam * wSq θ)) S θStar := by rwa [hscal]
  exact not_pareto_dominated_of_isMinOn_scalarized hα hmin' hθ

end MultiObjectiveTrainingLoss

/-! ### Section 3.2: Multilevel NNMFR Architectures (Motamed, 2-Step & 3-Step) -/

section MultilevelArchitectures

/-- Motamed nested-design augmented high-fidelity target returning `yHF x` on `XHF` and
`nn1Eval x (yLF x)` off `XHF`. -/
noncomputable def motamedAugmentedHF {X : Type*} (XHF : Set X) (yHF yLF : X → ℝ)
    (nn1Eval : X → ℝ → ℝ) (x : X) : ℝ := by
  classical exact if x ∈ XHF then yHF x else nn1Eval x (yLF x)

lemma motamedAugmentedHF_def {X : Type*} (XHF : Set X) [DecidablePred (· ∈ XHF)]
    (yHF yLF : X → ℝ) (nn1Eval : X → ℝ → ℝ) (x : X) :
    motamedAugmentedHF XHF yHF yLF nn1Eval x =
      if x ∈ XHF then yHF x else nn1Eval x (yLF x) := by
  unfold motamedAugmentedHF; split_ifs <;> rfl

/-- Exact agreement of `motamedAugmentedHF` with `yHF` on `XHF`. -/
@[simp, grind =] theorem motamedAugmentedHF_of_mem {X : Type*} {XHF : Set X} (yHF yLF : X → ℝ)
    (nn1Eval : X → ℝ → ℝ) {x : X} (hx : x ∈ XHF) :
    motamedAugmentedHF XHF yHF yLF nn1Eval x = yHF x := by unfold motamedAugmentedHF; simp [hx]

/-- Surrogate evaluation of `motamedAugmentedHF` outside `XHF`. -/
@[simp, grind =] theorem motamedAugmentedHF_of_notMem {X : Type*} {XHF : Set X} (yHF yLF : X → ℝ)
    (nn1Eval : X → ℝ → ℝ) {x : X} (hx : x ∉ XHF) :
    motamedAugmentedHF XHF yHF yLF nn1Eval x = nn1Eval x (yLF x) := by
  unfold motamedAugmentedHF; simp [hx]

/-- On `XLF \ XHF`, `motamedAugmentedHF` evaluates the correlation network `nn1Eval x (yLF x)`. -/
theorem motamedAugmentedHF_of_mem_diff {X : Type*} {XHF XLF : Set X} (yHF yLF : X → ℝ)
    (nn1Eval : X → ℝ → ℝ) {x : X} (hx : x ∈ XLF \ XHF) :
    motamedAugmentedHF XHF yHF yLF nn1Eval x = nn1Eval x (yLF x) :=
  motamedAugmentedHF_of_notMem yHF yLF nn1Eval hx.2

/-- Under `XHF ⊆ XLF`, `XLF` decomposes into the disjoint union of `XHF` and `XLF \ XHF`. -/
theorem motamed_design_union_diff {X : Type*} {XHF XLF : Set X} (hSub : XHF ⊆ XLF) :
    XHF ∪ (XLF \ XHF) = XLF ∧ Disjoint XHF (XLF \ XHF) := by
  refine ⟨Set.ext fun x ↦ ⟨fun h ↦ h.elim (fun hx ↦ hSub hx) (fun hx ↦ hx.1), fun hx ↦ ?_⟩,
    Set.disjoint_iff.mpr fun _ ⟨h1, _, h2⟩ ↦ h2 h1⟩
  by_cases h : x ∈ XHF <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]

/-- Finite-sample sum split over a nested `Finset` design `XHF ⊆ XLF` into exact observations on
`XHF` and surrogate pseudo-observations on `XLF \ XHF`. -/
theorem sum_motamedAugmentedHF_finset {X : Type*} [DecidableEq X] {XHF XLF : Finset X}
    (hSub : XHF ⊆ XLF) (yHF yLF : X → ℝ) (nn1Eval : X → ℝ → ℝ) (loss : X → ℝ → ℝ) :
    (∑ x ∈ XLF, loss x (motamedAugmentedHF (XHF : Set X) yHF yLF nn1Eval x)) =
      (∑ x ∈ XHF, loss x (yHF x)) + ∑ x ∈ XLF \ XHF, loss x (nn1Eval x (yLF x)) := by
  have hunion : XHF ∪ (XLF \ XHF) = XLF := Finset.union_sdiff_of_subset hSub
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union Finset.disjoint_sdiff]
  congr 1
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [motamedAugmentedHF_of_mem yHF yLF nn1Eval (Finset.mem_coe.mpr hx)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hnot : x ∉ (XHF : Set X) := by simpa [Finset.mem_coe] using (Finset.mem_sdiff.mp hx).2
    rw [motamedAugmentedHF_of_notMem yHF yLF nn1Eval hnot]

private lemma contDiff_snoc {d m : ℕ} {k : WithTop ℕ∞} {f : (Fin d → ℝ) → Fin m → ℝ}
    {g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x : Fin d → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (f x) (g x)) := by
  refine contDiff_pi.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · have heq : (fun x : Fin d → ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) (f x) (g x) (Fin.last m)) = g := by
      ext x; exact Fin.snoc_last (α := fun _ ↦ ℝ) (g x) (f x)
    rwa [heq]
  · have heq : (fun x : Fin d → ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) (f x) (g x) j.castSucc) = fun x ↦ f x j := by
      ext x; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) (g x) (f x) j
    rw [heq]; exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp hf

section MultiStep

variable {d : ℕ}

/-- Architecture 3 (`"2-step"` multilevel NNMFR): evaluates `nnHF` on `(x, nnLF(x))`. -/
def twoStepEval (nnLF : ANNChain d 1) (nnHF : ANNChain (d + 1) 1) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  nnHF.realize ϕ (Fin.snoc x (nnLF.realize ϕ x 0)) 0

lemma twoStepEval_def (nnLF : ANNChain d 1) (nnHF : ANNChain (d + 1) 1) (ϕ : ℝ → ℝ)
    (x : Fin d → ℝ) : twoStepEval nnLF nnHF ϕ x =
      nnHF.realize ϕ (Fin.snoc x (nnLF.realize ϕ x 0)) 0 := rfl

/-- If `ϕ : ℝ → ℝ` is `ContDiff ℝ k`, then `twoStepEval nnLF nnHF ϕ` is `ContDiff ℝ k`. -/
theorem contDiff_twoStepEval (nnLF : ANNChain d 1) (nnHF : ANNChain (d + 1) 1) {k : WithTop ℕ∞}
    {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ k ϕ) : ContDiff ℝ k (twoStepEval nnLF nnHF ϕ) := by
  have hLF := (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (nnLF.contDiff_realize hϕ)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((nnHF.contDiff_realize hϕ).comp (contDiff_snoc contDiff_id hLF))

/-- For `Real.tanh` activation, `twoStepEval` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_twoStepEval_tanh (nnLF : ANNChain d 1) (nnHF : ANNChain (d + 1) 1) :
    ContDiff ℝ ⊤ (twoStepEval nnLF nnHF Real.tanh) := contDiff_twoStepEval nnLF nnHF contDiff_tanh

/-- Linear-correlation intermediate network of the `"3-step"` architecture (`id` activation). -/
def threeStepLinEval (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1) (ϕ : ℝ → ℝ)
    (x : Fin d → ℝ) : ℝ := nnLin.realize id (Fin.snoc x (nnLF.realize ϕ x 0)) 0

lemma threeStepLinEval_def (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1) (ϕ : ℝ → ℝ)
    (x : Fin d → ℝ) : threeStepLinEval nnLF nnLin ϕ x =
      nnLin.realize id (Fin.snoc x (nnLF.realize ϕ x 0)) 0 := rfl

/-- Architecture 4 (`"3-step"` multilevel NNMFR): feeds `(x, y_LF(x), y_lin(x))` into `nnHF`. -/
def threeStepEval (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1) (nnHF : ANNChain (d + 2) 1)
    (ϕ : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  nnHF.realize ϕ (Fin.snoc (Fin.snoc x (nnLF.realize ϕ x 0)) (threeStepLinEval nnLF nnLin ϕ x)) 0

lemma threeStepEval_def (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1)
    (nnHF : ANNChain (d + 2) 1) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) :
    threeStepEval nnLF nnLin nnHF ϕ x = nnHF.realize ϕ
      (Fin.snoc (Fin.snoc x (nnLF.realize ϕ x 0)) (threeStepLinEval nnLF nnLin ϕ x)) 0 := rfl

/-- If `ϕ : ℝ → ℝ` is `ContDiff ℝ k`, then `threeStepLinEval nnLF nnLin ϕ` is `ContDiff ℝ k`. -/
theorem contDiff_threeStepLinEval (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1)
    {k : WithTop ℕ∞} {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ k ϕ) :
    ContDiff ℝ k (threeStepLinEval nnLF nnLin ϕ) := by
  have hLF := (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (nnLF.contDiff_realize hϕ)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((nnLin.contDiff_realize contDiff_id).comp (contDiff_snoc contDiff_id hLF))

/-- If `ϕ : ℝ → ℝ` is `ContDiff ℝ k`, then `threeStepEval nnLF nnLin nnHF ϕ` is `ContDiff ℝ k`. -/
theorem contDiff_threeStepEval (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1)
    (nnHF : ANNChain (d + 2) 1) {k : WithTop ℕ∞} {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ k ϕ) :
    ContDiff ℝ k (threeStepEval nnLF nnLin nnHF ϕ) := by
  have hLF := (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (nnLF.contDiff_realize hϕ)
  have hPair := contDiff_snoc (d := d) (m := d) contDiff_id hLF
  have hTrip := contDiff_snoc (d := d) (m := d + 1) hPair (contDiff_threeStepLinEval nnLF nnLin hϕ)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp ((nnHF.contDiff_realize hϕ).comp hTrip)

/-- For `Real.tanh` activation, `threeStepLinEval` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_threeStepLinEval_tanh (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1) :
    ContDiff ℝ ⊤ (threeStepLinEval nnLF nnLin Real.tanh) :=
  contDiff_threeStepLinEval nnLF nnLin contDiff_tanh

/-- For `Real.tanh` activation, `threeStepEval` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_threeStepEval_tanh (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1)
    (nnHF : ANNChain (d + 2) 1) : ContDiff ℝ ⊤ (threeStepEval nnLF nnLin nnHF Real.tanh) :=
  contDiff_threeStepEval nnLF nnLin nnHF contDiff_tanh

end MultiStep

/-! ### Unactivated Linear-Network Collapse & 3-Step Affine-Correlation Exactness -/

/-- Collapse an `id`-activated chain `ANNChain m n` of arbitrary depth into an `AffineLayer m n`. -/
def ANNChain.collapseLinear : {m n : ℕ} → ANNChain m n → AffineLayer m n
  | _, _, ANNChain.single L => L
  | _, _, ANNChain.cons head tail => (collapseLinear tail).comp head

lemma ANNChain.collapseLinear_def {m n : ℕ} (c : ANNChain m n) :
    ANNChain.collapseLinear c = match c with
      | ANNChain.single L => L
      | ANNChain.cons head tail =>
          (ANNChain.collapseLinear tail).comp head := by cases c <;> rfl

@[simp, grind =] lemma ANNChain.collapseLinear_single {m n : ℕ} (L : AffineLayer m n) :
    ANNChain.collapseLinear (ANNChain.single L) = L := rfl

@[simp, grind =] lemma ANNChain.collapseLinear_cons {m k n : ℕ} (head : AffineLayer m k)
    (tail : ANNChain k n) : ANNChain.collapseLinear (ANNChain.cons head tail) =
      (ANNChain.collapseLinear tail).comp head := rfl

/-- Unactivated linear-network collapse theorem: `c.realize id` equals `c.collapseLinear.eval`. -/
@[simp, grind =] theorem ANNChain.realize_id_eq_collapseLinear {m n : ℕ} (c : ANNChain m n)
    (x : Fin m → ℝ) : c.realize id x = (ANNChain.collapseLinear c).eval x := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    rw [ANNChain.realize_cons, multidimAct_id, ih,
    ANNChain.collapseLinear_cons,
      AffineLayer.eval_comp]

section AffineExactness

variable {d : ℕ}

/-- Every unactivated correlation chain `nnLin : ANNChain (d + 1) 1` computes an exact affine map.
-/
theorem nnLin_realize_id_snoc_eq_affine (nnLin : ANNChain (d + 1) 1) (x : Fin d → ℝ) (yLF : ℝ) :
    nnLin.realize id (Fin.snoc x yLF) 0 =
      dotProduct (fun j : Fin d ↦ (ANNChain.collapseLinear nnLin).weight 0 j.castSucc) x +
        (ANNChain.collapseLinear nnLin).weight 0 (Fin.last d) * yLF +
          (ANNChain.collapseLinear nnLin).bias 0 := by
  rw [ANNChain.realize_id_eq_collapseLinear, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_castSucc, Fin.snoc_last]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.snoc_castSucc]

/-- Closed-form affine expansion of `threeStepLinEval` in `(x, nnLF.realize ϕ x 0)`. -/
theorem threeStepLinEval_eq_affine (nnLF : ANNChain d 1) (nnLin : ANNChain (d + 1) 1)
    (ϕ : ℝ → ℝ) (x : Fin d → ℝ) :
    threeStepLinEval nnLF nnLin ϕ x =
      dotProduct (fun j : Fin d ↦ (ANNChain.collapseLinear nnLin).weight 0 j.castSucc) x +
        (ANNChain.collapseLinear nnLin).weight 0 (Fin.last d) * nnLF.realize ϕ x 0 +
        (ANNChain.collapseLinear nnLin).bias 0 := by
  rw [threeStepLinEval_def, nnLin_realize_id_snoc_eq_affine]

/-- Explicit 1-hidden-layer (`hiddenLength = 1`, width `1`) unactivated linear correlation chain. -/
def affineCorrLinChain (c : Fin d → ℝ) (ρ b₀ : ℝ) : ANNChain (d + 1) 1 :=
  ANNChain.cons (⟨Matrix.of fun _ k ↦ Fin.lastCases ρ c k, fun _ ↦ b₀⟩ : AffineLayer (d + 1) 1)
    (ANNChain.single (⟨1, 0⟩ : AffineLayer 1 1))

lemma affineCorrLinChain_def (c : Fin d → ℝ) (ρ b₀ : ℝ) :
    affineCorrLinChain c ρ b₀ =
      ANNChain.cons (⟨Matrix.of fun _ k ↦ Fin.lastCases ρ c k, fun _ ↦ b₀⟩ : AffineLayer (d + 1) 1)
        (ANNChain.single (⟨1, 0⟩ : AffineLayer 1 1)) := rfl

@[simp, grind =] lemma hiddenLength_affineCorrLinChain (c : Fin d → ℝ) (ρ b₀ : ℝ) :
    (affineCorrLinChain c ρ b₀).hiddenLength = 1 := rfl

@[simp, grind =] lemma hiddenDim_affineCorrLinChain (c : Fin d → ℝ) (ρ b₀ : ℝ) :
    (affineCorrLinChain c ρ b₀).hiddenDim = [1] := rfl

/-- `affineCorrLinChain c ρ b₀` has strictly positive dimensions at every layer for all `d : ℕ`. -/
theorem hasPosDims_affineCorrLinChain (c : Fin d → ℝ) (ρ b₀ : ℝ) :
    (affineCorrLinChain c ρ b₀).HasPosDims := by
  simp [affineCorrLinChain_def, ANNChain.hasPosDims_cons, ANNChain.hasPosDims_single]

/-- Exact realization of `affineCorrLinChain c ρ b₀` with `id` activation on `Fin.snoc x yLF`. -/
@[simp, grind =] theorem realize_affineCorrLinChain_snoc (c : Fin d → ℝ) (ρ b₀ : ℝ)
    (x : Fin d → ℝ) (yLF : ℝ) :
    (affineCorrLinChain c ρ b₀).realize id (Fin.snoc x yLF) 0 = dotProduct c x + ρ * yLF + b₀ := by
  rw [affineCorrLinChain_def, ANNChain.realize_cons, multidimAct_id, ANNChain.realize_single,
    AffineLayer.eval_apply, Matrix.one_mulVec, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_castSucc]
  simp only [Pi.zero_apply, add_zero, Matrix.of_apply, Fin.lastCases_castSucc, Fin.snoc_castSucc,
    Fin.lastCases_last, Fin.snoc_last]
  rfl

/-- 3-step affine-correlation exactness and `NN_HF` redundancy theorem. -/
theorem threeStepLinEval_affineCorrLinChain_eq {fHF fLF : (Fin d → ℝ) → ℝ}
    {c : Fin d → ℝ} {ρ b₀ : ℝ} {x : Fin d → ℝ} (hAff : fHF x = dotProduct c x + ρ * fLF x + b₀)
    {nnLF : ANNChain d 1} {ϕ : ℝ → ℝ} (hLF : nnLF.realize ϕ x 0 = fLF x) :
    threeStepLinEval nnLF (affineCorrLinChain c ρ b₀) ϕ x = fHF x := by
  rw [threeStepLinEval_def, hLF, realize_affineCorrLinChain_snoc, hAff]

/-- Zero-MSE exactness of `threeStepLinEval` on any finite dataset with affine HF–LF correlation. -/
theorem sampleMse_threeStepLinEval_affineCorrLinChain_eq_zero {ι : Type*} [Fintype ι]
    (xH : ι → Fin d → ℝ) (yH : ι → ℝ) (fLF : (Fin d → ℝ) → ℝ) (c : Fin d → ℝ) (ρ b₀ : ℝ)
    (hAff : ∀ i : ι, yH i = dotProduct c (xH i) + ρ * fLF (xH i) + b₀)
    {nnLF : ANNChain d 1} {ϕ : ℝ → ℝ} (hLF : ∀ i : ι, nnLF.realize ϕ (xH i) 0 = fLF (xH i)) :
    sampleMse xH yH (threeStepLinEval nnLF (affineCorrLinChain c ρ b₀) ϕ) = 0 := by
  rw [sampleMse_def]
  have hsum : (∑ i : ι,
      (yH i - threeStepLinEval nnLF (affineCorrLinChain c ρ b₀) ϕ (xH i)) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [threeStepLinEval_def, hLF i, realize_affineCorrLinChain_snoc, hAff i, sub_self,
        sq_eq_zero_iff]
  rw [hsum, zero_div]

end AffineExactness

/-- Concrete verification on Benchmark Case 1 (`f_LF(x) = 0.5 * f_HF(x) + 10 * (x - 0.5) + 5`):
`affineCorrLinChain (fun _ ↦ -20) 2 0` recovers `f_HF(x)` identically from `(x, f_LF(x))`. -/
theorem benchmarkOne_threeStepLinEval_exact (fHF : (Fin 1 → ℝ) → ℝ) {nnLF : ANNChain 1 1}
    {ϕ : ℝ → ℝ} (x : Fin 1 → ℝ)
    (hLF : nnLF.realize ϕ x 0 = (1 / 2 : ℝ) * fHF x + 10 * (x 0 - 1 / 2) + 5) :
    threeStepLinEval nnLF (affineCorrLinChain (fun _ : Fin 1 ↦ (-20 : ℝ)) 2 0) ϕ x = fHF x := by
  refine threeStepLinEval_affineCorrLinChain_eq (fLF := fun v ↦
      (1 / 2 : ℝ) * fHF v + 10 * (v 0 - 1 / 2) + 5) ?_ hLF
  simp only [dotProduct, Fin.sum_univ_one]; ring

end MultilevelArchitectures

end NeuralNetwork

end Papers.arxiv_2102_13403
