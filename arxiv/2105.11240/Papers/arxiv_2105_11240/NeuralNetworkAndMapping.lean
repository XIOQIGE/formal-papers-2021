module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saeed Bajalan, Nastaran Bajalan, "Novel ANN method for solving ordinary and fractional
Black-Scholes equation", arXiv:2105.11240 (v1), https://arxiv.org/abs/2105.11240
(DOI: 10.1155/2021/5511396). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2105_11240.ProblemFormulation

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Layer Neural Network Architecture, Fine-Tuning, and Domain Mapping

Formalizes Sections 3.2–3.4 (lines 251–360) of Bajalan and Bajalan
(`arXiv:2105.11240v1`):

1. **Two-layer feedforward neural network architecture**: defines the 1D single-hidden-layer
   network $N(W, S) = \varPsi\!\left(\sum_{i=1}^n v_i \varphi_i(w_i S + b_i) + \beta_1\right)$
   (`Papers.arxiv_2105_11240.annTwoLayer1D`) matching Eq. (12) and Figure 1, bridges
   sigmoid-hidden / linear-output networks to `NeuralNetwork.ANN.singleHiddenLayer1D`, verifies
   the logistic sigmoid formula (Eq. 13), $[0, 1]$ range bound, derivative formula (Eq. 14),
   $C^\infty$ smoothness, and the 1D universal approximation theorem on $[a, b]$.
2. **Fine-tuning across consecutive time-steps**: formalizes two-layer parameter configurations
   (`TwoLayerANNParams`) and warm-start fine-tuning trajectories across time-steps
   (`fineTuneTrajectory`), instantiated on the $n = 20$ hidden-neuron architecture
   used in Section 4.
3. **Algebraic domain mapping on $[0, \infty) \to [0, 1)$**: defines the forward map
   $x(S) = \frac{2}{\pi} \arctan(S / L)$ (`domainMapForward`), characteristic
   length $L = K / \tan(\frac{\pi}{2} l)$ (`characteristicLength`) satisfying
   $x(K) = l$, inverse map $S(x) = L \tan(\frac{\pi}{2} x)$ (`domainMapInverse`),
   Jacobian and curvature factors $\varUpsilon$ and $\varTheta$
   (`mappingScaleFactor`, `mappingCurvatureFactor`), exact
   first- and second-order spatial chain rules (Section 3.4 and Eq. 15),
   and the mapped ordinary and fractional Black–Scholes operators on $[0, 1)$.

## Main declarations

- `Papers.arxiv_2105_11240.annTwoLayer1D`, `Papers.arxiv_2105_11240.annTwoLayer1D_def`,
  `annTwoLayer1D_eq_singleHiddenLayer1D`, `sigmoid_eq_paper`,
  `Papers.arxiv_2105_11240.sigmoid_mem_Icc`, `Papers.arxiv_2105_11240.deriv_sigmoid_eq_paper`,
  `hasDerivAt_sigmoid_paper`, `annTwoLayer1D_sigmoid_contDiff`,
  `exists_annTwoLayer1D_sigmoid_approx_Icc`: 2-layer ANN architecture, sigmoid
  calculus, smoothness, and universal approximation.
- `Papers.arxiv_2105_11240.TwoLayerANNParams`, `Papers.arxiv_2105_11240.TwoLayerANNParams.toANN`,
  `Papers.arxiv_2105_11240.TwoLayerANNParams.eval`, `Papers.arxiv_2105_11240.fineTuneTrajectory`,
  `Papers.arxiv_2105_11240.example2LayerParams20`: parameter container and time-step fine-tuning.
- `Papers.arxiv_2105_11240.domainMapForward`, `Papers.arxiv_2105_11240.characteristicLength`,
  `Papers.arxiv_2105_11240.characteristicLength_pos`,
  `Papers.arxiv_2105_11240.domainMapForward_characteristicLength`,
  `domainMapInverse`, `domainMapInverse_domainMapForward`,
  `domainMapForward_domainMapInverse`, `mappingScaleFactor`,
  `mappingCurvatureFactor`, `hasDerivAt_domainMapInverse`,
  `Papers.arxiv_2105_11240.hasDerivAt_inv_mappingScaleFactor`,
  `hasDerivAt_domainMapForward`, `deriv_comp_domainMapForward`,
  `deriv_deriv_comp_domainMapForward`, `mappedBlackScholesOperator`,
  `Papers.arxiv_2105_11240.blackScholesOperator_comp_domainMapForward_eq`,
  `Papers.arxiv_2105_11240.mappedFractionalBlackScholesOperator`,
  `fractionalBlackScholesOperator_comp_domainMapForward_eq`: domain mapping and
  transformed PDE operators.

## Source correspondence

- Compiled source `elsarticle-template.tex`, Sections 3.2–3.4 (lines 251–360):
  - Eq. (12) & Figure 1 (lines 254–300): `annTwoLayer1D`,
    `annTwoLayer1D_eq_singleHiddenLayer1D`, `exists_annTwoLayer1D_sigmoid_approx_Icc`.
  - Eq. (13) & Eq. (14) (lines 303–313): `sigmoid_eq_paper`, `sigmoid_mem_Icc`,
    `deriv_sigmoid_eq_paper`, `hasDerivAt_sigmoid_paper`, `annTwoLayer1D_sigmoid_contDiff`.
  - Section 3.3 (lines 315–322): `TwoLayerANNParams`, `fineTuneTrajectory`.
  - Section 3.4 (lines 328–332): `domainMapForward`, `characteristicLength`,
    `characteristicLength_pos`, `domainMapForward_characteristicLength`.
  - Section 3.4 (lines 335–340): `domainMapInverse`,
    `domainMapInverse_domainMapForward`, `domainMapForward_domainMapInverse`,
    `mappingScaleFactor`, `mappingCurvatureFactor`, `hasDerivAt_domainMapInverse`,
    `hasDerivAt_inv_mappingScaleFactor`, `hasDerivAt_domainMapForward`.
  - Section 3.4 & Eq. (15) (lines 344–357):
    `deriv_comp_domainMapForward`, `deriv_deriv_comp_domainMapForward`,
    `mappedBlackScholesOperator`, `blackScholesOperator_comp_domainMapForward_eq`,
    `mappedFractionalBlackScholesOperator`,
    `fractionalBlackScholesOperator_comp_domainMapForward_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory NeuralNetwork Real Set
open scoped Topology

namespace Papers.arxiv_2105_11240

/-! ### Two-Layer Neural Network Architecture and Sigmoid Calculus -/

section TwoLayerArchitecture

/-- Two-layer 1D feedforward artificial neural network with $n$ hidden neurons, input weights
$w_i$, hidden biases $b_i$, hidden activations $\varphi_i$, output weights $v_i$, output bias
$\beta_1$, and output activation $\varPsi$:
$N(W, S) = \varPsi\!\left(\sum_{i=1}^n v_i \varphi_i(w_i S + b_i) + \beta_1\right)$. -/
def annTwoLayer1D {n : ℕ} (w b v : Fin n → ℝ) (β₁ : ℝ)
    (φ : Fin n → ℝ → ℝ) (ψ : ℝ → ℝ) (S : ℝ) : ℝ :=
  ψ ((∑ i : Fin n, v i * φ i (w i * S + b i)) + β₁)

/-- Definitional unfolding of `annTwoLayer1D`. -/
theorem annTwoLayer1D_def {n : ℕ} (w b v : Fin n → ℝ) (β₁ : ℝ)
    (φ : Fin n → ℝ → ℝ) (ψ : ℝ → ℝ) (S : ℝ) :
    annTwoLayer1D w b v β₁ φ ψ S =
      ψ ((∑ i : Fin n, v i * φ i (w i * S + b i)) + β₁) := rfl

/-- When all hidden neurons share activation `a` and the output layer uses the identity activation
`id`, `annTwoLayer1D` coincides with `NeuralNetwork.ANN.singleHiddenLayer1D`. -/
theorem annTwoLayer1D_eq_singleHiddenLayer1D {n : ℕ} (w b v : Fin n → ℝ) (β₁ : ℝ)
    (a : ℝ → ℝ) (S : ℝ) :
    annTwoLayer1D w b v β₁ (fun _ ↦ a) id S =
      (ANN.singleHiddenLayer1D w b v β₁).realize a (fun _ ↦ S) 0 := by
  rw [annTwoLayer1D_def, ANN.realize_singleHiddenLayer1D, id_eq]

/-- Logistic sigmoid formula (Eq. 13): $\mathrm{sigmoid}(x) = \frac{1}{1 + \exp(-x)}$. -/
theorem sigmoid_eq_paper (x : ℝ) :
    Real.sigmoid x = 1 / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def, one_div]

/-- Range bound (line 303): $\mathrm{sigmoid}(x) \in [0, 1]$ for all $x \in \mathbb{R}$. -/
theorem sigmoid_mem_Icc (x : ℝ) : Real.sigmoid x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sigmoid_nonneg x, (Real.sigmoid_lt_one x).le⟩

/-- Sigmoid derivative formula (Eq. 14):
$\mathrm{sigmoid}'(x) = \frac{\exp(-x)}{(1 + \exp(-x))^2}$. -/
theorem deriv_sigmoid_eq_paper (x : ℝ) :
    deriv Real.sigmoid x = Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by
  have hpos : 1 + Real.exp (-x) ≠ 0 := (add_pos one_pos (Real.exp_pos (-x))).ne'
  rw [Real.deriv_sigmoid_apply, Real.sigmoid_def]
  field_simp [hpos]
  ring

/-- `HasDerivAt` form of the logistic sigmoid derivative formula (Eq. 14). -/
theorem hasDerivAt_sigmoid_paper (x : ℝ) :
    HasDerivAt Real.sigmoid (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
  rw [← deriv_sigmoid_eq_paper]
  exact (Real.hasDerivAt_sigmoid x).differentiableAt.hasDerivAt

/-- Any sigmoid-hidden, linear-output `annTwoLayer1D` network is $C^k$-smooth for all
regularity orders $k : \mathrm{WithTop}\;\mathbb{N}^\infty$. -/
theorem annTwoLayer1D_sigmoid_contDiff {n : ℕ} (w b v : Fin n → ℝ) (β₁ : ℝ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (annTwoLayer1D w b v β₁ (fun _ ↦ Real.sigmoid) id) := by
  have heq : annTwoLayer1D w b v β₁ (fun _ ↦ Real.sigmoid) id =
      fun S : ℝ ↦ (ANN.singleHiddenLayer1D w b v β₁).realize Real.sigmoid (fun _ ↦ S) 0 :=
    funext (annTwoLayer1D_eq_singleHiddenLayer1D w b v β₁ Real.sigmoid)
  rw [heq]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((ANN.contDiff_realize_sigmoid _).comp
      (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- **1D Universal Approximation Theorem** (Section 3.2, Csáji 2001): every continuous
function $f : \mathbb{R} \to \mathbb{R}$ on a compact interval $[a, b]$ can be uniformly
approximated within any $\varepsilon > 0$ by a sigmoid-hidden, linear-output 2-layer ANN. -/
theorem exists_annTwoLayer1D_sigmoid_approx_Icc {a b ε : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ (n : ℕ) (w b₁ v : Fin n → ℝ) (β₁ : ℝ),
      ∀ S ∈ Icc a b,
        |annTwoLayer1D w b₁ v β₁ (fun _ ↦ Real.sigmoid) id S - f S| < ε := by
  obtain ⟨n, w, b₁, v, β₁, happrox⟩ := exists_singleHiddenLayer1D_sigmoid_approx_Icc hf hε
  refine ⟨n, w, b₁, v, β₁, fun S hS ↦ ?_⟩
  rw [annTwoLayer1D_eq_singleHiddenLayer1D]
  exact happrox S hS

end TwoLayerArchitecture

/-! ### Fine-Tuning Across Consecutive Time-Steps -/

section FineTuning

/-- Trainable parameter bundle for a 2-layer 1D neural network with $n$ hidden neurons. -/
@[ext]
structure TwoLayerANNParams (n : ℕ) where
  /-- Input-to-hidden weights $w_1, \dots, w_n$. -/
  inputWeight : Fin n → ℝ
  /-- Hidden-layer biases $b_1, \dots, b_n$. -/
  hiddenBias : Fin n → ℝ
  /-- Hidden-to-output weights $v_1, \dots, v_n$. -/
  outputWeight : Fin n → ℝ
  /-- Scalar output bias $\beta_1$. -/
  outputBias : ℝ

namespace TwoLayerANNParams

/-- Canonical `NeuralNetwork.ANN` associated with a `TwoLayerANNParams` configuration. -/
def toANN {n : ℕ} (p : TwoLayerANNParams n) : ANN :=
  ANN.singleHiddenLayer1D p.inputWeight p.hiddenBias p.outputWeight p.outputBias

/-- Definitional unfolding of `TwoLayerANNParams.toANN`. -/
theorem toANN_def {n : ℕ} (p : TwoLayerANNParams n) :
    p.toANN = ANN.singleHiddenLayer1D p.inputWeight p.hiddenBias p.outputWeight p.outputBias := rfl

/-- Realization of `TwoLayerANNParams` under hidden activations `φ` and output activation `ψ`. -/
def eval {n : ℕ} (p : TwoLayerANNParams n) (φ : Fin n → ℝ → ℝ) (ψ : ℝ → ℝ) (S : ℝ) : ℝ :=
  annTwoLayer1D p.inputWeight p.hiddenBias p.outputWeight p.outputBias φ ψ S

/-- Definitional unfolding of `TwoLayerANNParams.eval`. -/
theorem eval_def {n : ℕ} (p : TwoLayerANNParams n) (φ : Fin n → ℝ → ℝ) (ψ : ℝ → ℝ) (S : ℝ) :
    p.eval φ ψ S =
      annTwoLayer1D p.inputWeight p.hiddenBias p.outputWeight p.outputBias φ ψ S := rfl

/-- For sigmoid hidden activation and identity output activation, `p.eval` agrees with
`p.toANN.realize Real.sigmoid`. -/
theorem eval_sigmoid_id_eq {n : ℕ} (p : TwoLayerANNParams n) (S : ℝ) :
    p.eval (fun _ ↦ Real.sigmoid) id S =
      p.toANN.realize Real.sigmoid (fun _ ↦ S) ⟨0, by simp [toANN]⟩ :=
  annTwoLayer1D_eq_singleHiddenLayer1D
    p.inputWeight p.hiddenBias p.outputWeight p.outputBias Real.sigmoid S

end TwoLayerANNParams

/-- Warm-start fine-tuning trajectory across time-steps (Section 3.3, lines 319–321):
starting from `p₀`, each time-step $k + 1$ initializes optimization from the trained weights
`fineTuneTrajectory p₀ trainStep k` obtained at time-step $k$. -/
def fineTuneTrajectory {n : ℕ} (p₀ : TwoLayerANNParams n)
    (trainStep : ℕ → TwoLayerANNParams n → TwoLayerANNParams n) : ℕ → TwoLayerANNParams n
  | 0 => p₀
  | k + 1 => trainStep k (fineTuneTrajectory p₀ trainStep k)

/-- Step recurrence for `fineTuneTrajectory`. -/
@[simp]
theorem fineTuneTrajectory_succ {n : ℕ} (p₀ : TwoLayerANNParams n)
    (trainStep : ℕ → TwoLayerANNParams n → TwoLayerANNParams n) (k : ℕ) :
    fineTuneTrajectory p₀ trainStep (k + 1) =
      trainStep k (fineTuneTrajectory p₀ trainStep k) := rfl

/-- When adjacent time-steps share the same steady solution (zero parameter update
`trainStep k p = p`), warm-start fine-tuning preserves the network realization immediately without
retraining from scratch. -/
theorem eval_fineTuneTrajectory_of_fixed {n : ℕ} (p₀ : TwoLayerANNParams n)
    (trainStep : ℕ → TwoLayerANNParams n → TwoLayerANNParams n) (k : ℕ)
    (hfix : trainStep k (fineTuneTrajectory p₀ trainStep k) =
      fineTuneTrajectory p₀ trainStep k)
    (φ : Fin n → ℝ → ℝ) (ψ : ℝ → ℝ) (S : ℝ) :
    (fineTuneTrajectory p₀ trainStep (k + 1)).eval φ ψ S =
      (fineTuneTrajectory p₀ trainStep k).eval φ ψ S := by
  rw [fineTuneTrajectory_succ, hfix]

/-- Concrete 20-hidden-neuron parameter configuration matching Section 4 (line 469, initial weights
in $[-0.01, 0.01]$). -/
noncomputable def example2LayerParams20 : TwoLayerANNParams 20 where
  inputWeight := fun i ↦ ((i : ℝ) - 9.5) / 1000
  hiddenBias := fun _ ↦ 0
  outputWeight := fun i ↦ ((i : ℝ) - 9.5) / 1000
  outputBias := 0

end FineTuning

/-! ### Algebraic Domain Mapping on $[0, \infty) \to [0, 1)$ -/

section DomainMapping

/-- Forward algebraic domain mapping (Section 3.4, line 328):
$x(S) = \frac{2}{\pi} \arctan\!\left(\frac{S}{L}\right)$, mapping $[0, \infty)$ onto $[0, 1)$. -/
noncomputable def domainMapForward (L S : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan (S / L)

/-- Definitional unfolding of `domainMapForward`. -/
theorem domainMapForward_def (L S : ℝ) :
    domainMapForward L S = (2 / Real.pi) * Real.arctan (S / L) := rfl

/-- Characteristic length scale (Section 3.4, line 331):
$L = \frac{K}{\tan(\frac{\pi}{2} l)}$, chosen so that the strike $K$ maps to $l \in (0, 1)$
(e.g. $l = 0.6$). -/
noncomputable def characteristicLength (K l : ℝ) : ℝ :=
  K / Real.tan (Real.pi / 2 * l)

/-- Definitional unfolding of `characteristicLength`. -/
theorem characteristicLength_def (K l : ℝ) :
    characteristicLength K l = K / Real.tan (Real.pi / 2 * l) := rfl

/-- For strike $K > 0$ and target mapped coordinate $l \in (0, 1)$, `characteristicLength K l` is
strictly positive. -/
theorem characteristicLength_pos {K l : ℝ} (hK : 0 < K) (hl0 : 0 < l) (hl1 : l < 1) :
    0 < characteristicLength K l := by
  rw [characteristicLength_def]
  have harg0 : 0 < Real.pi / 2 * l := mul_pos (half_pos Real.pi_pos) hl0
  have harg1 : Real.pi / 2 * l < Real.pi / 2 := by nlinarith [Real.pi_pos]
  exact div_pos hK (Real.tan_pos_of_pos_of_lt_pi_div_two harg0 harg1)

/-- Strike alignment property (Section 3.4, lines 330–331): with
$L = \mathrm{characteristicLength}\;K\;l$, the strike price $S = K$ maps to $x(K) = l$. -/
theorem domainMapForward_characteristicLength {K l : ℝ} (hK : 0 < K) (hl0 : 0 < l) (hl1 : l < 1) :
    domainMapForward (characteristicLength K l) K = l := by
  rw [domainMapForward_def, characteristicLength_def]
  have harg0 : 0 < Real.pi / 2 * l := mul_pos (half_pos Real.pi_pos) hl0
  have harg1 : Real.pi / 2 * l < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have htan : Real.tan (Real.pi / 2 * l) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two harg0 harg1).ne'
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hK.ne',
    Real.arctan_tan (by linarith) harg1]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- `domainMapForward` maps zero spot $S = 0$ to $0$. -/
@[simp]
theorem domainMapForward_zero (L : ℝ) : domainMapForward L 0 = 0 := by
  simp [domainMapForward_def]

/-- For $L > 0$ and $S \ge 0$, `domainMapForward L S` lies in $[0, 1)$. -/
theorem domainMapForward_mem_Ico {L S : ℝ} (hL : 0 < L) (hS : 0 ≤ S) :
    domainMapForward L S ∈ Ico (0 : ℝ) 1 := by
  rw [domainMapForward_def]
  have h0 : 0 ≤ Real.arctan (S / L) := Real.arctan_nonneg.mpr (div_nonneg hS hL.le)
  have h1 : Real.arctan (S / L) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨mul_nonneg (by positivity) h0, ?_⟩
  calc (2 / Real.pi) * Real.arctan (S / L)
      < (2 / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = 1 := by field_simp [hpi.ne']

/-- For $L > 0$ and $S > 0$, `domainMapForward L S` lies in $(0, 1)$. -/
theorem domainMapForward_mem_Ioo {L S : ℝ} (hL : 0 < L) (hS : 0 < S) :
    domainMapForward L S ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, (domainMapForward_mem_Ico hL hS.le).2⟩
  rw [domainMapForward_def]
  exact mul_pos (by positivity) (Real.arctan_pos.mpr (div_pos hS hL))

/-- Far-field limit: as $S \to \infty$ ($L > 0$), `domainMapForward L S` tends to $1$. -/
theorem tendsto_domainMapForward_atTop {L : ℝ} (hL : 0 < L) :
    Tendsto (domainMapForward L) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun S : ℝ ↦ S / L) atTop atTop := tendsto_id.atTop_div_const hL
  have harctan : Tendsto (fun S : ℝ ↦ Real.arctan (S / L)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  have hmul := harctan.const_mul (2 / Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi]
  rw [h1] at hmul
  exact hmul

/-- Inverse algebraic domain mapping (Section 3.4, line 336):
$S(x) = L \tan\!\left(\frac{\pi}{2} x\right)$, mapping $[0, 1)$ back onto $[0, \infty)$. -/
noncomputable def domainMapInverse (L x : ℝ) : ℝ :=
  L * Real.tan (Real.pi / 2 * x)

/-- Definitional unfolding of `domainMapInverse`. -/
theorem domainMapInverse_def (L x : ℝ) :
    domainMapInverse L x = L * Real.tan (Real.pi / 2 * x) := rfl

/-- `domainMapInverse` maps $x = 0$ to $0$. -/
@[simp]
theorem domainMapInverse_zero (L : ℝ) : domainMapInverse L 0 = 0 := by
  simp [domainMapInverse_def]

/-- For $L > 0$ and $x \in [0, 1)$, `domainMapInverse L x` is nonnegative. -/
theorem domainMapInverse_nonneg {L x : ℝ} (hL : 0 < L) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ domainMapInverse L x := by
  rw [domainMapInverse_def]
  exact mul_nonneg hL.le (Real.tan_nonneg_of_nonneg_of_le_pi_div_two
    (by positivity) (by nlinarith [Real.pi_pos]))

/-- For $L > 0$ and $x \in (0, 1)$, `domainMapInverse L x` is strictly positive. -/
theorem domainMapInverse_pos {L x : ℝ} (hL : 0 < L) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < domainMapInverse L x := by
  rw [domainMapInverse_def]
  exact mul_pos hL (Real.tan_pos_of_pos_of_lt_pi_div_two
    (mul_pos (half_pos Real.pi_pos) hx0) (by nlinarith [Real.pi_pos]))

/-- Left-inverse identity: for $L > 0$ and all $S \in \mathbb{R}$,
$\mathrm{domainMapInverse}\;L\;(\mathrm{domainMapForward}\;L\;S) = S$. -/
theorem domainMapInverse_domainMapForward {L : ℝ} (hL : 0 < L) (S : ℝ) :
    domainMapInverse L (domainMapForward L S) = S := by
  rw [domainMapInverse_def, domainMapForward_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have harg : Real.pi / 2 * ((2 / Real.pi) * Real.arctan (S / L)) = Real.arctan (S / L) := by
    field_simp [hpi]
  rw [harg, Real.tan_arctan, mul_div_cancel₀ _ hL.ne']

/-- Right-inverse identity: for $L > 0$ and $x \in (-1, 1)$ (in particular $x \in [0, 1)$),
$\mathrm{domainMapForward}\;L\;(\mathrm{domainMapInverse}\;L\;x) = x$. -/
theorem domainMapForward_domainMapInverse {L x : ℝ} (hL : 0 < L) (hx0 : -1 < x) (hx1 : x < 1) :
    domainMapForward L (domainMapInverse L x) = x := by
  rw [domainMapForward_def, domainMapInverse_def, mul_div_cancel_left₀ _ hL.ne']
  have h0 : -(Real.pi / 2) < Real.pi / 2 * x := by nlinarith [Real.pi_pos]
  have h1 : Real.pi / 2 * x < Real.pi / 2 := by nlinarith [Real.pi_pos]
  rw [Real.arctan_tan h0 h1]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- Jacobian scale factor $\varUpsilon$ of the domain mapping (Section 3.4, line 339):
$\varUpsilon \triangleq \frac{\partial S}{\partial x} = \frac{L \pi}{2 \cos^2(\frac{\pi}{2} x)}$. -/
noncomputable def mappingScaleFactor (L x : ℝ) : ℝ :=
  L * Real.pi / (2 * Real.cos (Real.pi / 2 * x) ^ 2)

/-- Definitional unfolding of `mappingScaleFactor`. -/
theorem mappingScaleFactor_def (L x : ℝ) :
    mappingScaleFactor L x = L * Real.pi / (2 * Real.cos (Real.pi / 2 * x) ^ 2) := rfl

/-- Curvature factor $\varTheta$ of the domain mapping (Section 3.4, line 339):
$\varTheta \triangleq \frac{\partial \varUpsilon^{-1}}{\partial x} =
-\frac{2 \cos(\frac{\pi}{2} x) \sin(\frac{\pi}{2} x)}{L}$. -/
noncomputable def mappingCurvatureFactor (L x : ℝ) : ℝ :=
  -(2 * Real.cos (Real.pi / 2 * x) * Real.sin (Real.pi / 2 * x)) / L

/-- Definitional unfolding of `mappingCurvatureFactor`. -/
theorem mappingCurvatureFactor_def (L x : ℝ) :
    mappingCurvatureFactor L x =
      -(2 * Real.cos (Real.pi / 2 * x) * Real.sin (Real.pi / 2 * x)) / L := rfl

/-- For $L > 0$ and $x \in (-1, 1)$, `mappingScaleFactor L x` is strictly positive. -/
theorem mappingScaleFactor_pos {L x : ℝ} (hL : 0 < L) (hx0 : -1 < x) (hx1 : x < 1) :
    0 < mappingScaleFactor L x := by
  rw [mappingScaleFactor_def]
  have hcos : 0 < Real.cos (Real.pi / 2 * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  exact div_pos (mul_pos hL Real.pi_pos) (by positivity)

/-- Algebraic expression of $\varUpsilon$ in terms of the original spot variable $S$:
$\varUpsilon(L, x(S)) = \frac{L \pi}{2}\left(1 + \left(\frac{S}{L}\right)^2\right)$. -/
theorem mappingScaleFactor_domainMapForward (L S : ℝ) :
    mappingScaleFactor L (domainMapForward L S) = (L * Real.pi / 2) * (1 + (S / L) ^ 2) := by
  rw [mappingScaleFactor_def, domainMapForward_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have harg : Real.pi / 2 * ((2 / Real.pi) * Real.arctan (S / L)) = Real.arctan (S / L) := by
    field_simp [hpi]
  rw [harg, Real.cos_arctan, one_div, inv_pow, Real.sq_sqrt (by positivity)]
  have hpos : 1 + (S / L) ^ 2 ≠ 0 := by positivity
  field_simp [hpos]

/-- Derivative of the inverse domain map $S(x)$ (line 339):
$\frac{\partial S}{\partial x}(x) = \varUpsilon(L, x)$ for $x \in (-1, 1)$. -/
theorem hasDerivAt_domainMapInverse (L : ℝ) {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt (domainMapInverse L) (mappingScaleFactor L x) x := by
  have hcos : Real.cos (Real.pi / 2 * x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi / 2 * y) (Real.pi / 2) x := by
    simpa using (hasDerivAt_id' x).const_mul (Real.pi / 2)
  have htan := (Real.hasDerivAt_tan hcos).comp x hlin
  convert htan.const_mul L using 1
  · ext y; rfl
  · rw [mappingScaleFactor_def]
    ring

/-- Derivative of the reciprocal scale factor $(\varUpsilon(L, x))^{-1}$ (line 339):
$\frac{\partial (\varUpsilon^{-1})}{\partial x}(x) = \varTheta(L, x)$ for $L \neq 0$. -/
theorem hasDerivAt_inv_mappingScaleFactor {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ (mappingScaleFactor L y)⁻¹) (mappingCurvatureFactor L x) x := by
  have hrew : (fun y ↦ (mappingScaleFactor L y)⁻¹) =
      fun y ↦ (2 / (L * Real.pi)) * Real.cos (Real.pi / 2 * y) ^ 2 := by
    ext y
    rw [mappingScaleFactor_def]
    simp only [inv_div]
    ring
  rw [hrew]
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi / 2 * y) (Real.pi / 2) x := by
    simpa using (hasDerivAt_id' x).const_mul (Real.pi / 2)
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi / 2 * y))
      (-Real.sin (Real.pi / 2 * x) * (Real.pi / 2)) x :=
    (Real.hasDerivAt_cos (Real.pi / 2 * x)).comp x hlin
  have hsq := (hcos.pow 2).const_mul (2 / (L * Real.pi))
  convert hsq using 1
  rw [mappingCurvatureFactor_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hL, hpi]
  ring

/-- Derivative of the forward domain map $x(S)$ (lines 339, 346):
$\frac{\partial x}{\partial S}(S) = \frac{1}{\varUpsilon(L, x(S))}$ for $L > 0$. -/
theorem hasDerivAt_domainMapForward {L : ℝ} (hL : 0 < L) (S : ℝ) :
    HasDerivAt (domainMapForward L) (mappingScaleFactor L (domainMapForward L S))⁻¹ S := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / L) (1 / L) S := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' S).mul_const L⁻¹
  have harctan := (Real.hasDerivAt_arctan (S / L)).comp S hlin
  convert harctan.const_mul (2 / Real.pi) using 1
  · ext y; rfl
  · rw [mappingScaleFactor_domainMapForward]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hpos : 1 + (S / L) ^ 2 ≠ 0 := by positivity
    field_simp [hL.ne', hpi, hpos]

/-- First-order spatial chain rule for the domain mapping (Section 3.4, line 346):
if $U(S, t) = \tilde{U}(x(S), t)$ with $L > 0$, then
$\frac{\partial U}{\partial S}(S, t) = \frac{1}{\varUpsilon(L, x(S))}
\frac{\partial \tilde{U}}{\partial x}(x(S), t)$. -/
theorem deriv_comp_domainMapForward {L : ℝ} (hL : 0 < L) (Utilde : ℝ → ℝ → ℝ) {S t : ℝ}
    (hU : DifferentiableAt ℝ (fun x ↦ Utilde x t) (domainMapForward L S)) :
    deriv (fun s ↦ Utilde (domainMapForward L s) t) S =
      (1 / mappingScaleFactor L (domainMapForward L S)) *
        deriv (fun x ↦ Utilde x t) (domainMapForward L S) := by
  have hcomp : HasDerivAt (fun s ↦ Utilde (domainMapForward L s) t)
      (deriv (fun x ↦ Utilde x t) (domainMapForward L S) *
        (mappingScaleFactor L (domainMapForward L S))⁻¹) S :=
    hU.hasDerivAt.comp S (hasDerivAt_domainMapForward hL S)
  rw [hcomp.deriv]
  ring

/-- Second-order spatial chain rule for the domain mapping (Eq. 15, line 352):
if $U(S, t) = \tilde{U}(x(S), t)$ with $L > 0$, then
$\frac{\partial^2 U}{\partial S^2}(S, t) =
\frac{1}{\varUpsilon(L, x(S))^2} \frac{\partial^2 \tilde{U}}{\partial x^2}(x(S), t) +
\frac{\varTheta(L, x(S))}{\varUpsilon(L, x(S))} \frac{\partial \tilde{U}}{\partial x}(x(S), t)$. -/
theorem deriv_deriv_comp_domainMapForward {L : ℝ} (hL : 0 < L) (Utilde : ℝ → ℝ → ℝ) {S t : ℝ}
    (hU : ∀ᶠ x in 𝓝 (domainMapForward L S), DifferentiableAt ℝ (fun y ↦ Utilde y t) x)
    (hU' : DifferentiableAt ℝ (deriv (fun y ↦ Utilde y t)) (domainMapForward L S)) :
    deriv (deriv (fun s ↦ Utilde (domainMapForward L s) t)) S =
      (1 / mappingScaleFactor L (domainMapForward L S) ^ 2) *
          deriv (deriv (fun y ↦ Utilde y t)) (domainMapForward L S) +
        (mappingCurvatureFactor L (domainMapForward L S) /
          mappingScaleFactor L (domainMapForward L S)) *
          deriv (fun y ↦ Utilde y t) (domainMapForward L S) := by
  have hcont : ContinuousAt (domainMapForward L) S :=
    (hasDerivAt_domainMapForward hL S).continuousAt
  have hev : deriv (fun s ↦ Utilde (domainMapForward L s) t) =ᶠ[𝓝 S]
      fun s ↦ (mappingScaleFactor L (domainMapForward L s))⁻¹ *
        deriv (fun y ↦ Utilde y t) (domainMapForward L s) := by
    filter_upwards [hcont.preimage_mem_nhds hU] with s hs
    have h1 := deriv_comp_domainMapForward hL Utilde hs
    simpa [one_div] using h1
  have hf1 : HasDerivAt (fun s ↦ (mappingScaleFactor L (domainMapForward L s))⁻¹)
      (mappingCurvatureFactor L (domainMapForward L S) *
        (mappingScaleFactor L (domainMapForward L S))⁻¹) S :=
    (hasDerivAt_inv_mappingScaleFactor hL.ne' (domainMapForward L S)).comp S
      (hasDerivAt_domainMapForward hL S)
  have hf2 : HasDerivAt (fun s ↦ deriv (fun y ↦ Utilde y t) (domainMapForward L s))
      (deriv (deriv (fun y ↦ Utilde y t)) (domainMapForward L S) *
        (mappingScaleFactor L (domainMapForward L S))⁻¹) S :=
    hU'.hasDerivAt.comp S (hasDerivAt_domainMapForward hL S)
  have hprod := hf1.fun_mul hf2
  rw [hev.deriv_eq, hprod.deriv]
  ring

/-- Mapped ordinary backward Black–Scholes differential operator on $[0, 1) \times \mathbb{R}$
obtained by substituting $S = \mathrm{domainMapInverse}\;L\;x$ and
Eq. (15) into Eq. (2) (line 355). -/
noncomputable def mappedBlackScholesOperator (σ r L : ℝ)
    (Utilde : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -deriv (fun τ ↦ Utilde x τ) t -
    (σ ^ 2 / 2) * domainMapInverse L x ^ 2 *
      ((1 / mappingScaleFactor L x ^ 2) * deriv (deriv (fun y ↦ Utilde y t)) x +
        (mappingCurvatureFactor L x / mappingScaleFactor L x) *
          deriv (fun y ↦ Utilde y t) x) -
    r * domainMapInverse L x *
      ((1 / mappingScaleFactor L x) * deriv (fun y ↦ Utilde y t) x) +
    r * Utilde x t

/-- Definitional unfolding of `mappedBlackScholesOperator`. -/
theorem mappedBlackScholesOperator_def (σ r L : ℝ) (Utilde : ℝ → ℝ → ℝ) (x t : ℝ) :
    mappedBlackScholesOperator σ r L Utilde x t =
      -deriv (fun τ ↦ Utilde x τ) t -
        (σ ^ 2 / 2) * domainMapInverse L x ^ 2 *
          ((1 / mappingScaleFactor L x ^ 2) * deriv (deriv (fun y ↦ Utilde y t)) x +
            (mappingCurvatureFactor L x / mappingScaleFactor L x) *
              deriv (fun y ↦ Utilde y t) x) -
        r * domainMapInverse L x *
          ((1 / mappingScaleFactor L x) * deriv (fun y ↦ Utilde y t) x) +
        r * Utilde x t := rfl

/-- Exact equivalence between the original ordinary Black–Scholes operator on $(0, \infty)$ and
`mappedBlackScholesOperator` on $(0, 1)$ under $U(S, t) = \tilde{U}(x(S), t)$. -/
theorem blackScholesOperator_comp_domainMapForward_eq {L : ℝ} (hL : 0 < L) (σ r : ℝ)
    (Utilde : ℝ → ℝ → ℝ) {S t : ℝ}
    (hU : ∀ᶠ x in 𝓝 (domainMapForward L S), DifferentiableAt ℝ (fun y ↦ Utilde y t) x)
    (hU' : DifferentiableAt ℝ (deriv (fun y ↦ Utilde y t)) (domainMapForward L S)) :
    blackScholesOperator σ r (fun s τ ↦ Utilde (domainMapForward L s) τ) S t =
      mappedBlackScholesOperator σ r L Utilde (domainMapForward L S) t := by
  rw [blackScholesOperator_def, mappedBlackScholesOperator_def,
    domainMapInverse_domainMapForward hL S,
    deriv_comp_domainMapForward hL Utilde hU.self_of_nhds,
    deriv_deriv_comp_domainMapForward hL Utilde hU hU']

/-- Mapped time-fractional Black–Scholes differential operator on $[0, 1) \times \mathbb{R}$
obtained by substituting $S = \mathrm{domainMapInverse}\;L\;x$ and
Eq. (15) into Eq. (3) (line 355). -/
noncomputable def mappedFractionalBlackScholesOperator (α : ℝ)
    (γ₁ γ₂ γ₃ f : ℝ → ℝ → ℝ) (L : ℝ) (Utilde : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -caputoDeriv α 0 (fun τ ↦ Utilde x τ) t +
    γ₁ (domainMapInverse L x) t *
      ((1 / mappingScaleFactor L x ^ 2) * deriv (deriv (fun y ↦ Utilde y t)) x +
        (mappingCurvatureFactor L x / mappingScaleFactor L x) *
          deriv (fun y ↦ Utilde y t) x) +
    γ₂ (domainMapInverse L x) t *
      ((1 / mappingScaleFactor L x) * deriv (fun y ↦ Utilde y t) x) +
    γ₃ (domainMapInverse L x) t * Utilde x t +
    f (domainMapInverse L x) t

/-- Definitional unfolding of `mappedFractionalBlackScholesOperator`. -/
theorem mappedFractionalBlackScholesOperator_def (α : ℝ)
    (γ₁ γ₂ γ₃ f : ℝ → ℝ → ℝ) (L : ℝ) (Utilde : ℝ → ℝ → ℝ) (x t : ℝ) :
    mappedFractionalBlackScholesOperator α γ₁ γ₂ γ₃ f L Utilde x t =
      -caputoDeriv α 0 (fun τ ↦ Utilde x τ) t +
        γ₁ (domainMapInverse L x) t *
          ((1 / mappingScaleFactor L x ^ 2) * deriv (deriv (fun y ↦ Utilde y t)) x +
            (mappingCurvatureFactor L x / mappingScaleFactor L x) *
              deriv (fun y ↦ Utilde y t) x) +
        γ₂ (domainMapInverse L x) t *
          ((1 / mappingScaleFactor L x) * deriv (fun y ↦ Utilde y t) x) +
        γ₃ (domainMapInverse L x) t * Utilde x t +
        f (domainMapInverse L x) t := rfl

/-- Exact equivalence between the original time-fractional Black–Scholes operator on
$(0, \infty)$ and `mappedFractionalBlackScholesOperator` on $(0, 1)$ under
$U(S, t) = \tilde{U}(x(S), t)$. -/
theorem fractionalBlackScholesOperator_comp_domainMapForward_eq {L : ℝ} (hL : 0 < L) (α : ℝ)
    (γ₁ γ₂ γ₃ f : ℝ → ℝ → ℝ) (Utilde : ℝ → ℝ → ℝ) {S t : ℝ}
    (hU : ∀ᶠ x in 𝓝 (domainMapForward L S), DifferentiableAt ℝ (fun y ↦ Utilde y t) x)
    (hU' : DifferentiableAt ℝ (deriv (fun y ↦ Utilde y t)) (domainMapForward L S)) :
    fractionalBlackScholesOperator α γ₁ γ₂ γ₃ f
        (fun s τ ↦ Utilde (domainMapForward L s) τ) S t =
      mappedFractionalBlackScholesOperator α γ₁ γ₂ γ₃ f L Utilde (domainMapForward L S) t := by
  rw [fractionalBlackScholesOperator_def, mappedFractionalBlackScholesOperator_def,
    domainMapInverse_domainMapForward hL S,
    deriv_comp_domainMapForward hL Utilde hU.self_of_nhds,
    deriv_deriv_comp_domainMapForward hL Utilde hU hU']

end DomainMapping

end Papers.arxiv_2105_11240
