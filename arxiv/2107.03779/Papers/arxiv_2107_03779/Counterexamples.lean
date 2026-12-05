module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vyacheslav Kungurtsev and Vladimir Shikhman, "Regularized quasi-monotone method for stochastic
optimization", arXiv:2107.03779 (v1), https://arxiv.org/abs/2107.03779. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_03779.Corollaries

import PaperLib.Optimization.FirstOrder.BregmanProximal

/-!
# Counterexamples for the First-Moment Typo in Equation `(11)`

This module constructs machine-checked counterexamples demonstrating why Corollary 1
(`\label{cor:conv1}`, eq. `\label{eq:cvg-f-c1}`) and Corollary 2 (`\label{cor:conv2}`,
eq. `\label{eq:cvg-f-c2}`) of Kungurtsev and Shikhman (`arXiv:2107.03779v1`, Section 3) fail under
the literal displayed first-moment inequality $\mathbb{E}[\|w(x, \xi)\|_*] \le G$ in equation
`\label{eq:lip-sg}` (line 434 of `rqm1.tex`), where the surrounding prose specifies uniformly
bounded **second** moments $\mathbb{E}[\|w(x, \xi)\|_*^2] \le G^2$:

1. **Counterexample to literal Corollary 1 (`cor1_firstMoment_counterexample`)**: on
   `EuclideanSpace ℝ (Fin 2)` with $\Xi = \mathrm{Fin}\,3$, $R = 1000$, sample loss
   $f(x, \xi) = \zeta(\xi) x_0$ where $\zeta$ takes values $\pm 1000$ with probability $1/2000$
   each and $0$ with probability $999/1000$, quadratic regularizer $g(x) = \frac{1}{2}\|x\|_2^2$
   ($\sigma = 0$), prox-function $\Psi(x) = \frac{1}{2}\|x\|_2^2$ ($\beta = 1$), $a_k = 1$, and
   $\gamma_k = \sqrt{k + 1}$, all standing assumptions of Section 2 hold together with the
   first-moment bound $\forall x, \mathbb{E}[\|w(x, \xi)\|_*] \le 1$, yet at $k = 1$,
   $$\mathbb{E}[F(x_1)] - F(x_*) = \frac{125}{(2 + \sqrt{2})^2} > 7 > \frac{1}{\sqrt{2}}
     = \left(\Psi(x_*) + \frac{1^2}{\beta}\right)\frac{1}{\sqrt{1 + 1}}.$$
2. **Counterexample to literal Corollary 2 (`cor2_firstMoment_counterexample`)**: with the same
   objective and sample distribution, $\sigma = 1 > 0$, $a_k = 1$, and $\gamma_k = \ln(2k + 3)$,
   all standing assumptions of Section 2 and Corollary 2 hold together with
   $\forall x, \mathbb{E}[\|w(x, \xi)\|_*] \le 1$, yet at $k = 1$,
   $$\mathbb{E}[F(x_1)] - F(x_*) = \frac{125}{(2 + \ln 5)^2} > 7 > \frac{\ln 5}{2}
     = \left(\Psi(x_*) + \frac{1^2}{\sigma}\right)\frac{\ln(2 \cdot 1 + 3)}{1 + 1}.$$

## Main declarations

* `Papers.arxiv_2107_03779.ceSampleMeasure`, `Papers.arxiv_2107_03779.cePathMeasure`,
  `Papers.arxiv_2107_03779.ceSampleCoeff`, `Papers.arxiv_2107_03779.ceSampleLoss`,
  `Papers.arxiv_2107_03779.ceSubgrad`: heavy-tailed discrete sample distribution and linear
  stochastic loss on `EuclideanSpace ℝ (Fin 2)` with unit first moment and second moment $1000$.
* `Papers.arxiv_2107_03779.ceProblem1`, `Papers.arxiv_2107_03779.ceRun1`,
  `Papers.arxiv_2107_03779.cor1_firstMoment_counterexample`: counterexample disproving
  `\label{eq:cvg-f-c1}` under the first-moment bound $\mathbb{E}[\|w(x, \xi)\|_*] \le 1$.
* `Papers.arxiv_2107_03779.ceProblem2`, `Papers.arxiv_2107_03779.ceRun2`,
  `Papers.arxiv_2107_03779.cor2_firstMoment_counterexample`: counterexample disproving
  `\label{eq:cvg-f-c2}` under the first-moment bound $\mathbb{E}[\|w(x, \xi)\|_*] \le 1$ with
  $\sigma = 1 > 0$.

## Source correspondence

Corresponds to `rqm1.tex` (`arXiv:2107.03779v1`, Section 3):
* Equation `\label{eq:lip-sg}` (line 434) and Corollary 1 (`\label{cor:conv1}`,
  eq. `\label{eq:cvg-f-c1}`, lines 437–461): `ceSampleMeasure`, `ceSampleCoeff`, `ceSampleLoss`,
  `ceSubgrad`, `ceProblem1`, `ceRun1`, `cor1_firstMoment_counterexample`.
* Equation `\label{eq:lip-sg}` (line 434) and Corollary 2 (`\label{cor:conv2}`,
  eq. `\label{eq:cvg-f-c2}`, lines 481–505): `ceProblem2`, `ceRun2`,
  `cor2_firstMoment_counterexample`.

## Formalization Notes

Documents the machine-checked disproofs recorded in `README.md#formalization-notes` Section 1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

namespace Papers.arxiv_2107_03779

section Counterexamples

/-- Probability weight on `Fin 3` assigning `1 / 2000` to `0`, `1 / 2000` to `1`, and
`999 / 1000` to `2`. -/
def ceWeight (z : Fin 3) : ℝ :=
  match z with
  | 0 => 1 / 2000
  | 1 => 1 / 2000
  | 2 => 999 / 1000

/-- Definitional unfolding of `Papers.arxiv_2107_03779.ceWeight`. -/
theorem ceWeight_def (z : Fin 3) :
    ceWeight z = match z with | 0 => 1 / 2000 | 1 => 1 / 2000 | 2 => 999 / 1000 := rfl

private lemma ceWeight_nonneg (z : Fin 3) : 0 ≤ ceWeight z := by
  fin_cases z <;> norm_num [ceWeight_def]

/-- Heavy-tailed three-point probability measure on `Fin 3` with masses
`(1 / 2000, 1 / 2000, 999 / 1000)`. -/
def ceSampleMeasure : Measure (Fin 3) :=
  Measure.sum fun z : Fin 3 ↦ ENNReal.ofReal (ceWeight z) • Measure.dirac z

/-- Probability-measure instance for `ceSampleMeasure`. -/
instance instIsProbabilityMeasureCeSample : IsProbabilityMeasure ceSampleMeasure where
  measure_univ := by
    rw [ceSampleMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one,
      tsum_fintype, Fin.sum_univ_three, ceWeight_def]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Explicit expectation formula for `ceSampleMeasure`. -/
theorem integral_ceSampleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Fin 3 → E) :
    ∫ z, φ z ∂ceSampleMeasure =
      (1 / 2000 : ℝ) • φ 0 + (1 / 2000 : ℝ) • φ 1 + (999 / 1000 : ℝ) • φ 2 := by
  have hint : Integrable φ (Measure.sum fun z : Fin 3 ↦
      ENNReal.ofReal (ceWeight z) • Measure.dirac z) := by
    change Integrable φ ceSampleMeasure
    exact Integrable.of_finite
  rw [ceSampleMeasure, integral_sum_measure hint, tsum_fintype, Fin.sum_univ_three]
  simp only [integral_smul_measure, integral_dirac, ceWeight_def,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2000),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 999 / 1000)]

/-- Random multiplier $\zeta(\xi) \in \{1000, -1000, 0\}$ on `Fin 3`. -/
def ceSampleCoeff (z : Fin 3) : ℝ :=
  match z with
  | 0 => 1000
  | 1 => -1000
  | 2 => 0

/-- Definitional unfolding of `Papers.arxiv_2107_03779.ceSampleCoeff`. -/
theorem ceSampleCoeff_def (z : Fin 3) :
    ceSampleCoeff z = match z with | 0 => 1000 | 1 => -1000 | 2 => 0 := rfl

/-- Linear stochastic loss $f(x, \xi) = \zeta(\xi) x_0$ on `EuclideanSpace ℝ (Fin 2)`. -/
def ceSampleLoss (x : EuclideanSpace ℝ (Fin 2)) (z : Fin 3) : ℝ :=
  ceSampleCoeff z * x.ofLp 0

/-- Definitional unfolding of `Papers.arxiv_2107_03779.ceSampleLoss`. -/
theorem ceSampleLoss_def (x : EuclideanSpace ℝ (Fin 2)) (z : Fin 3) :
    ceSampleLoss x z = ceSampleCoeff z * x.ofLp 0 := rfl

/-- Stochastic gradient $w(x, \xi) = (\zeta(\xi), 0)$ of `ceSampleLoss`. -/
def ceSubgrad (_x : EuclideanSpace ℝ (Fin 2)) (z : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then ceSampleCoeff z else 0)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.ceSubgrad`. -/
theorem ceSubgrad_def (x : EuclideanSpace ℝ (Fin 2)) (z : Fin 3) :
    ceSubgrad x z = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then ceSampleCoeff z else 0) := rfl

/-- Euclidean norm identity `‖ceSubgrad x z‖ = |ceSampleCoeff z|`. -/
theorem norm_ceSubgrad (x : EuclideanSpace ℝ (Fin 2)) (z : Fin 3) :
    ‖ceSubgrad x z‖ = |ceSampleCoeff z| := by
  have hsq : ‖ceSubgrad x z‖ ^ 2 = |ceSampleCoeff z| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [ceSubgrad_def]
  nlinarith [norm_nonneg (ceSubgrad x z), abs_nonneg (ceSampleCoeff z)]

/-- Unit first-moment bound `∫ z, ‖ceSubgrad x z‖ ∂ceSampleMeasure ≤ 1` for all `x`. -/
theorem ceSubgrad_firstMoment_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, ‖ceSubgrad x z‖ ∂ceSampleMeasure ≤ 1 := by
  simp only [norm_ceSubgrad]
  rw [integral_ceSampleMeasure]
  simp only [ceSampleCoeff_def, smul_eq_mul]
  norm_num

/-- Exact second moment `∫ z, ‖ceSubgrad x z‖ ^ 2 ∂ceSampleMeasure = 1000` for all `x`. -/
theorem ceSubgrad_secondMoment_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, ‖ceSubgrad x z‖ ^ 2 ∂ceSampleMeasure = 1000 := by
  simp only [norm_ceSubgrad]
  rw [integral_ceSampleMeasure]
  simp only [ceSampleCoeff_def, smul_eq_mul]
  norm_num

/-- Global convexity of `fun x ↦ ceSampleLoss x z` on `Set.univ` for each `z : Fin 3`. -/
theorem ceSampleLoss_convex (z : Fin 3) :
    ConvexOn ℝ Set.univ (fun x ↦ ceSampleLoss x z) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
  simp only [ceSampleLoss_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring_nf
  exact le_rfl

private lemma meanLoss_ceSampleLoss (x : EuclideanSpace ℝ (Fin 2)) :
    meanLoss ceSampleMeasure ceSampleLoss x = 0 := by
  rw [meanLoss_def, integral_ceSampleMeasure]
  simp only [ceSampleLoss_def, ceSampleCoeff_def, smul_eq_mul]
  ring

/-- Zero mean of `ceSubgrad x` under `ceSampleMeasure`. -/
theorem integral_ceSubgrad (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, ceSubgrad x z ∂ceSampleMeasure = 0 := by
  rw [integral_ceSampleMeasure]
  ext i
  fin_cases i <;> simp [ceSubgrad_def, ceSampleCoeff_def]

private lemma quad_argmin_eq_neg_smul {A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ)
    {s y : EuclideanSpace ℝ (Fin 2)}
    (hy : IsMinOn (proxObjective (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) A γ s) Set.univ y) :
    y = -(1 / (A + γ)) • s := by
  set c : ℝ := A + γ
  have hc : 0 < c := add_pos_of_nonneg_of_pos hA hγ
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      proxObjective (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) A γ s x =
        (c / 2) * ‖x + (1 / c) • s‖ ^ 2 - (1 / (2 * c)) * ‖s‖ ^ 2 := fun x ↦ by
    rw [proxObjective_def]
    have hnorm : ‖x + (1 / c) • s‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * (1 / c) * ⟪x, s⟫_ℝ + (1 / c) ^ 2 * ‖s‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / c), mul_pow]
      ring
    rw [hnorm, real_inner_comm x s]
    have hc_def : A + γ = c := rfl
    field_simp [hc.ne']
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖s‖, mul_nonneg (sq_nonneg ‖x‖) (by positivity : 0 ≤ A + γ)]
  have hle := hy (mem_univ (-(1 / c) • s))
  rw [Set.mem_ofPred_eq] at hle
  rw [hobj_eq y, hobj_eq (-(1 / c) • s)] at hle
  have hzero : -(1 / c) • s + (1 / c) • s = 0 := by module
  rw [hzero, norm_zero] at hle
  have hsq_le : (c / 2) * ‖y + (1 / c) • s‖ ^ 2 ≤ 0 := by linarith
  have hsq_nonpos : ‖y + (1 / c) • s‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hsq_le (half_pos hc)
  have hnorm_zero : ‖y + (1 / c) • s‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))
  rw [norm_eq_zero] at hnorm_zero
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hnorm_zero

/-- Existence of a global minimizer for the quadratic proximal subproblem on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem quad_has_min {A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) (s : EuclideanSpace ℝ (Fin 2)) :
    ∃ y ∈ Set.univ, IsMinOn (proxObjective (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) A γ s) Set.univ y := by
  set c : ℝ := A + γ
  have hc : 0 < c := add_pos_of_nonneg_of_pos hA hγ
  refine ⟨-(1 / c) • s, mem_univ _, fun x _ ↦ ?_⟩
  rw [Set.mem_ofPred_eq]
  rw [proxObjective_def, proxObjective_def]
  have hnorm : ‖x + (1 / c) • s‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * (1 / c) * ⟪x, s⟫_ℝ + (1 / c) ^ 2 * ‖s‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / c), mul_pow]
    ring
  have hinner_neg : ⟪s, -(1 / c) • s⟫_ℝ = -(1 / c) * ‖s‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_neg : ‖-(1 / c) • s‖ ^ 2 = (1 / c) ^ 2 * ‖s‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 1 / c), mul_pow]
  rw [hinner_neg, hnorm_neg]
  have hsq_nn : 0 ≤ (c / 2) * ‖x + (1 / c) • s‖ ^ 2 := by positivity
  rw [hnorm, real_inner_comm s x] at hsq_nn
  have hc_eq : c = A + γ := rfl
  field_simp [hc.ne'] at hsq_nn ⊢
  nlinarith

/-- Counterexample 1 problem instance on `EuclideanSpace ℝ (Fin 2)` with $\sigma = 0$, $\beta = 1$,
$a_k = 1$, $\gamma_k = \sqrt{k + 1}$, and heavy-tailed sample measure `ceSampleMeasure`. -/
def ceProblem1 : StochasticProblem (EuclideanSpace ℝ (Fin 2)) (Fin 3) ceSampleMeasure where
  D := Set.univ
  f := ceSampleLoss
  g := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  Ψ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  p := norm
  q := norm
  a := cpar1Weights
  γ := cpar1Gamma
  σ := 0
  β := 1
  fBarSubgrad := fun _ ↦ 0
  w := ceSubgrad
  D_convex := convex_univ
  D_closed := isClosed_univ
  f_integrable := fun _ _ ↦ Integrable.of_finite
  f_convex_ae := Eventually.of_forall ceSampleLoss_convex
  fBarSubgrad_spec := fun x _ y _ ↦ by
    simp [meanLoss_ceSampleLoss]
  Ψ_nonneg := fun x _ ↦ by positivity
  dualNormPair := TauCeti.isDualNormPair_norm
  σ_nonneg := le_rfl
  β_pos := zero_lt_one
  g_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_zero_iff]
    exact (Optimization.strongConvexOn_half_norm_sq convex_univ).convexOn fun _ ↦ by positivity
  Ψ_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_norm_iff]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  a_pos := cpar1Weights_pos
  γ_pos := cpar1Gamma_pos
  γ_mono := cpar1Gamma_mono
  subproblem_has_min := fun k s ↦
    quad_has_min (cumWeight_pos cpar1Weights_pos k).le (cpar1Gamma_pos k) s

/-- Counterexample 2 strongly convex problem instance on `EuclideanSpace ℝ (Fin 2)` with
$\sigma = 1 > 0$, $\beta = 1$, $a_k = 1$, $\gamma_k = \ln(2k + 3)$, and `ceSampleMeasure`. -/
def ceProblem2 : StochasticProblem (EuclideanSpace ℝ (Fin 2)) (Fin 3) ceSampleMeasure where
  D := Set.univ
  f := ceSampleLoss
  g := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  Ψ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  p := norm
  q := norm
  a := cpar2Weights
  γ := cpar2Gamma
  σ := 1
  β := 1
  fBarSubgrad := fun _ ↦ 0
  w := ceSubgrad
  D_convex := convex_univ
  D_closed := isClosed_univ
  f_integrable := fun _ _ ↦ Integrable.of_finite
  f_convex_ae := Eventually.of_forall ceSampleLoss_convex
  fBarSubgrad_spec := fun x _ y _ ↦ by
    simp [meanLoss_ceSampleLoss]
  Ψ_nonneg := fun x _ ↦ by positivity
  dualNormPair := TauCeti.isDualNormPair_norm
  σ_nonneg := zero_le_one
  β_pos := zero_lt_one
  g_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_norm_iff]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  Ψ_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_norm_iff]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  a_pos := cpar2Weights_pos
  γ_pos := cpar2Gamma_pos
  γ_mono := cpar2Gamma_mono
  subproblem_has_min := fun k s ↦
    quad_has_min (cumWeight_pos cpar2Weights_pos k).le (cpar2Gamma_pos k) s

/-- Infinite-product probability measure on `ℕ → Fin 3` for the counterexample i.i.d. stream. -/
def cePathMeasure : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (Function.const ℕ ceSampleMeasure)

/-- Probability-measure instance for `cePathMeasure`. -/
instance instIsProbabilityMeasureCePath : IsProbabilityMeasure cePathMeasure :=
  (isIIDSample_eval_infinitePi ceSampleMeasure).isProbabilityMeasure_left

/-- Filtered i.i.d. `StochasticRun` for `ceProblem1`. -/
def ceRun1 :
    StochasticRun ceProblem1
      (sampleFiltration (fun (k : ℕ) (ω : ℕ → Fin 3) ↦ ω k)
        (isIIDSample_eval_infinitePi ceSampleMeasure).measurable)
      cePathMeasure :=
  mkStochasticRunOfFiniteIID ceProblem1
    (isIIDSample_eval_infinitePi ceSampleMeasure)
    (fun x _ ↦ integral_ceSubgrad x)

/-- Filtered i.i.d. `StochasticRun` for `ceProblem2`. -/
def ceRun2 :
    StochasticRun ceProblem2
      (sampleFiltration (fun (k : ℕ) (ω : ℕ → Fin 3) ↦ ω k)
        (isIIDSample_eval_infinitePi ceSampleMeasure).measurable)
      cePathMeasure :=
  mkStochasticRunOfFiniteIID ceProblem2
    (isIIDSample_eval_infinitePi ceSampleMeasure)
    (fun x _ ↦ integral_ceSubgrad x)

private lemma traj_x_one_eq_of_unit_quad {a γ : ℕ → ℝ} (ha : a = fun _ ↦ (1 : ℝ))
    (hγ : ∀ k, 0 < γ k) (ξ : ℕ → Fin 3)
    (T : Trajectory Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) a γ ceSubgrad ξ) :
    T.x 1 = -(1 / (2 * (2 + γ 1))) • ceSubgrad 0 (ξ 0) := by
  have hA0 : cumWeight a 0 = 1 := by
    rw [ha, cumWeight_const_one]
    norm_num
  have hA1 : cumWeight a 1 = 2 := by
    rw [ha, cumWeight_const_one]
    norm_num
  have hx0 : T.x 0 = 0 := by
    have h := quad_argmin_eq_neg_smul (cumWeight_pos (by rw [ha]; intro _; exact zero_lt_one) 0).le
      (hγ 0) T.x_zero_isMinOn
    simp [h]
  have hs0 : T.s 0 = ceSubgrad 0 (ξ 0) := by
    rw [T.s_zero, hx0, ha, one_smul]
  have hxp0 : T.xPlus 0 = -(1 / (2 + γ 1)) • ceSubgrad 0 (ξ 0) := by
    have h := quad_argmin_eq_neg_smul (cumWeight_pos (by rw [ha]; intro _; exact zero_lt_one) 1).le
      (hγ 1) (T.xPlus_isMinOn 0)
    rw [hA1, hs0] at h
    exact h
  rw [T.x_succ 0, hA0, hA1, hx0, hxp0, ha]
  simp only [smul_zero, zero_add, smul_smul]
  congr 1
  field_simp [(by linarith [hγ 1] : 2 + γ 1 ≠ 0)]

private lemma integral_eval_zero_cePathMeasure (φ : Fin 3 → ℝ) :
    ∫ ω, φ (ω 0) ∂cePathMeasure = ∫ z, φ z ∂ceSampleMeasure := by
  have hmap := (integral_map (μ := cePathMeasure)
    ((isIIDSample_eval_infinitePi ceSampleMeasure).measurable 0).aemeasurable
    (Measurable.of_discrete (f := φ)).aestronglyMeasurable).symm
  rw [hmap, cePathMeasure, (isIIDSample_eval_infinitePi ceSampleMeasure).map_eq 0]

/-- Counterexample to Corollary 1 (`\label{cor:conv1}`, eq. `\label{eq:cvg-f-c1}`) under the
literal displayed first-moment hypothesis $\mathbb{E}[\|w(x, \xi)\|_*] \le G$ in
`\label{eq:lip-sg}`: `ceProblem1` and `ceRun1` satisfy all standing assumptions of Section 2,
$x_* = 0$ is the unique global minimizer of `ceProblem1.F`, and
$\forall x \in D, \mathbb{E}[\|w(x, \xi)\|_*] \le 1$, yet at $k = 1$ the inequality
$\mathbb{E}[F(x_1)] - F(x_*) \le (\Psi(x_*) + 1^2 / \beta) / \sqrt{1 + 1}$ fails. -/
theorem cor1_firstMoment_counterexample :
    IsMinOn ceProblem1.F ceProblem1.D 0 ∧
      (∀ x ∈ ceProblem1.D, ∫ z, ceProblem1.q (ceProblem1.w x z) ∂ceSampleMeasure ≤ 1) ∧
      ¬ ((∫ ω, ceProblem1.F ((ceRun1.T ω).x 1) ∂cePathMeasure) - ceProblem1.F 0 ≤
          (ceProblem1.Ψ 0 + 1 ^ 2 / ceProblem1.β) * (1 / Real.sqrt ((1 : ℝ) + 1))) := by
  refine ⟨?_, fun x _ ↦ ceSubgrad_firstMoment_le_one x, ?_⟩
  · change IsMinOn ceProblem1.F Set.univ 0
    rw [isMinOn_univ_iff]
    intro y
    change meanLoss ceSampleMeasure ceSampleLoss 0 +
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      meanLoss ceSampleMeasure ceSampleLoss y + (1 / 2 : ℝ) * ‖y‖ ^ 2
    rw [meanLoss_ceSampleLoss, meanLoss_ceSampleLoss]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add]
    positivity
  · have hLHS :
        (∫ ω, ceProblem1.F ((ceRun1.T ω).x 1) ∂cePathMeasure) - ceProblem1.F 0 =
          125 / (2 + Real.sqrt 2) ^ 2 := by
      have hF0 : ceProblem1.F 0 = 0 := by
        change meanLoss ceSampleMeasure ceSampleLoss 0 +
          (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0
        rw [meanLoss_ceSampleLoss]
        simp
      have hFx1 : ∀ ω : ℕ → Fin 3,
          ceProblem1.F ((ceRun1.T ω).x 1) =
            (1 / (8 * (2 + Real.sqrt 2) ^ 2)) * ‖ceSubgrad 0 (ω 0)‖ ^ 2 := fun ω ↦ by
        have hx1 := traj_x_one_eq_of_unit_quad rfl cpar1Gamma_pos (fun k ↦ ω k) (ceRun1.T ω)
        have hγ1 : cpar1Gamma 1 = Real.sqrt 2 := by
          rw [cpar1Gamma_def]
          norm_num
        rw [hγ1] at hx1
        change meanLoss ceSampleMeasure ceSampleLoss ((ceRun1.T ω).x 1) +
          (1 / 2 : ℝ) * ‖(ceRun1.T ω).x 1‖ ^ 2 = _
        rw [meanLoss_ceSampleLoss, zero_add, hx1, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * (2 + Real.sqrt 2))), mul_pow]
        field_simp
        ring
      simp_rw [hFx1]
      rw [hF0, sub_zero, integral_const_mul,
        integral_eval_zero_cePathMeasure (fun z ↦ ‖ceSubgrad 0 z‖ ^ 2),
        ceSubgrad_secondMoment_eq]
      have hc_ne : 2 + Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hc_ne]
      norm_num
    have hRHS :
        (ceProblem1.Ψ 0 + 1 ^ 2 / ceProblem1.β) * (1 / Real.sqrt ((1 : ℝ) + 1)) =
          1 / Real.sqrt 2 := by
      have hΨ0 : ceProblem1.Ψ 0 = 0 := by
        change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0
        simp
      have hβ : ceProblem1.β = 1 := rfl
      rw [hΨ0, hβ]
      norm_num
    rw [hLHS, hRHS]
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hden_lt : (2 + Real.sqrt 2) ^ 2 < 16 := by nlinarith
    have hLHS_gt : (7 : ℝ) < 125 / (2 + Real.sqrt 2) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hRHS_lt : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one hsqrt_pos]
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      exact h1
    linarith

/-- Counterexample to Corollary 2 (`\label{cor:conv2}`, eq. `\label{eq:cvg-f-c2}`) under the
literal displayed first-moment hypothesis $\mathbb{E}[\|w(x, \xi)\|_*] \le G$ in
`\label{eq:lip-sg}` with strong convexity $\sigma = 1 > 0$: `ceProblem2` and `ceRun2` satisfy all
standing assumptions of Section 2 and Corollary 2, $x_* = 0$ is the unique global minimizer of
`ceProblem2.F`, and $\forall x \in D, \mathbb{E}[\|w(x, \xi)\|_*] \le 1$, yet at $k = 1$ the
inequality $\mathbb{E}[F(x_1)] - F(x_*) \le (\Psi(x_*) + 1^2 / \sigma) \ln(2 \cdot 1 + 3) / (1 + 1)$
fails. -/
theorem cor2_firstMoment_counterexample :
    0 < ceProblem2.σ ∧
      IsMinOn ceProblem2.F ceProblem2.D 0 ∧
      (∀ x ∈ ceProblem2.D, ∫ z, ceProblem2.q (ceProblem2.w x z) ∂ceSampleMeasure ≤ 1) ∧
      ¬ ((∫ ω, ceProblem2.F ((ceRun2.T ω).x 1) ∂cePathMeasure) - ceProblem2.F 0 ≤
          (ceProblem2.Ψ 0 + 1 ^ 2 / ceProblem2.σ) *
            (Real.log (2 * (1 : ℝ) + 3) / ((1 : ℝ) + 1))) := by
  refine ⟨zero_lt_one, ?_, fun x _ ↦ ceSubgrad_firstMoment_le_one x, ?_⟩
  · change IsMinOn ceProblem2.F Set.univ 0
    rw [isMinOn_univ_iff]
    intro y
    change meanLoss ceSampleMeasure ceSampleLoss 0 +
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      meanLoss ceSampleMeasure ceSampleLoss y + (1 / 2 : ℝ) * ‖y‖ ^ 2
    rw [meanLoss_ceSampleLoss, meanLoss_ceSampleLoss]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add]
    positivity
  · have hlog_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log 5 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have hexp_pow : ((3 / 2 : ℝ)) ^ 4 ≤ (Real.exp (1 / 2)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hexp_half 4
      rw [← Real.exp_nat_mul] at hexp_pow
      norm_num at hexp_pow
      linarith
    have hLHS :
        (∫ ω, ceProblem2.F ((ceRun2.T ω).x 1) ∂cePathMeasure) - ceProblem2.F 0 =
          125 / (2 + Real.log 5) ^ 2 := by
      have hF0 : ceProblem2.F 0 = 0 := by
        change meanLoss ceSampleMeasure ceSampleLoss 0 +
          (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0
        rw [meanLoss_ceSampleLoss]
        simp
      have hFx1 : ∀ ω : ℕ → Fin 3,
          ceProblem2.F ((ceRun2.T ω).x 1) =
            (1 / (8 * (2 + Real.log 5) ^ 2)) * ‖ceSubgrad 0 (ω 0)‖ ^ 2 := fun ω ↦ by
        have hx1 := traj_x_one_eq_of_unit_quad rfl cpar2Gamma_pos (fun k ↦ ω k) (ceRun2.T ω)
        have hγ1 : cpar2Gamma 1 = Real.log 5 := by
          rw [cpar2Gamma_def]
          norm_num
        rw [hγ1] at hx1
        change meanLoss ceSampleMeasure ceSampleLoss ((ceRun2.T ω).x 1) +
          (1 / 2 : ℝ) * ‖(ceRun2.T ω).x 1‖ ^ 2 = _
        rw [meanLoss_ceSampleLoss, zero_add, hx1, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * (2 + Real.log 5))), mul_pow]
        field_simp
        ring
      simp_rw [hFx1]
      rw [hF0, sub_zero, integral_const_mul,
        integral_eval_zero_cePathMeasure (fun z ↦ ‖ceSubgrad 0 z‖ ^ 2),
        ceSubgrad_secondMoment_eq]
      have hc_ne : 2 + Real.log 5 ≠ 0 := by positivity
      field_simp [hc_ne]
      norm_num
    have hRHS :
        (ceProblem2.Ψ 0 + 1 ^ 2 / ceProblem2.σ) *
            (Real.log (2 * (1 : ℝ) + 3) / ((1 : ℝ) + 1)) =
          Real.log 5 / 2 := by
      have hΨ0 : ceProblem2.Ψ 0 = 0 := by
        change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0
        simp
      have hσ : ceProblem2.σ = 1 := rfl
      rw [hΨ0, hσ]
      norm_num
    rw [hLHS, hRHS]
    have hden_lt : (2 + Real.log 5) ^ 2 < 16 := by nlinarith
    have hLHS_gt : (7 : ℝ) < 125 / (2 + Real.log 5) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hRHS_lt : Real.log 5 / 2 < 1 := by linarith
    linarith

end Counterexamples

end Papers.arxiv_2107_03779
