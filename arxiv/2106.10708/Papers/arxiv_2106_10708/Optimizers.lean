module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul-Aymeric McRae, Prasanna Parthasarathi,
   Mahmoud Assran, Sarath Chandar, "Memory Augmented Optimizers for Deep Learning",
   arXiv:2106.10708 (v1), https://arxiv.org/abs/2106.10708. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Optimization.FirstOrder.Katyusha
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2106_10708.CriticalBuffer

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Memory-Augmented Optimizers

Formalizes the finite-sum empirical risk analytic properties on `TauCeti.finiteSumObj`,
unbiased component-gradient sampling, aggregation dispatch helper, single-step critical-gradient
optimizer variants (`SGD_C`, `SGDM_C`, `RMSprop_C`, `Adam_C`), full Algorithm 1 rollouts under
the Euclidean `ℓ₂` proxy norm, capacity and moment-positivity invariants, exact `C = 0`
reductions to base optimizers, and concrete `Fin 2` trajectory witnesses under standard Lean
axioms.

## Main declarations

- `strongConvexOn_finiteSumObj`, `expected_componentGrad_eq_gradient_finiteSumObj`,
  `sgdcAlgorithmRollout_finiteSum_properties`: strong convexity, uniform-sampling unbiasedness,
  and Algorithm 1 rollout properties for `TauCeti.finiteSumObj`.
- `aggrSelect`: dispatch between `aggrMean` and `aggrSum`.
- `sgdcStep`, `sgdmcStep`, `rmspropcStep`, `adamcStep`: single-step updates for `SGD_C`,
  `SGDM_C`, `RMSprop_C`, and `Adam_C`, with denominator positivity and moment invariants.
- `sgdcAlgorithmStep`, `sgdcAlgorithmRollout`, `sgdmcAlgorithmStep`, `sgdmcAlgorithmRollout`,
  `rmspropcAlgorithmStep`, `rmspropcAlgorithmRollout`, `adamcAlgorithmStep`,
  `adamcAlgorithmRollout`: Algorithm 1 trajectories pairing updates with `bufferStep` under `ℓ₂`.
- `sgdRollout`, `sgdmRollout`, `rmspropRollout`, `sgdcAlgorithmRollout_zero_eq_sgdRollout`,
  `sgdmcAlgorithmRollout_zero_eq_sgdmRollout`, `rmspropcAlgorithmRollout_zero_eq_rmspropRollout`,
  `adamcAlgorithmRollout_zero_eq_adamRollout`: exact `C = 0` reductions.
- `sgdcAlgorithmRollout_fin2_witness`, `adamcAlgorithmRollout_fin2_witness`: concrete `Fin 2`
  trajectory witnesses showing buffer insertion, replacement, and divergence from vanilla runs.

## Source correspondence

- `arXiv:2106.10708v1`, Section 1 (`Sections/Introduction.tex:19`) and Section 3
  (`Sections/Theory.tex:9`): `TauCeti.finiteSumObj`, `strongConvexOn_finiteSumObj`,
  `expected_componentGrad_eq_gradient_finiteSumObj`.
- `arXiv:2106.10708v1`, Section 2 (`Sections/MemoryAugmentedOptimizers.tex:32,34--46,61--78`):
  `aggrSelect`, `sgdcStep`, `sgdmcStep`, `rmspropcStep`, `adamcStep`.
- `arXiv:2106.10708v1`, Section 6 (`Sections/Analysis.tex:58`): `C = 0` reduction.
- `arXiv:2106.10708v1`, Appendix A (`Appendix-Sections/Algorithm.tex:6--34`, ``):
  `*AlgorithmStep`, `*AlgorithmRollout`, and `sgdcAlgorithmRollout_finiteSum_properties`.

## Formalization notes

None. (`Sections/MemoryAugmentedOptimizers.tex:68` places `+ ε` inside the square root for
`RMSprop_C`, whereas line 77 places `+ ε` outside the square root for `Adam_C`; both are
formalized verbatim.)
-/

public section

namespace Papers.arxiv_2106_10708

/-! ### 1. Finite-Sum Objective -/

section FiniteSum

/-- When `0 < n` and every component loss `L_comp i` is `μ`-strongly convex on `Set.univ`,
`TauCeti.finiteSumObj L_comp` is `μ`-strongly convex on `Set.univ`
(`Sections/Introduction.tex:19`). -/
theorem strongConvexOn_finiteSumObj {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} {L_comp : Fin n → E → ℝ}
    (hconv : ∀ i : Fin n, StrongConvexOn Set.univ μ (L_comp i)) :
    StrongConvexOn Set.univ μ (TauCeti.finiteSumObj L_comp) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsum : ∑ i : Fin n, L_comp i (a • x + b • y) ≤
      ∑ i : Fin n, (a * L_comp i x + b * L_comp i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa [smul_eq_mul] using (hconv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hrhs : ∑ i : Fin n, (a * L_comp i x + b * L_comp i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) =
      a * (∑ i : Fin n, L_comp i x) + b * (∑ i : Fin n, L_comp i y) -
        (n : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmul := mul_le_mul_of_nonneg_left (hsum.trans_eq hrhs) (inv_nonneg.2 hn_pos.le)
  have hinv : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
  simp only [TauCeti.finiteSumObj_def, smul_eq_mul]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, L_comp i (a • x + b • y)
      ≤ (n : ℝ)⁻¹ * (a * ∑ i : Fin n, L_comp i x + b * ∑ i : Fin n, L_comp i y -
          (n : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) := hmul
    _ = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, L_comp i x) +
          b * ((n : ℝ)⁻¹ * ∑ i : Fin n, L_comp i y) - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        rw [mul_sub, mul_add, ← mul_assoc (n : ℝ)⁻¹ (n : ℝ), hinv]; ring

/-- Uniform component sampling yields an unbiased stochastic gradient estimator for
`TauCeti.finiteSumObj L_comp` (`Sections/Introduction.tex:19`, `Sections/Theory.tex:9`). -/
theorem expected_componentGrad_eq_gradient_finiteSumObj {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L_comp : Fin n → E → ℝ) {x : E}
    (hd : ∀ i : Fin n, DifferentiableAt ℝ (L_comp i) x) :
    ∫ i, gradient (L_comp i) x
        ∂(MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) =
      gradient (TauCeti.finiteSumObj L_comp) x := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    ⟨by
      rw [MeasureTheory.Measure.uniformOfFinset_apply]
      exact ENNReal.div_lt_top (by simp) (by simp [NeZero.ne n])⟩
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp only [MeasureTheory.Measure.real_def,
    MeasureTheory.Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ↓reduceIte,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.smul_sum]
  have havg : (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, L_comp i y) = TauCeti.finiteSumObj L_comp :=
    funext fun y ↦ (TauCeti.finiteSumObj_def L_comp y).symm
  simpa [havg] using (PaperLib.Optimization.gradient_avg L_comp hd).symm

end FiniteSum

/-! ### 2. Aggregation Dispatch Helper -/

section AggregationDispatch

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Select critical-gradient aggregation: `aggrMean` when `useMean = true`, `aggrSum` when
`useMean = false` (`Sections/MemoryAugmentedOptimizers.tex:34--46`). -/
noncomputable def aggrSelect (useMean : Bool) (C : ℕ) (g : E) (gc : List E) : E :=
  if useMean then aggrMean C g gc else aggrSum C g gc

theorem aggrSelect_def : (aggrSelect (E := E)) = fun useMean C g gc ↦
    if useMean then aggrMean C g gc else aggrSum C g gc := by rfl
@[simp] theorem aggrSelect_true (C : ℕ) (g : E) (gc : List E) :
    aggrSelect true C g gc = aggrMean C g gc := by rfl
@[simp] theorem aggrSelect_false (C : ℕ) (g : E) (gc : List E) :
    aggrSelect false C g gc = aggrSum C g gc := by rfl
/-- With `useMean = true`, capacity `C = 0`, and empty buffer, `aggrSelect` reduces to `g`. -/
theorem aggrSelect_true_zero_nil (g : E) : aggrSelect true 0 g [] = g := by simp
/-- With `useMean = false` and empty buffer, `aggrSelect` reduces to `g`. -/
theorem aggrSelect_false_nil (C : ℕ) (g : E) : aggrSelect false C g [] = g := by simp
/-- With capacity `C = 0` and empty buffer, `aggrSelect` reduces to `g` for both modes. -/
@[simp] theorem aggrSelect_zero_nil (useMean : Bool) (g : E) :
    aggrSelect useMean 0 g [] = g := by cases useMean <;> simp

end AggregationDispatch

/-! ### 3. Single-Step Critical-Gradient Optimizers -/

section SingleSteps

/-- Single `SGD_C` step `θ - α • agg` (`Sections/MemoryAugmentedOptimizers.tex:32`). -/
def sgdcStep {E : Type*} [Sub E] [SMul ℝ E] (α : ℝ) (θ agg : E) : E := θ - α • agg
theorem sgdcStep_def {E : Type*} [Sub E] [SMul ℝ E] :
    (sgdcStep (E := E)) = fun α θ agg ↦ θ - α • agg := by rfl
@[simp] theorem sgdcStep_apply {E : Type*} [Sub E] [SMul ℝ E] (α : ℝ) (θ agg : E) :
    sgdcStep α θ agg = θ - α • agg := by rfl

/-- Single `SGDM_C` step `(m', θ')` with `m' = γ • m + agg` and `θ' = θ - α • m'`
(`Sections/MemoryAugmentedOptimizers.tex:61--62`). -/
def sgdmcStep {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E] (γ α : ℝ) (m θ agg : E) :
    E × E :=
  let m' := γ • m + agg; (m', θ - α • m')
theorem sgdmcStep_def {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E] :
    (sgdmcStep (E := E)) = fun γ α m θ agg ↦
      let m' := γ • m + agg; (m', θ - α • m') := by rfl
@[simp] theorem sgdmcStep_fst {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    (γ α : ℝ) (m θ agg : E) : (sgdmcStep γ α m θ agg).1 = γ • m + agg := by rfl
@[simp] theorem sgdmcStep_snd {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    (γ α : ℝ) (m θ agg : E) : (sgdmcStep γ α m θ agg).2 = θ - α • (γ • m + agg) := by rfl

section RMSpropCStep

variable {ι : Type*} (η eps : ℝ) (eg2 θ agg : ι → ℝ)

/-- Single `RMSprop_C` step `(eg2', θ')` with `eg2' i = 0.9 * eg2 i + 0.1 * (agg i)^2` and
`θ' i = θ i - (η / √(eg2' i + eps)) * agg i` (`Sections/MemoryAugmentedOptimizers.tex:67--68`). -/
noncomputable def rmspropcStep : (ι → ℝ) × (ι → ℝ) :=
  let eg2' : ι → ℝ := fun i ↦ (9 / 10 : ℝ) * eg2 i + (1 / 10 : ℝ) * (agg i) ^ 2
  (eg2', fun i ↦ θ i - (η / Real.sqrt (eg2' i + eps)) * agg i)
theorem rmspropcStep_def : (rmspropcStep (ι := ι)) = fun η eps eg2 θ agg ↦
    let eg2' : ι → ℝ := fun i ↦ (9 / 10 : ℝ) * eg2 i + (1 / 10 : ℝ) * (agg i) ^ 2
    (eg2', fun i ↦ θ i - (η / Real.sqrt (eg2' i + eps)) * agg i) := by rfl
@[simp] theorem rmspropcStep_fst (i : ι) : (rmspropcStep η eps eg2 θ agg).1 i =
    (9 / 10 : ℝ) * eg2 i + (1 / 10 : ℝ) * (agg i) ^ 2 := by rfl
@[simp] theorem rmspropcStep_snd (i : ι) : (rmspropcStep η eps eg2 θ agg).2 i =
    θ i - (η / Real.sqrt (((9 / 10 : ℝ) * eg2 i + (1 / 10 : ℝ) * (agg i) ^ 2) + eps)) *
      agg i := by rfl
/-- `rmspropcStep` preserves coordinatewise nonnegativity of `eg2`. -/
theorem rmspropcStep_eg2_nonneg (i : ι) (h : 0 ≤ eg2 i) :
    0 ≤ (rmspropcStep η eps eg2 θ agg).1 i := by simp only [rmspropcStep_fst]; positivity
/-- When `0 ≤ eg2 i` and `0 < eps`, the `RMSprop_C` denominator `√(eg2' i + eps)` is positive. -/
theorem rmspropc_denom_pos (i : ι) (h : 0 ≤ eg2 i) (heps : 0 < eps) :
    0 < Real.sqrt ((rmspropcStep η eps eg2 θ agg).1 i + eps) :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (rmspropcStep_eg2_nonneg η eps eg2 θ agg i h) heps)

end RMSpropCStep

section AdamCStep

variable {ι : Type*} (cfg : Optimization.AdamParams) (st : Optimization.AdamState ι)
  (useMean : Bool) (C : ℕ) (g : ι → ℝ) (gc : List (ι → ℝ))

/-- Single `Adam_C` step delegating to `Optimization.adamStep` on `aggrSelect useMean C g gc`
(`Sections/MemoryAugmentedOptimizers.tex:73--78`). -/
noncomputable def adamcStep : Optimization.AdamState ι :=
  Optimization.adamStep cfg st (aggrSelect useMean C g gc)
theorem adamcStep_def : adamcStep cfg st useMean C g gc =
    Optimization.adamStep cfg st (aggrSelect useMean C g gc) := by rfl
@[simp] theorem adamcStep_step : (adamcStep cfg st useMean C g gc).step = st.step + 1 := by rfl
@[simp] theorem adamcStep_firstMoment (i : ι) :
    (adamcStep cfg st useMean C g gc).firstMoment i =
      cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * aggrSelect useMean C g gc i := by rfl
@[simp] theorem adamcStep_secondMoment (i : ι) :
    (adamcStep cfg st useMean C g gc).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (aggrSelect useMean C g gc i) ^ 2 := by
  rfl
@[simp] theorem adamcStep_params (i : ι) :
    (adamcStep cfg st useMean C g gc).params i = st.params i - cfg.lr *
      (((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * aggrSelect useMean C g gc i) /
          (1 - cfg.beta1 ^ (st.step + 1))) /
        (Real.sqrt ((cfg.beta2 * st.secondMoment i +
            (1 - cfg.beta2) * (aggrSelect useMean C g gc i) ^ 2) /
          (1 - cfg.beta2 ^ (st.step + 1))) + cfg.eps)) := by rfl
/-- `adamcStep` preserves coordinatewise nonnegativity of `secondMoment` when `β₂ ∈ [0, 1]`. -/
theorem adamcStep_secondMoment_nonneg (i : ι) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1)
    (hv : 0 ≤ st.secondMoment i) : 0 ≤ (adamcStep cfg st useMean C g gc).secondMoment i :=
  Optimization.adamStep_secondMoment_nonneg cfg st (aggrSelect useMean C g gc) i hβ2_0 hβ2_1 hv
/-- Strict positivity of the `Adam_C` denominator `√v̂ + ε` whenever `0 < ε`. -/
theorem sqrt_adamSecondMomentHat_adamcStep_add_eps_pos (i : ι) (heps : 0 < cfg.eps) :
    0 < Real.sqrt (Optimization.adamSecondMomentHat cfg (adamcStep cfg st useMean C g gc) i) +
      cfg.eps :=
  Optimization.sqrt_adamSecondMomentHat_add_eps_pos cfg _ i heps
/-- Equal-decay (`β₁ = β₂ ∈ [0, 1)`) Cauchy–Schwarz preservation under `adamcStep`. -/
theorem adamcStep_firstMoment_sq_le_of_beta_eq (i : ι) (hβ1_0 : 0 ≤ cfg.beta1)
    (hβ1_1 : cfg.beta1 < 1) (hβ : cfg.beta1 = cfg.beta2) (hv : 0 ≤ st.secondMoment i)
    (hcs : (st.firstMoment i) ^ 2 ≤ (1 - cfg.beta1 ^ st.step) * st.secondMoment i) :
    ((adamcStep cfg st useMean C g gc).firstMoment i) ^ 2 ≤
      (1 - cfg.beta1 ^ (st.step + 1)) * (adamcStep cfg st useMean C g gc).secondMoment i :=
  Optimization.adamStep_firstMoment_sq_le_of_beta_eq cfg st (aggrSelect useMean C g gc) i
    hβ1_0 hβ1_1 hβ hv hcs

end AdamCStep

end SingleSteps

/-! ### 4. General Algorithm 1 Rollouts -/

section AlgorithmRollouts

section SGDC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (α : ℝ) (C : ℕ) (d : ℝ) (useMean : Bool) (gradOracle : ℕ → E → E)
/-- One iteration of Algorithm 1 (``, `Appendix-Sections/Algorithm.tex:18--30`)
for `SGD_C` on `(θ, buf)`. -/
noncomputable def sgdcAlgorithmStep (t : ℕ) (s : E × List (PriorityGradient E)) :
    E × List (PriorityGradient E) :=
  let g := gradOracle t s.1
  (sgdcStep α s.1 (aggrSelect useMean C g (bufferGrads s.2)), bufferStep C d s.2 g)
section StepAPI
variable (t : ℕ) (s : E × List (PriorityGradient E))
theorem sgdcAlgorithmStep_def : sgdcAlgorithmStep α C d useMean gradOracle t s =
    let g := gradOracle t s.1
    (sgdcStep α s.1 (aggrSelect useMean C g (bufferGrads s.2)), bufferStep C d s.2 g) := by rfl
@[simp] theorem sgdcAlgorithmStep_fst : (sgdcAlgorithmStep α C d useMean gradOracle t s).1 =
    sgdcStep α s.1 (aggrSelect useMean C (gradOracle t s.1) (bufferGrads s.2)) := by rfl
@[simp] theorem sgdcAlgorithmStep_snd : (sgdcAlgorithmStep α C d useMean gradOracle t s).2 =
    bufferStep C d s.2 (gradOracle t s.1) := by rfl
end StepAPI
/-- Full Algorithm 1 rollout for `SGD_C` starting from `(θ₀, [])`. -/
noncomputable def sgdcAlgorithmRollout (θ₀ : E) : ℕ → E × List (PriorityGradient E)
  | 0 => (θ₀, [])
  | t + 1 => sgdcAlgorithmStep α C d useMean gradOracle t (sgdcAlgorithmRollout θ₀ t)
@[simp] theorem sgdcAlgorithmRollout_zero (θ₀ : E) :
    sgdcAlgorithmRollout α C d useMean gradOracle θ₀ 0 = (θ₀, []) := by rfl
@[simp] theorem sgdcAlgorithmRollout_succ (θ₀ : E) (t : ℕ) :
    sgdcAlgorithmRollout α C d useMean gradOracle θ₀ (t + 1) =
      sgdcAlgorithmStep α C d useMean gradOracle t
        (sgdcAlgorithmRollout α C d useMean gradOracle θ₀ t) := by rfl
end SGDC

section SGDMC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (γ α : ℝ) (C : ℕ) (d : ℝ) (useMean : Bool) (gradOracle : ℕ → E → E)
/-- One iteration of Algorithm 1 for `SGDM_C` on `(m, θ, buf)`. -/
noncomputable def sgdmcAlgorithmStep (t : ℕ) (s : E × E × List (PriorityGradient E)) :
    E × E × List (PriorityGradient E) :=
  let g := gradOracle t s.2.1
  let next := sgdmcStep γ α s.1 s.2.1 (aggrSelect useMean C g (bufferGrads s.2.2))
  (next.1, next.2, bufferStep C d s.2.2 g)
section StepAPI
variable (t : ℕ) (s : E × E × List (PriorityGradient E))
theorem sgdmcAlgorithmStep_def : sgdmcAlgorithmStep γ α C d useMean gradOracle t s =
    let g := gradOracle t s.2.1
    let next := sgdmcStep γ α s.1 s.2.1 (aggrSelect useMean C g (bufferGrads s.2.2))
    (next.1, next.2, bufferStep C d s.2.2 g) := by rfl
@[simp] theorem sgdmcAlgorithmStep_fst :
    (sgdmcAlgorithmStep γ α C d useMean gradOracle t s).1 = (sgdmcStep γ α s.1 s.2.1
      (aggrSelect useMean C (gradOracle t s.2.1) (bufferGrads s.2.2))).1 := by rfl
@[simp] theorem sgdmcAlgorithmStep_snd_fst :
    (sgdmcAlgorithmStep γ α C d useMean gradOracle t s).2.1 = (sgdmcStep γ α s.1 s.2.1
      (aggrSelect useMean C (gradOracle t s.2.1) (bufferGrads s.2.2))).2 := by rfl
@[simp] theorem sgdmcAlgorithmStep_snd_snd :
    (sgdmcAlgorithmStep γ α C d useMean gradOracle t s).2.2 =
      bufferStep C d s.2.2 (gradOracle t s.2.1) := by rfl
end StepAPI
/-- Full Algorithm 1 rollout for `SGDM_C` starting from `(m₀, θ₀, [])`. -/
noncomputable def sgdmcAlgorithmRollout (m₀ θ₀ : E) : ℕ → E × E × List (PriorityGradient E)
  | 0 => (m₀, θ₀, [])
  | t + 1 => sgdmcAlgorithmStep γ α C d useMean gradOracle t (sgdmcAlgorithmRollout m₀ θ₀ t)
@[simp] theorem sgdmcAlgorithmRollout_zero (m₀ θ₀ : E) :
    sgdmcAlgorithmRollout γ α C d useMean gradOracle m₀ θ₀ 0 = (m₀, θ₀, []) := by rfl
@[simp] theorem sgdmcAlgorithmRollout_succ (m₀ θ₀ : E) (t : ℕ) :
    sgdmcAlgorithmRollout γ α C d useMean gradOracle m₀ θ₀ (t + 1) =
      sgdmcAlgorithmStep γ α C d useMean gradOracle t
        (sgdmcAlgorithmRollout γ α C d useMean gradOracle m₀ θ₀ t) := by rfl
end SGDMC

section RMSpropC
variable {ι : Type*} [Fintype ι] (η eps : ℝ) (C : ℕ) (d : ℝ) (useMean : Bool)
  (gradOracle : ℕ → (ι → ℝ) → (ι → ℝ))
/-- One iteration of Algorithm 1 for `RMSprop_C` on `(eg2, θ, buf)`, measuring gradient priority
via the Euclidean `ℓ₂` norm `‖WithLp.toLp 2 g‖`. -/
noncomputable def rmspropcAlgorithmStep (t : ℕ)
    (s : (ι → ℝ) × (ι → ℝ) × List (PriorityGradient (EuclideanSpace ℝ ι))) :
    (ι → ℝ) × (ι → ℝ) × List (PriorityGradient (EuclideanSpace ℝ ι)) :=
  let g := gradOracle t s.2.1
  let agg := aggrSelect useMean C g ((bufferGrads s.2.2).map WithLp.ofLp)
  let next := rmspropcStep η eps s.1 s.2.1 agg
  (next.1, next.2, bufferStep C d s.2.2 (WithLp.toLp 2 g))
section StepAPI
variable (t : ℕ) (s : (ι → ℝ) × (ι → ℝ) × List (PriorityGradient (EuclideanSpace ℝ ι)))
theorem rmspropcAlgorithmStep_def : rmspropcAlgorithmStep η eps C d useMean gradOracle t s =
    let g := gradOracle t s.2.1
    let agg := aggrSelect useMean C g ((bufferGrads s.2.2).map WithLp.ofLp)
    let next := rmspropcStep η eps s.1 s.2.1 agg
    (next.1, next.2, bufferStep C d s.2.2 (WithLp.toLp 2 g)) := by rfl
@[simp] theorem rmspropcAlgorithmStep_fst :
    (rmspropcAlgorithmStep η eps C d useMean gradOracle t s).1 = (rmspropcStep η eps s.1 s.2.1
      (aggrSelect useMean C (gradOracle t s.2.1)
        ((bufferGrads s.2.2).map WithLp.ofLp))).1 := by rfl
@[simp] theorem rmspropcAlgorithmStep_snd_fst :
    (rmspropcAlgorithmStep η eps C d useMean gradOracle t s).2.1 = (rmspropcStep η eps s.1 s.2.1
      (aggrSelect useMean C (gradOracle t s.2.1)
        ((bufferGrads s.2.2).map WithLp.ofLp))).2 := by rfl
@[simp] theorem rmspropcAlgorithmStep_snd_snd :
    (rmspropcAlgorithmStep η eps C d useMean gradOracle t s).2.2 =
      bufferStep C d s.2.2 (WithLp.toLp 2 (gradOracle t s.2.1)) := by rfl
end StepAPI
/-- Full Algorithm 1 rollout for `RMSprop_C` starting from `(eg2₀, θ₀, [])`. -/
noncomputable def rmspropcAlgorithmRollout (eg2₀ θ₀ : ι → ℝ) :
    ℕ → (ι → ℝ) × (ι → ℝ) × List (PriorityGradient (EuclideanSpace ℝ ι))
  | 0 => (eg2₀, θ₀, [])
  | t + 1 =>
    rmspropcAlgorithmStep η eps C d useMean gradOracle t (rmspropcAlgorithmRollout eg2₀ θ₀ t)
@[simp] theorem rmspropcAlgorithmRollout_zero (eg2₀ θ₀ : ι → ℝ) :
    rmspropcAlgorithmRollout η eps C d useMean gradOracle eg2₀ θ₀ 0 = (eg2₀, θ₀, []) := by rfl
@[simp] theorem rmspropcAlgorithmRollout_succ (eg2₀ θ₀ : ι → ℝ) (t : ℕ) :
    rmspropcAlgorithmRollout η eps C d useMean gradOracle eg2₀ θ₀ (t + 1) =
      rmspropcAlgorithmStep η eps C d useMean gradOracle t
        (rmspropcAlgorithmRollout η eps C d useMean gradOracle eg2₀ θ₀ t) := by rfl
end RMSpropC

section AdamC
variable {ι : Type*} [Fintype ι] (cfg : Optimization.AdamParams) (C : ℕ) (d : ℝ)
  (useMean : Bool) (gradOracle : ℕ → (ι → ℝ) → (ι → ℝ))
/-- One iteration of Algorithm 1 for `Adam_C` on `(st, buf)`, measuring gradient priority via
the Euclidean `ℓ₂` norm `‖WithLp.toLp 2 g‖`. -/
noncomputable def adamcAlgorithmStep
    (s : Optimization.AdamState ι × List (PriorityGradient (EuclideanSpace ℝ ι))) :
    Optimization.AdamState ι × List (PriorityGradient (EuclideanSpace ℝ ι)) :=
  let g := gradOracle s.1.step s.1.params
  (adamcStep cfg s.1 useMean C g ((bufferGrads s.2).map WithLp.ofLp),
    bufferStep C d s.2 (WithLp.toLp 2 g))
section StepAPI
variable (s : Optimization.AdamState ι × List (PriorityGradient (EuclideanSpace ℝ ι)))
theorem adamcAlgorithmStep_def : adamcAlgorithmStep cfg C d useMean gradOracle s =
    let g := gradOracle s.1.step s.1.params
    (adamcStep cfg s.1 useMean C g ((bufferGrads s.2).map WithLp.ofLp),
      bufferStep C d s.2 (WithLp.toLp 2 g)) := by rfl
@[simp] theorem adamcAlgorithmStep_fst :
    (adamcAlgorithmStep cfg C d useMean gradOracle s).1 = adamcStep cfg s.1 useMean C
      (gradOracle s.1.step s.1.params) ((bufferGrads s.2).map WithLp.ofLp) := by rfl
@[simp] theorem adamcAlgorithmStep_snd :
    (adamcAlgorithmStep cfg C d useMean gradOracle s).2 =
      bufferStep C d s.2 (WithLp.toLp 2 (gradOracle s.1.step s.1.params)) := by rfl
end StepAPI
/-- Full Algorithm 1 rollout for `Adam_C` starting from `(st₀, [])`. -/
noncomputable def adamcAlgorithmRollout (st₀ : Optimization.AdamState ι) :
    ℕ → Optimization.AdamState ι × List (PriorityGradient (EuclideanSpace ℝ ι))
  | 0 => (st₀, [])
  | t + 1 => adamcAlgorithmStep cfg C d useMean gradOracle (adamcAlgorithmRollout st₀ t)
@[simp] theorem adamcAlgorithmRollout_zero (st₀ : Optimization.AdamState ι) :
    adamcAlgorithmRollout cfg C d useMean gradOracle st₀ 0 = (st₀, []) := by rfl
@[simp] theorem adamcAlgorithmRollout_succ (st₀ : Optimization.AdamState ι) (t : ℕ) :
    adamcAlgorithmRollout cfg C d useMean gradOracle st₀ (t + 1) =
      adamcAlgorithmStep cfg C d useMean gradOracle
        (adamcAlgorithmRollout cfg C d useMean gradOracle st₀ t) := by rfl
end AdamC

end AlgorithmRollouts

/-! ### 5. Invariants, `C = 0` Reductions, and Concrete Trajectory Witnesses -/

section InvariantsAndReductions

/-- `sgdcAlgorithmRollout` preserves the buffer capacity bound `length ≤ C`. -/
theorem sgdcAlgorithmRollout_buffer_length_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (C : ℕ) (d : ℝ) (useMean : Bool) (gradOracle : ℕ → E → E)
    (θ₀ : E) (t : ℕ) : (sgdcAlgorithmRollout α C d useMean gradOracle θ₀ t).2.length ≤ C := by
  induction t with | zero => simp | succ _ ih => exact bufferStep_length_le d ih _

/-- `sgdmcAlgorithmRollout` preserves the buffer capacity bound `length ≤ C`. -/
theorem sgdmcAlgorithmRollout_buffer_length_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (γ α : ℝ) (C : ℕ) (d : ℝ) (useMean : Bool) (gradOracle : ℕ → E → E)
    (m₀ θ₀ : E) (t : ℕ) :
    (sgdmcAlgorithmRollout γ α C d useMean gradOracle m₀ θ₀ t).2.2.length ≤ C := by
  induction t with | zero => simp | succ _ ih => exact bufferStep_length_le d ih _

section CoordinateInvariants
variable {ι : Type*} [Fintype ι] (C : ℕ) (d : ℝ) (useMean : Bool)
  (gradOracle : ℕ → (ι → ℝ) → (ι → ℝ))

/-- `rmspropcAlgorithmRollout` preserves the buffer capacity bound `length ≤ C`. -/
theorem rmspropcAlgorithmRollout_buffer_length_le (η eps : ℝ) (eg2₀ θ₀ : ι → ℝ) (t : ℕ) :
    (rmspropcAlgorithmRollout η eps C d useMean gradOracle eg2₀ θ₀ t).2.2.length ≤ C := by
  induction t with | zero => simp | succ _ ih => exact bufferStep_length_le d ih _

/-- `adamcAlgorithmRollout` preserves the buffer capacity bound `length ≤ C`. -/
theorem adamcAlgorithmRollout_buffer_length_le (cfg : Optimization.AdamParams)
    (st₀ : Optimization.AdamState ι) (t : ℕ) :
    (adamcAlgorithmRollout cfg C d useMean gradOracle st₀ t).2.length ≤ C := by
  induction t with | zero => simp | succ _ ih => exact bufferStep_length_le d ih _

/-- Along `rmspropcAlgorithmRollout`, coordinatewise `eg2` stays nonnegative whenever `eg2₀ ≥ 0`. -/
theorem rmspropcAlgorithmRollout_eg2_nonneg (η eps : ℝ) (eg2₀ θ₀ : ι → ℝ)
    (h0 : ∀ i, 0 ≤ eg2₀ i) (t : ℕ) (i : ι) :
    0 ≤ (rmspropcAlgorithmRollout η eps C d useMean gradOracle eg2₀ θ₀ t).1 i := by
  induction t with
  | zero => exact h0 i
  | succ _ ih =>
    rw [rmspropcAlgorithmRollout_succ, rmspropcAlgorithmStep_fst]
    exact rmspropcStep_eg2_nonneg _ _ _ _ _ i ih

/-- Step counter along `adamcAlgorithmRollout` equals `st₀.step + t`. -/
@[simp] theorem adamcAlgorithmRollout_step (cfg : Optimization.AdamParams)
    (st₀ : Optimization.AdamState ι) (t : ℕ) :
    (adamcAlgorithmRollout cfg C d useMean gradOracle st₀ t).1.step = st₀.step + t := by
  induction t with | zero => simp | succ _ ih => simp [ih, Nat.add_assoc]

/-- Along `adamcAlgorithmRollout`, coordinatewise `secondMoment` stays nonnegative when
`β₂ ∈ [0, 1]` and `0 ≤ st₀.secondMoment i`. -/
theorem adamcAlgorithmRollout_secondMoment_nonneg (cfg : Optimization.AdamParams)
    (st₀ : Optimization.AdamState ι) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1)
    (hv : ∀ i, 0 ≤ st₀.secondMoment i) (t : ℕ) (i : ι) :
    0 ≤ (adamcAlgorithmRollout cfg C d useMean gradOracle st₀ t).1.secondMoment i := by
  induction t with
  | zero => exact hv i
  | succ _ ih => exact adamcStep_secondMoment_nonneg cfg _ _ _ _ _ i hβ2_0 hβ2_1 ih

end CoordinateInvariants

/-- Vanilla (unbuffered) stochastic gradient descent rollout
`θ_{t+1} = θ_t - α • gradOracle t θ_t`. -/
def sgdRollout {E : Type*} [Sub E] [SMul ℝ E] (α : ℝ) (gradOracle : ℕ → E → E) (θ₀ : E) :
    ℕ → E
  | 0 => θ₀
  | t + 1 => let θ := sgdRollout α gradOracle θ₀ t; θ - α • gradOracle t θ
@[simp] theorem sgdRollout_zero {E : Type*} [Sub E] [SMul ℝ E] (α : ℝ) (gradOracle : ℕ → E → E)
    (θ₀ : E) : sgdRollout α gradOracle θ₀ 0 = θ₀ := by rfl
@[simp] theorem sgdRollout_succ {E : Type*} [Sub E] [SMul ℝ E] (α : ℝ) (gradOracle : ℕ → E → E)
    (θ₀ : E) (t : ℕ) : sgdRollout α gradOracle θ₀ (t + 1) =
    sgdRollout α gradOracle θ₀ t - α • gradOracle t (sgdRollout α gradOracle θ₀ t) := by rfl

/-- Exact `C = 0` reduction (`Sections/Analysis.tex:58`): `sgdcAlgorithmRollout` reduces to
`sgdRollout` with empty buffer for all `t`. -/
theorem sgdcAlgorithmRollout_zero_eq_sgdRollout {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α d : ℝ) (useMean : Bool) (gradOracle : ℕ → E → E) (θ₀ : E) (t : ℕ) :
    sgdcAlgorithmRollout α 0 d useMean gradOracle θ₀ t = (sgdRollout α gradOracle θ₀ t, []) := by
  induction t with
  | zero => simp
  | succ _ ih =>
    simp only [sgdcAlgorithmRollout_succ, sgdcAlgorithmStep_def, ih, bufferGrads_apply,
      List.map_nil, aggrSelect_zero_nil, sgdcStep_apply, bufferStep_apply, bufferInsert_zero,
      bufferDecay_apply, sgdRollout_succ]

/-- Exact `C = 0` reduction (`Sections/Analysis.tex:58`): `adamcAlgorithmRollout` reduces to
`Optimization.adamRollout` with empty buffer for all `t`. -/
theorem adamcAlgorithmRollout_zero_eq_adamRollout {ι : Type*} [Fintype ι]
    (cfg : Optimization.AdamParams) (d : ℝ) (useMean : Bool)
    (gradOracle : ℕ → (ι → ℝ) → (ι → ℝ)) (st₀ : Optimization.AdamState ι) (t : ℕ) :
    adamcAlgorithmRollout cfg 0 d useMean gradOracle st₀ t =
      (Optimization.adamRollout cfg gradOracle t st₀, []) := by
  induction t with
  | zero => simp
  | succ _ ih =>
    simp only [adamcAlgorithmRollout_succ, adamcAlgorithmStep_def, ih, bufferGrads_apply,
      List.map_nil, adamcStep_def, aggrSelect_zero_nil, bufferStep_apply, bufferInsert_zero,
      bufferDecay_apply, Optimization.adamRollout_succ]

/-- Vanilla (unbuffered) stochastic gradient descent with momentum rollout
`m_{t+1} = γ • m_t + gradOracle t θ_t`, `θ_{t+1} = θ_t - α • m_{t+1}`. -/
def sgdmRollout {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E] (γ α : ℝ)
    (gradOracle : ℕ → E → E) (m₀ θ₀ : E) : ℕ → E × E
  | 0 => (m₀, θ₀)
  | t + 1 =>
    let s := sgdmRollout γ α gradOracle m₀ θ₀ t
    sgdmcStep γ α s.1 s.2 (gradOracle t s.2)
@[simp] theorem sgdmRollout_zero {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    (γ α : ℝ) (gradOracle : ℕ → E → E) (m₀ θ₀ : E) :
    sgdmRollout γ α gradOracle m₀ θ₀ 0 = (m₀, θ₀) := by rfl
@[simp] theorem sgdmRollout_succ {E : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    (γ α : ℝ) (gradOracle : ℕ → E → E) (m₀ θ₀ : E) (t : ℕ) :
    sgdmRollout γ α gradOracle m₀ θ₀ (t + 1) =
      let s := sgdmRollout γ α gradOracle m₀ θ₀ t
      sgdmcStep γ α s.1 s.2 (gradOracle t s.2) := by rfl

/-- Exact `C = 0` reduction (`Sections/Analysis.tex:58`): `sgdmcAlgorithmRollout` reduces to
`sgdmRollout` with empty buffer for all `t`. -/
theorem sgdmcAlgorithmRollout_zero_eq_sgdmRollout {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (γ α d : ℝ) (useMean : Bool) (gradOracle : ℕ → E → E)
    (m₀ θ₀ : E) (t : ℕ) :
    sgdmcAlgorithmRollout γ α 0 d useMean gradOracle m₀ θ₀ t =
      let s := sgdmRollout γ α gradOracle m₀ θ₀ t
      (s.1, s.2, []) := by
  induction t with
  | zero => simp
  | succ _ ih =>
    simp only [sgdmcAlgorithmRollout_succ, sgdmcAlgorithmStep_def, ih, bufferGrads_apply,
      List.map_nil, aggrSelect_zero_nil, bufferStep_apply, bufferInsert_zero,
      bufferDecay_apply, sgdmRollout_succ]

/-- Vanilla (unbuffered) `RMSprop` rollout advancing `(eg2, θ)` via `rmspropcStep`. -/
noncomputable def rmspropRollout {ι : Type*} (η eps : ℝ)
    (gradOracle : ℕ → (ι → ℝ) → (ι → ℝ)) (eg2₀ θ₀ : ι → ℝ) : ℕ → (ι → ℝ) × (ι → ℝ)
  | 0 => (eg2₀, θ₀)
  | t + 1 =>
    let s := rmspropRollout η eps gradOracle eg2₀ θ₀ t
    rmspropcStep η eps s.1 s.2 (gradOracle t s.2)
@[simp] theorem rmspropRollout_zero {ι : Type*} (η eps : ℝ)
    (gradOracle : ℕ → (ι → ℝ) → (ι → ℝ)) (eg2₀ θ₀ : ι → ℝ) :
    rmspropRollout η eps gradOracle eg2₀ θ₀ 0 = (eg2₀, θ₀) := by rfl
@[simp] theorem rmspropRollout_succ {ι : Type*} (η eps : ℝ)
    (gradOracle : ℕ → (ι → ℝ) → (ι → ℝ)) (eg2₀ θ₀ : ι → ℝ) (t : ℕ) :
    rmspropRollout η eps gradOracle eg2₀ θ₀ (t + 1) =
      let s := rmspropRollout η eps gradOracle eg2₀ θ₀ t
      rmspropcStep η eps s.1 s.2 (gradOracle t s.2) := by rfl

/-- Exact `C = 0` reduction (`Sections/Analysis.tex:58`): `rmspropcAlgorithmRollout` reduces to
`rmspropRollout` with empty buffer for all `t`. -/
theorem rmspropcAlgorithmRollout_zero_eq_rmspropRollout {ι : Type*} [Fintype ι]
    (η eps d : ℝ) (useMean : Bool) (gradOracle : ℕ → (ι → ℝ) → (ι → ℝ))
    (eg2₀ θ₀ : ι → ℝ) (t : ℕ) :
    rmspropcAlgorithmRollout η eps 0 d useMean gradOracle eg2₀ θ₀ t =
      let s := rmspropRollout η eps gradOracle eg2₀ θ₀ t
      (s.1, s.2, []) := by
  induction t with
  | zero => simp
  | succ _ ih =>
    simp only [rmspropcAlgorithmRollout_succ, rmspropcAlgorithmStep_def, ih, bufferGrads_apply,
      List.map_nil, aggrSelect_zero_nil, bufferStep_apply, bufferInsert_zero,
      bufferDecay_apply, rmspropRollout_succ]

/-- For a finite-sum objective `TauCeti.finiteSumObj L_comp` (`0 < n`) with `L`-smooth,
`μ`-strongly convex component losses, the objective inherits `L`-smoothness (via
`TauCeti.hasLipschitzGrad_finiteSumObj`), `μ`-strong convexity, unbiased uniform component
gradients, and the `sgdcAlgorithmRollout` capacity invariant along any sample schedule. -/
theorem sgdcAlgorithmRollout_finiteSum_properties {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ L : ℝ}
    {L_comp : Fin n → E → ℝ}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (L_comp i) (gradient (L_comp i)))
    (hconv : ∀ i : Fin n, StrongConvexOn Set.univ μ (L_comp i))
    (α : ℝ) (C : ℕ) (d : ℝ) (useMean : Bool) (sample : ℕ → Fin n) (θ₀ : E) :
    let F := TauCeti.finiteSumObj L_comp
    let gradOracle : ℕ → E → E := fun t θ ↦ gradient (L_comp (sample t)) θ
    TauCeti.HasLipschitzGrad L F (TauCeti.finiteSumGrad fun i ↦ gradient (L_comp i)) ∧
      StrongConvexOn Set.univ μ F ∧
      (∀ θ : E, ∫ i, gradient (L_comp i) θ
          ∂(MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) =
        gradient F θ) ∧
      (∀ t : ℕ, (sgdcAlgorithmRollout α C d useMean gradOracle θ₀ t).2.length ≤ C) :=
  ⟨TauCeti.hasLipschitzGrad_finiteSumObj (Nat.pos_of_ne_zero (NeZero.ne n)) hsmooth,
    strongConvexOn_finiteSumObj (Nat.pos_of_ne_zero (NeZero.ne n)) hconv,
    fun θ ↦ expected_componentGrad_eq_gradient_finiteSumObj L_comp
      fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hsmooth i) θ,
    fun t ↦ sgdcAlgorithmRollout_buffer_length_le α C d useMean
      (fun k θ ↦ gradient (L_comp (sample k)) θ) θ₀ t⟩

end InvariantsAndReductions

section TrajectoryWitnesses

private lemma fin2_l2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma fin2_toLp_norm_lt {a b c d : ℝ} (hlt : (a ^ 2 + b ^ 2) / 4 < c ^ 2 + d ^ 2) :
    (1 / 2 : ℝ) * ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ <
      ‖(WithLp.toLp 2 ![c, d] : EuclideanSpace ℝ (Fin 2))‖ := by
  have hsq : ((1 / 2 : ℝ) * ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖) ^ 2 <
      ‖(WithLp.toLp 2 ![c, d] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [mul_pow, fin2_l2_norm_sq, fin2_l2_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)),
    norm_nonneg (WithLp.toLp 2 ![c, d] : EuclideanSpace ℝ (Fin 2))]

private lemma fin2_eq_of_coords {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h0 : x 0 = a) (h1 : x 1 = b) : x = WithLp.toLp 2 ![a, b] := by
  ext i; fin_cases i <;> simp [h0, h1]

/-- Concrete `EuclideanSpace ℝ (Fin 2)` trajectory witness for `sgdcAlgorithmRollout` on
`f(x) = x 0 ^ 2 / 2 + 2 * x 1 ^ 2` (`∇f(x) = (x 0, 4 * x 1)`) with `C = 1`, `decay = 1 / 2`,
`useMean = true`, `α = 1`, and `θ₀ = (1, 1)`: step `0` inserts `g₀ = (1, 4)` into the empty
buffer, step `1` triggers priority replacement by `g₁ = (1 / 2, -4)`, and the step-`2` iterate
`(-1 / 4, -1)` differs from vanilla `sgdRollout`. -/
theorem sgdcAlgorithmRollout_fin2_witness :
    let gradOracle : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ WithLp.toLp 2 ![x 0, 4 * x 1]
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 4]
    let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -4]
    let s₁ := sgdcAlgorithmRollout 1 1 (1 / 2) true gradOracle θ₀ 1
    let s₂ := sgdcAlgorithmRollout 1 1 (1 / 2) true gradOracle θ₀ 2
    s₁.1 = WithLp.toLp 2 ![1 / 2, -1] ∧ s₁.2 = [⟨(1 / 2 : ℝ) * ‖g₀‖, g₀⟩] ∧
      s₂.1 = WithLp.toLp 2 ![-1 / 4, -1] ∧ s₂.2 = [⟨(1 / 2 : ℝ) * ‖g₁‖, g₁⟩] ∧
      s₂.1 ≠ sgdRollout 1 gradOracle θ₀ 2 := by
  intro gradOracle θ₀ g₀ g₁ s₁ s₂
  have hg0 : gradOracle 0 θ₀ = g₀ := by apply fin2_eq_of_coords <;> norm_num [gradOracle, θ₀]
  have hs1_1 : s₁.1 = WithLp.toLp 2 ![1 / 2, -1] := by
    simp only [s₁, sgdcAlgorithmRollout_succ, sgdcAlgorithmRollout_zero, sgdcAlgorithmStep_fst,
      bufferGrads_apply, List.map_nil, aggrSelect_true, aggrMean_apply, List.sum_nil, add_zero,
      sgdcStep_apply, hg0]
    apply fin2_eq_of_coords <;> norm_num [θ₀, g₀]
  have hs1_2 : s₁.2 = [⟨(1 / 2 : ℝ) * ‖g₀‖, g₀⟩] := by simp [s₁, hg0]
  have hg1 : gradOracle 1 s₁.1 = g₁ := by
    rw [hs1_1]; apply fin2_eq_of_coords <;> norm_num [gradOracle]
  have hlt : minProxyNorm s₁.2 < ‖gradOracle 1 s₁.1‖ := by
    rw [hs1_2, minProxyNorm_singleton, hg1]; exact fin2_toLp_norm_lt (by norm_num)
  have hs2_1 : s₂.1 = WithLp.toLp 2 ![-1 / 4, -1] := by
    rw [show s₂ = sgdcAlgorithmStep 1 1 (1 / 2) true gradOracle 1 s₁ from rfl,
      sgdcAlgorithmStep_fst, hg1, hs1_1, hs1_2]
    simp only [bufferGrads_apply, List.map_cons, List.map_nil, aggrSelect_true, aggrMean_apply,
      List.sum_cons, List.sum_nil, add_zero, sgdcStep_apply]
    apply fin2_eq_of_coords <;> norm_num [g₀, g₁]
  have hs2_2 : s₂.2 = [⟨(1 / 2 : ℝ) * ‖g₁‖, g₁⟩] := by
    rw [show s₂ = sgdcAlgorithmStep 1 1 (1 / 2) true gradOracle 1 s₁ from rfl,
      sgdcAlgorithmStep_snd]
    have hlen : s₁.2.length = 1 := by rw [hs1_2]; rfl
    rw [bufferStep_apply, bufferInsert_of_le_of_lt Nat.one_ne_zero hlen.ge hlt, hs1_2,
      minProxyNorm_singleton, replaceFirstMin_cons_of_eq _ rfl, hg1]
    simp
  have hvan : sgdRollout 1 gradOracle θ₀ 2 = WithLp.toLp 2 ![0, 9] := by
    have h1 : sgdRollout 1 gradOracle θ₀ 1 = WithLp.toLp 2 ![0, -3] := by
      rw [sgdRollout_succ, sgdRollout_zero, hg0]; apply fin2_eq_of_coords <;> norm_num [θ₀, g₀]
    rw [sgdRollout_succ, h1]; apply fin2_eq_of_coords <;> norm_num [gradOracle]
  have hne : s₂.1 ≠ sgdRollout 1 gradOracle θ₀ 2 := by
    rw [hs2_1, hvan]; intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  exact ⟨hs1_1, hs1_2, hs2_1, hs2_2, hne⟩

/-- Concrete `Fin 2` trajectory witness for `adamcAlgorithmRollout` on
`f(x) = x 0 ^ 2 / 2 + 2 * x 1 ^ 2` with `C = 1`, `decay = 1 / 2`, `useMean = true`,
`cfg = { lr := 1 / 2, beta1 := 1 / 2, beta2 := 1 / 2, eps := 1 / 2 }`, and `θ₀ = ![1, 1]`:
step `0` inserts `g₀ = ![1, 4]` into the empty buffer, step `1` triggers priority replacement by
`g₁ = ![3 / 4, 12 / 5]` under the Euclidean `ℓ₂` norm, and the step-`2` `firstMoment` differs
from vanilla `Optimization.adamRollout`. -/
theorem adamcAlgorithmRollout_fin2_witness :
    let cfg : Optimization.AdamParams :=
      { lr := 1 / 2, beta1 := 1 / 2, beta2 := 1 / 2, eps := 1 / 2 }
    let gradOracle : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ x ↦ ![x 0, 4 * x 1]
    let θ₀ : Fin 2 → ℝ := ![1, 1]
    let st₀ := Optimization.AdamState.init θ₀
    let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 4]
    let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 12 / 5]
    let r₁ := adamcAlgorithmRollout cfg 1 (1 / 2) true gradOracle st₀ 1
    let r₂ := adamcAlgorithmRollout cfg 1 (1 / 2) true gradOracle st₀ 2
    cfg.IsAdmissible ∧ r₁.1.params 0 = 3 / 4 ∧ r₁.1.params 1 = 3 / 5 ∧
      r₁.2 = [⟨(1 / 2 : ℝ) * ‖g₀‖, g₀⟩] ∧ r₂.2 = [⟨(1 / 2 : ℝ) * ‖g₁‖, g₁⟩] ∧
      r₂.1.firstMoment 0 = 9 / 16 ∧ r₂.1.firstMoment 1 = 21 / 10 ∧
      r₂.1.firstMoment 0 ≠ (Optimization.adamRollout cfg gradOracle 2 st₀).firstMoment 0 := by
  intro cfg gradOracle θ₀ st₀ g₀ g₁ r₁ r₂
  have hcfg : cfg.IsAdmissible := by rw [Optimization.AdamParams.isAdmissible_iff]; norm_num [cfg]
  have hp1_aux : ∀ i : Fin 2, r₁.1.params i = θ₀ i - cfg.lr *
      (((1 / 2 : ℝ) * gradOracle 0 θ₀ i) / (|(1 / 2 : ℝ) * gradOracle 0 θ₀ i| + cfg.eps)) := by
    intro i
    simp only [r₁, adamcAlgorithmRollout_succ, adamcAlgorithmRollout_zero, adamcAlgorithmStep_fst,
      bufferGrads_apply, List.map_nil, adamcStep_def, aggrSelect_true, aggrMean_apply,
      List.sum_nil, add_zero, st₀]
    rw [Optimization.adamStep_init_params cfg θ₀ _ i (by norm_num [cfg]) (by norm_num [cfg])]
    norm_num [cfg, gradOracle, θ₀]
  have hp1_0 : r₁.1.params 0 = 3 / 4 := by rw [hp1_aux 0]; norm_num [cfg, gradOracle, θ₀]
  have hp1_1 : r₁.1.params 1 = 3 / 5 := by rw [hp1_aux 1]; norm_num [cfg, gradOracle, θ₀]
  have hm1 : ∀ i : Fin 2, r₁.1.firstMoment i = (1 / 4 : ℝ) * gradOracle 0 θ₀ i := fun i ↦ by
    simp only [r₁, adamcAlgorithmRollout_succ, adamcAlgorithmRollout_zero, adamcAlgorithmStep_fst,
      adamcStep_firstMoment, bufferGrads_apply, List.map_nil, aggrSelect_true, aggrMean_apply,
      List.sum_nil, add_zero, st₀, Optimization.AdamState.init_firstMoment,
      Optimization.AdamState.init_step, Optimization.AdamState.init_params, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul, cfg]; ring
  have hg0 : WithLp.toLp 2 (gradOracle st₀.step st₀.params) = g₀ := by
    ext i; fin_cases i <;> simp [st₀, gradOracle, θ₀, g₀]
  have hr1_2 : r₁.2 = [⟨(1 / 2 : ℝ) * ‖g₀‖, g₀⟩] := by simp [r₁, hg0]
  have hg1_eq : gradOracle r₁.1.step r₁.1.params = ![3 / 4, 12 / 5] := by
    ext i; fin_cases i
    · dsimp [gradOracle]; rw [hp1_0]
    · dsimp [gradOracle]; rw [hp1_1]; norm_num
  have hlt : minProxyNorm r₁.2 < ‖WithLp.toLp 2 (gradOracle r₁.1.step r₁.1.params)‖ := by
    rw [hr1_2, minProxyNorm_singleton, hg1_eq]; exact fin2_toLp_norm_lt (by norm_num)
  have hr2_2 : r₂.2 = [⟨(1 / 2 : ℝ) * ‖g₁‖, g₁⟩] := by
    rw [show r₂ = adamcAlgorithmStep cfg 1 (1 / 2) true gradOracle r₁ from rfl,
      adamcAlgorithmStep_snd]
    have hlen : r₁.2.length = 1 := by rw [hr1_2]; rfl
    rw [bufferStep_apply, bufferInsert_of_le_of_lt Nat.one_ne_zero hlen.ge hlt, hr1_2,
      minProxyNorm_singleton, replaceFirstMin_cons_of_eq _ rfl, hg1_eq]; simp [g₁]
  have hm2 (i : Fin 2) : r₂.1.firstMoment i =
      (1 / 2 : ℝ) * r₁.1.firstMoment i +
        (1 / 4 : ℝ) * ((![3 / 4, 12 / 5] : Fin 2 → ℝ) i + g₀.ofLp i) := by
    rw [show r₂ = adamcAlgorithmStep cfg 1 (1 / 2) true gradOracle r₁ from rfl,
      adamcAlgorithmStep_fst, adamcStep_firstMoment, hr1_2, hg1_eq]
    fin_cases i <;> simp [cfg, g₀] <;> ring
  have hm2_0 : r₂.1.firstMoment 0 = 9 / 16 := by rw [hm2 0, hm1 0]; norm_num [gradOracle, θ₀, g₀]
  have hm2_1 : r₂.1.firstMoment 1 = 21 / 10 := by rw [hm2 1, hm1 1]; norm_num [gradOracle, θ₀, g₀]
  have hvan_0 : (Optimization.adamRollout cfg gradOracle 2 st₀).firstMoment 0 = 7 / 12 := by
    have hv1_0 : (Optimization.adamRollout cfg gradOracle 1 st₀).params 0 = 2 / 3 := by
      simp only [Optimization.adamRollout_succ, Optimization.adamRollout_zero, st₀]
      rw [Optimization.adamStep_init_params cfg θ₀ _ 0 (by norm_num [cfg]) (by norm_num [cfg])]
      norm_num [cfg, gradOracle, θ₀]
    have hvm1_0 : (Optimization.adamRollout cfg gradOracle 1 st₀).firstMoment 0 = 1 / 2 := by
      simp [st₀, cfg, gradOracle, θ₀]; norm_num
    rw [Optimization.adamRollout_succ, Optimization.adamStep_firstMoment, hvm1_0]
    simp only [Optimization.adamRollout_step, Optimization.AdamState.init_step, st₀, gradOracle,
      Matrix.cons_val_zero, hv1_0, cfg]; norm_num
  have hne :
      r₂.1.firstMoment 0 ≠ (Optimization.adamRollout cfg gradOracle 2 st₀).firstMoment 0 := by
    rw [hm2_0, hvan_0]; norm_num
  exact ⟨hcfg, hp1_0, hp1_1, hr1_2, hr2_2, hm2_0, hm2_1, hne⟩

end TrajectoryWitnesses

end Papers.arxiv_2106_10708
