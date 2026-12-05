module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_12929.StepLemmas

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# RMAPD Consensus Error Bounds (Lemma 3)

Formalization of the primal and dual consensus disagreement bounds (`Lemma 3`, ``)
for Algorithm 1 (RMAPD) from Koppel, Bedi, Ganguly, and Aggarwal (`arXiv:2110.12929`):

1. **Primal increment and value consensus error** (`dist_mean` (i)): conditional second-moment bound
   `E[‖d_i^{t+1}‖_2^2 | F_t] ≤ (2 / η) * α^2`, nonexpansive transfer to `q_i^t`, stacked `PiLp 2`
   increment bound `E[‖q^t‖ | F_t] ≤ √(2 / η) * √n * |α|`, and expected value consensus error
   `E[‖δ^t‖] ≤ √(2 / η) * √n * |α| * Z_t(Γ, ρ)` together with the `L¹` average agent bound
   `E[n⁻¹ ∑ i, ‖v_i^t - v̄^t‖₁] ≤ √(2 / η) * √|S| * |α| * Z_t(Γ, ρ)`.
2. **Dual increment and occupancy consensus error** (`dist_mean` (ii)): KL contraction + Pinsker
   bound `‖q̃_i^t‖₁^2 ≤ ∑ sa, μ̃_i^t(sa) * (Δ_i^{t+1}(sa))^2`, Lemma 6 transfer giving
   `E[‖q̃^t‖ | F_t] ≤ 2 * (4 tMix + 1) * |β| * √(|S| * |A|) * √n`, and expected occupancy
   consensus error `E[‖δ̄^t‖] ≤ 2 * (4 tMix + 1) * |β| * √(|S| * |A|) * √n * Z_t(Γ, ρ)` together
   with `E[n⁻¹ ∑ i, ‖μ_i^t - μ̄^t‖₁] ≤ 2 * (4 tMix + 1) * |β| * (|S| * |A|) * Z_t(Γ, ρ)`.

## Source correspondence

* `appendix.tex` (``, ``, ``,
  ``): `condExp_sum_sq_rmapdPrimalGrad_le`,
  `condExp_norm_vIncVec_le`, `integral_norm_vConsensusErr_le`,
  `integral_mean_l1_rmapdValue_sub_le`, `condExp_norm_muIncVec_le`,
  `integral_norm_muConsensusErr_le`, `integral_mean_l1_rmapdOccupancy_sub_le`.

## Formalization Notes

* `appendix.tex` lines 315–322 drops the `1 / η` factor from `μ_i^t(s,a) / μ̃_i^t(s,a) ≤ 1 / η` when
  bounding `E[‖d_i^{t+1}‖^2 | F_t]`, writing `4 α^2` instead of `(2 / η) α^2`.
* `appendix.tex` (``, lines 49, 60, 412, 512) writes `E[‖δ^{t+1}‖ | F_t]` and
  `E[‖δ^t‖ | F_t]` despite earlier increments `q^0, ..., q^{t-1}` being `F_t`-measurable; the
  unconditional expectation `E[‖δ^t‖]` (obtained via iterated conditional expectations) holds with
  the exact constant and matches how Theorem 1 invokes Lemma 3.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2110_12929

section Helpers

private lemma condExp_le_sqrt_of_condExp_sq_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) μ) {C : ℝ}
    (hbound : μ[fun ω ↦ (f ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ C) :
    μ[f | m] ≤ᵐ[μ] fun _ ↦ Real.sqrt C := by
  have hj := Integrable.norm_condExp_rpow_le (m := m) (mα := m₀) (μ := μ) (f := f) (p := (2 : ℝ))
    (by norm_num) (by simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hf_sq)
  filter_upwards [hj, hbound] with ω h1 h2
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at h1
  exact Real.le_sqrt_of_sq_le (h1.trans h2)

lemma integrable_of_dependsOn_frestrictLe {ι S : Type*} {A : ι → Type*} [Finite ι] [Finite S]
    [∀ i, Finite (A i)] [Nonempty S] [∀ i, Nonempty (A i)] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {μ : Measure (ℕ → AgentStep ι S A)}
    [IsFiniteMeasure μ] (t : ℕ) (f : (ℕ → AgentStep ι S A) → ℝ)
    (hf : ∀ ω₁ ω₂,
      frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω₁ =
        frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω₂ → f ω₁ = f ω₂) :
    Integrable f μ := by
  classical
  let s₀ : AgentStep ι S A :=
    fun _ ↦ (Classical.arbitrary S, Classical.arbitrary (JointAction A), Classical.arbitrary S)
  let extPrefix : ((_ : Iic t) → AgentStep ι S A) → ℕ → AgentStep ι S A :=
    fun h k ↦ if hk : k ≤ t then h ⟨k, mem_Iic.2 hk⟩ else s₀
  let g : ((_ : Iic t) → AgentStep ι S A) → ℝ := fun h ↦ f (extPrefix h)
  have heq : f = fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) := by
    ext ω
    refine hf ω (extPrefix (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)) ?_
    funext k; dsimp only [extPrefix, frestrictLe]; simp [mem_Iic.mp k.2]
  rw [heq]
  exact integrable_piLE_comp t g

private lemma frestrictLe_eq_of_succ {α : Type*} {t : ℕ} {ω₁ ω₂ : ℕ → α}
    (h : frestrictLe (π := fun _ : ℕ ↦ α) (t + 1) ω₁ =
      frestrictLe (π := fun _ : ℕ ↦ α) (t + 1) ω₂) :
    frestrictLe (π := fun _ : ℕ ↦ α) t ω₁ = frestrictLe (π := fun _ : ℕ ↦ α) t ω₂ :=
  funext fun ⟨k, hk⟩ ↦ congrFun h ⟨k, mem_Iic.2 ((mem_Iic.1 hk).trans t.le_succ)⟩

lemma consensusVec_mem_valueBoundSet {ι S : Type*} [Fintype ι] [DecidableEq ι]
    {Wmat : Matrix ι ι ℝ} (hW : Wmat ∈ doublyStochastic ℝ ι) {tMix : ℕ} {v : ι → S → ℝ}
    (hv : ∀ i, v i ∈ valueBoundSet tMix) (i : ι) :
    consensusVec Wmat v i ∈ valueBoundSet tMix := by
  intro s
  rw [consensusVec_apply]
  calc |∑ j : ι, Wmat i j * v j s|
      ≤ ∑ j : ι, |Wmat i j * v j s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, Wmat i j * |v j s| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hW)]
    _ ≤ ∑ j : ι, Wmat i j * (2 * (tMix : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hv j s) (nonneg_of_mem_doublyStochastic hW)
    _ = 2 * (tMix : ℝ) := by
        rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]

end Helpers

section PrimalConsensus

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

/-- Pathwise squared-norm contraction from `d_i^{t+1}` to `q_i^t = v_i^{t+1} - ṽ_i^t`. -/
theorem sum_sq_rmapdValueIncrement_le (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) :
    ∑ s : S, (rmapdValueIncrement rStep W τ tMix α β t ω i s) ^ 2 ≤
      ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 := by
  let vtilde := rmapdConsensusValue rStep W τ tMix α β t ω i
  have hvtilde_mem : vtilde ∈ valueBoundSet tMix :=
    consensusVec_mem_valueBoundSet (hW.doublyStochastic t)
      (rmapdValue_mem_valueBoundSet hW hτ tMix α β t ω) i
  have h1 := sum_sq_projValueSet_sub_le tMix
    (fun s ↦ vtilde s + rmapdPrimalGrad rStep W τ tMix α β t ω i s) hvtilde_mem
  have hL (s : S) :
      projValueSet tMix (fun u ↦ vtilde u + rmapdPrimalGrad rStep W τ tMix α β t ω i u) s -
          vtilde s =
        rmapdValueIncrement rStep W τ tMix α β t ω i s := by
    rw [rmapdValueIncrement_apply, rmapdValue_succ]
  have hR (s : S) :
      vtilde s + rmapdPrimalGrad rStep W τ tMix α β t ω i s - vtilde s =
        rmapdPrimalGrad rStep W τ tMix α β t ω i s := by ring
  simpa only [hL, hR] using h1

/-- Conditional second-moment bound `E[‖d_i^{t+1}‖₂² | F_t] ≤ (2 / η) * α²`. -/
theorem condExp_sum_sq_rmapdPrimalGrad_le [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (i : ι) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] ≤ᵐ[
        rmapdLaw P hP rStep hW hτ tMix α β]
      fun _ ↦ (2 / η) * α ^ 2 := by
  let g : ((_ : Iic t) → AgentStep ι S A) → S × JointAction A × S → ℝ := fun h u ↦
    let st := rmapdPrefixState rStep W τ tMix α β t h
    ∑ s : S, (primalGrad α st.1 (consensusVec (W t) st.1) (fun _ ↦ u) i s) ^ 2
  have heq : (fun ω ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2) =
      fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1) i) := by
    ext ω; dsimp only [g]
    rw [rmapdPrimalGrad_def, rmapdConsensusOccupancy_def, rmapdOccupancy_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [primalGrad_apply]
  rw [heq]
  filter_upwards [condExp_rmapd_agent_step P hP rStep hW hτ tMix α β t i g] with ω hω
  rw [hω]
  let μ := rmapdOccupancy rStep W τ tMix α β t ω
  let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω
  have hμ_mem (j : ι) : μ j ∈ occupancySet τ := rmapdOccupancy_mem_occupancySet hW hτ tMix α β t ω j
  have hμtilde_pos (sa : S × JointAction A) : 0 < μtilde i sa :=
    rmapdConsensusOccupancy_pos hW hτ tMix α β t ω i sa
  have hratio (sa : S × JointAction A) : μ i sa / μtilde i sa ≤ η⁻¹ := by
    have hdom : μ i sa ≤ η⁻¹ * μtilde i sa :=
      self_le_inv_eta_mul_consensusVec (hW.doublyStochastic t) hW.eta_pos
        (hW.diag_ge t) (fun j sa' ↦ (hμ_mem j).1 sa') i sa
    exact (div_le_iff₀ (hμtilde_pos sa)).mpr (by simpa only [mul_comm] using hdom)
  have hterm (s₀ : S) (a₀ : JointAction A) (s₁ : S) :
      μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁) ≤
        μ i (s₀, a₀) * P s₀ a₀ s₁ * ((2 / η) * α ^ 2) := by
    have hsq := sum_sq_primalGrad_le α μ μtilde (fun _ ↦ (s₀, a₀, s₁)) i
    have hmul : μtilde i (s₀, a₀) * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) ^ 2 =
        μ i (s₀, a₀) * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) := by
      field_simp [(hμtilde_pos (s₀, a₀)).ne']
    have hbound : μtilde i (s₀, a₀) *
          (2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) ^ 2 * α ^ 2) ≤
        μ i (s₀, a₀) * ((2 / η) * α ^ 2) := by
      calc μtilde i (s₀, a₀) * (2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) ^ 2 * α ^ 2)
          = 2 * α ^ 2 * (μtilde i (s₀, a₀) * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) ^ 2) := by ring
        _ = 2 * α ^ 2 * (μ i (s₀, a₀) * (μ i (s₀, a₀) / μtilde i (s₀, a₀))) := by rw [hmul]
        _ ≤ 2 * α ^ 2 * (μ i (s₀, a₀) * η⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hratio (s₀, a₀)) ((hμ_mem i).1 _)) (by positivity)
        _ = μ i (s₀, a₀) * ((2 / η) * α ^ 2) := by ring
    calc μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
            g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁)
        ≤ μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
            (2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) ^ 2 * α ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (hμtilde_pos _).le (hP.nonneg _ _ _))
      _ = P s₀ a₀ s₁ * (μtilde i (s₀, a₀) *
            (2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) ^ 2 * α ^ 2)) := by ring
      _ ≤ P s₀ a₀ s₁ * (μ i (s₀, a₀) * ((2 / η) * α ^ 2)) :=
          mul_le_mul_of_nonneg_left hbound (hP.nonneg _ _ _)
      _ = μ i (s₀, a₀) * P s₀ a₀ s₁ * ((2 / η) * α ^ 2) := by ring
  calc ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
        μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁)
      ≤ ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
          μ i (s₀, a₀) * P s₀ a₀ s₁ * ((2 / η) * α ^ 2) :=
        Finset.sum_le_sum fun s₀ _ ↦ Finset.sum_le_sum fun a₀ _ ↦ Finset.sum_le_sum fun s₁ _ ↦
          hterm s₀ a₀ s₁
    _ = (∑ s₀ : S, ∑ a₀ : JointAction A, μ i (s₀, a₀) * ∑ s₁ : S, P s₀ a₀ s₁) *
          ((2 / η) * α ^ 2) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (2 / η) * α ^ 2 := by
        simp_rw [hP.sum_eq_one, mul_one, ← Fintype.sum_prod_type, (hμ_mem i).2.1, one_mul]

/-- Stacked `PiLp 2` value consensus increment vector `q^t(ω)` across all agents `ι` and states
`S`. -/
noncomputable def vIncVec (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (rmapdValueIncrement rStep W τ tMix α β t ω i)

/-- Stacked `PiLp 2` value iterate vector `v^t(ω)` across all agents `ι` and states `S`. -/
noncomputable def vStateVec (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (rmapdValue rStep W τ tMix α β t ω i)

/-- Stacked `PiLp 2` value consensus disagreement vector
`δ^t(ω) = v^t(ω) - ((1/n) e eᵀ ⊗ I) v^t(ω)`. -/
noncomputable def vConsensusErr (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ)
    (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ S :=
  Matrix.kronIdMap (1 - Matrix.completeConsensus ι) (vStateVec rStep W τ tMix α β t ω)

omit [Nonempty S] [∀ i, Nonempty (A i)] in
lemma vStateVec_succ (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    vStateVec rStep W τ tMix α β (t + 1) ω =
      Matrix.kronIdMap (W t) (vStateVec rStep W τ tMix α β t ω) +
        vIncVec rStep W τ tMix α β t ω := by
  ext i s
  simp only [vStateVec, vIncVec, Matrix.kronIdMap_apply, PiLp.add_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, rmapdValueIncrement_apply,
    rmapdConsensusValue_apply, consensusVec_apply]
  change rmapdValue rStep W τ tMix α β (t + 1) ω i s =
      (∑ j : ι, W t i j * rmapdValue rStep W τ tMix α β t ω j s) +
        (rmapdValue rStep W τ tMix α β (t + 1) ω i s -
          ∑ j : ι, W t i j * rmapdValue rStep W τ tMix α β t ω j s)
  ring

omit [Nonempty S] [∀ i, Nonempty (A i)] in
lemma vConsensusErr_apply (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (s : S) :
    vConsensusErr rStep W τ tMix α β t ω i s =
      rmapdValue rStep W τ tMix α β t ω i s - rmapdMeanValue rStep W τ tMix α β t ω s := by
  simp only [vConsensusErr, Matrix.kronIdMap_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.completeConsensus_apply, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vStateVec, WithLp.ofLp_sum, Finset.sum_apply,
    rmapdMeanValue_apply, agentMean_apply]

omit [Nonempty S] [∀ i, Nonempty (A i)] in
lemma norm_vConsensusErr_zero (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ)
    (τ : ℝ) (tMix : ℕ) (α β : ℝ) (ω : ℕ → AgentStep ι S A) :
    ‖vConsensusErr rStep W τ tMix α β 0 ω‖ = 0 := by
  have h0 : vConsensusErr rStep W τ tMix α β 0 ω = 0 := by
    ext i s; rw [vConsensusErr_apply, rmapdValue_zero, rmapdMeanValue_apply, agentMean_apply]
    simp [rmapdValue_zero]
  rw [h0, norm_zero]

/-- Conditional expectation bound on the stacked increment norm
`E[‖q^t‖ | F_t] ≤ √(2 / η) * √n * |α|`. -/
theorem condExp_norm_vIncVec_le [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ ‖vIncVec rStep W τ tMix α β t ω‖ |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] ≤ᵐ[
        rmapdLaw P hP rStep hW hτ tMix α β]
      fun _ ↦ Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  let m := Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t
  have hnorm_sq (ω : ℕ → AgentStep ι S A) :
      ‖vIncVec rStep W τ tMix α β t ω‖ ^ 2 ≤
        ∑ i : ι, ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖WithLp.toLp 2 (rmapdValueIncrement rStep W τ tMix α β t ω i)‖ ^ 2 ≤ _
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using
      sum_sq_rmapdValueIncrement_le rStep hW hτ tMix α β t ω i
  have hint_norm_sq : Integrable (fun ω ↦ ‖vIncVec rStep W τ tMix α β t ω‖ ^ 2) law :=
    integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
      have heq1 := rmapdValue_depends_frestrictLe rStep W τ tMix α β (t + 1) h
      have heq0 := rmapdValue_depends_frestrictLe rStep W τ tMix α β t (frestrictLe_eq_of_succ h)
      have hinc : rmapdValueIncrement rStep W τ tMix α β t ω₁ =
          rmapdValueIncrement rStep W τ tMix α β t ω₂ := by
        ext i s
        simp only [rmapdValueIncrement_apply, rmapdConsensusValue_apply, consensusVec_apply,
          heq1, heq0]
      simp only [vIncVec, hinc]
  have hint_pg (i : ι) :
      Integrable (fun ω ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2) law := by
    let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
      let st := rmapdPrefixState rStep W τ tMix α β t h
      ∑ s : S, (primalGrad α st.1 (consensusVec (W t) st.1) z i s) ^ 2
    exact integrable_piLE_step t gs
  have hcond_mono : law[fun ω ↦ ‖vIncVec rStep W τ tMix α β t ω‖ ^ 2 | m] ≤ᵐ[law]
      law[fun ω ↦ ∑ i : ι, ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 | m] :=
    condExp_mono hint_norm_sq (integrable_finsetSum _ fun i _ ↦ hint_pg i)
      (ae_of_all _ hnorm_sq)
  have hcond_sum :
      law[fun ω ↦ ∑ i : ι, ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 | m] =ᵐ[law]
        ∑ i : ι, law[fun ω ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 | m] := by
    have hfn : (fun ω ↦ ∑ i : ι, ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2) =
        ∑ i : ι, fun ω ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 := by
      ext ω; simp only [Finset.sum_apply]
    rw [hfn]
    exact condExp_finsetSum (s := Finset.univ) (μ := law) (fun i _ ↦ hint_pg i) m
  have h_all : ∀ᵐ ω ∂law, ∀ i : ι,
      law[fun x ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t x i s) ^ 2 | m] ω ≤
        (2 / η) * α ^ 2 :=
    ae_all_iff.2 fun i ↦ condExp_sum_sq_rmapdPrimalGrad_le P hP rStep hW hτ tMix α β t i
  have hcond_le : law[fun ω ↦ ‖vIncVec rStep W τ tMix α β t ω‖ ^ 2 | m] ≤ᵐ[law]
      fun _ ↦ (Fintype.card ι : ℝ) * ((2 / η) * α ^ 2) := by
    filter_upwards [hcond_mono, hcond_sum, h_all] with ω h1 h2 h3
    calc law[fun ω ↦ ‖vIncVec rStep W τ tMix α β t ω‖ ^ 2 | m] ω
        ≤ ∑ i : ι, law[fun x ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t x i s) ^ 2 | m] ω :=
          by simpa only [Finset.sum_apply] using h1.trans_eq h2
      _ ≤ ∑ _i : ι, (2 / η) * α ^ 2 := Finset.sum_le_sum fun i _ ↦ h3 i
      _ = (Fintype.card ι : ℝ) * ((2 / η) * α ^ 2) := by simp
  have hsqrt : Real.sqrt ((Fintype.card ι : ℝ) * ((2 / η) * α ^ 2)) =
      Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| := by
    have hη := hW.eta_pos
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    ring
  have hsqrt_le := condExp_le_sqrt_of_condExp_sq_le (m₀ := MeasurableSpace.pi) m
    (f := fun ω ↦ ‖vIncVec rStep W τ tMix α β t ω‖) hint_norm_sq hcond_le
  filter_upwards [hsqrt_le] with ω hω
  exact hω.trans_eq hsqrt

lemma integrable_norm_vIncVec [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ ‖vIncVec rStep W τ tMix α β t ω‖)
      (rmapdLaw P hP rStep hW hτ tMix α β) :=
  integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
    have heq1 := rmapdValue_depends_frestrictLe rStep W τ tMix α β (t + 1) h
    have heq0 := rmapdValue_depends_frestrictLe rStep W τ tMix α β t (frestrictLe_eq_of_succ h)
    have hinc : rmapdValueIncrement rStep W τ tMix α β t ω₁ =
        rmapdValueIncrement rStep W τ tMix α β t ω₂ := by
      ext i s; simp only [rmapdValueIncrement_apply, rmapdConsensusValue_apply, consensusVec_apply,
        heq1, heq0]
    simp only [vIncVec, hinc]

lemma integrable_norm_vConsensusErr [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ ‖vConsensusErr rStep W τ tMix α β t ω‖)
      (rmapdLaw P hP rStep hW hτ tMix α β) :=
  integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
    have heq := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
    have hvec : vStateVec rStep W τ tMix α β t ω₁ = vStateVec rStep W τ tMix α β t ω₂ := by
      ext i s; simp only [vStateVec, PiLp.toLp_apply, heq]
    simp only [vConsensusErr, hvec]

/-- **Lemma 3(i) (`dist_mean`)**: expected `PiLp 2` value consensus error bound
`E[‖δ^t‖] ≤ √(2 / η) * √n * |α| * Z_t(Γ, ρ)`. -/
theorem integral_norm_vConsensusErr_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    ∫ ω, ‖vConsensusErr rStep W τ tMix α β t ω‖ ∂(rmapdLaw P hP rStep hW hτ tMix α β) ≤
      Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| * partialNetworkConst ι B η t := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  have hinc_int (r : ℕ) :
      ∫ ω, ‖vIncVec rStep W τ tMix α β r ω‖ ∂law ≤
        Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| := by
    rw [← integral_condExp (Filtration.piLE.le r)]
    calc ∫ ω, law[fun ω' ↦ ‖vIncVec rStep W τ tMix α β r ω'‖ | Filtration.piLE r] ω ∂law
        ≤ ∫ _ω, Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| ∂law :=
          integral_mono_ae integrable_condExp (integrable_const _)
            (condExp_norm_vIncVec_le P hP rStep hW hτ tMix α β r)
      _ = Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| := by simp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp_rw [norm_vConsensusErr_zero, integral_zero]
    have hη := hW.eta_pos
    have hZ := zero_lt_partialNetworkConst (ι := ι) hW.one_le hW.eta_pos hW.eta_lt_one 0
    positivity
  · have hgam_nn : 0 ≤ gammaConst ι η := le_trans zero_le_one
      (one_le_gammaConst hW.eta_pos hW.eta_lt_one)
    have hrho_nn : 0 ≤ rhoConst ι B η := (zero_lt_rhoConst hW.eta_pos hW.eta_lt_one).le
    have hpt (ω : ℕ → AgentStep ι S A) :
        ‖vConsensusErr rStep W τ tMix α β t ω‖ ≤
          ‖vIncVec rStep W τ tMix α β (t - 1) ω‖ +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                ‖vIncVec rStep W τ tMix α β r ω‖ := by
      have h0 : Matrix.kronIdMap (1 - Matrix.completeConsensus ι)
          (vStateVec rStep W τ tMix α β 0 ω) = 0 := by
        have hv0 : vConsensusErr rStep W τ tMix α β 0 ω = 0 := by
          ext i s; rw [vConsensusErr_apply, rmapdValue_zero, rmapdMeanValue_apply, agentMean_apply]
          simp [rmapdValue_zero]
        exact hv0
      exact (norm_consensusDiff_le_sum_partial hW
        (fun k ↦ vStateVec rStep W τ tMix α β k ω)
        (fun k ↦ vIncVec rStep W τ tMix α β k ω)
        (fun k ↦ vStateVec_succ rStep W τ tMix α β k ω) h0).2 ht
    have hint_rhs :
        Integrable (fun ω ↦ ‖vIncVec rStep W τ tMix α β (t - 1) ω‖ +
          ∑ r ∈ Finset.range (t - 1),
            gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
              ‖vIncVec rStep W τ tMix α β r ω‖) law :=
      (integrable_norm_vIncVec P hP rStep hW hτ tMix α β (t - 1)).add
        (integrable_finsetSum _ fun r _ ↦
          (integrable_norm_vIncVec P hP rStep hW hτ tMix α β r).const_mul _)
    calc ∫ ω, ‖vConsensusErr rStep W τ tMix α β t ω‖ ∂law
        ≤ ∫ ω, (‖vIncVec rStep W τ tMix α β (t - 1) ω‖ +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                ‖vIncVec rStep W τ tMix α β r ω‖) ∂law :=
          integral_mono (integrable_norm_vConsensusErr P hP rStep hW hτ tMix α β t) hint_rhs hpt
      _ = ∫ ω, ‖vIncVec rStep W τ tMix α β (t - 1) ω‖ ∂law +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                ∫ ω, ‖vIncVec rStep W τ tMix α β r ω‖ ∂law := by
          rw [integral_add (integrable_norm_vIncVec P hP rStep hW hτ tMix α β (t - 1))
              (integrable_finsetSum _ fun r _ ↦
                (integrable_norm_vIncVec P hP rStep hW hτ tMix α β r).const_mul _),
            integral_finsetSum _ fun r _ ↦
              (integrable_norm_vIncVec P hP rStep hW hτ tMix α β r).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
      _ ≤ Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                (Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α|) :=
          add_le_add (hinc_int (t - 1)) (Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hinc_int r) (mul_nonneg hgam_nn (pow_nonneg hrho_nn _)))
      _ = (Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α|) *
            (1 + ∑ r ∈ Finset.range (t - 1), gammaConst ι η * rhoConst ι B η ^ (t - 2 - r)) := by
          rw [← Finset.sum_mul]; ring
      _ = Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| *
            partialNetworkConst ι B η t := by
          rw [one_add_sum_gamma_mul_rho_eq hW.one_le hW.eta_pos hW.eta_lt_one ht]

/-- Expected agent-averaged `L¹` value consensus error
`E[n⁻¹ ∑ i, ∑ s, |v_i^t(s) - v̄^t(s)|] ≤ √(2 / η) * √|S| * |α| * Z_t(Γ, ρ)`. -/
theorem integral_mean_l1_rmapdValue_sub_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        |rmapdValue rStep W τ tMix α β t ω i s - rmapdMeanValue rStep W τ tMix α β t ω s|
        ∂(rmapdLaw P hP rStep hW hτ tMix α β) ≤
      Real.sqrt (2 / η) * Real.sqrt (Fintype.card S : ℝ) * |α| * partialNetworkConst ι B η t := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrtN : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hpt (ω : ℕ → AgentStep ι S A) :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          |rmapdValue rStep W τ tMix α β t ω i s - rmapdMeanValue rStep W τ tMix α β t ω s| ≤
        (Real.sqrt (Fintype.card S : ℝ) / Real.sqrt (Fintype.card ι : ℝ)) *
          ‖vConsensusErr rStep W τ tMix α β t ω‖ := by
    have hsum1 : ∑ i : ι, ∑ s : S,
          |rmapdValue rStep W τ tMix α β t ω i s - rmapdMeanValue rStep W τ tMix α β t ω s| ≤
        Real.sqrt (Fintype.card S : ℝ) *
          ∑ i : ι, ‖vConsensusErr rStep W τ tMix α β t ω i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := sum_abs_le_sqrt_card_mul_norm_euclidean
        (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s - rmapdMeanValue rStep W τ tMix α β t ω s)
      have heq_norm : ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖ =
          ‖vConsensusErr rStep W τ tMix α β t ω i‖ := by
        congr 1; ext s; simp [vConsensusErr_apply]
      rwa [heq_norm] at hi
    have hsum2 : ∑ i : ι, ‖vConsensusErr rStep W τ tMix α β t ω i‖ ≤
        Real.sqrt (Fintype.card ι : ℝ) * ‖vConsensusErr rStep W τ tMix α β t ω‖ :=
      sum_norm_piLp_le_sqrt_card_mul_norm _
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          |rmapdValue rStep W τ tMix α β t ω i s - rmapdMeanValue rStep W τ tMix α β t ω s|
        ≤ (Fintype.card ι : ℝ)⁻¹ * (Real.sqrt (Fintype.card S : ℝ) *
            (Real.sqrt (Fintype.card ι : ℝ) * ‖vConsensusErr rStep W τ tMix α β t ω‖)) :=
          mul_le_mul_of_nonneg_left
            (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (Real.sqrt_nonneg _)))
            (by positivity)
      _ = (Real.sqrt (Fintype.card S : ℝ) / Real.sqrt (Fintype.card ι : ℝ)) *
            ‖vConsensusErr rStep W τ tMix α β t ω‖ *
            ((Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ)) /
              (Fintype.card ι : ℝ)) := by field_simp [hsqrtN, hN_pos.ne']
      _ = (Real.sqrt (Fintype.card S : ℝ) / Real.sqrt (Fintype.card ι : ℝ)) *
            ‖vConsensusErr rStep W τ tMix α β t ω‖ := by
          rw [Real.mul_self_sqrt hN_pos.le, div_self hN_pos.ne', mul_one]
  have hint_l1 :
      Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        |rmapdValue rStep W τ tMix α β t ω i s - rmapdMeanValue rStep W τ tMix α β t ω s|) law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have heq := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdMeanValue_apply, agentMean_apply, heq]
  calc ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        |rmapdValue rStep W τ tMix α β t ω i s - rmapdMeanValue rStep W τ tMix α β t ω s| ∂law
      ≤ ∫ ω, (Real.sqrt (Fintype.card S : ℝ) / Real.sqrt (Fintype.card ι : ℝ)) *
          ‖vConsensusErr rStep W τ tMix α β t ω‖ ∂law :=
        integral_mono hint_l1
          ((integrable_norm_vConsensusErr P hP rStep hW hτ tMix α β t).const_mul _) hpt
    _ = (Real.sqrt (Fintype.card S : ℝ) / Real.sqrt (Fintype.card ι : ℝ)) *
          ∫ ω, ‖vConsensusErr rStep W τ tMix α β t ω‖ ∂law := integral_const_mul _ _
    _ ≤ (Real.sqrt (Fintype.card S : ℝ) / Real.sqrt (Fintype.card ι : ℝ)) *
          (Real.sqrt (2 / η) * Real.sqrt (Fintype.card ι : ℝ) * |α| *
            partialNetworkConst ι B η t) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_vConsensusErr_le P hP rStep hW hτ tMix α β t) (by positivity)
    _ = Real.sqrt (2 / η) * Real.sqrt (Fintype.card S : ℝ) * |α| *
          partialNetworkConst ι B η t := by field_simp [hsqrtN]

end PrimalConsensus

section DualConsensus

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

/-- Pathwise quadratic KL+Pinsker bound for `q̃_i^t = μ_i^{t+1} - μ̃_i^t`:
`(∑ sa, |q̃_i^t(sa)|)² ≤ ∑ sa, μ̃_i^t(sa) * (Δ_i^{t+1}(sa))²`. -/
theorem sum_abs_rmapdOccupancyIncrement_sq_le
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) :
    (∑ sa : S × JointAction A, |rmapdOccupancyIncrement rStep W τ tMix α β t ω i sa|) ^ 2 ≤
      ∑ sa : S × JointAction A,
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa *
          (rmapdDualGrad rStep W τ tMix α β t ω i sa) ^ 2 := by
  let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω i
  let μnext := rmapdOccupancy rStep W τ tMix α β (t + 1) ω i
  let Δ := rmapdDualGrad rStep W τ tMix α β t ω i
  let ν := mirrorAscentUnproj μtilde Δ
  have hμtilde_mem : μtilde ∈ occupancySet τ :=
    rmapdConsensusOccupancy_mem_occupancySet hW hτ tMix α β t ω i
  have hμtilde_pos (sa : S × JointAction A) : 0 < μtilde sa :=
    rmapdConsensusOccupancy_pos hW hτ tMix α β t ω i sa
  have hμnext_mem : μnext ∈ occupancySet τ :=
    rmapdOccupancy_mem_occupancySet hW hτ tMix α β (t + 1) ω i
  have hμnext_pos (sa : S × JointAction A) : 0 < μnext sa :=
    rmapdOccupancy_pos hW hτ tMix α β (t + 1) ω i sa
  have hpinsker : (∑ sa : S × JointAction A, |μnext sa - μtilde sa|) ^ 2 ≤
      2 * InformationTheory.discreteKLDiv μtilde μnext := by
    have h1 := sum_abs_sub_sq_le_two_mul_discreteKLDiv
      (isProbDist_of_mem_occupancySet hμtilde_mem) (isProbDist_of_mem_occupancySet hμnext_mem)
      hμnext_pos
    simpa only [abs_sub_comm] using h1
  have hproj : InformationTheory.discreteKLDiv μtilde μnext ≤
      InformationTheory.discreteKLDiv μtilde ν := by
    change InformationTheory.discreteKLDiv μtilde (projKLOccupancy τ ν) ≤
      InformationTheory.discreteKLDiv μtilde ν
    exact discreteKLDiv_projKLOccupancy_le hτ (fun sa ↦ mirrorAscentUnproj_pos hμtilde_pos Δ sa)
      (sum_mirrorAscentUnproj hμtilde_pos Δ) hμtilde_mem
  have hZ_pos : 0 < mirrorNormalizer μtilde Δ := mirrorNormalizer_pos hμtilde_pos Δ
  have hv_mem : rmapdValue rStep W τ tMix α β t ω i ∈ valueBoundSet tMix :=
    rmapdValue_mem_valueBoundSet hW hτ tMix α β t ω i
  have hZ_le : mirrorNormalizer μtilde Δ ≤
      1 + ∑ sa : S × JointAction A, μtilde sa * Δ sa +
        2⁻¹ * ∑ sa : S × JointAction A, μtilde sa * (Δ sa) ^ 2 := by
    calc mirrorNormalizer μtilde Δ
        = ∑ sa : S × JointAction A, μtilde sa * Real.exp (Δ sa) := rfl
      _ ≤ ∑ sa : S × JointAction A, μtilde sa * (1 + Δ sa + (Δ sa) ^ 2 / 2) :=
          Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_one_add_add_sq_div_two_of_nonpos
              (dualGrad_nonpos hβ (fun sa' ↦ (hμtilde_pos sa').le) hv_mem hr (ω (t + 1)) sa))
            (hμtilde_pos sa).le
      _ = 1 + ∑ sa : S × JointAction A, μtilde sa * Δ sa +
            2⁻¹ * ∑ sa : S × JointAction A, μtilde sa * (Δ sa) ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hμtilde_mem.2.1, div_eq_mul_inv]
          rw [Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun sa _ ↦ by ring
  have hlogZ : Real.log (mirrorNormalizer μtilde Δ) ≤
      ∑ sa : S × JointAction A, μtilde sa * Δ sa +
        2⁻¹ * ∑ sa : S × JointAction A, μtilde sa * (Δ sa) ^ 2 :=
    (Real.log_le_sub_one_of_pos hZ_pos).trans (by linarith)
  have hkl_nu : InformationTheory.discreteKLDiv μtilde ν =
      Real.log (mirrorNormalizer μtilde Δ) - ∑ sa : S × JointAction A, μtilde sa * Δ sa := by
    rw [InformationTheory.discreteKLDiv_def]
    have hterm (sa : S × JointAction A) :
        (if μtilde sa = 0 then 0 else μtilde sa * Real.log (μtilde sa / ν sa)) =
          μtilde sa * Real.log (mirrorNormalizer μtilde Δ) - μtilde sa * Δ sa := by
      have hne : μtilde sa ≠ 0 := (hμtilde_pos sa).ne'
      simp only [hne, ↓reduceIte, ν, mirrorAscentUnproj_apply]
      have hlog : Real.log (μtilde sa / (μtilde sa * Real.exp (Δ sa) / mirrorNormalizer μtilde Δ)) =
          Real.log (mirrorNormalizer μtilde Δ) - Δ sa := by
        rw [div_div_eq_mul_div,
          Real.log_div (mul_pos (hμtilde_pos sa) hZ_pos).ne'
            (mul_pos (hμtilde_pos sa) (Real.exp_pos _)).ne',
          Real.log_mul (hμtilde_pos sa).ne' hZ_pos.ne',
          Real.log_mul (hμtilde_pos sa).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      rw [hlog, mul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hμtilde_mem.2.1, one_mul]
  calc (∑ sa : S × JointAction A, |rmapdOccupancyIncrement rStep W τ tMix α β t ω i sa|) ^ 2
      = (∑ sa : S × JointAction A, |μnext sa - μtilde sa|) ^ 2 := rfl
    _ ≤ 2 * InformationTheory.discreteKLDiv μtilde μnext := hpinsker
    _ ≤ 2 * InformationTheory.discreteKLDiv μtilde ν :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
    _ ≤ 2 * (2⁻¹ * ∑ sa : S × JointAction A, μtilde sa * (Δ sa) ^ 2) := by
        rw [hkl_nu]; linarith
    _ = ∑ sa : S × JointAction A, μtilde sa * (Δ sa) ^ 2 := by ring

/-- Stacked `PiLp 2` occupancy consensus increment vector `q̃^t(ω)` across all agents `ι`. -/
noncomputable def muIncVec (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ (S × JointAction A) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (rmapdOccupancyIncrement rStep W τ tMix α β t ω i)

/-- Stacked `PiLp 2` occupancy iterate vector `μ^t(ω)` across all agents `ι`. -/
noncomputable def muStateVec (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ (S × JointAction A) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (rmapdOccupancy rStep W τ tMix α β t ω i)

/-- Stacked `PiLp 2` occupancy consensus disagreement vector
`δ̄^t(ω) = μ^t(ω) - ((1/n) e eᵀ ⊗ I) μ^t(ω)`. -/
noncomputable def muConsensusErr (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ)
    (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ (S × JointAction A) :=
  Matrix.kronIdMap (1 - Matrix.completeConsensus ι) (muStateVec rStep W τ tMix α β t ω)

omit [Nonempty S] [∀ i, Nonempty (A i)] in
lemma muStateVec_succ (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    muStateVec rStep W τ tMix α β (t + 1) ω =
      Matrix.kronIdMap (W t) (muStateVec rStep W τ tMix α β t ω) +
        muIncVec rStep W τ tMix α β t ω := by
  ext i sa
  simp only [muStateVec, muIncVec, Matrix.kronIdMap_apply, PiLp.add_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, rmapdOccupancyIncrement_apply,
    rmapdConsensusOccupancy_apply, consensusVec_apply]
  change rmapdOccupancy rStep W τ tMix α β (t + 1) ω i sa =
      (∑ j : ι, W t i j * rmapdOccupancy rStep W τ tMix α β t ω j sa) +
        (rmapdOccupancy rStep W τ tMix α β (t + 1) ω i sa -
          ∑ j : ι, W t i j * rmapdOccupancy rStep W τ tMix α β t ω j sa)
  ring

omit [Nonempty S] [∀ i, Nonempty (A i)] in
lemma muConsensusErr_apply (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (sa : S × JointAction A) :
    muConsensusErr rStep W τ tMix α β t ω i sa =
      rmapdOccupancy rStep W τ tMix α β t ω i sa -
        rmapdMeanOccupancy rStep W τ tMix α β t ω sa := by
  simp only [muConsensusErr, Matrix.kronIdMap_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.completeConsensus_apply, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, muStateVec, WithLp.ofLp_sum,
    Finset.sum_apply, rmapdMeanOccupancy_apply, agentMean_apply]

omit [Nonempty S] [∀ i, Nonempty (A i)] in
lemma norm_muConsensusErr_zero [Nonempty ι] (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (ω : ℕ → AgentStep ι S A) :
    ‖muConsensusErr rStep W τ tMix α β 0 ω‖ = 0 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : muConsensusErr rStep W τ tMix α β 0 ω = 0 := by
    ext i sa; rw [muConsensusErr_apply, rmapdOccupancy_zero, rmapdMeanOccupancy_apply,
      agentMean_apply]
    simp [rmapdOccupancy_zero, hN]
  rw [h0, norm_zero]

/-- Conditional expectation bound on the stacked occupancy increment norm
`E[‖q̃^t‖ | F_t] ≤ 2 * (4 tMix + 1) * β * √(|S| * |A|) * √n`. -/
theorem condExp_norm_muIncVec_le [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ ‖muIncVec rStep W τ tMix α β t ω‖ |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] ≤ᵐ[
        rmapdLaw P hP rStep hW hτ tMix α β]
      fun _ ↦ 2 * shiftParam tMix * β *
        Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
        Real.sqrt (Fintype.card ι : ℝ) := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  let m := Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t
  have hnorm_sq (ω : ℕ → AgentStep ι S A) :
      ‖muIncVec rStep W τ tMix α β t ω‖ ^ 2 ≤
        ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hl1 : ‖WithLp.toLp 2 (rmapdOccupancyIncrement rStep W τ tMix α β t ω i)‖ ≤
        ∑ sa : S × JointAction A, |rmapdOccupancyIncrement rStep W τ tMix α β t ω i sa| :=
      norm_euclidean_le_sum_abs _
    have hl2 : ‖WithLp.toLp 2 (rmapdOccupancyIncrement rStep W τ tMix α β t ω i)‖ ^ 2 ≤
        (∑ sa : S × JointAction A, |rmapdOccupancyIncrement rStep W τ tMix α β t ω i sa|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hl1 2
    refine hl2.trans ((sum_abs_rmapdOccupancyIncrement_sq_le hr hW hτ tMix α hβ t ω i).trans_eq ?_)
    rw [Fintype.sum_prod_type]
  have hint_norm_sq : Integrable (fun ω ↦ ‖muIncVec rStep W τ tMix α β t ω‖ ^ 2) law :=
    integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
      have heq1 := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β (t + 1) h
      have heq0 := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t
        (frestrictLe_eq_of_succ h)
      have hinc : rmapdOccupancyIncrement rStep W τ tMix α β t ω₁ =
          rmapdOccupancyIncrement rStep W τ tMix α β t ω₂ := by
        ext i sa; simp only [rmapdOccupancyIncrement_apply, rmapdConsensusOccupancy_apply,
          consensusVec_apply, heq1, heq0]
      simp only [muIncVec, hinc]
  have hint_dg (i : ι) :
      Integrable (fun ω ↦ ∑ s : S, ∑ a : JointAction A,
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
          (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2) law := by
    let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
      let st := rmapdPrefixState rStep W τ tMix α β t h
      let μtilde := consensusVec (W t) st.1
      ∑ s : S, ∑ a : JointAction A,
        μtilde i (s, a) * (dualGrad rStep tMix β μtilde st.2 z i (s, a)) ^ 2
    exact integrable_piLE_step t gs
  have hcond_mono :
      law[fun ω ↦ ‖muIncVec rStep W τ tMix α β t ω‖ ^ 2 | m] ≤ᵐ[law]
        law[fun ω ↦ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2 | m] :=
    condExp_mono hint_norm_sq (integrable_finsetSum _ fun i _ ↦ hint_dg i)
      (ae_of_all _ hnorm_sq)
  have hcond_sum :
      law[fun ω ↦ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2 | m] =ᵐ[law]
        ∑ i : ι, law[fun ω ↦ ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2 | m] := by
    have hfn : (fun ω ↦ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2) =
        ∑ i : ι, fun ω ↦ ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2 := by
      ext ω; simp only [Finset.sum_apply]
    rw [hfn]
    exact condExp_finsetSum (s := Finset.univ) (μ := law) (fun i _ ↦ hint_dg i) m
  have h_all : ∀ᵐ ω ∂law, ∀ i : ι,
      law[fun x ↦ ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t x i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t x i (s, a)) ^ 2 | m] ω ≤
        4 * (shiftParam tMix) ^ 2 * β ^ 2 * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) :=
    ae_all_iff.2 fun i ↦ mean_square_dual P hP hr hW hτ tMix α hβ t i
  let Bnd := (Fintype.card ι : ℝ) * (4 * (shiftParam tMix) ^ 2 * β ^ 2 *
    (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ))
  have hcond_le : law[fun ω ↦ ‖muIncVec rStep W τ tMix α β t ω‖ ^ 2 | m] ≤ᵐ[law] fun _ ↦ Bnd := by
    filter_upwards [hcond_mono, hcond_sum, h_all] with ω h1 h2 h3
    calc law[fun ω ↦ ‖muIncVec rStep W τ tMix α β t ω‖ ^ 2 | m] ω
        ≤ ∑ i : ι, law[fun x ↦ ∑ s : S, ∑ a : JointAction A,
            rmapdConsensusOccupancy rStep W τ tMix α β t x i (s, a) *
              (rmapdDualGrad rStep W τ tMix α β t x i (s, a)) ^ 2 | m] ω :=
          by simpa only [Finset.sum_apply] using h1.trans_eq h2
      _ ≤ ∑ _i : ι, 4 * (shiftParam tMix) ^ 2 * β ^ 2 * (Fintype.card S : ℝ) *
            (Fintype.card (JointAction A) : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ h3 i
      _ = Bnd := by simp [Bnd]
  have hsqrt : Real.sqrt Bnd = 2 * shiftParam tMix * β *
      Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
      Real.sqrt (Fintype.card ι : ℝ) := by
    have hM : 0 ≤ shiftParam tMix := (shiftParam_pos tMix).le
    rw [show Bnd = (2 * shiftParam tMix * β) ^ 2 *
          (((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) * (Fintype.card ι : ℝ)) by
          dsimp only [Bnd]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  have hsqrt_le := condExp_le_sqrt_of_condExp_sq_le (m₀ := MeasurableSpace.pi) m
    (f := fun ω ↦ ‖muIncVec rStep W τ tMix α β t ω‖) hint_norm_sq hcond_le
  filter_upwards [hsqrt_le] with ω hω
  exact hω.trans_eq hsqrt

lemma integrable_norm_muIncVec [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ ‖muIncVec rStep W τ tMix α β t ω‖)
      (rmapdLaw P hP rStep hW hτ tMix α β) :=
  integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
    have heq1 := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β (t + 1) h
    have heq0 := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t (frestrictLe_eq_of_succ h)
    have hinc : rmapdOccupancyIncrement rStep W τ tMix α β t ω₁ =
        rmapdOccupancyIncrement rStep W τ tMix α β t ω₂ := by
      ext i sa; simp only [rmapdOccupancyIncrement_apply, rmapdConsensusOccupancy_apply,
        consensusVec_apply, heq1, heq0]
    simp only [muIncVec, hinc]

lemma integrable_norm_muConsensusErr [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ ‖muConsensusErr rStep W τ tMix α β t ω‖)
      (rmapdLaw P hP rStep hW hτ tMix α β) :=
  integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
    have heq := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
    have hvec : muStateVec rStep W τ tMix α β t ω₁ = muStateVec rStep W τ tMix α β t ω₂ := by
      ext i sa; simp only [muStateVec, PiLp.toLp_apply, heq]
    simp only [muConsensusErr, hvec]

/-- **Lemma 3(ii) (`dist_mean`)**: expected `PiLp 2` occupancy consensus error bound
`E[‖δ̄^t‖] ≤ 2 * (4 tMix + 1) * β * √(|S| * |A|) * √n * Z_t(Γ, ρ)`. -/
theorem integral_norm_muConsensusErr_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    ∫ ω, ‖muConsensusErr rStep W τ tMix α β t ω‖ ∂(rmapdLaw P hP rStep hW hτ tMix α β) ≤
      2 * shiftParam tMix * β *
        Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
        Real.sqrt (Fintype.card ι : ℝ) * partialNetworkConst ι B η t := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  let C := 2 * shiftParam tMix * β *
    Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
    Real.sqrt (Fintype.card ι : ℝ)
  have hC : 0 ≤ C := by have hM := shiftParam_pos tMix; positivity
  have hinc_int (r : ℕ) : ∫ ω, ‖muIncVec rStep W τ tMix α β r ω‖ ∂law ≤ C := by
    rw [← integral_condExp (Filtration.piLE.le r)]
    calc ∫ ω, law[fun ω' ↦ ‖muIncVec rStep W τ tMix α β r ω'‖ | Filtration.piLE r] ω ∂law
        ≤ ∫ _ω, C ∂law :=
          integral_mono_ae integrable_condExp (integrable_const _)
            (condExp_norm_muIncVec_le P hP hr hW hτ tMix α hβ r)
      _ = C := by simp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp_rw [norm_muConsensusErr_zero, integral_zero]
    have hZ := zero_lt_partialNetworkConst (ι := ι) hW.one_le hW.eta_pos hW.eta_lt_one 0
    exact mul_nonneg hC hZ.le
  · have hgam_nn : 0 ≤ gammaConst ι η := le_trans zero_le_one
      (one_le_gammaConst hW.eta_pos hW.eta_lt_one)
    have hrho_nn : 0 ≤ rhoConst ι B η := (zero_lt_rhoConst hW.eta_pos hW.eta_lt_one).le
    have hpt (ω : ℕ → AgentStep ι S A) :
        ‖muConsensusErr rStep W τ tMix α β t ω‖ ≤
          ‖muIncVec rStep W τ tMix α β (t - 1) ω‖ +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                ‖muIncVec rStep W τ tMix α β r ω‖ := by
      have h0 : Matrix.kronIdMap (1 - Matrix.completeConsensus ι)
          (muStateVec rStep W τ tMix α β 0 ω) = 0 := by
        have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        ext i sa; change muConsensusErr rStep W τ tMix α β 0 ω i sa = 0
        rw [muConsensusErr_apply, rmapdOccupancy_zero, rmapdMeanOccupancy_apply, agentMean_apply]
        simp [rmapdOccupancy_zero, hN]
      exact (norm_consensusDiff_le_sum_partial hW
        (fun k ↦ muStateVec rStep W τ tMix α β k ω)
        (fun k ↦ muIncVec rStep W τ tMix α β k ω)
        (fun k ↦ muStateVec_succ rStep W τ tMix α β k ω) h0).2 ht
    have hint_rhs :
        Integrable (fun ω ↦ ‖muIncVec rStep W τ tMix α β (t - 1) ω‖ +
          ∑ r ∈ Finset.range (t - 1),
            gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
              ‖muIncVec rStep W τ tMix α β r ω‖) law :=
      (integrable_norm_muIncVec P hP rStep hW hτ tMix α β (t - 1)).add
        (integrable_finsetSum _ fun r _ ↦
          (integrable_norm_muIncVec P hP rStep hW hτ tMix α β r).const_mul _)
    calc ∫ ω, ‖muConsensusErr rStep W τ tMix α β t ω‖ ∂law
        ≤ ∫ ω, (‖muIncVec rStep W τ tMix α β (t - 1) ω‖ +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                ‖muIncVec rStep W τ tMix α β r ω‖) ∂law :=
          integral_mono (integrable_norm_muConsensusErr P hP rStep hW hτ tMix α β t) hint_rhs hpt
      _ = ∫ ω, ‖muIncVec rStep W τ tMix α β (t - 1) ω‖ ∂law +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                ∫ ω, ‖muIncVec rStep W τ tMix α β r ω‖ ∂law := by
          rw [integral_add (integrable_norm_muIncVec P hP rStep hW hτ tMix α β (t - 1))
              (integrable_finsetSum _ fun r _ ↦
                (integrable_norm_muIncVec P hP rStep hW hτ tMix α β r).const_mul _),
            integral_finsetSum _ fun r _ ↦
              (integrable_norm_muIncVec P hP rStep hW hτ tMix α β r).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
      _ ≤ C + ∑ r ∈ Finset.range (t - 1), gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) * C :=
          add_le_add (hinc_int (t - 1)) (Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hinc_int r) (mul_nonneg hgam_nn (pow_nonneg hrho_nn _)))
      _ = C * (1 + ∑ r ∈ Finset.range (t - 1), gammaConst ι η * rhoConst ι B η ^ (t - 2 - r)) := by
          rw [← Finset.sum_mul]; ring
      _ = C * partialNetworkConst ι B η t := by
          rw [one_add_sum_gamma_mul_rho_eq hW.one_le hW.eta_pos hW.eta_lt_one ht]

/-- Expected agent-averaged `L¹` occupancy consensus error
`E[n⁻¹ ∑ i, ∑ s a, |μ_i^t(s,a) - μ̄^t(s,a)|] ≤ 2 * (4 tMix + 1) * β * |S| * |A| * Z_t(Γ, ρ)`. -/
theorem integral_mean_l1_rmapdOccupancy_sub_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        |rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
          rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)|
        ∂(rmapdLaw P hP rStep hW hτ tMix α β) ≤
      2 * shiftParam tMix * β * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
        partialNetworkConst ι B η t := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrtN : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hpt (ω : ℕ → AgentStep ι S A) :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          |rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)| ≤
        (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) /
            Real.sqrt (Fintype.card ι : ℝ)) *
          ‖muConsensusErr rStep W τ tMix α β t ω‖ := by
    have hsum1 : ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          |rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)| ≤
        Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
          ∑ i : ι, ‖muConsensusErr rStep W τ tMix α β t ω i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := sum_abs_le_sqrt_card_mul_norm_euclidean
        (fun sa ↦ rmapdOccupancy rStep W τ tMix α β t ω i sa -
          rmapdMeanOccupancy rStep W τ tMix α β t ω sa)
      have heq_norm : ‖WithLp.toLp 2 (fun sa ↦ rmapdOccupancy rStep W τ tMix α β t ω i sa -
            rmapdMeanOccupancy rStep W τ tMix α β t ω sa)‖ =
          ‖muConsensusErr rStep W τ tMix α β t ω i‖ := by
        congr 1; ext sa; simp [muConsensusErr_apply]
      have hcardSA : (Fintype.card (S × JointAction A) : ℝ) =
          (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) := by
        rw [Fintype.card_prod, Nat.cast_mul]
      rw [Fintype.sum_prod_type] at hi
      rwa [hcardSA, heq_norm] at hi
    have hsum2 : ∑ i : ι, ‖muConsensusErr rStep W τ tMix α β t ω i‖ ≤
        Real.sqrt (Fintype.card ι : ℝ) * ‖muConsensusErr rStep W τ tMix α β t ω‖ :=
      sum_norm_piLp_le_sqrt_card_mul_norm _
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          |rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)|
        ≤ (Fintype.card ι : ℝ)⁻¹ *
            (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
              (Real.sqrt (Fintype.card ι : ℝ) * ‖muConsensusErr rStep W τ tMix α β t ω‖)) :=
          mul_le_mul_of_nonneg_left
            (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (Real.sqrt_nonneg _)))
            (by positivity)
      _ = (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) /
            Real.sqrt (Fintype.card ι : ℝ)) *
          ‖muConsensusErr rStep W τ tMix α β t ω‖ *
          ((Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ)) /
            (Fintype.card ι : ℝ)) := by field_simp [hsqrtN, hN_pos.ne']
      _ = (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) /
            Real.sqrt (Fintype.card ι : ℝ)) *
          ‖muConsensusErr rStep W τ tMix α β t ω‖ := by
          rw [Real.mul_self_sqrt hN_pos.le, div_self hN_pos.ne', mul_one]
  have hint_l1 :
      Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        |rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
          rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)|) law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have heq := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdMeanOccupancy_apply, agentMean_apply, heq]
  calc ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        |rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
          rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)| ∂law
      ≤ ∫ ω, (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) /
          Real.sqrt (Fintype.card ι : ℝ)) *
          ‖muConsensusErr rStep W τ tMix α β t ω‖ ∂law :=
        integral_mono hint_l1
          ((integrable_norm_muConsensusErr P hP rStep hW hτ tMix α β t).const_mul _) hpt
    _ = (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) /
          Real.sqrt (Fintype.card ι : ℝ)) *
          ∫ ω, ‖muConsensusErr rStep W τ tMix α β t ω‖ ∂law := integral_const_mul _ _
    _ ≤ (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) /
          Real.sqrt (Fintype.card ι : ℝ)) *
          (2 * shiftParam tMix * β *
            Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
            Real.sqrt (Fintype.card ι : ℝ) * partialNetworkConst ι B η t) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_muConsensusErr_le P hP hr hW hτ tMix α hβ t) (by positivity)
    _ = 2 * shiftParam tMix * β * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
          partialNetworkConst ι B η t := by
        have hsq : Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
            Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) =
            (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) /
              Real.sqrt (Fintype.card ι : ℝ)) *
              (2 * shiftParam tMix * β *
                Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
                Real.sqrt (Fintype.card ι : ℝ) * partialNetworkConst ι B η t)
            = (Real.sqrt (Fintype.card ι : ℝ) / Real.sqrt (Fintype.card ι : ℝ)) *
                (2 * shiftParam tMix * β *
                  (Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) *
                    Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ))) *
                  partialNetworkConst ι B η t) := by ring
          _ = 2 * shiftParam tMix * β * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
                partialNetworkConst ι B η t := by rw [div_self hsqrtN, one_mul, hsq]; ring

end DualConsensus

end Papers.arxiv_2110_12929
