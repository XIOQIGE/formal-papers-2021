module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01624.ChannelModel

/-!
# Stochastic Two-Phase Joint Success Model (`arXiv:2102.01624v1`, Section 2.5 & Section 4)

Joint proper complex Gaussian fading model, first-phase decoding indicators, conditional
second-phase success probability, and outage multicast rate, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.01624».statJointMeasure`, `Papers.«arxiv-2102.01624».statZ1`,
  `Papers.«arxiv-2102.01624».statRelaySet`,
  `Papers.«arxiv-2102.01624».statJointSuccessEvent`,
  `Papers.«arxiv-2102.01624».statJointSuccessProb`,
  `Papers.«arxiv-2102.01624».condJointSuccessProbOfSet`,
  `Papers.«arxiv-2102.01624».condJointSuccessProb`,
  `Papers.«arxiv-2102.01624».statOutageMulticastRate`: stochastic joint two-phase success
  event, exact joint success probability, conditional Phase-2 success probability given direct
  channels, and outage multicast rate.

## Source correspondence

- Section 2.5(b) (`\label{subsec:metrics}`, `\eqref{eq:Prob_ph2J}`, `\eqref{eq:R_out}`):
  `statJointMeasure`, `statZ1`, `statRelaySet`, `statJointSuccessEvent`,
  `mem_statJointSuccessEvent_iff_phaseTwoRate_ge_mul`, `statJointSuccessProb`,
  `condJointSuccessProbOfSet`, `condJointSuccessProb`, `statOutageMulticastRate`.

## Formalization notes

See `Papers/arxiv-2102.01624/Errata.lean` for formal counterexamples to the unedited form of
`\eqref{eq:Prob_ph2J}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder Matrix NNReal Topology

namespace Papers.arxiv_2102_01624

/-! ### 1. Stochastic Two-Phase Joint Model and Outage Multicast Rate -/

section StochasticJointModel

/-- Joint independent circularly symmetric complex Gaussian fading measure
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_K) \otimes \mathcal{CN}(\mathbf{0}, \mathbf{I}_{K \times K})$
for direct channels and device-to-device channels. -/
noncomputable def statJointMeasure (K : ℕ) :
    Measure ((Fin K → ℂ) × (Fin K × Fin K → ℂ)) :=
  (stdComplexGaussianMeasure (Fin K)).prod (stdComplexGaussianMeasure (Fin K × Fin K))

/-- Definitional unfolding of `statJointMeasure`. -/
theorem statJointMeasure_def (K : ℕ) :
    statJointMeasure K =
      (stdComplexGaussianMeasure (Fin K)).prod (stdComplexGaussianMeasure (Fin K × Fin K)) := by
  rfl

/-- `statJointMeasure K` is a probability measure. -/
instance isProbabilityMeasure_statJointMeasure (K : ℕ) :
    IsProbabilityMeasure (statJointMeasure K) := by
  rw [statJointMeasure_def]; infer_instance

/-- First-phase binary decoding indicator at user `k`: equals `1` if user `k` achieves rate at
least `r` under direct small-scale fading `η` and `0` otherwise. -/
noncomputable def statZ1 {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ) (η : Fin K → ℂ)
    (k : Fin K) : ℝ :=
  if r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k) then 1 else 0

/-- Definitional unfolding of `statZ1`. -/
theorem statZ1_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ) (η : Fin K → ℂ)
    (k : Fin K) :
    statZ1 ξ₀ γ aGa r η k =
      if r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k) then 1 else 0 := by rfl

/-- `statZ1` takes values in `{0, 1}`. -/
theorem statZ1_zero_or_one {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ) (η : Fin K → ℂ)
    (k : Fin K) :
    statZ1 ξ₀ γ aGa r η k = 0 ∨ statZ1 ξ₀ γ aGa r η k = 1 := by
  rw [statZ1_def]; split_ifs <;> simp

/-- `statZ1` lies in `[0, 1]`. -/
theorem statZ1_mem_Icc {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ) (η : Fin K → ℂ)
    (k : Fin K) :
    statZ1 ξ₀ γ aGa r η k ∈ Icc 0 1 := by
  rcases statZ1_zero_or_one ξ₀ γ aGa r η k with h | h <;> simp [h]

/-- Idempotence of the binary indicator `statZ1`: `(statZ1 ... k) ^ 2 = statZ1 ... k`. -/
@[simp] theorem statZ1_sq {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ) (η : Fin K → ℂ)
    (k : Fin K) :
    statZ1 ξ₀ γ aGa r η k ^ 2 = statZ1 ξ₀ γ aGa r η k := by
  rcases statZ1_zero_or_one ξ₀ γ aGa r η k with h | h <;> simp [h]

/-- Measurability of `η ↦ statZ1 ξ₀ γ aGa r η k`. -/
@[fun_prop] theorem measurable_statZ1 {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ)
    (k : Fin K) :
    Measurable fun η : Fin K → ℂ ↦ statZ1 ξ₀ γ aGa r η k := by
  simp only [statZ1_def]
  refine Measurable.ite (measurableSet_le measurable_const ?_) measurable_const measurable_const
  simp only [Real.logb]; fun_prop

/-- Subset of users decoding in the first phase under direct small-scale fading `η`. -/
noncomputable def statRelaySet {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ)
    (η : Fin K → ℂ) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k)

/-- Definitional unfolding of `statRelaySet`. -/
theorem statRelaySet_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ) (η : Fin K → ℂ) :
    statRelaySet ξ₀ γ aGa r η =
      Finset.univ.filter fun k ↦ r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k) := by rfl

/-- Membership characterization for `statRelaySet`. -/
@[simp, grind =] theorem mem_statRelaySet_iff {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ)
    (η : Fin K → ℂ) (k : Fin K) :
    k ∈ statRelaySet ξ₀ γ aGa r η ↔ r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k) := by
  simp [statRelaySet_def]

/-- `statRelaySet` is antitone in the target multicast rate `r`. -/
theorem statRelaySet_anti_rate {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (η : Fin K → ℂ) :
    statRelaySet ξ₀ γ aGa r₂ η ⊆ statRelaySet ξ₀ γ aGa r₁ η := fun k hk ↦ by
  rw [mem_statRelaySet_iff] at hk ⊢; exact hr.trans hk

/-- Relation between `statZ1` and `statRelaySet`. -/
theorem statZ1_eq_ite_mem_statRelaySet {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ)
    (η : Fin K → ℂ) (k : Fin K) :
    statZ1 ξ₀ γ aGa r η k = if k ∈ statRelaySet ξ₀ γ aGa r η then 1 else 0 := by
  simp [statZ1_def, mem_statRelaySet_iff]

/-- Under the line-of-sight/ULA direct-channel parameterization
`h k = directChannel (η k) (γ k) (θ k)` with nonnegative `γ`, `statRelaySet` agrees with
`decodedSet`. -/
theorem statRelaySet_eq_decodedSet_directChannel {M K : ℕ} (ξ₀ : ℝ) {γ : Fin K → ℝ}
    (hγ : ∀ k, 0 ≤ γ k) (θ : Fin K → ℝ) (Γ : Matrix.HermFrobenius (Fin M)) (r : ℝ)
    (η : Fin K → ℂ) :
    statRelaySet ξ₀ γ (fun k ↦ quadForm Γ (ulaArrayVector M (θ k))) r η =
      decodedSet ξ₀ (fun k ↦ directChannel (η k) (γ k) (θ k)) r Γ := by
  ext k
  simp only [mem_statRelaySet_iff, mem_decodedSet_iff, phaseOneRate_def,
    quadForm_directChannel _ _ (hγ k)]
  ring_nf

/-- Event in `(Fin K → ℂ) × (Fin K × Fin K → ℂ)` on which every user `k : Fin K` decodes the
common message either in Phase 1 or via Phase-2 coherent relaying from `statRelaySet`. -/
def statJointSuccessEvent {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    Set ((Fin K → ℂ) × (Fin K × Fin K → ℂ)) :=
  {η | ∀ k : Fin K,
    r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η.1 k‖ ^ 2 * aGa k) ∨
    r ≤ phaseTwoRate ξ (fun j k ↦ d2dChannel (η.2 (j, k)) (γd2d j k))
      (statRelaySet ξ₀ γ aGa r η.1) k}

/-- Definitional unfolding of `statJointSuccessEvent`. -/
theorem statJointSuccessEvent_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    statJointSuccessEvent ξ₀ γ aGa γd2d ξ r =
      {η | ∀ k : Fin K,
        r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η.1 k‖ ^ 2 * aGa k) ∨
        r ≤ phaseTwoRate ξ (fun j k ↦ d2dChannel (η.2 (j, k)) (γd2d j k))
          (statRelaySet ξ₀ γ aGa r η.1) k} := by rfl

/-- Membership characterization for `statJointSuccessEvent`. -/
@[simp, grind =] theorem mem_statJointSuccessEvent_iff {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ)
    (η : (Fin K → ℂ) × (Fin K × Fin K → ℂ)) :
    η ∈ statJointSuccessEvent ξ₀ γ aGa γd2d ξ r ↔
      ∀ k : Fin K,
        r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η.1 k‖ ^ 2 * aGa k) ∨
        r ≤ phaseTwoRate ξ (fun j k ↦ d2dChannel (η.2 (j, k)) (γd2d j k))
          (statRelaySet ξ₀ γ aGa r η.1) k := by rfl

private lemma sum_statRelaySet_erase_real {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ)
    (η : Fin K → ℂ) (k : Fin K) (f : Fin K → ℝ) :
    (∑ j ∈ (statRelaySet ξ₀ γ aGa r η).erase k, f j) =
      ∑ j ∈ Finset.univ.erase k, statZ1 ξ₀ γ aGa r η j * f j := by
  rw [show (statRelaySet ξ₀ γ aGa r η).erase k = (Finset.univ.erase k).filter
      fun j ↦ r ≤ Real.logb 2 (1 + ξ₀ * γ j * ‖η j‖ ^ 2 * aGa j) by
    ext j; simp [Finset.mem_erase, mem_statRelaySet_iff, and_comm], Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [statZ1_def]; split_ifs <;> simp

private lemma phaseTwoRate_statRelaySet_eq_sum_z1 {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ)
    (η : (Fin K → ℂ) × (Fin K × Fin K → ℂ)) (k : Fin K) :
    phaseTwoRate ξ (fun j k ↦ d2dChannel (η.2 (j, k)) (γd2d j k))
        (statRelaySet ξ₀ γ aGa r η.1) k =
      Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
        (statZ1 ξ₀ γ aGa r η.1 j : ℂ) * (Real.sqrt (ξ j) : ℂ) *
          d2dChannel (η.2 (j, k)) (γd2d j k)‖ ^ 2) := by
  rw [phaseTwoRate_def]
  congr 1; congr 1; congr 1; congr 1
  rw [show (statRelaySet ξ₀ γ aGa r η.1).erase k = (Finset.univ.erase k).filter
      fun j ↦ r ≤ Real.logb 2 (1 + ξ₀ * γ j * ‖η.1 j‖ ^ 2 * aGa j) by
    ext j; simp [Finset.mem_erase, mem_statRelaySet_iff, and_comm], Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [statZ1_def]; split_ifs <;> simp

/-- Equivalent binary-indicator form of `statJointSuccessEvent` using the Phase-1 decoding
indicator `statZ1`. -/
theorem mem_statJointSuccessEvent_iff_phaseTwoRate_ge_mul {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ k, 0 ≤ γ k) (ha : ∀ k, 0 ≤ aGa k)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ)
    (η : (Fin K → ℂ) × (Fin K × Fin K → ℂ)) :
    η ∈ statJointSuccessEvent ξ₀ γ aGa γd2d ξ r ↔
      ∀ k : Fin K, r * (1 - statZ1 ξ₀ γ aGa r η.1 k) ≤
        Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
          (statZ1 ξ₀ γ aGa r η.1 j : ℂ) * (Real.sqrt (ξ j) : ℂ) *
            d2dChannel (η.2 (j, k)) (γd2d j k)‖ ^ 2) := by
  rw [mem_statJointSuccessEvent_iff]
  refine forall_congr' fun k ↦ ?_
  rw [← phaseTwoRate_statRelaySet_eq_sum_z1]
  have hp2 : 0 ≤ phaseTwoRate ξ (fun j k ↦ d2dChannel (η.2 (j, k)) (γd2d j k))
      (statRelaySet ξ₀ γ aGa r η.1) k := phaseTwoRate_nonneg _ _ _ _
  have hp1 : 0 ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η.1 k‖ ^ 2 * aGa k) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by
      exact mul_nonneg (mul_nonneg (mul_nonneg hξ₀ (hγ k)) (sq_nonneg _)) (ha k)))
  rw [statZ1_def]; split_ifs with h1
  · simp only [sub_self, mul_zero, h1, true_or, hp2]
  · simp only [sub_zero, mul_one, h1, false_or]

/-- Measurability of `statJointSuccessEvent`. -/
theorem measurableSet_statJointSuccessEvent {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    MeasurableSet (statJointSuccessEvent ξ₀ γ aGa γd2d ξ r) := by
  rw [show statJointSuccessEvent ξ₀ γ aGa γd2d ξ r =
      ⋂ k : Fin K,
        ({η : (Fin K → ℂ) × (Fin K × Fin K → ℂ) |
            r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η.1 k‖ ^ 2 * aGa k)} ∪
         {η : (Fin K → ℂ) × (Fin K × Fin K → ℂ) |
            r ≤ Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
              (statZ1 ξ₀ γ aGa r η.1 j : ℂ) * (Real.sqrt (ξ j) : ℂ) *
                d2dChannel (η.2 (j, k)) (γd2d j k)‖ ^ 2)}) by
    ext η; simp only [mem_statJointSuccessEvent_iff, mem_iInter, mem_union, mem_ofPred_eq,
      phaseTwoRate_statRelaySet_eq_sum_z1]]
  refine MeasurableSet.iInter fun k ↦ (measurableSet_le measurable_const ?_).union
      (measurableSet_le measurable_const ?_)
  · simp only [Real.logb]; fun_prop
  · simp only [Real.logb, d2dChannel_def]
    refine Measurable.div_const (Real.measurable_log.comp (measurable_const.add
      ((Measurable.norm (Finset.measurable_sum (Finset.univ.erase k) fun j _ ↦ ?_)).pow_const 2)))
      _
    exact ((Complex.continuous_ofReal.measurable.comp
      ((measurable_statZ1 ξ₀ γ aGa r j).comp measurable_fst)).mul measurable_const).mul
      (((measurable_pi_apply (j, k)).comp measurable_snd).mul measurable_const)

/-- True two-phase joint success probability
$\mathrm{P}_{\mathrm{J}}(r, \mathbf{\Gamma})$ under independent $\mathcal{CN}(0, I)$
direct and D2D small-scale fading. -/
noncomputable def statJointSuccessProb {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) : ℝ :=
  (statJointMeasure K).real (statJointSuccessEvent ξ₀ γ aGa γd2d ξ r)

/-- Definitional unfolding of `statJointSuccessProb`. -/
theorem statJointSuccessProb_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    statJointSuccessProb ξ₀ γ aGa γd2d ξ r =
      (statJointMeasure K).real (statJointSuccessEvent ξ₀ γ aGa γd2d ξ r) := by rfl

/-- `statJointSuccessProb` lies in `[0, 1]`. -/
theorem statJointSuccessProb_mem_Icc {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    statJointSuccessProb ξ₀ γ aGa γd2d ξ r ∈ Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Conditional second-phase joint success probability given the direct fading vector `η_dir`,
computed by conditioning on the Phase-1 relay set `U = statRelaySet ξ₀ γ aGa r η_dir`:
equals `1` for `r ≤ 0`, `0` if some non-relay user `k ∉ U` has nonpositive relay power
`D k = ∑ j ∈ U.erase k, γd2d j k * ξ j`, and
`exp (-∑ k ∈ univ \ U, (2 ^ r - 1) / D k)` otherwise. -/
noncomputable def condJointSuccessProb {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) (η_dir : Fin K → ℂ) : ℝ :=
  if r ≤ 0 then 1
  else
    let U := statRelaySet ξ₀ γ aGa r η_dir
    let D : Fin K → ℝ := fun k ↦ ∑ j ∈ U.erase k, γd2d j k * ξ j
    if ∃ k, k ∉ U ∧ D k ≤ 0 then 0
    else Real.exp (-∑ k ∈ Finset.univ \ U, (2 ^ r - 1) / D k)

/-- Definitional unfolding of `condJointSuccessProb`. -/
theorem condJointSuccessProb_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) (η_dir : Fin K → ℂ) :
    condJointSuccessProb ξ₀ γ aGa γd2d ξ r η_dir =
      if r ≤ 0 then 1
      else
        let U := statRelaySet ξ₀ γ aGa r η_dir
        let D : Fin K → ℝ := fun k ↦ ∑ j ∈ U.erase k, γd2d j k * ξ j
        if ∃ k, k ∉ U ∧ D k ≤ 0 then 0
        else Real.exp (-∑ k ∈ Finset.univ \ U, (2 ^ r - 1) / D k) := by rfl

/-- `condJointSuccessProb` lies in `[0, 1]`. -/
theorem condJointSuccessProb_mem_Icc {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ}
    (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j) (r : ℝ) (η_dir : Fin K → ℂ) :
    condJointSuccessProb ξ₀ γ aGa γd2d ξ r η_dir ∈ Icc 0 1 := by
  classical
  rw [condJointSuccessProb_def]
  rcases le_or_gt r 0 with hr | hr
  · simp [hr]
  · rw [ite_eq_right (not_le.mpr hr)]
    dsimp only; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg fun k _ ↦ div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num)
          hr.le)) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγd2d j k) (hξ j))))⟩

private lemma measurableSet_statRelaySet_eq {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ)
    (U : Finset (Fin K)) :
    MeasurableSet {η_dir : Fin K → ℂ | statRelaySet ξ₀ γ aGa r η_dir = U} := by
  rw [show {η_dir : Fin K → ℂ | statRelaySet ξ₀ γ aGa r η_dir = U} =
      ⋂ k : Fin K, if k ∈ U
        then {η_dir | r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η_dir k‖ ^ 2 * aGa k)}
        else {η_dir | ¬ r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η_dir k‖ ^ 2 * aGa k)} by
    ext η_dir; simp only [Finset.ext_iff, mem_statRelaySet_iff, mem_iInter, mem_ofPred_eq]
    exact forall_congr' fun k ↦ by by_cases hk : k ∈ U <;> simp [hk]]
  refine MeasurableSet.iInter fun k ↦ ?_
  have hm : MeasurableSet {η_dir : Fin K → ℂ |
      r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η_dir k‖ ^ 2 * aGa k)} := by
    refine measurableSet_le measurable_const ?_; simp only [Real.logb]; fun_prop
  by_cases hk : k ∈ U
  · rw [ite_eq_left hk]; exact hm
  · rw [ite_eq_right hk]; exact hm.compl

/-- Conditional second-phase joint success probability given a fixed Phase-1 decoded subset `U`. -/
noncomputable def condJointSuccessProbOfSet {K : ℕ} (γd2d : Fin K → Fin K → ℝ)
    (ξ : Fin K → ℝ) (r : ℝ) (U : Finset (Fin K)) : ℝ :=
  if r ≤ 0 then 1
  else
    let D : Fin K → ℝ := fun k ↦ ∑ j ∈ U.erase k, γd2d j k * ξ j
    if ∃ k, k ∉ U ∧ D k ≤ 0 then 0
    else Real.exp (-∑ k ∈ Finset.univ \ U, (2 ^ r - 1) / D k)

/-- Definitional unfolding of `condJointSuccessProbOfSet`. -/
theorem condJointSuccessProbOfSet_def {K : ℕ} (γd2d : Fin K → Fin K → ℝ)
    (ξ : Fin K → ℝ) (r : ℝ) (U : Finset (Fin K)) :
    condJointSuccessProbOfSet γd2d ξ r U =
      if r ≤ 0 then 1
      else
        let D : Fin K → ℝ := fun k ↦ ∑ j ∈ U.erase k, γd2d j k * ξ j
        if ∃ k, k ∉ U ∧ D k ≤ 0 then 0
        else Real.exp (-∑ k ∈ Finset.univ \ U, (2 ^ r - 1) / D k) := by rfl

/-- Exact rewrite `condJointSuccessProb = condJointSuccessProbOfSet ∘ statRelaySet`. -/
theorem condJointSuccessProb_eq_ofSet {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) (η_dir : Fin K → ℂ) :
    condJointSuccessProb ξ₀ γ aGa γd2d ξ r η_dir =
      condJointSuccessProbOfSet γd2d ξ r (statRelaySet ξ₀ γ aGa r η_dir) := by rfl

/-- Measurability of `η_dir ↦ condJointSuccessProb ξ₀ γ aGa γd2d ξ r η_dir`. -/
@[fun_prop] theorem measurable_condJointSuccessProb {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    Measurable (condJointSuccessProb ξ₀ γ aGa γd2d ξ r) := by
  rw [show condJointSuccessProb ξ₀ γ aGa γd2d ξ r =
      fun η_dir ↦ ∑ U : Finset (Fin K),
        {η | statRelaySet ξ₀ γ aGa r η = U}.indicator
          (fun _ ↦ condJointSuccessProbOfSet γd2d ξ r U) η_dir by
    ext η_dir; rw [condJointSuccessProb_eq_ofSet,
      Finset.sum_eq_single (statRelaySet ξ₀ γ aGa r η_dir)]
    · simp
    · intro U _ hU; simp [Set.indicator_of_notMem, Ne.symm hU]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim]
  exact Finset.measurable_sum Finset.univ fun U _ ↦
    measurable_const.indicator (measurableSet_statRelaySet_eq ξ₀ γ aGa r U)

/-- Equivalent `statZ1`-weighted expression for `condJointSuccessProb` when `r > 0` and every
non-relay user has positive D2D relay power. -/
theorem condJointSuccessProb_eq_exp_sum_z1 {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) {r : ℝ} (hr : 0 < r) (η_dir : Fin K → ℂ)
    (hD : ∀ k : Fin K, k ∉ statRelaySet ξ₀ γ aGa r η_dir →
      0 < ∑ j ∈ (statRelaySet ξ₀ γ aGa r η_dir).erase k, γd2d j k * ξ j) :
    condJointSuccessProb ξ₀ γ aGa γd2d ξ r η_dir =
      Real.exp (-∑ k : Fin K, ((2 ^ r - 1) * (1 - statZ1 ξ₀ γ aGa r η_dir k)) /
        ∑ j ∈ Finset.univ.erase k, statZ1 ξ₀ γ aGa r η_dir j * γd2d j k * ξ j) := by
  rw [condJointSuccessProb_def, ite_eq_right (not_le.mpr hr)]
  dsimp only
  have hnotbad : ¬ ∃ k : Fin K, k ∉ statRelaySet ξ₀ γ aGa r η_dir ∧
      (∑ j ∈ (statRelaySet ξ₀ γ aGa r η_dir).erase k, γd2d j k * ξ j) ≤ 0 := by
    rintro ⟨k, hkU, hkD⟩; exact absurd (hD k hkU) (not_lt.mpr hkD)
  rw [ite_eq_right hnotbad,
    show Finset.univ \ statRelaySet ξ₀ γ aGa r η_dir =
      Finset.univ.filter (· ∉ statRelaySet ξ₀ γ aGa r η_dir) by ext k; simp, Finset.sum_filter]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [statZ1_eq_ite_mem_statRelaySet]
  by_cases hk : k ∈ statRelaySet ξ₀ γ aGa r η_dir
  · simp [hk]
  · rw [ite_eq_left hk, ite_eq_right hk, sub_zero, mul_one,
      sum_statRelaySet_erase_real ξ₀ γ aGa r η_dir k (fun j ↦ γd2d j k * ξ j)]
    simp_rw [mul_assoc]

/-- `condJointSuccessProb` is antitone in the multicast rate `r` on `[0, ∞)`. -/
theorem condJointSuccessProb_anti_rate {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ} (hγd2d : ∀ j k, 0 ≤ γd2d j k)
    (hξ : ∀ j, 0 ≤ ξ j) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (η_dir : Fin K → ℂ) :
    condJointSuccessProb ξ₀ γ aGa γd2d ξ r₂ η_dir ≤
      condJointSuccessProb ξ₀ γ aGa γd2d ξ r₁ η_dir := by
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · conv_rhs => rw [condJointSuccessProb_def]; simp
    exact (condJointSuccessProb_mem_Icc hγd2d hξ r₂ η_dir).2
  · have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hr
    by_cases hbad₂ : ∃ k, k ∉ statRelaySet ξ₀ γ aGa r₂ η_dir ∧
        (∑ j ∈ (statRelaySet ξ₀ γ aGa r₂ η_dir).erase k, γd2d j k * ξ j) ≤ 0
    · rw [condJointSuccessProb_def, ite_eq_right (not_le.mpr hr₂_pos), ite_eq_left hbad₂]
      exact (condJointSuccessProb_mem_Icc hγd2d hξ r₁ η_dir).1
    · have hUsub := statRelaySet_anti_rate ξ₀ γ aGa hr η_dir
      have hD_le (k : Fin K) :
          ∑ j ∈ (statRelaySet ξ₀ γ aGa r₂ η_dir).erase k, γd2d j k * ξ j ≤
            ∑ j ∈ (statRelaySet ξ₀ γ aGa r₁ η_dir).erase k, γd2d j k * ξ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase k hUsub)
          fun j _ _ ↦ mul_nonneg (hγd2d j k) (hξ j)
      have hbad₁ : ¬ ∃ k, k ∉ statRelaySet ξ₀ γ aGa r₁ η_dir ∧
          (∑ j ∈ (statRelaySet ξ₀ γ aGa r₁ η_dir).erase k, γd2d j k * ξ j) ≤ 0 := by
        rintro ⟨k, hk1, hkD1⟩
        exact hbad₂ ⟨k, fun h ↦ hk1 (hUsub h), (hD_le k).trans hkD1⟩
      rw [condJointSuccessProb_def, ite_eq_right (not_le.mpr hr₂_pos), ite_eq_right hbad₂,
        condJointSuccessProb_def, ite_eq_right (not_le.mpr hr₁_pos), ite_eq_right hbad₁]
      dsimp only; rw [Real.exp_le_exp, neg_le_neg_iff]; push Not at hbad₂
      have hsdiff := Finset.sdiff_subset_sdiff (Subset.rfl : Finset.univ ⊆ Finset.univ) hUsub
      refine (Finset.sum_le_sum fun k hk1 ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsdiff fun k hk2 _ ↦ div_nonneg
          (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr₂_pos.le))
          (hbad₂ k (Finset.mem_sdiff.mp hk2).2).le)
      have hD2 := hbad₂ k (fun h ↦ (Finset.mem_sdiff.mp hk1).2 (hUsub h))
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr₁_pos.le))
        hD2 (hD_le k)).trans (div_le_div_of_nonneg_right
          (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr) 1) hD2.le)

/-- Stochastic two-phase outage multicast rate `outageMulticastRate` specialized to the true
joint success probability `statJointSuccessProb` at ULA transmit covariance `Γ`. -/
noncomputable def statOutageMulticastRate {M K : ℕ} (ξ₀ : ℝ) (γ : Fin K → ℝ)
    (θ : Fin K → ℝ) (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (ε : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  outageMulticastRate
    (fun r Γ' ↦ statJointSuccessProb ξ₀ γ (fun k ↦ quadForm Γ' (ulaArrayVector M (θ k)))
      γd2d ξ r) ε Γ

/-- Definitional unfolding of `statOutageMulticastRate`. -/
theorem statOutageMulticastRate_def {M K : ℕ} (ξ₀ : ℝ) (γ : Fin K → ℝ) (θ : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (ε : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) :
    statOutageMulticastRate ξ₀ γ θ γd2d ξ ε Γ =
      outageMulticastRate
        (fun r Γ' ↦ statJointSuccessProb ξ₀ γ (fun k ↦ quadForm Γ' (ulaArrayVector M (θ k)))
          γd2d ξ r) ε Γ := by rfl

end StochasticJointModel

end Papers.arxiv_2102_01624
