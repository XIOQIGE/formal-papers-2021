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

public import Papers.arxiv_2102_01624.RelayConcentration

/-!
# Deterministic Equivalent for Two-Phase Joint Success Probability (`arXiv:2102.01624v1`)

Asymptotic convergence of the conditional and expected two-phase joint success probabilities to the
deterministic equivalent `detJointSuccessProb`, together with a concrete dense-network witness,
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.01624».tendsto_condJointSuccessProb_sub_detJointSuccessProb_inProb`:
  convergence in probability of `condJointSuccessProb` to `detJointSuccessProb`.
- `Papers.«arxiv-2102.01624».tendsto_statJointSuccessProb_sub_detJointSuccessProb`:
  convergence of `statJointSuccessProb` to `detJointSuccessProb`.
- `Papers.«arxiv-2102.01624».exists_denseNetwork_prop1_witness`: concrete dense-network
  sequence satisfying all regularity and scaling hypotheses jointly.

## Source correspondence

- Section 4 (`\label{sec:statCSI}`, `\label{eq:pjoint2}`, `\eqref{eq:pjoint2_K}`):
  `tendsto_condJointSuccessProb_sub_detJointSuccessProb_inProb`,
  `tendsto_statJointSuccessProb_sub_detJointSuccessProb`, `exists_denseNetwork_prop1_witness`.

## Source discrepancies

The unstated dense-network regularity conditions for Proposition 1 (`\label{eq:pjoint2}`) are
accompanied by counterexamples in `Papers/arxiv-2102.01624/ErrataAsymptotics.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder Matrix NNReal Topology

namespace Papers.arxiv_2102_01624

/-- Convergence in probability of the conditional two-phase joint success probability
`condJointSuccessProb` to the deterministic equivalent `detJointSuccessProb` along a sequence of
dense networks with `K n → ∞`, vanishing `maxRelayLinkRatio * log (K n)`, and vanishing
`maxPhaseTwoHazard`. -/
theorem tendsto_condJointSuccessProb_sub_detJointSuccessProb_inProb
    {K : ℕ → ℕ} {ξ₀ r : ℕ → ℝ}
    {γ aGa : ∀ n, Fin (K n) → ℝ}
    {γd2d : ∀ n, Fin (K n) → Fin (K n) → ℝ}
    {ξ : ∀ n, Fin (K n) → ℝ}
    (hK : Tendsto K atTop atTop)
    (hξ₀ : ∀ n, 0 ≤ ξ₀ n) (hγ : ∀ n k, 0 ≤ γ n k) (ha : ∀ n k, 0 ≤ aGa n k)
    (hγd2d : ∀ n j k, 0 ≤ γd2d n j k) (hξ : ∀ n j, 0 ≤ ξ n j)
    (hr : ∀ n, 0 < r n)
    (hD : ∀ n k, 0 < expectedRelayGain (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n) k)
    (hconc : Tendsto (fun n ↦
      maxRelayLinkRatio (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n) * Real.log (K n))
      atTop (𝓝 0))
    (hhaz : Tendsto (fun n ↦
      maxPhaseTwoHazard (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n))
      atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (stdComplexGaussianMeasure (Fin (K n))).real
      {η | δ ≤ |condJointSuccessProb (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n) η -
        detJointSuccessProb (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n)|})
      atTop (𝓝 0) := by
  let δ₀ := min δ 1
  let M := 4 * Real.log (4 / δ₀)
  let ε := min (1 / 2) (δ₀ / (8 * (M + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_right δ 1
  have h4div : (1 : ℝ) < 4 / δ₀ := by rw [lt_div_iff₀ hδ₀_pos]; linarith
  have hM_pos : 0 < M := mul_pos (by norm_num) (Real.log_pos h4div)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ₀_pos (by positivity))
  let R : ℕ → ℝ := fun n ↦ maxRelayLinkRatio (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n)
  let H : ℕ → ℝ := fun n ↦ maxPhaseTwoHazard (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n)
  have hterm1 : Tendsto (fun n ↦ 2 * (K n : ℝ) * Real.exp (-((ε ^ 2) / (4 * R n))))
      atTop (𝓝 0) := by
    have hK3 : ∀ᶠ n in atTop, 3 ≤ K n := hK.eventually_ge_atTop 3
    have hsmall : ∀ᶠ n in atTop, R n * Real.log (K n) < ε ^ 2 / 8 :=
      hconc.eventually (gt_mem_nhds (by positivity))
    have hbound : ∀ᶠ n in atTop,
        2 * (K n : ℝ) * Real.exp (-((ε ^ 2) / (4 * R n))) ≤ 2 / (K n : ℝ) := by
      filter_upwards [hK3, hsmall] with n hnK hnR
      have hKn_pos : (0 : ℝ) < K n := by exact_mod_cast (by omega : 0 < K n)
      rcases eq_or_lt_of_le (maxRelayLinkRatio_nonneg (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n))
        with h0 | hRn_pos
      · exfalso
        let k0 : Fin (K n) := ⟨0, by omega⟩
        have hw_all : ∀ j ∈ Finset.univ.erase k0, γd2d n j k0 * ξ n j = 0 := fun j hj ↦ by
          have hle := mul_le_maxRelayLinkRatio_mul (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n)
            (Finset.mem_erase.mp hj).1 (hD n k0)
          exact le_antisymm (by simpa [← h0] using hle) (mul_nonneg (hγd2d n j k0) (hξ n j))
        have hD0 : expectedRelayGain (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n) k0 = 0 := by
          rw [expectedRelayGain_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
          calc statPhaseOneProb (ξ₀ n) (γ n j) (aGa n j) (r n) * γd2d n j k0 * ξ n j
              = statPhaseOneProb (ξ₀ n) (γ n j) (aGa n j) (r n) * (γd2d n j k0 * ξ n j) := by ring
            _ = 0 := by rw [hw_all j hj, mul_zero]
        exact (hD n k0).ne' hD0
      · have hexp_le : -((ε ^ 2) / (4 * R n)) ≤ -2 * Real.log (K n) := by
          have hdiv : 2 * Real.log (K n) ≤ (ε ^ 2) / (4 * R n) := by
            rw [le_div_iff₀ (mul_pos (by norm_num) hRn_pos)]; linarith
          linarith
        calc 2 * (K n : ℝ) * Real.exp (-((ε ^ 2) / (4 * R n)))
            ≤ 2 * (K n : ℝ) * Real.exp (-2 * Real.log (K n)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
          _ = 2 * (K n : ℝ) * ((K n : ℝ) ^ 2)⁻¹ := by
              congr 1
              rw [show -2 * Real.log (K n) = -(2 * Real.log (K n)) by ring, Real.exp_neg,
                show 2 * Real.log (K n) = ((2 : ℕ) : ℝ) * Real.log (K n) by norm_num,
                Real.exp_nat_mul, Real.exp_log hKn_pos]
          _ = 2 / (K n : ℝ) := by field_simp [hKn_pos.ne']
    exact squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) hbound
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hK))
  have hterm2 : Tendsto (fun n ↦ 16 * H n * M / δ₀ ^ 2) atTop (𝓝 0) := by
    rw [show (fun n ↦ 16 * H n * M / δ₀ ^ 2) = fun n ↦ (16 * M / δ₀ ^ 2) * H n by ext n; ring]
    simpa using hhaz.const_mul (16 * M / δ₀ ^ 2)
  have hsum_tend := hterm1.add hterm2
  rw [add_zero] at hsum_tend
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tend
  exact prob_abs_condJointSuccessProb_sub_detJointSuccessProb_ge_le
    (hξ₀ n) (hγ n) (ha n) (hγd2d n) (hξ n) (hr n) (hD n) hδ

/-- Convergence of the exact two-phase joint success probability `statJointSuccessProb` to its
deterministic equivalent `detJointSuccessProb` as `n → ∞`. -/
theorem tendsto_statJointSuccessProb_sub_detJointSuccessProb
    {K : ℕ → ℕ} {ξ₀ r : ℕ → ℝ}
    {γ aGa : ∀ n, Fin (K n) → ℝ}
    {γd2d : ∀ n, Fin (K n) → Fin (K n) → ℝ}
    {ξ : ∀ n, Fin (K n) → ℝ}
    (hK : Tendsto K atTop atTop)
    (hξ₀ : ∀ n, 0 ≤ ξ₀ n) (hγ : ∀ n k, 0 ≤ γ n k) (ha : ∀ n k, 0 ≤ aGa n k)
    (hγd2d : ∀ n j k, 0 ≤ γd2d n j k) (hξ : ∀ n j, 0 ≤ ξ n j)
    (hr : ∀ n, 0 < r n)
    (hD : ∀ n k, 0 < expectedRelayGain (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n) k)
    (hconc : Tendsto (fun n ↦
      maxRelayLinkRatio (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n) * Real.log (K n))
      atTop (𝓝 0))
    (hhaz : Tendsto (fun n ↦
      maxPhaseTwoHazard (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ statJointSuccessProb (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n) -
      detJointSuccessProb (ξ₀ n) (γ n) (aGa n) (γd2d n) (ξ n) (r n))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hprob := tendsto_condJointSuccessProb_sub_detJointSuccessProb_inProb
    hK hξ₀ hγ ha hγd2d hξ hr hD hconc hhaz hε2
  filter_upwards [hprob.eventually (gt_mem_nhds hε2)] with n hn
  rw [Real.dist_eq, sub_zero]
  have hle := abs_statJointSuccessProb_sub_detJointSuccessProb_le
    (hξ₀ n) (hγ n) (ha n) (hγd2d n) (hξ n) (r n) hε2.le
  linarith

/-! ### 4. Concrete Dense-Network Witness -/

section DenseNetworkWitness

/-- Concrete intended-domain dense-network sequence (`M = 2`, `K n = n + 2`, isotropic feasible
transmit covariance `Γ = (1 / 2) • I₂`, unit LoS pathloss gains, unit transmit powers, and target
multicast rate `r = 1`) satisfying all regularity and scaling hypotheses jointly and exhibiting
convergence both in probability and in expectation to `detJointSuccessProb`. -/
theorem exists_denseNetwork_prop1_witness :
    ∃ (M : ℕ) (Γ : Matrix.HermFrobenius (Fin M)) (K : ℕ → ℕ) (ξ₀ r : ℕ → ℝ)
      (γ θ : ∀ n, Fin (K n) → ℝ)
      (γd2d : ∀ n, Fin (K n) → Fin (K n) → ℝ)
      (ξ : ∀ n, Fin (K n) → ℝ),
      M = 2 ∧ IsTransmitCov Γ ∧ Tendsto K atTop atTop ∧
      (∀ n, 0 < ξ₀ n) ∧ (∀ n, 0 < r n) ∧
      (∀ n k, 0 < γ n k) ∧ (∀ n j k, 0 < γd2d n j k) ∧ (∀ n j, 0 < ξ n j) ∧
      (∀ n k, 0 < expectedRelayGain (ξ₀ n) (γ n)
        (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n) k) ∧
      Tendsto (fun n ↦ maxRelayLinkRatio (ξ₀ n) (γ n)
        (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n) * Real.log (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ maxPhaseTwoHazard (ξ₀ n) (γ n)
        (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n))
        atTop (𝓝 0) ∧
      (∀ δ > 0, Tendsto (fun n ↦ (stdComplexGaussianMeasure (Fin (K n))).real
        {η | δ ≤ |condJointSuccessProb (ξ₀ n) (γ n)
          (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n) η -
          detJointSuccessProb (ξ₀ n) (γ n)
            (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n)|})
        atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ statJointSuccessProb (ξ₀ n) (γ n)
        (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n) -
        detJointSuccessProb (ξ₀ n) (γ n)
          (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n))
        atTop (𝓝 0) := by
  let I₂ : Matrix.HermFrobenius (Fin 2) :=
    Matrix.HermFrobenius.ofIsHermitian (1 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.isHermitian_one
  let Γ : Matrix.HermFrobenius (Fin 2) := (1 / 2 : ℝ) • I₂
  have hΓ_cov : IsTransmitCov Γ := by
    rw [isTransmitCov_iff]
    refine ⟨?_, ?_⟩
    · change (((1 / 2 : ℝ) • I₂).toMatrix).PosSemidef
      rw [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · rw [hermTrace_smul, hermTrace_def, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
        Matrix.trace_one, Fintype.card_fin]
      norm_num
  have hq (θ₀ : ℝ) : quadForm Γ (ulaArrayVector 2 θ₀) = 1 := by
    rw [quadForm_smul_left, quadForm_eq_re_dotProduct,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.one_mulVec]
    have hdot : (star (ulaArrayVector 2 θ₀).ofLp ⬝ᵥ (ulaArrayVector 2 θ₀).ofLp).re =
        ‖ulaArrayVector 2 θ₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hdot, norm_sq_ulaArrayVector]; norm_num
  let K : ℕ → ℕ := fun n ↦ n + 2
  have hK : Tendsto K atTop atTop := Filter.tendsto_add_atTop_nat 2
  let p₀ : ℝ := Real.exp (-1)
  have hp₀_pos : 0 < p₀ := Real.exp_pos (-1)
  have hp1_eq : statPhaseOneProb 1 1 1 1 = p₀ := by rw [statPhaseOneProb_def]; norm_num [p₀]
  let aGaW (n : ℕ) : Fin (K n) → ℝ := fun _ ↦ quadForm Γ (ulaArrayVector 2 0)
  have hD_eq (n : ℕ) (k : Fin (K n)) :
      expectedRelayGain 1 (fun _ ↦ 1) (aGaW n) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 k =
        ((n : ℝ) + 1) * p₀ := by
    rw [expectedRelayGain_def]
    have hterm : ∀ j ∈ Finset.univ.erase k,
        statPhaseOneProb 1 1 (aGaW n j) 1 * 1 * 1 = p₀ :=
      fun _ _ ↦ by simp only [aGaW]; rw [hq 0, hp1_eq, mul_one, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
    simp [K, nsmul_eq_mul]
  have hD_pos (n : ℕ) (k : Fin (K n)) :
      0 < expectedRelayGain 1 (fun _ ↦ 1) (aGaW n) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 k := by
    rw [hD_eq]; positivity
  have hR_le (n : ℕ) :
      maxRelayLinkRatio 1 (fun _ ↦ 1) (aGaW n) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 ≤
        1 / (((n : ℝ) + 1) * p₀) := by
    rw [maxRelayLinkRatio_def, Finset.fold_max_le]
    refine ⟨by positivity, fun k _ ↦ ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨by positivity, fun j _ ↦ ?_⟩
    rw [hD_eq, mul_one]
  have hH_le (n : ℕ) :
      maxPhaseTwoHazard 1 (fun _ ↦ 1) (aGaW n) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 ≤
        1 / (((n : ℝ) + 1) * p₀) := by
    rw [maxPhaseTwoHazard_def, Finset.fold_max_le]
    refine ⟨by positivity, fun k _ ↦ ?_⟩; rw [hD_eq]; norm_num
  have hconc : Tendsto (fun n ↦ maxRelayLinkRatio 1 (fun _ ↦ 1)
      (aGaW n) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 * Real.log (K n)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (K n : ℝ) / (p₀ * (K n : ℝ) - p₀))
        atTop (𝓝 0) := by
      have hreal := Real.tendsto_pow_log_div_mul_add_atTop p₀ (-p₀) 1 hp₀_pos.ne'
      exact (hreal.comp (tendsto_natCast_atTop_atTop.comp hK)).congr fun n ↦ by
        simp [pow_one, sub_eq_add_neg]
    have hlog0 (n : ℕ) : 0 ≤ Real.log (K n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by dsimp [K]; omega : 1 ≤ K n))
    refine squeeze_zero (fun n ↦ mul_nonneg (maxRelayLinkRatio_nonneg _ _ _ _ _ _) (hlog0 n))
      (fun n ↦ ?_) hlog_div
    calc maxRelayLinkRatio 1 (fun _ ↦ 1) (aGaW n) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 * Real.log (K n)
        ≤ (1 / (((n : ℝ) + 1) * p₀)) * Real.log (K n) :=
          mul_le_mul_of_nonneg_right (hR_le n) (hlog0 n)
      _ = Real.log (K n : ℝ) / (p₀ * (K n : ℝ) - p₀) := by dsimp [K]; push_cast; ring
  have hhaz : Tendsto (fun n ↦
      maxPhaseTwoHazard 1 (fun _ ↦ 1) (aGaW n) (fun _ _ ↦ 1) (fun _ ↦ 1) 1) atTop (𝓝 0) := by
    have htend : Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * p₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right atTop 1
          tendsto_natCast_atTop_atTop).atTop_mul_const hp₀_pos)
    exact squeeze_zero (fun _ ↦ maxPhaseTwoHazard_nonneg _ _ _ _ _ _) hH_le htend
  refine ⟨2, Γ, K, fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ _ _ ↦ 1,
    fun _ _ ↦ 1, rfl, hΓ_cov, hK, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k; simpa [aGaW] using hD_pos n k
  · simpa [aGaW] using hconc
  · simpa [aGaW] using hhaz
  · intro δ hδ
    have h := tendsto_condJointSuccessProb_sub_detJointSuccessProb_inProb
      hK (fun _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ by simp only [aGaW]; rw [hq 0]; exact zero_le_one)
      (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (fun _ ↦ zero_lt_one) hD_pos hconc hhaz hδ
    simpa [aGaW] using h
  · have h := tendsto_statJointSuccessProb_sub_detJointSuccessProb
      hK (fun _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ by simp only [aGaW]; rw [hq 0]; exact zero_le_one)
      (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (fun _ ↦ zero_lt_one) hD_pos hconc hhaz
    simpa [aGaW] using h

end DenseNetworkWitness

end Papers.arxiv_2102_01624
