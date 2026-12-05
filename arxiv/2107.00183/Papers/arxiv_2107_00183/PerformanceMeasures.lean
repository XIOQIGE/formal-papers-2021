module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan-Qi Ma, Quan-Lin Li, Yi-Han Liu, Yan-Xia
   Chang, "Stochastic Performance Modeling for Practical Byzantine Fault Tolerance Consensus in
   Blockchain", arXiv:2107.00183 (v1), https://arxiv.org/abs/2107.00183. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00183.StabilityAndStationary

/-!
# Stationary Performance Measures, MAP Decomposition, and Parameter Regimes

Formalization of the four stationary performance measures in Section 3(a)–(d) and the parameter-
regime stability and comparative-statics analysis in Section 4 of Fan-Qi Ma, Quan-Lin Li, Yi-Han
Liu, and Yan-Xia Chang, *Stochastic Performance Modeling for Practical Byzantine Fault Tolerance
Consensus in Blockchain* (`arXiv:2107.00183v1`).

## Main declarations

* `Papers.arxiv_2107_00183.pbftMeanPackages`,
  `Papers.arxiv_2107_00183.pbftMeanPackages_eq_tsum`,
  `Papers.arxiv_2107_00183.pbftMeanPackages_eq_pollaczek_khinchine`: Performance measure `(a)`,
  $E[K] = \sum_{k=1}^\infty k\pi_k e = \pi_1 (I - R)^{-2} e$, together with its exact
  Pollaczek–Khinchine closed form.
* `Papers.arxiv_2107_00183.pbftPhaseWeightVec`, `Papers.arxiv_2107_00183.pbftMeanVerifiedNodes`,
  `Papers.arxiv_2107_00183.pbftMeanVerifiedNodes_eq_tsum`,
  `Papers.arxiv_2107_00183.pbftMeanVerifiedNodes_eq_closed_form`: Performance measure `(b)`,
  $E[M] = \sum_{k=1}^\infty \sum_{m=0}^{2f} m \pi_{k,m} = \pi_1 (I - R)^{-1} \mathbf{\phi} =
  \frac{\lambda}{\mu} \sum_{m=0}^{2f} \frac{m}{N - m}$.
* `Papers.arxiv_2107_00183.pbftMapC`, `Papers.arxiv_2107_00183.pbftMapD`,
  `Papers.arxiv_2107_00183.pbftGenerator_eq_mapC_add_mapD`,
  `Papers.arxiv_2107_00183.pbftBlockPeggedRate`,
  `Papers.arxiv_2107_00183.pbftBlockPeggedRate_eq_arrival_rate`: Performance measure `(c)`, the
  Markovian arrival process (MAP) decomposition $Q = C + D$ and the stationary block-pegged rate
  $\gamma = \pi_1 B_2 e + \pi_1 R(I - R)^{-1} A_2 e = \lambda$.
* `Papers.arxiv_2107_00183.pbftMajorNodeRewardRate`,
  `Papers.arxiv_2107_00183.pbftMajorNodeRewardRate_eq`: Performance measure `(d)`, the
  stationary block-pegged reward per unit time of a major node
  $\Upsilon = \frac{1}{N} \gamma c = \frac{\lambda c}{3f + 1}$.
* `Papers.arxiv_2107_00183.pbft_group_one_stable`,
  `Papers.arxiv_2107_00183.pbft_group_two_stable`,
  `Papers.arxiv_2107_00183.pbftMeanPackages_strictAntiOn_mu`,
  `Papers.arxiv_2107_00183.pbftMeanVerifiedNodes_strictAntiOn_mu`,
  `Papers.arxiv_2107_00183.pbftMeanVerifiedNodes_strictMonoOn_lam`,
  `Papers.arxiv_2107_00183.pbftMajorNodeRewardRate_strictMonoOn_lam`,
  `Papers.arxiv_2107_00183.pbftMajorNodeRewardRate_strictAnti_f`: Section 4 stability across
  both numerical parameter regimes ($\lambda = 1, \mu \in (3, 9)$ and $\mu = 9, \lambda \in (1, 3)$,
  for all $f \in \mathbb{N}$ including $f = 50, 100, 320$) and exact monotonicity laws.

## Source correspondence

All references below are to `LiQL-PBFT-2021-0701.tex`
(`arXiv:2107.00183v1`):
* Section 3(a) (lines 566–571): `pbftMeanPackages`, `pbftMeanPackages_eq_tsum`,
  `pbftMeanPackages_eq_pollaczek_khinchine`.
* Section 3(b) (lines 573–581): `pbftPhaseWeightVec`, `pbftMeanVerifiedNodes`,
  `pbftMeanVerifiedNodes_eq_tsum`, `pbftMeanVerifiedNodes_eq_closed_form`.
* Section 3(c) (lines 583–622): `pbftMapC`, `pbftMapD`, `pbftGenerator_eq_mapC_add_mapD`,
  `pbftBlockPeggedRate`, `pbftBlockPeggedRate_eq_arrival_rate`.
* Section 3(d) (lines 624–635): `pbftMajorNodeRewardRate`, `pbftMajorNodeRewardRate_eq`.
* Section 4, Group one & Group two (lines 636–722, Figures 3–6): `pbft_group_one_stable`,
  `pbft_group_two_stable`, `pbftMeanPackages_strictAntiOn_mu`,
  `pbftMeanVerifiedNodes_strictAntiOn_mu`, `pbftMeanVerifiedNodes_strictMonoOn_lam`,
  `pbftMajorNodeRewardRate_strictMonoOn_lam`, `pbftMajorNodeRewardRate_strictAnti_f`.

## Formalization Notes

In Section 4 (lines 683 and 720–721), the prose states that a larger number of nodes $N = 3f + 1$
"can increase the profit of each node" immediately after stating that $\Upsilon$ "decreases as $f$
(or $N$) increases" (matching Figure 4 right and Figure 6 right). Theorem
`pbftMajorNodeRewardRate_strictAnti_f` proves that $\Upsilon = \frac{\lambda c}{3f + 1}$ strictly
decreases as $f$ (and hence $N = 3f + 1$) increases for $\lambda > 0$ and $c > 0$. Additionally,
lines 717–720 in Group two refer to increasing $\mu$ where the varied parameter is $\lambda$.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2107_00183

/-! ### Section 3(a): Average Stationary Number of Transaction Packages $E[K]$ -/

/-- Performance measure `(a)`: average stationary number of transaction packages in the system,
$E[K] = \pi_1 (I - R)^{-2} e$. -/
noncomputable def pbftMeanPackages (f : ℕ) (lam μ : ℝ) : ℝ :=
  (pbftStationaryLevelVec f lam μ 1 ᵥ* ((1 - pbftRateMatrix f lam μ)⁻¹ ^ 2)) ⬝ᵥ
    (1 : Fin (2 * f + 1) → ℝ)

/-- Series identity $\sum_{k=0}^\infty k\,\mathbb{P}(K = k) = E[K]$ under $\rho < 1$. -/
theorem pbftMeanPackages_eq_tsum {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    (∑' k : ℕ, (k : ℝ) * ProbabilityTheory.hypoInfLevelProb lam (pbftServiceRates f μ) k) =
      pbftMeanPackages f lam μ := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  rw [ProbabilityTheory.hypoInfMeanCustomers_eq hu,
    ← ProbabilityTheory.hypoInfLevelVec_one_vecMul_inv_one_sub_sq_dotProduct hu]
  rfl

/-- Exact Pollaczek–Khinchine closed form for $E[K]$ in terms of $(f, \lambda, \mu)$. -/
theorem pbftMeanPackages_eq_pollaczek_khinchine {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    pbftMeanPackages f lam μ =
      ProbabilityTheory.hypoInfMeanCustomers lam (pbftServiceRates f μ) := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  exact ProbabilityTheory.hypoInfLevelVec_one_vecMul_inv_one_sub_sq_dotProduct hu

/-! ### Section 3(b): Average Stationary Number of Verified Nodes $E[M]$ -/

/-- Phase weight column vector $\mathbf{\phi} = (0, 1, 2, \dots, 2f)^\top$. -/
def pbftPhaseWeightVec (f : ℕ) (m : Fin (2 * f + 1)) : ℝ := (m.val : ℝ)

/-- Performance measure `(b)`: average stationary number of nodes having verified a transaction
package, $E[M] = \pi_1 (I - R)^{-1} \mathbf{\phi}$. -/
noncomputable def pbftMeanVerifiedNodes (f : ℕ) (lam μ : ℝ) : ℝ :=
  (pbftStationaryLevelVec f lam μ 1 ᵥ* (1 - pbftRateMatrix f lam μ)⁻¹) ⬝ᵥ
    pbftPhaseWeightVec f

/-- Series identity $\sum_{n=0}^\infty \sum_{m=0}^{2f} m\,\pi_{n+1, m} = E[M]$ under $\rho < 1$. -/
theorem pbftMeanVerifiedNodes_eq_tsum {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    (∑' n : ℕ, ∑ m : Fin (2 * f + 1), (m.val : ℝ) * pbftStationary f lam μ (some (n, m))) =
      pbftMeanVerifiedNodes f lam μ := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  change (∑' n : ℕ, ∑ j : Fin (2 * f + 1),
      pbftPhaseWeightVec f j *
        ProbabilityTheory.hypoInfStationary lam (pbftServiceRates f μ) (some (n, j))) =
    (ProbabilityTheory.hypoInfLevelVec lam (pbftServiceRates f μ) 1 ᵥ*
      (1 - (ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ))ᵀ)⁻¹) ⬝ᵥ
      pbftPhaseWeightVec f
  rw [ProbabilityTheory.hypoInfMeanPhase_eq hu (pbftPhaseWeightVec f),
    ← ProbabilityTheory.hypoInfLevelVec_one_vecMul_inv_one_sub_dotProduct hu (pbftPhaseWeightVec f)]

/-- Exact closed-form evaluation $E[M] = \frac{\lambda}{\mu} \sum_{m=0}^{2f} \frac{m}{N - m}$
under $\rho < 1$. -/
theorem pbftMeanVerifiedNodes_eq_closed_form {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    pbftMeanVerifiedNodes f lam μ =
      (lam / μ) * ∑ m ∈ Finset.range (2 * f + 1),
        (m : ℝ) / ((pbftNodeCount f - m : ℕ) : ℝ) := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  change (ProbabilityTheory.hypoInfLevelVec lam (pbftServiceRates f μ) 1 ᵥ*
      (1 - (ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ))ᵀ)⁻¹) ⬝ᵥ
      pbftPhaseWeightVec f = _
  rw [ProbabilityTheory.hypoInfLevelVec_one_vecMul_inv_one_sub_dotProduct hu (pbftPhaseWeightVec f),
    ← Fin.sum_univ_eq_sum_range]
  simp only [pbftPhaseWeightVec, pbftServiceRates_apply, mul_inv, mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

/-! ### Section 3(c): MAP $(C, D)$ Decomposition and Stationary Block-Pegged Rate $\gamma$ -/

/-- Matrix $D$ of block-pegging completion transitions in the Markovian arrival process $(C, D)$
of Section 3(c): transitions from $(k, 2f)$ ($k \ge 1$) to $(k - 1, 0)$ at rate $(N - 2f)\mu$. -/
noncomputable def pbftMapD (f : ℕ) (μ : ℝ) : PBFTState f → PBFTState f → ℝ
  | some (0, j), none => if j = Fin.last (2 * f) then ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ else 0
  | some (n + 1, j), some (m, k) =>
      if n = m ∧ j = Fin.last (2 * f) ∧ k = 0 then
        ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ
      else 0
  | _, _ => 0

/-- Matrix $C = Q - D$ of non-block-pegging transitions (diagonal holding rates, arrivals, and
intra-level phase advances) in the MAP $(C, D)$ of Section 3(c). -/
noncomputable def pbftMapC (f : ℕ) (lam μ : ℝ) (x y : PBFTState f) : ℝ :=
  pbftGenerator f lam μ x y - pbftMapD f μ x y

/-- Exact MAP decomposition $Q = C + D$ on all state pairs $(x, y) \in \Omega \times \Omega$. -/
theorem pbftGenerator_eq_mapC_add_mapD (f : ℕ) (lam μ : ℝ) (x y : PBFTState f) :
    pbftGenerator f lam μ x y = pbftMapC f lam μ x y + pbftMapD f μ x y := by
  simp only [pbftMapC, sub_add_cancel]

/-- Performance measure `(c)`: stationary block-pegged rate
$\gamma = \pi_1 B_2 e + \pi_1 R(I - R)^{-1} A_2 e$. -/
noncomputable def pbftBlockPeggedRate (f : ℕ) (lam μ : ℝ) : ℝ :=
  (pbftStationaryLevelVec f lam μ 1 ᵥ* pbftBlockB2 f μ) 0 +
    ((pbftStationaryLevelVec f lam μ 1 ᵥ*
      (pbftRateMatrix f lam μ * (1 - pbftRateMatrix f lam μ)⁻¹)) ᵥ* pbftBlockA2 f μ) ⬝ᵥ
      (1 : Fin (2 * f + 1) → ℝ)

/-- Rate-conservation identity: under $\rho < 1$, the stationary block-pegged rate equals the
package arrival rate $\gamma = \lambda$. -/
theorem pbftBlockPeggedRate_eq_arrival_rate {f : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    pbftBlockPeggedRate f lam μ = lam := by
  have hu := (isHypoQueueUnderloaded_pbftServiceRates_iff hlam hμ).mpr hρ
  have hR_comm : pbftRateMatrix f lam μ * (1 - pbftRateMatrix f lam μ)⁻¹ =
      (1 - pbftRateMatrix f lam μ)⁻¹ - 1 := by
    have hinv : (1 - pbftRateMatrix f lam μ) * (1 - pbftRateMatrix f lam μ)⁻¹ = 1 := by
      have h1 : (1 - ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ)) *
          (1 - ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ))⁻¹ = 1 := by
        rw [ProbabilityTheory.inv_one_sub_hypoRateMatrix hu]
        exact ProbabilityTheory.one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent hu
      have ht := congr_arg Matrix.transpose h1
      simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
        Matrix.transpose_one] at ht
      exact mul_eq_one_comm.mp ht
    calc pbftRateMatrix f lam μ * (1 - pbftRateMatrix f lam μ)⁻¹
        = (1 - (1 - pbftRateMatrix f lam μ)) * (1 - pbftRateMatrix f lam μ)⁻¹ := by abel_nf
      _ = 1 * (1 - pbftRateMatrix f lam μ)⁻¹ -
            (1 - pbftRateMatrix f lam μ) * (1 - pbftRateMatrix f lam μ)⁻¹ := by
          rw [sub_mul]
      _ = (1 - pbftRateMatrix f lam μ)⁻¹ - 1 := by rw [Matrix.one_mul, hinv]
  have hA2_col : ∀ i : Fin (2 * f + 1),
      ∑ j : Fin (2 * f + 1), pbftBlockA2 f μ i j = pbftBlockB2 f μ i 0 := fun i ↦ by
    simp only [pbftBlockA2_def, pbftBlockB2_def, ProbabilityTheory.hypoQBDDownward_apply,
      pbftServiceRates_apply]
    by_cases hi : i = Fin.last (2 * f)
    · subst hi
      rw [Fintype.sum_eq_single 0]
      · simp
      · intro j hj; simp [hj]
    · have hne : (i : ℕ) ≠ 2 * f := fun h ↦ hi (Fin.ext (by simp [h]))
      simp [hi, hne]
  have hterm2 : ((pbftStationaryLevelVec f lam μ 1 ᵥ*
      (pbftRateMatrix f lam μ * (1 - pbftRateMatrix f lam μ)⁻¹)) ᵥ* pbftBlockA2 f μ) ⬝ᵥ
      (1 : Fin (2 * f + 1) → ℝ) =
      ((pbftStationaryLevelVec f lam μ 1 ᵥ* (1 - pbftRateMatrix f lam μ)⁻¹) ᵥ*
        pbftBlockB2 f μ) 0 -
      (pbftStationaryLevelVec f lam μ 1 ᵥ* pbftBlockB2 f μ) 0 := by
    rw [hR_comm, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.sub_vecMul]
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, Pi.one_apply, mul_one,
      Finset.sum_sub_distrib]
    congr 1 <;>
      · rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hA2_col]
  rw [pbftBlockPeggedRate, hterm2, add_sub_cancel]
  have hlast_vec : (pbftStationaryLevelVec f lam μ 1 ᵥ* (1 - pbftRateMatrix f lam μ)⁻¹)
      (Fin.last (2 * f)) = lam * (pbftServiceRates f μ (Fin.last (2 * f)))⁻¹ := by
    have hU : (1 - pbftRateMatrix f lam μ)⁻¹ =
        (1 + lam • ProbabilityTheory.hypoDriftResolvent lam (pbftServiceRates f μ))ᵀ := by
      have ht := congr_arg Matrix.transpose
        (ProbabilityTheory.inv_one_sub_hypoRateMatrix hu)
      simpa only [pbftRateMatrix_def, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
        Matrix.transpose_one] using ht
    rw [hU]
    simp only [Matrix.vecMul, dotProduct, pbftStationaryLevelVec_def,
      ProbabilityTheory.hypoInfLevelVec_succ,
      ProbabilityTheory.hypoInfStationary_some_eq_pow_apply, Matrix.transpose_apply]
    simp_rw [zero_add, pow_one, mul_assoc]
    rw [← Finset.mul_sum]
    have hmul : ∑ x : Fin (2 * f + 1),
        ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ) x 0 *
          (1 + lam • ProbabilityTheory.hypoDriftResolvent lam (pbftServiceRates f μ))
            (Fin.last (2 * f)) x =
        ((1 + lam • ProbabilityTheory.hypoDriftResolvent lam (pbftServiceRates f μ)) *
          ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ))
            (Fin.last (2 * f)) 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have hstep : (1 + lam • ProbabilityTheory.hypoDriftResolvent lam (pbftServiceRates f μ)) *
        ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ) =
        lam • ProbabilityTheory.hypoDriftResolvent lam (pbftServiceRates f μ) := by
      let W := 1 + lam • ProbabilityTheory.hypoDriftResolvent lam (pbftServiceRates f μ)
      have hs : W - W * ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ) = 1 := by
        simpa only [W, mul_sub, mul_one] using
          mul_eq_one_comm.mp
            (ProbabilityTheory.one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent hu)
      calc W * ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ)
          = W - (W - W * ProbabilityTheory.hypoRateMatrix lam (pbftServiceRates f μ)) := by abel
        _ = lam • ProbabilityTheory.hypoDriftResolvent lam (pbftServiceRates f μ) := by
            rw [hs]; dsimp only [W]; abel
    rw [hmul, hstep, Matrix.smul_apply, smul_eq_mul,
      ProbabilityTheory.hypoDriftResolvent_apply, ite_eq_left (Fin.zero_le _)]
    have hsum0 : ∑ m ∈ Finset.Ici (0 : Fin (2 * f + 1)), (pbftServiceRates f μ m)⁻¹ =
        ∑ m : Fin (2 * f + 1), (pbftServiceRates f μ m)⁻¹ :=
      Finset.sum_congr (by ext m; simp) fun _ _ ↦ rfl
    rw [hsum0]
    let ρ := ProbabilityTheory.hypoQueueUtilization lam (pbftServiceRates f μ)
    have h1ρ : 1 - ρ ≠ 0 := hu.one_sub_utilization_pos.ne'
    have hρ_def : lam * ∑ m : Fin (2 * f + 1), (pbftServiceRates f μ m)⁻¹ = ρ :=
      (ProbabilityTheory.hypoQueueUtilization_apply lam (pbftServiceRates f μ)).symm
    have hden := mul_inv_cancel₀ h1ρ
    rw [div_eq_mul_inv]
    linear_combination lam * (pbftServiceRates f μ (Fin.last (2 * f)))⁻¹ *
      (lam * ∑ m : Fin (2 * f + 1), (pbftServiceRates f μ m)⁻¹) * hden +
      lam * (pbftServiceRates f μ (Fin.last (2 * f)))⁻¹ * hρ_def
  simp only [Matrix.vecMul, dotProduct, pbftBlockB2_def]
  rw [Fintype.sum_eq_single (Fin.last (2 * f))]
  · simp only [↓reduceIte]
    change (pbftStationaryLevelVec f lam μ 1 ᵥ* (1 - pbftRateMatrix f lam μ)⁻¹)
      (Fin.last (2 * f)) * (((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ) = lam
    rw [hlast_vec, pbftServiceRates_apply, Fin.val_last]
    have hpos : ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ ≠ 0 :=
      (pbftServiceRates_pos hμ f (Fin.last (2 * f))).ne'
    exact inv_mul_cancel_right₀ hpos lam
  · intro i hi; simp [hi]

/-! ### Section 3(d): Stationary Block-Pegged Reward per Unit Time of the Major Node $\Upsilon$ -/

/-- Performance measure `(d)`: stationary block-pegged reward per unit time of a major node,
$\Upsilon = \frac{1}{N} \gamma c$. -/
noncomputable def pbftMajorNodeRewardRate (f : ℕ) (lam μ c : ℝ) : ℝ :=
  pbftMajorNodeProb f * (pbftBlockPeggedRate f lam μ * c)

/-- Closed-form evaluation $\Upsilon = \frac{\lambda c}{3f + 1}$ under $\rho < 1$. -/
theorem pbftMajorNodeRewardRate_eq {f : ℕ} {lam μ c : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ : pbftTrafficIntensity f lam μ < 1) :
    pbftMajorNodeRewardRate f lam μ c = lam * c / (pbftNodeCount f : ℝ) := by
  rw [pbftMajorNodeRewardRate, pbftBlockPeggedRate_eq_arrival_rate hlam hμ hρ,
    pbftMajorNodeProb_apply]
  ring

/-! ### Section 4: Numerical Parameter Regimes and Monotonicity Properties -/

private lemma pbftHarmonicTail_lt_two (f : ℕ) :
    ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ) < 2 := by
  have hterm : ∀ k ∈ Finset.range (2 * f + 1),
      1 / ((pbftNodeCount f - k : ℕ) : ℝ) ≤ 1 / ((f + 1 : ℕ) : ℝ) := fun k hk ↦ by
    have hk_lt : k < 2 * f + 1 := Finset.mem_range.mp hk
    have hsub : f + 1 ≤ pbftNodeCount f - k := by rw [pbftNodeCount_apply]; omega
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hsub)
  have hsum : ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ) ≤
      ((2 * f + 1 : ℕ) : ℝ) * (1 / ((f + 1 : ℕ) : ℝ)) := by
    calc ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ)
        ≤ ∑ _ ∈ Finset.range (2 * f + 1), 1 / ((f + 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = ((2 * f + 1 : ℕ) : ℝ) * (1 / ((f + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlt : ((2 * f + 1 : ℕ) : ℝ) * (1 / ((f + 1 : ℕ) : ℝ)) < 2 := by
    rw [mul_one_div, div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    push_cast
    linarith
  exact hsum.trans_lt hlt

/-- **Section 4, Group One Stability**: for $\lambda = 1$, $\mu > 3$ (covering $\mu \in (3, 9)$),
and every Byzantine fault threshold $f \in \mathbb{N}$ (including $f = 50, 100, 320$), the PBFT
system satisfies $\rho < 1$. -/
theorem pbft_group_one_stable (f : ℕ) {μ : ℝ} (hμ : 3 < μ) :
    pbftTrafficIntensity f 1 μ < 1 := by
  rw [pbftTrafficIntensity_apply]
  have hpos_μ : 0 < μ := by linarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (2 * f + 1),
      1 / ((pbftNodeCount f - k : ℕ) : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hlt := pbftHarmonicTail_lt_two f
  calc (1 / μ) * ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ)
      ≤ (1 / μ) * 2 := mul_le_mul_of_nonneg_left hlt.le (one_div_nonneg.mpr hpos_μ.le)
    _ < 1 := by rw [one_div_mul_eq_div, div_lt_one hpos_μ]; linarith

/-- **Section 4, Group Two Stability**: for $\mu = 9$, $0 < \lambda < 3$ (covering
$\lambda \in (1, 3)$), and every $f \in \mathbb{N}$ (including $f = 50, 100, 320$), the PBFT
system satisfies $\rho < 1$. -/
theorem pbft_group_two_stable (f : ℕ) {lam : ℝ} (hlam0 : 0 < lam) (hlam3 : lam < 3) :
    pbftTrafficIntensity f lam 9 < 1 := by
  rw [pbftTrafficIntensity_apply]
  have hlt := pbftHarmonicTail_lt_two f
  calc (lam / 9) * ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ)
      ≤ (lam / 9) * 2 := mul_le_mul_of_nonneg_left hlt.le (by linarith)
    _ < 1 := by linarith

/-- In the stable regime, $E[M]$ strictly decreases as $\mu$ increases for $f \ge 1$ and
$\lambda > 0$. -/
theorem pbftMeanVerifiedNodes_strictAntiOn_mu {f : ℕ} (hf : 1 ≤ f) {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμlt : μ₁ < μ₂)
    (hρ₁ : pbftTrafficIntensity f lam μ₁ < 1) (hρ₂ : pbftTrafficIntensity f lam μ₂ < 1) :
    pbftMeanVerifiedNodes f lam μ₂ < pbftMeanVerifiedNodes f lam μ₁ := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμlt
  rw [pbftMeanVerifiedNodes_eq_closed_form hlam hμ₁ hρ₁,
    pbftMeanVerifiedNodes_eq_closed_form hlam hμ₂ hρ₂]
  have hsum_pos : 0 < ∑ m ∈ Finset.range (2 * f + 1),
      (m : ℝ) / ((pbftNodeCount f - m : ℕ) : ℝ) := by
    refine Finset.sum_pos' (fun m _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ⟨1, Finset.mem_range.mpr (by omega), div_pos (Nat.cast_pos.mpr zero_lt_one)
        (Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega))⟩
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hlam hμ₁ hμlt) hsum_pos

/-- In the stable regime, $E[M]$ strictly increases as $\lambda$ increases for $f \ge 1$ and
$\mu > 0$. -/
theorem pbftMeanVerifiedNodes_strictMonoOn_lam {f : ℕ} (hf : 1 ≤ f) {lam₁ lam₂ μ : ℝ}
    (hlam₁ : 0 < lam₁) (hlamlt : lam₁ < lam₂) (hμ : 0 < μ)
    (hρ₁ : pbftTrafficIntensity f lam₁ μ < 1) (hρ₂ : pbftTrafficIntensity f lam₂ μ < 1) :
    pbftMeanVerifiedNodes f lam₁ μ < pbftMeanVerifiedNodes f lam₂ μ := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlamlt
  rw [pbftMeanVerifiedNodes_eq_closed_form hlam₁ hμ hρ₁,
    pbftMeanVerifiedNodes_eq_closed_form hlam₂ hμ hρ₂]
  have hsum_pos : 0 < ∑ m ∈ Finset.range (2 * f + 1),
      (m : ℝ) / ((pbftNodeCount f - m : ℕ) : ℝ) := by
    refine Finset.sum_pos' (fun m _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ⟨1, Finset.mem_range.mpr (by omega), div_pos (Nat.cast_pos.mpr zero_lt_one)
        (Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega))⟩
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlamlt hμ) hsum_pos

/-- In the stable regime, $E[K]$ strictly decreases as $\mu$ increases for $\lambda > 0$. -/
theorem pbftMeanPackages_strictAntiOn_mu {f : ℕ} {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμlt : μ₁ < μ₂)
    (hρ₁ : pbftTrafficIntensity f lam μ₁ < 1) (hρ₂ : pbftTrafficIntensity f lam μ₂ < 1) :
    pbftMeanPackages f lam μ₂ < pbftMeanPackages f lam μ₁ := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμlt
  rw [pbftMeanPackages_eq_pollaczek_khinchine hlam hμ₁ hρ₁,
    pbftMeanPackages_eq_pollaczek_khinchine hlam hμ₂ hρ₂,
    ProbabilityTheory.hypoInfMeanCustomers_apply, ProbabilityTheory.hypoInfMeanCustomers_apply,
    ← pbftTrafficIntensity_eq_hypoQueueUtilization, ← pbftTrafficIntensity_eq_hypoQueueUtilization]
  have hsum_pos : 0 < ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ) :=
    Finset.sum_pos (fun k hk ↦ one_div_pos.mpr
      (Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; have := Finset.mem_range.mp hk; omega)))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hρ_lt : pbftTrafficIntensity f lam μ₂ < pbftTrafficIntensity f lam μ₁ := by
    simp only [pbftTrafficIntensity_apply]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hlam hμ₁ hμlt) hsum_pos
  have hS2_lt : ProbabilityTheory.hypoServiceSecondMoment (pbftServiceRates f μ₂) <
      ProbabilityTheory.hypoServiceSecondMoment (pbftServiceRates f μ₁) := by
    simp only [ProbabilityTheory.hypoServiceSecondMoment_apply, pbftServiceRates_apply, mul_inv]
    have h1 : ∑ j : Fin (2 * f + 1), ((pbftNodeCount f - j.val : ℕ) : ℝ)⁻¹ * μ₂⁻¹ <
        ∑ j : Fin (2 * f + 1), ((pbftNodeCount f - j.val : ℕ) : ℝ)⁻¹ * μ₁⁻¹ :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ fun j _ ↦
        mul_lt_mul_of_pos_left (inv_strictAnti₀ hμ₁ hμlt)
          (inv_pos.mpr (Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega)))
    have h2 : ∑ j : Fin (2 * f + 1), (((pbftNodeCount f - j.val : ℕ) : ℝ)⁻¹ * μ₂⁻¹) ^ 2 <
        ∑ j : Fin (2 * f + 1), (((pbftNodeCount f - j.val : ℕ) : ℝ)⁻¹ * μ₁⁻¹) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ fun j _ ↦ by
        have hp : 0 < ((pbftNodeCount f - j.val : ℕ) : ℝ)⁻¹ * μ₂⁻¹ :=
          mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega)))
            (inv_pos.mpr hμ₂)
        exact sq_lt_sq.mpr (by
          rw [abs_of_pos hp, abs_of_pos (hp.trans (mul_lt_mul_of_pos_left (inv_strictAnti₀ hμ₁ hμlt)
            (inv_pos.mpr (Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega)))))]
          exact mul_lt_mul_of_pos_left (inv_strictAnti₀ hμ₁ hμlt)
            (inv_pos.mpr (Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega))))
    have hs1_pos : 0 < ∑ j : Fin (2 * f + 1), ((pbftNodeCount f - j.val : ℕ) : ℝ)⁻¹ * μ₂⁻¹ :=
      Finset.sum_pos (fun j _ ↦ mul_pos (inv_pos.mpr (Nat.cast_pos.mpr
        (by rw [pbftNodeCount_apply]; omega))) (inv_pos.mpr hμ₂)) ⟨0, Finset.mem_univ 0⟩
    have hs1_pos' : 0 ≤ ∑ j : Fin (2 * f + 1), ((pbftNodeCount f - j.val : ℕ) : ℝ)⁻¹ * μ₁⁻¹ :=
      hs1_pos.le.trans h1.le
    exact add_lt_add (sq_lt_sq.mpr (by rwa [abs_of_pos hs1_pos, abs_of_nonneg hs1_pos'])) h2
  have hS2_pos : 0 < ProbabilityTheory.hypoServiceSecondMoment (pbftServiceRates f μ₂) := by
    simp only [ProbabilityTheory.hypoServiceSecondMoment_apply]
    refine add_pos_of_nonneg_of_pos (sq_nonneg _) (Finset.sum_pos (fun j _ ↦ sq_pos_of_pos
      (inv_pos.mpr (pbftServiceRates_pos hμ₂ f j))) ⟨0, Finset.mem_univ 0⟩)
  have hfrac : lam ^ 2 * ProbabilityTheory.hypoServiceSecondMoment (pbftServiceRates f μ₂) /
      (2 * (1 - pbftTrafficIntensity f lam μ₂)) <
      lam ^ 2 * ProbabilityTheory.hypoServiceSecondMoment (pbftServiceRates f μ₁) /
      (2 * (1 - pbftTrafficIntensity f lam μ₁)) :=
    div_lt_div₀ (mul_lt_mul_of_pos_left hS2_lt (sq_pos_of_pos hlam))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hρ_lt.le 1) zero_le_two)
      (mul_pos (sq_pos_of_pos hlam) (hS2_pos.trans hS2_lt)).le
      (mul_pos two_pos (sub_pos.mpr hρ₁))
  linarith

/-- In the stable regime, $\Upsilon = \frac{\lambda c}{3f + 1}$ strictly increases with $\lambda$
for $\mu > 0$ and $c > 0$. -/
theorem pbftMajorNodeRewardRate_strictMonoOn_lam {f : ℕ} {lam₁ lam₂ μ c : ℝ}
    (hlam₁ : 0 < lam₁) (hlamlt : lam₁ < lam₂) (hμ : 0 < μ) (hc : 0 < c)
    (hρ₁ : pbftTrafficIntensity f lam₁ μ < 1) (hρ₂ : pbftTrafficIntensity f lam₂ μ < 1) :
    pbftMajorNodeRewardRate f lam₁ μ c < pbftMajorNodeRewardRate f lam₂ μ c := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlamlt
  rw [pbftMajorNodeRewardRate_eq hlam₁ hμ hρ₁, pbftMajorNodeRewardRate_eq hlam₂ hμ hρ₂]
  have hN : (0 : ℝ) < (pbftNodeCount f : ℝ) := Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlamlt hc) hN

/-- In the stable regime, $\Upsilon = \frac{\lambda c}{3f + 1}$ strictly decreases as the fault
threshold $f$ (and hence network size $N = 3f + 1$) increases for $\lambda > 0$ and $c > 0$
(matching Figure 4 right and Figure 6 right of the source paper). -/
theorem pbftMajorNodeRewardRate_strictAnti_f {f₁ f₂ : ℕ} (hf : f₁ < f₂) {lam μ c : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hc : 0 < c)
    (hρ₁ : pbftTrafficIntensity f₁ lam μ < 1) (hρ₂ : pbftTrafficIntensity f₂ lam μ < 1) :
    pbftMajorNodeRewardRate f₂ lam μ c < pbftMajorNodeRewardRate f₁ lam μ c := by
  rw [pbftMajorNodeRewardRate_eq hlam hμ hρ₁, pbftMajorNodeRewardRate_eq hlam hμ hρ₂]
  have hnum : 0 < lam * c := mul_pos hlam hc
  have hN₁ : (0 : ℝ) < (pbftNodeCount f₁ : ℝ) :=
    Nat.cast_pos.mpr (by rw [pbftNodeCount_apply]; omega)
  have hNlt : (pbftNodeCount f₁ : ℝ) < (pbftNodeCount f₂ : ℝ) :=
    Nat.cast_lt.mpr (by simp only [pbftNodeCount_apply]; omega)
  exact div_lt_div_of_pos_left hnum hN₁ hNlt

end Papers.arxiv_2107_00183
