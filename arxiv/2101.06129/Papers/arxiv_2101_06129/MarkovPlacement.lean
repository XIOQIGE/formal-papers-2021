module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Siew, Kun Guo, Desmond Cai, Lingxiang
   Li, Tony Q. S. Quek, "Let's Share VMs: Optimal Placement and Pricing across Base Stations in
   MEC Systems", arXiv:2101.06129 (v1), https://arxiv.org/abs/2101.06129. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06129.SystemModel
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.MarkovProcess.Lumpability
public import PaperLib.Probability.MarkovProcess.ContinuousMixing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Markov Approximation VM Placement (`MAP`) and Continuous-Time Markov Chain Convergence

Formalizes the Markov Approximation VM Placement (`MAP`) algorithm and its theoretical guarantees
under standard Lean axioms, developing the probability-simplex reformulation (`VP-EQ`), the
log-sum-exp smooth approximation and its $\beta^{-1} \log |\mathbb{V}|$ optimality gap, the
entropy-regularized convex conjugate formulation (`VP-approx`) and its unique Gibbs–Boltzmann
optimizer $\pi^*$, and the single-VM-migration continuous-time Markov chain (`mapGenerator`) with
detailed balance, global balance, uniformized irreducibility and primitivity, and total-variation
convergence to $\pi^*$.

## Main declarations

- `Papers.arxiv_2101_06129.vpEqObj`, `Papers.arxiv_2101_06129.vpEqObj_le_vpOptRev`,
  `Papers.arxiv_2101_06129.isGreatest_vpEqObj_eq_vpOptRev`: probability-simplex reformulation
  `VP-EQ` of the VM placement master problem `VP`.
- `Papers.arxiv_2101_06129.vpLogSumExp`, `Papers.arxiv_2101_06129.vpOptRev_le_vpLogSumExp`,
  `Papers.arxiv_2101_06129.vpLogSumExp_le_vpOptRev_add`,
  `Papers.arxiv_2101_06129.vpLogSumExp_bounds`,
  `Papers.arxiv_2101_06129.vpLogSumExp_le_vpOptRev_add_choose`,
  `Papers.arxiv_2101_06129.tendsto_vpLogSumExp_atTop`: log-sum-exp approximation, uniform
  sandwich bounds, and asymptotic optimality as $\beta \to +\infty$.
- `Papers.arxiv_2101_06129.vpApproxObj`, `Papers.arxiv_2101_06129.mapStationaryDist`,
  `Papers.arxiv_2101_06129.isSimplexWeightOn_mapStationaryDist`,
  `Papers.arxiv_2101_06129.vpApproxObj_mapStationaryDist_eq_vpLogSumExp`,
  `Papers.arxiv_2101_06129.vpApproxObj_le_vpLogSumExp`,
  `Papers.arxiv_2101_06129.vpApproxObj_eq_vpLogSumExp_iff`,
  `Papers.arxiv_2101_06129.isGreatest_vpApproxObj`,
  `Papers.arxiv_2101_06129.vpApproxLagrangian`,
  `Papers.arxiv_2101_06129.vpApproxLagrangian_def`,
  `Papers.arxiv_2101_06129.vpApproxLagrangian_eq_vpApproxObj`,
  `Papers.arxiv_2101_06129.vpApproxMultiplier`,
  `Papers.arxiv_2101_06129.vpApproxMultiplier_def`,
  `Papers.arxiv_2101_06129.vpApproxMultiplier_eq`,
  `Papers.arxiv_2101_06129.vpApprox_kkt_stationarity`,
  `Papers.arxiv_2101_06129.mapStationaryDist_eq_exp_kkt`,
  `Papers.arxiv_2101_06129.eq_mapStationaryDist_of_kkt`,
  `Papers.arxiv_2101_06129.vpOptRev_sub_vpEqObj_mapStationaryDist_le`: entropy-regularized
  formulation `VP-approx`, Lagrangian and KKT stationarity conditions, unique Gibbs–Boltzmann
  maximizer $\pi^*$, and expected revenue gap bound.
- `Papers.arxiv_2101_06129.IsSingleVMMigration`,
  `Papers.arxiv_2101_06129.exists_singleVMMigration_chain`,
  `Papers.arxiv_2101_06129.mapRateKernel`, `Papers.arxiv_2101_06129.mapGenerator`,
  `Papers.arxiv_2101_06129.isMarkovGenerator_mapGenerator`,
  `Papers.arxiv_2101_06129.mapGenerator_detailedBalance`,
  `Papers.arxiv_2101_06129.isCTMCGlobalBalance_mapStationaryDist`,
  `Papers.arxiv_2101_06129.isIrreducible_uniformizedChain_mapGenerator`,
  `Papers.arxiv_2101_06129.isPrimitive_uniformizedChain_mapGenerator`,
  `Papers.arxiv_2101_06129.tendsto_mapGenerator_ctmcMaxTvDist`,
  `Papers.arxiv_2101_06129.tendsto_vecMul_exp_mapGenerator_tvDistVec`,
  `Papers.arxiv_2101_06129.exists_mapGenerator_mixingTime`,
  `Papers.arxiv_2101_06129.exists_ergodic_reversible_ctmc_with_stationary_dist`: single-VM
  migration graph connectivity, conservative CTMC rate matrix `mapGenerator`, reversibility,
  primitivity of uniformized chains, and continuous-time total-variation mixing to $\pi^*$.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`, Section IV
  `` / ``):
  - Equation (4) (`\textbf{VP-EQ}`): `vpEqObj`, `vpEqObj_le_vpOptRev`,
    `isGreatest_vpEqObj_eq_vpOptRev`.
  - Proposition 1 (``, Equation (5)) and $\beta \to \infty$ limit:
    `vpLogSumExp`, `vpOptRev_le_vpLogSumExp`, `vpLogSumExp_le_vpOptRev_add`,
    `vpLogSumExp_bounds`, `vpLogSumExp_le_vpOptRev_add_choose`, `tendsto_vpLogSumExp_atTop`.
  - Convex conjugate identity and Equation (6) (`\textbf{VP-approx}`): `vpApproxObj`,
    `vpApproxObj_mapStationaryDist_eq_vpLogSumExp`, `vpApproxObj_le_vpLogSumExp`,
    `isGreatest_vpApproxObj`.
  - Theorem 1 (``, Equation (7)): `mapStationaryDist`,
    `isSimplexWeightOn_mapStationaryDist`, `vpApproxObj_eq_vpLogSumExp_iff`,
    `vpOptRev_sub_vpEqObj_mapStationaryDist_le`.
  - Theorem 1 proof — Lagrangian and KKT stationarity (Equations (8)–(10),
    `main.tex:471–481`): `vpApproxLagrangian`, `vpApproxLagrangian_def`,
    `vpApproxLagrangian_eq_vpApproxObj`, `vpApproxMultiplier`, `vpApproxMultiplier_def`,
    `vpApproxMultiplier_eq`, `vpApprox_kkt_stationarity`, `mapStationaryDist_eq_exp_kkt`,
    `eq_mapStationaryDist_of_kkt`.
  - Lemma 1 and Equation (12) (``): `IsSingleVMMigration`,
    `exists_singleVMMigration_chain`, `mapRateKernel`, `mapGenerator`,
    `isMarkovGenerator_mapGenerator`, `mapGenerator_detailedBalance`,
    `isCTMCGlobalBalance_mapStationaryDist`, `isIrreducible_uniformizedChain_mapGenerator`,
    `isPrimitive_uniformizedChain_mapGenerator`, `tendsto_mapGenerator_ctmcMaxTvDist`,
    `tendsto_vecMul_exp_mapGenerator_tvDistVec`, `exists_mapGenerator_mixingTime`,
    `exists_ergodic_reversible_ctmc_with_stationary_dist`.
  - Section VII (``): `sectionVISimNetwork_mapGenerator_isMarkovGenerator`,
    `sectionVISimNetwork_mapGenerator_isCTMCGlobalBalance`,
    `sectionVISimNetwork_mapGenerator_tendsto_ctmcMaxTvDist`,
    `sectionVISimNetwork_mapGenerator_ne_zero`, `sectionVISimNetwork_vpLogSumExp_bounds`.

## Formalization Notes

Theorem 1's statement (``, Equation (7)) is sound, as are the Lagrangian
and KKT stationarity equations (Equations (8)–(10), `main.tex:471–481`). However, Equation (11)
(`main.tex:479`) in the proof of Theorem 1 writes $\lambda \ge 0$ for the equality-constraint
multiplier $\lambda^* = \mathrm{vpLogSumExp} - 1 / \beta$, which is unconstrained in sign and
can be strictly negative (counterexample in `Errata.lean` and `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators Matrix

section MarkovApproximation

variable {K : ℕ}

/-! ### 1. Probability-Simplex Reformulation (`VP-EQ`) -/

/-- Expected network revenue `∑ v ∈ V, π v * npOptRev net v` of a time-sharing distribution `π`
over VM placement configurations in `VP-EQ`. -/
noncomputable def vpEqObj (net : MECNetwork K) (π : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ v ∈ vmConfigFinset K net.totalVMs, π v * npOptRev net v

/-- Definitional expansion of `vpEqObj`. -/
lemma vpEqObj_def (net : MECNetwork K) (π : (Fin K → ℕ) → ℝ) :
    vpEqObj net π = ∑ v ∈ vmConfigFinset K net.totalVMs, π v * npOptRev net v :=
  rfl

/-- Expected network revenue `vpEqObj net π` is nonnegative on probability simplex weights. -/
lemma vpEqObj_nonneg (net : MECNetwork K) {π : (Fin K → ℕ) → ℝ}
    (hπ : (vmConfigFinset K net.totalVMs).IsSimplexWeightOn π) :
    0 ≤ vpEqObj net π := by
  rw [vpEqObj_def]
  exact Finset.sum_nonneg fun v hv ↦ mul_nonneg (hπ.1 v hv) (npOptRev_nonneg net v)

/-- Every probability simplex weight `π` over `vmConfigFinset K net.totalVMs` has expected
revenue `vpEqObj net π` at most `vpOptRev net hK`. -/
theorem vpEqObj_le_vpOptRev (net : MECNetwork K) (hK : 0 < K) {π : (Fin K → ℕ) → ℝ}
    (hπ : (vmConfigFinset K net.totalVMs).IsSimplexWeightOn π) :
    vpEqObj net π ≤ vpOptRev net hK := by
  calc
    vpEqObj net π
      = ∑ v ∈ vmConfigFinset K net.totalVMs, π v * npOptRev net v := vpEqObj_def net π
    _ ≤ ∑ v ∈ vmConfigFinset K net.totalVMs, π v * vpOptRev net hK :=
        Finset.sum_le_sum fun v hv ↦
          mul_le_mul_of_nonneg_left (npOptRev_le_vpOptRev net hK hv) (hπ.1 v hv)
    _ = (∑ v ∈ vmConfigFinset K net.totalVMs, π v) * vpOptRev net hK :=
        (Finset.sum_mul _ _ _).symm
    _ = vpOptRev net hK := by rw [hπ.2, one_mul]

/-- Exact equivalence of `VP-EQ` and `VP`: `vpOptRev net hK` is the greatest value (`IsGreatest`)
of `vpEqObj net π` over all probability simplex weights `π` on `vmConfigFinset K net.totalVMs`. -/
theorem isGreatest_vpEqObj_eq_vpOptRev (net : MECNetwork K) (hK : 0 < K) :
    IsGreatest
      ((vpEqObj net) '' {π | (vmConfigFinset K net.totalVMs).IsSimplexWeightOn π})
      (vpOptRev net hK) := by
  classical
  obtain ⟨vStar, hvStar_mem, hvStar_eq⟩ := (isGreatest_vpOptRev net hK).1
  let π : (Fin K → ℕ) → ℝ := fun v ↦ if v = vStar then 1 else 0
  have hπ : (vmConfigFinset K net.totalVMs).IsSimplexWeightOn π := by
    refine ⟨fun v _ ↦ by dsimp only [π]; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_ite_eq' (vmConfigFinset K net.totalVMs) vStar (fun _ ↦ (1 : ℝ))]
    split_ifs with hmem
    · rfl
    · exact False.elim (hmem hvStar_mem)
  refine ⟨⟨π, hπ, ?_⟩, ?_⟩
  · rw [vpEqObj_def]
    have hterm : ∀ v ∈ vmConfigFinset K net.totalVMs,
        π v * npOptRev net v = if v = vStar then npOptRev net vStar else 0 := by
      intro v _
      dsimp only [π]
      split_ifs with h
      · subst h; simp
      · simp
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' (vmConfigFinset K net.totalVMs) vStar (fun _ ↦ npOptRev net vStar)]
    split_ifs with hmem
    · exact hvStar_eq
    · exact False.elim (hmem hvStar_mem)
  · rintro _ ⟨q, hq, rfl⟩
    exact vpEqObj_le_vpOptRev net hK hq

/-! ### 2. Log-Sum-Exp Approximation and Optimality Gap -/

/-- Smooth log-sum-exp approximation `(1 / β) * log ∑ v ∈ V, exp (β * npOptRev net v)` to
`vpOptRev net hK` at inverse-temperature parameter `β`. -/
noncomputable def vpLogSumExp (net : MECNetwork K) (β : ℝ) : ℝ :=
  (1 / β) * (vmConfigFinset K net.totalVMs).logSumExp (fun v ↦ β * npOptRev net v)

/-- Definitional expansion of `vpLogSumExp`. -/
lemma vpLogSumExp_def (net : MECNetwork K) (β : ℝ) :
    vpLogSumExp net β =
      (1 / β) * (vmConfigFinset K net.totalVMs).logSumExp (fun v ↦ β * npOptRev net v) :=
  rfl

/-- Lower bound for the log-sum-exp approximation: `vpOptRev net hK ≤ vpLogSumExp net β` for
`0 < K` and `0 < β`. -/
theorem vpOptRev_le_vpLogSumExp (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β) :
    vpOptRev net hK ≤ vpLogSumExp net β := by
  obtain ⟨vStar, hvStar_mem, hvStar_eq⟩ := (isGreatest_vpOptRev net hK).1
  have hle := Finset.le_logSumExp (fun v ↦ β * npOptRev net v) hvStar_mem
  rw [hvStar_eq] at hle
  rw [vpLogSumExp_def]
  calc
    vpOptRev net hK
      = (1 / β) * (β * vpOptRev net hK) := by rw [← mul_assoc, one_div_mul_cancel hβ.ne', one_mul]
    _ ≤ (1 / β) * (vmConfigFinset K net.totalVMs).logSumExp (fun v ↦ β * npOptRev net v) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hβ.le)

/-- Upper bound for the log-sum-exp approximation: `vpLogSumExp net β` exceeds `vpOptRev net hK`
by at most `(1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card)`. -/
theorem vpLogSumExp_le_vpOptRev_add (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β) :
    vpLogSumExp net β ≤
      vpOptRev net hK + (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card) := by
  have hs := vmConfigFinset_nonempty K net.totalVMs hK
  have hlog := Finset.logSumExp_le_sup'_add_log_card hs (fun v ↦ β * npOptRev net v)
  have hsup : (vmConfigFinset K net.totalVMs).sup' hs (fun v ↦ β * npOptRev net v) ≤
      β * vpOptRev net hK :=
    Finset.sup'_le hs _ fun v hv ↦
      mul_le_mul_of_nonneg_left (npOptRev_le_vpOptRev net hK hv) hβ.le
  rw [vpLogSumExp_def]
  calc
    (1 / β) * (vmConfigFinset K net.totalVMs).logSumExp (fun v ↦ β * npOptRev net v)
      ≤ (1 / β) * (β * vpOptRev net hK + Real.log ((vmConfigFinset K net.totalVMs).card)) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hβ.le)
    _ = vpOptRev net hK + (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card) := by
        rw [mul_add, ← mul_assoc, one_div_mul_cancel hβ.ne', one_mul]

/-- Uniform sandwich bounds for the log-sum-exp approximation `vpLogSumExp net β` when `0 < K` and
`0 < β`. -/
theorem vpLogSumExp_bounds (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β) :
    vpOptRev net hK ≤ vpLogSumExp net β ∧
      vpLogSumExp net β ≤
        vpOptRev net hK + (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card) :=
  ⟨vpOptRev_le_vpLogSumExp net hK hβ, vpLogSumExp_le_vpOptRev_add net hK hβ⟩

/-- Combinatorial form of the log-sum-exp upper bound expressing the configuration-space
cardinality as `(net.totalVMs + K - 1).choose (K - 1)`. -/
theorem vpLogSumExp_le_vpOptRev_add_choose (net : MECNetwork K) (hK : 0 < K) {β : ℝ}
    (hβ : 0 < β) :
    vpLogSumExp net β ≤
      vpOptRev net hK + (1 / β) * Real.log ((net.totalVMs + K - 1).choose (K - 1)) := by
  simpa only [card_vmConfigFinset K net.totalVMs hK] using
    vpLogSumExp_le_vpOptRev_add net hK hβ

/-- Asymptotic optimality of the log-sum-exp approximation as `β → +∞`. -/
theorem tendsto_vpLogSumExp_atTop (net : MECNetwork K) (hK : 0 < K) :
    Filter.Tendsto (vpLogSumExp net) Filter.atTop (nhds (vpOptRev net hK)) := by
  have hgap : Filter.Tendsto
      (fun β : ℝ ↦
        vpOptRev net hK + (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card))
      Filter.atTop (nhds (vpOptRev net hK)) := by
    have hinv : Filter.Tendsto (fun β : ℝ ↦ 1 / β) Filter.atTop (nhds 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hinv.mul_const (Real.log ((vmConfigFinset K net.totalVMs).card)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact vpOptRev_le_vpLogSumExp net hK hβ
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact vpLogSumExp_le_vpOptRev_add net hK hβ

/-! ### 3. Entropy-Regularized Problem (`VP-approx`) and Stationary Distribution -/

/-- Entropy-regularized objective
`∑ v ∈ V, π v * npOptRev net v - (1 / β) * ∑ v ∈ V, π v * log (π v)` of `VP-approx`. -/
noncomputable def vpApproxObj (net : MECNetwork K) (β : ℝ) (π : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ v ∈ vmConfigFinset K net.totalVMs, π v * npOptRev net v -
    (1 / β) * ∑ v ∈ vmConfigFinset K net.totalVMs, π v * Real.log (π v)

/-- Definitional expansion of `vpApproxObj`. -/
lemma vpApproxObj_def (net : MECNetwork K) (β : ℝ) (π : (Fin K → ℕ) → ℝ) :
    vpApproxObj net β π =
      ∑ v ∈ vmConfigFinset K net.totalVMs, π v * npOptRev net v -
        (1 / β) * ∑ v ∈ vmConfigFinset K net.totalVMs, π v * Real.log (π v) :=
  rfl

/-- Gibbs–Boltzmann stationary distribution `π^*` over VM placement configurations at inverse
temperature `β`, defined via `Finset.softmax`. -/
noncomputable def mapStationaryDist (net : MECNetwork K) (β : ℝ) : (Fin K → ℕ) → ℝ :=
  (vmConfigFinset K net.totalVMs).softmax (fun v ↦ β * npOptRev net v)

/-- Definitional expansion of `mapStationaryDist`. -/
lemma mapStationaryDist_def (net : MECNetwork K) (β : ℝ) :
    mapStationaryDist net β =
      (vmConfigFinset K net.totalVMs).softmax (fun v ↦ β * npOptRev net v) :=
  rfl

/-- Pointwise evaluation formula for `mapStationaryDist`. -/
lemma mapStationaryDist_apply (net : MECNetwork K) (β : ℝ) (v : Fin K → ℕ) :
    mapStationaryDist net β v =
      Real.exp (β * npOptRev net v) /
        ∑ v' ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v') :=
  rfl

/-- Every entry of `mapStationaryDist net β` is nonnegative. -/
lemma mapStationaryDist_nonneg (net : MECNetwork K) (β : ℝ) (v : Fin K → ℕ) :
    0 ≤ mapStationaryDist net β v :=
  Finset.softmax_nonneg _ _ v

/-- When `0 < K`, every entry of `mapStationaryDist net β` is strictly positive. -/
lemma mapStationaryDist_pos (net : MECNetwork K) (hK : 0 < K) (β : ℝ) (v : Fin K → ℕ) :
    0 < mapStationaryDist net β v :=
  Finset.softmax_pos (vmConfigFinset_nonempty K net.totalVMs hK) _ v

/-- When `0 < K`, `mapStationaryDist net β` sums to `1` over `vmConfigFinset K net.totalVMs`. -/
@[simp, grind =]
lemma sum_mapStationaryDist (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    ∑ v ∈ vmConfigFinset K net.totalVMs, mapStationaryDist net β v = 1 :=
  Finset.sum_softmax (vmConfigFinset_nonempty K net.totalVMs hK) _

/-- When `0 < K`, `mapStationaryDist net β` is a probability simplex weight on
`vmConfigFinset K net.totalVMs`. -/
theorem isSimplexWeightOn_mapStationaryDist (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    (vmConfigFinset K net.totalVMs).IsSimplexWeightOn (mapStationaryDist net β) :=
  Finset.isSimplexWeightOn_softmax (vmConfigFinset_nonempty K net.totalVMs hK) _

private lemma mul_vpApproxObj_eq (net : MECNetwork K) {β : ℝ} (hβ : β ≠ 0)
    (π : (Fin K → ℕ) → ℝ) :
    β * vpApproxObj net β π =
      ∑ v ∈ vmConfigFinset K net.totalVMs, π v * (β * npOptRev net v) -
        ∑ v ∈ vmConfigFinset K net.totalVMs, π v * Real.log (π v) := by
  rw [vpApproxObj_def, mul_sub, ← mul_assoc, mul_one_div_cancel hβ, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Gibbs variational inequality for `VP-approx`: for any `0 < β` and any probability simplex
weight `π` on `vmConfigFinset K net.totalVMs`, `vpApproxObj net β π ≤ vpLogSumExp net β`. -/
theorem vpApproxObj_le_vpLogSumExp (net : MECNetwork K) {β : ℝ} (hβ : 0 < β)
    {π : (Fin K → ℕ) → ℝ} (hπ : (vmConfigFinset K net.totalVMs).IsSimplexWeightOn π) :
    vpApproxObj net β π ≤ vpLogSumExp net β := by
  have hle := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hπ (fun v ↦ β * npOptRev net v)
  rw [← mul_vpApproxObj_eq net hβ.ne' π] at hle
  rw [vpLogSumExp_def]
  calc
    vpApproxObj net β π
      = (1 / β) * (β * vpApproxObj net β π) := by
          rw [← mul_assoc, one_div_mul_cancel hβ.ne', one_mul]
    _ ≤ (1 / β) * (vmConfigFinset K net.totalVMs).logSumExp (fun v ↦ β * npOptRev net v) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hβ.le)

/-- Uniqueness characterization for `VP-approx`: a probability simplex weight `π` on
`vmConfigFinset K net.totalVMs` attains `vpLogSumExp net β` (`0 < β`) if and only if `π` agrees
on `vmConfigFinset K net.totalVMs` with `mapStationaryDist net β`. -/
theorem vpApproxObj_eq_vpLogSumExp_iff (net : MECNetwork K) {β : ℝ} (hβ : 0 < β)
    {π : (Fin K → ℕ) → ℝ} (hπ : (vmConfigFinset K net.totalVMs).IsSimplexWeightOn π) :
    vpApproxObj net β π = vpLogSumExp net β ↔
      ∀ v ∈ vmConfigFinset K net.totalVMs, π v = mapStationaryDist net β v := by
  have heq := Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hπ (fun v ↦ β * npOptRev net v)
  have hsoft : ∀ x, mapStationaryDist net β x =
      (vmConfigFinset K net.totalVMs).softmax (fun v ↦ β * npOptRev net v) x := fun _ ↦ rfl
  simp_rw [hsoft]
  rw [← mul_vpApproxObj_eq net hβ.ne' π] at heq
  rw [← heq, vpLogSumExp_def]
  constructor
  · intro h
    rw [h, ← mul_assoc, mul_one_div_cancel hβ.ne', one_mul]
  · intro h
    rw [← h, ← mul_assoc, one_div_mul_cancel hβ.ne', one_mul]

/-- Convex conjugate identity: evaluating `vpApproxObj net β` at the Gibbs–Boltzmann distribution
`mapStationaryDist net β` recovers `vpLogSumExp net β` when `0 < K` and `0 < β`. -/
theorem vpApproxObj_mapStationaryDist_eq_vpLogSumExp (net : MECNetwork K) (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) :
    vpApproxObj net β (mapStationaryDist net β) = vpLogSumExp net β :=
  (vpApproxObj_eq_vpLogSumExp_iff net hβ (isSimplexWeightOn_mapStationaryDist net hK β)).mpr
    fun _ _ ↦ rfl

/-- Global optimality for `VP-approx`: when `0 < K` and `0 < β`, `vpLogSumExp net β` is the
greatest value (`IsGreatest`) of `vpApproxObj net β` over all probability simplex weights on
`vmConfigFinset K net.totalVMs`. -/
theorem isGreatest_vpApproxObj (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β) :
    IsGreatest
      ((vpApproxObj net β) '' {π | (vmConfigFinset K net.totalVMs).IsSimplexWeightOn π})
      (vpLogSumExp net β) := by
  refine ⟨⟨mapStationaryDist net β, isSimplexWeightOn_mapStationaryDist net hK β,
    vpApproxObj_mapStationaryDist_eq_vpLogSumExp net hK hβ⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact vpApproxObj_le_vpLogSumExp net hβ hπ

/-- Lagrangian `vpApproxObj net β π - lam * ((∑ v ∈ vmConfigFinset K net.totalVMs, π v) - 1)` of
the entropy-regularized optimization problem `VP-approx` with equality multiplier `lam`. -/
noncomputable def vpApproxLagrangian (net : MECNetwork K) (β : ℝ)
    (π : (Fin K → ℕ) → ℝ) (lam : ℝ) : ℝ :=
  vpApproxObj net β π - lam * ((∑ v ∈ vmConfigFinset K net.totalVMs, π v) - 1)

/-- Definitional expansion of `vpApproxLagrangian`. -/
lemma vpApproxLagrangian_def (net : MECNetwork K) (β : ℝ)
    (π : (Fin K → ℕ) → ℝ) (lam : ℝ) :
    vpApproxLagrangian net β π lam =
      vpApproxObj net β π - lam * ((∑ v ∈ vmConfigFinset K net.totalVMs, π v) - 1) :=
  rfl

/-- On any distribution `π` summing to `1` over `vmConfigFinset K net.totalVMs`, the Lagrangian
`vpApproxLagrangian net β π lam` coincides with `vpApproxObj net β π`. -/
lemma vpApproxLagrangian_eq_vpApproxObj (net : MECNetwork K) (β : ℝ)
    {π : (Fin K → ℕ) → ℝ} (lam : ℝ)
    (hπ : ∑ v ∈ vmConfigFinset K net.totalVMs, π v = 1) :
    vpApproxLagrangian net β π lam = vpApproxObj net β π := by
  rw [vpApproxLagrangian_def, hπ, sub_self, mul_zero, sub_zero]

/-- Optimal KKT Lagrange multiplier
`(1 / β) * Real.log (∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1))`
associated with the normalization constraint in `VP-approx`. -/
noncomputable def vpApproxMultiplier (net : MECNetwork K) (β : ℝ) : ℝ :=
  (1 / β) * Real.log (∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1))

/-- Definitional expansion of `vpApproxMultiplier`. -/
lemma vpApproxMultiplier_def (net : MECNetwork K) (β : ℝ) :
    vpApproxMultiplier net β =
      (1 / β) *
        Real.log (∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1)) :=
  rfl

/-- Closed-form identity for the optimal KKT multiplier: for `0 < K` and `0 < β`,
`vpApproxMultiplier net β = vpLogSumExp net β - 1 / β`. -/
theorem vpApproxMultiplier_eq (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β) :
    vpApproxMultiplier net β = vpLogSumExp net β - 1 / β := by
  have hs := vmConfigFinset_nonempty K net.totalVMs hK
  have hshift :
      Real.log (∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1)) =
        (vmConfigFinset K net.totalVMs).logSumExp (fun v ↦ β * npOptRev net v) - 1 := by
    simpa only [sub_eq_add_neg, ← Finset.logSumExp_def] using
      Finset.logSumExp_add_const hs (fun v ↦ β * npOptRev net v) (-1)
  apply mul_left_cancel₀ hβ.ne'
  rw [vpApproxMultiplier_def, vpLogSumExp_def, mul_sub, ← mul_assoc, ← mul_assoc,
    mul_one_div_cancel hβ.ne', one_mul, one_mul, hshift]

/-- First-order KKT stationarity condition for `VP-approx`: for `0 < K` and `0 < β`,
`mapStationaryDist net β` and `vpApproxMultiplier net β` satisfy
`npOptRev net v - (1 / β) * (Real.log (mapStationaryDist net β v) + 1) -
vpApproxMultiplier net β = 0` at every configuration `v`. -/
theorem vpApprox_kkt_stationarity (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β)
    {v : Fin K → ℕ} :
    npOptRev net v - (1 / β) * (Real.log (mapStationaryDist net β v) + 1) -
      vpApproxMultiplier net β = 0 := by
  have hs := vmConfigFinset_nonempty K net.totalVMs hK
  have hlog :
      Real.log (mapStationaryDist net β v) =
        β * npOptRev net v -
          (vmConfigFinset K net.totalVMs).logSumExp (fun v' ↦ β * npOptRev net v') := by
    rw [mapStationaryDist_def]
    exact Finset.log_softmax hs (fun v' ↦ β * npOptRev net v') v
  rw [hlog, vpApproxMultiplier_eq net hK hβ, vpLogSumExp_def]
  have hinv : (1 / β) * β = 1 := one_div_mul_cancel hβ.ne'
  calc
    npOptRev net v -
        (1 / β) *
          (β * npOptRev net v -
            (vmConfigFinset K net.totalVMs).logSumExp (fun v' ↦ β * npOptRev net v') + 1) -
        ((1 / β) * (vmConfigFinset K net.totalVMs).logSumExp (fun v' ↦ β * npOptRev net v') -
          1 / β)
      = npOptRev net v - (1 / β) * β * npOptRev net v := by ring
    _ = 0 := by rw [hinv, one_mul, sub_self]

/-- Exponential KKT representation of `mapStationaryDist`: for `0 < K` and `0 < β`,
`mapStationaryDist net β v = Real.exp (β * (npOptRev net v - vpApproxMultiplier net β) - 1)`. -/
theorem mapStationaryDist_eq_exp_kkt (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β)
    (v : Fin K → ℕ) :
    mapStationaryDist net β v =
      Real.exp (β * (npOptRev net v - vpApproxMultiplier net β) - 1) := by
  have hkkt := vpApprox_kkt_stationarity net hK hβ (v := v)
  have hmul :
      β * ((1 / β) * (Real.log (mapStationaryDist net β v) + 1)) =
        β * (npOptRev net v - vpApproxMultiplier net β) := by
    congr 1
    linarith
  rw [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at hmul
  have hlog :
      Real.log (mapStationaryDist net β v) =
        β * (npOptRev net v - vpApproxMultiplier net β) - 1 := by
    linarith
  rw [← hlog, Real.exp_log (mapStationaryDist_pos net hK β v)]

/-- Converse KKT uniqueness for `VP-approx`: for `0 < K` and `0 < β`, any distribution `π`
that is strictly positive on `vmConfigFinset K net.totalVMs`, sums to `1` over
`vmConfigFinset K net.totalVMs`, and satisfies the first-order KKT stationarity equation
`npOptRev net v - (1 / β) * (Real.log (π v) + 1) - lam = 0` for all
`v ∈ vmConfigFinset K net.totalVMs` has `lam = vpApproxMultiplier net β` and agrees with
`mapStationaryDist net β` on `vmConfigFinset K net.totalVMs`. -/
theorem eq_mapStationaryDist_of_kkt (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β)
    {π : (Fin K → ℕ) → ℝ} (hπ_pos : ∀ v ∈ vmConfigFinset K net.totalVMs, 0 < π v)
    (hπ_sum : ∑ v ∈ vmConfigFinset K net.totalVMs, π v = 1) {lam : ℝ}
    (hkkt : ∀ v ∈ vmConfigFinset K net.totalVMs,
      npOptRev net v - (1 / β) * (Real.log (π v) + 1) - lam = 0) :
    lam = vpApproxMultiplier net β ∧
      ∀ v ∈ vmConfigFinset K net.totalVMs, π v = mapStationaryDist net β v := by
  have hexp :
      ∀ v ∈ vmConfigFinset K net.totalVMs,
        π v = Real.exp (β * npOptRev net v - 1) * Real.exp (-(β * lam)) := by
    intro v hv
    have hmul :
        β * ((1 / β) * (Real.log (π v) + 1)) = β * (npOptRev net v - lam) := by
      congr 1
      linarith [hkkt v hv]
    rw [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at hmul
    have hlog : Real.log (π v) = (β * npOptRev net v - 1) - β * lam := by
      linarith
    rw [← Real.exp_add, ← sub_eq_add_neg, ← hlog, Real.exp_log (hπ_pos v hv)]
  have hsum_eq :
      (∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1)) *
          Real.exp (-(β * lam)) =
        1 := by
    rw [Finset.sum_mul]
    calc
      ∑ v ∈ vmConfigFinset K net.totalVMs,
          Real.exp (β * npOptRev net v - 1) * Real.exp (-(β * lam)) =
        ∑ v ∈ vmConfigFinset K net.totalVMs, π v :=
          Finset.sum_congr rfl (fun v hv ↦ (hexp v hv).symm)
      _ = 1 := hπ_sum
  have hexp_lam :
      Real.exp (β * lam) =
        ∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1) := by
    calc
      Real.exp (β * lam) = 1 * Real.exp (β * lam) := (one_mul _).symm
      _ =
          ((∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1)) *
              Real.exp (-(β * lam))) *
            Real.exp (β * lam) := by
        rw [hsum_eq]
      _ =
          (∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1)) *
            (Real.exp (-(β * lam)) * Real.exp (β * lam)) :=
        mul_assoc _ _ _
      _ = ∑ v ∈ vmConfigFinset K net.totalVMs, Real.exp (β * npOptRev net v - 1) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlam : lam = vpApproxMultiplier net β := by
    apply mul_left_cancel₀ hβ.ne'
    rw [vpApproxMultiplier_def, ← mul_assoc, mul_one_div_cancel hβ.ne', one_mul, ← hexp_lam,
      Real.log_exp]
  refine ⟨hlam, fun v hv ↦ ?_⟩
  rw [hexp v hv, hlam, mapStationaryDist_eq_exp_kkt net hK hβ v, ← Real.exp_add]
  congr 1
  ring

/-- Optimality gap for the expected network revenue under `mapStationaryDist net β`: for `0 < K`
and `0 < β`, `vpOptRev net hK - vpEqObj net (mapStationaryDist net β)` lies in
`[0, (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card)]`. -/
theorem vpOptRev_sub_vpEqObj_mapStationaryDist_le (net : MECNetwork K) (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) :
    0 ≤ vpOptRev net hK - vpEqObj net (mapStationaryDist net β) ∧
      vpOptRev net hK - vpEqObj net (mapStationaryDist net β) ≤
        (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card) := by
  have hs := vmConfigFinset_nonempty K net.totalVMs hK
  have hπ := isSimplexWeightOn_mapStationaryDist net hK β
  refine ⟨sub_nonneg.mpr (vpEqObj_le_vpOptRev net hK hπ), ?_⟩
  have hent := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hπ 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub] at hent
  rw [show (0 : (Fin K → ℕ) → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
    Finset.logSumExp_const hs 0, zero_add] at hent
  have hlog_le : vpLogSumExp net β ≤
      vpEqObj net (mapStationaryDist net β) +
        (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card) := by
    rw [← vpApproxObj_mapStationaryDist_eq_vpLogSumExp net hK hβ, vpApproxObj_def, ← vpEqObj_def]
    have hmul :
        -(1 / β) * ∑ v ∈ vmConfigFinset K net.totalVMs,
            mapStationaryDist net β v * Real.log (mapStationaryDist net β v) ≤
          (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card) := by
      calc
        -(1 / β) * ∑ v ∈ vmConfigFinset K net.totalVMs,
            mapStationaryDist net β v * Real.log (mapStationaryDist net β v)
          = (1 / β) * (-∑ v ∈ vmConfigFinset K net.totalVMs,
              mapStationaryDist net β v * Real.log (mapStationaryDist net β v)) := by ring
        _ ≤ (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card) :=
            mul_le_mul_of_nonneg_left hent (one_div_nonneg.mpr hβ.le)
    linarith
  linarith [vpOptRev_le_vpLogSumExp net hK hβ]

/-! ### 4. Single-VM Migration Graph and MAP Continuous-Time Markov Chain -/

/-- Single-VM migration relation: configuration `v'` is obtained from `v` by migrating one VM
from base station `k₁` (with `0 < v k₁`) to a distinct base station `k₂ ≠ k₁`. -/
def IsSingleVMMigration (v v' : Fin K → ℕ) : Prop :=
  ∃ k₁ k₂ : Fin K, k₁ ≠ k₂ ∧ 0 < v k₁ ∧
    v' = Function.update (Function.update v k₁ (v k₁ - 1)) k₂ (v k₂ + 1)

/-- Definitional expansion of `IsSingleVMMigration`. -/
lemma isSingleVMMigration_def (v v' : Fin K → ℕ) :
    IsSingleVMMigration v v' ↔
      ∃ k₁ k₂ : Fin K, k₁ ≠ k₂ ∧ 0 < v k₁ ∧
        v' = Function.update (Function.update v k₁ (v k₁ - 1)) k₂ (v k₂ + 1) :=
  Iff.rfl

/-- Single-VM migration always transitions to a strictly distinct configuration (`v ≠ v'`). -/
lemma IsSingleVMMigration.ne {v v' : Fin K → ℕ} (h : IsSingleVMMigration v v') : v ≠ v' := by
  obtain ⟨k₁, k₂, hne, hk₁, rfl⟩ := h
  intro heq
  have hk := congrFun heq k₁
  rw [Function.update_of_ne hne, Function.update_self] at hk
  omega

/-- Single-VM migration is symmetric: migrating a VM back from `k₂` to `k₁` inverts the step. -/
lemma IsSingleVMMigration.symm {v v' : Fin K → ℕ} (h : IsSingleVMMigration v v') :
    IsSingleVMMigration v' v := by
  obtain ⟨k₁, k₂, hne, hk₁, rfl⟩ := h
  refine ⟨k₂, k₁, hne.symm, by simp, ?_⟩
  ext k
  by_cases hk1 : k = k₁
  · subst hk1
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
    omega
  · by_cases hk2 : k = k₂
    · subst hk2
      rw [Function.update_of_ne hne.symm, Function.update_self, Function.update_self]
      omega
    · simp [hk1, hk2]

/-- Symmetry equivalence for `IsSingleVMMigration`. -/
lemma isSingleVMMigration_comm (v v' : Fin K → ℕ) :
    IsSingleVMMigration v v' ↔ IsSingleVMMigration v' v :=
  ⟨IsSingleVMMigration.symm, IsSingleVMMigration.symm⟩

/-- Single-VM migration preserves the total number of VMs across all base stations. -/
lemma IsSingleVMMigration.sum_eq {v v' : Fin K → ℕ} (h : IsSingleVMMigration v v') :
    ∑ k : Fin K, v' k = ∑ k : Fin K, v k := by
  obtain ⟨k₁, k₂, hne, hk₁, rfl⟩ := h
  let u := Function.update v k₁ (v k₁ - 1)
  have hu2 : ∑ k : Fin K, Function.update u k₂ (u k₂ + 1) k = (∑ k : Fin K, u k) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₂), Function.update_self]
    have her : ∑ k ∈ Finset.univ.erase k₂, Function.update u k₂ (u k₂ + 1) k =
        ∑ k ∈ Finset.univ.erase k₂, u k :=
      Finset.sum_congr rfl fun k hk ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hk) (u k₂ + 1) u
    rw [her]
    have hsumu : ∑ k : Fin K, u k = u k₂ + ∑ k ∈ Finset.univ.erase k₂, u k :=
      (Finset.add_sum_erase Finset.univ u (Finset.mem_univ k₂)).symm
    omega
  have hu1 : (∑ k : Fin K, u k) + 1 = ∑ k : Fin K, v k := by
    rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ k₁)]
    have huself : u k₁ = v k₁ - 1 := Function.update_self k₁ (v k₁ - 1) v
    have her : ∑ k ∈ Finset.univ.erase k₁, u k = ∑ k ∈ Finset.univ.erase k₁, v k :=
      Finset.sum_congr rfl fun k hk ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hk) (v k₁ - 1) v
    rw [huself, her]
    have hsumv : ∑ k : Fin K, v k = v k₁ + ∑ k ∈ Finset.univ.erase k₁, v k :=
      (Finset.add_sum_erase Finset.univ v (Finset.mem_univ k₁)).symm
    omega
  have huk2 : u k₂ = v k₂ := Function.update_of_ne hne.symm (v k₁ - 1) v
  rw [huk2] at hu2
  dsimp only [u] at hu2 hu1
  exact hu2.trans hu1

/-- Single-VM migration preserves membership in `vmConfigFinset K V`. -/
lemma IsSingleVMMigration.mem_vmConfigFinset {V : ℕ} {v v' : Fin K → ℕ}
    (hv : v ∈ vmConfigFinset K V) (h : IsSingleVMMigration v v') :
    v' ∈ vmConfigFinset K V :=
  Papers.arxiv_2101_06129.mem_vmConfigFinset.mpr
    (h.sum_eq.trans (Papers.arxiv_2101_06129.mem_vmConfigFinset.mp hv))

private def l1ConfigDist (v v' : Fin K → ℕ) : ℕ :=
  ∑ k : Fin K, Int.natAbs ((v k : ℤ) - (v' k : ℤ))

private lemma exists_singleVMMigration_step_towards {V : ℕ} {v v' : Fin K → ℕ}
    (hv : v ∈ vmConfigFinset K V) (hv' : v' ∈ vmConfigFinset K V) (hne : v ≠ v') :
    ∃ w : Fin K → ℕ, IsSingleVMMigration v w ∧ w ∈ vmConfigFinset K V ∧
      l1ConfigDist w v' + 2 = l1ConfigDist v v' := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  have hsum_eq : ∑ k : Fin K, ((v k : ℤ) - (v' k : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin K, (v k : ℤ)) = (V : ℤ) := by
      exact_mod_cast mem_vmConfigFinset.mp hv
    have h2 : (∑ k : Fin K, (v' k : ℤ)) = (V : ℤ) := by
      exact_mod_cast mem_vmConfigFinset.mp hv'
    rw [h1, h2, sub_self]
  have hk₁_ex : ∃ k₁ : Fin K, v' k₁ < v k₁ := by
    by_contra hno
    have hle : ∀ k : Fin K, v k ≤ v' k := fun k ↦ by
      by_contra hlt
      exact hno ⟨k, Nat.lt_of_not_ge hlt⟩
    have hnonpos : ∀ k ∈ (Finset.univ : Finset (Fin K)), (v k : ℤ) - (v' k : ℤ) ≤ 0 :=
      fun k _ ↦ sub_nonpos.mpr (Nat.cast_le.mpr (hle k))
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum_eq k₀ (Finset.mem_univ k₀)
    omega
  have hk₂_ex : ∃ k₂ : Fin K, v k₂ < v' k₂ := by
    by_contra hno
    have hle : ∀ k : Fin K, v' k ≤ v k := fun k ↦ by
      by_contra hlt
      exact hno ⟨k, Nat.lt_of_not_ge hlt⟩
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ (v k : ℤ) - (v' k : ℤ) :=
      fun k _ ↦ sub_nonneg.mpr (Nat.cast_le.mpr (hle k))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq k₀ (Finset.mem_univ k₀)
    omega
  obtain ⟨k₁, hk₁⟩ := hk₁_ex
  obtain ⟨k₂, hk₂⟩ := hk₂_ex
  have hk12 : k₁ ≠ k₂ := by
    rintro rfl
    omega
  let w : Fin K → ℕ := Function.update (Function.update v k₁ (v k₁ - 1)) k₂ (v k₂ + 1)
  have hmig : IsSingleVMMigration v w := ⟨k₁, k₂, hk12, by omega, rfl⟩
  have hw_mem : w ∈ vmConfigFinset K V := hmig.mem_vmConfigFinset hv
  refine ⟨w, hmig, hw_mem, ?_⟩
  let gw : Fin K → ℕ := fun k ↦ Int.natAbs ((w k : ℤ) - (v' k : ℤ))
  let gv : Fin K → ℕ := fun k ↦ Int.natAbs ((v k : ℤ) - (v' k : ℤ))
  have hk1_term : gw k₁ + 1 = gv k₁ := by
    have hwk1 : w k₁ = v k₁ - 1 := by simp [w, hk12]
    dsimp only [gw, gv]
    rw [hwk1]
    omega
  have hk2_term : gw k₂ + 1 = gv k₂ := by
    have hwk2 : w k₂ = v k₂ + 1 := by simp [w]
    dsimp only [gw, gv]
    rw [hwk2]
    omega
  have her_term : ∑ k ∈ (Finset.univ.erase k₁).erase k₂, gw k =
      ∑ k ∈ (Finset.univ.erase k₁).erase k₂, gv k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnk2 : k ≠ k₂ := Finset.ne_of_mem_erase hk
    have hnk1 : k ≠ k₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hwk : w k = v k := by simp [w, hnk1, hnk2]
    dsimp only [gw, gv]
    rw [hwk]
  have hk2_mem : k₂ ∈ Finset.univ.erase k₁ :=
    Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ k₂⟩
  have hsplit_w : l1ConfigDist w v' =
      gw k₁ + (gw k₂ + ∑ k ∈ (Finset.univ.erase k₁).erase k₂, gw k) := by
    change ∑ k : Fin K, gw k = _
    rw [← Finset.add_sum_erase Finset.univ gw (Finset.mem_univ k₁),
      ← Finset.add_sum_erase (Finset.univ.erase k₁) gw hk2_mem]
  have hsplit_v : l1ConfigDist v v' =
      gv k₁ + (gv k₂ + ∑ k ∈ (Finset.univ.erase k₁).erase k₂, gv k) := by
    change ∑ k : Fin K, gv k = _
    rw [← Finset.add_sum_erase Finset.univ gv (Finset.mem_univ k₁),
      ← Finset.add_sum_erase (Finset.univ.erase k₁) gv hk2_mem]
  omega

private lemma exists_singleVMMigration_chain_aux {V : ℕ} (v' : Fin K → ℕ)
    (hv' : v' ∈ vmConfigFinset K V) :
    ∀ d : ℕ, ∀ v : Fin K → ℕ, l1ConfigDist v v' = d → v ∈ vmConfigFinset K V →
      ∃ (f : ℕ → Fin K → ℕ) (N : ℕ),
        f 0 = v ∧ f N = v' ∧ (∀ t, f t ∈ vmConfigFinset K V) ∧
          (∀ t < N, IsSingleVMMigration (f t) (f (t + 1))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hd hv
    by_cases heq : v = v'
    · exact ⟨fun _ ↦ v, 0, rfl, heq, fun _ ↦ hv, fun t ht ↦ (Nat.not_lt_zero t ht).elim⟩
    · obtain ⟨w, hmig, hw_mem, hdist⟩ := exists_singleVMMigration_step_towards hv hv' heq
      obtain ⟨g, M, hg0, hgM, hg_mem, hg_step⟩ :=
        ih (l1ConfigDist w v') (by omega) w rfl hw_mem
      refine ⟨fun t ↦ match t with | 0 => v | t + 1 => g t, M + 1, rfl, hgM, ?_, ?_⟩
      · intro t
        cases t with
        | zero => exact hv
        | succ s => exact hg_mem s
      · intro t ht
        cases t with
        | zero => simpa [hg0] using hmig
        | succ s => exact hg_step s (Nat.succ_lt_succ_iff.mp ht)

/-- Multi-step reachability on the VM configuration graph: any two configurations
`v, v' ∈ vmConfigFinset K V` are connected by a finite sequence of single-VM migrations staying
inside `vmConfigFinset K V`. -/
theorem exists_singleVMMigration_chain {V : ℕ} {v v' : Fin K → ℕ}
    (hv : v ∈ vmConfigFinset K V) (hv' : v' ∈ vmConfigFinset K V) :
    ∃ (f : ℕ → Fin K → ℕ) (N : ℕ),
      f 0 = v ∧ f N = v' ∧ (∀ t, f t ∈ vmConfigFinset K V) ∧
        (∀ t < N, IsSingleVMMigration (f t) (f (t + 1))) :=
  exists_singleVMMigration_chain_aux v' hv' (l1ConfigDist v v') v rfl hv

/-- Off-diagonal transition rate kernel of the MAP continuous-time Markov chain:
`exp ((1 / 2) * β * (npOptRev net v' - npOptRev net v))` when `v'` differs from `v` by a single
VM migration, and `0` otherwise. -/
noncomputable def mapRateKernel (net : MECNetwork K) (β : ℝ)
    (v v' : VmConfig K net.totalVMs) : ℝ := by
  classical
  exact if IsSingleVMMigration v.1 v'.1 then
    Real.exp ((1 / 2 : ℝ) * β * (npOptRev net v'.1 - npOptRev net v.1))
  else 0

/-- Definitional expansion of `mapRateKernel`. -/
lemma mapRateKernel_def (net : MECNetwork K) (β : ℝ) (v v' : VmConfig K net.totalVMs) :
    mapRateKernel net β v v' = by
      classical
      exact if IsSingleVMMigration v.1 v'.1 then
        Real.exp ((1 / 2 : ℝ) * β * (npOptRev net v'.1 - npOptRev net v.1))
      else 0 :=
  rfl

/-- Evaluation of `mapRateKernel` on a single-VM migration pair. -/
@[simp, grind =]
lemma mapRateKernel_of_isSingleVMMigration (net : MECNetwork K) (β : ℝ)
    {v v' : VmConfig K net.totalVMs} (h : IsSingleVMMigration v.1 v'.1) :
    mapRateKernel net β v v' =
      Real.exp ((1 / 2 : ℝ) * β * (npOptRev net v'.1 - npOptRev net v.1)) := by
  classical
  dsimp only [mapRateKernel]
  split_ifs
  rfl

/-- Vanishing of `mapRateKernel` on pairs not related by a single-VM migration. -/
@[simp, grind =]
lemma mapRateKernel_of_not_isSingleVMMigration (net : MECNetwork K) (β : ℝ)
    {v v' : VmConfig K net.totalVMs} (h : ¬ IsSingleVMMigration v.1 v'.1) :
    mapRateKernel net β v v' = 0 := by
  classical
  dsimp only [mapRateKernel]
  split_ifs
  rfl

/-- Diagonal entries of `mapRateKernel` vanish. -/
@[simp, grind =]
lemma mapRateKernel_self (net : MECNetwork K) (β : ℝ) (v : VmConfig K net.totalVMs) :
    mapRateKernel net β v v = 0 :=
  mapRateKernel_of_not_isSingleVMMigration net β fun h ↦ h.ne rfl

/-- `mapRateKernel` is entrywise nonnegative. -/
lemma mapRateKernel_nonneg (net : MECNetwork K) (β : ℝ) (v v' : VmConfig K net.totalVMs) :
    0 ≤ mapRateKernel net β v v' := by
  by_cases h : IsSingleVMMigration v.1 v'.1
  · rw [mapRateKernel_of_isSingleVMMigration net β h]
    exact (Real.exp_pos _).le
  · rw [mapRateKernel_of_not_isSingleVMMigration net β h]

/-- `mapRateKernel` is strictly positive on every single-VM migration pair. -/
lemma mapRateKernel_pos_of_isSingleVMMigration (net : MECNetwork K) (β : ℝ)
    {v v' : VmConfig K net.totalVMs} (h : IsSingleVMMigration v.1 v'.1) :
    0 < mapRateKernel net β v v' := by
  rw [mapRateKernel_of_isSingleVMMigration net β h]
  exact Real.exp_pos _

/-- Detailed balance for the transition rate kernel `mapRateKernel` with respect to
`mapStationaryDist net β`. -/
lemma mapRateKernel_detailedBalance (net : MECNetwork K) (β : ℝ)
    (v v' : VmConfig K net.totalVMs) :
    mapStationaryDist net β v.1 * mapRateKernel net β v v' =
      mapStationaryDist net β v'.1 * mapRateKernel net β v' v := by
  by_cases h : IsSingleVMMigration v.1 v'.1
  · have h' : IsSingleVMMigration v'.1 v.1 := h.symm
    rw [mapRateKernel_of_isSingleVMMigration net β h,
      mapRateKernel_of_isSingleVMMigration net β h',
      mapStationaryDist_apply, mapStationaryDist_apply]
    simp_rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  · have h' : ¬ IsSingleVMMigration v'.1 v.1 := fun hs ↦ h hs.symm
    rw [mapRateKernel_of_not_isSingleVMMigration net β h,
      mapRateKernel_of_not_isSingleVMMigration net β h', mul_zero, mul_zero]

/-- Conservative continuous-time Markov generator `Q` of the MAP algorithm on
`VmConfig K net.totalVMs`. -/
noncomputable def mapGenerator (net : MECNetwork K) (β : ℝ) :
    Matrix (VmConfig K net.totalVMs) (VmConfig K net.totalVMs) ℝ :=
  ProbabilityTheory.stdRateMatrix (mapRateKernel net β)

/-- Definitional expansion of `mapGenerator`. -/
lemma mapGenerator_def (net : MECNetwork K) (β : ℝ) :
    mapGenerator net β = ProbabilityTheory.stdRateMatrix (mapRateKernel net β) :=
  rfl

/-- Off-diagonal evaluation of `mapGenerator`. -/
@[simp, grind =]
lemma mapGenerator_of_ne (net : MECNetwork K) (β : ℝ) {v v' : VmConfig K net.totalVMs}
    (h : v ≠ v') :
    mapGenerator net β v v' = mapRateKernel net β v v' :=
  ProbabilityTheory.stdRateMatrix_of_ne (mapRateKernel net β) h

/-- `mapGenerator net β` is a valid conservative Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_mapGenerator (net : MECNetwork K) (β : ℝ) :
    (mapGenerator net β).IsMarkovGenerator :=
  ProbabilityTheory.isMarkovGenerator_stdRateMatrix (mapRateKernel_nonneg net β)

/-- Detailed balance equation for `mapGenerator net β` and `mapStationaryDist net β`:
`π(v) Q(v, v') = π(v') Q(v', v)` for all `v, v' : VmConfig K net.totalVMs`. -/
theorem mapGenerator_detailedBalance (net : MECNetwork K) (β : ℝ)
    (v v' : VmConfig K net.totalVMs) :
    mapStationaryDist net β v.1 * mapGenerator net β v v' =
      mapStationaryDist net β v'.1 * mapGenerator net β v' v := by
  by_cases h : v = v'
  · subst h; rfl
  · rw [mapGenerator_of_ne net β h, mapGenerator_of_ne net β (Ne.symm h)]
    exact mapRateKernel_detailedBalance net β v v'

/-- `mapStationaryDist net β` is a reversible measure for `mapGenerator net β`. -/
theorem isReversibleMeasure_mapGenerator (net : MECNetwork K) (β : ℝ) :
    ProbabilityTheory.IsReversibleMeasure (mapGenerator net β)
      (fun v ↦ mapStationaryDist net β v.1) :=
  mapGenerator_detailedBalance net β

/-- Left annihilation `(fun v ↦ mapStationaryDist net β v.1) ᵥ* mapGenerator net β = 0`. -/
theorem mapStationaryDist_vecMul_mapGenerator_eq_zero (net : MECNetwork K) (β : ℝ) :
    (fun v : VmConfig K net.totalVMs ↦ mapStationaryDist net β v.1) ᵥ*
      mapGenerator net β = 0 := by
  ext v'
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc
    ∑ v : VmConfig K net.totalVMs, mapStationaryDist net β v.1 * mapGenerator net β v v'
      = ∑ v : VmConfig K net.totalVMs,
          mapStationaryDist net β v'.1 * mapGenerator net β v' v :=
        Finset.sum_congr rfl fun v _ ↦ mapGenerator_detailedBalance net β v v'
    _ = mapStationaryDist net β v'.1 * ∑ v : VmConfig K net.totalVMs, mapGenerator net β v' v :=
        (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [(isMarkovGenerator_mapGenerator net β).row_sum v', mul_zero]

/-- On `VmConfig K net.totalVMs` (`0 < K`), `fun v ↦ mapStationaryDist net β v.1` is a
probability weight vector (`ProbabilityTheory.IsProbWeight`). -/
lemma isProbWeight_mapStationaryDist (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    ProbabilityTheory.IsProbWeight
      (fun v : VmConfig K net.totalVMs ↦ mapStationaryDist net β v.1) := by
  refine ⟨fun v ↦ mapStationaryDist_nonneg net β v.1, ?_⟩
  rw [Finset.sum_coe_sort (vmConfigFinset K net.totalVMs) (mapStationaryDist net β)]
  exact sum_mapStationaryDist net hK β

/-- On `VmConfig K net.totalVMs` (`0 < K`), `fun v ↦ mapStationaryDist net β v.1` is a
probability distribution (`ProbabilityTheory.IsProbDist`). -/
lemma isProbDist_mapStationaryDist (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    ProbabilityTheory.IsProbDist
      (fun v : VmConfig K net.totalVMs ↦ mapStationaryDist net β v.1) :=
  isProbWeight_mapStationaryDist net hK β

/-- Continuous-time global balance (`ProbabilityTheory.IsCTMCGlobalBalance`) for
`mapGenerator net β` and `mapStationaryDist net β`. -/
theorem isCTMCGlobalBalance_mapStationaryDist (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    ProbabilityTheory.IsCTMCGlobalBalance (mapGenerator net β)
      (fun v ↦ mapStationaryDist net β v.1) :=
  (ProbabilityTheory.isCTMCGlobalBalance_iff_vecMul_eq_zero
    (isMarkovGenerator_mapGenerator net β).row_sum _).mpr
    ⟨isProbWeight_mapStationaryDist net hK β,
      mapStationaryDist_vecMul_mapGenerator_eq_zero net β⟩

private lemma pow_apply_pos_of_chain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ x y, 0 ≤ P x y) (g : ℕ → S) :
    ∀ n : ℕ, (∀ t < n, 0 < P (g t) (g (t + 1))) → 0 < (P ^ n) (g 0) (g n)
  | 0, _ => by simp
  | n + 1, hchain => by
    have hn : 0 < (P ^ n) (g 0) (g n) :=
      pow_apply_pos_of_chain hP g n fun t ht ↦ hchain t (Nat.lt_succ_of_lt ht)
    have hlast : 0 < P (g n) (g (n + 1)) := hchain n (Nat.lt_succ_self n)
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP n (g 0) z) (hP z (g (n + 1))))
      ⟨g n, Finset.mem_univ (g n), mul_pos hn hlast⟩

private lemma pow_diag_pos_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ x y, 0 ≤ P x y) (hdiag : ∀ x, 0 < P x x) (x : S) :
    ∀ n : ℕ, 0 < (P ^ n) x x
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP n x z) (hP z x))
      ⟨x, Finset.mem_univ x, mul_pos (pow_diag_pos_of_diag_pos hP hdiag x n) (hdiag x)⟩

private lemma isIrreducible_and_isPrimitive_uniformizedChain_aux (net : MECNetwork K) (β : ℝ)
    {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ : ∀ v, Matrix.departureRate (mapGenerator net β) v < Λ) :
    (Matrix.uniformizedChain (mapGenerator net β) Λ).IsIrreducible ∧
      (Matrix.uniformizedChain (mapGenerator net β) Λ).IsPrimitive := by
  set Q := mapGenerator net β
  set P := Matrix.uniformizedChain Q Λ
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_mapGenerator net β
  have hbound : ∀ v, Matrix.departureRate Q v ≤ Λ := fun v ↦ (hΛ v).le
  have hP_nonneg : ∀ u w, 0 ≤ P u w :=
    (Matrix.isStochasticMatrix_uniformizedChain hQ hΛ0 hbound).nonneg
  have hP_diag (u : VmConfig K net.totalVMs) : 0 < P u u := by
    dsimp only [P]
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate u]
    have hdiv : Matrix.departureRate Q u / Λ < 1 := (div_lt_one hΛ0).mpr (hΛ u)
    linarith [show Λ⁻¹ * -Matrix.departureRate Q u = -(Matrix.departureRate Q u / Λ) by ring]
  have hP_step {u w : VmConfig K net.totalVMs} (hmig : IsSingleVMMigration u.1 w.1) :
      0 < P u w := by
    have hne : u ≠ w := fun heq ↦ hmig.ne (congrArg Subtype.val heq)
    dsimp only [P]
    rw [Matrix.uniformizedChain_of_ne Q Λ hne]
    dsimp only [Q]
    rw [mapGenerator_of_ne net β hne]
    exact mul_pos (inv_pos.mpr hΛ0) (mapRateKernel_pos_of_isSingleVMMigration net β hmig)
  have hIrr : P.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hP_nonneg]
    intro u w
    obtain ⟨f, N, hf0, hfN, hf_mem, hf_step⟩ := exists_singleVMMigration_chain u.2 w.2
    let g : ℕ → VmConfig K net.totalVMs := fun t ↦ ⟨f t, hf_mem t⟩
    have hg0 : g 0 = u := Subtype.ext hf0
    have hgN : g N = w := Subtype.ext hfN
    have hN_pos : 0 < (P ^ N) u w := by
      rw [← hg0, ← hgN]
      exact pow_apply_pos_of_chain hP_nonneg g N fun t ht ↦ hP_step (hf_step t ht)
    have h1_pos : 0 < (P ^ 1) w w := by simpa using hP_diag w
    exact ⟨N + 1, Nat.succ_pos N, Matrix.pow_apply_add_pos_of_pos hP_nonneg hN_pos h1_pos⟩
  have hAp : P.IsAperiodic := fun u ↦ ⟨0, fun k _ ↦ pow_diag_pos_of_diag_pos hP_nonneg hP_diag u k⟩
  exact ⟨hIrr, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩⟩

/-- For any uniformization clock rate `Λ > Matrix.maxDepartureRate (mapGenerator net β)`, the
uniformized discrete-time Markov chain `Matrix.uniformizedChain (mapGenerator net β) Λ` is
irreducible. -/
theorem isIrreducible_uniformizedChain_mapGenerator (net : MECNetwork K) (hK : 0 < K) (β : ℝ)
    {Λ : ℝ}
    (hΛ :
      let _ : Nonempty (VmConfig K net.totalVMs) :=
        (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
      Matrix.maxDepartureRate (mapGenerator net β) < Λ) :
    (Matrix.uniformizedChain (mapGenerator net β) Λ).IsIrreducible := by
  let _ : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
  have hΛ0 : 0 < Λ :=
    (Matrix.maxDepartureRate_nonneg (isMarkovGenerator_mapGenerator net β).isMetzler).trans_lt hΛ
  have hdep : ∀ v, Matrix.departureRate (mapGenerator net β) v < Λ := fun v ↦
    (Matrix.departureRate_le_maxDepartureRate (mapGenerator net β) v).trans_lt hΛ
  exact (isIrreducible_and_isPrimitive_uniformizedChain_aux net β hΛ0 hdep).1

/-- For any uniformization clock rate `Λ > Matrix.maxDepartureRate (mapGenerator net β)`, the
uniformized discrete-time Markov chain `Matrix.uniformizedChain (mapGenerator net β) Λ` is
primitive (irreducible and aperiodic). -/
theorem isPrimitive_uniformizedChain_mapGenerator (net : MECNetwork K) (hK : 0 < K) (β : ℝ)
    {Λ : ℝ}
    (hΛ :
      let _ : Nonempty (VmConfig K net.totalVMs) :=
        (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
      Matrix.maxDepartureRate (mapGenerator net β) < Λ) :
    (Matrix.uniformizedChain (mapGenerator net β) Λ).IsPrimitive := by
  let _ : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
  have hΛ0 : 0 < Λ :=
    (Matrix.maxDepartureRate_nonneg (isMarkovGenerator_mapGenerator net β).isMetzler).trans_lt hΛ
  have hdep : ∀ v, Matrix.departureRate (mapGenerator net β) v < Λ := fun v ↦
    (Matrix.departureRate_le_maxDepartureRate (mapGenerator net β) v).trans_lt hΛ
  exact (isIrreducible_and_isPrimitive_uniformizedChain_aux net β hΛ0 hdep).2

/-- Continuous-time total-variation convergence of the MAP Markov chain `mapGenerator net β` to the
stationary distribution `mapStationaryDist net β` as `t → +∞`. -/
theorem tendsto_mapGenerator_ctmcMaxTvDist (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    Filter.Tendsto
      ((mapGenerator net β).ctmcMaxTvDist (fun v ↦ mapStationaryDist net β v.1))
      Filter.atTop (nhds 0) := by
  let _ : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
  let Λ : ℝ := Matrix.maxDepartureRate (mapGenerator net β) + 1
  have hΛ_gt : Matrix.maxDepartureRate (mapGenerator net β) < Λ := lt_add_one _
  have hΛ0 : 0 < Λ :=
    (Matrix.maxDepartureRate_nonneg (isMarkovGenerator_mapGenerator net β).isMetzler).trans_lt
      hΛ_gt
  have hbound : ∀ v, Matrix.departureRate (mapGenerator net β) v ≤ Λ := fun v ↦
    (Matrix.departureRate_le_maxDepartureRate (mapGenerator net β) v).trans hΛ_gt.le
  exact Matrix.tendsto_ctmcMaxTvDist_of_isPrimitive (isMarkovGenerator_mapGenerator net β) hΛ0
    hbound (isPrimitive_uniformizedChain_mapGenerator net hK β hΛ_gt)
    (mapStationaryDist_vecMul_mapGenerator_eq_zero net β)
    (isProbDist_mapStationaryDist net hK β)

/-- Pointwise initial-distribution convergence of `mapGenerator net β` to
`mapStationaryDist net β` in total variation distance. -/
theorem tendsto_vecMul_exp_mapGenerator_tvDistVec (net : MECNetwork K) (hK : 0 < K) (β : ℝ)
    {ν : VmConfig K net.totalVMs → ℝ} (hν : ProbabilityTheory.IsProbDist ν) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ProbabilityTheory.tvDistVec (ν ᵥ* NormedSpace.exp (t • mapGenerator net β))
          (fun v ↦ mapStationaryDist net β v.1))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_mapGenerator_ctmcMaxTvDist net hK β)
    (Filter.Eventually.of_forall fun t ↦ ProbabilityTheory.tvDistVec_nonneg _ _)
    (Filter.Eventually.of_forall fun t ↦
      Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (mapGenerator net β) _ _ hν)

/-- Existence of a finite uniform mixing time for `mapGenerator net β`: for any `ε > 0`, there
exists `t ≥ 0` such that every initial probability distribution `ν` on `VmConfig K net.totalVMs`
has total-variation distance at most `ε` from `mapStationaryDist net β` at time `t`. -/
theorem exists_mapGenerator_mixingTime (net : MECNetwork K) (hK : 0 < K) (β : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ ν : VmConfig K net.totalVMs → ℝ, ProbabilityTheory.IsProbDist ν →
      ProbabilityTheory.tvDistVec (ν ᵥ* NormedSpace.exp (t • mapGenerator net β))
        (fun v ↦ mapStationaryDist net β v.1) ≤ ε := by
  let _ : Nonempty (VmConfig K net.totalVMs) :=
    (vmConfigFinset_nonempty K net.totalVMs hK).to_subtype
  let Λ : ℝ := Matrix.maxDepartureRate (mapGenerator net β) + 1
  have hΛ_gt : Matrix.maxDepartureRate (mapGenerator net β) < Λ := lt_add_one _
  have hΛ0 : 0 < Λ :=
    (Matrix.maxDepartureRate_nonneg (isMarkovGenerator_mapGenerator net β).isMetzler).trans_lt
      hΛ_gt
  have hbound : ∀ v, Matrix.departureRate (mapGenerator net β) v ≤ Λ := fun v ↦
    (Matrix.departureRate_le_maxDepartureRate (mapGenerator net β) v).trans hΛ_gt.le
  exact Matrix.exists_tvDistVec_vecMul_exp_le_of_isPrimitive
    (isMarkovGenerator_mapGenerator net β) hΛ0 hbound
    (isPrimitive_uniformizedChain_mapGenerator net hK β hΛ_gt)
    (mapStationaryDist_vecMul_mapGenerator_eq_zero net β)
    (isProbDist_mapStationaryDist net hK β) hε

/-- Existence of a continuous-time time-reversible ergodic Markov chain whose stationary
distribution is the Gibbs–Boltzmann distribution `mapStationaryDist net β`, witnessed explicitly
by `mapGenerator net β`. -/
theorem exists_ergodic_reversible_ctmc_with_stationary_dist
    (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    ∃ Q : Matrix (VmConfig K net.totalVMs) (VmConfig K net.totalVMs) ℝ,
      Q.IsMarkovGenerator ∧
      (∀ x y, mapStationaryDist net β x.1 * Q x y = mapStationaryDist net β y.1 * Q y x) ∧
      (fun v ↦ mapStationaryDist net β v.1) ᵥ* Q = 0 ∧
      ProbabilityTheory.IsCTMCGlobalBalance Q (fun v ↦ mapStationaryDist net β v.1) ∧
      Filter.Tendsto (Q.ctmcMaxTvDist (fun v ↦ mapStationaryDist net β v.1))
        Filter.atTop (nhds 0) :=
  ⟨mapGenerator net β,
    isMarkovGenerator_mapGenerator net β,
    mapGenerator_detailedBalance net β,
    mapStationaryDist_vecMul_mapGenerator_eq_zero net β,
    isCTMCGlobalBalance_mapStationaryDist net hK β,
    tendsto_mapGenerator_ctmcMaxTvDist net hK β⟩

end MarkovApproximation

/-! ### 5. Intended-Domain Non-Vacuity Witness on the Section VII Network -/

/-- Non-vacuity witness on `sectionVISimNetwork` (`K = 5`, `V = 10`) at `β = 10`:
`mapGenerator sectionVISimNetwork 10` is a conservative Markov generator. -/
theorem sectionVISimNetwork_mapGenerator_isMarkovGenerator :
    (mapGenerator sectionVISimNetwork 10).IsMarkovGenerator :=
  isMarkovGenerator_mapGenerator sectionVISimNetwork 10

/-- Non-vacuity witness on `sectionVISimNetwork` (`K = 5`, `V = 10`) at `β = 10`:
`mapStationaryDist sectionVISimNetwork 10` satisfies continuous-time global balance for
`mapGenerator sectionVISimNetwork 10`. -/
theorem sectionVISimNetwork_mapGenerator_isCTMCGlobalBalance :
    ProbabilityTheory.IsCTMCGlobalBalance (mapGenerator sectionVISimNetwork 10)
      (fun v ↦ mapStationaryDist sectionVISimNetwork 10 v.1) :=
  isCTMCGlobalBalance_mapStationaryDist sectionVISimNetwork (by omega) 10

/-- Non-vacuity witness on `sectionVISimNetwork` (`K = 5`, `V = 10`) at `β = 10`:
the continuous-time total-variation distance to `mapStationaryDist sectionVISimNetwork 10`
converges to `0` as `t → +∞`. -/
theorem sectionVISimNetwork_mapGenerator_tendsto_ctmcMaxTvDist :
    Filter.Tendsto
      ((mapGenerator sectionVISimNetwork 10).ctmcMaxTvDist
        (fun v ↦ mapStationaryDist sectionVISimNetwork 10 v.1))
      Filter.atTop (nhds 0) :=
  tendsto_mapGenerator_ctmcMaxTvDist sectionVISimNetwork (by omega) 10

/-- Non-triviality witness on `sectionVISimNetwork`: `mapGenerator sectionVISimNetwork 10` is
nonzero, witnessed by the single-VM migration between configurations `![2, 0, 2, 5, 1]` and
`![2, 0, 2, 6, 0]`. -/
theorem sectionVISimNetwork_mapGenerator_ne_zero :
    mapGenerator sectionVISimNetwork 10 ≠ 0 := by
  let v₀ : Fin 5 → ℕ := ![2, 0, 2, 5, 1]
  let v₁ : Fin 5 → ℕ := ![2, 0, 2, 6, 0]
  have htot : sectionVISimNetwork.totalVMs = 10 := rfl
  have hv₀ : v₀ ∈ vmConfigFinset 5 sectionVISimNetwork.totalVMs := by
    rw [mem_vmConfigFinset, htot]
    simp [v₀, Fin.sum_univ_five]
  have hv₁ : v₁ ∈ vmConfigFinset 5 sectionVISimNetwork.totalVMs := by
    rw [mem_vmConfigFinset, htot]
    simp [v₁, Fin.sum_univ_five]
  have hmig : IsSingleVMMigration v₀ v₁ := by
    refine ⟨(4 : Fin 5), (3 : Fin 5), by decide, by simp [v₀], ?_⟩
    ext k
    fin_cases k <;> simp [v₀, v₁]
  let x₀ : VmConfig 5 sectionVISimNetwork.totalVMs := ⟨v₀, hv₀⟩
  let x₁ : VmConfig 5 sectionVISimNetwork.totalVMs := ⟨v₁, hv₁⟩
  have hne : x₀ ≠ x₁ := fun h ↦ hmig.ne (congrArg Subtype.val h)
  have hpos : 0 < mapGenerator sectionVISimNetwork 10 x₀ x₁ := by
    rw [mapGenerator_of_ne sectionVISimNetwork 10 hne]
    exact mapRateKernel_pos_of_isSingleVMMigration sectionVISimNetwork 10 hmig
  intro hzero
  rw [hzero, Matrix.zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- Explicit optimality-gap witness on `sectionVISimNetwork` (`K = 5`, `V = 10`, `|V| = 1001`) at
`β = 10`: `vpLogSumExp sectionVISimNetwork 10` approximates `vpOptRev` within
`(1 / 10) * Real.log 1001`. -/
theorem sectionVISimNetwork_vpLogSumExp_bounds :
    vpOptRev sectionVISimNetwork (by omega) ≤ vpLogSumExp sectionVISimNetwork 10 ∧
      vpLogSumExp sectionVISimNetwork 10 ≤
        vpOptRev sectionVISimNetwork (by omega) + (1 / 10 : ℝ) * Real.log 1001 := by
  have hcard : (vmConfigFinset 5 sectionVISimNetwork.totalVMs).card = 1001 := by
    rw [card_vmConfigFinset 5 sectionVISimNetwork.totalVMs (by omega)]
    decide
  simpa [hcard] using vpLogSumExp_bounds sectionVISimNetwork (by omega) (by norm_num)

end Papers.arxiv_2101_06129
