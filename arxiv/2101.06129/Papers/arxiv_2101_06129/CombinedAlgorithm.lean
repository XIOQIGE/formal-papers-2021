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

public import Papers.arxiv_2101_06129.MarkovPlacement
public import Papers.arxiv_2101_06129.PuffCompetitiveness

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combined Placement-and-Pricing Algorithm (`cMAP`) and Structural Monotonicity

Formalizes the combined Markov Approximation VM Placement and Pricing algorithm (`cMAP`,
Algorithm 4) under standard Lean axioms, together with demand/supply monotonicity of `vpOptRev`
and a 5-base-station, 20-VM network witness matching the larger simulation setup in Section VII:

1. **Combined `cMAP` CTMC**: defines the generic configuration-evaluation rate kernel
   `cmapRateKernel`, generator `cmapGenerator`, and Gibbs stationary distribution
   `cmapStationaryDist` for any configuration revenue estimator `est : (Fin K → ℕ) → ℝ`, proving
   detailed balance, global balance, uniformized primitivity, and total-variation convergence.
2. **`cMAP` + `OPA`**: proves `cmapOpaEst net v = npOptRev net v`, exact agreement with
   `mapGenerator net β`, TV convergence to `mapStationaryDist net β`, and the
   `(1 / β) * Real.log |V|` optimality gap with respect to the global `MPP` maximum
   `vpOptRev net hK`.
3. **`cMAP` + `PUFF`**: defines `npOptRevTwo`, `cmapPuffEqualEst`, and `cmapPuffCoinEst`, proving
   4-competitiveness relative to `npOptRevTwo` under unit requests `net.req k i = 1` when
   `v k = 0 ∨ 2 ≤ v k`, and boundedness `0 ≤ cmapPuffEqualEst net v ≤ 2 * npOptRev net v`.
4. **Demand/Supply Monotonicity and Larger Setup Witness**: proves `vpOptRev_mono_req` and
   `vpOptRev_mono_totalVMs`, and instantiates `cMAP` on the 5-base-station, 20-VM network
   `sectionVILargerNetwork`.

## Main declarations

- `Papers.arxiv_2101_06129.cmapRateKernel`, `Papers.arxiv_2101_06129.cmapGenerator`,
  `Papers.arxiv_2101_06129.cmapStationaryDist`,
  `Papers.arxiv_2101_06129.isMarkovGenerator_cmapGenerator`,
  `Papers.arxiv_2101_06129.cmapGenerator_detailedBalance`,
  `Papers.arxiv_2101_06129.isCTMCGlobalBalance_cmapStationaryDist`,
  `Papers.arxiv_2101_06129.isPrimitive_uniformizedChain_cmapGenerator`,
  `Papers.arxiv_2101_06129.tendsto_cmapGenerator_ctmcMaxTvDist`: generic `cMAP` CTMC and
  mixing convergence.
- `Papers.arxiv_2101_06129.cmapOpaEst`, `Papers.arxiv_2101_06129.cmapOpaEst_eq_npOptRev`,
  `Papers.arxiv_2101_06129.cmapGenerator_opa_eq_mapGenerator`,
  `Papers.arxiv_2101_06129.cmap_opa_tendsto_ctmcMaxTvDist`,
  `Papers.arxiv_2101_06129.cmap_opa_optimality_gap`,
  `Papers.arxiv_2101_06129.tendsto_cmap_opa_atTop`: `cMAP` + `OPA` exactness and optimality gap.
- `Papers.arxiv_2101_06129.npOptRevTwo`, `Papers.arxiv_2101_06129.cmapPuffEqualEst`,
  `Papers.arxiv_2101_06129.cmapPuffCoinEst`,
  `Papers.arxiv_2101_06129.cmapPuffEqualEst_ge_quarter_npOptRevTwo`,
  `Papers.arxiv_2101_06129.cmapPuffCoinEst_ge_quarter_npOptRevTwo`,
  `Papers.arxiv_2101_06129.cmapPuffEqualEst_le_two_mul_npOptRev`,
  `Papers.arxiv_2101_06129.cmapPuffCoinEst_le_two_mul_npOptRev`: `cMAP` + `PUFF` bounds.
- `Papers.arxiv_2101_06129.vpOptRev_mono_req`,
  `Papers.arxiv_2101_06129.vpOptRev_mono_totalVMs`,
  `Papers.arxiv_2101_06129.sectionVILargerNetwork`: demand/supply monotonicity and 20-VM
  simulation network witness.
- `Papers.arxiv_2101_06129.sectionVISimNetwork_cmap_witness`,
  `Papers.arxiv_2101_06129.unitReqMECNetwork_cmap_puff_witness`: non-vacuity witnesses for
  `cMAP` + `OPA` and `cMAP` + `PUFF`.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`, Section VI
  `` and Section VII ``):
  - Algorithm 4 (``): `cmapRateKernel`, `cmapGenerator`, `cmapOpaEst`,
    `cmapPuffEqualEst`, `cmapPuffCoinEst`, `cmapGenerator_opa_eq_mapGenerator`,
    `cmap_opa_tendsto_ctmcMaxTvDist`, `cmap_opa_optimality_gap`,
    `sectionVISimNetwork_cmap_witness`, `unitReqMECNetwork_cmap_puff_witness`.
  - Section VII-B (``): `vpOptRev_mono_req`, `vpOptRev_mono_totalVMs`,
    `sectionVILargerNetwork`.

## Formalization Notes

None in Algorithm 4; see `PerturbationAnalysis.lean` and `Errata.lean` for Equation (25) notes.
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators Matrix
open Finset

section CombinedAlgorithm

variable {K : ℕ}

/-! ### 1. Generic `cMAP` Markov Chain -/

/-- Off-diagonal transition rate kernel of `cMAP` driven by an arbitrary configuration revenue
estimator `est : (Fin K → ℕ) → ℝ` at inverse temperature `β`. -/
noncomputable def cmapRateKernel (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ)
    (v v' : VmConfig K V) : ℝ := by
  classical
  exact if IsSingleVMMigration v.1 v'.1 then
    Real.exp ((1 / 2 : ℝ) * β * (est v'.1 - est v.1))
  else 0

/-- Definitional expansion of `cmapRateKernel`. -/
lemma cmapRateKernel_def (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ)
    (v v' : VmConfig K V) :
    cmapRateKernel K V est β v v' = by
      classical
      exact if IsSingleVMMigration v.1 v'.1 then
        Real.exp ((1 / 2 : ℝ) * β * (est v'.1 - est v.1))
      else 0 :=
  rfl

/-- Evaluation of `cmapRateKernel` on a single-VM migration pair. -/
@[simp, grind =]
lemma cmapRateKernel_of_isSingleVMMigration (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ)
    {v v' : VmConfig K V} (h : IsSingleVMMigration v.1 v'.1) :
    cmapRateKernel K V est β v v' =
      Real.exp ((1 / 2 : ℝ) * β * (est v'.1 - est v.1)) := by
  classical
  dsimp only [cmapRateKernel]
  split_ifs
  rfl

/-- Vanishing of `cmapRateKernel` off single-VM migration edges. -/
@[simp, grind =]
lemma cmapRateKernel_of_not_isSingleVMMigration (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ)
    {v v' : VmConfig K V} (h : ¬ IsSingleVMMigration v.1 v'.1) :
    cmapRateKernel K V est β v v' = 0 := by
  classical
  dsimp only [cmapRateKernel]
  split_ifs
  rfl

/-- `cmapRateKernel` is entrywise nonnegative. -/
lemma cmapRateKernel_nonneg (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ)
    (v v' : VmConfig K V) : 0 ≤ cmapRateKernel K V est β v v' := by
  by_cases h : IsSingleVMMigration v.1 v'.1
  · rw [cmapRateKernel_of_isSingleVMMigration K V est β h]
    exact (Real.exp_pos _).le
  · rw [cmapRateKernel_of_not_isSingleVMMigration K V est β h]

/-- Conservative Markov generator `Q` of `cMAP` driven by estimator `est`. -/
noncomputable def cmapGenerator (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ) :
    Matrix (VmConfig K V) (VmConfig K V) ℝ :=
  ProbabilityTheory.stdRateMatrix (cmapRateKernel K V est β)

/-- Definitional expansion of `cmapGenerator`. -/
lemma cmapGenerator_def (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ) :
    cmapGenerator K V est β = ProbabilityTheory.stdRateMatrix (cmapRateKernel K V est β) :=
  rfl

/-- Off-diagonal evaluation of `cmapGenerator`. -/
@[simp, grind =]
lemma cmapGenerator_of_ne (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ)
    {v v' : VmConfig K V} (h : v ≠ v') :
    cmapGenerator K V est β v v' = cmapRateKernel K V est β v v' :=
  ProbabilityTheory.stdRateMatrix_of_ne (cmapRateKernel K V est β) h

/-- Target Gibbs–Boltzmann stationary distribution induced by `cMAP` with estimator `est`. -/
noncomputable def cmapStationaryDist (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ) :
    (Fin K → ℕ) → ℝ :=
  (vmConfigFinset K V).softmax (fun v ↦ β * est v)

/-- Definitional expansion of `cmapStationaryDist`. -/
lemma cmapStationaryDist_def (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ) :
    cmapStationaryDist K V est β = (vmConfigFinset K V).softmax (fun v ↦ β * est v) :=
  rfl

/-- Pointwise formula for `cmapStationaryDist`. -/
lemma cmapStationaryDist_apply (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ)
    (v : Fin K → ℕ) :
    cmapStationaryDist K V est β v =
      Real.exp (β * est v) / ∑ v' ∈ vmConfigFinset K V, Real.exp (β * est v') :=
  rfl

/-- `cmapGenerator` is a conservative Markov generator. -/
theorem isMarkovGenerator_cmapGenerator (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ) :
    (cmapGenerator K V est β).IsMarkovGenerator :=
  ProbabilityTheory.isMarkovGenerator_stdRateMatrix (cmapRateKernel_nonneg K V est β)

/-- Detailed balance for `cmapGenerator` with respect to `cmapStationaryDist`. -/
theorem cmapGenerator_detailedBalance (K V : ℕ) (est : (Fin K → ℕ) → ℝ) (β : ℝ)
    (v v' : VmConfig K V) :
    cmapStationaryDist K V est β v.1 * cmapGenerator K V est β v v' =
      cmapStationaryDist K V est β v'.1 * cmapGenerator K V est β v' v := by
  by_cases hne : v = v'
  · subst hne; rfl
  · rw [cmapGenerator_of_ne K V est β hne, cmapGenerator_of_ne K V est β (Ne.symm hne)]
    by_cases hmig : IsSingleVMMigration v.1 v'.1
    · have hmig' : IsSingleVMMigration v'.1 v.1 := hmig.symm
      rw [cmapRateKernel_of_isSingleVMMigration K V est β hmig,
        cmapRateKernel_of_isSingleVMMigration K V est β hmig',
        cmapStationaryDist_apply, cmapStationaryDist_apply]
      simp_rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    · have hmig' : ¬ IsSingleVMMigration v'.1 v.1 := fun hs ↦ hmig hs.symm
      rw [cmapRateKernel_of_not_isSingleVMMigration K V est β hmig,
        cmapRateKernel_of_not_isSingleVMMigration K V est β hmig', mul_zero, mul_zero]

/-- Left annihilation `(fun v ↦ cmapStationaryDist K V est β v.1) ᵥ* cmapGenerator K V est β = 0`.
-/
theorem cmapStationaryDist_vecMul_cmapGenerator_eq_zero (K V : ℕ) (est : (Fin K → ℕ) → ℝ)
    (β : ℝ) :
    (fun v : VmConfig K V ↦ cmapStationaryDist K V est β v.1) ᵥ*
      cmapGenerator K V est β = 0 := by
  ext v'
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc
    ∑ v : VmConfig K V, cmapStationaryDist K V est β v.1 * cmapGenerator K V est β v v'
      = ∑ v : VmConfig K V,
          cmapStationaryDist K V est β v'.1 * cmapGenerator K V est β v' v :=
        Finset.sum_congr rfl fun v _ ↦ cmapGenerator_detailedBalance K V est β v v'
    _ = cmapStationaryDist K V est β v'.1 * ∑ v : VmConfig K V, cmapGenerator K V est β v' v :=
        (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [(isMarkovGenerator_cmapGenerator K V est β).row_sum v', mul_zero]

/-- Global balance for `cmapGenerator` and `cmapStationaryDist` when `0 < K`. -/
theorem isCTMCGlobalBalance_cmapStationaryDist (K V : ℕ) (hK : 0 < K)
    (est : (Fin K → ℕ) → ℝ) (β : ℝ) :
    ProbabilityTheory.IsCTMCGlobalBalance (cmapGenerator K V est β)
      (fun v ↦ cmapStationaryDist K V est β v.1) := by
  refine (ProbabilityTheory.isCTMCGlobalBalance_iff_vecMul_eq_zero
    (isMarkovGenerator_cmapGenerator K V est β).row_sum _).mpr ⟨⟨fun v ↦ ?_, ?_⟩,
      cmapStationaryDist_vecMul_cmapGenerator_eq_zero K V est β⟩
  · exact Finset.softmax_nonneg _ _ v.1
  · rw [Finset.sum_coe_sort (vmConfigFinset K V) (cmapStationaryDist K V est β)]
    exact Finset.sum_softmax (vmConfigFinset_nonempty K V hK) _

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

/-- Uniformized chains of `cmapGenerator` at clock rate `Λ > maxDepartureRate` are primitive. -/
theorem isPrimitive_uniformizedChain_cmapGenerator (K V : ℕ) (hK : 0 < K)
    (est : (Fin K → ℕ) → ℝ) (β : ℝ) {Λ : ℝ}
    (hΛ :
      let _ : Nonempty (VmConfig K V) := (vmConfigFinset_nonempty K V hK).to_subtype
      Matrix.maxDepartureRate (cmapGenerator K V est β) < Λ) :
    (Matrix.uniformizedChain (cmapGenerator K V est β) Λ).IsPrimitive := by
  let _ : Nonempty (VmConfig K V) := (vmConfigFinset_nonempty K V hK).to_subtype
  set Q := cmapGenerator K V est β
  set P := Matrix.uniformizedChain Q Λ
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_cmapGenerator K V est β
  have hΛ0 : 0 < Λ := (Matrix.maxDepartureRate_nonneg hQ.isMetzler).trans_lt hΛ
  have hdep : ∀ v, Matrix.departureRate Q v < Λ := fun v ↦
    (Matrix.departureRate_le_maxDepartureRate Q v).trans_lt hΛ
  have hP_nonneg : ∀ u w, 0 ≤ P u w :=
    (Matrix.isStochasticMatrix_uniformizedChain hQ hΛ0 fun v ↦ (hdep v).le).nonneg
  have hP_diag (u : VmConfig K V) : 0 < P u u := by
    dsimp only [P]
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate u]
    have hdiv : Matrix.departureRate Q u / Λ < 1 := (div_lt_one hΛ0).mpr (hdep u)
    linarith [show Λ⁻¹ * -Matrix.departureRate Q u = -(Matrix.departureRate Q u / Λ) by ring]
  have hP_step {u w : VmConfig K V} (hmig : IsSingleVMMigration u.1 w.1) : 0 < P u w := by
    have hne : u ≠ w := fun heq ↦ hmig.ne (congrArg Subtype.val heq)
    dsimp only [P]
    rw [Matrix.uniformizedChain_of_ne Q Λ hne]
    dsimp only [Q]
    rw [cmapGenerator_of_ne K V est β hne, cmapRateKernel_of_isSingleVMMigration K V est β hmig]
    exact mul_pos (inv_pos.mpr hΛ0) (Real.exp_pos _)
  have hIrr : P.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hP_nonneg]
    intro u w
    obtain ⟨f, N, hf0, hfN, hf_mem, hf_step⟩ := exists_singleVMMigration_chain u.2 w.2
    let g : ℕ → VmConfig K V := fun t ↦ ⟨f t, hf_mem t⟩
    have hg0 : g 0 = u := Subtype.ext hf0
    have hgN : g N = w := Subtype.ext hfN
    have hN_pos : 0 < (P ^ N) u w := by
      rw [← hg0, ← hgN]
      exact pow_apply_pos_of_chain hP_nonneg g N fun t ht ↦ hP_step (hf_step t ht)
    have h1_pos : 0 < (P ^ 1) w w := by simpa using hP_diag w
    exact ⟨N + 1, Nat.succ_pos N, Matrix.pow_apply_add_pos_of_pos hP_nonneg hN_pos h1_pos⟩
  have hAp : P.IsAperiodic := fun u ↦ ⟨0, fun k _ ↦ pow_diag_pos_of_diag_pos hP_nonneg hP_diag u k⟩
  exact (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩

/-- Continuous-time total-variation convergence of `cMAP` (`cmapGenerator K V est β`) to its
stationary distribution `cmapStationaryDist K V est β`. -/
theorem tendsto_cmapGenerator_ctmcMaxTvDist (K V : ℕ) (hK : 0 < K)
    (est : (Fin K → ℕ) → ℝ) (β : ℝ) :
    Filter.Tendsto
      ((cmapGenerator K V est β).ctmcMaxTvDist (fun v ↦ cmapStationaryDist K V est β v.1))
      Filter.atTop (nhds 0) := by
  let _ : Nonempty (VmConfig K V) := (vmConfigFinset_nonempty K V hK).to_subtype
  let Λ : ℝ := Matrix.maxDepartureRate (cmapGenerator K V est β) + 1
  have hΛ_gt : Matrix.maxDepartureRate (cmapGenerator K V est β) < Λ := lt_add_one _
  have hQ := isMarkovGenerator_cmapGenerator K V est β
  have hΛ0 : 0 < Λ := (Matrix.maxDepartureRate_nonneg hQ.isMetzler).trans_lt hΛ_gt
  have hbound : ∀ v, Matrix.departureRate (cmapGenerator K V est β) v ≤ Λ := fun v ↦
    (Matrix.departureRate_le_maxDepartureRate _ v).trans hΛ_gt.le
  have hprob : ProbabilityTheory.IsProbDist
      (fun v : VmConfig K V ↦ cmapStationaryDist K V est β v.1) := by
    refine ⟨fun v ↦ Finset.softmax_nonneg _ _ v.1, ?_⟩
    rw [Finset.sum_coe_sort (vmConfigFinset K V) (cmapStationaryDist K V est β)]
    exact Finset.sum_softmax (vmConfigFinset_nonempty K V hK) _
  exact Matrix.tendsto_ctmcMaxTvDist_of_isPrimitive hQ hΛ0 hbound
    (isPrimitive_uniformizedChain_cmapGenerator K V hK est β hΛ_gt)
    (cmapStationaryDist_vecMul_cmapGenerator_eq_zero K V est β) hprob

/-! ### 2. `cMAP` + `OPA` and `cMAP` + `PUFF` Guarantees -/

/-- Exact configuration revenue evaluator computed by running `OPA` at every base station. -/
noncomputable def cmapOpaEst (net : MECNetwork K) (v : Fin K → ℕ) : ℝ :=
  ∑ k : Fin K, opaRevenue (net.users k) (net.req k) (net.val k) (v k)

/-- Definitional expansion of `cmapOpaEst`. -/
lemma cmapOpaEst_def (net : MECNetwork K) (v : Fin K → ℕ) :
    cmapOpaEst net v = ∑ k : Fin K, opaRevenue (net.users k) (net.req k) (net.val k) (v k) :=
  rfl

/-- On any `MECNetwork`, `cmapOpaEst net v` equals the exact slave optimum `npOptRev net v`. -/
theorem cmapOpaEst_eq_npOptRev (net : MECNetwork K) (v : Fin K → ℕ) :
    cmapOpaEst net v = npOptRev net v := by
  rw [cmapOpaEst_def, npOptRev_def]
  exact Finset.sum_congr rfl fun k _ ↦
    opaRevenue_eq_bsOptRev (net.users k) (net.req k) (net.val_nonneg k) (v k)

/-- `cMAP` driven by `OPA` has the exact same CTMC generator as `mapGenerator net β`. -/
theorem cmapGenerator_opa_eq_mapGenerator (net : MECNetwork K) (β : ℝ) :
    cmapGenerator K net.totalVMs (cmapOpaEst net) β = mapGenerator net β := by
  rw [cmapGenerator_def, mapGenerator_def]
  congr 1
  ext v v'
  simp_rw [cmapRateKernel_def, mapRateKernel_def, cmapOpaEst_eq_npOptRev]

/-- `cMAP` driven by `OPA` induces the exact same stationary distribution as `mapStationaryDist`. -/
theorem cmapStationaryDist_opa_eq_mapStationaryDist (net : MECNetwork K) (β : ℝ) :
    cmapStationaryDist K net.totalVMs (cmapOpaEst net) β = mapStationaryDist net β := by
  rw [cmapStationaryDist_def, mapStationaryDist_def]
  congr 1
  ext v
  rw [cmapOpaEst_eq_npOptRev]

/-- Continuous-time total-variation convergence of `cMAP` + `OPA` to `mapStationaryDist net β`. -/
theorem cmap_opa_tendsto_ctmcMaxTvDist (net : MECNetwork K) (hK : 0 < K) (β : ℝ) :
    Filter.Tendsto
      ((cmapGenerator K net.totalVMs (cmapOpaEst net) β).ctmcMaxTvDist
        (fun v ↦ cmapStationaryDist K net.totalVMs (cmapOpaEst net) β v.1))
      Filter.atTop (nhds 0) :=
  tendsto_cmapGenerator_ctmcMaxTvDist K net.totalVMs hK (cmapOpaEst net) β

/-- Combined `cMAP` + `OPA` optimality gap for `MPP`: for `0 < K` and `0 < β`, the expected
revenue under the stationary distribution of `cMAP` + `OPA` differs from the global `MPP`
optimum `vpOptRev net hK` by at most `(1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card)`.
-/
theorem cmap_opa_optimality_gap (net : MECNetwork K) (hK : 0 < K) {β : ℝ} (hβ : 0 < β) :
    0 ≤ vpOptRev net hK - vpEqObj net (cmapStationaryDist K net.totalVMs (cmapOpaEst net) β) ∧
      vpOptRev net hK - vpEqObj net (cmapStationaryDist K net.totalVMs (cmapOpaEst net) β) ≤
        (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card) := by
  rw [cmapStationaryDist_opa_eq_mapStationaryDist]
  exact vpOptRev_sub_vpEqObj_mapStationaryDist_le net hK hβ

/-- Asymptotic convergence of `cMAP` + `OPA` expected stationary revenue to the global `MPP`
optimum `vpOptRev net hK` as `β → +∞`. -/
theorem tendsto_cmap_opa_atTop (net : MECNetwork K) (hK : 0 < K) :
    Filter.Tendsto
      (fun β : ℝ ↦ vpEqObj net (cmapStationaryDist K net.totalVMs (cmapOpaEst net) β))
      Filter.atTop (nhds (vpOptRev net hK)) := by
  have hgap : Filter.Tendsto
      (fun β : ℝ ↦
        vpOptRev net hK - (1 / β) * Real.log ((vmConfigFinset K net.totalVMs).card))
      Filter.atTop (nhds (vpOptRev net hK)) := by
    have hinv : Filter.Tendsto (fun β : ℝ ↦ 1 / β) Filter.atTop (nhds 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    simpa only [zero_mul, sub_zero] using
      tendsto_const_nhds.sub (hinv.mul_const (Real.log ((vmConfigFinset K net.totalVMs).card)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgap tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    linarith [(cmap_opa_optimality_gap net hK hβ).2]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    linarith [(cmap_opa_optimality_gap net hK hβ).1]

/-- Two-winner network benchmark revenue
`∑ k, bsOptRevTwo (net.users k) (net.req k) (net.val k) (v k)`. -/
noncomputable def npOptRevTwo (net : MECNetwork K) (v : Fin K → ℕ) : ℝ :=
  ∑ k : Fin K, bsOptRevTwo (net.users k) (net.req k) (net.val k) (v k)

/-- Definitional expansion of `npOptRevTwo`. -/
lemma npOptRevTwo_def (net : MECNetwork K) (v : Fin K → ℕ) :
    npOptRevTwo net v =
      ∑ k : Fin K, bsOptRevTwo (net.users k) (net.req k) (net.val k) (v k) :=
  rfl

/-- Expected configuration revenue evaluated by `PUFF` under equal-size partitioning. -/
noncomputable def cmapPuffEqualEst (net : MECNetwork K) (v : Fin K → ℕ) : ℝ :=
  ∑ k : Fin K, puffExpectedRevEqual (net.users k) (net.req k) (net.val k) (v k)

/-- Definitional expansion of `cmapPuffEqualEst`. -/
lemma cmapPuffEqualEst_def (net : MECNetwork K) (v : Fin K → ℕ) :
    cmapPuffEqualEst net v =
      ∑ k : Fin K, puffExpectedRevEqual (net.users k) (net.req k) (net.val k) (v k) :=
  rfl

/-- Expected configuration revenue evaluated by `PUFF` under coin-flip partitioning. -/
noncomputable def cmapPuffCoinEst (net : MECNetwork K) (v : Fin K → ℕ) : ℝ :=
  ∑ k : Fin K, puffExpectedRevCoin (net.users k) (net.req k) (net.val k) (v k)

/-- Definitional expansion of `cmapPuffCoinEst`. -/
lemma cmapPuffCoinEst_def (net : MECNetwork K) (v : Fin K → ℕ) :
    cmapPuffCoinEst net v =
      ∑ k : Fin K, puffExpectedRevCoin (net.users k) (net.req k) (net.val k) (v k) :=
  rfl

private lemma bsOptRevTwo_supply_zero {ι : Type*} (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) :
    bsOptRevTwo U r u 0 = 0 := by
  rw [bsOptRevTwo_def]
  split_ifs with h
  · have hzero : ∀ p ∈ twoWinnerPrices U u, bsRevenue U r u 0 p = 0 := fun p _ ↦
      bsRevenue_supply_zero U r u p
    exact le_antisymm (Finset.sup'_le h _ fun p hp ↦ (hzero p hp).le)
      (by obtain ⟨p, hp⟩ := h; exact (hzero p hp).symm.trans_le (Finset.le_sup' _ hp))
  · rfl

/-- `cMAP` + `PUFF` (equal-size partition) achieves at least `1 / 4` of the two-winner network
benchmark `npOptRevTwo net v` under unit requests whenever each base station has supply `0` or
`≥ 2`. -/
theorem cmapPuffEqualEst_ge_quarter_npOptRevTwo (net : MECNetwork K) (v : Fin K → ℕ)
    (hr : ∀ k, ∀ i ∈ net.users k, net.req k i = 1) (hv : ∀ k, v k = 0 ∨ 2 ≤ v k) :
    npOptRevTwo net v / 4 ≤ cmapPuffEqualEst net v := by
  rw [npOptRevTwo_def, cmapPuffEqualEst_def, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases hv k with hk0 | hk2
  · rw [hk0, bsOptRevTwo_supply_zero, zero_div]
    exact puffExpectedRevEqual_nonneg (net.users k) (net.req k) (net.val_nonneg k) 0
  · exact four_competitive_puff_equal (net.users k) (net.req k) (hr k) (net.val_nonneg k) hk2

/-- `cMAP` + `PUFF` (coin-flip partition) achieves at least `1 / 4` of the two-winner network
benchmark `npOptRevTwo net v` under unit requests whenever each base station has supply `0` or
`≥ 2`. -/
theorem cmapPuffCoinEst_ge_quarter_npOptRevTwo (net : MECNetwork K) (v : Fin K → ℕ)
    (hr : ∀ k, ∀ i ∈ net.users k, net.req k i = 1) (hv : ∀ k, v k = 0 ∨ 2 ≤ v k) :
    npOptRevTwo net v / 4 ≤ cmapPuffCoinEst net v := by
  rw [npOptRevTwo_def, cmapPuffCoinEst_def, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases hv k with hk0 | hk2
  · rw [hk0, bsOptRevTwo_supply_zero, zero_div]
    exact puffExpectedRevCoin_nonneg (net.users k) (net.req k) (net.val_nonneg k) 0
  · exact four_competitive_puff_coin (net.users k) (net.req k) (hr k) (net.val_nonneg k) hk2

private lemma puffRevenueOnSplit_le_two_mul_bsOptRev {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (r : ι → ℕ) {u : ι → ℝ} (hu : ∀ i ∈ U, 0 ≤ u i) (v : ℕ) {S₁ : Finset ι} (hS₁ : S₁ ⊆ U) :
    puffRevenueOnSplit U r u v S₁ ≤ 2 * bsOptRev U r u v := by
  rw [puffRevenueOnSplit_def]
  have hcap₁ : puffCap₁ U r v ≤ v := by rw [puffCap₁_def]; split_ifs <;> omega
  have hcap₂ : puffCap₂ U r v ≤ v := by
    rw [puffCap₂_def]; split_ifs with hlt
    · have hsum_pos : 0 < ∑ i ∈ U, r i := Nat.lt_of_le_of_lt (Nat.zero_le v) hlt
      rcases Nat.eq_zero_or_pos v with rfl | hvpos
      · simp
      · omega
    · exact le_rfl
  have hR₂_nn := opaRevenue_nonneg (U \ S₁) r (fun i hi ↦ hu i (Finset.sdiff_subset hi))
    (puffCap₂ U r v)
  have hR₁_nn := opaRevenue_nonneg S₁ r (fun i hi ↦ hu i (hS₁ hi)) (puffCap₁ U r v)
  have hicat₁ : icatRevenue S₁ r u (puffCap₁ U r v)
      (opaRevenue (U \ S₁) r u (puffCap₂ U r v)) ≤ bsOptRev U r u v := by
    refine (icatRevenue_le S₁ r u _ hR₂_nn).trans ?_
    rw [opaRevenue_eq_bsOptRev (U \ S₁) r (fun i hi ↦ hu i (Finset.sdiff_subset hi)) _]
    have hsub : bsOptRev (U \ S₁) r u (puffCap₂ U r v) ≤ bsOptRev U r u (puffCap₂ U r v) := by
      obtain ⟨p, _, hp⟩ := (isGreatest_bsRevenue_univ (U \ S₁) r u (puffCap₂ U r v)).1
      rw [← hp]
      by_cases hp0 : 0 ≤ p
      · have hdem : bsDemand (U \ S₁) r u p ≤ bsDemand U r u p := by
          rw [bsDemand_def, bsDemand_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by
            split_ifs <;> positivity
        have hrev : bsRevenue (U \ S₁) r u (puffCap₂ U r v) p ≤
            bsRevenue U r u (puffCap₂ U r v) p := by
          rw [bsRevenue_def, bsRevenue_def]
          exact mul_le_mul_of_nonneg_left (min_le_min_right _ hdem) hp0
        exact hrev.trans (bsRevenue_le_bsOptRev U r u (puffCap₂ U r v) p)
      · push Not at hp0
        exact (bsRevenue_nonpos (U \ S₁) r u _ hp0.le).trans (bsOptRev_nonneg U r u _)
    exact hsub.trans (bsOptRev_mono_supply U r u hcap₂)
  have hicat₂ : icatRevenue (U \ S₁) r u (puffCap₂ U r v)
      (opaRevenue S₁ r u (puffCap₁ U r v)) ≤ bsOptRev U r u v := by
    refine (icatRevenue_le (U \ S₁) r u _ hR₁_nn).trans ?_
    rw [opaRevenue_eq_bsOptRev S₁ r (fun i hi ↦ hu i (hS₁ hi)) _]
    have hsub : bsOptRev S₁ r u (puffCap₁ U r v) ≤ bsOptRev U r u (puffCap₁ U r v) := by
      obtain ⟨p, _, hp⟩ := (isGreatest_bsRevenue_univ S₁ r u (puffCap₁ U r v)).1
      rw [← hp]
      by_cases hp0 : 0 ≤ p
      · have hdem : bsDemand S₁ r u p ≤ bsDemand U r u p := by
          rw [bsDemand_def, bsDemand_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hS₁ fun _ _ _ ↦ by
            split_ifs <;> positivity
        have hrev : bsRevenue S₁ r u (puffCap₁ U r v) p ≤
            bsRevenue U r u (puffCap₁ U r v) p := by
          rw [bsRevenue_def, bsRevenue_def]
          exact mul_le_mul_of_nonneg_left (min_le_min_right _ hdem) hp0
        exact hrev.trans (bsRevenue_le_bsOptRev U r u (puffCap₁ U r v) p)
      · push Not at hp0
        exact (bsRevenue_nonpos S₁ r u _ hp0.le).trans (bsOptRev_nonneg U r u _)
    exact hsub.trans (bsOptRev_mono_supply U r u hcap₁)
  linarith

/-- Uniform boundedness of `cmapPuffEqualEst`: `0 ≤ cmapPuffEqualEst net v ≤ 2 * npOptRev net v`.
-/
theorem cmapPuffEqualEst_le_two_mul_npOptRev (net : MECNetwork K) (v : Fin K → ℕ) :
    0 ≤ cmapPuffEqualEst net v ∧ cmapPuffEqualEst net v ≤ 2 * npOptRev net v := by
  rw [cmapPuffEqualEst_def, npOptRev_def, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun k _ ↦
    puffExpectedRevEqual_nonneg (net.users k) (net.req k) (net.val_nonneg k) (v k),
    Finset.sum_le_sum fun k _ ↦ ?_⟩
  rw [puffExpectedRevEqual_def]
  have hchoose_pos : (0 : ℝ) < (((net.users k).card.choose ((net.users k).card / 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self _ 2))
  rw [div_le_iff₀ hchoose_pos]
  calc ∑ S₁ ∈ (net.users k).powersetCard ((net.users k).card / 2),
        puffRevenueOnSplit (net.users k) (net.req k) (net.val k) (v k) S₁
      ≤ ∑ _S₁ ∈ (net.users k).powersetCard ((net.users k).card / 2),
          2 * bsOptRev (net.users k) (net.req k) (net.val k) (v k) :=
        Finset.sum_le_sum fun S₁ hS₁ ↦
          puffRevenueOnSplit_le_two_mul_bsOptRev (net.users k) (net.req k) (net.val_nonneg k)
            (v k) (Finset.mem_powersetCard.mp hS₁).1
    _ = (2 * bsOptRev (net.users k) (net.req k) (net.val k) (v k)) *
          (((net.users k).card.choose ((net.users k).card / 2) : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

/-- Uniform boundedness of `cmapPuffCoinEst`: `0 ≤ cmapPuffCoinEst net v ≤ 2 * npOptRev net v`.
-/
theorem cmapPuffCoinEst_le_two_mul_npOptRev (net : MECNetwork K) (v : Fin K → ℕ) :
    0 ≤ cmapPuffCoinEst net v ∧ cmapPuffCoinEst net v ≤ 2 * npOptRev net v := by
  rw [cmapPuffCoinEst_def, npOptRev_def, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun k _ ↦
    puffExpectedRevCoin_nonneg (net.users k) (net.req k) (net.val_nonneg k) (v k),
    Finset.sum_le_sum fun k _ ↦ ?_⟩
  rw [puffExpectedRevCoin_def]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (net.users k).card := by positivity
  rw [div_le_iff₀ hpow_pos]
  calc ∑ S₁ ∈ (net.users k).powerset,
        puffRevenueOnSplit (net.users k) (net.req k) (net.val k) (v k) S₁
      ≤ ∑ _S₁ ∈ (net.users k).powerset,
          2 * bsOptRev (net.users k) (net.req k) (net.val k) (v k) :=
        Finset.sum_le_sum fun S₁ hS₁ ↦
          puffRevenueOnSplit_le_two_mul_bsOptRev (net.users k) (net.req k) (net.val_nonneg k)
            (v k) (Finset.mem_powerset.mp hS₁)
    _ = (2 * bsOptRev (net.users k) (net.req k) (net.val k) (v k)) *
          (2 : ℝ) ^ (net.users k).card := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_comm]

/-! ### 3. Demand/Supply Monotonicity and Section VII Larger Network Witness -/

/-- Monotonicity of `vpOptRev` with respect to user VM requests `req`: increasing requests never
decreases optimal network revenue. -/
theorem vpOptRev_mono_req (net₁ net₂ : MECNetwork K) (hK : 0 < K)
    (hV : net₁.totalVMs = net₂.totalVMs)
    (e : ∀ k, net₁.User k ≃ net₂.User k)
    (husers : ∀ k, (net₁.users k).map (e k).toEmbedding = net₂.users k)
    (hval : ∀ k i, net₁.val k i = net₂.val k (e k i))
    (hreq : ∀ k i, i ∈ net₁.users k → net₁.req k i ≤ net₂.req k (e k i)) :
    vpOptRev net₁ hK ≤ vpOptRev net₂ hK := by
  rw [vpOptRev_def, vpOptRev_def, hV]
  refine Finset.sup'_le _ _ fun v hv ↦ ?_
  have hnp : npOptRev net₁ v ≤ npOptRev net₂ v := by
    rw [npOptRev_def, npOptRev_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ := (isGreatest_bsRevenue_Icc (net₁.users k) (net₁.req k)
      (net₁.val_nonneg k) (net₁.val_le_one k) (v k)).1
    have hdem : bsDemand (net₁.users k) (net₁.req k) (net₁.val k) pStar ≤
        bsDemand (net₂.users k) (net₂.req k) (net₂.val k) pStar := by
      rw [bsDemand_def, bsDemand_def, ← husers k, Finset.sum_map]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Equiv.toEmbedding_apply, ← hval k i]
      by_cases h1 : pStar ≤ net₁.val k i
      · simp [h1, hreq k i hi]
      · simp [h1]
    have hrev : bsRevenue (net₁.users k) (net₁.req k) (net₁.val k) (v k) pStar ≤
        bsRevenue (net₂.users k) (net₂.req k) (net₂.val k) (v k) pStar := by
      rw [bsRevenue_def, bsRevenue_def]
      exact mul_le_mul_of_nonneg_left (min_le_min_right _ hdem) hpStar_mem.1
    exact hpStar_eq.symm.trans_le
      (hrev.trans (bsRevenue_le_bsOptRev (net₂.users k) (net₂.req k) (net₂.val k) (v k) pStar))
  exact hnp.trans (Finset.le_sup' (npOptRev net₂) hv)

/-- Monotonicity of `vpOptRev` with respect to total network VM supply `totalVMs`: enlarging the
VM budget never decreases optimal network revenue. -/
theorem vpOptRev_mono_totalVMs (net₁ net₂ : MECNetwork K) (hK : 0 < K)
    (hV : net₁.totalVMs ≤ net₂.totalVMs)
    (e : ∀ k, net₁.User k ≃ net₂.User k)
    (husers : ∀ k, (net₁.users k).map (e k).toEmbedding = net₂.users k)
    (hreq : ∀ k i, net₁.req k i = net₂.req k (e k i))
    (hval : ∀ k i, net₁.val k i = net₂.val k (e k i)) :
    vpOptRev net₁ hK ≤ vpOptRev net₂ hK := by
  rw [vpOptRev_def]
  refine Finset.sup'_le _ _ fun v₁ hv₁ ↦ ?_
  let k₀ : Fin K := ⟨0, hK⟩
  let v₂ : Fin K → ℕ := Function.update v₁ k₀ (v₁ k₀ + (net₂.totalVMs - net₁.totalVMs))
  have hv₂_mem : v₂ ∈ vmConfigFinset K net₂.totalVMs := by
    rw [mem_vmConfigFinset]
    have hsum₁ : ∑ k : Fin K, v₁ k = net₁.totalVMs := mem_vmConfigFinset.mp hv₁
    rw [← Finset.add_sum_erase Finset.univ v₂ (Finset.mem_univ k₀)]
    have hvk0 : v₂ k₀ = v₁ k₀ + (net₂.totalVMs - net₁.totalVMs) := Function.update_self _ _ _
    have her : ∑ k ∈ Finset.univ.erase k₀, v₂ k = ∑ k ∈ Finset.univ.erase k₀, v₁ k :=
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
    rw [hvk0, her]
    have hsplit : ∑ k : Fin K, v₁ k = v₁ k₀ + ∑ k ∈ Finset.univ.erase k₀, v₁ k :=
      (Finset.add_sum_erase Finset.univ v₁ (Finset.mem_univ k₀)).symm
    omega
  have hv_le : ∀ k : Fin K, v₁ k ≤ v₂ k := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp [v₂]
    · simp [v₂, hk]
  have hnp : npOptRev net₁ v₁ ≤ npOptRev net₂ v₂ := by
    rw [npOptRev_def, npOptRev_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ := (isGreatest_bsRevenue_Icc (net₁.users k) (net₁.req k)
      (net₁.val_nonneg k) (net₁.val_le_one k) (v₁ k)).1
    have hdem : bsDemand (net₁.users k) (net₁.req k) (net₁.val k) pStar =
        bsDemand (net₂.users k) (net₂.req k) (net₂.val k) pStar := by
      rw [bsDemand_def, bsDemand_def, ← husers k, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Equiv.toEmbedding_apply, ← hreq k i, ← hval k i]
    have hrev : bsRevenue (net₁.users k) (net₁.req k) (net₁.val k) (v₁ k) pStar ≤
        bsRevenue (net₂.users k) (net₂.req k) (net₂.val k) (v₂ k) pStar := by
      rw [bsRevenue_def, bsRevenue_def, hdem]
      exact mul_le_mul_of_nonneg_left (min_le_min_left _ (Nat.cast_le.mpr (hv_le k))) hpStar_mem.1
    exact hpStar_eq.symm.trans_le
      (hrev.trans (bsRevenue_le_bsOptRev (net₂.users k) (net₂.req k) (net₂.val k) (v₂ k) pStar))
  exact hnp.trans (npOptRev_le_vpOptRev net₂ hK hv₂_mem)

/-- Per-base-station user counts `(3, 2, 3, 4, 2)` for the Section VII 20-VM network witness. -/
def largerSimUserCount : Fin 5 → ℕ := ![3, 2, 3, 4, 2]

/-- User VM requests for `sectionVILargerNetwork`. -/
def largerSimReq (k : Fin 5) (i : Fin (largerSimUserCount k)) : ℕ :=
  match k.val, i.val with
  | 0, 0 => 3
  | 0, 1 => 2
  | 0, 2 => 1
  | 1, 0 => 2
  | 1, 1 => 1
  | 2, 0 => 3
  | 2, 1 => 2
  | 2, 2 => 1
  | 3, 0 => 3
  | 3, 1 => 3
  | 3, 2 => 2
  | 3, 3 => 1
  | 4, 0 => 2
  | 4, 1 => 2
  | _, _ => 0

/-- Evaluation of `largerSimReq` on concrete indices. -/
lemma largerSimReq_apply (k : Fin 5) (i : Fin (largerSimUserCount k)) :
    largerSimReq k i =
      match k.val, i.val with
      | 0, 0 => 3
      | 0, 1 => 2
      | 0, 2 => 1
      | 1, 0 => 2
      | 1, 1 => 1
      | 2, 0 => 3
      | 2, 1 => 2
      | 2, 2 => 1
      | 3, 0 => 3
      | 3, 1 => 3
      | 3, 2 => 2
      | 3, 3 => 1
      | 4, 0 => 2
      | 4, 1 => 2
      | _, _ => 0 :=
  rfl

/-- User valuations for `sectionVILargerNetwork`. -/
noncomputable def largerSimVal (k : Fin 5) (i : Fin (largerSimUserCount k)) : ℝ :=
  match k.val, i.val with
  | 0, 0 => 9 / 10
  | 0, 1 => 7 / 10
  | 0, 2 => 1 / 2
  | 1, 0 => 4 / 5
  | 1, 1 => 2 / 5
  | 2, 0 => 1
  | 2, 1 => 3 / 4
  | 2, 2 => 3 / 5
  | 3, 0 => 1
  | 3, 1 => 4 / 5
  | 3, 2 => 7 / 10
  | 3, 3 => 1 / 2
  | 4, 0 => 3 / 5
  | 4, 1 => 2 / 5
  | _, _ => 0

/-- Evaluation of `largerSimVal` on concrete indices. -/
lemma largerSimVal_apply (k : Fin 5) (i : Fin (largerSimUserCount k)) :
    largerSimVal k i =
      match k.val, i.val with
      | 0, 0 => 9 / 10
      | 0, 1 => 7 / 10
      | 0, 2 => 1 / 2
      | 1, 0 => 4 / 5
      | 1, 1 => 2 / 5
      | 2, 0 => 1
      | 2, 1 => 3 / 4
      | 2, 2 => 3 / 5
      | 3, 0 => 1
      | 3, 1 => 4 / 5
      | 3, 2 => 7 / 10
      | 3, 3 => 1 / 2
      | 4, 0 => 3 / 5
      | 4, 1 => 2 / 5
      | _, _ => 0 :=
  rfl

/-- Concrete 5-base-station, 20-VM MEC network matching the larger simulation setup in Section VII.
-/
noncomputable def sectionVILargerNetwork : MECNetwork 5 where
  totalVMs := 20
  User k := Fin (largerSimUserCount k)
  users _ := Finset.univ
  req := largerSimReq
  val := largerSimVal
  val_nonneg k i _ := by fin_cases k <;> fin_cases i <;> norm_num [largerSimVal]
  val_le_one k i _ := by fin_cases k <;> fin_cases i <;> norm_num [largerSimVal]

/-- Non-vacuity witness on `sectionVILargerNetwork` (`K = 5`, `V = 20`): `npOptRev` is strictly
positive on the placement `![5, 3, 5, 5, 2]`. -/
theorem sectionVILargerNetwork_npOptRev_pos :
    0 < npOptRev sectionVILargerNetwork ![5, 3, 5, 5, 2] := by
  let k₀ : Fin 5 := ⟨0, by omega⟩
  let i₀ : Fin (largerSimUserCount k₀) := ⟨0, by decide⟩
  have hdem : (3 : ℝ) ≤ bsDemand (sectionVILargerNetwork.users k₀)
      (sectionVILargerNetwork.req k₀) (sectionVILargerNetwork.val k₀) (9 / 10) := by
    rw [bsDemand_def]
    refine le_trans ?_ (Finset.single_le_sum
      (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀))
    change _ ≤ if (9 / 10 : ℝ) ≤ largerSimVal k₀ i₀ then (largerSimReq k₀ i₀ : ℝ) else 0
    rw [largerSimVal_apply, largerSimReq_apply]
    norm_num [k₀, i₀]
  have hrev : 0 < bsRevenue (sectionVILargerNetwork.users k₀)
      (sectionVILargerNetwork.req k₀) (sectionVILargerNetwork.val k₀)
      ((![5, 3, 5, 5, 2] : Fin 5 → ℕ) k₀) (9 / 10) := by
    rw [bsRevenue_def]
    have hv0_k0 : ((![5, 3, 5, 5, 2] : Fin 5 → ℕ) k₀ : ℝ) = 5 := by simp [k₀]
    rw [hv0_k0]
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_min hdem (by norm_num)))
  rw [npOptRev_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun k : Fin 5 ↦ bsOptRev (sectionVILargerNetwork.users k)
      (sectionVILargerNetwork.req k) (sectionVILargerNetwork.val k)
      ((![5, 3, 5, 5, 2] : Fin 5 → ℕ) k))
    (fun k _ ↦ bsOptRev_nonneg _ _ _ _) (Finset.mem_univ k₀))
  exact hrev.trans_le (bsRevenue_le_bsOptRev _ _ _ _ _)

/-- Non-vacuity witness on `sectionVISimNetwork` (`K = 5`, `V = 10`, `β = 10`): `vpOptRev` is
strictly positive and `cMAP` + `OPA` converges in total variation to `mapStationaryDist` within
`(1 / 10) * log |V|`. -/
theorem sectionVISimNetwork_cmap_witness :
    0 < vpOptRev sectionVISimNetwork (by omega) ∧
      Filter.Tendsto
        ((cmapGenerator 5 sectionVISimNetwork.totalVMs
          (cmapOpaEst sectionVISimNetwork) 10).ctmcMaxTvDist
          (fun v ↦ cmapStationaryDist 5 sectionVISimNetwork.totalVMs
            (cmapOpaEst sectionVISimNetwork) 10 v.1))
        Filter.atTop (nhds 0) ∧
      vpOptRev sectionVISimNetwork (by omega) -
        vpEqObj sectionVISimNetwork
          (cmapStationaryDist 5 sectionVISimNetwork.totalVMs
            (cmapOpaEst sectionVISimNetwork) 10) ≤
        (1 / 10 : ℝ) * Real.log ((vmConfigFinset 5 sectionVISimNetwork.totalVMs).card) :=
  ⟨sectionVISimNetwork_vpOptRev_pos.1,
    cmap_opa_tendsto_ctmcMaxTvDist sectionVISimNetwork (by omega) 10,
    (cmap_opa_optimality_gap sectionVISimNetwork (by omega) (by norm_num)).2⟩

/-- Non-vacuity witness on `unitReqMECNetwork` (`K = 2`, `V = 4`, `β = 10`): `cMAP` + `PUFF`
(under both equal-size and coin-flip partitioning) achieves strictly positive benchmark
`0 < npOptRevTwo unitReqMECNetwork ![2, 2] / 4`, satisfies the `[1/4, 2]` sandwich bounds, and
converges in total variation to its Gibbs stationary distribution as `t → +∞`. -/
theorem unitReqMECNetwork_cmap_puff_witness :
    let v₀ : Fin 2 → ℕ := ![2, 2]
    v₀ ∈ vmConfigFinset 2 unitReqMECNetwork.totalVMs ∧
      0 < npOptRevTwo unitReqMECNetwork v₀ / 4 ∧
      (npOptRevTwo unitReqMECNetwork v₀ / 4 ≤ cmapPuffEqualEst unitReqMECNetwork v₀ ∧
        cmapPuffEqualEst unitReqMECNetwork v₀ ≤ 2 * npOptRev unitReqMECNetwork v₀) ∧
      (npOptRevTwo unitReqMECNetwork v₀ / 4 ≤ cmapPuffCoinEst unitReqMECNetwork v₀ ∧
        cmapPuffCoinEst unitReqMECNetwork v₀ ≤ 2 * npOptRev unitReqMECNetwork v₀) ∧
      Filter.Tendsto
        ((cmapGenerator 2 unitReqMECNetwork.totalVMs
          (cmapPuffEqualEst unitReqMECNetwork) 10).ctmcMaxTvDist
          (fun v ↦ cmapStationaryDist 2 unitReqMECNetwork.totalVMs
            (cmapPuffEqualEst unitReqMECNetwork) 10 v.1))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        ((cmapGenerator 2 unitReqMECNetwork.totalVMs
          (cmapPuffCoinEst unitReqMECNetwork) 10).ctmcMaxTvDist
          (fun v ↦ cmapStationaryDist 2 unitReqMECNetwork.totalVMs
            (cmapPuffCoinEst unitReqMECNetwork) 10 v.1))
        Filter.atTop (nhds 0) := by
  dsimp only
  let v₀ : Fin 2 → ℕ := ![2, 2]
  have hv₀ : v₀ ∈ vmConfigFinset 2 unitReqMECNetwork.totalVMs := by
    rw [mem_vmConfigFinset, Fin.sum_univ_two]
    rfl
  have hpos : 0 < npOptRevTwo unitReqMECNetwork v₀ / 4 := by
    let k₀ : Fin 2 := ⟨0, by omega⟩
    let i0 : unitReqMECNetwork.User k₀ := ⟨0, by decide⟩
    let i1 : unitReqMECNetwork.User k₀ := ⟨1, by decide⟩
    have hi0_val : unitReqMECNetwork.val k₀ i0 = 1 := by
      rw [unitReqMECNetwork_val, unitReqVal_apply]; rfl
    have hi1_val : unitReqMECNetwork.val k₀ i1 = 4 / 5 := by
      rw [unitReqMECNetwork_val, unitReqVal_apply]; rfl
    have hv₀_k0 : v₀ k₀ = 2 := rfl
    have hpair := bsOptRevTwo_ge_of_pair (unitReqMECNetwork.users k₀)
      (unitReqMECNetwork.req k₀) (unitReqMECNetwork.val k₀) (v₀ k₀)
      (Finset.mem_univ i0) (Finset.mem_univ i1) (Finset.mem_univ i1)
      (Fin.ne_of_val_ne (by decide))
      (by rw [hi1_val, hi0_val]; norm_num) le_rfl
      (by rw [hv₀_k0, unitReqMECNetwork_req, unitReqMECNetwork_req])
    rw [hi1_val, hv₀_k0] at hpair
    have hle : bsOptRevTwo (unitReqMECNetwork.users k₀) (unitReqMECNetwork.req k₀)
        (unitReqMECNetwork.val k₀) (v₀ k₀) ≤ npOptRevTwo unitReqMECNetwork v₀ := by
      rw [npOptRevTwo_def]
      exact Finset.single_le_sum
        (f := fun k : Fin 2 ↦ bsOptRevTwo (unitReqMECNetwork.users k)
          (unitReqMECNetwork.req k) (unitReqMECNetwork.val k) (v₀ k))
        (fun k _ ↦ bsOptRevTwo_nonneg _ _ (unitReqMECNetwork.val_nonneg k) _)
        (Finset.mem_univ k₀)
    rw [hv₀_k0] at hle
    norm_num at hpair
    linarith
  have hr : ∀ k, ∀ i ∈ unitReqMECNetwork.users k, unitReqMECNetwork.req k i = 1 :=
    fun _ _ _ ↦ rfl
  have hv : ∀ k, v₀ k = 0 ∨ 2 ≤ v₀ k := fun k ↦ by
    fin_cases k <;> right <;> simp [v₀]
  exact ⟨hv₀, hpos,
    ⟨cmapPuffEqualEst_ge_quarter_npOptRevTwo unitReqMECNetwork v₀ hr hv,
      (cmapPuffEqualEst_le_two_mul_npOptRev unitReqMECNetwork v₀).2⟩,
    ⟨cmapPuffCoinEst_ge_quarter_npOptRevTwo unitReqMECNetwork v₀ hr hv,
      (cmapPuffCoinEst_le_two_mul_npOptRev unitReqMECNetwork v₀).2⟩,
    tendsto_cmapGenerator_ctmcMaxTvDist 2 unitReqMECNetwork.totalVMs (by omega)
      (cmapPuffEqualEst unitReqMECNetwork) 10,
    tendsto_cmapGenerator_ctmcMaxTvDist 2 unitReqMECNetwork.totalVMs (by omega)
      (cmapPuffCoinEst unitReqMECNetwork) 10⟩

end CombinedAlgorithm

end Papers.arxiv_2101_06129
