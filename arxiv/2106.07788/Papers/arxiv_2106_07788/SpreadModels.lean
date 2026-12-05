module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudesh K. Agrawal, John J. Hasenbein,
   "Detecting Viruses in Contact Networks with Unreliable Detectors", arXiv:2106.07788,
   https://arxiv.org/abs/2106.07788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Papers.arxiv_2106_07788.SpreadDynamics

import TauCeti.Probability.StrongLaw

/-!
# Stochastic Optimization Models, SAA Convergence, and Submodularity/Supermodularity Theorems

This module exports `Papers.arxiv_2106_07788.SpreadDynamics` and formalizes Section 3.2
of `arXiv:2106.07788`:

1. **IP and MIP reformulations**: `discreteDetProb`, `IsBinaryDetFeasible`, `IsMIPDetFeasible`,
   `ipDetObjective`, `maxDetProb`, `binaryIP_eq_maxDetProb`, `mip_eq_maxDetProb`, and the
   exact IP/MIP optimal-value equivalence `binaryIP_eq_mip`.
2. **SAA convergence, upward bias, and sample-size monotonicity**: `saaMaxValue`, `saaMaxSample`,
   `saaMaxSample_detPayoff_eq_saaMIP`, `tendsto_ae_saaMaxSample`, `le_integral_saaMaxSample`,
   `integral_saaMaxSample_succ_le`, and specializations to MPT-FN (`tendsto_ae_saaMptFn`,
   `mptFnOptVal_le_integral_saaMptFn`, `integral_saaMptFn_succ_le`).
3. **Main submodularity and supermodularity results**: `isPolymatroidFn_mptFnObj`,
   `isSubmodular_mptFnObj`, `isSubmodular_mptObj`, `isSubmodular_discreteDetProb`,
   `isSubmodular_tn11c_mptFn`, `isSubmodular_ra1pc_mptFn`, `isSubmodular_raepc_mptFn`,
   `isSupermodular_metFnExtObj`, `metFnObj_diminishing_returns`,
   `metFnObj_lattice_supermodular_of_inter_nonempty`, and `metObj_diminishing_returns`.
4. **Non-vacuity witness**: `wheelGraphFour_tn11c_witness` on the 5-vertex wheel graph
   `SimpleGraph.wheelGraph 4`.

## Main declarations

* `discreteDetProb`, `IsBinaryDetFeasible`, `IsMIPDetFeasible`, `maxDetProb`,
  `binaryIP_eq_maxDetProb`, `mip_eq_maxDetProb`, `binaryIP_eq_mip`.
* `saaMaxValue`, `saaMaxSample`, `tendsto_ae_saaMaxSample`, `le_integral_saaMaxSample`,
  `integral_saaMaxSample_succ_le`, `saaMaxSample_detPayoff_eq_saaMIP`.
* `isPolymatroidFn_mptFnObj`, `isSubmodular_mptFnObj`, `isSubmodular_mptObj`,
  `isSubmodular_tn11c_mptFn`, `isSubmodular_ra1pc_mptFn`, `isSubmodular_raepc_mptFn`.
* `isSupermodular_metFnExtObj`, `metFnObj_diminishing_returns`,
  `metFnObj_lattice_supermodular_of_inter_nonempty`, `metObj_diminishing_returns`.
* `wheelGraphFour_tn11c_witness`.

## Source correspondence

Formalizes `falsenegative.tex` Section 3.2:
* Equations (2) and (8) (IP/MIP reformulations):
  `IsBinaryDetFeasible`, `IsMIPDetFeasible`, `binaryIP_eq_maxDetProb`, `mip_eq_maxDetProb`,
  `binaryIP_eq_mip`.
* Equations (4) and (9) (SAA formulations):
  `saaMaxSample`, `saaMaxSample_detPayoff_eq_saaMIP`, `tendsto_ae_saaMaxSample`,
  `le_integral_saaMaxSample`, `integral_saaMaxSample_succ_le`.
* Theorems 1 and 3: `isPolymatroidFn_mptFnObj`, `isSubmodular_mptObj`,
  `isSubmodular_tn11c_mptFn`, `isSubmodular_ra1pc_mptFn`, `isSubmodular_raepc_mptFn`.
* Theorems 2 and 4: `isSupermodular_metFnExtObj`,
  `metFnObj_diminishing_returns`, `metObj_diminishing_returns` (see `README.md` for the `S = ∅`
  boundary note and counterexample `wheelGraphFour_tn11c_metFn_empty_counterexample`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2106_07788

/-! ### 4. Integer and mixed-integer program reformulations -/

section IntegerProgramming

variable {V Ω : Type*}

/-- Discrete detection probability under realization distribution `φ : Ω → ℝ` and detected sets
`P : Ω → Finset V`: `∑ ω, if (S ∩ P ω).Nonempty then φ ω else 0`. -/
def discreteDetProb [DecidableEq V] [Fintype Ω] (φ : Ω → ℝ) (P : Ω → Finset V)
    (S : Finset V) : ℝ :=
  ∑ ω : Ω, if (S ∩ P ω).Nonempty then φ ω else 0

/-- Under `DiscreteMeasurableSpace Ω`, `discreteDetProb φ P S` agrees with `mptFnObj` for the
single-step realization process `P` under `hφ.toPMF.toMeasure`. -/
theorem discreteDetProb_eq_mptFnObj [DecidableEq V] [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {φ : Ω → ℝ} (hφ : ProbabilityTheory.IsProbDist φ)
    (P : Ω → Finset V) (S : Finset V) :
    discreteDetProb φ P S =
      mptFnObj (fun ω _ ↦ P ω) (fun _ _ _ ↦ true) hφ.toPMF.toMeasure 0 S := by
  classical
  rw [mptFnObj_def]
  have hev :
      {ω : Ω | firstDetectionTime (fun ω _ ↦ P ω) (fun _ _ _ ↦ true) S ω ≤
          ((0 : ℕ) : WithTop ℕ)} =
        {ω : Ω | (S ∩ P ω).Nonempty} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, firstDetectionTime_le_iff]
    simp [Finset.Nonempty, Finset.mem_inter]
  rw [hev, measureReal_def, PMF.toMeasure_apply hφ.toPMF MeasurableSet.of_discrete,
    tsum_fintype, ENNReal.toReal_sum (fun ω _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs
      · exact hφ.toPMF.apply_ne_top ω
      · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h
  · simp [hφ.toPMF_apply, ENNReal.toReal_ofReal (hφ.nonneg ω)]
  · rfl

/-- Binary IP feasibility predicate for the MPT / MPT-FN integer programming reformulation. -/
def IsBinaryDetFeasible [Fintype V] (P : Ω → Finset V) (k : ℕ) (x : V → ℝ) (u : Ω → ℝ) : Prop :=
  (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : V, x j = (k : ℝ) ∧
    (∀ ω, u ω = 0 ∨ u ω = 1) ∧ ∀ ω, u ω ≤ ∑ j ∈ P ω, x j

/-- Mixed-integer program (MIP) feasibility predicate obtained by relaxing `u ω ∈ {0, 1}` to
`u ω ∈ [0, 1]`. -/
def IsMIPDetFeasible [Fintype V] (P : Ω → Finset V) (k : ℕ) (x : V → ℝ) (u : Ω → ℝ) : Prop :=
  (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : V, x j = (k : ℝ) ∧
    (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) ∧ ∀ ω, u ω ≤ ∑ j ∈ P ω, x j

/-- Linear IP/MIP objective `∑ ω, φ ω * u ω`. -/
def ipDetObjective [Fintype Ω] (φ : Ω → ℝ) (u : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, φ ω * u ω

/-- Every binary feasible solution is also MIP feasible. -/
theorem IsBinaryDetFeasible.toMIP [Fintype V] {P : Ω → Finset V} {k : ℕ} {x : V → ℝ}
    {u : Ω → ℝ} (h : IsBinaryDetFeasible P k x u) : IsMIPDetFeasible P k x u := by
  refine ⟨h.1, h.2.1, fun ω ↦ ?_, h.2.2.2⟩
  rcases h.2.2.1 ω with h0 | h1 <;> simp [*]

/-- Canonical binary IP solution `(x_S, u_S)` associated with a detector set `S` of
cardinality `k`. -/
def detSetToBinary [DecidableEq V] (P : Ω → Finset V) (S : Finset V) :
    (V → ℝ) × (Ω → ℝ) :=
  (fun j ↦ if j ∈ S then 1 else 0, fun ω ↦ if (S ∩ P ω).Nonempty then 1 else 0)

/-- If `S.card = k`, then `detSetToBinary P S` is binary IP feasible and its objective equals
`discreteDetProb φ P S`. -/
theorem detSetToBinary_feasible_and_obj [Fintype V] [DecidableEq V] [Fintype Ω]
    (φ : Ω → ℝ) (P : Ω → Finset V) {S : Finset V} {k : ℕ} (hcard : S.card = k) :
    IsBinaryDetFeasible P k (detSetToBinary P S).1 (detSetToBinary P S).2 ∧
      ipDetObjective φ (detSetToBinary P S).2 = discreteDetProb φ P S := by
  refine ⟨⟨fun j ↦ ?_, ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩, ?_⟩
  · by_cases hj : j ∈ S <;> simp [detSetToBinary, hj]
  · simp [detSetToBinary, hcard]
  · by_cases hω : (S ∩ P ω).Nonempty <;> simp [detSetToBinary, hω]
  · dsimp [detSetToBinary]
    by_cases hω : (S ∩ P ω).Nonempty
    · simp only [hω, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := hω
      rw [Finset.mem_inter] at hj₀
      calc
        (1 : ℝ) = if j₀ ∈ S then 1 else 0 := by simp [hj₀.1]
        _ ≤ ∑ j ∈ P ω, (if j ∈ S then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun j ↦ if j ∈ S then (1 : ℝ) else 0)
            (fun j _ ↦ by split_ifs <;> norm_num) hj₀.2
    · simp only [hω, ↓reduceIte]
      exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  · simp only [ipDetObjective, detSetToBinary, discreteDetProb]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> simp

/-- Every MIP-feasible `(x, u)` induces a detector set `S` of cardinality `k` whose detection
probability dominates `ipDetObjective φ u`. -/
theorem exists_set_ge_of_isMIPDetFeasible [Fintype V] [DecidableEq V] [Fintype Ω]
    {φ : Ω → ℝ} (hφ : ∀ ω, 0 ≤ φ ω) {P : Ω → Finset V} {k : ℕ} {x : V → ℝ} {u : Ω → ℝ}
    (h : IsMIPDetFeasible P k x u) :
    ∃ S : Finset V, S.card = k ∧ ipDetObjective φ u ≤ discreteDetProb φ P S := by
  let S : Finset V := Finset.univ.filter fun j ↦ x j = 1
  have hS_mem : ∀ j, j ∈ S ↔ x j = 1 := fun j ↦ by simp [S]
  have hx_eq : ∀ j, x j = if j ∈ S then 1 else 0 := fun j ↦ by
    rcases h.1 j with h0 | h1
    · have hnot : j ∉ S := fun hm ↦ by linarith [(hS_mem j).mp hm]
      simp [hnot, h0]
    · simp [(hS_mem j).mpr h1, h1]
  have hcard : S.card = k := by
    have hsum := h.2.1
    simp_rw [hx_eq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
    exact Nat.cast_injective hsum
  refine ⟨S, hcard, Finset.sum_le_sum fun ω _ ↦ ?_⟩
  by_cases hne : (S ∩ P ω).Nonempty
  · simp only [hne, ↓reduceIte]
    exact mul_le_of_le_one_right (hφ ω) (h.2.2.1 ω).2
  · simp only [hne, ↓reduceIte]
    have hsum0 : ∑ j ∈ P ω, x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_not : j ∉ S := fun hjS ↦ hne ⟨j, Finset.mem_inter.mpr ⟨hjS, hj⟩⟩
      simp [hx_eq j, hj_not]
    have hu0 : u ω = 0 := le_antisymm ((h.2.2.2 ω).trans_eq hsum0) (h.2.2.1 ω).1
    simp [hu0]

/-- Combinatorial maximum detection probability over `k`-element detector subsets. -/
noncomputable def maxDetProb [Fintype V] [DecidableEq V] [Fintype Ω]
    (φ : Ω → ℝ) (P : Ω → Finset V) (k : ℕ) (hk : k ≤ Fintype.card V) : ℝ :=
  ((Finset.univ : Finset V).powersetCard k).sup'
    (Finset.powersetCard_nonempty.mpr (by simpa using hk))
    (discreteDetProb φ P)

/-- The optimal value of the binary IP equals `maxDetProb φ P k hk` and is attained. -/
theorem binaryIP_eq_maxDetProb [Fintype V] [DecidableEq V] [Fintype Ω]
    {φ : Ω → ℝ} (hφ : ∀ ω, 0 ≤ φ ω) (P : Ω → Finset V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    IsGreatest {v : ℝ | ∃ x u, IsBinaryDetFeasible P k x u ∧ ipDetObjective φ u = v}
      (maxDetProb φ P k hk) := by
  have hD : ((Finset.univ : Finset V).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_mem_eq_sup' hD (discreteDetProb φ P)
  have hS₀_card : S₀.card = k := (Finset.mem_powersetCard.mp hS₀_mem).2
  obtain ⟨hfeas, hobj⟩ := detSetToBinary_feasible_and_obj φ P hS₀_card
  refine ⟨⟨_, _, hfeas, hobj.trans hS₀_max.symm⟩, ?_⟩
  rintro v ⟨x, u, hx, rfl⟩
  obtain ⟨S, hScard, hle⟩ := exists_set_ge_of_isMIPDetFeasible hφ hx.toMIP
  exact hle.trans (Finset.le_sup' (discreteDetProb φ P)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩))

/-- The optimal value of the MIP relaxation (`u ω ∈ [0, 1]`) equals `maxDetProb φ P k hk` and is
attained by a binary solution. -/
theorem mip_eq_maxDetProb [Fintype V] [DecidableEq V] [Fintype Ω]
    {φ : Ω → ℝ} (hφ : ∀ ω, 0 ≤ φ ω) (P : Ω → Finset V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    IsGreatest {v : ℝ | ∃ x u, IsMIPDetFeasible P k x u ∧ ipDetObjective φ u = v}
      (maxDetProb φ P k hk) := by
  have hD : ((Finset.univ : Finset V).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_mem_eq_sup' hD (discreteDetProb φ P)
  have hS₀_card : S₀.card = k := (Finset.mem_powersetCard.mp hS₀_mem).2
  obtain ⟨hfeas, hobj⟩ := detSetToBinary_feasible_and_obj φ P hS₀_card
  refine ⟨⟨_, _, hfeas.toMIP, hobj.trans hS₀_max.symm⟩, ?_⟩
  rintro v ⟨x, u, hx, rfl⟩
  obtain ⟨S, hScard, hle⟩ := exists_set_ge_of_isMIPDetFeasible hφ hx
  exact hle.trans (Finset.le_sup' (discreteDetProb φ P)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩))

/-- Exact equivalence between the binary IP optimal value and the MIP relaxation optimal value. -/
theorem binaryIP_eq_mip [Fintype V] [Fintype Ω]
    {φ : Ω → ℝ} (hφ : ∀ ω, 0 ≤ φ ω) (P : Ω → Finset V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    sSup {v : ℝ | ∃ x u, IsBinaryDetFeasible P k x u ∧ ipDetObjective φ u = v} =
      sSup {v : ℝ | ∃ x u, IsMIPDetFeasible P k x u ∧ ipDetObjective φ u = v} := by
  classical
  rw [(binaryIP_eq_maxDetProb hφ P hk).csSup_eq, (mip_eq_maxDetProb hφ P hk).csSup_eq]

end IntegerProgramming

/-! ### 5. Sample Average Approximation (SAA): convergence, upward bias, and monotonicity -/

section SampleAverageApproximation

section GeneralSAAMax

variable {X Ξ ι : Type*}

/-- Finite-decision SAA maximization optimal value
`max_{x ∈ D} |ι|⁻¹ ∑_{i ∈ ι} F(x, ξ_i)`. -/
noncomputable def saaMaxValue [Fintype ι] (D : Finset X) (hD : D.Nonempty) (F : X → Ξ → ℝ)
    (ξ : ι → Ξ) : ℝ :=
  D.sup' hD (ProbabilityTheory.saaIndexedObjective F ξ)

/-- Definitional formula for `saaMaxValue`. -/
theorem saaMaxValue_def [Fintype ι] (D : Finset X) (hD : D.Nonempty) (F : X → Ξ → ℝ)
    (ξ : ι → Ξ) :
    saaMaxValue D hD F ξ = D.sup' hD (ProbabilityTheory.saaIndexedObjective F ξ) := rfl

/-- Reduction of `saaMaxValue` to `ProbabilityTheory.saaOptimalValue` via negation of `F`. -/
theorem saaMaxValue_eq_neg_saaOptimalValue [Fintype ι] (D : Finset X) (hD : D.Nonempty)
    (F : X → Ξ → ℝ) (ξ : ι → Ξ) :
    saaMaxValue D hD F ξ =
      - ProbabilityTheory.saaOptimalValue D hD (fun x s ↦ - F x s) ξ := by
  have hobj : ProbabilityTheory.saaIndexedObjective (fun x s ↦ - F x s) ξ =
      - ProbabilityTheory.saaIndexedObjective F ξ := by
    ext x
    simp [ProbabilityTheory.saaIndexedObjective_apply, Finset.sum_neg_distrib]
  rw [saaMaxValue_def, ProbabilityTheory.saaOptimalValue_def, hobj]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro x hx
    rw [le_neg]
    exact Finset.inf'_le (- ProbabilityTheory.saaIndexedObjective F ξ) hx
  · rw [neg_le, Finset.le_inf'_iff]
    intro x hx
    rw [Pi.neg_apply, neg_le_neg_iff]
    exact Finset.le_sup' (ProbabilityTheory.saaIndexedObjective F ξ) hx

/-- `n`-sample SAA maximization optimal value along an infinite scenario sequence `ξ : ℕ → Ξ`. -/
noncomputable def saaMaxSample (D : Finset X) (hD : D.Nonempty) (F : X → Ξ → ℝ)
    (n : ℕ) (ξ : ℕ → Ξ) : ℝ :=
  saaMaxValue D hD F (fun i : Fin n ↦ ξ i.1)

/-- Uniform Lipschitz bound for `Finset.sup'`: `|sup' u - sup' v| ≤ sup' |u - v|`. -/
theorem abs_sup'_sub_sup'_le_sup'_abs {D : Finset X} (hD : D.Nonempty) (u v : X → ℝ) :
    |D.sup' hD u - D.sup' hD v| ≤ D.sup' hD (fun x ↦ |u x - v x|) := by
  have hhalf : ∀ a b : X → ℝ, D.sup' hD a - D.sup' hD b ≤ D.sup' hD (fun x ↦ |a x - b x|) :=
    fun a b ↦ by
      rw [sub_le_iff_le_add, Finset.sup'_le_iff]
      intro x hx
      calc
        a x = b x + (a x - b x) := by ring
        _ ≤ D.sup' hD b + |a x - b x| :=
            add_le_add (Finset.le_sup' b hx) (le_abs_self _)
        _ ≤ D.sup' hD b + D.sup' hD (fun y ↦ |a y - b y|) :=
            add_le_add_right (Finset.le_sup' (fun y ↦ |a y - b y|) hx) (D.sup' hD b)
        _ = D.sup' hD (fun y ↦ |a y - b y|) + D.sup' hD b := add_comm _ _
  refine abs_sub_le_iff.mpr ⟨hhalf u v, ?_⟩
  calc
    D.sup' hD v - D.sup' hD u ≤ D.sup' hD (fun x ↦ |v x - u x|) := hhalf v u
    _ = D.sup' hD (fun x ↦ |u x - v x|) :=
        Finset.sup'_congr hD rfl fun x _ ↦ abs_sub_comm (v x) (u x)

section SAAAsymptotics

variable [MeasurableSpace Ξ] (μ : Measure Ξ)

private lemma integrable_finset_sup' {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    {D : Finset X} (hD : D.Nonempty) {g : X → Ω₀ → ℝ} (hg : ∀ x ∈ D, Integrable (g x) μ₀) :
    Integrable (fun ω ↦ D.sup' hD (fun x ↦ g x ω)) μ₀ := by
  have heq : (fun ω ↦ D.sup' hD (fun x ↦ g x ω)) = D.sup' hD g := by
    ext ω
    rw [Finset.sup'_apply]
  rw [heq]
  exact Finset.sup'_induction hD g (p := fun h ↦ Integrable h μ₀) (fun _ h₁ _ h₂ ↦ h₁.sup h₂) hg

private lemma integrable_saaMaxValue_fin [IsProbabilityMeasure μ] (D : Finset X) (hD : D.Nonempty)
    (F : X → Ξ → ℝ) (hint : ∀ x ∈ D, Integrable (F x) μ) (n : ℕ) :
    Integrable (fun η : Fin n → Ξ ↦ saaMaxValue D hD F η)
      (Measure.infinitePi fun _ : Fin n ↦ μ) := by
  refine integrable_finset_sup' hD fun x hx ↦ ?_
  refine ProbabilityTheory.integrable_saaIndexedObjective fun i ↦ ?_
  have hmp : MeasurePreserving (fun η : Fin n → Ξ ↦ η i)
      (Measure.infinitePi fun _ : Fin n ↦ μ) μ :=
    measurePreserving_eval_infinitePi (fun _ : Fin n ↦ μ) i
  exact (hmp.integrable_comp (hint x hx).1).2 (hint x hx)

private lemma integral_saaMaxValue_comp_inj [IsProbabilityMeasure μ] (D : Finset X)
    (hD : D.Nonempty) (F : X → Ξ → ℝ) (hint : ∀ x ∈ D, Integrable (F x) μ)
    {n : ℕ} (g : Fin n → ℕ) (hg : Function.Injective g) :
    ∫ ξ, saaMaxValue D hD F (fun i : Fin n ↦ ξ (g i)) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
      ∫ η, saaMaxValue D hD F η ∂(Measure.infinitePi fun _ : Fin n ↦ μ) := by
  let P : Measure (ℕ → Ξ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let Q : Measure (Fin n → Ξ) := Measure.infinitePi fun _ : Fin n ↦ μ
  let proj : (ℕ → Ξ) → (Fin n → Ξ) := fun ξ i ↦ ξ (g i)
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (g i)
  have hmap : P.map proj = Q := Measure.map_infinitePi_infinitePi_of_inj hg
  have hintQ : Integrable (fun η ↦ saaMaxValue D hD F η) Q :=
    integrable_saaMaxValue_fin μ D hD F hint n
  have hasm : AEStronglyMeasurable (fun η ↦ saaMaxValue D hD F η) (P.map proj) := by
    rw [hmap]
    exact hintQ.1
  change ∫ ξ, saaMaxValue D hD F (proj ξ) ∂P = ∫ η, saaMaxValue D hD F η ∂Q
  rw [← hmap, integral_map hproj_meas.aemeasurable hasm]

/-- **Almost sure convergence of SAA**: under `Measure.infinitePi (fun _ : ℕ ↦ μ)`, if `F x` is
`μ`-integrable for every `x ∈ D`, then the `n`-sample SAA optimal value converges almost surely
to `max_{x ∈ D} ∫ F x ∂μ`. -/
theorem tendsto_ae_saaMaxSample [IsProbabilityMeasure μ] {D : Finset X} (hD : D.Nonempty)
    {F : X → Ξ → ℝ} (hint : ∀ x ∈ D, Integrable (F x) μ) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n ↦ saaMaxSample D hD F n ξ) atTop
        (𝓝 (D.sup' hD fun x ↦ ∫ y, F x y ∂μ)) := by
  classical
  have hsll : ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      ∀ x ∈ D, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, F x (ξ i)) atTop
        (𝓝 (∫ y, F x y ∂μ)) :=
    (ae_ball_iff D.countable_toSet).mpr fun x hx ↦
      TauCeti.Probability.strong_law_ae_infinitePi μ (hint x hx)
  filter_upwards [hsll] with ξ hξ
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hlim : ∀ x ∈ D,
      Tendsto (fun n ↦ ProbabilityTheory.saaIndexedObjective F (fun i : Fin n ↦ ξ i.1) x) atTop
        (𝓝 (∫ y, F x y ∂μ)) := fun x hx ↦ by
    have hsum : ∀ n : ℕ, ∑ i : Fin n, F x (ξ i.1) = ∑ i ∈ Finset.range n, F x (ξ i) :=
      fun n ↦ Fin.sum_univ_eq_sum_range (fun i ↦ F x (ξ i)) n
    have heq : (fun n : ℕ ↦ ProbabilityTheory.saaIndexedObjective F (fun i : Fin n ↦ ξ i.1) x) =
        (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, F x (ξ i)) := by
      ext n
      simp only [ProbabilityTheory.saaIndexedObjective_apply, Fintype.card_fin, hsum, smul_eq_mul]
    rw [heq]
    exact hξ x hx
  choose N hN using fun x hx ↦ Metric.tendsto_atTop.mp (hlim x hx) ε hε
  refine ⟨D.sup' hD (fun x ↦ if hx : x ∈ D then N x hx else 0), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, saaMaxSample, saaMaxValue_def]
  refine (abs_sup'_sub_sup'_le_sup'_abs hD _ _).trans_lt ?_
  rw [Finset.sup'_lt_iff]
  intro x hx
  have hle_sup : N x hx ≤ D.sup' hD (fun y ↦ if hy : y ∈ D then N y hy else 0) := by
    have h1 : N x hx = if h : x ∈ D then N x h else 0 := by simp [hx]
    rw [h1]
    exact Finset.le_sup' (fun y ↦ if hy : y ∈ D then N y hy else 0) hx
  simpa only [Real.dist_eq] using hN x hx n (hle_sup.trans hn)

/-- **Upward maximization bias of SAA**: for every positive sample size `n ≥ 1`,
`max_{x ∈ D} 𝔼[F(x, ·)] ≤ 𝔼[saaMaxSample D hD F n]`. -/
theorem le_integral_saaMaxSample [IsProbabilityMeasure μ] {D : Finset X} (hD : D.Nonempty)
    {F : X → Ξ → ℝ} (hint : ∀ x ∈ D, Integrable (F x) μ) {n : ℕ} (hn : 1 ≤ n) :
    D.sup' hD (fun x ↦ ∫ y, F x y ∂μ) ≤
      ∫ ξ, saaMaxSample D hD F n ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P := Measure.infinitePi fun _ : ℕ ↦ μ
  have hint_sup : Integrable (fun ξ ↦ saaMaxSample D hD F n ξ) P := by
    refine integrable_finset_sup' hD fun x hx ↦ ProbabilityTheory.integrable_saaIndexedObjective
      fun i ↦ ?_
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1
    exact (hmp.integrable_comp (hint x hx).1).2 (hint x hx)
  rw [Finset.sup'_le_iff]
  intro x hx
  have hint_i : ∀ i : Fin n, Integrable (fun ξ : ℕ → Ξ ↦ F x (ξ i.1)) P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1 |>.integrable_comp
      (hint x hx).1).2 (hint x hx)
  have hint_obj : Integrable
      (fun ξ ↦ ProbabilityTheory.saaIndexedObjective F (fun i : Fin n ↦ ξ i.1) x) P :=
    ProbabilityTheory.integrable_saaIndexedObjective hint_i
  have hmean : ∀ i : Fin n, ∫ ξ, F x (ξ i.1) ∂P = ∫ y, F x y ∂μ := fun i ↦ by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i.1).aemeasurable
      (by rw [hmp.map_eq]; exact (hint x hx).1)]
  have hexp : ∫ ξ, ProbabilityTheory.saaIndexedObjective F (fun i : Fin n ↦ ξ i.1) x ∂P =
      ∫ y, F x y ∂μ :=
    ProbabilityTheory.integral_saaIndexedObjective_eq (f := fun z ↦ ∫ y, F z y ∂μ) hint_i hmean
  rw [← hexp]
  exact integral_mono hint_obj hint_sup fun ξ ↦
    Finset.le_sup' (ProbabilityTheory.saaIndexedObjective F (fun i : Fin n ↦ ξ i.1)) hx

/-- **Monotonicity of SAA maximization bias in sample size**: for `1 ≤ n`,
`𝔼[saaMaxSample D hD F (n + 1)] ≤ 𝔼[saaMaxSample D hD F n]`. -/
theorem integral_saaMaxSample_succ_le [IsProbabilityMeasure μ] {D : Finset X} (hD : D.Nonempty)
    {F : X → Ξ → ℝ} (hint : ∀ x ∈ D, Integrable (F x) μ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ξ, saaMaxSample D hD F (n + 1) ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ) ≤
      ∫ ξ, saaMaxSample D hD F n ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ μ
  let g : Fin (n + 1) → Fin n → ℕ := fun j i ↦ (j.succAbove i).1
  have hg_inj : ∀ j : Fin (n + 1), Function.Injective (g j) := fun j _ _ h ↦
    Fin.succAbove_right_injective (Fin.ext h)
  have hpt : ∀ ξ : ℕ → Ξ, saaMaxSample D hD F (n + 1) ξ ≤
      ((n + 1 : ℝ))⁻¹ * ∑ j : Fin (n + 1), saaMaxValue D hD F (fun i : Fin n ↦ ξ (g j i)) := by
    intro ξ
    rw [saaMaxSample, saaMaxValue_def, Finset.sup'_le_iff]
    intro x hx
    have hleave : ProbabilityTheory.saaIndexedObjective F (fun k : Fin (n + 1) ↦ ξ k.1) x =
        ((n + 1 : ℝ))⁻¹ * ∑ j : Fin (n + 1),
          ProbabilityTheory.saaIndexedObjective F (fun i : Fin n ↦ ξ (g j i)) x := by
      simp only [ProbabilityTheory.saaIndexedObjective_apply, Fintype.card_fin, Nat.cast_add,
        Nat.cast_one]
      have hterm : ∀ j : Fin (n + 1),
          ∑ i : Fin n, F x (ξ (g j i)) =
            (∑ k : Fin (n + 1), F x (ξ k.1)) - F x (ξ j.1) := fun j ↦ by
        have h := Fin.sum_univ_succAbove (fun k : Fin (n + 1) ↦ F x (ξ k.1)) j
        dsimp [g]
        linarith
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_ne]
      ring
    rw [hleave]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ Finset.le_sup' _ hx)
      (by positivity)
  have hint_lhs : Integrable (fun ξ ↦ saaMaxSample D hD F (n + 1) ξ) P := by
    refine integrable_finset_sup' hD fun x hx ↦ ProbabilityTheory.integrable_saaIndexedObjective
      fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1 |>.integrable_comp
        (hint x hx).1).2 (hint x hx)
  have hint_loo : ∀ j : Fin (n + 1),
      Integrable (fun ξ ↦ saaMaxValue D hD F (fun i : Fin n ↦ ξ (g j i))) P := fun j ↦ by
    refine integrable_finset_sup' hD fun x hx ↦ ProbabilityTheory.integrable_saaIndexedObjective
      fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) (g j i) |>.integrable_comp
        (hint x hx).1).2 (hint x hx)
  have hint_rhs : Integrable (fun ξ ↦ ((n + 1 : ℝ))⁻¹ *
      ∑ j : Fin (n + 1), saaMaxValue D hD F (fun i : Fin n ↦ ξ (g j i))) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_loo j).const_mul _
  have heq_int : ∀ j : Fin (n + 1),
      ∫ ξ, saaMaxValue D hD F (fun i : Fin n ↦ ξ (g j i)) ∂P =
        ∫ ξ, saaMaxSample D hD F n ξ ∂P := fun j ↦ by
    rw [integral_saaMaxValue_comp_inj μ D hD F hint (g j) (hg_inj j),
      ← integral_saaMaxValue_comp_inj μ D hD F hint Fin.val Fin.val_injective]
    rfl
  calc
    ∫ ξ, saaMaxSample D hD F (n + 1) ξ ∂P
      ≤ ∫ ξ, ((n + 1 : ℝ))⁻¹ *
          ∑ j : Fin (n + 1), saaMaxValue D hD F (fun i : Fin n ↦ ξ (g j i)) ∂P :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ((n + 1 : ℝ))⁻¹ * ∑ j : Fin (n + 1),
          ∫ ξ, saaMaxValue D hD F (fun i : Fin n ↦ ξ (g j i)) ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_loo j]
    _ = ((n + 1 : ℝ))⁻¹ * ∑ _j : Fin (n + 1), ∫ ξ, saaMaxSample D hD F n ξ ∂P := by
        simp_rw [heq_int]
    _ = ∫ ξ, saaMaxSample D hD F n ξ ∂P := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        push_cast
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn1]

end SAAAsymptotics

end GeneralSAAMax

section DetectorSAA

variable {V Ω : Type*}

/-- `0/1` indicator payoff for successful detection by set `S` up to time `t₀`. -/
noncomputable def detPayoff [DecidableEq V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) (t₀ : ℕ) (S : Finset V) (ω : Ω) : ℝ :=
  by classical exact if firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ) then 1 else 0

/-- Expectation of `detPayoff` under `μ` equals `mptFnObj`. -/
theorem integral_detPayoff_eq_mptFnObj [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) (t₀ : ℕ) (S : Finset V) :
    ∫ ω, detPayoff infected virtDetect t₀ S ω ∂μ = mptFnObj infected virtDetect μ t₀ S := by
  classical
  have hmeas := measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S t₀
  have hind : detPayoff infected virtDetect t₀ S =
      {ω | firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ)}.indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [detPayoff, Set.indicator]
  rw [hind]
  change ∫ ω, {ω | firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ)}.indicator
      (1 : Ω → ℝ) ω ∂μ = _
  rw [integral_indicator_one hmeas, mptFnObj_def]

/-- `detPayoff` is integrable with respect to any finite measure `μ`. -/
theorem integrable_detPayoff [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsFiniteMeasure μ] (t₀ : ℕ) (S : Finset V) :
    Integrable (detPayoff infected virtDetect t₀ S) μ := by
  classical
  have hmeas := measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S t₀
  have hsm : StronglyMeasurable (detPayoff infected virtDetect t₀ S) :=
    StronglyMeasurable.ite hmeas stronglyMeasurable_const stronglyMeasurable_const
  refine (integrable_const (1 : ℝ)).mono' hsm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp [detPayoff]
  split_ifs <;> norm_num

/-- On `1 ≤ n` samples, `saaMaxSample` for `detPayoff` equals the optimal value of the SAA MIP
(and binary IP) reformulation with uniform weights `(n : ℝ)⁻¹`. -/
theorem saaMaxSample_detPayoff_eq_saaMIP [Fintype V] [DecidableEq V]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (t₀ k : ℕ) (hk : k ≤ Fintype.card V) (n : ℕ) (ξ : ℕ → Ω) :
    saaMaxSample ((Finset.univ : Finset V).powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa using hk))
        (detPayoff infected virtDetect t₀) n ξ =
      sSup {v : ℝ | ∃ (x : V → ℝ) (u : Fin n → ℝ),
        IsMIPDetFeasible (fun l : Fin n ↦ virtuallyDetectedBy infected virtDetect t₀ (ξ l.1))
          k x u ∧ ipDetObjective (fun _ : Fin n ↦ (n : ℝ)⁻¹) u = v} := by
  classical
  let φ : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  let P_fn : Fin n → Finset V := fun l ↦ virtuallyDetectedBy infected virtDetect t₀ (ξ l.1)
  have hφ : ∀ l, 0 ≤ φ l := fun _ ↦ by positivity
  have hobj_eq : ∀ S : Finset V,
      ProbabilityTheory.saaIndexedObjective (detPayoff infected virtDetect t₀)
        (fun l : Fin n ↦ ξ l.1) S = discreteDetProb φ P_fn S := fun S ↦ by
    rw [ProbabilityTheory.saaIndexedObjective_apply, discreteDetProb, Fintype.card_fin,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [detPayoff, P_fn, firstDetectionTime_le_iff_inter_nonempty]
    split_ifs <;> simp [φ]
  rw [(mip_eq_maxDetProb hφ P_fn hk).csSup_eq, saaMaxSample, saaMaxValue_def, maxDetProb]
  exact Finset.sup'_congr _ rfl fun S _ ↦ hobj_eq S

/-- Almost sure convergence of the SAA optimal value for MPT-FN to `mptFnOptVal`. -/
theorem tendsto_ae_saaMptFn [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t₀ k : ℕ) (hk : k ≤ Fintype.card V) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n ↦ saaMaxSample ((Finset.univ : Finset V).powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa using hk))
        (detPayoff infected virtDetect t₀) n ξ) atTop
        (𝓝 (mptFnOptVal infected virtDetect μ t₀ k hk)) := by
  have hD : ((Finset.univ : Finset V).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  have hconv := tendsto_ae_saaMaxSample μ hD
    fun S _ ↦ integrable_detPayoff infected virtDetect hInf hDet μ t₀ S
  have hsup : ((Finset.univ : Finset V).powersetCard k).sup' hD
      (fun S ↦ ∫ ω, detPayoff infected virtDetect t₀ S ω ∂μ) =
      mptFnOptVal infected virtDetect μ t₀ k hk := by
    rw [mptFnOptVal_def]
    exact Finset.sup'_congr _ rfl fun S _ ↦
      integral_detPayoff_eq_mptFnObj infected virtDetect hInf hDet μ t₀ S
  simpa only [hsup] using hconv

/-- Upward bias of the MPT-FN SAA estimator for every sample size `n ≥ 1`. -/
theorem mptFnOptVal_le_integral_saaMptFn [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t₀ k : ℕ) (hk : k ≤ Fintype.card V)
    {n : ℕ} (hn : 1 ≤ n) :
    mptFnOptVal infected virtDetect μ t₀ k hk ≤
      ∫ ξ, saaMaxSample ((Finset.univ : Finset V).powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa using hk))
        (detPayoff infected virtDetect t₀) n ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hD : ((Finset.univ : Finset V).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  have hle := le_integral_saaMaxSample μ hD
    (fun S _ ↦ integrable_detPayoff infected virtDetect hInf hDet μ t₀ S) hn
  have hsup : ((Finset.univ : Finset V).powersetCard k).sup' hD
      (fun S ↦ ∫ ω, detPayoff infected virtDetect t₀ S ω ∂μ) =
      mptFnOptVal infected virtDetect μ t₀ k hk := by
    rw [mptFnOptVal_def]
    exact Finset.sup'_congr _ rfl fun S _ ↦
      integral_detPayoff_eq_mptFnObj infected virtDetect hInf hDet μ t₀ S
  simpa only [hsup] using hle

/-- Monotonicity in sample size of the MPT-FN SAA upward bias for `1 ≤ n`. -/
theorem integral_saaMptFn_succ_le [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t₀ k : ℕ) (hk : k ≤ Fintype.card V)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ξ, saaMaxSample ((Finset.univ : Finset V).powersetCard k)
      (Finset.powersetCard_nonempty.mpr (by simpa using hk))
      (detPayoff infected virtDetect t₀) (n + 1) ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ) ≤
    ∫ ξ, saaMaxSample ((Finset.univ : Finset V).powersetCard k)
      (Finset.powersetCard_nonempty.mpr (by simpa using hk))
      (detPayoff infected virtDetect t₀) n ξ ∂(Measure.infinitePi fun _ : ℕ ↦ μ) :=
  integral_saaMaxSample_succ_le μ (Finset.powersetCard_nonempty.mpr (by simpa using hk))
    (fun S _ ↦ integrable_detPayoff infected virtDetect hInf hDet μ t₀ S) hn

end DetectorSAA

end SampleAverageApproximation

/-! ### 6. Main theorems: submodularity of MPT/MPT-FN and supermodularity of MET/MET-FN -/

section MainTheorems

variable {V Ω : Type*}

/-- **Submodularity and polymatroid rank property of MPT-FN**: for any measurable infection and
virtual-detection process on a finite probability measure space, `mptFnObj` is normalized
(`f ∅ = 0`), monotone, and submodular (`TauCeti.IsSubmodular`). -/
theorem isPolymatroidFn_mptFnObj [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsFiniteMeasure μ] (t₀ : ℕ) :
    IsPolymatroidFn (mptFnObj infected virtDetect μ t₀) := by
  refine ⟨mptFnObj_empty infected virtDetect μ t₀,
    mptFnObj_mono infected virtDetect μ t₀, ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro S₁ S₂
  let E : V → Set Ω := fun j ↦ {ω | ∃ t ≤ t₀, detectedAt infected virtDetect ω t j}
  have hE : ∀ j, MeasurableSet (E j) := fun j ↦ by
    have heq : E j = ⋃ t ∈ Finset.range (t₀ + 1),
        ({ω | j ∈ infected ω t} ∩ {ω | virtDetect ω t j = true}) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, detectedAt_iff, Set.mem_iUnion, Finset.mem_range,
        Nat.lt_succ_iff, Set.mem_inter_iff, exists_prop]
    rw [heq]
    exact Finset.measurableSet_biUnion (Finset.range (t₀ + 1)) fun t _ ↦
      (hInf t j).inter (hDet t j)
  let U : Finset V → Set Ω := fun S ↦ ⋃ j ∈ S, E j
  have hU_meas : ∀ S, MeasurableSet (U S) := fun S ↦
    Finset.measurableSet_biUnion S fun j _ ↦ hE j
  have h_union : U (S₁ ∪ S₂) = U S₁ ∪ U S₂ := by
    ext ω
    simp only [U, Set.mem_iUnion, Finset.mem_union, Set.mem_union, exists_prop]
    exact ⟨fun ⟨j, hj, h⟩ ↦ hj.elim (fun h1 ↦ Or.inl ⟨j, h1, h⟩) (fun h2 ↦ Or.inr ⟨j, h2, h⟩),
      fun h ↦ h.elim (fun ⟨j, h1, hj⟩ ↦ ⟨j, Or.inl h1, hj⟩)
        fun ⟨j, h2, hj⟩ ↦ ⟨j, Or.inr h2, hj⟩⟩
  have h_inter : U (S₁ ∩ S₂) ⊆ U S₁ ∩ U S₂ := by
    intro ω hω
    simp only [U, Set.mem_iUnion, Finset.mem_inter] at hω
    obtain ⟨j, ⟨hj1, hj2⟩, hjE⟩ := hω
    exact ⟨Set.mem_biUnion hj1 hjE, Set.mem_biUnion hj2 hjE⟩
  simp only [mptFnObj_eq_measureReal_biUnion]
  change μ.real (U (S₁ ∪ S₂)) + μ.real (U (S₁ ∩ S₂)) ≤ μ.real (U S₁) + μ.real (U S₂)
  rw [h_union,
    ← measureReal_union_add_inter (hU_meas S₂) (measure_ne_top μ _) (measure_ne_top μ _)]
  exact add_le_add_right (measureReal_mono h_inter (measure_ne_top μ _)) (μ.real (U S₁ ∪ U S₂))

/-- **Submodularity of MPT-FN** (`TauCeti.IsSubmodular`). -/
theorem isSubmodular_mptFnObj [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsFiniteMeasure μ] (t₀ : ℕ) :
    TauCeti.IsSubmodular (mptFnObj infected virtDetect μ t₀) :=
  (isPolymatroidFn_mptFnObj infected virtDetect hInf hDet μ t₀).submodular

/-- **Submodularity of MPT** (`r = 0` reliable-detector specialization). -/
theorem isSubmodular_mptObj [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (μ : Measure Ω) [IsFiniteMeasure μ] (t₀ : ℕ) :
    TauCeti.IsSubmodular (mptObj infected μ t₀) :=
  isSubmodular_mptFnObj infected (fun _ _ _ ↦ true) hInf
    (fun _ _ ↦ by simp) μ t₀

/-- Discrete-distribution version of MPT/MPT-FN submodularity for `discreteDetProb`. -/
theorem isSubmodular_discreteDetProb [DecidableEq V] [Fintype Ω] {φ : Ω → ℝ}
    (hφ : ProbabilityTheory.IsProbDist φ) (P : Ω → Finset V) :
    TauCeti.IsSubmodular (discreteDetProb φ P) := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  have hsub := isSubmodular_mptFnObj (fun ω _ ↦ P ω) (fun _ _ _ ↦ true)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hφ.toPMF.toMeasure 0
  have heq : discreteDetProb φ P =
      mptFnObj (fun ω _ ↦ P ω) (fun _ _ _ ↦ true) hφ.toPMF.toMeasure 0 := by
    ext S
    rw [mptFnObj_def]
    have hev :
        {ω : Ω | firstDetectionTime (fun ω _ ↦ P ω) (fun _ _ _ ↦ true) S ω ≤
            ((0 : ℕ) : WithTop ℕ)} =
          {ω : Ω | (S ∩ P ω).Nonempty} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, firstDetectionTime_le_iff]
      simp [Finset.Nonempty, Finset.mem_inter]
    rw [hev, measureReal_def, PMF.toMeasure_apply hφ.toPMF trivial, tsum_fintype,
      ENNReal.toReal_sum (fun ω _ ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs
        · exact hφ.toPMF.apply_ne_top ω
        · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · simp [hφ.toPMF_apply, ENNReal.toReal_ofReal (hφ.nonneg ω)]
    · rfl
  rwa [heq]

/-- **MPT-FN submodularity for TN11C** on a connected nontrivial finite graph `G`. -/
theorem isSubmodular_tn11c_mptFn [Fintype V] [DecidableEq V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected)
    {w : V → ℝ} (hw : ProbabilityTheory.IsProbDist w)
    (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) (t₀ : ℕ) :
    IsPolymatroidFn (mptFnObj tn11cInfected tn11cVirtDetect
      (tn11cJointLaw G (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v) hw r hr) t₀) :=
  isPolymatroidFn_mptFnObj tn11cInfected tn11cVirtDetect measurableSet_tn11cInfected
    measurableSet_tn11cVirtDetect _ t₀

/-- **MPT-FN submodularity for RA1PC** on a connected nontrivial finite graph `G`. -/
theorem isSubmodular_ra1pc_mptFn [Finite V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₀ : PMF (Finset V))
    (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) (t₀ : ℕ) :
    IsPolymatroidFn (mptFnObj setProcessInfected setProcessVirtDetect
      (ra1pcJointLaw G (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v) p hp0 hp1 ν₀ r hr)
      t₀) :=
  isPolymatroidFn_mptFnObj setProcessInfected setProcessVirtDetect measurableSet_setProcessInfected
    measurableSet_setProcessVirtDetect _ t₀

/-- **MPT-FN submodularity for RAEPC** on a finite graph `G`. -/
theorem isSubmodular_raepc_mptFn [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₀ : PMF (Finset V))
    (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) (t₀ : ℕ) :
    IsPolymatroidFn (mptFnObj setProcessInfected setProcessVirtDetect
      (raepcJointLaw G p hp0 hp1 ν₀ r hr) t₀) :=
  isPolymatroidFn_mptFnObj setProcessInfected setProcessVirtDetect measurableSet_setProcessInfected
    measurableSet_setProcessVirtDetect _ t₀

/-- **Extended `ℝ≥0∞` supermodularity of MET-FN**: unconditionally across all subsets
`S₁, S₂ : Finset V` (including `∅`, where `metFnExtObj ∅ = ⊤`),
`metFnExtObj S₁ + metFnExtObj S₂ ≤ metFnExtObj (S₁ ∪ S₂) + metFnExtObj (S₁ ∩ S₂)`. -/
theorem isSupermodular_metFnExtObj [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S₁ S₂ : Finset V) :
    metFnExtObj infected virtDetect μ S₁ + metFnExtObj infected virtDetect μ S₂ ≤
      metFnExtObj infected virtDetect μ (S₁ ∪ S₂) +
        metFnExtObj infected virtDetect μ (S₁ ∩ S₂) := by
  rw [metFnExtObj_eq_tsum infected virtDetect hInf hDet μ S₁,
    metFnExtObj_eq_tsum infected virtDetect hInf hDet μ S₂,
    metFnExtObj_eq_tsum infected virtDetect hInf hDet μ (S₁ ∪ S₂),
    metFnExtObj_eq_tsum infected virtDetect hInf hDet μ (S₁ ∩ S₂),
    ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun k ↦ ?_
  let A : Finset V → Set Ω :=
    fun S ↦ {ω | firstDetectionTime infected virtDetect S ω ≤ (k : WithTop ℕ)}
  let B : Finset V → Set Ω :=
    fun S ↦ {ω | (k : WithTop ℕ) < firstDetectionTime infected virtDetect S ω}
  have hA_meas : ∀ S, MeasurableSet (A S) := fun S ↦
    measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S k
  have hB_eq : ∀ S, B S = (A S)ᶜ := fun S ↦ by
    ext ω
    simp [A, B, not_le]
  have hsum_one : ∀ S, μ (A S) + μ (B S) = 1 := fun S ↦ by
    rw [hB_eq S, measure_add_measure_compl (hA_meas S), measure_univ]
  have hA_union : A (S₁ ∪ S₂) = A S₁ ∪ A S₂ := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_union, firstDetectionTime_le_iff,
      successfulDetectionAt_iff, Finset.mem_union]
    exact ⟨fun ⟨t, ht, j, hj, hdet⟩ ↦ hj.elim (fun h1 ↦ Or.inl ⟨t, ht, j, h1, hdet⟩)
        (fun h2 ↦ Or.inr ⟨t, ht, j, h2, hdet⟩),
      fun h ↦ h.elim (fun ⟨t, ht, j, h1, hdet⟩ ↦ ⟨t, ht, j, Or.inl h1, hdet⟩)
        fun ⟨t, ht, j, h2, hdet⟩ ↦ ⟨t, ht, j, Or.inr h2, hdet⟩⟩
  have hA_inter : A (S₁ ∩ S₂) ⊆ A S₁ ∩ A S₂ := by
    intro ω hω
    rw [Set.mem_inter_iff]
    simp only [A, Set.mem_ofPred_eq, firstDetectionTime_le_iff, successfulDetectionAt_iff,
      Finset.mem_inter] at hω ⊢
    obtain ⟨t, ht, j, ⟨h1, h2⟩, hdet⟩ := hω
    exact ⟨⟨t, ht, j, h1, hdet⟩, ⟨t, ht, j, h2, hdet⟩⟩
  have hF_sub : μ (A (S₁ ∪ S₂)) + μ (A (S₁ ∩ S₂)) ≤ μ (A S₁) + μ (A S₂) := by
    rw [hA_union, ← measure_union_add_inter (A S₁) (hA_meas S₂)]
    exact add_le_add le_rfl (measure_mono hA_inter)
  have hfin_F : μ (A (S₁ ∪ S₂)) + μ (A (S₁ ∩ S₂)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩
  refine ENNReal.le_of_add_le_add_right hfin_F ?_
  calc
    (μ (B S₁) + μ (B S₂)) + (μ (A (S₁ ∪ S₂)) + μ (A (S₁ ∩ S₂)))
      ≤ (μ (B S₁) + μ (B S₂)) + (μ (A S₁) + μ (A S₂)) :=
        add_le_add le_rfl hF_sub
    _ = (μ (A S₁) + μ (B S₁)) + (μ (A S₂) + μ (B S₂)) := by ac_rfl
    _ = (μ (A (S₁ ∪ S₂)) + μ (B (S₁ ∪ S₂))) + (μ (A (S₁ ∩ S₂)) + μ (B (S₁ ∩ S₂))) := by
        simp [hsum_one]
    _ = (μ (B (S₁ ∪ S₂)) + μ (B (S₁ ∩ S₂))) + (μ (A (S₁ ∪ S₂)) + μ (A (S₁ ∩ S₂))) := by ac_rfl

/-- **Diminishing-returns supermodularity of MET-FN** (Theorem 4 on nonempty sets):
whenever `metFnExtObj ... S < ⊤` for all nonempty `S`, for every nonempty `S₁ ⊆ S₂` and `j ∉ S₂`,
`metFnObj (insert j S₁) - metFnObj S₁ ≤ metFnObj (insert j S₂) - metFnObj S₂`. -/
theorem metFnObj_diminishing_returns [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfin : ∀ S : Finset V, S.Nonempty → metFnExtObj infected virtDetect μ S ≠ ⊤)
    {S₁ S₂ : Finset V} (hne : S₁.Nonempty) (hS : S₁ ⊆ S₂) {j : V} (hj : j ∉ S₂) :
    metFnObj infected virtDetect μ (insert j S₁) - metFnObj infected virtDetect μ S₁ ≤
      metFnObj infected virtDetect μ (insert j S₂) - metFnObj infected virtDetect μ S₂ := by
  have hS₂_ne : S₂.Nonempty := hne.mono hS
  have hU : insert j S₁ ∪ S₂ = insert j S₂ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hx.elim Or.inl fun h1 ↦ Or.inr (hS h1)) Or.inr,
      fun h ↦ h.elim (fun hx ↦ Or.inl (Or.inl hx)) Or.inr⟩
  have hI : insert j S₁ ∩ S₂ = S₁ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hx2⟩ ↦ hx.elim (fun hxj ↦ absurd (hxj ▸ hx2) hj) id,
      fun hx1 ↦ ⟨Or.inr hx1, hS hx1⟩⟩
  have hle := isSupermodular_metFnExtObj infected virtDetect hInf hDet μ (insert j S₁) S₂
  rw [hU, hI] at hle
  have h1 := (metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet
    (hfin _ (Finset.insert_nonempty j S₁))).2.2
  have h2 := (metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet (hfin _ hS₂_ne)).2.2
  have h3 := (metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet
    (hfin _ (Finset.insert_nonempty j S₂))).2.2
  have h4 := (metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet (hfin _ hne)).2.2
  rw [h1, h2, h3, h4]
  have hleR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hfin _ (Finset.insert_nonempty j S₂), hfin _ hne⟩) hle
  rw [ENNReal.toReal_add (hfin _ (Finset.insert_nonempty j S₁)) (hfin _ hS₂_ne),
    ENNReal.toReal_add (hfin _ (Finset.insert_nonempty j S₂)) (hfin _ hne)] at hleR
  linarith

/-- **Lattice supermodularity of MET-FN** on pairs with nonempty intersection
`(S₁ ∩ S₂).Nonempty`. -/
theorem metFnObj_lattice_supermodular_of_inter_nonempty [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfin : ∀ S : Finset V, S.Nonempty → metFnExtObj infected virtDetect μ S ≠ ⊤)
    {S₁ S₂ : Finset V} (hinter : (S₁ ∩ S₂).Nonempty) :
    metFnObj infected virtDetect μ S₁ + metFnObj infected virtDetect μ S₂ ≤
      metFnObj infected virtDetect μ (S₁ ∪ S₂) + metFnObj infected virtDetect μ (S₁ ∩ S₂) := by
  have hS₁ : S₁.Nonempty := hinter.mono Finset.inter_subset_left
  have hS₂ : S₂.Nonempty := hinter.mono Finset.inter_subset_right
  have hU : (S₁ ∪ S₂).Nonempty := hS₁.mono Finset.subset_union_left
  have hle := isSupermodular_metFnExtObj infected virtDetect hInf hDet μ S₁ S₂
  have hleR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _ hU, hfin _ hinter⟩) hle
  rw [ENNReal.toReal_add (hfin _ hS₁) (hfin _ hS₂),
    ENNReal.toReal_add (hfin _ hU) (hfin _ hinter)] at hleR
  have h1 := (metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet (hfin S₁ hS₁)).2.2
  have h2 := (metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet (hfin S₂ hS₂)).2.2
  have h3 := (metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet (hfin (S₁ ∪ S₂) hU)).2.2
  have h4 := (metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet
    (hfin (S₁ ∩ S₂) hinter)).2.2
  rw [h1, h2, h3, h4]
  exact hleR

/-- **Diminishing-returns supermodularity of MET** (`r = 0` reliable specialization). -/
theorem metObj_diminishing_returns [DecidableEq V] [MeasurableSpace Ω]
    (infected : Ω → ℕ → Finset V)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfin : ∀ S : Finset V, S.Nonempty →
      metFnExtObj infected (fun _ _ _ ↦ true) μ S ≠ ⊤)
    {S₁ S₂ : Finset V} (hne : S₁.Nonempty) (hS : S₁ ⊆ S₂) {j : V} (hj : j ∉ S₂) :
    metObj infected μ (insert j S₁) - metObj infected μ S₁ ≤
      metObj infected μ (insert j S₂) - metObj infected μ S₂ :=
  metFnObj_diminishing_returns infected (fun _ _ _ ↦ true) hInf
    (fun _ _ ↦ by simp) μ hfin hne hS hj

end MainTheorems

/-! ### 7. Non-vacuity witness on the 5-vertex wheel network -/

section WheelWitness

private lemma wheelGraph_four_two_step_adj (x y : Option (Fin 4)) :
    ∃ z : Option (Fin 4), (SimpleGraph.wheelGraph 4).Adj x z ∧
      (SimpleGraph.wheelGraph 4).Adj z y := by
  cases x with
  | none =>
    cases y with
    | none => exact ⟨some 0, by simp, by simp⟩
    | some j => exact ⟨some (j + 1), by simp, by simp [SimpleGraph.cycleGraph_adj']⟩
  | some i =>
    cases y with
    | none => exact ⟨some (i + 1), by simp [SimpleGraph.cycleGraph_adj'], by simp⟩
    | some j => exact ⟨none, by simp, by simp⟩

private lemma wheelGraph_four_srw_two_step_ge
    (mOpt : MeasurableSpace (Option (Fin 4)))
    (msOpt : @MeasurableSingletonClass (Option (Fin 4)) mOpt)
    (hdeg : ∀ v : Option (Fin 4), 0 < (SimpleGraph.wheelGraph 4).degree v)
    (x y : Option (Fin 4)) :
    let _ := mOpt
    let _ := msOpt
    ((1 : ℝ≥0∞) / 16) ≤
      TauCeti.Probability.markovChainLaw (Measure.dirac x)
        ((SimpleGraph.wheelGraph 4).srwKernel hdeg) {path | path 2 = y} := by
  intro _ _
  obtain ⟨z, hxz, hzy⟩ := wheelGraph_four_two_step_adj x y
  let w : Fin 3 → Option (Fin 4) := ![x, z, y]
  have hw0 : w 0 = x := rfl
  have hw1 : w 1 = z := rfl
  have hw2 : w 2 = y := rfl
  have hsub : (fun path : ℕ → Option (Fin 4) ↦ fun i : Fin 3 ↦ path i.1) ⁻¹' {w} ⊆
      {path | path 2 = y} := by
    intro path hp
    have h2 := congrFun (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hp)) 2
    simpa [hw2] using h2
  have hmeas_pre : Measurable fun path : ℕ → Option (Fin 4) ↦ fun i : Fin 3 ↦ path i.1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hpath := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
    (Measure.dirac x) ((SimpleGraph.wheelGraph 4).srwKernel hdeg) 2 w
  rw [Measure.map_apply hmeas_pre (measurableSet_singleton w)] at hpath
  have hprod : Measure.dirac x {w 0} *
      ∏ i : Fin 2, (SimpleGraph.wheelGraph 4).srwKernel hdeg (w i.castSucc) {w i.succ} =
      (SimpleGraph.wheelGraph 4).srwKernel hdeg x {z} *
        (SimpleGraph.wheelGraph 4).srwKernel hdeg z {y} := by
    rw [Fin.prod_univ_two]
    simp [hw0, hw1, hw2]
  have hdeg_le : ∀ v : Option (Fin 4), ((SimpleGraph.wheelGraph 4).degree v : ℝ≥0∞) ≤ 4 := by
    intro v
    have hlt := (SimpleGraph.wheelGraph 4).degree_lt_card_verts v
    have hcard : Fintype.card (Option (Fin 4)) = 5 := by decide
    exact_mod_cast (Nat.lt_succ_iff.mp (hlt.trans_eq hcard))
  have hstep1 : ((1 : ℝ≥0∞) / 4) ≤ (SimpleGraph.wheelGraph 4).srwKernel hdeg x {z} := by
    rw [SimpleGraph.srwKernel_apply_singleton_of_adj _ hdeg hxz, one_div]
    exact ENNReal.inv_le_inv.mpr (hdeg_le x)
  have hstep2 : ((1 : ℝ≥0∞) / 4) ≤ (SimpleGraph.wheelGraph 4).srwKernel hdeg z {y} := by
    rw [SimpleGraph.srwKernel_apply_singleton_of_adj _ hdeg hzy, one_div]
    exact ENNReal.inv_le_inv.mpr (hdeg_le z)
  have hmul : ((1 : ℝ≥0∞) / 16) ≤ 4⁻¹ * 4⁻¹ := by
    rw [one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  simp only [one_div] at hstep1 hstep2
  exact hmul.trans ((mul_le_mul' hstep1 hstep2).trans
    (hprod.symm.trans_le (hpath.symm.trans_le (measure_mono hsub))))

private lemma wheelGraph_four_metFnExt_ne_top
    (mOpt : MeasurableSpace (Option (Fin 4)))
    (msOpt : @MeasurableSingletonClass (Option (Fin 4)) mOpt)
    {w : Option (Fin 4) → ℝ} (hw : ProbabilityTheory.IsProbDist w)
    (r : Option (Fin 4) → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1)
    {S : Finset (Option (Fin 4))} (hne : S.Nonempty) :
    let _ := mOpt
    let _ := msOpt
    metFnExtObj tn11cInfected tn11cVirtDetect
      (tn11cJointLaw (SimpleGraph.wheelGraph 4)
        (fun v ↦ (SimpleGraph.connected_wheelGraph 4).preconnected.degree_pos_of_nontrivial v)
        hw r hr) S ≠ ⊤ := by
  intro _ _
  classical
  let hdeg := fun v ↦
    (SimpleGraph.connected_wheelGraph 4).preconnected.degree_pos_of_nontrivial v
  let μ := tn11cJointLaw (SimpleGraph.wheelGraph 4) hdeg hw r hr
  let P_path := tn11cPathLaw (SimpleGraph.wheelGraph 4) hdeg hw
  let P_coin := visitCoinLaw r hr
  obtain ⟨s₀, hs₀⟩ := hne
  let q : ℝ := max (r s₀) (1 / 2)
  have hq_pos : 0 < q := by linarith [le_max_right (r s₀) (1 / 2)]
  have hq_lt : q < 1 := max_lt (hr s₀).2 (by norm_num)
  have hr_le_q : r s₀ ≤ q := le_max_left _ _
  let u : ℝ := Real.log q
  have hu_exp : Real.exp u = q := Real.exp_log hq_pos
  let g : (ℕ → Option (Fin 4)) → ℝ := fun path ↦ if path 2 = s₀ then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite ((measurableSet_singleton s₀).preimage (measurable_pi_apply 2))
      measurable_const measurable_const
  have hg_mem : ∀ path, g path ∈ Set.Icc (0 : ℝ) 1 := fun path ↦ by
    dsimp [g]; split_ifs <;> norm_num
  have hg_dep : ∀ path₁ path₂ : ℕ → Option (Fin 4),
      (∀ i ≤ 2, path₁ i = path₂ i) → g path₁ = g path₂ := fun path₁ path₂ h ↦ by
    simp [g, h 2 (le_rfl)]
  let C : ℝ := 1 - (1 - q) / 16
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    linarith [hq_pos]
  have hC1 : C < 1 := by
    dsimp only [C]
    linarith [hq_lt]
  have hstep : ∀ x : Option (Fin 4),
      ∫ path, Real.exp (u * g path) ∂TauCeti.Probability.markovChainLaw (Measure.dirac x)
        ((SimpleGraph.wheelGraph 4).srwKernel hdeg) ≤ C := fun x ↦ by
    let Px := TauCeti.Probability.markovChainLaw (Measure.dirac x)
      ((SimpleGraph.wheelGraph 4).srwKernel hdeg)
    let E : Set (ℕ → Option (Fin 4)) := {path | path 2 = s₀}
    have hE : MeasurableSet E := (measurableSet_singleton s₀).preimage (measurable_pi_apply 2)
    have hfun : (fun path ↦ Real.exp (u * g path)) =
        fun path ↦ q * E.indicator (fun _ ↦ (1 : ℝ)) path +
          1 * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) path := by
      ext path
      by_cases hp : path ∈ E
      · have hp2 : path 2 = s₀ := hp
        simp [g, hp2, hp, hu_exp]
      · have hp2 : path 2 ≠ s₀ := hp
        simp [g, hp2, hp]
    rw [hfun, integral_add
      (((integrable_const (1 : ℝ)).indicator hE).const_mul q)
      (((integrable_const (1 : ℝ)).indicator hE.compl).const_mul 1),
      integral_const_mul, integral_const_mul,
      integral_indicator hE, integral_indicator hE.compl,
      setIntegral_const, setIntegral_const, smul_eq_mul, mul_one,
      smul_eq_mul, mul_one, measureReal_compl hE, probReal_univ]
    have hp_ge : (1 : ℝ) / 16 ≤ Px.real E := by
      have h16 := wheelGraph_four_srw_two_step_ge mOpt msOpt hdeg x s₀
      have h16' := ENNReal.toReal_mono (measure_ne_top Px E) h16
      simpa [measureReal_def] using h16'
    dsimp only [C]
    nlinarith [hq_lt]
  have hblock : ∀ k : ℕ,
      μ {ω | ((3 * k : ℕ) : WithTop ℕ) <
          firstDetectionTime tn11cInfected tn11cVirtDetect S ω} ≤ ENNReal.ofReal (C ^ k) := by
    intro k
    let B : Set ((ℕ → Option (Fin 4)) × (ℕ × Option (Fin 4) → Bool)) :=
      {ω | ((3 * k : ℕ) : WithTop ℕ) < firstDetectionTime tn11cInfected tn11cVirtDetect S ω}
    have hB : MeasurableSet B :=
      measurableSet_lt_firstDetectionTime tn11cInfected tn11cVirtDetect
        measurableSet_tn11cInfected measurableSet_tn11cVirtDetect S (3 * k)
    rw [show μ B = ∫⁻ path, P_coin (Prod.mk path ⁻¹' B) ∂P_path from
      Measure.prod_apply hB]
    have hbound_fiber : ∀ path : ℕ → Option (Fin 4),
        P_coin (Prod.mk path ⁻¹' B) ≤ ENNReal.ofReal
          (Real.exp (u * ∑ r_i ∈ Finset.range k,
            g ((TauCeti.Probability.shift (Option (Fin 4)))^[0 + r_i * 3] path))) := fun path ↦ by
      let K := (Finset.range k).filter fun i ↦ path (3 * i + 2) = s₀
      let I_q : Finset (ℕ × Option (Fin 4)) := K.image fun i ↦ (3 * i + 2, s₀)
      have hinj : Set.InjOn (fun i : ℕ ↦ (3 * i + 2, s₀)) (K : Set ℕ) := fun i _ j _ hij ↦ by
        have := (Prod.mk.inj hij).1
        omega
      have hsub : Prod.mk path ⁻¹' B ⊆
          (I_q : Set (ℕ × Option (Fin 4))).pi fun _ ↦ ({false} : Set Bool) := by
        intro coin hcoin q_mem hq_mem
        rw [Finset.mem_coe, Finset.mem_image] at hq_mem
        obtain ⟨i, hiK, rfl⟩ := hq_mem
        rw [Finset.mem_filter, Finset.mem_range] at hiK
        have hnot : ¬ (firstDetectionTime tn11cInfected tn11cVirtDetect S (path, coin) ≤
            ((3 * k : ℕ) : WithTop ℕ)) := not_le.mpr hcoin
        by_contra htrue
        have htrue' : coin (3 * i + 2, s₀) = true := by
          cases hcv : coin (3 * i + 2, s₀) <;> simp_all
        refine hnot ((firstDetectionTime_le_iff tn11cInfected tn11cVirtDetect S (3 * k)
          (path, coin)).mpr ⟨3 * i + 2, by omega, s₀, hs₀, ?_, htrue'⟩)
        simp only [tn11cInfected_apply, hiK.2, Finset.mem_singleton]
      have hpi : P_coin ((I_q : Set (ℕ × Option (Fin 4))).pi fun _ ↦ ({false} : Set Bool)) =
          ∏ _q_mem ∈ I_q, ENNReal.ofReal (r s₀) := by
        dsimp only [P_coin]
        rw [visitCoinLaw_pi_false]
        refine Finset.prod_congr rfl fun q_mem hqm ↦ ?_
        obtain ⟨_, _, hqeq⟩ := Finset.mem_image.mp hqm
        have hq2 : q_mem.2 = s₀ := (congrArg Prod.snd hqeq).symm
        rw [hq2]
      have hcard_eq : I_q.card = K.card := Finset.card_image_of_injOn hinj
      have hpow_le : ∏ _q ∈ I_q, ENNReal.ofReal (r s₀) ≤
          ENNReal.ofReal (Real.exp (u * ∑ r_i ∈ Finset.range k,
            g ((TauCeti.Probability.shift (Option (Fin 4)))^[0 + r_i * 3] path))) := by
        rw [Finset.prod_const, hcard_eq, ← ENNReal.ofReal_pow (hr s₀).1]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum_eq : ∑ r_i ∈ Finset.range k,
            g ((TauCeti.Probability.shift (Option (Fin 4)))^[0 + r_i * 3] path) =
            (K.card : ℝ) := by
          have hg_eq : ∀ r_i : ℕ,
              g ((TauCeti.Probability.shift (Option (Fin 4)))^[0 + r_i * 3] path) =
                if path (3 * r_i + 2) = s₀ then (1 : ℝ) else 0 := fun r_i ↦ by
            simp [g, TauCeti.Probability.shift_iterate_apply, mul_comm, add_comm]
          simp_rw [hg_eq]
          simp [K, Finset.sum_boole]
        rw [hsum_eq, mul_comm, Real.exp_nat_mul, hu_exp]
        exact pow_le_pow_left₀ (hr s₀).1 hr_le_q K.card
      exact (measure_mono hsub).trans (hpi.le.trans hpow_le)
    have hint_exp : Integrable (fun path ↦ Real.exp (u * ∑ r_i ∈ Finset.range k,
        g ((TauCeti.Probability.shift (Option (Fin 4)))^[0 + r_i * 3] path))) P_path := by
      have hm : Measurable fun path : ℕ → Option (Fin 4) ↦ ∑ r_i ∈ Finset.range k,
          g ((TauCeti.Probability.shift (Option (Fin 4)))^[0 + r_i * 3] path) :=
        Finset.measurable_sum _ fun r_i _ ↦
          hg_meas.comp (TauCeti.Probability.measurable_shift_iterate _)
      refine integrable_exp_mul_of_mem_Icc (a := 0) (b := (k : ℝ)) hm.aemeasurable
        (Filter.Eventually.of_forall fun path ↦ ⟨Finset.sum_nonneg fun r_i _ ↦ (hg_mem _).1,
          (Finset.sum_le_sum fun r_i _ ↦ (hg_mem _).2).trans_eq (by simp)⟩)
    have hmgf := MeasureTheory.Measure.integral_exp_mul_sum_shift_le_of_le
      hw.toPMF.toMeasure ((SimpleGraph.wheelGraph 4).srwKernel hdeg) 0 (by decide : 2 ≤ 3)
      hg_meas hg_mem hg_dep hC0 hstep k
    rw [probReal_univ, one_mul] at hmgf
    calc
      ∫⁻ path, P_coin (Prod.mk path ⁻¹' B) ∂P_path
        ≤ ∫⁻ path, ENNReal.ofReal (Real.exp (u * ∑ r_i ∈ Finset.range k,
            g ((TauCeti.Probability.shift (Option (Fin 4)))^[0 + r_i * 3] path))) ∂P_path :=
          lintegral_mono hbound_fiber
      _ = ENNReal.ofReal (∫ path, Real.exp (u * ∑ r_i ∈ Finset.range k,
            g ((TauCeti.Probability.shift (Option (Fin 4)))^[0 + r_i * 3] path)) ∂P_path) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_exp
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      _ ≤ ENNReal.ofReal (C ^ k) := ENNReal.ofReal_le_ofReal hmgf
  rw [metFnExtObj_eq_tsum tn11cInfected tn11cVirtDetect measurableSet_tn11cInfected
    measurableSet_tn11cVirtDetect]
  have hsum_le : (∑' m : ℕ, μ {ω | (m : WithTop ℕ) <
        firstDetectionTime tn11cInfected tn11cVirtDetect S ω}) ≤
      ∑' k : ℕ, 3 * ENNReal.ofReal (C ^ k) := by
    have hsplit : (∑' m : ℕ, μ {ω | (m : WithTop ℕ) <
          firstDetectionTime tn11cInfected tn11cVirtDetect S ω}) =
        ∑' k : ℕ, ∑ i : Fin 3, μ {ω | ((3 * k + i.1 : ℕ) : WithTop ℕ) <
          firstDetectionTime tn11cInfected tn11cVirtDetect S ω} := by
      have heq : (∑' m : ℕ, μ {ω | (m : WithTop ℕ) <
            firstDetectionTime tn11cInfected tn11cVirtDetect S ω}) =
          ∑' p : ℕ × Fin 3, μ {ω | ((3 * p.1 + p.2.1 : ℕ) : WithTop ℕ) <
            firstDetectionTime tn11cInfected tn11cVirtDetect S ω} := by
        let e : ℕ × Fin 3 ≃ ℕ :=
          { toFun := fun p ↦ 3 * p.1 + p.2.1
            invFun := fun m ↦ (m / 3, ⟨m % 3, Nat.mod_lt m (by decide)⟩)
            left_inv := fun p ↦ by
              ext <;> dsimp <;> omega
            right_inv := fun m ↦ by
              dsimp; omega }
        exact (e.tsum_eq fun m ↦ μ {ω | (m : WithTop ℕ) <
          firstDetectionTime tn11cInfected tn11cVirtDetect S ω}).symm
      rw [heq, tsum_prod']
      refine tsum_congr fun k ↦ ?_
      exact tsum_fintype _
    rw [hsplit]
    refine tsum_le_tsum fun k ↦ ?_
    have hfin_sum : ∑ i : Fin 3, μ {ω | ((3 * k + i.1 : ℕ) : WithTop ℕ) <
          firstDetectionTime tn11cInfected tn11cVirtDetect S ω} ≤
        ∑ _i : Fin 3, ENNReal.ofReal (C ^ k) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_wt : ((3 * k : ℕ) : WithTop ℕ) ≤ ((3 * k + i.1 : ℕ) : WithTop ℕ) := by
        exact_mod_cast Nat.le_add_right (3 * k) i.1
      have hmono : μ {ω | ((3 * k + i.1 : ℕ) : WithTop ℕ) <
            firstDetectionTime tn11cInfected tn11cVirtDetect S ω} ≤
          μ {ω | ((3 * k : ℕ) : WithTop ℕ) <
            firstDetectionTime tn11cInfected tn11cVirtDetect S ω} :=
        measure_mono fun ω hω ↦ hle_wt.trans_lt hω
      exact hmono.trans (hblock k)
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hfin_sum
  have hgeom : (∑' k : ℕ, 3 * ENNReal.ofReal (C ^ k)) < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (by simp) ?_
    have hsumm : Summable fun k : ℕ ↦ C ^ k := summable_geometric_of_lt_one hC0 hC1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hC0 k) hsumm]
    exact ENNReal.ofReal_lt_top
  exact (hsum_le.trans_lt hgeom).ne

/-- **Non-vacuity witness on the 5-vertex wheel graph `SimpleGraph.wheelGraph 4`**:
the graph is connected and non-complete, the uniform initial distribution and false-negative rate
`r = 1/5` induce a genuine TN11C joint law where `S = {none, some 0}` satisfies
`4 / 25 ≤ mptFnObj ... 2 S ≤ 44 / 45 < 1`, the optimal 2-detector value satisfies
`0 < mptFnOptVal ... 2 2 < 1`, `mptFnObj` is a polymatroid rank function, and every nonempty
subset has finite expected first-detection time (making both MPT-FN submodularity and MET-FN
diminishing-returns supermodularity non-vacuous). -/
theorem wheelGraphFour_tn11c_witness :
    let _ : MeasurableSpace (Option (Fin 4)) := ⊤
    let G : SimpleGraph (Option (Fin 4)) := SimpleGraph.wheelGraph 4
    let w : Option (Fin 4) → ℝ := fun _ ↦ 1 / 5
    let r : Option (Fin 4) → ℝ := fun _ ↦ 1 / 5
    let hw : ProbabilityTheory.IsProbDist w :=
      ⟨fun _ ↦ by norm_num, by simp [w, Fintype.card_option]⟩
    let hr : ∀ j, 0 ≤ r j ∧ r j < 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
    let hdeg : ∀ v, 0 < G.degree v :=
      fun v ↦ (SimpleGraph.connected_wheelGraph 4).preconnected.degree_pos_of_nontrivial v
    let μ := tn11cJointLaw G hdeg hw r hr
    let S : Finset (Option (Fin 4)) := {none, some 0}
    G.Connected ∧ G ≠ ⊤ ∧ Fintype.card (Option (Fin 4)) = 5 ∧ S.card = 2 ∧
      (4 : ℝ) / 25 ≤ mptFnObj tn11cInfected tn11cVirtDetect μ 2 S ∧
      mptFnObj tn11cInfected tn11cVirtDetect μ 2 S ≤ 44 / 45 ∧
      0 < mptFnOptVal tn11cInfected tn11cVirtDetect μ 2 2 (by decide) ∧
      mptFnOptVal tn11cInfected tn11cVirtDetect μ 2 2 (by decide) < 1 ∧
      IsPolymatroidFn (mptFnObj tn11cInfected tn11cVirtDetect μ 2) ∧
      (∀ T : Finset (Option (Fin 4)), T.Nonempty →
        metFnExtObj tn11cInfected tn11cVirtDetect μ T ≠ ⊤) ∧
      (∀ T₁ T₂ : Finset (Option (Fin 4)), ∀ j : Option (Fin 4),
        T₁.Nonempty → T₁ ⊆ T₂ → j ∉ T₂ →
          metFnObj tn11cInfected tn11cVirtDetect μ (insert j T₁) -
            metFnObj tn11cInfected tn11cVirtDetect μ T₁ ≤
          metFnObj tn11cInfected tn11cVirtDetect μ (insert j T₂) -
            metFnObj tn11cInfected tn11cVirtDetect μ T₂) := by
  intro mOpt G w r hw hr hdeg μ S
  have hconn : G.Connected := SimpleGraph.connected_wheelGraph 4
  have hnot_top : G ≠ ⊤ := SimpleGraph.wheelGraph_eq_top_iff.not.mpr (by decide)
  have hcard5 : Fintype.card (Option (Fin 4)) = 5 := by decide
  have hScard : S.card = 2 := by decide
  have hlow : (4 : ℝ) / 25 ≤ mptFnObj tn11cInfected tn11cVirtDetect μ 2 S := by
    let E_p : Set (ℕ → Option (Fin 4)) := {path | path 0 = none}
    let E_c : Set (ℕ × Option (Fin 4) → Bool) := {coin | coin (0, none) = true}
    have hsub : E_p ×ˢ E_c ⊆
        {ω | firstDetectionTime tn11cInfected tn11cVirtDetect S ω ≤ ((2 : ℕ) : WithTop ℕ)} := by
      rintro ⟨path, coin⟩ ⟨hp, hc⟩
      refine (firstDetectionTime_le_iff tn11cInfected tn11cVirtDetect S 2 (path, coin)).mpr
        ⟨0, Nat.zero_le 2, none, by simp [S], ?_, hc⟩
      have hp0 : path 0 = none := hp
      rw [tn11cInfected_apply]; dsimp only; rw [hp0]; simp
    have hprod_meas : μ (E_p ×ˢ E_c) = ENNReal.ofReal ((4 : ℝ) / 25) := by
      rw [show μ (E_p ×ˢ E_c) = tn11cPathLaw G hdeg hw E_p * visitCoinLaw r hr E_c from
        Measure.prod_prod _ _]
      have hp0 : tn11cPathLaw G hdeg hw E_p = ENNReal.ofReal (1 / 5) := by
        have hEp : E_p = (fun p : ℕ → Option (Fin 4) ↦ p 0) ⁻¹' {(none : Option (Fin 4))} := rfl
        rw [tn11cPathLaw_def, hEp, ← Measure.map_apply (measurable_pi_apply (0 : ℕ))
          (measurableSet_singleton _), TauCeti.Probability.markovChainLaw_map_eval_zero,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hw.toPMF_apply]
      have hc0 : visitCoinLaw r hr E_c = ENNReal.ofReal (4 / 5) := by
        have hpi : E_c = (({(0, none)} : Finset (ℕ × Option (Fin 4))) :
            Set (ℕ × Option (Fin 4))).pi fun _ ↦ ({true} : Set Bool) := by ext c; simp [E_c]
        rw [hpi, visitCoinLaw_pi_true, Finset.prod_singleton]; norm_num [r]
      rw [hp0, hc0, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hle :
        μ (E_p ×ˢ E_c) ≤
          μ {ω | firstDetectionTime tn11cInfected tn11cVirtDetect S ω ≤ ((2 : ℕ) : WithTop ℕ)} :=
      measure_mono hsub
    rw [hprod_meas] at hle
    have hleR := ENNReal.toReal_mono (measure_ne_top μ _) hle
    rw [ENNReal.toReal_ofReal (by norm_num), ← measureReal_def, ← mptFnObj_def] at hleR
    exact hleR
  have hup_S : mptFnObj tn11cInfected tn11cVirtDetect μ 2 S ≤ 44 / 45 := by
    let path₀ : Fin 3 → Option (Fin 4) := ![some 1, some 2, some 3]
    let E_avoid : Set ((ℕ → Option (Fin 4)) × (ℕ × Option (Fin 4) → Bool)) :=
      ((fun path : ℕ → Option (Fin 4) ↦ fun i : Fin 3 ↦ path i.1) ⁻¹' {path₀}) ×ˢ Set.univ
    have hdisj : Disjoint E_avoid
        {ω | firstDetectionTime tn11cInfected tn11cVirtDetect S ω ≤ ((2 : ℕ) : WithTop ℕ)} := by
      rw [Set.disjoint_left]
      rintro ⟨path, coin⟩ ⟨hp, _⟩ hdet
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hp; dsimp only at hp
      rw [Set.mem_ofPred_eq] at hdet
      change firstDetectionTime tn11cInfected tn11cVirtDetect S (path, coin) ≤
        ((2 : ℕ) : WithTop ℕ) at hdet
      rw [firstDetectionTime_le_iff] at hdet
      obtain ⟨t, ht, j, hjS, hjinf, _⟩ := hdet
      have hjt : path t = j := by simpa [tn11cInfected_apply, eq_comm] using hjinf
      have ht3 : path t = path₀ ⟨t, Nat.lt_succ_of_le ht⟩ :=
        congrFun hp ⟨t, Nat.lt_succ_of_le ht⟩
      have hjt' : path₀ ⟨t, Nat.lt_succ_of_le ht⟩ = j := ht3.symm.trans hjt
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hjS
      interval_cases t <;>
        (simp only [path₀] at hjt';
          rcases hjS with rfl | hj1 <;> [simp at hjt'; (rw [hj1] at hjt'; simp at hjt')])
    have hE_avoid_meas : μ E_avoid = ENNReal.ofReal (1 / 45) := by
      rw [show μ E_avoid = tn11cPathLaw G hdeg hw
            ((fun path : ℕ → Option (Fin 4) ↦ fun i : Fin 3 ↦ path i.1) ⁻¹' {path₀}) *
            visitCoinLaw r hr Set.univ from Measure.prod_prod _ _,
        measure_univ, mul_one, tn11cPathLaw_def,
        ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
          (measurableSet_singleton path₀),
        TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hw.toPMF_apply,
        Fin.prod_univ_two]
      have hdeg1 : G.degree (some 1) = 3 := by decide
      have hdeg2 : G.degree (some 2) = 3 := by decide
      have hadj12 : G.Adj (some 1) (some 2) := by decide
      have hadj23 : G.Adj (some 2) (some 3) := by decide
      have h12 : G.srwKernel hdeg (some 1) {some 2} = ENNReal.ofReal (1 / 3) := by
        rw [SimpleGraph.srwKernel_apply_singleton_of_adj _ hdeg hadj12, hdeg1]
        norm_num [ENNReal.ofReal_div_of_pos]
      have h23 : G.srwKernel hdeg (some 2) {some 3} = ENNReal.ofReal (1 / 3) := by
        rw [SimpleGraph.srwKernel_apply_singleton_of_adj _ hdeg hadj23, hdeg2]
        norm_num [ENNReal.ofReal_div_of_pos]
      change ENNReal.ofReal (w (some 1)) *
          (G.srwKernel hdeg (some 1) {some 2} * G.srwKernel hdeg (some 2) {some 3}) =
          ENNReal.ofReal (1 / 45)
      rw [h12, h23, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num [w]
    have hcomp :
        {ω | firstDetectionTime tn11cInfected tn11cVirtDetect S ω ≤ ((2 : ℕ) : WithTop ℕ)} ⊆
        E_avoidᶜ := Set.subset_compl_iff_disjoint_left.mpr hdisj
    have hle := measureReal_mono hcomp (measure_ne_top μ _)
    have hE_meas : MeasurableSet E_avoid :=
      ((measurableSet_singleton path₀).preimage
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)).prod MeasurableSet.univ
    rw [measureReal_compl hE_meas, probReal_univ] at hle
    simp_rw [measureReal_def] at hle
    rw [hE_avoid_meas, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def,
      ← mptFnObj_def] at hle
    linarith
  have hopt_pos : 0 < mptFnOptVal tn11cInfected tn11cVirtDetect μ 2 2 (by decide) := by
    have hmem : S ∈ (Finset.univ : Finset (Option (Fin 4))).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    exact lt_of_lt_of_le (by linarith) (Finset.le_sup' _ hmem)
  have hopt_lt_one : mptFnOptVal tn11cInfected tn11cVirtDetect μ 2 2 (by decide) < 1 := by
    let idx : Finset (ℕ × Option (Fin 4)) := Finset.range 3 ×ˢ Finset.univ
    let E_fail : Set ((ℕ → Option (Fin 4)) × (ℕ × Option (Fin 4) → Bool)) :=
      Set.univ ×ˢ ((idx : Set (ℕ × Option (Fin 4))).pi fun _ ↦ ({false} : Set Bool))
    have hE_fail_meas : MeasurableSet E_fail :=
      MeasurableSet.univ.prod
        (MeasurableSet.pi idx.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete)
    have hfail_pos : 0 < μ.real E_fail := by
      have hpi : visitCoinLaw r hr
          ((idx : Set (ℕ × Option (Fin 4))).pi fun _ ↦ ({false} : Set Bool)) =
          ENNReal.ofReal ((1 / 5 : ℝ) ^ 15) := by
        rw [visitCoinLaw_pi_false]
        have hterm : ∀ q ∈ idx, ENNReal.ofReal (r q.2) = ENNReal.ofReal (1 / 5) :=
          fun _ _ ↦ by norm_num [r]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, ← ENNReal.ofReal_pow (by norm_num)]
        have hcard_idx : idx.card = 15 := by decide
        rw [hcard_idx]
      rw [measureReal_def, show μ E_fail = tn11cPathLaw G hdeg hw Set.univ *
          visitCoinLaw r hr ((idx : Set (ℕ × Option (Fin 4))).pi fun _ ↦ ({false} : Set Bool)) from
        Measure.prod_prod _ _, measure_univ, one_mul, hpi, ENNReal.toReal_ofReal (by positivity)]
      positivity
    rw [mptFnOptVal_def, Finset.sup'_lt_iff]
    intro T _
    have hdisj : Disjoint E_fail
        {ω | firstDetectionTime tn11cInfected tn11cVirtDetect T ω ≤ ((2 : ℕ) : WithTop ℕ)} := by
      rw [Set.disjoint_left]
      rintro ⟨path, coin⟩ ⟨_, hc⟩ hdet
      rw [Set.mem_ofPred_eq] at hdet
      change firstDetectionTime tn11cInfected tn11cVirtDetect T (path, coin) ≤
        ((2 : ℕ) : WithTop ℕ) at hdet
      rw [firstDetectionTime_le_iff] at hdet
      obtain ⟨t, ht, j, _, _, htrue⟩ := hdet
      have hmem_idx : (t, j) ∈ idx := Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), Finset.mem_univ j⟩
      have hfalse : coin (t, j) = false := hc (t, j) hmem_idx
      rw [tn11cVirtDetect_apply] at htrue
      simp [hfalse] at htrue
    have hle := measureReal_mono (Set.subset_compl_iff_disjoint_left.mpr hdisj) (measure_ne_top μ _)
    rw [measureReal_compl hE_fail_meas, probReal_univ, ← mptFnObj_def] at hle
    linarith
  have hfin : ∀ T : Finset (Option (Fin 4)), T.Nonempty →
      metFnExtObj tn11cInfected tn11cVirtDetect μ T ≠ ⊤ := fun _ hT ↦
    wheelGraph_four_metFnExt_ne_top mOpt inferInstance hw r hr hT
  exact ⟨hconn, hnot_top, hcard5, hScard, hlow, hup_S, hopt_pos, hopt_lt_one,
    isSubmodular_tn11c_mptFn G hconn hw r hr 2, hfin, fun T₁ T₂ j hne hsub hj ↦
      metFnObj_diminishing_returns tn11cInfected tn11cVirtDetect measurableSet_tn11cInfected
        measurableSet_tn11cVirtDetect μ hfin hne hsub hj⟩

private lemma wheelGraphFour_metFnObj_neg_supermodular_aux
    (mOpt : MeasurableSpace (Option (Fin 4)))
    (msOpt : @MeasurableSingletonClass (Option (Fin 4)) mOpt)
    {w : Option (Fin 4) → ℝ} (hw : ProbabilityTheory.IsProbDist w) (hw_none : w none = 1 / 5)
    (r : Option (Fin 4) → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1)
    (vDet : (ℕ → Option (Fin 4)) × (ℕ × Option (Fin 4) → Bool) → ℕ → Option (Fin 4) → Bool)
    (hDet : ∀ t j, MeasurableSet {ω | vDet ω t j = true})
    (hfin : ∀ T : Finset (Option (Fin 4)), T.Nonempty → metFnExtObj tn11cInfected vDet
      (tn11cJointLaw (SimpleGraph.wheelGraph 4)
        (fun v ↦ (SimpleGraph.connected_wheelGraph 4).preconnected.degree_pos_of_nontrivial v)
        hw r hr) T ≠ ⊤) :
    let _ := mOpt; let _ := msOpt
    let hdeg : ∀ v, 0 < (SimpleGraph.wheelGraph 4).degree v :=
      fun v ↦ (SimpleGraph.connected_wheelGraph 4).preconnected.degree_pos_of_nontrivial v
    let μ := tn11cJointLaw (SimpleGraph.wheelGraph 4) hdeg hw r hr
    metFnExtObj tn11cInfected vDet μ ∅ = ⊤ ∧
      metFnObj tn11cInfected vDet μ (insert (some 0) ({none} : Finset (Option (Fin 4)))) -
          metFnObj tn11cInfected vDet μ {none} <
        metFnObj tn11cInfected vDet μ (insert (some 0) ∅) - metFnObj tn11cInfected vDet μ ∅ ∧
      ¬ IsSupermodular (metFnObj tn11cInfected vDet μ) := by
  intro _ _ hdeg μ
  have h_top : metFnExtObj tn11cInfected vDet μ ∅ = ⊤ := metFnExtObj_empty tn11cInfected vDet μ
  have h_empty : metFnObj tn11cInfected vDet μ ∅ = 0 := metFnObj_empty tn11cInfected vDet μ
  let E_p : Set (ℕ → Option (Fin 4)) := {path | path 0 = none}
  have hp0 : tn11cPathLaw (SimpleGraph.wheelGraph 4) hdeg hw E_p = ENNReal.ofReal (1 / 5) := by
    have hEp : E_p = (fun p : ℕ → Option (Fin 4) ↦ p 0) ⁻¹' {(none : Option (Fin 4))} := rfl
    rw [tn11cPathLaw_def, hEp, ← Measure.map_apply (measurable_pi_apply (0 : ℕ))
      (measurableSet_singleton _), TauCeti.Probability.markovChainLaw_map_eval_zero,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hw.toPMF_apply, hw_none]
  have hmeas_eq : μ (E_p ×ˢ (Set.univ : Set (ℕ × Option (Fin 4) → Bool))) =
      ENNReal.ofReal (1 / 5) := by
    rw [show μ (E_p ×ˢ Set.univ) = tn11cPathLaw (SimpleGraph.wheelGraph 4) hdeg hw E_p *
      visitCoinLaw r hr Set.univ from Measure.prod_prod _ _, hp0, measure_univ, mul_one]
  have hsub : E_p ×ˢ (Set.univ : Set (ℕ × Option (Fin 4) → Bool)) ⊆
      {ω | ((0 : ℕ) : WithTop ℕ) < firstDetectionTime tn11cInfected vDet {some 0} ω} := by
    rintro ⟨path, coin⟩ ⟨hp, _⟩
    rw [Set.mem_ofPred_eq, ← not_le]
    intro hle
    obtain ⟨t, ht, j, hj, hjinf, _⟩ :=
      (firstDetectionTime_le_iff _ _ {some 0} 0 (path, coin)).mp hle
    rcases Nat.eq_zero_of_le_zero ht with rfl
    rcases Finset.mem_singleton.mp hj with rfl
    have hp0_eq : path 0 = none := hp
    simp [tn11cInfected_apply, hp0_eq] at hjinf
  have hext_ge : ENNReal.ofReal (1 / 5) ≤ metFnExtObj tn11cInfected vDet μ {some 0} := by
    rw [metFnExtObj_eq_tsum _ _ measurableSet_tn11cInfected hDet]
    let f : ℕ → ℝ≥0∞ :=
      fun k ↦ μ {ω | (k : WithTop ℕ) < firstDetectionTime tn11cInfected vDet {some 0} ω}
    have h0 : μ (E_p ×ˢ (Set.univ : Set (ℕ × Option (Fin 4) → Bool))) ≤ f 0 := measure_mono hsub
    exact hmeas_eq ▸ h0.trans (le_tsum f 0)
  have hfin_s0 := hfin {some 0} ⟨some 0, Finset.mem_singleton_self _⟩
  have hge_s0 : (1 : ℝ) / 5 ≤ metFnObj tn11cInfected vDet μ {some 0} := by
    rw [(metFnObj_eq_toReal_of_ne_top _ _ measurableSet_tn11cInfected hDet hfin_s0).2.2]
    simpa using ENNReal.toReal_mono hfin_s0 hext_ge
  have hfin_none := hfin {none} ⟨none, Finset.mem_singleton_self _⟩
  have hfin_both := hfin (insert (some 0) {none}) (Finset.insert_nonempty _ _)
  have hle_both : metFnObj tn11cInfected vDet μ (insert (some 0) {none}) ≤
      metFnObj tn11cInfected vDet μ {none} := by
    rw [(metFnObj_eq_toReal_of_ne_top _ _ measurableSet_tn11cInfected hDet hfin_both).2.2,
      (metFnObj_eq_toReal_of_ne_top _ _ measurableSet_tn11cInfected hDet hfin_none).2.2]
    exact ENNReal.toReal_mono hfin_none
      (metFnExtObj_anti tn11cInfected vDet μ (Finset.subset_insert (some 0) {none}))
  have hlt : metFnObj tn11cInfected vDet μ (insert (some 0) {none}) -
      metFnObj tn11cInfected vDet μ {none} <
      metFnObj tn11cInfected vDet μ (insert (some 0) ∅) - metFnObj tn11cInfected vDet μ ∅ := by
    have heq_ins : insert (some 0) (∅ : Finset (Option (Fin 4))) = {some 0} := rfl
    rw [heq_ins, h_empty]; linarith
  have hnot : ¬ IsSupermodular (metFnObj tn11cInfected vDet μ) := fun hsup ↦ by
    have hle := hsup.marginalReturn_le_of_subset (Finset.empty_subset {none})
      (by simp : (some 0 : Option (Fin 4)) ∉ ({none} : Finset (Option (Fin 4))))
    linarith
  exact ⟨h_top, hlt, hnot⟩

/-- **Empty-set boundary counterexample on `SimpleGraph.wheelGraph 4`**: on the connected 5-vertex
wheel graph with uniform initial distribution `w = 1/5` and false-negative rate `r = 1/5`, every
nonempty detector set has finite expected first-detection time, yet at `S = ∅` both `metFnExtObj`
and the reliable extended objective equal `⊤`, and under `⊤ ↦ 0` real-valued totalization
(`metFnObj` and `metObj`), supermodularity fails at `S₁ = ∅ ⊆ {none}` with `j = some 0`. -/
theorem wheelGraphFour_tn11c_metFn_empty_counterexample :
    let _ : MeasurableSpace (Option (Fin 4)) := ⊤
    let G : SimpleGraph (Option (Fin 4)) := SimpleGraph.wheelGraph 4
    let w : Option (Fin 4) → ℝ := fun _ ↦ 1 / 5
    let r : Option (Fin 4) → ℝ := fun _ ↦ 1 / 5
    let hw : ProbabilityTheory.IsProbDist w :=
      ⟨fun _ ↦ by norm_num, by simp [w, Fintype.card_option]⟩
    let hr : ∀ j, 0 ≤ r j ∧ r j < 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
    let hdeg : ∀ v, 0 < G.degree v :=
      fun v ↦ (SimpleGraph.connected_wheelGraph 4).preconnected.degree_pos_of_nontrivial v
    let μ := tn11cJointLaw G hdeg hw r hr
    let S₂ : Finset (Option (Fin 4)) := {none}
    let j : Option (Fin 4) := some 0
    G.Connected ∧ (∀ T : Finset (Option (Fin 4)), T.Nonempty →
        metFnExtObj tn11cInfected tn11cVirtDetect μ T ≠ ⊤) ∧
      metFnExtObj tn11cInfected tn11cVirtDetect μ ∅ = ⊤ ∧
      metFnExtObj tn11cInfected (fun _ _ _ ↦ true) μ ∅ = ⊤ ∧
      metFnObj tn11cInfected tn11cVirtDetect μ (insert j S₂) -
          metFnObj tn11cInfected tn11cVirtDetect μ S₂ <
        metFnObj tn11cInfected tn11cVirtDetect μ (insert j ∅) -
          metFnObj tn11cInfected tn11cVirtDetect μ ∅ ∧
      ¬ IsSupermodular (metFnObj tn11cInfected tn11cVirtDetect μ) ∧
      metObj tn11cInfected μ (insert j S₂) - metObj tn11cInfected μ S₂ <
        metObj tn11cInfected μ (insert j ∅) - metObj tn11cInfected μ ∅ ∧
      ¬ IsSupermodular (metObj tn11cInfected μ) := by
  intro mOpt G w r hw hr hdeg μ S₂ j
  have hfin : ∀ T : Finset (Option (Fin 4)), T.Nonempty →
      metFnExtObj tn11cInfected tn11cVirtDetect μ T ≠ ⊤ := fun _ hT ↦
    wheelGraph_four_metFnExt_ne_top mOpt inferInstance hw r hr hT
  have hfin_rel : ∀ T : Finset (Option (Fin 4)), T.Nonempty →
      metFnExtObj tn11cInfected (fun _ _ _ ↦ true) μ T ≠ ⊤ := fun T hT ↦ by
    refine ne_top_of_le_ne_top (hfin T hT) ?_
    rw [metFnExtObj_eq_tsum _ _ measurableSet_tn11cInfected (fun _ _ ↦ by simp),
      metFnExtObj_eq_tsum _ _ measurableSet_tn11cInfected measurableSet_tn11cVirtDetect]
    refine tsum_le_tsum fun k ↦ measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
    exact fun hle ↦ let ⟨t, ht, j', hjT, hjinf, _⟩ := (firstDetectionTime_le_iff _ _ T k ω).mp hle
      hω ((firstDetectionTime_le_iff _ _ T k ω).mpr ⟨t, ht, j', hjT, hjinf, rfl⟩)
  obtain ⟨h1, h2, h3⟩ := wheelGraphFour_metFnObj_neg_supermodular_aux mOpt inferInstance hw rfl r hr
    tn11cVirtDetect measurableSet_tn11cVirtDetect hfin
  obtain ⟨k1, k2, k3⟩ := wheelGraphFour_metFnObj_neg_supermodular_aux mOpt inferInstance hw rfl r hr
    (fun _ _ _ ↦ true) (fun _ _ ↦ by simp) hfin_rel
  exact ⟨SimpleGraph.connected_wheelGraph 4, hfin, h1, k1, h2, h3, k2, k3⟩

end WheelWitness

end Papers.arxiv_2106_07788
