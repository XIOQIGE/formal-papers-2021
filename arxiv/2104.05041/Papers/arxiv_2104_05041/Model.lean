module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Bipartite Insurance Network Risk Model and Proportional Weights

Formalizes the deterministic network weights, Pollaczek–Khintchine parameter, and risk process
definitions of Section 2 (``) of Rukuang Huang, *A Phase Transition Phenomenon for
Ruin Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`):

1. **Model parameters & proportional weights**: `RiskParams`, edge and group-edge indicators
   `edgeInd`, `groupEdgeInd`, canonical proportional-weight constant `canonicalPropWeightScale`
   (`\eqref{rQ}`), proportional weights `propWeight`, weighted adjacency matrix `weightedAdj`,
   and the total-weight bound `0 ≤ ∑ i, A^i_j ≤ 1` (`\eqref{weightcondition}`).
2. **Network Pollaczek–Khintchine parameter**: `networkPKParam` (`\eqref{ruinparameter}`),
   univariate load ratios `objectLoadRatio` (`ρ_j = λ μ_j / c_j`), inverse load ratios
   `invObjectLoadRatio` (`ξ_j = 1 / ρ_j`), and the exact `{P^Q < 1}` characterization and
   sandwich inclusions (``).
3. **Cramér–Lundberg risk processes**: `RiskOmega`, `riskProcessMeasure`, `objectArrivalEpoch`,
   `objectPoissonCount`, `objectRiskProcess`, and `agentPortfolioProcess`.

## Main declarations

* `Papers.arxiv_2104_05041.RiskParams`: network and Cramér–Lundberg parameters.
* `Papers.arxiv_2104_05041.canonicalPropWeightScale`, `Papers.arxiv_2104_05041.propWeight`,
  `Papers.arxiv_2104_05041.weightedAdj`, `Papers.arxiv_2104_05041.sum_weightedAdj_le_one`:
  proportional weights and `\eqref{weightcondition}`.
* `Papers.arxiv_2104_05041.networkPKParam`, `Papers.arxiv_2104_05041.networkPKParam_lt_one_iff`:
  network Pollaczek–Khintchine random variable and `{P^Q < 1}` characterization.
* `Papers.arxiv_2104_05041.riskProcessMeasure`, `Papers.arxiv_2104_05041.objectRiskProcess`,
  `Papers.arxiv_2104_05041.agentPortfolioProcess`: independent object risk processes and agent
  portfolios.

## Source correspondence

* `model_setting.tex` (``): equations
  `\eqref{weightcondition}`, `\eqref{rQ}`, `\eqref{ruinparameter}`, `V_j(t)`, and `R^{(i)}(t)`.
* `explain_phase_transition.tex`: representation of `P^Q` in
  terms of `ξ_j = 1 / ρ_j`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2104_05041

/-! ### 1. Model Parameters and Proportional Weights -/

/-- Parameters for a bipartite network of `q` agents and `d` risk objects under a stochastic
block model with `K` agent types and `L` object types, together with independent Cramér–Lundberg
risk process rates `lam`, `c`, and `mu`. -/
@[ext]
structure RiskParams where
  /-- Number of insurance agents `q ≥ 1`. -/
  q : ℕ
  /-- Number of risk objects `d ≥ 1`. -/
  d : ℕ
  /-- Number of agent types `K ≥ 1`. -/
  K : ℕ
  /-- Number of object types `L ≥ 1`. -/
  L : ℕ
  [hq : NeZero q]
  [hd : NeZero d]
  [hK : NeZero K]
  [hL : NeZero L]
  /-- Common Poisson claim arrival intensity `λ > 0`. -/
  lam : ℝ
  hlam : 0 < lam
  /-- Object premium rates `c_j > 0`. -/
  c : Fin d → ℝ
  hc : ∀ j, 0 < c j
  /-- Object mean exponential claim sizes `μ_j > 0`. -/
  mu : Fin d → ℝ
  hmu : ∀ j, 0 < mu j
  /-- Agent type probabilities `w_k ≥ 0` summing to `1`. -/
  w : Fin K → ℝ
  hw_nonneg : ∀ k, 0 ≤ w k
  hw_sum : ∑ k, w k = 1
  /-- Object type probabilities `v_l ≥ 0` summing to `1`. -/
  v : Fin L → ℝ
  hv_nonneg : ∀ l, 0 ≤ v l
  hv_sum : ∑ l, v l = 1
  /-- Block connection probabilities `p_{kl} ∈ [0, 1]`. -/
  p : Fin K → Fin L → ℝ
  hp_nonneg : ∀ k l, 0 ≤ p k l
  hp_le_one : ∀ k l, p k l ≤ 1

scoped instance instNeZeroQ (params : RiskParams) : NeZero params.q := params.hq
scoped instance instNeZeroD (params : RiskParams) : NeZero params.d := params.hd
scoped instance instNeZeroK (params : RiskParams) : NeZero params.K := params.hK
scoped instance instNeZeroL (params : RiskParams) : NeZero params.L := params.hL

/-- Edge indicator `𝟙{i ∼ j} ∈ {0, 1}` for a bipartite graph `G : Fin q → Fin d → Bool`. -/
def edgeInd {q d : ℕ} (G : Fin q → Fin d → Bool) (i : Fin q) (j : Fin d) : ℝ :=
  if G i j then 1 else 0

@[simp]
theorem edgeInd_true {q d : ℕ} (G : Fin q → Fin d → Bool) (i : Fin q) (j : Fin d)
    (h : G i j = true) : edgeInd G i j = 1 := by simp [edgeInd, h]

@[simp]
theorem edgeInd_false {q d : ℕ} (G : Fin q → Fin d → Bool) (i : Fin q) (j : Fin d)
    (h : G i j = false) : edgeInd G i j = 0 := by simp [edgeInd, h]

theorem edgeInd_nonneg {q d : ℕ} (G : Fin q → Fin d → Bool) (i : Fin q) (j : Fin d) :
    0 ≤ edgeInd G i j := by unfold edgeInd; split_ifs <;> norm_num

theorem edgeInd_le_one {q d : ℕ} (G : Fin q → Fin d → Bool) (i : Fin q) (j : Fin d) :
    edgeInd G i j ≤ 1 := by unfold edgeInd; split_ifs <;> norm_num

/-- Group edge indicator `𝟙{Q ∼ j} = max_{i ∈ Q} 𝟙{i ∼ j}` (`1` iff some `i ∈ Q` insures `j`). -/
def groupEdgeInd {q d : ℕ} (Q : Finset (Fin q)) (G : Fin q → Fin d → Bool) (j : Fin d) : ℝ :=
  if ∃ i ∈ Q, G i j = true then 1 else 0

theorem groupEdgeInd_def {q d : ℕ} (Q : Finset (Fin q)) (G : Fin q → Fin d → Bool) (j : Fin d) :
    groupEdgeInd Q G j = if ∃ i ∈ Q, G i j = true then 1 else 0 := rfl

theorem groupEdgeInd_nonneg {q d : ℕ} (Q : Finset (Fin q)) (G : Fin q → Fin d → Bool) (j : Fin d) :
    0 ≤ groupEdgeInd Q G j := by unfold groupEdgeInd; split_ifs <;> norm_num

theorem groupEdgeInd_le_one {q d : ℕ} (Q : Finset (Fin q)) (G : Fin q → Fin d → Bool) (j : Fin d) :
    groupEdgeInd Q G j ≤ 1 := by unfold groupEdgeInd; split_ifs <;> norm_num

theorem groupEdgeInd_eq_zero_iff {q d : ℕ} (Q : Finset (Fin q)) (G : Fin q → Fin d → Bool)
    (j : Fin d) : groupEdgeInd Q G j = 0 ↔ ∀ i ∈ Q, G i j = false := by
  unfold groupEdgeInd
  split_ifs with h
  · simp only [one_ne_zero, false_iff, not_forall, Bool.not_eq_false]
    obtain ⟨i, hi, hG⟩ := h
    exact ⟨i, hi, hG⟩
  · push Not at h; simp only [true_iff]; intro i hi; exact Bool.eq_false_iff.mpr (h i hi)

theorem groupEdgeInd_eq_one_iff {q d : ℕ} (Q : Finset (Fin q)) (G : Fin q → Fin d → Bool)
    (j : Fin d) : groupEdgeInd Q G j = 1 ↔ ∃ i ∈ Q, G i j = true := by
  unfold groupEdgeInd
  split_ifs with h <;> simp [h]

/-- Canonical proportional-weight scaling constant `r^Q = (min_j μ_j) / (q - |Q| + 1)`
(`\eqref{rQ}`). -/
def canonicalPropWeightScale (params : RiskParams) (Q : Finset (Fin params.q)) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty params.mu) / ((params.q - Q.card + 1 : ℕ) : ℝ)

theorem canonicalPropWeightScale_pos (params : RiskParams) (Q : Finset (Fin params.q)) :
    0 < canonicalPropWeightScale params Q := by
  unfold canonicalPropWeightScale
  refine div_pos ?_ (Nat.cast_pos.mpr (by omega))
  rw [Finset.lt_inf'_iff]
  intro j _
  exact params.hmu j

theorem canonicalPropWeightScale_mul_le_mu (params : RiskParams) (Q : Finset (Fin params.q))
    (j : Fin params.d) :
    canonicalPropWeightScale params Q * ((params.q - Q.card + 1 : ℕ) : ℝ) ≤ params.mu j := by
  unfold canonicalPropWeightScale
  have hden : ((params.q - Q.card + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_cancel₀ _ hden]
  exact Finset.inf'_le params.mu (Finset.mem_univ j)

/-- Proportional weight `W^i_j = (𝟙{Q ∼ j} r^Q) / (∑_{k ∈ Q} 𝟙{k ∼ j} μ_j)` with `0 / 0 = 0`. -/
def propWeight (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) (_i : Fin params.q) (j : Fin params.d) : ℝ :=
  (groupEdgeInd Q G j * rQ) / ((∑ k ∈ Q, edgeInd G k j) * params.mu j)

theorem propWeight_def (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) (i : Fin params.q) (j : Fin params.d) :
    propWeight params rQ Q G i j =
      (groupEdgeInd Q G j * rQ) / ((∑ k ∈ Q, edgeInd G k j) * params.mu j) := rfl

/-- Weighted adjacency matrix entry `A^i_j = 𝟙{i ∼ j} W^i_j`. -/
def weightedAdj (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) (i : Fin params.q) (j : Fin params.d) : ℝ :=
  edgeInd G i j * propWeight params rQ Q G i j

/-- Total proportional weight assigned to group `Q` on object `j` equals
`𝟙{Q ∼ j} r^Q / μ_j`. -/
theorem sum_group_weightedAdj_eq (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) (j : Fin params.d) :
    ∑ i ∈ Q, weightedAdj params rQ Q G i j = groupEdgeInd Q G j * rQ / params.mu j := by
  by_cases hQ : ∃ i ∈ Q, G i j = true
  · have h1 : groupEdgeInd Q G j = 1 := (groupEdgeInd_eq_one_iff Q G j).mpr hQ
    obtain ⟨i₀, hi₀Q, hi₀G⟩ := hQ
    have hsum_pos : 0 < ∑ k ∈ Q, edgeInd G k j := by
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = edgeInd G i₀ j := (edgeInd_true G i₀ j hi₀G).symm
        _ ≤ ∑ k ∈ Q, edgeInd G k j :=
            Finset.single_le_sum (fun k _ ↦ edgeInd_nonneg G k j) hi₀Q
    simp only [weightedAdj, propWeight, h1, one_mul, ← Finset.sum_mul]
    rw [mul_div_assoc', div_mul_eq_div_div, mul_div_cancel_left₀ _ hsum_pos.ne']
  · have h0 : groupEdgeInd Q G j = 0 := by
      rw [groupEdgeInd_eq_zero_iff]
      push Not at hQ
      exact fun i hi ↦ Bool.eq_false_iff.mpr (hQ i hi)
    simp [weightedAdj, propWeight, h0]

/-- Verification of `\eqref{weightcondition}`: for `0 ≤ r^Q ≤ canonicalPropWeightScale params Q`,
the total weight `∑_{i=1}^q A^i_j` on every object `j` lies in `[0, 1]`. -/
theorem sum_weightedAdj_nonneg (params : RiskParams) {rQ : ℝ} (hrQ : 0 ≤ rQ)
    (Q : Finset (Fin params.q)) (G : Fin params.q → Fin params.d → Bool) (j : Fin params.d) :
    0 ≤ ∑ i : Fin params.q, weightedAdj params rQ Q G i j := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (edgeInd_nonneg G i j) ?_
  unfold propWeight
  exact div_nonneg (mul_nonneg (groupEdgeInd_nonneg Q G j) hrQ)
    (mul_nonneg (Finset.sum_nonneg fun k _ ↦ edgeInd_nonneg G k j) (params.hmu j).le)

theorem sum_weightedAdj_le_one (params : RiskParams) {rQ : ℝ} (hrQ_nonneg : 0 ≤ rQ)
    {Q : Finset (Fin params.q)} (hrQ_le : rQ ≤ canonicalPropWeightScale params Q)
    (G : Fin params.q → Fin params.d → Bool) (j : Fin params.d) :
    ∑ i : Fin params.q, weightedAdj params rQ Q G i j ≤ 1 := by
  by_cases hQ : ∃ i ∈ Q, G i j = true
  · have h1 : groupEdgeInd Q G j = 1 := (groupEdgeInd_eq_one_iff Q G j).mpr hQ
    set mQ : ℕ := (Q.filter fun k ↦ G k j = true).card
    set mAll : ℕ := (Finset.univ.filter fun i : Fin params.q ↦ G i j = true).card
    have hmQ_pos : 1 ≤ mQ := by
      obtain ⟨i₀, hi₀Q, hi₀G⟩ := hQ
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀Q, hi₀G⟩⟩
    have hsumQ_eq : ∑ k ∈ Q, edgeInd G k j = (mQ : ℝ) := by
      simp [mQ, edgeInd, Finset.sum_boole]
    have hsumAll_eq : ∑ i : Fin params.q, edgeInd G i j = (mAll : ℝ) := by
      simp [mAll, edgeInd, Finset.sum_boole]
    have hmAll_le : mAll ≤ params.q - Q.card + mQ := by
      have hsub : Finset.univ.filter (fun i : Fin params.q ↦ G i j = true) ⊆
          (Finset.univ \ Q) ∪ Q.filter (fun k ↦ G k j = true) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hiQ : i ∈ Q
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiQ, hi⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiQ⟩)
      have hcard_sdiff : (Finset.univ \ Q).card = params.q - Q.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin]
      calc mAll ≤ ((Finset.univ \ Q) ∪ Q.filter (fun k ↦ G k j = true)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ \ Q).card + mQ := Finset.card_union_le _ _
        _ = params.q - Q.card + mQ := by rw [hcard_sdiff]
    have hratio : (mAll : ℝ) ≤ (mQ : ℝ) * ((params.q - Q.card + 1 : ℕ) : ℝ) := by
      have hnat : mAll ≤ mQ * (params.q - Q.card + 1) := by
        have h1' : (mQ - 1) * (params.q - Q.card) ≥ 0 := Nat.zero_le _
        have hcardQ : Q.card ≤ params.q := by
          simpa using Finset.card_le_univ Q
        nlinarith
      exact_mod_cast hnat
    have hmQ_pos_real : (0 : ℝ) < mQ := Nat.cast_pos.mpr hmQ_pos
    have hmu_pos : 0 < params.mu j := params.hmu j
    have hbound_rQ : rQ * ((params.q - Q.card + 1 : ℕ) : ℝ) ≤ params.mu j :=
      (mul_le_mul_of_nonneg_right hrQ_le (Nat.cast_nonneg _)).trans
        (canonicalPropWeightScale_mul_le_mu params Q j)
    simp only [weightedAdj, propWeight, h1, one_mul, ← Finset.sum_mul, hsumAll_eq, hsumQ_eq]
    rw [mul_div_assoc', div_le_one (mul_pos hmQ_pos_real hmu_pos)]
    calc (mAll : ℝ) * rQ ≤ ((mQ : ℝ) * ((params.q - Q.card + 1 : ℕ) : ℝ)) * rQ :=
          mul_le_mul_of_nonneg_right hratio hrQ_nonneg
      _ = (mQ : ℝ) * (rQ * ((params.q - Q.card + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (mQ : ℝ) * params.mu j := mul_le_mul_of_nonneg_left hbound_rQ hmQ_pos_real.le
  · have h0 : groupEdgeInd Q G j = 0 := by
      rw [groupEdgeInd_eq_zero_iff]
      push Not at hQ
      exact fun i hi ↦ Bool.eq_false_iff.mpr (hQ i hi)
    simp [weightedAdj, propWeight, h0]

/-! ### 2. Network Pollaczek–Khintchine Parameter and `{P^Q < 1}` Characterization -/

/-- Univariate load ratio `ρ_j = λ μ_j / c_j` for object `j`. -/
def objectLoadRatio (params : RiskParams) (j : Fin params.d) : ℝ :=
  params.lam * params.mu j / params.c j

theorem objectLoadRatio_def (params : RiskParams) (j : Fin params.d) :
    objectLoadRatio params j = params.lam * params.mu j / params.c j := rfl

theorem objectLoadRatio_pos (params : RiskParams) (j : Fin params.d) :
    0 < objectLoadRatio params j :=
  div_pos (mul_pos params.hlam (params.hmu j)) (params.hc j)

/-- Inverse univariate load ratio `ξ_j = 1 / ρ_j = c_j / (λ μ_j)` for object `j`. -/
def invObjectLoadRatio (params : RiskParams) (j : Fin params.d) : ℝ :=
  params.c j / (params.lam * params.mu j)

theorem invObjectLoadRatio_def (params : RiskParams) (j : Fin params.d) :
    invObjectLoadRatio params j = params.c j / (params.lam * params.mu j) := rfl

theorem invObjectLoadRatio_pos (params : RiskParams) (j : Fin params.d) :
    0 < invObjectLoadRatio params j :=
  div_pos (params.hc j) (mul_pos params.hlam (params.hmu j))

theorem invObjectLoadRatio_eq_inv (params : RiskParams) (j : Fin params.d) :
    invObjectLoadRatio params j = (objectLoadRatio params j)⁻¹ := by
  simp [invObjectLoadRatio, objectLoadRatio, inv_div]

/-- Network Pollaczek–Khintchine random variable `P^Q` (`\eqref{ruinparameter}`), evaluated on a
bipartite graph realisation `G : Fin q → Fin d → Bool` (with `0 / 0 = 0`). -/
def networkPKParam (params : RiskParams) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) : ℝ :=
  params.lam * (∑ j : Fin params.d, groupEdgeInd Q G j) /
    (∑ j : Fin params.d, groupEdgeInd Q G j * params.c j / params.mu j)

theorem networkPKParam_def (params : RiskParams) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) :
    networkPKParam params Q G =
      params.lam * (∑ j : Fin params.d, groupEdgeInd Q G j) /
        (∑ j : Fin params.d, groupEdgeInd Q G j * params.c j / params.mu j) := rfl

/-- Equivalent form `P^Q = (∑_j I_j) / (∑_j ξ_j I_j)` in terms of `ξ_j = c_j / (λ μ_j)`
(``). -/
theorem networkPKParam_eq_sum_invObjectLoadRatio (params : RiskParams)
    (Q : Finset (Fin params.q)) (G : Fin params.q → Fin params.d → Bool) :
    networkPKParam params Q G =
      (∑ j : Fin params.d, groupEdgeInd Q G j) /
        (∑ j : Fin params.d, invObjectLoadRatio params j * groupEdgeInd Q G j) := by
  have hlam_ne : params.lam ≠ 0 := params.hlam.ne'
  have hden : ∑ j : Fin params.d, invObjectLoadRatio params j * groupEdgeInd Q G j =
      (∑ j : Fin params.d, groupEdgeInd Q G j * params.c j / params.mu j) / params.lam := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [invObjectLoadRatio]
    field_simp [hlam_ne, (params.hmu j).ne']
  unfold networkPKParam
  rw [hden, div_div_eq_mul_div, mul_comm params.lam]

theorem networkPKParam_nonneg (params : RiskParams) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) :
    0 ≤ networkPKParam params Q G := by
  rw [networkPKParam_eq_sum_invObjectLoadRatio]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ groupEdgeInd_nonneg Q G j)
    (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (invObjectLoadRatio_pos params j).le (groupEdgeInd_nonneg Q G j))

/-- Exact characterization of `{P^Q < 1}`: either `Q` has no incident edges (`∀ j, I_j = 0`, so
`P^Q = 0 < 1`) or `0 < ∑_j (ξ_j - 1) I_j`. -/
theorem networkPKParam_lt_one_iff (params : RiskParams) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) :
    networkPKParam params Q G < 1 ↔
      (∀ j : Fin params.d, groupEdgeInd Q G j = 0) ∨
        0 < ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) * groupEdgeInd Q G j := by
  rw [networkPKParam_eq_sum_invObjectLoadRatio]
  by_cases hall : ∀ j : Fin params.d, groupEdgeInd Q G j = 0
  · simp [hall]
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hI_pos : 0 < ∑ j : Fin params.d, groupEdgeInd Q G j := by
      have hj₀_pos : 0 < groupEdgeInd Q G j₀ :=
        lt_of_le_of_ne (groupEdgeInd_nonneg Q G j₀) (Ne.symm hj₀)
      calc (0 : ℝ) < groupEdgeInd Q G j₀ := hj₀_pos
        _ ≤ ∑ j : Fin params.d, groupEdgeInd Q G j :=
            Finset.single_le_sum (fun j _ ↦ groupEdgeInd_nonneg Q G j) (Finset.mem_univ j₀)
    have hden_pos : 0 < ∑ j : Fin params.d, invObjectLoadRatio params j * groupEdgeInd Q G j := by
      have hj₀_pos : 0 < groupEdgeInd Q G j₀ :=
        lt_of_le_of_ne (groupEdgeInd_nonneg Q G j₀) (Ne.symm hj₀)
      calc (0 : ℝ) < invObjectLoadRatio params j₀ * groupEdgeInd Q G j₀ :=
            mul_pos (invObjectLoadRatio_pos params j₀) hj₀_pos
        _ ≤ ∑ j : Fin params.d, invObjectLoadRatio params j * groupEdgeInd Q G j :=
            Finset.single_le_sum (fun j _ ↦
              mul_nonneg (invObjectLoadRatio_pos params j).le (groupEdgeInd_nonneg Q G j))
              (Finset.mem_univ j₀)
    rw [div_lt_one hden_pos]
    have hdiff : (∑ j : Fin params.d, (invObjectLoadRatio params j - 1) * groupEdgeInd Q G j) =
        (∑ j : Fin params.d, invObjectLoadRatio params j * groupEdgeInd Q G j) -
          (∑ j : Fin params.d, groupEdgeInd Q G j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hnot : ¬(∀ j : Fin params.d, groupEdgeInd Q G j = 0) := by
      push Not; exact ⟨j₀, hj₀⟩
    simp only [hnot, false_or, hdiff, sub_pos]

/-- Sandwich inclusion `{∑_j (ξ_j - 1) I_j > 0} ⊆ {P^Q < 1}`. -/
theorem sum_invObjectLoadRatio_sub_one_pos_imp_lt_one (params : RiskParams)
    (Q : Finset (Fin params.q)) (G : Fin params.q → Fin params.d → Bool)
    (h : 0 < ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) * groupEdgeInd Q G j) :
    networkPKParam params Q G < 1 :=
  (networkPKParam_lt_one_iff params Q G).mpr (Or.inr h)

/-- Sandwich inclusion `{P^Q < 1} ⊆ {∑_j (ξ_j - 1) I_j ≥ 0}`. -/
theorem networkPKParam_lt_one_imp_sum_nonneg (params : RiskParams)
    (Q : Finset (Fin params.q)) (G : Fin params.q → Fin params.d → Bool)
    (h : networkPKParam params Q G < 1) :
    0 ≤ ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) * groupEdgeInd Q G j := by
  rcases (networkPKParam_lt_one_iff params Q G).mp h with hall | hpos
  · simp [hall]
  · exact hpos.le

/-! ### 3. Cramér–Lundberg Risk Processes and Portfolio Losses -/

/-- Sample space `(ΔT_{j, k}, X_{j, k})_{j ∈ Fin d, k ∈ ℕ}` of independent Cramér–Lundberg
inter-arrival times and claim sizes across all objects `j`. -/
abbrev RiskOmega (d : ℕ) := Fin d → ℕ → ℝ × ℝ

/-- Product measure of independent Poisson arrival processes (`expMeasure lam`) and i.i.d.
exponential claim sizes (`expMeasure (mu j)⁻¹`) across objects `j : Fin d`. -/
def riskProcessMeasure (params : RiskParams) : Measure (RiskOmega params.d) :=
  Measure.pi fun j : Fin params.d ↦
    Measure.infinitePi fun _ : ℕ ↦
      (expMeasure params.lam).prod (expMeasure (params.mu j)⁻¹)

theorem riskProcessMeasure_def (params : RiskParams) :
    riskProcessMeasure params =
      Measure.pi fun j : Fin params.d ↦
        Measure.infinitePi fun _ : ℕ ↦
          (expMeasure params.lam).prod (expMeasure (params.mu j)⁻¹) := rfl

instance isProbabilityMeasure_riskProcessMeasure (params : RiskParams) :
    IsProbabilityMeasure (riskProcessMeasure params) := by
  have h1 : ∀ j : Fin params.d, IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦
        (expMeasure params.lam).prod (expMeasure (params.mu j)⁻¹)) := by
    intro j
    have _ := isProbabilityMeasure_expMeasure params.hlam
    have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr (params.hmu j))
    infer_instance
  unfold riskProcessMeasure
  infer_instance

/-- Arrival epoch `T_{j, k} = ∑_{m < k} ΔT_{j, m}` of the `k`-th claim on object `j`. -/
def objectArrivalEpoch {d : ℕ} (ω : RiskOmega d) (j : Fin d) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k, (ω j m).1

theorem objectArrivalEpoch_def {d : ℕ} (ω : RiskOmega d) (j : Fin d) (k : ℕ) :
    objectArrivalEpoch ω j k = ∑ m ∈ Finset.range k, (ω j m).1 := rfl

/-- Poisson claim counting process `N_j(t) = sup {k : ℕ | T_{j, k} ≤ t}` for object `j`. -/
def objectPoissonCount {d : ℕ} (ω : RiskOmega d) (j : Fin d) (t : ℝ) : ℕ :=
  sSup {k : ℕ | objectArrivalEpoch ω j k ≤ t}

theorem objectPoissonCount_def {d : ℕ} (ω : RiskOmega d) (j : Fin d) (t : ℝ) :
    objectPoissonCount ω j t = sSup {k : ℕ | objectArrivalEpoch ω j k ≤ t} := rfl

/-- Insurance risk process `V_j(t) = ∑_{k=1}^{N_j(t)} X_j(k) - c_j t` for object `j`
(`model_setting.tex`, line 3). -/
def objectRiskProcess (params : RiskParams) (ω : RiskOmega params.d) (j : Fin params.d)
    (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 (objectPoissonCount ω j t), (ω j (k - 1)).2) - params.c j * t

theorem objectRiskProcess_def (params : RiskParams) (ω : RiskOmega params.d) (j : Fin params.d)
    (t : ℝ) :
    objectRiskProcess params ω j t =
      (∑ k ∈ Finset.Icc 1 (objectPoissonCount ω j t), (ω j (k - 1)).2) -
        params.c j * t := rfl

/-- Agent `i`'s portfolio loss process `R^{(i)}(t) = ∑_{j=1}^d A^i_j V_j(t)`
(`model_setting.tex`, line 53). -/
def agentPortfolioProcess (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) (ω : RiskOmega params.d) (i : Fin params.q)
    (t : ℝ) : ℝ :=
  ∑ j : Fin params.d, weightedAdj params rQ Q G i j * objectRiskProcess params ω j t

theorem agentPortfolioProcess_def (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (G : Fin params.q → Fin params.d → Bool) (ω : RiskOmega params.d) (i : Fin params.q)
    (t : ℝ) :
    agentPortfolioProcess params rQ Q G ω i t =
      ∑ j : Fin params.d, weightedAdj params rQ Q G i j * objectRiskProcess params ω j t := rfl

end Papers.arxiv_2104_05041
