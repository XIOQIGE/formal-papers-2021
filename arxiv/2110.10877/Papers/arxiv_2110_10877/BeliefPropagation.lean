module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaka Sakata, Yoshiyuki Kabashima,
   "Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing",
   arXiv:2110.10877, https://arxiv.org/abs/2110.10877, DOI:
   https://doi.org/10.1109/tit.2023.3276696. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10877.DecisionTheory

import Mathlib.Tactic.Linter.Style

/-!
# Belief Propagation Algorithm, Matrix Representation, and Exactness on Disjoint Pools

Belief propagation (BP) message passing on the group-testing factor graph,
exact reduction of the two-state sum-product updates to Bernoulli cavity combiners, matrix-form BP
(`Algorithm 2`), and unconditional exactness of BP marginals and Bayes
factors on pairwise-disjoint active pools from Section V-A of Ayaka Sakata and Yoshiyuki Kabashima,
*Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing*, `arXiv:2110.10877`
(`GT_ROC_IEEE_arxiv.tex`, ll. 1308--1498):

1. **Channel parameter helpers & Bernoulli message normalization (`bpChannelU`, `bpChannelW`,
   `bernoulliMessage`, `bpFactorToVarUnnorm`)**: exact sum-product derivation of the F-cavity and
   V-cavity updates (Eqs. (55)--(62)).
2. **Synchronous BP iteration, marginal, and Bayes factor (`bpItemToPoolStep`, `bpPoolToItemStep`,
   `bpTrajectory`, `bpMarginal`, `bpBayesFactor`)**: `(0, 1)` range preservation and exact
   posterior-to-prior odds factorization.
3. **Matrix-form BP (`Algorithm 2`)**: Hadamard/column-product update
   operators (`bpGraphIndicator`, `bpColProd`, `bpMatrixPoolStep`, `bpMatrixItemStep`,
   `bpMatrixMarginal`) and entrywise equivalence to edge-level BP.
4. **Exactness on disjoint active pools & `disjointPooling42` benchmark**: proof that one BP pass
   recovers `posteriorMarginal` and `groupTestBayesFactor` whenever active pools are pairwise
   disjoint, instantiated at `(N = 4, K = 2, M = 2, C = 1)`.

## Main declarations

* `Papers.arxiv_2110_10877.bpChannelU`, `Papers.arxiv_2110_10877.bpChannelW`,
  `Papers.arxiv_2110_10877.bernoulliMessage`, `Papers.arxiv_2110_10877.bpFactorToVarUnnorm`,
  `Papers.arxiv_2110_10877.bpFactorToVar_normalize_eq_cavityPoolCombine`,
  `Papers.arxiv_2110_10877.bpVarToFactor_normalize_eq_cavityItemCombine`
* `Papers.arxiv_2110_10877.bpItemToPoolStep`, `Papers.arxiv_2110_10877.bpPoolToItemStep`,
  `Papers.arxiv_2110_10877.bpTrajectory`, `Papers.arxiv_2110_10877.bpStandardInit`,
  `Papers.arxiv_2110_10877.bpMarginal`, `Papers.arxiv_2110_10877.bpBayesFactor`,
  `Papers.arxiv_2110_10877.bpMarginal_odds_div_prior_odds`
* `Papers.arxiv_2110_10877.bpGraphIndicator`, `Papers.arxiv_2110_10877.bpColProd`,
  `Papers.arxiv_2110_10877.bpMatrixPoolStep`, `Papers.arxiv_2110_10877.bpMatrixItemStep`,
  `Papers.arxiv_2110_10877.bpMatrixMarginal`,
  `Papers.arxiv_2110_10877.bpMatrixPoolStep_eq_bpPoolToItemStep`,
  `Papers.arxiv_2110_10877.bpMatrixItemStep_eq_bpItemToPoolStep`,
  `Papers.arxiv_2110_10877.bpMatrixMarginal_eq_bpMarginal`
* `Papers.arxiv_2110_10877.bpMarginal_eq_posteriorMarginal_of_pairwiseDisjoint`,
  `Papers.arxiv_2110_10877.bpBayesFactor_eq_groupTestBayesFactor_of_pairwiseDisjoint`,
  `Papers.arxiv_2110_10877.bpMarginal_disjointPooling42_zero`,
  `Papers.arxiv_2110_10877.bpMarginal_disjointPooling42_two`

## Source correspondence

* `GT_ROC_IEEE_arxiv.tex` (Sec. V, Sec. V-A,
  ll. 1308--1498):
  - Fig. 6, Eq. (62) (ll. 1314--1411): `bpChannelU`, `bpChannelW`,
    `bernoulliMessage`, `bpFactorToVarUnnorm`, `bpFactorToVar_normalize_eq_cavityPoolCombine`,
    `bpVarToFactor_normalize_eq_cavityItemCombine`.
  - Eq. (64), Eq. (65) (ll. 1418--1436): `bpItemToPoolStep`,
    `bpPoolToItemStep`, `bpMarginal`, `bpBayesFactor`, `bpMarginal_odds_div_prior_odds`.
  - Algorithm 2 (ll. 1446--1497): `bpGraphIndicator`, `bpColProd`,
    `bpMatrixPoolStep`, `bpMatrixItemStep`, `bpMatrixMarginal`,
    `bpMatrixPoolStep_eq_bpPoolToItemStep`, `bpMatrixItemStep_eq_bpItemToPoolStep`,
    `bpMatrixMarginal_eq_bpMarginal`.

## Formalization Notes

None (in Algorithm 2, l. 1487 writes $\bm{Q}^{(t)}_\pm$ for $\widetilde{\bm{Q}}^{(t)}_\pm$
defined on ll. 1484--1485, which is formalized directly via the column-product operators).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2110_10877

/-! ### 1. Channel Parameters and Two-State Bernoulli Sum-Product Normalization -/

section SumProduct

/-- Active-pool outcome channel factor $U_\nu = p_{\mathrm{TP}} y_\nu + (1 - p_{\mathrm{TP}})
(1 - y_\nu)$ (Eq. (62), l. 1409). -/
def bpChannelU (pTP : ℝ) (yν : Bool) : ℝ :=
  pTP * boolReal yν + (1 - pTP) * (1 - boolReal yν)
theorem bpChannelU_def (pTP : ℝ) (yν : Bool) :
    bpChannelU pTP yν = pTP * boolReal yν + (1 - pTP) * (1 - boolReal yν) := by rfl
@[simp] theorem bpChannelU_true (pTP : ℝ) : bpChannelU pTP true = pTP := by simp [bpChannelU]
@[simp] theorem bpChannelU_false (pTP : ℝ) : bpChannelU pTP false = 1 - pTP := by simp [bpChannelU]
theorem bpChannelU_eq_ite (pTP : ℝ) (yν : Bool) :
    bpChannelU pTP yν = if yν then pTP else 1 - pTP := by cases yν <;> simp
theorem bpChannelU_pos {pTP : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (yν : Bool) :
    0 < bpChannelU pTP yν := by cases yν <;> simp <;> linarith

/-- Inactive-pool outcome channel factor $W_\nu = p_{\mathrm{FP}} y_\nu + (1 - p_{\mathrm{FP}})
(1 - y_\nu)$ (l. 1410). -/
def bpChannelW (pFP : ℝ) (yν : Bool) : ℝ :=
  pFP * boolReal yν + (1 - pFP) * (1 - boolReal yν)
theorem bpChannelW_def (pFP : ℝ) (yν : Bool) :
    bpChannelW pFP yν = pFP * boolReal yν + (1 - pFP) * (1 - boolReal yν) := by rfl
@[simp] theorem bpChannelW_true (pFP : ℝ) : bpChannelW pFP true = pFP := by simp [bpChannelW]
@[simp] theorem bpChannelW_false (pFP : ℝ) : bpChannelW pFP false = 1 - pFP := by simp [bpChannelW]
theorem bpChannelW_eq_ite (pFP : ℝ) (yν : Bool) :
    bpChannelW pFP yν = if yν then pFP else 1 - pFP := by cases yν <;> simp
theorem bpChannelW_pos {pFP : ℝ} (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (yν : Bool) :
    0 < bpChannelW pFP yν := by cases yν <;> simp <;> linarith

/-- On an active pool `c ν = true`, `poolTestProb` reduces to `bpChannelU` when `poolOrState ν x`
is `true` and `bpChannelW` otherwise. -/
theorem poolTestProb_of_active (pTP pFP : ℝ) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {ν : GroupTestingPool N K} (hc : c ν = true) (yν : Bool) (x : Fin N → Bool) :
    poolTestProb pTP pFP c ν yν x =
      if poolOrState ν x then bpChannelU pTP yν else bpChannelW pFP yν := by
  simp only [poolTestProb_def, hc, ↓reduceIte, bpChannelU_eq_ite, bpChannelW_eq_ite]

/-- Bernoulli message distribution $p(x) = (1 - m)(1 - x) + m x$ on `x : Bool` (ll. 1393--1394). -/
def bernoulliMessage (m : ℝ) (x : Bool) : ℝ :=
  (1 - m) * (1 - boolReal x) + m * boolReal x
theorem bernoulliMessage_def (m : ℝ) (x : Bool) :
    bernoulliMessage m x = (1 - m) * (1 - boolReal x) + m * boolReal x := by rfl
@[simp] theorem bernoulliMessage_false (m : ℝ) : bernoulliMessage m false = 1 - m := by
  simp [bernoulliMessage]
@[simp] theorem bernoulliMessage_true (m : ℝ) : bernoulliMessage m true = m := by
  simp [bernoulliMessage]
theorem bernoulliMessage_false_add_true (m : ℝ) :
    bernoulliMessage m false + bernoulliMessage m true = 1 := by simp

private lemma sum_prod_bernoulliMessage {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    (∑ x : ι → Bool, ∏ j : ι, bernoulliMessage (q j) (x j)) = 1 := by
  rw [← Fintype.prod_sum (fun j b ↦ bernoulliMessage (q j) b)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [Fintype.sum_bool, add_comm, bernoulliMessage_false_add_true]

/-- Unnormalized two-state factor-to-variable sum-product message (Eq. (55),
l. 1356) summing over $\bm{x}_{(\nu) \setminus i}$. -/
noncomputable def bpFactorToVarUnnorm (pTP pFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c)
    (m : Fin N → GroupTestingPool N K → ℝ)
    (ν : GroupTestingPool N K) (i : Fin N) (xi : Bool) : ℝ :=
  ∑ xSub : {j // j ∈ (poolItems ν).erase i} → Bool,
    (let orVal := xi || decide (∃ j, xSub j = true)
     (if c ν then if orVal then bpChannelU pTP (y.1 ν) else bpChannelW pFP (y.1 ν)
      else if y.1 ν then 0 else 1) *
       ∏ j : {j // j ∈ (poolItems ν).erase i}, bernoulliMessage (m j.1 ν) (xSub j))

/-- At `xi = true`, `bpFactorToVarUnnorm` on an active pool equals `bpChannelU pTP (y.1 ν)`. -/
theorem bpFactorToVarUnnorm_true (pTP pFP : ℝ) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    (y : TestOutcome c) (m : Fin N → GroupTestingPool N K → ℝ)
    {ν : GroupTestingPool N K} (hc : c ν = true) (i : Fin N) :
    bpFactorToVarUnnorm pTP pFP c y m ν i true = bpChannelU pTP (y.1 ν) := by
  simp only [bpFactorToVarUnnorm, Bool.true_or, hc, ↓reduceIte, ← Finset.mul_sum,
    sum_prod_bernoulliMessage, mul_one]

/-- At `xi = false`, `bpFactorToVarUnnorm` on an active pool splits into the all-zero and
at-least-one-defective cavity terms. -/
theorem bpFactorToVarUnnorm_false (pTP pFP : ℝ) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    (y : TestOutcome c) (m : Fin N → GroupTestingPool N K → ℝ)
    {ν : GroupTestingPool N K} (hc : c ν = true) (i : Fin N) :
    bpFactorToVarUnnorm pTP pFP c y m ν i false =
      bpChannelU pTP (y.1 ν) *
          (1 - ∏ j : {j // j ∈ (poolItems ν).erase i}, (1 - m j.1 ν)) +
        bpChannelW pFP (y.1 ν) *
          ∏ j : {j // j ∈ (poolItems ν).erase i}, (1 - m j.1 ν) := by
  classical
  let xZero : {j // j ∈ (poolItems ν).erase i} → Bool := fun _ ↦ false
  have hsum1 : (∑ xSub : {j // j ∈ (poolItems ν).erase i} → Bool,
      ∏ j : {j // j ∈ (poolItems ν).erase i}, bernoulliMessage (m j.1 ν) (xSub j)) = 1 :=
    sum_prod_bernoulliMessage (fun j : {j // j ∈ (poolItems ν).erase i} ↦ m j.1 ν)
  have hzeroProd : (∏ j : {j // j ∈ (poolItems ν).erase i},
      bernoulliMessage (m j.1 ν) (xZero j)) =
      ∏ j : {j // j ∈ (poolItems ν).erase i}, (1 - m j.1 ν) := by
    refine Finset.prod_congr rfl fun (j : {j // j ∈ (poolItems ν).erase i}) _ ↦ ?_
    simp [xZero]
  have hdiff : ∀ xSub : {j // j ∈ (poolItems ν).erase i} → Bool,
      (if decide (∃ j, xSub j = true) then bpChannelU pTP (y.1 ν) else bpChannelW pFP (y.1 ν)) *
          (∏ j : {j // j ∈ (poolItems ν).erase i}, bernoulliMessage (m j.1 ν) (xSub j)) -
        bpChannelU pTP (y.1 ν) *
          (∏ j : {j // j ∈ (poolItems ν).erase i}, bernoulliMessage (m j.1 ν) (xSub j)) =
      if xSub = xZero then
        (bpChannelW pFP (y.1 ν) - bpChannelU pTP (y.1 ν)) *
          ∏ j : {j // j ∈ (poolItems ν).erase i}, bernoulliMessage (m j.1 ν) (xZero j)
      else 0 := fun xSub ↦ by
    by_cases hx : xSub = xZero
    · subst hx
      simp [xZero]; ring
    · have hex : ∃ j, xSub j = true := by
        by_contra hno; push Not at hno
        exact hx (funext fun j ↦ Bool.eq_false_iff.mpr (hno j))
      simp [hx, hex]
  have hsub : bpFactorToVarUnnorm pTP pFP c y m ν i false - bpChannelU pTP (y.1 ν) =
      (bpChannelW pFP (y.1 ν) - bpChannelU pTP (y.1 ν)) *
        ∏ j : {j // j ∈ (poolItems ν).erase i}, (1 - m j.1 ν) := by
    conv_lhs => rw [← mul_one (bpChannelU pTP (y.1 ν)), ← hsum1, Finset.mul_sum]
    simp only [bpFactorToVarUnnorm, Bool.false_or, hc, ← Finset.sum_sub_distrib, hdiff,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hzeroProd]
  linarith

/-- Normalizing the two-state factor-to-variable message Eq. (55) produces
`cavityPoolCombine` (Eq. (50), ll. 1402--1406). -/
theorem bpFactorToVar_normalize_eq_cavityPoolCombine (pTP pFP : ℝ) {N K : ℕ}
    {c : GroupTestingPool N K → Bool} (y : TestOutcome c)
    (m : Fin N → GroupTestingPool N K → ℝ) {ν : GroupTestingPool N K} (hc : c ν = true)
    (i : Fin N) :
    bpFactorToVarUnnorm pTP pFP c y m ν i true /
        (bpFactorToVarUnnorm pTP pFP c y m ν i false +
          bpFactorToVarUnnorm pTP pFP c y m ν i true) =
      cavityPoolCombine (bpChannelU pTP (y.1 ν)) (bpChannelW pFP (y.1 ν))
        (fun j : {j // j ∈ (poolItems ν).erase i} ↦ m j.1 ν) := by
  rw [bpFactorToVarUnnorm_true pTP pFP y m hc i, bpFactorToVarUnnorm_false pTP pFP y m hc i,
    cavityPoolCombine_eq_div_add]
  congr 1; ring

/-- Normalizing the two-state variable-to-factor message Eq. (56) (l. 1357)
produces `cavityItemCombine` (ll. 1400--1401). -/
theorem bpVarToFactor_normalize_eq_cavityItemCombine (θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (mTilde : GroupTestingPool N K → Fin N → ℝ)
    (i : Fin N) (ν : GroupTestingPool N K) :
    (bernoulliMessage θ true *
        ∏ η ∈ (activeItemPools c i).erase ν, bernoulliMessage (mTilde η i) true) /
      ((bernoulliMessage θ false *
          ∏ η ∈ (activeItemPools c i).erase ν, bernoulliMessage (mTilde η i) false) +
        (bernoulliMessage θ true *
          ∏ η ∈ (activeItemPools c i).erase ν, bernoulliMessage (mTilde η i) true)) =
      cavityItemCombine θ
        (fun η : {η // η ∈ (activeItemPools c i).erase ν} ↦ mTilde η.1 i) := by
  simp only [bernoulliMessage_true, bernoulliMessage_false, cavityItemCombine_def]
  rw [Finset.prod_coe_sort ((activeItemPools c i).erase ν) (fun η ↦ mTilde η i),
    Finset.prod_coe_sort ((activeItemPools c i).erase ν) (fun η ↦ 1 - mTilde η i)]

end SumProduct

/-! ### 2. Synchronous BP Updates, Marginals, and Bayes Factors -/

section BpIteration

/-- F-cavity variable-to-pool BP update $m_{i \to \nu}^{(t)}$ (ll. 1400--1401), zeroed off active
edges `c ν ∧ i ∈ poolItems ν`. -/
noncomputable def bpItemToPoolStep (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (mTilde : GroupTestingPool N K → Fin N → ℝ) (i : Fin N) (ν : GroupTestingPool N K) : ℝ :=
  if c ν ∧ i ∈ poolItems ν then
    cavityItemCombine θ (fun η : {η // η ∈ (activeItemPools c i).erase ν} ↦ mTilde η.1 i)
  else 0
theorem bpItemToPoolStep_def (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (mTilde : GroupTestingPool N K → Fin N → ℝ) (i : Fin N) (ν : GroupTestingPool N K) :
    bpItemToPoolStep θ c mTilde i ν =
      if c ν ∧ i ∈ poolItems ν then
        cavityItemCombine θ (fun η : {η // η ∈ (activeItemPools c i).erase ν} ↦ mTilde η.1 i)
      else 0 := by rfl

/-- V-cavity pool-to-variable BP update $\tilde{m}_{\nu \to i}^{(t)}$ (ll. 1402--1406), zeroed
off active edges `c ν ∧ i ∈ poolItems ν`. -/
noncomputable def bpPoolToItemStep (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (m : Fin N → GroupTestingPool N K → ℝ)
    (ν : GroupTestingPool N K) (i : Fin N) : ℝ :=
  if c ν ∧ i ∈ poolItems ν then
    cavityPoolCombine (bpChannelU pTP (y.1 ν)) (bpChannelW pFP (y.1 ν))
      (fun j : {j // j ∈ (poolItems ν).erase i} ↦ m j.1 ν)
  else 0
theorem bpPoolToItemStep_def (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (m : Fin N → GroupTestingPool N K → ℝ)
    (ν : GroupTestingPool N K) (i : Fin N) :
    bpPoolToItemStep pTP pFP c y m ν i =
      if c ν ∧ i ∈ poolItems ν then
        cavityPoolCombine (bpChannelU pTP (y.1 ν)) (bpChannelW pFP (y.1 ν))
          (fun j : {j // j ∈ (poolItems ν).erase i} ↦ m j.1 ν)
      else 0 := by rfl

/-- `bpItemToPoolStep` maps active-edge messages in `(0, 1)` into `(0, 1)` on active edges. -/
theorem bpItemToPoolStep_mem_Ioo {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {mTilde : GroupTestingPool N K → Fin N → ℝ}
    (hm : ∀ η i, c η = true → i ∈ poolItems η → mTilde η i ∈ Set.Ioo 0 1)
    {i : Fin N} {ν : GroupTestingPool N K} (hc : c ν = true) (hi : i ∈ poolItems ν) :
    bpItemToPoolStep θ c mTilde i ν ∈ Set.Ioo 0 1 := by
  simp only [bpItemToPoolStep_def, hc, hi, and_self, ↓reduceIte]
  refine cavityItemCombine_mem_Ioo hθ₀ hθ₁ fun η ↦ ?_
  have hη : η.1 ∈ activeItemPools c i := (Finset.mem_erase.mp η.2).2
  rw [mem_activeItemPools_iff] at hη
  exact hm η.1 i hη.1 hη.2

/-- `bpPoolToItemStep` maps active-edge messages in `[0, 1]` into `(0, 1)` on active edges. -/
theorem bpPoolToItemStep_mem_Ioo {pTP pFP : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    (y : TestOutcome c) {m : Fin N → GroupTestingPool N K → ℝ}
    (hm : ∀ j ν, c ν = true → j ∈ poolItems ν → m j ν ∈ Set.Icc 0 1)
    {ν : GroupTestingPool N K} {i : Fin N} (hc : c ν = true) (hi : i ∈ poolItems ν) :
    bpPoolToItemStep pTP pFP c y m ν i ∈ Set.Ioo 0 1 := by
  simp only [bpPoolToItemStep_def, hc, hi, and_self, ↓reduceIte]
  refine cavityPoolCombine_mem_Ioo (bpChannelU_pos hpTP₀ hpTP₁ _)
    (bpChannelW_pos hpFP₀ hpFP₁ _) fun j ↦ ?_
  have hj : j.1 ∈ poolItems ν := (Finset.mem_erase.mp j.2).2
  exact hm j.1 ν hc hj

/-- Standard symmetric initialization $(m_{i\to\nu}^{(0)} = \theta, \tilde{m}_{\nu\to i}^{(0)} =
1/2)$ on active edges (Sec. V-B, ll. 1633--1635). -/
noncomputable def bpStandardInit (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool) :
    (Fin N → GroupTestingPool N K → ℝ) × (GroupTestingPool N K → Fin N → ℝ) :=
  (fun i ν ↦ if c ν ∧ i ∈ poolItems ν then θ else 0,
   fun ν i ↦ if c ν ∧ i ∈ poolItems ν then 1 / 2 else 0)

theorem bpStandardInit_fst (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (i : Fin N) (ν : GroupTestingPool N K) :
    (bpStandardInit θ c).1 i ν = if c ν ∧ i ∈ poolItems ν then θ else 0 := by rfl

theorem bpStandardInit_snd (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (ν : GroupTestingPool N K) (i : Fin N) :
    (bpStandardInit θ c).2 ν i = if c ν ∧ i ∈ poolItems ν then 1 / 2 else 0 := by rfl

/-- Synchronous `t`-step BP message trajectory `(m^{(t)}, mTilde^{(t)})`. -/
noncomputable def bpTrajectory (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c)
    (init : (Fin N → GroupTestingPool N K → ℝ) × (GroupTestingPool N K → Fin N → ℝ)) :
    ℕ → (Fin N → GroupTestingPool N K → ℝ) × (GroupTestingPool N K → Fin N → ℝ)
  | 0 => init
  | t + 1 =>
    let prev := bpTrajectory pTP pFP θ c y init t
    (bpItemToPoolStep θ c prev.2, bpPoolToItemStep pTP pFP c y prev.1)

theorem bpTrajectory_zero (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c)
    (init : (Fin N → GroupTestingPool N K → ℝ) × (GroupTestingPool N K → Fin N → ℝ)) :
    bpTrajectory pTP pFP θ c y init 0 = init := by rfl

theorem bpTrajectory_succ (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c)
    (init : (Fin N → GroupTestingPool N K → ℝ) × (GroupTestingPool N K → Fin N → ℝ))
    (t : ℕ) :
    bpTrajectory pTP pFP θ c y init (t + 1) =
      let prev := bpTrajectory pTP pFP θ c y init t
      (bpItemToPoolStep θ c prev.2, bpPoolToItemStep pTP pFP c y prev.1) := by rfl

/-- BP marginal posterior probability estimate $m_i$ (Eq. (64), l. 1418). -/
noncomputable def bpMarginal (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (mTilde : GroupTestingPool N K → Fin N → ℝ) (i : Fin N) : ℝ :=
  cavityItemCombine θ (fun η : {η // η ∈ activeItemPools c i} ↦ mTilde η.1 i)
theorem bpMarginal_def (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (mTilde : GroupTestingPool N K → Fin N → ℝ) (i : Fin N) :
    bpMarginal θ c mTilde i =
      cavityItemCombine θ (fun η : {η // η ∈ activeItemPools c i} ↦ mTilde η.1 i) := by rfl

/-- BP Bayes factor estimate $\mathrm{BF}_i^{10}$ (Eq. (65), l. 1430). -/
noncomputable def bpBayesFactor {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (mTilde : GroupTestingPool N K → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∏ η ∈ activeItemPools c i, (mTilde η i / (1 - mTilde η i))
theorem bpBayesFactor_def {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (mTilde : GroupTestingPool N K → Fin N → ℝ) (i : Fin N) :
    bpBayesFactor c mTilde i = ∏ η ∈ activeItemPools c i, (mTilde η i / (1 - mTilde η i)) := by rfl

/-- Posterior-to-prior odds ratio of `bpMarginal` equals `bpBayesFactor` (Eq. (27),
ll. 1430--1436). -/
theorem bpMarginal_odds_div_prior_odds {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {mTilde : GroupTestingPool N K → Fin N → ℝ}
    (hm : ∀ η i, c η = true → i ∈ poolItems η → mTilde η i ∈ Set.Ioo 0 1) (i : Fin N) :
    (bpMarginal θ c mTilde i / (1 - bpMarginal θ c mTilde i)) / (θ / (1 - θ)) =
      bpBayesFactor c mTilde i := by
  rw [bpMarginal_def, cavityItemCombine_odds_div_prior_odds hθ₀ hθ₁, bpBayesFactor_def,
    Finset.prod_coe_sort (activeItemPools c i) (fun η ↦ mTilde η i / (1 - mTilde η i))]
  intro η
  have hη := mem_activeItemPools_iff.mp η.2
  exact hm η.1 i hη.1 hη.2

end BpIteration

/-! ### 3. Algorithm 2: Matrix-Form Belief Propagation Equivalence -/

section MatrixRepresentation

/-- Factor-graph incidence matrix $F_{\nu i} \in \{0, 1\}$ on active pools (ll. 1447--1450). -/
def bpGraphIndicator {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (ν : GroupTestingPool N K) (i : Fin N) : ℝ :=
  if c ν ∧ i ∈ poolItems ν then 1 else 0

/-- Column-wise product operator $\Pi(\bm{A})_j = \prod_a A_{aj}$ (ll. 1451--1454). -/
def bpColProd {α β : Type*} [Fintype α] (A : α → β → ℝ) (j : β) : ℝ :=
  ∏ a : α, A a j

/-- Matrix-form pool-to-variable update $\widetilde{\bm{M}}^{(t)}$ (Algorithm 2, ll. 1482--1483). -/
noncomputable def bpMatrixPoolStep (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (M : Fin N → GroupTestingPool N K → ℝ)
    (ν : GroupTestingPool N K) (i : Fin N) : ℝ :=
  let oneSubM : Fin N → GroupTestingPool N K → ℝ := fun j μ ↦ 1 - M j μ
  let Q : GroupTestingPool N K → Fin N → ℝ :=
    fun μ k ↦ bpColProd oneSubM μ / oneSubM k μ
  let U : GroupTestingPool N K → Fin N → ℝ := fun μ _ ↦ bpChannelU pTP (y.1 μ)
  let W : GroupTestingPool N K → Fin N → ℝ := fun μ _ ↦ bpChannelW pFP (y.1 μ)
  bpGraphIndicator c ν i *
    (U ν i / (U ν i + (U ν i * (1 - Q ν i) + W ν i * Q ν i)))

/-- Matrix-form variable-to-pool update $\bm{M}^{(t)}$ (Algorithm 2, ll. 1484--1487). -/
noncomputable def bpMatrixItemStep (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (MTilde : GroupTestingPool N K → Fin N → ℝ)
    (i : Fin N) (ν : GroupTestingPool N K) : ℝ :=
  let shiftPlus : GroupTestingPool N K → Fin N → ℝ :=
    fun η k ↦ MTilde η k + (1 - bpGraphIndicator c η k)
  let shiftMinus : GroupTestingPool N K → Fin N → ℝ := fun η k ↦ 1 - MTilde η k
  let QPlus : Fin N → GroupTestingPool N K → ℝ :=
    fun k μ ↦ bpColProd shiftPlus k / shiftPlus μ k
  let QMinus : Fin N → GroupTestingPool N K → ℝ :=
    fun k μ ↦ bpColProd shiftMinus k / shiftMinus μ k
  bpGraphIndicator c ν i *
    ((θ * QPlus i ν) / (θ * QPlus i ν + (1 - θ) * QMinus i ν))

/-- Matrix-form BP marginal vector $\bm{m}$ (Algorithm 2, ll. 1493--1495). -/
noncomputable def bpMatrixMarginal (θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (MTilde : GroupTestingPool N K → Fin N → ℝ) (i : Fin N) : ℝ :=
  let shiftPlus : GroupTestingPool N K → Fin N → ℝ :=
    fun η k ↦ MTilde η k + (1 - bpGraphIndicator c η k)
  let shiftMinus : GroupTestingPool N K → Fin N → ℝ := fun η k ↦ 1 - MTilde η k
  (θ * bpColProd shiftPlus i) /
    (θ * bpColProd shiftPlus i + (1 - θ) * bpColProd shiftMinus i)

private lemma prod_one_sub_eq_erase {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {M : Fin N → GroupTestingPool N K → ℝ}
    (hsupp : ∀ j μ, ¬ (c μ ∧ j ∈ poolItems μ) → M j μ = 0)
    (ν : GroupTestingPool N K) (i : Fin N) :
    (∏ j : Fin N, (1 - M j ν)) =
      (1 - M i ν) * ∏ j ∈ (poolItems ν).erase i, (1 - M j ν) := by
  classical
  have h1 : (∏ j : Fin N, (1 - M j ν)) = ∏ j ∈ poolItems ν, (1 - M j ν) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [hsupp j ν (fun h ↦ hj h.2), sub_zero]
  rw [h1]
  by_cases hi : i ∈ poolItems ν
  · exact (Finset.mul_prod_erase _ _ hi).symm
  · rw [hsupp i ν (fun h ↦ hi h.2), sub_zero, one_mul, Finset.erase_eq_of_notMem hi]

/-- Algorithm 2 pool update `bpMatrixPoolStep` equals `bpPoolToItemStep` entrywise. -/
theorem bpMatrixPoolStep_eq_bpPoolToItemStep (pTP pFP : ℝ) {N K : ℕ}
    {c : GroupTestingPool N K → Bool} (y : TestOutcome c)
    {M : Fin N → GroupTestingPool N K → ℝ}
    (hsupp : ∀ j μ, ¬ (c μ ∧ j ∈ poolItems μ) → M j μ = 0)
    (hm : ∀ j μ, c μ = true → j ∈ poolItems μ → M j μ < 1)
    (ν : GroupTestingPool N K) (i : Fin N) :
    bpMatrixPoolStep pTP pFP c y M ν i = bpPoolToItemStep pTP pFP c y M ν i := by
  by_cases hEdge : c ν ∧ i ∈ poolItems ν
  · have hne : (1 - M i ν : ℝ) ≠ 0 := sub_ne_zero.mpr (hm i ν hEdge.1 hEdge.2).ne'
    have hQ : bpColProd (fun j μ ↦ 1 - M j μ) ν / (1 - M i ν) =
        ∏ j : {j // j ∈ (poolItems ν).erase i}, (1 - M j.1 ν) := by
      rw [bpColProd, prod_one_sub_eq_erase hsupp ν i, mul_div_cancel_left₀ _ hne,
        Finset.prod_coe_sort ((poolItems ν).erase i) (fun j ↦ 1 - M j ν)]
    simp only [bpMatrixPoolStep, bpGraphIndicator, hEdge, and_self, ↓reduceIte, one_mul, hQ,
      bpPoolToItemStep_def, cavityPoolCombine_eq_div_add]
    ring
  · simp [bpMatrixPoolStep, bpGraphIndicator, hEdge, bpPoolToItemStep_def]

private lemma prod_shiftPlus_eq {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {MTilde : GroupTestingPool N K → Fin N → ℝ}
    (hsupp : ∀ η k, ¬ (c η ∧ k ∈ poolItems η) → MTilde η k = 0) (i : Fin N) :
    bpColProd (fun η k ↦ MTilde η k + (1 - bpGraphIndicator c η k)) i =
      ∏ η ∈ activeItemPools c i, MTilde η i := by
  rw [bpColProd]
  have hcongr : (∏ η ∈ activeItemPools c i, MTilde η i) =
      ∏ η ∈ activeItemPools c i, (MTilde η i + (1 - bpGraphIndicator c η i)) :=
    Finset.prod_congr rfl fun η hη ↦ by
      have hact := mem_activeItemPools_iff.mp hη
      simp [bpGraphIndicator, hact]
  rw [hcongr]; symm
  refine Finset.prod_subset (s₁ := activeItemPools c i) (s₂ := Finset.univ)
    (f := fun η : GroupTestingPool N K ↦ MTilde η i + (1 - bpGraphIndicator c η i))
    (Finset.subset_univ _) fun η _ hη ↦ ?_
  have hn : ¬ (c η ∧ i ∈ poolItems η) := by simpa [mem_activeItemPools_iff] using hη
  simp [bpGraphIndicator, hn, hsupp η i hn]

private lemma prod_shiftMinus_eq {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {MTilde : GroupTestingPool N K → Fin N → ℝ}
    (hsupp : ∀ η k, ¬ (c η ∧ k ∈ poolItems η) → MTilde η k = 0) (i : Fin N) :
    bpColProd (fun η k ↦ 1 - MTilde η k) i =
      ∏ η ∈ activeItemPools c i, (1 - MTilde η i) := by
  rw [bpColProd]; symm
  refine Finset.prod_subset (s₁ := activeItemPools c i) (s₂ := Finset.univ)
    (f := fun η : GroupTestingPool N K ↦ 1 - MTilde η i)
    (Finset.subset_univ _) fun η _ hη ↦ ?_
  have hn : ¬ (c η ∧ i ∈ poolItems η) := by simpa [mem_activeItemPools_iff] using hη
  simp [hsupp η i hn]

/-- Algorithm 2 variable update `bpMatrixItemStep` equals `bpItemToPoolStep` entrywise. -/
theorem bpMatrixItemStep_eq_bpItemToPoolStep (θ : ℝ) {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {MTilde : GroupTestingPool N K → Fin N → ℝ}
    (hsupp : ∀ η k, ¬ (c η ∧ k ∈ poolItems η) → MTilde η k = 0)
    (hm : ∀ η k, c η = true → k ∈ poolItems η → MTilde η k ∈ Set.Ioo 0 1)
    (i : Fin N) (ν : GroupTestingPool N K) :
    bpMatrixItemStep θ c MTilde i ν = bpItemToPoolStep θ c MTilde i ν := by
  by_cases hEdge : c ν ∧ i ∈ poolItems ν
  · have hν : ν ∈ activeItemPools c i := mem_activeItemPools_iff.mpr hEdge
    have hmν := hm ν i hEdge.1 hEdge.2
    have h1 : bpColProd (fun η k ↦ MTilde η k + (1 - bpGraphIndicator c η k)) i /
        (MTilde ν i + (1 - bpGraphIndicator c ν i)) =
        ∏ η : {η // η ∈ (activeItemPools c i).erase ν}, MTilde η.1 i := by
      rw [prod_shiftPlus_eq hsupp i, ← Finset.mul_prod_erase _ _ hν,
        Finset.prod_coe_sort ((activeItemPools c i).erase ν) (fun η ↦ MTilde η i)]
      simp [bpGraphIndicator, hEdge, mul_div_cancel_left₀ _ hmν.1.ne']
    have h2 : bpColProd (fun η k ↦ 1 - MTilde η k) i / (1 - MTilde ν i) =
        ∏ η : {η // η ∈ (activeItemPools c i).erase ν}, (1 - MTilde η.1 i) := by
      rw [prod_shiftMinus_eq hsupp i, ← Finset.mul_prod_erase _ _ hν,
        Finset.prod_coe_sort ((activeItemPools c i).erase ν) (fun η ↦ 1 - MTilde η i)]
      rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hmν.2.ne')]
    rw [bpMatrixItemStep, bpItemToPoolStep_def]
    simp only [hEdge, and_self, ↓reduceIte]
    rw [h1, h2]
    simp only [bpGraphIndicator, hEdge, and_self, ↓reduceIte, one_mul, cavityItemCombine_def]
    ring
  · simp [bpMatrixItemStep, bpGraphIndicator, hEdge, bpItemToPoolStep_def]

/-- Algorithm 2 marginal vector `bpMatrixMarginal` equals `bpMarginal` componentwise. -/
theorem bpMatrixMarginal_eq_bpMarginal (θ : ℝ) {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {MTilde : GroupTestingPool N K → Fin N → ℝ}
    (hsupp : ∀ η k, ¬ (c η ∧ k ∈ poolItems η) → MTilde η k = 0) (i : Fin N) :
    bpMatrixMarginal θ c MTilde i = bpMarginal θ c MTilde i := by
  rw [bpMatrixMarginal, prod_shiftPlus_eq hsupp i, prod_shiftMinus_eq hsupp i,
    bpMarginal_def, cavityItemCombine_def,
    Finset.prod_coe_sort (activeItemPools c i) (fun η ↦ MTilde η i),
    Finset.prod_coe_sort (activeItemPools c i) (fun γ ↦ 1 - MTilde γ i)]
  simp only [add_comm]

end MatrixRepresentation

/-! ### 4. Exactness on Pairwise-Disjoint Active Pools and `disjointPooling42` Benchmark -/

section DisjointExactness

private lemma posteriorMarginal_eq_sum_filter_div_partition {pTP pFP θ : ℝ} {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {y : TestOutcome c} (i : Fin N) :
    posteriorMarginal pTP pFP θ c y i =
      (∑ x : Fin N → Bool with x i = true,
        groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) /
        groupTestPartition pTP pFP θ c y := by
  rw [posteriorMarginal_def]
  simp only [groupTestPosterior_def, mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases x i <;> simp

private lemma sum_prod_bernoulli_compl_eq_one {N : ℕ} (S : Finset (Fin N)) (θ : ℝ) :
    (∑ xRest : {j // j ∉ S} → Bool,
      ∏ j : {j // j ∉ S}, (if xRest j then θ else 1 - θ)) = 1 := by
  have h := sum_prod_bernoulliMessage (fun _ : {j // j ∉ S} ↦ θ)
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun xRest _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  cases xRest j <;> simp

private lemma singlePool_weighted_sum_eq {pTP pFP θ : ℝ} {N K : ℕ}
    (ν : GroupTestingPool N K) (y : TestOutcome (fun μ ↦ decide (μ = ν)))
    {i : Fin N} (hi : i ∈ poolItems ν) (xi : Bool) :
    (∑ x : Fin N → Bool with x i = xi,
      groupTestLikelihood pTP pFP (fun μ ↦ decide (μ = ν)) y x * bernoulliItemPrior θ x) =
      (if xi then θ else 1 - θ) *
        bpFactorToVarUnnorm pTP pFP (fun μ ↦ decide (μ = ν)) y (fun _ _ ↦ θ) ν i xi := by
  classical
  let c1 : GroupTestingPool N K → Bool := fun μ ↦ decide (μ = ν)
  have hc1 : c1 ν = true := by simp [c1]
  have hactPools : activePools c1 = {ν} := by ext μ; simp [c1]
  change (∑ x : Fin N → Bool with x i = xi,
      groupTestLikelihood pTP pFP c1 y x * bernoulliItemPrior θ x) =
    (if xi then θ else 1 - θ) * bpFactorToVarUnnorm pTP pFP c1 y (fun _ _ ↦ θ) ν i xi
  let e : (({j // j ∈ (poolItems ν).erase i} → Bool) × ({j // j ∉ poolItems ν} → Bool)) ≃
      {x : Fin N → Bool // x i = xi} :=
    { toFun := fun ⟨xSub, xRest⟩ ↦
        ⟨fun j ↦ if hji : j = i then xi
          else if hjν : j ∈ poolItems ν then xSub ⟨j, Finset.mem_erase.mpr ⟨hji, hjν⟩⟩
          else xRest ⟨j, hjν⟩, by simp⟩
      invFun := fun ⟨x, _⟩ ↦ (fun j ↦ x j.1, fun j ↦ x j.1)
      left_inv := fun ⟨xSub, xRest⟩ ↦ by
        ext
        · rename_i j
          have hji : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
          have hjν : j.1 ∈ poolItems ν := (Finset.mem_erase.mp j.2).2
          simp [hji, hjν]
        · rename_i j
          have hji : j.1 ≠ i := fun h ↦ j.2 (h ▸ hi)
          simp [hji, j.2]
      right_inv := fun ⟨x, hxi⟩ ↦ by
        ext j; by_cases hji : j = i
        · subst hji; simp [hxi]
        · by_cases hjν : j ∈ poolItems ν <;> simp [hji, hjν] }
  rw [Finset.sum_subtype (Finset.univ.filter fun x : Fin N → Bool ↦ x i = xi)
      (p := fun x : Fin N → Bool ↦ x i = xi)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun x ↦ groupTestLikelihood pTP pFP c1 y x * bernoulliItemPrior θ x),
    ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ xSub : {j // j ∈ (poolItems ν).erase i} → Bool,
      ∀ xRest : {j // j ∉ poolItems ν} → Bool,
        groupTestLikelihood pTP pFP c1 y (e (xSub, xRest)).1 *
          bernoulliItemPrior θ (e (xSub, xRest)).1 =
        ((if xi then θ else 1 - θ) *
          ((if (xi || decide (∃ j, xSub j = true)) then bpChannelU pTP (y.1 ν)
            else bpChannelW pFP (y.1 ν)) *
            ∏ j : {j // j ∈ (poolItems ν).erase i}, bernoulliMessage θ (xSub j))) *
          ∏ j : {j // j ∉ poolItems ν}, (if xRest j then θ else 1 - θ) := fun xSub xRest ↦ by
    have hor : poolOrState ν (e (xSub, xRest)).1 = (xi || decide (∃ j, xSub j = true)) := by
      rw [Bool.eq_iff_iff, poolOrState_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hjν, hjx⟩
        by_cases hji : j = i
        · subst hji; left; simpa [e] using hjx
        · right; refine ⟨⟨j, Finset.mem_erase.mpr ⟨hji, hjν⟩⟩, ?_⟩
          simpa [e, hji, hjν] using hjx
      · rintro (rfl | ⟨j, hjx⟩)
        · exact ⟨i, hi, by simp [e]⟩
        · have hji : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
          have hjν : j.1 ∈ poolItems ν := (Finset.mem_erase.mp j.2).2
          exact ⟨j.1, hjν, by simpa [e, hji, hjν] using hjx⟩
    have hlik : groupTestLikelihood pTP pFP c1 y (e (xSub, xRest)).1 =
        if (xi || decide (∃ j, xSub j = true)) then bpChannelU pTP (y.1 ν)
        else bpChannelW pFP (y.1 ν) := by
      rw [groupTestLikelihood_eq_prod_activePools, hactPools, Finset.prod_singleton,
        poolTestProb_of_active pTP pFP hc1 (y.1 ν), hor]
    have hprior : bernoulliItemPrior θ (e (xSub, xRest)).1 =
        (if xi then θ else 1 - θ) *
          (∏ j : {j // j ∈ (poolItems ν).erase i}, bernoulliMessage θ (xSub j)) *
          ∏ j : {j // j ∉ poolItems ν}, (if xRest j then θ else 1 - θ) := by
      rw [bernoulliItemPrior_def,
        ← Finset.prod_mul_prod_compl (poolItems ν)
          (fun j ↦ if (e (xSub, xRest)).1 j then θ else 1 - θ),
        ← Finset.mul_prod_erase _ _ hi]
      congr 1
      · congr 1
        · simp [e]
        · rw [← Finset.prod_coe_sort ((poolItems ν).erase i)
            (fun j ↦ if (e (xSub, xRest)).1 j then θ else 1 - θ)]
          refine Finset.prod_congr rfl fun (j : {j // j ∈ (poolItems ν).erase i}) _ ↦ ?_
          have hji : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
          have hjν : j.1 ∈ poolItems ν := (Finset.mem_erase.mp j.2).2
          have hej : (e (xSub, xRest)).1 j.1 = xSub j := by
            dsimp only [e, Equiv.coe_fn_mk]
            simp only [hji, hjν, ↓reduceDIte]
          simp only [hej, bernoulliMessage_def, boolReal_def]
          cases xSub j <;> simp
      · refine Finset.prod_bij
          (fun (j : Fin N) (hj : j ∈ (poolItems ν)ᶜ) ↦
            (⟨j, Finset.mem_compl.mp hj⟩ : {j // j ∉ poolItems ν}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_compl.mpr j.2, rfl⟩)
          (fun j hj ↦ by
            have hjn : j ∉ poolItems ν := Finset.mem_compl.mp hj
            have hji : j ≠ i := fun h ↦ hjn (h ▸ hi)
            simp [e, hji, hjn])
    rw [hlik, hprior]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_prod_bernoulli_compl_eq_one, mul_one]
  simp only [bpFactorToVarUnnorm, hc1, ↓reduceIte, Finset.mul_sum]

/-- On a single active pool `c = fun μ ↦ decide (μ = ν)` with `i ∈ poolItems ν`, one BP pass
from `m_{j\to\nu} = θ` gives `bpMarginal` equal to the exact `posteriorMarginal`. -/
theorem bpMarginal_eq_posteriorMarginal_singlePool {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (ν : GroupTestingPool N K)
    (y : TestOutcome (fun μ ↦ decide (μ = ν))) {i : Fin N} (hi : i ∈ poolItems ν) :
    bpMarginal θ (fun μ ↦ decide (μ = ν))
        (bpPoolToItemStep pTP pFP (fun μ ↦ decide (μ = ν)) y
          (bpItemToPoolStep θ (fun μ ↦ decide (μ = ν)) 0)) i =
      posteriorMarginal pTP pFP θ (fun μ ↦ decide (μ = ν)) y i := by
  let c1 : GroupTestingPool N K → Bool := fun μ ↦ decide (μ = ν)
  have hc1 : c1 ν = true := by simp [c1]
  have hν : ν ∈ activeItemPools c1 i := mem_activeItemPools_iff.mpr ⟨hc1, hi⟩
  have huniq : activeItemPools c1 i = {ν} := by
    ext μ
    simp only [c1, mem_activeItemPools_iff, decide_eq_true_eq, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hi⟩⟩
  have hm_init : ∀ j : {j // j ∈ (poolItems ν).erase i},
      bpItemToPoolStep θ c1 0 j.1 ν = θ := fun j ↦ by
    have hj : j.1 ∈ poolItems ν := (Finset.mem_erase.mp j.2).2
    have hact_j : (activeItemPools c1 j.1).erase ν = ∅ := by
      ext μ; simp only [Finset.mem_erase, mem_activeItemPools_iff, Finset.notMem_empty, iff_false,
        not_and]
      rintro hne hcμ _
      simp only [c1, decide_eq_true_eq] at hcμ
      exact hne hcμ
    have : IsEmpty {η // η ∈ (activeItemPools c1 j.1).erase ν} :=
      ⟨fun η ↦ by have h := η.2; simp [hact_j] at h⟩
    simp [bpItemToPoolStep_def, hc1, hj]
  have hbp_collapse : bpMarginal θ c1
      (bpPoolToItemStep pTP pFP c1 y (bpItemToPoolStep θ c1 0)) i =
      cavityItemCombine θ (fun _ : Unit ↦
        bpPoolToItemStep pTP pFP c1 y (bpItemToPoolStep θ c1 0) ν i) := by
    have h1 : ∀ η : {η // η ∈ activeItemPools c1 i}, η = ⟨ν, hν⟩ := fun η ↦
      Subtype.ext (Finset.mem_singleton.mp (huniq ▸ η.2))
    have : Subsingleton {η // η ∈ activeItemPools c1 i} := ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩
    rw [bpMarginal_def, cavityItemCombine_def, cavityItemCombine_def,
      Fintype.prod_subsingleton _ ⟨ν, hν⟩, Fintype.prod_subsingleton _ ⟨ν, hν⟩]
    simp
  have hpart : groupTestPartition pTP pFP θ c1 y =
      θ * bpFactorToVarUnnorm pTP pFP c1 y (fun _ _ ↦ θ) ν i true +
        (1 - θ) * bpFactorToVarUnnorm pTP pFP c1 y (fun _ _ ↦ θ) ν i false := by
    rw [groupTestPartition_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N → Bool ↦ x i = true)]
    simp only [Bool.not_eq_true]
    rw [singlePool_weighted_sum_eq ν y hi true, singlePool_weighted_sum_eq ν y hi false]
    simp [c1]
  have hnum : (∑ x : Fin N → Bool with x i = true,
      groupTestLikelihood pTP pFP c1 y x * bernoulliItemPrior θ x) =
      θ * bpFactorToVarUnnorm pTP pFP c1 y (fun _ _ ↦ θ) ν i true := by
    simpa [c1] using singlePool_weighted_sum_eq ν y hi true
  rw [hbp_collapse, posteriorMarginal_eq_sum_filter_div_partition, hnum, hpart,
    bpPoolToItemStep_def]
  simp only [hc1, hi, and_self, ↓reduceIte, hm_init]
  rw [← bpFactorToVar_normalize_eq_cavityPoolCombine pTP pFP y (fun _ _ ↦ θ) hc1 i,
    bpFactorToVarUnnorm_true pTP pFP y (fun _ _ ↦ θ) hc1 i,
    bpFactorToVarUnnorm_false pTP pFP y (fun _ _ ↦ θ) hc1 i,
    cavityItemCombine_def]
  simp only [Fintype.prod_unique]
  set U := bpChannelU pTP (y.1 ν)
  set W := bpChannelW pFP (y.1 ν)
  set P := ∏ j : {j // j ∈ (poolItems ν).erase i}, (1 - θ)
  have hU_pos : 0 < U := bpChannelU_pos hpTP₀ hpTP₁ (y.1 ν)
  have hW_pos : 0 < W := bpChannelW_pos hpFP₀ hpFP₁ (y.1 ν)
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦ by linarith
  have hP_le : P ≤ 1 := by
    simpa [P] using pow_le_one₀ (by linarith) (by linarith : 1 - θ ≤ 1)
  have hD1 : U * (1 - P) + W * P + U ≠ 0 := by nlinarith
  have hD2 : (1 - θ) * (1 - U / (U * (1 - P) + W * P + U)) +
      θ * (U / (U * (1 - P) + W * P + U)) ≠ 0 := by
    have h0 : 0 < U / (U * (1 - P) + W * P + U) := div_pos hU_pos (by nlinarith)
    have h1 : U / (U * (1 - P) + W * P + U) < 1 := (div_lt_one (by nlinarith)).mpr (by nlinarith)
    nlinarith
  have hD3 : θ * U * P - θ * P * W + U - U * P + P * W ≠ 0 := by
    have h1 : 0 ≤ U * (1 - P) := mul_nonneg hU_pos.le (sub_nonneg.mpr hP_le)
    have h2 : 0 < θ * (U * P) := mul_pos hθ₀ (mul_pos hU_pos hP_pos)
    have h3 : 0 < (1 - θ) * (W * P) := mul_pos (sub_pos.mpr hθ₁) (mul_pos hW_pos hP_pos)
    linarith
  field_simp [hD1, hD2]
  linear_combination inv_mul_cancel₀ hD3

/-- When every active pool is pairwise disjoint from all other active pools (including any
`(K, C = 1)`-regular pooling), one BP pass from `m_{j\to\nu} = θ` gives the exact
`posteriorMarginal` for every item `i`. -/
theorem bpMarginal_eq_posteriorMarginal_of_pairwiseDisjoint {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    (hdisj : ∀ ν₁ ∈ activePools c, ∀ ν₂ ∈ activePools c, ν₁ ≠ ν₂ →
      Disjoint (poolItems ν₁) (poolItems ν₂))
    (y : TestOutcome c) (i : Fin N) :
    bpMarginal θ c (bpPoolToItemStep pTP pFP c y (bpItemToPoolStep θ c 0)) i =
      posteriorMarginal pTP pFP θ c y i := by
  by_cases hEmpty : activeItemPools c i = ∅
  · have hno : ∀ ν ∈ activePools c, i ∉ poolItems ν := fun ν hν hi ↦ by
      have hmem : ν ∈ activeItemPools c i :=
        mem_activeItemPools_iff.mpr ⟨mem_activePools_iff.mp hν, hi⟩
      rw [hEmpty] at hmem
      exact Finset.notMem_empty ν hmem
    have hbp : bpMarginal θ c (bpPoolToItemStep pTP pFP c y (bpItemToPoolStep θ c 0)) i = θ := by
      have : IsEmpty {η // η ∈ activeItemPools c i} :=
        ⟨fun η ↦ Finset.notMem_empty η.1 (hEmpty ▸ η.2)⟩
      rw [bpMarginal_def, cavityItemCombine_isEmpty]
    rw [hbp]
    have hpos := groupTestPartition_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y
    rw [posteriorMarginal_eq_sum_filter_div_partition, eq_div_iff hpos.ne']
    let flipI : (Fin N → Bool) ≃ (Fin N → Bool) :=
      { toFun := fun x j ↦ if j = i then !x i else x j
        invFun := fun x j ↦ if j = i then !x i else x j
        left_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h]
        right_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h] }
    have hlik_inv : ∀ x : Fin N → Bool,
        groupTestLikelihood pTP pFP c y (flipI x) = groupTestLikelihood pTP pFP c y x := by
      intro x
      simp only [groupTestLikelihood_eq_prod_activePools]
      refine Finset.prod_congr rfl fun ν hν ↦ ?_
      have hiν : i ∉ poolItems ν := hno ν hν
      have hor : poolOrState ν (flipI x) = poolOrState ν x := by
        rw [Bool.eq_iff_iff, poolOrState_eq_true_iff, poolOrState_eq_true_iff]
        constructor
        · rintro ⟨j, hj, hjx⟩
          have hji : j ≠ i := fun h ↦ hiν (h ▸ hj)
          exact ⟨j, hj, by simpa [flipI, hji] using hjx⟩
        · rintro ⟨j, hj, hjx⟩
          have hji : j ≠ i := fun h ↦ hiν (h ▸ hj)
          exact ⟨j, hj, by simpa [flipI, hji] using hjx⟩
      rw [poolTestProb_of_active pTP pFP (mem_activePools_iff.mp hν),
        poolTestProb_of_active pTP pFP (mem_activePools_iff.mp hν), hor]
    have hprior_flip : ∀ x : Fin N → Bool, x i = true →
        θ * bernoulliItemPrior θ (flipI x) = (1 - θ) * bernoulliItemPrior θ x := by
      intro x hxi
      rw [bernoulliItemPrior_def, bernoulliItemPrior_def,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : (∏ j ∈ Finset.univ.erase i, if (flipI x) j then θ else 1 - θ) =
          ∏ j ∈ Finset.univ.erase i, if x j then θ else 1 - θ :=
        Finset.prod_congr rfl fun j hj ↦ by simp [flipI, (Finset.mem_erase.mp hj).1]
      rw [hrest]; simp [flipI, hxi]; ring
    have hsum_false : (∑ x : Fin N → Bool with x i = false,
        groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) =
        ∑ x : Fin N → Bool with x i = true,
          groupTestLikelihood pTP pFP c y (flipI x) * bernoulliItemPrior θ (flipI x) := by
      refine Finset.sum_bij (fun x _ ↦ flipI x) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp [flipI, hx]
      · intro x₁ _ x₂ _ h; exact flipI.injective h
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨flipI z, ?_, flipI.apply_symm_apply z⟩
        simp [flipI, hz]
      · intro x _; have hflip2 : flipI (flipI x) = x := flipI.left_inv x; rw [hflip2]
    have hsplit : groupTestPartition pTP pFP θ c y =
        (∑ x : Fin N → Bool with x i = true,
          groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) +
        (∑ x : Fin N → Bool with x i = false,
          groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) := by
      rw [groupTestPartition_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N → Bool ↦ x i = true)]
      simp
    rw [hsplit, mul_add, hsum_false]
    have hterm_eq : ∀ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x i = true),
        θ * (groupTestLikelihood pTP pFP c y (flipI x) * bernoulliItemPrior θ (flipI x)) =
          (1 - θ) * (groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) := fun x hx ↦ by
      have hxi : x i = true := (Finset.mem_filter.mp hx).2
      rw [hlik_inv x]; linear_combination groupTestLikelihood pTP pFP c y x * hprior_flip x hxi
    conv_lhs =>
      arg 2
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm_eq]
    rw [← Finset.mul_sum]; ring
  · obtain ⟨ν, hν⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hν_act : c ν = true ∧ i ∈ poolItems ν := mem_activeItemPools_iff.mp hν
    have huniq : activeItemPools c i = {ν} := by
      ext μ; simp only [mem_activeItemPools_iff, Finset.mem_singleton]
      refine ⟨fun hμ ↦ ?_, fun h ↦ h ▸ hν_act⟩
      by_contra hne
      exact Finset.disjoint_left.mp
        (hdisj μ (mem_activePools_iff.mpr hμ.1) ν (mem_activePools_iff.mpr hν_act.1) hne)
        hμ.2 hν_act.2
    have hm_init : ∀ j : {j // j ∈ (poolItems ν).erase i},
        bpItemToPoolStep θ c 0 j.1 ν = θ := fun j ↦ by
      have hj : j.1 ∈ poolItems ν := (Finset.mem_erase.mp j.2).2
      have huniq_j : (activeItemPools c j.1).erase ν = ∅ := by
        ext μ; simp only [Finset.mem_erase, mem_activeItemPools_iff, Finset.notMem_empty, iff_false,
          not_and]
        intro hne hcμ hjμ
        exact Finset.disjoint_left.mp
          (hdisj μ (mem_activePools_iff.mpr hcμ) ν (mem_activePools_iff.mpr hν_act.1) hne)
          hjμ hj
      have : IsEmpty {η // η ∈ (activeItemPools c j.1).erase ν} :=
        ⟨fun η ↦ by have h := η.2; simp [huniq_j] at h⟩
      simp [bpItemToPoolStep_def, hν_act.1, hj]
    let c1 : GroupTestingPool N K → Bool := fun μ ↦ decide (μ = ν)
    let y1 : TestOutcome c1 := ⟨fun μ ↦ if μ = ν then y.1 ν else false, fun μ hμ ↦ by
      simp [c1] at hμ; simp [hμ]⟩
    have hν1 : ν ∈ activeItemPools c1 i := mem_activeItemPools_iff.mpr ⟨by simp [c1], hν_act.2⟩
    have huniq1 : activeItemPools c1 i = {ν} := by
      ext μ
      simp only [c1, mem_activeItemPools_iff, decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hν_act.2⟩⟩
    have hbp_eq : bpMarginal θ c (bpPoolToItemStep pTP pFP c y (bpItemToPoolStep θ c 0)) i =
        bpMarginal θ c1 (bpPoolToItemStep pTP pFP c1 y1 (bpItemToPoolStep θ c1 0)) i := by
      have h1 : ∀ η : {η // η ∈ activeItemPools c i}, η = ⟨ν, hν⟩ := fun η ↦
        Subtype.ext (Finset.mem_singleton.mp (huniq ▸ η.2))
      have h2 : ∀ η : {η // η ∈ activeItemPools c1 i}, η = ⟨ν, hν1⟩ := fun η ↦
        Subtype.ext (Finset.mem_singleton.mp (huniq1 ▸ η.2))
      have : Subsingleton {η // η ∈ activeItemPools c i} := ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩
      have : Subsingleton {η // η ∈ activeItemPools c1 i} := ⟨fun a b ↦ (h2 a).trans (h2 b).symm⟩
      rw [bpMarginal_def, bpMarginal_def, cavityItemCombine_def, cavityItemCombine_def,
        Fintype.prod_subsingleton _ ⟨ν, hν⟩, Fintype.prod_subsingleton _ ⟨ν, hν⟩,
        Fintype.prod_subsingleton _ ⟨ν, hν1⟩, Fintype.prod_subsingleton _ ⟨ν, hν1⟩]
      have hedge_eq : bpPoolToItemStep pTP pFP c y (bpItemToPoolStep θ c 0) ν i =
          bpPoolToItemStep pTP pFP c1 y1 (bpItemToPoolStep θ c1 0) ν i := by
        rw [bpPoolToItemStep_def, bpPoolToItemStep_def]
        simp only [hν_act, and_self, ↓reduceIte, c1, decide_true, hm_init]
        have hm1 : ∀ j : {j // j ∈ (poolItems ν).erase i},
            bpItemToPoolStep θ c1 0 j.1 ν = θ := fun j ↦ by
          have hj : j.1 ∈ poolItems ν := (Finset.mem_erase.mp j.2).2
          have huniq_j : (activeItemPools c1 j.1).erase ν = ∅ := by
            ext μ; simp only [Finset.mem_erase, mem_activeItemPools_iff, Finset.notMem_empty,
              iff_false, not_and]
            rintro hne hcμ _
            simp only [c1, decide_eq_true_eq] at hcμ
            exact hne hcμ
          have : IsEmpty {η // η ∈ (activeItemPools c1 j.1).erase ν} :=
            ⟨fun η ↦ by have h := η.2; simp [huniq_j] at h⟩
          simp [bpItemToPoolStep_def, c1, hj]
        dsimp only [c1] at hm1
        simp only [hm1, y1, ↓reduceIte]
      rw [hedge_eq]
    rw [hbp_eq, bpMarginal_eq_posteriorMarginal_singlePool hpTP₀ hpTP₁ hpFP₀ hpFP₁
      hθ₀ hθ₁ ν y1 hν_act.2,
      posteriorMarginal_eq_sum_filter_div_partition,
      posteriorMarginal_eq_sum_filter_div_partition]
    let restPools := (activePools c).erase ν
    let restLik : (Fin N → Bool) → ℝ := fun x ↦ ∏ μ ∈ restPools, poolTestProb pTP pFP c μ (y.1 μ) x
    have hlik_factor : ∀ x : Fin N → Bool,
        groupTestLikelihood pTP pFP c y x =
          groupTestLikelihood pTP pFP c1 y1 x * restLik x := fun x ↦ by
      rw [groupTestLikelihood_eq_prod_activePools,
        ← Finset.mul_prod_erase _ _ (mem_activePools_iff.mpr hν_act.1),
        groupTestLikelihood_eq_prod_activePools]
      have hact1 : activePools c1 = {ν} := by ext μ; simp [c1]
      rw [hact1, Finset.prod_singleton, poolTestProb_of_active pTP pFP hν_act.1,
        poolTestProb_of_active pTP pFP (by simp [c1])]
      simp [y1, restLik, restPools]
    have hrest_indep : ∀ x₁ x₂ : Fin N → Bool, (∀ j ∉ poolItems ν, x₁ j = x₂ j) →
        restLik x₁ = restLik x₂ := fun x₁ x₂ hx ↦ by
      refine Finset.prod_congr rfl fun μ hμ ↦ ?_
      have hμ_mem := Finset.mem_erase.mp hμ
      have hdisj_μ := hdisj μ hμ_mem.2 ν (mem_activePools_iff.mpr hν_act.1) hμ_mem.1
      have horμ : poolOrState μ x₁ = poolOrState μ x₂ := by
        rw [Bool.eq_iff_iff, poolOrState_eq_true_iff, poolOrState_eq_true_iff]
        constructor
        · rintro ⟨j, hj, hjx⟩
          exact ⟨j, hj, by rw [← hx j (Finset.disjoint_left.mp hdisj_μ hj)]; exact hjx⟩
        · rintro ⟨j, hj, hjx⟩
          exact ⟨j, hj, by rw [hx j (Finset.disjoint_left.mp hdisj_μ hj)]; exact hjx⟩
      rw [poolTestProb_of_active pTP pFP (mem_activePools_iff.mp hμ_mem.2),
        poolTestProb_of_active pTP pFP (mem_activePools_iff.mp hμ_mem.2), horμ]
    let Zrest : ℝ := ∑ xRest : {j // j ∉ poolItems ν} → Bool,
      restLik (fun j ↦ if hj : j ∈ poolItems ν then false else xRest ⟨j, hj⟩) *
        ∏ j : {j // j ∉ poolItems ν}, (if xRest j then θ else 1 - θ)
    have hZrest_pos : 0 < Zrest := by
      refine Finset.sum_pos (fun xRest _ ↦ mul_pos ?_ ?_) Finset.univ_nonempty
      · refine Finset.prod_pos fun μ hμ ↦ ?_
        rw [poolTestProb_of_active pTP pFP (mem_activePools_iff.mp (Finset.mem_erase.mp hμ).2)]
        split_ifs
        · exact bpChannelU_pos hpTP₀ hpTP₁ _
        · exact bpChannelW_pos hpFP₀ hpFP₁ _
      · refine Finset.prod_pos fun j _ ↦ ?_; split_ifs <;> linarith
    have hfactor_sum : ∀ xi : Bool,
        (∑ x : Fin N → Bool with x i = xi,
          groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) =
        Zrest * ∑ x : Fin N → Bool with x i = xi,
          groupTestLikelihood pTP pFP c1 y1 x * bernoulliItemPrior θ x := by
      intro xi
      let eAll : (({j // j ∈ poolItems ν} → Bool) × ({j // j ∉ poolItems ν} → Bool)) ≃
          (Fin N → Bool) :=
        { toFun := fun ⟨xIn, xOut⟩ j ↦ if hj : j ∈ poolItems ν then xIn ⟨j, hj⟩ else xOut ⟨j, hj⟩
          invFun := fun x ↦ (fun j ↦ x j.1, fun j ↦ x j.1)
          left_inv := fun ⟨xIn, xOut⟩ ↦ by
            ext
            · rename_i j; simp [j.2]
            · rename_i j; simp [j.2]
          right_inv := fun x ↦ by
            ext j; by_cases hj : j ∈ poolItems ν <;> simp [hj] }
      have hrew : ∀ (L : (Fin N → Bool) → ℝ),
          (∑ x : Fin N → Bool with x i = xi, L x * bernoulliItemPrior θ x) =
          ∑ xIn : {j // j ∈ poolItems ν} → Bool with xIn ⟨i, hν_act.2⟩ = xi,
            ∑ xOut : {j // j ∉ poolItems ν} → Bool,
              L (eAll (xIn, xOut)) *
                ((∏ j : {j // j ∈ poolItems ν}, if xIn j then θ else 1 - θ) *
                  ∏ j : {j // j ∉ poolItems ν}, if xOut j then θ else 1 - θ) := by
        intro L
        rw [Finset.sum_filter, ← Equiv.sum_comp eAll, Fintype.sum_prod_type]
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun xIn _ ↦ ?_
        by_cases hxi : xIn ⟨i, hν_act.2⟩ = xi
        · simp only [eAll, Equiv.coe_fn_mk, hν_act.2, ↓reduceDIte, hxi, ↓reduceIte]
          refine Finset.sum_congr rfl fun xOut _ ↦ ?_
          congr 1
          rw [bernoulliItemPrior_def,
            ← Finset.prod_mul_prod_compl (poolItems ν)
              (fun j ↦ if (if hj : j ∈ poolItems ν then xIn ⟨j, hj⟩ else xOut ⟨j, hj⟩) then θ
                else 1 - θ)]
          congr 1
          · rw [← Finset.prod_coe_sort (poolItems ν)
              (fun j ↦ if (if hj : j ∈ poolItems ν then xIn ⟨j, hj⟩ else xOut ⟨j, hj⟩) then θ
                else 1 - θ)]
            exact Finset.prod_congr rfl fun (j : {j // j ∈ poolItems ν}) _ ↦ by simp [j.2]
          · refine Finset.prod_bij
              (fun (j : Fin N) (hj : j ∈ (poolItems ν)ᶜ) ↦
                (⟨j, Finset.mem_compl.mp hj⟩ : {j // j ∉ poolItems ν}))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j _ ↦ ⟨j.1, Finset.mem_compl.mpr j.2, rfl⟩)
              (fun j hj ↦ by have hjn : j ∉ poolItems ν := Finset.mem_compl.mp hj; simp [hjn])
        · simp [eAll, hν_act.2, hxi]
      rw [hrew (groupTestLikelihood pTP pFP c y), hrew (groupTestLikelihood pTP pFP c1 y1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun xIn _ ↦ ?_
      have h1 : ∀ xOut : {j // j ∉ poolItems ν} → Bool,
          groupTestLikelihood pTP pFP c y (eAll (xIn, xOut)) =
            groupTestLikelihood pTP pFP c1 y1 (eAll (xIn, fun _ ↦ false)) *
              restLik (fun j ↦ if hj : j ∈ poolItems ν then false else xOut ⟨j, hj⟩) :=
        fun xOut ↦ by
        rw [hlik_factor, hrest_indep (eAll (xIn, xOut))
          (fun j ↦ if hj : j ∈ poolItems ν then false else xOut ⟨j, hj⟩)
          (fun j hj ↦ by simp [eAll, hj])]
        congr 1
        have hact1 : activePools c1 = {ν} := by ext μ; simp [c1]
        have hor1 :
            poolOrState ν (eAll (xIn, xOut)) = poolOrState ν (eAll (xIn, fun _ ↦ false)) := by
          rw [Bool.eq_iff_iff, poolOrState_eq_true_iff, poolOrState_eq_true_iff]
          constructor <;> rintro ⟨j, hj, hjx⟩ <;> exact ⟨j, hj, by simpa [eAll, hj] using hjx⟩
        rw [groupTestLikelihood_eq_prod_activePools, groupTestLikelihood_eq_prod_activePools,
          hact1, Finset.prod_singleton, Finset.prod_singleton,
          poolTestProb_of_active pTP pFP (by simp [c1]),
          poolTestProb_of_active pTP pFP (by simp [c1]), hor1]
      have h2 : ∀ xOut : {j // j ∉ poolItems ν} → Bool,
          groupTestLikelihood pTP pFP c1 y1 (eAll (xIn, xOut)) =
            groupTestLikelihood pTP pFP c1 y1 (eAll (xIn, fun _ ↦ false)) := fun xOut ↦ by
        have hact1 : activePools c1 = {ν} := by ext μ; simp [c1]
        have hor1 :
            poolOrState ν (eAll (xIn, xOut)) = poolOrState ν (eAll (xIn, fun _ ↦ false)) := by
          rw [Bool.eq_iff_iff, poolOrState_eq_true_iff, poolOrState_eq_true_iff]
          constructor <;> rintro ⟨j, hj, hjx⟩ <;> exact ⟨j, hj, by simpa [eAll, hj] using hjx⟩
        rw [groupTestLikelihood_eq_prod_activePools, groupTestLikelihood_eq_prod_activePools,
          hact1, Finset.prod_singleton, Finset.prod_singleton,
          poolTestProb_of_active pTP pFP (by simp [c1]),
          poolTestProb_of_active pTP pFP (by simp [c1]), hor1]
      simp_rw [h1, h2]
      calc (∑ xOut : {j // j ∉ poolItems ν} → Bool,
            groupTestLikelihood pTP pFP c1 y1 (eAll (xIn, fun _ ↦ false)) *
              restLik (fun j ↦ if hj : j ∈ poolItems ν then false else xOut ⟨j, hj⟩) *
              ((∏ j : {j // j ∈ poolItems ν}, if xIn j then θ else 1 - θ) *
                ∏ j : {j // j ∉ poolItems ν}, if xOut j then θ else 1 - θ))
        _ = Zrest * (groupTestLikelihood pTP pFP c1 y1 (eAll (xIn, fun _ ↦ false)) *
              (∏ j : {j // j ∈ poolItems ν}, if xIn j then θ else 1 - θ)) := by
            dsimp only [Zrest]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun xOut _ ↦ by ring
        _ = Zrest * ∑ xOut : {j // j ∉ poolItems ν} → Bool,
              groupTestLikelihood pTP pFP c1 y1 (eAll (xIn, fun _ ↦ false)) *
                ((∏ j : {j // j ∈ poolItems ν}, if xIn j then θ else 1 - θ) *
                  ∏ j : {j // j ∉ poolItems ν}, if xOut j then θ else 1 - θ) := by
            congr 1
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum, sum_prod_bernoulli_compl_eq_one, mul_one]
    have hpart_factor : groupTestPartition pTP pFP θ c y =
        Zrest * groupTestPartition pTP pFP θ c1 y1 := by
      have hsplitP : ∀ (c' : GroupTestingPool N K → Bool) (y' : TestOutcome c'),
          groupTestPartition pTP pFP θ c' y' =
            (∑ x : Fin N → Bool with x i = true,
              groupTestLikelihood pTP pFP c' y' x * bernoulliItemPrior θ x) +
            (∑ x : Fin N → Bool with x i = false,
              groupTestLikelihood pTP pFP c' y' x * bernoulliItemPrior θ x) := fun c' y' ↦ by
        rw [groupTestPartition_def,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N → Bool ↦ x i = true)]
        simp
      rw [hsplitP c y, hsplitP c1 y1, hfactor_sum true, hfactor_sum false]; ring
    rw [hfactor_sum true, hpart_factor, mul_div_mul_left _ _ hZrest_pos.ne']

/-- On pairwise-disjoint active pools, one BP pass recovers `groupTestBayesFactor` exactly. -/
theorem bpBayesFactor_eq_groupTestBayesFactor_of_pairwiseDisjoint {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    (hdisj : ∀ ν₁ ∈ activePools c, ∀ ν₂ ∈ activePools c, ν₁ ≠ ν₂ →
      Disjoint (poolItems ν₁) (poolItems ν₂))
    (y : TestOutcome c) (i : Fin N) :
    bpBayesFactor c (bpPoolToItemStep pTP pFP c y (bpItemToPoolStep θ c 0)) i =
      groupTestBayesFactor pTP pFP θ c y i := by
  have hm_Ioo : ∀ η k, c η = true → k ∈ poolItems η →
      bpPoolToItemStep pTP pFP c y (bpItemToPoolStep θ c 0) η k ∈ Set.Ioo 0 1 := fun η k hc hk ↦
    bpPoolToItemStep_mem_Ioo hpTP₀ hpTP₁ hpFP₀ hpFP₁ y
      (fun j μ hμ hj ↦ by
        by_cases hEdge : μ ∈ activeItemPools c j
        · simp only [bpItemToPoolStep_def, hμ, hj, and_self, ↓reduceIte]
          exact cavityItemCombine_mem_Icc hθ₀.le hθ₁.le (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
        · simp [mem_activeItemPools_iff, hμ, hj] at hEdge) hc hk
  rw [← bpMarginal_odds_div_prior_odds hθ₀ hθ₁ hm_Ioo i,
    bpMarginal_eq_posteriorMarginal_of_pairwiseDisjoint hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hdisj y i,
    groupTestBayesFactor_eq_posteriorOdds_div_priorOdds hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i,
    posteriorOdds_def, priorOdds_def]

/-- Exactness of `bpMarginal` on the `(N = 4, K = 2, M = 2, C = 1)` benchmark `disjointPooling42`:
item `0` receives BP marginal `1 / 2`. -/
theorem bpMarginal_disjointPooling42_zero :
    bpMarginal (1 / 4) disjointPooling42
      (bpPoolToItemStep (9 / 10) (1 / 10) disjointPooling42 disjointOutcomePosNeg
        (bpItemToPoolStep (1 / 4) disjointPooling42 0)) 0 = 1 / 2 := by
  have hdisj : ∀ ν₁ ∈ activePools disjointPooling42, ∀ ν₂ ∈ activePools disjointPooling42,
      ν₁ ≠ ν₂ → Disjoint (poolItems ν₁) (poolItems ν₂) := by decide
  rw [bpMarginal_eq_posteriorMarginal_of_pairwiseDisjoint (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdisj]
  exact posteriorMarginal_disjointPooling42_benchmark_zero

/-- Exactness of `bpMarginal` on `disjointPooling42`: item `2` receives BP marginal `1 / 22`. -/
theorem bpMarginal_disjointPooling42_two :
    bpMarginal (1 / 4) disjointPooling42
      (bpPoolToItemStep (9 / 10) (1 / 10) disjointPooling42 disjointOutcomePosNeg
        (bpItemToPoolStep (1 / 4) disjointPooling42 0)) 2 = 1 / 22 := by
  have hdisj : ∀ ν₁ ∈ activePools disjointPooling42, ∀ ν₂ ∈ activePools disjointPooling42,
      ν₁ ≠ ν₂ → Disjoint (poolItems ν₁) (poolItems ν₂) := by decide
  rw [bpMarginal_eq_posteriorMarginal_of_pairwiseDisjoint (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdisj]
  exact posteriorMarginal_disjointPooling42_benchmark_two

end DisjointExactness

attribute [nolint defsWithUnderscore]
  bernoulliMessage bpBayesFactor bpChannelU bpChannelW bpColProd bpFactorToVarUnnorm
  bpGraphIndicator bpItemToPoolStep bpMarginal bpMatrixItemStep bpMatrixMarginal
  bpMatrixPoolStep bpPoolToItemStep bpStandardInit bpTrajectory

end Papers.arxiv_2110_10877
