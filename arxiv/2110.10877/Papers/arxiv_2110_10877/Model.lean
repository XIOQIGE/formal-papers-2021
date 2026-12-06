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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linter.Style

/-!
# Bayesian Optimal Group Testing Generative Model and Cavity Combiners

Finite-$N$ Bayesian optimal group testing generative model, exact posterior inference operators,
and single-step cavity combiners from Ayaka Sakata and Yoshiyuki Kabashima, *Decision Theoretic
Cutoff and ROC Analysis for Bayesian Optimal Group Testing*, arXiv:2110.10877
(`GT_ROC_IEEE_arxiv.tex`):

1. **Boolean-to-real encoding (`boolReal`)**: `[0, 1]` bounds, idempotence, and squared/absolute
   difference identities.
2. **Size-$K$ pools and $(K, C)$-regular pooling (`GroupTestingPool`, `IsRegularPooling`)**:
   $\binom{N}{K}$ pools, neighborhoods `poolItems` and `itemPools`, tested pools `activePools` and
   `activeItemPools`, double-counting $N C = K M$, and ensemble count `regularPoolingCount`.
3. **Noisy OR-channel and $M$-test outcomes (`poolOrState`, `TestOutcome`, `poolTestProb`,
   `groupTestLikelihood`)**: OR-state $T(\bm{x}_{(\nu)})$, `testOutcomeEquiv` of size $2^M$,
   channel factors, and exact normalization over `TestOutcome c`.
4. **Bernoulli prior, partition function, posterior, and marginals (`bernoulliItemPrior`,
   `groupTestPartition`, `groupTestPosterior`, `posteriorMarginal`)**: exact PMF sums, moments,
   zero-partition guards, Nishimori expectation identities, and $(0, 1)$ marginal bounds.
5. **Single-step cavity combiners (`cavityItemCombine`, `cavityPoolCombine`)**: Borel
   measurability, $(0, 1)$ range preservation, and posterior-to-prior odds factorization.
6. **Concrete non-vacuity benchmarks**: disjoint `(4, 2, 2, 1)` pooling `disjointPooling42`
   witnessing $\mathcal{D} > 0$ and $\rho_2(\bm{y}, \bm{c}) < \rho_0(\bm{y}, \bm{c})$, and
   overlapping `(6, 3, 4, 2)` pooling `tetrahedralPooling63` witnessing $\mathcal{D} > 0$ at
   $C = 2$.

## Main declarations

* `Papers.arxiv_2110_10877.boolReal`, `Papers.arxiv_2110_10877.boolReal_sub_sq`,
  `Papers.arxiv_2110_10877.boolReal_sub_sq_eq_abs`
* `Papers.arxiv_2110_10877.GroupTestingPool`, `Papers.arxiv_2110_10877.poolItems`,
  `Papers.arxiv_2110_10877.itemPools`, `Papers.arxiv_2110_10877.activePools`,
  `Papers.arxiv_2110_10877.activeItemPools`, `Papers.arxiv_2110_10877.IsRegularPooling`,
  `Papers.arxiv_2110_10877.IsRegularPooling.mul_eq`,
  `Papers.arxiv_2110_10877.regularPoolingFinset`,
  `Papers.arxiv_2110_10877.regularPoolingCount`
* `Papers.arxiv_2110_10877.poolOrState`, `Papers.arxiv_2110_10877.TestOutcome`,
  `Papers.arxiv_2110_10877.testOutcomeEquiv`, `Papers.arxiv_2110_10877.poolTestProb`,
  `Papers.arxiv_2110_10877.groupTestLikelihood`,
  `Papers.arxiv_2110_10877.sum_groupTestLikelihood`
* `Papers.arxiv_2110_10877.bernoulliItemPrior`, `Papers.arxiv_2110_10877.groupTestPartition`,
  `Papers.arxiv_2110_10877.groupTestPosterior`,
  `Papers.arxiv_2110_10877.sum_prior_likelihood_eq_sum_partition_posterior`,
  `Papers.arxiv_2110_10877.posteriorMarginal`,
  `Papers.arxiv_2110_10877.sum_prior_likelihood_boolReal_eq_sum_partition_posteriorMarginal`
* `Papers.arxiv_2110_10877.cavityItemCombine`, `Papers.arxiv_2110_10877.cavityPoolCombine`,
  `Papers.arxiv_2110_10877.cavityItemCombine_mem_Ioo`,
  `Papers.arxiv_2110_10877.cavityPoolCombine_mem_Ioo`,
  `Papers.arxiv_2110_10877.cavityItemCombine_odds_div_prior_odds`
* `Papers.arxiv_2110_10877.disjointPool01`, `Papers.arxiv_2110_10877.disjointPool23`,
  `Papers.arxiv_2110_10877.disjointPooling42`, `Papers.arxiv_2110_10877.disjointOutcomePosNeg`,
  `Papers.arxiv_2110_10877.isRegularPooling_disjointPooling42`,
  `Papers.arxiv_2110_10877.regularPoolingCount_four_two_two_one_pos`,
  `Papers.arxiv_2110_10877.posteriorMarginal_disjointPooling42_two_lt_zero`,
  `Papers.arxiv_2110_10877.posteriorMarginal_disjointPooling42_benchmark_lt`
* `Papers.arxiv_2110_10877.tetrahedralPool012`, `Papers.arxiv_2110_10877.tetrahedralPool034`,
  `Papers.arxiv_2110_10877.tetrahedralPool135`, `Papers.arxiv_2110_10877.tetrahedralPool245`,
  `Papers.arxiv_2110_10877.tetrahedralPooling63`,
  `Papers.arxiv_2110_10877.isRegularPooling_tetrahedralPooling63`,
  `Papers.arxiv_2110_10877.regularPoolingCount_six_three_four_two_pos`

## Source correspondence

* `GT_ROC_IEEE_arxiv.tex`:
  - Sec. II (ll. 258--356): `GroupTestingPool`, `poolItems`, `itemPools`,
    `IsRegularPooling`, `IsRegularPooling.mul_eq`, `poolOrState`, `TestOutcome`, `poolTestProb`,
    `groupTestLikelihood`, `bernoulliItemPrior`.
  - Eq. (3), Eq. (4) (Sec. II, ll. 341--355; Sec. III-A,
    l. 412): `groupTestPartition`, `groupTestPosterior`,
    `sum_prior_likelihood_eq_sum_partition_posterior`, `posteriorMarginal`.
  - Eq. (32) (Sec. IV-B, ll. 773--780): `regularPoolingFinset`,
    `regularPoolingCount`.
  - Eq. (47), Eq. (50) (Sec. IV-B, ll. 939--971) and
    Eq. (64), Eq. (65) (Sec. V, ll. 1399--1432): `cavityItemCombine`,
    `cavityPoolCombine`, `cavityItemCombine_odds_div_prior_odds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10877

/-! ### 1. Boolean-to-Real Encoding -/

section BoolReal

/-- Encoding of a Boolean state `b : Bool` as `1 : ℝ` for `true` and `0 : ℝ` for `false`. -/
def boolReal (b : Bool) : ℝ := if b then 1 else 0
theorem boolReal_def (b : Bool) : boolReal b = if b then 1 else 0 := by rfl
@[simp, grind =] theorem boolReal_true : boolReal true = 1 := by rfl
@[simp, grind =] theorem boolReal_false : boolReal false = 0 := by rfl
@[simp, grind =] theorem boolReal_not (b : Bool) : boolReal (!b) = 1 - boolReal b := by
  cases b <;> norm_num [boolReal]
@[simp] theorem boolReal_sq (b : Bool) : boolReal b ^ 2 = boolReal b := by cases b <;> norm_num
@[simp] theorem boolReal_mul_self (b : Bool) : boolReal b * boolReal b = boolReal b := by
  cases b <;> norm_num
@[simp, grind =] theorem boolReal_eq_one_iff {b : Bool} : boolReal b = 1 ↔ b = true := by
  cases b <;> simp
@[simp, grind =] theorem boolReal_eq_zero_iff {b : Bool} : boolReal b = 0 ↔ b = false := by
  cases b <;> simp
/-- `boolReal b` is nonnegative for every `b : Bool`. -/
theorem boolReal_nonneg (b : Bool) : 0 ≤ boolReal b := by cases b <;> norm_num
/-- `boolReal b` is at most `1` for every `b : Bool`. -/
theorem boolReal_le_one (b : Bool) : boolReal b ≤ 1 := by cases b <;> norm_num
/-- `1 - boolReal b` is nonnegative for every `b : Bool`. -/
theorem one_sub_boolReal_nonneg (b : Bool) : 0 ≤ 1 - boolReal b := by linarith [boolReal_le_one b]
/-- `boolReal b` lies in `[0, 1]`. -/
theorem boolReal_mem_Icc (b : Bool) : boolReal b ∈ Set.Icc 0 1 :=
  ⟨boolReal_nonneg b, boolReal_le_one b⟩
/-- Squared difference of `{0, 1}`-encoded Booleans equals `0` on agreement and `1` otherwise. -/
theorem boolReal_sub_sq (a b : Bool) : (boolReal a - boolReal b) ^ 2 = if a = b then 0 else 1 := by
  cases a <;> cases b <;> norm_num
/-- For `{0, 1}`-encoded Booleans, squared difference equals absolute difference. -/
theorem boolReal_sub_sq_eq_abs (a b : Bool) :
    (boolReal a - boolReal b) ^ 2 = |boolReal a - boolReal b| := by
  cases a <;> cases b <;> norm_num

end BoolReal

/-! ### 2. Size-$K$ Pools and $(K, C)$-Regular Pooling -/

section Pooling

/-- A candidate group-testing pool of size `K` drawn from `N` items `Fin N`. -/
abbrev GroupTestingPool (N K : ℕ) : Type := {S : Finset (Fin N) // S.card = K}

/-- The finite set $\mathcal{L}(\nu)$ of `K` items belonging to pool `ν`. -/
@[expose] def poolItems {N K : ℕ} (ν : GroupTestingPool N K) : Finset (Fin N) := ν.1
theorem poolItems_def {N K : ℕ} (ν : GroupTestingPool N K) : poolItems ν = ν.1 := by rfl
@[ext] theorem GroupTestingPool.ext {N K : ℕ} {ν₁ ν₂ : GroupTestingPool N K}
    (h : poolItems ν₁ = poolItems ν₂) : ν₁ = ν₂ := Subtype.ext h
@[simp, grind =] theorem card_poolItems {N K : ℕ} (ν : GroupTestingPool N K) :
    (poolItems ν).card = K := ν.2

/-- The total number $N_p$ of candidate size-`K` pools out of `N` items equals $\binom{N}{K}$. -/
theorem card_groupTestingPool (N K : ℕ) : Fintype.card (GroupTestingPool N K) = N.choose K := by
  simp [GroupTestingPool]

/-- The set $\mathcal{G}(i)$ of all candidate size-`K` pools containing item `i`. -/
def itemPools {N : ℕ} (K : ℕ) (i : Fin N) : Finset (GroupTestingPool N K) :=
  Finset.univ.filter (fun ν ↦ i ∈ poolItems ν)
theorem itemPools_def {N : ℕ} (K : ℕ) (i : Fin N) :
    itemPools K i = Finset.univ.filter (fun ν ↦ i ∈ poolItems ν) := by rfl
@[simp, grind =] theorem mem_itemPools_iff {N K : ℕ} {i : Fin N} {ν : GroupTestingPool N K} :
    ν ∈ itemPools K i ↔ i ∈ poolItems ν := by simp [itemPools]

/-- The set of tested (active) pools selected by pooling indicator `c` (`c ν = true`). -/
@[expose] def activePools {N K : ℕ} (c : GroupTestingPool N K → Bool) :
    Finset (GroupTestingPool N K) :=
  Finset.univ.filter (fun ν ↦ c ν = true)
theorem activePools_def {N K : ℕ} (c : GroupTestingPool N K → Bool) :
    activePools c = Finset.univ.filter (fun ν ↦ c ν = true) := by rfl
@[simp, grind =] theorem mem_activePools_iff {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {ν : GroupTestingPool N K} : ν ∈ activePools c ↔ c ν = true := by simp [activePools]

/-- The set of tested pools under `c` that contain item `i`. -/
@[expose] def activeItemPools {N K : ℕ} (c : GroupTestingPool N K → Bool) (i : Fin N) :
    Finset (GroupTestingPool N K) :=
  Finset.univ.filter (fun ν ↦ c ν = true ∧ i ∈ poolItems ν)
theorem activeItemPools_def {N K : ℕ} (c : GroupTestingPool N K → Bool) (i : Fin N) :
    activeItemPools c i = Finset.univ.filter (fun ν ↦ c ν = true ∧ i ∈ poolItems ν) := by rfl
@[simp, grind =] theorem mem_activeItemPools_iff {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {i : Fin N} {ν : GroupTestingPool N K} :
    ν ∈ activeItemPools c i ↔ c ν = true ∧ i ∈ poolItems ν := by simp [activeItemPools]
/-- `activeItemPools c i` is the intersection of `activePools c` with `itemPools K i`. -/
theorem activeItemPools_eq_inter {N K : ℕ} (c : GroupTestingPool N K → Bool) (i : Fin N) :
    activeItemPools c i = activePools c ∩ itemPools K i := by ext ν; simp

/-- A pooling configuration `c` is `(K, C)`-regular with `M` tests if `M` pools are tested and each
item belongs to `C` tested pools. -/
@[expose] def IsRegularPooling (N K M C : ℕ) (c : GroupTestingPool N K → Bool) : Prop :=
  (activePools c).card = M ∧ ∀ i : Fin N, (activeItemPools c i).card = C
/-- Computable decidability of `IsRegularPooling`. -/
instance instDecidablePredIsRegularPooling (N K M C : ℕ) :
    DecidablePred (IsRegularPooling N K M C) :=
  fun c ↦ inferInstanceAs (Decidable ((activePools c).card = M ∧
    ∀ i : Fin N, (activeItemPools c i).card = C))
theorem isRegularPooling_def (N K M C : ℕ) (c : GroupTestingPool N K → Bool) :
    IsRegularPooling N K M C c ↔
      (activePools c).card = M ∧ ∀ i : Fin N, (activeItemPools c i).card = C := by exact Iff.rfl
@[simp, grind =] theorem isRegularPooling_iff {N K M C : ℕ} {c : GroupTestingPool N K → Bool} :
    IsRegularPooling N K M C c ↔
      (activePools c).card = M ∧ ∀ i : Fin N, (activeItemPools c i).card = C := by exact Iff.rfl
theorem IsRegularPooling.card_activePools {N K M C : ℕ} {c : GroupTestingPool N K → Bool}
    (hc : IsRegularPooling N K M C c) : (activePools c).card = M := hc.1
theorem IsRegularPooling.card_activeItemPools {N K M C : ℕ} {c : GroupTestingPool N K → Bool}
    (hc : IsRegularPooling N K M C c) (i : Fin N) : (activeItemPools c i).card = C := hc.2 i

/-- Double-counting incidences of a `(K, C)`-regular `M`-test pooling gives `N * C = K * M`. -/
theorem IsRegularPooling.mul_eq {N K M C : ℕ} {c : GroupTestingPool N K → Bool}
    (hc : IsRegularPooling N K M C c) : N * C = K * M := by
  have hsum_items : (∑ i : Fin N, (activeItemPools c i).card) = N * C := by simp [hc.2]
  have hfilter : ∀ i : Fin N,
      activeItemPools c i = (activePools c).filter (fun ν ↦ i ∈ poolItems ν) := by
    intro i; ext ν; simp
  have hdouble : (∑ i : Fin N, (activeItemPools c i).card) =
      ∑ ν ∈ activePools c, (poolItems ν).card := by
    simp_rw [hfilter, Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.card_filter]; simp
  have hsum_pools : (∑ ν ∈ activePools c, (poolItems ν).card) = K * M := by
    simp [hc.1, Nat.mul_comm]
  omega

/-- The finite ensemble of all `(K, C)`-regular `M`-test pooling configurations. -/
def regularPoolingFinset (N K M C : ℕ) : Finset (GroupTestingPool N K → Bool) :=
  Finset.univ.filter (IsRegularPooling N K M C)
theorem regularPoolingFinset_def (N K M C : ℕ) :
    regularPoolingFinset N K M C = Finset.univ.filter (IsRegularPooling N K M C) := by rfl
@[simp, grind =] theorem mem_regularPoolingFinset_iff {N K M C : ℕ}
    {c : GroupTestingPool N K → Bool} :
    c ∈ regularPoolingFinset N K M C ↔ IsRegularPooling N K M C c := by simp [regularPoolingFinset]

/-- The normalization count $\mathcal{D}$ of `(K, C)`-regular `M`-test pooling configurations. -/
def regularPoolingCount (N K M C : ℕ) : ℕ := (regularPoolingFinset N K M C).card
theorem regularPoolingCount_def (N K M C : ℕ) :
    regularPoolingCount N K M C = (regularPoolingFinset N K M C).card := by rfl
/-- `0 < regularPoolingCount N K M C` iff a `(K, C)`-regular `M`-test pooling exists. -/
theorem regularPoolingCount_pos_iff {N K M C : ℕ} :
    0 < regularPoolingCount N K M C ↔ ∃ c, IsRegularPooling N K M C c := by
  simp [regularPoolingCount, Finset.card_pos, Finset.Nonempty]

end Pooling

/-! ### 3. Pool OR-Channel and $M$-Test Outcomes -/

section Channel

/-- Logical-OR state $T(\bm{x}_{(\nu)}) = \bigvee_{i \in \mathcal{L}(\nu)} x_i$ of pool `ν`. -/
@[expose] def poolOrState {N K : ℕ} (ν : GroupTestingPool N K) (x : Fin N → Bool) : Bool :=
  decide (∃ i ∈ poolItems ν, x i = true)
theorem poolOrState_def {N K : ℕ} (ν : GroupTestingPool N K) (x : Fin N → Bool) :
    poolOrState ν x = decide (∃ i ∈ poolItems ν, x i = true) := by rfl
@[simp, grind =] theorem poolOrState_eq_true_iff {N K : ℕ} {ν : GroupTestingPool N K}
    {x : Fin N → Bool} : poolOrState ν x = true ↔ ∃ i ∈ poolItems ν, x i = true := by
  simp [poolOrState]
@[simp, grind =] theorem poolOrState_eq_false_iff {N K : ℕ} {ν : GroupTestingPool N K}
    {x : Fin N → Bool} : poolOrState ν x = false ↔ ∀ i ∈ poolItems ν, x i = false := by
  simp [poolOrState]
/-- If an item `i ∈ poolItems ν` is defective (`x i = true`), `poolOrState ν x = true`. -/
theorem poolOrState_eq_true_of_mem {N K : ℕ} {ν : GroupTestingPool N K} {x : Fin N → Bool}
    {i : Fin N} (hi : i ∈ poolItems ν) (hx : x i = true) : poolOrState ν x = true :=
  poolOrState_eq_true_iff.mpr ⟨i, hi, hx⟩
/-- `poolOrState ν x` depends on `x` only through its restriction to `poolItems ν`. -/
theorem poolOrState_congr {N K : ℕ} {ν : GroupTestingPool N K} {x x' : Fin N → Bool}
    (h : ∀ i ∈ poolItems ν, x i = x' i) : poolOrState ν x = poolOrState ν x' := by
  cases h' : poolOrState ν x'
  · rw [poolOrState_eq_false_iff] at h' ⊢; exact fun i hi ↦ (h i hi).trans (h' i hi)
  · rw [poolOrState_eq_true_iff] at h' ⊢; rcases h' with ⟨i, hi, hxi⟩
    exact ⟨i, hi, (h i hi).trans hxi⟩

/-- Space of test outcomes `y` supported on tested pools (`c ν = false → y ν = false`). -/
abbrev TestOutcome {N K : ℕ} (c : GroupTestingPool N K → Bool) : Type :=
  {y : GroupTestingPool N K → Bool // ∀ ν, c ν = false → y ν = false}
/-- The all-negative outcome vector inhabits `TestOutcome c`. -/
instance instInhabitedTestOutcome {N K : ℕ} (c : GroupTestingPool N K → Bool) :
    Inhabited (TestOutcome c) := ⟨⟨fun _ ↦ false, fun _ _ ↦ rfl⟩⟩
/-- Canonical equivalence between `TestOutcome c` and Boolean assignments on `activePools c`. -/
def testOutcomeEquiv {N K : ℕ} (c : GroupTestingPool N K → Bool) :
    TestOutcome c ≃ (activePools c → Bool) where
  toFun y ν := y.1 ν.1
  invFun z := ⟨fun ν ↦ if h : ν ∈ activePools c then z ⟨ν, h⟩ else false, fun ν hν ↦ by simp [hν]⟩
  left_inv y := by
    ext ν; by_cases h : ν ∈ activePools c
    · simp [h]
    · have hc : c ν = false := by simpa [mem_activePools_iff] using h
      simp [h, y.2 ν hc]
  right_inv z := by ext ⟨ν, hν⟩; simp [hν]
@[simp] theorem testOutcomeEquiv_apply {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (ν : activePools c) : testOutcomeEquiv c y ν = y.1 ν.1 := by rfl
@[simp] theorem testOutcomeEquiv_symm_apply {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (z : activePools c → Bool) (ν : GroupTestingPool N K) :
    ((testOutcomeEquiv c).symm z).1 ν = if h : ν ∈ activePools c then z ⟨ν, h⟩ else false := by rfl
/-- `TestOutcome c` has cardinality `2 ^ (activePools c).card`. -/
theorem card_testOutcome {N K : ℕ} (c : GroupTestingPool N K → Bool) :
    Fintype.card (TestOutcome c) = 2 ^ (activePools c).card := by
  rw [Fintype.card_congr (testOutcomeEquiv c), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]
/-- Under `IsRegularPooling N K M C c`, `TestOutcome c` has cardinality `2 ^ M`. -/
theorem IsRegularPooling.card_testOutcome {N K M C : ℕ} {c : GroupTestingPool N K → Bool}
    (hc : IsRegularPooling N K M C c) : Fintype.card (TestOutcome c) = 2 ^ M := by
  rw [Papers.arxiv_2110_10877.card_testOutcome, hc.1]

/-- Single-pool noisy channel probability $f(y_\nu \mid c_\nu, \bm{x}_{(\nu)})$ with true/false
positive probabilities `pTP`, `pFP`, clamped to deterministic `false` when `c ν = false`. -/
def poolTestProb (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (ν : GroupTestingPool N K) (yν : Bool) (x : Fin N → Bool) : ℝ :=
  if c ν then
    if poolOrState ν x then (if yν then pTP else 1 - pTP) else (if yν then pFP else 1 - pFP)
  else if yν then 0 else 1
theorem poolTestProb_def (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (ν : GroupTestingPool N K) (yν : Bool) (x : Fin N → Bool) :
    poolTestProb pTP pFP c ν yν x =
      if c ν then
        if poolOrState ν x then (if yν then pTP else 1 - pTP) else (if yν then pFP else 1 - pFP)
      else if yν then 0 else 1 := by rfl
@[simp] theorem poolTestProb_of_false (pTP pFP : ℝ) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {ν : GroupTestingPool N K} (hν : c ν = false) (yν : Bool) (x : Fin N → Bool) :
    poolTestProb pTP pFP c ν yν x = if yν then 0 else 1 := by simp [poolTestProb, hν]
theorem poolTestProb_of_false_false (pTP pFP : ℝ) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {ν : GroupTestingPool N K} (hν : c ν = false) (x : Fin N → Bool) :
    poolTestProb pTP pFP c ν false x = 1 := by simp [hν]
@[simp] theorem poolTestProb_of_true (pTP pFP : ℝ) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {ν : GroupTestingPool N K} (hν : c ν = true) (yν : Bool) (x : Fin N → Bool) :
    poolTestProb pTP pFP c ν yν x =
      if poolOrState ν x then (if yν then pTP else 1 - pTP) else (if yν then pFP else 1 - pFP) := by
  simp [poolTestProb, hν]
@[simp] theorem poolTestProb_true_add_poolTestProb_false (pTP pFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (ν : GroupTestingPool N K) (x : Fin N → Bool) :
    poolTestProb pTP pFP c ν true x + poolTestProb pTP pFP c ν false x = 1 := by
  cases hc : c ν <;> cases hp : poolOrState ν x <;> simp [poolTestProb, hc, hp]
/-- Single-pool channel probabilities sum to `1` over `yν : Bool` for all `pTP, pFP : ℝ`. -/
theorem sum_bool_poolTestProb (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (ν : GroupTestingPool N K) (x : Fin N → Bool) :
    (∑ yν : Bool, poolTestProb pTP pFP c ν yν x) = 1 := by
  rw [Fintype.sum_bool, poolTestProb_true_add_poolTestProb_false]

/-- `poolTestProb` is nonnegative whenever `pTP, pFP ∈ [0, 1]`. -/
theorem poolTestProb_nonneg {pTP pFP : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (ν : GroupTestingPool N K) (yν : Bool) (x : Fin N → Bool) :
    0 ≤ poolTestProb pTP pFP c ν yν x := by
  cases hc : c ν <;> cases hp : poolOrState ν x <;> cases yν <;>
    simp [poolTestProb, hc, hp] <;> linarith
/-- `poolTestProb` is at most `1` whenever `pTP, pFP ∈ [0, 1]`. -/
theorem poolTestProb_le_one {pTP pFP : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (ν : GroupTestingPool N K) (yν : Bool) (x : Fin N → Bool) :
    poolTestProb pTP pFP c ν yν x ≤ 1 := by
  cases hc : c ν <;> cases hp : poolOrState ν x <;> cases yν <;>
    simp [poolTestProb, hc, hp] <;> linarith
/-- `poolTestProb` is positive on valid outcomes (`c ν = false → yν = false`) for
`pTP, pFP ∈ (0, 1)`. -/
theorem poolTestProb_pos {pTP pFP : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {ν : GroupTestingPool N K} {yν : Bool} (hy : c ν = false → yν = false) (x : Fin N → Bool) :
    0 < poolTestProb pTP pFP c ν yν x := by
  cases hc : c ν
  · rw [hy hc]; simp [poolTestProb, hc]
  · cases hp : poolOrState ν x <;> cases yν <;> simp [poolTestProb, hc, hp] <;> linarith

/-- Joint conditional likelihood $f(\bm{y} \mid \bm{c}, \bm{x})$ of `y` given item state `x`. -/
def groupTestLikelihood (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x : Fin N → Bool) : ℝ :=
  ∏ ν : GroupTestingPool N K, poolTestProb pTP pFP c ν (y.1 ν) x
theorem groupTestLikelihood_def (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x : Fin N → Bool) :
    groupTestLikelihood pTP pFP c y x =
      ∏ ν : GroupTestingPool N K, poolTestProb pTP pFP c ν (y.1 ν) x := by rfl
/-- `groupTestLikelihood` restricts to the product over `activePools c`. -/
theorem groupTestLikelihood_eq_prod_activePools (pTP pFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x : Fin N → Bool) :
    groupTestLikelihood pTP pFP c y x =
      ∏ ν ∈ activePools c, poolTestProb pTP pFP c ν (y.1 ν) x := by
  symm; refine Finset.prod_subset (Finset.subset_univ _) fun ν _ hν ↦ ?_
  have hc : c ν = false := by simpa [mem_activePools_iff] using hν
  rw [y.2 ν hc, poolTestProb_of_false_false pTP pFP hc x]

/-- Exact normalization $\sum_{\bm{y}} f(\bm{y} \mid \bm{c}, \bm{x}) = 1$ over `TestOutcome c`. -/
theorem sum_groupTestLikelihood (pTP pFP : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (x : Fin N → Bool) : (∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x) = 1 := by
  rw [← Equiv.sum_comp (testOutcomeEquiv c).symm]
  have hterm : ∀ z : activePools c → Bool,
      groupTestLikelihood pTP pFP c ((testOutcomeEquiv c).symm z) x =
        ∏ ν : activePools c, poolTestProb pTP pFP c ν.1 (z ν) x := fun z ↦ by
    rw [groupTestLikelihood_eq_prod_activePools, ← Finset.prod_coe_sort (activePools c)]
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    rw [testOutcomeEquiv_symm_apply]; split_ifs with h <;> [rfl; exact (h ν.2).elim]
  simp_rw [hterm, ← Fintype.prod_sum (fun (ν : activePools c) b ↦ poolTestProb pTP pFP c ν.1 b x),
    sum_bool_poolTestProb, Finset.prod_const_one]

/-- `groupTestLikelihood` is nonnegative whenever `pTP, pFP ∈ [0, 1]`. -/
theorem groupTestLikelihood_nonneg {pTP pFP : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x : Fin N → Bool) : 0 ≤ groupTestLikelihood pTP pFP c y x :=
  Finset.prod_nonneg fun ν _ ↦ poolTestProb_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ c ν (y.1 ν) x
/-- `groupTestLikelihood` is at most `1` whenever `pTP, pFP ∈ [0, 1]`. -/
theorem groupTestLikelihood_le_one {pTP pFP : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x : Fin N → Bool) : groupTestLikelihood pTP pFP c y x ≤ 1 := by
  rw [← sum_groupTestLikelihood pTP pFP c x]
  exact Finset.single_le_sum
    (fun y' _ ↦ groupTestLikelihood_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y' x) (Finset.mem_univ y)
/-- `groupTestLikelihood` is strictly positive whenever `pTP, pFP ∈ (0, 1)`. -/
theorem groupTestLikelihood_pos {pTP pFP : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x : Fin N → Bool) : 0 < groupTestLikelihood pTP pFP c y x :=
  Finset.prod_pos fun ν _ ↦ poolTestProb_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ (y.2 ν) x

end Channel

/-! ### 4. Prior, Partition Function, Posterior, and Posterior Marginals -/

section Posterior

/-- Independent Bernoulli item prior $\phi(\bm{x}) = \prod_{i=1}^N \{(1 - \theta)(1 - x_i) +
\theta x_i\}$ with prevalence `θ`. -/
def bernoulliItemPrior (θ : ℝ) {N : ℕ} (x : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if x i then θ else 1 - θ
theorem bernoulliItemPrior_def (θ : ℝ) {N : ℕ} (x : Fin N → Bool) :
    bernoulliItemPrior θ x = ∏ i : Fin N, if x i then θ else 1 - θ := by rfl
private lemma sum_prod_mul_bernoulliItemPrior (θ : ℝ) {N : ℕ} (g : Fin N → Bool → ℝ) :
    (∑ x : Fin N → Bool, (∏ k : Fin N, g k (x k)) * bernoulliItemPrior θ x) =
      ∏ k : Fin N, (g k true * θ + g k false * (1 - θ)) := by
  simp_rw [bernoulliItemPrior, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun k b ↦ g k b * if b then θ else 1 - θ), Fintype.sum_bool]; simp

/-- Exact normalization $\sum_{\bm{x}} \phi(\bm{x}) = 1$ of `bernoulliItemPrior` for all `θ : ℝ`. -/
theorem sum_bernoulliItemPrior (θ : ℝ) {N : ℕ} :
    (∑ x : Fin N → Bool, bernoulliItemPrior θ x) = 1 := by
  simpa using sum_prod_mul_bernoulliItemPrior θ (fun (_ : Fin N) _ ↦ 1)
/-- `bernoulliItemPrior θ x` is nonnegative whenever `θ ∈ [0, 1]`. -/
theorem bernoulliItemPrior_nonneg {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N : ℕ} (x : Fin N → Bool) :
    0 ≤ bernoulliItemPrior θ x :=
  Finset.prod_nonneg fun i _ ↦ by cases x i <;> simp <;> linarith
/-- `bernoulliItemPrior θ x` is at most `1` whenever `θ ∈ [0, 1]`. -/
theorem bernoulliItemPrior_le_one {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N : ℕ} (x : Fin N → Bool) :
    bernoulliItemPrior θ x ≤ 1 := by
  rw [← sum_bernoulliItemPrior θ]
  exact Finset.single_le_sum (fun x' _ ↦ bernoulliItemPrior_nonneg hθ₀ hθ₁ x') (Finset.mem_univ x)
/-- `bernoulliItemPrior θ x` is strictly positive whenever `θ ∈ (0, 1)`. -/
theorem bernoulliItemPrior_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N : ℕ} (x : Fin N → Bool) :
    0 < bernoulliItemPrior θ x :=
  Finset.prod_pos fun i _ ↦ by cases x i <;> simp <;> linarith

/-- First moment $\sum_{\bm{x}} x_i \phi(\bm{x}) = \theta$ under `bernoulliItemPrior`. -/
theorem sum_boolReal_mul_bernoulliItemPrior (θ : ℝ) {N : ℕ} (i : Fin N) :
    (∑ x : Fin N → Bool, boolReal (x i) * bernoulliItemPrior θ x) = θ := by
  have hlhs : ∀ x : Fin N → Bool, boolReal (x i) * bernoulliItemPrior θ x =
      (∏ k : Fin N, if k = i then boolReal (x k) else 1) * bernoulliItemPrior θ x := fun x ↦ by simp
  simp_rw [hlhs]; rw [sum_prod_mul_bernoulliItemPrior θ (fun k b ↦ if k = i then boolReal b else 1)]
  have hrhs : ∀ k : Fin N, ((if k = i then boolReal true else 1) * θ +
      (if k = i then boolReal false else 1) * (1 - θ)) = if k = i then θ else 1 := fun k ↦ by
    by_cases hk : k = i <;> simp [hk]
  simp_rw [hrhs]; simp
/-- Complementary first moment $\sum_{\bm{x}} (1 - x_i) \phi(\bm{x}) = 1 - \theta$. -/
theorem sum_one_sub_boolReal_mul_bernoulliItemPrior (θ : ℝ) {N : ℕ} (i : Fin N) :
    (∑ x : Fin N → Bool, (1 - boolReal (x i)) * bernoulliItemPrior θ x) = 1 - θ := by
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, sum_bernoulliItemPrior,
    sum_boolReal_mul_bernoulliItemPrior]
/-- Mixed moment $\sum_{\bm{x}} x_i (1 - x_j) \phi(\bm{x}) = \theta (1 - \theta)$ for `i ≠ j`. -/
theorem sum_boolReal_mul_one_sub_mul_bernoulliItemPrior (θ : ℝ) {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) :
    (∑ x : Fin N → Bool, boolReal (x i) * (1 - boolReal (x j)) * bernoulliItemPrior θ x) =
      θ * (1 - θ) := by
  let g : Fin N → Bool → ℝ := fun k b ↦
    (if k = i then boolReal b else 1) * (if k = j then 1 - boolReal b else 1)
  have hlhs : ∀ x : Fin N → Bool,
      boolReal (x i) * (1 - boolReal (x j)) = ∏ k : Fin N, g k (x k) := fun x ↦ by
    dsimp only [g]; rw [Finset.prod_mul_distrib]; simp
  simp_rw [hlhs, sum_prod_mul_bernoulliItemPrior]
  have hrhs : ∀ k : Fin N, (g k true * θ + g k false * (1 - θ)) =
      (if k = i then θ else 1) * (if k = j then 1 - θ else 1) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [g, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [g, hki]
      · simp [g, hki, hkj]
  simp_rw [hrhs]; rw [Finset.prod_mul_distrib]; simp

/-- Partition function $P_y(\bm{y} \mid \bm{c}) = \sum_{\bm{x}} f(\bm{y} \mid \bm{c}, \bm{x})
\phi(\bm{x})$ in the Bayesian optimal setting. -/
def groupTestPartition (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) : ℝ :=
  ∑ x : Fin N → Bool, groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x
theorem groupTestPartition_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) :
    groupTestPartition pTP pFP θ c y =
      ∑ x : Fin N → Bool, groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x := by rfl
/-- Exact normalization $\sum_{\bm{y}} P_y(\bm{y} \mid \bm{c}) = 1$ over `TestOutcome c`. -/
theorem sum_groupTestPartition (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool) :
    (∑ y : TestOutcome c, groupTestPartition pTP pFP θ c y) = 1 := by
  simp_rw [groupTestPartition]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_groupTestLikelihood, one_mul, sum_bernoulliItemPrior]
/-- `groupTestPartition` lies in `[0, 1]` for `pTP, pFP, θ ∈ [0, 1]` and `(0, 1)` on `(0, 1)`. -/
theorem groupTestPartition_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) : 0 ≤ groupTestPartition pTP pFP θ c y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (groupTestLikelihood_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x)
    (bernoulliItemPrior_nonneg hθ₀ hθ₁ x)
/-- `groupTestPartition` is at most `1` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem groupTestPartition_le_one {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) : groupTestPartition pTP pFP θ c y ≤ 1 :=
  sum_groupTestPartition pTP pFP θ c ▸ Finset.single_le_sum
    (fun y' _ ↦ groupTestPartition_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y') (Finset.mem_univ y)
/-- `groupTestPartition` is strictly positive whenever `pTP, pFP, θ ∈ (0, 1)`. -/
theorem groupTestPartition_pos {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) : 0 < groupTestPartition pTP pFP θ c y :=
  Finset.sum_pos (fun x _ ↦ mul_pos (groupTestLikelihood_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x)
    (bernoulliItemPrior_pos hθ₀ hθ₁ x)) Finset.univ_nonempty
/-- If `pTP, pFP, θ ∈ [0, 1]` and `groupTestPartition = 0`, every joint summand vanishes. -/
theorem eq_zero_of_groupTestPartition_eq_zero {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {y : TestOutcome c}
    (hZ : groupTestPartition pTP pFP θ c y = 0) (x : Fin N → Bool) :
    groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
    mul_nonneg (groupTestLikelihood_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x')
      (bernoulliItemPrior_nonneg hθ₀ hθ₁ x')).mp hZ x (Finset.mem_univ x)

/-- Bayes-optimal posterior distribution $P(\bm{x} \mid \bm{y}, \bm{c}) =
f(\bm{y} \mid \bm{c}, \bm{x}) \phi(\bm{x}) / P_y(\bm{y} \mid \bm{c})$. -/
noncomputable def groupTestPosterior (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x : Fin N → Bool) : ℝ :=
  groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x / groupTestPartition pTP pFP θ c y
theorem groupTestPosterior_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x : Fin N → Bool) :
    groupTestPosterior pTP pFP θ c y x = groupTestLikelihood pTP pFP c y x *
      bernoulliItemPrior θ x / groupTestPartition pTP pFP θ c y := by rfl

/-- Exact Bayes product identity $P_y P = f \phi$ for `pTP, pFP, θ ∈ [0, 1]`. -/
theorem groupTestPartition_mul_groupTestPosterior {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP)
    (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x : Fin N → Bool) :
    groupTestPartition pTP pFP θ c y * groupTestPosterior pTP pFP θ c y x =
      groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x := by
  by_cases hZ : groupTestPartition pTP pFP θ c y = 0
  · rw [hZ, zero_mul, eq_zero_of_groupTestPartition_eq_zero hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hZ x]
  · exact mul_div_cancel₀ _ hZ

/-- Whenever `groupTestPartition ≠ 0`, `groupTestPosterior` sums to `1` over `x : Fin N → Bool`. -/
theorem sum_groupTestPosterior {pTP pFP θ : ℝ} {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {y : TestOutcome c} (hZ : groupTestPartition pTP pFP θ c y ≠ 0) :
    (∑ x : Fin N → Bool, groupTestPosterior pTP pFP θ c y x) = 1 := by
  simp_rw [groupTestPosterior, div_eq_mul_inv, ← Finset.sum_mul, ← groupTestPartition_def,
    mul_inv_cancel₀ hZ]

/-- `groupTestPosterior` is nonnegative whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem groupTestPosterior_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x : Fin N → Bool) :
    0 ≤ groupTestPosterior pTP pFP θ c y x :=
  div_nonneg (mul_nonneg (groupTestLikelihood_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x)
    (bernoulliItemPrior_nonneg hθ₀ hθ₁ x))
    (groupTestPartition_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y)
/-- `groupTestPosterior` is at most `1` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem groupTestPosterior_le_one {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x : Fin N → Bool) :
    groupTestPosterior pTP pFP θ c y x ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum
    (fun x' _ ↦ mul_nonneg (groupTestLikelihood_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x')
      (bernoulliItemPrior_nonneg hθ₀ hθ₁ x')) (Finset.mem_univ x))
    (groupTestPartition_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y)
/-- `groupTestPosterior` is strictly positive whenever `pTP, pFP, θ ∈ (0, 1)`. -/
theorem groupTestPosterior_pos {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x : Fin N → Bool) :
    0 < groupTestPosterior pTP pFP θ c y x :=
  div_pos (mul_pos (groupTestLikelihood_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x)
    (bernoulliItemPrior_pos hθ₀ hθ₁ x)) (groupTestPartition_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y)

/-- Bayes-optimal / Nishimori expectation identity for all `pTP, pFP, θ ∈ [0, 1]`. -/
theorem sum_prior_likelihood_eq_sum_partition_posterior {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP)
    (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (g : TestOutcome c → (Fin N → Bool) → ℝ) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * g y x0) =
      ∑ y : TestOutcome c, groupTestPartition pTP pFP θ c y *
        ∑ x : Fin N → Bool, groupTestPosterior pTP pFP θ c y x * g y x := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc (groupTestPartition pTP pFP θ c y),
    groupTestPartition_mul_groupTestPosterior hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y x]; ring

/-- Posterior marginal probability $\rho_i(\bm{y}, \bm{c}) = \sum_{\bm{x}} x_i P(\bm{x} \mid
\bm{y}, \bm{c})$ of item `i`. -/
noncomputable def posteriorMarginal (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (i : Fin N) : ℝ :=
  ∑ x : Fin N → Bool, boolReal (x i) * groupTestPosterior pTP pFP θ c y x
theorem posteriorMarginal_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (i : Fin N) :
    posteriorMarginal pTP pFP θ c y i =
      ∑ x : Fin N → Bool, boolReal (x i) * groupTestPosterior pTP pFP θ c y x := by rfl

/-- `posteriorMarginal` is nonnegative whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem posteriorMarginal_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    0 ≤ posteriorMarginal pTP pFP θ c y i :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (boolReal_nonneg (x i))
    (groupTestPosterior_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y x)
/-- `posteriorMarginal` is at most `1` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem posteriorMarginal_le_one {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    posteriorMarginal pTP pFP θ c y i ≤ 1 := by
  by_cases hZ : groupTestPartition pTP pFP θ c y = 0
  · simp [posteriorMarginal, groupTestPosterior, hZ]
  · rw [← sum_groupTestPosterior hZ]
    exact Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_left
      (groupTestPosterior_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y x) (boolReal_le_one (x i))
/-- `posteriorMarginal` lies in `[0, 1]` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem posteriorMarginal_mem_Icc {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    posteriorMarginal pTP pFP θ c y i ∈ Set.Icc 0 1 :=
  ⟨posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i,
    posteriorMarginal_le_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i⟩
/-- When `groupTestPartition ≠ 0`, `1 - posteriorMarginal` equals $\sum_{\bm{x}} (1 - x_i) P$. -/
theorem one_sub_posteriorMarginal {pTP pFP θ : ℝ} {N K : ℕ} {c : GroupTestingPool N K → Bool}
    {y : TestOutcome c} (hZ : groupTestPartition pTP pFP θ c y ≠ 0) (i : Fin N) :
    1 - posteriorMarginal pTP pFP θ c y i =
      ∑ x : Fin N → Bool, (1 - boolReal (x i)) * groupTestPosterior pTP pFP θ c y x := by
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, sum_groupTestPosterior hZ, posteriorMarginal]
/-- `posteriorMarginal` is strictly positive whenever `pTP, pFP, θ ∈ (0, 1)`. -/
theorem posteriorMarginal_pos {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    0 < posteriorMarginal pTP pFP θ c y i := by
  have hpos : 0 < boolReal ((fun _ : Fin N ↦ true) i) *
      groupTestPosterior pTP pFP θ c y (fun _ ↦ true) := by
    simpa using groupTestPosterior_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y (fun _ ↦ true)
  exact hpos.trans_le (Finset.single_le_sum (fun x _ ↦ mul_nonneg (boolReal_nonneg (x i))
    (groupTestPosterior_nonneg hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀.le hθ₁.le c y x))
    (Finset.mem_univ (fun _ ↦ true)))
/-- `posteriorMarginal` is strictly less than `1` whenever `pTP, pFP, θ ∈ (0, 1)`. -/
theorem posteriorMarginal_lt_one {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    posteriorMarginal pTP pFP θ c y i < 1 := by
  have hZ := (groupTestPartition_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y).ne'
  suffices hsub : 0 < 1 - posteriorMarginal pTP pFP θ c y i by linarith
  rw [one_sub_posteriorMarginal hZ i]
  have hpos : 0 < (1 - boolReal ((fun _ : Fin N ↦ false) i)) *
      groupTestPosterior pTP pFP θ c y (fun _ ↦ false) := by
    simpa using groupTestPosterior_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y (fun _ ↦ false)
  exact hpos.trans_le (Finset.single_le_sum (fun x _ ↦ mul_nonneg (one_sub_boolReal_nonneg (x i))
    (groupTestPosterior_nonneg hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀.le hθ₁.le c y x))
    (Finset.mem_univ (fun _ ↦ false)))
/-- `posteriorMarginal` lies strictly in `(0, 1)` whenever `pTP, pFP, θ ∈ (0, 1)`. -/
theorem posteriorMarginal_mem_Ioo {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    posteriorMarginal pTP pFP θ c y i ∈ Set.Ioo 0 1 :=
  ⟨posteriorMarginal_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i,
    posteriorMarginal_lt_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i⟩

/-- Numerator identity $P_y(\bm{y} \mid \bm{c}) \rho_i(\bm{y}, \bm{c}) = \sum_{\bm{x}} x_i f \phi$
for `pTP, pFP, θ ∈ [0, 1]`. -/
theorem groupTestPartition_mul_posteriorMarginal {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP)
    (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    groupTestPartition pTP pFP θ c y * posteriorMarginal pTP pFP θ c y i =
      ∑ x : Fin N → Bool,
        boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x := by
  rw [posteriorMarginal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_left_comm,
    groupTestPartition_mul_groupTestPosterior hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y x, mul_assoc]

/-- Complementary numerator identity $P_y (1 - \rho_i) = \sum_{\bm{x}} (1 - x_i) f \phi$ for
`pTP, pFP, θ ∈ [0, 1]`. -/
theorem groupTestPartition_mul_one_sub_posteriorMarginal {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP)
    (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    groupTestPartition pTP pFP θ c y * (1 - posteriorMarginal pTP pFP θ c y i) =
      ∑ x : Fin N → Bool,
        (1 - boolReal (x i)) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x := by
  rw [mul_sub, mul_one,
    groupTestPartition_mul_posteriorMarginal hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i,
    groupTestPartition_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Marginal Nishimori identity $\mathbb{E}[x_i^{(0)} h(\bm{y})] = \sum_{\bm{y}} P_y \rho_i h$ for
`pTP, pFP, θ ∈ [0, 1]`. -/
theorem sum_prior_likelihood_boolReal_eq_sum_partition_posteriorMarginal {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool) (i : Fin N)
    (h : TestOutcome c → ℝ) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * (boolReal (x0 i) * h y)) =
      ∑ y : TestOutcome c,
        groupTestPartition pTP pFP θ c y * (posteriorMarginal pTP pFP θ c y i * h y) := by
  rw [sum_prior_likelihood_eq_sum_partition_posterior hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c
    (fun y x ↦ boolReal (x i) * h y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1; rw [posteriorMarginal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Complementary marginal Nishimori identity $\mathbb{E}[(1 - x_i^{(0)}) h(\bm{y})] =
\sum_{\bm{y}} P_y (1 - \rho_i) h$ for `pTP, pFP, θ ∈ [0, 1]`. -/
theorem sum_prior_likelihood_one_sub_boolReal_eq_sum_partition_one_sub_posteriorMarginal
    {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool) (i : Fin N)
    (h : TestOutcome c → ℝ) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * ((1 - boolReal (x0 i)) * h y)) =
      ∑ y : TestOutcome c,
        groupTestPartition pTP pFP θ c y * ((1 - posteriorMarginal pTP pFP θ c y i) * h y) := by
  rw [sum_prior_likelihood_eq_sum_partition_posterior hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c
    (fun y x ↦ (1 - boolReal (x i)) * h y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc,
    groupTestPartition_mul_one_sub_posteriorMarginal hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc (groupTestPartition pTP pFP θ c y),
    groupTestPartition_mul_groupTestPosterior hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y x]; ring

end Posterior

/-! ### 5. Single-Step Replica and Belief-Propagation Cavity Combiners -/

section CavityCombiners

/-- Variable-node (item) cavity combiner
$\mu(\hat{\bm{\mu}}, \theta) = \frac{\theta \prod_\gamma \hat{\mu}_\gamma}{(1 - \theta)
\prod_\gamma (1 - \hat{\mu}_\gamma) + \theta \prod_\gamma \hat{\mu}_\gamma}$. -/
noncomputable def cavityItemCombine {ι : Type*} [Fintype ι] (θ : ℝ) (mTilde : ι → ℝ) : ℝ :=
  (θ * ∏ γ : ι, mTilde γ) / ((1 - θ) * (∏ γ : ι, (1 - mTilde γ)) + θ * ∏ γ : ι, mTilde γ)

theorem cavityItemCombine_def {ι : Type*} [Fintype ι] (θ : ℝ) (mTilde : ι → ℝ) :
    cavityItemCombine θ mTilde =
      (θ * ∏ γ : ι, mTilde γ) /
        ((1 - θ) * (∏ γ : ι, (1 - mTilde γ)) + θ * ∏ γ : ι, mTilde γ) := by rfl
@[simp] theorem cavityItemCombine_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (θ : ℝ)
    (mTilde : ι → ℝ) : cavityItemCombine θ mTilde = θ := by simp [cavityItemCombine]

/-- `cavityItemCombine θ` is Borel measurable on `(ι → ℝ)`. -/
theorem measurable_cavityItemCombine {ι : Type*} [Fintype ι] (θ : ℝ) :
    Measurable (cavityItemCombine θ : (ι → ℝ) → ℝ) := by
  have hprod : Measurable (fun mTilde : ι → ℝ ↦ ∏ γ : ι, mTilde γ) :=
    Finset.measurable_prod Finset.univ fun γ _ ↦ measurable_pi_apply γ
  have hprod_sub : Measurable (fun mTilde : ι → ℝ ↦ ∏ γ : ι, (1 - mTilde γ)) :=
    Finset.measurable_prod Finset.univ fun γ _ ↦ measurable_const.sub (measurable_pi_apply γ)
  exact (measurable_const.mul hprod).div
    ((measurable_const.mul hprod_sub).add (measurable_const.mul hprod))

/-- Denominator positivity of `cavityItemCombine` when `θ ∈ (0, 1)` and `mTilde γ ∈ (0, 1)`. -/
theorem cavityItemCombine_denom_pos {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {mTilde : ι → ℝ} (hm : ∀ γ, mTilde γ ∈ Set.Ioo 0 1) :
    0 < (1 - θ) * (∏ γ : ι, (1 - mTilde γ)) + θ * ∏ γ : ι, mTilde γ :=
  add_pos (mul_pos (by linarith) (Finset.prod_pos fun γ _ ↦ sub_pos.mpr (hm γ).2))
    (mul_pos hθ₀ (Finset.prod_pos fun γ _ ↦ (hm γ).1))
/-- `cavityItemCombine θ` maps `[0, 1]^ι` into `[0, 1]` whenever `θ ∈ [0, 1]`. -/
theorem cavityItemCombine_mem_Icc {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {mTilde : ι → ℝ} (hm : ∀ γ, mTilde γ ∈ Set.Icc 0 1) :
    cavityItemCombine θ mTilde ∈ Set.Icc 0 1 := by
  have hA : 0 ≤ (1 - θ) * ∏ γ : ι, (1 - mTilde γ) :=
    mul_nonneg (by linarith) (Finset.prod_nonneg fun γ _ ↦ sub_nonneg.mpr (hm γ).2)
  have hB : 0 ≤ θ * ∏ γ : ι, mTilde γ :=
    mul_nonneg hθ₀ (Finset.prod_nonneg fun γ _ ↦ (hm γ).1)
  exact ⟨div_nonneg hB (add_nonneg hA hB),
    div_le_one_of_le₀ (le_add_of_nonneg_left hA) (add_nonneg hA hB)⟩
/-- `cavityItemCombine θ` preserves `(0, 1)` whenever `θ ∈ (0, 1)` and `mTilde γ ∈ (0, 1)`. -/
theorem cavityItemCombine_mem_Ioo {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {mTilde : ι → ℝ} (hm : ∀ γ, mTilde γ ∈ Set.Ioo 0 1) :
    cavityItemCombine θ mTilde ∈ Set.Ioo 0 1 := by
  have hA : 0 < (1 - θ) * ∏ γ : ι, (1 - mTilde γ) :=
    mul_pos (by linarith) (Finset.prod_pos fun γ _ ↦ sub_pos.mpr (hm γ).2)
  have hB : 0 < θ * ∏ γ : ι, mTilde γ := mul_pos hθ₀ (Finset.prod_pos fun γ _ ↦ (hm γ).1)
  exact ⟨div_pos hB (add_pos hA hB), (div_lt_one (add_pos hA hB)).mpr (lt_add_of_pos_left _ hA)⟩
/-- Complementary formula for `1 - cavityItemCombine θ mTilde` on `(0, 1)`. -/
theorem one_sub_cavityItemCombine {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {mTilde : ι → ℝ} (hm : ∀ γ, mTilde γ ∈ Set.Ioo 0 1) :
    1 - cavityItemCombine θ mTilde =
      ((1 - θ) * ∏ γ : ι, (1 - mTilde γ)) /
        ((1 - θ) * (∏ γ : ι, (1 - mTilde γ)) + θ * ∏ γ : ι, mTilde γ) := by
  rw [cavityItemCombine, one_sub_div (cavityItemCombine_denom_pos hθ₀ hθ₁ hm).ne']; ring_nf
/-- Posterior odds of `cavityItemCombine θ mTilde` equal prior odds times product message odds. -/
theorem cavityItemCombine_div_one_sub {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {mTilde : ι → ℝ} (hm : ∀ γ, mTilde γ ∈ Set.Ioo 0 1) :
    cavityItemCombine θ mTilde / (1 - cavityItemCombine θ mTilde) =
      (θ / (1 - θ)) * ∏ γ : ι, (mTilde γ / (1 - mTilde γ)) := by
  have hden := (cavityItemCombine_denom_pos hθ₀ hθ₁ hm).ne'
  have hsub_ne : (1 - θ : ℝ) ≠ 0 := by linarith
  have hprod_ne : (∏ γ : ι, (1 - mTilde γ)) ≠ 0 :=
    (Finset.prod_pos fun γ _ ↦ sub_pos.mpr (hm γ).2).ne'
  rw [one_sub_cavityItemCombine hθ₀ hθ₁ hm, cavityItemCombine, div_div_div_cancel_right₀ hden,
    Finset.prod_div_distrib]
  field_simp [hsub_ne, hprod_ne]
/-- Dividing posterior odds of `cavityItemCombine` by prior odds `θ / (1 - θ)` yields
$\prod_\gamma \frac{\tilde{m}_\gamma}{1 - \tilde{m}_\gamma}$. -/
theorem cavityItemCombine_odds_div_prior_odds {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) {mTilde : ι → ℝ} (hm : ∀ γ, mTilde γ ∈ Set.Ioo 0 1) :
    (cavityItemCombine θ mTilde / (1 - cavityItemCombine θ mTilde)) / (θ / (1 - θ)) =
      ∏ γ : ι, (mTilde γ / (1 - mTilde γ)) := by
  rw [cavityItemCombine_div_one_sub hθ₀ hθ₁ hm,
    mul_div_cancel_left₀ _ (div_ne_zero hθ₀.ne' (by linarith))]

/-- Factor-node (pool) cavity combiner $\hat{\mu}(u, w, \bm{m}) =
\frac{u}{u (2 - \prod_j (1 - m_j)) + w \prod_j (1 - m_j)}$. -/
noncomputable def cavityPoolCombine {κ : Type*} [Fintype κ] (u w : ℝ) (m : κ → ℝ) : ℝ :=
  u / (u * (2 - ∏ j : κ, (1 - m j)) + w * ∏ j : κ, (1 - m j))
theorem cavityPoolCombine_def {κ : Type*} [Fintype κ] (u w : ℝ) (m : κ → ℝ) :
    cavityPoolCombine u w m = u / (u * (2 - ∏ j : κ, (1 - m j)) + w * ∏ j : κ, (1 - m j)) := by rfl
@[simp] theorem cavityPoolCombine_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ] (u w : ℝ)
    (m : κ → ℝ) : cavityPoolCombine u w m = u / (u + w) := by simp [cavityPoolCombine]; ring_nf
/-- Replica-form rewrite $u / (u + u (1 - q) + w q)$ of `cavityPoolCombine`. -/
theorem cavityPoolCombine_eq_div_add {κ : Type*} [Fintype κ] (u w : ℝ) (m : κ → ℝ) :
    cavityPoolCombine u w m =
      u / (u + u * (1 - ∏ j : κ, (1 - m j)) + w * ∏ j : κ, (1 - m j)) := by
  rw [cavityPoolCombine]; congr 1; ring
/-- `cavityPoolCombine u w` is Borel measurable on `(κ → ℝ)`. -/
theorem measurable_cavityPoolCombine {κ : Type*} [Fintype κ] (u w : ℝ) :
    Measurable (cavityPoolCombine u w : (κ → ℝ) → ℝ) := by
  have hq : Measurable (fun m : κ → ℝ ↦ ∏ j : κ, (1 - m j)) :=
    Finset.measurable_prod Finset.univ fun j _ ↦ measurable_const.sub (measurable_pi_apply j)
  exact measurable_const.div
    ((measurable_const.mul (measurable_const.sub hq)).add (measurable_const.mul hq))
private lemma cavityPoolCombine_denom_gt {κ : Type*} [Fintype κ] {u w : ℝ} (hu : 0 < u)
    (hw : 0 < w) {m : κ → ℝ} (hm : ∀ j, m j ∈ Set.Icc 0 1) :
    u < u * (2 - ∏ j : κ, (1 - m j)) + w * ∏ j : κ, (1 - m j) := by
  set q : ℝ := ∏ j : κ, (1 - m j)
  have hq₀ : 0 ≤ q := Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hm j).2
  have hq₁ : q ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hm j).2)
    (fun j _ ↦ sub_le_self 1 (hm j).1)
  have hextra : 0 < u * (1 - q) + w * q := by
    rcases eq_or_lt_of_le hq₀ with hq_eq | hq_pos
    · rw [← hq_eq]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le (sub_nonneg.mpr hq₁)) (mul_pos hw hq_pos)
  linarith
/-- Denominator positivity of `cavityPoolCombine u w m` when `0 < u`, `0 < w`, `m j ∈ [0, 1]`. -/
theorem cavityPoolCombine_denom_pos {κ : Type*} [Fintype κ] {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    {m : κ → ℝ} (hm : ∀ j, m j ∈ Set.Icc 0 1) :
    0 < u * (2 - ∏ j : κ, (1 - m j)) + w * ∏ j : κ, (1 - m j) :=
  hu.trans (cavityPoolCombine_denom_gt hu hw hm)
/-- `cavityPoolCombine u w` maps `[0, 1]^κ` strictly into `(0, 1)` whenever `0 < u` and `0 < w`. -/
theorem cavityPoolCombine_mem_Ioo {κ : Type*} [Fintype κ] {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    {m : κ → ℝ} (hm : ∀ j, m j ∈ Set.Icc 0 1) :
    cavityPoolCombine u w m ∈ Set.Ioo 0 1 := by
  have hgt := cavityPoolCombine_denom_gt hu hw hm
  have hpos := hu.trans hgt
  exact ⟨div_pos hu hpos, (div_lt_one hpos).mpr hgt⟩
/-- Complementary formula for `1 - cavityPoolCombine u w m` for `0 < u`, `0 < w`, `m j ∈ [0, 1]`. -/
theorem one_sub_cavityPoolCombine {κ : Type*} [Fintype κ] {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    {m : κ → ℝ} (hm : ∀ j, m j ∈ Set.Icc 0 1) :
    1 - cavityPoolCombine u w m =
      (u * (1 - ∏ j : κ, (1 - m j)) + w * ∏ j : κ, (1 - m j)) /
        (u * (2 - ∏ j : κ, (1 - m j)) + w * ∏ j : κ, (1 - m j)) := by
  rw [cavityPoolCombine, one_sub_div (cavityPoolCombine_denom_pos hu hw hm).ne']; ring_nf

end CavityCombiners

/-! ### 6. Concrete Intended-Domain Non-Vacuity Benchmarks -/

section Benchmark

/-- First disjoint size-2 pool `{0, 1}` in `GroupTestingPool 4 2`. -/
@[expose] def disjointPool01 : GroupTestingPool 4 2 := ⟨{0, 1}, by decide⟩
/-- Second disjoint size-2 pool `{2, 3}` in `GroupTestingPool 4 2`. -/
@[expose] def disjointPool23 : GroupTestingPool 4 2 := ⟨{2, 3}, by decide⟩
/-- Explicit `(K = 2, C = 1)`-regular `2`-test pooling on `N = 4` items testing `{0, 1}` and
`{2, 3}`. -/
@[expose] def disjointPooling42 (ν : GroupTestingPool 4 2) : Bool :=
  decide (ν = disjointPool01 ∨ ν = disjointPool23)
/-- Mixed test outcome on `disjointPooling42`: `true` on `{0, 1}` and `false` on `{2, 3}`. -/
@[expose] def disjointOutcomePosNeg : TestOutcome disjointPooling42 :=
  ⟨fun ν ↦ decide (ν = disjointPool01), fun ν hν ↦ by
    simp only [disjointPooling42, decide_eq_false_iff_not, not_or] at hν; simp [hν.1]⟩
/-- `disjointPooling42` is a `(K = 2, C = 1)`-regular `2`-test pooling on `4` items. -/
theorem isRegularPooling_disjointPooling42 : IsRegularPooling 4 2 2 1 disjointPooling42 := by
  decide
/-- The regular pooling ensemble count $\mathcal{D}$ for $(4, 2, 2, 1)$ is strictly positive. -/
theorem regularPoolingCount_four_two_two_one_pos : 0 < regularPoolingCount 4 2 2 1 :=
  regularPoolingCount_pos_iff.mpr ⟨disjointPooling42, isRegularPooling_disjointPooling42⟩

private lemma activePools_disjointPooling42 :
    activePools disjointPooling42 = {disjointPool01, disjointPool23} := by decide
private lemma disjointPool01_ne_disjointPool23 : disjointPool01 ≠ disjointPool23 := by decide
private def fin4Tuple (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
private lemma sum_fin_four_bool (f : (Fin 4 → Bool) → ℝ) :
    (∑ x : Fin 4 → Bool, f x) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, f (fin4Tuple b0 b1 b2 b3) := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun ⟨b0, b1, b2, b3⟩ ↦ fin4Tuple b0 b1 b2 b3
      invFun := fun x ↦ (x 0, x 1, x 2, x 3)
      left_inv := fun ⟨b0, b1, b2, b3⟩ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]; simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]

private lemma partition_mul_marginal_diff_disjointPooling42 {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    groupTestPartition pTP pFP θ disjointPooling42 disjointOutcomePosNeg *
        (posteriorMarginal pTP pFP θ disjointPooling42 disjointOutcomePosNeg 0 -
          posteriorMarginal pTP pFP θ disjointPooling42 disjointOutcomePosNeg 2) =
      θ * (1 - θ) ^ 2 * (pTP - pFP) := by
  rw [mul_sub, groupTestPartition_mul_posteriorMarginal hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁,
    groupTestPartition_mul_posteriorMarginal hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁,
    ← Finset.sum_sub_distrib]
  have hlik : ∀ x : Fin 4 → Bool,
      groupTestLikelihood pTP pFP disjointPooling42 disjointOutcomePosNeg x =
        (if x 0 || x 1 then pTP else pFP) * (if x 2 || x 3 then 1 - pTP else 1 - pFP) := fun x ↦ by
    rw [groupTestLikelihood_eq_prod_activePools, activePools_disjointPooling42,
      Finset.prod_pair disjointPool01_ne_disjointPool23]
    have hc01 : disjointPooling42 disjointPool01 = true := by decide
    have hc23 : disjointPooling42 disjointPool23 = true := by decide
    have hy01 : disjointOutcomePosNeg.1 disjointPool01 = true := by decide
    have hy23 : disjointOutcomePosNeg.1 disjointPool23 = false := by decide
    have hor01 : poolOrState disjointPool01 x = (x 0 || x 1) := by
      rw [Bool.eq_iff_iff, poolOrState_eq_true_iff]; simp [disjointPool01, poolItems]
    have hor23 : poolOrState disjointPool23 x = (x 2 || x 3) := by
      rw [Bool.eq_iff_iff, poolOrState_eq_true_iff]; simp [disjointPool23, poolItems]
    rw [poolTestProb_of_true pTP pFP hc01, poolTestProb_of_true pTP pFP hc23,
      hy01, hy23, hor01, hor23]
    cases x 0 || x 1 <;> cases x 2 || x 3 <;> simp
  have hprior : ∀ x : Fin 4 → Bool, bernoulliItemPrior θ x =
      ((if x 0 then θ else 1 - θ) * (if x 1 then θ else 1 - θ) *
        (if x 2 then θ else 1 - θ)) * (if x 3 then θ else 1 - θ) := fun x ↦ by
    simp only [bernoulliItemPrior, Fin.prod_univ_four]
  simp_rw [hlik, hprior]; rw [sum_fin_four_bool]; dsimp only [fin4Tuple]
  simp only [Fintype.sum_bool, Bool.true_or, Bool.false_or, ↓reduceIte,
    Bool.false_eq_true, boolReal_true, boolReal_false]
  ring

/-- Under any informative noisy channel (`0 < pFP < pTP < 1`) and nontrivial prevalence
(`0 < θ < 1`), item `0` in the positive pool has strictly larger posterior marginal than item `2`
in the negative pool. -/
theorem posteriorMarginal_disjointPooling42_two_lt_zero {pTP pFP θ : ℝ}
    (hpFP₀ : 0 < pFP) (hpFP_lt : pFP < pTP) (hpTP₁ : pTP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    posteriorMarginal pTP pFP θ disjointPooling42 disjointOutcomePosNeg 2 <
      posteriorMarginal pTP pFP θ disjointPooling42 disjointOutcomePosNeg 0 := by
  have hpTP₀ : 0 < pTP := hpFP₀.trans hpFP_lt
  have hpFP₁ : pFP < 1 := hpFP_lt.trans hpTP₁
  have hZ := groupTestPartition_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁
    disjointPooling42 disjointOutcomePosNeg
  have hprod : 0 < groupTestPartition pTP pFP θ disjointPooling42 disjointOutcomePosNeg *
      (posteriorMarginal pTP pFP θ disjointPooling42 disjointOutcomePosNeg 0 -
        posteriorMarginal pTP pFP θ disjointPooling42 disjointOutcomePosNeg 2) := by
    rw [partition_mul_marginal_diff_disjointPooling42 hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le
      hθ₀.le hθ₁.le]
    exact mul_pos (mul_pos hθ₀ (pow_pos (by linarith) 2)) (by linarith)
  linarith [pos_of_mul_pos_right hprod hZ.le]

/-- Concrete benchmark (`pTP = 9 / 10`, `pFP = 1 / 10`, `θ = 1 / 4`): item `2` in the negative
pool has strictly smaller posterior marginal than item `0` in the positive pool. -/
theorem posteriorMarginal_disjointPooling42_benchmark_lt :
    posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg 2 <
      posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg 0 := by
  refine posteriorMarginal_disjointPooling42_two_lt_zero ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- First overlapping size-3 pool `{0, 1, 2}` in `GroupTestingPool 6 3`. -/
def tetrahedralPool012 : GroupTestingPool 6 3 := ⟨{0, 1, 2}, by decide⟩
/-- Second overlapping size-3 pool `{0, 3, 4}` in `GroupTestingPool 6 3`. -/
def tetrahedralPool034 : GroupTestingPool 6 3 := ⟨{0, 3, 4}, by decide⟩
/-- Third overlapping size-3 pool `{1, 3, 5}` in `GroupTestingPool 6 3`. -/
def tetrahedralPool135 : GroupTestingPool 6 3 := ⟨{1, 3, 5}, by decide⟩
/-- Fourth overlapping size-3 pool `{2, 4, 5}` in `GroupTestingPool 6 3`. -/
def tetrahedralPool245 : GroupTestingPool 6 3 := ⟨{2, 4, 5}, by decide⟩
/-- Explicit overlapping `(K = 3, C = 2)`-regular `4`-test pooling on `N = 6` items testing
`{0, 1, 2}`, `{0, 3, 4}`, `{1, 3, 5}`, and `{2, 4, 5}`. -/
def tetrahedralPooling63 (ν : GroupTestingPool 6 3) : Bool :=
  decide (ν = tetrahedralPool012 ∨ ν = tetrahedralPool034 ∨
    ν = tetrahedralPool135 ∨ ν = tetrahedralPool245)
theorem tetrahedralPooling63_def (ν : GroupTestingPool 6 3) :
    tetrahedralPooling63 ν = decide (ν = tetrahedralPool012 ∨ ν = tetrahedralPool034 ∨
      ν = tetrahedralPool135 ∨ ν = tetrahedralPool245) := by rfl
/-- `tetrahedralPooling63` is an overlapping `(K = 3, C = 2)`-regular `4`-test pooling on `6`
items. -/
theorem isRegularPooling_tetrahedralPooling63 : IsRegularPooling 6 3 4 2 tetrahedralPooling63 := by
  decide
/-- The regular pooling ensemble count $\mathcal{D}$ for `(6, 3, 4, 2)` is strictly positive. -/
theorem regularPoolingCount_six_three_four_two_pos : 0 < regularPoolingCount 6 3 4 2 :=
  regularPoolingCount_pos_iff.mpr ⟨tetrahedralPooling63, isRegularPooling_tetrahedralPooling63⟩

end Benchmark

attribute [nolint defsWithUnderscore]
  GroupTestingPool IsRegularPooling TestOutcome activeItemPools activePools bernoulliItemPrior
  boolReal cavityItemCombine cavityPoolCombine disjointOutcomePosNeg disjointPool01 disjointPool23
  disjointPooling42 groupTestLikelihood groupTestPartition groupTestPosterior
  instDecidablePredIsRegularPooling instInhabitedTestOutcome itemPools poolItems poolOrState
  poolTestProb posteriorMarginal regularPoolingCount regularPoolingFinset testOutcomeEquiv
  tetrahedralPool012 tetrahedralPool034 tetrahedralPool135 tetrahedralPool245 tetrahedralPooling63

end Papers.arxiv_2110_10877
