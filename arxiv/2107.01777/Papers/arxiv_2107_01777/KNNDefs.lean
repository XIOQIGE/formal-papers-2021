module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Topology.MetricSpace.AlmostHomogeneous
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2107_01777.Defs

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions and Combinatorics for the $k$NN Regressor

Defines the $k$-nearest neighbor ($k$NN) regressor with deterministic distance-then-index
tie-breaking, Uniform Class Imbalance (UCI), metric covering numbers, open-ball shattering
coefficients, the dense-covariates and Hölder-smoothness assumptions, and the exact
combinatorial and measurability properties of $k$-NN index sets from Section 5 of Singh and Khim,
*Optimal Binary Classification Beyond Accuracy* (`arXiv:2107.01777`).

## Main declarations

- `knnPerm`, `knnPerm_mono`, `knnPerm_tie_lt`, `knnSet`, `knnSet_card`, `knnRegressor`,
  `knnSmoothMean`, `IsValidKNNOrdering`: deterministic distance-then-index $k$NN ordering,
  index sets, empirical regressor, and smoothed regression mean.
- `IsUniformClassImbalance`, `HasAsymptoticUCI`: Uniform Class Imbalance (UCI) conditions.
- `coveringNumber`, `openBallClass`, `ballShatteringCoeff`, `IsDenseCovariates`, `IsHolderReg`:
  metric covering number (via `Metric.openCoveringNumber`), open-ball shattering coefficient (via
  `ProbabilityTheory.growthFunction`), dense covariates (including automatic total boundedness and
  separability), and Hölder smoothness (via `HolderWith`).
- `knnImage`, `knnPairSet`, `card_knnImage_le_ballShatteringCoeff_of_ballRealizable`,
  `card_knnImage_le_ballShatteringCoeff_sq`, `measurableSet_mem_tupleTrace_openBallClass`:
  cardinality bounds ($S(n)$ under ball-realizability and $S(n)^2$ unconditionally under
  distance-then-index tie-breaking) and product measurability of open-ball traces.

## Source correspondence

- `main.tex` Section 5 (`sec:uniform_error`, `eqn:KNNRegressor`,
  `definition:uniformClassImbalance`, `assumption:denseCovariates`,
  `assumption:holderContinuity`) and `appendix.tex` Section B.1 (`app:knn_upper_bound_proofs`).

## Formalization Notes

See `Papers/arxiv_2107_01777/KNNUniformUpper.lean` and `README.md#formalization-notes` for
the `|Σ| ≤ S(n)` tie-breaking erratum (`appendix.tex:722`) and its sharp repairs proved here.
-/

public section

namespace Papers.arxiv_2107_01777

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### $k$-Nearest Neighbor Ordering and Regressor -/

section KNNRegressorDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Deterministic distance-then-index tie-breaking permutation sorting sample indices `i : Fin n`
by `(dist (xs i) x, i.val)` in ascending lexicographic order. -/
noncomputable def knnPerm {n : ℕ} (xs : Fin n → X) (x : X) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n => dist (xs i) x)

theorem knnPerm_def {n : ℕ} (xs : Fin n → X) (x : X) :
    knnPerm xs x = Tuple.sort (fun i : Fin n => dist (xs i) x) := by rfl

/-- Distances to `x` along `knnPerm xs x` are nondecreasing. -/
theorem knnPerm_mono {n : ℕ} (xs : Fin n → X) (x : X) {i j : Fin n} (hij : i ≤ j) :
    dist (xs (knnPerm xs x i)) x ≤ dist (xs (knnPerm xs x j)) x :=
  Tuple.monotone_sort (fun l : Fin n => dist (xs l) x) hij

/-- Equal distances in `knnPerm xs x` are broken strictly by ascending sample index. -/
theorem knnPerm_tie_lt {n : ℕ} (xs : Fin n → X) (x : X) {i j : Fin n}
    (heq : dist (xs (knnPerm xs x i)) x = dist (xs (knnPerm xs x j)) x) (hij : i < j) :
    (knnPerm xs x i).val < (knnPerm xs x j).val := by
  have hle : knnPerm xs x i ≤ knnPerm xs x j :=
    Tuple.isStable_sort (fun l : Fin n => dist (xs l) x) hij.le heq
  have hne : knnPerm xs x i ≠ knnPerm xs x j := (knnPerm xs x).injective.ne hij.ne
  exact Fin.lt_def.mp (lt_of_le_of_ne hle hne)

/-- The `k`-nearest neighbor index set of `x` among `xs : Fin n → X` under deterministic
distance-then-index tie-breaking. -/
noncomputable def knnSet {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) (x : X) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).map
    ⟨fun j => knnPerm xs x (Fin.castLE hk j),
      (knnPerm xs x).injective.comp (Fin.castLE_injective hk)⟩

theorem knnSet_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) (x : X) :
    knnSet k hk xs x =
      (Finset.univ : Finset (Fin k)).map
        ⟨fun j => knnPerm xs x (Fin.castLE hk j),
          (knnPerm xs x).injective.comp (Fin.castLE_injective hk)⟩ := by rfl

@[simp]
theorem knnSet_card {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) (x : X) :
    (knnSet k hk xs x).card = k := by
  rw [knnSet_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem mem_knnSet_iff {n : ℕ} {k : ℕ} (hk : k ≤ n) (xs : Fin n → X) (x : X) (i : Fin n) :
    i ∈ knnSet k hk xs x ↔ ((knnPerm xs x).symm i).val < k := by
  rw [knnSet_def, Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    simp
  · intro hlt
    refine ⟨⟨((knnPerm xs x).symm i).val, hlt⟩, Finset.mem_univ _, ?_⟩
    simp

theorem knnSet_eq_image_filter {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) (x : X) :
    knnSet k hk xs x = (Finset.univ.filter fun j : Fin n => j.val < k).image (knnPerm xs x) := by
  ext i
  rw [mem_knnSet_iff, Finset.mem_image]
  constructor
  · intro hlt
    exact ⟨(knnPerm xs x).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    simpa using (Finset.mem_filter.mp hj).2

/-- If at least `k` sample points lie in the open ball `ball x R`, then every `k`-nearest neighbor
of `x` has distance strictly less than `R` from `x`. -/
theorem knnSet_dist_lt_of_le_card {n k : ℕ} (hk : k ≤ n) (xs : Fin n → X) (x : X) {R : ℝ}
    (hcard : k ≤ (Finset.univ.filter fun i : Fin n => dist (xs i) x < R).card) :
    ∀ i ∈ knnSet k hk xs x, dist (xs i) x < R := by
  intro i hi
  let j : Fin n := (knnPerm xs x).symm i
  have hj_lt : j.val < k := (mem_knnSet_iff hk xs x i).mp hi
  have hcard_eq :
      (Finset.univ.filter fun l : Fin n => dist (xs (knnPerm xs x l)) x < R).card =
        (Finset.univ.filter fun l : Fin n => dist (xs l) x < R).card := by
    refine Finset.card_bij (fun l _ => knnPerm xs x l) ?_ ?_ ?_
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
    · intro l₁ _ l₂ _ heq
      exact (knnPerm xs x).injective heq
    · intro l hl
      exact ⟨(knnPerm xs x).symm l,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hl).2⟩,
        by simp⟩
  have hlt_card : j.val <
      (Finset.univ.filter fun l : Fin n => dist (xs (knnPerm xs x l)) x < R).card :=
    hcard_eq.symm ▸ (hj_lt.trans_le hcard)
  have hsort : Monotone (fun l : Fin n => dist (xs (knnPerm xs x l)) x) :=
    fun _ _ h => knnPerm_mono xs x h
  have hres := (Tuple.lt_card_lt_iff_apply_lt_of_monotone hsort).mp hlt_card
  simpa [j] using hres

/-- The empirical $k$-nearest neighbor ($k$NN) regressor (`eqn:KNNRegressor`,
`main.tex:441-445`). -/
noncomputable def knnRegressor {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) (ys : Fin n → Bool)
    (x : X) : ℝ :=
  (1 / (k : ℝ)) * ∑ i ∈ knnSet k hk xs x, if ys i then (1 : ℝ) else 0

theorem knnRegressor_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) (ys : Fin n → Bool)
    (x : X) :
    knnRegressor k hk xs ys x =
      (1 / (k : ℝ)) * ∑ i ∈ knnSet k hk xs x, if ys i then (1 : ℝ) else 0 := by rfl

/-- The smoothed regression mean $\tilde\eta_k(x) = \frac{1}{k} \sum_{j=1}^k \eta(X_{\sigma_j(x)})$
over the $k$ nearest neighbors of `x` (`appendix.tex:691`). -/
noncomputable def knnSmoothMean {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) (η : X → ℝ)
    (x : X) : ℝ :=
  (1 / (k : ℝ)) * ∑ i ∈ knnSet k hk xs x, η (xs i)

theorem knnSmoothMean_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) (η : X → ℝ) (x : X) :
    knnSmoothMean k hk xs η x = (1 / (k : ℝ)) * ∑ i ∈ knnSet k hk xs x, η (xs i) := by rfl

/-- Any permutation `σ` of `Fin n` ordering sample points by nondecreasing distance to `x`,
without specifying how distance ties are broken (`main.tex:434-438`). -/
def IsValidKNNOrdering {n : ℕ} (xs : Fin n → X) (x : X) (σ : Equiv.Perm (Fin n)) : Prop :=
  Monotone (fun i : Fin n => dist (xs (σ i)) x)

theorem isValidKNNOrdering_def {n : ℕ} (xs : Fin n → X) (x : X) (σ : Equiv.Perm (Fin n)) :
    IsValidKNNOrdering xs x σ ↔ Monotone (fun i : Fin n => dist (xs (σ i)) x) := by rfl

theorem knnPerm_isValidKNNOrdering {n : ℕ} (xs : Fin n → X) (x : X) :
    IsValidKNNOrdering xs x (knnPerm xs x) :=
  fun _ _ hij => knnPerm_mono xs x hij

/-- The first `k` sample indices selected by an arbitrary ordering `σ : Equiv.Perm (Fin n)`. -/
def permPrefixSet {n : ℕ} (k : ℕ) (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).map
    ⟨fun j => σ (Fin.castLE hk j), σ.injective.comp (Fin.castLE_injective hk)⟩

theorem permPrefixSet_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    permPrefixSet k hk σ = (Finset.univ : Finset (Fin k)).map
      ⟨fun j => σ (Fin.castLE hk j), σ.injective.comp (Fin.castLE_injective hk)⟩ := by rfl

@[simp]
theorem permPrefixSet_card {n : ℕ} (k : ℕ) (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    (permPrefixSet k hk σ).card = k := by
  rw [permPrefixSet_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end KNNRegressorDefs

/-! ### Uniform Class Imbalance, Complexity Measures, and Smoothness Assumptions -/

section ComplexityAndAssumptions

/-- Uniform Class Imbalance (UCI) factorization $\eta = r \zeta$ with $r \in (0, 1]$,
$\zeta : X \to [0, 1]$, and $\sup_{x \in X} \zeta(x) = 1$ (`definition:uniformClassImbalance`,
`main.tex:451-455`). -/
def IsUniformClassImbalance {X : Type*} (η ζ : X → ℝ) (r : ℝ) : Prop :=
  r ∈ Set.Ioc (0 : ℝ) 1 ∧ (∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1) ∧ sSup (Set.range ζ) = 1 ∧
    ∀ x, η x = r * ζ x

theorem isUniformClassImbalance_def {X : Type*} (η ζ : X → ℝ) (r : ℝ) :
    IsUniformClassImbalance η ζ r ↔
      r ∈ Set.Ioc (0 : ℝ) 1 ∧ (∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1) ∧ sSup (Set.range ζ) = 1 ∧
        ∀ x, η x = r * ζ x := by rfl

theorem IsUniformClassImbalance.r_pos {X : Type*} {η ζ : X → ℝ} {r : ℝ}
    (h : IsUniformClassImbalance η ζ r) : 0 < r := h.1.1

theorem IsUniformClassImbalance.r_le_one {X : Type*} {η ζ : X → ℝ} {r : ℝ}
    (h : IsUniformClassImbalance η ζ r) : r ≤ 1 := h.1.2

theorem IsUniformClassImbalance.eta_eq {X : Type*} {η ζ : X → ℝ} {r : ℝ}
    (h : IsUniformClassImbalance η ζ r) (x : X) : η x = r * ζ x := h.2.2.2 x

theorem IsUniformClassImbalance.eta_mem_Icc_r {X : Type*} {η ζ : X → ℝ} {r : ℝ}
    (h : IsUniformClassImbalance η ζ r) (x : X) : η x ∈ Set.Icc (0 : ℝ) r := by
  rw [h.eta_eq x]
  exact ⟨mul_nonneg h.r_pos.le (h.2.1 x).1, mul_le_of_le_one_right h.r_pos.le (h.2.1 x).2⟩

theorem IsUniformClassImbalance.eta_mem_Icc {X : Type*} {η ζ : X → ℝ} {r : ℝ}
    (h : IsUniformClassImbalance η ζ r) (x : X) : η x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(h.eta_mem_Icc_r x).1, (h.eta_mem_Icc_r x).2.trans h.r_le_one⟩

/-- Asymptotic Uniform Class Imbalance: a sequence of UCI problems with $r_n \to 0$ as
$n \to \infty$ (`main.tex:453`). -/
def HasAsymptoticUCI {X : Type*} (η ζ : ℕ → X → ℝ) (r : ℕ → ℝ) : Prop :=
  (∀ n, IsUniformClassImbalance (η n) (ζ n) (r n)) ∧ Tendsto r atTop (nhds 0)

theorem hasAsymptoticUCI_def {X : Type*} (η ζ : ℕ → X → ℝ) (r : ℕ → ℝ) :
    HasAsymptoticUCI η ζ r ↔
      (∀ n, IsUniformClassImbalance (η n) (ζ n) (r n)) ∧ Tendsto r atTop (nhds 0) := by rfl

/-- The open-ball $\varepsilon$-covering number $N(\varepsilon)$ of a pseudometric space `X`,
defined directly via `Metric.openCoveringNumber`. -/
noncomputable def coveringNumber (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : ℕ∞ :=
  Metric.openCoveringNumber (Set.univ : Set X) ε

theorem coveringNumber_def (X : Type*) [PseudoMetricSpace X] (ε : ℝ) :
    coveringNumber X ε = Metric.openCoveringNumber (Set.univ : Set X) ε := by rfl

theorem coveringNumber_le_card_of_cover {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {s : Finset X}
    (hcov : (Set.univ : Set X) ⊆ ⋃ x ∈ s, Metric.ball x ε) :
    coveringNumber X ε ≤ s.card :=
  Metric.openCoveringNumber_le_card_of_cover hcov

theorem coveringNumber_anti {X : Type*} [PseudoMetricSpace X] {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    coveringNumber X ε₂ ≤ coveringNumber X ε₁ :=
  Metric.openCoveringNumber_anti_radius h

theorem exists_finset_ball_cover_of_coveringNumber_lt_top {X : Type*} [PseudoMetricSpace X]
    {ε : ℝ} (h : coveringNumber X ε < ⊤) :
    ∃ s : Finset X, (s.card : ℕ∞) = coveringNumber X ε ∧
      (Set.univ : Set X) ⊆ ⋃ x ∈ s, Metric.ball x ε :=
  Metric.exists_finset_ball_cover_of_openCoveringNumber_lt_top h

/-- The family of open balls $\{B(x, \varepsilon) : x \in X, \varepsilon \ge 0\}$ in a
pseudometric space `X`. -/
def openBallClass (X : Type*) [PseudoMetricSpace X] : Set (Set X) :=
  { B | ∃ (x : X) (ε : ℝ), 0 ≤ ε ∧ B = Metric.ball x ε }

theorem openBallClass_def (X : Type*) [PseudoMetricSpace X] :
    openBallClass X = { B | ∃ (x : X) (ε : ℝ), 0 ≤ ε ∧ B = Metric.ball x ε } := by rfl

@[simp]
theorem mem_openBallClass_iff {X : Type*} [PseudoMetricSpace X] {B : Set X} :
    B ∈ openBallClass X ↔ ∃ (x : X) (ε : ℝ), 0 ≤ ε ∧ B = Metric.ball x ε := by rfl

theorem openBallClass_nonempty (X : Type*) [PseudoMetricSpace X] [Nonempty X] :
    (openBallClass X).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨Metric.ball x 0, x, 0, le_rfl, rfl⟩

/-- The shattering coefficient $S(n)$ of open balls in a pseudometric space `X`, defined directly
via `ProbabilityTheory.growthFunction` (`main.tex:474-477`). -/
noncomputable def ballShatteringCoeff (X : Type*) [PseudoMetricSpace X] (n : ℕ) : ℕ :=
  ProbabilityTheory.growthFunction (openBallClass X) n

theorem ballShatteringCoeff_def (X : Type*) [PseudoMetricSpace X] (n : ℕ) :
    ballShatteringCoeff X n = ProbabilityTheory.growthFunction (openBallClass X) n := by rfl

theorem card_tupleTrace_openBallClass_le {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (xs : Fin n → X) :
    (ProbabilityTheory.tupleTrace (openBallClass X) xs).card ≤ ballShatteringCoeff X n :=
  ProbabilityTheory.card_tupleTrace_le_growthFunction (openBallClass X) xs

theorem ballShatteringCoeff_le_iff {X : Type*} [PseudoMetricSpace X] {n m : ℕ} :
    ballShatteringCoeff X n ≤ m ↔
      ∀ xs : Fin n → X, (ProbabilityTheory.tupleTrace (openBallClass X) xs).card ≤ m :=
  ProbabilityTheory.growthFunction_le_iff

theorem one_le_ballShatteringCoeff (X : Type*) [PseudoMetricSpace X] [Nonempty X] (n : ℕ) :
    1 ≤ ballShatteringCoeff X n := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (ProbabilityTheory.card_tupleTrace_pos (openBallClass_nonempty X)
    (fun _ : Fin n => x₀)).trans_le (card_tupleTrace_openBallClass_le _)

theorem two_le_ballShatteringCoeff (X : Type*) [PseudoMetricSpace X] [Nonempty X] {n : ℕ}
    (hn : 1 ≤ n) : 2 ≤ ballShatteringCoeff X n := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let xs : Fin n → X := fun _ => x₀
  have h0 : (∅ : Finset (Fin n)) ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs :=
    ProbabilityTheory.mem_tupleTrace_iff.mpr
      ⟨Metric.ball x₀ 0, ⟨x₀, 0, le_rfl, rfl⟩, fun i => by simp⟩
  have hu : (Finset.univ : Finset (Fin n)) ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs :=
    ProbabilityTheory.mem_tupleTrace_iff.mpr
      ⟨Metric.ball x₀ 1, ⟨x₀, 1, zero_le_one, rfl⟩, fun i => by simp [xs]⟩
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro heq
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := heq ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ hmem
  have hpair : ({∅, Finset.univ} : Finset (Finset (Fin n))) ⊆
      ProbabilityTheory.tupleTrace (openBallClass X) xs := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact h0
    · rw [Finset.mem_singleton.mp hs']; exact hu
  have hcard : 2 ≤ (ProbabilityTheory.tupleTrace (openBallClass X) xs).card := by
    calc 2 = ({∅, Finset.univ} : Finset (Finset (Fin n))).card :=
          (Finset.card_pair hne).symm
      _ ≤ (ProbabilityTheory.tupleTrace (openBallClass X) xs).card :=
          Finset.card_le_card hpair
  exact hcard.trans (card_tupleTrace_openBallClass_le xs)

/-- Dense Covariates Assumption (`assumption:denseCovariates`, `main.tex:481-484`):
$P_X(B(x, \varepsilon)) \ge p_* \varepsilon^d$ for all $x \in X$ and
$\varepsilon \in (0, \varepsilon^*]$. -/
def IsDenseCovariates {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (PX : Measure X) (pStar epsStar d : ℝ) : Prop :=
  0 < pStar ∧ 0 < epsStar ∧ 0 < d ∧
    ∀ (x : X) (ε : ℝ), 0 < ε → ε ≤ epsStar → pStar * ε ^ d ≤ PX.real (Metric.ball x ε)

theorem isDenseCovariates_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (PX : Measure X) (pStar epsStar d : ℝ) :
    IsDenseCovariates PX pStar epsStar d ↔
      0 < pStar ∧ 0 < epsStar ∧ 0 < d ∧
        ∀ (x : X) (ε : ℝ), 0 < ε → ε ≤ epsStar → pStar * ε ^ d ≤ PX.real (Metric.ball x ε) := by
  rfl

/-- A probability measure satisfying `IsDenseCovariates` forces a quantitative packing bound on
covering numbers at every positive radius. -/
theorem IsDenseCovariates.coveringNumber_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d : ℝ} (hdense : IsDenseCovariates PX pStar epsStar d) {ρ : ℝ} (hρ : 0 < ρ) :
    coveringNumber X ρ ≤ (⌊(pStar * (min (ρ / 2) epsStar) ^ d)⁻¹⌋₊ : ℕ∞) := by
  rcases hdense with ⟨hp, heps, hd, hlow⟩
  let ε : ℝ := min (ρ / 2) epsStar
  have hε_pos : 0 < ε := lt_min (half_pos hρ) heps
  have hε_le : ε ≤ epsStar := min_le_right _ _
  have h2ε_le : 2 * ε ≤ ρ := by linarith [min_le_left (ρ / 2) epsStar]
  have hmass_pos : 0 < pStar * ε ^ d := mul_pos hp (Real.rpow_pos_of_pos hε_pos d)
  have hbdd : ∀ T : Finset X, (T : Set X) ⊆ Set.univ → Metric.IsSeparatedBy ρ (T : Set X) →
      T.card ≤ ⌊(pStar * ε ^ d)⁻¹⌋₊ := by
    intro T _ hsep
    have hdisj : (T : Set X).PairwiseDisjoint (fun x => Metric.ball x ε) := fun x hx y hy hne =>
      hsep.disjoint_ball hx hy hne h2ε_le
    have hsum_le : (T.card : ℝ) * (pStar * ε ^ d) ≤ 1 := by
      calc (T.card : ℝ) * (pStar * ε ^ d)
          = ∑ _x ∈ T, pStar * ε ^ d := by simp
        _ ≤ ∑ x ∈ T, PX.real (Metric.ball x ε) :=
            Finset.sum_le_sum fun x _ => hlow x ε hε_pos hε_le
        _ = PX.real (⋃ x ∈ T, Metric.ball x ε) :=
            (measureReal_biUnion_finset hdisj fun _ _ => isOpen_ball.measurableSet).symm
        _ ≤ PX.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have hcard_le : (T.card : ℝ) ≤ (pStar * ε ^ d)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hmass_pos]
      exact hsum_le
    exact Nat.le_floor hcard_le
  obtain ⟨S, hSsub, hSsep, -, hScov⟩ :=
    Metric.exists_finset_maximal_isSeparatedBy hρ ⟨⌊(pStar * ε ^ d)⁻¹⌋₊, hbdd⟩
  exact (coveringNumber_le_card_of_cover hScov).trans (Nat.cast_le.mpr (hbdd S hSsub hSsep))

/-- A probability measure satisfying `IsDenseCovariates` forces finite covering numbers at every
positive radius (total boundedness). -/
theorem IsDenseCovariates.coveringNumber_lt_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d : ℝ} (hdense : IsDenseCovariates PX pStar epsStar d) {ρ : ℝ} (hρ : 0 < ρ) :
    coveringNumber X ρ < ⊤ :=
  (hdense.coveringNumber_le hρ).trans_lt (ENat.natCast_lt_top _)

/-- A probability measure satisfying `IsDenseCovariates` forces `X` to be separable. -/
theorem IsDenseCovariates.separableSpace {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d : ℝ} (hdense : IsDenseCovariates PX pStar epsStar d) :
    TopologicalSpace.SeparableSpace X := by
  have hex : ∀ m : ℕ, ∃ s : Finset X, (Set.univ : Set X) ⊆
      ⋃ c ∈ s, Metric.ball c (1 / ((m : ℝ) + 1)) := fun m => by
    obtain ⟨s, -, hcov⟩ := exists_finset_ball_cover_of_coveringNumber_lt_top
      (hdense.coveringNumber_lt_top (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
    exact ⟨s, hcov⟩
  choose s hs using hex
  refine ⟨⟨⋃ m : ℕ, (s m : Set X), countable_iUnion fun m => (s m).countable_toSet, ?_⟩⟩
  refine Metric.dense_iff.mpr fun x ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  rcases mem_iUnion₂.mp (hs m (mem_univ x)) with ⟨c, hc, hxc⟩
  refine ⟨c, ?_, mem_iUnion.mpr ⟨m, hc⟩⟩
  rw [mem_ball] at hxc
  rw [mem_ball, dist_comm]
  exact hxc.trans hm

/-- Hölder regularity assumption (`assumption:holderContinuity`, `main.tex:488-491`) stated on
Mathlib's canonical `HolderWith`. -/
def IsHolderReg {X : Type*} [PseudoMetricSpace X] (ζ : X → ℝ) (L α : ℝ≥0) : Prop :=
  (0 < α ∧ α ≤ 1) ∧ HolderWith L α ζ

theorem isHolderReg_def {X : Type*} [PseudoMetricSpace X] (ζ : X → ℝ) (L α : ℝ≥0) :
    IsHolderReg ζ L α ↔ (0 < α ∧ α ≤ 1) ∧ HolderWith L α ζ := by rfl

theorem IsHolderReg.alpha_pos {X : Type*} [PseudoMetricSpace X] {ζ : X → ℝ} {L α : ℝ≥0}
    (h : IsHolderReg ζ L α) : (0 : ℝ) < (α : ℝ) := h.1.1

theorem IsHolderReg.abs_sub_le {X : Type*} [PseudoMetricSpace X] {ζ : X → ℝ} {L α : ℝ≥0}
    (h : IsHolderReg ζ L α) (x y : X) :
    |ζ x - ζ y| ≤ (L : ℝ) * dist x y ^ (α : ℝ) := by
  simpa [Real.dist_eq] using h.2.dist_le x y

theorem IsHolderReg.continuous {X : Type*} [PseudoMetricSpace X] {ζ : X → ℝ} {L α : ℝ≥0}
    (h : IsHolderReg ζ L α) : Continuous ζ :=
  h.2.continuous h.1.1

theorem IsHolderReg.measurable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ζ : X → ℝ} {L α : ℝ≥0} (h : IsHolderReg ζ L α) :
    Measurable ζ :=
  h.continuous.measurable

end ComplexityAndAssumptions

/-! ### Combinatorics and Measurability of $k$-NN Index Sets -/

section KNNImageBounds

variable {X : Type*} [PseudoMetricSpace X]

/-- The finite family of all $k$-nearest neighbor index subsets realized across query points
$x \in X$ for a fixed sample `xs : Fin n → X`. -/
noncomputable def knnImage {n : ℕ} (k : ℕ) (hk : k ≤ n) (xs : Fin n → X) :
    Finset (Finset (Fin n)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun I : Finset (Fin n) => ∃ x : X, knnSet k hk xs x = I

@[simp]
theorem mem_knnImage_iff {n : ℕ} {k : ℕ} (hk : k ≤ n) (xs : Fin n → X) (I : Finset (Fin n)) :
    I ∈ knnImage k hk xs ↔ ∃ x : X, knnSet k hk xs x = I := by
  let _ := Classical.propDecidable
  simp [knnImage]

/-- Given `A ⊆ B` with `A.card ≤ k ≤ B.card`, `knnPairSet k A B` completes `A` to a `k`-element
subset of `B` by adding the `k - A.card` smallest-index elements of `B \ A`. -/
def knnPairSet {n : ℕ} (k : ℕ) (A B : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ (B \ A).filter fun i => ((B \ A).filter fun j => j < i).card < k - A.card

theorem knnPairSet_def {n : ℕ} (k : ℕ) (A B : Finset (Fin n)) :
    knnPairSet k A B =
      A ∪ (B \ A).filter fun i => ((B \ A).filter fun j => j < i).card < k - A.card := by rfl

private lemma card_filter_rank_lt {n : ℕ} (S : Finset (Fin n)) {m : ℕ} (hm : m ≤ S.card) :
    (S.filter fun i => (S.filter fun j => j < i).card < m).card = m := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hrank : ∀ a : Fin S.card, (S.filter fun j => j < (e a : Fin n)).card = a.val := by
    intro a
    rw [← Finset.card_range a.val]
    refine Finset.card_bij (fun j hj => (e.symm ⟨j, (Finset.mem_filter.mp hj).1⟩).val) ?_ ?_ ?_
    · intro j hj
      have hlt : (⟨j, (Finset.mem_filter.mp hj).1⟩ : S) < e a := (Finset.mem_filter.mp hj).2
      have hlt' : e.symm ⟨j, (Finset.mem_filter.mp hj).1⟩ < a := by
        simpa using e.symm.strictMono hlt
      exact Finset.mem_range.mpr hlt'
    · intro j₁ hj₁ j₂ hj₂ h
      have hsub := e.symm.injective (Fin.ext h)
      exact congrArg Subtype.val hsub
    · intro b hb
      have hba : b < a.val := Finset.mem_range.mp hb
      let b' : Fin S.card := ⟨b, hba.trans a.isLt⟩
      refine ⟨(e b' : Fin n), Finset.mem_filter.mpr ⟨(e b').2, e.strictMono hba⟩, ?_⟩
      simp [b']
  have hbij : (S.filter fun i => (S.filter fun j => j < i).card < m).card =
      (Finset.range m).card := by
    refine Finset.card_bij (fun i hi => (S.filter fun j => j < i).card) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).1
      have h2 := (Finset.mem_filter.mp hi₂).1
      let a₁ := e.symm ⟨i₁, h1⟩
      let a₂ := e.symm ⟨i₂, h2⟩
      have ha₁ : (S.filter fun j => j < i₁).card = a₁.val := by simpa [a₁] using hrank a₁
      have ha₂ : (S.filter fun j => j < i₂).card = a₂.val := by simpa [a₂] using hrank a₂
      have ha : a₁ = a₂ := Fin.ext (by omega)
      exact congrArg Subtype.val (e.symm.injective ha)
    · intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      let a : Fin S.card := ⟨r, hrm.trans_le hm⟩
      refine ⟨(e a : Fin n), Finset.mem_filter.mpr ⟨(e a).2, ?_⟩, hrank a⟩
      rw [hrank a]; exact hrm
  simpa using hbij

theorem knnPairSet_card {n : ℕ} {k : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hAk : A.card ≤ k) (hkB : k ≤ B.card) : (knnPairSet k A B).card = k := by
  rw [knnPairSet_def, Finset.card_union_of_disjoint]
  · have hrem : k - A.card ≤ (B \ A).card := by
      rw [Finset.card_sdiff_of_subset hAB]; omega
    rw [card_filter_rank_lt (B \ A) hrem]
    omega
  · exact Finset.disjoint_left.mpr fun i hiA hif =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hif).1).2 hiA

private lemma eq_filter_rank_lt_of_downward {n : ℕ} {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (hdown : ∀ i ∈ T, ∀ j ∈ S, j < i → j ∈ T) :
    T = S.filter fun i => (S.filter fun j => j < i).card < T.card := by
  ext i
  rw [Finset.mem_filter]
  constructor
  · intro hiT
    refine ⟨hTS hiT, ?_⟩
    have hsub : S.filter (fun j => j < i) ⊆ T.erase i := by
      intro j hj
      obtain ⟨hjS, hji⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_erase.mpr ⟨hji.ne, hdown i hiT j hjS hji⟩
    have hlt : (T.erase i).card < T.card := Finset.card_erase_lt_of_mem hiT
    exact (Finset.card_le_card hsub).trans_lt hlt
  · rintro ⟨hiS, hlt⟩
    by_contra hiT
    have hsub : T ⊆ S.filter (fun j => j < i) := by
      intro j hjT
      refine Finset.mem_filter.mpr ⟨hTS hjT, ?_⟩
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact hji
      · exact (hiT hjT).elim
      · exact (hiT (hdown j hjT i hiS hij)).elim
    exact (Finset.card_le_card hsub).not_gt hlt

/-- Every `knnSet k hk xs x` is uniquely determined by a pair `(A, B)` of open-ball traces on
`xs` with `A ⊆ B` and `A.card ≤ k ≤ B.card`. -/
theorem exists_pair_tupleTrace_knnSet {n : ℕ} {k : ℕ} (hk : k ≤ n) (xs : Fin n → X) (x : X) :
    ∃ A B : Finset (Fin n),
      A ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs ∧
      B ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs ∧
      A ⊆ B ∧ A.card ≤ k ∧ k ≤ B.card ∧ knnSet k hk xs x = knnPairSet k A B := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨∅, ∅, ?_, ?_, Subset.rfl, le_rfl, le_rfl, ?_⟩
    · exact ProbabilityTheory.mem_tupleTrace_iff.mpr
        ⟨Metric.ball x 0, ⟨x, 0, le_rfl, rfl⟩, fun i => by simp⟩
    · exact ProbabilityTheory.mem_tupleTrace_iff.mpr
        ⟨Metric.ball x 0, ⟨x, 0, le_rfl, rfl⟩, fun i => by simp⟩
    · ext i; simp [knnSet_def, knnPairSet_def]
  · let kidx : Fin n := ⟨k - 1, by omega⟩
    let rk : ℝ := dist (xs (knnPerm xs x kidx)) x
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => dist (xs i) x < rk
    let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n => dist (xs i) x ≤ rk
    have hA_trace : A ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs :=
      ProbabilityTheory.mem_tupleTrace_iff.mpr
        ⟨Metric.ball x rk, ⟨x, rk, dist_nonneg, rfl⟩, fun i => by
          simp [A, Metric.mem_ball]⟩
    have hB_trace : B ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs := by
      let out := Finset.univ.filter fun i : Fin n => rk < dist (xs i) x
      by_cases hout : out.Nonempty
      · let dmin : ℝ := (out.image fun i => dist (xs i) x).min' (hout.image _)
        have hdmin_gt : rk < dmin := by
          have hmem : dmin ∈ out.image (fun i => dist (xs i) x) := Finset.min'_mem _ _
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
          rw [← hjeq]
          exact (Finset.mem_filter.mp hj).2
        have hρ_nn : 0 ≤ dmin := dist_nonneg.trans hdmin_gt.le
        refine ProbabilityTheory.mem_tupleTrace_iff.mpr
          ⟨Metric.ball x dmin, ⟨x, dmin, hρ_nn, rfl⟩, fun i => ?_⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball]
        constructor
        · intro hle; exact hle.trans_lt hdmin_gt
        · intro hlt
          by_contra hnot
          push Not at hnot
          have hge : dmin ≤ dist (xs i) x :=
            Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩)
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hout
        have hrk_nn : 0 ≤ rk := dist_nonneg
        refine ProbabilityTheory.mem_tupleTrace_iff.mpr
          ⟨Metric.ball x (rk + 1), ⟨x, rk + 1, by linarith, rfl⟩, fun i => ?_⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball]
        have hle : dist (xs i) x ≤ rk := by
          by_contra hgt
          push Not at hgt
          have hi : i ∈ out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          rw [hout] at hi
          exact Finset.notMem_empty _ hi
        exact ⟨fun _ => by linarith, fun _ => hle⟩
    have hA_sub : A ⊆ knnSet k hk xs x := by
      intro i hi
      have hlt : dist (xs i) x < rk := (Finset.mem_filter.mp hi).2
      rw [mem_knnSet_iff]
      by_contra hge
      push Not at hge
      have hidx_le : kidx ≤ (knnPerm xs x).symm i := by
        change k - 1 ≤ ((knnPerm xs x).symm i).val; omega
      have hmono := knnPerm_mono xs x hidx_le
      simp only [Equiv.apply_symm_apply] at hmono
      linarith
    have hK_sub : knnSet k hk xs x ⊆ B := by
      intro i hi
      have hlt : ((knnPerm xs x).symm i).val < k := (mem_knnSet_iff hk xs x i).mp hi
      have hle : (knnPerm xs x).symm i ≤ kidx := by
        change ((knnPerm xs x).symm i).val ≤ k - 1; omega
      have hmono := knnPerm_mono xs x hle
      simp only [Equiv.apply_symm_apply] at hmono
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono⟩
    have hAB : A ⊆ B := hA_sub.trans hK_sub
    have hAk : A.card ≤ k := (Finset.card_le_card hA_sub).trans_eq (knnSet_card k hk xs x)
    have hkB : k ≤ B.card := (knnSet_card k hk xs x).symm.trans_le (Finset.card_le_card hK_sub)
    have hT_card : (knnSet k hk xs x \ A).card = k - A.card := by
      rw [Finset.card_sdiff_of_subset hA_sub, knnSet_card]
    have hT_down : ∀ i ∈ knnSet k hk xs x \ A, ∀ j ∈ B \ A, j < i → j ∈ knnSet k hk xs x \ A := by
      intro i hi j hj hji
      have hiK : i ∈ knnSet k hk xs x := (Finset.mem_sdiff.mp hi).1
      have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
      have hjB : j ∈ B := (Finset.mem_sdiff.mp hj).1
      have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
      have hdi : dist (xs i) x = rk := by
        have h1 : dist (xs i) x ≤ rk := (Finset.mem_filter.mp (hK_sub hiK)).2
        have h2 : ¬ dist (xs i) x < rk := fun h =>
          hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        linarith
      have hdj : dist (xs j) x = rk := by
        have h1 : dist (xs j) x ≤ rk := (Finset.mem_filter.mp hjB).2
        have h2 : ¬ dist (xs j) x < rk := fun h =>
          hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        linarith
      refine Finset.mem_sdiff.mpr ⟨?_, hjA⟩
      rw [mem_knnSet_iff]
      by_contra hjge
      push Not at hjge
      have hi_lt : ((knnPerm xs x).symm i).val < k := (mem_knnSet_iff hk xs x i).mp hiK
      have hperm_lt : (knnPerm xs x).symm i < (knnPerm xs x).symm j := by
        change ((knnPerm xs x).symm i).val < ((knnPerm xs x).symm j).val; omega
      have htie := knnPerm_tie_lt xs x (by simp [hdi, hdj]) hperm_lt
      simp only [Equiv.apply_symm_apply] at htie
      exact (lt_asymm hji htie).elim
    have hT_eq := eq_filter_rank_lt_of_downward (Finset.sdiff_subset_sdiff hK_sub Subset.rfl)
      hT_down
    rw [hT_card] at hT_eq
    refine ⟨A, B, hA_trace, hB_trace, hAB, hAk, hkB, ?_⟩
    rw [knnPairSet_def, ← hT_eq, Finset.union_sdiff_of_subset hA_sub]

/-- **Sharp ball-realizable repair (`appendix.tex:722`)**: when every $k$-NN index set of `xs`
belongs to the open-ball trace of `xs` (e.g. when no ties occur at the $k$-th distance),
`|(knnImage k hk xs)| ≤ ballShatteringCoeff X n`. -/
theorem card_knnImage_le_ballShatteringCoeff_of_ballRealizable {n k : ℕ} (hk : k ≤ n)
    (xs : Fin n → X)
    (hreal : ∀ x : X, knnSet k hk xs x ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs) :
    (knnImage k hk xs).card ≤ ballShatteringCoeff X n := by
  have hsub : knnImage k hk xs ⊆ ProbabilityTheory.tupleTrace (openBallClass X) xs := by
    intro I hI
    rcases (mem_knnImage_iff hk xs I).mp hI with ⟨x, rfl⟩
    exact hreal x
  exact (Finset.card_le_card hsub).trans (card_tupleTrace_openBallClass_le xs)

/-- **Unconditional deterministic tie-breaking bound**: in every pseudometric space (with
arbitrary distance ties), deterministic distance-then-index tie-breaking satisfies
`|(knnImage k hk xs)| ≤ (ballShatteringCoeff X n) ^ 2`. -/
theorem card_knnImage_le_ballShatteringCoeff_sq {n k : ℕ} (hk : k ≤ n) (xs : Fin n → X) :
    (knnImage k hk xs).card ≤ (ballShatteringCoeff X n) ^ 2 := by
  let T := ProbabilityTheory.tupleTrace (openBallClass X) xs
  have hsub : knnImage k hk xs ⊆ (T ×ˢ T).image fun p => knnPairSet k p.1 p.2 := by
    intro I hI
    rcases (mem_knnImage_iff hk xs I).mp hI with ⟨x, rfl⟩
    obtain ⟨A, B, hA, hB, -, -, -, hEq⟩ := exists_pair_tupleTrace_knnSet hk xs x
    exact Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, hEq.symm⟩
  calc (knnImage k hk xs).card
      ≤ ((T ×ˢ T).image fun p => knnPairSet k p.1 p.2).card := Finset.card_le_card hsub
    _ ≤ (T ×ˢ T).card := Finset.card_image_le
    _ = T.card * T.card := Finset.card_product T T
    _ = T.card ^ 2 := (sq T.card).symm
    _ ≤ (ballShatteringCoeff X n) ^ 2 :=
        Nat.pow_le_pow_left (card_tupleTrace_openBallClass_le xs) 2

/-- Open-inequality characterization of open-ball traces on any nonempty pseudometric space. -/
theorem mem_tupleTrace_openBallClass_iff [Nonempty X] {n : ℕ} (xs : Fin n → X)
    (A : Finset (Fin n)) :
    A ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs ↔
      A = ∅ ∨ ∃ x : X, ∀ i ∈ A, ∀ j ∉ A, dist (xs i) x < dist (xs j) x := by
  rw [ProbabilityTheory.mem_tupleTrace_iff]
  constructor
  · rintro ⟨_, ⟨x, ε, _, rfl⟩, hiff⟩
    right
    refine ⟨x, fun i hi j hj => ?_⟩
    have h1 : dist (xs i) x < ε := Metric.mem_ball.mp ((hiff i).mp hi)
    have h2 : ε ≤ dist (xs j) x := by
      have hnot : xs j ∉ Metric.ball x ε := fun hm => hj ((hiff j).mpr hm)
      exact not_lt.mp (by simpa [Metric.mem_ball] using hnot)
    linarith
  · rintro (rfl | ⟨x, hstrict⟩)
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ⟨Metric.ball x₀ 0, ⟨x₀, 0, le_rfl, rfl⟩, fun i => by simp⟩
    · by_cases hA : A = ∅
      · subst hA
        exact ⟨Metric.ball x 0, ⟨x, 0, le_rfl, rfl⟩, fun i => by simp⟩
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
        by_cases hAc : Aᶜ.Nonempty
        · let SAc : Finset ℝ := Aᶜ.image fun j => dist (xs j) x
          have hSAc : SAc.Nonempty := hAc.image _
          let m : ℝ := SAc.min' hSAc
          have hm_mem : m ∈ SAc := SAc.min'_mem hSAc
          have hm_nn : 0 ≤ m := by
            rcases Finset.mem_image.mp hm_mem with ⟨j, _, hj⟩
            rw [← hj]
            exact dist_nonneg
          refine ⟨Metric.ball x m, ⟨x, m, hm_nn, rfl⟩, fun i => ?_⟩
          simp only [Metric.mem_ball]
          constructor
          · intro hi
            rcases Finset.mem_image.mp hm_mem with ⟨j, hj, hjeq⟩
            rw [← hjeq]
            exact hstrict i hi j (Finset.mem_compl.mp hj)
          · intro hlt
            by_contra hiA
            have hge : m ≤ dist (xs i) x :=
              SAc.min'_le _ (Finset.mem_image.mpr ⟨i, Finset.mem_compl.mpr hiA, rfl⟩)
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hAc
          have hAuniv : A = Finset.univ := by
            ext i
            simp only [Finset.mem_univ, iff_true]
            by_contra hi
            exact Finset.notMem_empty i (hAc ▸ Finset.mem_compl.mpr hi)
          let SA : Finset ℝ := A.image fun i => dist (xs i) x
          have hSA : SA.Nonempty := hAne.image _
          let M : ℝ := SA.max' hSA
          have hM_mem : M ∈ SA := SA.max'_mem hSA
          have hM_nn : 0 ≤ M := by
            rcases Finset.mem_image.mp hM_mem with ⟨i, _, hi⟩
            rw [← hi]
            exact dist_nonneg
          refine ⟨Metric.ball x (M + 1), ⟨x, M + 1, by linarith, rfl⟩, fun i => ?_⟩
          have hiA : i ∈ A := hAuniv ▸ Finset.mem_univ i
          have hle : dist (xs i) x ≤ M :=
            SA.le_max' _ (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)
          simp [hiA, Metric.mem_ball, lt_of_le_of_lt hle (lt_add_one M)]

/-- In any separable pseudometric space with Borel-measurable open sets, the predicate
`A ∈ tupleTrace (openBallClass X) xs` defines a measurable subset of `Fin n → X`. -/
theorem measurableSet_mem_tupleTrace_openBallClass [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] {n : ℕ} (A : Finset (Fin n)) :
    MeasurableSet { xs : Fin n → X | A ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs } := by
  by_cases hA : A = ∅
  · subst hA
    have huniv :
        { xs : Fin n → X | (∅ : Finset (Fin n)) ∈
          ProbabilityTheory.tupleTrace (openBallClass X) xs } = Set.univ := by
      ext xs
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (mem_tupleTrace_openBallClass_iff xs ∅).mpr (Or.inl rfl)
    rw [huniv]
    exact MeasurableSet.univ
  · obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
    have heq :
        { xs : Fin n → X | A ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs } =
          ⋃ x ∈ D, ⋂ i ∈ A, ⋂ j ∈ Aᶜ, { xs : Fin n → X | dist (xs i) x < dist (xs j) x } := by
      ext xs
      simp only [Set.mem_ofPred_eq, mem_tupleTrace_openBallClass_iff, hA, false_or,
        Set.mem_iUnion, Set.mem_iInter, Finset.mem_compl]
      constructor
      · rintro ⟨x, hx⟩
        let U : Set X := ⋂ i ∈ A, ⋂ j ∈ Aᶜ, { y : X | dist (xs i) y < dist (xs j) y }
        have hU_open : IsOpen U :=
          isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ =>
            isOpen_lt (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
        have hU_ne : U.Nonempty := ⟨x, by simpa [U] using hx⟩
        obtain ⟨y, hyU, hyD⟩ := hD_dense.inter_open_nonempty U hU_open hU_ne
        exact ⟨y, hyD, by simpa [U] using hyU⟩
      · rintro ⟨y, -, hy⟩
        exact ⟨y, hy⟩
    rw [heq]
    refine MeasurableSet.biUnion hD_count fun x _ => ?_
    refine Finset.measurableSet_biInter A fun i _ => ?_
    refine Finset.measurableSet_biInter Aᶜ fun j _ => ?_
    have hmi : Measurable (fun xs : Fin n → X => dist (xs i) x) :=
      (continuous_id.dist continuous_const).measurable.comp (measurable_pi_apply i)
    have hmj : Measurable (fun xs : Fin n → X => dist (xs j) x) :=
      (continuous_id.dist continuous_const).measurable.comp (measurable_pi_apply j)
    exact measurableSet_lt hmi hmj

end KNNImageBounds

end Papers.arxiv_2107_01777
