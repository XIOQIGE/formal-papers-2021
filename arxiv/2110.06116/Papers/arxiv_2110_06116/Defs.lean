module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dai, Xiaotong Shen, Wei Pan, "Two-level
   monotonic multistage recommender systems", arXiv:2110.06116 (v1),
   https://arxiv.org/abs/2110.06116, DOI: https://doi.org/10.1214/21-EJS1924. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multistage Classification on a Monotonic Chain: Core Definitions

This module formalizes the multistage observation model, misclassification risk, two-level
monotonicity, additive stagewise decision rules, and multistage surrogate loss from Section 2 of
Ben Dai, Xiaotong Shen, and Wei Pan, *Two-level monotonic multistage recommender systems*
(`arXiv:2110.06116v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06116.UserCovariates`, `Papers.arxiv_2110_06116.ItemCovariates`,
  `Papers.arxiv_2110_06116.PairCovariates`
* `Papers.arxiv_2110_06116.PairObservation`,
  `Papers.arxiv_2110_06116.PairObservation.IsMonotonicChain`,
  `Papers.arxiv_2110_06116.positiveIndexSet`
* `Papers.arxiv_2110_06116.binarySign`, `Papers.arxiv_2110_06116.pairwiseMisclassError`,
  `Papers.arxiv_2110_06116.multistageMisclassError`,
  `Papers.arxiv_2110_06116.scoreMisclassError`
* `Papers.arxiv_2110_06116.IsForwardMonotonic`, `Papers.arxiv_2110_06116.IsBackwardMonotonic`,
  `Papers.arxiv_2110_06116.IsTwoLevelMonotonic`, `Papers.arxiv_2110_06116.additiveScore`,
  `Papers.arxiv_2110_06116.scoreToDecision`
* `Papers.arxiv_2110_06116.obsSurrogateLoss`,
  `Papers.arxiv_2110_06116.populationSurrogateCost`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* `\label{eqn:property}` (lines 173–177) — `PairObservation.IsMonotonicChain`.
* `\label{eqn:loss}` (lines 186–191) — `obsMisclassLoss`, `pairwiseMisclassError`,
  `multistageMisclassError`.
* `\label{eqn:two_side}` (lines 210–214) — `IsForwardMonotonic`, `IsBackwardMonotonic`,
  `IsTwoLevelMonotonic`.
* `\label{eqn:additive}` (lines 216–219) and `\label{eqn:decision}` (lines 226–234) —
  `additiveScore`, `scoreToDecision`.
* `\label{eqn:psi_loss}` (lines 271–277) — `obsSurrogateLoss`, `populationSurrogateCost`.

## Formalization Notes

None in this module (see `Papers/arxiv_2110_06116/README.md`).
-/

public section

namespace Papers.arxiv_2110_06116

open MeasureTheory BigOperators

/-! ### 1. Covariates, Stagewise Observations, and Monotonic Behavior Chains -/

/-- User-specific numerical predictors $\bm{u}_i \in \mathbb{R}^{p_1}$ and $d_1$ categorical
predictors $\bm{s}_i = (s_{i1}, \dots, s_{id_1})$ with $s_{il} \in \mathrm{Fin}(n_l)$. -/
@[ext]
structure UserCovariates (p₁ d₁ : ℕ) (nCat : Fin d₁ → ℕ) where
  /-- Numerical feature vector $\bm{u}_i$. -/
  num : Fin p₁ → ℝ
  /-- Categorical feature indices $\bm{s}_i$. -/
  cat : ∀ l : Fin d₁, Fin (nCat l)

/-- Predicate stating that every user numerical predictor lies in $[0, 1]$. -/
def UserCovariates.IsUnitScaled {p₁ d₁ : ℕ} {nCat : Fin d₁ → ℕ}
    (u : UserCovariates p₁ d₁ nCat) : Prop :=
  ∀ c : Fin p₁, u.num c ∈ Set.Icc (0 : ℝ) 1

lemma UserCovariates.isUnitScaled_def {p₁ d₁ : ℕ} {nCat : Fin d₁ → ℕ}
    (u : UserCovariates p₁ d₁ nCat) :
    u.IsUnitScaled = ∀ c : Fin p₁, u.num c ∈ Set.Icc (0 : ℝ) 1 := by rfl

@[simp]
theorem UserCovariates.isUnitScaled_iff {p₁ d₁ : ℕ} {nCat : Fin d₁ → ℕ}
    {u : UserCovariates p₁ d₁ nCat} :
    u.IsUnitScaled ↔ ∀ c : Fin p₁, 0 ≤ u.num c ∧ u.num c ≤ 1 := by
  simp [IsUnitScaled, Set.mem_Icc]

/-- Item-specific numerical predictors $\bm{v}_j \in \mathbb{R}^{p_2}$ and $d_2$ categorical
predictors $\bm{o}_j = (o_{j1}, \dots, o_{jd_2})$ with $o_{jl} \in \mathrm{Fin}(m_l)$. -/
@[ext]
structure ItemCovariates (p₂ d₂ : ℕ) (mCat : Fin d₂ → ℕ) where
  /-- Numerical feature vector $\bm{v}_j$. -/
  num : Fin p₂ → ℝ
  /-- Categorical feature indices $\bm{o}_j$. -/
  cat : ∀ l : Fin d₂, Fin (mCat l)

/-- Predicate stating that every item numerical predictor lies in $[0, 1]$. -/
def ItemCovariates.IsUnitScaled {p₂ d₂ : ℕ} {mCat : Fin d₂ → ℕ}
    (v : ItemCovariates p₂ d₂ mCat) : Prop :=
  ∀ c : Fin p₂, v.num c ∈ Set.Icc (0 : ℝ) 1

lemma ItemCovariates.isUnitScaled_def {p₂ d₂ : ℕ} {mCat : Fin d₂ → ℕ}
    (v : ItemCovariates p₂ d₂ mCat) :
    v.IsUnitScaled = ∀ c : Fin p₂, v.num c ∈ Set.Icc (0 : ℝ) 1 := by rfl

@[simp]
theorem ItemCovariates.isUnitScaled_iff {p₂ d₂ : ℕ} {mCat : Fin d₂ → ℕ}
    {v : ItemCovariates p₂ d₂ mCat} :
    v.IsUnitScaled ↔ ∀ c : Fin p₂, 0 ≤ v.num c ∧ v.num c ≤ 1 := by
  simp [IsUnitScaled, Set.mem_Icc]

/-- Combined user-item covariate vector $\bm{x}_{ij} = (\bm{u}_i, \bm{v}_j, \bm{s}_i, \bm{o}_j)$. -/
@[ext]
structure PairCovariates (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) where
  /-- User covariate component $(\bm{u}_i, \bm{s}_i)$. -/
  user : UserCovariates p₁ d₁ nCat
  /-- Item covariate component $(\bm{v}_j, \bm{o}_j)$. -/
  item : ItemCovariates p₂ d₂ mCat

/-- Predicate stating that all user and item numerical covariates are scaled to $[0, 1]$. -/
def PairCovariates.IsUnitScaled {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) : Prop :=
  x.user.IsUnitScaled ∧ x.item.IsUnitScaled

@[simp]
theorem PairCovariates.isUnitScaled_iff {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat} :
    x.IsUnitScaled ↔ x.user.IsUnitScaled ∧ x.item.IsUnitScaled := by rfl

/-- Observation pair $\bm{Z}_{ij} = (\Delta_{ij}, Y^1_{ij}, \dots, Y^T_{ij})$ across $T$ stages,
where `obs` encodes $\Delta_{ij} \in \{0, 1\}$ and `stagePos r` encodes
$Y^{r+1}_{ij} \in \{-1, 1\}$. -/
@[ext]
structure PairObservation (T : ℕ) where
  /-- Missingness indicator (`true` when $\Delta_{ij} = 1$, `false` when $\Delta_{ij} = 0$). -/
  obs : Bool
  /-- Stagewise feedback (`true` when $Y^{r+1}_{ij} = 1$, `false` when $Y^{r+1}_{ij} = -1$). -/
  stagePos : Fin T → Bool
  deriving DecidableEq

/-- Canonical equivalence between `PairObservation T` and `Bool × (Fin T → Bool)`. -/
def pairObservationEquiv (T : ℕ) : PairObservation T ≃ Bool × (Fin T → Bool) where
  toFun z := (z.obs, z.stagePos)
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl

/-- Finite type instance on `PairObservation T`. -/
instance instFintypePairObservation (T : ℕ) : Fintype (PairObservation T) :=
  Fintype.ofEquiv (Bool × (Fin T → Bool)) (pairObservationEquiv T).symm

/-- Discrete $\sigma$-algebra on `PairObservation T`. -/
instance instMeasurableSpacePairObservation (T : ℕ) : MeasurableSpace (PairObservation T) := ⊤

/-- Discrete measurable space structure on `PairObservation T`. -/
instance instDiscreteMeasurableSpacePairObservation (T : ℕ) :
    DiscreteMeasurableSpace (PairObservation T) := ⟨fun _ ↦ trivial⟩

/-- Real-valued observation indicator $\Delta_{ij} \in \{0, 1\}$. -/
def PairObservation.delta {T : ℕ} (z : PairObservation T) : ℝ :=
  if z.obs then 1 else 0

lemma PairObservation.delta_def {T : ℕ} (z : PairObservation T) :
    z.delta = if z.obs then 1 else 0 := by rfl

@[simp]
theorem PairObservation.delta_true {T : ℕ} (s : Fin T → Bool) :
    (PairObservation.mk true s).delta = 1 := by rfl

@[simp]
theorem PairObservation.delta_false {T : ℕ} (s : Fin T → Bool) :
    (PairObservation.mk false s).delta = 0 := by rfl

theorem PairObservation.delta_nonneg {T : ℕ} (z : PairObservation T) : 0 ≤ z.delta := by
  by_cases h : z.obs <;> simp [delta, h]

theorem PairObservation.delta_le_one {T : ℕ} (z : PairObservation T) : z.delta ≤ 1 := by
  by_cases h : z.obs <;> simp [delta, h]

theorem PairObservation.delta_eq_zero_or_one {T : ℕ} (z : PairObservation T) :
    z.delta = 0 ∨ z.delta = 1 := by
  by_cases h : z.obs <;> simp [delta, h]

/-- Real-valued stage outcome $Y^t_{ij} \in \{-1, 1\}$ for $0 \le t \le T$, incorporating the
stage-0 convention $Y^0_{ij} = 1$. -/
def PairObservation.outcome {T : ℕ} (z : PairObservation T) (t : Fin (T + 1)) : ℝ :=
  Fin.cases 1 (fun r ↦ if z.stagePos r then 1 else -1) t

lemma PairObservation.outcome_def {T : ℕ} (z : PairObservation T) (t : Fin (T + 1)) :
    z.outcome t = Fin.cases 1 (fun r ↦ if z.stagePos r then 1 else -1) t := by rfl

@[simp]
theorem PairObservation.outcome_zero {T : ℕ} (z : PairObservation T) :
    z.outcome 0 = 1 := by rfl

@[simp]
theorem PairObservation.outcome_succ {T : ℕ} (z : PairObservation T) (r : Fin T) :
    z.outcome r.succ = if z.stagePos r then 1 else -1 := by rfl

theorem PairObservation.outcome_eq_one_or_neg_one {T : ℕ} (z : PairObservation T)
    (t : Fin (T + 1)) : z.outcome t = 1 ∨ z.outcome t = -1 := by
  refine Fin.cases (Or.inl rfl) (fun r ↦ ?_) t
  by_cases h : z.stagePos r <;> simp [h]

theorem PairObservation.abs_outcome {T : ℕ} (z : PairObservation T) (t : Fin (T + 1)) :
    |z.outcome t| = 1 := by
  rcases z.outcome_eq_one_or_neg_one t with h | h <;> simp [h]

theorem PairObservation.outcome_sq {T : ℕ} (z : PairObservation T) (t : Fin (T + 1)) :
    z.outcome t ^ 2 = 1 := by
  rcases z.outcome_eq_one_or_neg_one t with h | h <;> simp [h]

/-- Monotonic behavior chain property: $Y^{t-1}_{ij} = -1 \implies Y^t_{ij} = -1$ for
$t = 1, \dots, T$. -/
def PairObservation.IsMonotonicChain {T : ℕ} (z : PairObservation T) : Prop :=
  ∀ r : Fin T, z.outcome r.castSucc = -1 → z.outcome r.succ = -1

lemma PairObservation.isMonotonicChain_def {T : ℕ} (z : PairObservation T) :
    z.IsMonotonicChain = ∀ r : Fin T, z.outcome r.castSucc = -1 → z.outcome r.succ = -1 := by rfl

@[simp]
theorem PairObservation.isMonotonicChain_iff {T : ℕ} {z : PairObservation T} :
    z.IsMonotonicChain ↔ ∀ r : Fin T, z.outcome r.castSucc = -1 → z.outcome r.succ = -1 := by rfl

/-- Along a monotonic behavior chain, negative feedback at stage $t'$ persists to every subsequent
stage $t \ge t'$. -/
theorem PairObservation.IsMonotonicChain.neg_of_le {T : ℕ} {z : PairObservation T}
    (hz : z.IsMonotonicChain) {t' t : Fin (T + 1)} (hle : t' ≤ t)
    (hneg : z.outcome t' = -1) : z.outcome t = -1 := by
  obtain ⟨a, ha⟩ := t'
  obtain ⟨b, hb⟩ := t
  have hab : a ≤ b := hle
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    exact hneg
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact hneg
    · have hle' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b < T + 1 := Nat.lt_trans (Nat.lt_succ_self b) hb
      exact hz ⟨b, Nat.succ_lt_succ_iff.mp hb⟩ (ih hb' hle' hle')

/-- Contrapositively, along a monotonic behavior chain, positive feedback at stage $t$ implies
positive feedback at every earlier stage $t' \le t$. -/
theorem PairObservation.IsMonotonicChain.pos_of_le {T : ℕ} {z : PairObservation T}
    (hz : z.IsMonotonicChain) {t' t : Fin (T + 1)} (hle : t' ≤ t)
    (hpos : z.outcome t = 1) : z.outcome t' = 1 := by
  rcases z.outcome_eq_one_or_neg_one t' with h1 | hm1
  · exact h1
  · exfalso
    linarith [hz.neg_of_le hle hm1]

/-- Observed positive index set $\Omega_{t'} = \{(i, j) : \Delta_{ij} = 1, y^{t'}_{ij} = 1\}$ at
stage $t'$. -/
noncomputable def positiveIndexSet {n m T : ℕ} (Z : Fin n → Fin m → PairObservation T)
    (t' : Fin (T + 1)) : Finset (Fin n × Fin m) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun p ↦ (Z p.1 p.2).obs = true ∧ (Z p.1 p.2).outcome t' = 1

lemma positiveIndexSet_def {n m T : ℕ} (Z : Fin n → Fin m → PairObservation T)
    (t' : Fin (T + 1)) :
    let _ := Classical.propDecidable
    positiveIndexSet Z t' =
      Finset.univ.filter fun p ↦ (Z p.1 p.2).obs = true ∧ (Z p.1 p.2).outcome t' = 1 := by rfl

@[simp]
theorem mem_positiveIndexSet {n m T : ℕ} {Z : Fin n → Fin m → PairObservation T}
    {t' : Fin (T + 1)} {p : Fin n × Fin m} :
    p ∈ positiveIndexSet Z t' ↔ (Z p.1 p.2).obs = true ∧ (Z p.1 p.2).outcome t' = 1 := by
  simp [positiveIndexSet]

/-! ### 2. Stage Pairs, Binary Sign, Misclassification Error, and Two-Level Monotonicity -/

/-- Ordered stage pairs $\{(t', t) : 0 \le t' < t \le T\}$. -/
def stagePairs (T : ℕ) : Finset (Fin (T + 1) × Fin (T + 1)) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

lemma stagePairs_def (T : ℕ) :
    stagePairs T = Finset.univ.filter fun p : Fin (T + 1) × Fin (T + 1) ↦ p.1 < p.2 := by
  rfl

@[simp]
theorem mem_stagePairs {T : ℕ} {p : Fin (T + 1) × Fin (T + 1)} :
    p ∈ stagePairs T ↔ p.1 < p.2 := by
  simp [stagePairs]

/-- Cardinality of `stagePairs T` equals $T(T + 1) / 2$. -/
theorem card_stagePairs (T : ℕ) : (stagePairs T).card = T * (T + 1) / 2 := by
  have hpart : (Finset.univ : Finset (Fin (T + 1))).offDiag =
      stagePairs T ∪ (stagePairs T).map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union, mem_stagePairs,
      Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun hne ↦ (lt_or_gt_of_ne hne).imp id fun hgt ↦ ⟨b, a, hgt, rfl, rfl⟩,
      by rintro (hlt | ⟨c, d, hlt, rfl, rfl⟩); exacts [ne_of_lt hlt, ne_of_gt hlt]⟩
  have hdisj : Disjoint (stagePairs T) ((stagePairs T).map ⟨Prod.swap, Prod.swap_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hab hswap
    rw [mem_stagePairs] at hab
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq, mem_stagePairs] at hswap
    obtain ⟨c, d, hcd, rfl, rfl⟩ := hswap
    exact lt_asymm hab hcd
  have hoff : (Finset.univ : Finset (Fin (T + 1))).offDiag.card = 2 * (stagePairs T).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, two_mul]
  have hs : (Finset.univ : Finset (Fin (T + 1))).offDiag.card = T * (T + 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have hle : T + 1 ≤ (T + 1) * (T + 1) := Nat.le_mul_self (T + 1)
    zify [hle]
    ring
  have hmul : T * (T + 1) = (stagePairs T).card * 2 := by omega
  rw [hmul, Nat.mul_div_cancel _ (by norm_num)]

/-- Two-valued binary classification sign returning $+1$ on $(0, \infty)$ and $-1$ on
$(-\infty, 0]$. -/
noncomputable def binarySign (u : ℝ) : ℝ :=
  if 0 < u then 1 else -1

lemma binarySign_def (u : ℝ) : binarySign u = if 0 < u then 1 else -1 := by rfl

@[simp]
theorem binarySign_of_pos {u : ℝ} (hu : 0 < u) : binarySign u = 1 := by simp [binarySign, hu]

@[simp]
theorem binarySign_of_nonpos {u : ℝ} (hu : u ≤ 0) : binarySign u = -1 := by
  have h : ¬ 0 < u := not_lt.mpr hu
  simp [binarySign, h]

theorem binarySign_eq_one_iff {u : ℝ} : binarySign u = 1 ↔ 0 < u := by
  by_cases hu : 0 < u
  · simp [binarySign, hu]
  · simp only [binarySign, hu, ↓reduceIte]
    norm_num

theorem binarySign_eq_neg_one_iff {u : ℝ} : binarySign u = -1 ↔ u ≤ 0 := by
  by_cases hu : 0 < u
  · simp only [binarySign, hu, ↓reduceIte]
    exact iff_of_false (by norm_num) (not_le.mpr hu)
  · simp [binarySign, hu, le_of_not_gt hu]

theorem binarySign_eq_one_or_neg_one (u : ℝ) : binarySign u = 1 ∨ binarySign u = -1 := by
  by_cases hu : 0 < u <;> simp [binarySign, hu]

/-- Single-observation weighted multistage zero-one misclassification loss across all stage pairs
$0 \le t' < t \le T$. -/
noncomputable def obsMisclassLoss {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (φ : Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) (z : PairObservation T) : ℝ :=
  ∑ p ∈ stagePairs T,
    w p.1 p.2 * z.delta * (if z.outcome p.2 * φ p.1 p.2 (z.outcome p.1) ≤ 0 then 1 else 0)

lemma obsMisclassLoss_def {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (φ : Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) (z : PairObservation T) :
    obsMisclassLoss w φ z = ∑ p ∈ stagePairs T,
      w p.1 p.2 * z.delta * (if z.outcome p.2 * φ p.1 p.2 (z.outcome p.1) ≤ 0 then 1 else 0) := by
  rfl

/-- Pairwise conditional misclassification error $e_{ij}(\bm{\phi}_{ij})$ under the conditional
law $\mu_{ij} = \mathbb{P}(\cdot \mid \bm{X}_{ij} = \bm{x}_{ij})$. -/
noncomputable def pairwiseMisclassError {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μij : Measure (PairObservation T)) (φij : Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) : ℝ :=
  ∫ z, obsMisclassLoss w φij z ∂μij

lemma pairwiseMisclassError_def {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μij : Measure (PairObservation T)) (φij : Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) :
    pairwiseMisclassError w μij φij = ∫ z, obsMisclassLoss w φij z ∂μij := by rfl

/-- Overall multistage misclassification error
$e(\bm{\phi}) = (nm)^{-1} \sum_{i=1}^n \sum_{j=1}^m e_{ij}(\bm{\phi}_{ij})$. -/
noncomputable def multistageMisclassError {n m T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (φ : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m, pairwiseMisclassError w (μ i j) (φ i j)

lemma multistageMisclassError_def {n m T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (φ : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) :
    multistageMisclassError w μ φ =
      ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m, pairwiseMisclassError w (μ i j) (φ i j) := by
  rfl

/-- Forward monotonicity over target stages: for $0 \le t' < t < T$,
$\mathrm{sign}(f^{t't}) = -1 \implies \mathrm{sign}(f^{t'(t+1)}) = -1$. -/
def IsForwardMonotonic {T : ℕ} (f : Fin (T + 1) → Fin (T + 1) → ℝ) : Prop :=
  ∀ (t' : Fin (T + 1)) (t : Fin T), t' < t.castSucc →
    binarySign (f t' t.castSucc) = -1 → binarySign (f t' t.succ) = -1

@[simp]
theorem isForwardMonotonic_iff {T : ℕ} {f : Fin (T + 1) → Fin (T + 1) → ℝ} :
    IsForwardMonotonic f ↔ ∀ (t' : Fin (T + 1)) (t : Fin T), t' < t.castSucc →
      binarySign (f t' t.castSucc) = -1 → binarySign (f t' t.succ) = -1 := by rfl

/-- Backward monotonicity over conditioning stages: for $0 \le t' < t' + 1 < t \le T$,
$\mathrm{sign}(f^{(t'+1)t}) = -1 \implies \mathrm{sign}(f^{t't}) = -1$. -/
def IsBackwardMonotonic {T : ℕ} (f : Fin (T + 1) → Fin (T + 1) → ℝ) : Prop :=
  ∀ (t' : Fin T) (t : Fin (T + 1)), t'.succ < t →
    binarySign (f t'.succ t) = -1 → binarySign (f t'.castSucc t) = -1

@[simp]
theorem isBackwardMonotonic_iff {T : ℕ} {f : Fin (T + 1) → Fin (T + 1) → ℝ} :
    IsBackwardMonotonic f ↔ ∀ (t' : Fin T) (t : Fin (T + 1)), t'.succ < t →
      binarySign (f t'.succ t) = -1 → binarySign (f t'.castSucc t) = -1 := by rfl

/-- Two-level monotonicity combining forward and backward stage monotonicity. -/
def IsTwoLevelMonotonic {T : ℕ} (f : Fin (T + 1) → Fin (T + 1) → ℝ) : Prop :=
  IsForwardMonotonic f ∧ IsBackwardMonotonic f

@[simp]
theorem isTwoLevelMonotonic_iff {T : ℕ} {f : Fin (T + 1) → Fin (T + 1) → ℝ} :
    IsTwoLevelMonotonic f ↔ IsForwardMonotonic f ∧ IsBackwardMonotonic f := by rfl

/-- Additive stagewise score $h^0 - \sum_{r=t'+1}^t h^r$ generated by $h : \mathrm{Fin}(T + 1) \to
\mathbb{R}$. -/
def additiveScore {T : ℕ} (h : Fin (T + 1) → ℝ) (t' t : Fin (T + 1)) : ℝ :=
  h 0 - ∑ r : Fin T, if t' ≤ r.castSucc ∧ r.succ ≤ t then h r.succ else 0

lemma additiveScore_def {T : ℕ} (h : Fin (T + 1) → ℝ) (t' t : Fin (T + 1)) :
    additiveScore h t' t =
      h 0 - ∑ r : Fin T, if t' ≤ r.castSucc ∧ r.succ ≤ t then h r.succ else 0 := by rfl

/-- Pairwise decision rule $\phi^{t't}(\bm{x}_{ij}, y^{t'}_{ij})$ returning $-1$ when
$y^{t'}_{ij} = -1$ and $f^{t't}(\bm{x}_{ij})$ otherwise. -/
noncomputable def scoreToDecision {T : ℕ} (f : Fin (T + 1) → Fin (T + 1) → ℝ)
    (t' t : Fin (T + 1)) (y : ℝ) : ℝ :=
  if y = -1 then -1 else f t' t

lemma scoreToDecision_def {T : ℕ} (f : Fin (T + 1) → Fin (T + 1) → ℝ)
    (t' t : Fin (T + 1)) (y : ℝ) :
    scoreToDecision f t' t y = if y = -1 then -1 else f t' t := by rfl

@[simp]
theorem scoreToDecision_neg_one {T : ℕ} (f : Fin (T + 1) → Fin (T + 1) → ℝ)
    (t' t : Fin (T + 1)) : scoreToDecision f t' t (-1) = -1 := by
  simp [scoreToDecision]

@[simp]
theorem scoreToDecision_one {T : ℕ} (f : Fin (T + 1) → Fin (T + 1) → ℝ)
    (t' t : Fin (T + 1)) : scoreToDecision f t' t 1 = f t' t := by
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  simp [scoreToDecision, hne]

/-- Overall multistage misclassification error $e(\bff)$ of a family of pairwise score functions
$\bff = (f^{t't}_{ij})$ via `scoreToDecision`. -/
noncomputable def scoreMisclassError {n m T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (f : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ) : ℝ :=
  multistageMisclassError w μ (fun i j ↦ scoreToDecision (f i j))

lemma scoreMisclassError_def {n m T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (f : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ) :
    scoreMisclassError w μ f = multistageMisclassError w μ (fun i j ↦ scoreToDecision (f i j)) := by
  rfl

/-! ### 3. Multistage Large-Margin Surrogate Loss -/

/-- Multistage large-margin surrogate loss
$L(\bff_{ij}, \bm{Z}_{ij}) = \sum_{0 \le t' < t \le T} w_{t't} \Delta_{ij}
V(Y^t_{ij} f^{t't}_{ij}) \mathbb{I}(Y^{t'}_{ij} = 1)$. -/
noncomputable def obsSurrogateLoss {T : ℕ} (V : ℝ → ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (fij : Fin (T + 1) → Fin (T + 1) → ℝ) (z : PairObservation T) : ℝ :=
  ∑ p ∈ stagePairs T,
    w p.1 p.2 * z.delta * V (z.outcome p.2 * fij p.1 p.2) * (if z.outcome p.1 = 1 then 1 else 0)

lemma obsSurrogateLoss_def {T : ℕ} (V : ℝ → ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (fij : Fin (T + 1) → Fin (T + 1) → ℝ) (z : PairObservation T) :
    obsSurrogateLoss V w fij z = ∑ p ∈ stagePairs T,
      w p.1 p.2 * z.delta * V (z.outcome p.2 * fij p.1 p.2) *
        (if z.outcome p.1 = 1 then 1 else 0) := by rfl

/-- Population multistage surrogate cost
$l(\bff) = (nm)^{-1} \sum_{i=1}^n \sum_{j=1}^m \mathbb{E}_{ij}[L(\bff_{ij}, \bm{Z}_{ij})]$. -/
noncomputable def populationSurrogateCost {n m T : ℕ} (V : ℝ → ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μ : Fin n → Fin m → Measure (PairObservation T))
    (f : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ∫ z, obsSurrogateLoss V w (f i j) z ∂(μ i j)

lemma populationSurrogateCost_def {n m T : ℕ} (V : ℝ → ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μ : Fin n → Fin m → Measure (PairObservation T))
    (f : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ) :
    populationSurrogateCost V w μ f =
      ((n * m : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m, ∫ z, obsSurrogateLoss V w (f i j) z ∂(μ i j) := by rfl

end Papers.arxiv_2110_06116
