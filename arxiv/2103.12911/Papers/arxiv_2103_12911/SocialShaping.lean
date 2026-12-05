module

/- Source paper attribution (adapted work):
   Adapted from: Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
   "Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems",
   arXiv:2103.12911 (v1), https://arxiv.org/abs/2103.12911.
   Copyright (c) 2021 Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
   Guodong Shi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2103_12911.StaticEquilibrium

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Social Shaping of Competitive Equilibria

Formalization of social shaping of competitive equilibria for quadratic multi-agent resource
allocation systems from Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
Guodong Shi, *"Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems"*
(`arXiv:2103.12911v1`), under standard Lean axioms.

Over a finite agent set `V` with quadratic utilities
`f i xi = -(1 / 2) * b i * xi ^ 2 + k i * xi`, strictly positive curvatures `0 < b i`, and
strictly positive aggregate resource capacity `0 < ∑ i, a i`, the static load-decision model
(MAS-SALD) admits a unique competitive equilibrium `(lam, x)`, inducing a well-defined equilibrium
price functional `quadraticEquilibriumPrice a k b`. Whenever the admissibility bounds
`(kMin, kMax, bMin, bMax)` belong to `shapingParameterSet`, every socially admissible utility
pair `(k, b)` achieves an interior equilibrium price satisfying `0 ≤ lam ≤ lamDag`. Moreover, in
the static load-and-trading model (MAS-SALTD), the unique equilibrium price equals
`max 0 (quadraticEquilibriumPrice a k b)`, which is nonnegative and antitone in aggregate supply.

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_12911`:

- **Quadratic utilities, admissibility, and shaping set**: `quadraticUtility`,
  `continuous_quadraticUtility`, `concaveOn_quadraticUtility`, `strictConcaveOn_quadraticUtility`,
  `IsSociallyAdmissible`, `IsSociallyResilientEquilibrium`, `shapingParameterSet`.
- **Uniqueness, equilibrium mapping, and closed-form solution**:
  `isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max`,
  `existsUnique_quadraticCompetitiveEquilibrium`, `quadraticEquilibriumPrice`,
  `quadraticEquilibriumAllocation`, `isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium`,
  `eq_quadraticEquilibrium_iff`, `quadraticEquilibriumAllocation_eq_max`,
  `quadraticEquilibriumPrice_eq_closedForm`, `quadraticEquilibriumAllocation_eq_closedForm`.
- **Social resilience and monotonicity**:
  `quadraticEquilibriumPrice_eq_closedForm_of_mem_shapingParameterSet`,
  `quadraticEquilibriumPrice_bounds_of_mem_shapingParameterSet`,
  `isSociallyResilientEquilibrium_of_mem_shapingParameterSet`,
  `quadraticEquilibriumPrice_mono`, `quadraticEquilibriumPrice_lt_of_forall_lt`,
  `quadraticEquilibriumPrice_mono_of_mem_shapingParameterSet`,
  `quadraticEquilibriumPrice_anti_supply`.
- **MAS-SALTD quadratic equilibrium price and supply antitonicity**:
  `price_eq_max_zero_of_staticTradeCompetitiveEquilibrium_quadratic`,
  `exists_staticTradeCompetitiveEquilibrium_quadratic_max_price`,
  `max_zero_quadraticEquilibriumPrice_anti_supply`.

## Source correspondence

- Section 3 (``): Assumption 1 (`lines 341–348`), admissible parameter set
  `` (`lines 355–358`), and Theorem 3 (``, ``, `lines 362–418`).
- Section 5.1 (``): Example 2 (`line 605`, nonnegativity and capacity
  antitonicity of equilibrium prices in both MAS-SALD and MAS-SALTD); numerical benchmarks and
  Section 3 errata counterexamples live in `Papers.arxiv_2103_12911.ShapingExamples`.

## Formalization Notes

Three minor statement discrepancies in Section 3 (``) of `arXiv:2103.12911v1`
are repaired in the hypotheses below (with compiling counterexamples in
`Papers.arxiv_2103_12911.ShapingExamples`):
1. **Strict curvature `0 < b i` and positive denominators `0 < bMin ∧ 0 < bMax`**: Assumption 1
   (`line 341`) and `` (`line 356`) write $b_i \ge 0$ and
   $(k_{\min}, k_{\max}, b_{\min}, b_{\max}) \in \mathbb{R}_{\ge 0}^4$, whereas the proof of
   `` (`lines 376, 389–399`) invokes strict concavity of $f_i$ and divides by $b_i$,
   $b_{\min}$, and $b_{\max}$
   (`Papers.arxiv_2103_12911.not_unique_quadraticAllocation_of_zero_curvature`).
2. **Positive aggregate capacity `0 < ∑ i, a i` in ``(i)–(ii)**: When
   $C = \sum_{i=1}^n a_i = 0$ (both for $a = 0$ and for balanced nonzero $a = (1, -1)$), every
   price $\lambda^* \ge \max_i k_i$ supports $x^* = 0$ as a competitive equilibrium, breaking
   uniqueness and social resilience
   (`Papers.arxiv_2103_12911.not_unique_and_not_resilient_quadraticPrice_of_zero_capacity`).
   Also note a minor display typo $n k_{\min} / b_{\max} \le C$ on `line 403` of the proof where
   `` has $n k_{\min} / b_{\max} \ge C$.
3. **Direction of partial order in ``(iii)**: The theorem statement (`lines 372–374`)
   writes $\mathcal{F}(\mathbf{k}, \mathbf{b}) \le \mathcal{F}(\mathbf{k}', \mathbf{b})$ for
   $\mathbf{k}' \preceq \mathbf{k}$, whereas its proof (`lines 416–418`) establishes and states
   the isotone direction $\mathcal{F}(\mathbf{k}, \mathbf{b}) \le \mathcal{F}(\mathbf{k}',
   \mathbf{b})$ for $\mathbf{k} \preceq \mathbf{k}'$
   (`Papers.arxiv_2103_12911.example3_refutes_transposed_antitonicity`).
-/

public section

namespace Papers.arxiv_2103_12911

/-! ### Quadratic utilities, social admissibility, and shaping parameters -/

/-- Quadratic utility `-(1 / 2) * b i * xi ^ 2 + k i * xi` of agent `i` at load `xi`, with
marginal valuation parameter `k i` and curvature parameter `b i`. -/
noncomputable def quadraticUtility {V : Type*} (k b : V → ℝ) (i : V) (xi : ℝ) : ℝ :=
  -(1 / 2) * b i * xi ^ 2 + k i * xi

lemma quadraticUtility_def {V : Type*} (k b : V → ℝ) :
    quadraticUtility k b = fun i xi ↦ -(1 / 2) * b i * xi ^ 2 + k i * xi := by rfl

@[simp, grind =] lemma quadraticUtility_apply {V : Type*} (k b : V → ℝ) (i : V) (xi : ℝ) :
    quadraticUtility k b i xi = -(1 / 2) * b i * xi ^ 2 + k i * xi := by rfl

/-- For arbitrary parameter vectors `k, b : V → ℝ` and agent `i : V`, `quadraticUtility k b i` is
continuous on `ℝ`. -/
theorem continuous_quadraticUtility {V : Type*} (k b : V → ℝ) (i : V) :
    Continuous (quadraticUtility k b i) := by
  rw [quadraticUtility_def]
  fun_prop

private lemma quadraticUtility_combo_diff {V : Type*} (k b : V → ℝ) (i : V) (x y : ℝ)
    {u v : ℝ} (huv : u + v = 1) :
    quadraticUtility k b i (u * x + v * y) -
        (u * quadraticUtility k b i x + v * quadraticUtility k b i y) =
      (1 / 2) * b i * u * v * (x - y) ^ 2 := by
  simp only [quadraticUtility_apply]
  linear_combination -(1 / 2) * b i * (u * x ^ 2 + v * y ^ 2) * huv

/-- When `0 ≤ b i`, `quadraticUtility k b i` is concave on `[0, ∞)`. -/
theorem concaveOn_quadraticUtility {V : Type*} {k b : V → ℝ} {i : V} (hb : 0 ≤ b i) :
    ConcaveOn ℝ (Set.Ici 0) (quadraticUtility k b i) := by
  refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := quadraticUtility_combo_diff k b i x y huv
  have hnonneg : 0 ≤ (1 / 2) * b i * u * v * (x - y) ^ 2 := by positivity
  linarith

/-- When `0 < b i`, `quadraticUtility k b i` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_quadraticUtility {V : Type*} {k b : V → ℝ} {i : V} (hb : 0 < b i) :
    StrictConcaveOn ℝ (Set.Ici 0) (quadraticUtility k b i) := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := quadraticUtility_combo_diff k b i x y huv
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hpos : 0 < (1 / 2) * b i * u * v * (x - y) ^ 2 := by positivity
  linarith

/-- Social admissibility of quadratic utility parameter vectors `(k, b)` within box bounds
`[kMin, kMax]` and `[bMin, bMax]`. -/
def IsSociallyAdmissible {V : Type*} (kMin kMax bMin bMax : ℝ) (k b : V → ℝ) : Prop :=
  ∀ i : V, k i ∈ Set.Icc kMin kMax ∧ b i ∈ Set.Icc bMin bMax

lemma isSociallyAdmissible_def {V : Type*} (kMin kMax bMin bMax : ℝ) (k b : V → ℝ) :
    IsSociallyAdmissible kMin kMax bMin bMax k b =
      (∀ i : V, k i ∈ Set.Icc kMin kMax ∧ b i ∈ Set.Icc bMin bMax) := by rfl

@[simp, grind =] lemma isSociallyAdmissible_iff {V : Type*} {kMin kMax bMin bMax : ℝ}
    {k b : V → ℝ} :
    IsSociallyAdmissible kMin kMax bMin bMax k b ↔
      ∀ i : V, k i ∈ Set.Icc kMin kMax ∧ b i ∈ Set.Icc bMin bMax := Iff.rfl

/-- A static load-decision competitive equilibrium `(lam, x)` is socially resilient with respect to
price threshold `lamDag` when `lam ≤ lamDag`. -/
def IsSociallyResilientEquilibrium {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (a : V → ℝ)
    (lamDag : ℝ) (lam : ℝ) (x : V → ℝ) : Prop :=
  IsStaticLoadCompetitiveEquilibrium f a lam x ∧ lam ≤ lamDag

lemma isSociallyResilientEquilibrium_def {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (a : V → ℝ)
    (lamDag : ℝ) (lam : ℝ) (x : V → ℝ) :
    IsSociallyResilientEquilibrium f a lamDag lam x =
      (IsStaticLoadCompetitiveEquilibrium f a lam x ∧ lam ≤ lamDag) := by rfl

@[simp, grind =] lemma isSociallyResilientEquilibrium_iff {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {lamDag lam : ℝ} {x : V → ℝ} :
    IsSociallyResilientEquilibrium f a lamDag lam x ↔
      IsStaticLoadCompetitiveEquilibrium f a lam x ∧ lam ≤ lamDag := Iff.rfl

/-- Set of parameter bounds `(kMin, kMax, bMin, bMax)` for `n` agents, aggregate resource capacity
`C`, and acceptable price ceiling `lamDag` ensuring interior socially resilient equilibria across
all socially admissible quadratic utilities, with `0 < bMin` and `0 < bMax` guarding positive
curvatures and denominators. -/
def shapingParameterSet (n : ℕ) (C lamDag : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
    C ≤ (n : ℝ) * p.1 / p.2.2.2 ∧
    -((n : ℝ) * p.1 / p.2.2.2) + (n : ℝ) * p.2.1 / p.2.2.1 ≤ C ∧
    -((n : ℝ) * lamDag / p.2.2.2) + (n : ℝ) * p.2.1 / p.2.2.1 ≤ C }

lemma shapingParameterSet_def (n : ℕ) (C lamDag : ℝ) :
    shapingParameterSet n C lamDag =
      { p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
        C ≤ (n : ℝ) * p.1 / p.2.2.2 ∧
        -((n : ℝ) * p.1 / p.2.2.2) + (n : ℝ) * p.2.1 / p.2.2.1 ≤ C ∧
        -((n : ℝ) * lamDag / p.2.2.2) + (n : ℝ) * p.2.1 / p.2.2.1 ≤ C } := by rfl

@[simp, grind =] lemma mem_shapingParameterSet_iff {n : ℕ} {C lamDag : ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ shapingParameterSet n C lamDag ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
        C ≤ (n : ℝ) * p.1 / p.2.2.2 ∧
        -((n : ℝ) * p.1 / p.2.2.2) + (n : ℝ) * p.2.1 / p.2.2.1 ≤ C ∧
        -((n : ℝ) * lamDag / p.2.2.2) + (n : ℝ) * p.2.1 / p.2.2.1 ≤ C := Iff.rfl

/-! ### Equilibrium characterization, uniqueness, and closed-form solution -/

private lemma quadraticAgentPayoff_opt_iff {k b a : ℝ} (hb : 0 < b) {lam x₀ : ℝ} :
    (0 ≤ x₀ ∧ ∀ xi : ℝ, 0 ≤ xi →
        -(1 / 2) * b * xi ^ 2 + k * xi + lam * (a - xi) ≤
          -(1 / 2) * b * x₀ ^ 2 + k * x₀ + lam * (a - x₀)) ↔
      x₀ = max 0 ((k - lam) / b) := by
  rcases le_or_gt lam k with hlam | hlam
  · set xStar : ℝ := (k - lam) / b
    have hxStar_nonneg : 0 ≤ xStar := div_nonneg (sub_nonneg.mpr hlam) hb.le
    have hmax : max 0 ((k - lam) / b) = xStar := max_eq_right hxStar_nonneg
    have hkb : k - lam = b * xStar := by
      dsimp only [xStar]
      exact (mul_div_cancel₀ (k - lam) hb.ne').symm
    have hsq (xi : ℝ) :
        (-(1 / 2) * b * xStar ^ 2 + k * xStar + lam * (a - xStar)) -
            (-(1 / 2) * b * xi ^ 2 + k * xi + lam * (a - xi)) =
          (1 / 2) * b * (xi - xStar) ^ 2 := by
      linear_combination (xStar - xi) * hkb
    rw [hmax]
    constructor
    · rintro ⟨_, hopt⟩
      have hle := hopt xStar hxStar_nonneg
      have h0 : (1 / 2) * b * (x₀ - xStar) ^ 2 ≤ 0 := by linarith [hsq x₀]
      have hge : 0 ≤ (1 / 2) * b * (x₀ - xStar) ^ 2 := by positivity
      have hprod : (1 / 2) * b * (x₀ - xStar) ^ 2 = 0 := le_antisymm h0 hge
      have hba : (1 / 2) * b ≠ 0 := by positivity
      have hsub : (x₀ - xStar) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hba
      linarith [sq_eq_zero_iff.mp hsub]
    · rintro rfl
      refine ⟨hxStar_nonneg, fun xi _ ↦ ?_⟩
      have hge : 0 ≤ (1 / 2) * b * (xi - xStar) ^ 2 := by positivity
      linarith [hsq xi]
  · have hneg : (k - lam) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
    rw [max_eq_left hneg]
    constructor
    · rintro ⟨hx₀, hopt⟩
      have hle := hopt 0 le_rfl
      have hquad : 0 ≤ (1 / 2) * b * x₀ ^ 2 := by positivity
      nlinarith
    · rintro rfl
      refine ⟨le_rfl, fun xi hxi ↦ ?_⟩
      have hquad : 0 ≤ (1 / 2) * b * xi ^ 2 := by positivity
      nlinarith

/-- Under strictly positive curvatures `∀ i, 0 < b i`, `(lam, x)` is a static load-decision
competitive equilibrium for `quadraticUtility k b` and `a` if and only if each load satisfies
`x i = max 0 ((k i - lam) / b i)` and aggregate demand matches `∑ i, a i`. -/
theorem isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max {V : Type*} [Fintype V]
    {k b a : V → ℝ} {lam : ℝ} {x : V → ℝ} (hb : ∀ i : V, 0 < b i) :
    IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a lam x ↔
      (∀ i : V, x i = max 0 ((k i - lam) / b i)) ∧
        ∑ i : V, max 0 ((k i - lam) / b i) = ∑ i : V, a i := by
  rw [isStaticLoadCompetitiveEquilibrium_iff]
  simp only [staticLoadPayoff_apply, quadraticUtility_apply]
  constructor
  · rintro ⟨hopt, hsum⟩
    have hx (i : V) : x i = max 0 ((k i - lam) / b i) :=
      (quadraticAgentPayoff_opt_iff (hb i)).mp (hopt i)
    exact ⟨hx, by simpa only [← hx] using hsum⟩
  · rintro ⟨hx, hsum⟩
    refine ⟨fun i ↦ (quadraticAgentPayoff_opt_iff (hb i)).mpr (hx i), ?_⟩
    simpa only [hx] using hsum

private lemma sum_quadraticDemand_anti {V : Type*} [Fintype V] {k b : V → ℝ}
    (hb : ∀ i : V, 0 < b i) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    ∑ i : V, max 0 ((k i - lam₂) / b i) ≤ ∑ i : V, max 0 ((k i - lam₁) / b i) :=
  Finset.sum_le_sum fun i _ ↦ max_le_max_left 0
    (div_le_div_of_nonneg_right (by linarith) (hb i).le)

private lemma sum_quadraticDemand_lt_of_pos {V : Type*} [Fintype V] {k b : V → ℝ}
    (hb : ∀ i : V, 0 < b i) {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    (hpos : 0 < ∑ i : V, max 0 ((k i - lam₁) / b i)) :
    ∑ i : V, max 0 ((k i - lam₂) / b i) < ∑ i : V, max 0 ((k i - lam₁) / b i) := by
  have hex : ∃ i₀ : V, 0 < max 0 ((k i₀ - lam₁) / b i₀) := by
    by_contra! hle
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hle i]
  obtain ⟨i₀, hi₀⟩ := hex
  have hdiv_pos : 0 < (k i₀ - lam₁) / b i₀ := by
    by_contra! hnp
    rw [max_eq_left hnp] at hi₀
    exact lt_irrefl 0 hi₀
  refine Finset.sum_lt_sum (fun i _ ↦ max_le_max_left 0
      (div_le_div_of_nonneg_right (by linarith) (hb i).le))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [max_eq_right hdiv_pos.le]
  exact max_lt hdiv_pos (div_lt_div_of_pos_right (by linarith) (hb i₀))

/-- Under strictly positive aggregate resource supply `0 < ∑ i, a i` and strictly positive
curvatures `∀ i, 0 < b i`, there exists a unique static load-decision competitive equilibrium pair
`(lam, x)` for `quadraticUtility k b` and `a`. -/
theorem existsUnique_quadraticCompetitiveEquilibrium {V : Type*} [Fintype V]
    {a k b : V → ℝ} (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i) :
    ∃! p : ℝ × (V → ℝ), IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a p.1 p.2 := by
  obtain ⟨lam, x, hce⟩ := exists_staticLoadCompetitiveEquilibrium
    (fun i ↦ (continuous_quadraticUtility k b i).continuousOn)
    (fun i ↦ concaveOn_quadraticUtility (hb i).le) ha
  refine ⟨(lam, x), hce, ?_⟩
  rintro ⟨lam', x'⟩ hce'
  dsimp only at hce'
  rw [isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb] at hce hce'
  have hlam_eq : lam' = lam := by
    rcases lt_trichotomy lam' lam with hlt | heq | hgt
    · have hpos : 0 < ∑ i : V, max 0 ((k i - lam') / b i) := by linarith [hce'.2]
      linarith [sum_quadraticDemand_lt_of_pos hb hlt hpos, hce.2, hce'.2]
    · exact heq
    · have hpos : 0 < ∑ i : V, max 0 ((k i - lam) / b i) := by linarith [hce.2]
      linarith [sum_quadraticDemand_lt_of_pos hb hgt hpos, hce.2, hce'.2]
  have hx_eq : x' = x := funext fun i ↦ by rw [hce'.1 i, hce.1 i, hlam_eq]
  exact Prod.ext hlam_eq hx_eq

/-- Equilibrium price functional mapping endowments `a` and quadratic utility parameters `(k, b)` to
the competitive equilibrium price `lam` in the static load-decision model. -/
noncomputable def quadraticEquilibriumPrice {V : Type*} [Fintype V] (a k b : V → ℝ) : ℝ :=
  (Classical.epsilon fun p : ℝ × (V → ℝ) ↦
    IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a p.1 p.2).1

lemma quadraticEquilibriumPrice_def {V : Type*} [Fintype V] (a k b : V → ℝ) :
    quadraticEquilibriumPrice a k b =
      (Classical.epsilon fun p : ℝ × (V → ℝ) ↦
        IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a p.1 p.2).1 := by rfl

/-- Equilibrium allocation functional mapping endowments `a` and quadratic utility parameters
`(k, b)` to the competitive equilibrium load allocation `x` in the static load-decision model. -/
noncomputable def quadraticEquilibriumAllocation {V : Type*} [Fintype V]
    (a k b : V → ℝ) : V → ℝ :=
  (Classical.epsilon fun p : ℝ × (V → ℝ) ↦
    IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a p.1 p.2).2

lemma quadraticEquilibriumAllocation_def {V : Type*} [Fintype V] (a k b : V → ℝ) :
    quadraticEquilibriumAllocation a k b =
      (Classical.epsilon fun p : ℝ × (V → ℝ) ↦
        IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a p.1 p.2).2 := by rfl

/-- When `0 < ∑ i, a i` and `∀ i, 0 < b i`, `(quadraticEquilibriumPrice a k b,
quadraticEquilibriumAllocation a k b)` is a static load-decision competitive equilibrium for
`quadraticUtility k b` and `a`. -/
theorem isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium {V : Type*} [Fintype V]
    {a k b : V → ℝ} (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i) :
    IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a
      (quadraticEquilibriumPrice a k b) (quadraticEquilibriumAllocation a k b) :=
  Classical.epsilon_spec (p := fun p : ℝ × (V → ℝ) ↦
    IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a p.1 p.2)
    (existsUnique_quadraticCompetitiveEquilibrium ha hb).exists

/-- Under `0 < ∑ i, a i` and `∀ i, 0 < b i`, `(lam, x)` is a static load-decision competitive
equilibrium for `quadraticUtility k b` and `a` if and only if
`lam = quadraticEquilibriumPrice a k b` and `x = quadraticEquilibriumAllocation a k b`. -/
theorem eq_quadraticEquilibrium_iff {V : Type*} [Fintype V] {a k b : V → ℝ} {lam : ℝ} {x : V → ℝ}
    (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i) :
    IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a lam x ↔
      lam = quadraticEquilibriumPrice a k b ∧ x = quadraticEquilibriumAllocation a k b := by
  constructor
  · intro hce
    have heq := (existsUnique_quadraticCompetitiveEquilibrium (k := k) ha hb).unique
      (y₁ := (lam, x))
      (y₂ := (quadraticEquilibriumPrice a k b, quadraticEquilibriumAllocation a k b))
      hce (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium ha hb)
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · rintro ⟨rfl, rfl⟩
    exact isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium ha hb

/-- Under `0 < ∑ i, a i` and `∀ i, 0 < b i`, each agent's equilibrium allocation equals
`max 0 ((k i - quadraticEquilibriumPrice a k b) / b i)`. -/
theorem quadraticEquilibriumAllocation_eq_max {V : Type*} [Fintype V] {a k b : V → ℝ}
    (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i) (i : V) :
    quadraticEquilibriumAllocation a k b i =
      max 0 ((k i - quadraticEquilibriumPrice a k b) / b i) :=
  ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
    (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium ha hb)).1 i

private lemma isStaticLoadCE_closedForm {V : Type*} [Fintype V] {a k b : V → ℝ}
    (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i)
    (hint : ∀ i : V, (∑ j : V, k j / b j - ∑ j : V, a j) / (∑ j : V, 1 / b j) ≤ k i) :
    let lam₀ := (∑ j : V, k j / b j - ∑ j : V, a j) / (∑ j : V, 1 / b j)
    IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a lam₀
      (fun i ↦ (k i - lam₀) / b i) := by
  intro lam₀
  have hne : Nonempty V := by by_contra! hemp; simp at ha
  have hden_pos : 0 < ∑ j : V, 1 / b j :=
    Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (hb j)) Finset.univ_nonempty
  rw [isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb]
  have hmax (i : V) : max 0 ((k i - lam₀) / b i) = (k i - lam₀) / b i :=
    max_eq_right (div_nonneg (sub_nonneg.mpr (hint i)) (hb i).le)
  refine ⟨fun i ↦ (hmax i).symm, ?_⟩
  simp_rw [hmax, sub_div, Finset.sum_sub_distrib]
  have hmul : ∑ i : V, lam₀ / b i = lam₀ * ∑ i : V, 1 / b i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ div_eq_mul_one_div lam₀ (b i)
  rw [hmul, div_mul_cancel₀ _ hden_pos.ne']
  ring

/-- When the unconstrained candidate price `(∑ j, k j / b j - ∑ j, a j) / (∑ j, 1 / b j)` is bounded
above by every agent's marginal valuation `k i`, `quadraticEquilibriumPrice a k b` equals that
closed-form expression. -/
theorem quadraticEquilibriumPrice_eq_closedForm {V : Type*} [Fintype V] {a k b : V → ℝ}
    (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i)
    (hint : ∀ i : V, (∑ j : V, k j / b j - ∑ j : V, a j) / (∑ j : V, 1 / b j) ≤ k i) :
    quadraticEquilibriumPrice a k b =
      (∑ i : V, k i / b i - ∑ i : V, a i) / (∑ i : V, 1 / b i) :=
  (((eq_quadraticEquilibrium_iff ha hb).mp (isStaticLoadCE_closedForm ha hb hint)).1).symm

/-- Under the interiority condition `(∑ j, k j / b j - ∑ j, a j) / (∑ j, 1 / b j) ≤ k i` for all
`i`, each agent's equilibrium allocation satisfies
`quadraticEquilibriumAllocation a k b i = (k i - quadraticEquilibriumPrice a k b) / b i`. -/
theorem quadraticEquilibriumAllocation_eq_closedForm {V : Type*} [Fintype V] {a k b : V → ℝ}
    (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i)
    (hint : ∀ i : V, (∑ j : V, k j / b j - ∑ j : V, a j) / (∑ j : V, 1 / b j) ≤ k i)
    (i : V) :
    quadraticEquilibriumAllocation a k b i =
      (k i - quadraticEquilibriumPrice a k b) / b i := by
  obtain ⟨hlam, hx⟩ := (eq_quadraticEquilibrium_iff ha hb).mp (isStaticLoadCE_closedForm ha hb hint)
  have hxi := congr_fun hx i
  rw [← hxi, hlam]

/-! ### Social resilience on `shapingParameterSet` -/

private lemma closedForm_bounds_of_mem_shapingParameterSet {V : Type*} [Fintype V]
    {a k b : V → ℝ} {kMin kMax bMin bMax lamDag : ℝ} (ha : 0 < ∑ i : V, a i)
    (hS : (kMin, kMax, bMin, bMax) ∈ shapingParameterSet (Fintype.card V) (∑ i : V, a i) lamDag)
    (hadm : IsSociallyAdmissible kMin kMax bMin bMax k b) :
    let lam₀ := (∑ i : V, k i / b i - ∑ i : V, a i) / (∑ i : V, 1 / b i)
    (∀ i : V, 0 < b i) ∧ 0 ≤ lam₀ ∧ (∀ i : V, lam₀ ≤ k i) ∧ lam₀ ≤ lamDag := by
  intro lam₀
  have hne : Nonempty V := by by_contra! hemp; simp at ha
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rw [mem_shapingParameterSet_iff] at hS
  rcases hS with ⟨hkMin, _, hbMin, hbMax, hC_le, hk_gap, hdag_gap⟩
  rw [isSociallyAdmissible_iff] at hadm
  have hb_pos (i : V) : 0 < b i := lt_of_lt_of_le hbMin (hadm i).2.1
  have hsum_const (c : ℝ) : (∑ _i : V, c) = n * c := by
    simp [Finset.sum_const, nsmul_eq_mul, n]
  have hinv_lower : n / bMax ≤ ∑ i : V, 1 / b i := by
    calc n / bMax = n * (1 / bMax) := by ring
      _ = ∑ _i : V, (1 / bMax) := (hsum_const _).symm
      _ ≤ ∑ i : V, 1 / b i := Finset.sum_le_sum fun i _ ↦
          one_div_le_one_div_of_le (hb_pos i) (hadm i).2.2
  have hnbMax_pos : 0 < n / bMax := div_pos hn_pos hbMax
  have hden_pos : 0 < ∑ i : V, 1 / b i := lt_of_lt_of_le hnbMax_pos hinv_lower
  have hkb_lower : n * kMin / bMax ≤ ∑ i : V, k i / b i := by
    calc n * kMin / bMax = n * (kMin / bMax) := by ring
      _ = ∑ _i : V, (kMin / bMax) := (hsum_const _).symm
      _ ≤ ∑ i : V, k i / b i := Finset.sum_le_sum fun i _ ↦
          (div_le_div_of_nonneg_left hkMin (hb_pos i) (hadm i).2.2).trans
            (div_le_div_of_nonneg_right (hadm i).1.1 (hb_pos i).le)
  have hkb_upper : ∑ i : V, k i / b i ≤ n * kMax / bMin := by
    calc ∑ i : V, k i / b i
        ≤ ∑ _i : V, (kMax / bMin) := Finset.sum_le_sum fun i _ ↦ by
          have hki_nonneg : 0 ≤ k i := hkMin.trans (hadm i).1.1
          have hkMax_nonneg : 0 ≤ kMax := hki_nonneg.trans (hadm i).1.2
          exact (div_le_div_of_nonneg_right (hadm i).1.2 (hb_pos i).le).trans
            (div_le_div_of_nonneg_left hkMax_nonneg hbMin (hadm i).2.1)
      _ = n * (kMax / bMin) := hsum_const _
      _ = n * kMax / bMin := by ring
  have hnum_nonneg : 0 ≤ ∑ i : V, k i / b i - ∑ i : V, a i := by linarith
  have hnum_upper : ∑ i : V, k i / b i - ∑ i : V, a i ≤ n * kMax / bMin - ∑ i : V, a i := by
    linarith
  have hlam₀_nonneg : 0 ≤ lam₀ := div_nonneg hnum_nonneg hden_pos.le
  have hlam₀_upper : lam₀ ≤ (n * kMax / bMin - ∑ i : V, a i) / (n / bMax) := by
    calc lam₀
        ≤ (n * kMax / bMin - ∑ i : V, a i) / (∑ i : V, 1 / b i) :=
          div_le_div_of_nonneg_right hnum_upper hden_pos.le
      _ ≤ (n * kMax / bMin - ∑ i : V, a i) / (n / bMax) :=
          div_le_div_of_nonneg_left (hnum_nonneg.trans hnum_upper) hnbMax_pos hinv_lower
  have hkMin_bound : (n * kMax / bMin - ∑ i : V, a i) / (n / bMax) ≤ kMin := by
    rw [div_le_iff₀ hnbMax_pos]
    have hmul : kMin * (n / bMax) = n * kMin / bMax := by ring
    linarith
  have hlamDag_bound : (n * kMax / bMin - ∑ i : V, a i) / (n / bMax) ≤ lamDag := by
    rw [div_le_iff₀ hnbMax_pos]
    have hmul : lamDag * (n / bMax) = n * lamDag / bMax := by ring
    linarith
  exact ⟨hb_pos, hlam₀_nonneg,
    fun i ↦ (hlam₀_upper.trans hkMin_bound).trans (hadm i).1.1,
    hlam₀_upper.trans hlamDag_bound⟩

/-- Whenever `(kMin, kMax, bMin, bMax)` belongs to `shapingParameterSet` for `0 < ∑ i, a i` and
`(k, b)` is socially admissible, `quadraticEquilibriumPrice a k b` is given by the interior closed
form `(∑ i, k i / b i - ∑ i, a i) / (∑ i, 1 / b i)`. -/
theorem quadraticEquilibriumPrice_eq_closedForm_of_mem_shapingParameterSet {V : Type*} [Fintype V]
    {a k b : V → ℝ} {kMin kMax bMin bMax lamDag : ℝ} (ha : 0 < ∑ i : V, a i)
    (hS : (kMin, kMax, bMin, bMax) ∈ shapingParameterSet (Fintype.card V) (∑ i : V, a i) lamDag)
    (hadm : IsSociallyAdmissible kMin kMax bMin bMax k b) :
    quadraticEquilibriumPrice a k b =
      (∑ i : V, k i / b i - ∑ i : V, a i) / (∑ i : V, 1 / b i) := by
  obtain ⟨hb, _, hint, _⟩ := closedForm_bounds_of_mem_shapingParameterSet ha hS hadm
  exact quadraticEquilibriumPrice_eq_closedForm ha hb hint

/-- Whenever `(kMin, kMax, bMin, bMax)` belongs to `shapingParameterSet` for `0 < ∑ i, a i` and
`(k, b)` is socially admissible, the equilibrium price satisfies
`0 ≤ quadraticEquilibriumPrice a k b` and `quadraticEquilibriumPrice a k b ≤ lamDag`. -/
theorem quadraticEquilibriumPrice_bounds_of_mem_shapingParameterSet {V : Type*} [Fintype V]
    {a k b : V → ℝ} {kMin kMax bMin bMax lamDag : ℝ} (ha : 0 < ∑ i : V, a i)
    (hS : (kMin, kMax, bMin, bMax) ∈ shapingParameterSet (Fintype.card V) (∑ i : V, a i) lamDag)
    (hadm : IsSociallyAdmissible kMin kMax bMin bMax k b) :
    0 ≤ quadraticEquilibriumPrice a k b ∧ quadraticEquilibriumPrice a k b ≤ lamDag := by
  obtain ⟨hb, hnonneg, hint, hdag⟩ := closedForm_bounds_of_mem_shapingParameterSet ha hS hadm
  rw [quadraticEquilibriumPrice_eq_closedForm ha hb hint]
  exact ⟨hnonneg, hdag⟩

/-- Whenever `(kMin, kMax, bMin, bMax)` belongs to `shapingParameterSet` for `0 < ∑ i, a i` and
`(k, b)` is socially admissible, `(quadraticEquilibriumPrice a k b,
quadraticEquilibriumAllocation a k b)` is a socially resilient equilibrium and every competitive
equilibrium `(lam, x)` satisfies `0 ≤ lam ∧ lam ≤ lamDag`. -/
theorem isSociallyResilientEquilibrium_of_mem_shapingParameterSet {V : Type*} [Fintype V]
    {a k b : V → ℝ} {kMin kMax bMin bMax lamDag : ℝ} (ha : 0 < ∑ i : V, a i)
    (hS : (kMin, kMax, bMin, bMax) ∈ shapingParameterSet (Fintype.card V) (∑ i : V, a i) lamDag)
    (hadm : IsSociallyAdmissible kMin kMax bMin bMax k b) :
    IsSociallyResilientEquilibrium (quadraticUtility k b) a lamDag
        (quadraticEquilibriumPrice a k b) (quadraticEquilibriumAllocation a k b) ∧
      ∀ lam : ℝ, ∀ x : V → ℝ,
        IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a lam x →
          0 ≤ lam ∧ lam ≤ lamDag := by
  obtain ⟨hb, hnonneg, hint, hdag⟩ := closedForm_bounds_of_mem_shapingParameterSet ha hS hadm
  have hprice : quadraticEquilibriumPrice a k b =
      (∑ i : V, k i / b i - ∑ i : V, a i) / (∑ i : V, 1 / b i) :=
    quadraticEquilibriumPrice_eq_closedForm ha hb hint
  have hbounds :
      0 ≤ quadraticEquilibriumPrice a k b ∧ quadraticEquilibriumPrice a k b ≤ lamDag := by
    rw [hprice]; exact ⟨hnonneg, hdag⟩
  refine ⟨⟨isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium ha hb, hbounds.2⟩, ?_⟩
  intro lam x hce
  obtain ⟨rfl, _⟩ := (eq_quadraticEquilibrium_iff ha hb).mp hce
  exact hbounds

/-! ### Monotonicity in marginal valuations and aggregate supply -/

/-- Under `0 < ∑ i, a i` and `∀ i, 0 < b i`, `quadraticEquilibriumPrice a k b` is monotone
increasing with respect to the pointwise order `∀ i, k i ≤ k' i`. -/
theorem quadraticEquilibriumPrice_mono {V : Type*} [Fintype V] {a k k' b : V → ℝ}
    (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i) (hkk' : ∀ i : V, k i ≤ k' i) :
    quadraticEquilibriumPrice a k b ≤ quadraticEquilibriumPrice a k' b := by
  set lam := quadraticEquilibriumPrice a k b
  set lam' := quadraticEquilibriumPrice a k' b
  have hce := ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
    (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium (k := k) ha hb)).2
  have hce' := ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
    (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium (k := k') ha hb)).2
  by_contra! hlt
  have hpos_lam : 0 < ∑ i : V, max 0 ((k i - lam) / b i) := by linarith
  have hpos_lam' : 0 < ∑ i : V, max 0 ((k i - lam') / b i) :=
    lt_of_lt_of_le hpos_lam (sum_quadraticDemand_anti hb hlt.le)
  have hstrict : ∑ i : V, max 0 ((k i - lam) / b i) < ∑ i : V, max 0 ((k i - lam') / b i) :=
    sum_quadraticDemand_lt_of_pos hb hlt hpos_lam'
  have hmono_k : ∑ i : V, max 0 ((k i - lam') / b i) ≤ ∑ i : V, max 0 ((k' i - lam') / b i) :=
    Finset.sum_le_sum fun i _ ↦ max_le_max_left 0
      (div_le_div_of_nonneg_right (by linarith [hkk' i]) (hb i).le)
  linarith

/-- Under `0 < ∑ i, a i` and `∀ i, 0 < b i`, strict pointwise increase `∀ i, k₁ i < k₂ i` strictly
increases `quadraticEquilibriumPrice`. -/
theorem quadraticEquilibriumPrice_lt_of_forall_lt {V : Type*} [Fintype V] {a k₁ k₂ b : V → ℝ}
    (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i) (hk : ∀ i : V, k₁ i < k₂ i) :
    quadraticEquilibriumPrice a k₁ b < quadraticEquilibriumPrice a k₂ b := by
  set lam₁ := quadraticEquilibriumPrice a k₁ b
  set lam₂ := quadraticEquilibriumPrice a k₂ b
  have hce₁ := ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
    (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium (k := k₁) ha hb)).2
  have hce₂ := ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
    (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium (k := k₂) ha hb)).2
  by_contra! hle
  have hex : ∃ i₀ : V, 0 < max 0 ((k₁ i₀ - lam₁) / b i₀) := by
    by_contra! hnp
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hnp i]
  obtain ⟨i₀, hi₀⟩ := hex
  have hdiv₁ : 0 < (k₁ i₀ - lam₁) / b i₀ := by
    by_contra! hnp
    rw [max_eq_left hnp] at hi₀
    exact lt_irrefl 0 hi₀
  have hdiv₂ : (k₁ i₀ - lam₁) / b i₀ < (k₂ i₀ - lam₂) / b i₀ :=
    div_lt_div_of_pos_right (by linarith [hk i₀]) (hb i₀)
  have hlt_sum : ∑ i : V, max 0 ((k₁ i - lam₁) / b i) < ∑ i : V, max 0 ((k₂ i - lam₂) / b i) := by
    refine Finset.sum_lt_sum (fun i _ ↦ max_le_max_left 0
        (div_le_div_of_nonneg_right (by linarith [hk i]) (hb i).le))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [max_eq_right hdiv₁.le, max_eq_right (hdiv₁.trans hdiv₂).le]
    exact hdiv₂
  linarith

/-- On `shapingParameterSet` with `0 < ∑ i, a i`, `quadraticEquilibriumPrice a k b ≤
quadraticEquilibriumPrice a k' b` holds across socially admissible valuations `k` and `k'`
satisfying `∀ i, k i ≤ k' i` via the interior closed-form price formula. -/
theorem quadraticEquilibriumPrice_mono_of_mem_shapingParameterSet {V : Type*} [Fintype V]
    {a k k' b : V → ℝ} {kMin kMax bMin bMax lamDag : ℝ} (ha : 0 < ∑ i : V, a i)
    (hS : (kMin, kMax, bMin, bMax) ∈ shapingParameterSet (Fintype.card V) (∑ i : V, a i) lamDag)
    (hadm : IsSociallyAdmissible kMin kMax bMin bMax k b)
    (hadm' : IsSociallyAdmissible kMin kMax bMin bMax k' b) (hkk' : ∀ i : V, k i ≤ k' i) :
    quadraticEquilibriumPrice a k b ≤ quadraticEquilibriumPrice a k' b := by
  rw [quadraticEquilibriumPrice_eq_closedForm_of_mem_shapingParameterSet ha hS hadm,
    quadraticEquilibriumPrice_eq_closedForm_of_mem_shapingParameterSet ha hS hadm']
  have hb (i : V) : 0 < b i := lt_of_lt_of_le hS.2.2.1 (hadm i).2.1
  have hden : 0 ≤ ∑ i : V, 1 / b i := Finset.sum_nonneg fun i _ ↦ (one_div_pos.mpr (hb i)).le
  refine div_le_div_of_nonneg_right ?_ hden
  have hsum : ∑ i : V, k i / b i ≤ ∑ i : V, k' i / b i :=
    Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hkk' i) (hb i).le
  linarith

/-- Under `0 < ∑ i, a₁ i`, `∑ i, a₁ i ≤ ∑ i, a₂ i`, and `∀ i, 0 < b i`, increasing aggregate
resource supply decreases or preserves the competitive equilibrium price:
`quadraticEquilibriumPrice a₂ k b ≤ quadraticEquilibriumPrice a₁ k b`. -/
theorem quadraticEquilibriumPrice_anti_supply {V : Type*} [Fintype V] {a₁ a₂ k b : V → ℝ}
    (ha₁ : 0 < ∑ i : V, a₁ i) (ha₁₂ : ∑ i : V, a₁ i ≤ ∑ i : V, a₂ i)
    (hb : ∀ i : V, 0 < b i) :
    quadraticEquilibriumPrice a₂ k b ≤ quadraticEquilibriumPrice a₁ k b := by
  have ha₂ : 0 < ∑ i : V, a₂ i := lt_of_lt_of_le ha₁ ha₁₂
  set lam₁ := quadraticEquilibriumPrice a₁ k b
  set lam₂ := quadraticEquilibriumPrice a₂ k b
  have hce₁ := ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
    (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium (a := a₁) (k := k) ha₁ hb)).2
  have hce₂ := ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
    (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium (a := a₂) (k := k) ha₂ hb)).2
  by_contra! hlt
  have hpos : 0 < ∑ i : V, max 0 ((k i - lam₁) / b i) := by linarith
  have hstrict := sum_quadraticDemand_lt_of_pos hb hlt hpos
  linarith

/-! ### Quadratic MAS-SALTD price characterization and supply antitonicity -/

/-- Under `0 < ∑ i, a i` and `∀ i, 0 < b i`, every static load-and-trading (MAS-SALTD) competitive
equilibrium price for `quadraticUtility k b` equals `max 0 (quadraticEquilibriumPrice a k b)`. -/
theorem price_eq_max_zero_of_staticTradeCompetitiveEquilibrium_quadratic {V : Type*} [Fintype V]
    {a k b x e : V → ℝ} {lam : ℝ} (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i)
    (hce : IsStaticTradeCompetitiveEquilibrium (quadraticUtility k b) a lam x e) :
    lam = max 0 (quadraticEquilibriumPrice a k b) := by
  have hne : Nonempty V := by by_contra! hemp; simp at ha
  have hlam_nonneg : 0 ≤ lam := nonneg_price_of_staticTradeCompetitiveEquilibrium hce
  have hce_iff := isStaticTradeCompetitiveEquilibrium_iff.mp hce
  rcases eq_or_lt_of_le hlam_nonneg with rfl | hlam_pos
  · have hx (i : V) : x i = max 0 ((k i - 0) / b i) := by
      refine (quadraticAgentPayoff_opt_iff (a := a i) (hb i)).mp ⟨(hce_iff.1 i).1, fun xi hxi ↦ ?_⟩
      have hopt := (hce_iff.1 i).2.2 xi (a i - xi) hxi (by linarith)
      simp only [staticTradePayoff_apply, quadraticUtility_apply, zero_mul, add_zero] at hopt ⊢
      exact hopt
    have hsum_le : ∑ i : V, max 0 ((k i - 0) / b i) ≤ ∑ i : V, a i := by
      have hfeas := sum_le_of_trade_feasible (fun i ↦ (hce_iff.1 i).2.1) hce_iff.2
      simpa only [hx] using hfeas
    set lam_sald := quadraticEquilibriumPrice a k b
    have hsald_sum := ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
      (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium (a := a) (k := k) ha hb)).2
    have hsald_nonpos : lam_sald ≤ 0 := by
      by_contra! hsald_pos
      have hpos_zero : 0 < ∑ i : V, max 0 ((k i - 0) / b i) :=
        lt_of_lt_of_le (by linarith) (sum_quadraticDemand_anti hb hsald_pos.le)
      have hstrict := sum_quadraticDemand_lt_of_pos hb hsald_pos hpos_zero
      linarith
    exact (max_eq_left hsald_nonpos).symm
  · have he_eq : e = fun i ↦ a i - x i := funext fun i ↦ by
      have hopt := (hce_iff.1 i).2.2 (x i) (a i - x i) (hce_iff.1 i).1 (by linarith)
      simp only [staticTradePayoff_apply] at hopt
      have hle : x i + e i ≤ a i := (hce_iff.1 i).2.1
      nlinarith
    rw [he_eq] at hce
    have hload := isStaticLoadCompetitiveEquilibrium_of_trade_sub hce
    have hlam_eq : lam = quadraticEquilibriumPrice a k b :=
      ((eq_quadraticEquilibrium_iff ha hb).mp hload).1
    rw [← hlam_eq]
    exact (max_eq_right hlam_pos.le).symm

/-- Under `0 < ∑ i, a i` and `∀ i, 0 < b i`, there exists a static load-and-trading (MAS-SALTD)
competitive equilibrium `(max 0 (quadraticEquilibriumPrice a k b), x, e)` for
`quadraticUtility k b` and `a`. -/
theorem exists_staticTradeCompetitiveEquilibrium_quadratic_max_price {V : Type*} [Fintype V]
    {a k b : V → ℝ} (ha : 0 < ∑ i : V, a i) (hb : ∀ i : V, 0 < b i) :
    ∃ x e : V → ℝ, IsStaticTradeCompetitiveEquilibrium (quadraticUtility k b) a
      (max 0 (quadraticEquilibriumPrice a k b)) x e := by
  set lam_sald := quadraticEquilibriumPrice a k b
  rcases le_or_gt 0 lam_sald with hnonneg | hneg
  · rw [max_eq_right hnonneg]
    exact ⟨quadraticEquilibriumAllocation a k b,
      fun i ↦ a i - quadraticEquilibriumAllocation a k b i,
      isStaticTradeCompetitiveEquilibrium_sub_of_load hnonneg
        (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium ha hb)⟩
  · rw [max_eq_left hneg.le]
    have hne : Nonempty V := by by_contra! hemp; simp at ha
    let x : V → ℝ := fun i ↦ max 0 ((k i - 0) / b i)
    have hsald_sum := ((isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb).mp
      (isStaticLoadCompetitiveEquilibrium_quadraticEquilibrium (a := a) (k := k) ha hb)).2
    have hx_sum : ∑ i : V, x i ≤ ∑ i : V, a i := by
      calc ∑ i : V, x i
          ≤ ∑ i : V, max 0 ((k i - lam_sald) / b i) := sum_quadraticDemand_anti hb hneg.le
        _ = ∑ i : V, a i := hsald_sum
    obtain ⟨e, he_le, he_sum⟩ := exists_balancedTrade_of_sum_le hx_sum
    refine ⟨x, e, isStaticTradeCompetitiveEquilibrium_iff.mpr ⟨fun i ↦ ?_, he_sum⟩⟩
    have hopt := (quadraticAgentPayoff_opt_iff (a := a i) (lam := 0) (hb i)).mpr (rfl : x i = _)
    refine ⟨hopt.1, he_le i, fun xi _ hxi _ ↦ ?_⟩
    have hi := hopt.2 xi hxi
    simp only [staticTradePayoff_apply, quadraticUtility_apply, zero_mul, add_zero] at hi ⊢
    exact hi

/-- Under `0 < ∑ i, a₁ i`, `∑ i, a₁ i ≤ ∑ i, a₂ i`, and `∀ i, 0 < b i`, the MAS-SALTD quadratic
competitive equilibrium price `max 0 (quadraticEquilibriumPrice a k b)` is antitone in aggregate
resource supply. -/
theorem max_zero_quadraticEquilibriumPrice_anti_supply {V : Type*} [Fintype V]
    {a₁ a₂ k b : V → ℝ} (ha₁ : 0 < ∑ i : V, a₁ i) (ha₁₂ : ∑ i : V, a₁ i ≤ ∑ i : V, a₂ i)
    (hb : ∀ i : V, 0 < b i) :
    max 0 (quadraticEquilibriumPrice a₂ k b) ≤ max 0 (quadraticEquilibriumPrice a₁ k b) :=
  max_le_max_left 0 (quadraticEquilibriumPrice_anti_supply ha₁ ha₁₂ hb)

end Papers.arxiv_2103_12911

end
