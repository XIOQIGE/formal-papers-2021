module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Müller, Yurii Nesterov, and Vladimir Shikhman, "Dynamic pricing under nested logit demand",
arXiv:2101.04486 (arXiv:2101.04486v1), https://arxiv.org/abs/2101.04486.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2101_04486.SurplusAndSmoothness

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Market Model, Total Expected Revenue, and Equilibrium Prices

Formalization of Section 3 of Müller–Nesterov–Shikhman (`arXiv:2101.04486v1`):
representative consumer types with nested logit demand $x_j(p) = -\nabla E_j(p)$, suppliers
with closed convex capacity sets $\mathcal{Y}_k$ and strongly convex quantity adjustment costs
$c_k(y_k) = \hat c_k(y_k) + \Gamma_k \|y_k - \hat y_k\|_2^2$, profit conjugates $\pi_k(p)$ with
unique optimal supply gradients $y_k(p) = \nabla \pi_k(p)$, the total expected revenue function
$TER(p)$, bounded sublevel sets under the productivity condition, variational characterization of
equilibrium prices as minimizers of $TER$ over $\mathbb{R}^n_+$, and strong smoothness of $TER$
with modulus $\sum_j \mathcal{N}_j / \beta_j + \sum_k 1 / \Gamma_k$.

## Main declarations

* `Papers.«arxiv-2101.04486».nonnegOrthant`, `Papers.«arxiv-2101.04486».projNonnegOrthant`,
  `Papers.«arxiv-2101.04486».isConvexProj_nonnegOrthant`: nonnegative price orthant
  $\mathbb{R}^n_+$ (via `ProperCone.nonnegOrthant`) and its coordinatewise Euclidean metric
  projection $[p]_+$.
* `Papers.«arxiv-2101.04486».ConsumerType`, `Papers.«arxiv-2101.04486».Supplier`: representative
  consumer type (surplus $E_j(p)$, demand $x_j(p) = -\nabla E_j(p)$) and supplier specification
  (closed convex capacity $\mathcal{Y}_k$, quadratic adjustment cost $c_k(y)$, profit $\pi_k(p)$
  characterized via `Supplier.fenchelConjugate_totalCost_eq_profit`, and unique optimal supply
  $y_k(p) = \nabla \pi_k(p)$).
* `Papers.«arxiv-2101.04486».PricingMarket`, `Papers.«arxiv-2101.04486».PricingMarket.ter`,
  `Papers.«arxiv-2101.04486».PricingMarket.terGrad`: multi-type consumer and multi-supplier market
  model, total expected revenue $TER(p)$, and net excess supply gradient $\nabla TER(p)$.
* `Papers.«arxiv-2101.04486».PricingMarket.IsEquilibriumPrice`: market-clearing complementarity
  characterization of equilibrium prices.
* `Papers.«arxiv-2101.04486».PricingMarket.ProductivityCondition`: strict productivity slack
  $\sum_k \bar y_k > \sum_j \mathcal{N}_j \bar q_j$.
* `Papers.«arxiv-2101.04486».PricingMarket.ter_linear_lower_bound`,
  `Papers.«arxiv-2101.04486».PricingMarket.isBounded_sublevel_ter`,
  `Papers.«arxiv-2101.04486».PricingMarket.isCompact_sublevel_ter`: linear coercivity and
  bounded/compact nonnegative sublevel sets of $TER$.
* `Papers.«arxiv-2101.04486».PricingMarket.exists_minimizer_ter`,
  `Papers.«arxiv-2101.04486».PricingMarket.isMinOn_ter_iff_isEquilibriumPrice`: solvability of
  $\min_{p \ge 0} TER(p)$ and equivalence of minimizers with equilibrium prices.
* `Papers.«arxiv-2101.04486».PricingMarket.smoothnessModulus`,
  `Papers.«arxiv-2101.04486».PricingMarket.hasLipschitzGrad_ter`,
  `Papers.«arxiv-2101.04486».PricingMarket.isSmoothWrt_ter`: strong smoothness of $TER$ with
  parameter $\sum_j \mathcal{N}_j / \beta_j + \sum_k 1 / \Gamma_k$ with respect to $\|\cdot\|_2$.
* `Papers.«arxiv-2101.04486».canonicalPricingMarket`,
  `Papers.«arxiv-2101.04486».canonicalPricingMarket_properties`: concrete non-degenerate 3-product,
  2-consumer-type, 2-supplier market satisfying the productivity condition.

## Source correspondence

From `main.tex` (`arXiv:2101.04486v1`), Section 3:

* Section 3.1 (Eq. (2.2)): `ConsumerType`, `ConsumerType.surplus`,
  `ConsumerType.demand`, `ConsumerType.hasGradientAt_surplus`.
* Section 3.2 (Eq. (3.1)): `Supplier`, `Supplier.totalCost`, `Supplier.supply`,
  `Supplier.profit`, `Supplier.fenchelConjugate_totalCost_eq_profit`,
  `Supplier.hasGradientAt_profit`, `Supplier.hasLipschitzGrad_profit`.
* Definition 3.2: `PricingMarket.IsEquilibriumPrice`.
* Definition 3.3: `PricingMarket.ter`.
* Assumption 3.4: `PricingMarket.ProductivityCondition`.
* Lemma 3.5: `PricingMarket.ter_linear_lower_bound`,
  `PricingMarket.isBounded_sublevel_ter`, `PricingMarket.isCompact_sublevel_ter`.
* Theorem 3.6 (Eq. (3.3), Eq. (3.4)):
  `PricingMarket.hasGradientAt_ter`, `PricingMarket.exists_minimizer_ter`,
  `PricingMarket.isMinOn_ter_iff_isEquilibriumPrice`.
* Theorem 3.7: `PricingMarket.smoothnessModulus`,
  `PricingMarket.hasLipschitzGrad_ter`, `PricingMarket.isSmoothWrt_ter`.

## Source notes

None in Section 3 statements (`Supplier.strongConvexOn_two_mul_totalCost` and
`Supplier.norm_supply_sub_le` establish the sharper $2\Gamma_k$-strong convexity and
$(2\Gamma_k)^{-1}$-Lipschitz supply bound under the $\beta / 2$ strong-convexity normalization,
which implies the paper's $\Gamma_k$-strong convexity and $\Gamma_k^{-1}$-smoothness bound).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_04486

open Finset Filter Real Set TauCeti
open scoped BigOperators RealInnerProductSpace

/-- The nonnegative price orthant $\mathbb{R}^n_+ \subset \mathbb{R}^n$. -/
abbrev nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {p | ∀ i : Fin n, 0 ≤ p i} :=
  ProperCone.nonnegOrthant_def (Fin n)

/-- Membership characterization for `nonnegOrthant`. -/
@[grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ p i :=
  ProperCone.mem_nonnegOrthant_iff

/-- `nonnegOrthant n` is nonempty (`0 ∈ nonnegOrthant n`). -/
theorem zero_mem_nonnegOrthant (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegOrthant n :=
  (ProperCone.nonnegOrthant (Fin n)).zero_mem

/-- `nonnegOrthant n` is convex. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) :=
  (ProperCone.nonnegOrthant (Fin n)).convex

/-- `nonnegOrthant n` is closed. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) :=
  (ProperCone.nonnegOrthant (Fin n)).isClosed

/-- Coordinatewise Euclidean projection `p ↦ [p]_+` onto `nonnegOrthant n`. -/
abbrev projNonnegOrthant {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (ProperCone.nonnegOrthant (Fin n)).proj p

/-- Coordinate evaluation of `projNonnegOrthant`. -/
@[grind =]
theorem projNonnegOrthant_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projNonnegOrthant p i = max (p i) 0 :=
  ProperCone.nonnegOrthant_proj_apply p i

/-- `projNonnegOrthant` is a `TauCeti.IsConvexProj` onto `nonnegOrthant n`. -/
theorem isConvexProj_nonnegOrthant (n : ℕ) :
    IsConvexProj (nonnegOrthant n) (projNonnegOrthant (n := n)) :=
  fun z ↦ ⟨(ProperCone.nonnegOrthant (Fin n)).proj_mem z,
    fun _ hy ↦ ProperCone.inner_sub_proj_le_zero hy⟩

/-- A representative consumer type $j$ with population mass $\mathcal{N}_j > 0$, deterministic
observable product valuation vector $a_j \in \mathbb{R}^n$, and nested logit error structure
`model`. -/
structure ConsumerType (n : ℕ) where
  /-- Number of nests $L_j$ for this consumer type. -/
  numNests : ℕ
  /-- Positivity $0 < L_j$ (every product belongs to some nest). -/
  numNests_pos : 0 < numNests
  /-- Nested logit model specification over the $n$ products. -/
  model : NestedLogitModel n numNests
  /-- Observable deterministic baseline utility vector $a_j \in \mathbb{R}^n$. -/
  baseUtility : EuclideanSpace ℝ (Fin n)
  /-- Population weight / number of consumers $\mathcal{N}_j > 0$. -/
  population : ℝ
  /-- Strict positivity of consumer population weight $\mathcal{N}_j > 0$. -/
  population_pos : 0 < population

namespace ConsumerType

variable {n : ℕ} (C : ConsumerType n)

instance : NeZero C.numNests := ⟨C.numNests_pos.ne'⟩

/-- Consumer surplus $E_j(p) = E(a_j - p)$ at price vector $p \in \mathbb{R}^n$. -/
def surplus (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  C.model.surplus (C.baseUtility - p)

/-- Definitional unfolding of `ConsumerType.surplus`. -/
theorem surplus_def (p : EuclideanSpace ℝ (Fin n)) :
    C.surplus p = C.model.surplus (C.baseUtility - p) := rfl

/-- Expected demand vector $x_j(p) = -\nabla E_j(p) = \mathbb{P}(a_j - p) \in \triangle$. -/
def demand (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  C.model.choiceProb (C.baseUtility - p)

/-- Definitional unfolding of `ConsumerType.demand`. -/
theorem demand_def (p : EuclideanSpace ℝ (Fin n)) :
    C.demand p = C.model.choiceProb (C.baseUtility - p) := rfl

/-- Every consumer demand vector lies in the probability simplex $\triangle$. -/
theorem demand_mem_probSimplex (p : EuclideanSpace ℝ (Fin n)) : C.demand p ∈ probSimplex n :=
  C.model.choiceProb_mem_probSimplex (C.baseUtility - p)

/-- Fréchet gradient of `C.surplus` at `p` is `-C.demand p` (hence $x_j(p) = -\nabla E_j(p)$). -/
theorem hasGradientAt_surplus (p : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt C.surplus (-C.demand p) p := by
  have h1 := C.model.hasGradientAt_surplus (C.baseUtility - p)
  have haff : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ C.baseUtility - q)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) p := by
    have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ C.baseUtility - q)
        (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) p :=
      (hasFDerivAt_const C.baseUtility p).sub (hasFDerivAt_id p)
    simpa only [zero_sub] using h0
  have hcomp := h1.hasFDerivAt.comp p haff
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, demand_def]

/-- `C.surplus` is convex on `Set.univ`. -/
theorem convexOn_surplus : ConvexOn ℝ Set.univ C.surplus := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hcomb : C.baseUtility - (a • p + b • q) =
      a • (C.baseUtility - p) + b • (C.baseUtility - q) := by
    calc
      C.baseUtility - (a • p + b • q) = (a + b) • C.baseUtility - (a • p + b • q) := by
        rw [hab, one_smul]
      _ = a • (C.baseUtility - p) + b • (C.baseUtility - q) := by module
  change C.model.surplus (C.baseUtility - (a • p + b • q)) ≤
    a • C.model.surplus (C.baseUtility - p) + b • C.model.surplus (C.baseUtility - q)
  rw [hcomb]
  exact C.model.convexOn_surplus.2 (mem_univ _) (mem_univ _) ha hb hab

/-- `C.surplus` has `(1 / C.model.beta)`-Lipschitz gradient `-C.demand`. -/
theorem hasLipschitzGrad_surplus :
    HasLipschitzGrad (1 / C.model.beta) C.surplus (fun p ↦ -C.demand p) := by
  refine ⟨div_nonneg zero_le_one C.model.beta_pos.le,
    fun p ↦ (C.hasGradientAt_surplus p).hasFDerivAt, fun p q ↦ ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  have hsm := C.model.norm_gradient_surplus_sub_le (C.baseUtility - q) (C.baseUtility - p)
  rw [C.model.gradient_surplus, C.model.gradient_surplus] at hsm
  have hdiff : (C.baseUtility - q) - (C.baseUtility - p) = p - q := by abel
  rw [hdiff, norm_sub_rev] at hsm
  simpa [demand_def] using hsm

end ConsumerType

/-- A supplier $k$ with nonempty closed convex capacity constraint $\mathcal{Y}_k \subset
\mathbb{R}^n$, convex baseline cost $\hat c_k : \mathbb{R}^n \to \mathbb{R}$, natural production
target $\hat y_k \in \mathbb{R}^n$, and quadratic quantity adjustment cost parameter
$\Gamma_k > 0$. -/
structure Supplier (n : ℕ) where
  /-- Feasible supply set $\mathcal{Y}_k \subset \mathbb{R}^n$. -/
  capacity : Set (EuclideanSpace ℝ (Fin n))
  /-- Nonemptiness of $\mathcal{Y}_k$. -/
  capacity_nonempty : capacity.Nonempty
  /-- Closedness of $\mathcal{Y}_k$. -/
  capacity_closed : IsClosed capacity
  /-- Convexity of $\mathcal{Y}_k$. -/
  capacity_convex : Convex ℝ capacity
  /-- Baseline production cost $\hat c_k : \mathbb{R}^n \to \mathbb{R}$. -/
  baseCost : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Convexity of $\hat c_k$ on $\mathbb{R}^n$. -/
  baseCost_convex : ConvexOn ℝ Set.univ baseCost
  /-- Natural supply level $\hat y_k \in \mathbb{R}^n$. -/
  naturalSupply : EuclideanSpace ℝ (Fin n)
  /-- Quantity adjustment cost weight $\Gamma_k > 0$. -/
  adjParam : ℝ
  /-- Strict positivity $\Gamma_k > 0$. -/
  adjParam_pos : 0 < adjParam

namespace Supplier

variable {n : ℕ} (S : Supplier n)

/-- Total cost function $c_k(y) = \hat c_k(y) + \Gamma_k \|y - \hat y_k\|_2^2$. -/
def totalCost (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  S.baseCost y + S.adjParam * ‖y - S.naturalSupply‖ ^ 2

/-- Definitional unfolding of `Supplier.totalCost`. -/
theorem totalCost_def (y : EuclideanSpace ℝ (Fin n)) :
    S.totalCost y = S.baseCost y + S.adjParam * ‖y - S.naturalSupply‖ ^ 2 := rfl

/-- `S.totalCost` is $(2 \Gamma_k)$-strongly convex on `Set.univ` (hence also $\Gamma_k$-strongly
convex on `Set.univ`). -/
theorem strongConvexOn_two_mul_totalCost :
    StrongConvexOn Set.univ (2 * S.adjParam) S.totalCost := by
  have hq : StrongConvexOn Set.univ (2 * S.adjParam)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ S.adjParam * ‖y - S.naturalSupply‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        S.adjParam * ‖y - S.naturalSupply‖ ^ 2 - (2 * S.adjParam) / 2 * ‖y‖ ^ 2) =
        fun y ↦ S.adjParam * (-2 * ⟪y, S.naturalSupply⟫ + ‖S.naturalSupply‖ ^ 2) := by
      ext y
      rw [norm_sub_sq_real]
      ring
    rw [heq]
    have hconv_lin : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦
        S.adjParam * (-2 * ⟪y, S.naturalSupply⟫)) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
      linarith
    have hadd := hconv_lin.add (convexOn_const (S.adjParam * ‖S.naturalSupply‖ ^ 2) convex_univ)
    convert hadd using 1
    ext y; simp; ring
  have hbase : StrongConvexOn Set.univ 0 S.baseCost := strongConvexOn_zero.mpr S.baseCost_convex
  have hsum := hbase.add hq
  have heq : S.totalCost = S.baseCost + fun y ↦ S.adjParam * ‖y - S.naturalSupply‖ ^ 2 := rfl
  have hmod : (fun r : ℝ ↦ (0 : ℝ) / 2 * r ^ 2) + (fun r : ℝ ↦ 2 * S.adjParam / 2 * r ^ 2) =
      fun r : ℝ ↦ (2 * S.adjParam) / 2 * r ^ 2 := by
    ext r; simp
  rw [heq]
  change UniformConvexOn Set.univ (fun r : ℝ ↦ (2 * S.adjParam) / 2 * r ^ 2) _
  rwa [← hmod]

/-- `S.totalCost` is $\Gamma_k$-strongly convex on `Set.univ`. -/
theorem strongConvexOn_totalCost : StrongConvexOn Set.univ S.adjParam S.totalCost :=
  S.strongConvexOn_two_mul_totalCost.mono (by linarith [S.adjParam_pos])

/-- `S.totalCost` is continuous on `Set.univ`. -/
theorem continuous_totalCost : Continuous S.totalCost := by
  have hbase : Continuous S.baseCost :=
    continuousOn_univ.mp (S.baseCost_convex.continuousOn isOpen_univ)
  exact hbase.add
    (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))

/-- Existence and uniqueness of the optimal supply vector $y_k(p) = \arg\max_{y \in \mathcal{Y}_k}
(\langle p, y \rangle - c_k(y))$ for every price vector $p \in \mathbb{R}^n$. -/
theorem existsUnique_optimalSupply (p : EuclideanSpace ℝ (Fin n)) :
    ∃! yStar ∈ S.capacity, ∀ y ∈ S.capacity,
      ⟪p, y⟫ - S.totalCost y ≤ ⟪p, yStar⟫ - S.totalCost yStar := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ S.totalCost y - ⟪p, y⟫
  have hφ_sc : StrongConvexOn Set.univ (2 * S.adjParam) φ := by
    rw [strongConvexOn_iff_convex]
    have hsc := S.strongConvexOn_two_mul_totalCost
    rw [strongConvexOn_iff_convex] at hsc
    have hlin : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ -⟪p, y⟫) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
      linarith
    have hsum := hsc.add hlin
    convert hsum using 2 with y
    simp only [Pi.add_apply, φ]
    ring
  have hφ_cont : Continuous φ :=
    S.continuous_totalCost.sub (continuous_const.inner continuous_id)
  obtain ⟨y₀, hy₀⟩ := S.capacity_nonempty
  -- On `{y ∈ S.capacity | φ y ≤ φ y₀}`, strong convexity gives a closed ball bound!
  have hm : 0 < 2 * S.adjParam := mul_pos two_pos S.adjParam_pos
  -- Choose `g` supporting hyperplane of `φ` at `0`: since `S.totalCost` is convex continuous,
  -- `φ` is bounded below by an affine function `y ↦ c + ⟪v, y⟫` (`ConvexOn` + finite dim? No,
  -- even simpler: we don't even need subgradient! From `StrongConvexOn`:
  -- for any `y`, `(1/2) φ(y) + (1/2) φ(y₀) - φ((y + y₀)/2) ≥ (2Γ/8) ‖y - y₀‖^2`,
  -- Wait: if `φ((y+y₀)/2)` is bounded below? Let's use `Subdifferential` / Hahn-Banach!)
  -- Actually `TauCeti.nonempty_subdifferential_univ` or `exists_affine_le_of_lt` gives an affine
  -- minorant `φ(y) ≥ ℓ y + c` on `univ`, and then `2Γ`-strong convexity of `φ` gives
  -- `φ(y) ≥ ...` wait: `(1/2) φ(y) + (1/2) φ(y₀) ≥ φ((y+y₀)/2) + (Γ/4) ‖y - y₀‖^2` directly
  -- proves coercivity once we have a linear lower bound `φ(z) ≥ c₀ - C₀ ‖z‖`!
  -- And `S.baseCost` is `ConvexOn ℝ univ S.baseCost`, so by `TauCeti.exists_affine_le_of_lt` on
  -- `(fun y ↦ (S.baseCost y : EReal))` at `0` with `t = S.baseCost 0 - 1`, we get `ℓ : E →L[ℝ] ℝ`
  -- and `c : ℝ` with `∀ y, ℓ y + c ≤ S.baseCost y`!
  -- Then `φ y = S.baseCost y + Γ ‖y - yHat‖^2 - ⟪p, y⟫ ≥ Γ ‖y - yHat‖^2 - (‖ℓ‖ + ‖p‖) ‖y‖ + c`!
  have hbase_cont : Continuous S.baseCost :=
    continuousOn_univ.mp (S.baseCost_convex.continuousOn isOpen_univ)
  obtain ⟨ℓ, c, hℓ_le, _⟩ := TauCeti.exists_affine_le_of_lt
    (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (S.baseCost y : EReal))
    (fun ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
      have hc := S.baseCost_convex.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      change S.baseCost (a • x₁ + b • x₂) ≤ a * S.baseCost x₁ + b * S.baseCost x₂ at hc
      change S.baseCost (a • x₁ + b • x₂) ≤ a * r₁ + b * r₂
      nlinarith)
    (continuous_coe_real_ereal.comp hbase_cont).lowerSemicontinuous
    (fun _ ↦ EReal.coe_ne_bot _) (x₀ := 0) (t := S.baseCost 0 - 1)
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ zero_lt_one))
  let K : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ S.capacity | φ y ≤ φ y₀}
  have hK_ne : K.Nonempty := ⟨y₀, hy₀, le_rfl⟩
  have hK_closed : IsClosed K := S.capacity_closed.inter (isClosed_le hφ_cont continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    let B : ℝ := ‖ℓ‖ + ‖p‖ + 2 * S.adjParam * ‖S.naturalSupply‖
    let C₀ : ℝ := c + S.adjParam * ‖S.naturalSupply‖ ^ 2 - φ y₀
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max 1 ((B + |C₀| + 1) / S.adjParam), fun y ⟨_, hyφ⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have haff : ℓ y + c ≤ S.baseCost y := EReal.coe_le_coe_iff.mp (hℓ_le y)
    have hnorm_ℓ : -‖ℓ‖ * ‖y‖ ≤ ℓ y := by
      have h := ℓ.le_opNorm y
      rw [Real.norm_eq_abs] at h
      linarith [neg_le_abs (ℓ y), abs_le.mp h]
    have hnorm_p : ⟪p, y⟫ ≤ ‖p‖ * ‖y‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm p y)
    have hsq : (‖y‖ - ‖S.naturalSupply‖) ^ 2 ≤ ‖y - S.naturalSupply‖ ^ 2 := by
      have h1 : ‖y‖ - ‖S.naturalSupply‖ ≤ ‖y - S.naturalSupply‖ :=
        norm_sub_norm_le y S.naturalSupply
      have h2 : -(‖y‖ - ‖S.naturalSupply‖) ≤ ‖y - S.naturalSupply‖ := by
        rw [neg_sub, norm_sub_rev]
        exact norm_sub_norm_le S.naturalSupply y
      have habs : |‖y‖ - ‖S.naturalSupply‖| ≤ ‖y - S.naturalSupply‖ := abs_le.mpr ⟨by linarith, h1⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hquad : S.adjParam * ‖y‖ ^ 2 - B * ‖y‖ + C₀ ≤ 0 := by
      have hφ_lb : S.adjParam * (‖y‖ - ‖S.naturalSupply‖) ^ 2 - ‖ℓ‖ * ‖y‖ + c - ‖p‖ * ‖y‖ ≤
          φ y := by
        dsimp [φ, Supplier.totalCost]
        nlinarith [S.adjParam_pos]
      have hle0 : φ y ≤ φ y₀ := hyφ
      dsimp [B, C₀]
      nlinarith [S.adjParam_pos]
    by_contra hbig
    push Not at hbig
    have hy_one : 1 < ‖y‖ := lt_of_le_of_lt (le_max_left _ _) hbig
    have h2 : (B + |C₀| + 1) / S.adjParam < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hbig
    have h3 : B + |C₀| + 1 < S.adjParam * ‖y‖ := by
      linarith [(div_lt_iff₀ S.adjParam_pos).mp h2]
    have h4 : (B + |C₀| + 1) * ‖y‖ < S.adjParam * ‖y‖ ^ 2 := by nlinarith
    have hC0 : -|C₀| * ‖y‖ ≤ C₀ := by
      nlinarith [neg_abs_le C₀, abs_nonneg C₀]
    linarith
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := hK_compact.exists_isMinOn hK_ne hφ_cont.continuousOn
  have hmin_cap : ∀ y ∈ S.capacity, φ yStar ≤ φ y := fun y hy ↦ by
    by_cases hyK : y ∈ K
    · exact hyStar_min hyK
    · have hy_gt : φ y₀ < φ y := by
        by_contra hle; push Not at hle; exact hyK ⟨hy, hle⟩
      exact (hyStar_min ⟨hy₀, le_rfl⟩).trans hy_gt.le
  refine ⟨yStar, ⟨hyStar_mem.1, fun y hy ↦ by have := hmin_cap y hy; dsimp [φ] at this; linarith⟩,
    fun y ⟨hy_cap, hy_max⟩ ↦ ?_⟩
  have hmin1 : IsMinOn φ S.capacity yStar := fun z hz ↦ hmin_cap z hz
  have hmin2 : IsMinOn φ S.capacity y := fun z hz ↦ by
    have := hy_max z hz; dsimp [φ] at *; linarith
  let φ_half : StrongConvexOn S.capacity (2 * S.adjParam) φ :=
    ⟨S.capacity_convex, fun x _ z _ a b ha hb hab ↦ hφ_sc.2 (mem_univ x) (mem_univ z) ha hb hab⟩
  have heq := φ_half.eq_of_isMinOn hm hy_cap hyStar_mem.1 hmin2 hmin1
  exact heq

/-- Unique optimal supply map $y_k(p) \in \mathcal{Y}_k$ of supplier $k$ at price $p$. -/
def supply (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (S.existsUnique_optimalSupply p).choose

/-- Characterization of `Supplier.supply`: $y_k(p) \in \mathcal{Y}_k$ and it maximizes
$\langle p, y \rangle - c_k(y)$ over $y \in \mathcal{Y}_k$. -/
theorem supply_spec (p : EuclideanSpace ℝ (Fin n)) :
    S.supply p ∈ S.capacity ∧ ∀ y ∈ S.capacity,
      ⟪p, y⟫ - S.totalCost y ≤ ⟪p, S.supply p⟫ - S.totalCost (S.supply p) :=
  (S.existsUnique_optimalSupply p).choose_spec.1

/-- Uniqueness of `Supplier.supply`. -/
theorem eq_supply_of_isMax {p y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ S.capacity)
    (hmax : ∀ z ∈ S.capacity, ⟪p, z⟫ - S.totalCost z ≤ ⟪p, y⟫ - S.totalCost y) :
    y = S.supply p :=
  (S.existsUnique_optimalSupply p).choose_spec.2 y ⟨hy, hmax⟩

/-- Supplier profit function $\pi_k(p) = \max_{y \in \mathcal{Y}_k} (\langle p, y \rangle - c_k(y))
= (c_{k,\text{ext}})^\star(p)$. -/
def profit (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪p, S.supply p⟫ - S.totalCost (S.supply p)

/-- Definitional unfolding of `Supplier.profit`. -/
theorem profit_def (p : EuclideanSpace ℝ (Fin n)) :
    S.profit p = ⟪p, S.supply p⟫ - S.totalCost (S.supply p) := rfl

/-- Variational upper bound: for every $y \in \mathcal{Y}_k$,
$\langle p, y \rangle - c_k(y) \le \pi_k(p)$. -/
theorem inner_sub_totalCost_le_profit (p : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ S.capacity) :
    ⟪p, y⟫ - S.totalCost y ≤ S.profit p :=
  (S.supply_spec p).2 y hy

/-- Exact extended-real Fenchel conjugate of the extended supplier cost
$c_{k,\mathrm{ext}}(y) = c_k(y)$ (for $y \in \mathcal{Y}_k$) and $+\infty$ (otherwise)
equals the supplier profit $\pi_k(p)$. -/
theorem fenchelConjugate_totalCost_eq_profit (p : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ @ite EReal (y ∈ S.capacity) (Classical.propDecidable _)
          (S.totalCost y : EReal) ⊤) p =
      (S.profit p : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun y ↦ ?_) ?_
  · split_ifs with hy
    · rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact S.inner_sub_totalCost_le_profit p hy
    · rw [EReal.sub_top]
      exact bot_le
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun y ↦ @ite EReal (y ∈ S.capacity) (Classical.propDecidable _)
        (S.totalCost y : EReal) ⊤)
      (S.supply p) p
    have hmem : S.supply p ∈ S.capacity := (S.supply_spec p).1
    rw [ite_eq_left hmem, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub,
      ← S.profit_def p] at hsub
    exact hsub

/-- Convexity of `S.profit` on `Set.univ`. -/
theorem convexOn_profit : ConvexOn ℝ Set.univ S.profit := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  let y := S.supply (a • p + b • q)
  have hy : y ∈ S.capacity := (S.supply_spec _).1
  have h1 := S.inner_sub_totalCost_le_profit p hy
  have h2 := S.inner_sub_totalCost_le_profit q hy
  have hcomb : ⟪a • p + b • q, y⟫ = a * ⟪p, y⟫ + b * ⟪q, y⟫ := by
    simp only [inner_add_left, real_inner_smul_left]
  have heq : S.profit (a • p + b • q) = ⟪a • p + b • q, y⟫ - S.totalCost y := rfl
  simp only [smul_eq_mul]
  nlinarith [show a * S.totalCost y + b * S.totalCost y = S.totalCost y by
    rw [← add_mul, hab, one_mul]]

/-- **Strong convexity lower bound for `S.totalCost` at `S.supply p`**:
for every $y \in \mathcal{Y}_k$,
$\Gamma_k \|y - y_k(p)\|_2^2 \le \pi_k(p) - (\langle p, y \rangle - c_k(y))$
(in fact $(2 \Gamma_k) / 2 = \Gamma_k$!). -/
theorem adjParam_mul_norm_sub_supply_sq_le (p : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ S.capacity) :
    S.adjParam * ‖y - S.supply p‖ ^ 2 ≤ S.profit p - (⟪p, y⟫ - S.totalCost y) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ S.totalCost z - ⟪p, z⟫
  have hφ_sc : StrongConvexOn S.capacity (2 * S.adjParam) φ := by
    refine ⟨S.capacity_convex, fun x _ z _ a b ha hb hab ↦ ?_⟩
    have hsc := S.strongConvexOn_two_mul_totalCost.2 (mem_univ x) (mem_univ z) ha hb hab
    simp only [φ, smul_eq_mul, inner_add_right, real_inner_smul_right] at hsc ⊢
    linarith
  have hyStar := (S.supply_spec p).1
  have hmin : IsMinOn φ S.capacity (S.supply p) := fun z hz ↦ by
    have := S.inner_sub_totalCost_le_profit p hz
    dsimp [φ, profit] at *; linarith
  have hgrow := hφ_sc.half_mul_norm_sub_sq_le_of_isMinOn hyStar hmin hy
  dsimp [φ, profit] at hgrow ⊢
  rw [show 2 * S.adjParam / 2 = S.adjParam by ring] at hgrow
  linarith

/-- Fréchet differentiability and gradient of `S.profit`: `HasGradientAt S.profit (S.supply p) p`
and `(2 * S.adjParam)⁻¹`-Lipschitz continuity (hence also `(S.adjParam)⁻¹`-Lipschitzness) of
`S.supply`. -/
theorem norm_supply_sub_le (p q : EuclideanSpace ℝ (Fin n)) :
    ‖S.supply p - S.supply q‖ ≤ (1 / (2 * S.adjParam)) * ‖p - q‖ := by
  have hp_mem := (S.supply_spec p).1
  have hq_mem := (S.supply_spec q).1
  have h1 := S.adjParam_mul_norm_sub_supply_sq_le p hq_mem
  have h2 := S.adjParam_mul_norm_sub_supply_sq_le q hp_mem
  have hadd :
      2 * S.adjParam * ‖S.supply p - S.supply q‖ ^ 2 ≤ ⟪p - q, S.supply p - S.supply q⟫ := by
    rw [norm_sub_rev (S.supply q) (S.supply p)] at h1
    have hid : (S.profit p - (⟪p, S.supply q⟫ - S.totalCost (S.supply q))) +
        (S.profit q - (⟪q, S.supply p⟫ - S.totalCost (S.supply p))) =
        ⟪p - q, S.supply p - S.supply q⟫ := by
      dsimp [profit]
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    linarith
  have hcs : ⟪p - q, S.supply p - S.supply q⟫ ≤ ‖p - q‖ * ‖S.supply p - S.supply q‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  by_cases h0 : ‖S.supply p - S.supply q‖ = 0
  · rw [h0]; exact mul_nonneg (by positivity [S.adjParam_pos]) (norm_nonneg _)
  · have hpos : 0 < ‖S.supply p - S.supply q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hdiv : 2 * S.adjParam * ‖S.supply p - S.supply q‖ ≤ ‖p - q‖ := by nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos two_pos S.adjParam_pos)]
    linarith

/-- Fréchet gradient of `S.profit` at `p` equals `S.supply p` ($y_k(p) = \nabla \pi_k(p)$). -/
theorem hasGradientAt_profit (p : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt S.profit (S.supply p) p := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : EuclideanSpace ℝ (Fin n),
      0 ≤ S.profit (p + h) - S.profit p - ⟪S.supply p, h⟫ ∧
      S.profit (p + h) - S.profit p - ⟪S.supply p, h⟫ ≤
        (1 / (2 * S.adjParam)) * ‖h‖ ^ 2 := fun h ↦ by
    have hlo : ⟪S.supply p, h⟫ ≤ S.profit (p + h) - S.profit p := by
      have h1 := S.inner_sub_totalCost_le_profit (p + h) (S.supply_spec p).1
      have hid : ⟪p + h, S.supply p⟫ - S.totalCost (S.supply p) - S.profit p = ⟪S.supply p, h⟫ := by
        dsimp [profit]; rw [inner_add_left, real_inner_comm (S.supply p) h]; ring
      linarith
    have hhi : S.profit (p + h) - S.profit p - ⟪S.supply p, h⟫ ≤
        ⟪S.supply (p + h) - S.supply p, h⟫ := by
      have h2 := S.inner_sub_totalCost_le_profit p (S.supply_spec (p + h)).1
      have hid : S.profit (p + h) - (⟪p, S.supply (p + h)⟫ - S.totalCost (S.supply (p + h))) =
          ⟪S.supply (p + h), h⟫ := by
        dsimp [profit]; rw [inner_add_left, real_inner_comm (S.supply (p + h)) h]; ring
      rw [inner_sub_left]
      linarith
    have hcs : ⟪S.supply (p + h) - S.supply p, h⟫ ≤
        ‖S.supply (p + h) - S.supply p‖ * ‖h‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hlip := S.norm_supply_sub_le (p + h) p
    rw [add_sub_cancel_left] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
    refine ⟨by linarith, hhi.trans (hcs.trans (by linarith [sq ‖h‖]))⟩
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let C : ℝ := 1 / (2 * S.adjParam)
  have hC : 0 < C := by positivity [S.adjParam_pos]
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / C, div_pos hε hC, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hb := hbound h
  simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_of_nonneg hb.1]
  calc
    S.profit (p + h) - S.profit p - ⟪S.supply p, h⟫ ≤ C * ‖h‖ ^ 2 := hb.2
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith [(lt_div_iff₀ hC).mp hh]) (norm_nonneg h)

/-- `S.profit` has `(1 / S.adjParam)`-Lipschitz gradient `S.supply` (and in fact
`1 / (2 * S.adjParam)`-Lipschitz). -/
theorem hasLipschitzGrad_profit :
    HasLipschitzGrad (1 / S.adjParam) S.profit S.supply := by
  refine ⟨div_nonneg zero_le_one S.adjParam_pos.le,
    fun p ↦ (S.hasGradientAt_profit p).hasFDerivAt, fun p q ↦ ?_⟩
  have h := S.norm_supply_sub_le p q
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [one_div, one_div, inv_le_inv₀ (mul_pos two_pos S.adjParam_pos) S.adjParam_pos]
  linarith [S.adjParam_pos]

end Supplier

/-- Multi-type, multi-supplier market model for dynamic pricing under nested logit demand. -/
structure PricingMarket (n J K : ℕ) where
  /-- Representative consumer types $j = 0, \ldots, J - 1$. -/
  consumers : Fin J → ConsumerType n
  /-- Suppliers $k = 0, \ldots, K - 1$. -/
  suppliers : Fin K → Supplier n

namespace PricingMarket

variable {n J K : ℕ} (Mkt : PricingMarket n J K)

/-- Total expected revenue function $TER(p) = \sum_{k=1}^K \pi_k(p) + \sum_{j=1}^J \mathcal{N}_j
E_j(p)$ (Definition 3.3). -/
def ter (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k : Fin K, (Mkt.suppliers k).profit p) +
    ∑ j : Fin J, (Mkt.consumers j).population * (Mkt.consumers j).surplus p

/-- Definitional unfolding of `PricingMarket.ter`. -/
theorem ter_def (p : EuclideanSpace ℝ (Fin n)) :
    Mkt.ter p = (∑ k : Fin K, (Mkt.suppliers k).profit p) +
      ∑ j : Fin J, (Mkt.consumers j).population * (Mkt.consumers j).surplus p := rfl

/-- Net excess supply gradient field
$G_{TER}(p) = \sum_{k=1}^K y_k(p) - \sum_{j=1}^J \mathcal{N}_j x_j(p)$. -/
def terGrad (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (∑ k : Fin K, (Mkt.suppliers k).supply p) -
    ∑ j : Fin J, (Mkt.consumers j).population • (Mkt.consumers j).demand p

/-- Definitional unfolding of `PricingMarket.terGrad`. -/
theorem terGrad_def (p : EuclideanSpace ℝ (Fin n)) :
    Mkt.terGrad p = (∑ k : Fin K, (Mkt.suppliers k).supply p) -
      ∑ j : Fin J, (Mkt.consumers j).population • (Mkt.consumers j).demand p := rfl

/-- Strong smoothness modulus $\hat L = \sum_{j=1}^J \frac{\mathcal{N}_j}{\beta_j} +
\sum_{k=1}^K \frac{1}{\Gamma_k}$ of `Mkt.ter`. -/
def smoothnessModulus : ℝ :=
  (∑ j : Fin J, (Mkt.consumers j).population / (Mkt.consumers j).model.beta) +
    ∑ k : Fin K, 1 / (Mkt.suppliers k).adjParam

/-- Definitional unfolding of `PricingMarket.smoothnessModulus`. -/
theorem smoothnessModulus_def :
    Mkt.smoothnessModulus =
      (∑ j : Fin J, (Mkt.consumers j).population / (Mkt.consumers j).model.beta) +
        ∑ k : Fin K, 1 / (Mkt.suppliers k).adjParam := rfl

/-- Nonnegativity of `Mkt.smoothnessModulus`. -/
theorem smoothnessModulus_nonneg : 0 ≤ Mkt.smoothnessModulus := by
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun k _ ↦ ?_)
  · exact div_nonneg (Mkt.consumers j).population_pos.le (Mkt.consumers j).model.beta_pos.le
  · exact div_nonneg zero_le_one (Mkt.suppliers k).adjParam_pos.le

/-- Positivity of `Mkt.smoothnessModulus` whenever `0 < J` or `0 < K`. -/
theorem smoothnessModulus_pos (hJK : 0 < J ∨ 0 < K) : 0 < Mkt.smoothnessModulus := by
  rcases hJK with hJ | hK
  · have hsum : 0 < ∑ j : Fin J, (Mkt.consumers j).population / (Mkt.consumers j).model.beta :=
      Finset.sum_pos (fun j _ ↦ div_pos (Mkt.consumers j).population_pos
        (Mkt.consumers j).model.beta_pos) ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    have h2 : 0 ≤ ∑ k : Fin K, 1 / (Mkt.suppliers k).adjParam :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_one (Mkt.suppliers k).adjParam_pos.le
    linarith [smoothnessModulus_def Mkt]
  · have hsum : 0 < ∑ k : Fin K, 1 / (Mkt.suppliers k).adjParam :=
      Finset.sum_pos (fun k _ ↦ div_pos zero_lt_one (Mkt.suppliers k).adjParam_pos)
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have h1 : 0 ≤ ∑ j : Fin J, (Mkt.consumers j).population / (Mkt.consumers j).model.beta :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (Mkt.consumers j).population_pos.le
        (Mkt.consumers j).model.beta_pos.le
    linarith [smoothnessModulus_def Mkt]

/-- Convexity of `Mkt.ter` on `Set.univ`. -/
theorem convexOn_ter : ConvexOn ℝ Set.univ Mkt.ter := by
  have h1 : ConvexOn ℝ Set.univ (fun p ↦ ∑ k : Fin K, (Mkt.suppliers k).profit p) := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (Mkt.suppliers k).convexOn_profit.2 (mem_univ p) (mem_univ q) ha hb hab
  have h2 : ConvexOn ℝ Set.univ
      (fun p ↦ ∑ j : Fin J, (Mkt.consumers j).population * (Mkt.consumers j).surplus p) := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hc := ((Mkt.consumers j).convexOn_surplus.smul (Mkt.consumers j).population_pos.le).2
      (mem_univ p) (mem_univ q) ha hb hab
    simp only [smul_eq_mul] at hc
    exact hc
  exact h1.add h2

/-- Fréchet gradient of `Mkt.ter` is `Mkt.terGrad` (Eq. (3.4)). -/
theorem hasGradientAt_ter (p : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt Mkt.ter (Mkt.terGrad p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsup : HasFDerivAt (fun q ↦ ∑ k : Fin K, (Mkt.suppliers k).profit q)
      (∑ k : Fin K, innerSL ℝ ((Mkt.suppliers k).supply p)) p :=
    HasFDerivAt.fun_sum fun k _ ↦ (Mkt.suppliers k).hasGradientAt_profit p |>.hasFDerivAt
  have hcon : HasFDerivAt
      (fun q ↦ ∑ j : Fin J, (Mkt.consumers j).population * (Mkt.consumers j).surplus q)
      (∑ j : Fin J, (Mkt.consumers j).population •
        innerSL ℝ (-(Mkt.consumers j).demand p)) p := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact ((Mkt.consumers j).hasGradientAt_surplus p |>.hasFDerivAt).const_smul
      (Mkt.consumers j).population
  have htot := hsup.add hcon
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_add,
    FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, innerSL_apply_apply, terGrad_def, inner_sub_left, inner_neg_left]
  simp_rw [sum_inner, real_inner_smul_left, mul_neg]
  rw [Finset.sum_neg_distrib]
  ring

/-- **Strong smoothness of `TER` (Theorem 3.7)**:
`Mkt.ter` has `Mkt.smoothnessModulus`-Lipschitz Fréchet gradient `Mkt.terGrad` with respect to
the Euclidean norm `‖·‖₂`. -/
theorem hasLipschitzGrad_ter :
    HasLipschitzGrad Mkt.smoothnessModulus Mkt.ter Mkt.terGrad := by
  refine ⟨Mkt.smoothnessModulus_nonneg, fun p ↦ (Mkt.hasGradientAt_ter p).hasFDerivAt,
    fun p q ↦ ?_⟩
  have hsup_diff :
      (∑ k : Fin K, (Mkt.suppliers k).supply p) - ∑ k : Fin K, (Mkt.suppliers k).supply q =
        ∑ k : Fin K, ((Mkt.suppliers k).supply p - (Mkt.suppliers k).supply q) := by
    rw [Finset.sum_sub_distrib]
  have hcon_diff :
      (∑ j : Fin J, (Mkt.consumers j).population • (Mkt.consumers j).demand p) -
          ∑ j : Fin J, (Mkt.consumers j).population • (Mkt.consumers j).demand q =
        ∑ j : Fin J, (Mkt.consumers j).population •
          ((Mkt.consumers j).demand p - (Mkt.consumers j).demand q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
  have hsplit : Mkt.terGrad p - Mkt.terGrad q =
      ((∑ k : Fin K, (Mkt.suppliers k).supply p) - ∑ k : Fin K, (Mkt.suppliers k).supply q) -
      ((∑ j : Fin J, (Mkt.consumers j).population • (Mkt.consumers j).demand p) -
        ∑ j : Fin J, (Mkt.consumers j).population • (Mkt.consumers j).demand q) := by
    dsimp [terGrad]; abel
  rw [hsplit, hsup_diff, hcon_diff]
  have hnorm_sup :
      ‖∑ k : Fin K, ((Mkt.suppliers k).supply p - (Mkt.suppliers k).supply q)‖ ≤
        (∑ k : Fin K, 1 / (Mkt.suppliers k).adjParam) * ‖p - q‖ := by
    calc
      ‖∑ k : Fin K, ((Mkt.suppliers k).supply p - (Mkt.suppliers k).supply q)‖
        ≤ ∑ k : Fin K, ‖(Mkt.suppliers k).supply p - (Mkt.suppliers k).supply q‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin K, (1 / (Mkt.suppliers k).adjParam) * ‖p - q‖ :=
          Finset.sum_le_sum fun k _ ↦ (Mkt.suppliers k).hasLipschitzGrad_profit.lipschitz p q
      _ = (∑ k : Fin K, 1 / (Mkt.suppliers k).adjParam) * ‖p - q‖ :=
          (Finset.sum_mul _ _ _).symm
  have hnorm_con :
      ‖∑ j : Fin J, (Mkt.consumers j).population •
          ((Mkt.consumers j).demand p - (Mkt.consumers j).demand q)‖ ≤
        (∑ j : Fin J, (Mkt.consumers j).population / (Mkt.consumers j).model.beta) * ‖p - q‖ := by
    calc
      ‖∑ j : Fin J, (Mkt.consumers j).population •
          ((Mkt.consumers j).demand p - (Mkt.consumers j).demand q)‖
        ≤ ∑ j : Fin J, ‖(Mkt.consumers j).population •
            ((Mkt.consumers j).demand p - (Mkt.consumers j).demand q)‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin J, (Mkt.consumers j).population *
            ‖(Mkt.consumers j).demand p - (Mkt.consumers j).demand q‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (Mkt.consumers j).population_pos.le]
      _ ≤ ∑ j : Fin J, (Mkt.consumers j).population *
            ((1 / (Mkt.consumers j).model.beta) * ‖p - q‖) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
            (Mkt.consumers j).population_pos.le
          have h := (Mkt.consumers j).hasLipschitzGrad_surplus.lipschitz p q
          rw [neg_sub_neg, norm_sub_rev] at h
          exact h
      _ = (∑ j : Fin J, (Mkt.consumers j).population / (Mkt.consumers j).model.beta) * ‖p - q‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  calc
    ‖∑ k : Fin K, ((Mkt.suppliers k).supply p - (Mkt.suppliers k).supply q) -
        ∑ j : Fin J, (Mkt.consumers j).population •
          ((Mkt.consumers j).demand p - (Mkt.consumers j).demand q)‖
      ≤ ‖∑ k : Fin K, ((Mkt.suppliers k).supply p - (Mkt.suppliers k).supply q)‖ +
          ‖∑ j : Fin J, (Mkt.consumers j).population •
            ((Mkt.consumers j).demand p - (Mkt.consumers j).demand q)‖ := norm_sub_le _ _
    _ ≤ (∑ k : Fin K, 1 / (Mkt.suppliers k).adjParam) * ‖p - q‖ +
          (∑ j : Fin J, (Mkt.consumers j).population / (Mkt.consumers j).model.beta) * ‖p - q‖ :=
        add_le_add hnorm_sup hnorm_con
    _ = Mkt.smoothnessModulus * ‖p - q‖ := by rw [smoothnessModulus_def]; ring

/-- `Mkt.ter` satisfies `TauCeti.IsSmoothWrt Set.univ norm Mkt.smoothnessModulus Mkt.ter`. -/
theorem isSmoothWrt_ter :
    TauCeti.IsSmoothWrt Set.univ norm Mkt.smoothnessModulus Mkt.ter := by
  refine ⟨fun p _ ↦ (Mkt.hasLipschitzGrad_ter.hasFDerivAt p).differentiableAt,
    fun x _ y _ ↦ ?_⟩
  have hdesc := Mkt.hasLipschitzGrad_ter.apply_le_add_inner_add_div_norm_sq x y
  rw [(Mkt.hasLipschitzGrad_ter.hasFDerivAt x).bregmanDivergence_eq y, innerSL_apply_apply]
  linarith

/-- **Equilibrium price (Definition 3.2)**:
$p^\star \ge 0$, $\sum_k y_k(p^\star) - \sum_j \mathcal{N}_j x_j(p^\star) \ge 0$, and
$\langle p^\star, \sum_k y_k(p^\star) - \sum_j \mathcal{N}_j x_j(p^\star) \rangle = 0$. -/
def IsEquilibriumPrice (pStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  pStar ∈ nonnegOrthant n ∧ Mkt.terGrad pStar ∈ nonnegOrthant n ∧ ⟪pStar, Mkt.terGrad pStar⟫ = 0

/-- Definitional unfolding of `PricingMarket.IsEquilibriumPrice`. -/
theorem isEquilibriumPrice_def (pStar : EuclideanSpace ℝ (Fin n)) :
    Mkt.IsEquilibriumPrice pStar =
      (pStar ∈ nonnegOrthant n ∧ Mkt.terGrad pStar ∈ nonnegOrthant n ∧
        ⟪pStar, Mkt.terGrad pStar⟫ = 0) := rfl

/-- Characterization of `PricingMarket.IsEquilibriumPrice`. -/
@[simp, grind =]
theorem isEquilibriumPrice_iff {pStar : EuclideanSpace ℝ (Fin n)} :
    Mkt.IsEquilibriumPrice pStar ↔
      pStar ∈ nonnegOrthant n ∧ Mkt.terGrad pStar ∈ nonnegOrthant n ∧
        ⟪pStar, Mkt.terGrad pStar⟫ = 0 := Iff.rfl

/-- **Productivity condition (Assumption 3.4)**:
there exist feasible supply vectors $\bar y_k \in \mathcal{Y}_k$ and simplex demand profiles
$\bar q_j \in \triangle$ such that $\sum_k \bar y_k > \sum_j \mathcal{N}_j \bar q_j$ strictly
coordinatewise. -/
def ProductivityCondition : Prop :=
  ∃ (yBar : Fin K → EuclideanSpace ℝ (Fin n)) (qBar : Fin J → EuclideanSpace ℝ (Fin n)),
    (∀ k, yBar k ∈ (Mkt.suppliers k).capacity) ∧
    (∀ j, qBar j ∈ probSimplex n) ∧
    ∀ i : Fin n, (∑ j : Fin J, (Mkt.consumers j).population * qBar j i) <
      ∑ k : Fin K, yBar k i

/-- Definitional unfolding of `PricingMarket.ProductivityCondition`. -/
theorem productivityCondition_def :
    Mkt.ProductivityCondition =
      (∃ (yBar : Fin K → EuclideanSpace ℝ (Fin n)) (qBar : Fin J → EuclideanSpace ℝ (Fin n)),
        (∀ k, yBar k ∈ (Mkt.suppliers k).capacity) ∧
        (∀ j, qBar j ∈ probSimplex n) ∧
        ∀ i : Fin n, (∑ j : Fin J, (Mkt.consumers j).population * qBar j i) <
          ∑ k : Fin K, yBar k i) := rfl

/-- **Linear coercive lower bound & bounded sublevels of `TER` (Lemma 3.5)**:
under the productivity condition, there exist $t > 0$ and $C \in \mathbb{R}$ such that
$TER(p) \ge t \|p\|_1 + C$ for all $p \in \mathbb{R}^n_+$, and hence every nonnegative sublevel
set $\{p \in \mathbb{R}^n_+ \mid TER(p) \le \alpha\}$ is bounded (and compact). -/
theorem ter_linear_lower_bound (hprod : Mkt.ProductivityCondition) :
    ∃ t > 0, ∃ C : ℝ, ∀ p ∈ nonnegOrthant n, t * l1Norm p + C ≤ Mkt.ter p := by
  obtain ⟨yBar, qBar, hyBar, hqBar, hstrict⟩ := hprod
  let slack : Fin n → ℝ := fun i ↦
    (∑ k : Fin K, yBar k i) - ∑ j : Fin J, (Mkt.consumers j).population * qBar j i
  have hslack_pos : ∀ i : Fin n, 0 < slack i := fun i ↦ sub_pos.mpr (hstrict i)
  let t : ℝ := if hn : 0 < n then
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ slack
  else 1
  have ht_pos : 0 < t := by
    by_cases hn : 0 < n
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      dsimp [t]
      split_ifs
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hslack_pos i
    · dsimp [t]
      split_ifs
      exact zero_lt_one
  have ht_le : ∀ i : Fin n, t ≤ slack i := fun i ↦ by
    have hn : 0 < n := Fin.pos i
    have : Nonempty (Fin n) := ⟨i⟩
    dsimp [t]
    split_ifs
    exact Finset.inf'_le slack (Finset.mem_univ i)
  let C : ℝ :=
    (∑ j : Fin J, (Mkt.consumers j).population *
      (⟪qBar j, (Mkt.consumers j).baseUtility⟫ - (Mkt.consumers j).model.genEntropy (qBar j))) -
    ∑ k : Fin K, (Mkt.suppliers k).totalCost (yBar k)
  refine ⟨t, ht_pos, C, fun p hp ↦ ?_⟩
  have hsup_lb :
      (∑ k : Fin K, (⟪p, yBar k⟫ - (Mkt.suppliers k).totalCost (yBar k))) ≤
        ∑ k : Fin K, (Mkt.suppliers k).profit p :=
    Finset.sum_le_sum fun k _ ↦ (Mkt.suppliers k).inner_sub_totalCost_le_profit p (hyBar k)
  have hcon_lb :
      (∑ j : Fin J, (Mkt.consumers j).population *
        (⟪qBar j, (Mkt.consumers j).baseUtility - p⟫ -
          (Mkt.consumers j).model.genEntropy (qBar j))) ≤
        ∑ j : Fin J, (Mkt.consumers j).population * (Mkt.consumers j).surplus p := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
      (Mkt.consumers j).population_pos.le
    exact (Mkt.consumers j).model.inner_sub_genEntropy_le_surplus
      ((Mkt.consumers j).baseUtility - p) (hqBar j)
  have hcomb :
      (∑ k : Fin K, (⟪p, yBar k⟫ - (Mkt.suppliers k).totalCost (yBar k))) +
        (∑ j : Fin J, (Mkt.consumers j).population *
          (⟪qBar j, (Mkt.consumers j).baseUtility - p⟫ -
            (Mkt.consumers j).model.genEntropy (qBar j))) =
        (∑ i : Fin n, p i * slack i) + C := by
    have h1 :
        ∑ k : Fin K, (⟪p, yBar k⟫ - (Mkt.suppliers k).totalCost (yBar k)) =
          (∑ k : Fin K, ⟪p, yBar k⟫) - ∑ k : Fin K, (Mkt.suppliers k).totalCost (yBar k) := by
      rw [Finset.sum_sub_distrib]
    have h2 :
        ∑ j : Fin J, (Mkt.consumers j).population *
            (⟪qBar j, (Mkt.consumers j).baseUtility - p⟫ -
              (Mkt.consumers j).model.genEntropy (qBar j)) =
          (∑ j : Fin J, (Mkt.consumers j).population *
            (⟪qBar j, (Mkt.consumers j).baseUtility⟫ -
              (Mkt.consumers j).model.genEntropy (qBar j))) -
          ∑ j : Fin J, (Mkt.consumers j).population * ⟪qBar j, p⟫ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right]
      ring
    have h3 :
        (∑ k : Fin K, ⟪p, yBar k⟫) - ∑ j : Fin J, (Mkt.consumers j).population * ⟪qBar j, p⟫ =
          ∑ i : Fin n, p i * slack i := by
      have ha : ∑ k : Fin K, ⟪p, yBar k⟫ = ∑ i : Fin n, ∑ k : Fin K, yBar k i * p i := by
        simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_comm
      have hb : ∑ j : Fin J, (Mkt.consumers j).population * ⟪qBar j, p⟫ =
          ∑ i : Fin n, ∑ j : Fin J, (Mkt.consumers j).population * (p i * qBar j i) := by
        simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        exact Finset.sum_comm
      rw [ha, hb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [slack, mul_sub, Finset.mul_sum]
      have h1' : ∑ k : Fin K, yBar k i * p i = ∑ k : Fin K, p i * yBar k i :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have h2' : ∑ j : Fin J, (Mkt.consumers j).population * (p i * qBar j i) =
          ∑ j : Fin J, p i * ((Mkt.consumers j).population * qBar j i) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1', h2']
    rw [h1, h2]
    dsimp [C]
    linarith [h3]
  have hinner_slack : t * l1Norm p ≤ ∑ i : Fin n, p i * slack i := by
    rw [l1Norm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi : 0 ≤ p i := mem_nonnegOrthant_iff.1 hp i
    rw [abs_of_nonneg hpi]
    exact (mul_le_mul_of_nonneg_right (ht_le i) hpi).trans_eq (mul_comm _ _)
  have hter_eq : Mkt.ter p = (∑ k : Fin K, (Mkt.suppliers k).profit p) +
      ∑ j : Fin J, (Mkt.consumers j).population * (Mkt.consumers j).surplus p := rfl
  linarith

/-- Boundedness of every nonnegative sublevel set of `Mkt.ter` (Lemma 3.5). -/
theorem isBounded_sublevel_ter (hprod : Mkt.ProductivityCondition) (α : ℝ) :
    Bornology.IsBounded {p ∈ nonnegOrthant n | Mkt.ter p ≤ α} := by
  obtain ⟨t, ht_pos, C, hlb⟩ := Mkt.ter_linear_lower_bound hprod
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max 0 ((α - C) / t), fun p ⟨hp_orth, hp_le⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : t * l1Norm p ≤ α - C := by linarith [hlb p hp_orth]
  have h2 : l1Norm p ≤ (α - C) / t := (le_div_iff₀ ht_pos).mpr (by linarith)
  exact (norm_le_l1Norm p).trans (h2.trans (le_max_right _ _))

/-- Compactness of every nonnegative sublevel set of `Mkt.ter`. -/
theorem isCompact_sublevel_ter (hprod : Mkt.ProductivityCondition) (α : ℝ) :
    IsCompact {p ∈ nonnegOrthant n | Mkt.ter p ≤ α} := by
  have hcont : Continuous Mkt.ter :=
    (Mkt.hasLipschitzGrad_ter).continuous
  have hclosed : IsClosed {p ∈ nonnegOrthant n | Mkt.ter p ≤ α} :=
    (isClosed_nonnegOrthant n).inter (isClosed_le hcont continuous_const)
  exact Metric.isCompact_of_isClosed_isBounded hclosed (Mkt.isBounded_sublevel_ter hprod α)

/-- **Existence of minimizers of `TER` on $\mathbb{R}^n_+$ (Theorem 3.6)**:
under the productivity condition, $\min_{p \in \mathbb{R}^n_+} TER(p)$ attains a global minimum. -/
theorem exists_minimizer_ter (hprod : Mkt.ProductivityCondition) :
    ∃ pStar ∈ nonnegOrthant n, IsMinOn Mkt.ter (nonnegOrthant n) pStar := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {p ∈ nonnegOrthant n | Mkt.ter p ≤ Mkt.ter 0}
  have hS_ne : S.Nonempty := ⟨0, zero_mem_nonnegOrthant n, le_rfl⟩
  have hS_cpt : IsCompact S := Mkt.isCompact_sublevel_ter hprod (Mkt.ter 0)
  have hcont : ContinuousOn Mkt.ter S := (Mkt.hasLipschitzGrad_ter).continuous.continuousOn
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont
  refine ⟨pStar, hpStar_mem.1, fun p hp ↦ ?_⟩
  by_cases hpS : p ∈ S
  · exact hpStar_min hpS
  · have hlt : Mkt.ter 0 < Mkt.ter p := by
      by_contra hle; push Not at hle; exact hpS ⟨hp, hle⟩
    exact (hpStar_min ⟨zero_mem_nonnegOrthant n, le_rfl⟩).trans hlt.le

/-- **Characterization of equilibrium prices as minimizers of `TER`
(Theorem 3.6 part 2)**: a price vector $p^\star \in \mathbb{R}^n$ minimizes
$TER$ over $\mathbb{R}^n_+$ if and only if $p^\star$ is an equilibrium price. -/
theorem isMinOn_ter_iff_isEquilibriumPrice (pStar : EuclideanSpace ℝ (Fin n)) :
    (pStar ∈ nonnegOrthant n ∧ IsMinOn Mkt.ter (nonnegOrthant n) pStar) ↔
      Mkt.IsEquilibriumPrice pStar := by
  constructor
  · rintro ⟨hp_orth, hmin⟩
    have hvar := (isMinOn_iff_forall_inner_grad_nonneg (convex_nonnegOrthant n)
      Mkt.convexOn_ter hp_orth (Mkt.hasGradientAt_ter pStar).hasFDerivAt).mp hmin
    refine ⟨hp_orth, mem_nonnegOrthant_iff.2 fun i ↦ ?_, ?_⟩
    · let y : EuclideanSpace ℝ (Fin n) := pStar + WithLp.toLp 2 (Pi.single i 1)
      have hy : y ∈ nonnegOrthant n := mem_nonnegOrthant_iff.2 fun j ↦ by
        change 0 ≤ pStar j + (Pi.single i (1 : ℝ) : Fin n → ℝ) j
        have hpj : 0 ≤ pStar j := mem_nonnegOrthant_iff.1 hp_orth j
        by_cases hj : j = i
        · subst hj; simp only [Pi.single_eq_same]; linarith
        · simp only [Pi.single_eq_of_ne hj, add_zero]; exact hpj
      have hv := hvar y hy
      have hsub : y - pStar = WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ) := by simp [y]
      rw [hsub, PiLp.inner_apply] at hv
      simpa [RCLike.inner_apply, conj_trivial, Pi.single_apply] using hv
    · have h1 : 0 ≤ ⟪Mkt.terGrad pStar, 0 - pStar⟫ := hvar 0 (zero_mem_nonnegOrthant n)
      have h2 : 0 ≤ ⟪Mkt.terGrad pStar, (2 : ℝ) • pStar - pStar⟫ := by
        refine hvar ((2 : ℝ) • pStar) (mem_nonnegOrthant_iff.2 fun i ↦ ?_)
        change 0 ≤ 2 * pStar i
        linarith [mem_nonnegOrthant_iff.1 hp_orth i]
      rw [zero_sub, inner_neg_right] at h1
      rw [show (2 : ℝ) • pStar - pStar = pStar by module] at h2
      rw [real_inner_comm]
      linarith
  · rintro ⟨hp_orth, hgrad_orth, hcomp⟩
    refine ⟨hp_orth, (isMinOn_iff_forall_inner_grad_nonneg (convex_nonnegOrthant n)
      Mkt.convexOn_ter hp_orth (Mkt.hasGradientAt_ter pStar).hasFDerivAt).mpr fun y hy ↦ ?_⟩
    have hcomp' : ⟪Mkt.terGrad pStar, pStar⟫ = 0 := by rwa [real_inner_comm]
    rw [inner_sub_right, hcomp', sub_zero, PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg (mem_nonnegOrthant_iff.1 hy i) (mem_nonnegOrthant_iff.1 hgrad_orth i)

end PricingMarket

section Witness

/-- Concrete non-degenerate 3-product, 2-consumer-type, 2-supplier market satisfying
`PricingMarket.ProductivityCondition`, realizing bounded sublevels, equilibrium price existence,
and Euclidean strong smoothness of `ter` jointly on a genuine market model. -/
def canonicalPricingMarket : PricingMarket 3 2 2 where
  consumers := fun j ↦
    { numNests := 2
      numNests_pos := two_pos
      model := NestedLogitModel.canonicalTwoNest
      baseUtility := if j = 0 then
        WithLp.toLp 2 (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 finZeroElim)))
      else
        WithLp.toLp 2 (Fin.cons 1 (Fin.cons 2 (Fin.cons 1 finZeroElim)))
      population := if j = 0 then 2 else 3
      population_pos := by fin_cases j <;> norm_num }
  suppliers := fun k ↦
    { capacity := nonnegOrthant 3
      capacity_nonempty := ⟨0, zero_mem_nonnegOrthant 3⟩
      capacity_closed := isClosed_nonnegOrthant 3
      capacity_convex := convex_nonnegOrthant 3
      baseCost := fun y ↦ ‖y‖ ^ 2
      baseCost_convex := by
        have hsc : StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) 2
            (fun y ↦ ‖y‖ ^ 2) := by
          rw [strongConvexOn_iff_convex]
          have h0 :
              (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2 - 2 / 2 * ‖y‖ ^ 2) = fun _ ↦ 0 := by
            ext y; ring
          rw [h0]
          exact convexOn_const 0 convex_univ
        exact hsc.convexOn (fun r ↦ by positivity)
      naturalSupply := WithLp.toLp 2 (Fin.cons 2 (Fin.cons 2 (Fin.cons 2 finZeroElim)))
      adjParam := if k = 0 then 1 else 2
      adjParam_pos := by fin_cases k <;> norm_num }

/-- `canonicalPricingMarket` satisfies `ProductivityCondition`, admits an equilibrium price
minimizing `ter`, and has explicit smoothness modulus `smoothnessModulus = 23 / 2`. -/
theorem canonicalPricingMarket_properties :
    canonicalPricingMarket.ProductivityCondition ∧
      (∃ pStar, canonicalPricingMarket.IsEquilibriumPrice pStar ∧
        IsMinOn canonicalPricingMarket.ter (nonnegOrthant 3) pStar) ∧
      canonicalPricingMarket.smoothnessModulus = 23 / 2 := by
  have hprod : canonicalPricingMarket.ProductivityCondition := by
    let yBar : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦
      WithLp.toLp 2 (Fin.cons 2 (Fin.cons 2 (Fin.cons 2 finZeroElim)))
    let qBar : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦
      WithLp.toLp 2 (Fin.cons (1 / 3 : ℝ) (Fin.cons (1 / 3 : ℝ) (Fin.cons (1 / 3 : ℝ) finZeroElim)))
    refine ⟨yBar, qBar, ?_, ?_, ?_⟩
    · intro k
      rw [show (canonicalPricingMarket.suppliers k).capacity = nonnegOrthant 3 from rfl,
        mem_nonnegOrthant_iff]
      intro i
      fin_cases i <;> simp [yBar]
    · intro j
      rw [mem_probSimplex_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [qBar]
      · simp [qBar, Fin.sum_univ_three]; norm_num
    · intro i
      fin_cases i <;> simp [canonicalPricingMarket, yBar, qBar, Fin.sum_univ_two] <;> norm_num
  obtain ⟨pStar, hp_orth, hp_min⟩ := canonicalPricingMarket.exists_minimizer_ter hprod
  have heq : canonicalPricingMarket.IsEquilibriumPrice pStar :=
    (canonicalPricingMarket.isMinOn_ter_iff_isEquilibriumPrice pStar).mp ⟨hp_orth, hp_min⟩
  have hmod : canonicalPricingMarket.smoothnessModulus = 23 / 2 := by
    have hbeta : NestedLogitModel.canonicalTwoNest.beta = 1 / 2 :=
      NestedLogitModel.canonicalTwoNest_sharpness.1
    rw [PricingMarket.smoothnessModulus_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [canonicalPricingMarket, hbeta]
    norm_num
  exact ⟨hprod, ⟨pStar, heq, hp_min⟩, hmod⟩

end Witness

end Papers.arxiv_2101_04486

end
