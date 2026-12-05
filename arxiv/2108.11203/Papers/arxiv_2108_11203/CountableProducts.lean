module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, T. D. Narang, "Metrically
   Round and Sleek Metric Spaces", arXiv:2108.11203, https://arxiv.org/abs/2108.11203, DOI:
   https://doi.org/10.1007/s41478-022-00459-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11203.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable Products of Round and Sleek Metric Spaces

Countable product metrics, characterization of metric roundness on countable products, sufficient
conditions and converse counterexample for metric sleekness on countable products, and countable
product permanence of metrically round and metrically sleek topological spaces, formalizing the
countable-product results of Sections 1 and 2 of Jitender Singh and T. D. Narang, *Metrically Round
and Sleek Metric Spaces* (`article2021.tex`, `arXiv:2108.11203v1`).

Given a countable family of nontrivial metric spaces $(X_k, d_k)_{k \in \mathbb{N}}$ in which all
but finitely many factors are bounded, Nathanson's countable product distance
$$D(x, y) = \sum_{k = 0}^\infty \frac{d_k(x_k, y_k)}{\lambda_k 2^{k + 1}}, \qquad
\lambda_k = \begin{cases} \mathrm{diam}(X_k) & \text{if } X_k \text{ is bounded}, \\
1 & \text{otherwise}, \end{cases}$$
induces the product uniformity and product topology on $\prod_k X_k$. Under $D$, the product space
is round if and only if every factor $(X_k, d_k)$ is round, whereas $(X, D)$ is sleek as soon as at
least one factor $(X_k, d_k)$ is sleek; in particular, the product $\{0, 1\} \times
\prod_{k \ge 1} (\mathbb{R}, d')$ is sleek even though its first factor $\{0, 1\}$ is not sleek.

## Main declarations

- **Nathanson's scale factor and countable product metric**:
  - `Metric.nathansonScale`, `Metric.nathansonScale_def`, `Metric.nathansonScale_of_isBounded`,
    `Metric.nathansonScale_of_not_isBounded`, `Metric.nathansonScale_nonneg`,
    `Metric.nathansonScale_pos`, `Metric.dist_div_nathansonScale_le_one`: the per-factor scale
    $\lambda_k$ and normalized distance bound.
  - `Metric.nathansonProdTerm`, `Metric.nathansonProdTerm_def`, `Metric.nathansonProdTerm_nonneg`,
    `Metric.nathansonProdTerm_le_half_pow`, `Metric.nathansonProdDist`,
    `Metric.nathansonProdDist_def`, `Metric.summable_nathansonProdTerm`,
    `Metric.nathansonProdTerm_le_dist`, `Metric.nathansonProdDist_triangle`,
    `Metric.nathansonProdDist_update_right`, `Metric.nathansonProdDist_update_self`: summability,
    coordinate lower bounds, triangle inequality, and single-coordinate update formulas for $D$.
  - `Metric.nathansonProdMetricSpace`, `Metric.nathansonProdMetricSpace_dist`,
    `Metric.nathansonProdMetricSpace_toUniformSpace`,
    `Metric.nathansonProdMetricSpace_toTopologicalSpace`,
    `Metric.nathansonProdDist_le_one_of_forall_isBounded`,
    `Metric.isBounded_univ_nathansonProdMetricSpace_of_forall_isBounded`,
    `Metric.isIsometricVAdd_nathansonProdMetricSpace`: the compatible `MetricSpace` structure on
    $\prod_k X_k$, unit diameter bound when all factors are bounded, and preservation of isometric
    additive actions.
- **Roundness of countable products**:
  - `Metric.isRound_nathansonProdMetricSpace_iff`: $(X, D)$ is round if and only if $(X_k, d_k)$ is
    round for every $k$.
  - `TopologicalSpace.isMetricallyRound_pi`: any countable product of metrically round topological
    spaces is metrically round.
- **Sleekness of countable products and converse counterexample**:
  - `Metric.isSleek_nathansonProdMetricSpace_of_exists`,
    `Metric.isSleek_nathansonProdMetricSpace_of_forall`: $(X, D)$ is sleek whenever at least one
    factor (in particular, every factor) is sleek.
  - `Metric.ShrinkRealFactor`, `Metric.SleekProdFactor`, `Metric.isBounded_univ_sleekProdFactor`,
    `Metric.diam_univ_sleekProdFactor`, `Metric.not_isSleek_sleekProdFactor_zero`,
    `Metric.isSleek_nathansonProdMetricSpace_sleekProdFactor`,
    `Metric.not_forall_isSleek_of_isSleek_nathansonProdMetricSpace`: the explicit counterexample
    $\{0, 1\} \times \prod_{k \ge 1} (\mathbb{R}, d')$ showing that sleekness of $(X, D)$ does not
    require every factor to be sleek.
  - `TopologicalSpace.isMetricallySleek_pi_of_forall`,
    `TopologicalSpace.isMetricallySleek_pi_of_exists`: countable product permanence of metric
    sleekness under universal topological sleekness or a single sleek factor in a countable family
    of nontrivial metric spaces.

## Source correspondence

- Section 1, Theorem D (`\label{Na4}`) and equation (`\label{ee1}`, lines 135–141):
  `Metric.nathansonScale`, `Metric.nathansonProdDist`, `Metric.nathansonProdMetricSpace`,
  `Metric.isRound_nathansonProdMetricSpace_iff`.
- Section 2, Theorem 11 (`\label{th3}`, lines 306–384) and equations (`\label{ee2}`, `\label{ee3}`):
  `Metric.isSleek_nathansonProdMetricSpace_of_forall`, `Metric.ShrinkRealFactor`,
  `Metric.SleekProdFactor`, `Metric.diam_univ_sleekProdFactor`,
  `Metric.not_isSleek_sleekProdFactor_zero`,
  `Metric.isSleek_nathansonProdMetricSpace_sleekProdFactor`,
  `Metric.not_forall_isSleek_of_isSleek_nathansonProdMetricSpace`.
- Section 2, Corollary 12 (lines 385–390) and remark on round spaces (line 391):
  `TopologicalSpace.isMetricallySleek_pi_of_forall`, `TopologicalSpace.isMetricallyRound_pi`.
- Section 2, Theorem 13 (`\label{th3G}`, lines 394–412):
  `Metric.isSleek_nathansonProdMetricSpace_of_exists`.
- Section 2, Corollary 14 (lines 413–416):
  `TopologicalSpace.isMetricallySleek_pi_of_exists`.

## Formalization notes

As in `Defs.lean`, results using the paper's standing convention that each metric factor has
at least two points (line 97, needed so $\mathrm{diam}(X_k) > 0$ for bounded factors and so sleek
factors have no isolated points) carry `[∀ k, Nontrivial (X k)]` explicitly, while the topological
product permanence theorems `TopologicalSpace.isMetricallyRound_pi` and
`TopologicalSpace.isMetricallySleek_pi_of_forall` hold unconditionally for arbitrary countable
families.
-/

@[expose] public section

open Set Filter Metric
open scoped Topology Uniformity

namespace Papers.arxiv_2108_11203

/-! ### Private Helpers for Shrunk Bounded Metrics and Series -/

section PrivateHelpers

private lemma isSleek_boundedShrinkMetricSpace_aux {X : Type*} [instM : MetricSpace X]
    [hS : Metric.IsSleek X] : @Metric.IsSleek X (Metric.boundedShrinkMetricSpace X) := by
  rw [@Metric.isSleek_iff_forall_ne_accPt_compl_closedBall X (Metric.boundedShrinkMetricSpace X)]
  intro x y hxy
  have hcball :
      @Metric.closedBall X (Metric.boundedShrinkMetricSpace X).toPseudoMetricSpace x
        (@Dist.dist X (Metric.boundedShrinkMetricSpace X).toDist x y) =
      @Metric.closedBall X instM.toPseudoMetricSpace x (dist x y) := by
    ext z
    rw [@Metric.mem_closedBall X (Metric.boundedShrinkMetricSpace X).toPseudoMetricSpace,
      @Metric.mem_closedBall X instM.toPseudoMetricSpace,
      Metric.boundedShrinkMetricSpace_dist, Metric.boundedShrinkMetricSpace_dist,
      Metric.boundedShrinkDist_le_iff]
  change @AccPt X instM.toUniformSpace.toTopologicalSpace y
    (𝓟 (@Metric.closedBall X (Metric.boundedShrinkMetricSpace X).toPseudoMetricSpace x
      (@Dist.dist X (Metric.boundedShrinkMetricSpace X).toDist x y))ᶜ)
  rw [hcball]
  exact (@Metric.isSleek_iff_forall_ne_accPt_compl_closedBall X instM).mp hS hxy

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  have h : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 : ℝ) / 2 / 2 ^ k := by
    ext k; rw [pow_succ, div_pow, one_pow]; ring
  rw [h]
  exact summable_geometric_two' 1

private lemma tsum_half_pow_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  have h : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 : ℝ) / 2 / 2 ^ k := by
    ext k; rw [pow_succ, div_pow, one_pow]; ring
  rw [h]
  exact tsum_geometric_two' 1

private lemma accPt_compl_closedBall_of_seq {Y : Type*} (m : MetricSpace Y) {x y : Y}
    (ξ : ℕ → Y)
    (htend : Tendsto (fun n ↦ @Dist.dist Y m.toDist (ξ n) y) atTop (𝓝 0))
    (hgt : ∀ n : ℕ, @Dist.dist Y m.toDist x y < @Dist.dist Y m.toDist x (ξ n)) :
    @AccPt Y m.toUniformSpace.toTopologicalSpace y
      (𝓟 (@Metric.closedBall Y m.toPseudoMetricSpace x (@Dist.dist Y m.toDist x y))ᶜ) := by
  let _ : MetricSpace Y := m
  have hξ : Tendsto ξ atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.mpr htend
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hξ hU)
  refine ⟨ξ N, ⟨hN N le_rfl, ?_⟩, ?_⟩
  · rw [mem_compl_iff, Metric.mem_closedBall', not_le]
    exact hgt N
  · intro heq
    have hd : dist x (ξ N) = dist x y := by rw [heq]
    exact (hgt N).ne' hd

end PrivateHelpers

/-! ### Nathanson's Scale Factor and Countable Product Metric -/

namespace Metric

/-- Nathanson's per-factor scale factor: `Metric.diam (Set.univ : Set X)` if `X` is bounded, and
`1` if `X` is unbounded. -/
noncomputable def nathansonScale (X : Type*) [MetricSpace X] : ℝ := by
  classical
  exact if Bornology.IsBounded (Set.univ : Set X) then Metric.diam (Set.univ : Set X) else 1

/-- Definitional unfolding of `Metric.nathansonScale`. -/
theorem nathansonScale_def (X : Type*) [MetricSpace X]
    [Decidable (Bornology.IsBounded (Set.univ : Set X))] :
    nathansonScale X =
      if Bornology.IsBounded (Set.univ : Set X) then Metric.diam (Set.univ : Set X) else 1 := by
  unfold nathansonScale
  congr

section NathansonScaleAPI

variable {X : Type*} [MetricSpace X]

/-- On a bounded metric space, `Metric.nathansonScale X` equals `Metric.diam Set.univ`. -/
theorem nathansonScale_of_isBounded (h : Bornology.IsBounded (Set.univ : Set X)) :
    nathansonScale X = Metric.diam (Set.univ : Set X) := by
  simp [nathansonScale, h]

/-- On an unbounded metric space, `Metric.nathansonScale X` equals `1`. -/
theorem nathansonScale_of_not_isBounded (h : ¬ Bornology.IsBounded (Set.univ : Set X)) :
    nathansonScale X = 1 := by
  simp [nathansonScale, h]

/-- Nonnegativity of `Metric.nathansonScale X`. -/
theorem nathansonScale_nonneg : 0 ≤ nathansonScale X := by
  by_cases hb : Bornology.IsBounded (Set.univ : Set X)
  · rw [nathansonScale_of_isBounded hb]
    exact Metric.diam_nonneg
  · rw [nathansonScale_of_not_isBounded hb]
    exact zero_le_one

/-- Strict positivity of `Metric.nathansonScale X` on any nontrivial metric space. -/
theorem nathansonScale_pos [Nontrivial X] : 0 < nathansonScale X := by
  by_cases hb : Bornology.IsBounded (Set.univ : Set X)
  · rw [nathansonScale_of_isBounded hb]
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    exact (dist_pos.mpr hab).trans_le (Metric.dist_le_diam_of_mem hb (mem_univ a) (mem_univ b))
  · rw [nathansonScale_of_not_isBounded hb]
    exact zero_lt_one

/-- On a nontrivial bounded metric space, normalizing any pairwise distance by
`Metric.nathansonScale X` yields a value at most `1`. -/
theorem dist_div_nathansonScale_le_one [Nontrivial X] (hb : Bornology.IsBounded (Set.univ : Set X))
    (x y : X) : dist x y / nathansonScale X ≤ 1 := by
  rw [div_le_one nathansonScale_pos, nathansonScale_of_isBounded hb]
  exact Metric.dist_le_diam_of_mem hb (mem_univ x) (mem_univ y)

end NathansonScaleAPI

/-- The `k`-th weighted coordinate term `dist (x k) (y k) / (nathansonScale (X k) * 2 ^ (k + 1))`
in Nathanson's countable product distance. -/
noncomputable def nathansonProdTerm {X : ℕ → Type*} [∀ k, MetricSpace (X k)]
    (x y : ∀ k, X k) (k : ℕ) : ℝ :=
  dist (x k) (y k) / (nathansonScale (X k) * (2 : ℝ) ^ (k + 1))

/-- Nathanson's countable product distance `∑' k : ℕ, nathansonProdTerm x y k`. -/
noncomputable def nathansonProdDist {X : ℕ → Type*} [∀ k, MetricSpace (X k)]
    (x y : ∀ k, X k) : ℝ :=
  ∑' k : ℕ, nathansonProdTerm x y k

section NathansonProdBasic

variable {X : ℕ → Type*} [∀ k, MetricSpace (X k)]

/-- Definitional unfolding of `Metric.nathansonProdTerm`. -/
theorem nathansonProdTerm_def (x y : ∀ k, X k) (k : ℕ) :
    nathansonProdTerm x y k = dist (x k) (y k) / (nathansonScale (X k) * (2 : ℝ) ^ (k + 1)) := rfl

/-- Definitional unfolding of `Metric.nathansonProdDist`. -/
theorem nathansonProdDist_def (x y : ∀ k, X k) :
    nathansonProdDist x y = ∑' k : ℕ, nathansonProdTerm x y k := rfl

/-- Self-distance vanishes in every coordinate term `Metric.nathansonProdTerm`. -/
@[simp, grind =]
theorem nathansonProdTerm_self (x : ∀ k, X k) (k : ℕ) : nathansonProdTerm x x k = 0 := by
  simp [nathansonProdTerm]

/-- Symmetry of `Metric.nathansonProdTerm`. -/
theorem nathansonProdTerm_comm (x y : ∀ k, X k) (k : ℕ) :
    nathansonProdTerm x y k = nathansonProdTerm y x k := by
  simp only [nathansonProdTerm, dist_comm]

/-- Nonnegativity of each coordinate term `Metric.nathansonProdTerm x y k`. -/
theorem nathansonProdTerm_nonneg (x y : ∀ k, X k) (k : ℕ) : 0 ≤ nathansonProdTerm x y k :=
  div_nonneg dist_nonneg (mul_nonneg nathansonScale_nonneg (by positivity))

/-- Self-distance vanishes under `Metric.nathansonProdDist`. -/
@[simp, grind =]
theorem nathansonProdDist_self (x : ∀ k, X k) : nathansonProdDist x x = 0 := by
  simp [nathansonProdDist]

/-- Symmetry of `Metric.nathansonProdDist`. -/
theorem nathansonProdDist_comm (x y : ∀ k, X k) :
    nathansonProdDist x y = nathansonProdDist y x := by
  simp only [nathansonProdDist, nathansonProdTerm_comm]

/-- Nonnegativity of `Metric.nathansonProdDist`. -/
theorem nathansonProdDist_nonneg (x y : ∀ k, X k) : 0 ≤ nathansonProdDist x y :=
  tsum_nonneg (nathansonProdTerm_nonneg x y)

/-- Distance from a single-coordinate update `Function.update y i w` to `y` under
`Metric.nathansonProdDist`. -/
theorem nathansonProdDist_update_self [DecidableEq ℕ] (y : ∀ k, X k) (i : ℕ) (w : X i) :
    nathansonProdDist (Function.update y i w) y =
      dist w (y i) / (nathansonScale (X i) * (2 : ℝ) ^ (i + 1)) := by
  rw [nathansonProdDist, tsum_eq_single i]
  · simp [nathansonProdTerm]
  · intro k hk
    simp [nathansonProdTerm, Function.update_of_ne hk]

end NathansonProdBasic

section NathansonProdSummable

variable {X : ℕ → Type*} [∀ k, MetricSpace (X k)] [∀ k, Nontrivial (X k)]

/-- On any bounded factor `X k`, the `k`-th term of Nathanson's product distance is at most
`(1 / 2) ^ (k + 1)`. -/
theorem nathansonProdTerm_le_half_pow {x y : ∀ k, X k} {k : ℕ}
    (hb : Bornology.IsBounded (Set.univ : Set (X k))) :
    nathansonProdTerm x y k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  have hrew : nathansonProdTerm x y k =
      (dist (x k) (y k) / nathansonScale (X k)) * ((1 / 2 : ℝ) ^ (k + 1)) := by
    rw [nathansonProdTerm, one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
  rw [hrew]
  exact mul_le_of_le_one_left (by positivity) (dist_div_nathansonScale_le_one hb (x k) (y k))

/-- When all but finitely many factors `X k` are bounded, the coordinate series
`Metric.nathansonProdTerm x y` is summable for every `x, y`. -/
theorem summable_nathansonProdTerm
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) (x y : ∀ k, X k) :
    Summable (nathansonProdTerm x y) := by
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine Summable.of_norm_bounded_eventually_nat summable_half_pow_succ ?_
  rw [eventually_atTop]
  refine ⟨M + 1, fun k hk ↦ ?_⟩
  have hb : Bornology.IsBounded (Set.univ : Set (X k)) := by
    by_contra hnb
    exact (Nat.lt_succ_self M).not_ge (hk.trans (hM hnb))
  rw [Real.norm_of_nonneg (nathansonProdTerm_nonneg x y k)]
  exact nathansonProdTerm_le_half_pow hb

/-- Each coordinate term is bounded above by the total distance `Metric.nathansonProdDist x y`. -/
theorem nathansonProdTerm_le_dist
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) (x y : ∀ k, X k)
    (k : ℕ) : nathansonProdTerm x y k ≤ nathansonProdDist x y :=
  (summable_nathansonProdTerm hfin x y).le_tsum k fun j _ ↦ nathansonProdTerm_nonneg x y j

/-- Single-coordinate update difference formula for `Metric.nathansonProdDist`. -/
theorem nathansonProdDist_update_right [DecidableEq ℕ]
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) (x y : ∀ k, X k)
    (i : ℕ) (w : X i) :
    nathansonProdDist x (Function.update y i w) - nathansonProdDist x y =
      (dist (x i) w - dist (x i) (y i)) / (nathansonScale (X i) * (2 : ℝ) ^ (i + 1)) := by
  rw [nathansonProdDist, nathansonProdDist,
    ← (summable_nathansonProdTerm hfin x (Function.update y i w)).tsum_sub
      (summable_nathansonProdTerm hfin x y),
    tsum_eq_single i]
  · simp [nathansonProdTerm, sub_div]
  · intro k hk
    simp [nathansonProdTerm, Function.update_of_ne hk]

/-- Triangle inequality for `Metric.nathansonProdDist` when all but finitely many factors are
bounded. -/
theorem nathansonProdDist_triangle
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) (x y z : ∀ k, X k) :
    nathansonProdDist x z ≤ nathansonProdDist x y + nathansonProdDist y z := by
  have hs_xz := summable_nathansonProdTerm hfin x z
  have hs_xy := summable_nathansonProdTerm hfin x y
  have hs_yz := summable_nathansonProdTerm hfin y z
  rw [nathansonProdDist, nathansonProdDist, nathansonProdDist, ← hs_xy.tsum_add hs_yz]
  refine hs_xz.tsum_le_tsum (fun k ↦ ?_) (hs_xy.add hs_yz)
  simp only [nathansonProdTerm, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle (x k) (y k) (z k))
    (mul_nonneg nathansonScale_nonneg (by positivity))

variable (X) in
/-- Nathanson's countable product `MetricSpace` structure on `∀ k : ℕ, X k` when all but finitely
many factors `X k` are bounded, sharing the product `UniformSpace` and product topology. -/
@[instance_reducible]
noncomputable def nathansonProdMetricSpace
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) :
    MetricSpace (∀ k, X k) where
  dist := nathansonProdDist
  dist_self := nathansonProdDist_self
  dist_comm := nathansonProdDist_comm
  dist_triangle := nathansonProdDist_triangle hfin
  edist x y := ENNReal.ofReal (nathansonProdDist x y)
  edist_dist _ _ := rfl
  toUniformSpace := Pi.uniformSpace X
  uniformity_dist := by
    rw [Pi.uniformity]
    refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf fun i ↦ ?_)
    · obtain ⟨M₀, hM₀⟩ := hfin.bddAbove
      have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htend (gt_mem_nhds (half_pos hε)))
      let N : ℕ := max (M₀ + 1) (max M₁ 1)
      have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_right M₁ 1).trans (le_max_right _ _))
      have hN_pos_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hN_M₀ : M₀ + 1 ≤ N := le_max_left _ _
      have hN_M₁ : M₁ ≤ N := (le_max_left M₁ 1).trans (le_max_right _ _)
      have htail_pow : (1 / 2 : ℝ) ^ N < ε / 2 := hM₁ N hN_M₁
      let S : ℕ → Set ((∀ k, X k) × (∀ k, X k)) := fun k ↦
        {p | dist (p.1 k) (p.2 k) <
          (ε / (2 * N)) * (nathansonScale (X k) * (2 : ℝ) ^ (k + 1))}
      have hS_mem : ∀ k ∈ Finset.range N, S k ∈
          ⨅ j : ℕ, Filter.comap (fun a : (∀ k, X k) × (∀ k, X k) ↦ (a.1 j, a.2 j)) (𝓤 (X j)) := by
        intro k _
        have hδ : 0 < (ε / (2 * N)) * (nathansonScale (X k) * (2 : ℝ) ^ (k + 1)) :=
          mul_pos (div_pos hε (by positivity)) (mul_pos nathansonScale_pos (by positivity))
        exact mem_iInf_of_mem k (mem_comap.mpr ⟨{q | dist q.1 q.2 < _},
          Metric.dist_mem_uniformity hδ, Subset.rfl⟩)
      have hInter : (⋂ k ∈ Finset.range N, S k) ∈
          ⨅ j : ℕ, Filter.comap (fun a : (∀ k, X k) × (∀ k, X k) ↦ (a.1 j, a.2 j)) (𝓤 (X j)) :=
        (biInter_finset_mem (Finset.range N)).mpr hS_mem
      rw [le_principal_iff]
      refine mem_of_superset hInter ?_
      rintro ⟨x, y⟩ hxy
      simp only [mem_iInter, Finset.mem_range, S, mem_ofPred_eq] at hxy ⊢
      have hs := summable_nathansonProdTerm hfin x y
      rw [nathansonProdDist, ← hs.sum_add_tsum_nat_add N]
      have hpref : ∑ k ∈ Finset.range N, nathansonProdTerm x y k < ε / 2 := by
        have hlt : ∀ k ∈ Finset.range N, nathansonProdTerm x y k < ε / (2 * N) := by
          intro k hk
          have hscale : 0 < nathansonScale (X k) * (2 : ℝ) ^ (k + 1) :=
            mul_pos nathansonScale_pos (by positivity)
          rw [nathansonProdTerm, div_lt_iff₀ hscale]
          exact hxy k (Finset.mem_range.mp hk)
        calc
          ∑ k ∈ Finset.range N, nathansonProdTerm x y k
            < ∑ _k ∈ Finset.range N, (ε / (2 * N)) :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN_pos.ne') hlt
          _ = N * (ε / (2 * N)) := by simp
          _ = ε / 2 := by field_simp
      have htail : (∑' j : ℕ, nathansonProdTerm x y (j + N)) ≤ (1 / 2 : ℝ) ^ N := by
        have hs_shift : Summable (fun j : ℕ ↦ nathansonProdTerm x y (j + N)) :=
          (summable_nat_add_iff N).mpr hs
        have hs_geom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + 1)) :=
          summable_half_pow_succ.mul_left ((1 / 2 : ℝ) ^ N)
        calc
          (∑' j : ℕ, nathansonProdTerm x y (j + N))
            ≤ ∑' j : ℕ, ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + 1)) := by
              refine hs_shift.tsum_le_tsum (fun j ↦ ?_) hs_geom
              have hb : Bornology.IsBounded (Set.univ : Set (X (j + N))) := by
                by_contra hnb
                exact (Nat.lt_succ_self M₀).not_ge
                  ((hN_M₀.trans (Nat.le_add_left N j)).trans (hM₀ hnb))
              exact (nathansonProdTerm_le_half_pow hb).trans_eq (by ring)
          _ = (1 / 2 : ℝ) ^ N * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) := tsum_mul_left
          _ = (1 / 2 : ℝ) ^ N := by rw [tsum_half_pow_succ, mul_one]
      linarith
    · simp only [PseudoMetricSpace.uniformity_dist, comap_iInf, comap_principal]
      refine le_iInf₂ fun δ hδ ↦ ?_
      have hscale : 0 < nathansonScale (X i) * (2 : ℝ) ^ (i + 1) :=
        mul_pos nathansonScale_pos (by positivity)
      refine iInf₂_le_of_le (δ / (nathansonScale (X i) * (2 : ℝ) ^ (i + 1)))
        (div_pos hδ hscale) ?_
      rw [principal_mono]
      rintro ⟨x, y⟩ hxy
      simp only [preimage_ofPred_eq, mem_ofPred_eq] at hxy ⊢
      have hterm := (nathansonProdTerm_le_dist hfin x y i).trans_lt hxy
      rwa [nathansonProdTerm, div_lt_div_iff_of_pos_right hscale] at hterm
  eq_of_dist_eq_zero {x y} h := by
    funext i
    have hle : nathansonProdTerm x y i ≤ 0 := h ▸ nathansonProdTerm_le_dist hfin x y i
    have heq : nathansonProdTerm x y i = 0 :=
      le_antisymm hle (nathansonProdTerm_nonneg x y i)
    have hscale : nathansonScale (X i) * (2 : ℝ) ^ (i + 1) ≠ 0 :=
      (mul_pos nathansonScale_pos (by positivity)).ne'
    rw [nathansonProdTerm, div_eq_zero_iff] at heq
    exact eq_of_dist_eq_zero (heq.resolve_right hscale)

/-- Evaluation of `dist` in `Metric.nathansonProdMetricSpace X hfin`. -/
@[simp, grind =]
theorem nathansonProdMetricSpace_dist
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) (x y : ∀ k, X k) :
    @Dist.dist (∀ k, X k) (nathansonProdMetricSpace X hfin).toDist x y = nathansonProdDist x y :=
  rfl

variable (X) in
/-- `Metric.nathansonProdMetricSpace X hfin` induces the product `UniformSpace`. -/
@[simp]
theorem nathansonProdMetricSpace_toUniformSpace
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) :
    (nathansonProdMetricSpace X hfin).toUniformSpace = Pi.uniformSpace X := rfl

variable (X) in
/-- `Metric.nathansonProdMetricSpace X hfin` induces the product topology `Pi.topologicalSpace`. -/
@[simp]
theorem nathansonProdMetricSpace_toTopologicalSpace
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) :
    (nathansonProdMetricSpace X hfin).toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace := rfl

/-- When every factor `X k` is bounded, `Metric.nathansonProdDist x y ≤ 1` for all `x, y`. -/
theorem nathansonProdDist_le_one_of_forall_isBounded
    (hb : ∀ k, Bornology.IsBounded (Set.univ : Set (X k))) (x y : ∀ k, X k) :
    nathansonProdDist x y ≤ 1 := by
  have hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite :=
    Set.finite_empty.subset fun k hk ↦ hk (hb k)
  calc
    nathansonProdDist x y
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
        (summable_nathansonProdTerm hfin x y).tsum_le_tsum
          (fun k ↦ nathansonProdTerm_le_half_pow (hb k)) summable_half_pow_succ
    _ = 1 := tsum_half_pow_succ

/-- When every factor `X k` is bounded, the ambient product `Set.univ` is bounded in
`Metric.nathansonProdMetricSpace X hfin`. -/
theorem isBounded_univ_nathansonProdMetricSpace_of_forall_isBounded
    (hb : ∀ k, Bornology.IsBounded (Set.univ : Set (X k)))
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) :
    @Bornology.IsBounded (∀ k, X k) (nathansonProdMetricSpace X hfin).toBornology Set.univ := by
  rw [@Metric.isBounded_iff (∀ k, X k) (nathansonProdMetricSpace X hfin).toPseudoMetricSpace]
  exact ⟨1, fun x _ y _ ↦ nathansonProdDist_le_one_of_forall_isBounded hb x y⟩

/-- Coordinatewise isometric additive actions induce an isometric additive action on
`Metric.nathansonProdMetricSpace X hfin`. -/
theorem isIsometricVAdd_nathansonProdMetricSpace [∀ k, VAdd (X k) (X k)]
    [∀ k, IsIsometricVAdd (X k) (X k)]
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) :
    @IsIsometricVAdd (∀ k, X k) (∀ k, X k)
      (nathansonProdMetricSpace X hfin).toPseudoEMetricSpace _ :=
  @IsIsometricVAdd.mk (∀ k, X k) (∀ k, X k)
    (nathansonProdMetricSpace X hfin).toPseudoEMetricSpace _ fun c ↦
    @Isometry.of_dist_eq (∀ k, X k) (∀ k, X k)
      (nathansonProdMetricSpace X hfin).toPseudoMetricSpace
      (nathansonProdMetricSpace X hfin).toPseudoMetricSpace (c +ᵥ ·) fun x y ↦ by
      simp only [nathansonProdMetricSpace_dist, nathansonProdDist, nathansonProdTerm,
        Pi.vadd_apply', (isometry_vadd (X _) (c _)).dist_eq]

/-! ### Roundness of Countable Products -/

/-- Nathanson's countable product metric space `(∀ k, X k, D)` is round if and only if every
factor `X k` is round. -/
theorem isRound_nathansonProdMetricSpace_iff
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) :
    @Metric.IsRound (∀ k, X k) (nathansonProdMetricSpace X hfin) ↔
      ∀ k : ℕ, Metric.IsRound (X k) := by
  classical
  let m := nathansonProdMetricSpace X hfin
  constructor
  · intro hRound i
    by_contra hnot
    obtain ⟨U_i, hUi, a_i, ha_i, b_i, hb_i, hmin_i⟩ :=
      Metric.not_isRound_iff_exists_isOpen_isMinOn.mp hnot
    let c : ∀ k, X k := fun k ↦ (exists_pair_ne (X k)).choose
    let U : Set (∀ k, X k) := {z | z i ∈ U_i}
    have hUo : @IsOpen (∀ k, X k) m.toUniformSpace.toTopologicalSpace U :=
      hUi.preimage (continuous_apply i)
    let a : ∀ k, X k := Function.update c i a_i
    let b : ∀ k, X k := Function.update c i b_i
    have haU : a ∈ Uᶜ := by simpa [U, a] using ha_i
    have hbU : b ∈ U := by simpa [U, b] using hb_i
    have hab_dist : nathansonProdDist a b =
        dist a_i b_i / (nathansonScale (X i) * (2 : ℝ) ^ (i + 1)) := by
      rw [nathansonProdDist, tsum_eq_single i]
      · simp [nathansonProdTerm, a, b]
      · intro k hk
        simp [nathansonProdTerm, a, b, Function.update_of_ne hk]
    have hmin : IsMinOn (@Dist.dist (∀ k, X k) m.toDist a) U b := by
      intro z hz
      simp only [nathansonProdMetricSpace_dist]
      rw [hab_dist]
      have hle_i : dist a_i b_i ≤ dist (a i) (z i) := by
        simpa [a] using hmin_i hz
      have hterm : dist a_i b_i / (nathansonScale (X i) * (2 : ℝ) ^ (i + 1)) ≤
          nathansonProdTerm a z i :=
        div_le_div_of_nonneg_right hle_i (mul_nonneg nathansonScale_nonneg (by positivity))
      exact hterm.trans (nathansonProdTerm_le_dist hfin a z i)
    exact (@Metric.not_isRound_iff_exists_isOpen_isMinOn (∀ k, X k) m).mpr
      ⟨U, hUo, a, haU, b, hbU, hmin⟩ hRound
  · intro hAll
    rw [@Metric.isRound_iff_forall_ne_mem_closure_ball (∀ k, X k) m]
    intro x y hxy
    obtain ⟨i, hxy_i⟩ := Function.ne_iff.mp hxy
    have hy_cl : y i ∈ closure (Metric.ball (x i) (dist (x i) (y i))) :=
      (Metric.isRound_iff_forall_ne_mem_closure_ball.mp (hAll i)) hxy_i
    rw [@Metric.mem_closure_iff (∀ k, X k) m.toPseudoMetricSpace]
    intro ε hε
    have hscale : 0 < nathansonScale (X i) * (2 : ℝ) ^ (i + 1) :=
      mul_pos nathansonScale_pos (by positivity)
    obtain ⟨w, hwb, hwy⟩ := Metric.mem_closure_iff.mp hy_cl
      (ε * (nathansonScale (X i) * (2 : ℝ) ^ (i + 1))) (mul_pos hε hscale)
    refine ⟨Function.update y i w, ?_, ?_⟩
    · rw [@Metric.mem_ball' (∀ k, X k) m.toPseudoMetricSpace, nathansonProdMetricSpace_dist,
        nathansonProdMetricSpace_dist, ← sub_lt_zero, nathansonProdDist_update_right hfin x y i w]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (Metric.mem_ball'.mp hwb)) hscale
    · rw [nathansonProdMetricSpace_dist, nathansonProdDist_comm,
        nathansonProdDist_update_self y i w, div_lt_iff₀ hscale, dist_comm]
      exact hwy

/-! ### Sleekness of Countable Products -/

/-- If at least one factor `X k` of a countable family of nontrivial metric spaces (with all but
finitely many bounded) is sleek, then Nathanson's countable product metric space `(∀ k, X k, D)`
is sleek. -/
theorem isSleek_nathansonProdMetricSpace_of_exists
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite)
    (h : ∃ k : ℕ, Metric.IsSleek (X k)) :
    @Metric.IsSleek (∀ k, X k) (nathansonProdMetricSpace X hfin) := by
  classical
  let m := nathansonProdMetricSpace X hfin
  obtain ⟨i, hi⟩ := h
  have _ : Metric.IsSleek (X i) := hi
  have hscale : 0 < nathansonScale (X i) * (2 : ℝ) ^ (i + 1) :=
    mul_pos nathansonScale_pos (by positivity)
  rw [@Metric.isSleek_iff_forall_ne_accPt_compl_closedBall (∀ k, X k) m]
  intro x y _
  by_cases hxy_i : x i = y i
  · obtain ⟨z, hz_ne, hz_tend⟩ := Metric.IsSleek.exists_seq_ne_tendsto (y i)
    refine accPt_compl_closedBall_of_seq m (fun n ↦ Function.update y i (z n)) ?_ (fun n ↦ ?_)
    · simp only [nathansonProdMetricSpace_dist, nathansonProdDist_update_self]
      simpa using (tendsto_iff_dist_tendsto_zero.mp hz_tend).div_const
        (nathansonScale (X i) * (2 : ℝ) ^ (i + 1))
    · simp only [nathansonProdMetricSpace_dist]
      rw [← sub_pos, nathansonProdDist_update_right hfin x y i (z n), hxy_i, dist_self, sub_zero,
        dist_comm]
      exact div_pos (dist_pos.mpr (hz_ne n)) hscale
  · obtain ⟨z, hz_tend, hz_gt⟩ := Metric.IsSleek.exists_seq_tendsto_and_dist_gt hxy_i
    refine accPt_compl_closedBall_of_seq m (fun n ↦ Function.update y i (z n)) ?_ (fun n ↦ ?_)
    · simp only [nathansonProdMetricSpace_dist, nathansonProdDist_update_self]
      simpa using (tendsto_iff_dist_tendsto_zero.mp hz_tend).div_const
        (nathansonScale (X i) * (2 : ℝ) ^ (i + 1))
    · simp only [nathansonProdMetricSpace_dist]
      rw [← sub_pos, nathansonProdDist_update_right hfin x y i (z n)]
      exact div_pos (sub_pos.mpr (hz_gt n)) hscale

/-- If every factor `X k` of a countable family of nontrivial metric spaces (with all but finitely
many bounded) is sleek, then Nathanson's countable product metric space `(∀ k, X k, D)` is sleek.
-/
theorem isSleek_nathansonProdMetricSpace_of_forall
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite)
    (h : ∀ k : ℕ, Metric.IsSleek (X k)) :
    @Metric.IsSleek (∀ k, X k) (nathansonProdMetricSpace X hfin) :=
  isSleek_nathansonProdMetricSpace_of_exists hfin ⟨0, h 0⟩

end NathansonProdSummable

/-! ### Counterexample to the Converse of Countable Product Sleekness -/

/-- Type copy of `ℝ` equipped with the equivalent bounded shrinking metric
`dist x y = |x - y| / (1 + |x - y|)` of diameter `1`. -/
@[ext]
structure ShrinkRealFactor where
  /-- Underlying real coordinate. -/
  val : ℝ

/-- `MetricSpace` structure on `Metric.ShrinkRealFactor` pulled back from
`Metric.boundedShrinkMetricSpace ℝ`. -/
noncomputable instance ShrinkRealFactor.instMetricSpace : MetricSpace ShrinkRealFactor :=
  MetricSpace.induced ShrinkRealFactor.val (fun _ _ h ↦ ShrinkRealFactor.ext h)
    (Metric.boundedShrinkMetricSpace ℝ)

/-- `Metric.ShrinkRealFactor` has at least two distinct points (`0` and `1`). -/
instance ShrinkRealFactor.instNontrivial : Nontrivial ShrinkRealFactor :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ShrinkRealFactor.val h)⟩

/-- `Metric.ShrinkRealFactor` is bounded. -/
theorem isBounded_univ_shrinkRealFactor :
    Bornology.IsBounded (Set.univ : Set ShrinkRealFactor) := by
  rw [Metric.isBounded_iff]
  exact ⟨1, fun x _ y _ ↦ (Metric.boundedShrinkDist_lt_one x.val y.val).le⟩

/-- `Metric.ShrinkRealFactor` has diameter `1`. -/
theorem diam_univ_shrinkRealFactor :
    Metric.diam (Set.univ : Set ShrinkRealFactor) = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦
    (Metric.boundedShrinkDist_lt_one x.val y.val).le) ?_
  by_contra! hlt
  set d := Metric.diam (Set.univ : Set ShrinkRealFactor) with hd_def
  have hd_nonneg : 0 ≤ d := Metric.diam_nonneg
  set r : ℝ := (d + 1) / 2 with hr_def
  have hr_pos : 0 < r := by linarith
  have hr_lt_one : r < 1 := by linarith
  have hd_lt_r : d < r := by linarith
  let y : ShrinkRealFactor := ⟨r / (1 - r)⟩
  let z0 : ShrinkRealFactor := ⟨0⟩
  have hdist : dist y z0 = r := by
    change Metric.boundedShrinkDist (r / (1 - r)) 0 = r
    have hpos : 0 < r / (1 - r) := div_pos hr_pos (sub_pos.mpr hr_lt_one)
    rw [Metric.boundedShrinkDist_def, Real.dist_eq, sub_zero, abs_of_pos hpos]
    have h1 : 1 - r ≠ 0 := (sub_pos.mpr hr_lt_one).ne'
    field_simp
    ring
  have hle : dist y z0 ≤ d :=
    Metric.dist_le_diam_of_mem isBounded_univ_shrinkRealFactor (mem_univ y) (mem_univ z0)
  linarith

/-- `Metric.ShrinkRealFactor` is a sleek metric space. -/
theorem isSleek_shrinkRealFactor : Metric.IsSleek ShrinkRealFactor := by
  let e : @IsometryEquiv ShrinkRealFactor ℝ ShrinkRealFactor.instMetricSpace.toPseudoEMetricSpace
      (Metric.boundedShrinkMetricSpace ℝ).toPseudoEMetricSpace :=
    @IsometryEquiv.mk ShrinkRealFactor ℝ ShrinkRealFactor.instMetricSpace.toPseudoEMetricSpace
      (Metric.boundedShrinkMetricSpace ℝ).toPseudoEMetricSpace
      ⟨ShrinkRealFactor.val, ShrinkRealFactor.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ _ ↦ rfl
  exact (@IsometryEquiv.isSleek_iff ShrinkRealFactor ℝ _ (Metric.boundedShrinkMetricSpace ℝ) e).mpr
    isSleek_boundedShrinkMetricSpace_aux

/-- The countable family of metric spaces `{0, 1}` at index `0` and `Metric.ShrinkRealFactor` at
every positive index `k + 1`. -/
def SleekProdFactor : ℕ → Type
  | 0 => ↥({0, 1} : Set ℝ)
  | _ + 1 => ShrinkRealFactor

/-- Index `0` of `Metric.SleekProdFactor` is the two-point subspace `({0, 1} : Set ℝ)`. -/
theorem sleekProdFactor_zero : SleekProdFactor 0 = ↥({0, 1} : Set ℝ) := rfl

/-- Every positive index `k + 1` of `Metric.SleekProdFactor` is `Metric.ShrinkRealFactor`. -/
theorem sleekProdFactor_succ (k : ℕ) : SleekProdFactor (k + 1) = ShrinkRealFactor := rfl

/-- Factorwise `MetricSpace` instance on `Metric.SleekProdFactor`. -/
noncomputable instance instMetricSpaceSleekProdFactor : ∀ k, MetricSpace (SleekProdFactor k)
  | 0 => inferInstanceAs (MetricSpace ↥({0, 1} : Set ℝ))
  | _ + 1 => inferInstanceAs (MetricSpace ShrinkRealFactor)

/-- Every factor `Metric.SleekProdFactor k` has at least two points. -/
instance instNontrivialSleekProdFactor : ∀ k, Nontrivial (SleekProdFactor k)
  | 0 => ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  | _ + 1 => inferInstanceAs (Nontrivial ShrinkRealFactor)

/-- Every factor `Metric.SleekProdFactor k` is bounded. -/
theorem isBounded_univ_sleekProdFactor :
    ∀ k, Bornology.IsBounded (Set.univ : Set (SleekProdFactor k))
  | 0 => by
      change Bornology.IsBounded (Set.univ : Set ↥({0, 1} : Set ℝ))
      rw [Metric.isBounded_iff]
      refine ⟨1, fun x _ y _ ↦ ?_⟩
      change |x.1 - y.1| ≤ 1
      rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;>
        · rw [hx, hy]; norm_num
  | _ + 1 => isBounded_univ_shrinkRealFactor

/-- Every factor `Metric.SleekProdFactor k` has diameter `1`. -/
theorem diam_univ_sleekProdFactor :
    ∀ k, Metric.diam (Set.univ : Set (SleekProdFactor k)) = 1
  | 0 => by
      change Metric.diam (Set.univ : Set ↥({0, 1} : Set ℝ)) = 1
      refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_) ?_
      · change |x.1 - y.1| ≤ 1
        rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;>
          · rw [hx, hy]; norm_num
      · let a : ↥({0, 1} : Set ℝ) := ⟨0, Or.inl rfl⟩
        let b : ↥({0, 1} : Set ℝ) := ⟨1, Or.inr rfl⟩
        have hb0 : Bornology.IsBounded (Set.univ : Set ↥({0, 1} : Set ℝ)) :=
          isBounded_univ_sleekProdFactor 0
        have hab : dist a b = 1 := by
          change |(0 : ℝ) - 1| = 1
          norm_num
        have hle := Metric.dist_le_diam_of_mem hb0 (mem_univ a) (mem_univ b)
        linarith
  | _ + 1 => diam_univ_shrinkRealFactor

/-- Finiteness (in fact emptiness) of the set of unbounded indices of `Metric.SleekProdFactor`. -/
theorem finite_not_isBounded_sleekProdFactor :
    {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (SleekProdFactor k))}.Finite :=
  Set.finite_empty.subset fun k hk ↦ hk (isBounded_univ_sleekProdFactor k)

/-- The `0`-th factor `({0, 1} : Set ℝ)` of `Metric.SleekProdFactor` is not sleek. -/
theorem not_isSleek_sleekProdFactor_zero : ¬ Metric.IsSleek (SleekProdFactor 0) := by
  change ¬ Metric.IsSleek ↥({0, 1} : Set ℝ)
  have hfin : ({0, 1} : Set ℝ).Finite := (Set.finite_singleton 1).insert 0
  have _ : CompactSpace ↥({0, 1} : Set ℝ) := isCompact_iff_compactSpace.mp hfin.isCompact
  have _ : Nontrivial ↥({0, 1} : Set ℝ) := instNontrivialSleekProdFactor 0
  exact Metric.not_isSleek_of_compactSpace

/-- Every positive-index factor `Metric.SleekProdFactor (k + 1)` is sleek. -/
theorem isSleek_sleekProdFactor_succ (k : ℕ) : Metric.IsSleek (SleekProdFactor (k + 1)) :=
  isSleek_shrinkRealFactor

/-- Nathanson's product metric space on `∀ k, Metric.SleekProdFactor k` is sleek. -/
theorem isSleek_nathansonProdMetricSpace_sleekProdFactor :
    @Metric.IsSleek (∀ k, SleekProdFactor k)
      (nathansonProdMetricSpace SleekProdFactor finite_not_isBounded_sleekProdFactor) :=
  isSleek_nathansonProdMetricSpace_of_exists finite_not_isBounded_sleekProdFactor
    ⟨1, isSleek_sleekProdFactor_succ 0⟩

/-- Sleekness of Nathanson's countable product metric space does not imply sleekness of every
coordinate factor. -/
theorem not_forall_isSleek_of_isSleek_nathansonProdMetricSpace :
    ∃ (X : ℕ → Type) (m : ∀ k, MetricSpace (X k)) (hn : ∀ k, Nontrivial (X k))
      (hfin : {k : ℕ | ¬ @Bornology.IsBounded (X k) (m k).toBornology Set.univ}.Finite),
      @Metric.IsSleek (∀ k, X k) (@nathansonProdMetricSpace X m hn hfin) ∧
        ¬ ∀ k : ℕ, @Metric.IsSleek (X k) (m k) :=
  ⟨SleekProdFactor, inferInstance, inferInstance, finite_not_isBounded_sleekProdFactor,
    isSleek_nathansonProdMetricSpace_sleekProdFactor,
    fun h ↦ not_isSleek_sleekProdFactor_zero (h 0)⟩

end Metric

/-! ### Topological Permanence Under Countable Products -/

section PrivateShrinkPiMetric

private noncomputable def shrinkPiDist {X : ℕ → Type*} [∀ k, MetricSpace (X k)]
    (x y : ∀ k, X k) : ℝ :=
  ∑' k : ℕ, Metric.boundedShrinkDist (x k) (y k) / (2 : ℝ) ^ (k + 1)

private lemma shrinkPiTerm_nonneg {X : ℕ → Type*} [∀ k, MetricSpace (X k)]
    (x y : ∀ k, X k) (k : ℕ) :
    0 ≤ Metric.boundedShrinkDist (x k) (y k) / (2 : ℝ) ^ (k + 1) :=
  div_nonneg (Metric.boundedShrinkDist_nonneg (x k) (y k)) (by positivity)

private lemma shrinkPiTerm_le_half_pow {X : ℕ → Type*} [∀ k, MetricSpace (X k)]
    (x y : ∀ k, X k) (k : ℕ) :
    Metric.boundedShrinkDist (x k) (y k) / (2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
  (div_le_div_of_nonneg_right (Metric.boundedShrinkDist_lt_one (x k) (y k)).le
    (by positivity)).trans_eq (by rw [div_pow, one_pow])

private lemma summable_shrinkPiTerm {X : ℕ → Type*} [∀ k, MetricSpace (X k)] (x y : ∀ k, X k) :
    Summable (fun k : ℕ ↦ Metric.boundedShrinkDist (x k) (y k) / (2 : ℝ) ^ (k + 1)) :=
  Summable.of_nonneg_of_le (shrinkPiTerm_nonneg x y) (shrinkPiTerm_le_half_pow x y)
    summable_half_pow_succ

private lemma shrinkPiTerm_le_dist {X : ℕ → Type*} [∀ k, MetricSpace (X k)]
    (x y : ∀ k, X k) (k : ℕ) :
    Metric.boundedShrinkDist (x k) (y k) / (2 : ℝ) ^ (k + 1) ≤ shrinkPiDist x y :=
  (summable_shrinkPiTerm x y).le_tsum k fun j _ ↦ shrinkPiTerm_nonneg x y j

private lemma shrinkPiDist_update_right {X : ℕ → Type*} [∀ k, MetricSpace (X k)] [DecidableEq ℕ]
    (x y : ∀ k, X k) (i : ℕ) (w : X i) :
    shrinkPiDist x (Function.update y i w) - shrinkPiDist x y =
      (Metric.boundedShrinkDist (x i) w - Metric.boundedShrinkDist (x i) (y i)) /
        (2 : ℝ) ^ (i + 1) := by
  rw [shrinkPiDist, shrinkPiDist,
    ← (summable_shrinkPiTerm x (Function.update y i w)).tsum_sub (summable_shrinkPiTerm x y),
    tsum_eq_single i]
  · simp [sub_div]
  · intro k hk; simp [Function.update_of_ne hk]

private lemma shrinkPiDist_update_self {X : ℕ → Type*} [∀ k, MetricSpace (X k)] [DecidableEq ℕ]
    (y : ∀ k, X k) (i : ℕ) (w : X i) :
    shrinkPiDist (Function.update y i w) y =
      Metric.boundedShrinkDist w (y i) / (2 : ℝ) ^ (i + 1) := by
  rw [shrinkPiDist, tsum_eq_single i]
  · simp
  · intro k hk; simp [Function.update_of_ne hk]

@[instance_reducible]
private noncomputable def shrinkPiMetricSpace (X : ℕ → Type*) [∀ k, MetricSpace (X k)] :
    MetricSpace (∀ k, X k) where
  dist := shrinkPiDist
  dist_self x := by simp [shrinkPiDist]
  dist_comm x y := by simp only [shrinkPiDist, Metric.boundedShrinkDist_comm]
  dist_triangle x y z := by
    have hs_xz := summable_shrinkPiTerm x z
    have hs_xy := summable_shrinkPiTerm x y
    have hs_yz := summable_shrinkPiTerm y z
    rw [shrinkPiDist, shrinkPiDist, shrinkPiDist, ← hs_xy.tsum_add hs_yz]
    refine hs_xz.tsum_le_tsum (fun k ↦ ?_) (hs_xy.add hs_yz)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Metric.boundedShrinkDist_triangle (x k) (y k) (z k))
      (by positivity)
  edist x y := ENNReal.ofReal (shrinkPiDist x y)
  edist_dist _ _ := rfl
  toUniformSpace := Pi.uniformSpace X
  uniformity_dist := by
    rw [Pi.uniformity]
    refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf fun i ↦ ?_)
    · have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htend (gt_mem_nhds (half_pos hε)))
      let N : ℕ := max M₁ 1
      have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M₁ 1)
      have hN_pos_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have htail_pow : (1 / 2 : ℝ) ^ N < ε / 2 := hM₁ N (le_max_left M₁ 1)
      let S : ℕ → Set ((∀ k, X k) × (∀ k, X k)) := fun k ↦
        {p | dist (p.1 k) (p.2 k) < (ε / (2 * N)) * (2 : ℝ) ^ (k + 1)}
      have hS_mem : ∀ k ∈ Finset.range N, S k ∈
          ⨅ j : ℕ, Filter.comap (fun a : (∀ k, X k) × (∀ k, X k) ↦ (a.1 j, a.2 j)) (𝓤 (X j)) := by
        intro k _
        have hδ : 0 < (ε / (2 * N)) * (2 : ℝ) ^ (k + 1) :=
          mul_pos (div_pos hε (by positivity)) (by positivity)
        exact mem_iInf_of_mem k (mem_comap.mpr ⟨{q | dist q.1 q.2 < _},
          Metric.dist_mem_uniformity hδ, Subset.rfl⟩)
      have hInter := (biInter_finset_mem (Finset.range N)).mpr hS_mem
      rw [le_principal_iff]
      refine mem_of_superset hInter ?_
      rintro ⟨x, y⟩ hxy
      simp only [mem_iInter, Finset.mem_range, S, mem_ofPred_eq] at hxy ⊢
      have hs := summable_shrinkPiTerm x y
      rw [shrinkPiDist, ← hs.sum_add_tsum_nat_add N]
      have hpref :
          ∑ k ∈ Finset.range N,
            Metric.boundedShrinkDist (x k) (y k) / (2 : ℝ) ^ (k + 1) < ε / 2 := by
        have hlt : ∀ k ∈ Finset.range N,
            Metric.boundedShrinkDist (x k) (y k) / (2 : ℝ) ^ (k + 1) < ε / (2 * N) := by
          intro k hk
          rw [div_lt_iff₀ (by positivity)]
          exact (Metric.boundedShrinkDist_le_dist (x k) (y k)).trans_lt
            (hxy k (Finset.mem_range.mp hk))
        calc
          ∑ k ∈ Finset.range N, Metric.boundedShrinkDist (x k) (y k) / (2 : ℝ) ^ (k + 1)
            < ∑ _k ∈ Finset.range N, (ε / (2 * N)) :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN_pos.ne') hlt
          _ = N * (ε / (2 * N)) := by simp
          _ = ε / 2 := by field_simp
      have htail :
          (∑' j : ℕ, Metric.boundedShrinkDist (x (j + N)) (y (j + N)) / (2 : ℝ) ^ (j + N + 1)) ≤
            (1 / 2 : ℝ) ^ N := by
        have hs_shift :
            Summable (fun j : ℕ ↦
              Metric.boundedShrinkDist (x (j + N)) (y (j + N)) / (2 : ℝ) ^ (j + N + 1)) :=
          (summable_nat_add_iff N).mpr hs
        have hs_geom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + 1)) :=
          summable_half_pow_succ.mul_left ((1 / 2 : ℝ) ^ N)
        calc
          (∑' j : ℕ, Metric.boundedShrinkDist (x (j + N)) (y (j + N)) / (2 : ℝ) ^ (j + N + 1))
            ≤ ∑' j : ℕ, ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + 1)) :=
              hs_shift.tsum_le_tsum
                (fun j ↦ (shrinkPiTerm_le_half_pow x y (j + N)).trans_eq (by ring)) hs_geom
          _ = (1 / 2 : ℝ) ^ N * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) := tsum_mul_left
          _ = (1 / 2 : ℝ) ^ N := by rw [tsum_half_pow_succ, mul_one]
      linarith
    · rw [← Metric.boundedShrinkMetricSpace_toUniformSpace (X i)]
      simp only [@PseudoMetricSpace.uniformity_dist (X i)
          (Metric.boundedShrinkMetricSpace (X i)).toPseudoMetricSpace,
        comap_iInf, comap_principal]
      refine le_iInf₂ fun δ hδ ↦ ?_
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
      refine iInf₂_le_of_le (δ / (2 : ℝ) ^ (i + 1)) (div_pos hδ hpow) ?_
      rw [principal_mono]
      rintro ⟨x, y⟩ hxy
      simp only [preimage_ofPred_eq, mem_ofPred_eq, Metric.boundedShrinkMetricSpace_dist] at hxy ⊢
      have hterm := (shrinkPiTerm_le_dist x y i).trans_lt hxy
      rwa [div_lt_div_iff_of_pos_right hpow] at hterm
  eq_of_dist_eq_zero {x y} h := by
    funext i
    have hle : Metric.boundedShrinkDist (x i) (y i) / (2 : ℝ) ^ (i + 1) ≤ 0 :=
      h ▸ shrinkPiTerm_le_dist x y i
    have heq : Metric.boundedShrinkDist (x i) (y i) / (2 : ℝ) ^ (i + 1) = 0 :=
      le_antisymm hle (shrinkPiTerm_nonneg x y i)
    have hpow : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at heq
    exact Metric.boundedShrinkDist_eq_zero.mp (heq.resolve_right hpow)

end PrivateShrinkPiMetric

namespace TopologicalSpace

/-- Any countable product of metrically round topological spaces is metrically round. -/
theorem isMetricallyRound_pi {X : ℕ → Type*} [instT : ∀ k, TopologicalSpace (X k)]
    (h : ∀ k : ℕ, IsMetricallyRound (X k)) : IsMetricallyRound (∀ k, X k) := by
  classical
  choose m hm_top hm_round using fun k ↦ isMetricallyRound_def.mp (h k)
  let mProd : MetricSpace (∀ k, X k) := @shrinkPiMetricSpace X m
  have htop : mProd.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
    change @Pi.topologicalSpace ℕ X (fun k ↦ (m k).toUniformSpace.toTopologicalSpace) =
      @Pi.topologicalSpace ℕ X instT
    rw [funext hm_top]
  refine isMetricallyRound_def.mpr ⟨mProd, htop, ?_⟩
  rw [@Metric.isRound_iff_forall_ne_mem_closure_ball (∀ k, X k) mProd]
  intro x y hxy
  obtain ⟨i, hxy_i⟩ := Function.ne_iff.mp hxy
  have hy_cl := (@Metric.isRound_iff_forall_ne_mem_closure_ball (X i) (m i)).mp (hm_round i) hxy_i
  rw [@Metric.mem_closure_iff (∀ k, X k) mProd.toPseudoMetricSpace]
  intro ε hε
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  obtain ⟨w, hwb, hwy⟩ := (@Metric.mem_closure_iff (X i) (m i).toPseudoMetricSpace).mp hy_cl
    (ε * (2 : ℝ) ^ (i + 1)) (mul_pos hε hpow)
  refine ⟨Function.update y i w, ?_, ?_⟩
  · rw [@Metric.mem_ball' (∀ k, X k) mProd.toPseudoMetricSpace]
    change @shrinkPiDist X m x (Function.update y i w) < @shrinkPiDist X m x y
    rw [← sub_lt_zero, @shrinkPiDist_update_right X m _ x y i w]
    have hw_lt := (@Metric.boundedShrinkDist_lt_iff (X i) (m i).toPseudoMetricSpace (x i) w
      (x i) (y i)).mpr ((@Metric.mem_ball' (X i) (m i).toPseudoMetricSpace).mp hwb)
    exact div_neg_of_neg_of_pos (sub_neg.mpr hw_lt) hpow
  · rw [@dist_comm (∀ k, X k) mProd.toPseudoMetricSpace y (Function.update y i w)]
    change @shrinkPiDist X m (Function.update y i w) y < ε
    rw [@shrinkPiDist_update_self X m _ y i w, div_lt_iff₀ hpow,
      @Metric.boundedShrinkDist_comm (X i) (m i).toPseudoMetricSpace]
    exact (@Metric.boundedShrinkDist_le_dist (X i) (m i).toPseudoMetricSpace (y i) w).trans_lt hwy

/-- Any countable product of metrically sleek topological spaces is metrically sleek. -/
theorem isMetricallySleek_pi_of_forall {X : ℕ → Type*} [instT : ∀ k, TopologicalSpace (X k)]
    (h : ∀ k : ℕ, IsMetricallySleek (X k)) : IsMetricallySleek (∀ k, X k) := by
  classical
  choose m hm_top hm_sleek using fun k ↦ isMetricallySleek_def.mp (h k)
  let mProd : MetricSpace (∀ k, X k) := @shrinkPiMetricSpace X m
  have htop : mProd.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
    change @Pi.topologicalSpace ℕ X (fun k ↦ (m k).toUniformSpace.toTopologicalSpace) =
      @Pi.topologicalSpace ℕ X instT
    rw [funext hm_top]
  refine isMetricallySleek_def.mpr ⟨mProd, htop, ?_⟩
  rw [@Metric.isSleek_iff_forall_ne_accPt_compl_closedBall (∀ k, X k) mProd]
  intro x y hxy
  obtain ⟨i, hxy_i⟩ := Function.ne_iff.mp hxy
  obtain ⟨z, hz_tend, hz_gt⟩ :=
    @Metric.IsSleek.exists_seq_tendsto_and_dist_gt (X i) (m i) (hm_sleek i) (x i) (y i) hxy_i
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  refine accPt_compl_closedBall_of_seq mProd (fun n ↦ Function.update y i (z n)) ?_ (fun n ↦ ?_)
  · change Tendsto (fun n ↦ @shrinkPiDist X m (Function.update y i (z n)) y) atTop (𝓝 0)
    simp only [@shrinkPiDist_update_self X m _ y i]
    have hzt := (@tendsto_iff_dist_tendsto_zero (X i) _ (m i).toPseudoMetricSpace).mp hz_tend
    have hsh := squeeze_zero
      (fun n ↦ @Metric.boundedShrinkDist_nonneg (X i) (m i).toPseudoMetricSpace (z n) (y i))
      (fun n ↦ @Metric.boundedShrinkDist_le_dist (X i) (m i).toPseudoMetricSpace (z n) (y i)) hzt
    simpa using hsh.div_const ((2 : ℝ) ^ (i + 1))
  · change @shrinkPiDist X m x y < @shrinkPiDist X m x (Function.update y i (z n))
    rw [← sub_pos, @shrinkPiDist_update_right X m _ x y i (z n)]
    have hgt_n := (@Metric.boundedShrinkDist_lt_iff (X i) (m i).toPseudoMetricSpace (x i) (y i)
      (x i) (z n)).mpr (hz_gt n)
    exact div_pos (sub_pos.mpr hgt_n) hpow

/-- If `(X k)` is a countable family of nontrivial metric spaces such that at least one factor
`X k` is sleek, then the product topological space `∀ k, X k` is metrically sleek. -/
theorem isMetricallySleek_pi_of_exists {X : ℕ → Type*} [instM : ∀ k, MetricSpace (X k)]
    [∀ k, Nontrivial (X k)] (h : ∃ k : ℕ, Metric.IsSleek (X k)) :
    IsMetricallySleek (∀ k, X k) := by
  have hfin : {k : ℕ | ¬ @Bornology.IsBounded (X k)
      (@Metric.boundedShrinkMetricSpace (X k) (instM k)).toBornology Set.univ}.Finite :=
    Set.finite_empty.subset fun k hk ↦
      hk (@Metric.isBounded_univ_boundedShrinkMetricSpace (X k) (instM k))
  obtain ⟨i, hi⟩ := h
  refine isMetricallySleek_def.mpr ⟨@Metric.nathansonProdMetricSpace X
    (fun k ↦ @Metric.boundedShrinkMetricSpace (X k) (instM k)) _ hfin, rfl,
    @Metric.isSleek_nathansonProdMetricSpace_of_exists X
      (fun k ↦ @Metric.boundedShrinkMetricSpace (X k) (instM k)) _ hfin
      ⟨i, @isSleek_boundedShrinkMetricSpace_aux (X i) (instM i) hi⟩⟩

end TopologicalSpace

end Papers.arxiv_2108_11203
