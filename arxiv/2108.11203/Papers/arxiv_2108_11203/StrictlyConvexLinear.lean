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

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2108_11203.Defs

/-!
# Strictly Convex Linear Metric Spaces: Characterizations and Counterexamples

This module formalizes Section 3 (through Remark 2) of Jitender Singh and T. D. Narang, *Metrically
Round and Sleek Metric Spaces* (`article2021.tex`,
`arXiv:2108.11203v1`), investigating strict convexity in real linear metric spaces (real
topological vector spaces equipped with a compatible translation-invariant metric) via roundness
and sleekness of balls.

A real linear metric space $(X, d)$ is *strictly convex* (`Metric.IsStrictlyConvexLinearMetric`)
in the sense of Ahuja–Narang–Trehan if $d((x + y)/2, 0) < r$ whenever $r > 0$ and $x \neq y$ satisfy
$d(x, 0) \le r$ and $d(y, 0) \le r$. Vasil'ev's strict ball convexity asks that every closed ball
$B_d[x, r]$ ($r > 0$) be strictly convex in the sense of `StrictConvex ℝ (Metric.closedBall x r)`.
We prove the normed-space bridge `Metric.IsStrictlyConvexLinearMetric E ↔ StrictConvexSpace ℝ E`,
convexity and open-ball segment inclusion of closed balls, the equivalence of strict convexity with
strict ball convexity plus either roundness or sleekness (Theorem F, `\label{thB}`), invariance
under $d / (1 + d)$, the construction of an equivalent bounded translation-invariant
non-strictly-convex metric via `Metric.truncMetricSpace`, and the finite $\ell^2$-product
counterexample `PiLp 2 (fun _ : Fin 2 ↦ Metric.ShrinkLinearReal)` showing that a finite
$\ell^2$-product of strictly convex linear metric spaces need not be strictly convex.

## Main declarations

- **Linear metric spaces and strict convexity**:
  - `Metric.isTopologicalAddGroup_of_isIsometricVAdd`: any commutative additive group with a
    translation-invariant pseudometric is a topological additive group.
  - `Metric.IsStrictlyConvexLinearMetric`, `Metric.isStrictlyConvexLinearMetric_iff`,
    `Metric.dist_midpoint_lt_of_isStrictlyConvexLinearMetric`,
    `Metric.instIsStrictlyConvexLinearMetricOfSubsingleton`: Ahuja–Narang–Trehan strict convexity
    for linear metric spaces.
  - `Metric.isStrictlyConvexLinearMetric_iff_strictConvexSpace`,
    `Metric.instIsStrictlyConvexLinearMetricOfStrictConvexSpace`: equivalence with
    `StrictConvexSpace ℝ E` on real normed spaces.
  - `Metric.forall_strictConvex_closedBall_iff_zero`: translation equivalence for strict convexity
    of positive-radius closed balls.
- **Convexity of balls, roundness, sleekness, and Theorem F (`\label{thB}`)**:
  - `Metric.convex_closedBall_zero_of_isStrictlyConvexLinearMetric`,
    `Metric.convex_closedBall_of_isStrictlyConvexLinearMetric`: convexity of closed balls via dyadic
    midpoint approximation.
  - `Metric.combo_mem_ball_zero_of_isStrictlyConvexLinearMetric`,
    `Metric.strictConvex_closedBall_of_isStrictlyConvexLinearMetric`,
    `Metric.strictConvex_closedBall_of_isStrictlyConvexLinearMetric'`: open-segment inclusion in
    open balls and strict convexity of closed balls.
  - `Metric.isRound_of_isStrictlyConvexLinearMetric`,
    `Metric.isSleek_of_isStrictlyConvexLinearMetric`: strictly convex linear metric spaces are both
    round and sleek.
  - `Metric.isSleek_of_strictConvex_closedBall_and_isRound`,
    `Metric.isStrictlyConvexLinearMetric_of_strictConvex_closedBall_and_isSleek`: structural bridges
    completing the equivalence cycle.
  - `Metric.isStrictlyConvexLinearMetric_tfae`,
    `Metric.isStrictlyConvexLinearMetric_iff_strictConvex_closedBall_and_isRound`,
    `Metric.isStrictlyConvexLinearMetric_iff_strictConvex_closedBall_and_isSleek`,
    `Metric.isRound_iff_isSleek_of_strictConvex_closedBall`: full characterization of strict
    convexity in linear metric spaces via strict ball convexity, roundness, and sleekness.
- **Bounded metrics and finite $\ell^2$-product counterexample**:
  - `Metric.isStrictlyConvexLinearMetric_boundedShrinkMetricSpace`: preservation of strict convexity
    by `Metric.boundedShrinkMetricSpace`.
  - `Metric.not_isStrictlyConvexLinearMetric_truncMetricSpace`,
    `Metric.exists_equiv_bounded_isIsometricVAdd_not_isStrictlyConvexLinearMetric`: every
    nontrivial linear metric space admits a topologically equivalent bounded translation-invariant
    metric that is not strictly convex.
  - `PiLp.instIsTopologicalAddGroup`, `PiLp.instContinuousSMul`, `PiLp.instIsIsometricVAdd`,
    `Metric.piLp_two_dist_eq_sqrt_sum`: linear metric space structure and Euclidean-sum distance
    formula on finite $\ell^2$-products `PiLp 2 X`.
  - `Metric.ShrinkLinearReal`, `Metric.ShrinkLinearReal.instZero`,
    `Metric.ShrinkLinearReal.instAdd`, `Metric.ShrinkLinearReal.instNeg`,
    `Metric.ShrinkLinearReal.instSub`, `Metric.ShrinkLinearReal.instNSMul`,
    `Metric.ShrinkLinearReal.instZSMul`, `Metric.ShrinkLinearReal.instSMul`,
    `Metric.ShrinkLinearReal.instAddCommGroup`,
    `Metric.ShrinkLinearReal.instModule`, `Metric.ShrinkLinearReal.instMetricSpace`,
    `Metric.ShrinkLinearReal.instIsIsometricVAdd`,
    `Metric.ShrinkLinearReal.instIsTopologicalAddGroup`,
    `Metric.ShrinkLinearReal.instContinuousSMul`, `Metric.ShrinkLinearReal.instNontrivial`,
    `Metric.ShrinkLinearReal.instIsStrictlyConvexLinearMetric`, `Metric.ShrinkLinearReal.dist_def`,
    `Metric.ShrinkLinearReal.val_zero`, `Metric.ShrinkLinearReal.val_add`,
    `Metric.ShrinkLinearReal.val_neg`, `Metric.ShrinkLinearReal.val_sub`,
    `Metric.ShrinkLinearReal.val_smul`: the bounded strictly convex linear metric space
    $(\mathbb{R}, d / (1 + d))$.
  - `Metric.not_isStrictlyConvexLinearMetric_piLp_two_shrinkLinearReal`,
    `Metric.exists_strictlyConvexLinearMetric_factors_not_piLp_two`: failure of strict convexity on
    the $\ell^2$-product of two copies of `Metric.ShrinkLinearReal`.

## Source correspondence

- Section 3, Ahuja–Narang–Trehan and Vasil'ev definitions (lines 429–432):
  `Metric.isTopologicalAddGroup_of_isIsometricVAdd`, `Metric.IsStrictlyConvexLinearMetric`,
  `Metric.isStrictlyConvexLinearMetric_iff`,
  `Metric.isStrictlyConvexLinearMetric_iff_strictConvexSpace`,
  `Metric.forall_strictConvex_closedBall_iff_zero`.
- Section 3, Remark (line 433):
  `Metric.isStrictlyConvexLinearMetric_boundedShrinkMetricSpace`.
- Section 3, Theorem F (`\label{thB}`, lines 436–442) and corollary sentence (line 443):
  `Metric.isStrictlyConvexLinearMetric_tfae`,
  `Metric.isStrictlyConvexLinearMetric_iff_strictConvex_closedBall_and_isRound`,
  `Metric.isStrictlyConvexLinearMetric_iff_strictConvex_closedBall_and_isSleek`,
  `Metric.isRound_iff_isSleek_of_strictConvex_closedBall`.
- Section 3, Remark 1 (lines 446–450):
  `Metric.not_isStrictlyConvexLinearMetric_truncMetricSpace`,
  `Metric.exists_equiv_bounded_isIsometricVAdd_not_isStrictlyConvexLinearMetric`.
- Section 3, Remark 2 (lines 451–457):
  `PiLp.instIsTopologicalAddGroup`, `PiLp.instContinuousSMul`, `PiLp.instIsIsometricVAdd`,
  `Metric.piLp_two_dist_eq_sqrt_sum`, `Metric.ShrinkLinearReal`,
  `Metric.not_isStrictlyConvexLinearMetric_piLp_two_shrinkLinearReal`,
  `Metric.exists_strictlyConvexLinearMetric_factors_not_piLp_two`.

## Formalization notes

As in `Defs.lean`, Section 1 (line 97) adopts the standing convention that spaces have at
least two points, which is invoked in Section 3 Remark 1 (line 447) to choose $0 \neq b \in X$ and
is recorded explicitly via `[Nontrivial X]` in
`Metric.exists_equiv_bounded_isIsometricVAdd_not_isStrictlyConvexLinearMetric`.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology Pointwise ENNReal

namespace Papers.arxiv_2108_11203

namespace Metric

/-! ### Linear Metric Spaces and Strict Convexity -/

section TopologicalGroupHelper

/-- Any commutative additive group equipped with a translation-invariant pseudometric is a
topological additive group. -/
theorem isTopologicalAddGroup_of_isIsometricVAdd {X : Type*} [AddCommGroup X]
    [PseudoMetricSpace X] [IsIsometricVAdd X X] : IsTopologicalAddGroup X where
  continuous_add := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {q} hq ↦ ?_⟩
    have hq1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
    have hq2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
    calc
      dist (q.1 + q.2) (p.1 + p.2)
          ≤ dist (q.1 + q.2) (q.1 + p.2) + dist (q.1 + p.2) (p.1 + p.2) := dist_triangle _ _ _
      _ = dist q.2 p.2 + dist q.1 p.1 := by
        congr 1
        · exact dist_vadd q.1 q.2 p.2
        · rw [add_comm q.1 p.2, add_comm p.1 p.2]
          exact dist_vadd p.2 q.1 p.1
      _ < ε / 2 + ε / 2 := add_lt_add hq2 hq1
      _ = ε := add_halves ε
  continuous_neg := Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    have hneg : dist (-y) (-x) = dist x y := calc
      dist (-y) (-x) = dist ((x + y) +ᵥ (-y)) ((x + y) +ᵥ (-x)) := (dist_vadd _ _ _).symm
      _ = dist x y := by
        rw [vadd_eq_add, vadd_eq_add, show x + y + -y = x by abel, show x + y + -x = y by abel]
    rwa [hneg, dist_comm]⟩

end TopologicalGroupHelper

/-- A real linear metric space `(X, d)` is *strictly convex* (in the sense of
Ahuja–Narang–Trehan) if for every `r > 0` and every pair of distinct points `x ≠ y` in the
closed ball `Metric.closedBall 0 r`, their midpoint `(2⁻¹ : ℝ) • (x + y)` lies in the open ball
`Metric.ball 0 r`. -/
class IsStrictlyConvexLinearMetric (X : Type*) [AddCommGroup X] [Module ℝ X] [MetricSpace X] :
    Prop where
  /-- Distinct points at distance at most `r > 0` from `0` have midpoint strictly closer than `r`
  to `0`. -/
  dist_midpoint_lt :
    ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x y : X⦄, x ≠ y → dist x 0 ≤ r → dist y 0 ≤ r →
      dist ((2⁻¹ : ℝ) • (x + y)) 0 < r

section StrictConvexAPI

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [MetricSpace X]

/-- Explicit midpoint characterization of `Metric.IsStrictlyConvexLinearMetric`. -/
@[grind =]
theorem isStrictlyConvexLinearMetric_iff :
    IsStrictlyConvexLinearMetric X ↔
      ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x y : X⦄, x ≠ y → dist x 0 ≤ r → dist y 0 ≤ r →
        dist ((2⁻¹ : ℝ) • (x + y)) 0 < r :=
  ⟨fun h ↦ h.dist_midpoint_lt, fun h ↦ ⟨h⟩⟩

/-- In a strictly convex linear metric space, the midpoint of two distinct points in
`Metric.closedBall 0 r` (`r > 0`) lies in `Metric.ball 0 r`. -/
theorem dist_midpoint_lt_of_isStrictlyConvexLinearMetric [IsStrictlyConvexLinearMetric X]
    {r : ℝ} (hr : 0 < r) {x y : X} (hxy : x ≠ y) (hx : dist x 0 ≤ r) (hy : dist y 0 ≤ r) :
    dist ((2⁻¹ : ℝ) • (x + y)) 0 < r :=
  IsStrictlyConvexLinearMetric.dist_midpoint_lt hr hxy hx hy

/-- Every subsingleton linear metric space is vacuously strictly convex. -/
instance instIsStrictlyConvexLinearMetricOfSubsingleton [Subsingleton X] :
    IsStrictlyConvexLinearMetric X where
  dist_midpoint_lt _ _ x y hxy _ _ := False.elim (hxy (Subsingleton.elim x y))

end StrictConvexAPI

section NormedBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a real normed vector space, Ahuja–Narang–Trehan strict convexity coincides with Mathlib's
`StrictConvexSpace ℝ E`. -/
theorem isStrictlyConvexLinearMetric_iff_strictConvexSpace :
    IsStrictlyConvexLinearMetric E ↔ StrictConvexSpace ℝ E := by
  constructor
  · intro h
    refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hxy heq ↦ ?_
    have hx' : dist x 0 ≤ (1 : ℝ) := by rw [dist_zero_right, hx]
    have hy' : dist y 0 ≤ (1 : ℝ) := by rw [dist_zero_right, hy]
    have hmid := @dist_midpoint_lt_of_isStrictlyConvexLinearMetric E _ _ _ h 1 zero_lt_one x y
      hxy hx' hy'
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), heq] at hmid
    norm_num at hmid
  · intro h
    refine ⟨fun r hr x y hxy hx hy ↦ ?_⟩
    rw [dist_zero_right] at hx hy ⊢
    rw [smul_add]
    exact norm_combo_lt_of_ne hx hy hxy (by positivity) (by positivity) (by norm_num)

/-- Every strictly convex real normed space satisfies `Metric.IsStrictlyConvexLinearMetric`. -/
instance instIsStrictlyConvexLinearMetricOfStrictConvexSpace [StrictConvexSpace ℝ E] :
    IsStrictlyConvexLinearMetric E :=
  isStrictlyConvexLinearMetric_iff_strictConvexSpace.mpr inferInstance

end NormedBridge

section BallTranslation

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [MetricSpace X]
  [IsTopologicalAddGroup X] [IsIsometricVAdd X X]

/-- In a linear metric space with translation-invariant metric, all positive-radius closed balls
are strictly convex if and only if all positive-radius closed balls centered at `0` are strictly
convex. -/
theorem forall_strictConvex_closedBall_iff_zero :
    (∀ (x : X) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) ↔
      ∀ ⦃r : ℝ⦄, 0 < r → StrictConvex ℝ (closedBall (0 : X) r) := by
  refine ⟨fun h r hr ↦ h 0 hr, fun h x r hr ↦ ?_⟩
  have hvadd : x +ᵥ closedBall (0 : X) r = closedBall x r := by
    rw [Metric.vadd_closedBall, vadd_eq_add, add_zero]
  exact hvadd ▸ (h hr).vadd x

end BallTranslation

/-! ### Convexity of Balls, Roundness, Sleekness, and Theorem F -/

section DyadicConvexity

private lemma dyadic_mem_closedBall_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [MetricSpace X] {r : ℝ}
    (hmid : ∀ x ∈ closedBall (0 : X) r, ∀ y ∈ closedBall (0 : X) r,
      (2⁻¹ : ℝ) • (x + y) ∈ closedBall (0 : X) r) :
    ∀ (n k : ℕ), k ≤ 2 ^ n → ∀ x ∈ closedBall (0 : X) r, ∀ y ∈ closedBall (0 : X) r,
      ((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y ∈ closedBall (0 : X) r := by
  intro n
  induction n with
  | zero =>
    intro k hk x hx y hy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · simpa using hy
    · simpa using hx
  | succ n ih =>
    intro k hk x hx y hy
    by_cases hk1 : k ≤ 2 ^ n
    · have hih := ih k hk1 x hx y hy
      have hmid' := hmid _ hih y hy
      have heq :
          (2⁻¹ : ℝ) • ((((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y) + y) =
            ((k : ℝ) / (2 : ℝ) ^ (n + 1)) • x + (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) • y := by
        rw [smul_add, smul_add, smul_smul, smul_smul, add_assoc]
        congr 1
        · congr 1; push_cast [pow_succ]; ring
        · rw [← add_smul]; congr 1; push_cast [pow_succ]; ring
      exact heq ▸ hmid'
    · have hlt : 2 ^ n < k := Nat.lt_of_not_ge hk1
      have hj_le : k - 2 ^ n ≤ 2 ^ n := by
        rw [pow_succ, mul_two] at hk
        omega
      have hih := ih (k - 2 ^ n) hj_le x hx y hy
      have hmid' := hmid x hx _ hih
      have hcast : ((k - 2 ^ n : ℕ) : ℝ) = (k : ℝ) - (2 : ℝ) ^ n := by
        rw [Nat.cast_sub hlt.le]; push_cast; rfl
      have heq :
          (2⁻¹ : ℝ) • (x + ((((k - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) • x +
              (1 - ((k - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) • y)) =
            ((k : ℝ) / (2 : ℝ) ^ (n + 1)) • x + (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) • y := by
        rw [hcast, smul_add, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        congr 1
        · congr 1; rw [pow_succ]; field_simp; ring
        · congr 1; rw [pow_succ]; field_simp; ring
      exact heq ▸ hmid'

end DyadicConvexity

section ConvexityOfBalls

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [MetricSpace X]

/-- In a strictly convex linear metric space, every closed ball centered at `0` is convex. -/
theorem convex_closedBall_zero_of_isStrictlyConvexLinearMetric
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsStrictlyConvexLinearMetric X] (r : ℝ) :
    Convex ℝ (closedBall (0 : X) r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [closedBall_eq_empty.mpr hr]
    exact convex_empty
  · rw [closedBall_zero]
    exact convex_singleton 0
  · rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    have hmid : ∀ u ∈ closedBall (0 : X) r, ∀ v ∈ closedBall (0 : X) r,
        (2⁻¹ : ℝ) • (u + v) ∈ closedBall (0 : X) r := by
      intro u hu v hv
      rcases eq_or_ne u v with rfl | huv
      · rw [← two_smul ℝ u, smul_smul]
        simpa using hu
      · exact (dist_midpoint_lt_of_isStrictlyConvexLinearMetric hr huv
          (mem_closedBall.mp hu) (mem_closedBall.mp hv)).le
    have ha_le : a ≤ 1 := by linarith
    let k : ℕ → ℕ := fun n ↦ Nat.floor (a * (2 : ℝ) ^ n)
    let t : ℕ → ℝ := fun n ↦ (k n : ℝ) / (2 : ℝ) ^ n
    have hk_le : ∀ n : ℕ, k n ≤ 2 ^ n := by
      intro n
      have h1 : a * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
        push_cast
        exact mul_le_of_le_one_left (by positivity) ha_le
      exact Nat.floor_le_of_le h1
    have ht_mem : ∀ n : ℕ, t n • x + (1 - t n) • y ∈ closedBall (0 : X) r := fun n ↦
      dyadic_mem_closedBall_zero hmid n (k n) (hk_le n) x hx y hy
    have ht_le : ∀ n : ℕ, t n ≤ a := fun n ↦ by
      rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le (mul_nonneg ha (by positivity))
    have ha_sub_lt : ∀ n : ℕ, a - ((2 : ℝ) ^ n)⁻¹ < t n := fun n ↦ by
      have hlt : a * (2 : ℝ) ^ n < (k n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [lt_div_iff₀ (by positivity), sub_mul, inv_mul_cancel₀ (by positivity)]
      linarith
    have hinv_tend : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have ht_tend : Tendsto t atTop (𝓝 a) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ (ha_sub_lt n).le) ht_le
      simpa using tendsto_const_nhds.sub hinv_tend
    have hcombo_tend : Tendsto (fun n : ℕ ↦ t n • x + (1 - t n) • y) atTop
        (𝓝 (a • x + b • y)) := by
      have hb_eq : 1 - a = b := by linarith
      rw [← hb_eq]
      exact (ht_tend.smul tendsto_const_nhds).add
        ((tendsto_const_nhds.sub ht_tend).smul tendsto_const_nhds)
    exact isClosed_closedBall.mem_of_tendsto hcombo_tend (Eventually.of_forall ht_mem)

/-- In a strictly convex linear metric space, every closed ball is convex. -/
theorem convex_closedBall_of_isStrictlyConvexLinearMetric
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsIsometricVAdd X X]
    [IsStrictlyConvexLinearMetric X] (x : X) (r : ℝ) :
    Convex ℝ (closedBall x r) := by
  have hvadd : x +ᵥ closedBall (0 : X) r = closedBall x r := by
    rw [Metric.vadd_closedBall, vadd_eq_add, add_zero]
  exact hvadd ▸ (convex_closedBall_zero_of_isStrictlyConvexLinearMetric r).vadd x

/-- In a strictly convex linear metric space, any nontrivial open-segment convex combination of
distinct points in `Metric.closedBall 0 r` (`r > 0`) lies in `Metric.ball 0 r`. -/
theorem combo_mem_ball_zero_of_isStrictlyConvexLinearMetric
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsStrictlyConvexLinearMetric X]
    {r : ℝ} (hr : 0 < r) {x y : X} (hxy : x ≠ y)
    (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 r)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ ball 0 r := by
  let δ : ℝ := min a b / 2
  have hδ_pos : 0 < δ := half_pos (lt_min ha hb)
  have hδ_lt_a : δ < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left a b)
  have hδ_lt_b : δ < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right a b)
  let u : X := (a - δ) • x + (b + δ) • y
  let v : X := (a + δ) • x + (b - δ) • y
  have hconv := convex_closedBall_zero_of_isStrictlyConvexLinearMetric (X := X) r
  have hu : u ∈ closedBall (0 : X) r :=
    hconv hx hy (sub_nonneg.mpr hδ_lt_a.le) (add_nonneg hb.le hδ_pos.le) (by linarith)
  have hv : v ∈ closedBall (0 : X) r :=
    hconv hx hy (add_nonneg ha.le hδ_pos.le) (sub_nonneg.mpr hδ_lt_b.le) (by linarith)
  have huv : u ≠ v := by
    intro heq
    have hdiff : v - u = 0 := sub_eq_zero.mpr heq.symm
    have hvsub : v - u = (2 * δ) • (x - y) := by
      dsimp [u, v]
      match_scalars <;> ring
    rw [hvsub, smul_eq_zero, sub_eq_zero] at hdiff
    rcases hdiff with h2δ | hxy_eq
    · linarith
    · exact hxy hxy_eq
  have hmid : (2⁻¹ : ℝ) • (u + v) = a • x + b • y := by
    dsimp [u, v]
    match_scalars <;> ring
  have hlt := dist_midpoint_lt_of_isStrictlyConvexLinearMetric hr huv
    (mem_closedBall.mp hu) (mem_closedBall.mp hv)
  rwa [hmid, ← mem_ball] at hlt

/-- In a strictly convex linear metric space, every closed ball of positive radius is strictly
convex. -/
theorem strictConvex_closedBall_of_isStrictlyConvexLinearMetric
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsIsometricVAdd X X]
    [IsStrictlyConvexLinearMetric X] (x : X) {r : ℝ} (hr : 0 < r) :
    StrictConvex ℝ (closedBall x r) := by
  refine (forall_strictConvex_closedBall_iff_zero.mpr fun r' hr' ↦ ?_) x hr
  intro u hu v hv huv a b ha hb hab
  exact ball_subset_interior_closedBall
    (combo_mem_ball_zero_of_isStrictlyConvexLinearMetric hr' huv hu hv ha hb hab)

/-- In a strictly convex linear metric space, every closed ball of any real radius is strictly
convex. -/
theorem strictConvex_closedBall_of_isStrictlyConvexLinearMetric'
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsIsometricVAdd X X]
    [IsStrictlyConvexLinearMetric X] (x : X) (r : ℝ) :
    StrictConvex ℝ (closedBall x r) := by
  rcases le_or_gt r 0 with hr | hr
  · exact (subsingleton_closedBall x hr).strictConvex
  · exact strictConvex_closedBall_of_isStrictlyConvexLinearMetric x hr

/-- Every strictly convex linear metric space is a round metric space. -/
theorem isRound_of_isStrictlyConvexLinearMetric
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsIsometricVAdd X X]
    [IsStrictlyConvexLinearMetric X] : IsRound X := by
  refine isRound_iff.mpr fun x {r} hr ↦ Subset.antisymm closure_ball_subset_closedBall ?_
  intro y hy
  rcases eq_or_ne y x with rfl | hyx
  · exact subset_closure (mem_ball_self hr)
  · let u : X := y - x
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hyx
    have hu_mem : u ∈ closedBall (0 : X) r := by
      have hdist_eq : dist u 0 = dist y x := by
        rw [← dist_vadd x u 0, vadd_eq_add, vadd_eq_add, add_zero]
        dsimp [u]
        rw [add_sub_cancel]
      rw [mem_closedBall, hdist_eq]
      exact mem_closedBall.mp hy
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have ht_mem : ∀ n : ℕ, x + t n • u ∈ ball x r := by
      intro n
      have ht0 : 0 < t n := by positivity
      have ht1 : 0 < 1 - t n := by
        dsimp [t]
        rw [sub_pos, div_lt_one (by positivity)]
        linarith
      have hcombo : (1 - t n) • (0 : X) + t n • u ∈ ball (0 : X) r :=
        combo_mem_ball_zero_of_isStrictlyConvexLinearMetric hr hu_ne.symm
          (mem_closedBall_self hr.le) hu_mem ht1 ht0 (sub_add_cancel 1 (t n))
      rw [smul_zero, zero_add] at hcombo
      have hdist_eq : dist (x + t n • u) x = dist (t n • u) 0 := by
        simpa [vadd_eq_add] using dist_vadd x (t n • u) 0
      rw [mem_ball, hdist_eq]
      exact mem_ball.mp hcombo
    have ht_tend : Tendsto t atTop (𝓝 (1 : ℝ)) := by
      have hsub : t = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := funext fun n ↦ by
        dsimp [t]; field_simp; ring
      rw [hsub]
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    have hseq_tend : Tendsto (fun n : ℕ ↦ x + t n • u) atTop (𝓝 y) := by
      have hy_eq : x + (1 : ℝ) • u = y := by dsimp [u]; rw [one_smul]; abel
      rw [← hy_eq]
      exact tendsto_const_nhds.add (ht_tend.smul tendsto_const_nhds)
    exact mem_closure_of_tendsto hseq_tend (Eventually.of_forall ht_mem)

/-- Every strictly convex linear metric space is a sleek metric space. -/
theorem isSleek_of_isStrictlyConvexLinearMetric
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsIsometricVAdd X X]
    [IsStrictlyConvexLinearMetric X] : IsSleek X := by
  rw [isSleek_iff_accPt_compl_closedBall]
  intro x r hr y hy hdist
  let u : X := y - x
  have hu_dist : dist u 0 = r := by
    have hdist_eq : dist u 0 = dist y x := by
      rw [← dist_vadd x u 0, vadd_eq_add, vadd_eq_add, add_zero]
      dsimp [u]
      rw [add_sub_cancel]
    rw [hdist_eq, dist_comm]
    exact hdist
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, dist_self] at hu_dist
    linarith
  let t : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have ht_gt : ∀ n : ℕ, 1 < t n := fun n ↦ by
    dsimp [t]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from by positivity]
  have hz_not : ∀ n : ℕ, x + t n • u ∉ closedBall x r := by
    intro n hz
    have htu_mem : t n • u ∈ closedBall (0 : X) r := by
      have hdist_eq : dist (t n • u) 0 = dist (x + t n • u) x := by
        simpa [vadd_eq_add] using (dist_vadd x (t n • u) 0).symm
      rw [mem_closedBall, hdist_eq]
      exact mem_closedBall.mp hz
    have htu_ne : t n • u ≠ 0 := smul_ne_zero (zero_lt_one.trans (ht_gt n)).ne' hu_ne
    have hinv_pos : 0 < (t n)⁻¹ := inv_pos.mpr (zero_lt_one.trans (ht_gt n))
    have hinv_lt : (t n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (ht_gt n)
    have hcombo := combo_mem_ball_zero_of_isStrictlyConvexLinearMetric hr htu_ne.symm
      (mem_closedBall_self hr.le) htu_mem (sub_pos.mpr hinv_lt) hinv_pos (sub_add_cancel 1 _)
    rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ (zero_lt_one.trans (ht_gt n)).ne',
      one_smul, mem_ball, hu_dist] at hcombo
    exact hcombo.false
  have hz_ne : ∀ n : ℕ, x + t n • u ≠ y := fun n heq ↦
    hz_not n (heq.symm ▸ hy)
  have ht_tend : Tendsto t atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t] using tendsto_const_nhds.add hinv
  have hz_tend : Tendsto (fun n : ℕ ↦ x + t n • u) atTop (𝓝 y) := by
    have hy_eq : x + (1 : ℝ) • u = y := by dsimp [u]; rw [one_smul]; abel
    rw [← hy_eq]
    exact tendsto_const_nhds.add (ht_tend.smul tendsto_const_nhds)
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz_tend hU)
  exact ⟨x + t N • u, ⟨hN N le_rfl, hz_not N⟩, hz_ne N⟩

/-- In a round linear metric space whose positive-radius closed balls are strictly convex, the
metric is sleek. -/
theorem isSleek_of_strictConvex_closedBall_and_isRound
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsIsometricVAdd X X]
    (hc : ∀ (x : X) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) [IsRound X] :
    IsSleek X := by
  have hconv_ball : ∀ {r : ℝ}, 0 < r → Convex ℝ (ball (0 : X) r) := by
    intro r hr
    have hball_eq : ball (0 : X) r = ⋃ s : Ioo (0 : ℝ) r, closedBall (0 : X) s.1 := by
      ext z
      simp only [mem_ball, mem_iUnion, mem_closedBall, Subtype.exists, mem_Ioo]
      constructor
      · intro hz
        refine ⟨(dist z 0 + r) / 2, ⟨by linarith [dist_nonneg (x := z) (y := 0)], by linarith⟩,
          ?_⟩
        linarith
      · rintro ⟨s, ⟨_, hsr⟩, hzs⟩
        exact hzs.trans_lt hsr
    rw [hball_eq]
    have hdir : Directed (· ⊆ ·) (fun s : Ioo (0 : ℝ) r ↦ closedBall (0 : X) s.1) := by
      intro s₁ s₂
      refine ⟨⟨max s₁.1 s₂.1, lt_max_of_lt_left s₁.2.1, max_lt s₁.2.2 s₂.2.2⟩,
        closedBall_subset_closedBall (le_max_left _ _),
        closedBall_subset_closedBall (le_max_right _ _)⟩
    exact hdir.convex_iUnion fun s ↦ (hc 0 s.2.1).convex
  have hint_zero : ∀ {r : ℝ}, 0 < r → interior (closedBall (0 : X) r) ⊆ ball (0 : X) r := by
    intro r hr m hm
    have hcont_smul : Continuous (fun τ : ℝ ↦ τ • m) := continuous_id.smul continuous_const
    have hopen : IsOpen ((fun τ : ℝ ↦ τ • m) ⁻¹' interior (closedBall (0 : X) r)) :=
      isOpen_interior.preimage hcont_smul
    have hmem1 : (1 : ℝ) ∈ (fun τ : ℝ ↦ τ • m) ⁻¹' interior (closedBall (0 : X) r) := by
      simpa using hm
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 1 hmem1
    let t : ℝ := 1 + δ / 2
    have ht_gt : 1 < t := by dsimp [t]; linarith
    have ht_ball : t ∈ ball (1 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, show t - 1 = δ / 2 by dsimp [t]; ring,
        abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have htm_cl : t • m ∈ closure (ball (0 : X) r) := by
      rw [closure_ball_eq_of_isRound 0 hr]
      exact interior_subset (hδ_sub ht_ball)
    let v : X → X := fun u ↦ (t - 1)⁻¹ • (t • m - u)
    have hv_cont : Continuous v := (continuous_const.sub continuous_id).const_smul _
    have hv_open : IsOpen (v ⁻¹' ball (0 : X) r) := isOpen_ball.preimage hv_cont
    have htm_mem_pre : t • m ∈ v ⁻¹' ball (0 : X) r := by
      dsimp [v]
      rw [mem_preimage, sub_self, smul_zero]
      exact mem_ball_self hr
    obtain ⟨u, hvu, hu⟩ := _root_.mem_closure_iff.mp htm_cl _ hv_open htm_mem_pre
    have hm_eq : t⁻¹ • u + (1 - t⁻¹) • v u = m := by
      have ht_ne : t ≠ 0 := by linarith
      have ht1_ne : t - 1 ≠ 0 := by linarith
      have hcoef : (1 - t⁻¹) * (t - 1)⁻¹ = t⁻¹ := by field_simp
      calc
        t⁻¹ • u + (1 - t⁻¹) • v u
            = t⁻¹ • u + ((1 - t⁻¹) * (t - 1)⁻¹) • (t • m - u) := by dsimp [v]; rw [smul_smul]
        _ = t⁻¹ • u + t⁻¹ • (t • m - u) := by rw [hcoef]
        _ = t⁻¹ • (u + (t • m - u)) := by rw [smul_add]
        _ = t⁻¹ • (t • m) := by rw [add_sub_cancel]
        _ = (t⁻¹ * t) • m := by rw [smul_smul]
        _ = m := by rw [inv_mul_cancel₀ ht_ne, one_smul]
    rw [← hm_eq]
    exact hconv_ball hr hu hvu (inv_nonneg.mpr (by linarith))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht_gt.le)) (add_sub_cancel _ _)
  refine isSleek_iff.mpr fun x {r} hr ↦
    Subset.antisymm (fun y hy ↦ ?_) ball_subset_interior_closedBall
  have hcont_add : Continuous (fun z : X ↦ x + z) := continuous_const.add continuous_id
  have hpre : (fun z : X ↦ x + z) ⁻¹' closedBall x r = closedBall (0 : X) r := by
    ext z
    rw [mem_preimage, mem_closedBall, mem_closedBall]
    have hdist_eq : dist (x + z) x = dist z 0 := by
      simpa [vadd_eq_add] using dist_vadd x z 0
    rw [hdist_eq]
  have hy_sub : -x + y ∈ (fun z : X ↦ x + z) ⁻¹' interior (closedBall x r) := by
    rw [mem_preimage, add_neg_cancel_left]
    exact hy
  have hy_int0 : -x + y ∈ interior (closedBall (0 : X) r) := by
    rw [← hpre]
    exact preimage_interior_subset_interior_preimage hcont_add hy_sub
  have hy_ball0 := hint_zero hr hy_int0
  have hdist_eq : dist (-x + y) 0 = dist y x := by
    rw [← dist_vadd x (-x + y) 0, vadd_eq_add, vadd_eq_add, add_zero, add_neg_cancel_left]
  rw [mem_ball, hdist_eq] at hy_ball0
  exact mem_ball.mpr hy_ball0

end ConvexityOfBalls

section TheoremF

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [MetricSpace X]

/-- In a sleek metric space with module structure whose positive-radius closed balls are strictly
convex, the space satisfies Ahuja–Narang–Trehan strict convexity. -/
theorem isStrictlyConvexLinearMetric_of_strictConvex_closedBall_and_isSleek
    (hc : ∀ (x : X) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) [IsSleek X] :
    IsStrictlyConvexLinearMetric X where
  dist_midpoint_lt r hr x y hxy hx hy := by
    have hmid := hc 0 hr (mem_closedBall.mpr hx) (mem_closedBall.mpr hy) hxy
      (by positivity) (by positivity) (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    rw [interior_closedBall_eq_of_isSleek 0 hr, ← smul_add, mem_ball] at hmid
    exact hmid

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsIsometricVAdd X X]

/-- In a real linear metric space, Ahuja–Narang–Trehan strict convexity, strict ball convexity with
roundness, and strict ball convexity with sleekness are all equivalent. -/
theorem isStrictlyConvexLinearMetric_tfae :
    List.TFAE [
      IsStrictlyConvexLinearMetric X,
      (∀ (x : X) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) ∧ IsRound X,
      (∀ (x : X) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) ∧ IsSleek X
    ] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨fun x {r} hr ↦ strictConvex_closedBall_of_isStrictlyConvexLinearMetric x hr,
      isRound_of_isStrictlyConvexLinearMetric⟩
  tfae_have 2 → 3 := fun ⟨hc, _⟩ ↦ ⟨hc, isSleek_of_strictConvex_closedBall_and_isRound hc⟩
  tfae_have 3 → 1 := fun ⟨hc, _⟩ ↦
    isStrictlyConvexLinearMetric_of_strictConvex_closedBall_and_isSleek hc
  tfae_finish

/-- A real linear metric space is strictly convex if and only if all positive-radius closed balls
are strictly convex and the metric is round. -/
theorem isStrictlyConvexLinearMetric_iff_strictConvex_closedBall_and_isRound :
    IsStrictlyConvexLinearMetric X ↔
      (∀ (x : X) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) ∧ IsRound X :=
  isStrictlyConvexLinearMetric_tfae.out 1 2

/-- A real linear metric space is strictly convex if and only if all positive-radius closed balls
are strictly convex and the metric is sleek. -/
theorem isStrictlyConvexLinearMetric_iff_strictConvex_closedBall_and_isSleek :
    IsStrictlyConvexLinearMetric X ↔
      (∀ (x : X) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) ∧ IsSleek X :=
  isStrictlyConvexLinearMetric_tfae.out 1 3

/-- In a real linear metric space whose positive-radius closed balls are strictly convex, roundness
and sleekness are equivalent. -/
theorem isRound_iff_isSleek_of_strictConvex_closedBall
    (hc : ∀ (x : X) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) :
    IsRound X ↔ IsSleek X := by
  have hiff := (isStrictlyConvexLinearMetric_tfae (X := X)).out 2 3
  exact ⟨fun h ↦ (hiff.mp ⟨hc, h⟩).2, fun h ↦ (hiff.mpr ⟨hc, h⟩).2⟩

end TheoremF

/-! ### Bounded Equivalent Linear Metrics -/

section BoundedLinearMetrics

/-- Strict convexity of a linear metric space is preserved by the equivalent bounded shrinking
metric `Metric.boundedShrinkMetricSpace X`. -/
theorem isStrictlyConvexLinearMetric_boundedShrinkMetricSpace {X : Type*} [AddCommGroup X]
    [Module ℝ X] [MetricSpace X] [IsStrictlyConvexLinearMetric X] :
    @IsStrictlyConvexLinearMetric X _ _ (boundedShrinkMetricSpace X) := by
  refine @IsStrictlyConvexLinearMetric.mk X _ _ (boundedShrinkMetricSpace X)
    fun r hr x y hxy hx hy ↦ ?_
  rw [boundedShrinkMetricSpace_dist]
  rcases le_or_gt 1 r with hr1 | hr1
  · exact (boundedShrinkDist_lt_one _ _).trans_le hr1
  · rw [boundedShrinkMetricSpace_dist, boundedShrinkDist_le_iff_of_lt_one hr1] at hx hy
    rw [boundedShrinkDist_lt_iff_of_lt_one hr1]
    exact dist_midpoint_lt_of_isStrictlyConvexLinearMetric (div_pos hr (sub_pos.mpr hr1)) hxy hx hy

/-- Truncating a linear metric at `0 < r < dist 0 b` (`b ≠ 0`) produces a metric that fails
Ahuja–Narang–Trehan strict convexity. -/
theorem not_isStrictlyConvexLinearMetric_truncMetricSpace {X : Type*} [AddCommGroup X]
    [Module ℝ X] [MetricSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [IsIsometricVAdd X X] {r : ℝ} (hr : 0 < r) {b : X} (hb : b ≠ 0) (hrb : r < dist 0 b) :
    ¬ @IsStrictlyConvexLinearMetric X _ _ (truncMetricSpace X r hr) := by
  intro hsc
  have hSleek : @IsSleek X (truncMetricSpace X r hr) :=
    @isSleek_of_isStrictlyConvexLinearMetric X _ _ (truncMetricSpace X r hr) _ _
      (isIsometricVAdd_truncMetricSpace r hr) hsc
  exact not_isSleek_truncMetricSpace hb.symm hrb hSleek

/-- Every nontrivial real linear metric space admits a topologically equivalent bounded
translation-invariant metric that is not strictly convex. -/
theorem exists_equiv_bounded_isIsometricVAdd_not_isStrictlyConvexLinearMetric
    {X : Type*} [AddCommGroup X] [Module ℝ X] [m₀ : MetricSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsIsometricVAdd X X] [Nontrivial X] :
    ∃ m : MetricSpace X,
      m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      @Bornology.IsBounded X m.toBornology Set.univ ∧
      @IsIsometricVAdd X X m.toPseudoEMetricSpace _ ∧
      ¬ @IsStrictlyConvexLinearMetric X _ _ m := by
  obtain ⟨b, hb⟩ := exists_ne (0 : X)
  have hd : 0 < dist 0 b := dist_pos.mpr hb.symm
  have hr : 0 < dist 0 b / 2 := half_pos hd
  exact ⟨truncMetricSpace X (dist 0 b / 2) hr, rfl, isBounded_univ_truncMetricSpace _ hr,
    isIsometricVAdd_truncMetricSpace _ hr,
    not_isStrictlyConvexLinearMetric_truncMetricSpace hr hb (half_lt_self hd)⟩

end BoundedLinearMetrics

end Metric

/-! ### Finite $\ell^2$-Products of Linear Metric Spaces and Counterexample -/

namespace PiLp

section LinearMetricInstances

/-- A finite `L^p`-product of topological additive groups is a topological additive group. -/
scoped instance instIsTopologicalAddGroup {p : ℝ≥0∞} {ι : Type*} (X : ι → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)] :
    IsTopologicalAddGroup (PiLp p X) where
  continuous_add := (PiLp.continuous_toLp p X).comp
    (((PiLp.continuous_ofLp p X).comp continuous_fst).add
      ((PiLp.continuous_ofLp p X).comp continuous_snd))
  continuous_neg := (PiLp.continuous_toLp p X).comp (PiLp.continuous_ofLp p X).neg

/-- A finite `L^p`-product of continuous scalar multiplications has continuous scalar
multiplication. -/
scoped instance instContinuousSMul {p : ℝ≥0∞} {R : Type*} {ι : Type*} (X : ι → Type*)
    [TopologicalSpace R] [∀ i, TopologicalSpace (X i)] [∀ i, SMul R (X i)]
    [∀ i, ContinuousSMul R (X i)] :
    ContinuousSMul R (PiLp p X) where
  continuous_smul := (PiLp.continuous_toLp p X).comp
    (continuous_fst.smul ((PiLp.continuous_ofLp p X).comp continuous_snd))

/-- A finite `L^p`-product (`1 ≤ p`) of additive groups with translation-invariant pseudometrics
has a translation-invariant pseudometric. -/
scoped instance instIsIsometricVAdd {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, AddCommGroup (X i)] [∀ i, PseudoEMetricSpace (X i)]
    [∀ i, IsIsometricVAdd (X i) (X i)] :
    IsIsometricVAdd (PiLp p X) (PiLp p X) where
  isometry_vadd c x y := by
    rcases p.dichotomy with rfl | hp
    · simp only [PiLp.edist_eq_iSup]
      refine iSup_congr fun i ↦ ?_
      exact @edist_vadd_left (X i) (X i) _ _ _ (c i) (x i) (y i)
    · simp only [PiLp.edist_eq_sum (zero_lt_one.trans_le hp)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (c +ᵥ x) i = c i +ᵥ x i from rfl, show (c +ᵥ y) i = c i +ᵥ y i from rfl,
        edist_vadd_left]

end LinearMetricInstances

end PiLp

namespace Metric

/-- Explicit Euclidean-sum distance formula on `PiLp 2 X` for a finite family of pseudometric
spaces `X : ι → Type*`. -/
theorem piLp_two_dist_eq_sqrt_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y : PiLp 2 X) :
    dist x y = Real.sqrt (∑ i : ι, dist (x i) (y i) ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.dist_eq_sum hp, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  norm_num

/-! ### The Bounded Strictly Convex Linear Metric Space `ShrinkLinearReal` -/

/-- Type copy of `ℝ` equipped with the standard linear structure and the equivalent bounded
shrinking metric `dist x y = |x - y| / (1 + |x - y|)`. -/
@[ext]
structure ShrinkLinearReal where
  /-- Underlying real coordinate. -/
  val : ℝ

namespace ShrinkLinearReal

/-- Zero element of `Metric.ShrinkLinearReal`. -/
instance instZero : Zero ShrinkLinearReal := ⟨⟨0⟩⟩

/-- Addition on `Metric.ShrinkLinearReal`. -/
noncomputable instance instAdd : Add ShrinkLinearReal := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `Metric.ShrinkLinearReal`. -/
noncomputable instance instNeg : Neg ShrinkLinearReal := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `Metric.ShrinkLinearReal`. -/
noncomputable instance instSub : Sub ShrinkLinearReal := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Natural-number scalar multiplication on `Metric.ShrinkLinearReal`. -/
noncomputable instance instNSMul : SMul ℕ ShrinkLinearReal := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Integer scalar multiplication on `Metric.ShrinkLinearReal`. -/
noncomputable instance instZSMul : SMul ℤ ShrinkLinearReal := ⟨fun z x ↦ ⟨z • x.val⟩⟩

/-- Real scalar multiplication on `Metric.ShrinkLinearReal`. -/
noncomputable instance instSMul : SMul ℝ ShrinkLinearReal := ⟨fun c x ↦ ⟨c * x.val⟩⟩

/-- Additive commutative group structure on `Metric.ShrinkLinearReal` inherited from `ℝ`. -/
noncomputable instance instAddCommGroup : AddCommGroup ShrinkLinearReal :=
  Function.Injective.addCommGroup ShrinkLinearReal.val (fun _ _ h ↦ ShrinkLinearReal.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `Metric.ShrinkLinearReal` inherited from `ℝ`. -/
noncomputable instance instModule : Module ℝ ShrinkLinearReal :=
  Function.Injective.module ℝ
    { toFun := ShrinkLinearReal.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ShrinkLinearReal.ext h)
    fun _ _ ↦ rfl

/-- `MetricSpace` structure on `Metric.ShrinkLinearReal` pulled back from
`Metric.boundedShrinkMetricSpace ℝ`. -/
noncomputable instance instMetricSpace : MetricSpace ShrinkLinearReal :=
  MetricSpace.induced ShrinkLinearReal.val (fun _ _ h ↦ ShrinkLinearReal.ext h)
    (Metric.boundedShrinkMetricSpace ℝ)

/-- Coordinate evaluation of `(0 : Metric.ShrinkLinearReal)`. -/
@[simp]
theorem val_zero : (0 : ShrinkLinearReal).val = 0 := rfl

/-- Coordinate evaluation of addition on `Metric.ShrinkLinearReal`. -/
@[simp]
theorem val_add (x y : ShrinkLinearReal) : (x + y).val = x.val + y.val := rfl

/-- Coordinate evaluation of negation on `Metric.ShrinkLinearReal`. -/
@[simp]
theorem val_neg (x : ShrinkLinearReal) : (-x).val = -x.val := rfl

/-- Coordinate evaluation of subtraction on `Metric.ShrinkLinearReal`. -/
@[simp]
theorem val_sub (x y : ShrinkLinearReal) : (x - y).val = x.val - y.val := rfl

/-- Coordinate evaluation of real scalar multiplication on `Metric.ShrinkLinearReal`. -/
@[simp]
theorem val_smul (c : ℝ) (x : ShrinkLinearReal) : (c • x).val = c * x.val := rfl

/-- Distance evaluation on `Metric.ShrinkLinearReal`. -/
theorem dist_def (x y : ShrinkLinearReal) : dist x y = boundedShrinkDist x.val y.val := rfl

/-- Translation invariance of the metric on `Metric.ShrinkLinearReal`. -/
instance instIsIsometricVAdd : IsIsometricVAdd ShrinkLinearReal ShrinkLinearReal where
  isometry_vadd c := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_def, dist_def, boundedShrinkDist_def, boundedShrinkDist_def]
    have hdx : dist (c +ᵥ x).val (c +ᵥ y).val = dist x.val y.val := by
      simp [vadd_eq_add, Real.dist_eq]
    rw [hdx]

/-- `Metric.ShrinkLinearReal` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup ShrinkLinearReal :=
  isTopologicalAddGroup_of_isIsometricVAdd

/-- Scalar multiplication by `ℝ` is continuous on `Metric.ShrinkLinearReal`. -/
instance instContinuousSMul : ContinuousSMul ℝ ShrinkLinearReal where
  continuous_smul := by
    have hcont : Continuous ShrinkLinearReal.val := continuous_induced_dom
    exact continuous_induced_rng.mpr
      (show Continuous fun p : ℝ × ShrinkLinearReal ↦ p.1 * p.2.val from
        continuous_fst.mul (hcont.comp continuous_snd))

/-- `Metric.ShrinkLinearReal` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial ShrinkLinearReal :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ShrinkLinearReal.val h)⟩

/-- `Metric.ShrinkLinearReal` is a strictly convex linear metric space. -/
instance instIsStrictlyConvexLinearMetric : IsStrictlyConvexLinearMetric ShrinkLinearReal where
  dist_midpoint_lt r hr x y hxy hx hy := by
    have hne : x.val ≠ y.val := fun h ↦ hxy (ShrinkLinearReal.ext h)
    have hsc := isStrictlyConvexLinearMetric_boundedShrinkMetricSpace (X := ℝ)
    have hmid := @dist_midpoint_lt_of_isStrictlyConvexLinearMetric ℝ _ _
      (boundedShrinkMetricSpace ℝ) hsc r hr x.val y.val hne
      (by simpa [boundedShrinkMetricSpace_dist, dist_def] using hx)
      (by simpa [boundedShrinkMetricSpace_dist, dist_def] using hy)
    rw [boundedShrinkMetricSpace_dist, smul_eq_mul, mul_add] at hmid
    simpa [dist_def] using hmid

end ShrinkLinearReal

/-- The $\ell^2$-product of two copies of `Metric.ShrinkLinearReal` is a linear metric space that
fails Ahuja–Narang–Trehan strict convexity, witnessed by `x = (4, 0)` and `y = (0, 4)` at radius
`r = 4 / 5`. -/
theorem not_isStrictlyConvexLinearMetric_piLp_two_shrinkLinearReal :
    ¬ IsStrictlyConvexLinearMetric (PiLp 2 fun _ : Fin 2 ↦ ShrinkLinearReal) := by
  intro hsc
  let x : PiLp 2 fun _ : Fin 2 ↦ ShrinkLinearReal := WithLp.toLp 2 ![⟨4⟩, ⟨0⟩]
  let y : PiLp 2 fun _ : Fin 2 ↦ ShrinkLinearReal := WithLp.toLp 2 ![⟨0⟩, ⟨4⟩]
  have hxy : x ≠ y := by
    intro heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simp [x, y] at h0
  have hd4 : dist (⟨4⟩ : ShrinkLinearReal) 0 = 4 / 5 := by
    rw [ShrinkLinearReal.dist_def, boundedShrinkDist_def, ShrinkLinearReal.val_zero,
      Real.dist_eq, sub_zero, abs_of_pos (by norm_num)]
    norm_num
  have hd2 : dist (⟨2⟩ : ShrinkLinearReal) 0 = 2 / 3 := by
    rw [ShrinkLinearReal.dist_def, boundedShrinkDist_def, ShrinkLinearReal.val_zero,
      Real.dist_eq, sub_zero, abs_of_pos (by norm_num)]
    norm_num
  have hd0 : dist (⟨0⟩ : ShrinkLinearReal) 0 = 0 := dist_self _
  have hx : dist x 0 ≤ (4 / 5 : ℝ) := by
    rw [piLp_two_dist_eq_sqrt_sum, Fin.sum_univ_two]
    change Real.sqrt (dist (⟨4⟩ : ShrinkLinearReal) 0 ^ 2 +
      dist (⟨0⟩ : ShrinkLinearReal) 0 ^ 2) ≤ 4 / 5
    rw [hd4, hd0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
  have hy : dist y 0 ≤ (4 / 5 : ℝ) := by
    rw [piLp_two_dist_eq_sqrt_sum, Fin.sum_univ_two]
    change Real.sqrt (dist (⟨0⟩ : ShrinkLinearReal) 0 ^ 2 +
      dist (⟨4⟩ : ShrinkLinearReal) 0 ^ 2) ≤ 4 / 5
    rw [hd4, hd0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
  have hmid := dist_midpoint_lt_of_isStrictlyConvexLinearMetric (r := (4 / 5 : ℝ)) (by norm_num)
    hxy hx hy
  have hmid_val : dist ((2⁻¹ : ℝ) • (x + y)) 0 = Real.sqrt (8 / 9) := by
    rw [piLp_two_dist_eq_sqrt_sum, Fin.sum_univ_two]
    have hc0 : ((2⁻¹ : ℝ) • (x + y)) 0 = ⟨2⟩ := ShrinkLinearReal.ext (by
      change (2⁻¹ : ℝ) * ((4 : ℝ) + 0) = 2; norm_num)
    have hc1 : ((2⁻¹ : ℝ) • (x + y)) 1 = ⟨2⟩ := ShrinkLinearReal.ext (by
      change (2⁻¹ : ℝ) * ((0 : ℝ) + 4) = 2; norm_num)
    have hz0 : (0 : PiLp 2 fun _ : Fin 2 ↦ ShrinkLinearReal) 0 = 0 := rfl
    have hz1 : (0 : PiLp 2 fun _ : Fin 2 ↦ ShrinkLinearReal) 1 = 0 := rfl
    rw [hc0, hc1, hz0, hz1, hd2]
    norm_num
  rw [hmid_val, Real.sqrt_lt' (by norm_num)] at hmid
  norm_num at hmid

/-- There exists a finite family of strictly convex real linear metric spaces whose $\ell^2$-product
`PiLp 2 X` is not strictly convex. -/
theorem exists_strictlyConvexLinearMetric_factors_not_piLp_two :
    ∃ (n : ℕ) (X : Fin n → Type)
      (ha : ∀ i, AddCommGroup (X i)) (hm : ∀ i, Module ℝ (X i))
      (hd : ∀ i, MetricSpace (X i)),
      (∀ i, @IsTopologicalAddGroup (X i) (hd i).toUniformSpace.toTopologicalSpace
        (ha i).toAddGroup) ∧
      (∀ i, @ContinuousSMul ℝ (X i)
        ((hm i).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul) _
        (hd i).toUniformSpace.toTopologicalSpace) ∧
      (∀ i, @IsIsometricVAdd (X i) (X i) (hd i).toPseudoEMetricSpace
        (@instVAddOfAdd (X i) (ha i).toAdd)) ∧
      (∀ i, @IsStrictlyConvexLinearMetric (X i) (ha i) (hm i) (hd i)) ∧
      ¬ @IsStrictlyConvexLinearMetric (PiLp 2 X)
        (@WithLp.instAddCommGroup 2 (∀ i, X i) (@Pi.addCommGroup _ X ha))
        (@WithLp.instModule 2 ℝ (∀ i, X i) _ (@Pi.addCommGroup _ X ha)
          (@Pi.module _ X ℝ _ _ hm))
        (@PiLp.instMetricSpace 2 (Fin n) X _ _ hd) :=
  ⟨2, fun _ ↦ ShrinkLinearReal, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    not_isStrictlyConvexLinearMetric_piLp_two_shrinkLinearReal⟩

end Metric

end Papers.arxiv_2108_11203
