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

public import Papers.arxiv_2108_11203.CountableProducts
public import Papers.arxiv_2108_11203.StrictlyConvexLinear

import Papers.arxiv_2108_11203.MetricMaps
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Strict Convexity on Countable and Finite Products of Linear Metric Spaces

This module formalizes Remarks 3 and 4 of Section 3 of Jitender Singh and T. D. Narang,
*Metrically Round and Sleek Metric Spaces* (`article2021.tex`,
`arXiv:2108.11203v1`), analyzing strict ball convexity, Ahuja–Narang–Trehan strict convexity,
roundness, and sleekness on countable and finite products of real linear metric spaces.

Given a countable family $(X_k, d_k)_{k \in \mathbb{N}}$ of nontrivial real linear metric spaces in
which all but finitely many factors are bounded, Nathanson's product metric $D$ induces the product
topology and is translation-invariant, making $(\prod_k X_k, D)$ a real linear metric space.
Assuming factorwise strict ball convexity on each $(X_k, d_k)$, we establish the non-vacuous
equivalence between roundness of $(\prod_k X_k, D)$ and strict convexity of every factor
$(X_k, d_k)$ (inhabited on the mixed unbounded/bounded family
$X_0 = \mathbb{R}$, $X_{k + 1} = (\mathbb{R}, d / (1 + d))$), while proving that product-level
strict ball convexity never holds on $(\prod_k X_k, D)$. More generally, no infinite countable
product $\prod_{k \in \mathbb{N}} X_k$ of nontrivial real topological vector spaces admits any
topologically compatible metric satisfying Ahuja–Narang–Trehan strict convexity (in particular on
$\mathbb{R}^{\mathbb{N}}$). As positive companions, every countable product of nontrivial strictly
convex real linear metric spaces admits a compatible bounded translation-invariant metric that is
simultaneously round and sleek, and every finite product $\prod_{i = 1}^n X_i$ of strictly convex
real normed spaces admits a compatible bounded translation-invariant strictly convex linear metric.

## Main declarations

- **Nathanson's countable product of linear metric spaces (Section 3, Remark 3)**:
  - `Metric.isRound_nathansonProdMetricSpace_iff_forall_isStrictlyConvexLinearMetric`: under
    factorwise strict ball convexity on $(X_k, d_k)$, Nathanson's countable product metric $D$ is
    round if and only if every factor $(X_k, d_k)$ is strictly convex.
  - `Metric.inhabit_nathansonProd_strictConvex_factors`: concrete non-degenerate witness
    ($X_0 = \mathbb{R}$, $X_{k + 1} = \mathrm{ShrinkLinearReal}$) jointly inhabiting all standing
    linear metric space assumptions, mixed unbounded/bounded factor behavior, factorwise strict
    ball convexity, and both sides of the roundness–strict-convexity equivalence.
  - `Metric.not_forall_strictConvex_closedBall_nathansonProdMetricSpace`: disproof of product-level
    strict ball convexity on $(\prod_{k \in \mathbb{N}} X_k, D)$ for every countable family of
    nontrivial real linear metric spaces with all but finitely many factors bounded.
- **Obstruction on infinite countable products and positive companions (Section 3, Remark 4)**:
  - `Metric.not_exists_compatible_strictlyConvexLinearMetric_pi_nat`: no countable product
    $\prod_{k \in \mathbb{N}} X_k$ of nontrivial real topological vector spaces admits a
    topologically compatible metric satisfying `Metric.IsStrictlyConvexLinearMetric`.
  - `Metric.not_exists_compatible_bounded_isIsometricVAdd_strictlyConvex_pi_real`: specialization
    to $\mathbb{R}^{\mathbb{N}}$, showing that $\prod_{k \in \mathbb{N}} \mathbb{R}$ admits no
    compatible bounded translation-invariant strictly convex linear metric.
  - `Metric.exists_compatible_bounded_isIsometricVAdd_isRound_and_isSleek_pi_nat`: every countable
    product of nontrivial strictly convex real linear metric spaces admits a compatible bounded
    translation-invariant metric that is both round and sleek.
  - `Metric.exists_compatible_bounded_isIsometricVAdd_isStrictlyConvexLinearMetric_pi_fin`: every
    finite product $\prod_{i : \mathrm{Fin}\, n} X_i$ of strictly convex real normed spaces admits
    a compatible bounded translation-invariant strictly convex linear metric.

## Source correspondence

- Section 3, Remark 3 (lines 458–461):
  `Metric.isRound_nathansonProdMetricSpace_iff_forall_isStrictlyConvexLinearMetric`,
  `Metric.inhabit_nathansonProd_strictConvex_factors`,
  `Metric.not_forall_strictConvex_closedBall_nathansonProdMetricSpace`.
- Section 3, Remark 4 (line 462):
  `Metric.not_exists_compatible_strictlyConvexLinearMetric_pi_nat`,
  `Metric.not_exists_compatible_bounded_isIsometricVAdd_strictlyConvex_pi_real`,
  `Metric.exists_compatible_bounded_isIsometricVAdd_isRound_and_isSleek_pi_nat`,
  `Metric.exists_compatible_bounded_isIsometricVAdd_isStrictlyConvexLinearMetric_pi_fin`.

## Formalization notes

- **Section 3, Remark 3 (lines 458–461 of `arXiv:2108.11203v1`)**: Remark 3 assumes that both
  Nathanson's countable product $(X, D)$ and every factor $(X_k, d_k)$ have strict ball convexity
  and concludes that $(X, D)$ is strictly convex if and only if $(X_k, d_k)$ is strictly convex for
  all $k$. Under the paper's standing convention that each factor has at least two points (line 97)
  and all but finitely many factors have finite diameter, the product-level strict ball convexity
  hypothesis on $(X, D)$ is never satisfied
  (`Metric.not_forall_strictConvex_closedBall_nathansonProdMetricSpace`): because tail coordinates
  are bounded and weighted by $2^{-(k + 1)}$, any boundary point $w \in \partial B_D[0, r]$
  supported on the first coordinate admits a bounded tail coordinate $N$ for which the entire line
  $\mathbb{R} e_N$ lies inside $B_D[0, r]$, forcing $w \pm e_N \in B_D[0, r]$ when $B_D[0, r]$ is
  closed and convex, whereas strict ball convexity would place $w = \frac{1}{2}(w + e_N) +
  \frac{1}{2}(w - e_N)$ in $B_D^\circ[0, r]$, contradicted by small perturbations in a further
  bounded coordinate $M > N$. Dropping the unsatisfiable product-level hypothesis leaves the
  non-vacuous equivalence actually proved in the second and third steps of lines 460–461: under
  factorwise strict ball convexity alone, $(X, D)$ is round if and only if every $(X_k, d_k)$ is
  strictly convex
  (`Metric.isRound_nathansonProdMetricSpace_iff_forall_isStrictlyConvexLinearMetric`, jointly
  inhabited by `Metric.inhabit_nathansonProd_strictConvex_factors`).
- **Section 3, Remark 4 (line 462 of `arXiv:2108.11203v1`)**: Remark 4 asserts that for any
  countable collection $\{(X_k, d_k)\}_{k = 1}^\infty$ of strictly convex linear metric spaces,
  there exists a compatible bounded translation-invariant metric making $\prod_k X_k$ a strictly
  convex linear metric space. On an infinite countable product of nontrivial real topological vector
  spaces (such as $\mathbb{R}^{\mathbb{N}}$), no compatible metric can satisfy
  Ahuja–Narang–Trehan strict convexity even without requiring boundedness or translation invariance
  (`Metric.not_exists_compatible_strictlyConvexLinearMetric_pi_nat`,
  `Metric.not_exists_compatible_bounded_isIsometricVAdd_strictlyConvex_pi_real`): every open ball
  $B_d(0, r)$ ($r > 0$) in the product topology contains a cylinder unconstrained outside a finite
  coordinate set $F$, hence contains an entire coordinate line $\mathbb{R} e_N$ ($N \notin F$), and
  dyadic midpoint averaging inside the closed ball $B_d[0, r]$ around a point $w$ with
  $d(w, 0) = r$ forces $w \pm e_N \in B_d[0, r]$, contradicting $d((w + e_N + w - e_N)/2, 0) < r$.
  Two natural positive companions do hold: shrinking each factor via $d_k / (1 + d_k)$ and applying
  Nathanson's countable product metric produces a compatible bounded translation-invariant metric on
  $\prod_{k \in \mathbb{N}} X_k$ that is both round and sleek
  (`Metric.exists_compatible_bounded_isIsometricVAdd_isRound_and_isSleek_pi_nat`), while for any
  finite product $\prod_{i = 1}^n X_i$ of strictly convex real normed spaces, shrinking the
  $\ell^2$-product norm via $d / (1 + d)$ produces a compatible bounded translation-invariant
  strictly convex linear metric
  (`Metric.exists_compatible_bounded_isIsometricVAdd_isStrictlyConvexLinearMetric_pi_fin`).
-/

@[expose] public section

open Filter Set Metric
open scoped Topology Pointwise ENNReal

namespace Papers.arxiv_2108_11203

namespace Metric

/-! ### Private Helpers -/

section PrivateHelpers

private lemma exists_gt_bounded_and_half_pow_lt {X : ℕ → Type*} [∀ k, MetricSpace (X k)]
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite)
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, K < N ∧ Bornology.IsBounded (Set.univ : Set (X N)) ∧
      (1 / 2 : ℝ) ^ (N + 1) < δ := by
  obtain ⟨M₀, hM₀⟩ := hfin.bddAbove
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htend (gt_mem_nhds hδ))
  let N : ℕ := max (max (K + 1) (M₀ + 1)) M₁
  refine ⟨N, ?_, ?_, ?_⟩
  · exact Nat.lt_of_succ_le ((le_max_left _ _).trans (le_max_left _ _))
  · by_contra hnb
    have hle : N ≤ M₀ := hM₀ hnb
    have hge : M₀ + 1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    omega
  · have hle : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
    exact hle.trans_lt (hM₁ N (le_max_right _ _))

private lemma add_ne_sub_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : E) {e : E} (he : e ≠ 0) : w + e ≠ w - e := by
  intro heq
  have hsum : e + e = 0 := by
    calc
      e + e = (w + e) - (w - e) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  rw [← two_smul ℝ e, smul_eq_zero] at hsum
  exact he (hsum.resolve_left two_ne_zero)

private lemma midpoint_add_sub_cancel {E : Type*} [AddCommGroup E] [Module ℝ E] (w e : E) :
    (2⁻¹ : ℝ) • ((w + e) + (w - e)) = w := by
  have hsum : (w + e) + (w - e) = (2 : ℝ) • w := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

private lemma midpoint_dyadic_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w z : E) (n : ℕ) :
    (2⁻¹ : ℝ) • (w + ((1 - (2⁻¹ : ℝ) ^ n) • w + ((2⁻¹ : ℝ) ^ n) • z)) =
      (1 - (2⁻¹ : ℝ) ^ (n + 1)) • w + ((2⁻¹ : ℝ) ^ (n + 1)) • z := by
  rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc]
  congr 1
  · nth_rw 1 [← one_smul ℝ w]
    rw [smul_smul, ← add_smul]
    congr 1
    rw [pow_succ']
    ring
  · congr 1
    rw [pow_succ']

private lemma continuous_dist_const_of_metricSpace {Y : Type*} (m : MetricSpace Y) (y₀ : Y) :
    @Continuous Y ℝ m.toUniformSpace.toTopologicalSpace _
      (fun y ↦ @Dist.dist Y m.toDist y y₀) := by
  let _ : MetricSpace Y := m
  exact continuous_id.dist continuous_const

private def benchmarkLinearFactor : ℕ → Type
  | 0 => ℝ
  | _ + 1 => ShrinkLinearReal

private noncomputable instance instAddCommGroupBenchmark :
    ∀ k, AddCommGroup (benchmarkLinearFactor k)
  | 0 => inferInstanceAs (AddCommGroup ℝ)
  | _ + 1 => inferInstanceAs (AddCommGroup ShrinkLinearReal)

private noncomputable instance instModuleBenchmark :
    ∀ k, Module ℝ (benchmarkLinearFactor k)
  | 0 => inferInstanceAs (Module ℝ ℝ)
  | _ + 1 => inferInstanceAs (Module ℝ ShrinkLinearReal)

private noncomputable instance instMetricSpaceBenchmark :
    ∀ k, MetricSpace (benchmarkLinearFactor k)
  | 0 => inferInstanceAs (MetricSpace ℝ)
  | _ + 1 => inferInstanceAs (MetricSpace ShrinkLinearReal)

private instance instIsTopologicalAddGroupBenchmark :
    ∀ k, IsTopologicalAddGroup (benchmarkLinearFactor k)
  | 0 => inferInstanceAs (IsTopologicalAddGroup ℝ)
  | _ + 1 => inferInstanceAs (IsTopologicalAddGroup ShrinkLinearReal)

private instance instContinuousSMulBenchmark :
    ∀ k, ContinuousSMul ℝ (benchmarkLinearFactor k)
  | 0 => inferInstanceAs (ContinuousSMul ℝ ℝ)
  | _ + 1 => inferInstanceAs (ContinuousSMul ℝ ShrinkLinearReal)

private instance instIsIsometricVAddBenchmark :
    ∀ k, IsIsometricVAdd (benchmarkLinearFactor k) (benchmarkLinearFactor k)
  | 0 => inferInstanceAs (IsIsometricVAdd ℝ ℝ)
  | _ + 1 => inferInstanceAs (IsIsometricVAdd ShrinkLinearReal ShrinkLinearReal)

private instance instNontrivialBenchmark :
    ∀ k, Nontrivial (benchmarkLinearFactor k)
  | 0 => inferInstanceAs (Nontrivial ℝ)
  | _ + 1 => inferInstanceAs (Nontrivial ShrinkLinearReal)

private instance instIsStrictlyConvexLinearMetricBenchmark :
    ∀ k, IsStrictlyConvexLinearMetric (benchmarkLinearFactor k)
  | 0 => inferInstanceAs (IsStrictlyConvexLinearMetric ℝ)
  | _ + 1 => inferInstanceAs (IsStrictlyConvexLinearMetric ShrinkLinearReal)

private lemma isBounded_univ_shrinkLinearReal :
    Bornology.IsBounded (Set.univ : Set ShrinkLinearReal) := by
  rw [Metric.isBounded_iff]
  exact ⟨1, fun x _ y _ ↦ (ShrinkLinearReal.dist_def x y).trans_le
    (boundedShrinkDist_lt_one x.val y.val).le⟩

private lemma strictConvexSpace_piLp_two {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, StrictConvexSpace ℝ (X i)] :
    StrictConvexSpace ℝ (PiLp 2 X) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have hmid : ‖(2⁻¹ : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hsq (u : PiLp 2 X) : ∑ i : ι, ‖u i‖ ^ (2 : ℝ) = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 X u]
    exact Finset.sum_congr rfl fun i _ ↦ Real.rpow_two (‖u i‖)
  have hle_pt (i : ι) :
      ‖((2⁻¹ : ℝ) • (f + g)) i‖ ^ (2 : ℝ) ≤
        2⁻¹ * ‖f i‖ ^ (2 : ℝ) + 2⁻¹ * ‖g i‖ ^ (2 : ℝ) := by
    have hconv := (TauCeti.strictConvexOn_norm_rpow (E := X i) one_lt_two).convexOn
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using
      hconv.2 (mem_univ (f i)) (mem_univ (g i)) (by norm_num) (by norm_num) (by norm_num)
  have heq_pt := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle_pt i).1 <| by
    rw [hsq, hmid, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsq, hsq, hf, hg]
    norm_num
  ext i
  by_contra hne
  have hlt := (TauCeti.strictConvexOn_norm_rpow (E := X i) one_lt_two).2
    (mem_univ (f i)) (mem_univ (g i)) hne (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hpt := heq_pt i (Finset.mem_univ i)
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] at hpt hlt
  linarith

end PrivateHelpers

/-! ### Nathanson's Countable Product of Linear Metric Spaces (Section 3, Remark 3) -/

section NathansonProdEquivalence

variable {X : ℕ → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
  [∀ k, MetricSpace (X k)] [∀ k, IsTopologicalAddGroup (X k)]
  [∀ k, ContinuousSMul ℝ (X k)] [∀ k, IsIsometricVAdd (X k) (X k)]
  [∀ k, Nontrivial (X k)]

/-- Given a countable family of nontrivial real linear metric spaces `X k` in which all but
finitely many factors are bounded and every factor has strictly convex positive-radius closed balls,
Nathanson's countable product metric space `(∀ k, X k, D)` is round if and only if every factor
`X k` satisfies Ahuja–Narang–Trehan strict convexity. -/
theorem isRound_nathansonProdMetricSpace_iff_forall_isStrictlyConvexLinearMetric
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite)
    (hball : ∀ (k : ℕ) (x : X k) {r : ℝ}, 0 < r → StrictConvex ℝ (closedBall x r)) :
    @IsRound (∀ k, X k) (nathansonProdMetricSpace X hfin) ↔
      ∀ k : ℕ, IsStrictlyConvexLinearMetric (X k) := by
  rw [isRound_nathansonProdMetricSpace_iff]
  refine forall_congr' fun k ↦ ?_
  rw [isStrictlyConvexLinearMetric_iff_strictConvex_closedBall_and_isRound]
  exact ⟨fun hr ↦ ⟨hball k, hr⟩, And.right⟩

end NathansonProdEquivalence

/-- Concrete non-degenerate joint inhabitation check (`0 ↦ ℝ`, `k + 1 ↦ Metric.ShrinkLinearReal`)
witnessing an unbounded `0`-th factor together with bounded non-normed tail factors satisfying all
real linear metric space hypotheses, finiteness of unbounded indices, factorwise strict ball
convexity, roundness of Nathanson's product metric, and factorwise strict convexity. -/
theorem inhabit_nathansonProd_strictConvex_factors :
    ∃ (X : ℕ → Type)
      (ha : ∀ k, AddCommGroup (X k)) (hm : ∀ k, Module ℝ (X k))
      (hd : ∀ k, MetricSpace (X k)) (hn : ∀ k, Nontrivial (X k)),
      (∀ k, @IsTopologicalAddGroup (X k) (hd k).toUniformSpace.toTopologicalSpace
        (ha k).toAddGroup) ∧
      (∀ k, @ContinuousSMul ℝ (X k)
        (hm k).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul _
        (hd k).toUniformSpace.toTopologicalSpace) ∧
      (∀ k, @IsIsometricVAdd (X k) (X k) (hd k).toPseudoEMetricSpace
        (@instVAddOfAdd (X k) (ha k).toAdd)) ∧
      ¬ @Bornology.IsBounded (X 0) (hd 0).toBornology Set.univ ∧
      (∀ k, @Bornology.IsBounded (X (k + 1)) (hd (k + 1)).toBornology Set.univ) ∧
      ∃ hfin : {k : ℕ | ¬ @Bornology.IsBounded (X k) (hd k).toBornology Set.univ}.Finite,
        (∀ (k : ℕ) (x : X k) {r : ℝ}, 0 < r →
          @StrictConvex ℝ (X k) _ _
            (hd k).toUniformSpace.toTopologicalSpace
            (ha k).toAddCommMonoid
            (hm k).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
            (@closedBall (X k) (hd k).toPseudoMetricSpace x r)) ∧
        @IsRound (∀ k, X k) (@nathansonProdMetricSpace X hd hn hfin) ∧
        (∀ k : ℕ, @IsStrictlyConvexLinearMetric (X k) (ha k) (hm k) (hd k)) := by
  have hunb0 : ¬ Bornology.IsBounded (Set.univ : Set (benchmarkLinearFactor 0)) := by
    change ¬ Bornology.IsBounded (Set.univ : Set ℝ)
    exact NormedSpace.unbounded_univ ℝ ℝ
  have hb_succ : ∀ k, Bornology.IsBounded (Set.univ : Set (benchmarkLinearFactor (k + 1))) :=
    fun _ ↦ isBounded_univ_shrinkLinearReal
  have hfin :
      {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (benchmarkLinearFactor k))}.Finite := by
    refine (Set.finite_singleton 0).subset fun k hk ↦ ?_
    cases k with
    | zero => rfl
    | succ n => exact False.elim (hk (hb_succ n))
  have hball : ∀ (k : ℕ) (x : benchmarkLinearFactor k) {r : ℝ}, 0 < r →
      StrictConvex ℝ (closedBall x r) :=
    fun _ x {r} hr ↦ strictConvex_closedBall_of_isStrictlyConvexLinearMetric x hr
  have hsc : ∀ k : ℕ, IsStrictlyConvexLinearMetric (benchmarkLinearFactor k) := inferInstance
  have hround : @IsRound (∀ k, benchmarkLinearFactor k)
      (nathansonProdMetricSpace benchmarkLinearFactor hfin) :=
    (isRound_nathansonProdMetricSpace_iff_forall_isStrictlyConvexLinearMetric hfin hball).mpr hsc
  exact ⟨benchmarkLinearFactor, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hunb0, hb_succ, hfin, hball, hround, hsc⟩

section NathansonProdNoStrictBallConvexity

variable {X : ℕ → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
  [∀ k, MetricSpace (X k)] [∀ k, IsTopologicalAddGroup (X k)]
  [∀ k, ContinuousSMul ℝ (X k)] [∀ k, Nontrivial (X k)]

/-- For any countable family of nontrivial real topological vector spaces `X k` equipped with
compatible metrics in which all but finitely many factors are bounded, Nathanson's countable
product metric space `(∀ k, X k, D)` fails to have strictly convex positive-radius closed balls. -/
theorem not_forall_strictConvex_closedBall_nathansonProdMetricSpace
    (hfin : {k : ℕ | ¬ Bornology.IsBounded (Set.univ : Set (X k))}.Finite) :
    ¬ ∀ (x : ∀ k, X k) {r : ℝ}, 0 < r →
      StrictConvex ℝ
        (@closedBall (∀ k, X k) (nathansonProdMetricSpace X hfin).toPseudoMetricSpace x r) := by
  classical
  let _ : MetricSpace (∀ k, X k) := nathansonProdMetricSpace X hfin
  intro hSC
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : X 0)
  let a : ∀ k, X k := Function.update 0 0 a₀
  have ha_ne : a ≠ 0 := fun h ↦ ha₀ (by simpa [a] using congrFun h 0)
  have ha_pos : 0 < dist a 0 := dist_pos.mpr ha_ne
  let r : ℝ := dist a 0 / 2
  have hr : 0 < r := half_pos ha_pos
  have hφ_cont : Continuous (fun t : ℝ ↦ dist (t • a) (0 : ∀ k, X k)) :=
    (continuous_id.smul continuous_const).dist continuous_const
  have hr_mem : r ∈ Icc (dist ((0 : ℝ) • a) (0 : ∀ k, X k)) (dist ((1 : ℝ) • a) 0) := by
    rw [zero_smul, dist_self, one_smul]
    exact ⟨hr.le, (half_lt_self ha_pos).le⟩
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hr_mem
  let w : ∀ k, X k := t₀ • a
  have hw_dist : dist w 0 = r := ht₀
  have hw_mem : w ∈ closedBall (0 : ∀ k, X k) r := mem_closedBall.mpr hw_dist.le
  have hw_zero_of_ne : ∀ {k : ℕ}, k ≠ 0 → w k = 0 := fun {k} hk ↦ by
    simp [w, a, Function.update_of_ne hk]
  obtain ⟨N, hN_pos, hbN, hN_pow⟩ := exists_gt_bounded_and_half_pow_lt hfin 0 hr
  obtain ⟨vN, hvN⟩ := exists_ne (0 : X N)
  let e : ∀ k, X k := Function.update 0 N vN
  have he_ne : e ≠ 0 := fun h ↦ hvN (by simpa [e] using congrFun h N)
  have hce_mem : ∀ c : ℝ, c • e ∈ closedBall (0 : ∀ k, X k) r := by
    intro c
    have hce_eq : c • e = Function.update (0 : ∀ k, X k) N (c • vN) := by
      ext k
      by_cases hk : k = N
      · subst hk; simp [e]
      · simp [e, Function.update_of_ne hk]
    rw [mem_closedBall, hce_eq, nathansonProdMetricSpace_dist, nathansonProdDist_update_self]
    have hterm : dist (c • vN) ((0 : ∀ k, X k) N) / (nathansonScale (X N) * (2 : ℝ) ^ (N + 1)) =
        nathansonProdTerm (Function.update (0 : ∀ k, X k) N (c • vN)) 0 N := by
      simp [nathansonProdTerm_def]
    rw [hterm]
    exact ((nathansonProdTerm_le_half_pow hbN).trans_lt hN_pow).le
  have hconv : Convex ℝ (closedBall (0 : ∀ k, X k) r) := (hSC 0 hr).convex
  have hw_shift_mem : ∀ s : ℝ, w + s • e ∈ closedBall (0 : ∀ k, X k) r := by
    intro s
    let lam : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)
    have hseq_mem : ∀ m : ℕ, lam m • w + s • e ∈ closedBall (0 : ∀ k, X k) r := by
      intro m
      have hlam0 : 0 ≤ lam m := by positivity
      have hlam1 : 0 ≤ 1 - lam m := by
        dsimp [lam]
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hcomb := hconv hw_mem (hce_mem (((m : ℝ) + 2) * s)) hlam0 hlam1 (add_sub_cancel _ _)
      have hsimp : (1 - lam m) • ((((m : ℝ) + 2) * s) • e) = s • e := by
        rw [smul_smul]
        congr 1
        dsimp [lam]
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring
      rwa [hsimp] at hcomb
    have hlam_tend : Tendsto lam atTop (𝓝 (1 : ℝ)) := by
      have hrew : lam = fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2) := funext fun m ↦ by
        dsimp [lam]; field_simp; ring
      rw [hrew]
      have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    have htend : Tendsto (fun m : ℕ ↦ lam m • w + s • e) atTop (𝓝 (w + s • e)) := by
      simpa using (hlam_tend.smul (tendsto_const_nhds (x := w))).add
        (tendsto_const_nhds (x := s • e))
    exact isClosed_closedBall.mem_of_tendsto htend (Eventually.of_forall hseq_mem)
  have hw_add : w + e ∈ closedBall (0 : ∀ k, X k) r := by simpa using hw_shift_mem 1
  have hw_sub : w - e ∈ closedBall (0 : ∀ k, X k) r := by
    simpa [sub_eq_add_neg] using hw_shift_mem (-1)
  have hne_pm : w + e ≠ w - e := add_ne_sub_of_ne_zero w he_ne
  have hw_int : w ∈ interior (closedBall (0 : ∀ k, X k) r) := by
    have hmid := hSC 0 hr hw_add hw_sub hne_pm (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    rwa [← smul_add, midpoint_add_sub_cancel] at hmid
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw_int)
  obtain ⟨M, hNM, hbM, hM_pow⟩ := exists_gt_bounded_and_half_pow_lt hfin N hε
  have hM_ne_zero : M ≠ 0 := (hN_pos.trans hNM).ne'
  have hwM : w M = 0 := hw_zero_of_ne hM_ne_zero
  obtain ⟨uM, huM⟩ := exists_ne (0 : X M)
  let z : ∀ k, X k := Function.update w M uM
  have hzw_lt : dist z w < ε := by
    rw [nathansonProdMetricSpace_dist, nathansonProdDist_update_self]
    have hterm : dist uM (w M) / (nathansonScale (X M) * (2 : ℝ) ^ (M + 1)) =
        nathansonProdTerm z w M := by
      simp [z, nathansonProdTerm_def]
    rw [hterm]
    exact (nathansonProdTerm_le_half_pow hbM).trans_lt hM_pow
  have hz_le : nathansonProdDist 0 z ≤ r := by
    have hz_mem : z ∈ closedBall (0 : ∀ k, X k) r := hball_sub (mem_ball.mpr hzw_lt)
    rw [mem_closedBall, nathansonProdMetricSpace_dist, nathansonProdDist_comm] at hz_mem
    exact hz_mem
  have hz_gt : r < nathansonProdDist 0 z := by
    have hdiff := nathansonProdDist_update_right hfin 0 w M uM
    have hw0 : nathansonProdDist 0 w = r := by
      rw [nathansonProdDist_comm, ← nathansonProdMetricSpace_dist]
      exact hw_dist
    have hpos : 0 < (dist ((0 : ∀ k, X k) M) uM - dist ((0 : ∀ k, X k) M) (w M)) /
        (nathansonScale (X M) * (2 : ℝ) ^ (M + 1)) := by
      rw [Pi.zero_apply, hwM, dist_self, sub_zero, dist_comm]
      exact div_pos (dist_pos.mpr huM) (mul_pos nathansonScale_pos (by positivity))
    change nathansonProdDist 0 z - nathansonProdDist 0 w = _ at hdiff
    linarith
  exact hz_gt.not_ge hz_le

end NathansonProdNoStrictBallConvexity

/-! ### Obstruction on Infinite Countable Products and Positive Companions (Section 3, Remark 4) -/

section CountableProductObstruction

variable {X : ℕ → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
  [∀ k, TopologicalSpace (X k)] [∀ k, IsTopologicalAddGroup (X k)]
  [∀ k, ContinuousSMul ℝ (X k)] [∀ k, Nontrivial (X k)]

/-- No countable product `∀ k : ℕ, X k` of nontrivial real topological vector spaces admits a
metric inducing the product topology and satisfying Ahuja–Narang–Trehan strict convexity
`Metric.IsStrictlyConvexLinearMetric`. -/
theorem not_exists_compatible_strictlyConvexLinearMetric_pi_nat :
    ¬ ∃ m : MetricSpace (∀ k, X k),
      m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace ∧
      @IsStrictlyConvexLinearMetric (∀ k, X k) _ _ m := by
  classical
  rintro ⟨m, htop, hsc⟩
  let d0 : (∀ k, X k) → ℝ := fun z ↦ @Dist.dist (∀ k, X k) m.toDist z 0
  have hd0_cont : Continuous d0 := by
    have hm := continuous_dist_const_of_metricSpace m 0
    rwa [htop] at hm
  have hd0_zero : d0 0 = 0 := @dist_self (∀ k, X k) m.toPseudoMetricSpace 0
  have hd0_pos : ∀ {z : ∀ k, X k}, z ≠ 0 → 0 < d0 z := fun {z} hz ↦
    @dist_pos (∀ k, X k) m z 0 |>.mpr hz
  have hd0_mid : ∀ {r : ℝ}, 0 < r → ∀ {u v : ∀ k, X k}, u ≠ v → d0 u ≤ r → d0 v ≤ r →
      d0 ((2⁻¹ : ℝ) • (u + v)) < r :=
    fun {r} hr {u v} huv hu hv ↦
      @dist_midpoint_lt_of_isStrictlyConvexLinearMetric (∀ k, X k) _ _ m hsc r hr u v huv hu hv
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : X 0)
  let a : ∀ k, X k := Pi.single 0 a₀
  have ha_ne : a ≠ 0 := fun h ↦ ha₀ (by simpa [a] using congrFun h 0)
  have ha_pos : 0 < d0 a := hd0_pos ha_ne
  let r : ℝ := d0 a / 2
  have hr : 0 < r := half_pos ha_pos
  have hφ_cont : Continuous (fun t : ℝ ↦ d0 (t • a)) :=
    hd0_cont.comp (continuous_id.smul continuous_const)
  have hr_mem : r ∈ Icc (d0 ((0 : ℝ) • a)) (d0 ((1 : ℝ) • a)) := by
    rw [zero_smul, hd0_zero, one_smul]
    exact ⟨hr.le, (half_lt_self ha_pos).le⟩
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hr_mem
  let w : ∀ k, X k := t₀ • a
  have hw_eq : d0 w = r := ht₀
  let U : Set (∀ k, X k) := d0 ⁻¹' Iio r
  have hUo : IsOpen U := isOpen_Iio.preimage hd0_cont
  have h0U : (0 : ∀ k, X k) ∈ U := by
    change d0 0 < r
    rwa [hd0_zero]
  obtain ⟨F, V, hFV_open, hFV_sub⟩ := isOpen_pi_iff.mp hUo 0 h0U
  let N : ℕ := F.sup id + 1
  have hN_not_mem : N ∉ F := by
    intro hN
    have hle : N ≤ F.sup id := Finset.le_sup (f := id) hN
    omega
  obtain ⟨vN, hvN⟩ := exists_ne (0 : X N)
  let e : ∀ k, X k := Pi.single N vN
  have he_ne : e ≠ 0 := fun h ↦ hvN (by simpa [e] using congrFun h N)
  let B : Set (∀ k, X k) := d0 ⁻¹' Iic r
  have hBc : IsClosed B := isClosed_Iic.preimage hd0_cont
  have hwB : w ∈ B := hw_eq.le
  have hceB : ∀ c : ℝ, c • e ∈ B := by
    intro c
    have hpi : c • e ∈ (F : Set ℕ).pi V := by
      intro k hk
      have hkN : k ≠ N := fun h ↦ hN_not_mem (h ▸ hk)
      simp only [e, Pi.smul_apply, Pi.single_eq_of_ne hkN, smul_zero]
      exact (hFV_open k hk).2
    exact le_of_lt (hFV_sub hpi)
  have hB_mid : ∀ {u v : ∀ k, X k}, u ∈ B → v ∈ B → (2⁻¹ : ℝ) • (u + v) ∈ B := by
    intro u v hu hv
    rcases eq_or_ne u v with rfl | huv
    · rw [← two_smul ℝ u, smul_smul]
      simpa using hu
    · exact (hd0_mid hr huv hu hv).le
  have hdyadic : ∀ (n : ℕ) {z : ∀ k, X k}, z ∈ B →
      (1 - (2⁻¹ : ℝ) ^ n) • w + ((2⁻¹ : ℝ) ^ n) • z ∈ B := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simpa using hz
    | succ n ih =>
      intro z hz
      exact midpoint_dyadic_combo w z n ▸ hB_mid hwB (ih hz)
  have hw_shift_B : ∀ s : ℝ, w + s • e ∈ B := by
    intro s
    have hseq : ∀ n : ℕ, (1 - (2⁻¹ : ℝ) ^ n) • w + s • e ∈ B := by
      intro n
      have h1 := hdyadic n (hceB ((2 : ℝ) ^ n * s))
      have hsimp : ((2⁻¹ : ℝ) ^ n) • (((2 : ℝ) ^ n * s) • e) = s • e := by
        rw [smul_smul]
        congr 1
        rw [inv_pow, inv_mul_cancel_left₀ (by positivity)]
      rwa [hsimp] at h1
    have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have h1_tend : Tendsto (fun n : ℕ ↦ 1 - (2⁻¹ : ℝ) ^ n) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    have htend : Tendsto (fun n : ℕ ↦ (1 - (2⁻¹ : ℝ) ^ n) • w + s • e) atTop (𝓝 (w + s • e)) := by
      simpa using (h1_tend.smul (tendsto_const_nhds (x := w))).add
        (tendsto_const_nhds (x := s • e))
    exact hBc.mem_of_tendsto htend (Eventually.of_forall hseq)
  have hw_add : w + e ∈ B := by simpa using hw_shift_B 1
  have hw_sub : w - e ∈ B := by simpa [sub_eq_add_neg] using hw_shift_B (-1)
  have hlt : d0 ((2⁻¹ : ℝ) • ((w + e) + (w - e))) < r :=
    hd0_mid hr (add_ne_sub_of_ne_zero w he_ne) hw_add hw_sub
  rw [midpoint_add_sub_cancel, hw_eq] at hlt
  exact lt_irrefl r hlt

end CountableProductObstruction

/-- The countable product `ℕ → ℝ` admits no metric inducing the product topology that is bounded,
translation-invariant, and strictly convex in the sense of `Metric.IsStrictlyConvexLinearMetric`. -/
theorem not_exists_compatible_bounded_isIsometricVAdd_strictlyConvex_pi_real :
    ¬ ∃ m : MetricSpace (ℕ → ℝ),
      m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace ∧
      @Bornology.IsBounded (ℕ → ℝ) m.toBornology Set.univ ∧
      @IsIsometricVAdd (ℕ → ℝ) (ℕ → ℝ) m.toPseudoEMetricSpace _ ∧
      @IsStrictlyConvexLinearMetric (ℕ → ℝ) _ _ m := by
  rintro ⟨m, htop, -, -, hsc⟩
  exact not_exists_compatible_strictlyConvexLinearMetric_pi_nat ⟨m, htop, hsc⟩

section PositiveCompanions

/-- Every countable product `∀ k : ℕ, X k` of nontrivial strictly convex real linear metric spaces
admits a metric inducing the product topology that is bounded, translation-invariant, round, and
sleek. -/
theorem exists_compatible_bounded_isIsometricVAdd_isRound_and_isSleek_pi_nat
    {X : ℕ → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
    [∀ k, MetricSpace (X k)] [∀ k, IsTopologicalAddGroup (X k)]
    [∀ k, ContinuousSMul ℝ (X k)] [∀ k, IsIsometricVAdd (X k) (X k)]
    [∀ k, Nontrivial (X k)] [∀ k, IsStrictlyConvexLinearMetric (X k)] :
    ∃ m : MetricSpace (∀ k, X k),
      m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace ∧
      @Bornology.IsBounded (∀ k, X k) m.toBornology Set.univ ∧
      @IsIsometricVAdd (∀ k, X k) (∀ k, X k) m.toPseudoEMetricSpace _ ∧
      @IsRound (∀ k, X k) m ∧
      @IsSleek (∀ k, X k) m := by
  have hb : ∀ k, @Bornology.IsBounded (X k) (boundedShrinkMetricSpace (X k)).toBornology
      Set.univ := fun _ ↦ isBounded_univ_boundedShrinkMetricSpace
  have hfin :
      {k : ℕ | ¬ @Bornology.IsBounded (X k) (boundedShrinkMetricSpace (X k)).toBornology
        Set.univ}.Finite :=
    Set.finite_empty.subset fun k hk ↦ hk (hb k)
  have hvadd :
      ∀ k, @IsIsometricVAdd (X k) (X k)
        (boundedShrinkMetricSpace (X k)).toPseudoEMetricSpace _ :=
    fun _ ↦ isIsometricVAdd_boundedShrinkMetricSpace
  have hround_k : ∀ k, @IsRound (X k) (boundedShrinkMetricSpace (X k)) := fun k ↦ by
    have _ : IsRound (X k) := isRound_of_isStrictlyConvexLinearMetric
    exact isRound_boundedShrinkMetricSpace
  have hsleek_k : ∀ k, @IsSleek (X k) (boundedShrinkMetricSpace (X k)) := fun k ↦ by
    have _ : IsSleek (X k) := isSleek_of_isStrictlyConvexLinearMetric
    exact isSleek_boundedShrinkMetricSpace
  let m' : ∀ k, MetricSpace (X k) := fun k ↦ boundedShrinkMetricSpace (X k)
  refine ⟨@nathansonProdMetricSpace X m' ‹_› hfin, rfl,
    @isBounded_univ_nathansonProdMetricSpace_of_forall_isBounded X m' ‹_› hb hfin,
    @isIsometricVAdd_nathansonProdMetricSpace X m' ‹_› _ hvadd hfin,
    (@isRound_nathansonProdMetricSpace_iff X m' ‹_› hfin).mpr hround_k,
    @isSleek_nathansonProdMetricSpace_of_forall X m' ‹_› hfin hsleek_k⟩

/-- Every finite product `∀ i : Fin n, X i` of strictly convex real normed spaces admits a metric
inducing the product topology that is bounded, translation-invariant, and strictly convex in the
sense of `Metric.IsStrictlyConvexLinearMetric`. -/
theorem exists_compatible_bounded_isIsometricVAdd_isStrictlyConvexLinearMetric_pi_fin
    {n : ℕ} {X : Fin n → Type*} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace ℝ (X i)] [∀ i, StrictConvexSpace ℝ (X i)] :
    ∃ m : MetricSpace (∀ i, X i),
      m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace ∧
      @Bornology.IsBounded (∀ i, X i) m.toBornology Set.univ ∧
      @IsIsometricVAdd (∀ i, X i) (∀ i, X i) m.toPseudoEMetricSpace _ ∧
      @IsStrictlyConvexLinearMetric (∀ i, X i) _ _ m := by
  have _ : StrictConvexSpace ℝ (PiLp 2 X) := strictConvexSpace_piLp_two X
  have hsc₀ : @IsStrictlyConvexLinearMetric (∀ i, X i) _ _
      (PiLp.normedAddCommGroupToPi 2 X).toMetricSpace := by
    refine @IsStrictlyConvexLinearMetric.mk (∀ i, X i) _ _
      (PiLp.normedAddCommGroupToPi 2 X).toMetricSpace fun r hr x y hxy hx hy ↦ ?_
    have hxy' : WithLp.toLp 2 x ≠ WithLp.toLp 2 y :=
      fun h ↦ hxy (WithLp.toLp_injective 2 h)
    have hx' : dist (WithLp.toLp 2 x) 0 ≤ r := hx
    have hy' : dist (WithLp.toLp 2 y) 0 ≤ r := hy
    exact dist_midpoint_lt_of_isStrictlyConvexLinearMetric (X := PiLp 2 X) hr hxy' hx' hy'
  have hvadd₀ : @IsIsometricVAdd (∀ i, X i) (∀ i, X i)
      (PiLp.normedAddCommGroupToPi 2 X).toMetricSpace.toPseudoEMetricSpace _ :=
    @IsIsometricVAdd.mk (∀ i, X i) (∀ i, X i)
      (PiLp.normedAddCommGroupToPi 2 X).toMetricSpace.toPseudoEMetricSpace _ fun c ↦
      @Isometry.of_dist_eq (∀ i, X i) (∀ i, X i)
        (PiLp.normedAddCommGroupToPi 2 X).toPseudoMetricSpace
        (PiLp.normedAddCommGroupToPi 2 X).toPseudoMetricSpace (c +ᵥ ·) fun x y ↦
        dist_vadd (WithLp.toLp 2 c) (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  let m₀ : MetricSpace (∀ i, X i) := (PiLp.normedAddCommGroupToPi 2 X).toMetricSpace
  refine ⟨@boundedShrinkMetricSpace (∀ i, X i) m₀, rfl,
    @isBounded_univ_boundedShrinkMetricSpace (∀ i, X i) m₀,
    @isIsometricVAdd_boundedShrinkMetricSpace (∀ i, X i) m₀ _ hvadd₀,
    @isStrictlyConvexLinearMetric_boundedShrinkMetricSpace (∀ i, X i) _ _ m₀ hsc₀⟩

end PositiveCompanions

end Metric

end Papers.arxiv_2108_11203
