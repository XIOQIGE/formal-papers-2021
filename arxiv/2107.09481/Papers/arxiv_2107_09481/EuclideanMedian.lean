module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2107_09481.Defs
public import Papers.arxiv_2107_09481.MetricCenters

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean 1-Median Maurey Sampling Engine

Self-contained Euclidean $1$-median convex-hull approximation machinery supporting Theorem
`thm:euclidean_centers` (`main.tex:699–711`, adapting [Bhattacharya2018]):

## Main definitions

* `multisetClusterCost`: sum-of-distances $1$-median objective for an indexed finite multiset
  `M : Fin m → EuclideanSpace ℝ (Fin d)`.
* `IsConvexCombFrom`: witness that a point in $\mathbb{R}^d$ is a convex combination of elements
  from a list `S` lying within a given ball around a target center.
* `euclidHitsCount` and `euclidMaureyCount`: iteration and empirical-average sample sizes.
* `iteratedBlockSamplePMF`: sequential block-sampling distribution drawing `t` independent
  blocks of `B` i.i.d. samples from a distribution `μ`.
* `allTupleSums` and `allTupleAverages`: deterministic enumeration of all `N`-tuple empirical
  averages drawn from a candidate pool `pool`.

## Main results

* `exists_multisetGeometricMedian`: existence of an optimal Euclidean $1$-median for an indexed
  multiset.
* `exists_maurey_average_le`: Maurey empirical-average variance bound proved via greedy
  inner-product induction.
* `exists_convex_step_of_suboptimal`: inner-product progress lemma showing that any suboptimal
  point near `c*` admits a $\ge \delta/4$-fraction of multiset points giving a
  $(1 - \delta^2 / 36)$ squared-distance contraction.
* `exists_maurey_average_approx_of_blockSample`: block-sampling probability bound under any
  distribution `μ` dominating `p_dom · Unif(M)`.
* `exists_maurey_average_approx_deterministic`: deterministic corollary when all points of `M`
  are already contained in the candidate pool.
-/

public section

namespace Papers.arxiv_2107_09481

open scoped ENNReal
open Cslib.Probability.PMF

section MultisetMedian

/-- Sum-of-distances cost of an indexed finite multiset `M : Fin m → EuclideanSpace ℝ (Fin d)`
with respect to center `c`. -/
noncomputable def multisetClusterCost {d m : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (M : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ a : Fin m, dist (M a) c

/-- Explicit sum formula for `multisetClusterCost`. -/
theorem multisetClusterCost_eq_sum {d m : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (M : Fin m → EuclideanSpace ℝ (Fin d)) :
    multisetClusterCost c M = ∑ a : Fin m, dist (M a) c := by rfl

/-- `multisetClusterCost` is nonnegative. -/
theorem multisetClusterCost_nonneg {d m : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (M : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ multisetClusterCost c M :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Shifting the center from `c'` to `c` increases `multisetClusterCost` by at most
`m * dist c' c`. -/
theorem multisetClusterCost_le_add_mul {d m : ℕ} (c c' : EuclideanSpace ℝ (Fin d))
    (M : Fin m → EuclideanSpace ℝ (Fin d)) :
    multisetClusterCost c M ≤ multisetClusterCost c' M + (m : ℝ) * dist c' c := by
  rw [multisetClusterCost_eq_sum, multisetClusterCost_eq_sum]
  calc ∑ a : Fin m, dist (M a) c
      ≤ ∑ a : Fin m, (dist (M a) c' + dist c' c) :=
        Finset.sum_le_sum fun a _ ↦ dist_triangle (M a) c' c
    _ = (∑ a : Fin m, dist (M a) c') + (m : ℝ) * dist c' c := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Perturbing the points of an indexed multiset `M` to `M'` changes the cluster cost by at most
the sum of point displacements. -/
theorem multisetClusterCost_le_of_perturb {d m : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (M M' : Fin m → EuclideanSpace ℝ (Fin d)) :
    multisetClusterCost c M ≤
      multisetClusterCost c M' + ∑ a : Fin m, dist (M a) (M' a) := by
  rw [multisetClusterCost_eq_sum, multisetClusterCost_eq_sum]
  calc ∑ a : Fin m, dist (M a) c
      ≤ ∑ a : Fin m, (dist (M a) (M' a) + dist (M' a) c) :=
        Finset.sum_le_sum fun a _ ↦ dist_triangle (M a) (M' a) c
    _ = (∑ a : Fin m, dist (M' a) c) + ∑ a : Fin m, dist (M a) (M' a) := by
        rw [Finset.sum_add_distrib, add_comm]

/-- Every indexed finite multiset in $\mathbb{R}^d$ admits an optimal Euclidean $1$-median. -/
theorem exists_multisetGeometricMedian {d m : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ c : EuclideanSpace ℝ (Fin d), ∀ c' : EuclideanSpace ℝ (Fin d),
      multisetClusterCost c M ≤ multisetClusterCost c' M := by
  by_cases hm : 0 < m
  · let a0 : Fin m := ⟨0, hm⟩
    set R : ℝ := multisetClusterCost (M a0) M
    have hR : 0 ≤ R := multisetClusterCost_nonneg _ _
    have hcomp : IsCompact (Metric.closedBall (M a0) R) := isCompact_closedBall (M a0) R
    have hne : (Metric.closedBall (M a0) R).Nonempty := ⟨M a0, Metric.mem_closedBall_self hR⟩
    have hcont : Continuous fun c : EuclideanSpace ℝ (Fin d) ↦ multisetClusterCost c M := by
      have hgen : ∀ S : Finset (Fin m),
          Continuous fun c : EuclideanSpace ℝ (Fin d) ↦ ∑ a ∈ S, dist (M a) c := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons a s _ ih =>
          have h1 : Continuous fun c : EuclideanSpace ℝ (Fin d) ↦ dist (M a) c := by fun_prop
          have h2 : Continuous fun c : EuclideanSpace ℝ (Fin d) ↦
              dist (M a) c + ∑ b ∈ s, dist (M b) c := by fun_prop
          simpa only [Finset.sum_cons] using h2
      exact hgen Finset.univ
    obtain ⟨c, _, hcmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    refine ⟨c, fun c' ↦ ?_⟩
    by_cases hball : c' ∈ Metric.closedBall (M a0) R
    · exact hcmin hball
    · have hgt : R < dist c' (M a0) := by
        simpa [Metric.mem_closedBall, not_le] using hball
      have hle1 : multisetClusterCost c M ≤ R := hcmin (Metric.mem_closedBall_self hR)
      have hle2 : dist (M a0) c' ≤ multisetClusterCost c' M := by
        rw [multisetClusterCost_eq_sum]
        exact Finset.single_le_sum (f := fun a ↦ dist (M a) c') (fun _ _ ↦ dist_nonneg)
          (Finset.mem_univ a0)
      rw [dist_comm] at hgt
      linarith
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    exact ⟨0, fun _ ↦ by simp [multisetClusterCost]⟩

end MultisetMedian

section MaureyAndProgress

/-- Witness that `p` is a convex combination of points drawn from `S`, all lying within distance
`B` of `cstar`. -/
def IsConvexCombFrom {d : ℕ} (S : List (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (B : ℝ) (cstar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → ℝ) (y : Fin r → EuclideanSpace ℝ (Fin d)),
    (∀ j, 0 ≤ θ j) ∧ (∑ j, θ j = 1) ∧
    (∀ j, y j ∈ S ∧ dist (y j) cstar ≤ B) ∧ p = ∑ j, θ j • y j

/-- Any single point `x ∈ S` within distance `B` of `cstar` is a convex combination from `S`. -/
theorem isConvexCombFrom_singleton {d : ℕ} {S : List (EuclideanSpace ℝ (Fin d))}
    {x cstar : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hx : x ∈ S) (hB : dist x cstar ≤ B) :
    IsConvexCombFrom S x B cstar :=
  ⟨1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ by norm_num, by simp, fun _ ↦ ⟨hx, hB⟩, by simp⟩

/-- Monotonicity of `IsConvexCombFrom` under list inclusion. -/
theorem isConvexCombFrom_mono {d : ℕ} {S₁ S₂ : List (EuclideanSpace ℝ (Fin d))}
    {p cstar : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hsub : ∀ x ∈ S₁, x ∈ S₂) (h : IsConvexCombFrom S₁ p B cstar) :
    IsConvexCombFrom S₂ p B cstar := by
  rcases h with ⟨r, θ, y, hθ0, hθ1, hy, hp⟩
  exact ⟨r, θ, y, hθ0, hθ1, fun j ↦ ⟨hsub _ (hy j).1, (hy j).2⟩, hp⟩

/-- Closure of `IsConvexCombFrom` under convex combination with another point `x ∈ S`. -/
theorem isConvexCombFrom_combo {d : ℕ} {S : List (EuclideanSpace ℝ (Fin d))}
    {p x cstar : EuclideanSpace ℝ (Fin d)} {B lam : ℝ}
    (hp : IsConvexCombFrom S p B cstar) (hx : x ∈ S) (hxB : dist x cstar ≤ B)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsConvexCombFrom S ((1 - lam) • p + lam • x) B cstar := by
  rcases hp with ⟨r, θ, y, hθ0, hθ1, hy, hp_eq⟩
  refine ⟨r + 1, Fin.snoc (fun j ↦ (1 - lam) * θ j) lam, Fin.snoc y x, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa using hlam0
    · simpa using mul_nonneg (by linarith) (hθ0 i)
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, hθ1, mul_one]
    ring
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa using ⟨hx, hxB⟩
    · simpa using hy i
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_smul, ← Finset.smul_sum, hp_eq]

/-- **Maurey Empirical Average Lemma**: if `p` is a convex combination of elements of `S` all
lying within distance `B` of `cstar` and `dist p cstar ≤ Bp`, then for any `N ≥ 1` there exists
an `N`-tuple `g : Fin N → EuclideanSpace ℝ (Fin d)` of elements of `S` whose empirical average
lies within squared distance `(B + Bp) ^ 2 / N` of `p`. -/
theorem exists_maurey_average_le {d N : ℕ} (hN : 0 < N)
    {S : List (EuclideanSpace ℝ (Fin d))} {p cstar : EuclideanSpace ℝ (Fin d)} {B Bp : ℝ}
    (hcomb : IsConvexCombFrom S p B cstar) (hBp : dist p cstar ≤ Bp) :
    ∃ g : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ t : Fin N, g t ∈ S) ∧
      ‖(1 / (N : ℝ)) • (∑ t : Fin N, g t) - p‖ ^ 2 ≤ (B + Bp) ^ 2 / (N : ℝ) := by
  rcases hcomb with ⟨r, θ, y, hθ0, hθ1, hy, hp_eq⟩
  set R : ℝ := B + Bp
  have hR_bound : ∀ j : Fin r, ‖y j - p‖ ≤ R := by
    intro j
    rw [← dist_eq_norm]
    have htri := dist_triangle (y j) cstar p
    rw [dist_comm cstar p] at htri
    linarith [(hy j).2, hBp]
  -- Greedy induction: construct `n`-tuple `g` with `‖∑ t, g t - n • p‖ ^ 2 ≤ n * R ^ 2`.
  have hstep_ind : ∀ n : ℕ, ∃ g : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ t : Fin n, g t ∈ S) ∧
      ‖(∑ t : Fin n, g t) - (n : ℝ) • p‖ ^ 2 ≤ (n : ℝ) * R ^ 2 := by
    intro n
    induction n with
    | zero =>
      exact ⟨Fin.elim0, fun t ↦ Fin.elim0 t, by simp⟩
    | succ n ih =>
      rcases ih with ⟨g, hgS, hgn⟩
      set s : EuclideanSpace ℝ (Fin d) := (∑ t : Fin n, g t) - (n : ℝ) • p
      -- Weighted average of `‖s + (y j - p)‖ ^ 2` over `θ` is at most `‖s‖ ^ 2 + R ^ 2`.
      have hzero_vec : ∑ j : Fin r, θ j • (y j - p) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ1, one_smul, ← hp_eq,
          sub_self]
      have hinner_zero : ∑ j : Fin r, θ j * inner ℝ s (y j - p) = 0 := by
        calc ∑ j : Fin r, θ j * inner ℝ s (y j - p)
            = ∑ j : Fin r, inner ℝ s (θ j • (y j - p)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_smul_right]
          _ = inner ℝ s (∑ j : Fin r, θ j • (y j - p)) := (inner_sum _ _ _).symm
          _ = 0 := by rw [hzero_vec, inner_zero_right]
      have havg_le : ∑ j : Fin r, θ j * ‖s + (y j - p)‖ ^ 2 ≤
          ∑ j : Fin r, θ j * (‖s‖ ^ 2 + R ^ 2) := by
        have hexpand : ∑ j : Fin r, θ j * ‖s + (y j - p)‖ ^ 2 =
            (∑ j : Fin r, θ j) * ‖s‖ ^ 2 + 2 * (∑ j : Fin r, θ j * inner ℝ s (y j - p)) +
              ∑ j : Fin r, θ j * ‖y j - p‖ ^ 2 := by
          have hterm : ∀ j : Fin r, θ j * ‖s + (y j - p)‖ ^ 2 =
              θ j * ‖s‖ ^ 2 + 2 * (θ j * inner ℝ s (y j - p)) + θ j * ‖y j - p‖ ^ 2 := by
            intro j
            rw [norm_add_sq_real]
            ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hexpand, hθ1, one_mul, hinner_zero, mul_zero, add_zero, ← Finset.sum_mul, hθ1,
          one_mul]
        have hsq_le : ∑ j : Fin r, θ j * ‖y j - p‖ ^ 2 ≤ R ^ 2 := by
          calc ∑ j : Fin r, θ j * ‖y j - p‖ ^ 2
              ≤ ∑ j : Fin r, θ j * R ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hR_bound j) 2) (hθ0 j)
            _ = (∑ j : Fin r, θ j) * R ^ 2 := (Finset.sum_mul _ _ _).symm
            _ = R ^ 2 := by rw [hθ1, one_mul]
        linarith
      -- Some index `j0` achieves `‖s + (y j0 - p)‖ ^ 2 ≤ ‖s‖ ^ 2 + R ^ 2`.
      have hex_j : ∃ j0 : Fin r, ‖s + (y j0 - p)‖ ^ 2 ≤ ‖s‖ ^ 2 + R ^ 2 := by
        by_contra hnot
        push Not at hnot
        have hex_pos : ∃ j1 : Fin r, 0 < θ j1 := by
          by_contra hall
          push Not at hall
          have hsum0 : ∑ j : Fin r, θ j = 0 :=
            Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hθ0 j)
          linarith
        obtain ⟨j1, hj1⟩ := hex_pos
        have hlt : ∑ j : Fin r, θ j * (‖s‖ ^ 2 + R ^ 2) <
            ∑ j : Fin r, θ j * ‖s + (y j - p)‖ ^ 2 :=
          Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hnot j)) (hθ0 j))
            ⟨j1, Finset.mem_univ j1, mul_lt_mul_of_pos_left (hnot j1) hj1⟩
        linarith
      obtain ⟨j0, hj0⟩ := hex_j
      refine ⟨Fin.snoc g (y j0), ?_, ?_⟩
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simpa using (hy j0).1
        · simpa using hgS i
      · have hvec : (∑ t : Fin (n + 1), Fin.snoc g (y j0) t) - ((n + 1 : ℕ) : ℝ) • p =
            s + (y j0 - p) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add, Nat.cast_one, add_smul,
            one_smul, s]
          abel
        rw [hvec]
        push_cast
        linarith
  obtain ⟨g, hgS, hgN⟩ := hstep_ind N
  refine ⟨g, hgS, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hvec : (1 / (N : ℝ)) • (∑ t : Fin N, g t) - p =
      (1 / (N : ℝ)) • ((∑ t : Fin N, g t) - (N : ℝ) • p) := by
    rw [smul_sub, smul_smul, one_div_mul_cancel hNpos.ne', one_smul]
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ)),
    mul_pow]
  calc (1 / (N : ℝ)) ^ 2 * ‖(∑ t : Fin N, g t) - (N : ℝ) • p‖ ^ 2
      ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * R ^ 2) := mul_le_mul_of_nonneg_left hgN (by positivity)
    _ = R ^ 2 / (N : ℝ) := by field_simp [hNpos.ne']

/-- **1-Median Convex-Hull Progress Lemma**: if `p` satisfies `dist p cstar ≤ 2 * rbar` and has
cost strictly greater than `(1 + δ) * multisetClusterCost cstar M` (for `0 < δ < 1`), then at
least a `δ / 4` fraction of multiset indices `a ∈ Q` lie within distance `(4 / δ) * rbar` of
`cstar` and give a convex step `((1 - lam) • p + lam • M a)` contracting `‖p - cstar‖ ^ 2` by
at least `(1 - δ ^ 2 / 36)`. -/
theorem exists_convex_step_of_suboptimal {d m : ℕ} (hm : 0 < m)
    (M : Fin m → EuclideanSpace ℝ (Fin d)) (cstar p : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp_near : dist p cstar ≤ 2 * (multisetClusterCost cstar M / (m : ℝ)))
    (hsubopt : (1 + δ) * multisetClusterCost cstar M < multisetClusterCost p M) :
    let rbar := multisetClusterCost cstar M / (m : ℝ)
    let u := p - cstar
    let Q := Finset.univ.filter fun a : Fin m ↦
      inner ℝ (M a - cstar) u < (1 / 2) * ‖u‖ ^ 2 ∧ ‖M a - cstar‖ ≤ 2 * ‖u‖ / δ
    (δ / 4) * (m : ℝ) ≤ (Q.card : ℝ) ∧
      ∀ a ∈ Q, dist (M a) cstar ≤ (4 / δ) * rbar ∧
        ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
          ‖((1 - lam) • p + lam • M a) - cstar‖ ^ 2 ≤ (1 - δ ^ 2 / 36) * ‖p - cstar‖ ^ 2 := by
  intro rbar u Q
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcost_nn : 0 ≤ multisetClusterCost cstar M := multisetClusterCost_nonneg _ _
  have hrbar_nn : 0 ≤ rbar := div_nonneg hcost_nn hmpos.le
  have hu_le : ‖u‖ ≤ 2 * rbar := by simpa [u, dist_eq_norm] using hp_near
  have hu_pos : 0 < ‖u‖ := by
    by_contra hle
    push Not at hle
    have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg u))
    have hpeq : p = cstar := sub_eq_zero.mp hu0
    rw [hpeq] at hsubopt
    nlinarith
  have hrbar_pos : 0 < rbar := by linarith
  -- Cardinality lower bound `|Q| ≥ (δ / 4) * m`.
  have hQ_card : (δ / 4) * (m : ℝ) ≤ (Q.card : ℝ) := by
    have hnotQ : ∀ a ∈ Qᶜ, dist (M a) p - dist (M a) cstar ≤ (δ / 2) * dist (M a) cstar := by
      intro a ha
      simp only [Q, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
        not_lt, not_le] at ha
      rcases ha with hinner | hfar
      · have hsq : ‖M a - p‖ ^ 2 ≤ ‖M a - cstar‖ ^ 2 := by
          have hsub : M a - p = (M a - cstar) - u := by simp [u]
          rw [hsub, norm_sub_sq_real]
          linarith
        have hnorm : ‖M a - p‖ ≤ ‖M a - cstar‖ := by
          nlinarith [norm_nonneg (M a - p), norm_nonneg (M a - cstar)]
        rw [dist_eq_norm, dist_eq_norm]
        have : 0 ≤ (δ / 2) * ‖M a - cstar‖ := mul_nonneg (by positivity) (norm_nonneg _)
        linarith
      · have htri : dist (M a) p - dist (M a) cstar ≤ ‖u‖ := by
          have h1 := dist_triangle (M a) cstar p
          rw [dist_comm cstar p, dist_eq_norm p cstar] at h1
          linarith
        have hmul : ‖u‖ < (δ / 2) * dist (M a) cstar := by
          rw [dist_eq_norm]
          have h1 := mul_lt_mul_of_pos_left hfar (by positivity : (0 : ℝ) < δ / 2)
          have hrew : (δ / 2) * (2 * ‖u‖ / δ) = ‖u‖ := by field_simp [hδ0.ne']
          linarith
        linarith
    have hQ_pt : ∀ a ∈ Q, dist (M a) p - dist (M a) cstar ≤ ‖u‖ := by
      intro a _
      have h1 := dist_triangle (M a) cstar p
      rw [dist_comm cstar p, dist_eq_norm p cstar] at h1
      linarith
    have hdiff_lt : δ * multisetClusterCost cstar M <
        ∑ a : Fin m, (dist (M a) p - dist (M a) cstar) := by
      rw [Finset.sum_sub_distrib, ← multisetClusterCost_eq_sum, ← multisetClusterCost_eq_sum]
      linarith
    have hsplit : ∑ a : Fin m, (dist (M a) p - dist (M a) cstar) ≤
        (Q.card : ℝ) * ‖u‖ + (δ / 2) * multisetClusterCost cstar M := by
      rw [← Finset.sum_add_sum_compl Q (fun a ↦ dist (M a) p - dist (M a) cstar)]
      have h1 : ∑ a ∈ Q, (dist (M a) p - dist (M a) cstar) ≤ (Q.card : ℝ) * ‖u‖ := by
        calc ∑ a ∈ Q, (dist (M a) p - dist (M a) cstar)
            ≤ ∑ _a ∈ Q, ‖u‖ := Finset.sum_le_sum hQ_pt
          _ = (Q.card : ℝ) * ‖u‖ := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ a ∈ Qᶜ, (dist (M a) p - dist (M a) cstar) ≤
          (δ / 2) * multisetClusterCost cstar M := by
        calc ∑ a ∈ Qᶜ, (dist (M a) p - dist (M a) cstar)
            ≤ ∑ a ∈ Qᶜ, (δ / 2) * dist (M a) cstar := Finset.sum_le_sum hnotQ
          _ = (δ / 2) * ∑ a ∈ Qᶜ, dist (M a) cstar := (Finset.mul_sum _ _ _).symm
          _ ≤ (δ / 2) * multisetClusterCost cstar M := by
              rw [multisetClusterCost_eq_sum]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg) (by positivity)
      linarith
    have hcost_eq : multisetClusterCost cstar M = (m : ℝ) * rbar := by
      dsimp only [rbar]; field_simp [hmpos.ne']
    have hmul_le : (Q.card : ℝ) * ‖u‖ ≤ (Q.card : ℝ) * (2 * rbar) :=
      mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg _)
    have hcomb : (δ / 2) * ((m : ℝ) * rbar) < (Q.card : ℝ) * (2 * rbar) := by
      rw [hcost_eq] at hdiff_lt hsplit
      linarith
    nlinarith
  -- Step contraction for every `a ∈ Q`.
  refine ⟨hQ_card, fun a ha ↦ ?_⟩
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases ha with ⟨hinner, hnorm_le⟩
  have hdist_a : dist (M a) cstar ≤ (4 / δ) * rbar := by
    rw [dist_eq_norm]
    have h1 : 2 * ‖u‖ / δ ≤ 2 * (2 * rbar) / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ0.le
    have h2 : 2 * (2 * rbar) / δ = (4 / δ) * rbar := by ring
    linarith
  refine ⟨hdist_a, ?_⟩
  set v : EuclideanSpace ℝ (Fin d) := M a - p
  have hv_eq : v = (M a - cstar) - u := by simp [v, u]
  have huv : inner ℝ u v < -(1 / 2) * ‖u‖ ^ 2 := by
    rw [hv_eq, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  have hv_pos : 0 < ‖v‖ := by
    by_contra hle
    push Not at hle
    have hv0 : v = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg v))
    rw [hv0, inner_zero_right] at huv
    nlinarith [sq_pos_of_pos hu_pos]
  have hv_le : ‖v‖ ≤ (3 / δ) * ‖u‖ := by
    have htri : ‖v‖ ≤ ‖M a - cstar‖ + ‖u‖ := by
      rw [hv_eq]
      exact norm_sub_le (M a - cstar) u
    have h1_lt : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
    have hu_le_div : ‖u‖ ≤ (1 / δ) * ‖u‖ := by nlinarith
    have hrew : 2 * ‖u‖ / δ + (1 / δ) * ‖u‖ = (3 / δ) * ‖u‖ := by ring
    linarith
  set lam : ℝ := min 1 ((-inner ℝ u v) / ‖v‖ ^ 2)
  have hneg_uv_pos : 0 < -inner ℝ u v := by nlinarith [sq_pos_of_pos hu_pos]
  have hlam0 : 0 ≤ lam := le_min (by norm_num) (div_nonneg hneg_uv_pos.le (sq_nonneg _))
  have hlam1 : lam ≤ 1 := min_le_left _ _
  refine ⟨lam, hlam0, hlam1, ?_⟩
  have hvec : ((1 - lam) • p + lam • M a) - cstar = u + lam • v := by
    simp only [u, v, sub_smul, smul_sub, one_smul]
    abel
  rw [hvec, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hlam0, mul_pow]
  by_cases hcase : (-inner ℝ u v) / ‖v‖ ^ 2 ≤ 1
  · have hlam_eq : lam = (-inner ℝ u v) / ‖v‖ ^ 2 := min_eq_right hcase
    rw [hlam_eq]
    have hvsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    have hquad : ‖u‖ ^ 2 + 2 * ((-inner ℝ u v) / ‖v‖ ^ 2 * inner ℝ u v) +
        ((-inner ℝ u v) / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 =
        ‖u‖ ^ 2 - (inner ℝ u v) ^ 2 / ‖v‖ ^ 2 := by
      field_simp [hvsq_pos.ne']
      ring
    rw [hquad]
    have hnum : (1 / 4) * ‖u‖ ^ 4 ≤ (inner ℝ u v) ^ 2 := by
      have : (1 / 2) * ‖u‖ ^ 2 ≤ -inner ℝ u v := by linarith
      nlinarith
    have hden : ‖v‖ ^ 2 ≤ (9 / δ ^ 2) * ‖u‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
      have hrew : ((3 / δ) * ‖u‖) ^ 2 = (9 / δ ^ 2) * ‖u‖ ^ 2 := by ring
      linarith
    have hdrop : (δ ^ 2 / 36) * ‖u‖ ^ 2 ≤ (inner ℝ u v) ^ 2 / ‖v‖ ^ 2 := by
      rw [le_div_iff₀ hvsq_pos]
      have hmul := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ (δ ^ 2 / 36) * ‖u‖ ^ 2)
      have hrew : (δ ^ 2 / 36) * ‖u‖ ^ 2 * ((9 / δ ^ 2) * ‖u‖ ^ 2) = (1 / 4) * ‖u‖ ^ 4 := by
        field_simp [hδ0.ne']
        ring
      linarith
    linarith
  · push Not at hcase
    have hlam_eq : lam = 1 := min_eq_left hcase.le
    rw [hlam_eq]
    have hvsq_lt : ‖v‖ ^ 2 < -inner ℝ u v := (one_lt_div (sq_pos_of_pos hv_pos)).mp hcase
    have hδsq : δ ^ 2 / 36 ≤ 1 / 2 := by nlinarith
    nlinarith [sq_pos_of_pos hu_pos]

end MaureyAndProgress

section BlockSamplingAndAverages

/-- Number of convex-hull progress iterations needed to reach squared radius `≤ δ^2 * rbar^2`. -/
noncomputable def euclidHitsCount (δ : ℝ) : ℕ :=
  ⌈(36 / δ ^ 2) * Real.log (4 / δ ^ 2)⌉₊

/-- Formula for `euclidHitsCount`. -/
theorem euclidHitsCount_eq (δ : ℝ) :
    euclidHitsCount δ = ⌈(36 / δ ^ 2) * Real.log (4 / δ ^ 2)⌉₊ := by rfl

/-- Maurey empirical-average tuple length `N = ⌈196 / δ^4⌉₊`. -/
noncomputable def euclidMaureyCount (δ : ℝ) : ℕ :=
  ⌈196 / δ ^ 4⌉₊

/-- Formula for `euclidMaureyCount`. -/
theorem euclidMaureyCount_eq (δ : ℝ) :
    euclidMaureyCount δ = ⌈196 / δ ^ 4⌉₊ := by rfl

/-- `euclidMaureyCount δ` is positive whenever `0 < δ`. -/
theorem euclidMaureyCount_pos {δ : ℝ} (hδ0 : 0 < δ) : 0 < euclidMaureyCount δ :=
  Nat.ceil_pos.mpr (by positivity)

/-- Draws `t` independent blocks of `B` i.i.d. samples from `μ` and concatenates them into a
flat list of length `t * B`. -/
noncomputable def iteratedBlockSamplePMF {α : Type*} (μ : PMF α) (B : ℕ) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | t + 1 =>
    (iteratedBlockSamplePMF μ B t).bind fun S ↦
      (iid μ B).map fun v ↦ S ++ List.ofFn v

/-- Every list in the support of `iteratedBlockSamplePMF μ B t` has exact length `t * B`. -/
theorem iteratedBlockSamplePMF_length {α : Type*} (μ : PMF α) (B : ℕ) :
    ∀ t : ℕ, ∀ S ∈ (iteratedBlockSamplePMF μ B t).support, S.length = t * B
  | 0, S, hS => by
    simp only [iteratedBlockSamplePMF, PMF.support_pure, Set.mem_singleton_iff] at hS
    subst hS
    simp
  | t + 1, S', hS' => by
    simp only [iteratedBlockSamplePMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hS'
    rcases hS' with ⟨S, hS, v, _, rfl⟩
    have ih := iteratedBlockSamplePMF_length μ B t S hS
    simp only [List.length_append, List.length_ofFn, ih]
    ring

/-- Sequential union bound for `iteratedBlockSamplePMF`: if `Good 0 []` holds and each new block
preserves/advances `Good t S` to `Good (t + 1) (S ++ List.ofFn v)` with failure probability at
most `ξ ≥ 0`, then `Good t S` fails with probability at most `t * ξ`. -/
theorem iteratedBlockSamplePMF_failure_le {α : Type*} (μ : PMF α) (B : ℕ)
    {Good : ℕ → List α → Prop} (hGood0 : Good 0 []) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∀ t : ℕ,
      (∀ s < t, ∀ S : List α, Good s S →
        ((iid μ B).toOuterMeasure {v | ¬ Good (s + 1) (S ++ List.ofFn v)}).toReal ≤ ξ) →
      ((iteratedBlockSamplePMF μ B t).toOuterMeasure {S | ¬ Good t S}).toReal ≤ (t : ℝ) * ξ
  | 0, _ => by
    have hzero : (iteratedBlockSamplePMF μ B 0).toOuterMeasure {S | ¬ Good 0 S} = 0 := by
      rw [iteratedBlockSamplePMF, PMF.toOuterMeasure_pure_apply]
      simpa using hGood0
    rw [hzero]
    simp
  | t + 1, hstep => by
    unfold iteratedBlockSamplePMF
    set pre : Set (List α) := {S | Good t S}
    set fail : Set (List α) := {S' | ¬ Good (t + 1) S'}
    have hcompl : preᶜ = {S | ¬ Good t S} := by ext S; simp [pre]
    have hbound := toOuterMeasure_bind_failure_toReal_le
      (iteratedBlockSamplePMF μ B t)
      (fun S ↦ (iid μ B).map fun v ↦ S ++ List.ofFn v) pre fail hξ fun S _ hS ↦ by
        rw [PMF.toOuterMeasure_map_apply]
        exact hstep t (Nat.lt_succ_self t) S hS
    rw [hcompl] at hbound
    have hih := iteratedBlockSamplePMF_failure_le μ B hGood0 hξ t
      fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs)
    push_cast
    linarith

/-- Terminal implication of `euclidHitsCount`: if `p` is a convex combination of points in `S`
within distance `(4 / δ) * rbar` of `cstar` and either already `(1 + δ)`-approximates `M` or has
squared distance `≤ (1 - δ^2 / 36) ^ (euclidHitsCount δ) * (4 * rbar^2)`, then `S` contains a
Maurey `euclidMaureyCount δ`-tuple whose average `(1 + 3 * δ / 2)`-approximates `M`. -/
private theorem exists_maurey_of_terminal_convex {d m : ℕ} (hm : 0 < m)
    {M : Fin m → EuclideanSpace ℝ (Fin d)} {cstar p : EuclideanSpace ℝ (Fin d)}
    {S : List (EuclideanSpace ℝ (Fin d))} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcomb : IsConvexCombFrom S p ((4 / δ) * (multisetClusterCost cstar M / (m : ℝ))) cstar)
    (hterm : multisetClusterCost p M ≤ (1 + δ) * multisetClusterCost cstar M ∨
      ‖p - cstar‖ ^ 2 ≤ (1 - δ ^ 2 / 36) ^ (euclidHitsCount δ) *
        (4 * (multisetClusterCost cstar M / (m : ℝ)) ^ 2)) :
    ∃ g : Fin (euclidMaureyCount δ) → EuclideanSpace ℝ (Fin d),
      (∀ t, g t ∈ S) ∧
      multisetClusterCost ((1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t) M ≤
        (1 + 3 * δ / 2) * multisetClusterCost cstar M := by
  set rbar := multisetClusterCost cstar M / (m : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrbar_nn : 0 ≤ rbar := div_nonneg (multisetClusterCost_nonneg _ _) hmpos.le
  have hcost_eq : multisetClusterCost cstar M = (m : ℝ) * rbar := by
    dsimp only [rbar]; field_simp [hmpos.ne']
  -- Step 1: deduce `multisetClusterCost p M ≤ (1 + δ) * multisetClusterCost cstar M`.
  have hp_approx : multisetClusterCost p M ≤ (1 + δ) * multisetClusterCost cstar M := by
    rcases hterm with hdone | hsq
    · exact hdone
    · have hexp_le : (1 - δ ^ 2 / 36) ^ (euclidHitsCount δ) ≤ δ ^ 2 / 4 := by
        have h1 : 1 - δ ^ 2 / 36 ≤ Real.exp (-(δ ^ 2 / 36)) := by
          linarith [Real.add_one_le_exp (-(δ ^ 2 / 36))]
        have hnn : 0 ≤ 1 - δ ^ 2 / 36 := by nlinarith
        have hpow : (1 - δ ^ 2 / 36) ^ (euclidHitsCount δ) ≤
            (Real.exp (-(δ ^ 2 / 36))) ^ (euclidHitsCount δ) :=
          pow_le_pow_left₀ hnn h1 _
        rw [← Real.exp_nat_mul] at hpow
        have hceil : (36 / δ ^ 2) * Real.log (4 / δ ^ 2) ≤ (euclidHitsCount δ : ℝ) :=
          Nat.le_ceil _
        have hmul : Real.log (4 / δ ^ 2) ≤ (euclidHitsCount δ : ℝ) * (δ ^ 2 / 36) := by
          have := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ δ ^ 2 / 36)
          have hrew : (δ ^ 2 / 36) * ((36 / δ ^ 2) * Real.log (4 / δ ^ 2)) =
              Real.log (4 / δ ^ 2) := by field_simp [hδ0.ne']
          linarith
        have hlog_inv : Real.log (4 / δ ^ 2) = -Real.log (δ ^ 2 / 4) := by
          have : 4 / δ ^ 2 = (δ ^ 2 / 4)⁻¹ := by field_simp [hδ0.ne']
          rw [this, Real.log_inv]
        have harg : (euclidHitsCount δ : ℝ) * -(δ ^ 2 / 36) ≤ Real.log (δ ^ 2 / 4) := by linarith
        calc (1 - δ ^ 2 / 36) ^ (euclidHitsCount δ)
            ≤ Real.exp ((euclidHitsCount δ : ℝ) * -(δ ^ 2 / 36)) := hpow
          _ ≤ Real.exp (Real.log (δ ^ 2 / 4)) := Real.exp_le_exp.mpr harg
          _ = δ ^ 2 / 4 := Real.exp_log (by positivity)
      have hp_sq_le : ‖p - cstar‖ ^ 2 ≤ (δ * rbar) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hexp_le (by positivity : (0 : ℝ) ≤ 4 * rbar ^ 2)
        have hrew : (δ ^ 2 / 4) * (4 * rbar ^ 2) = (δ * rbar) ^ 2 := by ring
        linarith
      have hp_norm_le : ‖p - cstar‖ ≤ δ * rbar := by
        nlinarith [norm_nonneg (p - cstar), mul_nonneg hδ0.le hrbar_nn]
      have htri := multisetClusterCost_le_add_mul p cstar M
      rw [dist_comm, dist_eq_norm] at htri
      have hmul : (m : ℝ) * ‖p - cstar‖ ≤ (m : ℝ) * (δ * rbar) :=
        mul_le_mul_of_nonneg_left hp_norm_le hmpos.le
      rw [hcost_eq]
      linarith
  -- Step 2: deduce `dist p cstar ≤ (3 / δ) * rbar` from `hp_approx`.
  have hp_dist_tight : dist p cstar ≤ (3 / δ) * rbar := by
    have htri : (m : ℝ) * dist p cstar ≤ multisetClusterCost p M + multisetClusterCost cstar M := by
      rw [multisetClusterCost_eq_sum, multisetClusterCost_eq_sum]
      calc (m : ℝ) * dist p cstar
          = ∑ _a : Fin m, dist p cstar := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ a : Fin m, (dist (M a) p + dist (M a) cstar) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              have := dist_triangle p (M a) cstar
              rwa [dist_comm p (M a)] at this
        _ = (∑ a : Fin m, dist (M a) p) + ∑ a : Fin m, dist (M a) cstar := Finset.sum_add_distrib
    have hle1 : (m : ℝ) * dist p cstar ≤ (2 + δ) * ((m : ℝ) * rbar) := by
      rw [← hcost_eq]; linarith
    have hle2 : dist p cstar ≤ (2 + δ) * rbar := by
      have : (m : ℝ) * dist p cstar ≤ (m : ℝ) * ((2 + δ) * rbar) := by linarith
      exact le_of_mul_le_mul_left this hmpos
    have hle3 : 2 + δ ≤ 3 / δ := by
      have h1 : (2 + δ) * δ ≤ 3 := by nlinarith
      exact (le_div_iff₀ hδ0).mpr h1
    exact le_trans hle2 (mul_le_mul_of_nonneg_right hle3 hrbar_nn)
  -- Step 3: apply Maurey empirical average lemma with `N = ⌈196 / δ^4⌉₊`.
  have hNpos : 0 < euclidMaureyCount δ := euclidMaureyCount_pos hδ0
  obtain ⟨g, hgS, hg_sq⟩ := exists_maurey_average_le hNpos hcomb hp_dist_tight
  refine ⟨g, hgS, ?_⟩
  set avg := (1 / (euclidMaureyCount δ : ℝ)) • ∑ t : Fin (euclidMaureyCount δ), g t
  have hN_ge : 196 / δ ^ 4 ≤ (euclidMaureyCount δ : ℝ) := Nat.le_ceil _
  have havg_sq : ‖avg - p‖ ^ 2 ≤ ((δ / 2) * rbar) ^ 2 := by
    have hR_eq : ((4 / δ) * rbar + (3 / δ) * rbar) ^ 2 = (49 / δ ^ 2) * rbar ^ 2 := by ring
    rw [hR_eq] at hg_sq
    have hdiv : (49 / δ ^ 2) * rbar ^ 2 / (euclidMaureyCount δ : ℝ) ≤
        (49 / δ ^ 2) * rbar ^ 2 / (196 / δ ^ 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge
    have hrew : (49 / δ ^ 2) * rbar ^ 2 / (196 / δ ^ 4) = ((δ / 2) * rbar) ^ 2 := by
      field_simp [hδ0.ne']
      ring
    linarith
  have havg_dist : dist p avg ≤ (δ / 2) * rbar := by
    rw [dist_comm, dist_eq_norm]
    nlinarith [norm_nonneg (avg - p), mul_nonneg (by positivity : (0 : ℝ) ≤ δ / 2) hrbar_nn]
  have htri := multisetClusterCost_le_add_mul avg p M
  have hmul : (m : ℝ) * dist p avg ≤ (m : ℝ) * ((δ / 2) * rbar) :=
    mul_le_mul_of_nonneg_left havg_dist hmpos.le
  rw [hcost_eq] at hp_approx ⊢
  linarith

/-- Markov initial-point cardinality bound: at least half the points of `M` lie within distance
`2 * rbar` of `cstar`. -/
private theorem card_initialBall_ge_half {d m : ℕ} (hm : 0 < m)
    (M : Fin m → EuclideanSpace ℝ (Fin d)) (cstar : EuclideanSpace ℝ (Fin d)) :
    (m : ℝ) / 2 ≤
      ((Finset.univ.filter fun a : Fin m ↦
          dist (M a) cstar ≤ 2 * (multisetClusterCost cstar M / (m : ℝ))).card : ℝ) := by
  set rbar := multisetClusterCost cstar M / (m : ℝ)
  set A0 := Finset.univ.filter fun a : Fin m ↦ dist (M a) cstar ≤ 2 * rbar
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrbar_nn : 0 ≤ rbar := div_nonneg (multisetClusterCost_nonneg _ _) hmpos.le
  rcases hrbar_nn.eq_or_lt with hr0 | hrpos
  · have hcost0 : multisetClusterCost cstar M = 0 := by
      have := div_eq_zero_iff.mp hr0.symm
      exact this.resolve_right hmpos.ne'
    have hA0 : A0 = Finset.univ := by
      ext a
      simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [multisetClusterCost_eq_sum] at hcost0
      have hda : dist (M a) cstar = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dist_nonneg).mp hcost0 a (Finset.mem_univ a)
      rw [hda, ← hr0, mul_zero]
    rw [hA0, Finset.card_univ, Fintype.card_fin]
    linarith
  · have hsum_ge : ((A0ᶜ.card : ℝ)) * (2 * rbar) ≤ multisetClusterCost cstar M := by
      rw [multisetClusterCost_eq_sum]
      calc ((A0ᶜ.card : ℝ)) * (2 * rbar)
          = ∑ _a ∈ A0ᶜ, (2 * rbar) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ A0ᶜ, dist (M a) cstar := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            simp only [A0, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at ha
            exact le_of_lt ha
        _ ≤ ∑ a : Fin m, dist (M a) cstar :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg
    have hcard_compl : (A0ᶜ.card : ℝ) = (m : ℝ) - (A0.card : ℝ) := by
      have hadd := Finset.card_add_card_compl A0
      rw [Fintype.card_fin] at hadd
      have : (A0.card : ℝ) + (A0ᶜ.card : ℝ) = (m : ℝ) := by exact_mod_cast hadd
      linarith
    have hcost_eq : multisetClusterCost cstar M = (m : ℝ) * rbar := by
      dsimp only [rbar]; field_simp [hmpos.ne']
    rw [hcard_compl, hcost_eq] at hsum_ge
    nlinarith

/-- **Block-Sampling Euclidean 1-Median Theorem**: if `μ` dominates `p_dom · Unif(M)` on all
index subsets `A ⊆ Fin m`, and each of `euclidHitsCount δ + 1` independent blocks has size `B`
with `⌈(4 / (p_dom * δ)) * log ((euclidHitsCount δ + 1) / η)⌉₊ ≤ B`, then the flat sample list
`S ~ iteratedBlockSamplePMF μ B (euclidHitsCount δ + 1)` fails with probability at most `η` to
contain an `euclidMaureyCount δ`-tuple whose average `(1 + 3 * δ / 2)`-approximates `M`. -/
theorem exists_maurey_average_approx_of_blockSample {d m B : ℕ} (hm : 0 < m)
    (M : Fin m → EuclideanSpace ℝ (Fin d)) (cstar : EuclideanSpace ℝ (Fin d))
    (μ : PMF (EuclideanSpace ℝ (Fin d))) {p_dom δ η : ℝ}
    (hp_dom : 0 < p_dom) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η)
    (hdom : ∀ A : Finset (Fin m),
      p_dom * ((A.card : ℝ) / (m : ℝ)) ≤
        (μ.toOuterMeasure (Set.image M (A : Set (Fin m)))).toReal)
    (hB : ⌈(4 / (p_dom * δ)) * Real.log (((euclidHitsCount δ + 1 : ℕ) : ℝ) / η)⌉₊ ≤ B) :
    ((iteratedBlockSamplePMF μ B (euclidHitsCount δ + 1)).toOuterMeasure
      {S | ∀ g : Fin (euclidMaureyCount δ) → EuclideanSpace ℝ (Fin d),
        (∀ t, g t ∈ S) →
        (1 + 3 * δ / 2) * multisetClusterCost cstar M <
          multisetClusterCost ((1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t) M}).toReal ≤ η := by
  set rbar := multisetClusterCost cstar M / (m : ℝ)
  set T : ℕ := euclidHitsCount δ
  set ξ : ℝ := η / ((T + 1 : ℕ) : ℝ)
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hξ_pos : 0 < ξ := div_pos hη hT1_pos
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrbar_nn : 0 ≤ rbar := div_nonneg (multisetClusterCost_nonneg _ _) hmpos.le
  -- Inductive block invariant: `Good 0 _` is `True`, and `Good (s + 1) S` says `S` contains a
  -- convex combination achieving `(1 + δ)` cost OR squared distance `≤ (1 - δ^2/36)^s * 4 rbar^2`.
  let Good : ℕ → List (EuclideanSpace ℝ (Fin d)) → Prop := fun t S ↦
    match t with
    | 0 => True
    | s + 1 =>
      ∃ p : EuclideanSpace ℝ (Fin d),
        IsConvexCombFrom S p ((4 / δ) * rbar) cstar ∧
        (multisetClusterCost p M ≤ (1 + δ) * multisetClusterCost cstar M ∨
          ‖p - cstar‖ ^ 2 ≤ (1 - δ ^ 2 / 36) ^ s * (4 * rbar ^ 2))
  have hceil_rew : ⌈(1 / (p_dom * (δ / 4))) * Real.log (1 / ξ)⌉₊ ≤ B := by
    have h1 : 1 / (p_dom * (δ / 4)) = 4 / (p_dom * δ) := by field_simp [hp_dom.ne', hδ0.ne']
    have h2 : 1 / ξ = ((T + 1 : ℕ) : ℝ) / η := by
      dsimp only [ξ]
      field_simp [hη.ne', hT1_pos.ne']
    rw [h1, h2]
    exact hB
  have hstep : ∀ s < T + 1, ∀ S : List (EuclideanSpace ℝ (Fin d)), Good s S →
      ((iid μ B).toOuterMeasure {v | ¬ Good (s + 1) (S ++ List.ofFn v)}).toReal ≤ ξ := by
    intro s _ S hS
    cases s with
    | zero =>
      set A0 := Finset.univ.filter fun a : Fin m ↦ dist (M a) cstar ≤ 2 * rbar
      have hhit : p_dom * (δ / 4) ≤ (μ.toOuterMeasure (Set.image M (A0 : Set (Fin m)))).toReal := by
        have hhalf := card_initialBall_ge_half hm M cstar
        have hfrac : δ / 4 ≤ (A0.card : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hmpos]
          nlinarith
        exact le_trans (mul_le_mul_of_nonneg_left hfrac hp_dom.le) (hdom A0)
      have hsub : {v : Fin B → EuclideanSpace ℝ (Fin d) | ¬ Good 1 (S ++ List.ofFn v)} ⊆
          {v | ∀ i : Fin B, v i ∉ Set.image M (A0 : Set (Fin m))} := by
        intro v hv i hi
        rcases hi with ⟨a, ha, hMa⟩
        have ha_dist : dist (M a) cstar ≤ 2 * rbar := (Finset.mem_filter.mp ha).2
        have ha_B : dist (M a) cstar ≤ (4 / δ) * rbar := by
          have h2le : (2 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
          exact le_trans ha_dist (mul_le_mul_of_nonneg_right h2le hrbar_nn)
        have hmem : M a ∈ S ++ List.ofFn v :=
          List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, hMa.symm⟩)
        apply hv
        refine ⟨M a, isConvexCombFrom_singleton hmem ha_B, Or.inr ?_⟩
        rw [pow_zero, one_mul, ← dist_eq_norm]
        have hsq := pow_le_pow_left₀ dist_nonneg ha_dist 2
        linarith
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((iid μ B).toOuterMeasure.mono hsub)
      exact le_trans hmono (toOuterMeasure_iid_miss_toReal_le_of_ceil μ _
        (by positivity) hhit hξ_pos hceil_rew)
    | succ s =>
      rcases hS with ⟨p, hp_comb, hp_done | hp_sq⟩
      · -- Already `(1 + δ)`-optimal: invariant persists deterministically.
        have hempty : {v : Fin B → EuclideanSpace ℝ (Fin d) |
            ¬ Good (s + 2) (S ++ List.ofFn v)} = ∅ := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact ⟨p, isConvexCombFrom_mono (fun _ hx ↦ List.mem_append_left _ hx) hp_comb,
            Or.inl hp_done⟩
        rw [hempty]
        simp [hξ_pos.le]
      · by_cases hdone : multisetClusterCost p M ≤ (1 + δ) * multisetClusterCost cstar M
        · have hempty : {v : Fin B → EuclideanSpace ℝ (Fin d) |
              ¬ Good (s + 2) (S ++ List.ofFn v)} = ∅ := by
            ext v
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
            exact ⟨p, isConvexCombFrom_mono (fun _ hx ↦ List.mem_append_left _ hx) hp_comb,
              Or.inl hdone⟩
          rw [hempty]
          simp [hξ_pos.le]
        · push Not at hdone
          have hpow_le_one : (1 - δ ^ 2 / 36) ^ s ≤ 1 :=
            pow_le_one₀ (by nlinarith) (by nlinarith)
          have hp_sq4 : ‖p - cstar‖ ^ 2 ≤ (2 * rbar) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hpow_le_one
              (by positivity : (0 : ℝ) ≤ 4 * rbar ^ 2)
            linarith
          have hp_near : dist p cstar ≤ 2 * rbar := by
            rw [dist_eq_norm]
            nlinarith [norm_nonneg (p - cstar)]
          obtain ⟨hQ_card, hQ_step⟩ :=
            exists_convex_step_of_suboptimal hm M cstar p hδ0 hδ1 hp_near hdone
          set Q := Finset.univ.filter fun a : Fin m ↦
            inner ℝ (M a - cstar) (p - cstar) < (1 / 2) * ‖p - cstar‖ ^ 2 ∧
              ‖M a - cstar‖ ≤ 2 * ‖p - cstar‖ / δ
          have hhit : p_dom * (δ / 4) ≤
              (μ.toOuterMeasure (Set.image M (Q : Set (Fin m)))).toReal := by
            have hfrac : δ / 4 ≤ (Q.card : ℝ) / (m : ℝ) := (le_div_iff₀ hmpos).mpr hQ_card
            exact le_trans (mul_le_mul_of_nonneg_left hfrac hp_dom.le) (hdom Q)
          have hsub : {v : Fin B → EuclideanSpace ℝ (Fin d) |
              ¬ Good (s + 2) (S ++ List.ofFn v)} ⊆
              {v | ∀ i : Fin B, v i ∉ Set.image M (Q : Set (Fin m))} := by
            intro v hv i hi
            rcases hi with ⟨a, ha, hMa⟩
            obtain ⟨ha_dist, lam, hlam0, hlam1, hdrop⟩ := hQ_step a ha
            have hmem : M a ∈ S ++ List.ofFn v :=
              List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, hMa.symm⟩)
            have hp_comb' :=
              isConvexCombFrom_mono (fun _ hx ↦ List.mem_append_left (List.ofFn v) hx) hp_comb
            apply hv
            refine ⟨(1 - lam) • p + lam • M a,
              isConvexCombFrom_combo hp_comb' hmem ha_dist hlam0 hlam1, Or.inr ?_⟩
            rw [pow_succ' (1 - δ ^ 2 / 36) s]
            have hnn : 0 ≤ 1 - δ ^ 2 / 36 := by nlinarith
            calc ‖((1 - lam) • p + lam • M a) - cstar‖ ^ 2
                ≤ (1 - δ ^ 2 / 36) * ‖p - cstar‖ ^ 2 := hdrop
              _ ≤ (1 - δ ^ 2 / 36) * ((1 - δ ^ 2 / 36) ^ s * (4 * rbar ^ 2)) :=
                  mul_le_mul_of_nonneg_left hp_sq hnn
              _ = (1 - δ ^ 2 / 36) * (1 - δ ^ 2 / 36) ^ s * (4 * rbar ^ 2) := by ring
          have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            ((iid μ B).toOuterMeasure.mono hsub)
          exact le_trans hmono (toOuterMeasure_iid_miss_toReal_le_of_ceil μ _
            (by positivity) hhit hξ_pos hceil_rew)
  have hfail := iteratedBlockSamplePMF_failure_le μ B (Good := Good) trivial hξ_pos.le (T + 1) hstep
  have hprod : ((T + 1 : ℕ) : ℝ) * ξ = η := by
    dsimp only [ξ]
    field_simp [hT1_pos.ne']
  rw [hprod] at hfail
  have hsub_final : {S : List (EuclideanSpace ℝ (Fin d)) |
      ∀ g : Fin (euclidMaureyCount δ) → EuclideanSpace ℝ (Fin d),
        (∀ t, g t ∈ S) →
        (1 + 3 * δ / 2) * multisetClusterCost cstar M <
          multisetClusterCost ((1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t) M} ⊆
      {S | ¬ Good (T + 1) S} := by
    intro S hS ⟨p, hcomb, hterm⟩
    obtain ⟨g, hgS, hg_cost⟩ := exists_maurey_of_terminal_convex hm hδ0 hδ1 hcomb hterm
    exact not_lt_of_ge hg_cost (hS g hgS)
  exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((iteratedBlockSamplePMF μ B (T + 1)).toOuterMeasure.mono hsub_final)) hfail

/-- **Deterministic Euclidean 1-Median Corollary**: whenever a candidate pool `S` already contains
all points `M a` (`a : Fin m`), there deterministically exists an `euclidMaureyCount δ`-tuple in
`S` whose empirical average achieves cost at most `(1 + 3 * δ / 2) * multisetClusterCost cstar M`.
-/
theorem exists_maurey_average_approx_deterministic {d m : ℕ} (hm : 0 < m)
    (M : Fin m → EuclideanSpace ℝ (Fin d)) (cstar : EuclideanSpace ℝ (Fin d))
    {S : List (EuclideanSpace ℝ (Fin d))} (hS : ∀ a : Fin m, M a ∈ S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ g : Fin (euclidMaureyCount δ) → EuclideanSpace ℝ (Fin d),
      (∀ t, g t ∈ S) ∧
      multisetClusterCost ((1 / (euclidMaureyCount δ : ℝ)) • ∑ t, g t) M ≤
        (1 + 3 * δ / 2) * multisetClusterCost cstar M := by
  set rbar := multisetClusterCost cstar M / (m : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrbar_nn : 0 ≤ rbar := div_nonneg (multisetClusterCost_nonneg _ _) hmpos.le
  -- Construct by induction on `s` a convex combination from `S` reaching `s = euclidHitsCount δ`.
  have hind : ∀ s : ℕ, ∃ p : EuclideanSpace ℝ (Fin d),
      IsConvexCombFrom S p ((4 / δ) * rbar) cstar ∧
      (multisetClusterCost p M ≤ (1 + δ) * multisetClusterCost cstar M ∨
        ‖p - cstar‖ ^ 2 ≤ (1 - δ ^ 2 / 36) ^ s * (4 * rbar ^ 2)) := by
    intro s
    induction s with
    | zero =>
      set A0 := Finset.univ.filter fun a : Fin m ↦ dist (M a) cstar ≤ 2 * rbar
      have hA0_ne : A0.Nonempty := by
        have hcard := card_initialBall_ge_half hm M cstar
        have hpos : (0 : ℝ) < (A0.card : ℝ) := by linarith
        exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      obtain ⟨a0, ha0⟩ := hA0_ne
      have ha0_dist : dist (M a0) cstar ≤ 2 * rbar := (Finset.mem_filter.mp ha0).2
      have ha0_B : dist (M a0) cstar ≤ (4 / δ) * rbar := by
        have h2le : (2 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
        exact le_trans ha0_dist (mul_le_mul_of_nonneg_right h2le hrbar_nn)
      refine ⟨M a0, isConvexCombFrom_singleton (hS a0) ha0_B, Or.inr ?_⟩
      rw [pow_zero, one_mul, ← dist_eq_norm]
      have hsq := pow_le_pow_left₀ dist_nonneg ha0_dist 2
      linarith
    | succ s ih =>
      rcases ih with ⟨p, hp_comb, hp_done | hp_sq⟩
      · exact ⟨p, hp_comb, Or.inl hp_done⟩
      · by_cases hdone : multisetClusterCost p M ≤ (1 + δ) * multisetClusterCost cstar M
        · exact ⟨p, hp_comb, Or.inl hdone⟩
        · push Not at hdone
          have hpow_le_one : (1 - δ ^ 2 / 36) ^ s ≤ 1 :=
            pow_le_one₀ (by nlinarith) (by nlinarith)
          have hp_sq4 : ‖p - cstar‖ ^ 2 ≤ (2 * rbar) ^ 2 := by
            have := mul_le_mul_of_nonneg_right hpow_le_one (by positivity : (0 : ℝ) ≤ 4 * rbar ^ 2)
            linarith
          have hp_near : dist p cstar ≤ 2 * rbar := by
            rw [dist_eq_norm]
            nlinarith [norm_nonneg (p - cstar)]
          obtain ⟨hQ_card, hQ_step⟩ :=
            exists_convex_step_of_suboptimal hm M cstar p hδ0 hδ1 hp_near hdone
          set Q := Finset.univ.filter fun a : Fin m ↦
            inner ℝ (M a - cstar) (p - cstar) < (1 / 2) * ‖p - cstar‖ ^ 2 ∧
              ‖M a - cstar‖ ≤ 2 * ‖p - cstar‖ / δ
          have hQ_ne : Q.Nonempty := by
            have hpos : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hQ_card
            exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
          obtain ⟨a, ha⟩ := hQ_ne
          obtain ⟨ha_dist, lam, hlam0, hlam1, hdrop⟩ := hQ_step a ha
          refine ⟨(1 - lam) • p + lam • M a,
            isConvexCombFrom_combo hp_comb (hS a) ha_dist hlam0 hlam1, Or.inr ?_⟩
          rw [pow_succ' (1 - δ ^ 2 / 36) s]
          have hnn : 0 ≤ 1 - δ ^ 2 / 36 := by nlinarith
          calc ‖((1 - lam) • p + lam • M a) - cstar‖ ^ 2
              ≤ (1 - δ ^ 2 / 36) * ‖p - cstar‖ ^ 2 := hdrop
            _ ≤ (1 - δ ^ 2 / 36) * ((1 - δ ^ 2 / 36) ^ s * (4 * rbar ^ 2)) :=
                mul_le_mul_of_nonneg_left hp_sq hnn
            _ = (1 - δ ^ 2 / 36) * (1 - δ ^ 2 / 36) ^ s * (4 * rbar ^ 2) := by ring
  obtain ⟨p, hcomb, hterm⟩ := hind (euclidHitsCount δ)
  exact exists_maurey_of_terminal_convex hm hδ0 hδ1 hcomb hterm

/-- Enumerates all sums of `n`-tuples drawn (with replacement) from `pool`. -/
def allTupleSums {d : ℕ} (pool : List (EuclideanSpace ℝ (Fin d))) :
    ℕ → List (EuclideanSpace ℝ (Fin d))
  | 0 => [0]
  | n + 1 => pool.flatMap fun x ↦ (allTupleSums pool n).map fun s ↦ x + s

/-- Length of `allTupleSums pool n` equals `pool.length ^ n`. -/
theorem allTupleSums_length {d : ℕ} (pool : List (EuclideanSpace ℝ (Fin d))) :
    ∀ n : ℕ, (allTupleSums pool n).length = pool.length ^ n
  | 0 => by simp [allTupleSums]
  | n + 1 => by
    unfold allTupleSums
    have hflat : ∀ (l : List (EuclideanSpace ℝ (Fin d))) (m : ℕ)
        (f : EuclideanSpace ℝ (Fin d) → List (EuclideanSpace ℝ (Fin d))),
        (∀ x ∈ l, (f x).length = m) → (l.flatMap f).length = l.length * m := by
      intro l m f hf
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          hf a (List.mem_cons_self), ih (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))]
        ring
    rw [hflat pool (pool.length ^ n) _ (fun _ _ ↦ by
      rw [List.length_map, allTupleSums_length pool n]), pow_succ']

/-- Every `n`-tuple sum of elements from `pool` belongs to `allTupleSums pool n`. -/
theorem sum_mem_allTupleSums {d : ℕ} (pool : List (EuclideanSpace ℝ (Fin d))) :
    ∀ {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ t : Fin n, g t ∈ pool) → (∑ t : Fin n, g t) ∈ allTupleSums pool n
  | 0, _, _ => by simp [allTupleSums]
  | n + 1, g, hg => by
    unfold allTupleSums
    rw [Fin.sum_univ_succ]
    refine List.mem_flatMap.mpr ⟨g 0, hg 0, ?_⟩
    exact List.mem_map.mpr ⟨∑ t : Fin n, g t.succ,
      sum_mem_allTupleSums pool (fun t ↦ g t.succ) (fun t ↦ hg t.succ), rfl⟩

/-- Enumerates all `N`-tuple empirical averages `(1 / N) • ∑ t, g t` drawn from `pool`. -/
noncomputable def allTupleAverages {d : ℕ} (N : ℕ)
    (pool : List (EuclideanSpace ℝ (Fin d))) : List (EuclideanSpace ℝ (Fin d)) :=
  (allTupleSums pool N).map fun s ↦ (1 / (N : ℝ)) • s

/-- Length of `allTupleAverages N pool` equals `pool.length ^ N`. -/
theorem allTupleAverages_length {d : ℕ} (N : ℕ) (pool : List (EuclideanSpace ℝ (Fin d))) :
    (allTupleAverages N pool).length = pool.length ^ N := by
  unfold allTupleAverages
  rw [List.length_map, allTupleSums_length]

/-- Every `N`-tuple empirical average of elements from `pool` belongs to `allTupleAverages N pool`.
-/
theorem average_mem_allTupleAverages {d N : ℕ} (pool : List (EuclideanSpace ℝ (Fin d)))
    (g : Fin N → EuclideanSpace ℝ (Fin d)) (hg : ∀ t : Fin N, g t ∈ pool) :
    ((1 / (N : ℝ)) • ∑ t : Fin N, g t) ∈ allTupleAverages N pool :=
  List.mem_map.mpr ⟨∑ t : Fin N, g t, sum_mem_allTupleSums pool g hg, rfl⟩

end BlockSamplingAndAverages

end Papers.arxiv_2107_09481
