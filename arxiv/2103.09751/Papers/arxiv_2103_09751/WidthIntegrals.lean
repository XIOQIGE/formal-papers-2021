module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chnag-Jian Zhao (Chang-Jian Zhao),
   "Orlicz version of the mixed width integrals", arXiv:2103.09751 (v1),
   https://arxiv.org/abs/2103.09751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov

import Papers.arxiv_2103_09751.StrictJensen
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Half-Width, Central Symmetral, and Mixed Width Integrals

This module formalizes Section 1 and Section 2.1 of *Orlicz version of the mixed width integrals*
(`arXiv:2103.09751v1`) under standard Lean axioms:

- **Support functions, half-width, central symmetral, and similar width**: connections to
  `Convex.lpMinkowskiSum`, directional half-width `halfWidth`, central symmetral `centralSymmetral`
  with unique determination up to central symmetrization, the $\mathrm{GL}(n)$ adjoint pullback law,
  spherical extrema `minHalfWidth` and `maxHalfWidth`, and `HaveSimilarWidth`.
- **Mixed width integrals**: `profileWidthIntegral`, `mixedWidthIntegral`, `widthIntegral`,
  `ithMixedWidthIntegral`, Minkowski's inequality (`ithMixedWidthIntegral_pow_le`) with sharp
  `i + 1 < n` equality (`ithMixedWidthIntegral_pow_eq_iff`), and the `i = n - 1` counterexample
  (`exists_counterexample_eq_2_5_boundary`).

## Main declarations

- `supportFun_lpMinkowskiSum_rpow`, `supportFun_lpMinkowskiSum_top`, `halfWidth`,
  `centralSymmetral`, `supportFun_image_linearEquiv`, `halfWidth_image_linearEquiv`,
  `maxHalfWidth`, `minHalfWidth`, `HaveSimilarWidth`.
- `profileWidthIntegral`, `mixedWidthIntegral`, `widthIntegral`, `ithMixedWidthIntegral`,
  `ithMixedWidthIntegral_pow_le`, `ithMixedWidthIntegral_pow_eq_iff`,
  `exists_counterexample_eq_2_5_boundary`.
- **Shared spherical, probability-measure, and planar-box helpers**: `nonempty_sphere_of_pos`,
  `integrable_sphere_continuous`, `sphere_integral_pos_of_continuous_pos`, `widthProbDensity`,
  `widthProbMeasure`, `measurable_widthProbDensity`, `isProbabilityMeasure_widthProbMeasure`,
  `integral_widthProbMeasure`, `ae_widthProbMeasure_iff_ae_toSphere`,
  `isOriginConvexBody_box_finTwo`, `halfWidth_box_finTwo`.

## Source correspondence

- `main.tex`, Section 1, eqs. (1.1)–(1.4) (lines 62–108):
  `supportFun_lpMinkowskiSum_rpow`, `supportFun_lpMinkowskiSum_top`, `halfWidth`,
  `HaveSimilarWidth`, `widthIntegral`.
- `main.tex`, Section 2, eqs. (2.1)–(2.2) (lines 170–198):
  `supportFun_image_linearEquiv`, `halfWidth_image_linearEquiv`, `maxHalfWidth`, `minHalfWidth`,
  `minHalfWidth_closedBall_eq_maxHalfWidth`.
- `main.tex`, Section 2.1, eqs. (2.3)–(2.5) (lines 199–224):
  `mixedWidthIntegral`, `widthIntegral`, `ithMixedWidthIntegral`, `ithMixedWidthIntegral_pow_le`,
  `ithMixedWidthIntegral_pow_eq_iff`, `exists_counterexample_eq_2_5_boundary`.

## Formalization Notes

- **Line 195 (`0 < r_{K_i} < R_{K_i}`)**: For the unit ball $B$, $r_B = R_B = 1$
  (`minHalfWidth_closedBall_eq_maxHalfWidth`); the sharp universal bound is $0 < r_K \le R_K$.
- **Eq. (2.5) equality at `i = n - 1` (lines 220–223)**: When $i = n - 1$, $A_{n-1}(K, L) =
  A_{n-1}(L)$ and $A_{n-1}(K)^0 = 1$, so equality holds in (2.5) for all origin convex bodies
  (`exists_counterexample_eq_2_5_boundary`); `HaveSimilarWidth` characterizes equality for
  $i + 1 < n$ (`ithMixedWidthIntegral_pow_eq_iff`).
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2103_09751

/-- For finite $p \ge 1$ and bounded sets $K, L \subseteq \mathbb{R}^n$ containing the origin,
$h(K +_p L, x)^p = h(K, x)^p + h(L, x)^p$. -/
theorem supportFun_lpMinkowskiSum_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hKbdd : IsBounded K) (h0K : 0 ∈ K) (hLbdd : IsBounded L) (h0L : 0 ∈ L)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun (Convex.lpMinkowskiSum (ENNReal.ofReal p) K L) x ^ p =
      Convex.supportFun K x ^ p + Convex.supportFun L x ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hp_pos.le]
  have hK0 := Convex.supportFun_nonneg_of_zero_mem hKbdd h0K x
  have hL0 := Convex.supportFun_nonneg_of_zero_mem hLbdd h0L x
  rw [Convex.supportFun_lpMinkowskiSum hp_ge hKbdd h0K hLbdd h0L x,
    Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
    ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg hK0 p) (Real.rpow_nonneg hL0 p)),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- At $p = \infty$, for bounded sets $K, L \subseteq \mathbb{R}^n$ containing the origin,
$h(K +_\infty L, x) = \max(h(K, x), h(L, x))$. -/
theorem supportFun_lpMinkowskiSum_top {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hKbdd : IsBounded K) (h0K : 0 ∈ K) (hLbdd : IsBounded L) (h0L : 0 ∈ L)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun (Convex.lpMinkowskiSum ⊤ K L) x =
      max (Convex.supportFun K x) (Convex.supportFun L x) := by
  rw [Convex.supportFun_lpMinkowskiSum le_top hKbdd h0K hLbdd h0L x, Convex.lpSupportFun_top]

/-- The directional half-width $b(K, x) = \frac{1}{2}(h(K, x) + h(K, -x))$ of a subset
$K \subseteq \mathbb{R}^n$ in direction $x \in \mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore]
def halfWidth {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Convex.supportFun K x + Convex.supportFun K (-x)) / 2

/-- Definitional unfolding of `halfWidth`. -/
theorem halfWidth_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth K x = (Convex.supportFun K x + Convex.supportFun K (-x)) / 2 := rfl

/-- Evaluating `halfWidth` of a nonempty set at `0` yields `0`. -/
@[simp, grind =]
theorem halfWidth_zero_right {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hKne : K.Nonempty) :
    halfWidth K 0 = 0 := by
  simp [halfWidth_def, Convex.supportFun_zero_right hKne]

/-- Directional evenness of `halfWidth`: $b(K, -x) = b(K, x)$. -/
@[simp, grind =]
theorem halfWidth_neg_right {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth K (-x) = halfWidth K x := by
  rw [halfWidth_def, halfWidth_def, neg_neg, add_comm]

/-- Central-reflection invariance of `halfWidth`: $b(-K, x) = b(K, x)$. -/
@[simp, grind =]
theorem halfWidth_neg_set {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth (-K) x = halfWidth K x := by
  rw [halfWidth_def, halfWidth_def, Convex.supportFun_neg, Convex.supportFun_neg, neg_neg, add_comm]

private lemma supportFun_vadd {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) (v x : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun (v +ᵥ K) x = ⟪v, x⟫ + Convex.supportFun K x := by
  have hsingleton : v +ᵥ K = {v} + K := by
    ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  have hs_sup : Convex.supportFun ({v} : Set (EuclideanSpace ℝ (Fin n))) x = ⟪v, x⟫ := by
    simp [Convex.supportFun_def]
  rw [hsingleton, Convex.supportFun_add (singleton_nonempty v) isBounded_singleton hKne hKbdd x,
    hs_sup]

/-- Translation invariance of `halfWidth`: $b(v + K, x) = b(K, x)$ for nonempty bounded $K$. -/
theorem halfWidth_vadd {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) (v x : EuclideanSpace ℝ (Fin n)) :
    halfWidth (v +ᵥ K) x = halfWidth K x := by
  rw [halfWidth_def, halfWidth_def, supportFun_vadd hKne hKbdd v x,
    supportFun_vadd hKne hKbdd v (-x), inner_neg_right]; ring

/-- Positive homogeneity of `halfWidth` in direction: $b(K, r x) = r \, b(K, x)$ for $r \ge 0$. -/
theorem halfWidth_smul_nonneg {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth K (r • x) = r * halfWidth K x := by
  rw [halfWidth_def, halfWidth_def, ← smul_neg,
    Convex.supportFun_smul_of_nonneg hKne hKbdd x hr,
    Convex.supportFun_smul_of_nonneg hKne hKbdd (-x) hr]; ring

/-- Set-scaling law for `halfWidth`: $b(c K, x) = |c| \, b(K, x)$ for nonempty bounded $K$ and any
$c \in \mathbb{R}$. -/
theorem halfWidth_smul_set {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth (c • K) x = |c| * halfWidth K x := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc, halfWidth_def, halfWidth_def,
      Convex.supportFun_smul_set_of_nonneg hKne hKbdd hc x,
      Convex.supportFun_smul_set_of_nonneg hKne hKbdd hc (-x)]; ring
  · have hmc : 0 ≤ -c := neg_nonneg.mpr hc.le
    have hset : c • K = (-c) • (-K) := by ext y; simp [Set.mem_smul_set]
    rw [abs_of_neg hc, hset, halfWidth_def, halfWidth_def,
      Convex.supportFun_smul_set_of_nonneg hKne.neg hKbdd.neg hmc x,
      Convex.supportFun_smul_set_of_nonneg hKne.neg hKbdd.neg hmc (-x),
      Convex.supportFun_neg, Convex.supportFun_neg, neg_neg]; ring

/-- Subadditivity of `halfWidth` in the direction argument: $b(K, x + y) \le b(K, x) + b(K, y)$. -/
theorem halfWidth_add_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) (x y : EuclideanSpace ℝ (Fin n)) :
    halfWidth K (x + y) ≤ halfWidth K x + halfWidth K y := by
  rw [halfWidth_def, halfWidth_def, halfWidth_def, neg_add]
  linarith [Convex.supportFun_add_le hKne hKbdd x y, Convex.supportFun_add_le hKne hKbdd (-x) (-y)]

/-- Inclusion monotonicity of `halfWidth`: $K \subseteq L \implies b(K, x) \le b(L, x)$. -/
theorem halfWidth_mono {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hLbdd : IsBounded L) (hKL : K ⊆ L) (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth K x ≤ halfWidth L x := by
  rw [halfWidth_def, halfWidth_def]
  linarith [Convex.supportFun_mono hKne hLbdd hKL x, Convex.supportFun_mono hKne hLbdd hKL (-x)]

/-- Exact evaluation of `halfWidth` on a centered closed Euclidean ball of radius $r \ge 0$. -/
theorem halfWidth_closedBall {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) x = r * ‖x‖ := by
  rw [halfWidth_def, Convex.supportFun_closedBall hr x, Convex.supportFun_closedBall hr (-x),
    norm_neg]; ring

/-- On the unit sphere $S^{n-1}$, the half-width of the unit ball $\overline{B}(0, 1)$ is $1$. -/
@[simp, grind =]
theorem halfWidth_unitClosedBall_sphere {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    halfWidth (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) u.1 = 1 := by
  rw [halfWidth_closedBall zero_le_one, norm_eq_of_mem_sphere u, mul_one]

/-- Continuity of `x ↦ halfWidth K x` on $\mathbb{R}^n$ for any nonempty bounded set $K$. -/
theorem continuous_halfWidth {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) :
    Continuous (halfWidth K) := by
  obtain ⟨R, hR_pos, hKR⟩ := hKbdd.exists_pos_norm_le
  have hsup : Continuous (Convex.supportFun K) := by
    have hdir : ∀ a b : EuclideanSpace ℝ (Fin n),
        Convex.supportFun K a - Convex.supportFun K b ≤ R * dist a b :=
      fun a b ↦ sub_le_iff_le_add'.mpr <| (Convex.supportFun_le_iff hKne hKbdd).mpr fun x hx ↦ calc
        ⟪x, a⟫ = ⟪x, b⟫ + ⟪x, a - b⟫ := by rw [inner_sub_right]; ring
        _ ≤ Convex.supportFun K b + ‖x‖ * ‖a - b‖ :=
            add_le_add (Convex.inner_le_supportFun hKbdd hx b) (real_inner_le_norm x _)
        _ ≤ Convex.supportFun K b + R * dist a b := by
            gcongr; exacts [hKR x hx, by rw [dist_eq_norm]]
    exact (LipschitzWith.of_dist_le_mul (K := ⟨R, hR_pos.le⟩) fun a b ↦ by
      change |Convex.supportFun K a - Convex.supportFun K b| ≤ R * dist a b
      exact abs_sub_le_iff.mpr ⟨hdir a b, by simpa [dist_comm] using hdir b a⟩).continuous
  exact (hsup.add (hsup.comp continuous_neg)).div_const 2

/-- Continuity of `u ↦ halfWidth K u.1` on the unit sphere $S^{n-1}$ for any origin convex body
$K$. -/
theorem continuous_halfWidth_sphere {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth K u.1) :=
  (continuous_halfWidth hK.nonempty hK.isBounded).comp continuous_subtype_val

/-- Strict positivity of `halfWidth K u.1` on $S^{n-1}$ for any origin convex body $K$. -/
theorem halfWidth_pos_of_isOriginConvexBody {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < halfWidth K u.1 := by
  have hu : u.1 ≠ 0 := by intro h0; simpa [h0] using norm_eq_of_mem_sphere u
  have hnu : -u.1 ≠ 0 := neg_ne_zero.mpr hu
  rw [halfWidth_def]
  linarith [hK.supportFun_pos hu, hK.supportFun_pos hnu]

/-- Quantitative Hausdorff-metric Lipschitz bound for `halfWidth` on the unit sphere:
$|b(K, u) - b(L, u)| \le \delta(K, L)$ for origin convex bodies $K, L$. -/
theorem abs_halfWidth_sub_le_hausdorffDist {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |halfWidth K u.1 - halfWidth L u.1| ≤ hausdorffDist K L := by
  have h1 := Convex.abs_supportFun_sub_le_hausdorffDist hK.isCompact hK.nonempty
    hL.isCompact hL.nonempty u.1
  have h2 := Convex.abs_supportFun_sub_le_hausdorffDist hK.isCompact hK.nonempty
    hL.isCompact hL.nonempty (-u.1)
  rw [norm_eq_of_mem_sphere u, mul_one] at h1
  rw [norm_neg, norm_eq_of_mem_sphere u, mul_one] at h2
  have hdiff : halfWidth K u.1 - halfWidth L u.1 =
      ((Convex.supportFun K u.1 - Convex.supportFun L u.1) +
        (Convex.supportFun K (-u.1) - Convex.supportFun L (-u.1))) / 2 := by
    rw [halfWidth_def, halfWidth_def]; ring
  rw [hdiff, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [abs_add_le (Convex.supportFun K u.1 - Convex.supportFun L u.1)
    (Convex.supportFun K (-u.1) - Convex.supportFun L (-u.1))]

/-- The central symmetral $\frac{1}{2}(K - K)$ of a subset $K \subseteq \mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore]
def centralSymmetral {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (1 / 2 : ℝ) • (K - K)

/-- Definitional unfolding of `centralSymmetral`. -/
theorem centralSymmetral_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    centralSymmetral K = (1 / 2 : ℝ) • (K - K) := rfl

/-- The central symmetral is origin-symmetric: $-\mathrm{centralSymmetral}(K) =
\mathrm{centralSymmetral}(K)$. -/
@[simp, grind =]
theorem centralSymmetral_neg_eq_self {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    -centralSymmetral K = centralSymmetral K := by
  ext x
  simp only [centralSymmetral_def, Set.mem_neg, Set.mem_smul_set, Set.mem_sub]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, hx⟩
    refine ⟨b - a, ⟨b, hb, a, ha, rfl⟩, ?_⟩
    have hx' : x = -((1 / 2 : ℝ) • (a - b)) := neg_eq_iff_eq_neg.mp hx.symm
    rw [hx', ← smul_neg, neg_sub]
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨b - a, ⟨b, hb, a, ha, rfl⟩, ?_⟩
    rw [← smul_neg, neg_sub]

/-- The central symmetral of an origin convex body is an origin convex body. -/
theorem isOriginConvexBody_centralSymmetral {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) :
    Convex.IsOriginConvexBody (centralSymmetral K) := by
  obtain ⟨r, hr, R, _, hrK, hKR⟩ := hK.exists_closedBall_subset_and_subset_closedBall
  have hKc : IsCompact (K - K) := by rw [sub_eq_add_neg]; exact hK.isCompact.add hK.isCompact.neg
  have hcl : IsClosed (centralSymmetral K) := (hKc.smul (1 / 2 : ℝ)).isClosed
  have hconv : Convex ℝ (centralSymmetral K) := (hK.convex.sub hK.convex).smul (1 / 2 : ℝ)
  refine Convex.isOriginConvexBody_of_closedBall_subset_of_subset_closedBall hcl hconv hr
    (fun x hx ↦ ?_) (r := r) (R := R) (fun x hx ↦ ?_)
  · refine ⟨(2 : ℝ) • x, ⟨x, hrK hx, -x, hrK (by simpa using hx), ?_⟩, ?_⟩
    · module
    · change (1 / 2 : ℝ) • ((2 : ℝ) • x) = x; module
  · rcases hx with ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have haR : ‖a‖ ≤ R := mem_closedBall_zero_iff.mp (hKR ha)
    have hbR : ‖b‖ ≤ R := mem_closedBall_zero_iff.mp (hKR hb)
    linarith [norm_sub_le a b]

/-- The support function of `centralSymmetral K` equals `halfWidth K` for nonempty bounded $K$. -/
@[simp, grind =]
theorem supportFun_centralSymmetral {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) (x : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun (centralSymmetral K) x = halfWidth K x := by
  rw [centralSymmetral_def,
    Convex.supportFun_smul_set_of_nonneg (hKne.sub hKne) (hKbdd.sub hKbdd) (by norm_num) x,
    sub_eq_add_neg, Convex.supportFun_add hKne hKbdd hKne.neg hKbdd.neg x,
    Convex.supportFun_neg, halfWidth_def]; ring

/-- An origin-symmetric convex set equals its own central symmetral. -/
theorem centralSymmetral_eq_self_of_neg_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hsym : -K = K) (hK : Convex ℝ K) :
    centralSymmetral K = K := by
  ext z
  simp only [centralSymmetral_def, Set.mem_smul_set, Set.mem_sub]
  refine ⟨?_, fun hz ↦ ⟨z - (-z), ⟨z, hz, -z, hsym ▸ Set.neg_mem_neg.mpr hz, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    have hnb : -b ∈ K := hsym ▸ Set.neg_mem_neg.mpr hb
    have hcomb := hK ha hnb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert hcomb using 1; module
  · module

/-- Two origin convex bodies have the same central symmetral if and only if their half-widths agree
everywhere on the unit sphere $S^{n-1}$. -/
theorem centralSymmetral_eq_iff_forall_sphere_halfWidth_eq {n : ℕ}
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    centralSymmetral K = centralSymmetral L ↔
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 = halfWidth L u.1 := by
  refine ⟨fun heq u ↦ ?_, fun h ↦ ?_⟩
  · rw [← supportFun_centralSymmetral hK.nonempty hK.isBounded u.1,
      ← supportFun_centralSymmetral hL.nonempty hL.isBounded u.1, heq]
  · have hsup_eq : ∀ x : EuclideanSpace ℝ (Fin n),
        Convex.supportFun (centralSymmetral K) x = Convex.supportFun (centralSymmetral L) x := by
      intro x
      rw [supportFun_centralSymmetral hK.nonempty hK.isBounded x,
        supportFun_centralSymmetral hL.nonempty hL.isBounded x]
      rcases eq_or_ne x 0 with rfl | hx0
      · simp [hK.nonempty, hL.nonempty]
      · let u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
        have hx_eq : x = ‖x‖ • u.1 := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
        rw [hx_eq, halfWidth_smul_nonneg hK.nonempty hK.isBounded (norm_nonneg x),
          halfWidth_smul_nonneg hL.nonempty hL.isBounded (norm_nonneg x), h u]
    have hKc := isOriginConvexBody_centralSymmetral hK
    have hLc := isOriginConvexBody_centralSymmetral hL
    ext y
    rw [Convex.mem_iff_forall_inner_le_supportFun hKc.isClosed hKc.convex hKc.nonempty
        hKc.isBounded,
      Convex.mem_iff_forall_inner_le_supportFun hLc.isClosed hLc.convex hLc.nonempty
        hLc.isBounded]
    exact forall_congr' fun x ↦ by rw [hsup_eq x]

/-- Origin-symmetric origin convex bodies with equal half-widths on $S^{n-1}$ are equal. -/
theorem eq_of_forall_sphere_halfWidth_eq_of_symm {n : ℕ}
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hsymK : -K = K) (hsymL : -L = L)
    (heq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 = halfWidth L u.1) :
    K = L := by
  rw [← centralSymmetral_eq_self_of_neg_eq hsymK hK.convex,
    ← centralSymmetral_eq_self_of_neg_eq hsymL hL.convex]
  exact (centralSymmetral_eq_iff_forall_sphere_halfWidth_eq hK hL).mpr heq

/-- $\mathrm{GL}(n)$ adjoint pullback law for `Convex.supportFun`: $h(A K, x) = h(K, A^* x)$. -/
theorem supportFun_image_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun (A '' K) x = Convex.supportFun K (A.toContinuousLinearMap.adjoint x) := by
  have h := Convex.supportFun_image_linearEquiv A.toLinearEquiv K x
  have hadj : LinearMap.adjoint A.toLinearEquiv.toLinearMap x =
      A.toContinuousLinearMap.adjoint x :=
    ext_inner_left ℝ fun y ↦ by
      rw [LinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; rfl
  exact h.trans (by rw [hadj])

/-- $\mathrm{GL}(n)$ adjoint pullback law for `halfWidth`: $b(A K, x) = b(K, A^* x)$. -/
theorem halfWidth_image_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth (A '' K) x = halfWidth K (A.toContinuousLinearMap.adjoint x) := by
  rw [halfWidth_def, halfWidth_def, supportFun_image_linearEquiv, supportFun_image_linearEquiv,
    map_neg]

/-- Invertible linear maps preserve origin convex bodies. -/
theorem isOriginConvexBody_image_linearEquiv {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Convex.IsOriginConvexBody (A '' K) := by
  refine ⟨hK.isCompact.image A.continuous, hK.convex.linear_image A.toLinearMap, ?_⟩
  have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ A.toHomeomorph '' interior K :=
    ⟨0, hK.zero_mem_interior, map_zero A⟩
  rw [A.toHomeomorph.image_interior] at hmem
  exact hmem

/-- Maximum directional half-width $R_K = \sup_{u \in S^{n-1}} b(K, u)$ on the unit sphere. -/
@[expose, nolint defsWithUnderscore]
def maxHalfWidth {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth K u.1) '' univ)

/-- Minimum directional half-width $r_K = \inf_{u \in S^{n-1}} b(K, u)$ on the unit sphere. -/
@[expose, nolint defsWithUnderscore]
def minHalfWidth {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth K u.1) '' univ)

/-- Definitional unfolding of `maxHalfWidth`. -/
theorem maxHalfWidth_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    maxHalfWidth K =
      sSup ((fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth K u.1) '' univ) := rfl

/-- Definitional unfolding of `minHalfWidth`. -/
theorem minHalfWidth_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    minHalfWidth K =
      sInf ((fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth K u.1) '' univ) := rfl

/-- For positive dimension $n > 0$, the Euclidean unit sphere $S^{n-1} \subseteq \mathbb{R}^n$
is nonempty. -/
theorem nonempty_sphere_of_pos {n : ℕ} (hn : 0 < n) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩

/-- Attainment of `minHalfWidth K` on $S^{n-1}$ when $n > 0$ and $K$ is an origin convex body. -/
theorem exists_sphere_halfWidth_eq_minHalfWidth {n : ℕ} (hn : 0 < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 = minHalfWidth K := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := nonempty_sphere_of_pos hn
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont := continuous_halfWidth_sphere hK
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  have himg_cpt : IsCompact ((fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth K u.1) '' univ) := isCompact_univ.image hcont
  refine ⟨u₀, le_antisymm ?_ ?_⟩
  · refine le_csInf (univ_nonempty.image _) ?_
    rintro _ ⟨u, _, rfl⟩; exact hu₀ (mem_univ u)
  · exact csInf_le himg_cpt.bddBelow ⟨u₀, mem_univ u₀, rfl⟩

/-- Attainment of `maxHalfWidth K` on $S^{n-1}$ when $n > 0$ and $K$ is an origin convex body. -/
theorem exists_sphere_halfWidth_eq_maxHalfWidth {n : ℕ} (hn : 0 < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 = maxHalfWidth K := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := nonempty_sphere_of_pos hn
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont := continuous_halfWidth_sphere hK
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  have himg_cpt : IsCompact ((fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth K u.1) '' univ) := isCompact_univ.image hcont
  refine ⟨u₀, le_antisymm ?_ ?_⟩
  · exact le_csSup himg_cpt.bddAbove ⟨u₀, mem_univ u₀, rfl⟩
  · refine csSup_le (univ_nonempty.image _) ?_
    rintro _ ⟨u, _, rfl⟩; exact hu₀ (mem_univ u)

/-- Strict positivity $0 < r_K$ of `minHalfWidth K` for $n > 0$ and an origin convex body $K$. -/
theorem minHalfWidth_pos {n : ℕ} (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) :
    0 < minHalfWidth K := by
  obtain ⟨u₀, hu₀⟩ := exists_sphere_halfWidth_eq_minHalfWidth hn hK
  exact hu₀ ▸ halfWidth_pos_of_isOriginConvexBody hK u₀

/-- Lower bound $r_K \le b(K, u)$ for every $u \in S^{n-1}$. -/
theorem minHalfWidth_le_halfWidth {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    minHalfWidth K ≤ halfWidth K u.1 := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have himg_cpt : IsCompact ((fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth K v.1) '' univ) := isCompact_univ.image (continuous_halfWidth_sphere hK)
  exact csInf_le himg_cpt.bddBelow ⟨u, mem_univ u, rfl⟩

/-- Upper bound $b(K, u) \le R_K$ for every $u \in S^{n-1}$. -/
theorem halfWidth_le_maxHalfWidth {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    halfWidth K u.1 ≤ maxHalfWidth K := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have himg_cpt : IsCompact ((fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth K v.1) '' univ) := isCompact_univ.image (continuous_halfWidth_sphere hK)
  exact le_csSup himg_cpt.bddAbove ⟨u, mem_univ u, rfl⟩

/-- Universal ordering $r_K \le R_K$ for $n > 0$ and an origin convex body $K$. -/
theorem minHalfWidth_le_maxHalfWidth {n : ℕ} (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) :
    minHalfWidth K ≤ maxHalfWidth K := by
  obtain ⟨u₀⟩ := nonempty_sphere_of_pos hn
  exact (minHalfWidth_le_halfWidth hK u₀).trans (halfWidth_le_maxHalfWidth hK u₀)

/-- On the centered unit ball $\overline{B}(0, 1)$ in dimension $n > 0$, both `minHalfWidth` and
`maxHalfWidth` equal $1$, so $r_B = R_B$. -/
theorem minHalfWidth_closedBall_eq_maxHalfWidth {n : ℕ} (hn : 0 < n) :
    minHalfWidth (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      maxHalfWidth (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨u₀⟩ := nonempty_sphere_of_pos hn
  have himg : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) u.1) '' univ = {1} := by
    ext r; simp only [mem_image, mem_univ, true_and, halfWidth_unitClosedBall_sphere,
      mem_singleton_iff]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨u₀, hr.symm⟩⟩
  rw [minHalfWidth_def, maxHalfWidth_def, himg, csInf_singleton, csSup_singleton]

/-- Two subsets $K, L \subseteq \mathbb{R}^n$ have *similar width* if there exists $c > 0$ such
that $b(K, u) = c \, b(L, u)$ for all $u \in S^{n-1}$. -/
@[expose, nolint defsWithUnderscore]
def HaveSimilarWidth {n : ℕ} (K L : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    halfWidth K u.1 = c * halfWidth L u.1

/-- Definitional unfolding of `HaveSimilarWidth`. -/
theorem HaveSimilarWidth_def {n : ℕ} (K L : Set (EuclideanSpace ℝ (Fin n))) :
    HaveSimilarWidth K L = (∃ c : ℝ, 0 < c ∧ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth K u.1 = c * halfWidth L u.1) := rfl

/-- Equivalence characterization of `HaveSimilarWidth`. -/
@[simp, grind =]
theorem haveSimilarWidth_iff {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))} :
    HaveSimilarWidth K L ↔ ∃ c : ℝ, 0 < c ∧ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth K u.1 = c * halfWidth L u.1 := Iff.rfl

/-- Reflexivity of `HaveSimilarWidth`. -/
@[refl]
theorem HaveSimilarWidth.refl {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    HaveSimilarWidth K K :=
  ⟨1, zero_lt_one, fun _ ↦ (one_mul _).symm⟩

/-- Symmetry of `HaveSimilarWidth`. -/
@[symm]
theorem HaveSimilarWidth.symm {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (h : HaveSimilarWidth K L) : HaveSimilarWidth L K := by
  obtain ⟨c, hc, hKL⟩ := h
  exact ⟨c⁻¹, inv_pos.mpr hc, fun u ↦ by rw [hKL u, inv_mul_cancel_left₀ hc.ne']⟩

/-- Transitivity of `HaveSimilarWidth`. -/
theorem HaveSimilarWidth.trans {n : ℕ} {K L M : Set (EuclideanSpace ℝ (Fin n))}
    (hKL : HaveSimilarWidth K L) (hLM : HaveSimilarWidth L M) :
    HaveSimilarWidth K M := by
  obtain ⟨c₁, hc₁, h1⟩ := hKL
  obtain ⟨c₂, hc₂, h2⟩ := hLM
  exact ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun u ↦ by rw [h1 u, h2 u, mul_assoc]⟩

/-- Nonzero scalar dilations have similar width to the original nonempty bounded set. -/
theorem haveSimilarWidth_smul_left {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) {c : ℝ} (hc : c ≠ 0) :
    HaveSimilarWidth (c • K) K :=
  ⟨|c|, abs_pos.mpr hc, fun u ↦ halfWidth_smul_set hKne hKbdd c u.1⟩

/-- Translates of a nonempty bounded set have similar width to the original set. -/
theorem haveSimilarWidth_vadd_left {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) (v : EuclideanSpace ℝ (Fin n)) :
    HaveSimilarWidth (v +ᵥ K) K :=
  ⟨1, zero_lt_one, fun u ↦ by rw [halfWidth_vadd hKne hKbdd v u.1, one_mul]⟩

/-- Spherical $(n - i)$-th profile width integral $\frac{1}{n} \int_{S^{n-1}} f(u)^{n - i} \,
dS(u)$ of a spherical profile $f : S^{n-1} \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def profileWidthIntegral {n : ℕ} (i : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u, f u ^ (n - i) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `profileWidthIntegral`. -/
theorem profileWidthIntegral_def {n : ℕ} (i : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    profileWidthIntegral i f =
      (n : ℝ)⁻¹ * ∫ u, f u ^ (n - i) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

/-- Lutwak's mixed width integral $A(K_1, \dots, K_n) = \frac{1}{n} \int_{S^{n-1}} b(K_1, u) \cdots
b(K_n, u) \, dS(u)$ of $n$ subsets of $\mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore]
def mixedWidthIntegral {n : ℕ} (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (∏ j : Fin n, halfWidth (K j) u.1) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `mixedWidthIntegral`. -/
theorem mixedWidthIntegral_def {n : ℕ} (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    mixedWidthIntegral K = (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∏ j : Fin n, halfWidth (K j) u.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

/-- Lutwak's $i$-th width integral $A_i(K) = \frac{1}{n} \int_{S^{n-1}} b(K, u)^{n - i} \, dS(u)$.
-/
@[expose, nolint defsWithUnderscore]
def widthIntegral {n : ℕ} (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    halfWidth K u.1 ^ (n - i) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `widthIntegral`. -/
theorem widthIntegral_def {n : ℕ} (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    widthIntegral i K = (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth K u.1 ^ (n - i) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

/-- `widthIntegral i K` equals `profileWidthIntegral i` applied to `u ↦ halfWidth K u.1`. -/
theorem widthIntegral_eq_profileWidthIntegral {n : ℕ} (i : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    widthIntegral i K = profileWidthIntegral i (fun u ↦ halfWidth K u.1) := rfl

private lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)).card = k := by
  have hbij : Finset.univ.filter (fun j : Fin n ↦ j.1 < k) =
      Finset.map ⟨fun m : Fin k ↦ ⟨m.1, m.2.trans_le hk⟩,
        fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩ Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Recovery of `widthIntegral i K` from `mixedWidthIntegral` with $n - i$ copies of $K$ and the
remaining copies equal to $\overline{B}(0, 1)$ (i.e., $i$ copies when $i \le n$). -/
theorem mixedWidthIntegral_replicate_eq_widthIntegral {n i : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    mixedWidthIntegral (fun j : Fin n ↦
      if j.1 < n - i then K else closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
        widthIntegral i K := by
  rw [mixedWidthIntegral_def, widthIntegral_def]
  congr 2; ext u
  have hite : (fun j : Fin n ↦
      halfWidth (if j.1 < n - i then K else closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) u.1) =
      fun j : Fin n ↦ if j.1 < n - i then halfWidth K u.1 else 1 := by
    ext j; split_ifs <;> simp [halfWidth_unitClosedBall_sphere]
  rw [hite, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    card_filter_lt_fin (Nat.sub_le n i)]

private lemma toSphere_real_univ_pos_fin {n : ℕ} (hn : 0 < n) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨u⟩ := nonempty_sphere_of_pos hn
    exact ⟨⟨u.1, 0, fun h ↦ by simpa [h] using norm_eq_of_mem_sphere u⟩⟩
  rw [Measure.toSphere_real_apply_univ]
  have hlt : (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top
  have hball : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one)).ne' hlt.ne
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) hball

/-- Every continuous real-valued function on the Euclidean unit sphere $S^{n-1}$ is integrable
with respect to the spherical surface measure. -/
theorem integrable_sphere_continuous {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- For $n > 0$, the spherical integral of any strictly positive continuous function
$f : S^{n-1} \to \mathbb{R}$ is strictly positive. -/
theorem sphere_integral_pos_of_continuous_pos {n : ℕ} (hn : 0 < n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ u, 0 < f u) :
    0 < ∫ u, f u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := nonempty_sphere_of_pos hn
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf_cont.continuousOn
  have hle : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ * f u₀ ≤
      ∫ u, f u ∂(volume : Measure _).toSphere := by
    calc (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ * f u₀
        = ∫ _, f u₀ ∂(volume : Measure _).toSphere := by rw [integral_const, smul_eq_mul]
      _ ≤ ∫ u, f u ∂(volume : Measure _).toSphere :=
          integral_mono (integrable_const _) (integrable_sphere_continuous hf_cont)
            fun u ↦ hu₀ (mem_univ u)
  exact (mul_pos (toSphere_real_univ_pos_fin hn) (hf_pos u₀)).trans_le hle

/-- Strict positivity $0 < A_i(K)$ of `widthIntegral i K` for $i < n$ and an origin convex body $K$.
-/
theorem widthIntegral_pos {n i : ℕ} (hi : i < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) :
    0 < widthIntegral i K := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  rw [widthIntegral_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (sphere_integral_pos_of_continuous_pos hn ((continuous_halfWidth_sphere hK).pow _)
      fun u ↦ pow_pos (halfWidth_pos_of_isOriginConvexBody hK u) _)

/-- Set-scaling law for `widthIntegral`: $A_i(c K) = |c|^{n - i} A_i(K)$ for nonempty bounded $K$.
-/
theorem widthIntegral_smul {n i : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKbdd : IsBounded K) (c : ℝ) :
    widthIntegral i (c • K) = |c| ^ (n - i) * widthIntegral i K := by
  rw [widthIntegral_def, widthIntegral_def]
  have heq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth (c • K) u.1 ^ (n - i)) =
      fun u ↦ |c| ^ (n - i) * halfWidth K u.1 ^ (n - i) := by
    ext u; rw [halfWidth_smul_set hKne hKbdd c u.1, mul_pow]
  rw [heq, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]

/-- Orthogonal invariance of `widthIntegral`: $A_i(g K) = A_i(K)$ for $g \in O(n)$. -/
theorem widthIntegral_image_linearIsometryEquiv {n : ℕ} (i : ℕ)
    (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    widthIntegral i (g '' K) = widthIntegral i K := by
  rw [widthIntegral_def, widthIntegral_def]
  congr 1
  have hinv := (Convex.toSphere_addHaar_isGroupInvariantMeasure
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤)
    |>.integral_comp_toHomeomorphSphere (Subgroup.mem_top g)
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth (g '' K) u.1 ^ (n - i))
  refine hinv.symm.trans (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only
  rw [Convex.toHomeomorphSphere_apply]
  have himg : (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' K =
      (g.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) → _) '' K := rfl
  rw [himg, halfWidth_image_linearEquiv g.toContinuousLinearEquiv K]
  have hadj : g.toContinuousLinearEquiv.toContinuousLinearMap.adjoint (g u.1) = u.1 :=
    ext_inner_left ℝ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact g.inner_map_map x u.1
  rw [hadj]

/-- Lutwak's $i$-th mixed width integral
$A_i(K, L) = \frac{1}{n} \int_{S^{n-1}} b(K, u)^{n - i - 1} b(L, u) \, dS(u)$. -/
@[expose, nolint defsWithUnderscore]
def ithMixedWidthIntegral {n : ℕ} (i : ℕ) (K L : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `ithMixedWidthIntegral`. -/
theorem ithMixedWidthIntegral_def {n : ℕ} (i : ℕ) (K L : Set (EuclideanSpace ℝ (Fin n))) :
    ithMixedWidthIntegral i K L = (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

/-- Recovery of `ithMixedWidthIntegral i K L` from `mixedWidthIntegral` with $n - i - 1$ copies of
$K$, $i$ copies of $\overline{B}(0, 1)$, and $1$ copy of $L$ for $i < n$. -/
theorem mixedWidthIntegral_eq_ithMixedWidthIntegral {n i : ℕ} (hi : i < n)
    (K L : Set (EuclideanSpace ℝ (Fin n))) :
    mixedWidthIntegral (fun j : Fin n ↦
      if j.1 < n - i - 1 then K
      else if j.1 < n - 1 then closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
      else L) = ithMixedWidthIntegral i K L := by
  have hn1 : 0 < n := Nat.zero_lt_of_lt hi
  rw [mixedWidthIntegral_def, ithMixedWidthIntegral_def]
  congr 2; ext u
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast1 : ¬ last.1 < n - i - 1 := by dsimp only [last]; omega
  have hlast2 : ¬ last.1 < n - 1 := by dsimp only [last]; omega
  simp only [hlast1, hlast2, ↓reduceIte]
  have herase : ∏ j ∈ Finset.univ.erase last,
      halfWidth (if j.1 < n - i - 1 then K
        else if j.1 < n - 1 then closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 else L) u.1 =
      halfWidth K u.1 ^ (n - i - 1) := by
    have hcongr : ∀ j ∈ Finset.univ.erase last,
        halfWidth (if j.1 < n - i - 1 then K
          else if j.1 < n - 1 then closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 else L) u.1 =
        if j.1 < n - i - 1 then halfWidth K u.1 else 1 := by
      intro j hj
      have hj_ne : j.1 ≠ n - 1 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
      have hj_lt : j.1 < n - 1 := by have := j.2; omega
      by_cases h1 : j.1 < n - i - 1
      · simp [h1]
      · simp [h1, hj_lt, halfWidth_unitClosedBall_sphere]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    have hfilt : (Finset.univ.erase last).filter (fun j : Fin n ↦ j.1 < n - i - 1) =
        Finset.univ.filter (fun j : Fin n ↦ j.1 < n - i - 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hj ↦ ⟨⟨fun heq ↦ hlast1 (heq ▸ hj), trivial⟩, hj⟩⟩
    rw [hfilt, card_filter_lt_fin (by omega)]
  rw [herase, mul_comm]

/-- Diagonal recovery $A_i(K, K) = A_i(K)$ for $i < n$. -/
@[simp, grind =]
theorem ithMixedWidthIntegral_self {n i : ℕ} (hi : i < n) (K : Set (EuclideanSpace ℝ (Fin n))) :
    ithMixedWidthIntegral i K K = widthIntegral i K := by
  rw [ithMixedWidthIntegral_def, widthIntegral_def]
  congr 2; ext u
  rw [← pow_succ, show n - i - 1 + 1 = n - i by omega]

/-- At the boundary index $i = n - 1$ ($n > 0$), $A_{n - 1}(K, L) = A_{n - 1}(L)$ is independent of
$K$. -/
theorem ithMixedWidthIntegral_pred_eq_widthIntegral {n : ℕ} (hn : 0 < n)
    (K L : Set (EuclideanSpace ℝ (Fin n))) :
    ithMixedWidthIntegral (n - 1) K L = widthIntegral (n - 1) L := by
  rw [ithMixedWidthIntegral_def, widthIntegral_def]
  have h1 : n - (n - 1) - 1 = 0 := by omega
  have h2 : n - (n - 1) = 1 := by omega
  rw [h1, h2]; simp

/-- Spherical density $u \mapsto \mathrm{ofReal}(b(K, u)^{n - i} / (n A_i(K)))$ of the normalized
width measure of $K$ on $S^{n - 1}$. -/
@[expose, nolint defsWithUnderscore]
def widthProbDensity {n : ℕ} (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ≥0∞ :=
  ENNReal.ofReal (halfWidth K u.1 ^ (n - i) / (n * widthIntegral i K))

/-- Definitional unfolding of `widthProbDensity`. -/
theorem widthProbDensity_def {n : ℕ} (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    widthProbDensity i K u =
      ENNReal.ofReal (halfWidth K u.1 ^ (n - i) / (n * widthIntegral i K)) :=
  rfl

/-- Normalized Borel width measure $dA_{n, i}(K, u) = \frac{b(K, u)^{n - i}}{n A_i(K)} \, dS(u)$
on the unit sphere $S^{n - 1}$. -/
@[expose, nolint defsWithUnderscore]
def widthProbMeasure {n : ℕ} (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity (widthProbDensity i K)

/-- Definitional unfolding of `widthProbMeasure`. -/
theorem widthProbMeasure_def {n : ℕ} (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    widthProbMeasure i K =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity
        (widthProbDensity i K) :=
  rfl

/-- Measurability of the normalized spherical width density `widthProbDensity i K` for an origin
convex body $K$. -/
lemma measurable_widthProbDensity {n i : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) :
    Measurable (widthProbDensity i K) :=
  (((continuous_halfWidth_sphere hK).pow (n - i)).div_const _).measurable.ennreal_ofReal

/-- For $i < n$ and an origin convex body $K$, `widthProbMeasure i K` is a probability measure on
$S^{n-1}$. -/
lemma isProbabilityMeasure_widthProbMeasure {n i : ℕ} (hi : i < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K) :
    IsProbabilityMeasure (widthProbMeasure i K) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hA : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth K u.1 ^ (n - i) / (n * widthIntegral i K)) :=
    ((continuous_halfWidth_sphere hK).pow (n - i)).div_const _
  have hnn : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ halfWidth K u.1 ^ (n - i) / (n * widthIntegral i K) :=
    fun u ↦ div_nonneg (pow_nonneg (halfWidth_pos_of_isOriginConvexBody hK u).le _) (by positivity)
  constructor
  rw [widthProbMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ u, ENNReal.ofReal (halfWidth K u.1 ^ (n - i) / (n * widthIntegral i K))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sphere_continuous hcont) (ae_of_all _ hnn)]
  have heval : ∫ u, halfWidth K u.1 ^ (n - i) / (n * widthIntegral i K)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 1 := by
    simp only [div_eq_mul_inv]
    rw [integral_mul_const]
    have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        halfWidth K u.1 ^ (n - i) ∂(volume : Measure _).toSphere = n * widthIntegral i K := by
      rw [widthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    rw [hdef, mul_inv_cancel₀ (mul_pos hn hA).ne']
  rw [heval, ENNReal.ofReal_one]

/-- Integration formula for `widthProbMeasure i K` ($i < n$, $K$ an origin convex body):
$\int_{S^{n-1}} F(u) \, dA_{n, i}(K, u) =
\frac{1}{n A_i(K)} \int_{S^{n-1}} F(u) b(K, u)^{n - i} \, dS(u)$. -/
lemma integral_widthProbMeasure {n i : ℕ} (hi : i < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K)
    (F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u, F u ∂widthProbMeasure i K =
      (n * widthIntegral i K)⁻¹ *
        ∫ u, F u * halfWidth K u.1 ^ (n - i)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hA : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hlt : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      widthProbDensity i K u < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [widthProbMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_widthProbDensity hK) hlt]
  have heq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (widthProbDensity i K u).toReal • F u) =
      fun u ↦ (n * widthIntegral i K)⁻¹ * (F u * halfWidth K u.1 ^ (n - i)) := by
    ext u
    have hnn : 0 ≤ halfWidth K u.1 ^ (n - i) / (n * widthIntegral i K) :=
      div_nonneg (pow_nonneg (halfWidth_pos_of_isOriginConvexBody hK u).le _) (by positivity)
    rw [widthProbDensity, ENNReal.toReal_ofReal hnn, smul_eq_mul]; ring
  rw [heq, integral_const_mul]

/-- Mutual absolute continuity of `widthProbMeasure i K` and the spherical surface measure on
$S^{n-1}$ for $i < n$ and an origin convex body $K$: a property holds a.e. under
`widthProbMeasure i K` if and only if it holds a.e. under the surface measure. -/
lemma ae_widthProbMeasure_iff_ae_toSphere {n i : ℕ} (hi : i < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K)
    {P : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → Prop} :
    (∀ᵐ u ∂widthProbMeasure i K, P u) ↔
      (∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere, P u) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hA : 0 < widthIntegral i K := widthIntegral_pos hi hK
  rw [widthProbMeasure, ae_withDensity_iff (measurable_widthProbDensity hK)]
  refine ⟨fun h ↦ h.mono fun u hu ↦ hu ?_, fun h ↦ h.mono fun _ hu _ ↦ hu⟩
  rw [widthProbDensity, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (pow_pos (halfWidth_pos_of_isOriginConvexBody hK u) _) (by positivity)

/-- **Minkowski inequality for the $i$-th mixed width integral**: for $i < n$ and origin convex
bodies $K, L \subseteq \mathbb{R}^n$, $A_i(K, L)^{n - i} \le A_i(K)^{n - i - 1} A_i(L)$. -/
theorem ithMixedWidthIntegral_pow_le {n i : ℕ} (hi : i < n)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    ithMixedWidthIntegral i K L ^ (n - i) ≤
      widthIntegral i K ^ (n - i - 1) * widthIntegral i L := by
  let μ := widthProbMeasure i K
  have : IsProbabilityMeasure μ := isProbabilityMeasure_widthProbMeasure hi hK
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun u ↦ halfWidth L u.1 / halfWidth K u.1
  have hg_cont : Continuous g := (continuous_halfWidth_sphere hL).div
    (continuous_halfWidth_sphere hK) fun u ↦ (halfWidth_pos_of_isOriginConvexBody hK u).ne'
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_mem : ∀ᵐ u ∂μ, g u ∈ Ici (0 : ℝ) := ae_of_all _ fun u ↦
    div_nonneg (halfWidth_pos_of_isOriginConvexBody hL u).le
      (halfWidth_pos_of_isOriginConvexBody hK u).le
  let ψ : ℝ → ℝ := fun t ↦ t ^ (n - i)
  have hψg_cont : Continuous (fun u ↦ ψ (g u)) := hg_cont.pow (n - i)
  have hψ_int : Integrable (fun u ↦ ψ (g u)) μ :=
    hψg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjens := jensen_inequality (convex_Ici 0) hg_int hg_mem (convexOn_pow (n - i)) hψ_int
  have hg_eval : ∫ u, g u ∂μ = ithMixedWidthIntegral i K L / widthIntegral i K := by
    rw [integral_widthProbMeasure hi hK g]
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        g u * halfWidth K u.1 ^ (n - i)) =
        fun u ↦ halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1 := by
      ext u
      have hKu := (halfWidth_pos_of_isOriginConvexBody hK u).ne'
      have hexp : halfWidth K u.1 ^ (n - i) = halfWidth K u.1 ^ (n - i - 1) * halfWidth K u.1 := by
        rw [← pow_succ, show n - i - 1 + 1 = n - i by omega]
      dsimp only [g]; rw [hexp]; field_simp [hKu]
    rw [hfun]
    have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1 ∂(volume : Measure _).toSphere =
          n * ithMixedWidthIntegral i K L := by
      rw [ithMixedWidthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    rw [hdef]; field_simp [hn.ne', hAK.ne']
  have hψ_eval : ∫ u, ψ (g u) ∂μ = widthIntegral i L / widthIntegral i K := by
    rw [integral_widthProbMeasure hi hK (fun u ↦ ψ (g u))]
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ψ (g u) * halfWidth K u.1 ^ (n - i)) = fun u ↦ halfWidth L u.1 ^ (n - i) := by
      ext u
      have hKu : halfWidth K u.1 ^ (n - i) ≠ 0 :=
        (pow_pos (halfWidth_pos_of_isOriginConvexBody hK u) _).ne'
      dsimp only [ψ, g]; rw [div_pow, div_mul_cancel₀ _ hKu]
    rw [hfun]
    have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        halfWidth L u.1 ^ (n - i) ∂(volume : Measure _).toSphere = n * widthIntegral i L := by
      rw [widthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    rw [hdef]; field_simp [hn.ne', hAK.ne']
  rw [hg_eval, hψ_eval] at hjens
  change (ithMixedWidthIntegral i K L / widthIntegral i K) ^ (n - i) ≤ _ at hjens
  rw [div_pow] at hjens
  have hmul := mul_le_mul_of_nonneg_right hjens (pow_pos hAK (n - i)).le
  rw [div_mul_cancel₀ _ (pow_pos hAK (n - i)).ne'] at hmul
  have hrhs : widthIntegral i L / widthIntegral i K * widthIntegral i K ^ (n - i) =
      widthIntegral i K ^ (n - i - 1) * widthIntegral i L := by
    have hexp : widthIntegral i K ^ (n - i) =
        widthIntegral i K ^ (n - i - 1) * widthIntegral i K := by
      rw [← pow_succ, show n - i - 1 + 1 = n - i by omega]
    rw [hexp]; field_simp [hAK.ne']
  rwa [hrhs] at hmul

/-- **Sharp equality characterization for Minkowski's mixed width integral inequality**: for
$i + 1 < n$ and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
$A_i(K, L)^{n - i} = A_i(K)^{n - i - 1} A_i(L)$ holds if and only if $K$ and $L$ have similar
width. -/
theorem ithMixedWidthIntegral_pow_eq_iff {n i : ℕ} (hi : i + 1 < n)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    ithMixedWidthIntegral i K L ^ (n - i) =
      widthIntegral i K ^ (n - i - 1) * widthIntegral i L ↔ HaveSimilarWidth K L := by
  have hi_lt : i < n := by omega
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi_lt)
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi_lt hK
  refine ⟨fun heq ↦ ?_, fun ⟨c, _hc, hsim⟩ ↦ ?_⟩
  · let μ := widthProbMeasure i K
    have : IsProbabilityMeasure μ := isProbabilityMeasure_widthProbMeasure hi_lt hK
    let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun u ↦ halfWidth L u.1 / halfWidth K u.1
    have hg_cont : Continuous g := (continuous_halfWidth_sphere hL).div
      (continuous_halfWidth_sphere hK) fun u ↦ (halfWidth_pos_of_isOriginConvexBody hK u).ne'
    have hg_int : Integrable g μ :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_mem : ∀ᵐ u ∂μ, g u ∈ Ici (0 : ℝ) := ae_of_all _ fun u ↦
      div_nonneg (halfWidth_pos_of_isOriginConvexBody hL u).le
        (halfWidth_pos_of_isOriginConvexBody hK u).le
    let ψ : ℝ → ℝ := fun t ↦ t ^ (n - i)
    have hψ_strict : StrictConvexOn ℝ (Ici 0) ψ := strictConvexOn_pow (by omega)
    have hψg_cont : Continuous (fun u ↦ ψ (g u)) := hg_cont.pow (n - i)
    have hψ_int : Integrable (fun u ↦ ψ (g u)) μ :=
      hψg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_eval : ∫ u, g u ∂μ = ithMixedWidthIntegral i K L / widthIntegral i K := by
      rw [integral_widthProbMeasure hi_lt hK g]
      have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          g u * halfWidth K u.1 ^ (n - i)) =
          fun u ↦ halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1 := by
        ext u
        have hKu := (halfWidth_pos_of_isOriginConvexBody hK u).ne'
        have hexp : halfWidth K u.1 ^ (n - i) =
            halfWidth K u.1 ^ (n - i - 1) * halfWidth K u.1 := by
          rw [← pow_succ, show n - i - 1 + 1 = n - i by omega]
        dsimp only [g]; rw [hexp]; field_simp [hKu]
      rw [hfun]
      have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1 ∂(volume : Measure _).toSphere =
            n * ithMixedWidthIntegral i K L := by
        rw [ithMixedWidthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      rw [hdef]; field_simp [hn.ne', hAK.ne']
    have hψ_eval : ∫ u, ψ (g u) ∂μ = widthIntegral i L / widthIntegral i K := by
      rw [integral_widthProbMeasure hi_lt hK (fun u ↦ ψ (g u))]
      have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ψ (g u) * halfWidth K u.1 ^ (n - i)) = fun u ↦ halfWidth L u.1 ^ (n - i) := by
        ext u
        have hKu : halfWidth K u.1 ^ (n - i) ≠ 0 :=
          (pow_pos (halfWidth_pos_of_isOriginConvexBody hK u) _).ne'
        dsimp only [ψ, g]; rw [div_pow, div_mul_cancel₀ _ hKu]
      rw [hfun]
      have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          halfWidth L u.1 ^ (n - i) ∂(volume : Measure _).toSphere = n * widthIntegral i L := by
        rw [widthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      rw [hdef]; field_simp [hn.ne', hAK.ne']
    have hjens_eq : ∫ u, ψ (g u) ∂μ = ψ (∫ u, g u ∂μ) := by
      rw [hψ_eval, hg_eval]
      change widthIntegral i L / widthIntegral i K =
        (ithMixedWidthIntegral i K L / widthIntegral i K) ^ (n - i)
      rw [div_pow, heq]
      have hexp : widthIntegral i K ^ (n - i) =
          widthIntegral i K ^ (n - i - 1) * widthIntegral i K := by
        rw [← pow_succ, show n - i - 1 + 1 = n - i by omega]
      rw [hexp]; field_simp [hAK.ne']
    obtain ⟨c, hc_ae⟩ :=
      (jensen_eq_iff_ae_const (convex_Ici 0) hg_int hg_mem hψ_strict hψ_int).mp hjens_eq
    have hc_sph : g =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere]
        Function.const _ c := (ae_widthProbMeasure_iff_ae_toSphere hi_lt hK).mp hc_ae
    have hall : ∀ u, g u = c := eq_of_ae_toSphere_eq hg_cont continuous_const hc_sph
    obtain ⟨u₀⟩ := nonempty_sphere_of_pos (Nat.zero_lt_of_lt hi_lt)
    have hc_pos : 0 < c := by
      rw [← hall u₀]
      exact div_pos (halfWidth_pos_of_isOriginConvexBody hL u₀)
        (halfWidth_pos_of_isOriginConvexBody hK u₀)
    have hLK : HaveSimilarWidth L K := ⟨c, hc_pos, fun u ↦
      (div_eq_iff (halfWidth_pos_of_isOriginConvexBody hK u).ne').mp (hall u)⟩
    exact hLK.symm
  · have hAK_sim : widthIntegral i K = c ^ (n - i) * widthIntegral i L := by
      rw [widthIntegral_def, widthIntegral_def]
      have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth K u.1 ^ (n - i)) =
          fun u ↦ c ^ (n - i) * halfWidth L u.1 ^ (n - i) := by ext u; rw [hsim u, mul_pow]
      rw [hfun, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
    have hmix_sim : ithMixedWidthIntegral i K L = c ^ (n - i - 1) * widthIntegral i L := by
      rw [ithMixedWidthIntegral_def, widthIntegral_def]
      have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1) =
          fun u ↦ c ^ (n - i - 1) * halfWidth L u.1 ^ (n - i) := by
        ext u; rw [hsim u, mul_pow, mul_assoc, ← pow_succ, show n - i - 1 + 1 = n - i by omega]
      rw [hfun, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
    rw [hmix_sim, hAK_sim, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      show (n - i) * (n - i - 1) = (n - i - 1) * (n - i) from mul_comm _ _]
    have hexpL : widthIntegral i L ^ (n - i) =
        widthIntegral i L ^ (n - i - 1) * widthIntegral i L := by
      rw [← pow_succ, show n - i - 1 + 1 = n - i by omega]
    rw [hexpL]; ring

/-- For $a, b > 0$, the axis-aligned box $[-a, a] \times [-b, b] \subseteq \mathbb{R}^2$ is an
origin convex body. -/
theorem isOriginConvexBody_box_finTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Convex.IsOriginConvexBody {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ a ∧ |x 1| ≤ b}
  have hcl : IsClosed S :=
    (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 1).continuous) continuous_const)
  have hconv : Convex ℝ S := fun x hx y hy u v hu hv huv ↦ by
    refine ⟨?_, ?_⟩
    · calc |(u • x + v • y) 0| = |u * x 0 + v * y 0| := rfl
        _ ≤ |u * x 0| + |v * y 0| := abs_add_le _ _
        _ = u * |x 0| + v * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * a + v * a := by gcongr; exacts [hx.1, hy.1]
        _ = a := by nlinarith
    · calc |(u • x + v • y) 1| = |u * x 1 + v * y 1| := rfl
        _ ≤ |u * x 1| + |v * y 1| := abs_add_le _ _
        _ = u * |x 1| + v * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * b + v * b := by gcongr; exacts [hx.2, hy.2]
        _ = b := by nlinarith
  refine Convex.isOriginConvexBody_of_closedBall_subset_of_subset_closedBall hcl hconv
    (lt_min ha hb) (fun x hx ↦ ?_) (r := min a b) (R := a + b) (fun x hx ↦ ?_)
  · rw [mem_closedBall_zero_iff] at hx
    exact ⟨(Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans (hx.trans (min_le_left a b)),
      (Real.norm_eq_abs (x 1) ▸ PiLp.norm_apply_le x 1).trans (hx.trans (min_le_right a b))⟩
  · rw [mem_closedBall_zero_iff]
    have hx0 : |x 0| ≤ a := hx.1
    have hx1 : |x 1| ≤ b := hx.2
    have hsq : ‖x‖ ^ 2 ≤ (a + b) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      have h0 : x 0 ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
      have h1 : x 1 ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hb])
      nlinarith
    nlinarith [norm_nonneg x]

private lemma supportFun_box_finTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : EuclideanSpace ℝ (Fin 2)) :
    Convex.supportFun {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} u =
      a * |u 0| + b * |u 1| := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ a ∧ |x 1| ≤ b}
  have hS := isOriginConvexBody_box_finTwo ha hb
  refine le_antisymm ((Convex.supportFun_le_iff hS.nonempty hS.isBounded).mpr fun x hx ↦ ?_) ?_
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]
    calc u 0 * x 0 + u 1 * x 1 ≤ |u 0 * x 0| + |u 1 * x 1| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ = |u 0| * |x 0| + |u 1| * |x 1| := by rw [abs_mul, abs_mul]
      _ ≤ |u 0| * a + |u 1| * b := by gcongr; exacts [hx.1, hx.2]
      _ = a * |u 0| + b * |u 1| := by ring
  · let s₀ : ℝ := if 0 ≤ u 0 then a else -a
    let s₁ : ℝ := if 0 ≤ u 1 then b else -b
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      s₀ • EuclideanSpace.single 0 1 + s₁ • EuclideanSpace.single 1 1
    have hx₀0 : x₀ 0 = s₀ := by simp [x₀]
    have hx₀1 : x₀ 1 = s₁ := by simp [x₀]
    have hx₀S : x₀ ∈ S := ⟨by rw [hx₀0]; dsimp only [s₀]; split_ifs <;> simp [abs_of_pos ha],
      by rw [hx₀1]; dsimp only [s₁]; split_ifs <;> simp [abs_of_pos hb]⟩
    have hinner : ⟪x₀, u⟫ = a * |u 0| + b * |u 1| := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, hx₀0, hx₀1]
      have h0 : u 0 * s₀ = a * |u 0| := by
        dsimp only [s₀]; split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · push Not at h; rw [abs_of_neg h]; ring
      have h1 : u 1 * s₁ = b * |u 1| := by
        dsimp only [s₁]; split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · push Not at h; rw [abs_of_neg h]; ring
      linarith
    exact hinner ▸ Convex.inner_le_supportFun hS.isBounded hx₀S u

/-- Exact directional half-width $b([-a, a] \times [-b, b], u) = a |u_0| + b |u_1|$ for
$a, b > 0$ and $u \in \mathbb{R}^2$. -/
theorem halfWidth_box_finTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : EuclideanSpace ℝ (Fin 2)) :
    halfWidth {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} u =
      a * |u 0| + b * |u 1| := by
  rw [halfWidth_def, supportFun_box_finTwo ha hb u, supportFun_box_finTwo ha hb (-u)]
  simp only [PiLp.neg_apply, abs_neg]; ring

/-- **Boundary counterexample at $i = n - 1$ for equality in Minkowski's mixed width integral
inequality**: in $\mathbb{R}^2$ ($n = 2, i = 1$), $K = [-1, 1] \times [-2, 2]$ and
$L = \overline{B}(0, 1)$ are origin convex bodies satisfying
$A_1(K, L)^{2 - 1} = A_1(K)^{2 - 1 - 1} A_1(L)$, yet $\neg \mathrm{HaveSimilarWidth}(K, L)$. -/
theorem exists_counterexample_eq_2_5_boundary :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 2)),
      Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧
      ithMixedWidthIntegral 1 K L ^ (2 - 1) =
        widthIntegral 1 K ^ (2 - 1 - 1) * widthIntegral 1 L ∧
      ¬ HaveSimilarWidth K L := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 2}
  let L : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  refine ⟨K, L, isOriginConvexBody_box_finTwo zero_lt_one two_pos,
    Convex.isOriginConvexBody_closedBall zero_lt_one, ?_, ?_⟩
  · have hpred := ithMixedWidthIntegral_pred_eq_widthIntegral two_pos K L
    norm_num at hpred ⊢; exact hpred
  · rintro ⟨c, _, hsim⟩
    let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let u₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    have h0 := hsim u₀
    have h1 := hsim u₁
    rw [halfWidth_box_finTwo zero_lt_one two_pos, halfWidth_unitClosedBall_sphere] at h0 h1
    simp [u₀] at h0; simp [u₁] at h1; linarith

end Papers.arxiv_2103_09751
