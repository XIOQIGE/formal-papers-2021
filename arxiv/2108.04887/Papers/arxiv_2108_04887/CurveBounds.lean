module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Fefferman, "Invariant Curves for
   Degenerate Hyperbolic Maps of the Plane", arXiv:2108.04887, https://arxiv.org/abs/2108.04887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04887.Shadowing

import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# First-Order Curve Preservation and Graph Image Regularity (Assertions 1–3)

Formalizes Assertions 1–3 of Section 2.2 of Charles Fefferman, *Invariant Curves for Degenerate
Hyperbolic Maps of the Plane* (`arXiv:2108.04887`), together with the smooth graph-image
construction and Faà di Bruno composition bounds along curves.

## Main declarations

- `Papers.arxiv_2108_04887.SatisfiesCurveBounds`: curve bounds `|f x| ≤ x ^ N` and
  `|iteratedDerivWithin m f (Icc 0 xmax) x| ≤ K m * x ^ (N - m)` for `1 ≤ m ≤ M`.
- `Papers.arxiv_2108_04887.exists_iteratedFDeriv_bound_on_closedBall`: uniform higher-derivative
  bounds for `C^∞` planar functions on a closed ball inside an open set.
- `Papers.arxiv_2108_04887.assertion1`: Section 2.2, Assertion 1 (``).
- `Papers.arxiv_2108_04887.curveCompBound`,
  `Papers.arxiv_2108_04887.iteratedDerivWithin_comp_curve_bound`: Faà di Bruno bound on
  `|(d/dx)^p θ(x, f(x))|` along a curve satisfying `SatisfiesCurveBounds`.
- `Papers.arxiv_2108_04887.assertion2`: Section 2.2, Assertion 2 (``).
- `Papers.arxiv_2108_04887.exists_smooth_graph_image`: smooth diffeomorphism and graph-image
  representation for `(x ↦ (X x, Y x))` with `X 0 = 0` and `X' ≥ 1`.
- `Papers.arxiv_2108_04887.assertion3`: Section 2.2, Assertion 3 (``).

## Source correspondence

Corresponds to `main1.tex`:
- Section 2.2, Assertion 1 (``): `assertion1`.
- Section 2.2, Assertion 2 (``): `assertion2`.
- Section 2.2, Assertion 3 (``): `assertion3`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2108_04887

/-- Curve bounds from Section 2.2 up to order `M`: `f` is `C^∞` on `[0, xmax]`, `|f x| ≤ x ^ N`,
and `|iteratedDerivWithin m f (Icc 0 xmax) x| ≤ K m * x ^ (N - m)` for `1 ≤ m ≤ M` and
`x ∈ [0, xmax]`. -/
def SatisfiesCurveBounds (N M : ℕ) (K : ℕ → ℝ) (xmax : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Icc 0 xmax) ∧
    (∀ x ∈ Icc 0 xmax, |f x| ≤ x ^ N) ∧
    (∀ m, 1 ≤ m → m ≤ M → ∀ x ∈ Icc 0 xmax,
      |iteratedDerivWithin m f (Icc 0 xmax) x| ≤ K m * x ^ (N - m))

theorem satisfiesCurveBounds_def (N M : ℕ) (K : ℕ → ℝ) (xmax : ℝ) (f : ℝ → ℝ) :
    SatisfiesCurveBounds N M K xmax f ↔
      ContDiffOn ℝ ∞ f (Icc 0 xmax) ∧
        (∀ x ∈ Icc 0 xmax, |f x| ≤ x ^ N) ∧
        (∀ m, 1 ≤ m → m ≤ M → ∀ x ∈ Icc 0 xmax,
          |iteratedDerivWithin m f (Icc 0 xmax) x| ≤ K m * x ^ (N - m)) :=
  Iff.rfl

/-- Uniform bound on `‖iteratedFDeriv ℝ k θ p‖` for `k ≤ M` on a closed ball `Metric.closedBall 0 r`
inside an open set `U` where `θ` is `C^∞`. -/
theorem exists_iteratedFDeriv_bound_on_closedBall {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hsub : Metric.closedBall ((0 : ℝ), (0 : ℝ)) r ⊆ U)
    (hθ : ContDiffOn ℝ ∞ θ U) (M : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k ≤ M, ∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r,
      ‖iteratedFDeriv ℝ k θ p‖ ≤ B := by
  have hcomp : IsCompact (Metric.closedBall ((0 : ℝ), (0 : ℝ)) r) := isCompact_closedBall _ _
  have hne : (Metric.closedBall ((0 : ℝ), (0 : ℝ)) r).Nonempty :=
    ⟨(0, 0), by simpa [Metric.mem_closedBall, dist_zero_right] using hr.le⟩
  have hsingle : ∀ k : ℕ, ∃ Bk : ℝ, ∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r,
      ‖iteratedFDeriv ℝ k θ p‖ ≤ Bk := by
    intro k
    have hcont : ContinuousOn (fun p ↦ ‖iteratedFDeriv ℝ k θ p‖)
        (Metric.closedBall (0, 0) r) := by
      have hcd : ContDiffOn ℝ (0 : ℕ∞) (iteratedFDeriv ℝ k θ) U := fun p hp ↦
        ((hθ.contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right
          (m := (0 : ℕ∞)) (by simp)).contDiffWithinAt
      exact (hcd.continuousOn.mono hsub).norm
    obtain ⟨p₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨‖iteratedFDeriv ℝ k θ p₀‖, fun p hp ↦ hmax hp⟩
  choose Bk hBk using hsingle
  let B : ℝ := max 1 ((Finset.range (M + 1)).fold max 0 Bk)
  refine ⟨B, le_max_left _ _, fun k hk p hp ↦ (hBk k p hp).trans ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  rw [Finset.le_fold_max]
  exact Or.inr ⟨k, Finset.mem_range.mpr (by omega), le_rfl⟩

/-- **Assertion 1** (Section 2.2, ``): For a map `Φ` in normal form of order
`N + 100` (`N ≥ 100`) on `U` with `lam > 0`, there exists `δ₁ > 0` such that whenever
`x ∈ [0, 10 * δ₁]` and `|y| ≤ x ^ N`, we have `(x, y) ∈ U`, `x ≤ (Φ (x, y)).1`,
`|(Φ (x, y)).1 - (x + x ^ 2)| ≤ C * x ^ 3`, and `|(Φ (x, y)).2| ≤ (Φ (x, y)).1 ^ N`. -/
theorem assertion1 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsNormalForm Φ U lam (N + 100)) :
    ∃ (δ₁ C : ℝ), 0 < δ₁ ∧ 1 ≤ C ∧
      Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ₁) ⊆ U ∧
      ∀ {x y : ℝ}, x ∈ Icc 0 (10 * δ₁) → |y| ≤ x ^ N →
        (x, y) ∈ U ∧
        x ≤ (Φ (x, y)).1 ∧
        |(Φ (x, y)).1 - (x + x ^ 2)| ≤ C * x ^ 3 ∧
        |(Φ (x, y)).2| ≤ (Φ (x, y)).1 ^ N := by
  have hlam : 0 < lam := by rw [isNormalForm_def] at hΦ; exact hΦ.2.2.1
  obtain ⟨r₀, M, θA, θB, θC, θD, θE, hr₀, hM1, hsub, _, _, _, _, _, hEq, hBnd, _⟩ :=
    exists_normalForm_lipschitz_bounds hΦ
  let C : ℝ := 2 * M
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith
  let δ₁ : ℝ := min (min (r₀ / 20) (1 / 1000))
    (min (lam / (100 * M)) (1 / (100 * (lam + M))))
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_min (lt_min (by linarith) (by norm_num))
      (lt_min (div_pos hlam (by positivity)) (div_pos one_pos (by positivity)))
  have h20δ : 20 * δ₁ ≤ r₀ := by
    have : δ₁ ≤ r₀ / 20 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h10δ_small : 10 * δ₁ ≤ 1 / 100 := by
    have : δ₁ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h10δ_lam : 3 * M * (10 * δ₁) ≤ lam := by
    have h1 : δ₁ ≤ lam / (100 * M) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 100 * M * δ₁ ≤ lam := by
      calc 100 * M * δ₁ ≤ 100 * M * (lam / (100 * M)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = lam := by field_simp [show (100 * M : ℝ) ≠ 0 by positivity]
    have hMδ_nn : 0 ≤ M * δ₁ := by positivity
    linarith
  have h10δ_sum : (lam + M) * (10 * δ₁) ≤ 1 / 10 := by
    have h1 : δ₁ ≤ 1 / (100 * (lam + M)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 100 * (lam + M) * δ₁ ≤ 1 := by
      calc 100 * (lam + M) * δ₁ ≤ 100 * (lam + M) * (1 / (100 * (lam + M))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := by field_simp [show (100 * (lam + M) : ℝ) ≠ 0 by positivity]
    linarith
  refine ⟨δ₁, C, hδ₁_pos, hC1, (Metric.closedBall_subset_closedBall h20δ).trans hsub, ?_⟩
  intro x y hx hy
  have hx0 : 0 ≤ x := hx.1
  have hx_le : x ≤ 10 * δ₁ := hx.2
  have hx1 : x ≤ 1 / 100 := hx_le.trans h10δ_small
  have hx_lt1 : x < 1 := by linarith
  have hxN_le_x : x ^ N ≤ x :=
    (pow_le_pow_of_le_one hx0 hx_lt1.le (by omega : 1 ≤ N)).trans_eq (pow_one x)
  have hxN_le_x3 : x ^ N ≤ x ^ 3 := pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
  have hxN_le_x2 : x ^ N ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
  have hp_ball : (x, y) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    rw [Metric.mem_closedBall, show dist (x, y) (0, 0) = ‖(x, y)‖ from dist_zero_right (x, y),
      Prod.norm_def, max_le_iff]
    constructor
    · rw [Real.norm_eq_abs, abs_of_nonneg hx0]; linarith
    · rw [Real.norm_eq_abs]; linarith
  have hpU : (x, y) ∈ U := hsub hp_ball
  obtain ⟨hX_eq, hY_eq⟩ := hEq (x, y) hpU
  obtain ⟨hA, hB, hC_p, hD, hE⟩ := hBnd (x, y) hp_ball
  have hX_err : |(Φ (x, y)).1 - (x + x ^ 2)| ≤ C * x ^ 3 := by
    have hdiff : (Φ (x, y)).1 - (x + x ^ 2) = x ^ 3 * θA (x, y) + y * θB (x, y) := by linarith
    rw [hdiff]
    calc |x ^ 3 * θA (x, y) + y * θB (x, y)|
        ≤ |x ^ 3 * θA (x, y)| + |y * θB (x, y)| := abs_add_le _ _
      _ = x ^ 3 * |θA (x, y)| + |y| * |θB (x, y)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 3)]
      _ ≤ x ^ 3 * M + x ^ 3 * M := add_le_add (mul_le_mul_of_nonneg_left hA (pow_nonneg hx0 3))
          (mul_le_mul (hy.trans hxN_le_x3) hB (abs_nonneg _) (pow_nonneg hx0 3))
      _ = C * x ^ 3 := by dsimp only [C]; ring
  have hMx : M * x ≤ 1 / 10 := by
    have h1 : (lam + M) * x ≤ 1 / 10 :=
      (mul_le_mul_of_nonneg_left hx_le (by positivity)).trans h10δ_sum
    have : 0 ≤ lam * x := mul_nonneg hlam.le hx0
    linarith
  have hlam_x : lam * x ≤ 1 / 10 := by
    have h1 : (lam + M) * x ≤ 1 / 10 :=
      (mul_le_mul_of_nonneg_left hx_le (by positivity)).trans h10δ_sum
    have : 0 ≤ M * x := mul_nonneg (by linarith) hx0
    linarith
  have hX_ge : x ≤ (Φ (x, y)).1 := by
    have h1 := (abs_sub_le_iff.mp hX_err).2
    have hCx : C * x ≤ 1 / 2 := by dsimp only [C]; linarith
    have hCx3 : C * x ^ 3 ≤ x ^ 2 / 2 := by
      calc C * x ^ 3 = (C * x) * x ^ 2 := by ring
        _ ≤ (1 / 2) * x ^ 2 := mul_le_mul_of_nonneg_right hCx (sq_nonneg x)
        _ = x ^ 2 / 2 := by ring
    linarith [sq_nonneg x]
  have hY_le_xN : |(Φ (x, y)).2| ≤ x ^ N := by
    rw [hY_eq]
    have h1 : |y * θC (x, y)| ≤ M * x ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hy.trans hxN_le_x2) hC_p (abs_nonneg _) (sq_nonneg x)).trans_eq
        (mul_comm _ _)
    have h2 : |x ^ 2 * θD (x, y)| ≤ M * x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact (mul_le_mul_of_nonneg_left hD (sq_nonneg x)).trans_eq (mul_comm _ _)
    have hMx2 : M * x ^ 2 ≤ 1 / 10 := by
      calc M * x ^ 2 = (M * x) * x := by ring
        _ ≤ (1 / 10) * 1 := mul_le_mul hMx hx_lt1.le hx0 (by norm_num)
        _ = 1 / 10 := mul_one _
    have hcoeff_nn : 0 ≤ 1 - lam * x + y * θC (x, y) + x ^ 2 * θD (x, y) := by
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
    have hcoeff_le : 1 - lam * x + y * θC (x, y) + x ^ 2 * θD (x, y) ≤
        1 - lam * x + 2 * M * x ^ 2 := by
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
    have hxN100_le : x ^ (N + 100) * |θE (x, y)| ≤ M * x ^ 2 * x ^ N := by
      have hx100_2 : x ^ 100 ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
      calc x ^ (N + 100) * |θE (x, y)| = x ^ 100 * |θE (x, y)| * x ^ N := by rw [pow_add]; ring
        _ ≤ x ^ 2 * M * x ^ N := mul_le_mul_of_nonneg_right
            (mul_le_mul hx100_2 hE (abs_nonneg _) (sq_nonneg x)) (pow_nonneg hx0 N)
        _ = M * x ^ 2 * x ^ N := by ring
    have h3Mx_le_lam : 3 * M * x ≤ lam :=
      (mul_le_mul_of_nonneg_left hx_le (by positivity)).trans h10δ_lam
    calc |-y * (1 - lam * x + y * θC (x, y) + x ^ 2 * θD (x, y)) + x ^ (N + 100) * θE (x, y)|
        ≤ |-y * (1 - lam * x + y * θC (x, y) + x ^ 2 * θD (x, y))| +
            |x ^ (N + 100) * θE (x, y)| := abs_add_le _ _
      _ = |y| * (1 - lam * x + y * θC (x, y) + x ^ 2 * θD (x, y)) +
            x ^ (N + 100) * |θE (x, y)| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hcoeff_nn, abs_mul,
            abs_of_nonneg (pow_nonneg hx0 _)]
      _ ≤ x ^ N * (1 - lam * x + 2 * M * x ^ 2) + M * x ^ 2 * x ^ N :=
          add_le_add (mul_le_mul hy hcoeff_le hcoeff_nn (pow_nonneg hx0 N)) hxN100_le
      _ = x ^ N * (1 - (lam - 3 * M * x) * x) := by ring
      _ ≤ x ^ N * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0 N)
          have : 0 ≤ (lam - 3 * M * x) * x := mul_nonneg (by linarith) hx0
          linarith
      _ = x ^ N := mul_one _
  exact ⟨hpU, hX_ge, hX_err, hY_le_xN.trans (pow_le_pow_left₀ hx0 hX_ge N)⟩

/-! ### Higher-derivative Faà di Bruno bounds along curves `x ↦ (x, f x)` -/

/-- Componentwise iterated derivative of `t ↦ (g t, h t)` within `s`. -/
private lemma iteratedDerivWithin_prodMk {g h : ℝ → ℝ} {s : Set ℝ} (k : ℕ)
    (hs : UniqueDiffOn ℝ s) (hg : ContDiffOn ℝ ∞ g s) (hh : ContDiffOn ℝ ∞ h s)
    {x : ℝ} (hx : x ∈ s) :
    iteratedDerivWithin k (fun t ↦ (g t, h t)) s x =
      (iteratedDerivWithin k g s x, iteratedDerivWithin k h s x) := by
  induction k generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hcongr : EqOn (iteratedDerivWithin n (fun t ↦ (g t, h t)) s)
        (fun t ↦ (iteratedDerivWithin n g s t, iteratedDerivWithin n h s t)) s :=
      fun t ht ↦ ih ht
    rw [derivWithin_congr hcongr (hcongr hx)]
    have hn_lt : (n : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
    have hdg : HasDerivWithinAt (iteratedDerivWithin n g s)
        (derivWithin (iteratedDerivWithin n g s) s x) s x :=
      ((hg.differentiableOn_iteratedDerivWithin hn_lt hs) x hx).hasDerivWithinAt
    have hdh : HasDerivWithinAt (iteratedDerivWithin n h s)
        (derivWithin (iteratedDerivWithin n h s) s x) s x :=
      ((hh.differentiableOn_iteratedDerivWithin hn_lt hs) x hx).hasDerivWithinAt
    exact HasDerivWithinAt.derivWithin (HasDerivWithinAt.prodMk hdg hdh) (hs x hx)

/-- Explicit Faà di Bruno upper bound constant for `|iteratedDerivWithin p (t ↦ θ (t, f t))|`. -/
noncomputable def curveCompBound (B : ℝ) (m : ℕ) : ℝ :=
  max B ((Finset.range (m + 1)).fold max 0
    (fun p ↦ (Fintype.card (OrderedFinpartition p) : ℝ) * B * (2 : ℝ) ^ p))

/-- Lower bound `B ≤ curveCompBound B m`. -/
theorem le_curveCompBound (B : ℝ) (m : ℕ) : B ≤ curveCompBound B m := by
  unfold curveCompBound
  exact le_max_left _ _

/-- Helper: bound on `|iteratedDerivWithin p (fun x ↦ θ (x, f x)) (Icc 0 xmax) x|` for `0 ≤ p ≤ m`,
when `θ` is `C^∞` on `U ⊇ closedBall 0 r₀`, `f` satisfies `SatisfiesCurveBounds N m K xmax f`,
and `xmax ≤ δ` is small enough relative to `K 1, ..., K m`. -/
theorem iteratedDerivWithin_comp_curve_bound {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {r₀ B : ℝ}
    {N m : ℕ} {K : ℕ → ℝ} {xmax : ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hsub : Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ ⊆ U)
    (hθ : ContDiffOn ℝ ∞ θ U) (hB1 : 1 ≤ B)
    (hB : ∀ k ≤ m, ∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀,
      ‖iteratedFDeriv ℝ k θ p‖ ≤ B)
    (hN : m + 10 ≤ N) (hxmax_pos : 0 < xmax) (hxmax_r : xmax ≤ min (r₀ / 2) (1 / 2))
    (hK_pos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ K j)
    (hf : SatisfiesCurveBounds N m K xmax f)
    (hK_small : ∀ j, 1 ≤ j → j ≤ m → K j * xmax ^ 10 ≤ 1)
    {p : ℕ} (hpm : p ≤ m) {x : ℝ} (hx : x ∈ Icc 0 xmax) :
    |iteratedDerivWithin p (fun t ↦ θ (t, f t)) (Icc 0 xmax) x| ≤ curveCompBound B m := by
  have hxmax1 : xmax ≤ 1 / 2 := hxmax_r.trans (min_le_right _ _)
  have hxmax_r2 : xmax ≤ r₀ / 2 := hxmax_r.trans (min_le_left _ _)
  have hx0 : 0 ≤ x := hx.1
  have hx_le : x ≤ xmax := hx.2
  have hx_lt1 : x < 1 := by linarith
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax_pos
  let γ : ℝ → ℝ × ℝ := fun t ↦ (t, f t)
  have hγ_ball : ∀ t ∈ Icc 0 xmax, γ t ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    intro t ht
    rw [Metric.mem_closedBall, show dist (γ t) (0, 0) = ‖γ t‖ from dist_zero_right (γ t),
      Prod.norm_def, max_le_iff]
    constructor
    · rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]
    · rw [Real.norm_eq_abs]
      have ht_lt1 : t < 1 := by linarith [ht.2]
      have htN : t ^ N ≤ t :=
        (pow_le_pow_of_le_one ht.1 ht_lt1.le (by omega : 1 ≤ N)).trans_eq (pow_one t)
      linarith [hf.2.1 t ht, ht.2]
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · rw [iteratedDerivWithin_zero]
    have h0 := hB 0 (Nat.zero_le m) (γ x) (hγ_ball x hx)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0.trans (le_curveCompBound B m)
  have hγ_maps : MapsTo γ (Icc 0 xmax) U := fun t ht ↦ hsub (hγ_ball t ht)
  have hγ_cd : ContDiffOn ℝ ∞ γ (Icc 0 xmax) := contDiffOn_id.prodMk hf.1
  have hfaa := iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition
    (𝕜 := ℝ) (g := θ) (f := γ) (s := Icc 0 xmax) (t := U) (x := x) (n := ∞) (i := p)
    (hθ (γ x) (hγ_maps hx)) (hγ_cd x hx) hU.uniqueDiffOn huniq hx hγ_maps (by simp)
  have hcomp_eq : (fun t ↦ θ (t, f t)) = θ ∘ γ := rfl
  rw [hcomp_eq, hfaa]
  have hterm : ∀ c : OrderedFinpartition p,
      ‖iteratedFDerivWithin ℝ c.length θ U (γ x)
        (fun j ↦ iteratedDerivWithin (c.partSize j) γ (Icc 0 xmax) x)‖ ≤ B * (2 : ℝ) ^ p := by
    intro c
    have hclen : c.length ≤ p := c.length_le
    have hifd_eq : iteratedFDerivWithin ℝ c.length θ U (γ x) = iteratedFDeriv ℝ c.length θ (γ x) :=
      iteratedFDerivWithin_of_isOpen c.length hU (hγ_maps hx)
    rw [hifd_eq]
    have hop := (iteratedFDeriv ℝ c.length θ (γ x)).le_opNorm
      (fun j ↦ iteratedDerivWithin (c.partSize j) γ (Icc 0 xmax) x)
    have hM_le : ‖iteratedFDeriv ℝ c.length θ (γ x)‖ ≤ B :=
      hB c.length (hclen.trans hpm) (γ x) (hγ_ball x hx)
    have hfac : ∀ j : Fin c.length,
        ‖iteratedDerivWithin (c.partSize j) γ (Icc 0 xmax) x‖ ≤ 2 := by
      intro j
      have hr_pos : 1 ≤ c.partSize j := c.partSize_pos j
      have hr_le : c.partSize j ≤ p := c.partSize_le j
      have hrm : c.partSize j ≤ m := hr_le.trans hpm
      have hprod_id := iteratedDerivWithin_prodMk (c.partSize j) huniq
        (contDiffOn_id (s := Icc 0 xmax)) hf.1 hx
      change ‖iteratedDerivWithin (c.partSize j) (fun t ↦ (id t, f t)) (Icc 0 xmax) x‖ ≤ 2
      rw [hprod_id, Prod.norm_def, max_le_iff]
      constructor
      · rw [Real.norm_eq_abs]
        have hid_pow : (id : ℝ → ℝ) = (fun t : ℝ ↦ t ^ 1) := by ext t; simp
        rw [hid_pow, iteratedDerivWithin_pow hx huniq 1 (c.partSize j)]
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hx0 _)]
        have hdesc : ((1 : ℕ).descFactorial (c.partSize j) : ℝ) ≤ 1 := by
          have hk : (1 : ℕ).descFactorial (c.partSize j) ≤ 1 := by
            rcases c.partSize j with _ | _ | k
            · simp
            · simp
            · simp
          exact_mod_cast hk
        have hpow1 : x ^ (1 - c.partSize j) ≤ 1 := pow_le_one₀ hx0 hx_lt1.le
        have hmul := mul_le_mul hdesc hpow1 (pow_nonneg hx0 _) zero_le_one
        linarith
      · rw [Real.norm_eq_abs]
        have hf_bnd := hf.2.2 (c.partSize j) hr_pos hrm x hx
        have hpow10 : x ^ (N - c.partSize j) ≤ xmax ^ 10 := by
          have h1 : x ^ (N - c.partSize j) ≤ x ^ 10 :=
            pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
          exact h1.trans (pow_le_pow_left₀ hx0 hx_le 10)
        have hK_nn : 0 ≤ K (c.partSize j) := by linarith [hK_pos (c.partSize j) hr_pos hrm]
        have hle1 : K (c.partSize j) * x ^ (N - c.partSize j) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hpow10 hK_nn).trans (hK_small (c.partSize j) hr_pos hrm)
        linarith
    have hprod_le : (∏ j : Fin c.length, ‖iteratedDerivWithin (c.partSize j) γ (Icc 0 xmax) x‖) ≤
        (2 : ℝ) ^ p := by
      have h1 : (∏ j : Fin c.length, ‖iteratedDerivWithin (c.partSize j) γ (Icc 0 xmax) x‖) ≤
          ∏ _j : Fin c.length, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hfac j)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.trans (pow_le_pow_right₀ (by norm_num) hclen)
    exact hop.trans (mul_le_mul hM_le hprod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (by linarith))
  have hsum_le : |∑ c : OrderedFinpartition p,
      iteratedFDerivWithin ℝ c.length θ U (γ x)
        (fun j ↦ iteratedDerivWithin (c.partSize j) γ (Icc 0 xmax) x)| ≤
      (Fintype.card (OrderedFinpartition p) : ℝ) * B * (2 : ℝ) ^ p := by
    calc |∑ c : OrderedFinpartition p,
            iteratedFDerivWithin ℝ c.length θ U (γ x)
              (fun j ↦ iteratedDerivWithin (c.partSize j) γ (Icc 0 xmax) x)|
        ≤ ∑ c : OrderedFinpartition p,
            ‖iteratedFDerivWithin ℝ c.length θ U (γ x)
              (fun j ↦ iteratedDerivWithin (c.partSize j) γ (Icc 0 xmax) x)‖ := by
          simpa only [Real.norm_eq_abs] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : OrderedFinpartition p, B * (2 : ℝ) ^ p :=
          Finset.sum_le_sum fun c _ ↦ hterm c
      _ = (Fintype.card (OrderedFinpartition p) : ℝ) * B * (2 : ℝ) ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  unfold curveCompBound
  refine hsum_le.trans (le_trans ?_ (le_max_right _ _))
  rw [Finset.le_fold_max]
  exact Or.inr ⟨p, Finset.mem_range.mpr (by omega), le_rfl⟩

/-- **Assertion 2** (Section 2.2, ``): If `Φ` is in normal form of order
`N + 100` (`N ≥ 100`) on `U` with `lam > 0`, and `K₁ ≥ 1`, then for `δ₂ > 0` small enough
(depending on `Φ` and `K₁`), any smooth curve `y = f(x)` on `[0, xmax]` (`0 < xmax ≤ 10 * δ₂`)
satisfying `|f x| ≤ x ^ N` and `|f'(x)| ≤ K₁ * x ^ (N - 1)` has `dX / dx ≥ 1` on `[0, xmax]`
where `X(x) = (Φ (x, f x)).1`. -/
theorem assertion2 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsNormalForm Φ U lam (N + 100)) (K₁ : ℝ) (hK₁ : 1 ≤ K₁) :
    ∃ (δ₂ C : ℝ), 0 < δ₂ ∧ 1 ≤ C ∧
      Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ₂) ⊆ U ∧
      ∀ {xmax : ℝ} {f : ℝ → ℝ}, 0 < xmax → xmax ≤ 10 * δ₂ →
        SatisfiesCurveBounds N 1 (fun _ ↦ K₁) xmax f →
        ∀ x ∈ Icc 0 xmax,
          (x, f x) ∈ U ∧
          1 + 2 * x - C * x ^ 2 ≤ derivWithin (fun t ↦ (Φ (t, f t)).1) (Icc 0 xmax) x ∧
          1 ≤ derivWithin (fun t ↦ (Φ (t, f t)).1) (Icc 0 xmax) x := by
  have hU : IsOpen U := by rw [isNormalForm_def] at hΦ; exact hΦ.1
  obtain ⟨r₀, M, θA, θB, θC, θD, θE, hr₀, hM1, hsub, hA, hB, _, _, _, hEq, hBnd, _⟩ :=
    exists_normalForm_lipschitz_bounds hΦ
  obtain ⟨BA, hBA1, hBA⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hA 1
  obtain ⟨BB, hBB1, hBB⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hB 1
  let B : ℝ := max M (max BA BB)
  have hB1 : 1 ≤ B := le_trans hM1 (le_max_left _ _)
  have hMB : M ≤ B := le_max_left _ _
  have hBAB : BA ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBBB : BB ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  let C : ℝ := 20 * B
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith
  let δ₂ : ℝ := min (min (r₀ / 20) (1 / 100)) (min (1 / (20 * C)) (1 / (20 * K₁)))
  have hδ₂_pos : 0 < δ₂ := by
    refine lt_min (lt_min (by linarith) (by norm_num))
      (lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity)))
  have h20δ : 20 * δ₂ ≤ r₀ := by
    have : δ₂ ≤ r₀ / 20 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h10δ_small : 10 * δ₂ ≤ 1 / 10 := by
    have : δ₂ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h10δ_C : C * (10 * δ₂) ≤ 1 := by
    have h1 : δ₂ ≤ 1 / (20 * C) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 20 * C * δ₂ ≤ 1 := by
      calc 20 * C * δ₂ ≤ 20 * C * (1 / (20 * C)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := by field_simp [show (20 * C : ℝ) ≠ 0 by positivity]
    linarith
  have h10δ_K1 : K₁ * (10 * δ₂) ≤ 1 := by
    have h1 : δ₂ ≤ 1 / (20 * K₁) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 20 * K₁ * δ₂ ≤ 1 := by
      calc 20 * K₁ * δ₂ ≤ 20 * K₁ * (1 / (20 * K₁)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := by field_simp [show (20 * K₁ : ℝ) ≠ 0 by positivity]
    linarith
  refine ⟨δ₂, C, hδ₂_pos, hC1, (Metric.closedBall_subset_closedBall h20δ).trans hsub, ?_⟩
  intro xmax f hxmax_pos hxmax_le hf x hx
  have hx0 : 0 ≤ x := hx.1
  have hx_le : x ≤ 10 * δ₂ := hx.2.trans hxmax_le
  have hx1 : x ≤ 1 / 10 := hx_le.trans h10δ_small
  have hx_lt1 : x < 1 := by linarith
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax_pos
  have hγ_ball : ∀ t ∈ Icc 0 xmax, (t, f t) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    intro t ht
    rw [Metric.mem_closedBall, show dist (t, f t) (0, 0) = ‖(t, f t)‖ from dist_zero_right (t, f t),
      Prod.norm_def, max_le_iff]
    have ht_lt1 : t < 1 := by linarith [ht.2.trans hxmax_le]
    have htN : t ^ N ≤ t :=
      (pow_le_pow_of_le_one ht.1 ht_lt1.le (by omega : 1 ≤ N)).trans_eq (pow_one t)
    constructor
    · rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]
    · rw [Real.norm_eq_abs]; linarith [hf.2.1 t ht, ht.2]
  have hγ_U : ∀ t ∈ Icc 0 xmax, (t, f t) ∈ U := fun t ht ↦ hsub (hγ_ball t ht)
  have hX_congr : EqOn (fun t ↦ (Φ (t, f t)).1)
      (fun t ↦ t + t ^ 2 + t ^ 3 * θA (t, f t) + f t * θB (t, f t)) (Icc 0 xmax) :=
    fun t ht ↦ (hEq (t, f t) (hγ_U t ht)).1
  have hf_diff : HasDerivWithinAt f (derivWithin f (Icc 0 xmax) x) (Icc 0 xmax) x :=
    ((hf.1.differentiableOn (by simp)) x hx).hasDerivWithinAt
  have hγ_diff : HasDerivWithinAt (fun t ↦ (t, f t)) (1, derivWithin f (Icc 0 xmax) x)
      (Icc 0 xmax) x :=
    (hasDerivWithinAt_id x (Icc 0 xmax)).prodMk hf_diff
  have hA_fd : HasFDerivAt θA (fderiv ℝ θA (x, f x)) (x, f x) :=
    ((hA.contDiffAt (hU.mem_nhds (hγ_U x hx))).differentiableAt (by simp)).hasFDerivAt
  have hB_fd : HasFDerivAt θB (fderiv ℝ θB (x, f x)) (x, f x) :=
    ((hB.contDiffAt (hU.mem_nhds (hγ_U x hx))).differentiableAt (by simp)).hasFDerivAt
  have hA_comp : HasDerivWithinAt (fun t ↦ θA (t, f t))
      (fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)) (Icc 0 xmax) x :=
    hA_fd.comp_hasDerivWithinAt x hγ_diff
  have hB_comp : HasDerivWithinAt (fun t ↦ θB (t, f t))
      (fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)) (Icc 0 xmax) x :=
    hB_fd.comp_hasDerivWithinAt x hγ_diff
  have hd_main : HasDerivWithinAt
      (fun t ↦ t + t ^ 2 + t ^ 3 * θA (t, f t) + f t * θB (t, f t))
      ((1 + 2 * x) +
        (3 * x ^ 2 * θA (x, f x) +
          x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)) +
        (derivWithin f (Icc 0 xmax) x * θB (x, f x) +
          f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)))
      (Icc 0 xmax) x := by
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ t + t ^ 2) (1 + 2 * x) (Icc 0 xmax) x := by
      have hp : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Icc 0 xmax) x := by
        simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Icc 0 xmax)
      exact (hasDerivWithinAt_id x (Icc 0 xmax)).add hp
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ t ^ 3 * θA (t, f t))
        (3 * x ^ 2 * θA (x, f x) +
          x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)) (Icc 0 xmax) x := by
      have hp : HasDerivWithinAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) (Icc 0 xmax) x := by
        simpa using (hasDerivAt_pow 3 x).hasDerivWithinAt (s := Icc 0 xmax)
      exact hp.mul hA_comp
    have h3 : HasDerivWithinAt (fun t : ℝ ↦ f t * θB (t, f t))
        (derivWithin f (Icc 0 xmax) x * θB (x, f x) +
          f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)) (Icc 0 xmax) x :=
      hf_diff.mul hB_comp
    exact (h1.add h2).add h3
  have hdX : derivWithin (fun t ↦ (Φ (t, f t)).1) (Icc 0 xmax) x =
      (1 + 2 * x) +
        (3 * x ^ 2 * θA (x, f x) +
          x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)) +
        (derivWithin f (Icc 0 xmax) x * θB (x, f x) +
          f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)) := by
    rw [derivWithin_congr hX_congr (hX_congr hx)]
    exact hd_main.derivWithin (huniq x hx)
  have hf_val : |f x| ≤ x ^ N := hf.2.1 x hx
  have hf_der : |derivWithin f (Icc 0 xmax) x| ≤ K₁ * x ^ (N - 1) := by
    simpa [iteratedDerivWithin_one] using hf.2.2 1 le_rfl le_rfl x hx
  have hf_der_le1 : |derivWithin f (Icc 0 xmax) x| ≤ 1 := by
    have hxNm1 : x ^ (N - 1) ≤ x :=
      (pow_le_pow_of_le_one hx0 hx_lt1.le (by omega : 1 ≤ N - 1)).trans_eq (pow_one x)
    have hK1x : K₁ * x ≤ 1 := (mul_le_mul_of_nonneg_left hx_le (by linarith)).trans h10δ_K1
    calc |derivWithin f (Icc 0 xmax) x| ≤ K₁ * x ^ (N - 1) := hf_der
      _ ≤ K₁ * x := mul_le_mul_of_nonneg_left hxNm1 (by linarith)
      _ ≤ 1 := hK1x
  have hvec_norm : ‖((1 : ℝ), derivWithin f (Icc 0 xmax) x)‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨by norm_num, hf_der_le1⟩
  have hfdA_le : |fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B := by
    have hop := (fderiv ℝ θA (x, f x)).le_opNorm (1, derivWithin f (Icc 0 xmax) x)
    rw [Real.norm_eq_abs] at hop
    have h1 : ‖fderiv ℝ θA (x, f x)‖ ≤ BA := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact hBA 1 le_rfl (x, f x) (hγ_ball x hx)
    calc |fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)|
        ≤ ‖fderiv ℝ θA (x, f x)‖ * ‖((1 : ℝ), derivWithin f (Icc 0 xmax) x)‖ := hop
      _ ≤ B * 1 := mul_le_mul (h1.trans hBAB) hvec_norm (norm_nonneg _) (by linarith)
      _ = B := mul_one B
  have hfdB_le : |fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B := by
    have hop := (fderiv ℝ θB (x, f x)).le_opNorm (1, derivWithin f (Icc 0 xmax) x)
    rw [Real.norm_eq_abs] at hop
    have h1 : ‖fderiv ℝ θB (x, f x)‖ ≤ BB := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact hBB 1 le_rfl (x, f x) (hγ_ball x hx)
    calc |fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)|
        ≤ ‖fderiv ℝ θB (x, f x)‖ * ‖((1 : ℝ), derivWithin f (Icc 0 xmax) x)‖ := hop
      _ ≤ B * 1 := mul_le_mul (h1.trans hBBB) hvec_norm (norm_nonneg _) (by linarith)
      _ = B := mul_one B
  obtain ⟨hA_bnd, hB_bnd, _, _, _⟩ := hBnd (x, f x) (hγ_ball x hx)
  have ht1 : |3 * x ^ 2 * θA (x, f x)| ≤ 3 * B * x ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (sq_nonneg x)]
    have := mul_le_mul_of_nonneg_left (hA_bnd.trans hMB)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg x))
    linarith
  have ht2 : |x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B * x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 3)]
    have hx3_2 : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
    calc x ^ 3 * |fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)|
        ≤ x ^ 2 * B := mul_le_mul hx3_2 hfdA_le (abs_nonneg _) (sq_nonneg x)
      _ = B * x ^ 2 := mul_comm _ _
  have ht3 : |derivWithin f (Icc 0 xmax) x * θB (x, f x)| ≤ B * x ^ 2 := by
    rw [abs_mul]
    have hK1x : K₁ * x ≤ 1 := (mul_le_mul_of_nonneg_left hx_le (by linarith)).trans h10δ_K1
    have hder_x2 : |derivWithin f (Icc 0 xmax) x| ≤ x ^ 2 := by
      have hx_pow : x ^ (N - 1) ≤ x ^ 3 := pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
      calc |derivWithin f (Icc 0 xmax) x| ≤ K₁ * x ^ (N - 1) := hf_der
        _ ≤ K₁ * x ^ 3 := mul_le_mul_of_nonneg_left hx_pow (by linarith)
        _ = (K₁ * x) * x ^ 2 := by ring
        _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hK1x (sq_nonneg x)
        _ = x ^ 2 := one_mul _
    calc |derivWithin f (Icc 0 xmax) x| * |θB (x, f x)|
        ≤ x ^ 2 * B := mul_le_mul hder_x2 (hB_bnd.trans hMB) (abs_nonneg _) (sq_nonneg x)
      _ = B * x ^ 2 := mul_comm _ _
  have ht4 : |f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B * x ^ 2 := by
    rw [abs_mul]
    have hxN2 : x ^ N ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
    calc |f x| * |fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)|
        ≤ x ^ 2 * B := mul_le_mul (hf_val.trans hxN2) hfdB_le (abs_nonneg _) (sq_nonneg x)
      _ = B * x ^ 2 := mul_comm _ _
  have hrem_le : |(3 * x ^ 2 * θA (x, f x) +
        x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)) +
      (derivWithin f (Icc 0 xmax) x * θB (x, f x) +
        f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x))| ≤ C * x ^ 2 := by
    have hBx2 : 0 ≤ B * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    calc |(3 * x ^ 2 * θA (x, f x) +
            x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)) +
          (derivWithin f (Icc 0 xmax) x * θB (x, f x) +
            f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x))|
        ≤ |3 * x ^ 2 * θA (x, f x) +
            x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)| +
          |derivWithin f (Icc 0 xmax) x * θB (x, f x) +
            f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)| := abs_add_le _ _
      _ ≤ (|3 * x ^ 2 * θA (x, f x)| +
            |x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)|) +
          (|derivWithin f (Icc 0 xmax) x * θB (x, f x)| +
            |f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ (3 * B * x ^ 2 + B * x ^ 2) + (B * x ^ 2 + B * x ^ 2) :=
          add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)
      _ ≤ C * x ^ 2 := by dsimp only [C]; linarith
  have hrem_lo : -(C * x ^ 2) ≤
      (3 * x ^ 2 * θA (x, f x) +
        x ^ 3 * fderiv ℝ θA (x, f x) (1, derivWithin f (Icc 0 xmax) x)) +
      (derivWithin f (Icc 0 xmax) x * θB (x, f x) +
        f x * fderiv ℝ θB (x, f x) (1, derivWithin f (Icc 0 xmax) x)) :=
    (abs_le.mp hrem_le).1
  have hCx2_le : C * x ^ 2 ≤ 2 * x := by
    have hCx : C * x ≤ 1 := (mul_le_mul_of_nonneg_left hx_le (by linarith)).trans h10δ_C
    calc C * x ^ 2 = (C * x) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right hCx hx0
      _ ≤ 2 * x := by linarith
  refine ⟨hγ_U x hx, ?_, ?_⟩
  · linarith
  · linarith

/-- **Graph image representation**: if `X : ℝ → ℝ` and `Y : ℝ → ℝ` are `C^∞` on `[0, xmax]`
(`0 < xmax`) with `X 0 = 0` and `derivWithin X (Icc 0 xmax) x ≥ 1` on `[0, xmax]`, then `X` is a
smooth diffeomorphism from `[0, xmax]` onto `[0, X xmax]` and `{(X x, Y x) : x ∈ [0, xmax]}` is
the graph `{(X', F X') : X' ∈ [0, X xmax]}` of a `C^∞` function `F` on `[0, X xmax]` satisfying
`F (X x) = Y x` for all `x ∈ [0, xmax]`. -/
theorem exists_smooth_graph_image {X Y : ℝ → ℝ} {xmax : ℝ}
    (hxmax : 0 < xmax) (hX_cd : ContDiffOn ℝ ∞ X (Icc 0 xmax))
    (hY_cd : ContDiffOn ℝ ∞ Y (Icc 0 xmax))
    (hX0 : X 0 = 0)
    (hdX : ∀ x ∈ Icc 0 xmax, 1 ≤ derivWithin X (Icc 0 xmax) x) :
    0 < X xmax ∧
    ∃ (G F : ℝ → ℝ),
      ContDiffOn ℝ ∞ G (Icc 0 (X xmax)) ∧
      ContDiffOn ℝ ∞ F (Icc 0 (X xmax)) ∧
      MapsTo G (Icc 0 (X xmax)) (Icc 0 xmax) ∧
      (∀ x ∈ Icc 0 xmax, G (X x) = x) ∧
      (∀ u ∈ Icc 0 (X xmax), X (G u) = u) ∧
      (∀ x ∈ Icc 0 xmax, F (X x) = Y x) ∧
      (fun x ↦ (X x, Y x)) '' Icc 0 xmax = graphOn F (X xmax) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax
  have hX_mono : ∀ x₁ ∈ Icc 0 xmax, ∀ x₂ ∈ Icc 0 xmax, x₁ ≤ x₂ →
      x₂ - x₁ ≤ X x₂ - X x₁ := by
    intro x₁ hx₁ x₂ hx₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hsub : Icc x₁ x₂ ⊆ Icc 0 xmax := Icc_subset_Icc hx₁.1 hx₂.2
      have hsub_oo : Ioo x₁ x₂ ⊆ Icc 0 xmax := Ioo_subset_Icc_self.trans hsub
      have hcont : ContinuousOn X (Icc x₁ x₂) := hX_cd.continuousOn.mono hsub
      have hdiff : ∀ t ∈ Ioo x₁ x₂, HasDerivAt X (derivWithin X (Icc 0 xmax) t) t := fun t ht ↦ by
        have ht_in : t ∈ Ioo 0 xmax := ⟨hx₁.1.trans_lt ht.1, ht.2.trans_le hx₂.2⟩
        have hd := ((hX_cd.differentiableOn (by simp)) t (hsub_oo ht)).hasDerivWithinAt
        exact hd.hasDerivAt (Icc_mem_nhds ht_in.1 ht_in.2)
      obtain ⟨c, hc, hmv⟩ :=
        exists_hasDerivAt_eq_slope X (derivWithin X (Icc 0 xmax)) hlt hcont hdiff
      have hge1 : 1 ≤ derivWithin X (Icc 0 xmax) c := hdX c (hsub_oo hc)
      have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
      have hmul : 1 * (x₂ - x₁) ≤ (X x₂ - X x₁) / (x₂ - x₁) * (x₂ - x₁) :=
        mul_le_mul_of_nonneg_right (hmv ▸ hge1) hpos.le
      rwa [one_mul, div_mul_cancel₀ _ hpos.ne'] at hmul
  have hX_strictMono : StrictMonoOn X (Icc 0 xmax) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have := hX_mono x₁ hx₁ x₂ hx₂ hlt.le
    linarith
  have hXmax_pos : 0 < X xmax := by
    have := hX_mono 0 ⟨le_rfl, hxmax.le⟩ xmax ⟨hxmax.le, le_rfl⟩ hxmax.le
    linarith
  have hX_img : X '' Icc 0 xmax = Icc 0 (X xmax) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := hX_mono 0 ⟨le_rfl, hxmax.le⟩ x hx hx.1
      have h2 := hX_mono x hx xmax ⟨hxmax.le, le_rfl⟩ hx.2
      exact ⟨by linarith [hx.1, hX0], by linarith [hx.2]⟩
    · intro u hu
      have h1 : Icc (X 0) (X xmax) ⊆ X '' Icc 0 xmax :=
        intermediate_value_Icc hxmax.le hX_cd.continuousOn
      rw [hX0] at h1
      exact h1 hu
  have hsurj : ∀ u ∈ Icc 0 (X xmax), ∃ x ∈ Icc 0 xmax, X x = u := fun u hu ↦ by
    have : u ∈ X '' Icc 0 xmax := hX_img.symm ▸ hu
    exact this
  let G : ℝ → ℝ := fun u ↦
    if hu : u ∈ Icc 0 (X xmax) then Classical.choose (hsurj u hu) else 0
  have hG_maps : MapsTo G (Icc 0 (X xmax)) (Icc 0 xmax) := by
    intro u hu
    simp only [G, hu, ↓reduceDIte]
    exact (Classical.choose_spec (hsurj u hu)).1
  have hXG : ∀ u ∈ Icc 0 (X xmax), X (G u) = u := by
    intro u hu
    simp only [G, hu, ↓reduceDIte]
    exact (Classical.choose_spec (hsurj u hu)).2
  have hGX : ∀ x ∈ Icc 0 xmax, G (X x) = x := by
    intro x hx
    have hux : X x ∈ Icc 0 (X xmax) := hX_img ▸ mem_image_of_mem X hx
    exact hX_strictMono.injOn (hG_maps hux) hx (hXG (X x) hux)
  have hG_lip : ∀ u₁ ∈ Icc 0 (X xmax), ∀ u₂ ∈ Icc 0 (X xmax), |G u₂ - G u₁| ≤ |u₂ - u₁| := by
    intro u₁ hu₁ u₂ hu₂
    rcases le_total (G u₁) (G u₂) with hle | hle
    · have h1 := hX_mono (G u₁) (hG_maps hu₁) (G u₂) (hG_maps hu₂) hle
      rw [hXG u₁ hu₁, hXG u₂ hu₂] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by linarith)]
      exact h1
    · have h1 := hX_mono (G u₂) (hG_maps hu₂) (G u₁) (hG_maps hu₁) hle
      rw [hXG u₁ hu₁, hXG u₂ hu₂] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm,
        abs_of_nonneg (by linarith)]
      exact h1
  have hG_cont : ContinuousOn G (Icc 0 (X xmax)) := by
    intro u hu
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact (hG_lip u hu v hv).trans_lt hdist
  have hG_hasDeriv_ioo : ∀ u ∈ Ioo 0 (X xmax),
      HasDerivAt G (derivWithin X (Icc 0 xmax) (G u))⁻¹ u := by
    intro u hu
    have hu_cc : u ∈ Icc 0 (X xmax) := Ioo_subset_Icc_self hu
    have hGu_cc : G u ∈ Icc 0 xmax := hG_maps hu_cc
    have hGu_pos : 0 < G u := by
      by_contra hle
      have h0 : G u = 0 := le_antisymm (not_lt.mp hle) hGu_cc.1
      have : u = 0 := by rw [← hXG u hu_cc, h0, hX0]
      linarith [hu.1]
    have hGu_lt : G u < xmax := by
      by_contra hge
      have h1 : G u = xmax := le_antisymm hGu_cc.2 (not_lt.mp hge)
      have : u = X xmax := by rw [← hXG u hu_cc, h1]
      linarith [hu.2]
    have hX_hd : HasDerivAt X (derivWithin X (Icc 0 xmax) (G u)) (G u) :=
      ((hX_cd.differentiableOn (by simp)) (G u) hGu_cc).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hGu_pos hGu_lt)
    have hd_ne : derivWithin X (Icc 0 xmax) (G u) ≠ 0 := by linarith [hdX (G u) hGu_cc]
    have hG_ca : ContinuousAt G u := hG_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hinv : ∀ᶠ v in 𝓝 u, X (G v) = v := by
      filter_upwards [Icc_mem_nhds hu.1 hu.2] with v hv
      exact hXG v hv
    exact HasDerivAt.of_local_left_inverse hG_ca hX_hd hd_ne hinv
  have hG_cd_nat : ∀ n : ℕ, ContDiffOn ℝ n G (Icc 0 (X xmax)) := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr hG_cont
    | succ k ih =>
      let dX : ℝ → ℝ := derivWithin X (Icc 0 xmax)
      have hdX_cd : ContDiffOn ℝ ∞ dX (Icc 0 xmax) := hX_cd.derivWithin huniq (by simp)
      have hdX_comp : ContDiffOn ℝ k (fun u ↦ (dX (G u))⁻¹) (Icc 0 (X xmax)) := by
        have h1 : ContDiffOn ℝ k (dX ∘ G) (Icc 0 (X xmax)) :=
          (hdX_cd.of_le (by simp)).comp ih hG_maps
        exact h1.inv fun u hu ↦ by
          change derivWithin X (Icc 0 xmax) (G u) ≠ 0
          linarith [hdX (G u) (hG_maps hu)]
      have huniqX : UniqueDiffOn ℝ (Icc 0 (X xmax)) := uniqueDiffOn_Icc hXmax_pos
      let J : ℕ → ℝ → ℝ := fun j ↦ match j with
        | 0 => G
        | j + 1 => iteratedDerivWithin j (fun u ↦ (dX (G u))⁻¹) (Icc 0 (X xmax))
      refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (eqOn_refl G _) ?_ ?_
      · intro j hj
        cases j with
        | zero => exact hG_cont
        | succ j' =>
          exact hdX_comp.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : j' ≤ k))
            huniqX
      · intro j hj u hu
        cases j with
        | zero =>
          simpa only [J, iteratedDerivWithin_zero] using hG_hasDeriv_ioo u hu
        | succ j' =>
          have hj'k : (j' : ℕ∞ω) < k := by exact_mod_cast (by omega : j' < k)
          exact hdX_comp.hasDerivAt_iteratedDerivWithin hj'k (Icc_mem_nhds hu.1 hu.2)
  have hG_cd : ContDiffOn ℝ ∞ G (Icc 0 (X xmax)) := contDiffOn_infty.mpr fun n ↦ hG_cd_nat n
  let F : ℝ → ℝ := Y ∘ G
  have hF_cd : ContDiffOn ℝ ∞ F (Icc 0 (X xmax)) := hY_cd.comp hG_cd hG_maps
  have hF_eq : ∀ x ∈ Icc 0 xmax, F (X x) = Y x := fun x hx ↦ by
    simp only [F, Function.comp_apply, hGX x hx]
  have himg_graph : (fun x ↦ (X x, Y x)) '' Icc 0 xmax = graphOn F (X xmax) := by
    ext ⟨u, v⟩
    simp only [mem_image, mem_graphOn_iff]
    constructor
    · rintro ⟨x, hx, hEq⟩
      have hu : X x = u := congrArg Prod.fst hEq
      have hv : Y x = v := congrArg Prod.snd hEq
      refine ⟨hu ▸ (hX_img ▸ mem_image_of_mem X hx), ?_⟩
      rw [← hv, ← hu, hF_eq x hx]
    · rintro ⟨hu, hv⟩
      refine ⟨G u, hG_maps hu, ?_⟩
      ext
      · exact hXG u hu
      · simpa [F] using hv.symm
  exact ⟨hXmax_pos, G, F, hG_cd, hF_cd, hG_maps, hGX, hXG, hF_eq, himg_graph⟩

/-- **Assertion 3** (Section 2.2, ``): For `Φ` in normal form of order `N + 100`
(`N ≥ 100`) on `U` with `lam > 0`, there exists `K₁_min ≥ 1` (determined by `Φ`) such that for any
`K₁ ≥ K₁_min`, there exists `δ₃ > 0` (depending on `Φ` and `K₁`) such that whenever `f` satisfies
`SatisfiesCurveBounds N 1 (fun _ ↦ K₁) xmax f` with `0 < xmax ≤ δ₃`, the image
`Φ '' graphOn f xmax` is `graphOn F Xmax` for a smooth function `F` on `[0, Xmax]` satisfying
`SatisfiesCurveBounds N 1 (fun _ ↦ K₁) Xmax F`, with `|Xmax - (xmax + xmax ^ 2)| ≤ C_x * xmax ^ 3`
and `Xmax = (Φ (xmax, f xmax)).1`. -/
theorem assertion3 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsNormalForm Φ U lam (N + 100)) :
    ∃ (K₁_min C_x : ℝ), 1 ≤ K₁_min ∧ 1 ≤ C_x ∧
      ∀ K₁ ≥ K₁_min, ∃ δ₃ > 0,
        Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ₃) ⊆ U ∧
        ∀ {xmax : ℝ} {f : ℝ → ℝ}, 0 < xmax → xmax ≤ δ₃ →
          SatisfiesCurveBounds N 1 (fun _ ↦ K₁) xmax f →
          let X := fun t ↦ (Φ (t, f t)).1
          let Y := fun t ↦ (Φ (t, f t)).2
          0 < X xmax ∧
          |X xmax - (xmax + xmax ^ 2)| ≤ C_x * xmax ^ 3 ∧
          ∃ (G F : ℝ → ℝ),
            ContDiffOn ℝ ∞ G (Icc 0 (X xmax)) ∧
            MapsTo G (Icc 0 (X xmax)) (Icc 0 xmax) ∧
            (∀ x ∈ Icc 0 xmax, G (X x) = x) ∧
            (∀ u ∈ Icc 0 (X xmax), X (G u) = u) ∧
            (∀ x ∈ Icc 0 xmax, F (X x) = Y x) ∧
            Φ '' graphOn f xmax = graphOn F (X xmax) ∧
            SatisfiesCurveBounds N 1 (fun _ ↦ K₁) (X xmax) F ∧
            (∀ x ∈ Icc 0 xmax,
              1 ≤ derivWithin X (Icc 0 xmax) x ∧ x ≤ X x ∧ X x ≤ 2 * x) := by
  have hU : IsOpen U := by rw [isNormalForm_def] at hΦ; exact hΦ.1
  have hlam : 0 < lam := by rw [isNormalForm_def] at hΦ; exact hΦ.2.2.1
  obtain ⟨r₀, M, θA, θB, θC, θD, θE, hr₀, hM1, hsub, hA, hB, hC, hD, hE, hEq, hBnd, _⟩ :=
    exists_normalForm_lipschitz_bounds hΦ
  obtain ⟨BC, hBC1, hBC⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hC 1
  obtain ⟨BD, hBD1, hBD⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hD 1
  obtain ⟨BE, hBE1, hBE⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hE 1
  obtain ⟨δ₁, C₁, hδ₁, hC₁, _, hA1⟩ := assertion1 hN hΦ
  let B : ℝ := max M (max BC (max BD BE))
  have hB1 : 1 ≤ B := le_trans hM1 (le_max_left _ _)
  have hMB : M ≤ B := le_max_left _ _
  have hBCB : BC ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBDB : BD ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hBEB : BE ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  let Cy : ℝ := lam + 20 * B + ((N : ℝ) + 100) * B + 10
  have hCy_pos : 0 < Cy := by positivity
  let K₁_min : ℝ := max 1 (2 * Cy / lam)
  refine ⟨K₁_min, C₁, le_max_left _ _, hC₁, fun K₁ hK₁ ↦ ?_⟩
  have hK₁_1 : 1 ≤ K₁ := (le_max_left _ _).trans hK₁
  have hK₁_lam : Cy / K₁ ≤ lam / 2 := by
    have h1 : 2 * Cy / lam ≤ K₁ := (le_max_right _ _).trans hK₁
    rw [div_le_iff₀ (by linarith : 0 < K₁)]
    have h2 : 2 * Cy ≤ K₁ * lam := (div_le_iff₀ hlam).mp h1
    linarith
  obtain ⟨δ₂, C₂, hδ₂, _, hball₂, hA2⟩ := assertion2 hN hΦ K₁ hK₁_1
  let δ₃ : ℝ := min (min δ₁ δ₂)
    (min (min (r₀ / 20) (1 / 100)) (min (lam / (10 * B)) (1 / (10 * (lam + K₁ + C₁ + B)))))
  have hδ₃_pos : 0 < δ₃ := by
    refine lt_min (lt_min hδ₁ hδ₂)
      (lt_min (lt_min (by linarith) (by norm_num))
        (lt_min (div_pos hlam (by positivity)) (div_pos one_pos (by positivity))))
  have hδ₃_1 : δ₃ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₃_2 : δ₃ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃_r : 20 * δ₃ ≤ r₀ := by
    have : δ₃ ≤ r₀ / 20 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith
  have hδ₃_small : δ₃ ≤ 1 / 100 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ₃_lam : 2 * B * δ₃ ≤ lam / 2 := by
    have h1 : δ₃ ≤ lam / (10 * B) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 : 10 * B * δ₃ ≤ lam := by
      calc 10 * B * δ₃ ≤ 10 * B * (lam / (10 * B)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = lam := by field_simp [show (10 * B : ℝ) ≠ 0 by positivity]
    have hBδ_nn : 0 ≤ B * δ₃ := by positivity
    linarith
  have hδ₃_K : (lam + K₁ + C₁ + B) * δ₃ ≤ 1 / 10 := by
    have h1 : δ₃ ≤ 1 / (10 * (lam + K₁ + C₁ + B)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 : 10 * (lam + K₁ + C₁ + B) * δ₃ ≤ 1 := by
      calc 10 * (lam + K₁ + C₁ + B) * δ₃
          ≤ 10 * (lam + K₁ + C₁ + B) * (1 / (10 * (lam + K₁ + C₁ + B))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := by field_simp [show (10 * (lam + K₁ + C₁ + B) : ℝ) ≠ 0 by positivity]
    linarith
  refine ⟨δ₃, hδ₃_pos, (Metric.closedBall_subset_closedBall hδ₃_r).trans hsub, ?_⟩
  intro xmax f hxmax_pos hxmax_le hf
  dsimp only
  set X : ℝ → ℝ := fun t ↦ (Φ (t, f t)).1
  set Y : ℝ → ℝ := fun t ↦ (Φ (t, f t)).2
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax_pos
  have hxmax_10δ1 : xmax ≤ 10 * δ₁ := by linarith
  have hxmax_10δ2 : xmax ≤ 10 * δ₂ := by linarith
  have hγ_ball : ∀ t ∈ Icc 0 xmax, (t, f t) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    intro t ht
    rw [Metric.mem_closedBall, show dist (t, f t) (0, 0) = ‖(t, f t)‖ from dist_zero_right (t, f t),
      Prod.norm_def, max_le_iff]
    have ht_lt1 : t < 1 := by linarith [ht.2.trans hxmax_le]
    have htN : t ^ N ≤ t :=
      (pow_le_pow_of_le_one ht.1 ht_lt1.le (by omega : 1 ≤ N)).trans_eq (pow_one t)
    constructor
    · rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]
    · rw [Real.norm_eq_abs]; linarith [hf.2.1 t ht, ht.2]
  have hγ_U : ∀ t ∈ Icc 0 xmax, (t, f t) ∈ U := fun t ht ↦ hsub (hγ_ball t ht)
  have hγ_cd : ContDiffOn ℝ ∞ (fun t ↦ (t, f t)) (Icc 0 xmax) := contDiffOn_id.prodMk hf.1
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U := hΦ.contDiffOn
  have hX_cd : ContDiffOn ℝ ∞ X (Icc 0 xmax) :=
    contDiff_fst.comp_contDiffOn (hΦ_cd.comp hγ_cd hγ_U)
  have hY_cd : ContDiffOn ℝ ∞ Y (Icc 0 xmax) :=
    contDiff_snd.comp_contDiffOn (hΦ_cd.comp hγ_cd hγ_U)
  have hf0 : f 0 = 0 := by
    have h0 := hf.2.1 0 ⟨le_rfl, hxmax_pos.le⟩
    rw [zero_pow (by omega : N ≠ 0)] at h0
    exact abs_nonpos_iff.mp h0
  have hX0 : X 0 = 0 := by
    have h := hΦ.map_zero (by omega : 1 ≤ N + 100)
    simp only [X, hf0, h]
  have hdX_ge1 : ∀ x ∈ Icc 0 xmax, 1 ≤ derivWithin X (Icc 0 xmax) x := fun x hx ↦
    (hA2 hxmax_pos hxmax_10δ2 hf x hx).2.2
  obtain ⟨hXmax_pos, G, F, hG_cd, hF_cd, hG_maps, hGX, hXG, hF_eq, himg⟩ :=
    exists_smooth_graph_image hxmax_pos hX_cd hY_cd hX0 hdX_ge1
  have hX_err_max : |X xmax - (xmax + xmax ^ 2)| ≤ C₁ * xmax ^ 3 :=
    (hA1 ⟨hxmax_pos.le, hxmax_10δ1⟩ (hf.2.1 xmax ⟨hxmax_pos.le, le_rfl⟩)).2.2.1
  have hΦ_graph : Φ '' graphOn f xmax = graphOn F (X xmax) := by
    rw [← himg]
    ext p
    simp only [mem_image, mem_graphOn_iff]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      dsimp only at hx hy
      exact ⟨x, hx, by rw [hy]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩
  have hX_bounds : ∀ x ∈ Icc 0 xmax,
      1 ≤ derivWithin X (Icc 0 xmax) x ∧ x ≤ X x ∧ X x ≤ 2 * x := by
    intro x hx
    have h1 := hA1 ⟨hx.1, hx.2.trans hxmax_10δ1⟩ (hf.2.1 x hx)
    refine ⟨hdX_ge1 x hx, h1.2.1, ?_⟩
    have herr := (abs_sub_le_iff.mp h1.2.2.1).1
    have hx_le : x ≤ δ₃ := hx.2.trans hxmax_le
    have hx1 : x ≤ 1 / 100 := hx_le.trans hδ₃_small
    have hC1x : C₁ * x ≤ 1 / 10 := by
      have : C₁ * x ≤ (lam + K₁ + C₁ + B) * x := mul_le_mul_of_nonneg_right (by linarith) hx.1
      exact this.trans ((mul_le_mul_of_nonneg_left hx_le (by positivity)).trans hδ₃_K)
    have hC1x3 : C₁ * x ^ 3 ≤ x / 10 := by
      have hx2 : x ^ 2 ≤ x :=
        (pow_le_pow_of_le_one hx.1 (by linarith) (by omega : 1 ≤ 2)).trans_eq (pow_one x)
      calc C₁ * x ^ 3 = (C₁ * x) * x ^ 2 := by ring
        _ ≤ (1 / 10) * x := mul_le_mul hC1x hx2 (sq_nonneg x) (by norm_num)
        _ = x / 10 := by ring
    have hx2 : x ^ 2 ≤ x / 2 := by
      calc x ^ 2 = x * x := by ring
        _ ≤ (1 / 100) * x := mul_le_mul_of_nonneg_right hx1 hx.1
        _ ≤ x / 2 := by linarith [hx.1]
    linarith
  have hF_val : ∀ u ∈ Icc 0 (X xmax), |F u| ≤ u ^ N := by
    intro u hu
    set x := G u
    have hx : x ∈ Icc 0 xmax := hG_maps hu
    have hXx : X x = u := hXG u hu
    rw [← hXx, hF_eq x hx]
    exact (hA1 ⟨hx.1, hx.2.trans hxmax_10δ1⟩ (hf.2.1 x hx)).2.2.2
  have hF_der : ∀ u ∈ Icc 0 (X xmax),
      |derivWithin F (Icc 0 (X xmax)) u| ≤ K₁ * u ^ (N - 1) := by
    intro u hu
    set x := G u
    have hx : x ∈ Icc 0 xmax := hG_maps hu
    have hx0 : 0 ≤ x := hx.1
    have hx_le : x ≤ δ₃ := hx.2.trans hxmax_le
    have hx1 : x ≤ 1 / 100 := hx_le.trans hδ₃_small
    have hx_lt1 : x < 1 := by linarith
    have hXx : X x = u := hXG u hu
    have hmapsX : MapsTo X (Icc 0 xmax) (Icc 0 (X xmax)) := fun t ht ↦ by
      have hb := hX_bounds t ht
      have hmono : X t ≤ X xmax := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact le_rfl
        · have hsub' : Icc t xmax ⊆ Icc 0 xmax := Icc_subset_Icc ht.1 le_rfl
          have hcont' := hX_cd.continuousOn.mono hsub'
          have hdiff' : ∀ s ∈ Ioo t xmax, HasDerivAt X (derivWithin X (Icc 0 xmax) s) s :=
            fun s hs ↦
              ((hX_cd.differentiableOn (by simp)) s
                (Ioo_subset_Icc_self.trans hsub' hs)).hasDerivWithinAt.hasDerivAt
                (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2)
          obtain ⟨c, hc, hmv⟩ :=
            exists_hasDerivAt_eq_slope X (derivWithin X (Icc 0 xmax)) hlt hcont' hdiff'
          have hge := hdX_ge1 c (Ioo_subset_Icc_self.trans hsub' hc)
          have hpos := sub_pos.mpr hlt
          have := mul_le_mul_of_nonneg_right (hmv ▸ hge) hpos.le
          rw [div_mul_cancel₀ _ hpos.ne'] at this
          linarith
      exact ⟨ht.1.trans hb.2.1, hmono⟩
    have hchain : derivWithin F (Icc 0 (X xmax)) u * derivWithin X (Icc 0 xmax) x =
        derivWithin Y (Icc 0 xmax) x := by
      have hF_hd :
          HasDerivWithinAt F (derivWithin F (Icc 0 (X xmax)) u) (Icc 0 (X xmax)) (X x) := by
        rw [hXx]
        exact ((hF_cd.differentiableOn (by simp)) u hu).hasDerivWithinAt
      have hX_hd : HasDerivWithinAt X (derivWithin X (Icc 0 xmax) x) (Icc 0 xmax) x :=
        ((hX_cd.differentiableOn (by simp)) x hx).hasDerivWithinAt
      have hcomp := hF_hd.comp x hX_hd hmapsX
      have heqY : EqOn Y (F ∘ X) (Icc 0 xmax) := fun t ht ↦ (hF_eq t ht).symm
      rw [← (hcomp.congr heqY (heqY hx)).derivWithin (huniq x hx)]
    have hY_congr : EqOn Y
        (fun t ↦ -f t * (1 - lam * t + f t * θC (t, f t) + t ^ 2 * θD (t, f t)) +
          t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) :=
      fun t ht ↦ (hEq (t, f t) (hγ_U t ht)).2
    set Q : ℝ → ℝ := fun t ↦ 1 - lam * t + f t * θC (t, f t) + t ^ 2 * θD (t, f t)
    have hf_diff : HasDerivWithinAt f (derivWithin f (Icc 0 xmax) x) (Icc 0 xmax) x :=
      ((hf.1.differentiableOn (by simp)) x hx).hasDerivWithinAt
    have hγ_diff : HasDerivWithinAt (fun t ↦ (t, f t)) (1, derivWithin f (Icc 0 xmax) x)
        (Icc 0 xmax) x :=
      (hasDerivWithinAt_id x (Icc 0 xmax)).prodMk hf_diff
    have hC_comp : HasDerivWithinAt (fun t ↦ θC (t, f t))
        (fderiv ℝ θC (x, f x) (1, derivWithin f (Icc 0 xmax) x)) (Icc 0 xmax) x :=
      (((hC.contDiffAt (hU.mem_nhds (hγ_U x hx))).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivWithinAt x hγ_diff
    have hD_comp : HasDerivWithinAt (fun t ↦ θD (t, f t))
        (fderiv ℝ θD (x, f x) (1, derivWithin f (Icc 0 xmax) x)) (Icc 0 xmax) x :=
      (((hD.contDiffAt (hU.mem_nhds (hγ_U x hx))).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivWithinAt x hγ_diff
    have hE_comp : HasDerivWithinAt (fun t ↦ θE (t, f t))
        (fderiv ℝ θE (x, f x) (1, derivWithin f (Icc 0 xmax) x)) (Icc 0 xmax) x :=
      (((hE.contDiffAt (hU.mem_nhds (hγ_U x hx))).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivWithinAt x hγ_diff
    set dQ : ℝ := -lam +
      (derivWithin f (Icc 0 xmax) x * θC (x, f x) +
        f x * fderiv ℝ θC (x, f x) (1, derivWithin f (Icc 0 xmax) x)) +
      (2 * x * θD (x, f x) + x ^ 2 * fderiv ℝ θD (x, f x) (1, derivWithin f (Icc 0 xmax) x))
    have hQ_hd : HasDerivWithinAt Q dQ (Icc 0 xmax) x := by
      have h1 : HasDerivWithinAt (fun t : ℝ ↦ 1 - lam * t) (-lam) (Icc 0 xmax) x := by
        have hlin : HasDerivWithinAt (fun t : ℝ ↦ lam * t) lam (Icc 0 xmax) x := by
          simpa using (hasDerivWithinAt_id x (Icc 0 xmax)).const_mul lam
        exact hlin.const_sub 1
      have h2 := hf_diff.mul hC_comp
      have h3 : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 * θD (t, f t))
          (2 * x * θD (x, f x) + x ^ 2 * fderiv ℝ θD (x, f x) (1, derivWithin f (Icc 0 xmax) x))
          (Icc 0 xmax) x := by
        have hp : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Icc 0 xmax) x := by
          simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Icc 0 xmax)
        exact hp.mul hD_comp
      exact (h1.add h2).add h3
    set dE : ℝ := ((N + 100 : ℕ) : ℝ) * x ^ (N + 99) * θE (x, f x) +
      x ^ (N + 100) * fderiv ℝ θE (x, f x) (1, derivWithin f (Icc 0 xmax) x)
    have hE_term_hd : HasDerivWithinAt (fun t : ℝ ↦ t ^ (N + 100) * θE (t, f t)) dE
        (Icc 0 xmax) x := by
      have hp : HasDerivWithinAt (fun t : ℝ ↦ t ^ (N + 100))
          (((N + 100 : ℕ) : ℝ) * x ^ (N + 99)) (Icc 0 xmax) x := by
        simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (N + 100) x).hasDerivWithinAt
          (s := Icc 0 xmax)
      exact hp.mul hE_comp
    have hdY_hd : HasDerivWithinAt
        (fun t ↦ -f t * Q t + t ^ (N + 100) * θE (t, f t))
        ((-derivWithin f (Icc 0 xmax) x * Q x + -f x * dQ) + dE) (Icc 0 xmax) x :=
      (hf_diff.neg.mul hQ_hd).add hE_term_hd
    have hdY_eq : derivWithin Y (Icc 0 xmax) x =
        (-derivWithin f (Icc 0 xmax) x * Q x + -f x * dQ) + dE := by
      rw [derivWithin_congr hY_congr (hY_congr hx)]
      exact hdY_hd.derivWithin (huniq x hx)
    have hf_val : |f x| ≤ x ^ N := hf.2.1 x hx
    have hf_der : |derivWithin f (Icc 0 xmax) x| ≤ K₁ * x ^ (N - 1) := by
      simpa [iteratedDerivWithin_one] using hf.2.2 1 le_rfl le_rfl x hx
    have hK1x : K₁ * x ≤ 1 / 10 := by
      have : K₁ * x ≤ (lam + K₁ + C₁ + B) * x := mul_le_mul_of_nonneg_right (by linarith) hx0
      exact this.trans ((mul_le_mul_of_nonneg_left hx_le (by positivity)).trans hδ₃_K)
    have hlam_x : lam * x ≤ 1 / 10 := by
      have : lam * x ≤ (lam + K₁ + C₁ + B) * x := mul_le_mul_of_nonneg_right (by linarith) hx0
      exact this.trans ((mul_le_mul_of_nonneg_left hx_le (by positivity)).trans hδ₃_K)
    have hBx : B * x ≤ 1 / 10 := by
      have : B * x ≤ (lam + K₁ + C₁ + B) * x := mul_le_mul_of_nonneg_right (by linarith) hx0
      exact this.trans ((mul_le_mul_of_nonneg_left hx_le (by positivity)).trans hδ₃_K)
    have hf_der_le1 : |derivWithin f (Icc 0 xmax) x| ≤ 1 := by
      have hxNm1 : x ^ (N - 1) ≤ x :=
        (pow_le_pow_of_le_one hx0 hx_lt1.le (by omega : 1 ≤ N - 1)).trans_eq (pow_one x)
      calc |derivWithin f (Icc 0 xmax) x| ≤ K₁ * x ^ (N - 1) := hf_der
        _ ≤ K₁ * x := mul_le_mul_of_nonneg_left hxNm1 (by linarith)
        _ ≤ 1 := by linarith
    have hvec_norm : ‖((1 : ℝ), derivWithin f (Icc 0 xmax) x)‖ ≤ 1 := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨by norm_num, hf_der_le1⟩
    obtain ⟨_, _, hC_bnd, hD_bnd, hE_bnd⟩ := hBnd (x, f x) (hγ_ball x hx)
    have hfdC : |fderiv ℝ θC (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B := by
      have hop := (fderiv ℝ θC (x, f x)).le_opNorm (1, derivWithin f (Icc 0 xmax) x)
      rw [Real.norm_eq_abs] at hop
      have h1 : ‖fderiv ℝ θC (x, f x)‖ ≤ BC := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hBC 1 le_rfl (x, f x) (hγ_ball x hx)
      exact hop.trans
        ((mul_le_mul (h1.trans hBCB) hvec_norm (norm_nonneg _) (by linarith)).trans_eq (mul_one B))
    have hfdD : |fderiv ℝ θD (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B := by
      have hop := (fderiv ℝ θD (x, f x)).le_opNorm (1, derivWithin f (Icc 0 xmax) x)
      rw [Real.norm_eq_abs] at hop
      have h1 : ‖fderiv ℝ θD (x, f x)‖ ≤ BD := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hBD 1 le_rfl (x, f x) (hγ_ball x hx)
      exact hop.trans
        ((mul_le_mul (h1.trans hBDB) hvec_norm (norm_nonneg _) (by linarith)).trans_eq (mul_one B))
    have hfdE : |fderiv ℝ θE (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B := by
      have hop := (fderiv ℝ θE (x, f x)).le_opNorm (1, derivWithin f (Icc 0 xmax) x)
      rw [Real.norm_eq_abs] at hop
      have h1 : ‖fderiv ℝ θE (x, f x)‖ ≤ BE := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hBE 1 le_rfl (x, f x) (hγ_ball x hx)
      exact hop.trans
        ((mul_le_mul (h1.trans hBEB) hvec_norm (norm_nonneg _) (by linarith)).trans_eq (mul_one B))
    have hQx_le : |Q x| ≤ 1 - lam * x + 2 * B * x ^ 2 := by
      have hxN2 : x ^ N ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
      have h1 : |f x * θC (x, f x)| ≤ B * x ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul (hf_val.trans hxN2) (hC_bnd.trans hMB)
          (abs_nonneg _) (sq_nonneg x)).trans_eq (mul_comm _ _)
      have h2 : |x ^ 2 * θD (x, f x)| ≤ B * x ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
        exact (mul_le_mul_of_nonneg_left (hD_bnd.trans hMB) (sq_nonneg x)).trans_eq (mul_comm _ _)
      have hBx2 : B * x ^ 2 ≤ 1 / 10 := by
        calc B * x ^ 2 = (B * x) * x := by ring
          _ ≤ (1 / 10) * 1 := mul_le_mul hBx hx_lt1.le hx0 (by norm_num)
          _ = 1 / 10 := mul_one _
      have hQ_nn : 0 ≤ Q x := by dsimp only [Q]; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
      rw [abs_of_nonneg hQ_nn]
      dsimp only [Q]
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
    have hdQ_le : |dQ| ≤ lam + 5 * B := by
      have h1 : |derivWithin f (Icc 0 xmax) x * θC (x, f x)| ≤ B := by
        rw [abs_mul]
        exact (mul_le_mul hf_der_le1 (hC_bnd.trans hMB) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul B)
      have h2 : |f x * fderiv ℝ θC (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B := by
        rw [abs_mul]
        have hf1 : |f x| ≤ 1 := hf_val.trans (pow_le_one₀ hx0 hx_lt1.le)
        exact (mul_le_mul hf1 hfdC (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
      have h3 : |2 * x * θD (x, f x)| ≤ 2 * B := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hx0]
        have : 2 * x ≤ 2 := by linarith
        exact mul_le_mul this (hD_bnd.trans hMB) (abs_nonneg _) (by norm_num)
      have h4 : |x ^ 2 * fderiv ℝ θD (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤ B := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
        exact (mul_le_mul (pow_le_one₀ hx0 hx_lt1.le) hfdD (abs_nonneg _) zero_le_one).trans_eq
          (one_mul B)
      have htri : |dQ| ≤ |-lam| +
          (|derivWithin f (Icc 0 xmax) x * θC (x, f x)| +
            |f x * fderiv ℝ θC (x, f x) (1, derivWithin f (Icc 0 xmax) x)|) +
          (|2 * x * θD (x, f x)| +
            |x ^ 2 * fderiv ℝ θD (x, f x) (1, derivWithin f (Icc 0 xmax) x)|) := by
        dsimp only [dQ]
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add le_rfl (abs_add_le _ _))) (abs_add_le _ _))
      rw [abs_neg, abs_of_pos hlam] at htri
      linarith
    have hdE_le : |dE| ≤ (((N : ℝ) + 100) * B + B) * x ^ N := by
      have hx99 : x ^ (N + 99) ≤ x ^ N := by
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hx0 N) (pow_le_one₀ hx0 hx_lt1.le)
      have hx100 : x ^ (N + 100) ≤ x ^ N := by
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hx0 N) (pow_le_one₀ hx0 hx_lt1.le)
      have h1 : |((N + 100 : ℕ) : ℝ) * x ^ (N + 99) * θE (x, f x)| ≤
          ((N : ℝ) + 100) * B * x ^ N := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg hx0 _)]
        have hNcast : ((N + 100 : ℕ) : ℝ) = (N : ℝ) + 100 := by push_cast; ring
        rw [hNcast]
        calc ((N : ℝ) + 100) * x ^ (N + 99) * |θE (x, f x)|
            ≤ ((N : ℝ) + 100) * x ^ N * B := by
              refine mul_le_mul ?_ (hE_bnd.trans hMB) (abs_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left hx99 (by positivity)
          _ = ((N : ℝ) + 100) * B * x ^ N := by ring
      have h2 : |x ^ (N + 100) * fderiv ℝ θE (x, f x) (1, derivWithin f (Icc 0 xmax) x)| ≤
          B * x ^ N := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
        calc x ^ (N + 100) * |fderiv ℝ θE (x, f x) (1, derivWithin f (Icc 0 xmax) x)|
            ≤ x ^ N * B := mul_le_mul hx100 hfdE (abs_nonneg _) (pow_nonneg hx0 N)
          _ = B * x ^ N := mul_comm _ _
      dsimp only [dE]
      calc |((N + 100 : ℕ) : ℝ) * x ^ (N + 99) * θE (x, f x) +
              x ^ (N + 100) * fderiv ℝ θE (x, f x) (1, derivWithin f (Icc 0 xmax) x)|
          ≤ |((N + 100 : ℕ) : ℝ) * x ^ (N + 99) * θE (x, f x)| +
            |x ^ (N + 100) * fderiv ℝ θE (x, f x) (1, derivWithin f (Icc 0 xmax) x)| :=
            abs_add_le _ _
        _ ≤ ((N : ℝ) + 100) * B * x ^ N + B * x ^ N := add_le_add h1 h2
        _ = (((N : ℝ) + 100) * B + B) * x ^ N := by ring
    have hdY_le : |derivWithin Y (Icc 0 xmax) x| ≤ K₁ * x ^ (N - 1) := by
      rw [hdY_eq]
      have htri : |(-derivWithin f (Icc 0 xmax) x * Q x + -f x * dQ) + dE| ≤
          |derivWithin f (Icc 0 xmax) x| * |Q x| + |f x| * |dQ| + |dE| := by
        have hstep : |(-derivWithin f (Icc 0 xmax) x * Q x + -f x * dQ) + dE| ≤
            |-derivWithin f (Icc 0 xmax) x * Q x| + |-f x * dQ| + |dE| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        simpa only [abs_mul, abs_neg] using hstep
      have hxN_split : x ^ N = x ^ (N - 1) * x := by
        rw [← pow_succ, show N - 1 + 1 = N by omega]
      have hmain : |derivWithin f (Icc 0 xmax) x| * |Q x| + |f x| * |dQ| + |dE| ≤
          K₁ * x ^ (N - 1) * (1 - (lam - Cy / K₁ - 2 * B * x) * x) := by
        have ht1 : |derivWithin f (Icc 0 xmax) x| * |Q x| ≤
            K₁ * x ^ (N - 1) * (1 - lam * x + 2 * B * x ^ 2) :=
          mul_le_mul hf_der hQx_le (abs_nonneg _) (by positivity)
        have ht2 : |f x| * |dQ| ≤ (lam + 5 * B) * x ^ N := by
          calc |f x| * |dQ| ≤ x ^ N * (lam + 5 * B) :=
                mul_le_mul hf_val hdQ_le (abs_nonneg _) (pow_nonneg hx0 N)
            _ = (lam + 5 * B) * x ^ N := mul_comm _ _
        have hCy_sum : (lam + 5 * B) + (((N : ℝ) + 100) * B + B) ≤ Cy := by
          dsimp only [Cy]; linarith
        have hsum_err : |f x| * |dQ| + |dE| ≤ Cy * x ^ N := by
          calc |f x| * |dQ| + |dE|
              ≤ (lam + 5 * B) * x ^ N + (((N : ℝ) + 100) * B + B) * x ^ N :=
                add_le_add ht2 hdE_le
            _ = ((lam + 5 * B) + (((N : ℝ) + 100) * B + B)) * x ^ N := by ring
            _ ≤ Cy * x ^ N := mul_le_mul_of_nonneg_right hCy_sum (pow_nonneg hx0 N)
        have hK1_ne : K₁ ≠ 0 := by linarith
        calc |derivWithin f (Icc 0 xmax) x| * |Q x| + |f x| * |dQ| + |dE|
            ≤ K₁ * x ^ (N - 1) * (1 - lam * x + 2 * B * x ^ 2) + Cy * x ^ N := by linarith
          _ = K₁ * x ^ (N - 1) * (1 - (lam - Cy / K₁ - 2 * B * x) * x) := by
              rw [hxN_split]; field_simp [hK1_ne]; ring
      have h2Bx : 2 * B * x ≤ lam / 2 :=
        (mul_le_mul_of_nonneg_left hx_le (by positivity)).trans hδ₃_lam
      have hfac_le1 : 1 - (lam - Cy / K₁ - 2 * B * x) * x ≤ 1 := by
        have hnn : 0 ≤ (lam - Cy / K₁ - 2 * B * x) * x := mul_nonneg (by linarith) hx0
        linarith
      exact htri.trans (hmain.trans ((mul_le_mul_of_nonneg_left hfac_le1 (by positivity)).trans_eq
        (mul_one _)))
    have hX_ge := (hX_bounds x hx).2.1
    have hdX_ge := (hX_bounds x hx).1
    have hmul_le : |derivWithin F (Icc 0 (X xmax)) u| ≤ |derivWithin Y (Icc 0 xmax) x| := by
      rw [← hchain, abs_mul, abs_of_pos (by linarith : 0 < derivWithin X (Icc 0 xmax) x)]
      exact le_mul_of_one_le_right (abs_nonneg _) hdX_ge
    calc |derivWithin F (Icc 0 (X xmax)) u|
        ≤ |derivWithin Y (Icc 0 xmax) x| := hmul_le
      _ ≤ K₁ * x ^ (N - 1) := hdY_le
      _ ≤ K₁ * u ^ (N - 1) := by
          rw [← hXx]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hX_ge (N - 1)) (by linarith)
  refine ⟨hXmax_pos, hX_err_max, G, F, hG_cd, hG_maps, hGX, hXG, hF_eq, hΦ_graph,
    ⟨hF_cd, hF_val, fun m hm1 hm1' u hu ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq
      simpa [iteratedDerivWithin_one] using hF_der u hu⟩, hX_bounds⟩

end Papers.arxiv_2108_04887

end
