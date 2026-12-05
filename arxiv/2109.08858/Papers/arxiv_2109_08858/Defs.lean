module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FrankWolfe.LineSearch

/-!
# Preliminaries, Assumptions, Oracles, and Smoothness/Zeroth-Order Bridges

Formalizes Section 3 (`Preliminaries`) and the foundational deterministic and component-average
smoothness/zeroth-order lemmas of Appendix D (`Lemma 16` / `` and `Lemma 17` /
``) from Xiyuan Wei, Bin Gu, and Heng Huang, *"An Accelerated Variance-Reduced
Conditional Gradient Sliding Algorithm for First-order and Zeroth-order Optimization"*
(`arXiv:2109.08858v1`), built on canonical shared carriers:
* Euclidean space $\mathbb{R}^d$: `EuclideanSpace ℝ (Fin d)`
* Smoothness: `TauCeti.HasLipschitzGrad`
* Convexity and strong convexity: `ConvexOn`, `StrongConvexOn`
* Finite-sum objectives and gradients: `TauCeti.finiteSumObj`, `TauCeti.finiteSumGrad`
* Linear optimization oracle: `Optimization.IsLinearMinOracle`
* Coordinate-wise central-difference gradient estimator: `NumericalAnalysis.centralDiffGrad`

## Main declarations

* `Papers.arxiv_2109_08858.hasLipschitzGrad_iff_continuous_and_abs_sub_le`,
  `Papers.arxiv_2109_08858.convexOn_univ_iff_tangent_le`,
  `Papers.arxiv_2109_08858.strongConvexOn_univ_iff_sub_norm_sq_convex`,
  `Papers.arxiv_2109_08858.strongConvexOn_univ_iff_tangent_le`,
  `Papers.arxiv_2109_08858.strongConvexOn_zero_iff_convexOn`:
  exact characterizations matching `Definition 1` (``) and its `0`-strong convexity
  note.
* `Papers.arxiv_2109_08858.IsConvexSmoothFiniteSum`,
  `Papers.arxiv_2109_08858.IsStronglyConvexSmoothFiniteSum`,
  `Papers.arxiv_2109_08858.HasBoundedDiam`:
  standing finite-sum and compact convex domain assumptions (`A 2`–`A 4`, ``,
  ``, ``).
* `Papers.arxiv_2109_08858.gradQueryOracle`, `Papers.arxiv_2109_08858.funcQueryOracle`,
  `Papers.arxiv_2109_08858.IsLinearMaxOracle`:
  first-order, zeroth-order, and linear optimization oracles (`Section 3.2`).
* `Papers.arxiv_2109_08858.centralDiffGrad_eq_basis_sum`,
  `Papers.arxiv_2109_08858.centralDiffGrad_finiteSumObj`:
  coordinate-wise gradient estimator (`\eqref{coord_estimator}`) on `EuclideanSpace ℝ (Fin d)` and
  compatibility with `TauCeti.finiteSumObj`.
* `Papers.arxiv_2109_08858.linApprox`,
  `Papers.arxiv_2109_08858.norm_centralDiffGrad_sub_sq_le_quarter`,
  `Papers.arxiv_2109_08858.norm_centralDiffGrad_sub_sq_le`,
  `Papers.arxiv_2109_08858.avg_norm_grad_sub_sq_le`:
  linearization `l_f(z, x)` (`main.tex:710`), `Lemma 16` (``), and `Lemma 17`
  (``).

## Source correspondence

* `main.tex:210-221` (``): `hasLipschitzGrad_iff_continuous_and_abs_sub_le`,
  `convexOn_univ_iff_tangent_le`, `strongConvexOn_univ_iff_sub_norm_sq_convex`,
  `strongConvexOn_univ_iff_tangent_le`, `strongConvexOn_zero_iff_convexOn`.
* `main.tex:224-232` (``, ``, ``):
  `IsConvexSmoothFiniteSum`, `IsStronglyConvexSmoothFiniteSum`, `HasBoundedDiam`.
* `main.tex:236-257` (Oracles and `\eqref{coord_estimator}`):
  `gradQueryOracle`, `funcQueryOracle`, `IsLinearMaxOracle`, `centralDiffGrad_eq_basis_sum`,
  `centralDiffGrad_finiteSumObj`.
* `main.tex:707-714`: `linApprox`.
* `main.tex:1776-1782` (``): `norm_centralDiffGrad_sub_sq_le_quarter`,
  `norm_centralDiffGrad_sub_sq_le`, `norm_centralDiffGrad_sub_le_half`,
  `norm_centralDiffGrad_sub_le`.
* `main.tex:1784-1804` (``): `avg_norm_grad_sub_sq_le`.

## Formalization Notes

None in this module (standing component convexity from `main.tex:112` is included explicitly in
`IsConvexSmoothFiniteSum`, `IsStronglyConvexSmoothFiniteSum`, and `avg_norm_grad_sub_sq_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open Filter NumericalAnalysis Optimization Set TauCeti Topology
open scoped RealInnerProductSpace

/-! ### Section 3: Definition 1 characterizations on real inner product spaces -/

section SmoothConvexCharacterizations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a differentiable function `f : E → ℝ` with gradient `g : E → E` and `0 ≤ L`,
`TauCeti.HasLipschitzGrad L f g` is equivalent to continuity of `g` together with the two-sided
quadratic bound `|f y - f x - ⟪g x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2` for all `x, y : E`. -/
theorem hasLipschitzGrad_iff_continuous_and_abs_sub_le {L : ℝ} {f : E → ℝ} {g : E → E} :
    HasLipschitzGrad L f g ↔
      0 ≤ L ∧ Continuous g ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : E, |f y - f x - ⟪g x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  constructor
  · intro h
    exact ⟨h.nonneg, h.continuous_grad, h.hasFDerivAt, h.abs_sub_sub_inner_le⟩
  · rintro ⟨hL, _hcont, hdf, hquad⟩
    refine ⟨hL, hdf, fun x y ↦ ?_⟩
    have hpair : ∀ a b u : E,
        f b - f a - ⟪(1 / 2 : ℝ) • (g a + g b), b - a⟫ + ⟪g b - g a, u⟫ ≤
          L * ‖u‖ ^ 2 + L / 4 * ‖b - a‖ ^ 2 := by
      intro a b u
      set m : E := (1 / 2 : ℝ) • (a + b) + u
      have hm_a : m - a = u + (1 / 2 : ℝ) • (b - a) := by
        simp only [m]; module
      have hm_b : m - b = u - (1 / 2 : ℝ) • (b - a) := by
        simp only [m]; module
      have h1 : f m - f a - ⟪g a, m - a⟫ ≤ L / 2 * ‖m - a‖ ^ 2 :=
        (abs_le.1 (hquad a m)).2
      have h2 : -(L / 2 * ‖m - b‖ ^ 2) ≤ f m - f b - ⟪g b, m - b⟫ :=
        (abs_le.1 (hquad b m)).1
      have hdiff : f b - f a - ⟪g a, m - a⟫ + ⟪g b, m - b⟫ ≤
          L / 2 * (‖m - a‖ ^ 2 + ‖m - b‖ ^ 2) := by linarith
      have hinner : -⟪g a, m - a⟫ + ⟪g b, m - b⟫ =
          -⟪(1 / 2 : ℝ) • (g a + g b), b - a⟫ + ⟪g b - g a, u⟫ := by
        rw [hm_a, hm_b]
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right]
        ring
      have hnorm : ‖m - a‖ ^ 2 + ‖m - b‖ ^ 2 = 2 * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖b - a‖ ^ 2 := by
        have hp := parallelogram_law_with_norm ℝ u ((1 / 2 : ℝ) • (b - a))
        rw [hm_a, hm_b, hp, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      rw [hnorm] at hdiff
      linarith
    have hinner_bound : ∀ u : E, ⟪g y - g x, u⟫ ≤ L * ‖u‖ ^ 2 + L / 4 * ‖x - y‖ ^ 2 := by
      intro u
      have hxy := hpair x y u
      have hyx := hpair y x (-u)
      have hanti : ⟪(1 / 2 : ℝ) • (g y + g x), x - y⟫ =
          -⟪(1 / 2 : ℝ) • (g x + g y), y - x⟫ := by
        rw [add_comm (g y) (g x), ← inner_neg_right, neg_sub]
      have hneg : ⟪g x - g y, -u⟫ = ⟪g y - g x, u⟫ := by
        rw [inner_neg_right, ← inner_neg_left, neg_sub]
      rw [hanti, hneg, norm_neg, norm_sub_rev x y] at hyx
      have hn : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
      rw [hn] at hxy hyx
      linarith
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · simp only [zero_mul, zero_div, add_zero] at hinner_bound ⊢
      have h0 := hinner_bound (g y - g x)
      rw [real_inner_self_eq_norm_sq, norm_sub_rev (g y) (g x)] at h0
      nlinarith [norm_nonneg (g x - g y)]
    · have hu := hinner_bound (((2 * L)⁻¹) • (g y - g x))
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (by positivity : 0 ≤ 2 * L))] at hu
      have hsq : ‖g x - g y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
        rw [norm_sub_rev (g x) (g y)]
        have hL_ne : L ≠ 0 := hL_pos.ne'
        have h1 : (2 * L)⁻¹ * ‖g y - g x‖ ^ 2 - L * ((2 * L)⁻¹ * ‖g y - g x‖) ^ 2 =
            ‖g y - g x‖ ^ 2 / (4 * L) := by field_simp; ring
        have h2 : ‖g y - g x‖ ^ 2 / (4 * L) ≤ L / 4 * ‖x - y‖ ^ 2 := by linarith
        have h3 := (div_le_iff₀ (by positivity : 0 < 4 * L)).1 h2
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hL_pos.le (norm_nonneg _))).2

/-- For a differentiable function `f : E → ℝ` with gradient `g`, global convexity
`ConvexOn ℝ univ f` is equivalent to the first-order inequality `f x + ⟪g x, y - x⟫ ≤ f y` for all
`x, y : E`. -/
theorem convexOn_univ_iff_tangent_le {f : E → ℝ} {g : E → E}
    (hg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    ConvexOn ℝ univ f ↔ ∀ x y : E, f x + ⟪g x, y - x⟫ ≤ f y := by
  constructor
  · intro hf x y
    exact hf.add_inner_le_of_hasFDerivAt (hg x) y
  · intro htan
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z : E := a • x + b • y
    have hx := htan z x
    have hy := htan z y
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      calc a • (x - z) + b • (y - z)
          = a • x + b • y - (a + b) • z := by module
        _ = z - (1 : ℝ) • z := by rw [hab]
        _ = 0 := by simp
    have hinner : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
      calc a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫
          = ⟪g z, a • (x - z) + b • (y - z)⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        _ = 0 := by rw [hcomb, inner_zero_right]
    have hmul_x := mul_le_mul_of_nonneg_left hx ha
    have hmul_y := mul_le_mul_of_nonneg_left hy hb
    have hsum : (a + b) * f z + (a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫) ≤
        a * f x + b * f y := by linarith
    rw [hab, one_mul, hinner, add_zero] at hsum
    exact hsum

/-- Global `τ`-strong convexity `StrongConvexOn univ τ f` is equivalent to global convexity of
`x ↦ f x - τ / 2 * ‖x‖ ^ 2`. -/
theorem strongConvexOn_univ_iff_sub_norm_sq_convex {τ : ℝ} {f : E → ℝ} :
    StrongConvexOn univ τ f ↔ ConvexOn ℝ univ (fun x : E ↦ f x - τ / 2 * ‖x‖ ^ 2) :=
  strongConvexOn_iff_convex

/-- For a differentiable function `f : E → ℝ` with gradient `g`, `StrongConvexOn univ τ f` is
equivalent to the quadratic lower-bound inequality
`f x + ⟪g x, y - x⟫ + τ / 2 * ‖y - x‖ ^ 2 ≤ f y` for all `x, y : E`. -/
theorem strongConvexOn_univ_iff_tangent_le {τ : ℝ} {f : E → ℝ} {g : E → E}
    (hg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    StrongConvexOn univ τ f ↔ ∀ x y : E, f x + ⟪g x, y - x⟫ + τ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  constructor
  · intro hf x y
    exact hf.add_inner_add_half_le_of_hasFDerivAt (hg x) y
  · intro htan
    rw [strongConvexOn_iff_convex]
    have hpsi_deriv : ∀ x : E,
        HasFDerivAt (fun z : E ↦ f z - τ / 2 * ‖z‖ ^ 2) (innerSL ℝ (g x - τ • x)) x := by
      intro x
      have hsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ x) x :=
        hasLipschitzGrad_half_norm_sq.hasFDerivAt x
      have hscaled : HasFDerivAt (fun z : E ↦ τ * (‖z‖ ^ 2 / 2)) (τ • innerSL ℝ x) x :=
        hsq.const_mul τ
      have hfun : (fun z : E ↦ f z - τ / 2 * ‖z‖ ^ 2) =
          fun z : E ↦ f z - τ * (‖z‖ ^ 2 / 2) := by
        ext z; ring
      rw [hfun]
      refine ((hg x).sub hscaled).congr_fderiv ?_
      ext v
      simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
        real_inner_smul_left, smul_eq_mul]
    rw [convexOn_univ_iff_tangent_le hpsi_deriv]
    intro x y
    have hxy := htan x y
    have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hinner : ⟪g x - τ • x, y - x⟫ = ⟪g x, y - x⟫ - τ * ⟪x, y⟫ + τ * ‖x‖ ^ 2 := by
      rw [inner_sub_left, real_inner_smul_left, inner_sub_right x y x, real_inner_self_eq_norm_sq]
      ring
    rw [hnorm] at hxy
    rw [hinner]
    linarith

/-- Global `0`-strong convexity `StrongConvexOn univ 0 f` is equivalent to `ConvexOn ℝ univ f`. -/
theorem strongConvexOn_zero_iff_convexOn {f : E → ℝ} :
    StrongConvexOn univ 0 f ↔ ConvexOn ℝ univ f :=
  strongConvexOn_zero

end SmoothConvexCharacterizations

/-! ### Section 3.1: Standing Assumptions A 2, A 3, and A 4 -/

section Assumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex smooth finite-sum hypothesis: `0 < n`, `0 < L`, and each component `f i` is globally
convex and `L`-smooth with gradient `g i`, so their uniform average `finiteSumObj f` is convex and
`L`-smooth with gradient `finiteSumGrad g`. -/
structure IsConvexSmoothFiniteSum {n : ℕ} (L : ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) :
    Prop where
  /-- Number of finite-sum components is positive. -/
  n_pos : 0 < n
  /-- Smoothness constant is positive. -/
  L_pos : 0 < L
  /-- Component-wise global convexity. -/
  convex_comp : ∀ i : Fin n, ConvexOn ℝ univ (f i)
  /-- Component-wise `L`-smoothness. -/
  smooth_comp : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i)

/-- Under `IsConvexSmoothFiniteSum`, `finiteSumObj f` is globally convex. -/
theorem IsConvexSmoothFiniteSum.convexOn {n : ℕ} {L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (h : IsConvexSmoothFiniteSum L f g) : ConvexOn ℝ univ (finiteSumObj f) :=
  convexOn_finiteSumObj h.convex_comp

/-- Under `IsConvexSmoothFiniteSum`, `finiteSumObj f` has `L`-Lipschitz gradient
`finiteSumGrad g`. -/
theorem IsConvexSmoothFiniteSum.hasLipschitzGrad {n : ℕ} {L : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (h : IsConvexSmoothFiniteSum L f g) :
    HasLipschitzGrad L (finiteSumObj f) (finiteSumGrad g) :=
  hasLipschitzGrad_finiteSumObj h.n_pos h.smooth_comp

/-- Under `IsConvexSmoothFiniteSum`, `finiteSumObj f` is `0`-strongly convex. -/
theorem IsConvexSmoothFiniteSum.strongConvexOn_zero_obj {n : ℕ} {L : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (h : IsConvexSmoothFiniteSum L f g) :
    StrongConvexOn univ 0 (finiteSumObj f) :=
  strongConvexOn_zero.2 h.convexOn

/-- Strongly convex smooth finite-sum hypothesis: `0 < n`, `0 < L`, `0 < τ`, each component `f i`
is globally convex and `L`-smooth with gradient `g i`, and `finiteSumObj f` is `τ`-strongly
convex. -/
structure IsStronglyConvexSmoothFiniteSum {n : ℕ} (L τ : ℝ) (f : Fin n → E → ℝ)
    (g : Fin n → E → E) : Prop extends IsConvexSmoothFiniteSum L f g where
  /-- Strong convexity modulus is strictly positive. -/
  τ_pos : 0 < τ
  /-- `τ`-strong convexity of `finiteSumObj f`. -/
  strongConvex_obj : StrongConvexOn univ τ (finiteSumObj f)

/-- Compact convex feasible set of Euclidean diameter bounded by `D`
(`∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D`). -/
structure HasBoundedDiam (C : Set E) (D : ℝ) : Prop where
  /-- Nonemptiness of the feasible set `C`. -/
  nonempty : C.Nonempty
  /-- Convexity of the feasible set `C`. -/
  convex : Convex ℝ C
  /-- Compactness of `C` ensuring attainment of linear and objective extrema on `C`. -/
  compact : IsCompact C
  /-- Nonnegativity of diameter bound `D`. -/
  diam_nonneg : 0 ≤ D
  /-- Pairwise Euclidean distance bound on `C`. -/
  norm_sub_le : ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ‖x - y‖ ≤ D

/-- On a compact nonempty set `C`, every continuous objective attains its minimum on `C`. -/
theorem HasBoundedDiam.exists_isMinOn {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {f : E → ℝ} (hf : Continuous f) : ∃ xStar ∈ C, IsMinOn f C xStar :=
  hC.compact.exists_isMinOn hC.nonempty hf.continuousOn

/-- First-order optimality condition on a convex set `C`: if `xStar` minimizes `f` on `C`, then
`0 ≤ ⟪g xStar, z - xStar⟫` for all `z ∈ C`. -/
theorem inner_grad_sub_nonneg_of_isMinOn {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} {g : E → E}
    (hdf : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) {xStar : E} (hxStar : xStar ∈ C)
    (hmin : IsMinOn f C xStar) {z : E} (hz : z ∈ C) :
    0 ≤ ⟪g xStar, z - xStar⟫ := by
  by_contra hlt
  push Not at hlt
  set φ : ℝ → ℝ := fun t ↦ f (xStar + t • (z - xStar))
  have hderiv : HasDerivAt φ ⟪g xStar, z - xStar⟫ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • (z - xStar)) (z - xStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - xStar)).const_add xStar
    have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • (z - xStar)) := by
      simpa using hdf xStar
    simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hline
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, xStar + t • (z - xStar) ∈ C := by
    intro t ht
    have hcomb : xStar + t • (z - xStar) = (1 - t) • xStar + t • z := by module
    rw [hcomb]
    exact hC hxStar hz (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] 0) (𝓝 ⟪g xStar, z - xStar⟫) := by
    simpa [sub_zero] using hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ t - φ 0) < 0 :=
    (tendsto_order.1 hslope).2 0 hlt
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht_neg, ht_mem⟩ := (hev.and hIoo).exists
  have hφ_lt : φ t < φ 0 := by
    rcases mul_neg_iff.1 ht_neg with ⟨ht_inv, hbad⟩ | ⟨hbad, _⟩
    · linarith
    · linarith [inv_pos.2 ht_mem.1]
  have hφ_ge : φ 0 ≤ φ t := by
    have hx0 : φ 0 = f xStar := by simp [φ]
    rw [hx0]
    exact hmin (hmem t ⟨ht_mem.1.le, ht_mem.2.le⟩)
  linarith

/-- Quadratic growth of a `τ`-strongly convex differentiable function around a constrained
minimizer `xStar ∈ C`: `τ / 2 * ‖z - xStar‖ ^ 2 ≤ f z - f xStar` for all `z ∈ C`. -/
theorem half_mul_norm_sub_sq_le_of_strongConvexOn_isMinOn {C : Set E} (hC : Convex ℝ C)
    {τ : ℝ} {f : E → ℝ} {g : E → E} (hstrong : StrongConvexOn univ τ f)
    (hdf : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) {xStar : E} (hxStar : xStar ∈ C)
    (hmin : IsMinOn f C xStar) {z : E} (hz : z ∈ C) :
    τ / 2 * ‖z - xStar‖ ^ 2 ≤ f z - f xStar := by
  have htan := hstrong.add_inner_add_half_le_of_hasFDerivAt (hdf xStar) z
  have hopt := inner_grad_sub_nonneg_of_isMinOn hC hdf hxStar hmin hz
  linarith

end Assumptions

/-! ### Sections 3.2–3.3 and Appendix A Notations: Oracles, `centralDiffGrad`, `linApprox` -/

section OraclesAndEstimators

/-- Gradient query oracle returning the component gradient `g i x` of component `i` at `x`. -/
def gradQueryOracle {E : Type*} {n : ℕ} (g : Fin n → E → E) (i : Fin n) (x : E) : E :=
  g i x

lemma gradQueryOracle_def {E : Type*} {n : ℕ} (g : Fin n → E → E) (i : Fin n) :
    gradQueryOracle g i = g i := by rfl

@[simp]
lemma gradQueryOracle_apply {E : Type*} {n : ℕ} (g : Fin n → E → E) (i : Fin n) (x : E) :
    gradQueryOracle g i x = g i x := by rfl

/-- Function query oracle returning the component value `f i x` of component `i` at `x`. -/
def funcQueryOracle {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (i : Fin n) (x : E) : ℝ :=
  f i x

lemma funcQueryOracle_def {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (i : Fin n) :
    funcQueryOracle f i = f i := by rfl

@[simp]
lemma funcQueryOracle_apply {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (i : Fin n) (x : E) :
    funcQueryOracle f i x = f i x := by rfl

/-- Linear maximization oracle `v ∈ argmax_{w ∈ C} ⟪u, w⟫`, expressed via the canonical
`Optimization.IsLinearMinOracle C (-u) v`. -/
def IsLinearMaxOracle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (u v : E) : Prop :=
  IsLinearMinOracle C (-u) v

lemma isLinearMaxOracle_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (u v : E) :
    IsLinearMaxOracle C u v = IsLinearMinOracle C (-u) v := by rfl

@[simp]
theorem isLinearMaxOracle_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {u v : E} :
    IsLinearMaxOracle C u v ↔ v ∈ C ∧ ∀ w ∈ C, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  rw [isLinearMaxOracle_def, isLinearMinOracle_iff]
  simp only [inner_neg_left, neg_le_neg_iff]

/-- Coordinate-wise central finite-difference gradient estimator `NumericalAnalysis.centralDiffGrad`
coincides with `∑ i : Fin d, ((f (x + μ • e_i) - f (x - μ • e_i)) / (2 * μ)) • e_i` in the
standard basis `e_i = EuclideanSpace.single i 1` of `EuclideanSpace ℝ (Fin d)`. -/
theorem centralDiffGrad_eq_basis_sum {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffGrad f μ x =
      ∑ i : Fin d,
        ((f (x + μ • EuclideanSpace.single i 1) - f (x - μ • EuclideanSpace.single i 1)) /
          (2 * μ)) • EuclideanSpace.single i 1 := by
  ext k
  rw [centralDiffGrad_apply]
  have h1 : gridShift μ k 1 x = x + μ • EuclideanSpace.single k 1 := by
    simp [gridShift_apply]
  have h2 : gridShift μ k (-1) x = x - μ • EuclideanSpace.single k 1 := by
    simp [gridShift_apply, sub_eq_add_neg]
  rw [h1, h2]
  simp [WithLp.ofLp_sum, Pi.single_apply]

/-- Linearity of `centralDiffGrad` across finite sums: the coordinate-wise gradient estimator of
`finiteSumObj f` equals the `finiteSumGrad` average of `fun i ↦ centralDiffGrad (f i) μ`. -/
theorem centralDiffGrad_finiteSumObj {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffGrad (finiteSumObj f) μ x =
      finiteSumGrad (fun i ↦ centralDiffGrad (f i) μ) x := by
  ext k
  simp only [centralDiffGrad_apply, finiteSumObj_def, finiteSumGrad_def, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [← mul_sub, mul_div_assoc, ← Finset.sum_sub_distrib, Finset.sum_div]

/-- First-order linearization `linApprox f g z x = f z + ⟪g z, x - z⟫` of `f` around `z`. -/
def linApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (z x : E) : ℝ :=
  f z + ⟪g z, x - z⟫

lemma linApprox_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (z : E) :
    linApprox f g z = fun x ↦ f z + ⟪g z, x - z⟫ := by rfl

@[simp]
lemma linApprox_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (z x : E) :
    linApprox f g z x = f z + ⟪g z, x - z⟫ := by rfl

lemma linApprox_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (z : E) :
    linApprox f g z z = f z := by
  simp

lemma linApprox_sub_linApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (z x y : E) :
    linApprox f g z x - linApprox f g z y = ⟪g z, x - y⟫ := by
  simp only [linApprox_apply]
  have hinner : ⟪g z, x - z⟫ - ⟪g z, y - z⟫ = ⟪g z, x - y⟫ := by
    rw [← inner_sub_right]
    congr 1; abel
  linarith

/-- Three-point affine combination law for `linApprox`: if `a + b + c = 1`, then
`linApprox f g z (a • u + b • v + c • w) = a * linApprox f g z u + b * linApprox f g z v +
c * linApprox f g z w`. -/
lemma linApprox_affine_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (z u v w : E) {a b c : ℝ} (habc : a + b + c = 1) :
    linApprox f g z (a • u + b • v + c • w) =
      a * linApprox f g z u + b * linApprox f g z v + c * linApprox f g z w := by
  have hvec : a • u + b • v + c • w - z =
      a • (u - z) + b • (v - z) + c • (w - z) := by
    calc a • u + b • v + c • w - z
        = a • u + b • v + c • w - (a + b + c) • z := by rw [habc, one_smul]
      _ = a • (u - z) + b • (v - z) + c • (w - z) := by module
  simp only [linApprox_apply, hvec, inner_add_right, real_inner_smul_right]
  linear_combination f z * habc.symm

end OraclesAndEstimators

/-! ### Appendix D Foundational Lemmas (`` and ``) -/

section AppendixDFoundational

/-- Sharp squared norm error of the coordinate-wise central-difference gradient estimator: for any
`L`-smooth function `f : EuclideanSpace ℝ (Fin d) → ℝ` with gradient `g` and `0 < μ`,
`‖centralDiffGrad f μ x - g x‖ ^ 2 ≤ μ ^ 2 * L ^ 2 * d / 4`. -/
theorem norm_centralDiffGrad_sub_sq_le_quarter {d : ℕ} {L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : HasLipschitzGrad L f g) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖centralDiffGrad f μ x - g x‖ ^ 2 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) / 4 := by
  have hcoord : ∀ k : Fin d,
      |centralDiffGrad f μ x k - g x k| ≤ μ * L / 2 := by
    intro k
    set ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
    have hek_norm : ‖ek‖ = 1 := by simp [ek]
    have hp_shift : gridShift μ k 1 x - x = μ • ek := by simp [gridShift_apply, ek]
    have hm_shift : gridShift μ k (-1) x - x = -(μ • ek) := by
      simp [gridShift_apply, ek]
    have hp := hsmooth.abs_sub_sub_inner_le x (gridShift μ k 1 x)
    have hm := hsmooth.abs_sub_sub_inner_le x (gridShift μ k (-1) x)
    rw [hp_shift, norm_smul, Real.norm_of_nonneg hμ.le, hek_norm, mul_one,
      real_inner_smul_right] at hp
    rw [hm_shift, norm_neg, norm_smul, Real.norm_of_nonneg hμ.le, hek_norm, mul_one,
      inner_neg_right, real_inner_smul_right] at hm
    have hgek : ⟪g x, ek⟫ = g x k := by
      rw [PiLp.inner_apply]
      simp [ek]
    rw [hgek] at hp hm
    have hdiff_abs :
        |(f (gridShift μ k 1 x) - f (gridShift μ k (-1) x)) - 2 * μ * g x k| ≤ L * μ ^ 2 := by
      have hp1 := (abs_le.1 hp).1
      have hp2 := (abs_le.1 hp).2
      have hm1 := (abs_le.1 hm).1
      have hm2 := (abs_le.1 hm).2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [centralDiffGrad_apply]
    have hrew : (f (gridShift μ k 1 x) - f (gridShift μ k (-1) x)) / (2 * μ) - g x k =
        ((f (gridShift μ k 1 x) - f (gridShift μ k (-1) x)) - 2 * μ * g x k) / (2 * μ) := by
      have h2μ : (2 * μ : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * μ)]
    have hdiv := div_le_div_of_nonneg_right hdiff_abs (by positivity : (0 : ℝ) ≤ 2 * μ)
    refine hdiv.trans_eq ?_
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ k : Fin d, ‖(centralDiffGrad f μ x - g x) k‖ ^ 2 ≤
      ∑ _k : Fin d, (μ * L / 2) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
  refine hsum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Squared norm error bound `‖centralDiffGrad f μ x - g x‖ ^ 2 ≤ μ ^ 2 * L ^ 2 * d` for any
`L`-smooth function `f : EuclideanSpace ℝ (Fin d) → ℝ` with gradient `g` and `0 < μ`. -/
theorem norm_centralDiffGrad_sub_sq_le {d : ℕ} {L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : HasLipschitzGrad L f g) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖centralDiffGrad f μ x - g x‖ ^ 2 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) := by
  have hq := norm_centralDiffGrad_sub_sq_le_quarter hsmooth hμ x
  have hnn : 0 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) := by positivity
  linarith

/-- Sharp norm error `‖centralDiffGrad f μ x - g x‖ ≤ μ * L * √d / 2` under `HasLipschitzGrad`. -/
theorem norm_centralDiffGrad_sub_le_half {d : ℕ} {L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : HasLipschitzGrad L f g) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖centralDiffGrad f μ x - g x‖ ≤ μ * L * Real.sqrt d / 2 := by
  have hq := norm_centralDiffGrad_sub_sq_le_quarter hsmooth hμ x
  have hL : 0 ≤ L := hsmooth.nonneg
  have hrhs_nn : 0 ≤ μ * L * Real.sqrt d / 2 := by positivity
  have hrhs_sq : (μ * L * Real.sqrt d / 2) ^ 2 = μ ^ 2 * L ^ 2 * (d : ℝ) / 4 := by
    calc (μ * L * Real.sqrt d / 2) ^ 2
        = μ ^ 2 * L ^ 2 * (Real.sqrt d) ^ 2 / 4 := by ring
      _ = μ ^ 2 * L ^ 2 * (d : ℝ) / 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [← hrhs_sq] at hq
  exact (abs_le_of_sq_le_sq' hq hrhs_nn).2

/-- Norm error bound `‖centralDiffGrad f μ x - g x‖ ≤ μ * L * √d` under `HasLipschitzGrad`. -/
theorem norm_centralDiffGrad_sub_le {d : ℕ} {L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : HasLipschitzGrad L f g) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖centralDiffGrad f μ x - g x‖ ≤ μ * L * Real.sqrt d := by
  have hh := norm_centralDiffGrad_sub_le_half hsmooth hμ x
  have hL : 0 ≤ L := hsmooth.nonneg
  have hnn : 0 ≤ μ * L * Real.sqrt d := by positivity
  linarith

/-- Component-average Bregman smoothness bound: when each component `f i` (`i : Fin n`, `0 < n`)
is globally convex and `L`-smooth with gradient `g i`, for all `x, y : E`,
`n⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ 2 * L * (finiteSumObj f x - finiteSumObj f y -
⟪finiteSumGrad g y, x - y⟫)`. -/
theorem avg_norm_grad_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i)) (x y : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤
      2 * L * (finiteSumObj f x - finiteSumObj f y - ⟪finiteSumGrad g y, x - y⟫) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcomp : ∀ i : Fin n,
      ‖g i x - g i y‖ ^ 2 ≤ 2 * L * (f i x - f i y - ⟪g i y, x - y⟫) := by
    intro i
    let φ : E → ℝ := fun u ↦ f i u - f i y - ⟪g i y, u - y⟫
    let dφ : E → E := fun u ↦ g i u - g i y
    have hφ_smooth : HasLipschitzGrad L φ dφ := by
      refine ⟨(hsmooth i).nonneg, fun u ↦ ?_, fun u w ↦ by
        dsimp only [dφ]; rw [sub_sub_sub_cancel_right]; exact (hsmooth i).lipschitz u w⟩
      have hlin : HasFDerivAt (fun z : E ↦ ⟪g i y, z - y⟫) (innerSL ℝ (g i y)) u := by
        simpa [Function.comp_def] using
          (innerSL ℝ (g i y)).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const y)
      refine ((((hsmooth i).hasFDerivAt u).sub_const (f i y)).sub hlin).congr_fderiv ?_
      ext w; simp [dφ]
    have hφ_min : IsMinOn φ univ y := fun u _ ↦ by
      change φ y ≤ φ u
      have htan := (hconv i).add_inner_le_of_hasFDerivAt ((hsmooth i).hasFDerivAt y) u
      dsimp only [φ]
      rw [sub_self, sub_self, inner_zero_right, sub_zero]
      linarith
    simpa [φ, dφ] using hφ_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min x
  have hsum_le : ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤
      2 * L * ∑ i : Fin n, (f i x - f i y - ⟪g i y, x - y⟫) :=
    (Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq (Finset.mul_sum ..).symm
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_inner, finiteSumObj_def,
    finiteSumObj_def, finiteSumGrad_def, real_inner_smul_left]
  ring

end AppendixDFoundational

end Papers.arxiv_2109_08858
