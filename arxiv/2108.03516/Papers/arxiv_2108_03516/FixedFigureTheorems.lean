module

/- Source paper attribution (adapted work):
   Adapted from: Hülya Aytimur and Nihal Taş,
   "A Geometric Interpretation to Fixed-Point Theory on S_b-Metric Spaces",
   arXiv:2108.03516 (v1), https://arxiv.org/abs/2108.03516.
   Copyright (c) 2021 Hülya Aytimur and Nihal Taş, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2108_03516.Contractions

/-!
# Fixed-Figure Theorems for Jleli–Samet Contractions on $S_b$-Metric Spaces

This module formalizes the five fixed-figure theorems and their $S$-metric corollaries from
Section 2 of Hülya Aytimur and Nihal Taş, *A Geometric Interpretation to Fixed-Point Theory on
$S_b$-Metric Spaces* (`arXiv:2108.03516v1`, `fixed_figure_Sb_metric.tex`), together with concrete
nontrivial applications on both $S$-metric and strict $S_b$-metric spaces and sharpness
counterexamples for the boundary hypotheses:

1. **Fixed-disc and fixed-circle theorems
   (`Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt.apply_center`,
   `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_disc`)**: any Jleli–Samet
   $D_{x_0}$-$S_b$-contraction fixes its center $x_0$, every point in the closed disc
   $D_{x_0, r}^S$ (and hence the circle $C_{x_0, r}^S$) at the minimal non-fixed displacement radius
   $r = \mathrm{fixedRadius}\,S\,f$, and all sub-radius discs and circles $\rho \le r$, specializing
   at $b = 1$ to $S$-metrics.
2. **Fixed-ellipse theorem
   (`Papers.arxiv_2108_03516.IsJleliSametEllipseContraction.isFixedFigure_ellipse`)**: under
   $f(x_1) = x_1$ and $f(x_2) = x_2$, any Jleli–Samet $E_{x_1, x_2}$-$S_b$-contraction fixes the
   ellipse $E_r^S(x_1, x_2)$ at $r = \mathrm{fixedRadius}\,S\,f$.
3. **Fixed-hyperbola theorem
   (`Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction.isFixedFigure_hyperbola`)**: under
   $f(x_1) = x_1$, $f(x_2) = x_2$, and $0 < r$, any Jleli–Samet $H_{x_1, x_2}$-$S_b$-contraction
   fixes the hyperbola $H_r^S(x_1, x_2)$ at $r = \mathrm{fixedRadius}\,S\,f$.
4. **Fixed-Cassini-curve theorem
   (`Papers.arxiv_2108_03516.IsJleliSametCassiniContraction.isFixedFigure_cassiniCurve`)**: under
   $f(x_1) = x_1$ and $f(x_2) = x_2$, any Jleli–Samet $C_{x_1, x_2}$-$S_b$-contraction fixes
   $C_r^S(x_1, x_2)$ at $r = \mathrm{fixedRadius}\,S\,f$.
5. **Fixed-Apollonius-circle theorem
   (`Papers.arxiv_2108_03516.IsJleliSametApolloniusContraction.isFixedFigure_apolloniusCircle`)**:
   under $f(x_1) = x_1$ (the source hypothesis $f(x_2) = x_2$ being superfluous because $x \ne x_2$
   is part of the definition of $A_r^S(x_1, x_2)$), any Jleli–Samet $A_{x_1, x_2}$-$S_b$-contraction
   fixes $A_r^S(x_1, x_2)$ at $r = \mathrm{fixedRadius}\,S\,f$.
6. **Nontrivial applications and sharpness witnesses**: verification of all five theorems on
   `fCircleWitnessMap` and `Papers.arxiv_2108_03516.halfStepWitnessMap` over both
   $(\mathbb{R}, \mathrm{absLinearSMetric})$ and the strict $S_b$-metric space
   $(\mathbb{R}, \mathrm{realSqSbMetric})$ ($b = 3$), together with
   `Papers.arxiv_2108_03516.hyperbolaZeroRadiusCounterexample` (sharpness of $0 < r$ for
   hyperbolas), `Papers.arxiv_2108_03516.focusShiftCounterexample` (sharpness of $f(x_1) = x_1$),
   and `Papers.arxiv_2108_03516.exists_isFixedFigure_apolloniusCircle_not_apply_snd`
   (superfluousness of $f(x_2) = x_2$ for Apollonius circles).

## Main declarations

- `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt.apply_center`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.apply_center`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt.apply_eq_of_le_fixedRadius`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.apply_eq_of_le_fixedRadius`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt.isFixedFigure_disc`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_disc`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_circle`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_disc_of_le`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_circle_of_le`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_disc_of_isSMetric`.
- `Papers.arxiv_2108_03516.IsJleliSametEllipseContractionAt.isFixedFigure_ellipse`,
  `Papers.arxiv_2108_03516.IsJleliSametEllipseContraction.isFixedFigure_ellipse`,
  `Papers.arxiv_2108_03516.IsJleliSametEllipseContraction.isFixedFigure_ellipse_of_isSMetric`.
- `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContractionAt.isFixedFigure_hyperbola`,
  `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction.isFixedFigure_hyperbola`,
  `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction.isFixedFigure_hyperbola_of_isSMetric`.
- `Papers.arxiv_2108_03516.IsJleliSametCassiniContractionAt.isFixedFigure_cassiniCurve`,
  `Papers.arxiv_2108_03516.IsJleliSametCassiniContraction.isFixedFigure_cassiniCurve`,
  `Papers.arxiv_2108_03516.IsJleliSametCassiniContraction.isFixedFigure_cassiniCurve_of_isSMetric`.
- `Papers.arxiv_2108_03516.IsJleliSametApolloniusContractionAt.isFixedFigure_apolloniusCircle`,
  `Papers.arxiv_2108_03516.IsJleliSametApolloniusContraction.isFixedFigure_apolloniusCircle`,
  `IsJleliSametApolloniusContraction.isFixedFigure_apolloniusCircle_of_isSMetric`.
- `Papers.arxiv_2108_03516.hyperbolaZeroRadiusCounterexample`,
  `Papers.arxiv_2108_03516.focusShiftCounterexample`,
  `Papers.arxiv_2108_03516.not_isFixedFigure_hyperbola_hyperbolaZeroRadiusCounterexample`,
  `Papers.arxiv_2108_03516.not_isFixedFigure_ellipse_without_fixed_foci`,
  `Papers.arxiv_2108_03516.not_isFixedFigure_hyperbola_without_fixed_foci`,
  `Papers.arxiv_2108_03516.not_isFixedFigure_cassiniCurve_without_fixed_foci`,
  `Papers.arxiv_2108_03516.not_isFixedFigure_apolloniusCircle_without_fixed_foci`,
  `Papers.arxiv_2108_03516.exists_isFixedFigure_apolloniusCircle_not_apply_snd`.

## Source correspondence

- `fixed_figure_Sb_metric.tex` (`arXiv:2108.03516v1`):
  - Theorem 2.1 (lines 498–547), Corollary 2.1 (lines 551–553):
    `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt.apply_center`,
    `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.apply_center`,
    `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt.isFixedFigure_disc`,
    `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_disc`,
    `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_circle`,
    `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_disc_of_le`,
    `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_circle_of_le`,
    `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.isFixedFigure_disc_of_isSMetric`.
  - Theorem 2.2 (lines 572–605), Corollary 2.2 (lines 607–610):
    `Papers.arxiv_2108_03516.IsJleliSametEllipseContractionAt.isFixedFigure_ellipse`,
    `Papers.arxiv_2108_03516.IsJleliSametEllipseContraction.isFixedFigure_ellipse`,
    `Papers.arxiv_2108_03516.IsJleliSametEllipseContraction.isFixedFigure_ellipse_of_isSMetric`.
  - Theorem 2.3 (lines 630–653), Corollary 2.3 (lines 655–658):
    `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContractionAt.isFixedFigure_hyperbola`,
    `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction.isFixedFigure_hyperbola`,
    `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction.isFixedFigure_hyperbola_of_isSMetric`.
  - Theorem 2.4 (lines 677–710), Corollary 2.4 (lines 712–715):
    `Papers.arxiv_2108_03516.IsJleliSametCassiniContractionAt.isFixedFigure_cassiniCurve`,
    `Papers.arxiv_2108_03516.IsJleliSametCassiniContraction.isFixedFigure_cassiniCurve`,
    `IsJleliSametCassiniContraction.isFixedFigure_cassiniCurve_of_isSMetric`.
  - Theorem 2.5 (lines 734–767), Corollary 2.5 (lines 769–772):
    `Papers.arxiv_2108_03516.IsJleliSametApolloniusContractionAt.isFixedFigure_apolloniusCircle`,
    `Papers.arxiv_2108_03516.IsJleliSametApolloniusContraction.isFixedFigure_apolloniusCircle`
    (dropping redundant $f(x_2) = x_2$),
    `IsJleliSametApolloniusContraction.isFixedFigure_apolloniusCircle_of_isSMetric`.

## Formalization notes

- In `fixed_figure_Sb_metric.tex` (`arXiv:2108.03516v1`), the statements of Theorems 2.2, 2.4,
  and 2.5 hold as written, while Case 1 of their proofs (lines 583–587, 688–692, and 745–749)
  states that $r = 0$ implies $x_1 = x_2$ and that the parameter-$0$ figure equals
  $\{x_1\} = \{x_2\}$. In general $r = \mathrm{fixedRadius}\,S\,f = 0$ allows $x_1 \neq x_2$
  (for instance for `id` on $\mathbb{R}$ with $x_1 = 0 \ne 1 = x_2$), in which case
  $E_0^{S_b}(x_1, x_2) = \emptyset$, $C_0^{S_b}(x_1, x_2) = \{x_1, x_2\}$, and
  $A_0^{S_b}(x_1, x_2) = \{x_1\}$ (while $A_0^{S_b}(x_1, x_1) = \emptyset$ when $x_1 = x_2$).
  The formalization handles Case 1 via `SbMetric.ellipse_zero_subset`,
  `SbMetric.cassiniCurve_zero_eq_pair`, and `SbMetric.apolloniusCircle_zero_subset` without
  assuming $x_1 = x_2$.
- In Theorem 2.5 (lines 734–740), the hypothesis $f(x_2) = x_2$ is redundant because every
  $x \in A_r^{S_b}(x_1, x_2)$ already satisfies $x \ne x_2$ by definition of the Apollonius
  circle (`Papers.arxiv_2108_03516.exists_isFixedFigure_apolloniusCircle_not_apply_snd`); the
  formalized theorem drops $f(x_2) = x_2$ to state the sharper implication.
- Additionally, Case 2 of the proof of Theorem 2.5 (line 764) writes $C_r^{S_b}(x_1, x_2)$ as a
  minor notation typo for $A_r^{S_b}(x_1, x_2)$.
-/

@[expose] public section

namespace Papers.arxiv_2108_03516

open PaperLib
open SbMetric

private lemma apply_eq_of_contraction_le {X : Type*} {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ : ℝ → ℝ} {α : ℝ} (hφ : IsJleliSametFunction φ)
    (hα₀ : 0 < α) (hα₁ : α < 1) {f : X → X} {x : X} {q : ℝ}
    (hq_pos : 0 < q) (hq_le : q ≤ fixedRadius S f)
    (hcontr : 0 < S x x (f x) → φ (S x x (f x)) ≤ φ q ^ α) : f x = x := by
  by_contra hfx
  have hs_pos : 0 < S x x (f x) := hS.pos_diag_of_ne (Ne.symm hfx)
  have hle : q ≤ S x x (f x) := hq_le.trans (fixedRadius_le_of_ne hS hfx)
  exact ((hcontr hs_pos).trans_lt (hφ.rpow_lt_self hq_pos hα₀ hα₁)).not_ge
    (hφ.le_of_le hq_pos hle)

/-! ### Fixed-Disc and Fixed-Circle Theorems -/

section DiscTheorems

variable {X : Type*} {b : ℝ} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₀ : X} {f : X → X}
  {ρ : ℝ}

/-- Every Jleli–Samet $(D_{x_0}, \varphi, \alpha)$-$S_b$-contraction fixes its center $x_0$. -/
theorem IsJleliSametDiscContractionAt.apply_center (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) : f x₀ = x₀ := by
  by_contra hne
  have hpos : 0 < S x₀ x₀ x₀ := h.pos_center (hS.pos_diag_of_ne (Ne.symm hne))
  rw [hS.self x₀] at hpos
  exact lt_irrefl 0 hpos

/-- Every Jleli–Samet $D_{x_0}$-$S_b$-contraction fixes its center $x_0$. -/
theorem IsJleliSametDiscContraction.apply_center (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContraction S x₀ f) : f x₀ = x₀ := by
  obtain ⟨_, _, hAt⟩ := isJleliSametDiscContraction_iff.mp h
  exact hAt.apply_center hS

/-- Pointwise fixed-disc criterion for a Jleli–Samet
$(D_{x_0}, \varphi, \alpha)$-$S_b$-contraction: every $x$ with
$S(x, x, x_0) \le \mathrm{fixedRadius}\,S\,f$ satisfies $f(x) = x$. -/
theorem IsJleliSametDiscContractionAt.apply_eq_of_le_fixedRadius (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) {x : X}
    (hx : S x x x₀ ≤ fixedRadius S f) : f x = x := by
  by_cases hx₀ : x = x₀
  · rw [hx₀, h.apply_center hS]
  · exact apply_eq_of_contraction_le hS h.isJleliSametFunction h.alpha_pos h.alpha_lt_one
      (hS.pos_diag_of_ne hx₀) hx h.le_rpow

/-- Pointwise fixed-disc criterion for a Jleli–Samet $D_{x_0}$-$S_b$-contraction. -/
theorem IsJleliSametDiscContraction.apply_eq_of_le_fixedRadius (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContraction S x₀ f) {x : X}
    (hx : S x x x₀ ≤ fixedRadius S f) : f x = x := by
  obtain ⟨_, _, hAt⟩ := isJleliSametDiscContraction_iff.mp h
  exact hAt.apply_eq_of_le_fixedRadius hS hx

/-- Fixed-disc theorem for Jleli–Samet $(D_{x_0}, \varphi, \alpha)$-$S_b$-contractions on an
$S_b$-metric space: $f$ fixes `SbMetric.disc S x₀ (fixedRadius S f)`. -/
theorem IsJleliSametDiscContractionAt.isFixedFigure_disc (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) :
    IsFixedFigure f (disc S x₀ (fixedRadius S f)) :=
  isFixedFigure_iff.mpr fun _ hx ↦ h.apply_eq_of_le_fixedRadius hS (mem_disc_iff.mp hx)

/-- Fixed-disc theorem for Jleli–Samet $D_{x_0}$-$S_b$-contractions on an $S_b$-metric space. -/
theorem IsJleliSametDiscContraction.isFixedFigure_disc (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContraction S x₀ f) :
    IsFixedFigure f (disc S x₀ (fixedRadius S f)) := by
  obtain ⟨_, _, hAt⟩ := isJleliSametDiscContraction_iff.mp h
  exact hAt.isFixedFigure_disc hS

/-- Fixed-circle theorem for Jleli–Samet $(D_{x_0}, \varphi, \alpha)$-$S_b$-contractions at
radius `fixedRadius S f`. -/
theorem IsJleliSametDiscContractionAt.isFixedFigure_circle (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) :
    IsFixedFigure f (circle S x₀ (fixedRadius S f)) :=
  (h.isFixedFigure_disc hS).circle_of_disc

/-- Fixed-circle theorem for Jleli–Samet $D_{x_0}$-$S_b$-contractions at radius
`fixedRadius S f`. -/
theorem IsJleliSametDiscContraction.isFixedFigure_circle (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContraction S x₀ f) :
    IsFixedFigure f (circle S x₀ (fixedRadius S f)) :=
  (h.isFixedFigure_disc hS).circle_of_disc

/-- Every Jleli–Samet $(D_{x_0}, \varphi, \alpha)$-$S_b$-contraction fixes every sub-radius disc
with $\rho \le \mathrm{fixedRadius}\,S\,f$. -/
theorem IsJleliSametDiscContractionAt.isFixedFigure_disc_of_le (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) (hρ : ρ ≤ fixedRadius S f) :
    IsFixedFigure f (disc S x₀ ρ) :=
  (h.isFixedFigure_disc hS).mono (disc_mono hρ)

/-- Every Jleli–Samet $D_{x_0}$-$S_b$-contraction fixes every sub-radius disc with
$\rho \le \mathrm{fixedRadius}\,S\,f$. -/
theorem IsJleliSametDiscContraction.isFixedFigure_disc_of_le (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContraction S x₀ f) (hρ : ρ ≤ fixedRadius S f) :
    IsFixedFigure f (disc S x₀ ρ) :=
  (h.isFixedFigure_disc hS).mono (disc_mono hρ)

/-- Every Jleli–Samet $(D_{x_0}, \varphi, \alpha)$-$S_b$-contraction fixes every sub-radius circle
with $\rho \le \mathrm{fixedRadius}\,S\,f$. -/
theorem IsJleliSametDiscContractionAt.isFixedFigure_circle_of_le (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) (hρ : ρ ≤ fixedRadius S f) :
    IsFixedFigure f (circle S x₀ ρ) :=
  (h.isFixedFigure_disc_of_le hS hρ).circle_of_disc

/-- Every Jleli–Samet $D_{x_0}$-$S_b$-contraction fixes every sub-radius circle with
$\rho \le \mathrm{fixedRadius}\,S\,f$. -/
theorem IsJleliSametDiscContraction.isFixedFigure_circle_of_le (hS : IsSbMetric b S)
    (h : IsJleliSametDiscContraction S x₀ f) (hρ : ρ ≤ fixedRadius S f) :
    IsFixedFigure f (circle S x₀ ρ) :=
  (h.isFixedFigure_disc_of_le hS hρ).circle_of_disc

/-- Specialization of the fixed-disc theorem to an $S$-metric space ($b = 1$). -/
theorem IsJleliSametDiscContraction.isFixedFigure_disc_of_isSMetric {S : X → X → X → ℝ}
    (hS : IsSMetric S) (h : IsJleliSametDiscContraction S x₀ f) :
    IsFixedFigure f (disc S x₀ (fixedRadius S f)) :=
  h.isFixedFigure_disc hS.isSbMetric

/-- Specialization of the fixed-circle theorem to an $S$-metric space ($b = 1$). -/
theorem IsJleliSametDiscContraction.isFixedFigure_circle_of_isSMetric {S : X → X → X → ℝ}
    (hS : IsSMetric S) (h : IsJleliSametDiscContraction S x₀ f) :
    IsFixedFigure f (circle S x₀ (fixedRadius S f)) :=
  h.isFixedFigure_circle hS.isSbMetric

end DiscTheorems

/-! ### Fixed-Ellipse Theorems -/

section EllipseTheorems

variable {X : Type*} {b : ℝ} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₁ x₂ : X} {f : X → X}

/-- Fixed-ellipse theorem for Jleli–Samet $(E_{x_1, x_2}, \varphi, \alpha)$-$S_b$-contractions on
an $S_b$-metric space: if $f(x_1) = x_1$ and $f(x_2) = x_2$, then $f$ fixes
`SbMetric.ellipse S x₁ x₂ (fixedRadius S f)`. -/
theorem IsJleliSametEllipseContractionAt.isFixedFigure_ellipse (hS : IsSbMetric b S)
    (h : IsJleliSametEllipseContractionAt S φ α x₁ x₂ f) (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂) :
    IsFixedFigure f (ellipse S x₁ x₂ (fixedRadius S f)) := by
  rw [isFixedFigure_iff]
  rcases eq_or_lt_of_le (hS.fixedRadius_nonneg f) with hr0 | hrpos
  · rw [← hr0]
    intro x hx
    rcases ellipse_zero_subset hS x₁ x₂ hx with rfl | rfl <;> assumption
  · intro x hx
    by_cases hx₁ : x = x₁
    · exact hx₁ ▸ hf₁
    by_cases hx₂ : x = x₂
    · exact hx₂ ▸ hf₂
    have heq : S x x x₁ + S x x x₂ = fixedRadius S f := mem_ellipse_iff.mp hx
    exact apply_eq_of_contraction_le hS h.isJleliSametFunction h.alpha_pos h.alpha_lt_one
      hrpos le_rfl (fun hs ↦ heq ▸ h.le_rpow hx₁ hx₂ hs)

/-- Fixed-ellipse theorem for Jleli–Samet $E_{x_1, x_2}$-$S_b$-contractions on an $S_b$-metric
space. -/
theorem IsJleliSametEllipseContraction.isFixedFigure_ellipse (hS : IsSbMetric b S)
    (h : IsJleliSametEllipseContraction S x₁ x₂ f) (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂) :
    IsFixedFigure f (ellipse S x₁ x₂ (fixedRadius S f)) := by
  obtain ⟨_, _, hAt⟩ := isJleliSametEllipseContraction_iff.mp h
  exact hAt.isFixedFigure_ellipse hS hf₁ hf₂

/-- Specialization of the fixed-ellipse theorem to an $S$-metric space ($b = 1$). -/
theorem IsJleliSametEllipseContraction.isFixedFigure_ellipse_of_isSMetric {S : X → X → X → ℝ}
    (hS : IsSMetric S) (h : IsJleliSametEllipseContraction S x₁ x₂ f)
    (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂) :
    IsFixedFigure f (ellipse S x₁ x₂ (fixedRadius S f)) :=
  h.isFixedFigure_ellipse hS.isSbMetric hf₁ hf₂

end EllipseTheorems

/-! ### Fixed-Hyperbola Theorems -/

section HyperbolaTheorems

variable {X : Type*} {b : ℝ} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₁ x₂ : X} {f : X → X}

/-- Fixed-hyperbola theorem for Jleli–Samet $(H_{x_1, x_2}, \varphi, \alpha)$-$S_b$-contractions
on an $S_b$-metric space: if $f(x_1) = x_1$, $f(x_2) = x_2$, and
$0 < \mathrm{fixedRadius}\,S\,f$, then $f$ fixes
`SbMetric.hyperbola S x₁ x₂ (fixedRadius S f)`. -/
theorem IsJleliSametHyperbolaContractionAt.isFixedFigure_hyperbola (hS : IsSbMetric b S)
    (h : IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f) (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂)
    (hr : 0 < fixedRadius S f) :
    IsFixedFigure f (hyperbola S x₁ x₂ (fixedRadius S f)) := by
  rw [isFixedFigure_iff]
  intro x hx
  by_cases hx₁ : x = x₁
  · exact hx₁ ▸ hf₁
  by_cases hx₂ : x = x₂
  · exact hx₂ ▸ hf₂
  have hdiff : |S x x x₁ - S x x x₂| = fixedRadius S f := mem_hyperbola_iff.mp hx
  exact apply_eq_of_contraction_le hS h.isJleliSametFunction h.alpha_pos h.alpha_lt_one
    hr le_rfl (fun hs ↦ hdiff ▸ h.le_rpow hx₁ hx₂ hs (hdiff ▸ hr))

/-- Fixed-hyperbola theorem for Jleli–Samet $H_{x_1, x_2}$-$S_b$-contractions on an $S_b$-metric
space. -/
theorem IsJleliSametHyperbolaContraction.isFixedFigure_hyperbola (hS : IsSbMetric b S)
    (h : IsJleliSametHyperbolaContraction S x₁ x₂ f) (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂)
    (hr : 0 < fixedRadius S f) :
    IsFixedFigure f (hyperbola S x₁ x₂ (fixedRadius S f)) := by
  obtain ⟨_, _, hAt⟩ := isJleliSametHyperbolaContraction_iff.mp h
  exact hAt.isFixedFigure_hyperbola hS hf₁ hf₂ hr

/-- Specialization of the fixed-hyperbola theorem to an $S$-metric space ($b = 1$). -/
theorem IsJleliSametHyperbolaContraction.isFixedFigure_hyperbola_of_isSMetric
    {S : X → X → X → ℝ} (hS : IsSMetric S) (h : IsJleliSametHyperbolaContraction S x₁ x₂ f)
    (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂) (hr : 0 < fixedRadius S f) :
    IsFixedFigure f (hyperbola S x₁ x₂ (fixedRadius S f)) :=
  h.isFixedFigure_hyperbola hS.isSbMetric hf₁ hf₂ hr

end HyperbolaTheorems

/-! ### Fixed-Cassini-Curve Theorems -/

section CassiniTheorems

variable {X : Type*} {b : ℝ} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₁ x₂ : X} {f : X → X}

/-- Fixed-Cassini-curve theorem for Jleli–Samet
$(C_{x_1, x_2}, \varphi, \alpha)$-$S_b$-contractions on an $S_b$-metric space: if $f(x_1) = x_1$
and $f(x_2) = x_2$, then $f$ fixes `SbMetric.cassiniCurve S x₁ x₂ (fixedRadius S f)`. -/
theorem IsJleliSametCassiniContractionAt.isFixedFigure_cassiniCurve (hS : IsSbMetric b S)
    (h : IsJleliSametCassiniContractionAt S φ α x₁ x₂ f) (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂) :
    IsFixedFigure f (cassiniCurve S x₁ x₂ (fixedRadius S f)) := by
  rw [isFixedFigure_iff]
  rcases eq_or_lt_of_le (hS.fixedRadius_nonneg f) with hr0 | hrpos
  · rw [← hr0, cassiniCurve_zero_eq_pair hS x₁ x₂]
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  · intro x hx
    by_cases hx₁ : x = x₁
    · exact hx₁ ▸ hf₁
    by_cases hx₂ : x = x₂
    · exact hx₂ ▸ hf₂
    have heq : S x x x₁ * S x x x₂ = fixedRadius S f := mem_cassiniCurve_iff.mp hx
    exact apply_eq_of_contraction_le hS h.isJleliSametFunction h.alpha_pos h.alpha_lt_one
      hrpos le_rfl (fun hs ↦ heq ▸ h.le_rpow hx₁ hx₂ hs)

/-- Fixed-Cassini-curve theorem for Jleli–Samet $C_{x_1, x_2}$-$S_b$-contractions on an
$S_b$-metric space. -/
theorem IsJleliSametCassiniContraction.isFixedFigure_cassiniCurve (hS : IsSbMetric b S)
    (h : IsJleliSametCassiniContraction S x₁ x₂ f) (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂) :
    IsFixedFigure f (cassiniCurve S x₁ x₂ (fixedRadius S f)) := by
  obtain ⟨_, _, hAt⟩ := isJleliSametCassiniContraction_iff.mp h
  exact hAt.isFixedFigure_cassiniCurve hS hf₁ hf₂

/-- Specialization of the fixed-Cassini-curve theorem to an $S$-metric space ($b = 1$). -/
theorem IsJleliSametCassiniContraction.isFixedFigure_cassiniCurve_of_isSMetric
    {S : X → X → X → ℝ} (hS : IsSMetric S) (h : IsJleliSametCassiniContraction S x₁ x₂ f)
    (hf₁ : f x₁ = x₁) (hf₂ : f x₂ = x₂) :
    IsFixedFigure f (cassiniCurve S x₁ x₂ (fixedRadius S f)) :=
  h.isFixedFigure_cassiniCurve hS.isSbMetric hf₁ hf₂

end CassiniTheorems

/-! ### Fixed-Apollonius-Circle Theorems -/

section ApolloniusTheorems

variable {X : Type*} {b : ℝ} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₁ x₂ : X} {f : X → X}

/-- Fixed-Apollonius-circle theorem for Jleli–Samet
$(A_{x_1, x_2}, \varphi, \alpha)$-$S_b$-contractions on an $S_b$-metric space: if $f(x_1) = x_1$,
then $f$ fixes `SbMetric.apolloniusCircle S x₁ x₂ (fixedRadius S f)`. Since $x \ne x_2$ is part
of the definition of the Apollonius circle, no hypothesis at $x_2$ is required. -/
theorem IsJleliSametApolloniusContractionAt.isFixedFigure_apolloniusCircle (hS : IsSbMetric b S)
    (h : IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f) (hf₁ : f x₁ = x₁) :
    IsFixedFigure f (apolloniusCircle S x₁ x₂ (fixedRadius S f)) := by
  rw [isFixedFigure_iff]
  rcases eq_or_lt_of_le (hS.fixedRadius_nonneg f) with hr0 | hrpos
  · rw [← hr0]
    intro x hx
    have hx₁ : x = x₁ := apolloniusCircle_zero_subset hS x₁ x₂ hx
    exact hx₁ ▸ hf₁
  · intro x hx
    obtain ⟨hx₂, hdiv⟩ := mem_apolloniusCircle_iff.mp hx
    by_cases hx₁ : x = x₁
    · exact hx₁ ▸ hf₁
    exact apply_eq_of_contraction_le hS h.isJleliSametFunction h.alpha_pos h.alpha_lt_one
      hrpos le_rfl (fun hs ↦ hdiv ▸ h.le_rpow hx₁ hx₂ hs)

/-- Fixed-Apollonius-circle theorem for Jleli–Samet $A_{x_1, x_2}$-$S_b$-contractions on an
$S_b$-metric space. -/
theorem IsJleliSametApolloniusContraction.isFixedFigure_apolloniusCircle (hS : IsSbMetric b S)
    (h : IsJleliSametApolloniusContraction S x₁ x₂ f) (hf₁ : f x₁ = x₁) :
    IsFixedFigure f (apolloniusCircle S x₁ x₂ (fixedRadius S f)) := by
  obtain ⟨_, _, hAt⟩ := isJleliSametApolloniusContraction_iff.mp h
  exact hAt.isFixedFigure_apolloniusCircle hS hf₁

/-- Specialization of the fixed-Apollonius-circle theorem to an $S$-metric space ($b = 1$). -/
theorem IsJleliSametApolloniusContraction.isFixedFigure_apolloniusCircle_of_isSMetric
    {S : X → X → X → ℝ} (hS : IsSMetric S)
    (h : IsJleliSametApolloniusContraction S x₁ x₂ f) (hf₁ : f x₁ = x₁) :
    IsFixedFigure f (apolloniusCircle S x₁ x₂ (fixedRadius S f)) :=
  h.isFixedFigure_apolloniusCircle hS.isSbMetric hf₁

end ApolloniusTheorems

/-! ### Concrete Applications on $S$-Metric and Strict $S_b$-Metric Spaces -/

section ConcreteApplications

private lemma realSqSbMetric_diag_apply (x y : ℝ) :
    realSqSbMetric x x y = 1 / 4 * |x - y| ^ 2 := by
  rw [realSqSbMetric_apply, sub_self, abs_zero, zero_add, ← two_mul]; ring

private lemma exp_rpow_half_eq (t : ℝ) : Real.exp t ^ (1 / 2 : ℝ) = Real.exp (t / 2) := by
  rw [← Real.exp_mul]; ring_nf

private lemma fCircleWitnessMap_abs_gt_two {b : ℝ} {S : ℝ → ℝ → ℝ → ℝ} (hS : IsSbMetric b S)
    {x : ℝ} (hx : 0 < S x x (fCircleWitnessMap x)) : 2 < |x| := by
  refine fCircleWitnessMap_ne_self_iff.mp fun heq ↦ ?_
  rw [heq, hS.self x] at hx; exact (lt_irrefl 0 hx).elim

/-- Minimal non-fixed displacement radius of `fCircleWitnessMap` under `absLinearSMetric` is
$2$. -/
theorem fixedRadius_absLinearSMetric_fCircleWitnessMap :
    fixedRadius absLinearSMetric fCircleWitnessMap = 2 := by
  have heq : (fun x : ℝ ↦ absLinearSMetric x x (fCircleWitnessMap x)) =
      fun x ↦ ofBMetric (dist : ℝ → ℝ → ℝ) x x (fCircleWitnessMap x) := by
    ext x; rw [absLinearSMetric_diag, ofBMetric_diag, Real.dist_eq]
  have hfr : fixedRadius absLinearSMetric fCircleWitnessMap =
      fixedRadius (ofBMetric (dist : ℝ → ℝ → ℝ)) fCircleWitnessMap := by
    simp only [fixedRadius_def, heq]
  rw [hfr, fixedRadius_ofBMetric_dist_fCircleWitnessMap]

/-- Application of the fixed-disc theorem on $(\mathbb{R}, \mathrm{absLinearSMetric})$:
`fCircleWitnessMap` fixes the disc of radius $2$ centered at $0$. -/
theorem isFixedFigure_disc_absLinearSMetric_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap
      (disc absLinearSMetric (0 : ℝ) (fixedRadius absLinearSMetric fCircleWitnessMap)) :=
  isJleliSametDiscContraction_fCircleWitnessMap.isFixedFigure_disc_of_isSMetric
    isSMetric_absLinearSMetric

/-- Application of the fixed-circle theorem on $(\mathbb{R}, \mathrm{absLinearSMetric})$:
`fCircleWitnessMap` fixes the circle of radius $2$ centered at $0$. -/
theorem isFixedFigure_circle_absLinearSMetric_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap
      (circle absLinearSMetric (0 : ℝ) (fixedRadius absLinearSMetric fCircleWitnessMap)) :=
  isJleliSametDiscContraction_fCircleWitnessMap.isFixedFigure_circle_of_isSMetric
    isSMetric_absLinearSMetric

/-- Minimal non-fixed displacement radius of `fCircleWitnessMap` under `realSqSbMetric` is
$1 / 4$. -/
theorem fixedRadius_realSqSbMetric_fCircleWitnessMap :
    fixedRadius realSqSbMetric fCircleWitnessMap = 1 / 4 := by
  have hne3 : fCircleWitnessMap 3 ≠ 3 := fCircleWitnessMap_ne_self_iff.mpr (by norm_num)
  refine le_antisymm ?_
    ((le_fixedRadius_iff_of_exists_ne isSbMetric_three_realSqSbMetric ⟨3, hne3⟩).mpr
      fun x hx ↦ ?_)
  · by_contra hlt
    let δ : ℝ := min 1 ((4 * fixedRadius realSqSbMetric fCircleWitnessMap - 1) / 3)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith [not_le.mp hlt])
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ (4 * fixedRadius realSqSbMetric fCircleWitnessMap - 1) / 3 :=
      min_le_right _ _
    have hx_gt : 2 < |2 + δ| := by rw [abs_of_pos (by linarith)]; linarith
    have hle := fixedRadius_le_of_ne isSbMetric_three_realSqSbMetric
      (fCircleWitnessMap_ne_self_iff.mpr hx_gt)
    rw [fCircleWitnessMap_of_two_lt_abs hx_gt, realSqSbMetric_diag_apply,
      show (2 + δ) - (2 + δ) / 2 = (2 + δ) / 2 by ring, abs_of_pos (by linarith)] at hle
    nlinarith
  · have hgt : 2 < |x| := fCircleWitnessMap_ne_self_iff.mp hx
    rw [fCircleWitnessMap_of_two_lt_abs hgt, realSqSbMetric_diag_apply,
      show x - x / 2 = x / 2 by ring, abs_div, abs_two]
    nlinarith [sq_abs x]

/-- Application of the fixed-disc theorem on the strict $S_b$-metric space
$(\mathbb{R}, \mathrm{realSqSbMetric})$ ($b = 3$, not an $S$-metric): `fCircleWitnessMap` fixes
the disc of radius `fixedRadius realSqSbMetric fCircleWitnessMap = 1 / 4` centered at $0$. -/
theorem isFixedFigure_disc_fixedRadius_realSqSbMetric_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap
      (disc realSqSbMetric (0 : ℝ) (fixedRadius realSqSbMetric fCircleWitnessMap)) :=
  isJleliSametDiscContraction_realSqSbMetric_fCircleWitnessMap.isFixedFigure_disc
    isSbMetric_three_realSqSbMetric

private lemma isJleliSametEllipseContraction_absLinearSMetric_fCircleWitnessMap_half :
    IsJleliSametEllipseContraction absLinearSMetric (-1 / 2 : ℝ) (1 / 2 : ℝ)
      fCircleWitnessMap := by
  refine ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num, by norm_num,
    fun x _ _ hx ↦ ?_⟩
  have hgt : 2 < |x| := fCircleWitnessMap_abs_gt_two isSMetric_absLinearSMetric.isSbMetric hx
  rw [fCircleWitnessMap_of_two_lt_abs hgt, absLinearSMetric_diag, absLinearSMetric_diag,
    absLinearSMetric_diag, show x - x / 2 = x / 2 by ring, abs_div, abs_two,
    show 2 * (|x| / 2) = |x| by ring, exp_rpow_half_eq, Real.exp_le_exp]
  have htri : |2 * x| ≤ |x - (-1 / 2 : ℝ)| + |x - 1 / 2| := by
    rw [show 2 * x = (x - (-1 / 2 : ℝ)) + (x - 1 / 2) by ring]; exact abs_add_le _ _
  rw [abs_mul, abs_two] at htri; linarith

/-- Application of the fixed-ellipse theorem on $(\mathbb{R}, \mathrm{absLinearSMetric})$ with
foci $-1 / 2$ and $1 / 2$: `fCircleWitnessMap` fixes the nonempty ellipse containing $0$. -/
theorem isFixedFigure_ellipse_absLinearSMetric_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap
        (ellipse absLinearSMetric (-1 / 2 : ℝ) (1 / 2 : ℝ)
          (fixedRadius absLinearSMetric fCircleWitnessMap)) ∧
      (0 : ℝ) ∈ ellipse absLinearSMetric (-1 / 2 : ℝ) (1 / 2 : ℝ)
        (fixedRadius absLinearSMetric fCircleWitnessMap) := by
  refine ⟨isJleliSametEllipseContraction_absLinearSMetric_fCircleWitnessMap_half
      |>.isFixedFigure_ellipse_of_isSMetric isSMetric_absLinearSMetric
        (fCircleWitnessMap_of_abs_le (by norm_num)) (fCircleWitnessMap_of_abs_le (by norm_num)),
    ?_⟩
  rw [fixedRadius_absLinearSMetric_fCircleWitnessMap, mem_ellipse_iff,
    absLinearSMetric_diag, absLinearSMetric_diag]; norm_num

private lemma isJleliSametEllipseContraction_realSqSbMetric_fCircleWitnessMap :
    IsJleliSametEllipseContraction realSqSbMetric (-1 / 2 : ℝ) (1 / 2 : ℝ)
      fCircleWitnessMap := by
  refine ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num, by norm_num,
    fun x _ _ hx ↦ ?_⟩
  have hgt : 2 < |x| := fCircleWitnessMap_abs_gt_two isSbMetric_three_realSqSbMetric hx
  rw [fCircleWitnessMap_of_two_lt_abs hgt, realSqSbMetric_diag_apply, realSqSbMetric_diag_apply,
    realSqSbMetric_diag_apply, show x - x / 2 = x / 2 by ring, abs_div, abs_two,
    exp_rpow_half_eq, Real.exp_le_exp, div_pow, sq_abs, sq_abs, sq_abs]
  nlinarith [sq_nonneg x]

/-- Application of the fixed-ellipse theorem on the strict $S_b$-metric space
$(\mathbb{R}, \mathrm{realSqSbMetric})$ ($b = 3$): `fCircleWitnessMap` fixes the nonempty
ellipse containing $1 / 2$. -/
theorem isFixedFigure_ellipse_realSqSbMetric_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap
        (ellipse realSqSbMetric (-1 / 2 : ℝ) (1 / 2 : ℝ)
          (fixedRadius realSqSbMetric fCircleWitnessMap)) ∧
      (1 / 2 : ℝ) ∈ ellipse realSqSbMetric (-1 / 2 : ℝ) (1 / 2 : ℝ)
        (fixedRadius realSqSbMetric fCircleWitnessMap) := by
  refine ⟨isJleliSametEllipseContraction_realSqSbMetric_fCircleWitnessMap.isFixedFigure_ellipse
    isSbMetric_three_realSqSbMetric (fCircleWitnessMap_of_abs_le (by norm_num))
    (fCircleWitnessMap_of_abs_le (by norm_num)), ?_⟩
  rw [fixedRadius_realSqSbMetric_fCircleWitnessMap, mem_ellipse_iff,
    realSqSbMetric_diag_apply, realSqSbMetric_diag_apply]; norm_num

/-- Minimal non-fixed displacement radius of `halfStepWitnessMap` under `absLinearSMetric` is
$1$. -/
theorem fixedRadius_absLinearSMetric_halfStepWitnessMap :
    fixedRadius absLinearSMetric halfStepWitnessMap = 1 := by
  rw [fixedRadius_eq_of_unique_ne absLinearSMetric (halfStepWitnessMap_ne_self_iff.mpr rfl)
    fun _ ↦ halfStepWitnessMap_of_ne, halfStepWitnessMap_two, absLinearSMetric_diag]; norm_num

/-- Minimal non-fixed displacement radius of `halfStepWitnessMap` under `realSqSbMetric` is
$1 / 16$. -/
theorem fixedRadius_realSqSbMetric_halfStepWitnessMap :
    fixedRadius realSqSbMetric halfStepWitnessMap = 1 / 16 := by
  rw [fixedRadius_eq_of_unique_ne realSqSbMetric (halfStepWitnessMap_ne_self_iff.mpr rfl)
    fun _ ↦ halfStepWitnessMap_of_ne, halfStepWitnessMap_two, realSqSbMetric_diag_apply]; norm_num

/-- Applications of the fixed-hyperbola, fixed-Cassini, and fixed-Apollonius theorems to
`halfStepWitnessMap` on $(\mathbb{R}, \mathrm{absLinearSMetric})$ with foci $0$ and $1$, together
with explicit nonemptiness witnesses on each figure at $r = 1$. -/
theorem isFixedFigure_figures_absLinearSMetric_halfStepWitnessMap :
    IsFixedFigure halfStepWitnessMap
        (hyperbola absLinearSMetric 0 1 (fixedRadius absLinearSMetric halfStepWitnessMap)) ∧
      (1 / 4 : ℝ) ∈ hyperbola absLinearSMetric 0 1
        (fixedRadius absLinearSMetric halfStepWitnessMap) ∧
      IsFixedFigure halfStepWitnessMap
        (cassiniCurve absLinearSMetric 0 1 (fixedRadius absLinearSMetric halfStepWitnessMap)) ∧
      (1 / 2 : ℝ) ∈ cassiniCurve absLinearSMetric 0 1
        (fixedRadius absLinearSMetric halfStepWitnessMap) ∧
      IsFixedFigure halfStepWitnessMap
        (apolloniusCircle absLinearSMetric 0 1
          (fixedRadius absLinearSMetric halfStepWitnessMap)) ∧
      (1 / 2 : ℝ) ∈ apolloniusCircle absLinearSMetric 0 1
        (fixedRadius absLinearSMetric halfStepWitnessMap) := by
  have hf0 : halfStepWitnessMap 0 = 0 := halfStepWitnessMap_of_ne (by norm_num)
  have hf1 : halfStepWitnessMap 1 = 1 := halfStepWitnessMap_of_ne (by norm_num)
  have hrpos : 0 < fixedRadius absLinearSMetric halfStepWitnessMap := by
    rw [fixedRadius_absLinearSMetric_halfStepWitnessMap]; norm_num
  refine ⟨isJleliSametHyperbolaContraction_halfStepWitnessMap.isFixedFigure_hyperbola_of_isSMetric
      isSMetric_absLinearSMetric hf0 hf1 hrpos, ?_,
    isJleliSametCassiniContraction_halfStepWitnessMap.isFixedFigure_cassiniCurve_of_isSMetric
      isSMetric_absLinearSMetric hf0 hf1, ?_,
    isJleliSametApolloniusContraction_halfStepWitnessMap.isFixedFigure_apolloniusCircle_of_isSMetric
      isSMetric_absLinearSMetric hf0, ?_⟩
  · rw [fixedRadius_absLinearSMetric_halfStepWitnessMap, mem_hyperbola_iff,
      absLinearSMetric_diag, absLinearSMetric_diag]; norm_num
  · rw [fixedRadius_absLinearSMetric_halfStepWitnessMap, mem_cassiniCurve_iff,
      absLinearSMetric_diag, absLinearSMetric_diag]; norm_num
  · rw [fixedRadius_absLinearSMetric_halfStepWitnessMap, mem_apolloniusCircle_iff,
      absLinearSMetric_diag, absLinearSMetric_diag]; norm_num

/-- Applications of the fixed-hyperbola, fixed-Cassini, and fixed-Apollonius theorems to
`halfStepWitnessMap` on the strict $S_b$-metric space $(\mathbb{R}, \mathrm{realSqSbMetric})$
($b = 3$) with foci $0$ and $1$, together with nonemptiness of each fixed figure at
$r = 1 / 16$. -/
theorem isFixedFigure_figures_realSqSbMetric_halfStepWitnessMap :
    IsFixedFigure halfStepWitnessMap
        (hyperbola realSqSbMetric 0 1 (fixedRadius realSqSbMetric halfStepWitnessMap)) ∧
      (3 / 8 : ℝ) ∈ hyperbola realSqSbMetric 0 1
        (fixedRadius realSqSbMetric halfStepWitnessMap) ∧
      IsFixedFigure halfStepWitnessMap
        (cassiniCurve realSqSbMetric 0 1 (fixedRadius realSqSbMetric halfStepWitnessMap)) ∧
      (cassiniCurve realSqSbMetric 0 1
        (fixedRadius realSqSbMetric halfStepWitnessMap)).Nonempty ∧
      IsFixedFigure halfStepWitnessMap
        (apolloniusCircle realSqSbMetric 0 1
          (fixedRadius realSqSbMetric halfStepWitnessMap)) ∧
      (1 / 5 : ℝ) ∈ apolloniusCircle realSqSbMetric 0 1
        (fixedRadius realSqSbMetric halfStepWitnessMap) := by
  have hf0 : halfStepWitnessMap 0 = 0 := halfStepWitnessMap_of_ne (by norm_num)
  have hf1 : halfStepWitnessMap 1 = 1 := halfStepWitnessMap_of_ne (by norm_num)
  have hrpos : 0 < fixedRadius realSqSbMetric halfStepWitnessMap := by
    rw [fixedRadius_realSqSbMetric_halfStepWitnessMap]; norm_num
  refine ⟨isJleliSametHyperbolaContraction_realSqSbMetric_halfStepWitnessMap.isFixedFigure_hyperbola
      isSbMetric_three_realSqSbMetric hf0 hf1 hrpos, ?_,
    isJleliSametCassiniContraction_realSqSbMetric_halfStepWitnessMap.isFixedFigure_cassiniCurve
      isSbMetric_three_realSqSbMetric hf0 hf1, ?_,
    isJleliSametApolloniusContraction_realSqSbMetric_halfStepWitnessMap
      |>.isFixedFigure_apolloniusCircle isSbMetric_three_realSqSbMetric hf0, ?_⟩
  · rw [fixedRadius_realSqSbMetric_halfStepWitnessMap, mem_hyperbola_iff,
      realSqSbMetric_diag_apply, realSqSbMetric_diag_apply]; norm_num
  · rw [fixedRadius_realSqSbMetric_halfStepWitnessMap]
    let g : ℝ → ℝ := fun x ↦ (1 / 4 * (x - 0) ^ 2) * (1 / 4 * (x - 1) ^ 2)
    have hg_cont : Continuous g := by fun_prop
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hg_cont.continuousOn
      ⟨(by dsimp [g]; norm_num : g 1 ≤ 1 / 16), (by dsimp [g]; norm_num : 1 / 16 ≤ g 2)⟩
    refine ⟨x, mem_cassiniCurve_iff.mpr ?_⟩
    rw [realSqSbMetric_diag_apply, realSqSbMetric_diag_apply]
    simpa only [sq_abs] using hx
  · rw [fixedRadius_realSqSbMetric_halfStepWitnessMap, mem_apolloniusCircle_iff,
      realSqSbMetric_diag_apply, realSqSbMetric_diag_apply]; norm_num

end ConcreteApplications

/-! ### Sharpness and Boundary Counterexamples -/

section SharpnessWitnesses

private lemma fixedRadius_absLinearSMetric_eq_zero_of_seq {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hne : ∀ n : ℕ, f (a n) ≠ a n)
    (hval : ∀ n : ℕ, absLinearSMetric (a n) (a n) (f (a n)) = 1 / ((n : ℝ) + 2)) :
    fixedRadius absLinearSMetric f = 0 := by
  refine le_antisymm ?_ (isSMetric_absLinearSMetric.isSbMetric.fixedRadius_nonneg _)
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.mp hlt)
  have hle := fixedRadius_le_of_ne isSMetric_absLinearSMetric.isSbMetric (hne n)
  rw [hval n] at hle
  have hmono : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- Witness map on $\mathbb{R}$ sending $0 \mapsto 1$, $1 / (n + 2) \mapsto 1 / (2 (n + 2))$ for
each $n \in \mathbb{N}$, and fixing all other points. Under `absLinearSMetric`, it shows that the
strict positivity hypothesis $0 < \mathrm{fixedRadius}\,S\,f$ in the fixed-hyperbola theorem
cannot be omitted. -/
noncomputable def hyperbolaZeroRadiusCounterexample (x : ℝ) : ℝ :=
  @ite _ (x = 0) (Classical.propDecidable _) 1
    (@ite _ (∃ n : ℕ, x = 1 / ((n : ℝ) + 2)) (Classical.propDecidable _) (x / 2) x)

/-- Definitional unfolding of `Papers.arxiv_2108_03516.hyperbolaZeroRadiusCounterexample`. -/
lemma hyperbolaZeroRadiusCounterexample_def (x : ℝ) :
    hyperbolaZeroRadiusCounterexample x =
      @ite _ (x = 0) (Classical.propDecidable _) 1
        (@ite _ (∃ n : ℕ, x = 1 / ((n : ℝ) + 2)) (Classical.propDecidable _) (x / 2) x) := rfl

@[scoped simp]
lemma hyperbolaZeroRadiusCounterexample_zero : hyperbolaZeroRadiusCounterexample 0 = 1 := by
  simp [hyperbolaZeroRadiusCounterexample_def]

lemma hyperbolaZeroRadiusCounterexample_inv (n : ℕ) :
    hyperbolaZeroRadiusCounterexample (1 / ((n : ℝ) + 2)) = 1 / (2 * ((n : ℝ) + 2)) := by
  rw [hyperbolaZeroRadiusCounterexample_def]; split_ifs with h0 hex
  · exact absurd h0 (by positivity)
  · field_simp
  · exact absurd ⟨n, rfl⟩ hex

lemma hyperbolaZeroRadiusCounterexample_of_ne {x : ℝ} (hx0 : x ≠ 0)
    (hxn : ∀ n : ℕ, x ≠ 1 / ((n : ℝ) + 2)) : hyperbolaZeroRadiusCounterexample x = x := by
  rw [hyperbolaZeroRadiusCounterexample_def]; split_ifs with h0 hex
  · exact absurd h0 hx0
  · obtain ⟨n, hn⟩ := hex; exact absurd hn (hxn n)
  · rfl

lemma hyperbolaZeroRadiusCounterexample_neg_one : hyperbolaZeroRadiusCounterexample (-1) = -1 :=
  hyperbolaZeroRadiusCounterexample_of_ne (by norm_num) fun n h ↦ by
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]

lemma hyperbolaZeroRadiusCounterexample_one : hyperbolaZeroRadiusCounterexample 1 = 1 :=
  hyperbolaZeroRadiusCounterexample_of_ne (by norm_num) fun n h ↦ by
    have hlt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

lemma hyperbolaZeroRadiusCounterexample_ne_self_iff {x : ℝ} :
    hyperbolaZeroRadiusCounterexample x ≠ x ↔ x = 0 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 2) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hex : ∃ n : ℕ, x = 1 / ((n : ℝ) + 2)
    · obtain ⟨n, rfl⟩ := hex
      rw [hyperbolaZeroRadiusCounterexample_inv n]
      refine ⟨fun _ ↦ Or.inr ⟨n, rfl⟩, fun _ heq ↦ ?_⟩
      field_simp at heq; linarith
    · rw [hyperbolaZeroRadiusCounterexample_of_ne hx0 (not_exists.mp hex)]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (not_or.mpr ⟨hx0, hex⟩)⟩

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `hyperbolaZeroRadiusCounterexample` is a
Jleli–Samet hyperbola contraction with foci $-1$ and $1$, using `Real.exp` and $\alpha = 1 / 2$. -/
theorem isJleliSametHyperbolaContractionAt_hyperbolaZeroRadiusCounterexample :
    IsJleliSametHyperbolaContractionAt absLinearSMetric Real.exp (1 / 2) (-1 : ℝ) (1 : ℝ)
      hyperbolaZeroRadiusCounterexample := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hs hdiff ↦ ?_⟩
  have hne : hyperbolaZeroRadiusCounterexample x ≠ x := fun heq ↦ by
    rw [heq, isSMetric_absLinearSMetric.isSbMetric.self x] at hs; exact (lt_irrefl 0 hs).elim
  rcases hyperbolaZeroRadiusCounterexample_ne_self_iff.mp hne with rfl | ⟨n, rfl⟩
  · rw [absLinearSMetric_diag, absLinearSMetric_diag] at hdiff; norm_num at hdiff
  · let t : ℝ := 1 / ((n : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt1 : t < 1 := by
      dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : hyperbolaZeroRadiusCounterexample t = t / 2 := by
      dsimp [t]; rw [hyperbolaZeroRadiusCounterexample_inv n]; field_simp
    have h1 : |t - t / 2| = t / 2 := by
      rw [show t - t / 2 = t / 2 by ring, abs_of_pos (by linarith)]
    have h2 : |t - (-1 : ℝ)| = t + 1 := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]
    have h3 : |t - 1| = -(t - 1) := abs_of_neg (sub_neg.mpr ht_lt1)
    change Real.exp (absLinearSMetric t t (hyperbolaZeroRadiusCounterexample t)) ≤
      Real.exp |absLinearSMetric t t (-1) - absLinearSMetric t t 1| ^ (1 / 2 : ℝ)
    rw [hinv, absLinearSMetric_diag, absLinearSMetric_diag, absLinearSMetric_diag,
      h1, h2, h3, show 2 * (t + 1) - 2 * -(t - 1) = 4 * t by ring,
      abs_of_pos (by linarith), exp_rpow_half_eq, Real.exp_le_exp]
    linarith

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `hyperbolaZeroRadiusCounterexample` is a
Jleli–Samet hyperbola contraction with foci $-1$ and $1$. -/
theorem isJleliSametHyperbolaContraction_hyperbolaZeroRadiusCounterexample :
    IsJleliSametHyperbolaContraction absLinearSMetric (-1 : ℝ) (1 : ℝ)
      hyperbolaZeroRadiusCounterexample :=
  isJleliSametHyperbolaContractionAt_hyperbolaZeroRadiusCounterexample
    |>.isJleliSametHyperbolaContraction

/-- The minimal non-fixed displacement radius of `hyperbolaZeroRadiusCounterexample` under
`absLinearSMetric` is $0$. -/
theorem fixedRadius_absLinearSMetric_hyperbolaZeroRadiusCounterexample :
    fixedRadius absLinearSMetric hyperbolaZeroRadiusCounterexample = 0 := by
  refine fixedRadius_absLinearSMetric_eq_zero_of_seq
    (fun n ↦ hyperbolaZeroRadiusCounterexample_ne_self_iff.mpr (Or.inr ⟨n, rfl⟩)) fun n ↦ ?_
  rw [hyperbolaZeroRadiusCounterexample_inv n, absLinearSMetric_diag]
  have hsub : 1 / ((n : ℝ) + 2) - 1 / (2 * ((n : ℝ) + 2)) = 1 / (2 * ((n : ℝ) + 2)) := by
    field_simp; ring
  rw [hsub, abs_of_pos (by positivity)]; field_simp

/-- Sharpness of $0 < \mathrm{fixedRadius}\,S\,f$ in the fixed-hyperbola theorem:
`hyperbolaZeroRadiusCounterexample` satisfies every other hypothesis with foci $-1$ and $1$ on
$(\mathbb{R}, \mathrm{absLinearSMetric})$ and has minimal non-fixed displacement radius $0$, yet
fails to fix $0 \in H_0^S(-1, 1)$. -/
theorem not_isFixedFigure_hyperbola_hyperbolaZeroRadiusCounterexample :
    IsJleliSametHyperbolaContraction absLinearSMetric (-1 : ℝ) (1 : ℝ)
        hyperbolaZeroRadiusCounterexample ∧
      hyperbolaZeroRadiusCounterexample (-1) = -1 ∧
      hyperbolaZeroRadiusCounterexample 1 = 1 ∧
      fixedRadius absLinearSMetric hyperbolaZeroRadiusCounterexample = 0 ∧
      ¬ IsFixedFigure hyperbolaZeroRadiusCounterexample
        (hyperbola absLinearSMetric (-1 : ℝ) (1 : ℝ)
          (fixedRadius absLinearSMetric hyperbolaZeroRadiusCounterexample)) := by
  refine ⟨isJleliSametHyperbolaContraction_hyperbolaZeroRadiusCounterexample,
    hyperbolaZeroRadiusCounterexample_neg_one, hyperbolaZeroRadiusCounterexample_one,
    fixedRadius_absLinearSMetric_hyperbolaZeroRadiusCounterexample, fun hfix ↦ ?_⟩
  rw [fixedRadius_absLinearSMetric_hyperbolaZeroRadiusCounterexample] at hfix
  have h0 := hfix.apply_eq (x := (0 : ℝ)) (by
    rw [mem_hyperbola_iff, absLinearSMetric_diag, absLinearSMetric_diag]; norm_num)
  rw [hyperbolaZeroRadiusCounterexample_zero] at h0; norm_num at h0

/-- Map on $\mathbb{R}$ sending $0 \mapsto 1$ and fixing every $x \ne 0$, showing sharpness of the
fixed-focus hypothesis $f(x_1) = x_1$ in the fixed-ellipse and fixed-hyperbola theorems. -/
noncomputable def focusShiftCounterexample (x : ℝ) : ℝ :=
  @ite _ (x = 0) (Classical.propDecidable _) 1 x

/-- Definitional unfolding of `Papers.arxiv_2108_03516.focusShiftCounterexample`. -/
lemma focusShiftCounterexample_def (x : ℝ) :
    focusShiftCounterexample x = @ite _ (x = 0) (Classical.propDecidable _) 1 x := rfl

@[scoped simp] lemma focusShiftCounterexample_zero : focusShiftCounterexample 0 = 1 := by
  simp [focusShiftCounterexample_def]

lemma focusShiftCounterexample_of_ne {x : ℝ} (hx : x ≠ 0) : focusShiftCounterexample x = x := by
  simp [focusShiftCounterexample_def, hx]

lemma focusShiftCounterexample_ne_self_iff {x : ℝ} : focusShiftCounterexample x ≠ x ↔ x = 0 := by
  by_cases hx : x = 0
  · rw [hx, focusShiftCounterexample_zero]; exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩
  · rw [focusShiftCounterexample_of_ne hx]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩

/-- Minimal non-fixed displacement radius of `focusShiftCounterexample` under `absLinearSMetric`
is $2$. -/
theorem fixedRadius_absLinearSMetric_focusShiftCounterexample :
    fixedRadius absLinearSMetric focusShiftCounterexample = 2 := by
  rw [fixedRadius_eq_of_unique_ne absLinearSMetric (focusShiftCounterexample_ne_self_iff.mpr rfl)
    fun _ ↦ focusShiftCounterexample_of_ne, focusShiftCounterexample_zero, absLinearSMetric_diag]
  norm_num

/-- Sharpness of $f(x_1) = x_1$ in the fixed-ellipse theorem: `focusShiftCounterexample` is a
Jleli–Samet ellipse contraction with foci $0$ and $1$ fixing $x_2 = 1$, yet fails to fix the
ellipse of radius `fixedRadius absLinearSMetric focusShiftCounterexample = 2`. -/
theorem not_isFixedFigure_ellipse_without_fixed_foci :
    ∃ f : ℝ → ℝ,
      IsJleliSametEllipseContraction absLinearSMetric (0 : ℝ) (1 : ℝ) f ∧
      f 1 = 1 ∧
      0 < fixedRadius absLinearSMetric f ∧
      ¬ IsFixedFigure f (ellipse absLinearSMetric (0 : ℝ) (1 : ℝ)
        (fixedRadius absLinearSMetric f)) := by
  refine ⟨focusShiftCounterexample, ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num,
    by norm_num, fun x hx0 _ hs ↦ ?_⟩, focusShiftCounterexample_of_ne (by norm_num), ?_, ?_⟩
  · rw [focusShiftCounterexample_of_ne hx0, isSMetric_absLinearSMetric.isSbMetric.self x] at hs
    exact (lt_irrefl 0 hs).elim
  · rw [fixedRadius_absLinearSMetric_focusShiftCounterexample]; norm_num
  · intro hfix
    rw [fixedRadius_absLinearSMetric_focusShiftCounterexample] at hfix
    have h0 := hfix.apply_eq (x := (0 : ℝ)) (by
      rw [mem_ellipse_iff, absLinearSMetric_diag, absLinearSMetric_diag]; norm_num)
    rw [focusShiftCounterexample_zero] at h0; norm_num at h0

/-- Sharpness of $f(x_1) = x_1$ in the fixed-hyperbola theorem: `focusShiftCounterexample` is a
Jleli–Samet hyperbola contraction with foci $0$ and $1$ fixing $x_2 = 1$ and having positive
`fixedRadius = 2`, yet fails to fix the hyperbola of radius $2$. -/
theorem not_isFixedFigure_hyperbola_without_fixed_foci :
    ∃ f : ℝ → ℝ,
      IsJleliSametHyperbolaContraction absLinearSMetric (0 : ℝ) (1 : ℝ) f ∧
      f 1 = 1 ∧
      0 < fixedRadius absLinearSMetric f ∧
      ¬ IsFixedFigure f (hyperbola absLinearSMetric (0 : ℝ) (1 : ℝ)
        (fixedRadius absLinearSMetric f)) := by
  refine ⟨focusShiftCounterexample, ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num,
    by norm_num, fun x hx0 _ hs _ ↦ ?_⟩, focusShiftCounterexample_of_ne (by norm_num), ?_, ?_⟩
  · rw [focusShiftCounterexample_of_ne hx0, isSMetric_absLinearSMetric.isSbMetric.self x] at hs
    exact (lt_irrefl 0 hs).elim
  · rw [fixedRadius_absLinearSMetric_focusShiftCounterexample]; norm_num
  · intro hfix
    rw [fixedRadius_absLinearSMetric_focusShiftCounterexample] at hfix
    have h0 := hfix.apply_eq (x := (0 : ℝ)) (by
      rw [mem_hyperbola_iff, absLinearSMetric_diag, absLinearSMetric_diag]; norm_num)
    rw [focusShiftCounterexample_zero] at h0; norm_num at h0

/-- Sharpness of $f(x_1) = x_1$ in the fixed-Cassini-curve theorem:
`hyperbolaZeroRadiusCounterexample` is a Jleli–Samet Cassini contraction with foci $0$ and $1$
fixing $x_2 = 1$, yet fails to fix the Cassini curve of radius $0$. -/
theorem not_isFixedFigure_cassiniCurve_without_fixed_foci :
    ∃ f : ℝ → ℝ,
      IsJleliSametCassiniContraction absLinearSMetric (0 : ℝ) (1 : ℝ) f ∧
      f 1 = 1 ∧
      ¬ IsFixedFigure f (cassiniCurve absLinearSMetric (0 : ℝ) (1 : ℝ)
        (fixedRadius absLinearSMetric f)) := by
  refine ⟨hyperbolaZeroRadiusCounterexample,
    ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num, by norm_num,
      fun x hx0 _ hs ↦ ?_⟩, hyperbolaZeroRadiusCounterexample_one, ?_⟩
  · have hne : hyperbolaZeroRadiusCounterexample x ≠ x := fun heq ↦ by
      rw [heq, isSMetric_absLinearSMetric.isSbMetric.self x] at hs; exact (lt_irrefl 0 hs).elim
    rcases hyperbolaZeroRadiusCounterexample_ne_self_iff.mp hne with rfl | ⟨n, rfl⟩
    · exact absurd rfl hx0
    · let t : ℝ := 1 / ((n : ℝ) + 2)
      have ht_pos : 0 < t := by positivity
      have ht_half : t ≤ 1 / 2 := by
        dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hinv : hyperbolaZeroRadiusCounterexample t = t / 2 := by
        dsimp [t]; rw [hyperbolaZeroRadiusCounterexample_inv n]; field_simp
      change Real.exp (absLinearSMetric t t (hyperbolaZeroRadiusCounterexample t)) ≤
        Real.exp (absLinearSMetric t t 0 * absLinearSMetric t t 1) ^ (1 / 2 : ℝ)
      rw [hinv, absLinearSMetric_diag, absLinearSMetric_diag, absLinearSMetric_diag,
        show t - t / 2 = t / 2 by ring, abs_of_pos (by linarith), sub_zero, abs_of_pos ht_pos,
        abs_of_neg (by linarith : t - 1 < 0), exp_rpow_half_eq, Real.exp_le_exp]
      have hprod : 2 * t ≤ 2 * t * (2 * -(t - 1)) := by nlinarith
      linarith
  · intro hfix
    rw [fixedRadius_absLinearSMetric_hyperbolaZeroRadiusCounterexample] at hfix
    have h0 := hfix.apply_eq (by
      rw [mem_cassiniCurve_iff, absLinearSMetric_diag, sub_self, abs_zero, mul_zero, zero_mul])
    rw [hyperbolaZeroRadiusCounterexample_zero] at h0; norm_num at h0

/-- Sharpness of $f(x_1) = x_1$ in the fixed-Apollonius-circle theorem: the map sending
$0 \mapsto 1$, $1 - 1 / (n + 2) \mapsto 1 - 1 / (2 (n + 2))$, and fixing all other points is a
Jleli–Samet Apollonius contraction with foci $0$ and $1$ fixing $x_2 = 1$, yet fails to fix the
Apollonius circle of radius $0$. -/
theorem not_isFixedFigure_apolloniusCircle_without_fixed_foci :
    ∃ f : ℝ → ℝ,
      IsJleliSametApolloniusContraction absLinearSMetric (0 : ℝ) (1 : ℝ) f ∧
      f 1 = 1 ∧
      ¬ IsFixedFigure f (apolloniusCircle absLinearSMetric (0 : ℝ) (1 : ℝ)
        (fixedRadius absLinearSMetric f)) := by
  let f : ℝ → ℝ := fun x ↦ @ite _ (x = 0) (Classical.propDecidable _) 1
    (@ite _ (∃ n : ℕ, x = 1 - 1 / ((n : ℝ) + 2)) (Classical.propDecidable _) ((x + 1) / 2) x)
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = 1 := by
    dsimp [f]; split_ifs with h0 hex
    · norm_num at h0
    · obtain ⟨n, hn⟩ := hex; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    · rfl
  have hpt : ∀ n : ℕ, f (1 - 1 / ((n : ℝ) + 2)) = 1 - 1 / (2 * ((n : ℝ) + 2)) := fun n ↦ by
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp [f]; split_ifs with h0 hex
    · linarith
    · field_simp; ring
    · exact absurd ⟨n, rfl⟩ hex
  have hcases : ∀ x : ℝ, f x ≠ x → x = 0 ∨ ∃ n : ℕ, x = 1 - 1 / ((n : ℝ) + 2) := fun x hx ↦ by
    by_contra hnot
    obtain ⟨hx0, hex⟩ := not_or.mp hnot
    apply hx; dsimp [f]; split_ifs; rfl
  have hfr : fixedRadius absLinearSMetric f = 0 := by
    refine fixedRadius_absLinearSMetric_eq_zero_of_seq (a := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2))
      (fun n heq ↦ ?_) fun n ↦ ?_
    · rw [hpt n] at heq; field_simp at heq; linarith
    · rw [absLinearSMetric_diag, hpt n]
      have hsub : (1 - 1 / ((n : ℝ) + 2)) - (1 - 1 / (2 * ((n : ℝ) + 2))) =
          -(1 / (2 * ((n : ℝ) + 2))) := by field_simp; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]; field_simp
  refine ⟨f, ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num, by norm_num,
      fun x hx0 _ hs ↦ ?_⟩, hf1, fun hfix ↦ ?_⟩
  · have hne : f x ≠ x := fun heq ↦ by
      rw [heq, isSMetric_absLinearSMetric.isSbMetric.self x] at hs; exact (lt_irrefl 0 hs).elim
    rcases hcases x hne with rfl | ⟨n, rfl⟩
    · exact absurd rfl hx0
    · let t : ℝ := 1 / ((n : ℝ) + 2)
      have ht_pos : 0 < t := by positivity
      have ht_half : t ≤ 1 / 2 := by
        dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpt' : f (1 - t) = 1 - t / 2 := by dsimp [t]; rw [hpt n]; field_simp
      change Real.exp (absLinearSMetric (1 - t) (1 - t) (f (1 - t))) ≤
        Real.exp (absLinearSMetric (1 - t) (1 - t) 0 / absLinearSMetric (1 - t) (1 - t) 1) ^
          (1 / 2 : ℝ)
      rw [hpt', absLinearSMetric_diag, absLinearSMetric_diag, absLinearSMetric_diag,
        show (1 - t) - (1 - t / 2) = -(t / 2) by ring, abs_neg, abs_of_pos (by linarith),
        sub_zero, abs_of_pos (by linarith : 0 < 1 - t),
        show (1 - t) - 1 = -t by ring, abs_neg, abs_of_pos ht_pos,
        exp_rpow_half_eq, Real.exp_le_exp]
      have hratio : 1 ≤ (2 * (1 - t)) / (2 * t) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
  · rw [hfr] at hfix
    have h0 := hfix.apply_eq (x := (0 : ℝ)) (by
      rw [mem_apolloniusCircle_iff, absLinearSMetric_diag, sub_self, abs_zero, mul_zero, zero_div]
      exact ⟨by norm_num, rfl⟩)
    rw [hf0] at h0; norm_num at h0

/-- Witness showing that $f(x_2) = x_2$ is superfluous in the fixed-Apollonius-circle theorem:
on $(\mathbb{R}, \mathrm{absLinearSMetric})$ with foci $0$ and $1$, the map moving only $1$ to $0$
is a Jleli–Samet Apollonius contraction with $f(0) = 0$, $f(1) \ne 1$, and a nonempty fixed
Apollonius circle containing $2 / 3$. -/
theorem exists_isFixedFigure_apolloniusCircle_not_apply_snd :
    ∃ f : ℝ → ℝ,
      IsJleliSametApolloniusContraction absLinearSMetric (0 : ℝ) (1 : ℝ) f ∧
      f 0 = 0 ∧ f 1 ≠ 1 ∧
      IsFixedFigure f (apolloniusCircle absLinearSMetric (0 : ℝ) (1 : ℝ)
        (fixedRadius absLinearSMetric f)) ∧
      (2 / 3 : ℝ) ∈ apolloniusCircle absLinearSMetric (0 : ℝ) (1 : ℝ)
        (fixedRadius absLinearSMetric f) := by
  let f : ℝ → ℝ := fun x ↦ @ite _ (x = 1) (Classical.propDecidable _) 0 x
  have hf1 : f 1 = 0 := by simp [f]
  have hfne : ∀ x : ℝ, x ≠ 1 → f x = x := fun x hx ↦ by simp [f, hx]
  have hcontr : IsJleliSametApolloniusContraction absLinearSMetric (0 : ℝ) (1 : ℝ) f := by
    refine ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num, by norm_num,
      fun x _ hx1 hs ↦ ?_⟩
    rw [hfne x hx1, isSMetric_absLinearSMetric.isSbMetric.self x] at hs
    exact (lt_irrefl 0 hs).elim
  have hfr : fixedRadius absLinearSMetric f = 2 := by
    rw [fixedRadius_eq_of_unique_ne absLinearSMetric (a := (1 : ℝ)) (by rw [hf1]; norm_num) hfne,
      hf1, absLinearSMetric_diag]
    norm_num
  refine ⟨f, hcontr, hfne 0 (by norm_num), by rw [hf1]; norm_num,
    hcontr.isFixedFigure_apolloniusCircle_of_isSMetric isSMetric_absLinearSMetric
      (hfne 0 (by norm_num)), ?_⟩
  rw [hfr, mem_apolloniusCircle_iff, absLinearSMetric_diag, absLinearSMetric_diag]; norm_num

end SharpnessWitnesses

end Papers.arxiv_2108_03516
