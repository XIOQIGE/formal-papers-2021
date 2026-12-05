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

public import PaperLib.Topology.MetricSpace.SbMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.SbMetricSpace.FixedFigure

/-!
# Jleli–Samet Fixed-Figure Contractions on $S_b$-Metric Spaces

This module formalizes the five Jleli–Samet fixed-figure contraction predicates on an $S_b$-metric
space $(X, S)$ introduced by Aytimur and Taş (`arXiv:2108.03516v1`):

1. **Disc contractions (`Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt`,
   `Papers.arxiv_2108_03516.IsJleliSametDiscContraction`)**: contraction toward $S(x, x, x_0)$
   with explicit domain guard $0 < S(x, x, x_0)$ so the auxiliary function $\varphi$ stays on
   $(0, \infty)$ even at $x = x_0$, together with the `.of_ne_center` constructor under
   `IsSbMetric b S` and $f(x_0) = x_0$.
2. **Ellipse contractions (`Papers.arxiv_2108_03516.IsJleliSametEllipseContractionAt`,
   `Papers.arxiv_2108_03516.IsJleliSametEllipseContraction`)**: contraction toward
   $S(x, x, x_1) + S(x, x, x_2)$ for $x \notin \{x_1, x_2\}$.
3. **Hyperbola contractions (`Papers.arxiv_2108_03516.IsJleliSametHyperbolaContractionAt`,
   `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction`)**: contraction toward
   $|S(x, x, x_1) - S(x, x, x_2)|$ for $x \notin \{x_1, x_2\}$ guarded by
   $0 < |S(x, x, x_1) - S(x, x, x_2)|$, together with the `.of_unconditional` constructor.
4. **Cassini curve contractions (`Papers.arxiv_2108_03516.IsJleliSametCassiniContractionAt`,
   `Papers.arxiv_2108_03516.IsJleliSametCassiniContraction`)**: contraction toward
   $S(x, x, x_1) S(x, x, x_2)$ for $x \notin \{x_1, x_2\}$.
5. **Apollonius circle contractions (`Papers.arxiv_2108_03516.IsJleliSametApolloniusContractionAt`,
   `Papers.arxiv_2108_03516.IsJleliSametApolloniusContraction`)**: contraction toward
   $S(x, x, x_1) / S(x, x, x_2)$ for $x \notin \{x_1, x_2\}$.

Each predicate is equipped with `_def`, `@[scoped grind =] *_iff`, field projections, congruence
on $(0, \infty)$ (under `IsSbMetric b S` where strict positivity of the figure quantity relies on
the $S_b$-metric axioms), map/metric extensionality, identity-map satisfaction, nontrivial positive
witnesses (`fCircleWitnessMap` and `halfStepWitnessMap`), and concrete negative witnesses on
$(\mathbb{R}, \mathrm{absLinearSMetric})$ and $(\mathbb{R}, \mathrm{realSqSbMetric})$.

## Main declarations

- `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt.of_ne_center`,
  `Papers.arxiv_2108_03516.IsJleliSametDiscContraction.of_ne_center`.
- `Papers.arxiv_2108_03516.IsJleliSametEllipseContractionAt`,
  `Papers.arxiv_2108_03516.IsJleliSametEllipseContraction`.
- `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContractionAt`,
  `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction`,
  `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContractionAt.of_unconditional`,
  `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction.of_unconditional`.
- `Papers.arxiv_2108_03516.IsJleliSametCassiniContractionAt`,
  `Papers.arxiv_2108_03516.IsJleliSametCassiniContraction`.
- `Papers.arxiv_2108_03516.IsJleliSametApolloniusContractionAt`,
  `Papers.arxiv_2108_03516.IsJleliSametApolloniusContraction`.
- Positive witnesses `Papers.arxiv_2108_03516.isJleliSametDiscContractionAt_id`,
  `Papers.arxiv_2108_03516.isJleliSametEllipseContractionAt_id`,
  `Papers.arxiv_2108_03516.isJleliSametHyperbolaContractionAt_id`,
  `Papers.arxiv_2108_03516.isJleliSametCassiniContractionAt_id`,
  `Papers.arxiv_2108_03516.isJleliSametApolloniusContractionAt_id`,
  `Papers.arxiv_2108_03516.isJleliSametDiscContraction_fCircleWitnessMap`,
  `Papers.arxiv_2108_03516.halfStepWitnessMap`, and negative witnesses
  `Papers.arxiv_2108_03516.not_isJleliSametDiscContraction_add_one`,
  `Papers.arxiv_2108_03516.not_isJleliSametDiscContraction_add_one_realSqSbMetric`,
  `Papers.arxiv_2108_03516.not_isJleliSametEllipseContraction_add_one`,
  `Papers.arxiv_2108_03516.not_isJleliSametEllipseContraction_four_mul_add_one`,
  `Papers.arxiv_2108_03516.not_isJleliSametHyperbolaContraction_add_one`,
  `Papers.arxiv_2108_03516.not_isJleliSametCassiniContraction_add_one`,
  `Papers.arxiv_2108_03516.not_isJleliSametApolloniusContraction_add_one`.

## Source correspondence

- `fixed_figure_Sb_metric.tex` (`arXiv:2108.03516v1`):
  - Definition 2.3 (lines 483–496): `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt`,
    `Papers.arxiv_2108_03516.IsJleliSametDiscContraction`.
  - Definition 2.4 (lines 555–570): `Papers.arxiv_2108_03516.IsJleliSametEllipseContractionAt`,
    `Papers.arxiv_2108_03516.IsJleliSametEllipseContraction`.
  - Definition 2.5 (lines 612–628): `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContractionAt`,
    `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction`.
  - Definition 2.6 (lines 660–675): `Papers.arxiv_2108_03516.IsJleliSametCassiniContractionAt`,
    `Papers.arxiv_2108_03516.IsJleliSametCassiniContraction`.
  - Definition 2.7 (lines 717–732): `Papers.arxiv_2108_03516.IsJleliSametApolloniusContractionAt`,
    `Papers.arxiv_2108_03516.IsJleliSametApolloniusContraction`.
-/

@[expose] public section

namespace Papers.arxiv_2108_03516

open PaperLib
open Set SbMetric

private lemma not_le_rpow_of_le {φ : ℝ → ℝ} {α a b : ℝ} (hφ : IsJleliSametFunction φ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (ha : 0 < a) (hab : a ≤ b) (hle : φ b ≤ φ a ^ α) : False :=
  (hle.trans_lt (hφ.rpow_lt_self ha hα₀ hα₁)).not_ge (hφ.le_of_le ha hab)

/-! ### Jleli–Samet Disc Contractions -/

section DiscContraction

variable {X : Type*} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₀ : X} {f : X → X}

/-- A self-map $f : X \to X$ is a *Jleli–Samet $(D_{x_0}, \varphi, \alpha)$-$S_b$-contraction* if
`IsJleliSametFunction φ`, $0 < \alpha < 1$, and whenever $0 < S(x, x, f(x))$ one has
$0 < S(x, x, x_0)$ and $\varphi(S(x, x, f(x))) \le \varphi(S(x, x, x_0))^\alpha$. The guard
$0 < S(x, x, x_0)$ keeps $\varphi$ on its domain $(0, \infty)$ even at $x = x_0$. -/
def IsJleliSametDiscContractionAt {X : Type*} (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₀ : X) (f : X → X) : Prop :=
  IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
    ∀ x : X, 0 < S x x (f x) → 0 < S x x x₀ ∧ φ (S x x (f x)) ≤ φ (S x x x₀) ^ α

lemma isJleliSametDiscContractionAt_def (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ) (x₀ : X)
    (f : X → X) :
    IsJleliSametDiscContractionAt S φ α x₀ f =
      (IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, 0 < S x x (f x) → 0 < S x x x₀ ∧ φ (S x x (f x)) ≤ φ (S x x x₀) ^ α) := rfl

@[scoped grind =]
lemma isJleliSametDiscContractionAt_iff :
    IsJleliSametDiscContractionAt S φ α x₀ f ↔
      IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, 0 < S x x (f x) → 0 < S x x x₀ ∧ φ (S x x (f x)) ≤ φ (S x x x₀) ^ α := Iff.rfl

lemma IsJleliSametDiscContractionAt.isJleliSametFunction
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) : IsJleliSametFunction φ := h.1

lemma IsJleliSametDiscContractionAt.alpha_pos
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) : 0 < α := h.2.1

lemma IsJleliSametDiscContractionAt.alpha_lt_one
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) : α < 1 := h.2.2.1

lemma IsJleliSametDiscContractionAt.pos_center
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) {x : X} (hx : 0 < S x x (f x)) :
    0 < S x x x₀ := (h.2.2.2 x hx).1

lemma IsJleliSametDiscContractionAt.le_rpow
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) {x : X} (hx : 0 < S x x (f x)) :
    φ (S x x (f x)) ≤ φ (S x x x₀) ^ α := (h.2.2.2 x hx).2

/-- Constructor for `IsJleliSametDiscContractionAt` on an $S_b$-metric space from
$f(x_0) = x_0$ and the contraction inequality on points $x \ne x_0$. -/
theorem IsJleliSametDiscContractionAt.of_ne_center {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ : ℝ → ℝ} {α : ℝ} {x₀ : X} {f : X → X}
    (hφ : IsJleliSametFunction φ) (hα₀ : 0 < α) (hα₁ : α < 1) (hf₀ : f x₀ = x₀)
    (hle : ∀ x : X, x ≠ x₀ → 0 < S x x (f x) → φ (S x x (f x)) ≤ φ (S x x x₀) ^ α) :
    IsJleliSametDiscContractionAt S φ α x₀ f := by
  refine ⟨hφ, hα₀, hα₁, fun x hx ↦ ?_⟩
  have hne : x ≠ x₀ := by
    rintro rfl
    rw [hf₀, hS.self] at hx
    exact (lt_irrefl 0 hx).elim
  exact ⟨hS.pos_diag_of_ne hne, hle x hne hx⟩

/-- Congruence of `IsJleliSametDiscContractionAt` under pointwise agreement on `(0, ∞)`. -/
theorem IsJleliSametDiscContractionAt.congr {φ₁ φ₂ : ℝ → ℝ}
    (h : IsJleliSametDiscContractionAt S φ₁ α x₀ f) (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametDiscContractionAt S φ₂ α x₀ f := by
  refine ⟨h.1.congr heq, h.2.1, h.2.2.1, fun x hx ↦ ?_⟩
  obtain ⟨hpos, hle⟩ := h.2.2.2 x hx
  refine ⟨hpos, ?_⟩
  rwa [← heq hx, ← heq hpos]

/-- Functions agreeing on `(0, ∞)` define the same Jleli–Samet disc contractions. -/
theorem isJleliSametDiscContractionAt_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametDiscContractionAt S φ₁ α x₀ f ↔ IsJleliSametDiscContractionAt S φ₂ α x₀ f :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- A self-map $f : X \to X$ is a *Jleli–Samet $D_{x_0}$-$S_b$-contraction* if there exist
$\varphi$ and $\alpha$ witnessing `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt`. -/
def IsJleliSametDiscContraction {X : Type*} (S : X → X → X → ℝ) (x₀ : X) (f : X → X) : Prop :=
  ∃ φ α, IsJleliSametDiscContractionAt S φ α x₀ f

lemma isJleliSametDiscContraction_def (S : X → X → X → ℝ) (x₀ : X) (f : X → X) :
    IsJleliSametDiscContraction S x₀ f = ∃ φ α, IsJleliSametDiscContractionAt S φ α x₀ f := rfl

@[scoped grind =]
lemma isJleliSametDiscContraction_iff :
    IsJleliSametDiscContraction S x₀ f ↔ ∃ φ α, IsJleliSametDiscContractionAt S φ α x₀ f :=
  Iff.rfl

lemma IsJleliSametDiscContractionAt.isJleliSametDiscContraction
    (h : IsJleliSametDiscContractionAt S φ α x₀ f) : IsJleliSametDiscContraction S x₀ f :=
  ⟨φ, α, h⟩

/-- Constructor for `IsJleliSametDiscContraction` on an $S_b$-metric space from $f(x_0) = x_0$
and the contraction inequality on $x \ne x_0$. -/
theorem IsJleliSametDiscContraction.of_ne_center {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ : ℝ → ℝ} {α : ℝ} {x₀ : X} {f : X → X}
    (hφ : IsJleliSametFunction φ) (hα₀ : 0 < α) (hα₁ : α < 1) (hf₀ : f x₀ = x₀)
    (hle : ∀ x : X, x ≠ x₀ → 0 < S x x (f x) → φ (S x x (f x)) ≤ φ (S x x x₀) ^ α) :
    IsJleliSametDiscContraction S x₀ f :=
  ⟨φ, α, IsJleliSametDiscContractionAt.of_ne_center hS hφ hα₀ hα₁ hf₀ hle⟩

/-- Diagonal-metric and pointwise-map extensionality of `IsJleliSametDiscContraction`. -/
theorem IsJleliSametDiscContraction.congr {S₁ S₂ : X → X → X → ℝ} {f₁ f₂ : X → X}
    (h : IsJleliSametDiscContraction S₁ x₀ f₁) (hS : ∀ x y, S₁ x x y = S₂ x x y)
    (hf : ∀ x, f₁ x = f₂ x) : IsJleliSametDiscContraction S₂ x₀ f₂ := by
  rcases h with ⟨φ, α, hφ, hα₀, hα₁, hle⟩
  refine ⟨φ, α, hφ, hα₀, hα₁, fun x hx ↦ ?_⟩
  rw [← hS x (f₂ x), ← hf x] at hx
  obtain ⟨hpos, hrpow⟩ := hle x hx
  rw [hS x x₀] at hpos
  rw [hS x (f₁ x), hf x, hS x x₀] at hrpow
  exact ⟨hpos, hrpow⟩

/-- On any $S_b$-metric space, `id` satisfies `IsJleliSametDiscContractionAt`. -/
theorem isJleliSametDiscContractionAt_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₀ : X) : IsJleliSametDiscContractionAt S Real.exp (1 / 2) x₀ id := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x hx ↦ ?_⟩
  rw [id_eq, hS.self x] at hx; exact absurd hx (lt_irrefl 0)

/-- On any $S_b$-metric space, `id` is a Jleli–Samet disc contraction at every center. -/
theorem isJleliSametDiscContraction_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₀ : X) : IsJleliSametDiscContraction S x₀ id :=
  (isJleliSametDiscContractionAt_id hS x₀).isJleliSametDiscContraction

end DiscContraction

/-! ### Jleli–Samet Ellipse Contractions -/

section EllipseContraction

variable {X : Type*} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₁ x₂ : X} {f : X → X}

/-- A self-map $f : X \to X$ is a *Jleli–Samet $(E_{x_1, x_2}, \varphi, \alpha)$-$S_b$-contraction*
if `IsJleliSametFunction φ`, $0 < \alpha < 1$, and for all $x \notin \{x_1, x_2\}$ with
$0 < S(x, x, f(x))$, one has
$\varphi(S(x, x, f(x))) \le \varphi(S(x, x, x_1) + S(x, x, x_2))^\alpha$. -/
def IsJleliSametEllipseContractionAt {X : Type*} (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₁ x₂ : X) (f : X → X) : Prop :=
  IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
    ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) → φ (S x x (f x)) ≤ φ (S x x x₁ + S x x x₂) ^ α

lemma isJleliSametEllipseContractionAt_def (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₁ x₂ : X) (f : X → X) :
    IsJleliSametEllipseContractionAt S φ α x₁ x₂ f =
      (IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) →
          φ (S x x (f x)) ≤ φ (S x x x₁ + S x x x₂) ^ α) := rfl

@[scoped grind =]
lemma isJleliSametEllipseContractionAt_iff :
    IsJleliSametEllipseContractionAt S φ α x₁ x₂ f ↔
      IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) →
          φ (S x x (f x)) ≤ φ (S x x x₁ + S x x x₂) ^ α := Iff.rfl

lemma IsJleliSametEllipseContractionAt.isJleliSametFunction
    (h : IsJleliSametEllipseContractionAt S φ α x₁ x₂ f) : IsJleliSametFunction φ := h.1

lemma IsJleliSametEllipseContractionAt.alpha_pos
    (h : IsJleliSametEllipseContractionAt S φ α x₁ x₂ f) : 0 < α := h.2.1

lemma IsJleliSametEllipseContractionAt.alpha_lt_one
    (h : IsJleliSametEllipseContractionAt S φ α x₁ x₂ f) : α < 1 := h.2.2.1

lemma IsJleliSametEllipseContractionAt.le_rpow
    (h : IsJleliSametEllipseContractionAt S φ α x₁ x₂ f) {x : X} (hx₁ : x ≠ x₁)
    (hx₂ : x ≠ x₂) (hx : 0 < S x x (f x)) :
    φ (S x x (f x)) ≤ φ (S x x x₁ + S x x x₂) ^ α := h.2.2.2 x hx₁ hx₂ hx

/-- Congruence of `IsJleliSametEllipseContractionAt` under pointwise agreement on `(0, ∞)`. -/
theorem IsJleliSametEllipseContractionAt.congr {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ₁ φ₂ : ℝ → ℝ}
    (h : IsJleliSametEllipseContractionAt S φ₁ α x₁ x₂ f) (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametEllipseContractionAt S φ₂ α x₁ x₂ f := by
  refine ⟨h.1.congr heq, h.2.1, h.2.2.1, fun x hx₁ hx₂ hx ↦ ?_⟩
  have hsum : 0 < S x x x₁ + S x x x₂ :=
    add_pos (hS.pos_diag_of_ne hx₁) (hS.pos_diag_of_ne hx₂)
  have hle := h.2.2.2 x hx₁ hx₂ hx; rwa [← heq hx, ← heq hsum]

/-- Functions agreeing on `(0, ∞)` define the same Jleli–Samet ellipse contractions. -/
theorem isJleliSametEllipseContractionAt_congr {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametEllipseContractionAt S φ₁ α x₁ x₂ f ↔
      IsJleliSametEllipseContractionAt S φ₂ α x₁ x₂ f :=
  ⟨fun h ↦ h.congr hS heq, fun h ↦ h.congr hS heq.symm⟩

/-- A self-map $f : X \to X$ is a *Jleli–Samet $E_{x_1, x_2}$-$S_b$-contraction* if there exist
$\varphi$ and $\alpha$ witnessing `Papers.arxiv_2108_03516.IsJleliSametEllipseContractionAt`. -/
def IsJleliSametEllipseContraction {X : Type*} (S : X → X → X → ℝ) (x₁ x₂ : X) (f : X → X) :
    Prop :=
  ∃ φ α, IsJleliSametEllipseContractionAt S φ α x₁ x₂ f

lemma isJleliSametEllipseContraction_def (S : X → X → X → ℝ) (x₁ x₂ : X) (f : X → X) :
    IsJleliSametEllipseContraction S x₁ x₂ f =
      ∃ φ α, IsJleliSametEllipseContractionAt S φ α x₁ x₂ f := rfl

@[scoped grind =]
lemma isJleliSametEllipseContraction_iff :
    IsJleliSametEllipseContraction S x₁ x₂ f ↔
      ∃ φ α, IsJleliSametEllipseContractionAt S φ α x₁ x₂ f := Iff.rfl

lemma IsJleliSametEllipseContractionAt.isJleliSametEllipseContraction
    (h : IsJleliSametEllipseContractionAt S φ α x₁ x₂ f) :
    IsJleliSametEllipseContraction S x₁ x₂ f := ⟨φ, α, h⟩

/-- Diagonal-metric and pointwise-map extensionality of `IsJleliSametEllipseContraction`. -/
theorem IsJleliSametEllipseContraction.congr {S₁ S₂ : X → X → X → ℝ} {f₁ f₂ : X → X}
    (h : IsJleliSametEllipseContraction S₁ x₁ x₂ f₁) (hS : ∀ x y, S₁ x x y = S₂ x x y)
    (hf : ∀ x, f₁ x = f₂ x) : IsJleliSametEllipseContraction S₂ x₁ x₂ f₂ := by
  rcases h with ⟨φ, α, hφ, hα₀, hα₁, hle⟩
  refine ⟨φ, α, hφ, hα₀, hα₁, fun x hx₁ hx₂ hx ↦ ?_⟩
  rw [← hS x (f₂ x), ← hf x] at hx
  have hrpow := hle x hx₁ hx₂ hx; rwa [hS x (f₁ x), hf x, hS x x₁, hS x x₂] at hrpow

/-- On any $S_b$-metric space, `id` satisfies `IsJleliSametEllipseContractionAt`. -/
theorem isJleliSametEllipseContractionAt_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : IsJleliSametEllipseContractionAt S Real.exp (1 / 2) x₁ x₂ id := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  rw [id_eq, hS.self x] at hx; exact absurd hx (lt_irrefl 0)

/-- On any $S_b$-metric space, `id` is a Jleli–Samet ellipse contraction for any foci. -/
theorem isJleliSametEllipseContraction_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : IsJleliSametEllipseContraction S x₁ x₂ id :=
  (isJleliSametEllipseContractionAt_id hS x₁ x₂).isJleliSametEllipseContraction

end EllipseContraction

/-! ### Jleli–Samet Hyperbola Contractions -/

section HyperbolaContraction

variable {X : Type*} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₁ x₂ : X} {f : X → X}

/-- A self-map $f : X \to X$ is a *Jleli–Samet $(H_{x_1, x_2}, \varphi, \alpha)$-$S_b$-contraction*
if `IsJleliSametFunction φ`, $0 < \alpha < 1$, and for all $x \notin \{x_1, x_2\}$ with
$0 < S(x, x, f(x))$ and $0 < |S(x, x, x_1) - S(x, x, x_2)|$, one has
$\varphi(S(x, x, f(x))) \le \varphi(|S(x, x, x_1) - S(x, x, x_2)|)^\alpha$. The guard
$0 < |S(x, x, x_1) - S(x, x, x_2)|$ keeps $\varphi$ on $(0, \infty)$ when $x$ is equidistant from
$x_1$ and $x_2$. -/
def IsJleliSametHyperbolaContractionAt {X : Type*} (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₁ x₂ : X) (f : X → X) : Prop :=
  IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
    ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) → 0 < |S x x x₁ - S x x x₂| →
      φ (S x x (f x)) ≤ φ |S x x x₁ - S x x x₂| ^ α

lemma isJleliSametHyperbolaContractionAt_def (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₁ x₂ : X) (f : X → X) :
    IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f =
      (IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) → 0 < |S x x x₁ - S x x x₂| →
          φ (S x x (f x)) ≤ φ |S x x x₁ - S x x x₂| ^ α) := rfl

@[scoped grind =]
lemma isJleliSametHyperbolaContractionAt_iff :
    IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f ↔
      IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) → 0 < |S x x x₁ - S x x x₂| →
          φ (S x x (f x)) ≤ φ |S x x x₁ - S x x x₂| ^ α := Iff.rfl

lemma IsJleliSametHyperbolaContractionAt.isJleliSametFunction
    (h : IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f) : IsJleliSametFunction φ := h.1

lemma IsJleliSametHyperbolaContractionAt.alpha_pos
    (h : IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f) : 0 < α := h.2.1

lemma IsJleliSametHyperbolaContractionAt.alpha_lt_one
    (h : IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f) : α < 1 := h.2.2.1

lemma IsJleliSametHyperbolaContractionAt.le_rpow
    (h : IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f) {x : X} (hx₁ : x ≠ x₁)
    (hx₂ : x ≠ x₂) (hx : 0 < S x x (f x)) (hdiff : 0 < |S x x x₁ - S x x x₂|) :
    φ (S x x (f x)) ≤ φ |S x x x₁ - S x x x₂| ^ α := h.2.2.2 x hx₁ hx₂ hx hdiff

/-- Constructor for `IsJleliSametHyperbolaContractionAt` from the stronger unconditional
condition asserting both $0 < |S(x, x, x_1) - S(x, x, x_2)|$ and the contractive power bound
whenever $0 < S(x, x, f(x))$ and $x \notin \{x_1, x_2\}$. -/
theorem IsJleliSametHyperbolaContractionAt.of_unconditional
    (hφ : IsJleliSametFunction φ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hle : ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) →
      0 < |S x x x₁ - S x x x₂| ∧ φ (S x x (f x)) ≤ φ |S x x x₁ - S x x x₂| ^ α) :
    IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f :=
  ⟨hφ, hα₀, hα₁, fun x hx₁ hx₂ hx _ ↦ (hle x hx₁ hx₂ hx).2⟩

/-- Congruence of `IsJleliSametHyperbolaContractionAt` under pointwise agreement on `(0, ∞)`. -/
theorem IsJleliSametHyperbolaContractionAt.congr {φ₁ φ₂ : ℝ → ℝ}
    (h : IsJleliSametHyperbolaContractionAt S φ₁ α x₁ x₂ f) (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametHyperbolaContractionAt S φ₂ α x₁ x₂ f := by
  refine ⟨h.1.congr heq, h.2.1, h.2.2.1, fun x hx₁ hx₂ hx hdiff ↦ ?_⟩
  have hle := h.2.2.2 x hx₁ hx₂ hx hdiff
  rwa [← heq hx, ← heq hdiff]

/-- Functions agreeing on `(0, ∞)` define the same Jleli–Samet hyperbola contractions. -/
theorem isJleliSametHyperbolaContractionAt_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametHyperbolaContractionAt S φ₁ α x₁ x₂ f ↔
      IsJleliSametHyperbolaContractionAt S φ₂ α x₁ x₂ f :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- A self-map $f : X \to X$ is a *Jleli–Samet $H_{x_1, x_2}$-$S_b$-contraction* if there exist
$\varphi$ and $\alpha$ witnessing `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContractionAt`. -/
def IsJleliSametHyperbolaContraction {X : Type*} (S : X → X → X → ℝ) (x₁ x₂ : X) (f : X → X) :
    Prop :=
  ∃ φ α, IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f

lemma isJleliSametHyperbolaContraction_def (S : X → X → X → ℝ) (x₁ x₂ : X) (f : X → X) :
    IsJleliSametHyperbolaContraction S x₁ x₂ f =
      ∃ φ α, IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f := rfl

@[scoped grind =]
lemma isJleliSametHyperbolaContraction_iff :
    IsJleliSametHyperbolaContraction S x₁ x₂ f ↔
      ∃ φ α, IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f := Iff.rfl

lemma IsJleliSametHyperbolaContractionAt.isJleliSametHyperbolaContraction
    (h : IsJleliSametHyperbolaContractionAt S φ α x₁ x₂ f) :
    IsJleliSametHyperbolaContraction S x₁ x₂ f := ⟨φ, α, h⟩

/-- Constructor for `IsJleliSametHyperbolaContraction` from the unconditional hyperbola
contraction condition. -/
theorem IsJleliSametHyperbolaContraction.of_unconditional
    (hφ : IsJleliSametFunction φ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hle : ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) →
      0 < |S x x x₁ - S x x x₂| ∧ φ (S x x (f x)) ≤ φ |S x x x₁ - S x x x₂| ^ α) :
    IsJleliSametHyperbolaContraction S x₁ x₂ f :=
  ⟨φ, α, IsJleliSametHyperbolaContractionAt.of_unconditional hφ hα₀ hα₁ hle⟩

/-- Diagonal-metric and pointwise-map extensionality of `IsJleliSametHyperbolaContraction`. -/
theorem IsJleliSametHyperbolaContraction.congr {S₁ S₂ : X → X → X → ℝ} {f₁ f₂ : X → X}
    (h : IsJleliSametHyperbolaContraction S₁ x₁ x₂ f₁) (hS : ∀ x y, S₁ x x y = S₂ x x y)
    (hf : ∀ x, f₁ x = f₂ x) : IsJleliSametHyperbolaContraction S₂ x₁ x₂ f₂ := by
  rcases h with ⟨φ, α, hφ, hα₀, hα₁, hle⟩
  refine ⟨φ, α, hφ, hα₀, hα₁, fun x hx₁ hx₂ hx hdiff ↦ ?_⟩
  rw [← hS x (f₂ x), ← hf x] at hx
  rw [← hS x x₁, ← hS x x₂] at hdiff
  have hrpow := hle x hx₁ hx₂ hx hdiff; rwa [hS x (f₁ x), hf x, hS x x₁, hS x x₂] at hrpow

/-- On any $S_b$-metric space, `id` satisfies `IsJleliSametHyperbolaContractionAt`. -/
theorem isJleliSametHyperbolaContractionAt_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : IsJleliSametHyperbolaContractionAt S Real.exp (1 / 2) x₁ x₂ id := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hx _ ↦ ?_⟩
  rw [id_eq, hS.self x] at hx; exact absurd hx (lt_irrefl 0)

/-- On any $S_b$-metric space, `id` is a Jleli–Samet hyperbola contraction for any foci. -/
theorem isJleliSametHyperbolaContraction_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : IsJleliSametHyperbolaContraction S x₁ x₂ id :=
  (isJleliSametHyperbolaContractionAt_id hS x₁ x₂).isJleliSametHyperbolaContraction

end HyperbolaContraction

/-! ### Jleli–Samet Cassini Curve Contractions -/

section CassiniContraction

variable {X : Type*} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₁ x₂ : X} {f : X → X}

/-- A self-map $f : X \to X$ is a *Jleli–Samet $(C_{x_1, x_2}, \varphi, \alpha)$-$S_b$-contraction*
if `IsJleliSametFunction φ`, $0 < \alpha < 1$, and for all $x \notin \{x_1, x_2\}$ with
$0 < S(x, x, f(x))$, one has
$\varphi(S(x, x, f(x))) \le \varphi(S(x, x, x_1) S(x, x, x_2))^\alpha$. -/
def IsJleliSametCassiniContractionAt {X : Type*} (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₁ x₂ : X) (f : X → X) : Prop :=
  IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
    ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) → φ (S x x (f x)) ≤ φ (S x x x₁ * S x x x₂) ^ α

lemma isJleliSametCassiniContractionAt_def (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₁ x₂ : X) (f : X → X) :
    IsJleliSametCassiniContractionAt S φ α x₁ x₂ f =
      (IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) →
          φ (S x x (f x)) ≤ φ (S x x x₁ * S x x x₂) ^ α) := rfl

@[scoped grind =]
lemma isJleliSametCassiniContractionAt_iff :
    IsJleliSametCassiniContractionAt S φ α x₁ x₂ f ↔
      IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) →
          φ (S x x (f x)) ≤ φ (S x x x₁ * S x x x₂) ^ α := Iff.rfl

lemma IsJleliSametCassiniContractionAt.isJleliSametFunction
    (h : IsJleliSametCassiniContractionAt S φ α x₁ x₂ f) : IsJleliSametFunction φ := h.1

lemma IsJleliSametCassiniContractionAt.alpha_pos
    (h : IsJleliSametCassiniContractionAt S φ α x₁ x₂ f) : 0 < α := h.2.1

lemma IsJleliSametCassiniContractionAt.alpha_lt_one
    (h : IsJleliSametCassiniContractionAt S φ α x₁ x₂ f) : α < 1 := h.2.2.1

lemma IsJleliSametCassiniContractionAt.le_rpow
    (h : IsJleliSametCassiniContractionAt S φ α x₁ x₂ f) {x : X} (hx₁ : x ≠ x₁)
    (hx₂ : x ≠ x₂) (hx : 0 < S x x (f x)) :
    φ (S x x (f x)) ≤ φ (S x x x₁ * S x x x₂) ^ α := h.2.2.2 x hx₁ hx₂ hx

/-- Congruence of `IsJleliSametCassiniContractionAt` under pointwise agreement on `(0, ∞)`. -/
theorem IsJleliSametCassiniContractionAt.congr {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ₁ φ₂ : ℝ → ℝ}
    (h : IsJleliSametCassiniContractionAt S φ₁ α x₁ x₂ f) (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametCassiniContractionAt S φ₂ α x₁ x₂ f := by
  refine ⟨h.1.congr heq, h.2.1, h.2.2.1, fun x hx₁ hx₂ hx ↦ ?_⟩
  have hmul : 0 < S x x x₁ * S x x x₂ :=
    mul_pos (hS.pos_diag_of_ne hx₁) (hS.pos_diag_of_ne hx₂)
  have hle := h.2.2.2 x hx₁ hx₂ hx; rwa [← heq hx, ← heq hmul]

/-- Functions agreeing on `(0, ∞)` define the same Jleli–Samet Cassini curve contractions. -/
theorem isJleliSametCassiniContractionAt_congr {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametCassiniContractionAt S φ₁ α x₁ x₂ f ↔
      IsJleliSametCassiniContractionAt S φ₂ α x₁ x₂ f :=
  ⟨fun h ↦ h.congr hS heq, fun h ↦ h.congr hS heq.symm⟩

/-- A self-map $f : X \to X$ is a *Jleli–Samet $C_{x_1, x_2}$-$S_b$-contraction* if there exist
$\varphi$ and $\alpha$ witnessing `Papers.arxiv_2108_03516.IsJleliSametCassiniContractionAt`. -/
def IsJleliSametCassiniContraction {X : Type*} (S : X → X → X → ℝ) (x₁ x₂ : X) (f : X → X) :
    Prop :=
  ∃ φ α, IsJleliSametCassiniContractionAt S φ α x₁ x₂ f

lemma isJleliSametCassiniContraction_def (S : X → X → X → ℝ) (x₁ x₂ : X) (f : X → X) :
    IsJleliSametCassiniContraction S x₁ x₂ f =
      ∃ φ α, IsJleliSametCassiniContractionAt S φ α x₁ x₂ f := rfl

@[scoped grind =]
lemma isJleliSametCassiniContraction_iff :
    IsJleliSametCassiniContraction S x₁ x₂ f ↔
      ∃ φ α, IsJleliSametCassiniContractionAt S φ α x₁ x₂ f := Iff.rfl

lemma IsJleliSametCassiniContractionAt.isJleliSametCassiniContraction
    (h : IsJleliSametCassiniContractionAt S φ α x₁ x₂ f) :
    IsJleliSametCassiniContraction S x₁ x₂ f := ⟨φ, α, h⟩

/-- Diagonal-metric and pointwise-map extensionality of `IsJleliSametCassiniContraction`. -/
theorem IsJleliSametCassiniContraction.congr {S₁ S₂ : X → X → X → ℝ} {f₁ f₂ : X → X}
    (h : IsJleliSametCassiniContraction S₁ x₁ x₂ f₁) (hS : ∀ x y, S₁ x x y = S₂ x x y)
    (hf : ∀ x, f₁ x = f₂ x) : IsJleliSametCassiniContraction S₂ x₁ x₂ f₂ := by
  rcases h with ⟨φ, α, hφ, hα₀, hα₁, hle⟩
  refine ⟨φ, α, hφ, hα₀, hα₁, fun x hx₁ hx₂ hx ↦ ?_⟩
  rw [← hS x (f₂ x), ← hf x] at hx
  have hrpow := hle x hx₁ hx₂ hx; rwa [hS x (f₁ x), hf x, hS x x₁, hS x x₂] at hrpow

/-- On any $S_b$-metric space, `id` satisfies `IsJleliSametCassiniContractionAt`. -/
theorem isJleliSametCassiniContractionAt_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : IsJleliSametCassiniContractionAt S Real.exp (1 / 2) x₁ x₂ id := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  rw [id_eq, hS.self x] at hx; exact absurd hx (lt_irrefl 0)

/-- On any $S_b$-metric space, `id` is a Jleli–Samet Cassini curve contraction for any foci. -/
theorem isJleliSametCassiniContraction_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : IsJleliSametCassiniContraction S x₁ x₂ id :=
  (isJleliSametCassiniContractionAt_id hS x₁ x₂).isJleliSametCassiniContraction

end CassiniContraction

/-! ### Jleli–Samet Apollonius Circle Contractions -/

section ApolloniusContraction

variable {X : Type*} {S : X → X → X → ℝ} {φ : ℝ → ℝ} {α : ℝ} {x₁ x₂ : X} {f : X → X}

/-- A self-map $f : X \to X$ is a *Jleli–Samet $(A_{x_1, x_2}, \varphi, \alpha)$-$S_b$-contraction*
if `IsJleliSametFunction φ`, $0 < \alpha < 1$, and for all $x \notin \{x_1, x_2\}$ with
$0 < S(x, x, f(x))$, one has
$\varphi(S(x, x, f(x))) \le \varphi(S(x, x, x_1) / S(x, x, x_2))^\alpha$. In any $S_b$-metric
space, $x \ne x_2$ guarantees $0 < S(x, x, x_2)$, avoiding division by zero. -/
def IsJleliSametApolloniusContractionAt {X : Type*} (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₁ x₂ : X) (f : X → X) : Prop :=
  IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
    ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) → φ (S x x (f x)) ≤ φ (S x x x₁ / S x x x₂) ^ α

lemma isJleliSametApolloniusContractionAt_def (S : X → X → X → ℝ) (φ : ℝ → ℝ) (α : ℝ)
    (x₁ x₂ : X) (f : X → X) :
    IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f =
      (IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) →
          φ (S x x (f x)) ≤ φ (S x x x₁ / S x x x₂) ^ α) := rfl

@[scoped grind =]
lemma isJleliSametApolloniusContractionAt_iff :
    IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f ↔
      IsJleliSametFunction φ ∧ 0 < α ∧ α < 1 ∧
        ∀ x : X, x ≠ x₁ → x ≠ x₂ → 0 < S x x (f x) →
          φ (S x x (f x)) ≤ φ (S x x x₁ / S x x x₂) ^ α := Iff.rfl

lemma IsJleliSametApolloniusContractionAt.isJleliSametFunction
    (h : IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f) : IsJleliSametFunction φ := h.1

lemma IsJleliSametApolloniusContractionAt.alpha_pos
    (h : IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f) : 0 < α := h.2.1

lemma IsJleliSametApolloniusContractionAt.alpha_lt_one
    (h : IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f) : α < 1 := h.2.2.1

lemma IsJleliSametApolloniusContractionAt.le_rpow
    (h : IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f) {x : X} (hx₁ : x ≠ x₁)
    (hx₂ : x ≠ x₂) (hx : 0 < S x x (f x)) :
    φ (S x x (f x)) ≤ φ (S x x x₁ / S x x x₂) ^ α := h.2.2.2 x hx₁ hx₂ hx

/-- Congruence of `IsJleliSametApolloniusContractionAt` under pointwise agreement on `(0, ∞)`. -/
theorem IsJleliSametApolloniusContractionAt.congr {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ₁ φ₂ : ℝ → ℝ}
    (h : IsJleliSametApolloniusContractionAt S φ₁ α x₁ x₂ f) (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametApolloniusContractionAt S φ₂ α x₁ x₂ f := by
  refine ⟨h.1.congr heq, h.2.1, h.2.2.1, fun x hx₁ hx₂ hx ↦ ?_⟩
  have hdiv : 0 < S x x x₁ / S x x x₂ :=
    div_pos (hS.pos_diag_of_ne hx₁) (hS.pos_diag_of_ne hx₂)
  have hle := h.2.2.2 x hx₁ hx₂ hx; rwa [← heq hx, ← heq hdiv]

/-- Functions agreeing on `(0, ∞)` define the same Jleli–Samet Apollonius circle contractions. -/
theorem isJleliSametApolloniusContractionAt_congr {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametApolloniusContractionAt S φ₁ α x₁ x₂ f ↔
      IsJleliSametApolloniusContractionAt S φ₂ α x₁ x₂ f :=
  ⟨fun h ↦ h.congr hS heq, fun h ↦ h.congr hS heq.symm⟩

/-- A self-map $f : X \to X$ is a *Jleli–Samet $A_{x_1, x_2}$-$S_b$-contraction* if there exist
$\varphi$ and $\alpha$ witnessing `Papers.arxiv_2108_03516.IsJleliSametApolloniusContractionAt`. -/
def IsJleliSametApolloniusContraction {X : Type*} (S : X → X → X → ℝ) (x₁ x₂ : X) (f : X → X) :
    Prop :=
  ∃ φ α, IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f

lemma isJleliSametApolloniusContraction_def (S : X → X → X → ℝ) (x₁ x₂ : X) (f : X → X) :
    IsJleliSametApolloniusContraction S x₁ x₂ f =
      ∃ φ α, IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f := rfl

@[scoped grind =]
lemma isJleliSametApolloniusContraction_iff :
    IsJleliSametApolloniusContraction S x₁ x₂ f ↔
      ∃ φ α, IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f := Iff.rfl

lemma IsJleliSametApolloniusContractionAt.isJleliSametApolloniusContraction
    (h : IsJleliSametApolloniusContractionAt S φ α x₁ x₂ f) :
    IsJleliSametApolloniusContraction S x₁ x₂ f := ⟨φ, α, h⟩

/-- Diagonal-metric and pointwise-map extensionality of `IsJleliSametApolloniusContraction`. -/
theorem IsJleliSametApolloniusContraction.congr {S₁ S₂ : X → X → X → ℝ} {f₁ f₂ : X → X}
    (h : IsJleliSametApolloniusContraction S₁ x₁ x₂ f₁) (hS : ∀ x y, S₁ x x y = S₂ x x y)
    (hf : ∀ x, f₁ x = f₂ x) : IsJleliSametApolloniusContraction S₂ x₁ x₂ f₂ := by
  rcases h with ⟨φ, α, hφ, hα₀, hα₁, hle⟩
  refine ⟨φ, α, hφ, hα₀, hα₁, fun x hx₁ hx₂ hx ↦ ?_⟩
  rw [← hS x (f₂ x), ← hf x] at hx
  have hrpow := hle x hx₁ hx₂ hx; rwa [hS x (f₁ x), hf x, hS x x₁, hS x x₂] at hrpow

/-- On any $S_b$-metric space, `id` satisfies `IsJleliSametApolloniusContractionAt`. -/
theorem isJleliSametApolloniusContractionAt_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : IsJleliSametApolloniusContractionAt S Real.exp (1 / 2) x₁ x₂ id := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  rw [id_eq, hS.self x] at hx; exact absurd hx (lt_irrefl 0)

/-- On any $S_b$-metric space, `id` is a Jleli–Samet Apollonius contraction for any foci. -/
theorem isJleliSametApolloniusContraction_id {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : IsJleliSametApolloniusContraction S x₁ x₂ id :=
  (isJleliSametApolloniusContractionAt_id hS x₁ x₂).isJleliSametApolloniusContraction

end ApolloniusContraction

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma realSqSbMetric_diag (x y : ℝ) : realSqSbMetric x x y = 1 / 4 * |x - y| ^ 2 := by
  rw [realSqSbMetric_apply, sub_self, abs_zero, zero_add, ← two_mul]; ring

/-- Concrete non-identity witness map on $\mathbb{R}$ sending $2 \mapsto 5 / 2$ and fixing all
other points. -/
noncomputable def halfStepWitnessMap (x : ℝ) : ℝ :=
  @ite _ (x = 2) (Classical.propDecidable _) (5 / 2) x

lemma halfStepWitnessMap_def (x : ℝ) :
    halfStepWitnessMap x = @ite _ (x = 2) (Classical.propDecidable _) (5 / 2) x := rfl

@[scoped simp]
lemma halfStepWitnessMap_two : halfStepWitnessMap 2 = 5 / 2 := by
  simp [halfStepWitnessMap_def]

lemma halfStepWitnessMap_of_ne {x : ℝ} (hx : x ≠ 2) : halfStepWitnessMap x = x := by
  simp [halfStepWitnessMap_def, hx]

lemma halfStepWitnessMap_ne_self_iff {x : ℝ} : halfStepWitnessMap x ≠ x ↔ x = 2 := by
  by_cases hx : x = 2
  · rw [hx, halfStepWitnessMap_two]; exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩
  · rw [halfStepWitnessMap_of_ne hx]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩

private lemma absLinearSMetric_diag_add_one (x : ℝ) :
    absLinearSMetric x x (x + 1) = 2 := by
  rw [absLinearSMetric_diag]; norm_num

private lemma absLinearSMetric_diag_add_one_pos (x : ℝ) :
    0 < absLinearSMetric x x (x + 1) := by
  rw [absLinearSMetric_diag_add_one]; norm_num

private lemma exp_rpow_half (t : ℝ) : Real.exp t ^ (1 / 2 : ℝ) = Real.exp (t / 2) := by
  rw [← Real.exp_mul]; ring_nf

private lemma fCircleWitnessMap_gt_two_of_pos {b : ℝ} {S : ℝ → ℝ → ℝ → ℝ} (hS : IsSbMetric b S)
    {x : ℝ} (hx : 0 < S x x (fCircleWitnessMap x)) : 2 < |x| := by
  refine fCircleWitnessMap_ne_self_iff.mp fun heq ↦ ?_
  rw [heq, hS.self x] at hx; exact (lt_irrefl 0 hx).elim

private lemma halfStepWitnessMap_pos_eq_two {b : ℝ} {S : ℝ → ℝ → ℝ → ℝ} (hS : IsSbMetric b S)
    {x : ℝ} (hx : 0 < S x x (halfStepWitnessMap x)) : x = 2 := by
  refine halfStepWitnessMap_ne_self_iff.mp fun heq ↦ ?_
  rw [heq, hS.self x] at hx; exact (lt_irrefl 0 hx).elim

private lemma halfStepWitnessMap_eval_absLinear {x : ℝ}
    (hx : 0 < absLinearSMetric x x (halfStepWitnessMap x)) :
    absLinearSMetric x x (halfStepWitnessMap x) = 1 ∧
      absLinearSMetric x x 0 = 4 ∧ absLinearSMetric x x 1 = 2 := by
  have hx2 : x = 2 := halfStepWitnessMap_pos_eq_two isSMetric_absLinearSMetric.isSbMetric hx
  subst hx2
  rw [halfStepWitnessMap_two, absLinearSMetric_diag, absLinearSMetric_diag, absLinearSMetric_diag]
  norm_num

private lemma halfStepWitnessMap_eval_realSq {x : ℝ}
    (hx : 0 < realSqSbMetric x x (halfStepWitnessMap x)) :
    realSqSbMetric x x (halfStepWitnessMap x) = 1 / 16 ∧
      realSqSbMetric x x 0 = 1 ∧ realSqSbMetric x x 1 = 1 / 4 := by
  have hx2 : x = 2 := halfStepWitnessMap_pos_eq_two isSbMetric_three_realSqSbMetric hx
  subst hx2
  rw [halfStepWitnessMap_two, realSqSbMetric_diag, realSqSbMetric_diag, realSqSbMetric_diag]
  norm_num

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `fCircleWitnessMap` is a nontrivial Jleli–Samet
disc contraction centered at $0$ with `Real.exp` and `1 / 2`. -/
theorem isJleliSametDiscContractionAt_fCircleWitnessMap :
    IsJleliSametDiscContractionAt absLinearSMetric Real.exp (1 / 2) (0 : ℝ) fCircleWitnessMap := by
  refine IsJleliSametDiscContractionAt.of_ne_center isSMetric_absLinearSMetric.isSbMetric
    isJleliSametFunction_exp (by norm_num) (by norm_num)
    (fCircleWitnessMap_of_abs_le (by norm_num)) fun x _ hx ↦ ?_
  have hgt : 2 < |x| := fCircleWitnessMap_gt_two_of_pos isSMetric_absLinearSMetric.isSbMetric hx
  rw [fCircleWitnessMap_of_two_lt_abs hgt, absLinearSMetric_diag, absLinearSMetric_diag,
    sub_zero, show x - x / 2 = x / 2 by ring, abs_div, abs_two,
    show 2 * (|x| / 2) = |x| by ring, exp_rpow_half, show 2 * |x| / 2 = |x| by ring]

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `fCircleWitnessMap` is a disc contraction
at $0$. -/
theorem isJleliSametDiscContraction_fCircleWitnessMap :
    IsJleliSametDiscContraction absLinearSMetric (0 : ℝ) fCircleWitnessMap :=
  isJleliSametDiscContractionAt_fCircleWitnessMap.isJleliSametDiscContraction

/-- On $(\mathbb{R}, \mathrm{realSqSbMetric})$ ($b = 3$), `fCircleWitnessMap` is a Jleli–Samet
disc contraction centered at $0$. -/
theorem isJleliSametDiscContractionAt_realSqSbMetric_fCircleWitnessMap :
    IsJleliSametDiscContractionAt realSqSbMetric Real.exp (1 / 2) (0 : ℝ) fCircleWitnessMap := by
  refine IsJleliSametDiscContractionAt.of_ne_center isSbMetric_three_realSqSbMetric
    isJleliSametFunction_exp (by norm_num) (by norm_num)
    (fCircleWitnessMap_of_abs_le (by norm_num)) fun x _ hx ↦ ?_
  have hgt : 2 < |x| := fCircleWitnessMap_gt_two_of_pos isSbMetric_three_realSqSbMetric hx
  rw [fCircleWitnessMap_of_two_lt_abs hgt, realSqSbMetric_diag, realSqSbMetric_diag, sub_zero,
    show x - x / 2 = x / 2 by ring, abs_div, abs_two, exp_rpow_half, Real.exp_le_exp]
  nlinarith [sq_nonneg |x|]

/-- On $(\mathbb{R}, \mathrm{realSqSbMetric})$, `fCircleWitnessMap` is a disc contraction at $0$. -/
theorem isJleliSametDiscContraction_realSqSbMetric_fCircleWitnessMap :
    IsJleliSametDiscContraction realSqSbMetric (0 : ℝ) fCircleWitnessMap :=
  isJleliSametDiscContractionAt_realSqSbMetric_fCircleWitnessMap.isJleliSametDiscContraction

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `fCircleWitnessMap` is a nontrivial Jleli–Samet
ellipse contraction with foci $-1$ and $1$. -/
theorem isJleliSametEllipseContractionAt_fCircleWitnessMap :
    IsJleliSametEllipseContractionAt absLinearSMetric Real.exp (1 / 2) (-1 : ℝ) (1 : ℝ)
      fCircleWitnessMap := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  have hgt : 2 < |x| := fCircleWitnessMap_gt_two_of_pos isSMetric_absLinearSMetric.isSbMetric hx
  rw [fCircleWitnessMap_of_two_lt_abs hgt, absLinearSMetric_diag, absLinearSMetric_diag,
    absLinearSMetric_diag, show x - x / 2 = x / 2 by ring, abs_div, abs_two,
    show 2 * (|x| / 2) = |x| by ring, exp_rpow_half, Real.exp_le_exp]
  have htri : |2 * x| ≤ |x - (-1 : ℝ)| + |x - 1| := by
    rw [show 2 * x = (x - (-1 : ℝ)) + (x - 1) by ring]; exact abs_add_le _ _
  rw [abs_mul, abs_two] at htri; linarith

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `fCircleWitnessMap` is an ellipse contraction
with foci $-1$ and $1$. -/
theorem isJleliSametEllipseContraction_fCircleWitnessMap :
    IsJleliSametEllipseContraction absLinearSMetric (-1 : ℝ) (1 : ℝ) fCircleWitnessMap :=
  isJleliSametEllipseContractionAt_fCircleWitnessMap.isJleliSametEllipseContraction

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `halfStepWitnessMap` is a nontrivial Jleli–Samet
hyperbola contraction with foci $0$ and $1$. -/
theorem isJleliSametHyperbolaContractionAt_halfStepWitnessMap :
    IsJleliSametHyperbolaContractionAt absLinearSMetric Real.exp (1 / 2) (0 : ℝ) (1 : ℝ)
      halfStepWitnessMap := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hx _ ↦ ?_⟩
  obtain ⟨hfx, h0, h1⟩ := halfStepWitnessMap_eval_absLinear hx
  rw [hfx, h0, h1]; norm_num [exp_rpow_half]

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `halfStepWitnessMap` is a hyperbola contraction
with foci $0$ and $1$. -/
theorem isJleliSametHyperbolaContraction_halfStepWitnessMap :
    IsJleliSametHyperbolaContraction absLinearSMetric (0 : ℝ) (1 : ℝ) halfStepWitnessMap :=
  isJleliSametHyperbolaContractionAt_halfStepWitnessMap.isJleliSametHyperbolaContraction

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `halfStepWitnessMap` is a nontrivial Jleli–Samet
Cassini curve contraction with foci $0$ and $1$. -/
theorem isJleliSametCassiniContractionAt_halfStepWitnessMap :
    IsJleliSametCassiniContractionAt absLinearSMetric Real.exp (1 / 2) (0 : ℝ) (1 : ℝ)
      halfStepWitnessMap := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  obtain ⟨hfx, h0, h1⟩ := halfStepWitnessMap_eval_absLinear hx
  rw [hfx, h0, h1]; norm_num [exp_rpow_half]

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `halfStepWitnessMap` is a Cassini contraction
with foci $0$ and $1$. -/
theorem isJleliSametCassiniContraction_halfStepWitnessMap :
    IsJleliSametCassiniContraction absLinearSMetric (0 : ℝ) (1 : ℝ) halfStepWitnessMap :=
  isJleliSametCassiniContractionAt_halfStepWitnessMap.isJleliSametCassiniContraction

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `halfStepWitnessMap` is a nontrivial Jleli–Samet
Apollonius circle contraction with foci $0$ and $1$. -/
theorem isJleliSametApolloniusContractionAt_halfStepWitnessMap :
    IsJleliSametApolloniusContractionAt absLinearSMetric Real.exp (1 / 2) (0 : ℝ) (1 : ℝ)
      halfStepWitnessMap := by
  refine ⟨isJleliSametFunction_exp, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  obtain ⟨hfx, h0, h1⟩ := halfStepWitnessMap_eval_absLinear hx
  rw [hfx, h0, h1]; norm_num [exp_rpow_half]

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, `halfStepWitnessMap` is an Apollonius
contraction with foci $0$ and $1$. -/
theorem isJleliSametApolloniusContraction_halfStepWitnessMap :
    IsJleliSametApolloniusContraction absLinearSMetric (0 : ℝ) (1 : ℝ) halfStepWitnessMap :=
  isJleliSametApolloniusContractionAt_halfStepWitnessMap.isJleliSametApolloniusContraction

/-- On $(\mathbb{R}, \mathrm{realSqSbMetric})$ ($b = 3$), `halfStepWitnessMap` is a hyperbola
contraction with foci $0$ and $1$. -/
theorem isJleliSametHyperbolaContraction_realSqSbMetric_halfStepWitnessMap :
    IsJleliSametHyperbolaContraction realSqSbMetric (0 : ℝ) (1 : ℝ) halfStepWitnessMap := by
  refine ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num, by norm_num,
    fun x _ _ hx _ ↦ ?_⟩
  obtain ⟨hfx, h0, h1⟩ := halfStepWitnessMap_eval_realSq hx
  rw [hfx, h0, h1]; norm_num [exp_rpow_half]

/-- On $(\mathbb{R}, \mathrm{realSqSbMetric})$, `halfStepWitnessMap` is a Cassini contraction with
foci $0$ and $1$. -/
theorem isJleliSametCassiniContraction_realSqSbMetric_halfStepWitnessMap :
    IsJleliSametCassiniContraction realSqSbMetric (0 : ℝ) (1 : ℝ) halfStepWitnessMap := by
  refine ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num, by norm_num,
    fun x _ _ hx ↦ ?_⟩
  obtain ⟨hfx, h0, h1⟩ := halfStepWitnessMap_eval_realSq hx
  rw [hfx, h0, h1]; norm_num [exp_rpow_half]

/-- On $(\mathbb{R}, \mathrm{realSqSbMetric})$, `halfStepWitnessMap` is an Apollonius contraction
with foci $0$ and $1$. -/
theorem isJleliSametApolloniusContraction_realSqSbMetric_halfStepWitnessMap :
    IsJleliSametApolloniusContraction realSqSbMetric (0 : ℝ) (1 : ℝ) halfStepWitnessMap := by
  refine ⟨Real.exp, 1 / 2, isJleliSametFunction_exp, by norm_num, by norm_num,
    fun x _ _ hx ↦ ?_⟩
  obtain ⟨hfx, h0, h1⟩ := halfStepWitnessMap_eval_realSq hx
  rw [hfx, h0, h1]; norm_num [exp_rpow_half]

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, $x \mapsto x + 1$ fails to be a Jleli–Samet
disc contraction at every center $x_0$. -/
theorem not_isJleliSametDiscContraction_add_one (x₀ : ℝ) :
    ¬ IsJleliSametDiscContraction absLinearSMetric x₀ (fun x : ℝ ↦ x + 1) := by
  rintro ⟨φ, α, h⟩
  have hpos := h.pos_center (absLinearSMetric_diag_add_one_pos x₀)
  rw [absLinearSMetric_diag, sub_self, abs_zero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- On $(\mathbb{R}, \mathrm{realSqSbMetric})$, $x \mapsto x + 1$ fails to be a Jleli–Samet disc
contraction at every center $x_0$. -/
theorem not_isJleliSametDiscContraction_add_one_realSqSbMetric (x₀ : ℝ) :
    ¬ IsJleliSametDiscContraction realSqSbMetric x₀ (fun x : ℝ ↦ x + 1) := by
  rintro ⟨φ, α, h⟩
  have hpos := h.pos_center (by rw [realSqSbMetric_diag]; norm_num :
    0 < realSqSbMetric x₀ x₀ (x₀ + 1))
  rw [realSqSbMetric_diag, sub_self, abs_zero] at hpos
  norm_num at hpos

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, $x \mapsto x + 1$ fails to be a Jleli–Samet
ellipse contraction with foci $0$ and $1$. -/
theorem not_isJleliSametEllipseContraction_add_one :
    ¬ IsJleliSametEllipseContraction absLinearSMetric (0 : ℝ) (1 : ℝ) (fun x : ℝ ↦ x + 1) := by
  rintro ⟨φ, α, h⟩
  have hrpow := h.le_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 / 2 : ℝ) ≠ 1)
    (absLinearSMetric_diag_add_one_pos (1 / 2))
  simp only [absLinearSMetric_diag] at hrpow; norm_num at hrpow
  exact not_le_rpow_of_le h.isJleliSametFunction h.alpha_pos h.alpha_lt_one (by norm_num) le_rfl
    hrpow

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, $x \mapsto 4 x + 1$ fails to be a Jleli–Samet
ellipse contraction for any foci $x_1, x_2$. -/
theorem not_isJleliSametEllipseContraction_four_mul_add_one (x₁ x₂ : ℝ) :
    ¬ IsJleliSametEllipseContraction absLinearSMetric x₁ x₂ (fun x : ℝ ↦ 4 * x + 1) := by
  rintro ⟨φ, α, h⟩
  let x : ℝ := |x₁| + |x₂| + 1
  have hx1 : x₁ < x := by dsimp only [x]; linarith [le_abs_self x₁, abs_nonneg x₂]
  have hx2 : x₂ < x := by dsimp only [x]; linarith [le_abs_self x₂, abs_nonneg x₁]
  have hxpos : 0 < x := by dsimp only [x]; linarith [abs_nonneg x₁, abs_nonneg x₂]
  have hx : 0 < absLinearSMetric x x (4 * x + 1) := by
    rw [absLinearSMetric_diag, show x - (4 * x + 1) = -(3 * x + 1) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  have hrpow := h.le_rpow hx1.ne' hx2.ne' hx
  rw [absLinearSMetric_diag, absLinearSMetric_diag, absLinearSMetric_diag,
    abs_of_pos (sub_pos.mpr hx1), abs_of_pos (sub_pos.mpr hx2),
    show x - (4 * x + 1) = -(3 * x + 1) by ring, abs_neg, abs_of_pos (by linarith)] at hrpow
  exact not_le_rpow_of_le h.isJleliSametFunction h.alpha_pos h.alpha_lt_one (by linarith)
    (by dsimp only [x]; linarith [neg_abs_le x₁, neg_abs_le x₂]) hrpow

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, $x \mapsto x + 1$ fails to be a Jleli–Samet
hyperbola contraction for any distinct foci $x_1 \ne x_2$. -/
theorem not_isJleliSametHyperbolaContraction_add_one {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) :
    ¬ IsJleliSametHyperbolaContraction absLinearSMetric x₁ x₂ (fun x : ℝ ↦ x + 1) := by
  rintro ⟨φ, α, h⟩
  have hd_pos : 0 < |x₁ - x₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ : ℝ := min (1 / 4) (|x₁ - x₂| / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ |x₁ - x₂| / 4 := min_le_right _ _
  let x : ℝ := (x₁ + x₂) / 2 + δ
  have hx1 : x ≠ x₁ := fun heq ↦ by
    have h1 : |(x₁ - x₂) / 2| = δ := by
      rw [show (x₁ - x₂) / 2 = δ by dsimp only [x] at heq; linarith, abs_of_pos hδ_pos]
    rw [abs_div, abs_two] at h1; linarith
  have hx2 : x ≠ x₂ := fun heq ↦ by
    have h1 : |(x₂ - x₁) / 2| = δ := by
      rw [show (x₂ - x₁) / 2 = δ by dsimp only [x] at heq; linarith, abs_of_pos hδ_pos]
    rw [abs_div, abs_two, abs_sub_comm] at h1; linarith
  have hinner : |x - x₁| - |x - x₂| = if x₁ < x₂ then 2 * δ else -(2 * δ) := by
    split_ifs with hlt
    · have hle : δ ≤ (x₂ - x₁) / 4 := by simpa [abs_of_neg (sub_neg.mpr hlt)] using hδ_le2
      rw [abs_of_pos (by dsimp only [x]; linarith), abs_of_neg (by dsimp only [x]; linarith)]
      dsimp only [x]; ring
    · have hle : δ ≤ (x₁ - x₂) / 4 := by
        simpa [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hlt) hne.symm))] using hδ_le2
      rw [abs_of_neg (by dsimp only [x]; linarith), abs_of_pos (by dsimp only [x]; linarith)]
      dsimp only [x]; ring
  have habs_diff : |absLinearSMetric x x x₁ - absLinearSMetric x x x₂| = 4 * δ := by
    rw [absLinearSMetric_diag, absLinearSMetric_diag, ← mul_sub, abs_mul, abs_two, hinner]
    split_ifs <;> simp [abs_of_pos hδ_pos] <;> ring
  have hrpow := h.le_rpow hx1 hx2 (absLinearSMetric_diag_add_one_pos x)
    (by rw [habs_diff]; linarith)
  rw [absLinearSMetric_diag_add_one, habs_diff] at hrpow
  exact not_le_rpow_of_le h.isJleliSametFunction h.alpha_pos h.alpha_lt_one (by linarith)
    (by linarith) hrpow

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, $x \mapsto x + 1$ fails to be a Jleli–Samet
Cassini curve contraction for any foci $x_1, x_2$. -/
theorem not_isJleliSametCassiniContraction_add_one (x₁ x₂ : ℝ) :
    ¬ IsJleliSametCassiniContraction absLinearSMetric x₁ x₂ (fun x : ℝ ↦ x + 1) := by
  rintro ⟨φ, α, h⟩
  let δ : ℝ := 1 / (4 * (1 + |x₁ - x₂|))
  have hden_pos : 0 < 1 + |x₁ - x₂| := by linarith [abs_nonneg (x₁ - x₂)]
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [abs_nonneg (x₁ - x₂)]
  let x : ℝ := if x₁ ≤ x₂ then x₁ - δ else x₁ + δ
  have hx1 : x ≠ x₁ := by dsimp only [x]; split_ifs <;> linarith
  have hx2 : x ≠ x₂ := by
    dsimp only [x]; split_ifs with h12 <;> [linarith; linarith [not_le.mp h12]]
  have hrpow := h.le_rpow hx1 hx2 (absLinearSMetric_diag_add_one_pos x)
  have hsum_pos : 0 < |x₁ - x₂| + δ := by linarith [abs_nonneg (x₁ - x₂)]
  have hprod : absLinearSMetric x x x₁ * absLinearSMetric x x x₂ = 4 * δ * (|x₁ - x₂| + δ) := by
    rw [absLinearSMetric_diag, absLinearSMetric_diag]; dsimp only [x]
    split_ifs with h12
    · have h2 : x₁ - δ - x₂ = -(|x₁ - x₂| + δ) := by
        rw [abs_sub_comm x₁ x₂, abs_of_nonneg (sub_nonneg.mpr h12)]; ring
      rw [show x₁ - δ - x₁ = -δ by ring, h2, abs_neg, abs_neg, abs_of_pos hδ_pos,
        abs_of_pos hsum_pos]; ring
    · have h2 : x₁ + δ - x₂ = |x₁ - x₂| + δ := by
        rw [abs_of_pos (sub_pos.mpr (not_le.mp h12))]; ring
      rw [show x₁ + δ - x₁ = δ by ring, h2, abs_of_pos hδ_pos, abs_of_pos hsum_pos]; ring
  have hmul : 4 * δ * (|x₁ - x₂| + δ) ≤ 4 * δ * (1 + |x₁ - x₂|) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have heq1 : 4 * δ * (1 + |x₁ - x₂|) = 1 := by dsimp only [δ]; field_simp
  rw [absLinearSMetric_diag_add_one, hprod] at hrpow
  exact not_le_rpow_of_le h.isJleliSametFunction h.alpha_pos h.alpha_lt_one (by positivity)
    (by linarith) hrpow

/-- On $(\mathbb{R}, \mathrm{absLinearSMetric})$, $x \mapsto x + 1$ fails to be a Jleli–Samet
Apollonius circle contraction for any foci $x_1, x_2$. -/
theorem not_isJleliSametApolloniusContraction_add_one (x₁ x₂ : ℝ) :
    ¬ IsJleliSametApolloniusContraction absLinearSMetric x₁ x₂ (fun x : ℝ ↦ x + 1) := by
  rintro ⟨φ, α, h⟩
  by_cases h12 : x₁ = x₂
  · subst h12
    have hrpow := h.le_rpow (by linarith : x₁ + 1 ≠ x₁) (by linarith : x₁ + 1 ≠ x₁)
      (absLinearSMetric_diag_add_one_pos (x₁ + 1))
    rw [absLinearSMetric_diag_add_one, absLinearSMetric_diag,
      div_self (by rw [show x₁ + 1 - x₁ = 1 by ring]; norm_num)] at hrpow
    exact not_le_rpow_of_le h.isJleliSametFunction h.alpha_pos h.alpha_lt_one (by norm_num)
      (by norm_num) hrpow
  · let x : ℝ := (x₁ + x₂) / 2
    have hx1 : x ≠ x₁ := fun heq ↦ h12 (by dsimp only [x] at heq; linarith)
    have hx2 : x ≠ x₂ := fun heq ↦ h12 (by dsimp only [x] at heq; linarith)
    have hrpow := h.le_rpow hx1 hx2 (absLinearSMetric_diag_add_one_pos x)
    have hdiv : absLinearSMetric x x x₁ / absLinearSMetric x x x₂ = 1 := by
      rw [absLinearSMetric_diag, absLinearSMetric_diag,
        show x - x₁ = -(x - x₂) by dsimp only [x]; ring, abs_neg,
        div_self (mul_ne_zero (by norm_num) (abs_ne_zero.mpr (sub_ne_zero.mpr hx2)))]
    rw [absLinearSMetric_diag_add_one, hdiv] at hrpow
    exact not_le_rpow_of_le h.isJleliSametFunction h.alpha_pos h.alpha_lt_one (by norm_num)
      (by norm_num) hrpow

end Witnesses

end Papers.arxiv_2108_03516
