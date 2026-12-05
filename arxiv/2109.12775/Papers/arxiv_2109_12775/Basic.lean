module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, Satya Bagchi, Debmalya Sain,
   "Birkhoff-James orthogonality in complex Banach spaces and Bhatia-\v{S}emrl Theorem
   revisited", arXiv:2109.12775, https://arxiv.org/abs/2109.12775. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Topology.Connected.Basic

/-!
# Directional Birkhoff-James Orthogonality: Basic Definitions and Existence

This module formalizes the foundational definitions and Section 1–2 results of Roy, Bagchi, and
Sain, *Birkhoff-James orthogonality in complex Banach spaces and Bhatia-Šemrl Theorem revisited*
(`arXiv:2109.12775`), stated on canonical `Mathlib` carriers (`NormedAddCommGroup`,
`NormedSpace ℂ`, `InnerProductSpace ℂ`, `StrongDual ℂ`, `ContinuousLinearMap ℂ`, `Circle`, and
`Metric.sphere`).

## Main declarations

* `Papers.arxiv_2109_12775.BirkhoffOrthogonal`: Birkhoff-James orthogonality $x \perp_B y$.
* `Papers.arxiv_2109_12775.DirOrthogonal`: directional orthogonality $x \perp_\gamma y$.
* `Papers.arxiv_2109_12775.dirPosPart` and `dirNegPart`: positive and negative directional
  orthogonality sets $(x)_\gamma^+$ and $(x)_\gamma^-$.
* `Papers.arxiv_2109_12775.supportFunctionals`, `absSupportFunctionals`, and
  `dirSupportFunctionals`: norming functional sets $\mathbb{J}(x)$, $\mathsf{J}(x)$, and
  $\mathsf{J}_\mu(x)$.
* `Papers.arxiv_2109_12775.IsSmoothPoint` and `IsSmoothSpace`: smoothness of nonzero elements
  and complex Banach spaces.
* `Papers.arxiv_2109_12775.orthogonalityPairs`: orthogonality pairs $\mathcal{O}(x, y)$.
* `Papers.arxiv_2109_12775.normAttainmentSet`: operator norm attainment set $M_T$.
* `Papers.arxiv_2109_12775.halfCircle`: closed half-circle $U_\beta \subseteq S^1$.
* `Papers.arxiv_2109_12775.generalizedNumericalRange` and `numericalRange`: generalized
  numerical range $W_A(T)$ and numerical range $W(A)$.
* `Papers.arxiv_2109_12775.mem_dirPosPart_or_mem_dirNegPart`, `dirPosPart_eq_dirNegPart_neg`,
  `dirOrthogonal_iff_neg`, `dirOrthogonal_iff_mem_inter`: Proposition 2.1.
* `Papers.arxiv_2109_12775.example_dirOrthogonal_not_birkhoff`: Example 2.2 on $\mathbb{C}^2$.
* `Papers.arxiv_2109_12775.exists_dirOrthogonal` and `dirOrthogonal_smul_iff`: Theorem 2.3.

## Source correspondence

* Section 1.1 (`main.tex`, lines 117–136): definitions of $S_{\mathbb{X}}$, $S^1$, $M_T$,
  $\perp_B$, $\mathbb{J}(x)$, smooth points/spaces, $\perp_\gamma$, $(x)_\gamma^+$, and
  $(x)_\gamma^-$.
* Proposition 2.1 (`\label{basic preliminaries}`, `main.tex`, lines 157–162).
* Example 2.2 (`main.tex`, lines 166–168).
* Theorem 2.3 (`\label{existence of direction}`, `main.tex`, lines 172–174).
-/

public section

namespace Papers.arxiv_2109_12775

open Complex InnerProductSpace Metric Set Topology

section Definitions

variable {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Birkhoff-James orthogonality $x \perp_B y$ in a complex normed space:
$\|x + \lambda y\| \ge \|x\|$ for all $\lambda \in \mathbb{C}$. -/
def BirkhoffOrthogonal (x y : X) : Prop :=
  ∀ c : ℂ, ‖x‖ ≤ ‖x + c • y‖

/-- Directional orthogonality $x \perp_\gamma y$ in the direction $\gamma \in S^1$:
$\|x + t \gamma y\| \ge \|x\|$ for all $t \in \mathbb{R}$. -/
def DirOrthogonal (γ : Circle) (x y : X) : Prop :=
  ∀ t : ℝ, ‖x‖ ≤ ‖x + ((t : ℂ) * (γ : ℂ)) • y‖

/-- The positive part $(x)_\gamma^+$ of $x$ in the direction $\gamma \in S^1$:
all $y \in X$ with $\|x + t \gamma y\| \ge \|x\|$ for all $t \ge 0$. -/
def dirPosPart (γ : Circle) (x : X) : Set X :=
  {y : X | ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ ‖x + ((t : ℂ) * (γ : ℂ)) • y‖}

/-- The negative part $(x)_\gamma^-$ of $x$ in the direction $\gamma \in S^1$:
all $y \in X$ with $\|x + t \gamma y\| \ge \|x\|$ for all $t \le 0$. -/
def dirNegPart (γ : Circle) (x : X) : Set X :=
  {y : X | ∀ t : ℝ, t ≤ 0 → ‖x‖ ≤ ‖x + ((t : ℂ) * (γ : ℂ)) • y‖}

/-- The set of support functionals $\mathbb{J}(x) := \{x^* \in S_{X^*} : x^*(x) = \|x\|\}$. -/
def supportFunctionals (x : X) : Set (StrongDual ℂ X) :=
  {f : StrongDual ℂ X | f ∈ Metric.sphere (0 : StrongDual ℂ X) 1 ∧ f x = (‖x‖ : ℂ)}

/-- A nonzero vector $x \in X$ is smooth if $\mathbb{J}(x)$ is a singleton. -/
def IsSmoothPoint (x : X) : Prop :=
  x ≠ 0 ∧ (supportFunctionals x).Subsingleton

/-- The set $\mathsf{J}(x) := \{x^* \in S_{X^*} : |x^*(x)| = \|x\|\}$. -/
def absSupportFunctionals (x : X) : Set (StrongDual ℂ X) :=
  {f : StrongDual ℂ X | f ∈ Metric.sphere (0 : StrongDual ℂ X) 1 ∧ ‖f x‖ = ‖x‖}

/-- For $\mu \in S^1$, the directional norming functional set
$\mathsf{J}_\mu(x) := \{x^* \in S_{X^*} : x^*(x) = \mu \|x\|\}$. -/
def dirSupportFunctionals (μ : Circle) (x : X) : Set (StrongDual ℂ X) :=
  {f : StrongDual ℂ X | f ∈ Metric.sphere (0 : StrongDual ℂ X) 1 ∧ f x = (μ : ℂ) * (‖x‖ : ℂ)}

/-- The set $\mathcal{O}(x, y)$ of orthogonality pairs $(\mu, x^*) \in S^1 \times S_{X^*}$
for $(x, y)$, satisfying $x^*(x) = \mu \|x\|$ and $\mathrm{Re}\, x^*(y) = 0$. -/
def orthogonalityPairs (x y : X) : Set (Circle × StrongDual ℂ X) :=
  {p : Circle × StrongDual ℂ X |
    p.2 ∈ Metric.sphere (0 : StrongDual ℂ X) 1 ∧
      p.2 x = (p.1 : ℂ) * (‖x‖ : ℂ) ∧ (p.2 y).re = 0}

/-- The norm attainment set $M_T := \{x \in S_X : \|Tx\| = \|T\|\}$ of a bounded linear
operator $T \in \mathbb{L}(X, Y)$. -/
def normAttainmentSet (T : X →L[ℂ] Y) : Set X :=
  {x : X | x ∈ Metric.sphere (0 : X) 1 ∧ ‖T x‖ = ‖T‖}

/-- The closed half-circle $U_\beta \subseteq S^1$ starting at $\beta$ in the counterclockwise
orientation, characterized by $\mathrm{Im}(\overline{\beta}\gamma) \ge 0$ (equivalently
$\gamma = \beta e^{i\theta}$ for $\theta \in [0, \pi]$). -/
def halfCircle (β : Circle) : Set Circle :=
  {γ : Circle | 0 ≤ (star (β : ℂ) * (γ : ℂ)).im}

/-- The generalized numerical range $W_A(T) := \{\langle Ax, Tx \rangle : x \in S_{H_0}\}$
(with Mathlib's inner product `inner ℂ (T x) (A x)` linear in `A x` and conjugate-linear in
`T x`). -/
def generalizedNumericalRange (T A : H →L[ℂ] H) (H₀ : Submodule ℂ H) : Set ℂ :=
  {z : ℂ | ∃ x : H₀, x ∈ Metric.sphere (0 : H₀) 1 ∧ z = inner ℂ (T x) (A x)}

/-- The numerical range $W(A) := \{\langle Ax, x \rangle : x \in S_H\}$ of $A \in \mathbb{L}(H)$. -/
def numericalRange (A : H →L[ℂ] H) : Set ℂ :=
  {z : ℂ | ∃ x : H, x ∈ Metric.sphere (0 : H) 1 ∧ z = inner ℂ x (A x)}

end Definitions

/-- A complex normed space $X$ is smooth if every nonzero element $x \in X$ is smooth. -/
def IsSmoothSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ x : X, x ≠ 0 → IsSmoothPoint x

section BasicAPI

variable {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp]
theorem birkhoffOrthogonal_iff {x y : X} :
    BirkhoffOrthogonal x y ↔ ∀ c : ℂ, ‖x‖ ≤ ‖x + c • y‖ :=
  Iff.rfl

@[simp]
theorem dirOrthogonal_iff {γ : Circle} {x y : X} :
    DirOrthogonal γ x y ↔ ∀ t : ℝ, ‖x‖ ≤ ‖x + ((t : ℂ) * (γ : ℂ)) • y‖ :=
  Iff.rfl

@[simp]
theorem mem_dirPosPart_iff {γ : Circle} {x y : X} :
    y ∈ dirPosPart γ x ↔ ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ ‖x + ((t : ℂ) * (γ : ℂ)) • y‖ :=
  Iff.rfl

@[simp]
theorem mem_dirNegPart_iff {γ : Circle} {x y : X} :
    y ∈ dirNegPart γ x ↔ ∀ t : ℝ, t ≤ 0 → ‖x‖ ≤ ‖x + ((t : ℂ) * (γ : ℂ)) • y‖ :=
  Iff.rfl

@[simp]
theorem mem_supportFunctionals_iff {x : X} {f : StrongDual ℂ X} :
    f ∈ supportFunctionals x ↔ ‖f‖ = 1 ∧ f x = (‖x‖ : ℂ) := by
  simp [supportFunctionals]

@[simp]
theorem isSmoothPoint_iff {x : X} :
    IsSmoothPoint x ↔ x ≠ 0 ∧ (supportFunctionals x).Subsingleton :=
  Iff.rfl

@[simp]
theorem isSmoothSpace_iff :
    IsSmoothSpace X ↔ ∀ x : X, x ≠ 0 → IsSmoothPoint x :=
  Iff.rfl

@[simp]
theorem mem_absSupportFunctionals_iff {x : X} {f : StrongDual ℂ X} :
    f ∈ absSupportFunctionals x ↔ ‖f‖ = 1 ∧ ‖f x‖ = ‖x‖ := by
  simp [absSupportFunctionals]

@[simp]
theorem mem_dirSupportFunctionals_iff {μ : Circle} {x : X} {f : StrongDual ℂ X} :
    f ∈ dirSupportFunctionals μ x ↔ ‖f‖ = 1 ∧ f x = (μ : ℂ) * (‖x‖ : ℂ) := by
  simp [dirSupportFunctionals]

@[simp]
theorem mem_orthogonalityPairs_iff {x y : X} {p : Circle × StrongDual ℂ X} :
    p ∈ orthogonalityPairs x y ↔
      ‖p.2‖ = 1 ∧ p.2 x = (p.1 : ℂ) * (‖x‖ : ℂ) ∧ (p.2 y).re = 0 := by
  simp [orthogonalityPairs]

@[simp]
theorem mem_normAttainmentSet_iff {T : X →L[ℂ] Y} {x : X} :
    x ∈ normAttainmentSet T ↔ ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  simp [normAttainmentSet]

@[simp]
theorem mem_halfCircle_iff {β γ : Circle} :
    γ ∈ halfCircle β ↔ 0 ≤ (star (β : ℂ) * (γ : ℂ)).im :=
  Iff.rfl

@[simp]
theorem mem_generalizedNumericalRange_iff {T A : H →L[ℂ] H} {H₀ : Submodule ℂ H} {z : ℂ} :
    z ∈ generalizedNumericalRange T A H₀ ↔ ∃ x : H₀, ‖x‖ = 1 ∧ z = inner ℂ (T x) (A x) := by
  simp [generalizedNumericalRange]

@[simp]
theorem mem_numericalRange_iff {A : H →L[ℂ] H} {z : ℂ} :
    z ∈ numericalRange A ↔ ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x) := by
  simp [numericalRange]

theorem birkhoffOrthogonal_zero_left (y : X) : BirkhoffOrthogonal 0 y := by
  intro c
  simp

theorem birkhoffOrthogonal_zero_right (x : X) : BirkhoffOrthogonal x 0 := by
  intro c
  simp

theorem birkhoffOrthogonal_not_self {x : X} (hx : x ≠ 0) : ¬ BirkhoffOrthogonal x x := by
  intro h
  have h1 := h (-1)
  simp [hx] at h1

theorem dirOrthogonal_zero_left (γ : Circle) (y : X) : DirOrthogonal γ 0 y := by
  intro t
  simp

theorem dirOrthogonal_zero_right (γ : Circle) (x : X) : DirOrthogonal γ x 0 := by
  intro t
  simp

theorem birkhoffOrthogonal_imp_dirOrthogonal {x y : X} (h : BirkhoffOrthogonal x y)
    (γ : Circle) : DirOrthogonal γ x y :=
  fun t ↦ h ((t : ℂ) * (γ : ℂ))

theorem dirOrthogonal_neg_right_iff {γ : Circle} {x y : X} :
    DirOrthogonal γ x (-y) ↔ DirOrthogonal γ x y := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · simpa [smul_neg, sub_eq_add_neg] using h (-t)
  · simpa [smul_neg, sub_eq_add_neg] using h (-t)

theorem dirOrthogonal_smul_real_iff {γ : Circle} {x y : X} {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    DirOrthogonal γ (r • x) (s • y) ↔ DirOrthogonal γ x y := by
  constructor
  · intro h t
    have ht := h (t * r / s)
    have hcoeff :
        (((t * r / s : ℝ) : ℂ) * (γ : ℂ)) * (s : ℂ) = (r : ℂ) * ((t : ℂ) * (γ : ℂ)) := by
      push_cast
      field_simp [hs]
    have hvec :
        r • x + (((t * r / s : ℝ) : ℂ) * (γ : ℂ)) • (s • y) =
          (r : ℂ) • (x + ((t : ℂ) * (γ : ℂ)) • y) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_add, smul_smul, smul_smul, hcoeff]
    have hlhs : ‖r • x‖ = |r| * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have hrhs :
        ‖r • x + (((t * r / s : ℝ) : ℂ) * (γ : ℂ)) • (s • y)‖ =
          |r| * ‖x + ((t : ℂ) * (γ : ℂ)) • y‖ := by
      rw [hvec, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, hrhs] at ht
    exact le_of_mul_le_mul_left ht (abs_pos.mpr hr)
  · intro h t
    have ht := h (t * s / r)
    have hcoeff :
        ((t : ℂ) * (γ : ℂ)) * (s : ℂ) = (r : ℂ) * (((t * s / r : ℝ) : ℂ) * (γ : ℂ)) := by
      push_cast
      field_simp [hr]
    have hvec :
        r • x + ((t : ℂ) * (γ : ℂ)) • (s • y) =
          (r : ℂ) • (x + (((t * s / r : ℝ) : ℂ) * (γ : ℂ)) • y) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_add, smul_smul, smul_smul, hcoeff]
    have hlhs : ‖r • x‖ = |r| * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have hrhs :
        ‖r • x + ((t : ℂ) * (γ : ℂ)) • (s • y)‖ =
          |r| * ‖x + (((t * s / r : ℝ) : ℂ) * (γ : ℂ)) • y‖ := by
      rw [hvec, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg r)

theorem mem_dirPosPart_neg_right_iff {γ : Circle} {x y : X} :
    -y ∈ dirPosPart γ x ↔ y ∈ dirNegPart γ x := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa [smul_neg, sub_eq_add_neg] using h (-t) (neg_nonneg.mpr ht)
  · simpa [smul_neg, sub_eq_add_neg] using h (-t) (neg_nonpos.mpr ht)

theorem mem_dirNegPart_neg_right_iff {γ : Circle} {x y : X} :
    -y ∈ dirNegPart γ x ↔ y ∈ dirPosPart γ x := by
  rw [← mem_dirPosPart_neg_right_iff, neg_neg]

end BasicAPI

section Proposition2_1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Proposition 2.1 (i)**: for any $\gamma \in S^1$ and
$x, y \in X$, either $y \in (x)_\gamma^+$ or $y \in (x)_\gamma^-$. -/
theorem mem_dirPosPart_or_mem_dirNegPart (γ : Circle) (x y : X) :
    y ∈ dirPosPart γ x ∨ y ∈ dirNegPart γ x := by
  by_contra h
  simp only [mem_dirPosPart_iff, mem_dirNegPart_iff] at h
  push Not at h
  obtain ⟨⟨t₁, ht₁, hlt₁⟩, ⟨t₂, ht₂, hlt₂⟩⟩ := h
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (by
    rintro rfl
    simp at hlt₁)
  have ht₂_neg : t₂ < 0 := lt_of_le_of_ne ht₂ (by
    rintro rfl
    simp at hlt₂)
  have hden : 0 < t₁ - t₂ := sub_pos.mpr (lt_trans ht₂_neg ht₁_pos)
  set a : ℝ := -t₂ / (t₁ - t₂)
  set b : ℝ := t₁ / (t₁ - t₂)
  have ha : 0 < a := div_pos (neg_pos.mpr ht₂_neg) hden
  have hb : 0 < b := div_pos ht₁_pos hden
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [ne_of_gt hden]
    ring
  have hcomb :
      a • (x + ((t₁ : ℂ) * (γ : ℂ)) • y) + b • (x + ((t₂ : ℂ) * (γ : ℂ)) • y) = x := by
    have hcoeff : a * t₁ + b * t₂ = 0 := by
      dsimp [a, b]
      field_simp [ne_of_gt hden]
      ring
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hcoeff_c : (a : ℂ) * (t₁ : ℂ) + (b : ℂ) * (t₂ : ℂ) = 0 := by exact_mod_cast hcoeff
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    calc
      (a : ℂ) • (x + ((t₁ : ℂ) * (γ : ℂ)) • y) + (b : ℂ) • (x + ((t₂ : ℂ) * (γ : ℂ)) • y)
        = ((a : ℂ) + (b : ℂ)) • x +
            (((a : ℂ) * (t₁ : ℂ) + (b : ℂ) * (t₂ : ℂ)) * (γ : ℂ)) • y := by
            module
      _ = x := by rw [hab_c, hcoeff_c, zero_mul, one_smul, zero_smul, add_zero]
  have htri :
      ‖x‖ ≤ a * ‖x + ((t₁ : ℂ) * (γ : ℂ)) • y‖ + b * ‖x + ((t₂ : ℂ) * (γ : ℂ)) • y‖ := by
    calc
      ‖x‖ = ‖a • (x + ((t₁ : ℂ) * (γ : ℂ)) • y) + b • (x + ((t₂ : ℂ) * (γ : ℂ)) • y)‖ := by
        rw [hcomb]
      _ ≤ ‖a • (x + ((t₁ : ℂ) * (γ : ℂ)) • y)‖ + ‖b • (x + ((t₂ : ℂ) * (γ : ℂ)) • y)‖ :=
        norm_add_le _ _
      _ = a * ‖x + ((t₁ : ℂ) * (γ : ℂ)) • y‖ + b * ‖x + ((t₂ : ℂ) * (γ : ℂ)) • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt ha),
          Real.norm_of_nonneg (le_of_lt hb)]
  have hstrict :
      a * ‖x + ((t₁ : ℂ) * (γ : ℂ)) • y‖ + b * ‖x + ((t₂ : ℂ) * (γ : ℂ)) • y‖ < ‖x‖ := by
    calc
      a * ‖x + ((t₁ : ℂ) * (γ : ℂ)) • y‖ + b * ‖x + ((t₂ : ℂ) * (γ : ℂ)) • y‖
        < a * ‖x‖ + b * ‖x‖ :=
          add_lt_add (mul_lt_mul_of_pos_left hlt₁ ha) (mul_lt_mul_of_pos_left hlt₂ hb)
      _ = (a + b) * ‖x‖ := by ring
      _ = ‖x‖ := by rw [hab, one_mul]
  linarith

/-- **Proposition 2.1 (ii)**: $(x)_\gamma^+ = (x)_{-\gamma}^-$. -/
theorem dirPosPart_eq_dirNegPart_neg (γ : Circle) (x : X) :
    dirPosPart γ x = dirNegPart (-γ) x := by
  ext y
  simp only [mem_dirPosPart_iff, mem_dirNegPart_iff, Circle.coe_neg]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have ht' : 0 ≤ -t := neg_nonneg.mpr ht
    simpa [mul_neg, neg_mul] using h (-t) ht'
  · have ht' : -t ≤ 0 := neg_nonpos.mpr ht
    simpa [mul_neg, neg_mul] using h (-t) ht'

/-- **Proposition 2.1 (iii)(a)**:
$x \perp_\gamma y \iff x \perp_{-\gamma} y$. -/
theorem dirOrthogonal_iff_neg (γ : Circle) (x y : X) :
    DirOrthogonal γ x y ↔ DirOrthogonal (-γ) x y := by
  simp only [dirOrthogonal_iff, Circle.coe_neg]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · simpa [mul_neg, neg_mul] using h (-t)
  · simpa [mul_neg, neg_mul] using h (-t)

/-- **Proposition 2.1 (iii)(b)**:
$x \perp_\gamma y \iff y \in (x)_\gamma^+ \cap (x)_\gamma^-$. -/
theorem dirOrthogonal_iff_mem_inter (γ : Circle) (x y : X) :
    DirOrthogonal γ x y ↔ y ∈ dirPosPart γ x ∩ dirNegPart γ x := by
  simp only [dirOrthogonal_iff, mem_inter_iff, mem_dirPosPart_iff, mem_dirNegPart_iff]
  refine ⟨fun h ↦ ⟨fun t _ ↦ h t, fun t _ ↦ h t⟩, fun ⟨hp, hn⟩ t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · exact hp t ht
  · exact hn t ht

end Proposition2_1

section Example2_2

/-- **Example 2.2** (`main.tex`, lines 166–168): in $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`),
for $x = (1, 0)$ and $y = (1, i)$, we have $x \perp_i y$ while $x \not\perp_B y$. -/
theorem example_dirOrthogonal_not_birkhoff :
    let x : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    let y : EuclideanSpace ℂ (Fin 2) := !₂[1, Complex.I]
    let iCircle : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
    DirOrthogonal iCircle x y ∧ ¬ BirkhoffOrthogonal x y := by
  intro x y iCircle
  constructor
  · intro t
    have hx : ‖x‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x]
    have hxy : ‖x + ((t : ℂ) * (iCircle : ℂ)) • y‖ = Real.sqrt (1 + 2 * t ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, x, y, iCircle]
      have h0 : ‖(1 : ℂ) + (t : ℂ) * Complex.I * 1‖ ^ 2 = 1 + t ^ 2 := by
        rw [Complex.sq_norm]
        simp [Complex.normSq_apply]
        ring
      have h1 : ‖(0 : ℂ) + (t : ℂ) * Complex.I * Complex.I‖ ^ 2 = t ^ 2 := by
        rw [Complex.sq_norm]
        simp [Complex.normSq_apply, mul_assoc]
        ring
      rw [h0, h1]
      ring_nf
    rw [hx, hxy]
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg t])
  · intro h
    have hhalf := h (-(1 / 2 : ℂ))
    have hx : ‖x‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x]
    have hxy : ‖x + (-(1 / 2 : ℂ)) • y‖ = Real.sqrt (1 / 2) := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, x, y]
      have h0 : ‖(1 : ℂ) + -(1 / 2 : ℂ) * 1‖ ^ 2 = 1 / 4 := by
        norm_num
      have h1 : ‖(0 : ℂ) + -(1 / 2 : ℂ) * Complex.I‖ ^ 2 = 1 / 4 := by
        rw [Complex.sq_norm]
        simp [Complex.normSq_apply]
        norm_num
      rw [h0, h1]
      norm_num
    rw [hx, hxy] at hhalf
    have hsq : (1 : ℝ) * 1 ≤ 1 / 2 := by
      have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hmul := mul_self_le_mul_self zero_le_one hhalf
      rwa [Real.mul_self_sqrt hpos] at hmul
    linarith

end Example2_2

section Theorem2_3

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma isClosed_dirPosPart_set (x y : X) :
    IsClosed {β : Circle | y ∈ dirPosPart β x} := by
  have heq :
      {β : Circle | y ∈ dirPosPart β x} =
        ⋂ (t : {t : ℝ // 0 ≤ t}), {β : Circle | ‖x‖ ≤ ‖x + ((t.1 : ℂ) * (β : ℂ)) • y‖} := by
    ext β
    simp [mem_dirPosPart_iff]
  rw [heq]
  refine isClosed_iInter fun t ↦ isClosed_le continuous_const ?_
  have hcont : Continuous fun β : Circle ↦ x + ((t.1 : ℂ) * (β : ℂ)) • y := by
    fun_prop
  exact hcont.norm

private lemma isClosed_dirNegPart_set (x y : X) :
    IsClosed {β : Circle | y ∈ dirNegPart β x} := by
  have heq :
      {β : Circle | y ∈ dirNegPart β x} =
        ⋂ (t : {t : ℝ // t ≤ 0}), {β : Circle | ‖x‖ ≤ ‖x + ((t.1 : ℂ) * (β : ℂ)) • y‖} := by
    ext β
    simp [mem_dirNegPart_iff]
  rw [heq]
  refine isClosed_iInter fun t ↦ isClosed_le continuous_const ?_
  have hcont : Continuous fun β : Circle ↦ x + ((t.1 : ℂ) * (β : ℂ)) • y := by
    fun_prop
  exact hcont.norm

/-- **Theorem 2.3 (Part 1)**: for any two vectors
$x, y$ in a complex normed space $X$, there exists $\beta \in S^1$ such that $x \perp_\beta y$.
(Stated without requiring $x, y \ne 0$, which trivially holds when $x = 0$ or $y = 0$.) -/
theorem exists_dirOrthogonal (x y : X) : ∃ β : Circle, DirOrthogonal β x y := by
  by_contra hnone
  push Not at hnone
  let W₁ : Set Circle := {β : Circle | y ∈ dirNegPart β x}
  let W₂ : Set Circle := {β : Circle | y ∈ dirPosPart β x}
  have hW₁_closed : IsClosed W₁ := isClosed_dirNegPart_set x y
  have hW₂_closed : IsClosed W₂ := isClosed_dirPosPart_set x y
  have hunion : W₁ ∪ W₂ = Set.univ := by
    ext β
    simp only [mem_union, mem_univ, iff_true, W₁, W₂, mem_ofPred_eq]
    exact (mem_dirPosPart_or_mem_dirNegPart β x y).symm
  have hdisj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]
    intro β h1 h2
    exact hnone β ((dirOrthogonal_iff_mem_inter β x y).mpr ⟨h2, h1⟩)
  have hW₁_compl : W₂ᶜ = W₁ :=
    le_antisymm
      (fun β hβ ↦ (by
        have hmem : β ∈ W₁ ∪ W₂ := by
          rw [hunion]
          exact mem_univ β
        exact hmem.resolve_right hβ))
      hdisj.subset_compl_right
  have hW₂_compl : W₁ᶜ = W₂ :=
    le_antisymm
      (fun β hβ ↦ (by
        have hmem : β ∈ W₁ ∪ W₂ := by
          rw [hunion]
          exact mem_univ β
        exact hmem.resolve_left hβ))
      hdisj.subset_compl_left
  have hW₁_open : IsOpen W₁ := hW₁_compl ▸ hW₂_closed.isOpen_compl
  have hW₂_open : IsOpen W₂ := hW₂_compl ▸ hW₁_closed.isOpen_compl
  have hW₁_ne : W₁.Nonempty := by
    rcases mem_dirPosPart_or_mem_dirNegPart 1 x y with hpos | hneg
    · refine ⟨-1, ?_⟩
      change y ∈ dirNegPart (-1) x
      rwa [← dirPosPart_eq_dirNegPart_neg]
    · exact ⟨1, hneg⟩
  have hW₂_ne : W₂.Nonempty := by
    obtain ⟨β, hβ⟩ := hW₁_ne
    refine ⟨-β, ?_⟩
    change y ∈ dirPosPart (-β) x
    rw [dirPosPart_eq_dirNegPart_neg, neg_neg]
    exact hβ
  have hconn : IsConnected (Set.univ : Set Circle) := isConnected_univ
  have hne_inter : (Set.univ ∩ (W₁ ∩ W₂)).Nonempty :=
    hconn.isPreconnected W₁ W₂ hW₁_open hW₂_open (by rw [hunion])
      (by simpa using hW₁_ne) (by simpa using hW₂_ne)
  obtain ⟨β, -, h1, h2⟩ := hne_inter
  exact Set.disjoint_left.mp hdisj h1 h2

/-- **Theorem 2.3 (Part 2)**: if $x \ne 0$ and
$y = \lambda x$ for some $\lambda \in \mathbb{C} \setminus \{0\}$, then for any $\gamma \in S^1$,
$x \perp_\gamma y$ if and only if $\lambda \gamma$ is purely imaginary. -/
theorem dirOrthogonal_smul_iff {x : X} (hx : x ≠ 0) {c : ℂ} (hc : c ≠ 0) (γ : Circle) :
    DirOrthogonal γ x (c • x) ↔ (c * (γ : ℂ)).re = 0 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrew : ∀ t : ℝ,
      ‖x + ((t : ℂ) * (γ : ℂ)) • (c • x)‖ = ‖(1 : ℂ) + (t : ℂ) * (c * (γ : ℂ))‖ * ‖x‖ := by
    intro t
    have hvec :
        x + ((t : ℂ) * (γ : ℂ)) • (c • x) = ((1 : ℂ) + (t : ℂ) * (c * (γ : ℂ))) • x := by
      rw [add_smul, one_smul, smul_smul]
      congr 2
      ring
    rw [hvec, norm_smul]
  have hnormSq_expand : ∀ (t : ℝ) (z : ℂ),
      ‖(1 : ℂ) + (t : ℂ) * z‖ ^ 2 = 1 + 2 * t * z.re + t ^ 2 * Complex.normSq z := by
    intro t z
    rw [Complex.sq_norm, Complex.normSq_add]
    simp only [Complex.normSq_one, Complex.normSq_mul, Complex.normSq_ofReal, one_mul]
    have hre_conj : ((starRingEnd ℂ) ((t : ℂ) * z)).re = t * z.re := by
      rw [Complex.conj_re, Complex.re_ofReal_mul]
    rw [hre_conj]
    ring
  constructor
  · intro h
    by_contra hre
    set z : ℂ := c * (γ : ℂ)
    have hz : z ≠ 0 := mul_ne_zero hc γ.coe_ne_zero
    have hnormSq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    set t₀ : ℝ := -z.re / Complex.normSq z
    have ht₀ := h t₀
    rw [hrew t₀] at ht₀
    have hlt1 : ‖(1 : ℂ) + (t₀ : ℂ) * z‖ < 1 := by
      have hsq : ‖(1 : ℂ) + (t₀ : ℂ) * z‖ ^ 2 < 1 := by
        rw [hnormSq_expand t₀ z]
        have hcalc :
            1 + 2 * t₀ * z.re + t₀ ^ 2 * Complex.normSq z =
              1 - z.re ^ 2 / Complex.normSq z := by
          dsimp [t₀]
          field_simp [ne_of_gt hnormSq_pos]
          ring
        rw [hcalc]
        have hpos : 0 < z.re ^ 2 / Complex.normSq z :=
          div_pos (sq_pos_of_ne_zero hre) hnormSq_pos
        linarith
      nlinarith [norm_nonneg ((1 : ℂ) + (t₀ : ℂ) * z)]
    have hlt : ‖(1 : ℂ) + (t₀ : ℂ) * z‖ * ‖x‖ < 1 * ‖x‖ :=
      mul_lt_mul_of_pos_right hlt1 hxpos
    linarith
  · intro hre t
    rw [hrew t]
    have hge1 : 1 ≤ ‖(1 : ℂ) + (t : ℂ) * (c * (γ : ℂ))‖ := by
      have hsq : 1 ≤ ‖(1 : ℂ) + (t : ℂ) * (c * (γ : ℂ))‖ ^ 2 := by
        rw [hnormSq_expand t (c * (γ : ℂ)), hre]
        nlinarith [sq_nonneg t, Complex.normSq_nonneg (c * (γ : ℂ))]
      nlinarith [norm_nonneg ((1 : ℂ) + (t : ℂ) * (c * (γ : ℂ)))]
    nlinarith

end Theorem2_3

end Papers.arxiv_2109_12775
