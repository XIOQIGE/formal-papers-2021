module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Değirmen, "Some Fixed-Circle Results
   in C-Algebra Valued Metric Spaces", arXiv:2104.03070 (v1), https://arxiv.org/abs/2104.03070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CStarMetricExt
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Existence of Fixed Circles in $C^*$-Algebra Valued Metric Spaces

This module formalizes Section 2.1 ("The existence of fixed circles") of Nilay Değirmen,
*Some Fixed-Circle Results in $C^*$-Algebra Valued Metric Spaces* (`arXiv:2104.03070v1`),
covering fixed-circle existence criteria and invariance properties for self-mappings on
$C^*$-algebra valued metric spaces $(X, \mathcal{A}, d)$ over a unital $C^*$-algebra
$\mathcal{A}$ equipped with its canonical positive-cone partial order, verified under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2104_03070.radialPhi`, `Papers.arxiv_2104_03070.radialPhi_def`,
  `Papers.arxiv_2104_03070.radialPhi_apply`: the radial energy function
  $\varphi(x) = d(x, x_0)$ taking values in $\mathcal{A}_+$.
- `Papers.arxiv_2104_03070.exists_fixedCircle_of_caristi_radial`: Caristi-type radial
  contraction criterion ensuring $C_{x_0, r}^{C^*}$ is a fixed circle of $T$.
- `Papers.arxiv_2104_03070.fixedCircle_singleton_fixedPoint`: singleton-circle reduction to a
  fixed-point statement.
- `Papers.arxiv_2104_03070.circle_mapsTo_self_of_caristi_radial`: invariance
  $T(C_{x_0, r}^{C^*}) \subseteq C_{x_0, r}^{C^*}$ under the Caristi-type radial inequalities.
- `Papers.arxiv_2104_03070.exists_fixedCircle_of_sum_radial`,
  `Papers.arxiv_2104_03070.circle_mapsTo_self_of_sum_radial`: additive radial-sum fixed-circle
  existence criterion and circle self-mapping invariance.
- `Papers.arxiv_2104_03070.exists_fixedCircle_of_contractive_radial`: conjugated-contraction
  radial fixed-circle existence criterion for $\|a\| < 1$.
- `Papers.arxiv_2104_03070.isFixedCircle_and_eq_id_iff`,
  `Papers.arxiv_2104_03070.isFixedCircle_and_eq_id_iff_isUnit`,
  `Papers.arxiv_2104_03070.ne_id_of_fixedCircle_not_expansive_radial`: global conjugated radial
  characterization of $T = \mathrm{id}$ fixing $C_{x_0, r}^{C^*}$ and non-identity criterion.

## Source correspondence

- Definitions 3 and 4 (`C_{x_0, r}^{C^*}` and fixed circles of a self-mapping $T$) are formalized
  by `CStarMetric.CStarValuedMetricSpace.circle` and `CStarMetric.IsFixedCircle`.
- Equation `(2.1)` (`\varphi(x) = d(x, x_0)`): `Papers.arxiv_2104_03070.radialPhi`.
- Theorem 5 and equations `(2.2)`–`(2.3)`:
  `Papers.arxiv_2104_03070.exists_fixedCircle_of_caristi_radial`.
- Remark 1 (singleton circle case): `Papers.arxiv_2104_03070.fixedCircle_singleton_fixedPoint`.
- Remark 2 (non-exterior, non-interior, and self-mapping of the circle):
  `Papers.arxiv_2104_03070.dist_apply_center_le_of_caristi_radial`,
  `Papers.arxiv_2104_03070.dist_apply_center_eq_of_caristi_radial`,
  `Papers.arxiv_2104_03070.circle_mapsTo_self_of_caristi_radial`.
- Theorem 6 and equations `(2.4)`–`(2.5)`:
  `Papers.arxiv_2104_03070.exists_fixedCircle_of_sum_radial`.
- Remark 3 (non-interior, non-exterior, and self-mapping of the circle):
  `Papers.arxiv_2104_03070.le_dist_apply_center_of_sum_radial`,
  `Papers.arxiv_2104_03070.dist_apply_center_eq_of_sum_radial`,
  `Papers.arxiv_2104_03070.circle_mapsTo_self_of_sum_radial`.
- Theorem 7 and equations `(2.6)`–`(2.7)`:
  `Papers.arxiv_2104_03070.exists_fixedCircle_of_contractive_radial`.
- Theorem 8 and equation `(2.8)`:
  `Papers.arxiv_2104_03070.isFixedCircle_and_eq_id_iff`,
  `Papers.arxiv_2104_03070.isFixedCircle_and_eq_id_iff_isUnit`.
- Remark 4 (non-identity criterion when condition `(2.8)` fails):
  `Papers.arxiv_2104_03070.ne_id_of_fixedCircle_not_expansive_radial`,
  `Papers.arxiv_2104_03070.ne_id_of_caristi_radial_not_expansive`,
  `Papers.arxiv_2104_03070.ne_id_of_sum_radial_not_expansive`.
-/

public section

namespace Papers.arxiv_2104_03070

open CStarMetric

universe u v

section RadialEnergy

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The radial distance function $\varphi(x) = d(x, x_0)$ from a base point $x_0 \in X$ in a
$C^*$-algebra valued metric space $(X, \mathcal{A}, d)$. -/
@[expose]
def radialPhi (d : CStarValuedMetricSpace X A) (x₀ x : X) : A :=
  d.dist x x₀

/-- Function-level unfolding of `radialPhi`. -/
theorem radialPhi_def (d : CStarValuedMetricSpace X A) (x₀ : X) :
    radialPhi d x₀ = fun x ↦ d.dist x x₀ := rfl

/-- Pointwise evaluation of `radialPhi`. -/
@[simp, grind =]
theorem radialPhi_apply (d : CStarValuedMetricSpace X A) (x₀ x : X) :
    radialPhi d x₀ x = d.dist x x₀ := rfl

/-- The radial distance function $\varphi(x) = d(x, x_0)$ takes values in the positive cone
$\mathcal{A}_+$. -/
theorem radialPhi_nonneg (d : CStarValuedMetricSpace X A) (x₀ x : X) :
    0 ≤ radialPhi d x₀ x :=
  d.dist_nonneg x x₀

end RadialEnergy

section CaristiRadial

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Caristi-type radial contraction criterion for fixed circles: if every point $x$ on the
circle $C_{x_0, r}^{C^*}$ satisfies $d(x, Tx) \preceq \varphi(x) - \varphi(Tx)$ and
$r \preceq d(Tx, x_0)$, then $C_{x_0, r}^{C^*}$ is a fixed circle of $T$. -/
theorem exists_fixedCircle_of_caristi_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x))
    (h₂ : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀) :
    IsFixedCircle d T x₀ r := by
  intro x hx
  have hx₀ : d.dist x x₀ = r := hx
  have hle : d.dist x (T x) ≤ 0 := by
    calc
      d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x) := h₁ x hx
      _ = d.dist x x₀ - d.dist (T x) x₀ := rfl
      _ = r - d.dist (T x) x₀ := by rw [hx₀]
      _ ≤ r - r := sub_le_sub_left (h₂ x hx) r
      _ = 0 := sub_self r
  have hdist : d.dist x (T x) = 0 := le_antisymm hle (d.dist_nonneg x (T x))
  exact (d.eq_of_dist_eq_zero hdist).symm

/-- When the circle $C_{x_0, r}^{C^*}$ is a singleton $\{x_1\}$, the Caristi-type radial
conditions imply that $x_1$ is a fixed point of $T$. -/
theorem fixedCircle_singleton_fixedPoint
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ x₁ : X) (r : A)
    (hcircle : d.circle x₀ r = {x₁})
    (h₁ : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x))
    (h₂ : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀) :
    T x₁ = x₁ := by
  have hfc := exists_fixedCircle_of_caristi_radial d T x₀ r h₁ h₂
  have hx₁ : x₁ ∈ d.circle x₀ r := by simp [hcircle]
  exact hfc x₁ hx₁

/-- Under the Caristi-type radial descent condition alone, $Tx$ never lies in the exterior of
$C_{x_0, r}^{C^*}$, i.e., $d(Tx, x_0) \preceq r$ for every $x \in C_{x_0, r}^{C^*}$. -/
theorem dist_apply_center_le_of_caristi_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x)) :
    ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r := by
  intro x hx
  have hx₀ : d.dist x x₀ = r := hx
  have hnonneg : 0 ≤ r - d.dist (T x) x₀ := by
    calc
      0 ≤ d.dist x (T x) := d.dist_nonneg x (T x)
      _ ≤ radialPhi d x₀ x - radialPhi d x₀ (T x) := h₁ x hx
      _ = r - d.dist (T x) x₀ := by simp [hx₀]
  exact sub_nonneg.mp hnonneg

/-- Under both Caristi-type radial conditions, $d(Tx, x_0) = r$ for every
$x \in C_{x_0, r}^{C^*}$. -/
theorem dist_apply_center_eq_of_caristi_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x))
    (h₂ : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀) :
    ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ = r := by
  intro x hx
  exact le_antisymm (dist_apply_center_le_of_caristi_radial d T x₀ r h₁ x hx) (h₂ x hx)

/-- Under the Caristi-type radial conditions, $T$ maps the circle $C_{x_0, r}^{C^*}$ into
itself. -/
theorem circle_mapsTo_self_of_caristi_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x))
    (h₂ : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀) :
    Set.MapsTo T (d.circle x₀ r) (d.circle x₀ r) := by
  intro x hx
  exact dist_apply_center_eq_of_caristi_radial d T x₀ r h₁ h₂ x hx

end CaristiRadial

section SumRadial

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Additive radial-sum criterion for fixed circles: if every point $x \in C_{x_0, r}^{C^*}$
satisfies $d(x, Tx) \preceq \varphi(x) + \varphi(Tx) - (r + r)$ and $d(Tx, x_0) \preceq r$, then
$C_{x_0, r}^{C^*}$ is a fixed circle of $T$. -/
theorem exists_fixedCircle_of_sum_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r,
      d.dist x (T x) ≤ radialPhi d x₀ x + radialPhi d x₀ (T x) - (r + r))
    (h₂ : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r) :
    IsFixedCircle d T x₀ r := by
  intro x hx
  have hx₀ : d.dist x x₀ = r := hx
  have hle : d.dist x (T x) ≤ 0 := by
    calc
      d.dist x (T x) ≤ radialPhi d x₀ x + radialPhi d x₀ (T x) - (r + r) := h₁ x hx
      _ = r + d.dist (T x) x₀ - (r + r) := by simp [hx₀]
      _ = d.dist (T x) x₀ - r := add_sub_add_left_eq_sub (d.dist (T x) x₀) r r
      _ ≤ r - r := sub_le_sub_right (h₂ x hx) r
      _ = 0 := sub_self r
  have hdist : d.dist x (T x) = 0 := le_antisymm hle (d.dist_nonneg x (T x))
  exact (d.eq_of_dist_eq_zero hdist).symm

/-- Under the additive radial-sum condition alone, $Tx$ never lies in the interior of
$C_{x_0, r}^{C^*}$, i.e., $r \preceq d(Tx, x_0)$ for every $x \in C_{x_0, r}^{C^*}$. -/
theorem le_dist_apply_center_of_sum_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r,
      d.dist x (T x) ≤ radialPhi d x₀ x + radialPhi d x₀ (T x) - (r + r)) :
    ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀ := by
  intro x hx
  have hx₀ : d.dist x x₀ = r := hx
  have hnonneg : 0 ≤ d.dist (T x) x₀ - r := by
    calc
      0 ≤ d.dist x (T x) := d.dist_nonneg x (T x)
      _ ≤ radialPhi d x₀ x + radialPhi d x₀ (T x) - (r + r) := h₁ x hx
      _ = r + d.dist (T x) x₀ - (r + r) := by simp [hx₀]
      _ = d.dist (T x) x₀ - r := add_sub_add_left_eq_sub (d.dist (T x) x₀) r r
  exact sub_nonneg.mp hnonneg

/-- Under both additive radial-sum conditions, $d(Tx, x_0) = r$ for every
$x \in C_{x_0, r}^{C^*}$. -/
theorem dist_apply_center_eq_of_sum_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r,
      d.dist x (T x) ≤ radialPhi d x₀ x + radialPhi d x₀ (T x) - (r + r))
    (h₂ : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r) :
    ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ = r := by
  intro x hx
  exact le_antisymm (h₂ x hx) (le_dist_apply_center_of_sum_radial d T x₀ r h₁ x hx)

/-- Under the additive radial-sum conditions, $T$ maps the circle $C_{x_0, r}^{C^*}$ into
itself. -/
theorem circle_mapsTo_self_of_sum_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r,
      d.dist x (T x) ≤ radialPhi d x₀ x + radialPhi d x₀ (T x) - (r + r))
    (h₂ : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r) :
    Set.MapsTo T (d.circle x₀ r) (d.circle x₀ r) := by
  intro x hx
  exact dist_apply_center_eq_of_sum_radial d T x₀ r h₁ h₂ x hx

end SumRadial

section ContractiveRadial

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Norm bound for a strictly contractive element: if `‖a‖ < 1` and `0 ≤ y ≤ star a * y * a`,
then `y = 0`. -/
private theorem eq_zero_of_le_star_mul_self_of_norm_lt_one
    {a y : A} (ha : ‖a‖ < 1) (hy₀ : 0 ≤ y) (hyle : y ≤ star a * y * a) :
    y = 0 := by
  by_contra hne
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hne
  have hnorm_le : ‖y‖ ≤ ‖star a * y * a‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg hyle hy₀
  have hsub : ‖star a * y * a‖ ≤ ‖a‖ ^ 2 * ‖y‖ := by
    calc
      ‖star a * y * a‖ ≤ ‖star a * y‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ (‖star a‖ * ‖y‖) * ‖a‖ := by
        gcongr
        exact norm_mul_le _ _
      _ = (‖a‖ * ‖y‖) * ‖a‖ := by rw [norm_star]
      _ = ‖a‖ ^ 2 * ‖y‖ := by ring
  have hsq_lt : ‖a‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg a]
  have hstrict : ‖a‖ ^ 2 * ‖y‖ < ‖y‖ := by
    nlinarith
  linarith

/-- Conjugated-contraction radial criterion for fixed circles: if there exists $a \in \mathcal{A}$
with $\|a\| < 1$ such that every $x \in C_{x_0, r}^{C^*}$ satisfies
$d(x, Tx) \preceq \varphi(x) - \varphi(Tx)$ and $r \preceq a^* d(x, Tx) a + d(Tx, x_0)$, then
$C_{x_0, r}^{C^*}$ is a fixed circle of $T$. -/
theorem exists_fixedCircle_of_contractive_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r a : A)
    (ha : ‖a‖ < 1)
    (h₁ : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x))
    (h₂ : ∀ x ∈ d.circle x₀ r, r ≤ star a * d.dist x (T x) * a + d.dist (T x) x₀) :
    IsFixedCircle d T x₀ r := by
  intro x hx
  have hx₀ : d.dist x x₀ = r := hx
  have hconj : d.dist x (T x) ≤ star a * d.dist x (T x) * a := by
    calc
      d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x) := h₁ x hx
      _ = r - d.dist (T x) x₀ := by simp [hx₀]
      _ ≤ star a * d.dist x (T x) * a + d.dist (T x) x₀ - d.dist (T x) x₀ :=
        sub_le_sub_right (h₂ x hx) _
      _ = star a * d.dist x (T x) * a := add_sub_cancel_right _ _
  have hdist : d.dist x (T x) = 0 :=
    eq_zero_of_le_star_mul_self_of_norm_lt_one ha (d.dist_nonneg x (T x)) hconj
  exact (d.eq_of_dist_eq_zero hdist).symm

end ContractiveRadial

section ExpansiveRadialIdentity

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Scaling $1 \in \mathcal{A}$ by $2 \in \mathbb{R}$ gives a canonical unit in any unital
$C^*$-algebra whose inverse has norm strictly less than $1$. -/
private noncomputable def twoUnit : Aˣ where
  val := (2 : ℝ) • (1 : A)
  inv := (2⁻¹ : ℝ) • (1 : A)
  val_inv := by
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem norm_inv_twoUnit_lt_one : ‖(↑(twoUnit (A := A))⁻¹ : A)‖ < 1 := by
  change ‖(2⁻¹ : ℝ) • (1 : A)‖ < 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
  have hone : ‖(1 : A)‖ ≤ 1 := by nlinarith [norm_nonneg (1 : A)]
  linarith

/-- Global conjugated radial characterization of the identity map fixing $C_{x_0, r}^{C^*}$:
there exists a unit $u \in \mathcal{A}^\times$ with $\|u^{-1}\| < 1$ such that
$u^* d(x, Tx) u \preceq \varphi(x) - \varphi(Tx)$ for all $x \in X$ if and only if
$C_{x_0, r}^{C^*}$ is a fixed circle of $T$ and $T = \mathrm{id}$. -/
theorem isFixedCircle_and_eq_id_iff
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A) :
    (∃ u : Aˣ, ‖(↑u⁻¹ : A)‖ < 1 ∧
        ∀ x : X, star (u : A) * d.dist x (T x) * (u : A) ≤
          radialPhi d x₀ x - radialPhi d x₀ (T x)) ↔
      IsFixedCircle d T x₀ r ∧ T = id := by
  constructor
  · rintro ⟨u, hu_norm, hdesc⟩
    have hfix : ∀ x : X, T x = x := by
      intro x
      have hle₁ : star (u : A) * d.dist x (T x) * (u : A) ≤ d.dist x (T x) := by
        calc
          star (u : A) * d.dist x (T x) * (u : A) ≤
              radialPhi d x₀ x - radialPhi d x₀ (T x) := hdesc x
          _ = d.dist x x₀ - d.dist (T x) x₀ := rfl
          _ ≤ (d.dist x (T x) + d.dist (T x) x₀) - d.dist (T x) x₀ :=
            sub_le_sub_right (d.dist_triangle x x₀ (T x)) _
          _ = d.dist x (T x) := add_sub_cancel_right _ _
      have hconj := star_left_conjugate_le_conjugate hle₁ (↑u⁻¹ : A)
      have hlhs :
          star (↑u⁻¹ : A) * (star (u : A) * d.dist x (T x) * (u : A)) * (↑u⁻¹ : A) =
            d.dist x (T x) := by
        calc
          star (↑u⁻¹ : A) * (star (u : A) * d.dist x (T x) * (u : A)) * (↑u⁻¹ : A) =
              (star (↑u⁻¹ : A) * star (u : A)) * d.dist x (T x) * ((u : A) * (↑u⁻¹ : A)) := by
            simp only [mul_assoc]
          _ = star ((u : A) * (↑u⁻¹ : A)) * d.dist x (T x) * ((u : A) * (↑u⁻¹ : A)) := by
            rw [star_mul]
          _ = d.dist x (T x) := by simp
      rw [hlhs] at hconj
      have hdist : d.dist x (T x) = 0 :=
        eq_zero_of_le_star_mul_self_of_norm_lt_one hu_norm (d.dist_nonneg x (T x)) hconj
      exact (d.eq_of_dist_eq_zero hdist).symm
    have hid : T = id := funext hfix
    exact ⟨hid ▸ isFixedCircle_id d x₀ r, hid⟩
  · rintro ⟨_, rfl⟩
    refine ⟨twoUnit, norm_inv_twoUnit_lt_one, fun x ↦ ?_⟩
    simp

/-- `IsUnit` formulation of the global conjugated radial characterization of $T = \mathrm{id}$
fixing $C_{x_0, r}^{C^*}$. -/
theorem isFixedCircle_and_eq_id_iff_isUnit
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A) :
    (∃ (a : A) (ha : IsUnit a), ‖(↑ha.unit⁻¹ : A)‖ < 1 ∧
        ∀ x : X, star a * d.dist x (T x) * a ≤
          radialPhi d x₀ x - radialPhi d x₀ (T x)) ↔
      IsFixedCircle d T x₀ r ∧ T = id := by
  rw [← isFixedCircle_and_eq_id_iff d T x₀ r]
  constructor
  · rintro ⟨a, ha, hnorm, hdesc⟩
    refine ⟨ha.unit, hnorm, fun x ↦ ?_⟩
    simpa [IsUnit.unit_spec] using hdesc x
  · rintro ⟨u, hnorm, hdesc⟩
    have hu : u.isUnit.unit = u := Units.ext (IsUnit.unit_spec u.isUnit)
    refine ⟨(u : A), u.isUnit, ?_, fun x ↦ by simpa using hdesc x⟩
    rwa [hu]

/-- Non-identity criterion for fixed circles: if $C_{x_0, r}^{C^*}$ is a fixed circle of $T$
but no unit $u \in \mathcal{A}^\times$ with $\|u^{-1}\| < 1$ satisfies
$u^* d(x, Tx) u \preceq \varphi(x) - \varphi(Tx)$ globally on $X$, then $T \neq \mathrm{id}$. -/
theorem ne_id_of_fixedCircle_not_expansive_radial
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (hfc : IsFixedCircle d T x₀ r)
    (hnot : ¬ ∃ u : Aˣ, ‖(↑u⁻¹ : A)‖ < 1 ∧
      ∀ x : X, star (u : A) * d.dist x (T x) * (u : A) ≤
        radialPhi d x₀ x - radialPhi d x₀ (T x)) :
    T ≠ id := by
  intro hid
  exact hnot ((isFixedCircle_and_eq_id_iff d T x₀ r).mpr ⟨hfc, hid⟩)

/-- Corollary for mappings fixing $C_{x_0, r}^{C^*}$ via the Caristi-type radial conditions
while failing the global conjugated radial inequality: $T \neq \mathrm{id}$. -/
theorem ne_id_of_caristi_radial_not_expansive
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ radialPhi d x₀ x - radialPhi d x₀ (T x))
    (h₂ : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀)
    (hnot : ¬ ∃ u : Aˣ, ‖(↑u⁻¹ : A)‖ < 1 ∧
      ∀ x : X, star (u : A) * d.dist x (T x) * (u : A) ≤
        radialPhi d x₀ x - radialPhi d x₀ (T x)) :
    T ≠ id :=
  ne_id_of_fixedCircle_not_expansive_radial d T x₀ r
    (exists_fixedCircle_of_caristi_radial d T x₀ r h₁ h₂) hnot

/-- Corollary for mappings fixing $C_{x_0, r}^{C^*}$ via the additive radial-sum conditions
while failing the global conjugated radial inequality: $T \neq \mathrm{id}$. -/
theorem ne_id_of_sum_radial_not_expansive
    (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)
    (h₁ : ∀ x ∈ d.circle x₀ r,
      d.dist x (T x) ≤ radialPhi d x₀ x + radialPhi d x₀ (T x) - (r + r))
    (h₂ : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r)
    (hnot : ¬ ∃ u : Aˣ, ‖(↑u⁻¹ : A)‖ < 1 ∧
      ∀ x : X, star (u : A) * d.dist x (T x) * (u : A) ≤
        radialPhi d x₀ x - radialPhi d x₀ (T x)) :
    T ≠ id :=
  ne_id_of_fixedCircle_not_expansive_radial d T x₀ r
    (exists_fixedCircle_of_sum_radial d T x₀ r h₁ h₂) hnot

end ExpansiveRadialIdentity

end Papers.arxiv_2104_03070
