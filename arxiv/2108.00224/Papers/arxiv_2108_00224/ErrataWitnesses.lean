module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Mihriban Alyamaç Külahcı, "The
   Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2",
   arXiv:2108.00224, https://arxiv.org/abs/2108.00224. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2108_00224.ClassicalClairaut
public import Papers.arxiv_2108_00224.RotationalSurfaces
public import Papers.arxiv_2108_00224.Upsilon1

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Notes: Counterexamples for Classical Clairaut, Rotational Surfaces, and `Υ¹`

This module formalizes genuine-carrier, standing-assumption-compliant Lean 4 counterexamples to
the errata in `main.tex` (`arXiv:2108.00224`) across Section 2
(Theorem 1 and Theorem 3 for `S₁₄`, `S₂₃`, `S₅₆`) and Section 3.1 (`Υ¹`):

1. **Printed curvature formulas of Theorem 3 (`S₁₄`, `S₂₃`, `S₅₆`)**:
   - `s14KPaper`, `s14HPaper`, `s23KPaper`, `s23HPaper`, `s56KPaper`, `s56HPaper`: exact Lean
     encodings of the printed Gaussian curvature `K` and mean curvature vector `H` formulas in
     `main.tex` lines 339--354, 380--398, and 425--444.
   - `s14_curvature_paper_erratum`, `s23_curvature_paper_erratum`, `s56_curvature_paper_erratum`:
     explicit `C^∞` nondegenerate curves satisfying all positivity and regularity assumptions
     (`f_i ≠ 0`, `0 < A_i²`, `0 < B_i²`, nonzero first derivatives) on which both the printed `K`
     and printed `H` strictly disagree with the true Gauss-equation Gaussian curvature and mean
     curvature vector proven in `RotationalSurface14`, `RotationalSurface23`, and
     `RotationalSurfaces`.
2. **Hyperbolic surface of rotation `Υ¹` (Section 3.1)**:
   - `upsilon1_el_erratum`: on an explicit unit-speed timelike geodesic `upsilon1ErratumGeoCurve`
     on `(f₁, f₄) = (sinh, cosh)` over `U = {p | 0 < p 2}` (`f₄'² - f₁'² = -1`, Lagrangian `-1`),
     at `s = 0` the exact Euler--Lagrange equation holds while both printed `t` Euler--Lagrange
     equations (`main.tex:544--545` missing factor `2` and `main.tex:602--603` flipped LHS sign)
     strictly fail.
   - `upsilon1_eq_3_4_unrepresentable_witness`: at `t = arsinh 2` (`f₁ t = 2`, `f₄ t = √5`), the
     unit timelike tangent vector `(ẋ, α̇, ṫ) = (1, 1, 0)` has `upsilon1Metric` norm-squared `-1`
     and ambient `e24Inner` norm-squared `-1`, yet admits no angle pair `(φ₁, θ₁)` solving the
     paper's `(3.4)` (`main.tex:583--585`).
   - `upsilon1_converse_false_without_constantSpeed`: the non-constant-speed `C^∞` reparametrized
     meridian `s ↦ (0, 0, s² + 1)` on `(0, 1)` satisfies `2 f₁² ẋ = 0`, `-2 f₄² α̇ = 0`, nonzero
     velocity everywhere, and no open subinterval on which `t` is constant, yet fails to be a
     geodesic of `upsilon1Metric`.
3. **Unified references to sibling module errata**:
   - `classicalClairaut_converse_erratum`, `s23_paper_normal_erratum`,
     `upsilon1_angle_ansatz_errata`, and `section2_and_upsilon1_errata_summary` re-export and
     unify the counterexamples from `ClassicalClairaut`, `RotationalSurface23`, and `Upsilon1`.

## Main declarations

- `Papers.arxiv_2108_00224.s14KPaper`, `s14HPaper`, `s23KPaper`, `s23HPaper`, `s56KPaper`,
  `s56HPaper`
- `Papers.arxiv_2108_00224.s14_curvature_paper_erratum`, `s23_curvature_paper_erratum`,
  `s56_curvature_paper_erratum`
- `Papers.arxiv_2108_00224.upsilon1ErratumU`, `upsilon1ErratumGeoCurve`, `upsilon1_el_erratum`,
  `upsilon1_eq_3_4_unrepresentable_witness`, `upsilon1_converse_false_without_constantSpeed`
- `Papers.arxiv_2108_00224.classicalClairaut_converse_erratum`, `s23_paper_normal_erratum`,
  `upsilon1_angle_ansatz_errata`, `section2_and_upsilon1_errata_summary`

## Source correspondence

- `main.tex` (`arXiv:2108.00224`):
  - Section 2, Theorem 1 (lines 285--293): `classicalClairaut_converse_erratum`.
  - Section 2, Theorem 3(1) (lines 339--354): `s14KPaper`, `s14HPaper`,
    `s14_curvature_paper_erratum`.
  - Section 2, Theorem 3(2) (lines 380--406): `s23KPaper`, `s23HPaper`,
    `s23_curvature_paper_erratum`, `s23_paper_normal_erratum`.
  - Section 2, Theorem 3(3) (lines 425--444): `s56KPaper`, `s56HPaper`,
    `s56_curvature_paper_erratum`.
  - Section 3.1 (lines 544--545, 583--585, 602--603, 656--719): `upsilon1_el_erratum`,
    `upsilon1_eq_3_4_unrepresentable_witness`, `upsilon1_converse_false_without_constantSpeed`,
    `upsilon1_eq_3_4_and_thm5_errata`.

## Formalization notes

This module formalizes explicit counterexamples documenting the source discrepancies in Section
2 and
Section 3.1 of `arXiv:2108.00224`.
-/

@[expose] public section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff Matrix Topology

noncomputable section

namespace Papers.arxiv_2108_00224

section Helpers

private lemma e24Inner_normal_comb_two {η : Fin 4 → ℝ} {e : Fin 4 → Fin 4 → ℝ}
    (he : PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign η e) (c₂ c₃ : ℝ) :
    e24Inner (c₂ • e 2 + c₃ • e 3) (e 2) = c₂ * η 2 := by
  rw [e24Inner_def, PseudoEuclidean.signedInner_add_left,
    PseudoEuclidean.signedInner_smul_left, PseudoEuclidean.signedInner_smul_left,
    he.signedInner_self, he.signedInner_of_ne (by decide)]
  ring

private lemma e24Inner_normal_comb_three {η : Fin 4 → ℝ} {e : Fin 4 → Fin 4 → ℝ}
    (he : PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign η e) (c₂ c₃ : ℝ) :
    e24Inner (c₂ • e 2 + c₃ • e 3) (e 3) = c₃ * η 3 := by
  rw [e24Inner_def, PseudoEuclidean.signedInner_add_left,
    PseudoEuclidean.signedInner_smul_left, PseudoEuclidean.signedInner_smul_left,
    he.signedInner_of_ne (by decide), he.signedInner_self]
  ring

private lemma contDiffAt_poly2 (a b c s : ℝ) :
    ContDiffAt ℝ 2 (fun r : ℝ ↦ a * r ^ 2 + b * r + c) s :=
  (((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).add
    contDiff_const).contDiffAt

private lemma deriv_poly2 (a b c : ℝ) :
    deriv (fun r : ℝ ↦ a * r ^ 2 + b * r + c) = fun s ↦ 2 * a * s + b := by
  funext s
  have h1 : HasDerivAt (fun r : ℝ ↦ a * r ^ 2) (a * (2 * s)) s := by
    simpa [pow_one] using (hasDerivAt_pow 2 s).const_mul a
  have h2 : HasDerivAt (fun r : ℝ ↦ b * r) b s := by
    simpa using (hasDerivAt_id' s).const_mul b
  exact ((h1.add h2).add_const c).congr_deriv (by ring) |>.deriv

private lemma second_deriv_poly2 (a b c s : ℝ) :
    deriv (deriv (fun r : ℝ ↦ a * r ^ 2 + b * r + c)) s = 2 * a := by
  rw [deriv_poly2]
  have h : HasDerivAt (fun r : ℝ ↦ 2 * a * r + b) (2 * a) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2 * a)).add_const b
  exact h.deriv

private lemma deriv_affine (a b : ℝ) :
    deriv (fun r : ℝ ↦ a * r + b) = fun _ ↦ a := by
  funext s
  have h : HasDerivAt (fun r : ℝ ↦ a * r + b) a s := by
    simpa using ((hasDerivAt_id' s).const_mul a).add_const b
  exact h.deriv

private lemma contDiffAt_affine (a b s : ℝ) :
    ContDiffAt ℝ 2 (fun r : ℝ ↦ a * r + b) s :=
  ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt

private lemma second_deriv_affine (a b s : ℝ) :
    deriv (deriv (fun r : ℝ ↦ a * r + b)) s = 0 := by
  rw [deriv_affine]; exact deriv_const s a

end Helpers

/-! ### 1. Printed Curvature Formulas and Theorem 3 Errata Counterexamples -/

section Theorem3Errata

/-- Candidate printed Gaussian curvature expression for the hyperbolic rotational surface `S₁₄`,
omitting higher denominator powers of `A₁` and `B₁`. -/
def s14KPaper (f₁ f₄ x α : ℝ → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  (deriv f₁ (p 1) * f₄ (p 1) - f₁ (p 1) * deriv f₄ (p 1)) ^ 2 *
      (deriv x (p 0) * deriv α (p 0)) ^ 2 /
      (f₄ (p 1) ^ 2 * deriv α (p 0) ^ 2 - f₁ (p 1) ^ 2 * deriv x (p 0) ^ 2) +
    (deriv f₁ (p 1) * f₄ (p 1) * deriv α (p 0) ^ 2 -
        deriv f₄ (p 1) * f₁ (p 1) * deriv x (p 0) ^ 2) *
      (deriv f₁ (p 1) * deriv (deriv f₄) (p 1) -
        deriv (deriv f₁) (p 1) * deriv f₄ (p 1)) /
      (-(deriv f₁ (p 1) ^ 2) + deriv f₄ (p 1) ^ 2)

theorem s14KPaper_def (f₁ f₄ x α : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s14KPaper f₁ f₄ x α p =
      (deriv f₁ (p 1) * f₄ (p 1) - f₁ (p 1) * deriv f₄ (p 1)) ^ 2 *
          (deriv x (p 0) * deriv α (p 0)) ^ 2 /
          (f₄ (p 1) ^ 2 * deriv α (p 0) ^ 2 - f₁ (p 1) ^ 2 * deriv x (p 0) ^ 2) +
        (deriv f₁ (p 1) * f₄ (p 1) * deriv α (p 0) ^ 2 -
            deriv f₄ (p 1) * f₁ (p 1) * deriv x (p 0) ^ 2) *
          (deriv f₁ (p 1) * deriv (deriv f₄) (p 1) -
            deriv (deriv f₁) (p 1) * deriv f₄ (p 1)) /
          (-(deriv f₁ (p 1) ^ 2) + deriv f₄ (p 1) ^ 2) := rfl

/-- Candidate printed mean curvature vector expression for the hyperbolic rotational surface `S₁₄`
evaluated on the adapted pseudo-orthonormal normal frame `(e 2, e 3)`. -/
def s14HPaper (f₁ f₄ x α : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  let e := s14Frame f₁ f₄ x α p
  (f₁ (p 1) * f₄ (p 1) *
      (deriv (deriv x) (p 0) * deriv α (p 0) + deriv x (p 0) * deriv (deriv α) (p 0)) /
      (2 * Real.sqrt (f₄ (p 1) ^ 2 * deriv α (p 0) ^ 2 -
        f₁ (p 1) ^ 2 * deriv x (p 0) ^ 2)) +
    (deriv f₄ (p 1) * f₁ (p 1) * deriv x (p 0) ^ 2 -
        deriv f₁ (p 1) * f₄ (p 1) * deriv α (p 0) ^ 2) /
      (2 * Real.sqrt (-(deriv f₁ (p 1) ^ 2) + deriv f₄ (p 1) ^ 2))) • e 2 +
  ((deriv f₁ (p 1) * deriv (deriv f₄) (p 1) - deriv (deriv f₁) (p 1) * deriv f₄ (p 1)) /
    (2 * Real.sqrt (-(deriv f₁ (p 1) ^ 2) + deriv f₄ (p 1) ^ 2))) • e 3

theorem s14HPaper_def (f₁ f₄ x α : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s14HPaper f₁ f₄ x α p =
      let e := s14Frame f₁ f₄ x α p
      (f₁ (p 1) * f₄ (p 1) *
          (deriv (deriv x) (p 0) * deriv α (p 0) + deriv x (p 0) * deriv (deriv α) (p 0)) /
          (2 * Real.sqrt (f₄ (p 1) ^ 2 * deriv α (p 0) ^ 2 -
            f₁ (p 1) ^ 2 * deriv x (p 0) ^ 2)) +
        (deriv f₄ (p 1) * f₁ (p 1) * deriv x (p 0) ^ 2 -
            deriv f₁ (p 1) * f₄ (p 1) * deriv α (p 0) ^ 2) /
          (2 * Real.sqrt (-(deriv f₁ (p 1) ^ 2) + deriv f₄ (p 1) ^ 2))) • e 2 +
      ((deriv f₁ (p 1) * deriv (deriv f₄) (p 1) - deriv (deriv f₁) (p 1) * deriv f₄ (p 1)) /
        (2 * Real.sqrt (-(deriv f₁ (p 1) ^ 2) + deriv f₄ (p 1) ^ 2))) • e 3 := rfl

/-- Candidate printed Gaussian curvature expression for the hyperbolic rotational surface `S₂₃`,
omitting higher denominator powers of `A₂` and `B₂` and reversing internal signs. -/
def s23KPaper (f₁ f₂ y z : ℝ → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  -((f₁ (p 1) * deriv f₂ (p 1) + deriv f₁ (p 1) * f₂ (p 1)) ^ 2 *
      (deriv y (p 0) * deriv z (p 0)) ^ 2 /
      (f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 + f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2) +
    (f₁ (p 1) * deriv f₂ (p 1) * deriv y (p 0) ^ 2 +
        deriv f₁ (p 1) * f₂ (p 1) * deriv z (p 0) ^ 2) *
      (deriv (deriv f₁) (p 1) * deriv f₂ (p 1) +
        deriv f₁ (p 1) * deriv (deriv f₂) (p 1)) /
      (deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2))

theorem s23KPaper_def (f₁ f₂ y z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s23KPaper f₁ f₂ y z p =
      -((f₁ (p 1) * deriv f₂ (p 1) + deriv f₁ (p 1) * f₂ (p 1)) ^ 2 *
          (deriv y (p 0) * deriv z (p 0)) ^ 2 /
          (f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 + f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2) +
        (f₁ (p 1) * deriv f₂ (p 1) * deriv y (p 0) ^ 2 +
            deriv f₁ (p 1) * f₂ (p 1) * deriv z (p 0) ^ 2) *
          (deriv (deriv f₁) (p 1) * deriv f₂ (p 1) +
            deriv f₁ (p 1) * deriv (deriv f₂) (p 1)) /
          (deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2)) := rfl

/-- Candidate printed mean curvature vector expression for the hyperbolic rotational surface `S₂₃`,
evaluated on the repaired pseudo-orthonormal normal frame `(e 2, e 3)` matching `s23Sign`. -/
def s23HPaper (f₁ f₂ y z : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  let e := s23Frame f₁ f₂ y z p
  (f₁ (p 1) * f₂ (p 1) *
      (deriv y (p 0) * deriv (deriv z) (p 0) + deriv (deriv y) (p 0) * deriv z (p 0)) /
      (2 * Real.sqrt (f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 +
        f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2))) • e 2 +
  ((f₁ (p 1) * deriv f₂ (p 1) * deriv y (p 0) ^ 2 +
      deriv f₁ (p 1) * f₂ (p 1) * deriv z (p 0) ^ 2 -
      deriv (deriv f₁) (p 1) * deriv f₂ (p 1) -
      deriv f₁ (p 1) * deriv (deriv f₂) (p 1)) /
    (2 * Real.sqrt (deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2))) • e 3

theorem s23HPaper_def (f₁ f₂ y z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s23HPaper f₁ f₂ y z p =
      let e := s23Frame f₁ f₂ y z p
      (f₁ (p 1) * f₂ (p 1) *
          (deriv y (p 0) * deriv (deriv z) (p 0) + deriv (deriv y) (p 0) * deriv z (p 0)) /
          (2 * Real.sqrt (f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 +
            f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2))) • e 2 +
      ((f₁ (p 1) * deriv f₂ (p 1) * deriv y (p 0) ^ 2 +
          deriv f₁ (p 1) * f₂ (p 1) * deriv z (p 0) ^ 2 -
          deriv (deriv f₁) (p 1) * deriv f₂ (p 1) -
          deriv f₁ (p 1) * deriv (deriv f₂) (p 1)) /
        (2 * Real.sqrt (deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2))) • e 3 := rfl

/-- Candidate printed Gaussian curvature expression for the elliptic rotational surface `S₅₆`,
omitting higher denominator powers of `A₃` and `B₃` and squaring the second factor. -/
def s56KPaper (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  -((deriv f₂ (p 1) * f₄ (p 1) - f₂ (p 1) * deriv f₄ (p 1)) ^ 2 *
      (deriv β (p 0) * deriv θ (p 0)) ^ 2 /
      (-(f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2) + f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2) +
    (-(deriv (deriv f₂) (p 1) * deriv f₄ (p 1)) +
        deriv f₂ (p 1) * deriv (deriv f₄) (p 1)) *
      (deriv f₄ (p 1) * f₂ (p 1) * deriv β (p 0) ^ 2 -
        deriv f₂ (p 1) * f₄ (p 1) * deriv θ (p 0) ^ 2) ^ 2 /
      (-(deriv f₂ (p 1) ^ 2) + deriv f₄ (p 1) ^ 2))

theorem s56KPaper_def (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s56KPaper f₂ f₄ β θ p =
      -((deriv f₂ (p 1) * f₄ (p 1) - f₂ (p 1) * deriv f₄ (p 1)) ^ 2 *
          (deriv β (p 0) * deriv θ (p 0)) ^ 2 /
          (-(f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2) + f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2) +
        (-(deriv (deriv f₂) (p 1) * deriv f₄ (p 1)) +
            deriv f₂ (p 1) * deriv (deriv f₄) (p 1)) *
          (deriv f₄ (p 1) * f₂ (p 1) * deriv β (p 0) ^ 2 -
            deriv f₂ (p 1) * f₄ (p 1) * deriv θ (p 0) ^ 2) ^ 2 /
          (-(deriv f₂ (p 1) ^ 2) + deriv f₄ (p 1) ^ 2)) := rfl

/-- Candidate printed mean curvature vector expression for the elliptic rotational surface `S₅₆`
evaluated on the adapted pseudo-orthonormal normal frame `(e 2, e 3)`. -/
def s56HPaper (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  let e := s56Frame f₂ f₄ β θ p
  (f₄ (p 1) * f₂ (p 1) *
      (deriv β (p 0) * deriv (deriv θ) (p 0) - deriv θ (p 0) * deriv (deriv β) (p 0)) /
      (2 * Real.sqrt (f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 -
        f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2))) • e 2 +
  ((deriv f₄ (p 1) * f₂ (p 1) * deriv β (p 0) ^ 2 -
      deriv f₂ (p 1) * f₄ (p 1) * deriv θ (p 0) ^ 2 +
      deriv (deriv f₂) (p 1) * deriv f₄ (p 1) -
      deriv f₂ (p 1) * deriv (deriv f₄) (p 1)) /
    (2 * Real.sqrt (deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2))) • e 3

theorem s56HPaper_def (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s56HPaper f₂ f₄ β θ p =
      let e := s56Frame f₂ f₄ β θ p
      (f₄ (p 1) * f₂ (p 1) *
          (deriv β (p 0) * deriv (deriv θ) (p 0) - deriv θ (p 0) * deriv (deriv β) (p 0)) /
          (2 * Real.sqrt (f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 -
            f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2))) • e 2 +
      ((deriv f₄ (p 1) * f₂ (p 1) * deriv β (p 0) ^ 2 -
          deriv f₂ (p 1) * f₄ (p 1) * deriv θ (p 0) ^ 2 +
          deriv (deriv f₂) (p 1) * deriv f₄ (p 1) -
          deriv f₂ (p 1) * deriv (deriv f₄) (p 1)) /
        (2 * Real.sqrt (deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2))) • e 3 := rfl

/-- Genuine-carrier counterexample for the candidate `S₁₄` Gaussian curvature and mean curvature
formulas: on smooth nondegenerate curves with nonvanishing derivatives and positive `A₁², B₁²`,
both `s14KPaper` and `s14HPaper` strictly disagree with the exact Gauss-equation Gaussian
curvature and mean curvature vector. -/
theorem s14_curvature_paper_erratum :
    ∃ (f₁ f₄ x α : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₁ (p 1) ∧ ContDiffAt ℝ 2 f₄ (p 1) ∧
      ContDiffAt ℝ 2 x (p 0) ∧ ContDiffAt ℝ 2 α (p 0) ∧
      f₁ (p 1) ≠ 0 ∧ f₄ (p 1) ≠ 0 ∧
      deriv f₁ (p 1) ≠ 0 ∧ deriv f₄ (p 1) ≠ 0 ∧
      deriv x (p 0) ≠ 0 ∧ deriv α (p 0) ≠ 0 ∧
      0 < f₄ (p 1) ^ 2 * deriv α (p 0) ^ 2 - f₁ (p 1) ^ 2 * deriv x (p 0) ^ 2 ∧
      0 < deriv f₄ (p 1) ^ 2 - deriv f₁ (p 1) ^ 2 ∧
      (let e := s14Frame f₁ f₄ x α p
       let h := surfaceHCoeff (s14Surface f₁ f₄ x α) (s14Scale f₁ f₄ x α p) e p
       s14KPaper f₁ f₄ x α p ≠
         PseudoEuclidean.surfaceGaussianCurvature e24Inner (surfaceCurvExt s14Sign e h)
           (s14Sign 0) (s14Sign 1) (e 0) (e 1) ∧
       s14HPaper f₁ f₄ x α p ≠ meanCurvVec s14Sign e h) := by
  let f₁ : ℝ → ℝ := fun s ↦ 1 * s ^ 2 + 1 * s + 1
  let f₄ : ℝ → ℝ := fun s ↦ 3 * s + 1
  let x : ℝ → ℝ := fun t ↦ 1 * t + 0
  let α : ℝ → ℝ := fun t ↦ 1 * t ^ 2 + 2 * t + 0
  let p : Fin 2 → ℝ := 0
  have hf₁ : ContDiffAt ℝ 2 f₁ (p 1) := contDiffAt_poly2 1 1 1 (p 1)
  have hf₄ : ContDiffAt ℝ 2 f₄ (p 1) := contDiffAt_affine 3 1 (p 1)
  have hx : ContDiffAt ℝ 2 x (p 0) := contDiffAt_affine 1 0 (p 0)
  have hα : ContDiffAt ℝ 2 α (p 0) := contDiffAt_poly2 1 2 0 (p 0)
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = 0 := rfl
  have hf₁v : f₁ (p 1) = 1 := by simp [f₁, hp1]
  have hf₄v : f₄ (p 1) = 1 := by simp [f₄, hp1]
  have hdf₁ : deriv f₁ (p 1) = 1 := by rw [deriv_poly2]; simp [hp1]
  have hdf₄ : deriv f₄ (p 1) = 3 := by rw [deriv_affine]
  have hdx : deriv x (p 0) = 1 := by rw [deriv_affine]
  have hdα : deriv α (p 0) = 2 := by rw [deriv_poly2]; simp [hp0]
  have hddf₁ : deriv (deriv f₁) (p 1) = 2 := by rw [second_deriv_poly2]; ring
  have hddf₄ : deriv (deriv f₄) (p 1) = 0 := second_deriv_affine 3 1 (p 1)
  have hddx : deriv (deriv x) (p 0) = 0 := second_deriv_affine 1 0 (p 0)
  have hddα : deriv (deriv α) (p 0) = 2 := by rw [second_deriv_poly2]; ring
  have hA : 0 < f₄ (p 1) ^ 2 * deriv α (p 0) ^ 2 - f₁ (p 1) ^ 2 * deriv x (p 0) ^ 2 := by
    rw [hf₁v, hf₄v, hdx, hdα]; norm_num
  have hB : 0 < deriv f₄ (p 1) ^ 2 - deriv f₁ (p 1) ^ 2 := by
    rw [hdf₁, hdf₄]; norm_num
  have hframe := isPseudoOrthonormalFrame_s14Frame (hf₁.differentiableAt (by norm_num))
    (hf₄.differentiableAt (by norm_num)) (hx.differentiableAt (by norm_num))
    (hα.differentiableAt (by norm_num)) hA hB
  refine ⟨f₁, f₄, x, α, p, hf₁, hf₄, hx, hα, by rw [hf₁v]; norm_num, by rw [hf₄v]; norm_num,
    by rw [hdf₁]; norm_num, by rw [hdf₄]; norm_num, by rw [hdx]; norm_num, by rw [hdα]; norm_num,
    hA, hB, ?_, ?_⟩
  · rw [s14GaussianCurvature_eq hf₁ hf₄ hx hα hA hB, s14KPaper_def]
    have hA2 : s14ScaleA f₁ f₄ x α p ^ 2 = 3 := by
      rw [s14ScaleA_def, Real.sq_sqrt hA.le, hf₁v, hf₄v, hdx, hdα]; norm_num
    have hB2 : s14ScaleB f₁ f₄ p ^ 2 = 8 := by
      rw [s14ScaleB_def, Real.sq_sqrt hB.le, hdf₁, hdf₄]; norm_num
    have hA4 : s14ScaleA f₁ f₄ x α p ^ 4 = 9 := by
      calc s14ScaleA f₁ f₄ x α p ^ 4 = (s14ScaleA f₁ f₄ x α p ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hA2]; norm_num
    have hB4 : s14ScaleB f₁ f₄ p ^ 4 = 64 := by
      calc s14ScaleB f₁ f₄ p ^ 4 = (s14ScaleB f₁ f₄ p ^ 2) ^ 2 := by ring
        _ = 64 := by rw [hB2]; norm_num
    rw [hA4, hB4, hA2, hB2, hf₁v, hf₄v, hdf₁, hdf₄, hdx, hdα, hddf₁, hddf₄]
    norm_num
  · intro heq
    have hpair := congrArg (fun v ↦ e24Inner v (s14Frame f₁ f₄ x α p 3)) heq
    rw [s14MeanCurvVec_eq hf₁ hf₄ hx hα hA hB, s14HPaper_def] at hpair
    rw [e24Inner_normal_comb_three hframe, e24Inner_normal_comb_three hframe] at hpair
    have hs3 : s14Sign 3 = -1 := rfl
    have hB_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    have hB_eq : s14ScaleB f₁ f₄ p = Real.sqrt 8 := by
      rw [s14ScaleB_def, hdf₁, hdf₄]; norm_num
    have hA_eq : s14ScaleA f₁ f₄ x α p ^ 2 = 3 := by
      rw [s14ScaleA_def, Real.sq_sqrt hA.le, hf₁v, hf₄v, hdx, hdα]; norm_num
    have hB_sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have hB_cube : Real.sqrt 8 ^ 3 = 8 * Real.sqrt 8 := by
      calc Real.sqrt 8 ^ 3 = Real.sqrt 8 ^ 2 * Real.sqrt 8 := by ring
        _ = 8 * Real.sqrt 8 := by rw [hB_sq]
    rw [hs3, hB_eq, hA_eq, hf₁v, hf₄v, hdf₁, hdf₄, hdx, hdα, hddf₁, hddf₄] at hpair
    have hnorm : Real.sqrt (-(1 : ℝ) ^ 2 + 3 ^ 2) = Real.sqrt 8 := by norm_num
    rw [hnorm, hB_cube] at hpair
    have hlhs : (1 * 0 - 2 * 3) / (2 * Real.sqrt 8) * -1 = 3 / Real.sqrt 8 := by
      field_simp [hB_pos.ne']; ring
    have hrhs : ((1 * 1 * 2 ^ 2 - 3 * 1 * 1 ^ 2) / (2 * 3 * Real.sqrt 8) -
        (1 * 0 - 2 * 3) / (2 * (8 * Real.sqrt 8))) * -1 = -(13 / (24 * Real.sqrt 8)) := by
      field_simp [hB_pos.ne']; ring
    rw [hlhs, hrhs] at hpair
    have hpos_lhs : 0 < 3 / Real.sqrt 8 := by positivity
    have hpos_rhs : 0 < 13 / (24 * Real.sqrt 8) := by positivity
    linarith

/-- Genuine-carrier counterexample for the candidate `S₂₃` Gaussian curvature and mean curvature
formulas: on smooth nondegenerate curves with nonvanishing derivatives and positive `A₂², B₂²`,
both `s23KPaper` and `s23HPaper` strictly disagree with `s23GaussianCurvature_eq` and
`s23MeanCurvVec_eq`. -/
theorem s23_curvature_paper_erratum :
    ∃ (f₁ f₂ y z : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₁ (p 1) ∧ ContDiffAt ℝ 2 f₂ (p 1) ∧
      ContDiffAt ℝ 2 y (p 0) ∧ ContDiffAt ℝ 2 z (p 0) ∧
      f₁ (p 1) ≠ 0 ∧ f₂ (p 1) ≠ 0 ∧
      deriv f₁ (p 1) ≠ 0 ∧ deriv f₂ (p 1) ≠ 0 ∧
      deriv y (p 0) ≠ 0 ∧ deriv z (p 0) ≠ 0 ∧
      0 < f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2 + f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 ∧
      0 < deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2 ∧
      (let e := s23Frame f₁ f₂ y z p
       let h := surfaceHCoeff (s23Surface f₁ f₂ y z) (s23Scale f₁ f₂ y z p) e p
       s23KPaper f₁ f₂ y z p ≠
         PseudoEuclidean.surfaceGaussianCurvature e24Inner (surfaceCurvExt s23Sign e h)
           (s23Sign 0) (s23Sign 1) (e 0) (e 1) ∧
       s23HPaper f₁ f₂ y z p ≠ meanCurvVec s23Sign e h) := by
  let f₁ : ℝ → ℝ := fun s ↦ 1 * s ^ 2 + 1 * s + 1
  let f₂ : ℝ → ℝ := fun s ↦ 2 * s + 1
  let y : ℝ → ℝ := fun t ↦ 1 * t + 0
  let z : ℝ → ℝ := fun t ↦ 1 * t ^ 2 + 2 * t + 0
  let p : Fin 2 → ℝ := 0
  have hf₁ : ContDiffAt ℝ 2 f₁ (p 1) := contDiffAt_poly2 1 1 1 (p 1)
  have hf₂ : ContDiffAt ℝ 2 f₂ (p 1) := contDiffAt_affine 2 1 (p 1)
  have hy : ContDiffAt ℝ 2 y (p 0) := contDiffAt_affine 1 0 (p 0)
  have hz : ContDiffAt ℝ 2 z (p 0) := contDiffAt_poly2 1 2 0 (p 0)
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = 0 := rfl
  have hf₁v : f₁ (p 1) = 1 := by simp [f₁, hp1]
  have hf₂v : f₂ (p 1) = 1 := by simp [f₂, hp1]
  have hdf₁ : deriv f₁ (p 1) = 1 := by rw [deriv_poly2]; simp [hp1]
  have hdf₂ : deriv f₂ (p 1) = 2 := by rw [deriv_affine]
  have hdy : deriv y (p 0) = 1 := by rw [deriv_affine]
  have hdz : deriv z (p 0) = 2 := by rw [deriv_poly2]; simp [hp0]
  have hddf₁ : deriv (deriv f₁) (p 1) = 2 := by rw [second_deriv_poly2]; ring
  have hddf₂ : deriv (deriv f₂) (p 1) = 0 := second_deriv_affine 2 1 (p 1)
  have hddy : deriv (deriv y) (p 0) = 0 := second_deriv_affine 1 0 (p 0)
  have hddz : deriv (deriv z) (p 0) = 2 := by rw [second_deriv_poly2]; ring
  have hA : 0 < f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2 + f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 := by
    rw [hf₁v, hf₂v, hdy, hdz]; norm_num
  have hB : 0 < deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2 := by
    rw [hdf₁, hdf₂]; norm_num
  have hframe := isPseudoOrthonormalFrame_s23Frame (hf₁.differentiableAt (by norm_num))
    (hf₂.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
    (hz.differentiableAt (by norm_num)) hA hB
  refine ⟨f₁, f₂, y, z, p, hf₁, hf₂, hy, hz, by rw [hf₁v]; norm_num, by rw [hf₂v]; norm_num,
    by rw [hdf₁]; norm_num, by rw [hdf₂]; norm_num, by rw [hdy]; norm_num, by rw [hdz]; norm_num,
    hA, hB, ?_, ?_⟩
  · rw [s23GaussianCurvature_eq hf₁ hf₂ hy hz hA hB, s23KPaper_def]
    have hA2 : s23ScaleA f₁ f₂ y z p ^ 2 = 5 := by
      rw [s23ScaleA_def, Real.sq_sqrt hA.le, hf₁v, hf₂v, hdy, hdz]; norm_num
    have hB2 : s23ScaleB f₁ f₂ p ^ 2 = 5 := by
      rw [s23ScaleB_def, Real.sq_sqrt hB.le, hdf₁, hdf₂]; norm_num
    have hA4 : s23ScaleA f₁ f₂ y z p ^ 4 = 25 := by
      calc s23ScaleA f₁ f₂ y z p ^ 4 = (s23ScaleA f₁ f₂ y z p ^ 2) ^ 2 := by ring
        _ = 25 := by rw [hA2]; norm_num
    have hB4 : s23ScaleB f₁ f₂ p ^ 4 = 25 := by
      calc s23ScaleB f₁ f₂ p ^ 4 = (s23ScaleB f₁ f₂ p ^ 2) ^ 2 := by ring
        _ = 25 := by rw [hB2]; norm_num
    rw [hA4, hB4, hA2, hB2, hf₁v, hf₂v, hdf₁, hdf₂, hdy, hdz, hddf₁, hddf₂]
    norm_num
  · intro heq
    have hpair := congrArg (fun v ↦ e24Inner v (s23Frame f₁ f₂ y z p 2)) heq
    rw [s23MeanCurvVec_eq hf₁ hf₂ hy hz hA hB, s23HPaper_def] at hpair
    rw [e24Inner_normal_comb_two hframe, e24Inner_normal_comb_two hframe] at hpair
    have hs2 : s23Sign 2 = 1 := rfl
    have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hA_eq : s23ScaleA f₁ f₂ y z p = Real.sqrt 5 := by
      rw [s23ScaleA_def, hf₁v, hf₂v, hdy, hdz]; norm_num
    have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5_cube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
        _ = 5 * Real.sqrt 5 := by rw [h5_sq]
    rw [hs2, hA_eq, h5_cube, hf₁v, hf₂v, hdy, hdz, hddy, hddz] at hpair
    have hnorm : Real.sqrt (1 ^ 2 * 2 ^ 2 + 1 ^ 2 * 1 ^ 2) = Real.sqrt 5 := by norm_num
    rw [hnorm] at hpair
    have hnum : (1 * 1 * (1 * 2 + 0 * 2)) / (2 * Real.sqrt 5) * 1 -
        (1 * 1 * (1 * 2 - 0 * 2)) / (2 * (5 * Real.sqrt 5)) * 1 = 4 / (5 * Real.sqrt 5) := by
      field_simp [h5_pos.ne']; ring
    have hpos : 0 < (4 : ℝ) / (5 * Real.sqrt 5) := by positivity
    linarith

/-- Genuine-carrier counterexample for the candidate `S₅₆` Gaussian curvature and mean curvature
formulas: on smooth nondegenerate curves with nonvanishing derivatives and positive `A₃², B₃²`,
both `s56KPaper` and `s56HPaper` strictly disagree with `s56GaussianCurvature_eq` and
`s56MeanCurvVec_eq`. -/
theorem s56_curvature_paper_erratum :
    ∃ (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₂ (p 1) ∧ ContDiffAt ℝ 2 f₄ (p 1) ∧
      ContDiffAt ℝ 2 β (p 0) ∧ ContDiffAt ℝ 2 θ (p 0) ∧
      f₂ (p 1) ≠ 0 ∧ f₄ (p 1) ≠ 0 ∧
      deriv f₂ (p 1) ≠ 0 ∧ deriv f₄ (p 1) ≠ 0 ∧
      deriv β (p 0) ≠ 0 ∧ deriv θ (p 0) ≠ 0 ∧
      0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2 ∧
      0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2 ∧
      (let e := s56Frame f₂ f₄ β θ p
       let h := surfaceHCoeff (s56Surface f₂ f₄ β θ) (s56Scale f₂ f₄ β θ p) e p
       s56KPaper f₂ f₄ β θ p ≠
         PseudoEuclidean.surfaceGaussianCurvature e24Inner (surfaceCurvExt s56Sign e h)
           (s56Sign 0) (s56Sign 1) (e 0) (e 1) ∧
       s56HPaper f₂ f₄ β θ p ≠ meanCurvVec s56Sign e h) := by
  let f₂ : ℝ → ℝ := fun s ↦ 1 * s ^ 2 + 1 * s + 1
  let f₄ : ℝ → ℝ := fun s ↦ 3 * s + 1
  let β : ℝ → ℝ := fun t ↦ 1 * t + 0
  let θ : ℝ → ℝ := fun t ↦ 1 * t ^ 2 + 2 * t + 0
  let p : Fin 2 → ℝ := 0
  have hf₂ : ContDiffAt ℝ 2 f₂ (p 1) := contDiffAt_poly2 1 1 1 (p 1)
  have hf₄ : ContDiffAt ℝ 2 f₄ (p 1) := contDiffAt_affine 3 1 (p 1)
  have hβ : ContDiffAt ℝ 2 β (p 0) := contDiffAt_affine 1 0 (p 0)
  have hθ : ContDiffAt ℝ 2 θ (p 0) := contDiffAt_poly2 1 2 0 (p 0)
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = 0 := rfl
  have hf₂v : f₂ (p 1) = 1 := by simp [f₂, hp1]
  have hf₄v : f₄ (p 1) = 1 := by simp [f₄, hp1]
  have hdf₂ : deriv f₂ (p 1) = 1 := by rw [deriv_poly2]; simp [hp1]
  have hdf₄ : deriv f₄ (p 1) = 3 := by rw [deriv_affine]
  have hdβ : deriv β (p 0) = 1 := by rw [deriv_affine]
  have hdθ : deriv θ (p 0) = 2 := by rw [deriv_poly2]; simp [hp0]
  have hddf₂ : deriv (deriv f₂) (p 1) = 2 := by rw [second_deriv_poly2]; ring
  have hddf₄ : deriv (deriv f₄) (p 1) = 0 := second_deriv_affine 3 1 (p 1)
  have hddβ : deriv (deriv β) (p 0) = 0 := second_deriv_affine 1 0 (p 0)
  have hddθ : deriv (deriv θ) (p 0) = 2 := by rw [second_deriv_poly2]; ring
  have hA : 0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2 := by
    rw [hf₂v, hf₄v, hdβ, hdθ]; norm_num
  have hB : 0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2 := by
    rw [hdf₂, hdf₄]; norm_num
  have hframe := isPseudoOrthonormalFrame_s56Frame (hf₂.differentiableAt (by norm_num))
    (hf₄.differentiableAt (by norm_num)) (hβ.differentiableAt (by norm_num))
    (hθ.differentiableAt (by norm_num)) hA hB
  refine ⟨f₂, f₄, β, θ, p, hf₂, hf₄, hβ, hθ, by rw [hf₂v]; norm_num, by rw [hf₄v]; norm_num,
    by rw [hdf₂]; norm_num, by rw [hdf₄]; norm_num, by rw [hdβ]; norm_num, by rw [hdθ]; norm_num,
    hA, hB, ?_, ?_⟩
  · rw [s56GaussianCurvature_eq hf₂ hf₄ hβ hθ hA hB, s56KPaper_def]
    have hA2 : s56ScaleA f₂ f₄ β θ p ^ 2 = 3 := by
      rw [s56ScaleA_def, Real.sq_sqrt hA.le, hf₂v, hf₄v, hdβ, hdθ]; norm_num
    have hB2 : s56ScaleB f₂ f₄ p ^ 2 = 8 := by
      rw [s56ScaleB_def, Real.sq_sqrt hB.le, hdf₂, hdf₄]; norm_num
    have hA4 : s56ScaleA f₂ f₄ β θ p ^ 4 = 9 := by
      calc s56ScaleA f₂ f₄ β θ p ^ 4 = (s56ScaleA f₂ f₄ β θ p ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hA2]; norm_num
    have hB4 : s56ScaleB f₂ f₄ p ^ 4 = 64 := by
      calc s56ScaleB f₂ f₄ p ^ 4 = (s56ScaleB f₂ f₄ p ^ 2) ^ 2 := by ring
        _ = 64 := by rw [hB2]; norm_num
    rw [hA4, hB4, hA2, hB2, hf₂v, hf₄v, hdf₂, hdf₄, hdβ, hdθ, hddf₂, hddf₄]
    norm_num
  · intro heq
    have hpair := congrArg (fun v ↦ e24Inner v (s56Frame f₂ f₄ β θ p 2)) heq
    rw [s56MeanCurvVec_eq hf₂ hf₄ hβ hθ hA hB, s56HPaper_def] at hpair
    rw [e24Inner_normal_comb_two hframe, e24Inner_normal_comb_two hframe] at hpair
    have hs2 : s56Sign 2 = -1 := rfl
    have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hA_eq : s56ScaleA f₂ f₄ β θ p = Real.sqrt 3 := by
      rw [s56ScaleA_def, hf₂v, hf₄v, hdβ, hdθ]; norm_num
    have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [h3_sq]
    rw [hs2, hA_eq, h3_cube, hf₂v, hf₄v, hdβ, hdθ, hddβ, hddθ] at hpair
    have hnorm : Real.sqrt (1 ^ 2 * 2 ^ 2 - 1 ^ 2 * 1 ^ 2) = Real.sqrt 3 := by norm_num
    rw [hnorm] at hpair
    have hnum : (1 * 1 * (1 * 2 - 2 * 0)) / (2 * (3 * Real.sqrt 3)) * -1 -
        (1 * 1 * (1 * 2 - 2 * 0)) / (2 * Real.sqrt 3) * -1 = 2 / (3 * Real.sqrt 3) := by
      field_simp [h3_pos.ne']; ring
    have hpos : 0 < (2 : ℝ) / (3 * Real.sqrt 3) := by positivity
    linarith

end Theorem3Errata

/-! ### 2. Hyperbolic Surface of Rotation `Υ¹` Errata Counterexamples (Section 3.1) -/

section Upsilon1Errata

/-- Open parameter domain `{p : Fin 3 → ℝ | 0 < p 2}` for `Υ¹` counterexamples with profile
`f₁ = sinh, f₄ = cosh`. -/
def upsilon1ErratumU : Opens (Fin 3 → ℝ) :=
  ⟨{p : Fin 3 → ℝ | 0 < p 2}, isOpen_lt continuous_const (continuous_apply 2)⟩

theorem upsilon1ErratumU_sinh_ne_zero :
    ∀ p ∈ (upsilon1ErratumU : Set (Fin 3 → ℝ)), Real.sinh (p 2) ≠ 0 :=
  fun _ hp ↦ (Real.sinh_pos_iff.mpr hp).ne'

theorem upsilon1ErratumU_cosh_ne_zero :
    ∀ p ∈ (upsilon1ErratumU : Set (Fin 3 → ℝ)), Real.cosh (p 2) ≠ 0 :=
  fun p _ ↦ (Real.cosh_pos (p 2)).ne'

/-- Explicit unit-speed timelike geodesic curve
`s ↦ (0, s - (1/2) log (1 + e^{2s}), arsinh (e^s))` on `upsilon1ErratumU` for profile
`f₁ = sinh, f₄ = cosh`. -/
def upsilon1ErratumGeoCurve (s : ℝ) : upsilon1ErratumU :=
  ⟨![0, s - (1 / 2) * Real.log (1 + Real.exp (2 * s)), Real.arsinh (Real.exp s)],
    Real.arsinh_pos_iff.mpr (Real.exp_pos s)⟩

private lemma upsilon1Erratum_exp_sq (s : ℝ) : Real.exp s ^ 2 = Real.exp (2 * s) := by
  rw [← Real.exp_nat_mul]; simp

private lemma upsilon1ErratumGeoCurve_derivs (s : ℝ) :
    deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 0) s = 0 ∧
    deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 1) s = 1 / (1 + Real.exp (2 * s)) ∧
    deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 2) s =
      Real.exp s / Real.sqrt (1 + Real.exp (2 * s)) := by
  have hx : deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 0) s = 0 := by
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0; exact deriv_const s 0
  have hα : deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 1) s = 1 / (1 + Real.exp (2 * s)) := by
    have hexp2 : HasDerivAt (fun r ↦ 1 + Real.exp (2 * r)) (2 * Real.exp (2 * s)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
        simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
      simpa [mul_comm] using ((Real.hasDerivAt_exp (2 * s)).comp s h1).const_add 1
    have hderiv := ((hasDerivAt_id' s).sub ((hexp2.log (by positivity)).const_mul (1 / 2))).deriv
    change deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 1) s = _ at hderiv
    rw [hderiv]; have hpos : 1 + Real.exp (2 * s) ≠ 0 := by positivity
    field_simp [hpos]; ring
  have ht : deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 2) s =
      Real.exp s / Real.sqrt (1 + Real.exp (2 * s)) := by
    have hderiv := ((Real.hasDerivAt_arsinh (Real.exp s)).comp s (Real.hasDerivAt_exp s)).deriv
    change deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 2) s = _ at hderiv
    rw [hderiv, upsilon1Erratum_exp_sq, inv_mul_eq_div]
  exact ⟨hx, hα, ht⟩

private lemma upsilon1ErratumGeoCurve_isGeodesic :
    (upsilon1Metric upsilon1ErratumU Real.sinh Real.cosh Real.contDiff_sinh.contDiffOn
      Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
      upsilon1ErratumU_cosh_ne_zero).IsPseudoGeodesicCurveOn upsilon1ErratumGeoCurve
      (Ioo (-1) 1) := by
  have hcd : ContDiffOn ℝ 2 (fun s ↦ (upsilon1ErratumGeoCurve s).1) (Ioo (-1) 1) := by
    have hcd_inf : ContDiff ℝ ∞ (fun s ↦ (upsilon1ErratumGeoCurve s).1) :=
      contDiff_pi.mpr fun i ↦ by
        fin_cases i <;> dsimp
        · exact contDiff_const
        · exact contDiff_id.sub (contDiff_const.mul
            (ContDiff.log (contDiff_const.add (Real.contDiff_exp.comp
              (contDiff_const.mul contDiff_id))) fun s ↦ by positivity))
        · exact Real.contDiff_arsinh.comp Real.contDiff_exp
    exact (hcd_inf.of_le (by simp)).contDiffOn
  have hL : ∀ s ∈ Ioo (-1 : ℝ) 1,
      Real.sinh ((upsilon1ErratumGeoCurve s).1 2) ^ 2 *
          deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 0) s ^ 2 -
        Real.cosh ((upsilon1ErratumGeoCurve s).1 2) ^ 2 *
          deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 1) s ^ 2 -
        deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 2) s ^ 2 = -1 := fun s _ ↦ by
    obtain ⟨hx, hα, ht⟩ := upsilon1ErratumGeoCurve_derivs s
    have hcosh : Real.cosh ((upsilon1ErratumGeoCurve s).1 2) =
        Real.sqrt (1 + Real.exp (2 * s)) := by
      change Real.cosh (Real.arsinh (Real.exp s)) = _
      rw [Real.cosh_arsinh, upsilon1Erratum_exp_sq]
    rw [hx, hα, ht, hcosh, div_pow, div_pow, one_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.exp (2 * s)), upsilon1Erratum_exp_sq]
    have hpos : 1 + Real.exp (2 * s) ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hC₁ : ∀ s ∈ Ioo (-1 : ℝ) 1,
      2 * Real.sinh ((upsilon1ErratumGeoCurve s).1 2) ^ 2 *
        deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 0) s = 0 := fun s _ ↦ by
    rw [(upsilon1ErratumGeoCurve_derivs s).1]; ring
  have hC₂ : ∀ s ∈ Ioo (-1 : ℝ) 1,
      -2 * Real.cosh ((upsilon1ErratumGeoCurve s).1 2) ^ 2 *
        deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 1) s = -2 := fun s _ ↦ by
    rw [(upsilon1ErratumGeoCurve_derivs s).2.1]
    have hcosh : Real.cosh ((upsilon1ErratumGeoCurve s).1 2) =
        Real.sqrt (1 + Real.exp (2 * s)) := by
      change Real.cosh (Real.arsinh (Real.exp s)) = _
      rw [Real.cosh_arsinh, upsilon1Erratum_exp_sq]
    rw [hcosh, Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.exp (2 * s))]
    have hpos : 1 + Real.exp (2 * s) ≠ 0 := by positivity
    field_simp [hpos]
  refine upsilon1_clairaut_converse upsilon1ErratumU Real.sinh Real.cosh
    Real.contDiff_sinh.contDiffOn Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
    upsilon1ErratumU_cosh_ne_zero hcd hL hC₁ hC₂ ?_
  intro c d _ hcd _ ⟨t₀, hconst⟩
  let m := (c + d) / 2
  have hm : m ∈ Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hev : (fun s ↦ (upsilon1ErratumGeoCurve s).1 2) =ᶠ[𝓝 m] fun _ ↦ t₀ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) hconst
  have hd0 : deriv (fun s ↦ (upsilon1ErratumGeoCurve s).1 2) m = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hdpos : 0 < deriv (fun s ↦ (upsilon1ErratumGeoCurve s).1 2) m := by
    rw [(upsilon1ErratumGeoCurve_derivs m).2.2]; positivity
  linarith

/-- Euler--Lagrange erratum witness on `Υ¹`: on the genuine unit-speed timelike geodesic
`upsilon1ErratumGeoCurve` (`f₁ = sinh, f₄ = cosh`, `f₄'² - f₁'² = -1`, Lagrangian `-1`), at
`s = 0 ∈ (-1, 1)` the exact Euler--Lagrange equation holds while both candidate `t` equations
(omitting the factor `2` on `f₄' f₄ α̇²`, or flipping the LHS sign to `+2 ẗ`) fail. -/
theorem upsilon1_el_erratum :
    let f₁ : ℝ → ℝ := Real.sinh
    let f₄ : ℝ → ℝ := Real.cosh
    let γ := upsilon1ErratumGeoCurve
    let s : ℝ := 0
    s ∈ Ioo (-1 : ℝ) 1 ∧
    (∀ p ∈ (upsilon1ErratumU : Set (Fin 3 → ℝ)), deriv f₄ (p 2) ^ 2 - deriv f₁ (p 2) ^ 2 = -1) ∧
    (upsilon1Metric upsilon1ErratumU f₁ f₄ Real.contDiff_sinh.contDiffOn
      Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
      upsilon1ErratumU_cosh_ne_zero).IsPseudoGeodesicCurveOn γ (Ioo (-1) 1) ∧
    f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 -
        f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
        deriv (fun r ↦ (γ r).1 2) s ^ 2 = -1 ∧
    deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) s =
      2 * deriv f₁ ((γ s).1 2) * f₁ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 -
        2 * deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 ∧
    deriv (fun r ↦ -2 * deriv (fun q ↦ (γ q).1 2) r) s ≠
      2 * deriv f₁ ((γ s).1 2) * f₁ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 -
        deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 ∧
    2 * deriv (deriv (fun q ↦ (γ q).1 2)) s ≠
      2 * deriv f₁ ((γ s).1 2) * f₁ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 -
        deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 ∧
    2 * deriv (deriv (fun q ↦ (γ q).1 2)) s ≠
      2 * deriv f₁ ((γ s).1 2) * f₁ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 0) s ^ 2 -
        2 * deriv f₄ ((γ s).1 2) * f₄ ((γ s).1 2) * deriv (fun q ↦ (γ q).1 1) s ^ 2 := by
  dsimp only
  have hs : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hunit : ∀ p ∈ (upsilon1ErratumU : Set (Fin 3 → ℝ)),
      deriv Real.cosh (p 2) ^ 2 - deriv Real.sinh (p 2) ^ 2 = -1 := fun p _ ↦ by
    rw [(Real.hasDerivAt_cosh (p 2)).deriv, (Real.hasDerivAt_sinh (p 2)).deriv]
    linarith [Real.cosh_sq_sub_sinh_sq (p 2)]
  have hgeo := upsilon1ErratumGeoCurve_isGeodesic
  have hd_t_eq : deriv (fun q ↦ (upsilon1ErratumGeoCurve q).1 2) =
      fun r ↦ Real.exp r / Real.sqrt (1 + Real.exp (2 * r)) :=
    funext fun r ↦ (upsilon1ErratumGeoCurve_derivs r).2.2
  have h_num : HasDerivAt (fun r : ℝ ↦ Real.exp r) 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  have h_in : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (2 * r)) 2 0 := by
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)
    simpa [mul_comm] using ((Real.hasDerivAt_exp (2 * 0)).comp (0 : ℝ) h2).const_add 1
  have h_den : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + Real.exp (2 * r)))
      (2 / (2 * Real.sqrt 2)) 0 := by
    convert h_in.sqrt (by norm_num) using 1
    norm_num
  have h_div : HasDerivAt (fun r ↦ Real.exp r / Real.sqrt (1 + Real.exp (2 * r)))
      ((1 * Real.sqrt 2 - 1 * (2 / (2 * Real.sqrt 2))) / Real.sqrt 2 ^ 2) 0 := by
    convert h_num.div h_den (Real.sqrt_pos.mpr (by norm_num)).ne' using 1
    norm_num
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hddt_val : deriv (deriv (fun q ↦ (upsilon1ErratumGeoCurve q).1 2)) 0 =
      1 / (2 * Real.sqrt 2) := by
    rw [hd_t_eq, h_div.deriv, hs2_sq]
    field_simp [hs2_pos.ne']
    rw [hs2_sq]; ring
  have hneg2_ddt_val : deriv (fun r ↦ -2 * deriv (fun q ↦ (upsilon1ErratumGeoCurve q).1 2) r) 0 =
      -(1 / Real.sqrt 2) := by
    rw [hd_t_eq]
    have hmul := (h_div.const_mul (-2)).deriv
    change deriv (fun r ↦ -2 * (Real.exp r / Real.sqrt (1 + Real.exp (2 * r)))) 0 = _ at hmul
    rw [hmul, hs2_sq]
    field_simp [hs2_pos.ne']
    rw [hs2_sq]; ring
  have hx0 : deriv (fun q ↦ (upsilon1ErratumGeoCurve q).1 0) 0 = 0 :=
    (upsilon1ErratumGeoCurve_derivs 0).1
  have hα0 : deriv (fun q ↦ (upsilon1ErratumGeoCurve q).1 1) 0 = 1 / 2 := by
    rw [(upsilon1ErratumGeoCurve_derivs 0).2.1]; norm_num
  have ht0 : deriv (fun q ↦ (upsilon1ErratumGeoCurve q).1 2) 0 = 1 / Real.sqrt 2 := by
    rw [(upsilon1ErratumGeoCurve_derivs 0).2.2]; norm_num
  have hsh0 : Real.sinh ((upsilon1ErratumGeoCurve 0).1 2) = 1 := by
    change Real.sinh (Real.arsinh (Real.exp 0)) = 1
    rw [Real.exp_zero, Real.sinh_arsinh]
  have hch0 : Real.cosh ((upsilon1ErratumGeoCurve 0).1 2) = Real.sqrt 2 := by
    change Real.cosh (Real.arsinh (Real.exp 0)) = Real.sqrt 2
    rw [Real.exp_zero, Real.cosh_arsinh]; norm_num
  have hdsh0 : deriv Real.sinh ((upsilon1ErratumGeoCurve 0).1 2) = Real.sqrt 2 := by
    rw [(Real.hasDerivAt_sinh _).deriv, hch0]
  have hdch0 : deriv Real.cosh ((upsilon1ErratumGeoCurve 0).1 2) = 1 := by
    rw [(Real.hasDerivAt_cosh _).deriv, hsh0]
  have hL0 : Real.sinh ((upsilon1ErratumGeoCurve 0).1 2) ^ 2 *
        deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 0) 0 ^ 2 -
      Real.cosh ((upsilon1ErratumGeoCurve 0).1 2) ^ 2 *
        deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 1) 0 ^ 2 -
      deriv (fun r ↦ (upsilon1ErratumGeoCurve r).1 2) 0 ^ 2 = -1 := by
    rw [hsh0, hch0, hx0, hα0, ht0, div_pow, one_pow, hs2_sq]; norm_num
  have h_true : -(1 / Real.sqrt 2) = -(Real.sqrt 2 / 2) := by
    field_simp [hs2_pos.ne']
    linarith [hs2_sq]
  refine ⟨hs, hunit, hgeo, hL0, ?_, ?_, ?_, ?_⟩
  · rw [hneg2_ddt_val, hx0, hα0, hdsh0, hdch0, hsh0, hch0]
    linear_combination h_true
  · rw [hneg2_ddt_val, hx0, hα0, hdsh0, hdch0, hsh0, hch0]
    intro h
    have hval : -(1 / Real.sqrt 2) = -(Real.sqrt 2 / 4) := by linear_combination h
    rw [h_true] at hval
    have hpos : 0 < Real.sqrt 2 := hs2_pos
    linarith
  · rw [hddt_val, hx0, hα0, hdsh0, hdch0, hsh0, hch0]
    intro h
    have hpos_lhs : 0 < 2 * (1 / (2 * Real.sqrt 2)) := by positivity
    have hneg_rhs : 2 * Real.sqrt 2 * 1 * 0 ^ 2 - 1 * Real.sqrt 2 * (1 / 2) ^ 2 < 0 := by
      nlinarith [hs2_pos]
    linarith
  · rw [hddt_val, hx0, hα0, hdsh0, hdch0, hsh0, hch0]
    intro h
    have hpos_lhs : 0 < 2 * (1 / (2 * Real.sqrt 2)) := by positivity
    have hneg_rhs : 2 * Real.sqrt 2 * 1 * 0 ^ 2 - 2 * 1 * Real.sqrt 2 * (1 / 2) ^ 2 < 0 := by
      nlinarith [hs2_pos]
    linarith

/-- Unrepresentability counterexample for the candidate `(cos φ₁, cosh θ₁ sin φ₁, sinh θ₁ sin φ₁)`
angle ansatz on `Υ¹`: with `f₁ = sinh, f₄ = cosh` at `t = arsinh 2` (`f₁ t = 2`, `f₄ t = √5`), the
genuine unit timelike tangent vector `(ẋ, α̇, ṫ) = (1, 1, 0)` has `upsilon1Metric` and ambient
`e24Inner` norm-squared `-1`, yet admits no angle pair `(φ₁, θ₁) : ℝ × ℝ` satisfying
`f₁ ẋ = cos φ₁`, `f₄ α̇ = cosh θ₁ sin φ₁`, and `ṫ = sinh θ₁ sin φ₁`. -/
theorem upsilon1_eq_3_4_unrepresentable_witness :
    let f₁ : ℝ → ℝ := Real.sinh
    let f₄ : ℝ → ℝ := Real.cosh
    let t : ℝ := Real.arsinh 2
    let p0 : Fin 3 → ℝ := ![0, 0, t]
    let v : Fin 3 → ℝ := ![1, 1, 0]
    ∃ hp0 : p0 ∈ (upsilon1ErratumU : Set (Fin 3 → ℝ)),
      (∀ q ∈ (upsilon1ErratumU : Set (Fin 3 → ℝ)), deriv f₄ (q 2) ^ 2 - deriv f₁ (q 2) ^ 2 = -1) ∧
      f₁ t = 2 ∧ f₄ t = Real.sqrt 5 ∧
      upsilon1Metric upsilon1ErratumU f₁ f₄ Real.contDiff_sinh.contDiffOn
        Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
        upsilon1ErratumU_cosh_ne_zero ⟨p0, hp0⟩ v v = -1 ∧
      e24Inner (fderiv ℝ (upsilon1Map f₁ f₄) p0 v) (fderiv ℝ (upsilon1Map f₁ f₄) p0 v) = -1 ∧
      f₁ t ^ 2 * v 0 ^ 2 - f₄ t ^ 2 * v 1 ^ 2 - v 2 ^ 2 = -1 ∧
      ¬ ∃ φ₁ θ₁ : ℝ,
        f₁ t * v 0 = Real.cos φ₁ ∧
        f₄ t * v 1 = Real.cosh θ₁ * Real.sin φ₁ ∧
        v 2 = Real.sinh θ₁ * Real.sin φ₁ := by
  dsimp only
  have ht_pos : 0 < Real.arsinh 2 := Real.arsinh_pos_iff.mpr (by norm_num)
  have hp0 : (![0, 0, Real.arsinh 2] : Fin 3 → ℝ) ∈ (upsilon1ErratumU : Set (Fin 3 → ℝ)) := ht_pos
  have hunit : ∀ q ∈ (upsilon1ErratumU : Set (Fin 3 → ℝ)),
      deriv Real.cosh (q 2) ^ 2 - deriv Real.sinh (q 2) ^ 2 = -1 := fun q _ ↦ by
    rw [(Real.hasDerivAt_cosh (q 2)).deriv, (Real.hasDerivAt_sinh (q 2)).deriv]
    linarith [Real.cosh_sq_sub_sinh_sq (q 2)]
  have hf₁ : Real.sinh (Real.arsinh 2) = 2 := Real.sinh_arsinh 2
  have hf₄ : Real.cosh (Real.arsinh 2) = Real.sqrt 5 := by
    rw [Real.cosh_arsinh]; norm_num
  let v : Fin 3 → ℝ := ![1, 1, 0]
  have hL : Real.sinh (Real.arsinh 2) ^ 2 * v 0 ^ 2 -
      Real.cosh (Real.arsinh 2) ^ 2 * v 1 ^ 2 - v 2 ^ 2 = -1 := by
    rw [hf₁, hf₄, Real.sq_sqrt (by norm_num)]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hmet : upsilon1Metric upsilon1ErratumU Real.sinh Real.cosh Real.contDiff_sinh.contDiffOn
      Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
      upsilon1ErratumU_cosh_ne_zero ⟨![0, 0, Real.arsinh 2], hp0⟩ v v = -1 := by
    let pU : upsilon1ErratumU := ⟨![0, 0, Real.arsinh 2], hp0⟩
    let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) pU := v
    change upsilon1Metric upsilon1ErratumU Real.sinh Real.cosh Real.contDiff_sinh.contDiffOn
      Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
      upsilon1ErratumU_cosh_ne_zero pU vT vT = -1
    rw [upsilon1Metric_apply]
    change Real.sinh (Real.arsinh 2) ^ 2 * v 0 * v 0 -
        Real.cosh (Real.arsinh 2) ^ 2 * v 1 * v 1 - v 2 * v 2 = -1
    calc Real.sinh (Real.arsinh 2) ^ 2 * v 0 * v 0 -
          Real.cosh (Real.arsinh 2) ^ 2 * v 1 * v 1 - v 2 * v 2
        = Real.sinh (Real.arsinh 2) ^ 2 * v 0 ^ 2 -
          Real.cosh (Real.arsinh 2) ^ 2 * v 1 ^ 2 - v 2 ^ 2 := by ring
      _ = -1 := hL
  have hpull : e24Inner (fderiv ℝ (upsilon1Map Real.sinh Real.cosh) ![0, 0, Real.arsinh 2] v)
      (fderiv ℝ (upsilon1Map Real.sinh Real.cosh) ![0, 0, Real.arsinh 2] v) = -1 := by
    rw [← upsilon1Metric_eq_pullback upsilon1ErratumU Real.sinh Real.cosh
      Real.contDiff_sinh.contDiffOn Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
      upsilon1ErratumU_cosh_ne_zero hunit ⟨![0, 0, Real.arsinh 2], hp0⟩ v v]
    exact hmet
  refine ⟨hp0, hunit, hf₁, hf₄, hmet, hpull, hL, ?_⟩
  rintro ⟨φ₁, θ₁, hcos, _, _⟩
  rw [hf₁] at hcos
  have h1 : (2 : ℝ) * (![1, 1, 0] : Fin 3 → ℝ) 0 = 2 := by simp
  rw [h1] at hcos
  linarith [Real.cos_le_one φ₁]

/-- Converse Clairaut counterexample on `Υ¹` without constant speed: the `C^∞` non-constant-speed
reparametrized meridian `s ↦ (0, 0, s² + 1)` on `(0, 1)` on `Υ¹` (`f₁ = sinh, f₄ = cosh`) has
constant Clairaut invariants `2 f₁² ẋ = 0` and `-2 f₄² α̇ = 0`, strictly timelike nonzero velocity
everywhere on `(0, 1)`, and no open subinterval on which `t` is constant, yet is not a geodesic
of `upsilon1Metric`. -/
theorem upsilon1_converse_false_without_constantSpeed :
    let γ : ℝ → upsilon1ErratumU :=
      fun s ↦ ⟨![0, 0, s ^ 2 + 1], by change 0 < s ^ 2 + 1; positivity⟩
    ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo 0 1) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1,
      2 * Real.sinh ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s = 0) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1,
      -2 * Real.cosh ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s = 0) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1,
      deriv (fun r ↦ (γ r).1) s ≠ 0 ∧
      upsilon1Metric upsilon1ErratumU Real.sinh Real.cosh Real.contDiff_sinh.contDiffOn
        Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
        upsilon1ErratumU_cosh_ne_zero (γ s)
        (deriv (fun r ↦ (γ r).1) s) (deriv (fun r ↦ (γ r).1) s) < 0) ∧
    (∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 →
      ¬ ∃ t₀ : ℝ, ∀ s ∈ Ioo c d, (γ s).1 2 = t₀) ∧
    ¬ (upsilon1Metric upsilon1ErratumU Real.sinh Real.cosh Real.contDiff_sinh.contDiffOn
        Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
        upsilon1ErratumU_cosh_ne_zero).IsPseudoGeodesicCurveOn γ (Ioo 0 1) := by
  dsimp only
  let γ : ℝ → upsilon1ErratumU :=
    fun s ↦ ⟨![0, 0, s ^ 2 + 1], by change 0 < s ^ 2 + 1; positivity⟩
  have hcd : ContDiffOn ℝ 2 (fun s ↦ (γ s).1) (Ioo 0 1) := by
    have hcd_inf : ContDiff ℝ ∞ (fun s ↦ (γ s).1) := contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> dsimp
      · exact contDiff_const
      · exact contDiff_const
      · exact (contDiff_id.pow 2).add contDiff_const
    exact (hcd_inf.of_le (by simp)).contDiffOn
  have hdx : ∀ s : ℝ, deriv (fun r ↦ (γ r).1 0) s = 0 := fun s ↦ by
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0; exact deriv_const s 0
  have hdα : ∀ s : ℝ, deriv (fun r ↦ (γ r).1 1) s = 0 := fun s ↦ by
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0; exact deriv_const s 0
  have hdt : ∀ s : ℝ, deriv (fun r ↦ (γ r).1 2) s = 2 * s := fun s ↦ by
    have h : HasDerivAt (fun r : ℝ ↦ r ^ 2 + 1) (2 * s) s := by
      simpa [pow_one] using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
    exact h.deriv
  have hdγ : ∀ s : ℝ, deriv (fun r ↦ (γ r).1) s = ![0, 0, 2 * s] := fun s ↦ by
    have h : HasDerivAt (fun r ↦ (γ r).1) ![0, 0, 2 * s] s := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> dsimp
      · exact hasDerivAt_const s 0
      · exact hasDerivAt_const s 0
      · change HasDerivAt (fun r : ℝ ↦ r ^ 2 + 1) (2 * s) s
        simpa [pow_one] using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
    exact h.deriv
  refine ⟨hcd, fun s _ ↦ by rw [hdx s]; ring, fun s _ ↦ by rw [hdα s]; ring,
    fun s hs ↦ ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hdγ s]
      intro h0
      have h2 := congrFun h0 2
      change 2 * s = 0 at h2
      linarith [hs.1]
    · let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (γ s) := deriv (fun r ↦ (γ r).1) s
      change upsilon1Metric upsilon1ErratumU Real.sinh Real.cosh Real.contDiff_sinh.contDiffOn
        Real.contDiff_cosh.contDiffOn upsilon1ErratumU_sinh_ne_zero
        upsilon1ErratumU_cosh_ne_zero (γ s) vT vT < 0
      rw [upsilon1Metric_apply]
      have hv0 : (vT : Fin 3 → ℝ) 0 = 0 := by
        change deriv (fun r ↦ (γ r).1) s 0 = 0
        rw [hdγ s]; rfl
      have hv1 : (vT : Fin 3 → ℝ) 1 = 0 := by
        change deriv (fun r ↦ (γ r).1) s 1 = 0
        rw [hdγ s]; rfl
      have hv2 : (vT : Fin 3 → ℝ) 2 = 2 * s := by
        change deriv (fun r ↦ (γ r).1) s 2 = 2 * s
        rw [hdγ s]; rfl
      rw [hv0, hv1, hv2]
      nlinarith [hs.1]
  · intro c d _ hcd_lt _ ⟨t₀, hconst⟩
    let m := (c + d) / 2
    have hm_cd : m ∈ Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_01 : m ∈ Ioo 0 1 := ⟨by linarith [hm_cd.1], by linarith [hm_cd.2]⟩
    have hev : (fun s ↦ (γ s).1 2) =ᶠ[𝓝 m] fun _ ↦ t₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm_cd) hconst
    have hd0 : deriv (fun s ↦ (γ s).1 2) m = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [hdt m] at hd0
    linarith [hm_01.1]
  · intro hgeo
    obtain ⟨_, c₀, hc₀⟩ := upsilon1_clairaut_forward upsilon1ErratumU Real.sinh Real.cosh
      Real.contDiff_sinh.contDiffOn Real.contDiff_cosh.contDiffOn
      upsilon1ErratumU_sinh_ne_zero upsilon1ErratumU_cosh_ne_zero hgeo
    have h1 : (1 / 4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    have h2 : (3 / 4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    have hc1 := hc₀ (1 / 4) h1
    have hc2 := hc₀ (3 / 4) h2
    rw [hdx, hdα, hdt] at hc1 hc2
    norm_num at hc1 hc2
    linarith

end Upsilon1Errata

/-! ### 3. Unified References to Sibling-Module Source Discrepancy Witnesses -/

section UnifiedErrata

/-- Unified reference to the classical Clairaut converse counterexample from `ClassicalClairaut`:
omitting constant speed renders the converse false on the unit 2-sphere. -/
theorem classicalClairaut_converse_erratum :
    ∃ (γ : ℝ → WithMetric (classicalRotMetric sphereUpperU Real.cos Real.sin
        (fun _ _ ↦ Real.contDiff_cos.contDiffAt)
        (fun _ _ ↦ Real.contDiff_sin.contDiffAt)
        sphereUpperU_r_pos sphereUpperU_reg)),
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Ioo (1 / 2) 1) ∧
      (∀ t ∈ Ioo (1 / 2) 1,
        0 < ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) t‖) ∧
      IsMeridianAngleOn γ (Ioo (1 / 2) 1) (fun _ ↦ 0) ∧
      (∀ t ∈ Ioo (1 / 2) 1,
        axisDist (classicalRotMap Real.cos Real.sin (γ t).ofWithMetric.1) * Real.sin 0 = 0) ∧
      (∀ c d : ℝ, 1 / 2 ≤ c → c < d → d ≤ 1 →
        ¬ ∃ u₀ : ℝ, ∀ t ∈ Ioo c d, (γ t).ofWithMetric.1 0 = u₀) ∧
      ¬ TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) :=
  classicalClairaut_converse_false_without_constantSpeed

/-- Unified reference to the candidate `S₂₃` normal-frame counterexample from
`RotationalSurface23`: the candidate normals `s23E3Paper` and `s23E4Paper` fail orthogonality to
`∂_t S₂₃` and `∂_s S₂₃`. -/
theorem s23_paper_normal_erratum :
    ∃ (f₁ f₂ y z : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₁ (p 1) ∧ ContDiffAt ℝ 2 f₂ (p 1) ∧
      ContDiffAt ℝ 2 y (p 0) ∧ ContDiffAt ℝ 2 z (p 0) ∧
      0 < f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2 + f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 ∧
      0 < deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2 ∧
      e24Inner (PseudoEuclidean.coordPartial 0 (s23Surface f₁ f₂ y z) p)
        (s23E3Paper f₁ f₂ y z p) ≠ 0 ∧
      e24Inner (PseudoEuclidean.coordPartial 1 (s23Surface f₁ f₂ y z) p)
        (s23E4Paper f₁ f₂ y z p) ≠ 0 :=
  s23_paper_normal_erratum_witness

/-- Unified reference to the two counterexamples for the candidate `Υ¹` timelike angle ansatz:
non-unit-timelike norm (`paper_eq_3_4_not_unit_timelike`) and unrepresentability of a genuine unit
timelike tangent vector (`upsilon1_eq_3_4_unrepresentable_witness`). -/
theorem upsilon1_angle_ansatz_errata :
    (let φ₁ : ℝ := Real.pi / 2
     let θ₁ : ℝ := 1
     Real.cos φ₁ ^ 2 - (Real.cosh θ₁ * Real.sin φ₁) ^ 2 -
       (Real.sinh θ₁ * Real.sin φ₁) ^ 2 < -1) ∧
    (¬ ∃ φ₁ θ₁ : ℝ,
      Real.sinh (Real.arsinh 2) * 1 = Real.cos φ₁ ∧
      Real.cosh (Real.arsinh 2) * 1 = Real.cosh θ₁ * Real.sin φ₁ ∧
      0 = Real.sinh θ₁ * Real.sin φ₁) :=
  ⟨paper_eq_3_4_not_unit_timelike,
    let ⟨_, _, _, _, _, _, _, hnone⟩ := upsilon1_eq_3_4_unrepresentable_witness
    hnone⟩

/-- Master bundle combining verified errata counterexamples for classical Clairaut's converse, the
`S₁₄`, `S₂₃`, and `S₅₆` frames and curvatures, and the `Υ¹` timelike angle ansatz. -/
theorem section2_and_upsilon1_errata_summary :
    (∃ (γ : ℝ → WithMetric (classicalRotMetric sphereUpperU Real.cos Real.sin
        (fun _ _ ↦ Real.contDiff_cos.contDiffAt)
        (fun _ _ ↦ Real.contDiff_sin.contDiffAt)
        sphereUpperU_r_pos sphereUpperU_reg)),
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Ioo (1 / 2) 1) ∧
      (∀ t ∈ Ioo (1 / 2) 1,
        0 < ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) t‖) ∧
      IsMeridianAngleOn γ (Ioo (1 / 2) 1) (fun _ ↦ 0) ∧
      (∀ t ∈ Ioo (1 / 2) 1,
        axisDist (classicalRotMap Real.cos Real.sin (γ t).ofWithMetric.1) * Real.sin 0 = 0) ∧
      (∀ c d : ℝ, 1 / 2 ≤ c → c < d → d ≤ 1 →
        ¬ ∃ u₀ : ℝ, ∀ t ∈ Ioo c d, (γ t).ofWithMetric.1 0 = u₀) ∧
      ¬ TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1)) ∧
    (∃ (f₁ f₄ x α : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₁ (p 1) ∧ ContDiffAt ℝ 2 f₄ (p 1) ∧
      ContDiffAt ℝ 2 x (p 0) ∧ ContDiffAt ℝ 2 α (p 0) ∧
      0 < f₄ (p 1) ^ 2 * deriv α (p 0) ^ 2 - f₁ (p 1) ^ 2 * deriv x (p 0) ^ 2 ∧
      0 < deriv f₄ (p 1) ^ 2 - deriv f₁ (p 1) ^ 2 ∧
      (let e := s14Frame f₁ f₄ x α p
       let h := surfaceHCoeff (s14Surface f₁ f₄ x α) (s14Scale f₁ f₄ x α p) e p
       s14KPaper f₁ f₄ x α p ≠
         PseudoEuclidean.surfaceGaussianCurvature e24Inner (surfaceCurvExt s14Sign e h)
           (s14Sign 0) (s14Sign 1) (e 0) (e 1) ∧
       s14HPaper f₁ f₄ x α p ≠ meanCurvVec s14Sign e h)) ∧
    (∃ (f₁ f₂ y z : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₁ (p 1) ∧ ContDiffAt ℝ 2 f₂ (p 1) ∧
      ContDiffAt ℝ 2 y (p 0) ∧ ContDiffAt ℝ 2 z (p 0) ∧
      0 < f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2 + f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 ∧
      0 < deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2 ∧
      e24Inner (PseudoEuclidean.coordPartial 0 (s23Surface f₁ f₂ y z) p)
        (s23E3Paper f₁ f₂ y z p) ≠ 0 ∧
      e24Inner (PseudoEuclidean.coordPartial 1 (s23Surface f₁ f₂ y z) p)
        (s23E4Paper f₁ f₂ y z p) ≠ 0) ∧
    (∃ (f₁ f₂ y z : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₁ (p 1) ∧ ContDiffAt ℝ 2 f₂ (p 1) ∧
      ContDiffAt ℝ 2 y (p 0) ∧ ContDiffAt ℝ 2 z (p 0) ∧
      0 < f₁ (p 1) ^ 2 * deriv y (p 0) ^ 2 + f₂ (p 1) ^ 2 * deriv z (p 0) ^ 2 ∧
      0 < deriv f₁ (p 1) ^ 2 + deriv f₂ (p 1) ^ 2 ∧
      (let e := s23Frame f₁ f₂ y z p
       let h := surfaceHCoeff (s23Surface f₁ f₂ y z) (s23Scale f₁ f₂ y z p) e p
       s23KPaper f₁ f₂ y z p ≠
         PseudoEuclidean.surfaceGaussianCurvature e24Inner (surfaceCurvExt s23Sign e h)
           (s23Sign 0) (s23Sign 1) (e 0) (e 1) ∧
       s23HPaper f₁ f₂ y z p ≠ meanCurvVec s23Sign e h)) ∧
    (∃ (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₂ (p 1) ∧ ContDiffAt ℝ 2 f₄ (p 1) ∧
      ContDiffAt ℝ 2 β (p 0) ∧ ContDiffAt ℝ 2 θ (p 0) ∧
      0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2 ∧
      0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2 ∧
      (let e := s56Frame f₂ f₄ β θ p
       let h := surfaceHCoeff (s56Surface f₂ f₄ β θ) (s56Scale f₂ f₄ β θ p) e p
       s56KPaper f₂ f₄ β θ p ≠
         PseudoEuclidean.surfaceGaussianCurvature e24Inner (surfaceCurvExt s56Sign e h)
           (s56Sign 0) (s56Sign 1) (e 0) (e 1) ∧
       s56HPaper f₂ f₄ β θ p ≠ meanCurvVec s56Sign e h)) ∧
    (¬ ∃ φ₁ θ₁ : ℝ,
      Real.sinh (Real.arsinh 2) * 1 = Real.cos φ₁ ∧
      Real.cosh (Real.arsinh 2) * 1 = Real.cosh θ₁ * Real.sin φ₁ ∧
      0 = Real.sinh θ₁ * Real.sin φ₁) := by
  refine ⟨classicalClairaut_converse_erratum, ?_, s23_paper_normal_erratum, ?_, ?_, ?_⟩
  · obtain ⟨f₁, f₄, x, α, p, hf₁, hf₄, hx, hα, _, _, _, _, _, _, hA, hB, hK, hH⟩ :=
      s14_curvature_paper_erratum
    exact ⟨f₁, f₄, x, α, p, hf₁, hf₄, hx, hα, hA, hB, hK, hH⟩
  · obtain ⟨f₁, f₂, y, z, p, hf₁, hf₂, hy, hz, _, _, _, _, _, _, hA, hB, hK, hH⟩ :=
      s23_curvature_paper_erratum
    exact ⟨f₁, f₂, y, z, p, hf₁, hf₂, hy, hz, hA, hB, hK, hH⟩
  · obtain ⟨f₂, f₄, β, θ, p, hf₂, hf₄, hβ, hθ, _, _, _, _, _, _, hA, hB, hK, hH⟩ :=
      s56_curvature_paper_erratum
    exact ⟨f₂, f₄, β, θ, p, hf₂, hf₄, hβ, hθ, hA, hB, hK, hH⟩
  · obtain ⟨_, _, _, _, _, _, _, hnone⟩ := upsilon1_eq_3_4_unrepresentable_witness
    exact hnone

end UnifiedErrata

end Papers.arxiv_2108_00224
