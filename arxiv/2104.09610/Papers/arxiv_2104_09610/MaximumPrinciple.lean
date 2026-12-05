module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Balisacan, Monique Chyba, Corey
   Shanbrom, George Wilkens, "Geometric methods for efficient planar swimming of copepod
   nauplii", arXiv:2104.09610 (v1), https://arxiv.org/abs/2104.09610, DOI:
   https://doi.org/10.3390/mi12060706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09610.Model
public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
public import PaperLib.Geometry.SubRiemannian.NormalExtremal

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mechanical Energy, Pontryagin Maximum Principle, and Normal Extremals for Copepod Swimming

This module formalizes the mechanical energy functional, the control-affine and sub-Riemannian
Hamiltonians, the free-time and fixed-time Pontryagin Maximum Principle (Theorem 2.1 and
Section 2.4), normal sub-Riemannian energy conservation, and the pure-rotation hypotenuse analysis
in the rotation triangle `𝒯` (Section 3.3) of `arXiv:2104.09610v1`.

## Main declarations
- `Papers.arxiv_2104_09610.copepodEnergy`: mechanical energy functional
  `∫ t in t₀..tf, (u₁ t ^ 2 + u₂ t ^ 2)` (`eq: translationalenergy2`).
- `Papers.arxiv_2104_09610.copepodHamiltonian`,
  `Papers.arxiv_2104_09610.copepodNormalHamiltonian`,
  `Papers.arxiv_2104_09610.copepodSubRiemannianHamiltonian`: Pontryagin Hamiltonian
  (`eq: hamiltonian`), normal Hamiltonian `H_n` (`p₀ = -1/2`), and sub-Riemannian kinetic
  Hamiltonian `H_{sR} = (1/2)(P₁² + P₂²)` (Section 3.3).
- `Papers.arxiv_2104_09610.copepodNormalHamiltonian_le_subRiemannianHamiltonian`,
  `Papers.arxiv_2104_09610.copepodNormalHamiltonian_eq_subRiemannianHamiltonian_iff`:
  pointwise Legendre–Fenchel maximization of `H_n` over `(u₁, u₂)` yielding `H_{sR}`.
- `Papers.arxiv_2104_09610.copepod_normalExtremal_energy_conservation`,
  `Papers.arxiv_2104_09610.copepod_arcLength_geodesic_energy_half`: conservation of `H_{sR}`
  along normal extremals and arc-length parametrization criterion `H_{sR} = 1/2`.
- `Papers.arxiv_2104_09610.copepodAugmentedField`,
  `Papers.arxiv_2104_09610.isRegularControlField_copepodAugmentedField`: 6-dimensional augmented
  state-energy vector field `(x, y, φ, θ₁, θ₂, E)` and its uniform regularity on control balls.
- `Papers.arxiv_2104_09610.copepod_pontryagin_maximum_principle_freeHorizon`,
  `Papers.arxiv_2104_09610.copepod_pontryagin_maximum_principle_fixedHorizon`:
  Theorem 2.1 free-horizon PMP and Section 2.4 fixed-horizon
  `[0, 2π]` PMP.
- `Papers.arxiv_2104_09610.inRotationTriangle`,
  `Papers.arxiv_2104_09610.hypotenuse_pure_rotation`: Section 3.3 rotation triangle `𝒯` and
  zero-displacement pure rotation along its hypotenuse `θ₁(t) = π - t`, `θ₂(t) = 2π - t`.

## Source correspondence
- `copepod_draft_v.arxiv.afterreviews.tex`: Section 2.3 (`eq: translationalenergy2`),
  Section 2.4 (`eq: hamiltonian`, fixed-time `[0, 2π]` modification),
  Section 3.3 (`\label{subsec: normal}`, normal Hamiltonian `H_n`, sub-Riemannian Hamiltonian
  `H_{sR}`, and rotation triangle `𝒯`).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2104_09610

open Filter MeasureTheory Real Set
open scoped Topology

@[expose] public section

/-! ### Mechanical Energy and Hamiltonians -/

/-- Mechanical energy functional `E(u₁, u₂) = ∫ t in t₀..tf, (u₁(t)² + u₂(t)²)`
(`eq: translationalenergy2`). -/
noncomputable def copepodEnergy (t₀ tf : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..tf, (u₁ t ^ 2 + u₂ t ^ 2)

/-- Definitional unfolding of `copepodEnergy`. -/
theorem copepodEnergy_def (t₀ tf : ℝ) (u₁ u₂ : ℝ → ℝ) :
    copepodEnergy t₀ tf u₁ u₂ = ∫ t in t₀..tf, (u₁ t ^ 2 + u₂ t ^ 2) :=
  rfl

/-- Pontryagin control Hamiltonian
`H(q, u, p, p₀) = ⟪p, u₁ F₁(q) + u₂ F₂(q)⟫ + p₀ (u₁² + u₂²)` (`eq: hamiltonian`). -/
noncomputable def copepodHamiltonian (q : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ)
    (p : EuclideanSpace ℝ (Fin 5)) (p₀ : ℝ) : ℝ :=
  inner ℝ p (u.1 • copepodF1 q + u.2 • copepodF2 q) + p₀ * (u.1 ^ 2 + u.2 ^ 2)

/-- Definitional unfolding of `copepodHamiltonian`. -/
theorem copepodHamiltonian_def (q : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ)
    (p : EuclideanSpace ℝ (Fin 5)) (p₀ : ℝ) :
    copepodHamiltonian q u p p₀ =
      inner ℝ p (u.1 • copepodF1 q + u.2 • copepodF2 q) + p₀ * (u.1 ^ 2 + u.2 ^ 2) :=
  rfl

/-- Expanded evaluation of `copepodHamiltonian` in terms of the dual momenta `⟪p, F₁(q)⟫` and
`⟪p, F₂(q)⟫`. -/
@[simp]
theorem copepodHamiltonian_apply (q : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ)
    (p : EuclideanSpace ℝ (Fin 5)) (p₀ : ℝ) :
    copepodHamiltonian q u p p₀ =
      u.1 * inner ℝ p (copepodF1 q) + u.2 * inner ℝ p (copepodF2 q) +
        p₀ * (u.1 ^ 2 + u.2 ^ 2) := by
  simp [copepodHamiltonian, inner_add_right, inner_smul_right]

/-- Normal Pontryagin Hamiltonian `H_n(q, u, p) = H(q, u, p, -1/2)` (Section 3.3). -/
noncomputable def copepodNormalHamiltonian (q : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ)
    (p : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  copepodHamiltonian q u p (-(1 / 2 : ℝ))

/-- Definitional unfolding of `copepodNormalHamiltonian`. -/
theorem copepodNormalHamiltonian_def (q : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ)
    (p : EuclideanSpace ℝ (Fin 5)) :
    copepodNormalHamiltonian q u p = copepodHamiltonian q u p (-(1 / 2 : ℝ)) :=
  rfl

/-- Expanded evaluation of `copepodNormalHamiltonian`. -/
@[simp]
theorem copepodNormalHamiltonian_apply (q : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ)
    (p : EuclideanSpace ℝ (Fin 5)) :
    copepodNormalHamiltonian q u p =
      u.1 * inner ℝ p (copepodF1 q) + u.2 * inner ℝ p (copepodF2 q) -
        (1 / 2 : ℝ) * (u.1 ^ 2 + u.2 ^ 2) := by
  simp [copepodNormalHamiltonian, sub_eq_add_neg]

/-- Orthonormal horizontal frame `![copepodF1, copepodF2]` of the two-legged copepod swimmer. -/
noncomputable def copepodFrame :
    Fin 2 → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  ![copepodF1, copepodF2]

/-- Definitional unfolding of `copepodFrame`. -/
theorem copepodFrame_def : copepodFrame = ![copepodF1, copepodF2] := rfl

@[simp]
theorem copepodFrame_zero : copepodFrame 0 = copepodF1 := rfl

@[simp]
theorem copepodFrame_one : copepodFrame 1 = copepodF2 := rfl

/-- Sub-Riemannian kinetic Hamiltonian `H_{sR}(q, p)` induced by `copepodFrame` (Section 3.3). -/
noncomputable def copepodSubRiemannianHamiltonian (q p : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  TauCeti.subRiemannianHamiltonian copepodFrame q (innerSL ℝ p)

/-- Definitional unfolding of `copepodSubRiemannianHamiltonian`. -/
theorem copepodSubRiemannianHamiltonian_def (q p : EuclideanSpace ℝ (Fin 5)) :
    copepodSubRiemannianHamiltonian q p =
      TauCeti.subRiemannianHamiltonian copepodFrame q (innerSL ℝ p) :=
  rfl

/-- Explicit quadratic form `H_{sR}(q, p) = (1/2)(P₁² + P₂²)` with `P_i = ⟪p, F_i(q)⟫`
(Section 3.3). -/
theorem copepodSubRiemannianHamiltonian_eq (q p : EuclideanSpace ℝ (Fin 5)) :
    copepodSubRiemannianHamiltonian q p =
      (1 / 2 : ℝ) * (inner ℝ p (copepodF1 q) ^ 2 + inner ℝ p (copepodF2 q) ^ 2) := by
  simp [copepodSubRiemannianHamiltonian, Fin.sum_univ_two]

/-- Pointwise upper bound `H_n(q, u, p) ≤ H_{sR}(q, p)` for all controls `u : ℝ × ℝ`. -/
theorem copepodNormalHamiltonian_le_subRiemannianHamiltonian
    (q : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 5)) :
    copepodNormalHamiltonian q u p ≤ copepodSubRiemannianHamiltonian q p := by
  rw [copepodNormalHamiltonian_apply, copepodSubRiemannianHamiltonian_eq]
  have hsq : 0 ≤ (u.1 - inner ℝ p (copepodF1 q)) ^ 2 + (u.2 - inner ℝ p (copepodF2 q)) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Equality `H_n(q, u, p) = H_{sR}(q, p)` holds if and only if `u = (⟪p, F₁(q)⟫, ⟪p, F₂(q)⟫)`. -/
theorem copepodNormalHamiltonian_eq_subRiemannianHamiltonian_iff
    (q : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 5)) :
    copepodNormalHamiltonian q u p = copepodSubRiemannianHamiltonian q p ↔
      u = (inner ℝ p (copepodF1 q), inner ℝ p (copepodF2 q)) := by
  rw [copepodNormalHamiltonian_apply, copepodSubRiemannianHamiltonian_eq]
  constructor
  · intro heq
    have hsum :
        (u.1 - inner ℝ p (copepodF1 q)) ^ 2 + (u.2 - inner ℝ p (copepodF2 q)) ^ 2 = 0 := by
      linarith
    have h1 : u.1 - inner ℝ p (copepodF1 q) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u.2 - inner ℝ p (copepodF2 q))])
        (sq_nonneg _))
    have h2 : u.2 - inner ℝ p (copepodF2 q) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u.1 - inner ℝ p (copepodF1 q))])
        (sq_nonneg _))
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  · rintro rfl
    ring

/-- Conservation of `H_{sR}` along any normal sub-Riemannian extremal `(q, p)` on a convex set
`s ⊆ ℝ` (Section 3.3). -/
theorem copepod_normalExtremal_energy_conservation
    {q : ℝ → EuclideanSpace ℝ (Fin 5)} {p : ℝ → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn copepodFrame q p s) (hs : Convex ℝ s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    copepodSubRiemannianHamiltonian (q t) ((InnerProductSpace.toDual ℝ _).symm (p t)) =
      copepodSubRiemannianHamiltonian (q t₀) ((InnerProductSpace.toDual ℝ _).symm (p t₀)) := by
  have h1 : innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).symm (p t)) = p t :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).apply_symm_apply (p t)
  have h0 :
      innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).symm (p t₀)) = p t₀ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).apply_symm_apply (p t₀)
  simp only [copepodSubRiemannianHamiltonian_def, h1, h0]
  exact hext.subRiemannianHamiltonian_eq_of_convex hs ht ht₀

/-- Arc-length geodesic energy characterization (Section 3.3): `H_{sR}(q, p) = 1/2` if and only
if `P₁² + P₂² = 1`. -/
theorem copepod_arcLength_geodesic_energy_half
    (q : EuclideanSpace ℝ (Fin 5)) (p : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) :
    copepodSubRiemannianHamiltonian q ((InnerProductSpace.toDual ℝ _).symm p) = 1 / 2 ↔
      (p (copepodF1 q)) ^ 2 + (p (copepodF2 q)) ^ 2 = 1 := by
  have h1 : innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).symm p) = p :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).apply_symm_apply p
  rw [copepodSubRiemannianHamiltonian_def, h1,
    TauCeti.subRiemannianHamiltonian_apply, Fin.sum_univ_two]
  simp only [copepodFrame_zero, copepodFrame_one]
  constructor <;> intro h <;> linarith

/-! ### Six-Dimensional Augmented State-Energy System -/

/-- Projection from the 6-dimensional augmented state `(x, y, φ, θ₁, θ₂, E)` to the 5-dimensional
configuration state `(x, y, φ, θ₁, θ₂)`. -/
noncomputable def proj5 (z : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 5) :=
  mkState5 (z 0) (z 1) (z 2) (z 3) (z 4)

/-- Definitional unfolding of `proj5`. -/
theorem proj5_def :
    proj5 = fun z : EuclideanSpace ℝ (Fin 6) ↦ mkState5 (z 0) (z 1) (z 2) (z 3) (z 4) :=
  rfl

@[simp]
theorem proj5_apply_zero (z : EuclideanSpace ℝ (Fin 6)) : proj5 z 0 = z 0 := rfl

@[simp]
theorem proj5_apply_one (z : EuclideanSpace ℝ (Fin 6)) : proj5 z 1 = z 1 := rfl

@[simp]
theorem proj5_apply_two (z : EuclideanSpace ℝ (Fin 6)) : proj5 z 2 = z 2 := rfl

@[simp]
theorem proj5_apply_three (z : EuclideanSpace ℝ (Fin 6)) : proj5 z 3 = z 3 := rfl

@[simp]
theorem proj5_apply_four (z : EuclideanSpace ℝ (Fin 6)) : proj5 z 4 = z 4 := rfl

/-- Embed a 5-dimensional configuration state `q` and accumulated energy `E` into the
6-dimensional augmented state space `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def mkState6 (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![q 0, q 1, q 2, q 3, q 4, E]

/-- Definitional unfolding of `mkState6`. -/
theorem mkState6_def :
    mkState6 = fun (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) ↦
      WithLp.toLp 2 (![q 0, q 1, q 2, q 3, q 4, E] : Fin 6 → ℝ) :=
  rfl

@[simp]
theorem mkState6_apply_zero (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) :
    mkState6 q E 0 = q 0 := rfl

@[simp]
theorem mkState6_apply_one (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) :
    mkState6 q E 1 = q 1 := rfl

@[simp]
theorem mkState6_apply_two (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) :
    mkState6 q E 2 = q 2 := rfl

@[simp]
theorem mkState6_apply_three (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) :
    mkState6 q E 3 = q 3 := rfl

@[simp]
theorem mkState6_apply_four (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) :
    mkState6 q E 4 = q 4 := rfl

@[simp]
theorem mkState6_apply_five (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) :
    mkState6 q E 5 = E := rfl

@[simp]
theorem proj5_mkState6 (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) :
    proj5 (mkState6 q E) = q := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem mkState6_proj5_apply_five (z : EuclideanSpace ℝ (Fin 6)) :
    mkState6 (proj5 z) (z 5) = z := by
  ext i
  fin_cases i <;> rfl

/-- Augmented 6-dimensional controlled vector field on `(x, y, φ, θ₁, θ₂, E)` with
`q̇ = u₁ F₁(q) + u₂ F₂(q)` and `Ė = u₁² + u₂²`. -/
noncomputable def copepodAugmentedField (z : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 6) :=
  mkState6 (u 0 • copepodF1 (proj5 z) + u 1 • copepodF2 (proj5 z)) (u 0 ^ 2 + u 1 ^ 2)

/-- Definitional unfolding of `copepodAugmentedField`. -/
theorem copepodAugmentedField_def :
    copepodAugmentedField = fun (z : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 2)) ↦
      mkState6 (u 0 • copepodF1 (proj5 z) + u 1 • copepodF2 (proj5 z)) (u 0 ^ 2 + u 1 ^ 2) :=
  rfl

@[simp]
theorem proj5_copepodAugmentedField (z : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 2)) :
    proj5 (copepodAugmentedField z u) = u 0 • copepodF1 (proj5 z) + u 1 • copepodF2 (proj5 z) :=
  proj5_mkState6 _ _

@[simp]
theorem copepodAugmentedField_apply_five (z : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 2)) :
    copepodAugmentedField z u 5 = u 0 ^ 2 + u 1 ^ 2 :=
  mkState6_apply_five _ _

section RegularityHelpers

private lemma abs_trig_comb_sub_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) : |a - b + 17 * c - 7 * d| ≤ 26 := by
  have h1 : |a - b + 17 * c - 7 * d| ≤ |a| + |b| + 17 * |c| + 7 * |d| := by
    have h17 : |17 * c| = 17 * |c| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have h7 : |7 * d| = 7 * |d| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_sub (a - b + 17 * c) (7 * d), abs_add_le (a - b) (17 * c), abs_sub a b]
  linarith

private lemma abs_trig_comb_add_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) : |a + b - 17 * c + 7 * d| ≤ 26 := by
  have h1 : |a + b - 17 * c + 7 * d| ≤ |a| + |b| + 17 * |c| + 7 * |d| := by
    have h17 : |17 * c| = 17 * |c| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have h7 : |7 * d| = 7 * |d| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_add_le (a + b - 17 * c) (7 * d), abs_sub (a + b) (17 * c), abs_add_le a b]
  linarith

private lemma abs_copepodF1_apply_le_one (q : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    |copepodF1 q i| ≤ 1 := by
  have hcos : Real.cos (q 3 - q 4) ≤ 1 := Real.cos_le_one _
  have hcos_ge : -1 ≤ Real.cos (q 3 - q 4) := Real.neg_one_le_cos _
  have hden : (48 : ℝ) ≤ |24 * (Real.cos (q 3 - q 4) - 3)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  fin_cases i
  · change |copepodF1 q 0| ≤ 1
    rw [copepodF1_apply_zero, abs_div]
    refine div_le_one_of_le₀ ?_ (abs_nonneg _)
    rw [abs_neg]
    exact (abs_trig_comb_sub_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans (by linarith)
  · change |copepodF1 q 1| ≤ 1
    rw [copepodF1_apply_one, abs_div]
    refine div_le_one_of_le₀ ?_ (abs_nonneg _)
    rw [abs_neg]
    exact (abs_trig_comb_add_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans (by linarith)
  · change |copepodF1 q 2| ≤ 1
    rw [copepodF1_apply_two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_of_nonpos (by linarith)]
    linarith
  · simp [copepodF1_apply_three]
  · simp [copepodF1_apply_four]

private lemma abs_copepodF2_apply_le_one (q : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    |copepodF2 q i| ≤ 1 := by
  have hcos : Real.cos (q 3 - q 4) ≤ 1 := Real.cos_le_one _
  have hcos_ge : -1 ≤ Real.cos (q 3 - q 4) := Real.neg_one_le_cos _
  have hden : (48 : ℝ) ≤ |24 * (Real.cos (q 3 - q 4) - 3)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  fin_cases i
  · change |copepodF2 q 0| ≤ 1
    rw [copepodF2_apply_zero, abs_div]
    refine div_le_one_of_le₀ ?_ (abs_nonneg _)
    rw [abs_neg]
    exact (abs_trig_comb_sub_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans (by linarith)
  · change |copepodF2 q 1| ≤ 1
    rw [copepodF2_apply_one, abs_div]
    refine div_le_one_of_le₀ ?_ (abs_nonneg _)
    rw [abs_neg]
    exact (abs_trig_comb_add_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans (by linarith)
  · change |copepodF2 q 2| ≤ 1
    rw [copepodF2_apply_two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_of_nonpos (by linarith)]
    linarith
  · simp [copepodF2_apply_three]
  · simp [copepodF2_apply_four]

private lemma norm_euclidean5_le_sum_abs (v : EuclideanSpace ℝ (Fin 5)) :
    ‖v‖ ≤ ∑ i : Fin 5, |v i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsq : ∀ i : Fin 5, ‖v i‖ ^ 2 = |v i| ^ 2 := fun i ↦ by rw [Real.norm_eq_abs]
  simp_rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private lemma norm_copepodF1_le (q : EuclideanSpace ℝ (Fin 5)) : ‖copepodF1 q‖ ≤ 5 :=
  (norm_euclidean5_le_sum_abs _).trans
    ((Finset.sum_le_sum fun i _ ↦ abs_copepodF1_apply_le_one q i).trans (by simp))

private lemma norm_copepodF2_le (q : EuclideanSpace ℝ (Fin 5)) : ‖copepodF2 q‖ ≤ 5 :=
  (norm_euclidean5_le_sum_abs _).trans
    ((Finset.sum_le_sum fun i _ ↦ abs_copepodF2_apply_le_one q i).trans (by simp))

private lemma norm_mkState6_le (q : EuclideanSpace ℝ (Fin 5)) (E : ℝ) :
    ‖mkState6 q E‖ ≤ ‖q‖ + |E| := by
  have hsplit : mkState6 q E = mkState6 q 0 + mkState6 0 E := by
    ext i; fin_cases i <;> simp [mkState6]
  have hq0 : ‖mkState6 q 0‖ = ‖q‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_six, Fin.sum_univ_five]
    simp [mkState6]
  have h0E : ‖mkState6 0 E‖ = |E| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_six]
    simp [mkState6, Real.sqrt_sq_eq_abs]
  rw [hsplit, ← hq0, ← h0E]
  exact norm_add_le _ _

private lemma contDiff_proj5 : ContDiff ℝ ⊤ proj5 := by
  have hpi : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 6) ↦ (proj5 z).ofLp) := by
    rw [contDiff_pi]; intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)).contDiff
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp hpi

private lemma contDiff_mkState6 :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ mkState6 p.1 p.2) := by
  have hpi : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ (mkState6 p.1 p.2).ofLp) := by
    rw [contDiff_pi]; intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff.comp contDiff_fst
    · exact contDiff_snd
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.contDiff.comp hpi

private lemma copepodF_periodic_shift (y : EuclideanSpace ℝ (Fin 6)) (k₂ k₃ k₄ : ℤ)
    (c₀ c₁ c₅ : ℝ) :
    let c : EuclideanSpace ℝ (Fin 6) :=
      WithLp.toLp 2 ![c₀, c₁, (k₂ : ℝ) * (2 * Real.pi),
        (k₃ : ℝ) * (2 * Real.pi), (k₄ : ℝ) * (2 * Real.pi), c₅]
    copepodF1 (proj5 (y + c)) = copepodF1 (proj5 y) ∧
      copepodF2 (proj5 (y + c)) = copepodF2 (proj5 y) := by
  intro c
  have h2 : (y + c) 2 = y 2 + (k₂ : ℝ) * (2 * Real.pi) := rfl
  have h3 : (y + c) 3 = y 3 + (k₃ : ℝ) * (2 * Real.pi) := rfl
  have h4 : (y + c) 4 = y 4 + (k₄ : ℝ) * (2 * Real.pi) := rfl
  have hpsi : (y + c) 3 - (y + c) 4 = (y 3 - y 4) + ((k₃ - k₄ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; rw [h3, h4]; ring
  have ha1 : (y + c) 3 - 2 * (y + c) 4 - (y + c) 2 =
      (y 3 - 2 * y 4 - y 2) + ((k₃ - 2 * k₄ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; rw [h2, h3, h4]; ring
  have ha2 : 2 * (y + c) 3 - (y + c) 4 + (y + c) 2 =
      (2 * y 3 - y 4 + y 2) + ((2 * k₃ - k₄ + k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; rw [h2, h3, h4]; ring
  have ha3 : (y + c) 3 + (y + c) 2 =
      (y 3 + y 2) + ((k₃ + k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; rw [h2, h3]; ring
  have ha4 : (y + c) 4 + (y + c) 2 =
      (y 4 + y 2) + ((k₄ + k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; rw [h2, h4]; ring
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    · change copepodF1 (proj5 (y + c)) 0 = copepodF1 (proj5 y) 0
      rw [copepodF1_apply_zero, copepodF1_apply_zero]
      simp only [proj5_apply_two, proj5_apply_three, proj5_apply_four]
      rw [hpsi, ha1, ha2, ha3, ha4]
      simp only [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    · change copepodF1 (proj5 (y + c)) 1 = copepodF1 (proj5 y) 1
      rw [copepodF1_apply_one, copepodF1_apply_one]
      simp only [proj5_apply_two, proj5_apply_three, proj5_apply_four]
      rw [hpsi, ha1, ha2, ha3, ha4]
      simp only [Real.cos_add_int_mul_two_pi]
    · change copepodF1 (proj5 (y + c)) 2 = copepodF1 (proj5 y) 2
      rw [copepodF1_apply_two, copepodF1_apply_two]
      simp only [proj5_apply_three, proj5_apply_four]
      rw [hpsi]
      simp only [Real.cos_add_int_mul_two_pi]
    · rfl
    · rfl
  · ext i; fin_cases i
    · change copepodF2 (proj5 (y + c)) 0 = copepodF2 (proj5 y) 0
      rw [copepodF2_apply_zero, copepodF2_apply_zero]
      simp only [proj5_apply_two, proj5_apply_three, proj5_apply_four]
      rw [hpsi, ha1, ha2, ha3, ha4]
      simp only [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    · change copepodF2 (proj5 (y + c)) 1 = copepodF2 (proj5 y) 1
      rw [copepodF2_apply_one, copepodF2_apply_one]
      simp only [proj5_apply_two, proj5_apply_three, proj5_apply_four]
      rw [hpsi, ha1, ha2, ha3, ha4]
      simp only [Real.cos_add_int_mul_two_pi]
    · change copepodF2 (proj5 (y + c)) 2 = copepodF2 (proj5 y) 2
      rw [copepodF2_apply_two, copepodF2_apply_two]
      simp only [proj5_apply_three, proj5_apply_four]
      rw [hpsi]
      simp only [Real.cos_add_int_mul_two_pi]
    · rfl
    · rfl

private lemma shift_mem_Icc_two_pi (x : ℝ) :
    x + ((-⌊x / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  push_cast
  have hlo := (le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * Real.pi)))
  have hhi := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
  exact ⟨by nlinarith, by nlinarith⟩

private lemma exists_norm_fderiv_copepodF_le
    (F : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
    (hF_smooth : ContDiff ℝ ⊤ F)
    (hF_per : ∀ (y : EuclideanSpace ℝ (Fin 6)) (k₂ k₃ k₄ : ℤ) (c₀ c₁ c₅ : ℝ),
      F (proj5 (y + WithLp.toLp 2 ![c₀, c₁, (k₂ : ℝ) * (2 * Real.pi),
        (k₃ : ℝ) * (2 * Real.pi), (k₄ : ℝ) * (2 * Real.pi), c₅])) = F (proj5 y)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : EuclideanSpace ℝ (Fin 6),
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 6) ↦ mkState6 (F (proj5 y)) 0) z‖ ≤ B := by
  let g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun y ↦ mkState6 (F (proj5 y)) 0
  have hg_smooth : ContDiff ℝ ⊤ g :=
    contDiff_mkState6.comp ((hF_smooth.comp contDiff_proj5).prodMk contDiff_const)
  let box : Set (Fin 6 → ℝ) := Set.pi Set.univ fun i : Fin 6 ↦
    match i with | 0 => {0} | 1 => {0} | 5 => {0} | _ => Set.Icc 0 (2 * Real.pi)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun i ↦ by
    fin_cases i <;> [exact isCompact_singleton; exact isCompact_singleton;
      exact isCompact_Icc; exact isCompact_Icc; exact isCompact_Icc; exact isCompact_singleton]
  let K : Set (EuclideanSpace ℝ (Fin 6)) := (EuclideanSpace.equiv (Fin 6) ℝ).symm '' box
  obtain ⟨B₀, hB₀⟩ := (hbox_compact.image (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous
    ).exists_bound_of_continuousOn (hg_smooth.continuous_fderiv (by decide)).norm.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun z ↦ ?_⟩
  let c : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2 ![-z 0, -z 1, ((-⌊z 2 / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi),
      ((-⌊z 3 / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi),
      ((-⌊z 4 / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi), -z 5]
  have hg_shift : (fun y ↦ g (y + c)) = g := by
    ext y : 1; dsimp only [g, c]; rw [hF_per]
  have hfderiv_eq : fderiv ℝ g (z + c) = fderiv ℝ g z := by
    have hd1 : HasFDerivAt (fun y ↦ g (y + c)) (fderiv ℝ g (z + c)) z := by
      have h := (hg_smooth.differentiable (by decide) (z + c)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).add_const c)
      rwa [ContinuousLinearMap.comp_id] at h
    rw [hg_shift] at hd1; exact hd1.fderiv.symm
  have hz_mem : z + c ∈ K := by
    refine ⟨(z + c).ofLp, fun i _ ↦ ?_, rfl⟩
    fin_cases i
    · change z 0 + (-z 0) ∈ ({0} : Set ℝ); simp
    · change z 1 + (-z 1) ∈ ({0} : Set ℝ); simp
    · exact shift_mem_Icc_two_pi (z 2)
    · exact shift_mem_Icc_two_pi (z 3)
    · exact shift_mem_Icc_two_pi (z 4)
    · change z 5 + (-z 5) ∈ ({0} : Set ℝ); simp
  have hbd := hB₀ (z + c) hz_mem
  rw [Real.norm_of_nonneg (norm_nonneg _), hfderiv_eq] at hbd
  exact hbd.trans (le_max_left B₀ 0)

private lemma copepodAugmentedField_decomp (y : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 2)) :
    copepodAugmentedField y u =
      u 0 • mkState6 (copepodF1 (proj5 y)) 0 +
        u 1 • mkState6 (copepodF2 (proj5 y)) 0 +
        mkState6 0 (u 0 ^ 2 + u 1 ^ 2) := by
  ext i; fin_cases i <;> dsimp [copepodAugmentedField, mkState6, proj5] <;> ring

private lemma fderiv_copepodAugmentedField (z : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ copepodAugmentedField y u) z =
      u 0 • fderiv ℝ (fun y ↦ mkState6 (copepodF1 (proj5 y)) 0) z +
        u 1 • fderiv ℝ (fun y ↦ mkState6 (copepodF2 (proj5 y)) 0) z := by
  let g₁ : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun y ↦ mkState6 (copepodF1 (proj5 y)) 0
  let g₂ : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun y ↦ mkState6 (copepodF2 (proj5 y)) 0
  have hg₁_diff : Differentiable ℝ g₁ :=
    (contDiff_mkState6.comp
      ((contDiff_copepodF1.comp contDiff_proj5).prodMk contDiff_const)).differentiable (by decide)
  have hg₂_diff : Differentiable ℝ g₂ :=
    (contDiff_mkState6.comp
      ((contDiff_copepodF2.comp contDiff_proj5).prodMk contDiff_const)).differentiable (by decide)
  have hfun : (fun y ↦ copepodAugmentedField y u) =
      fun y ↦ u 0 • g₁ y + u 1 • g₂ y + mkState6 0 (u 0 ^ 2 + u 1 ^ 2) := by
    ext y : 1; exact copepodAugmentedField_decomp y u
  rw [hfun]
  exact ((((hg₁_diff z).hasFDerivAt.const_smul (u 0)).add
    ((hg₂_diff z).hasFDerivAt.const_smul (u 1))).add_const
      (mkState6 0 (u 0 ^ 2 + u 1 ^ 2))).fderiv

end RegularityHelpers

/-- Uniform regularity (`Dynamics.IsRegularControlField`) of the 6-dimensional augmented copepod
vector field `copepodAugmentedField` on any compact control ball `closedBall 0 R` (`R > 0`). -/
theorem isRegularControlField_copepodAugmentedField {R : ℝ} (hR : 0 < R) :
    ∃ M L : ℝ,
      Dynamics.IsRegularControlField
        (fun p : EuclideanSpace ℝ (Fin 6) ×
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
          copepodAugmentedField p.1 p.2.1) M L := by
  let U := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
  let g₁ : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun y ↦ mkState6 (copepodF1 (proj5 y)) 0
  let g₂ : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun y ↦ mkState6 (copepodF2 (proj5 y)) 0
  have hg₁_smooth : ContDiff ℝ ⊤ g₁ :=
    contDiff_mkState6.comp ((contDiff_copepodF1.comp contDiff_proj5).prodMk contDiff_const)
  have hg₂_smooth : ContDiff ℝ ⊤ g₂ :=
    contDiff_mkState6.comp ((contDiff_copepodF2.comp contDiff_proj5).prodMk contDiff_const)
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_norm_fderiv_copepodF_le copepodF1 contDiff_copepodF1
    fun y k₂ k₃ k₄ c₀ c₁ c₅ ↦ (copepodF_periodic_shift y k₂ k₃ k₄ c₀ c₁ c₅).1
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_norm_fderiv_copepodF_le copepodF2 contDiff_copepodF2
    fun y k₂ k₃ k₄ c₀ c₁ c₅ ↦ (copepodF_periodic_shift y k₂ k₃ k₄ c₀ c₁ c₅).2
  have hu_coord : ∀ u : U, |u.1 0| ≤ R ∧ |u.1 1| ≤ R := fun u ↦ by
    have huR : ‖u.1‖ ≤ R := by
      have h := Metric.mem_closedBall.mp u.2; rwa [dist_zero_right] at h
    exact ⟨by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le u.1 0).trans huR,
      by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le u.1 1).trans huR⟩
  have hu0 : Continuous (fun p : EuclideanSpace ℝ (Fin 6) × U ↦ p.2.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  have hu1 : Continuous (fun p : EuclideanSpace ℝ (Fin 6) × U ↦ p.2.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  refine ⟨10 * R + 2 * R ^ 2, R * (B₁ + B₂), by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have hfun : (fun p : EuclideanSpace ℝ (Fin 6) × U ↦ copepodAugmentedField p.1 p.2.1) =
        fun p ↦ p.2.1 0 • g₁ p.1 + p.2.1 1 • g₂ p.1 +
          mkState6 0 (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) := by
      ext p : 1; exact copepodAugmentedField_decomp p.1 p.2.1
    rw [hfun]
    exact ((hu0.smul (hg₁_smooth.continuous.comp continuous_fst)).add
      (hu1.smul (hg₂_smooth.continuous.comp continuous_fst))).add
        (contDiff_mkState6.continuous.comp
          (continuous_const.prodMk ((hu0.pow 2).add (hu1.pow 2))))
  · intro u
    have hfun : (fun y ↦ copepodAugmentedField y u.1) =
        fun y ↦ u.1 0 • g₁ y + u.1 1 • g₂ y + mkState6 0 (u.1 0 ^ 2 + u.1 1 ^ 2) := by
      ext y : 1; exact copepodAugmentedField_decomp y u.1
    rw [hfun]
    exact (((hg₁_smooth.of_le le_top).const_smul (u.1 0)).add
      ((hg₂_smooth.of_le le_top).const_smul (u.1 1))).add contDiff_const
  · have hfun : (fun p : EuclideanSpace ℝ (Fin 6) × U ↦
        fderiv ℝ (fun y ↦ copepodAugmentedField y p.2.1) p.1) =
        fun p ↦ p.2.1 0 • fderiv ℝ g₁ p.1 + p.2.1 1 • fderiv ℝ g₂ p.1 := by
      ext p : 1; exact fderiv_copepodAugmentedField p.1 p.2.1
    rw [hfun]
    exact (hu0.smul ((hg₁_smooth.continuous_fderiv (by decide)).comp continuous_fst)).add
      (hu1.smul ((hg₂_smooth.continuous_fderiv (by decide)).comp continuous_fst))
  · intro z u
    obtain ⟨hu0, hu1⟩ := hu_coord u
    refine (norm_mkState6_le _ _).trans ?_
    have hvec : ‖u.1 0 • copepodF1 (proj5 z) + u.1 1 • copepodF2 (proj5 z)‖ ≤ 10 * R := by
      calc ‖u.1 0 • copepodF1 (proj5 z) + u.1 1 • copepodF2 (proj5 z)‖
        _ ≤ ‖u.1 0 • copepodF1 (proj5 z)‖ + ‖u.1 1 • copepodF2 (proj5 z)‖ := norm_add_le _ _
        _ = |u.1 0| * ‖copepodF1 (proj5 z)‖ + |u.1 1| * ‖copepodF2 (proj5 z)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ R * 5 + R * 5 := by
            gcongr
            · exact norm_copepodF1_le _
            · exact norm_copepodF2_le _
        _ = 10 * R := by ring
    have henergy : |u.1 0 ^ 2 + u.1 1 ^ 2| ≤ 2 * R ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have h0sq : u.1 0 ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [(abs_le.mp hu0).1]) (abs_le.mp hu0).2
      have h1sq : u.1 1 ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [(abs_le.mp hu1).1]) (abs_le.mp hu1).2
      linarith
    linarith
  · intro z u
    obtain ⟨hu0, hu1⟩ := hu_coord u
    rw [fderiv_copepodAugmentedField z u.1]
    calc ‖u.1 0 • fderiv ℝ g₁ z + u.1 1 • fderiv ℝ g₂ z‖
      _ ≤ ‖u.1 0 • fderiv ℝ g₁ z‖ + ‖u.1 1 • fderiv ℝ g₂ z‖ := norm_add_le _ _
      _ = |u.1 0| * ‖fderiv ℝ g₁ z‖ + |u.1 1| * ‖fderiv ℝ g₂ z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ R * B₁ + R * B₂ := by
          gcongr
          · exact hB₁ z
          · exact hB₂ z
      _ = R * (B₁ + B₂) := by ring

/-! ### Pontryagin Maximum Principle (Theorem 2.1 & Fixed-Time `[0, 2π]` Modification) -/

section PMPHelpers

private def augmentedEndpointSet
    (C₅ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)))) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6))) :=
  {w | (WithLp.ofLp w).1 5 = 0 ∧
    WithLp.toLp 2 (proj5 (WithLp.ofLp w).1, proj5 (WithLp.ofLp w).2) ∈ C₅}

private lemma isClosed_augmentedEndpointSet
    {C₅ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)))}
    (hC₅ : IsClosed C₅) : IsClosed (augmentedEndpointSet C₅) := by
  have h1 : IsClosed {w : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6)) |
      (WithLp.ofLp w).1 5 = 0} :=
    isClosed_singleton.preimage
      (((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).continuous.comp continuous_fst).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
  have h2 : IsClosed {w : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6)) |
      WithLp.toLp 2 (proj5 (WithLp.ofLp w).1, proj5 (WithLp.ofLp w).2) ∈ C₅} :=
    hC₅.preimage ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
      ((contDiff_proj5.continuous.comp continuous_fst).prodMk
        (contDiff_proj5.continuous.comp continuous_snd) |>.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous))
  exact h1.inter h2

private lemma controlTraj_augmented_apply_five {R M L S : ℝ} (hS : 0 ≤ S)
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    (q₀ : EuclideanSpace ℝ (Fin 5))
    (u : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :
    (Dynamics.controlTraj hf hS (mkState6 q₀ 0) u S) 5 =
      copepodEnergy 0 S (fun t ↦ (u.rep t).1 0) (fun t ↦ (u.rep t).1 1) := by
  let z := Dynamics.controlTraj hf hS (mkState6 q₀ 0) u
  have hsol := Dynamics.controlTraj_eq_add_intervalIntegral hf hS (mkState6 q₀ 0) u S
    (right_mem_Icc.mpr hS)
  have hint_z :=
    (hf.isCaratheodoryLipschitzOn_control hS u.aestronglyMeasurable_rep).integrableOn_comp
      (Dynamics.continuousOn_controlTraj hf hS (mkState6 q₀ 0) u)
  have hint_iv : IntervalIntegrable
      (fun s ↦ copepodAugmentedField (z s) (u.rep s).1) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hint_z
  have hproj5 := (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).intervalIntegral_comp_comm hint_iv
  have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 5) hsol
  rw [PiLp.add_apply, mkState6_apply_five, zero_add] at h5
  rw [h5]
  simpa [copepodEnergy] using hproj5.symm

private lemma gradient_coord_five (z : EuclideanSpace ℝ (Fin 6)) :
    gradient (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 5) z = mkState6 0 1 := by
  have hinner : (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 5) =
      fun w ↦ innerSL ℝ (mkState6 0 1) w := by
    ext w
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_six]
    simp [mkState6]
  rw [hinner]
  exact ((innerSL ℝ (mkState6 0 1)).hasFDerivAt.hasGradientAt).gradient.trans
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))).symm_apply_apply _)

private lemma controlJacobian_augmented_adjoint_apply_five {R M L S : ℝ} (hS : 0 ≤ S)
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    (z₀ : EuclideanSpace ℝ (Fin 6))
    (u : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    (s : ℝ) (v : EuclideanSpace ℝ (Fin 6)) :
    ((Dynamics.controlJacobian hf hS z₀ u s).adjoint v) 5 = 0 := by
  have h1 : inner ℝ ((Dynamics.controlJacobian hf hS z₀ u s).adjoint v) (mkState6 0 1) =
      ((Dynamics.controlJacobian hf hS z₀ u s).adjoint v) 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_six]; simp [mkState6]
  rw [← h1, ContinuousLinearMap.adjoint_inner_left]
  have h0 : Dynamics.controlJacobian hf hS z₀ u s (mkState6 0 1) = 0 := by
    have hconst : (fun t : ℝ ↦ copepodAugmentedField
        (Dynamics.controlTraj hf hS z₀ u s + t • mkState6 0 1) (u.rep s).1) =
        fun _ ↦ copepodAugmentedField (Dynamics.controlTraj hf hS z₀ u s) (u.rep s).1 := by
      ext t : 1
      have hproj : proj5 (Dynamics.controlTraj hf hS z₀ u s + t • mkState6 0 1) =
          proj5 (Dynamics.controlTraj hf hS z₀ u s) := by
        ext i; fin_cases i <;> simp [proj5, mkState6]
      exact congrArg (fun q ↦ mkState6 ((u.rep s).1 0 • copepodF1 q + (u.rep s).1 1 • copepodF2 q)
        ((u.rep s).1 0 ^ 2 + (u.rep s).1 1 ^ 2)) hproj
    have hd1 : HasDerivAt
        (fun t : ℝ ↦ copepodAugmentedField
          (Dynamics.controlTraj hf hS z₀ u s + t • mkState6 0 1) (u.rep s).1)
        (Dynamics.controlJacobian hf hS z₀ u s (mkState6 0 1)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ Dynamics.controlTraj hf hS z₀ u s + t • mkState6 0 1)
          (mkState6 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (mkState6 0 1)).const_add
          (Dynamics.controlTraj hf hS z₀ u s)
      have h0pt : Dynamics.controlTraj hf hS z₀ u s + (0 : ℝ) • mkState6 0 1 =
          Dynamics.controlTraj hf hS z₀ u s := by simp
      have hd_f := (hf.differentiable_state (u.rep s)
        (Dynamics.controlTraj hf hS z₀ u s)).hasFDerivAt
      rw [← h0pt] at hd_f
      have hd_comp := hd_f.comp_hasDerivAt 0 hline
      rw [h0pt] at hd_comp
      rw [Dynamics.controlJacobian_def]
      exact hd_comp
    rw [hconst] at hd1
    exact hd1.unique (hasDerivAt_const 0 _)
  rw [h0, inner_zero_right]

private lemma proj5_controlJacobian_augmented_adjoint {R M L S : ℝ} (hS : 0 ≤ S)
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    (z₀ : EuclideanSpace ℝ (Fin 6))
    (u : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    (s : ℝ) (v : EuclideanSpace ℝ (Fin 6)) :
    proj5 ((Dynamics.controlJacobian hf hS z₀ u s).adjoint v) =
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 5) ↦
          (u.rep s).1 0 • copepodF1 q + (u.rep s).1 1 • copepodF2 q)
        (proj5 (Dynamics.controlTraj hf hS z₀ u s))).adjoint (proj5 v) := by
  let A₆ := Dynamics.controlJacobian hf hS z₀ u s
  let A₅ := fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 5) ↦
    (u.rep s).1 0 • copepodF1 q + (u.rep s).1 1 • copepodF2 q)
    (proj5 (Dynamics.controlTraj hf hS z₀ u s))
  have hdiff₅ : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 5) ↦
        (u.rep s).1 0 • copepodF1 q + (u.rep s).1 1 • copepodF2 q)
      (proj5 (Dynamics.controlTraj hf hS z₀ u s)) :=
    ((contDiff_copepodF1.differentiable (by decide) _).fun_const_smul _).fun_add
      ((contDiff_copepodF2.differentiable (by decide) _).fun_const_smul _)
  have hA_rel : ∀ w : EuclideanSpace ℝ (Fin 5), A₆ (mkState6 w 0) = mkState6 (A₅ w) 0 := by
    intro w
    let q₀ := proj5 (Dynamics.controlTraj hf hS z₀ u s)
    let e₅ := Dynamics.controlTraj hf hS z₀ u s 5
    let F₅ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
      fun q ↦ (u.rep s).1 0 • copepodF1 q + (u.rep s).1 1 • copepodF2 q
    let c₅ : ℝ := (u.rep s).1 0 ^ 2 + (u.rep s).1 1 ^ 2
    have hmk_add : ∀ y v : EuclideanSpace ℝ (Fin 5),
        mkState6 (y + v) c₅ = mkState6 y c₅ + mkState6 v 0 := by
      intro y v; ext i; fin_cases i <;> dsimp [mkState6]; ring
    have hmk_smul : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 5)),
        mkState6 (t • v) 0 = t • mkState6 v 0 := by
      intro t v; ext i; fin_cases i <;> dsimp [mkState6]; ring
    have hmk_hasDeriv : ∀ (y₀ v : EuclideanSpace ℝ (Fin 5)) (g : ℝ → EuclideanSpace ℝ (Fin 5)),
        HasDerivAt g v 0 → g 0 = y₀ →
        HasDerivAt (fun t : ℝ ↦ mkState6 (g t) c₅) (mkState6 v 0) 0 := by
      intro y₀ v g hg hg0
      have hdiff_mk : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 5) ↦ mkState6 y c₅) y₀ :=
        (contDiff_mkState6.differentiable (by decide) _).comp y₀
          (differentiableAt_id.prodMk (differentiableAt_const c₅))
      have hlin : HasDerivAt (fun t : ℝ ↦ mkState6 (y₀ + t • v) c₅) (mkState6 v 0) 0 := by
        have hfun : (fun t : ℝ ↦ mkState6 (y₀ + t • v) c₅) =
            fun t : ℝ ↦ mkState6 y₀ c₅ + t • mkState6 v 0 := by
          ext t : 1; rw [hmk_add, hmk_smul]
        rw [hfun]
        have hbase := ((hasDerivAt_id (0 : ℝ)).smul_const (mkState6 v 0)).const_add
          (mkState6 y₀ c₅)
        simpa using hbase
      have hline2 : HasDerivAt (fun t : ℝ ↦ y₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
      have h0y : y₀ + (0 : ℝ) • v = y₀ := by simp
      have hfd := hdiff_mk.hasFDerivAt
      rw [← h0y] at hfd
      have hfd_val : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 5) ↦ mkState6 y c₅) y₀ v =
          mkState6 v 0 := by
        have hc := hfd.comp_hasDerivAt 0 hline2
        rw [h0y] at hc
        exact hc.unique hlin
      rw [← hg0] at hdiff_mk hfd_val
      have hcomp := hdiff_mk.hasFDerivAt.comp_hasDerivAt 0 hg
      rw [hfd_val] at hcomp
      exact hcomp
    have hγ_deriv : HasDerivAt (fun t : ℝ ↦ mkState6 (q₀ + t • w) e₅) (mkState6 w 0) 0 := by
      have hfun : (fun t : ℝ ↦ mkState6 (q₀ + t • w) e₅) =
          fun t : ℝ ↦ mkState6 q₀ e₅ + t • mkState6 w 0 := by
        ext t i; fin_cases i <;> dsimp [mkState6]; ring
      rw [hfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (mkState6 w 0)).const_add (mkState6 q₀ e₅)
    have h0pt : mkState6 (q₀ + (0 : ℝ) • w) e₅ = Dynamics.controlTraj hf hS z₀ u s := by
      rw [zero_smul, add_zero]
      exact mkState6_proj5_apply_five _
    have hd_f := (hf.differentiable_state (u.rep s) (Dynamics.controlTraj hf hS z₀ u s)).hasFDerivAt
    rw [← h0pt] at hd_f
    have hd_left := hd_f.comp_hasDerivAt 0 hγ_deriv
    rw [h0pt] at hd_left
    change HasDerivAt
      ((fun x ↦ copepodAugmentedField x (u.rep s).1) ∘ fun t : ℝ ↦ mkState6 (q₀ + t • w) e₅)
      (A₆ (mkState6 w 0)) 0 at hd_left
    have hF₅_line : HasDerivAt (fun t : ℝ ↦ F₅ (q₀ + t • w)) (A₅ w) 0 := by
      have hline_w : HasDerivAt (fun t : ℝ ↦ q₀ + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q₀
      have h0q : q₀ + (0 : ℝ) • w = q₀ := by simp
      have hd5 := hdiff₅.hasFDerivAt
      change HasFDerivAt F₅ A₅ q₀ at hd5
      rw [← h0q] at hd5
      have hc := hd5.comp_hasDerivAt 0 hline_w
      exact hc
    have hd_right := hmk_hasDeriv (F₅ q₀) (A₅ w) (fun t : ℝ ↦ F₅ (q₀ + t • w)) hF₅_line (by simp)
    have hfun_eq : ((fun x ↦ copepodAugmentedField x (u.rep s).1) ∘
        fun t : ℝ ↦ mkState6 (q₀ + t • w) e₅) =
        fun t : ℝ ↦ mkState6 (F₅ (q₀ + t • w)) c₅ := by
      ext t : 1; simp [F₅, c₅, copepodAugmentedField]
    rw [hfun_eq] at hd_left
    exact hd_left.unique hd_right
  refine ext_inner_right ℝ fun w ↦ ?_
  have hinner5 : inner ℝ (proj5 (A₆.adjoint v)) w = inner ℝ (A₆.adjoint v) (mkState6 w 0) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_five, Fin.sum_univ_six]
    simp [proj5, mkState6]
  have hinner_v : inner ℝ v (mkState6 (A₅ w) 0) = inner ℝ (proj5 v) (A₅ w) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_five, Fin.sum_univ_six]
    simp [proj5, mkState6]
  rw [hinner5, ContinuousLinearMap.adjoint_inner_left, hA_rel w, hinner_v]
  exact (ContinuousLinearMap.adjoint_inner_left _ w (proj5 v)).symm

private lemma lipschitzWith_proj5 : LipschitzWith 1 proj5 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_five, Fin.sum_univ_six]
  simp only [proj5_apply_zero, proj5_apply_one, proj5_apply_two, proj5_apply_three,
    proj5_apply_four, Real.dist_eq]
  linarith [sq_nonneg |x.ofLp 5 - y.ofLp 5|]

private noncomputable def proj5CLM : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  fderiv ℝ proj5 0

private lemma proj5CLM_apply (w : EuclideanSpace ℝ (Fin 6)) : proj5CLM w = proj5 w := by
  have hsmul : ∀ r : ℝ, proj5 (r • w) = r • proj5 w := fun r ↦ by
    ext i; fin_cases i <;> rfl
  have hd : HasDerivAt (fun r : ℝ ↦ proj5 (r • w)) (proj5 w) 0 := by
    simpa [hsmul] using (hasDerivAt_id (0 : ℝ)).smul_const (proj5 w)
  have hline : HasDerivAt (fun r : ℝ ↦ r • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
  have hd_f := (contDiff_proj5.differentiable (by decide) 0).hasFDerivAt
  rw [← h0w] at hd_f
  have hd2 := hd_f.comp_hasDerivAt 0 hline
  simpa [proj5CLM] using hd2.unique hd

private lemma intervalIntegrable_adjoint_augmented {R M L S : ℝ} (hS : 0 ≤ S)
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    (z₀ : EuclideanSpace ℝ (Fin 6))
    (u_bar : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    {P : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hP_ac : AbsolutelyContinuousOnInterval P 0 S)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    IntervalIntegrable
      (fun s ↦ (Dynamics.controlJacobian hf hS z₀ u_bar s).adjoint (P s)) volume t S := by
  have hcar := ODE.isCaratheodoryLipschitzOn_neg_adjoint hS
    (Dynamics.aestronglyMeasurable_controlJacobian hf hS z₀ u_bar)
    (Dynamics.integrableOn_norm_controlJacobian hf hS z₀ u_bar)
    (integrableOn_zero (μ := volume))
  have hint_P : IntegrableOn
      (fun s ↦ -(Dynamics.controlJacobian hf hS z₀ u_bar s).adjoint (P s) - 0)
      (Icc 0 S) volume :=
    hcar.integrableOn_comp (hP_ac.continuousOn.mono (by rw [uIcc_of_le hS]))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
  exact (hint_P.neg.mono_set (Icc_subset_Icc ht.1 le_rfl)).congr_fun
    (fun s _ ↦ by simp) measurableSet_Icc

private lemma augmented_adjoint_apply_five_eq {R M L S : ℝ} (hS : 0 ≤ S)
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    (z₀ : EuclideanSpace ℝ (Fin 6))
    (u_bar : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    {P : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hP_ac : AbsolutelyContinuousOnInterval P 0 S)
    (hP_sol : ∀ t ∈ Icc 0 S,
      P t = P S + ∫ s in t..S, (Dynamics.controlJacobian hf hS z₀ u_bar s).adjoint (P s))
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    P t 5 = P S 5 := by
  have hint_iv := intervalIntegrable_adjoint_augmented hS hf z₀ u_bar hP_ac ht
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).intervalIntegral_comp_comm hint_iv
  have h5 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)) (hP_sol t ht)
  rw [map_add, ← hproj] at h5
  have hzero_int : (∫ s in t..S,
      (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6))
        ((Dynamics.controlJacobian hf hS z₀ u_bar s).adjoint (P s))) = 0 := by
    simp [controlJacobian_augmented_adjoint_apply_five]
  rw [hzero_int, add_zero] at h5
  exact h5

private lemma proj5_backwardAdjoint_eq {R M L S : ℝ} (hS : 0 ≤ S)
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    (z₀ : EuclideanSpace ℝ (Fin 6))
    (u_bar : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    {P : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hP_ac : AbsolutelyContinuousOnInterval P 0 S)
    (hP_sol : ∀ t ∈ Icc 0 S,
      P t = P S + ∫ s in t..S, (Dynamics.controlJacobian hf hS z₀ u_bar s).adjoint (P s))
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    proj5 (P t) = proj5 (P S) + ∫ s in t..S,
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 5) ↦
          (u_bar.rep s).1 0 • copepodF1 q + (u_bar.rep s).1 1 • copepodF2 q)
        (proj5 (Dynamics.controlTraj hf hS z₀ u_bar s))).adjoint (proj5 (P s)) := by
  have hint_iv := intervalIntegrable_adjoint_augmented hS hf z₀ u_bar hP_ac ht
  have hcomm := proj5CLM.intervalIntegral_comp_comm hint_iv
  have hcongr := congrArg proj5CLM (hP_sol t ht)
  rw [map_add, ← hcomm, proj5CLM_apply, proj5CLM_apply] at hcongr
  rw [hcongr]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [proj5CLM_apply, proj5_controlJacobian_augmented_adjoint]

private lemma inner_copepodAugmentedField_eq (P z : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 2)) {p₀ : ℝ} (hP5 : P 5 = p₀) :
    inner ℝ P (copepodAugmentedField z u) =
      copepodHamiltonian (proj5 z) (u 0, u 1) (proj5 P) p₀ := by
  rw [PiLp.inner_apply, Fin.sum_univ_six, copepodHamiltonian_def, PiLp.inner_apply,
    Fin.sum_univ_five]
  simp [proj5, copepodAugmentedField, mkState6, hP5, mul_comm]

private lemma augmented_nontriviality {lam : ℝ} {P_S : EuclideanSpace ℝ (Fin 6)}
    (hPS5 : P_S 5 = -lam) (hnontriv : lam + ‖P_S‖ ≠ 0) :
    (-lam, proj5 P_S) ≠ (0, 0) := by
  intro h0
  have hlam0 : lam = 0 := by linarith [(Prod.mk.inj h0).1]
  have hpS0 : proj5 P_S = 0 := (Prod.mk.inj h0).2
  have hPS_zero : P_S = 0 := by
    rw [← mkState6_proj5_apply_five P_S, hpS0, hPS5, hlam0, neg_zero]
    ext i; fin_cases i <;> rfl
  exact hnontriv (by rw [hlam0, hPS_zero, norm_zero, add_zero])

private lemma augmented_opt_of_five {R M L S S_bar : ℝ} (hS : 0 < S) (hS_bar : 0 < S_bar)
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    {C₅ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)))}
    (q₀ : EuclideanSpace ℝ (Fin 5))
    (u_bar : Dynamics.EkelandControl 0 S_bar (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    (h_opt_step : ∀ (y₀ : EuclideanSpace ℝ (Fin 5))
      (u : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)),
      WithLp.toLp 2
        (proj5 (Dynamics.controlTraj hf hS.le (mkState6 y₀ 0) u 0),
          proj5 (Dynamics.controlTraj hf hS.le (mkState6 y₀ 0) u S)) ∈ C₅ →
        copepodEnergy 0 S_bar (fun t ↦ (u_bar.rep t).1 0) (fun t ↦ (u_bar.rep t).1 1) ≤
          copepodEnergy 0 S (fun t ↦ (u.rep t).1 0) (fun t ↦ (u.rep t).1 1))
    (y₀₆ : EuclideanSpace ℝ (Fin 6))
    (u : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    (hmem : WithLp.toLp 2 (y₀₆, Dynamics.controlTraj hf hS.le y₀₆ u S) ∈ augmentedEndpointSet C₅) :
    (Dynamics.controlTraj hf hS_bar.le (mkState6 q₀ 0) u_bar S_bar) 5 ≤
      (Dynamics.controlTraj hf hS.le y₀₆ u S) 5 := by
  have hy_eq : y₀₆ = mkState6 (proj5 y₀₆) 0 := by
    rw [← hmem.1]; exact (mkState6_proj5_apply_five y₀₆).symm
  have hmem₅ : WithLp.toLp 2
      (proj5 (Dynamics.controlTraj hf hS.le (mkState6 (proj5 y₀₆) 0) u 0),
        proj5 (Dynamics.controlTraj hf hS.le (mkState6 (proj5 y₀₆) 0) u S)) ∈ C₅ := by
    have h : WithLp.toLp 2 (proj5 y₀₆, proj5 (Dynamics.controlTraj hf hS.le y₀₆ u S)) ∈ C₅ :=
      hmem.2
    rw [Dynamics.controlTraj_initial]
    rwa [hy_eq] at h
  rw [controlTraj_augmented_apply_five hS_bar.le hf q₀ u_bar, hy_eq,
    controlTraj_augmented_apply_five hS.le hf (proj5 y₀₆) u]
  exact h_opt_step (proj5 y₀₆) u hmem₅

private lemma augmented_transversality_extract
    {C₅ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)))}
    {z₀ z_S P₀ P_S : EuclideanSpace ℝ (Fin 6)} {lam : ℝ}
    (htrans : WithLp.toLp 2 (P₀, -(P_S) - lam • mkState6 0 1) ∈
      VariationalAnalysis.innerLimitingNormalCone (augmentedEndpointSet C₅)
        (WithLp.toLp 2 (z₀, z_S))) :
    P_S 5 = -lam ∧
      WithLp.toLp 2 (proj5 P₀, -proj5 P_S) ∈
        VariationalAnalysis.innerLimitingNormalCone C₅
          (WithLp.toLp 2 (proj5 z₀, proj5 z_S)) := by
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at htrans
  obtain ⟨u_s, w_s, hu_mem, hu_tend, hw_tend, hw_frechet⟩ := htrans
  have hw_s5 : ∀ k : ℕ, (WithLp.ofLp (w_s k)).2 5 = 0 := by
    intro k
    have hk := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.mp (hw_frechet k)
    let e₆ : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6)) :=
      WithLp.toLp 2 (0, mkState6 0 1)
    have he₆_norm : ‖e₆‖ = 1 := by
      rw [WithLp.prod_norm_eq_add (by norm_num)]
      have h1 : ‖mkState6 0 1‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_six]; simp [mkState6]
      simp [e₆, h1]
    have hle_eps : ∀ ε > (0 : ℝ), |(WithLp.ofLp (w_s k)).2 5| ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hk.2 ε hε
      let t : ℝ := δ / 2
      have ht : 0 < t := half_pos hδ
      have hy_pos : u_s k + t • e₆ ∈ augmentedEndpointSet C₅ := by
        refine ⟨by simpa [e₆, mkState6] using (hu_mem k).1, ?_⟩
        have hp : proj5 (WithLp.ofLp (u_s k + t • e₆)).1 = proj5 (WithLp.ofLp (u_s k)).1 ∧
            proj5 (WithLp.ofLp (u_s k + t • e₆)).2 = proj5 (WithLp.ofLp (u_s k)).2 := by
          constructor <;> { ext i; fin_cases i <;> simp [e₆, proj5, mkState6] }
        rw [hp.1, hp.2]; exact (hu_mem k).2
      have hy_neg : u_s k + (-t) • e₆ ∈ augmentedEndpointSet C₅ := by
        refine ⟨by simpa [e₆, mkState6] using (hu_mem k).1, ?_⟩
        have hp : proj5 (WithLp.ofLp (u_s k + (-t) • e₆)).1 = proj5 (WithLp.ofLp (u_s k)).1 ∧
            proj5 (WithLp.ofLp (u_s k + (-t) • e₆)).2 = proj5 (WithLp.ofLp (u_s k)).2 := by
          constructor <;> { ext i; fin_cases i <;> simp [e₆, proj5, mkState6] }
        rw [hp.1, hp.2]; exact (hu_mem k).2
      have hinner_e₆ : inner ℝ (w_s k) e₆ = (WithLp.ofLp (w_s k)).2 5 := by
        rw [WithLp.prod_inner_apply]
        simp only [e₆, inner_zero_right, zero_add]
        rw [PiLp.inner_apply, Fin.sum_univ_six]; simp [mkState6]
      have h1 := hball (u_s k + t • e₆) hy_pos (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, he₆_norm, mul_one]
        dsimp only [t]; linarith [hδ])
      have h2 := hball (u_s k + (-t) • e₆) hy_neg (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos ht, he₆_norm, mul_one]
        dsimp only [t]; linarith [hδ])
      rw [add_sub_cancel_left, inner_smul_right, hinner_e₆, norm_smul,
        Real.norm_of_nonneg ht.le, he₆_norm, mul_one] at h1
      rw [add_sub_cancel_left, inner_smul_right, hinner_e₆, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos ht, he₆_norm, mul_one] at h2
      rw [abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    exact abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hle_eps ε hε])
  have hpS5 : P_S 5 = -lam := by
    have hcont : Continuous
        (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6)) ↦
          (WithLp.ofLp w).2 5) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).continuous.comp continuous_snd).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
    have heq := tendsto_nhds_unique ((hcont.tendsto _).comp hw_tend)
      (tendsto_const_nhds.congr fun k ↦ (hw_s5 k).symm)
    change (-(P_S) - lam • mkState6 0 1) 5 = 0 at heq
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, mkState6_apply_five,
      smul_eq_mul, mul_one] at heq
    linarith
  refine ⟨hpS5, ?_⟩
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
  let projPair : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6)) →
      WithLp 2 (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) :=
    fun w ↦ WithLp.toLp 2 (proj5 (WithLp.ofLp w).1, proj5 (WithLp.ofLp w).2)
  have hprojPair_cont : Continuous projPair :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
      (((contDiff_proj5.continuous.comp continuous_fst).prodMk
        (contDiff_proj5.continuous.comp continuous_snd)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
  refine ⟨fun k ↦ projPair (u_s k), fun k ↦ projPair (w_s k), fun k ↦ (hu_mem k).2,
    (hprojPair_cont.tendsto _).comp hu_tend, ?_, fun k ↦ ?_⟩
  · have hlim := (hprojPair_cont.tendsto _).comp hw_tend
    have htarget : projPair (WithLp.toLp 2 (P₀, -(P_S) - lam • mkState6 0 1)) =
        WithLp.toLp 2 (proj5 P₀, -proj5 P_S) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
      refine Prod.ext ?_ ?_ <;> { ext i; fin_cases i <;> simp [projPair, proj5, mkState6] }
    rwa [htarget] at hlim
  · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨(hu_mem k).2, fun ε hε ↦ ?_⟩
    obtain ⟨_, hball⟩ := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.mp
      (hw_frechet k)
    obtain ⟨δ, hδ, hδ_prop⟩ := hball ε hε
    refine ⟨δ, hδ, fun y₅ hy₅ hnorm ↦ ?_⟩
    let y₆ : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6)) :=
      WithLp.toLp 2 (mkState6 (WithLp.ofLp y₅).1 0,
        mkState6 (WithLp.ofLp y₅).2 ((WithLp.ofLp (u_s k)).2 5))
    have hy₆_mem : y₆ ∈ augmentedEndpointSet C₅ := by
      refine ⟨rfl, ?_⟩
      have heq : WithLp.toLp 2 (proj5 (WithLp.ofLp y₆).1, proj5 (WithLp.ofLp y₆).2) = y₅ := by
        apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
        refine Prod.ext ?_ ?_ <;> simp [y₆]
      rwa [heq]
    have hu15 : (u_s k).fst.ofLp 5 = 0 := (hu_mem k).1
    have hnorm_eq : ‖y₆ - u_s k‖ = ‖y₅ - projPair (u_s k)‖ := by
      have hsq : ‖y₆ - u_s k‖ ^ 2 = ‖y₅ - projPair (u_s k)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_five, Fin.sum_univ_five]
        simp [y₆, projPair, mkState6, proj5, hu15]
      nlinarith [norm_nonneg (y₆ - u_s k), norm_nonneg (y₅ - projPair (u_s k))]
    have hinner_eq : inner ℝ (projPair (w_s k)) (y₅ - projPair (u_s k)) =
        inner ℝ (w_s k) (y₆ - u_s k) := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_six, Fin.sum_univ_six,
        Fin.sum_univ_five, Fin.sum_univ_five]
      simp [y₆, projPair, mkState6, proj5, hu15]
    rw [hinner_eq, ← hnorm_eq]
    exact hδ_prop y₆ hy₆_mem (hnorm_eq.trans_lt hnorm)

end PMPHelpers

/-- **Free-Horizon Pontryagin Maximum Principle for Planar Copepod Swimming**
(Theorem 2.1): for any free-horizon mechanical-energy-minimizing
control `u_bar` on `[0, S_bar]` (`S_bar > 0`) in `U = closedBall 0 R` (`R > 0`) satisfying closed
endpoint constraints `C₅`, there exist a nonpositive cost multiplier `p₀_star ≤ 0` and an
absolutely continuous 5-dimensional costate `p_star : ℝ → EuclideanSpace ℝ (Fin 5)` satisfying
nontriviality `(p₀_star, p_star S_bar) ≠ (0, 0)`, the backward adjoint ODE, Mordukhovich
limiting-normal transversality, a.e. vanishing Hamiltonian `H(q*(t), u*(t), p*(t), p₀*) = 0`,
everywhere nonpositive Hamiltonian `H(q*(t), v, p*(t), p₀*) ≤ 0`, and a.e. Hamiltonian
maximization `H(q*(t), v, p*(t), p₀*) ≤ H(q*(t), u*(t), p*(t), p₀*)`. -/
theorem copepod_pontryagin_maximum_principle_freeHorizon
    {R M L S_bar : ℝ} (hS_bar : 0 < S_bar)
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    {C₅ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)))}
    (hC₅ : IsClosed C₅)
    (q₀ : EuclideanSpace ℝ (Fin 5))
    (u_bar : Dynamics.EkelandControl 0 S_bar (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    (h_feas : WithLp.toLp 2
      (proj5 (Dynamics.controlTraj hf hS_bar.le (mkState6 q₀ 0) u_bar 0),
        proj5 (Dynamics.controlTraj hf hS_bar.le (mkState6 q₀ 0) u_bar S_bar)) ∈ C₅)
    (h_opt : ∀ (S : ℝ) (hS : 0 < S) (y₀ : EuclideanSpace ℝ (Fin 5))
      (u : Dynamics.EkelandControl 0 S (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)),
      WithLp.toLp 2
        (proj5 (Dynamics.controlTraj hf hS.le (mkState6 y₀ 0) u 0),
          proj5 (Dynamics.controlTraj hf hS.le (mkState6 y₀ 0) u S)) ∈ C₅ →
        copepodEnergy 0 S_bar (fun t ↦ (u_bar.rep t).1 0) (fun t ↦ (u_bar.rep t).1 1) ≤
          copepodEnergy 0 S (fun t ↦ (u.rep t).1 0) (fun t ↦ (u.rep t).1 1)) :
    let q_bar : ℝ → EuclideanSpace ℝ (Fin 5) :=
      fun t ↦ proj5 (Dynamics.controlTraj hf hS_bar.le (mkState6 q₀ 0) u_bar t)
    ∃ (p₀_star : ℝ) (p_star : ℝ → EuclideanSpace ℝ (Fin 5)),
      p₀_star ≤ 0 ∧ (p₀_star, p_star S_bar) ≠ (0, 0) ∧
      AbsolutelyContinuousOnInterval p_star 0 S_bar ∧
      (∀ t ∈ Icc 0 S_bar,
        p_star t = p_star S_bar + ∫ s in t..S_bar,
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 5) ↦
              (u_bar.rep s).1 0 • copepodF1 q + (u_bar.rep s).1 1 • copepodF2 q)
            (q_bar s)).adjoint (p_star s)) ∧
      WithLp.toLp 2 (p_star 0, -p_star S_bar) ∈
        VariationalAnalysis.innerLimitingNormalCone C₅
          (WithLp.toLp 2 (q_bar 0, q_bar S_bar)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 S_bar),
        copepodHamiltonian (q_bar t) ((u_bar.rep t).1 0, (u_bar.rep t).1 1)
          (p_star t) p₀_star = 0) ∧
      (∀ t ∈ Icc 0 S_bar, ∀ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        copepodHamiltonian (q_bar t) (v.1 0, v.1 1) (p_star t) p₀_star ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 S_bar),
        ∀ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          copepodHamiltonian (q_bar t) (v.1 0, v.1 1) (p_star t) p₀_star ≤
            copepodHamiltonian (q_bar t) ((u_bar.rep t).1 0, (u_bar.rep t).1 1)
              (p_star t) p₀_star) := by
  dsimp only
  have _ : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
  let φ : EuclideanSpace ℝ (Fin 6) → ℝ := fun z ↦ z 5
  have hφ : ContDiff ℝ 1 φ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).toContinuousLinearMap.contDiff
  let z₀ : EuclideanSpace ℝ (Fin 6) := mkState6 q₀ 0
  obtain ⟨lam, P, hlam_nn, hnontriv, hP_ac, hP_sol, htrans, hH_ae, hH_le, _⟩ :=
    Dynamics.pontryagin_maximum_principle_freeHorizon hS_bar hf hφ
      (isClosed_augmentedEndpointSet hC₅) z₀ u_bar ⟨by simp [z₀], h_feas⟩
      (fun S hS y₀₆ u hmem ↦ augmented_opt_of_five hS hS_bar hf q₀ u_bar (h_opt S hS) y₀₆ u hmem)
  rw [gradient_coord_five] at htrans
  obtain ⟨hPS5, htrans₅⟩ :=
    augmented_transversality_extract (by simpa [Dynamics.controlTraj_initial] using htrans)
  have hPt5 : ∀ t ∈ Icc 0 S_bar, P t 5 = -lam := fun t ht ↦
    (augmented_adjoint_apply_five_eq hS_bar.le hf z₀ u_bar hP_ac hP_sol ht).trans hPS5
  refine ⟨-lam, fun t ↦ proj5 (P t), neg_nonpos.mpr hlam_nn,
    augmented_nontriviality hPS5 hnontriv,
    lipschitzWith_proj5.comp_absolutelyContinuousOnInterval hP_ac,
    fun t ht ↦ proj5_backwardAdjoint_eq hS_bar.le hf z₀ u_bar hP_ac hP_sol ht,
    by simpa [z₀] using htrans₅, ?_, ?_, ?_⟩
  · filter_upwards [hH_ae, ae_restrict_mem measurableSet_Icc] with t hHt ht
    rwa [inner_copepodAugmentedField_eq _ _ _ (hPt5 t ht)] at hHt
  · intro t ht v
    rw [← inner_copepodAugmentedField_eq _ _ _ (hPt5 t ht)]
    exact hH_le t ht v
  · filter_upwards [hH_ae, ae_restrict_mem measurableSet_Icc] with t hHt ht v
    rw [← inner_copepodAugmentedField_eq _ _ _ (hPt5 t ht),
      ← inner_copepodAugmentedField_eq _ _ _ (hPt5 t ht), hHt]
    exact hH_le t ht v

/-- **Fixed-Horizon `[0, 2π]` Pontryagin Maximum Principle for Planar Copepod Swimming**
(Section 2.4): for any fixed-horizon mechanical-energy-minimizing control `u_bar` on `[0, 2π]`
in `U = closedBall 0 R` (`R > 0`) satisfying closed endpoint constraints `C₅`, there exist a
nonpositive cost multiplier `p₀_star ≤ 0` and an absolutely continuous 5-dimensional costate
`p_star : ℝ → EuclideanSpace ℝ (Fin 5)` satisfying nontriviality `(p₀_star, p_star (2π)) ≠ (0, 0)`,
the backward adjoint ODE, Mordukhovich limiting-normal transversality, and a.e. Hamiltonian
maximization `H(q*(t), v, p*(t), p₀*) ≤ H(q*(t), u*(t), p*(t), p₀*)` on `[0, 2π]`. -/
theorem copepod_pontryagin_maximum_principle_fixedHorizon
    {R M L : ℝ}
    (hf : Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 6) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↦
        copepodAugmentedField p.1 p.2.1) M L)
    {C₅ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)))}
    (hC₅ : IsClosed C₅)
    (q₀ : EuclideanSpace ℝ (Fin 5))
    (u_bar : Dynamics.EkelandControl 0 (2 * Real.pi)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))
    (h_feas : WithLp.toLp 2
      (proj5 (Dynamics.controlTraj hf Real.two_pi_pos.le (mkState6 q₀ 0) u_bar 0),
        proj5 (Dynamics.controlTraj hf Real.two_pi_pos.le (mkState6 q₀ 0) u_bar (2 * Real.pi))) ∈
      C₅)
    (h_opt : ∀ (y₀ : EuclideanSpace ℝ (Fin 5))
      (u : Dynamics.EkelandControl 0 (2 * Real.pi)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)),
      WithLp.toLp 2
        (proj5 (Dynamics.controlTraj hf Real.two_pi_pos.le (mkState6 y₀ 0) u 0),
          proj5 (Dynamics.controlTraj hf Real.two_pi_pos.le (mkState6 y₀ 0) u (2 * Real.pi))) ∈
        C₅ →
        copepodEnergy 0 (2 * Real.pi) (fun t ↦ (u_bar.rep t).1 0) (fun t ↦ (u_bar.rep t).1 1) ≤
          copepodEnergy 0 (2 * Real.pi) (fun t ↦ (u.rep t).1 0) (fun t ↦ (u.rep t).1 1)) :
    let q_bar : ℝ → EuclideanSpace ℝ (Fin 5) :=
      fun t ↦ proj5 (Dynamics.controlTraj hf Real.two_pi_pos.le (mkState6 q₀ 0) u_bar t)
    ∃ (p₀_star : ℝ) (p_star : ℝ → EuclideanSpace ℝ (Fin 5)),
      p₀_star ≤ 0 ∧ (p₀_star, p_star (2 * Real.pi)) ≠ (0, 0) ∧
      AbsolutelyContinuousOnInterval p_star 0 (2 * Real.pi) ∧
      (∀ t ∈ Icc 0 (2 * Real.pi),
        p_star t = p_star (2 * Real.pi) + ∫ s in t..(2 * Real.pi),
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 5) ↦
              (u_bar.rep s).1 0 • copepodF1 q + (u_bar.rep s).1 1 • copepodF2 q)
            (q_bar s)).adjoint (p_star s)) ∧
      WithLp.toLp 2 (p_star 0, -p_star (2 * Real.pi)) ∈
        VariationalAnalysis.innerLimitingNormalCone C₅
          (WithLp.toLp 2 (q_bar 0, q_bar (2 * Real.pi))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 (2 * Real.pi)),
        ∀ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          copepodHamiltonian (q_bar t) (v.1 0, v.1 1) (p_star t) p₀_star ≤
            copepodHamiltonian (q_bar t) ((u_bar.rep t).1 0, (u_bar.rep t).1 1)
              (p_star t) p₀_star) := by
  dsimp only
  let φ : EuclideanSpace ℝ (Fin 6) → ℝ := fun z ↦ z 5
  have hφ : ContDiff ℝ 1 φ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).toContinuousLinearMap.contDiff
  let z₀ : EuclideanSpace ℝ (Fin 6) := mkState6 q₀ 0
  obtain ⟨lam, P, hlam_nn, hnontriv, hP_ac, hP_sol, htrans, hmax⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon Real.two_pi_pos hf hφ
      (isClosed_augmentedEndpointSet hC₅) z₀ u_bar ⟨by simp [z₀], h_feas⟩
      (augmented_opt_of_five Real.two_pi_pos Real.two_pi_pos hf q₀ u_bar h_opt)
  rw [gradient_coord_five] at htrans
  obtain ⟨hPS5, htrans₅⟩ := augmented_transversality_extract
    (by simpa [Dynamics.controlTraj_initial] using htrans)
  have hPt5 : ∀ t ∈ Icc 0 (2 * Real.pi), P t 5 = -lam := fun t ht ↦
    (augmented_adjoint_apply_five_eq Real.two_pi_pos.le hf z₀ u_bar hP_ac hP_sol ht).trans hPS5
  refine ⟨-lam, fun t ↦ proj5 (P t), neg_nonpos.mpr hlam_nn,
    augmented_nontriviality hPS5 hnontriv,
    lipschitzWith_proj5.comp_absolutelyContinuousOnInterval hP_ac,
    fun t ht ↦ proj5_backwardAdjoint_eq Real.two_pi_pos.le hf z₀ u_bar hP_ac hP_sol ht,
    by simpa [z₀] using htrans₅, ?_⟩
  filter_upwards [hmax, ae_restrict_mem measurableSet_Icc] with t ht_max ht v
  rw [← inner_copepodAugmentedField_eq _ _ _ (hPt5 t ht),
    ← inner_copepodAugmentedField_eq _ _ _ (hPt5 t ht)]
  exact ht_max v

/-! ### Section 3.3 Rotation Triangle `𝒯` Hypotenuse Pure-Rotation Analysis -/

/-- The lower-right rotation triangle `𝒯 = {(θ₁, θ₂) | 0 ≤ θ₁ ≤ θ₂ - π ≤ π}` inside the
non-overlap constraint square (`Section 3.3`). -/
def inRotationTriangle (θ₁ θ₂ : ℝ) : Prop :=
  0 ≤ θ₁ ∧ θ₁ ≤ θ₂ - Real.pi ∧ θ₂ - Real.pi ≤ Real.pi

/-- Definitional unfolding of `inRotationTriangle`. -/
theorem inRotationTriangle_def (θ₁ θ₂ : ℝ) :
    inRotationTriangle θ₁ θ₂ = (0 ≤ θ₁ ∧ θ₁ ≤ θ₂ - Real.pi ∧ θ₂ - Real.pi ≤ Real.pi) :=
  rfl

/-- Pointwise inequality characterization of `inRotationTriangle`. -/
@[simp]
theorem inRotationTriangle_iff (θ₁ θ₂ : ℝ) :
    inRotationTriangle θ₁ θ₂ ↔ 0 ≤ θ₁ ∧ θ₁ ≤ θ₂ - Real.pi ∧ θ₂ - Real.pi ≤ Real.pi :=
  Iff.rfl

/-- Every point in the rotation triangle `𝒯` satisfies the two-legged non-overlap box constraint
`0 ≤ θ₁ ≤ π ≤ θ₂ ≤ 2π`. -/
theorem inRotationTriangle.twoLegBoxConstraint {x y φ θ₁ θ₂ : ℝ}
    (h : inRotationTriangle θ₁ θ₂) : twoLegBoxConstraint (mkState5 x y φ θ₁ θ₂) := by
  rw [twoLegBoxConstraint_iff]
  simp only [mkState5_apply_three, mkState5_apply_four]
  exact ⟨h.1, h.2.1.trans h.2.2, by linarith [h.1, h.2.1], by linarith [h.2.2]⟩

/-- Along the hypotenuse `θ₁ = π - t`, `θ₂ = 2π - t` of `𝒯`, the sum `F₁ + F₂` equals
`(0, 0, -2/3, 1, 1)ᵀ`, so `-(F₁ + F₂) = (0, 0, 2/3, -1, -1)ᵀ` (Section 3.3). -/
theorem copepodF1_add_copepodF2_hypotenuse (x y φ t : ℝ) :
    let q := mkState5 x y φ (Real.pi - t) (2 * Real.pi - t)
    copepodF1 q + copepodF2 q = mkState5 0 0 (-(2 / 3 : ℝ)) 1 1 ∧
      (-1 : ℝ) • copepodF1 q + (-1 : ℝ) • copepodF2 q = mkState5 0 0 (2 / 3 : ℝ) (-1) (-1) := by
  intro q
  have hpsi : q 3 - q 4 = -Real.pi := by
    simp only [q, mkState5_apply_three, mkState5_apply_four]
    ring
  have hcos_psi : Real.cos (q 3 - q 4) = -1 := by
    rw [hpsi, Real.cos_neg, Real.cos_pi]
  have hcos_half : Real.cos ((q 3 - q 4) / 2) = 0 := by
    rw [hpsi, neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hsum : copepodF1 q + copepodF2 q = mkState5 0 0 (-(2 / 3 : ℝ)) 1 1 := by
    obtain ⟨h1x, h1y⟩ := copepodF1_bisector_components q
    obtain ⟨h2x, h2y⟩ := copepodF2_bisector_components q
    ext i
    fin_cases i
    · change copepodF1 q 0 + copepodF2 q 0 = 0
      rw [h1x, h2x]; dsimp only; rw [hcos_half]; ring
    · change copepodF1 q 1 + copepodF2 q 1 = 0
      rw [h1y, h2y]; dsimp only; rw [hcos_half]; ring
    · change copepodF1 q 2 + copepodF2 q 2 = -(2 / 3 : ℝ)
      rw [copepodF1_apply_two, copepodF2_apply_two, hcos_psi]; norm_num
    · change copepodF1 q 3 + copepodF2 q 3 = 1
      rw [copepodF1_apply_three, copepodF2_apply_three]; norm_num
    · change copepodF1 q 4 + copepodF2 q 4 = 1
      rw [copepodF1_apply_four, copepodF2_apply_four]; norm_num
  refine ⟨hsum, ?_⟩
  have hneg : (-1 : ℝ) • copepodF1 q + (-1 : ℝ) • copepodF2 q = -(copepodF1 q + copepodF2 q) := by
    rw [neg_one_smul, neg_one_smul, neg_add]
  rw [hneg, hsum]
  ext i
  fin_cases i <;> simp

/-- **Pure-Rotation Hypotenuse Theorem** (Section 3.3): traversing the hypotenuse
`θ₁(t) = π - t`, `θ₂(t) = 2π - t` of `𝒯` with constant controls `u₁ = -1`, `u₂ = -1` over
`[0, Δθ]` (`0 ≤ Δθ ≤ π`) stays inside `𝒯`, solves the copepod control ODE, produces zero planar
displacement `x(t) = x(0)`, `y(t) = y(0)`, achieves net orientation change
`Δφ = (2/3) Δθ ∈ [0, 2π/3]`, and consumes mechanical energy `2 Δθ = 3 Δφ`. -/
theorem hypotenuse_pure_rotation {x₀ y₀ φ₀ Δθ : ℝ} (hΔ0 : 0 ≤ Δθ) (hΔpi : Δθ ≤ Real.pi) :
    let q_hyp : ℝ → EuclideanSpace ℝ (Fin 5) :=
      fun t ↦ mkState5 x₀ y₀ (φ₀ + (2 / 3 : ℝ) * t) (Real.pi - t) (2 * Real.pi - t)
    (∀ t ∈ Icc 0 Δθ, inRotationTriangle (q_hyp t 3) (q_hyp t 4)) ∧
      (∀ t : ℝ, HasDerivAt q_hyp
        ((-1 : ℝ) • copepodF1 (q_hyp t) + (-1 : ℝ) • copepodF2 (q_hyp t)) t) ∧
      (∀ t : ℝ, q_hyp t 0 = q_hyp 0 0 ∧ q_hyp t 1 = q_hyp 0 1 ∧
        q_hyp t 2 = q_hyp 0 2 + (2 / 3 : ℝ) * t) ∧
      (q_hyp Δθ 2 - q_hyp 0 2 ∈ Icc 0 (2 * Real.pi / 3)) ∧
      (copepodEnergy 0 Δθ (fun _ ↦ -1) (fun _ ↦ -1) = 2 * Δθ ∧
        copepodEnergy 0 Δθ (fun _ ↦ -1) (fun _ ↦ -1) = 3 * (q_hyp Δθ 2 - q_hyp 0 2)) := by
  intro q_hyp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [inRotationTriangle_iff]
    simp only [q_hyp, mkState5_apply_three, mkState5_apply_four]
    exact ⟨by linarith [ht.2], by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  · intro t
    rw [(copepodF1_add_copepodF2_hypotenuse x₀ y₀ (φ₀ + (2 / 3 : ℝ) * t) t).2]
    have hfun : (fun s : ℝ ↦
        mkState5 x₀ y₀ φ₀ Real.pi (2 * Real.pi) + id s • mkState5 0 0 (2 / 3 : ℝ) (-1) (-1)) =
        q_hyp := by
      ext s i; fin_cases i <;> simp [q_hyp] <;> ring
    have hd := ((hasDerivAt_id t).smul_const (mkState5 0 0 (2 / 3 : ℝ) (-1) (-1))).const_add
      (mkState5 x₀ y₀ φ₀ Real.pi (2 * Real.pi))
    simp only [one_smul] at hd
    rw [hfun] at hd
    exact hd
  · intro t
    simp [q_hyp]
  · simp only [q_hyp, mkState5_apply_two, mul_zero, add_zero, add_sub_cancel_left]
    exact ⟨by positivity, by linarith⟩
  · have hE : copepodEnergy 0 Δθ (fun _ ↦ -1) (fun _ ↦ -1) = 2 * Δθ := by
      simp only [copepodEnergy_def]
      norm_num [intervalIntegral.integral_const]
      ring
    refine ⟨hE, ?_⟩
    rw [hE]
    simp only [q_hyp, mkState5_apply_two, mul_zero, add_zero, add_sub_cancel_left]
    ring

end

end Papers.arxiv_2104_09610
