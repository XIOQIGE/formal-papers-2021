module

/- Source paper attribution (adapted work):
   Adapted from: Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić,
   and Svetlana Zhilina, "What does Birkhoff-James orthogonality know about the norm?",
   arXiv:2109.09414 (2021-09-20), https://arxiv.org/abs/2109.09414.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint. No endorsement by the original authors is implied. -/

public import PaperLib.Analysis.NormedSpace.Smoothness
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.Topology.JordanCurve.DifferenceInterior
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2109_09414.PropertyRecognition

import PaperLib.Analysis.NormedSpace.Auerbach
import PaperLib.Analysis.NormedSpace.BirkhoffClique
import PaperLib.Analysis.NormedSpace.BirkhoffPreserver
import PaperLib.Analysis.NormedSpace.DualityMap
import PaperLib.FieldTheory.IsAlgClosed.CurveEndomorphism
import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Isomorphism Rigidity for Smooth Birkhoff–James Di-Orthographs

This module formalizes Section 3 of Arambašić–Guterman–Kuzma–Rajić–Zhilina (*"What does
Birkhoff-James orthogonality know about the norm?"*, `arXiv:2109.09414`), classifying
isomorphisms `T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)` between Birkhoff–James
di-orthographs of smooth Banach spaces of dimension at least three:

1. **Supporting functional gradient formulas**: directional derivative of `dualityMap ℝ`, real
   coordinate gradient on `(Fin n → ℝ) ≃ₗ[ℝ] X`, `RCLike` extension `extendRCLike`, and complex
   conjugate-differential gradient on `(Fin n → ℂ) ≃ₗ[ℂ] X`.
2. **Curve-bounded complex endomorphisms**: any nonzero `σ : ℂ →ₙ+* ℂ` (or `σ : ℂ →+* ℂ`) bounded
   on a non-constant continuous curve is continuous and equals `RingHom.id ℂ` or `starRingEnd ℂ`.
3. **Minimal orthogonal cliques**: every `n`-dimensional normed space over `𝕜 ∈ {ℝ, ℂ}` admits
   `n` pairwise Birkhoff–James orthogonal unit vectors via Auerbach's theorem.
4. **Rigidity of orthogonality-preserving semilinear maps**: any nonzero `σ`-semilinear
   orthogonality preserver from a smooth normed space of dimension at least two has
   `σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜`.
5. **Dual projective line map `S`**: construction, evaluation, injectivity, annihilation
   equivalence, and reflexive surjectivity of the dual-line map induced by `T`.
6. **Isomorphism classification theorem**: every di-orthograph isomorphism `T` between smooth
   Banach spaces over `𝕜 ∈ {ℝ, ℂ}` with `3 ≤ Module.rank 𝕜 X` is a projective collineation
   induced by a linear or conjugate-linear surjective isometry `U : X →ₛₗ[σ] Y` (using Banach
   completeness and quotient Bishop–Phelps norm attainment without reflexivity of `X`), and in
   finite dimensions smoothness of `Y` follows automatically.
7. **Non-vacuity witnesses**: finite-dimensional non-inner-product witness on
   `PiLp 3 (fun _ : Fin 3 ↦ ℝ)` and infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Main declarations

* `Papers.arxiv_2109_09414.hasDerivAt_norm_add_smul_of_norm_pos`,
  `Papers.arxiv_2109_09414.dualityMap_apply_eq_norm_mul_deriv`,
  `Papers.arxiv_2109_09414.dualityMap_apply_eq_deriv_of_norm_eq_one`,
  `Papers.arxiv_2109_09414.dualityMap_real_linearEquiv_pi_eq_sum_deriv`,
  `Papers.arxiv_2109_09414.dualityMap_eq_extendRCLike`,
  `Papers.arxiv_2109_09414.dualityMap_complex_apply`,
  `Papers.arxiv_2109_09414.dualityMap_complex_linearEquiv_pi_eq_sum_deriv`,
  `Papers.arxiv_2109_09414.dualityMap_ne_zero`.
* `Papers.arxiv_2109_09414.ringHom_continuous_and_eq_id_or_conj_of_isBounded_image_range_path`,
  `Papers.arxiv_2109_09414.ringHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc`,
  `Papers.arxiv_2109_09414.nonUnitalRingHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc`.
* `Papers.arxiv_2109_09414.exists_pairwise_birkhoffOrthogonal_unit_of_finrank_eq`,
  `Papers.arxiv_2109_09414.ringHom_eq_id_or_conj_of_preserves_birkhoffOrthogonal`.
* `Papers.arxiv_2109_09414.dualLineMapOfReflexive`,
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive_mk_dualityMap`,
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive_injective`,
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive_apply_eq_zero_iff`,
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive_surjective_of_reflexive`.
* `Papers.arxiv_2109_09414.diOrthographIso_isCollineation`,
  `Papers.arxiv_2109_09414.diOrthograph_iso_of_isSmoothNorm`,
  `Papers.arxiv_2109_09414.diOrthograph_iso_of_finiteDimensional_isSmoothNorm`.
* `Papers.arxiv_2109_09414.instFactOneLeThreeENNReal`,
  `Papers.arxiv_2109_09414.not_innerProductSpace_piLp_three_fin_three_real`,
  `Papers.arxiv_2109_09414.piLp_three_fin_three_witness`,
  `Papers.arxiv_2109_09414.lp_two_complex_witness`.

## Source correspondence

* Source file: `BJDOG.tex` (Section 3, lines 342–557).
* Equation (1) (`\label{eq:f_x=grad}`, lines 352–380): gradient and complex
  conjugate-differential formulas
  (`Papers.arxiv_2109_09414.hasDerivAt_norm_add_smul_of_norm_pos`,
  `Papers.arxiv_2109_09414.dualityMap_apply_eq_norm_mul_deriv`,
  `Papers.arxiv_2109_09414.dualityMap_apply_eq_deriv_of_norm_eq_one`,
  `Papers.arxiv_2109_09414.dualityMap_real_linearEquiv_pi_eq_sum_deriv`,
  `Papers.arxiv_2109_09414.dualityMap_eq_extendRCLike`,
  `Papers.arxiv_2109_09414.dualityMap_complex_apply`,
  `Papers.arxiv_2109_09414.dualityMap_complex_linearEquiv_pi_eq_sum_deriv`).
* **Lemma 3.1** (`\label{lem:sigma-bounded-on-curve}`, lines 384–421):
  `Papers.arxiv_2109_09414.ringHom_continuous_and_eq_id_or_conj_of_isBounded_image_range_path`,
  `Papers.arxiv_2109_09414.ringHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc`,
  `Papers.arxiv_2109_09414.nonUnitalRingHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc`.
* **Remark 3.2** (lines 422–429): planar curve separation difference interior and unit-interval
  Minkowski sum emptiness, publicly re-exported via
  `PaperLib.Topology.JordanCurve.DifferenceInterior`:
  `TauCeti.nonempty_interior_sub_of_nonempty_filledHull_sdiff`,
  `TauCeti.ofReal_Icc_zero_one_add_self`,
  `TauCeti.interior_add_ofReal_Icc_zero_one_eq_empty`.
* **Lemma 3.3** (`\label{lemma:minimal-clique}`, lines 438–463):
  `Papers.arxiv_2109_09414.exists_pairwise_birkhoffOrthogonal_unit_of_finrank_eq`.
* **Lemma 3.4** (`\label{lem:sigma-preserves-orthogonality}`, lines 472–513):
  `Papers.arxiv_2109_09414.ringHom_eq_id_or_conj_of_preserves_birkhoffOrthogonal`.
* **Theorem 3.5** (`\label{thm:iso}`, lines 517–549, plus dual projective line map `S` on lines
  528–536): `Papers.arxiv_2109_09414.dualityMap_ne_zero`,
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive`,
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive_mk_dualityMap`,
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive_injective`,
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive_apply_eq_zero_iff`,
  `Papers.arxiv_2109_09414.diOrthographIso_isCollineation`,
  `Papers.arxiv_2109_09414.diOrthograph_iso_of_isSmoothNorm`.
* **Remark 3.6** (lines 550–552):
  `Papers.arxiv_2109_09414.dualLineMapOfReflexive_surjective_of_reflexive`
  (surjectivity of `S` when `Y` is reflexive).
* **Remark 3.7** (lines 554–555):
  `Papers.arxiv_2109_09414.diOrthograph_iso_of_finiteDimensional_isSmoothNorm` (automatic
  smoothness of `Y` when `X` is finite-dimensional and smooth).

## Formalization notes

Theorem 3.5 (`diOrthograph_iso_of_isSmoothNorm`) drops the reflexivity hypothesis on `X` via
completeness and quotient Bishop–Phelps norm attainment.
-/

public section

open Filter Set
open scoped ComplexConjugate ENNReal LinearAlgebra.Projectivization Projectivization Topology

namespace Papers.arxiv_2109_09414

open NormedSpace

/-! ### Supporting functional and gradient formulas -/

section GradientFormulas

private lemma hasDerivAt_norm_add_smul_of_norm_pos_aux {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [IsSmoothNorm X] {x : X} (hx : 0 < ‖x‖) (y : X) :
    HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) (‖x‖⁻¹ * dualityMap ℝ x y) 0 := by
  let u : StrongDual ℝ X := ‖x‖⁻¹ • dualityMap ℝ x
  have hun : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), norm_dualityMap,
      inv_mul_cancel₀ hx.ne']
  have hux : u x = ‖x‖ := by
    simp only [u, smul_apply, smul_eq_mul, dualityMap_apply_self, sq]
    exact inv_mul_cancel_left₀ hx.ne' ‖x‖
  have htan : normTangentNeg x y = normTangentPos x y :=
    (dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hx).mp
      (IsSmoothNorm.dualitySet_subsingleton x) y
  have hle := normTangentNeg_le_apply_of_norm_le_one hun hux y
  have hge := apply_le_normTangentPos_of_norm_le_one hun hux y
  have hu_neg : u y = normTangentNeg x y := by linarith
  have hu_pos : u y = normTangentPos x y := by linarith
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hfun : slope (fun t : ℝ ↦ ‖x + t • y‖) 0 = fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t := by
    ext t
    simp [slope_def_field]
  rw [hfun]
  exact ⟨(show ‖x‖⁻¹ * dualityMap ℝ x y = normTangentNeg x y from hu_neg) ▸
      tendsto_norm_sub_div_nhdsLT_zero x y,
    (show ‖x‖⁻¹ * dualityMap ℝ x y = normTangentPos x y from hu_pos) ▸
      tendsto_norm_sub_div_nhdsGT_zero x y⟩

/-- In any smooth real seminormed space, at any vector `x` with `0 < ‖x‖`, the norm admits a
directional derivative along `y` at `0` given by `‖x‖⁻¹ * dualityMap ℝ x y`. -/
theorem hasDerivAt_norm_add_smul_of_norm_pos {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [IsSmoothNorm X] {x : X} (hx : 0 < ‖x‖) (y : X) :
    HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) (‖x‖⁻¹ * dualityMap ℝ x y) 0 :=
  hasDerivAt_norm_add_smul_of_norm_pos_aux hx y

/-- In a smooth real seminormed space, for any `x` with `0 < ‖x‖`, the unique duality functional
`dualityMap ℝ x` is given by `‖x‖` times the directional derivative of the norm at `x`. -/
theorem dualityMap_apply_eq_norm_mul_deriv {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [IsSmoothNorm X] {x : X} (hx : 0 < ‖x‖) (y : X) :
    dualityMap ℝ x y = ‖x‖ * deriv (fun t : ℝ ↦ ‖x + t • y‖) 0 := by
  rw [(hasDerivAt_norm_add_smul_of_norm_pos hx y).deriv, mul_inv_cancel_left₀ hx.ne']

/-- At a unit vector `x` (`‖x‖ = 1`) in a smooth real seminormed space, the unique supporting
functional `dualityMap ℝ x` equals the directional derivative of the norm at `x`. -/
theorem dualityMap_apply_eq_deriv_of_norm_eq_one {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [IsSmoothNorm X] {x : X} (hx : ‖x‖ = 1) (y : X) :
    dualityMap ℝ x y = deriv (fun t : ℝ ↦ ‖x + t • y‖) 0 := by
  have hx_pos : 0 < ‖x‖ := hx ▸ zero_lt_one
  rw [dualityMap_apply_eq_norm_mul_deriv hx_pos y, hx, one_mul]

/-- Coordinate gradient formula `f_x(y) = ⟨y, ∂‖x‖⟩` on any finite-dimensional real normed space
`(Fin n → ℝ) ≃ₗ[ℝ] X` equipped with an arbitrary smooth norm. -/
theorem dualityMap_real_linearEquiv_pi_eq_sum_deriv {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [IsSmoothNorm X] (e : (Fin n → ℝ) ≃ₗ[ℝ] X) {x : Fin n → ℝ}
    (hx : ‖e x‖ = 1) (y : Fin n → ℝ) :
    dualityMap ℝ (e x) (e y) =
      ∑ i : Fin n, y i * deriv (fun t : ℝ ↦ ‖e x + t • e (Pi.single i 1)‖) 0 := by
  have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, dualityMap_apply_eq_deriv_of_norm_eq_one hx]

/-- Over `RCLike 𝕜`, the unique `𝕜`-linear duality functional `dualityMap 𝕜 x` coincides with the
canonical `RCLike`-extension `(dualityMap ℝ x).extendRCLike` for every `x : X`. -/
theorem dualityMap_eq_extendRCLike {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [IsSmoothNorm X] (x : X) :
    dualityMap 𝕜 x = (dualityMap ℝ x).extendRCLike :=
  (eq_dualityMap_of_mem_dualitySet
    (mem_dualitySet_extendRCLike_iff.mpr (dualityMap_mem_dualitySet ℝ x))).symm

/-- Explicit complex supporting-functional formula `f̃_x(z) = f_x(z) - i f_x(i z)` in a smooth
complex seminormed space. -/
theorem dualityMap_complex_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [IsSmoothNorm X] (x z : X) :
    dualityMap ℂ x z =
      (dualityMap ℝ x z : ℂ) - Complex.I * (dualityMap ℝ x (Complex.I • z) : ℂ) := by
  rw [dualityMap_eq_extendRCLike, StrongDual.extendRCLike_apply]
  rfl

/-- Complex conjugate-differential gradient formula `f̃_x(z) = ∑ k, z_k * star (∂‖x‖ / ∂z̄_k)`
on any finite-dimensional complex normed space `(Fin n → ℂ) ≃ₗ[ℂ] X` equipped with an arbitrary
smooth norm. -/
theorem dualityMap_complex_linearEquiv_pi_eq_sum_deriv {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [IsSmoothNorm X]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] X) {x : Fin n → ℂ} (hx : ‖e x‖ = 1) (z : Fin n → ℂ) :
    dualityMap ℂ (e x) (e z) =
      ∑ k : Fin n, z k *
        star (((deriv (fun t : ℝ ↦ ‖e x + t • e (Pi.single k 1)‖) 0 : ℝ) : ℂ) +
          Complex.I *
            ((deriv (fun t : ℝ ↦ ‖e x + t • (Complex.I • e (Pi.single k 1))‖) 0 : ℝ) : ℂ)) := by
  have hz : z = ∑ k : Fin n, z k • Pi.single k (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, dualityMap_complex_apply,
    dualityMap_apply_eq_deriv_of_norm_eq_one hx (e (Pi.single k 1)),
    dualityMap_apply_eq_deriv_of_norm_eq_one hx (Complex.I • e (Pi.single k 1))]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

end GradientFormulas

/-! ### Curve-bounded complex ring endomorphisms -/

section CurveBounded

/-- Any ring endomorphism `σ : ℂ →+* ℂ` bounded on the trace of a non-constant continuous path
`γ : Path p q` is continuous and equals `RingHom.id ℂ` or `starRingEnd ℂ`. -/
theorem ringHom_continuous_and_eq_id_or_conj_of_isBounded_image_range_path {p q : ℂ}
    {γ : Path p q} {σ : ℂ →+* ℂ} (hγ : (Set.range γ).Nontrivial)
    (hbdd : Bornology.IsBounded (σ '' Set.range γ)) :
    Continuous σ ∧ (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) :=
  ⟨Complex.continuous_of_ringHom_isBounded_image_range_path hγ hbdd,
    Complex.eq_id_or_conj_of_ringHom_isBounded_image_range_path hγ hbdd⟩

/-- Any ring endomorphism `σ : ℂ →+* ℂ` bounded on the image `r '' Set.Icc a b` of a non-constant
continuous curve is continuous and equals `RingHom.id ℂ` or `starRingEnd ℂ`. -/
theorem ringHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc {a b : ℝ} {r : ℝ → ℂ}
    {σ : ℂ →+* ℂ} (hr_cont : ContinuousOn r (Set.Icc a b))
    (hr_nt : (r '' Set.Icc a b).Nontrivial)
    (hbdd : Bornology.IsBounded (σ '' (r '' Set.Icc a b))) :
    Continuous σ ∧ (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) :=
  ⟨Complex.continuous_of_ringHom_isBounded_image_Icc hr_cont hr_nt hbdd,
    Complex.eq_id_or_conj_of_ringHom_isBounded_image_Icc hr_cont hr_nt hbdd⟩

/-- Any nonzero non-unital ring endomorphism `σ : ℂ →ₙ+* ℂ` bounded on the image
`r '' Set.Icc a b` of a non-constant continuous curve is continuous and equals
`(RingHom.id ℂ).toNonUnitalRingHom` or `(starRingEnd ℂ).toNonUnitalRingHom`. -/
theorem nonUnitalRingHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc
    {a b : ℝ} {r : ℝ → ℂ} {σ : ℂ →ₙ+* ℂ} (hσ : σ ≠ 0)
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hr_nt : (r '' Set.Icc a b).Nontrivial)
    (hbdd : Bornology.IsBounded (σ '' (r '' Set.Icc a b))) :
    Continuous σ ∧
      (σ = (RingHom.id ℂ).toNonUnitalRingHom ∨ σ = (starRingEnd ℂ).toNonUnitalRingHom) := by
  obtain ⟨w, hw⟩ := DFunLike.exists_ne (f := σ) (g := 0) hσ
  have hw0 : σ w ≠ 0 := by simpa using hw
  have h1 : σ 1 = 1 := mul_left_cancel₀ hw0 (by rw [← map_mul, mul_one, mul_one])
  let σ₁ : ℂ →+* ℂ := { σ with map_one' := h1 }
  have h := ringHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc (σ := σ₁)
    hr_cont hr_nt hbdd
  refine ⟨h.1, ?_⟩
  rcases h.2 with hid | hconj
  · exact Or.inl (DFunLike.ext σ _ fun z ↦ DFunLike.congr_fun hid z)
  · exact Or.inr (DFunLike.ext σ _ fun z ↦ DFunLike.congr_fun hconj z)

end CurveBounded

/-! ### Minimal Birkhoff–James orthogonal unit cliques -/

section MinimalClique

/-- In any finite-dimensional normed space `X` over `𝕜 ∈ {ℝ, ℂ}` of dimension `n`, there exist
`n` pairwise Birkhoff–James orthogonal unit vectors. -/
theorem exists_pairwise_birkhoffOrthogonal_unit_of_finrank_eq {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] {n : ℕ}
    (hfin : Module.finrank 𝕜 X = n) :
    ∃ x : Fin n → X, (∀ i, ‖x i‖ = 1) ∧
      ∀ i j : Fin n, i ≠ j → IsBirkhoffOrthogonal 𝕜 (x i) (x j) := by
  obtain ⟨b, f, hbf⟩ := exists_isAuerbachSystem 𝕜 X
  let e : Fin n ≃ Fin (Module.finrank 𝕜 X) := finCongr hfin.symm
  refine ⟨fun i ↦ b (e i), fun i ↦ hbf.norm_vec (e i), fun i j hij ↦ ?_⟩
  refine isBirkhoffOrthogonal_iff_exists_dualitySet.mpr
    ⟨f (e i), ?_, hbf.apply_ne (e.injective.ne hij)⟩
  rw [TauCeti.mem_dualitySet_iff, hbf.norm_vec (e i), hbf.norm_dual (e i), hbf.apply_self (e i)]
  simp

end MinimalClique

/-! ### Rigidity of orthogonality-preserving semilinear maps -/

section SemilinearRigidity

private lemma isClosed_birkhoffOrthogonal_right_iso {𝕜 X : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [ContinuousConstSMul 𝕜 X] (z : X) :
    IsClosed {w : X | IsBirkhoffOrthogonal 𝕜 z w} := by
  rw [show {w : X | IsBirkhoffOrthogonal 𝕜 z w} =
      ⋂ c : 𝕜, {w : X | ‖z‖ ≤ ‖z + c • w‖} by ext w; simp [isBirkhoffOrthogonal_def]]
  exact isClosed_iInter fun c ↦ isClosed_le continuous_const (by fun_prop)

private lemma injective_of_preserves_birkhoffOrthogonal_general
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {σ : 𝕜 →+* 𝕜} {Φ : X →ₛₗ[σ] Y} (hΦ0 : Φ ≠ 0)
    (hΦ : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (Φ x) (Φ y)) :
    Function.Injective Φ := by
  have hx_ex : ∃ x : X, Φ x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hΦ0 (DFunLike.ext Φ 0 hall)
  obtain ⟨x, hx⟩ := hx_ex
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hz0
  have hnot_zz : ¬ IsBirkhoffOrthogonal 𝕜 z z := by rwa [isBirkhoffOrthogonal_self_iff_eq_zero]
  have hopen : IsOpen {w : X | IsBirkhoffOrthogonal 𝕜 z w}ᶜ :=
    (isClosed_birkhoffOrthogonal_right_iso z).isOpen_compl
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : 𝕜) • x + z) atTop (𝓝 z) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r : 𝕜)) (𝓝 0) (𝓝 (0 : 𝕜)) := by
      simpa using (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : 𝕜)) atTop (𝓝 (0 : 𝕜)) := by
      simpa only [Function.comp_def, map_inv₀] using
        h1.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [zero_smul, zero_add] using
      (hinv.smul (tendsto_const_nhds (x := x))).add (tendsto_const_nhds (x := z))
  obtain ⟨N, hN⟩ := (htend.eventually (hopen.mem_nhds hnot_zz)).exists_forall_of_atTop
  let n : ℕ := max N 1
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn_ne : ((n : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hn_pos.ne'
  let w : X := x + ((n : ℝ) : 𝕜) • z
  have hw_eq : w = ((n : ℝ) : 𝕜) • (((n : ℝ)⁻¹ : 𝕜) • x + z) := by
    dsimp [w]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  have hnot_zw : ¬ IsBirkhoffOrthogonal 𝕜 z w := by
    rw [hw_eq, isBirkhoffOrthogonal_smul_right_iff hn_ne]
    exact hN n (le_max_left N 1)
  obtain ⟨a₀, ha₀⟩ := exists_add_smul_isBirkhoffOrthogonal_of_rclike (𝕜 := 𝕜) w z
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hnot_zw (by simpa [h0] using ha₀)
  have hΦorth := hΦ (a₀ • w + z) w ha₀
  have hΦw : Φ w = Φ x := by
    dsimp [w]
    rw [map_add, map_smulₛₗ, hz, smul_zero, add_zero]
  have hΦlhs : Φ (a₀ • w + z) = σ a₀ • Φ x := by
    rw [map_add, map_smulₛₗ, hΦw, hz, add_zero]
  rw [hΦlhs, hΦw, isBirkhoffOrthogonal_smul_left_iff (map_ne_zero σ |>.mpr ha₀_ne),
    isBirkhoffOrthogonal_self_iff_eq_zero] at hΦorth
  exact hx hΦorth

private noncomputable def complexEquivOfImIOne {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.im (RCLike.I : 𝕜) = 1) : ℂ ≃+* 𝕜 where
  toFun z := (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I
  invFun w := ⟨RCLike.re w, RCLike.im w⟩
  left_inv z := Complex.ext (by simp) (by simp [hI])
  right_inv w := by
    apply RCLike.ext
    · simp
    · simp
  map_mul' z w := by
    have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := by
      have hne : (RCLike.I : 𝕜) ≠ 0 := fun h0 ↦ by simp [h0] at hI
      exact RCLike.I_mul_I_of_ne_zero hne
    symm
    calc ((z.re : 𝕜) + (z.im : 𝕜) * RCLike.I) * ((w.re : 𝕜) + (w.im : 𝕜) * RCLike.I)
        = (z.re : 𝕜) * (w.re : 𝕜) +
            ((z.re : 𝕜) * (w.im : 𝕜) + (z.im : 𝕜) * (w.re : 𝕜)) * RCLike.I +
            ((z.im : 𝕜) * (w.im : 𝕜)) * ((RCLike.I : 𝕜) * RCLike.I) := by ring
      _ = ((z * w).re : 𝕜) + ((z * w).im : 𝕜) * RCLike.I := by
          rw [hI2, Complex.mul_re, Complex.mul_im, RCLike.ofReal_sub, RCLike.ofReal_add,
            RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_mul]
          ring
  map_add' z w := by
    apply RCLike.ext <;> simp [hI]

private lemma ringHom_eq_id_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0)
    (σ : 𝕜 →+* 𝕜) : σ = RingHom.id 𝕜 := by
  let e : ℝ ≃+* 𝕜 :=
    { toFun := fun r ↦ (r : 𝕜)
      invFun := fun w ↦ RCLike.re w
      left_inv := fun r ↦ by simp
      right_inv := fun w ↦ by conv_rhs => rw [← RCLike.re_add_im w]; simp [hI]
      map_mul' := fun r s ↦ by simp
      map_add' := fun r s ↦ by simp }
  let g : ℝ →+* ℝ := e.symm.toRingHom.comp (σ.comp e.toRingHom)
  have hg : g = RingHom.id ℝ := RingHom.ext (Real.ringHom_apply g)
  refine RingHom.ext fun w ↦ ?_
  have hw := RingHom.congr_fun hg (e.symm w)
  simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply, RingHom.id_apply] at hw
  exact e.symm.injective hw

private lemma continuous_dualityMap_line {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X] (x y z : X) :
    Continuous (fun t : ℝ ↦ dualityMap 𝕜 (x + (t : 𝕜) • y) z) := by
  have hline_cont : Continuous (fun t : ℝ ↦ x + (t : 𝕜) • y) := by
    have : (fun t : ℝ ↦ x + (t : 𝕜) • y) = fun t : ℝ ↦ x + t • y := by
      ext t
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (E := X)]
    rw [this]
    fun_prop
  have heq : (fun t : ℝ ↦ dualityMap 𝕜 (x + (t : 𝕜) • y) z) =
      fun t : ℝ ↦ (dualityMap ℝ (x + (t : 𝕜) • y) z : 𝕜) -
        (RCLike.I : 𝕜) * (dualityMap ℝ (x + (t : 𝕜) • y) ((RCLike.I : 𝕜) • z) : 𝕜) := by
    ext t
    rw [dualityMap_eq_extendRCLike, StrongDual.extendRCLike_apply]
  rw [heq]
  have hc1 : Continuous (fun w : X ↦ dualityMap ℝ w z) := by
    simpa only [dualityMapP_two] using continuous_dualityMapP_eval (E := X) one_lt_two z
  have hc2 : Continuous (fun w : X ↦ dualityMap ℝ w ((RCLike.I : 𝕜) • z)) := by
    simpa only [dualityMapP_two] using
      continuous_dualityMapP_eval (E := X) one_lt_two ((RCLike.I : 𝕜) • z)
  exact (RCLike.continuous_ofReal.comp (hc1.comp hline_cont)).sub
    (continuous_const.mul (RCLike.continuous_ofReal.comp (hc2.comp hline_cont)))

/-- Given mutually Birkhoff–James orthogonal unit vectors `x, y` in a smooth normed space `X`,
there exists a continuous scalar curve `lam : ℝ → 𝕜` on `Set.Icc 0 t₂` (`0 < t₂`) with `lam 0 = 0`,
`lam t₂ ≠ 0`, and `(x + t • y) ⊥ (lam t • x - t • y)` for all `t ∈ Set.Icc 0 t₂`. -/
private lemma exists_thalesian_curve_of_mutual_unit_orthogonal {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X] {x y : X} (hx_norm : ‖x‖ = 1) (hy_norm : ‖y‖ = 1)
    (hxy_orth : IsBirkhoffOrthogonal 𝕜 x y) (hyx_orth : IsBirkhoffOrthogonal 𝕜 y x) :
    ∃ (t₂ : ℝ) (lam : ℝ → 𝕜), 0 < t₂ ∧ ContinuousOn lam (Set.Icc 0 t₂) ∧
      lam 0 = 0 ∧ lam t₂ ≠ 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) t₂,
        IsBirkhoffOrthogonal 𝕜 (x + (t : 𝕜) • y) (lam t • x - (t : 𝕜) • y) := by
  have hxy_ne : ∀ t : ℝ, x + (t : 𝕜) • y ≠ 0 := fun t h0 ↦ by
    have h1 := isBirkhoffOrthogonal_def.mp hxy_orth (t : 𝕜)
    rw [h0, norm_zero, hx_norm] at h1
    linarith
  let a : ℝ → 𝕜 := fun t ↦ dualityMap 𝕜 (x + (t : 𝕜) • y) x
  let b : ℝ → 𝕜 := fun t ↦ dualityMap 𝕜 (x + (t : 𝕜) • y) y
  have ha_cont : Continuous a := continuous_dualityMap_line x y x
  have hb_cont : Continuous b := continuous_dualityMap_line x y y
  have ha0 : a 0 = 1 := by simp [a, hx_norm]
  have hcomb_eq : ∀ t : ℝ, a t + (t : 𝕜) * b t = (‖x + (t : 𝕜) • y‖ : 𝕜) ^ 2 := fun t ↦ by
    dsimp only [a, b]
    rw [← smul_eq_mul, ← map_smul, ← map_add, dualityMap_apply_self]
  have hb2_ne : b 2 ≠ 0 := by
    intro hb2
    have ha2 : a 2 = (‖x + ((2 : ℝ) : 𝕜) • y‖ : 𝕜) ^ 2 := by simpa [hb2] using hcomb_eq 2
    have hnorm_a2 : ‖a 2‖ ≤ ‖x + ((2 : ℝ) : 𝕜) • y‖ := by
      calc ‖dualityMap 𝕜 (x + ((2 : ℝ) : 𝕜) • y) x‖
          ≤ ‖dualityMap 𝕜 (x + ((2 : ℝ) : 𝕜) • y)‖ * ‖x‖ :=
            (dualityMap 𝕜 (x + ((2 : ℝ) : 𝕜) • y)).le_opNorm x
        _ = ‖x + ((2 : ℝ) : 𝕜) • y‖ := by simp [hx_norm]
    rw [ha2, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hnorm_a2
    have hpos2 : 0 < ‖x + ((2 : ℝ) : 𝕜) • y‖ := norm_pos_iff.mpr (hxy_ne 2)
    have hle1 : ‖x + ((2 : ℝ) : 𝕜) • y‖ ≤ 1 := by nlinarith
    have hge2 : (2 : ℝ) ≤ ‖x + ((2 : ℝ) : 𝕜) • y‖ := by
      have h1 := isBirkhoffOrthogonal_def.mp hyx_orth (1 / 2 : 𝕜)
      rw [hy_norm] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2)
      have heq : (2 : ℝ) * ‖y + (1 / 2 : 𝕜) • x‖ = ‖x + ((2 : ℝ) : 𝕜) • y‖ := by
        calc (2 : ℝ) * ‖y + (1 / 2 : 𝕜) • x‖
            = ‖((2 : ℝ) : 𝕜)‖ * ‖y + (1 / 2 : 𝕜) • x‖ := by
              rw [RCLike.norm_ofReal, abs_of_pos zero_lt_two]
          _ = ‖((2 : ℝ) : 𝕜) • (y + (1 / 2 : 𝕜) • x)‖ := (norm_smul _ _).symm
          _ = ‖x + ((2 : ℝ) : 𝕜) • y‖ := by
              rw [smul_add, smul_smul, RCLike.ofReal_ofNat, mul_one_div_cancel (by norm_num),
                one_smul, add_comm]
      linarith
    linarith
  have hex_t2 : ∃ t₂ : ℝ, 0 < t₂ ∧ b t₂ ≠ 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) t₂, a t ≠ 0 := by
    let Z : Set ℝ := Set.Icc (0 : ℝ) 2 ∩ {t : ℝ | a t = 0}
    by_cases hZ : Z.Nonempty
    · have hZ_comp : IsCompact Z :=
        isCompact_Icc.inter_right (isClosed_eq ha_cont continuous_const)
      obtain ⟨t₁, ht₁Z, ht₁_min⟩ := hZ_comp.exists_isMinOn hZ continuous_id.continuousOn
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁Z.1.1 fun h0 ↦ by
        have ha0' : a 0 = 0 := h0 ▸ ht₁Z.2
        rw [ha0] at ha0'
        exact one_ne_zero ha0'
      have hbt₁_ne : b t₁ ≠ 0 := fun hb1 ↦ by
        have h := hcomb_eq t₁
        rw [ht₁Z.2, hb1, mul_zero, add_zero, eq_comm, pow_eq_zero_iff two_ne_zero,
          RCLike.ofReal_eq_zero, norm_eq_zero] at h
        exact hxy_ne t₁ h
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.isOpen_iff.mp (isOpen_ne.preimage hb_cont) t₁ hbt₁_ne
      let t₂ : ℝ := max (t₁ / 2) (t₁ - δ / 2)
      have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (half_pos ht₁_pos) (le_max_left _ _)
      have ht₂_lt : t₂ < t₁ := max_lt (half_lt_self ht₁_pos) (by linarith)
      have ht₂_mem : t₂ ∈ Metric.ball t₁ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₂_lt)]
        linarith [le_max_right (t₁ / 2) (t₁ - δ / 2)]
      refine ⟨t₂, ht₂_pos, hδ_ball ht₂_mem, fun t ht hat ↦ ?_⟩
      have htZ : t ∈ Z := ⟨⟨ht.1, ht.2.trans (ht₂_lt.le.trans ht₁Z.1.2)⟩, hat⟩
      exact absurd (ht.2.trans_lt ht₂_lt) (not_lt.mpr (ht₁_min htZ))
    · exact ⟨2, zero_lt_two, hb2_ne, fun t ht hat ↦ hZ ⟨t, ⟨ht, hat⟩⟩⟩
  obtain ⟨t₂, ht₂_pos, hbt₂_ne, ha_ne⟩ := hex_t2
  let lam : ℝ → 𝕜 := fun t ↦ (t : 𝕜) * b t / a t
  refine ⟨t₂, lam, ht₂_pos,
    (RCLike.continuous_ofReal.continuousOn.mul hb_cont.continuousOn).div ha_cont.continuousOn
      ha_ne, by simp [lam],
    div_ne_zero (mul_ne_zero (RCLike.ofReal_ne_zero.mpr ht₂_pos.ne') hbt₂_ne)
      (ha_ne t₂ ⟨ht₂_pos.le, le_rfl⟩), fun t ht ↦ ?_⟩
  refine isBirkhoffOrthogonal_iff_exists_dualitySet.mpr
    ⟨dualityMap 𝕜 (x + (t : 𝕜) • y), dualityMap_mem_dualitySet 𝕜 _, ?_⟩
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change lam t * a t - (t : 𝕜) * b t = 0
  dsimp only [lam]
  rw [div_mul_cancel₀ _ (ha_ne t ht), sub_self]

/-- In the complex case (`RCLike.im (RCLike.I : 𝕜) = 1`), if `1 ≤ ‖σ (1 + lam t)‖` along a
continuous scalar curve `lam : ℝ → 𝕜` on `Set.Icc 0 t₂` (`0 < t₂`) with `lam 0 = 0` and
`lam t₂ ≠ 0`, then `σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜`. -/
private lemma ringHom_eq_id_or_conj_of_one_le_norm_one_add {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.im (RCLike.I : 𝕜) = 1) {σ : 𝕜 →+* 𝕜} {t₂ : ℝ} {lam : ℝ → 𝕜}
    (ht₂_pos : 0 < t₂) (hlam_cont : ContinuousOn lam (Set.Icc 0 t₂))
    (hlam_zero : lam 0 = 0) (hlam_t₂ : lam t₂ ≠ 0)
    (hΦ_lower : ∀ t ∈ Set.Icc (0 : ℝ) t₂, 1 ≤ ‖σ (1 + lam t)‖) :
    σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜 := by
  have h1lam_ne : ∀ t ∈ Set.Icc (0 : ℝ) t₂, 1 + lam t ≠ 0 := fun t ht h0 ↦ by
    have h := hΦ_lower t ht
    rw [h0, map_zero, norm_zero] at h
    linarith
  let e : ℂ ≃+* 𝕜 := complexEquivOfImIOne hI
  have he_symm_cont : Continuous (fun w : 𝕜 ↦ e.symm w) := by
    have heq : (fun w : 𝕜 ↦ e.symm w) =
        fun w : 𝕜 ↦ ((RCLike.re w : ℝ) : ℂ) + ((RCLike.im w : ℝ) : ℂ) * Complex.I := by
      ext w
      apply Complex.ext <;> simp [e, complexEquivOfImIOne]
    rw [heq]
    exact (Complex.continuous_ofReal.comp RCLike.reCLM.continuous).add
      ((Complex.continuous_ofReal.comp RCLike.imCLM.continuous).mul continuous_const)
  have he_symm_norm : ∀ w : 𝕜, ‖e.symm w‖ = ‖w‖ := fun w ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      RCLike.norm_sq_eq_def]
    simp [e, complexEquivOfImIOne]
  let r : ℝ → ℂ := fun t ↦ e.symm (1 + lam t)⁻¹
  have hr_cont : ContinuousOn r (Set.Icc 0 t₂) :=
    he_symm_cont.continuousOn.comp
      ((continuousOn_const.add hlam_cont).inv₀ h1lam_ne) (mapsTo_univ _ _)
  have hr0 : r 0 = 1 := by simp [r, hlam_zero]
  have hrt₂ : r t₂ ≠ 1 := fun h1 ↦ by
    have heq : (1 + lam t₂)⁻¹ = (1 : 𝕜) := e.symm.injective (by simpa [r] using h1)
    exact hlam_t₂ (by simpa using inv_eq_one.mp heq)
  have hr_nt : (r '' Set.Icc 0 t₂).Nontrivial :=
    ⟨r 0, ⟨0, ⟨le_rfl, ht₂_pos.le⟩, rfl⟩, r t₂, ⟨t₂, ⟨ht₂_pos.le, le_rfl⟩, rfl⟩,
      hr0 ▸ hrt₂.symm⟩
  let σℂ : ℂ →+* ℂ := e.symm.toRingHom.comp (σ.comp e.toRingHom)
  have hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 t₂, ‖σℂ (r t)‖ ≤ M := by
    refine ⟨1, fun t ht ↦ ?_⟩
    have hval : σℂ (r t) = e.symm (σ (1 + lam t))⁻¹ := by simp [σℂ, r, map_inv₀]
    rw [hval, he_symm_norm, norm_inv]
    exact inv_le_one_of_one_le₀ (hΦ_lower t ht)
  rcases Complex.eq_id_or_conj_of_ringHom_exists_norm_le_Icc hr_cont hr_nt hM with hid | hconj
  · left
    refine RingHom.ext fun w ↦ ?_
    have hw := RingHom.congr_fun hid (e.symm w)
    simp only [σℂ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply, RingHom.id_apply] at hw
    exact e.symm.injective hw
  · right
    refine RingHom.ext fun w ↦ ?_
    have hw := RingHom.congr_fun hconj (e.symm w)
    simp only [σℂ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply, starRingEnd_apply] at hw
    have hconj_e : e (star (e.symm w)) = star w := by
      apply RCLike.ext
      · simp [e, complexEquivOfImIOne]
      · simp [e, complexEquivOfImIOne, hI]
    have hres := congrArg e hw
    rwa [e.apply_symm_apply, hconj_e] at hres

/-- If `X` is a smooth normed space over `𝕜 ∈ {ℝ, ℂ}` with `2 ≤ Module.rank 𝕜 X`, and
`Φ : X →ₛₗ[σ] Y` is a nonzero `σ`-semilinear map preserving Birkhoff–James orthogonality, then
`σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜`. -/
theorem ringHom_eq_id_or_conj_of_preserves_birkhoffOrthogonal {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : 2 ≤ Module.rank 𝕜 X) {σ : 𝕜 →+* 𝕜} (Φ : X →ₛₗ[σ] Y) (hΦ0 : Φ ≠ 0)
    (hΦ : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (Φ x) (Φ y)) :
    σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · exact Or.inl (ringHom_eq_id_of_I_eq_zero hI σ)
  · have hΦ_inj : Function.Injective Φ :=
      injective_of_preserves_birkhoffOrthogonal_general hΦ0 hΦ
    obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hX
    let M : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range v)
    have : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
    have hM_fin : Module.finrank 𝕜 M = 2 := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    obtain ⟨u, hu_norm, hu_orth⟩ :=
      exists_pairwise_birkhoffOrthogonal_unit_of_finrank_eq (𝕜 := 𝕜) (X := M) hM_fin
    let x : X := (u 0 : X)
    let y : X := (u 1 : X)
    have hx_norm : ‖x‖ = 1 := hu_norm 0
    have hy_norm : ‖y‖ = 1 := hu_norm 1
    have hxy_orth : IsBirkhoffOrthogonal 𝕜 x y := by
      rw [isBirkhoffOrthogonal_def]
      exact fun c ↦ isBirkhoffOrthogonal_def.mp (hu_orth 0 1 (by decide)) c
    have hyx_orth : IsBirkhoffOrthogonal 𝕜 y x := by
      rw [isBirkhoffOrthogonal_def]
      exact fun c ↦ isBirkhoffOrthogonal_def.mp (hu_orth 1 0 (by decide)) c
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    have hΦx_pos : 0 < ‖Φ x‖ :=
      norm_pos_iff.mpr fun h0 ↦ hx_ne (hΦ_inj (h0.trans (map_zero Φ).symm))
    obtain ⟨t₂, lam, ht₂_pos, hlam_cont, hlam_zero, hlam_t₂, horth_lam⟩ :=
      exists_thalesian_curve_of_mutual_unit_orthogonal hx_norm hy_norm hxy_orth hyx_orth
    refine ringHom_eq_id_or_conj_of_one_le_norm_one_add hI ht₂_pos hlam_cont hlam_zero hlam_t₂
      fun t ht ↦ ?_
    have h1 : ‖Φ x‖ ≤ ‖Φ (x + (t : 𝕜) • y)‖ := by
      have hstep := isBirkhoffOrthogonal_def.mp (hΦ x y hxy_orth) (σ (t : 𝕜))
      rwa [← map_smulₛₗ Φ (t : 𝕜) y, ← map_add Φ] at hstep
    have h2 : ‖Φ (x + (t : 𝕜) • y)‖ ≤ ‖σ (1 + lam t)‖ * ‖Φ x‖ := by
      have hstep := isBirkhoffOrthogonal_def.mp (hΦ _ _ (horth_lam t ht)) 1
      rw [one_smul, ← map_add Φ] at hstep
      have hsum : (x + (t : 𝕜) • y) + (lam t • x - (t : 𝕜) • y) = (1 + lam t) • x := by
        rw [add_smul, one_smul]
        abel
      rwa [hsum, map_smulₛₗ, norm_smul] at hstep
    have hmul : 1 * ‖Φ x‖ ≤ ‖σ (1 + lam t)‖ * ‖Φ x‖ := by linarith
    exact le_of_mul_le_mul_right hmul hΦx_pos

end SemilinearRigidity

/-! ### Dual projective line map `S` -/

section DualLineMap

private lemma exists_smul_eq_of_ker_eq {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {f g : E →ₗ[𝕜] 𝕜} (hf : f ≠ 0) (hker : LinearMap.ker f = LinearMap.ker g) :
    ∃ μ : 𝕜, μ ≠ 0 ∧ g = μ • f := by
  have hf_ex : ∃ u : E, f u ≠ 0 := by
    by_contra! hall
    exact hf (LinearMap.ext hall)
  obtain ⟨u, hfu⟩ := hf_ex
  have hgu : g u ≠ 0 := fun h0 ↦ hfu (by
    change u ∈ LinearMap.ker g at h0
    rw [← hker] at h0
    exact h0)
  refine ⟨g u / f u, div_ne_zero hgu hfu, LinearMap.ext fun v ↦ ?_⟩
  have hv : v - (f v / f u) • u ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu, sub_self]
  rw [hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hv
  rw [LinearMap.smul_apply, smul_eq_mul, hv]
  ring

private lemma exists_smul_eq_of_ker_eq_strongDual {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f g : StrongDual 𝕜 E}
    (hf : f ≠ 0) (hker : ∀ z : E, f z = 0 ↔ g z = 0) :
    ∃ μ : 𝕜, μ ≠ 0 ∧ g = μ • f := by
  have hkerL : LinearMap.ker f.toLinearMap = LinearMap.ker g.toLinearMap := by
    ext z
    exact hker z
  obtain ⟨μ, hμ, hEq⟩ := exists_smul_eq_of_ker_eq
    (fun h ↦ hf (ContinuousLinearMap.coe_injective (by ext z; exact LinearMap.congr_fun h z)))
    hkerL
  exact ⟨μ, hμ, ContinuousLinearMap.ext fun z ↦ LinearMap.congr_fun hEq z⟩

/-- In a smooth normed space over `𝕜 ∈ {ℝ, ℂ}`, `dualityMap 𝕜 x` is nonzero whenever `x ≠ 0`. -/
theorem dualityMap_ne_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [IsSmoothNorm X]
    {x : X} (hx : x ≠ 0) : dualityMap 𝕜 x ≠ 0 := fun h0 ↦ by
  have hn : ‖dualityMap 𝕜 x‖ = ‖x‖ := norm_dualityMap x
  rw [h0, norm_zero] at hn
  exact hx (norm_eq_zero.mp hn.symm)

private lemma dualityMap_ker_eq_iff_outNeighborSet_eq {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X] {x₁ x₂ : X} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    (∀ z : X, dualityMap 𝕜 x₁ z = 0 ↔ dualityMap 𝕜 x₂ z = 0) ↔
      (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 x₁ hx₁) =
        (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 x₂ hx₂) := by
  constructor
  · intro hker
    ext q
    rw [Digraph.mem_outNeighborSet_iff, Digraph.mem_outNeighborSet_iff, ← q.mk_rep,
      diOrthograph_adj_mk, diOrthograph_adj_mk, isBirkhoffOrthogonal_iff_exists_dualitySet,
      isBirkhoffOrthogonal_iff_exists_dualitySet]
    simp only [mem_dualitySet_iff_eq_dualityMap, exists_eq_left]
    exact hker q.rep
  · intro hN z
    by_cases hz : z = 0
    · subst hz; simp
    · have hmem := Set.ext_iff.mp hN (Projectivization.mk 𝕜 z hz)
      rw [Digraph.mem_outNeighborSet_iff, Digraph.mem_outNeighborSet_iff,
        diOrthograph_adj_mk, diOrthograph_adj_mk, isBirkhoffOrthogonal_iff_exists_dualitySet,
        isBirkhoffOrthogonal_iff_exists_dualitySet] at hmem
      simp only [mem_dualitySet_iff_eq_dualityMap, exists_eq_left] at hmem
      exact hmem

/-- Dual projective line map `S` for normed spaces `X` and `Y` over `𝕜 ∈ {ℝ, ℂ}` with `X`
reflexive and `Y` smooth: any di-orthograph isomorphism
`T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)` induces
`ℙ 𝕜 (StrongDual 𝕜 X) → ℙ 𝕜 (StrongDual 𝕜 Y)` sending `[f]` (where `f` attains its norm at a
unit vector `x`) to `[dualityMap 𝕜 (T [x]).rep]`. -/
noncomputable def dualLineMapOfReflexive {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [IsSmoothNorm Y]
    (hX_refl : Function.Surjective (inclusionInDoubleDual 𝕜 X))
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)) :
    ℙ 𝕜 (StrongDual 𝕜 X) → ℙ 𝕜 (StrongDual 𝕜 Y) := fun p ↦
  let x : X := Classical.choose
    (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p.rep_ne_zero)
  have hx : x ≠ 0 := norm_ne_zero_iff.mp <|
    (Classical.choose_spec
      (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p.rep_ne_zero)).1 ▸ one_ne_zero
  let y : Y := (T (Projectivization.mk 𝕜 x hx)).rep
  Projectivization.mk 𝕜 (dualityMap 𝕜 y) (dualityMap_ne_zero (T _).rep_ne_zero)

private lemma norm_attaining_smul_dualityMap {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X] {f : StrongDual 𝕜 X} (hf : f ≠ 0) {x : X} (hx_norm : ‖x‖ = 1)
    (hfx : f x = ‖f‖) :
    f = (‖f‖ : 𝕜) • dualityMap 𝕜 x := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hmem : ((‖f‖⁻¹ : ℝ) : 𝕜) • f ∈ TauCeti.dualitySet 𝕜 x := by
    rw [TauCeti.mem_dualitySet_iff, hx_norm]
    refine ⟨?_, ?_⟩
    · simp only [smul_apply, smul_eq_mul, hfx, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ hf_pos.ne', RCLike.ofReal_one, one_pow]
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hf_pos.le),
        inv_mul_cancel₀ hf_pos.ne']
  have heq := (eq_dualityMap_of_mem_dualitySet hmem).symm
  have hscale := congrArg (fun g : StrongDual 𝕜 X ↦ (‖f‖ : 𝕜) • g) heq
  rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hf_pos.ne', RCLike.ofReal_one,
    one_smul] at hscale
  exact hscale.symm

private lemma dualLineMapOfReflexive_spec {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [IsSmoothNorm Y]
    (hX_refl : Function.Surjective (inclusionInDoubleDual 𝕜 X))
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y))
    (p : ℙ 𝕜 (StrongDual 𝕜 X)) {x : X} (hx : x ≠ 0) {c : 𝕜}
    (hc : c • dualityMap 𝕜 x = p.rep) :
    dualLineMapOfReflexive hX_refl T p =
      Projectivization.mk 𝕜 (dualityMap 𝕜 (T (Projectivization.mk 𝕜 x hx)).rep)
        (dualityMap_ne_zero (T _).rep_ne_zero) := by
  let x₀ : X :=
    Classical.choose (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p.rep_ne_zero)
  have hx₀_spec :=
    Classical.choose_spec (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p.rep_ne_zero)
  have hx₀ : x₀ ≠ 0 := norm_ne_zero_iff.mp (hx₀_spec.1 ▸ one_ne_zero)
  have hp_eq : p.rep = (‖p.rep‖ : 𝕜) • dualityMap 𝕜 x₀ :=
    norm_attaining_smul_dualityMap p.rep_ne_zero hx₀_spec.1 hx₀_spec.2
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact p.rep_ne_zero (by ext z; simp [← hc])
  have hnorm_ne : (‖p.rep‖ : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr p.rep_ne_zero).ne'
  have hkerX : ∀ z : X, dualityMap 𝕜 x₀ z = 0 ↔ dualityMap 𝕜 x z = 0 := fun z ↦ by
    have heq := congrArg (fun g : StrongDual 𝕜 X ↦ g z) (hp_eq.symm.trans hc.symm)
    simp only [smul_apply, smul_eq_mul] at heq
    constructor
    · intro h0
      rw [h0, mul_zero, eq_comm, mul_eq_zero] at heq
      exact heq.resolve_left hc_ne
    · intro h0
      rw [h0, mul_zero, mul_eq_zero] at heq
      exact heq.resolve_left hnorm_ne
  have hN_X : (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 x₀ hx₀) =
      (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 x hx) :=
    (dualityMap_ker_eq_iff_outNeighborSet_eq hx₀ hx).mp hkerX
  have hN_Y : (diOrthograph 𝕜 Y).outNeighborSet (T (Projectivization.mk 𝕜 x₀ hx₀)) =
      (diOrthograph 𝕜 Y).outNeighborSet (T (Projectivization.mk 𝕜 x hx)) := by
    ext q
    simp only [Digraph.mem_outNeighborSet_iff]
    rw [← T.apply_symm_apply q, T.map_rel_iff, T.map_rel_iff]
    exact Set.ext_iff.mp hN_X (T.symm q)
  have hN_Y' :
      (diOrthograph 𝕜 Y).outNeighborSet
          (Projectivization.mk 𝕜 (T (Projectivization.mk 𝕜 x₀ hx₀)).rep (T _).rep_ne_zero) =
        (diOrthograph 𝕜 Y).outNeighborSet
          (Projectivization.mk 𝕜 (T (Projectivization.mk 𝕜 x hx)).rep (T _).rep_ne_zero) := by
    simpa only [Projectivization.mk_rep] using hN_Y
  have hkerY := (dualityMap_ker_eq_iff_outNeighborSet_eq (T _).rep_ne_zero (T _).rep_ne_zero).mpr
    hN_Y'
  obtain ⟨μ, _, hEq⟩ := exists_smul_eq_of_ker_eq_strongDual
    (dualityMap_ne_zero (T (Projectivization.mk 𝕜 x hx)).rep_ne_zero)
    (fun w ↦ (hkerY w).symm)
  change Projectivization.mk 𝕜 (dualityMap 𝕜 (T (Projectivization.mk 𝕜 x₀ hx₀)).rep) _ = _
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨μ, hEq.symm⟩

/-- Evaluation formula for `dualLineMapOfReflexive` at `[dualityMap 𝕜 x]`. -/
theorem dualLineMapOfReflexive_mk_dualityMap {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [IsSmoothNorm Y]
    (hX_refl : Function.Surjective (inclusionInDoubleDual 𝕜 X))
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y))
    {x : X} (hx : x ≠ 0) :
    dualLineMapOfReflexive hX_refl T
        (Projectivization.mk 𝕜 (dualityMap 𝕜 x) (dualityMap_ne_zero hx)) =
      Projectivization.mk 𝕜 (dualityMap 𝕜 (T (Projectivization.mk 𝕜 x hx)).rep)
        (dualityMap_ne_zero (T _).rep_ne_zero) := by
  let p := Projectivization.mk 𝕜 (dualityMap 𝕜 x) (dualityMap_ne_zero hx)
  obtain ⟨c, hc⟩ :=
    Projectivization.exists_smul_eq_mk_rep 𝕜 (dualityMap 𝕜 x) (dualityMap_ne_zero hx)
  exact dualLineMapOfReflexive_spec hX_refl T p hx
    (by simpa only [Units.smul_def] using hc)

/-- Injectivity of the dual projective line map `dualLineMapOfReflexive`. -/
theorem dualLineMapOfReflexive_injective {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [IsSmoothNorm Y]
    (hX_refl : Function.Surjective (inclusionInDoubleDual 𝕜 X))
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)) :
    Function.Injective (dualLineMapOfReflexive hX_refl T) := by
  intro p₁ p₂ hSp
  let x₁ : X :=
    Classical.choose (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p₁.rep_ne_zero)
  have hx₁_spec :=
    Classical.choose_spec (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p₁.rep_ne_zero)
  have hx₁ : x₁ ≠ 0 := norm_ne_zero_iff.mp (hx₁_spec.1 ▸ one_ne_zero)
  let x₂ : X :=
    Classical.choose (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p₂.rep_ne_zero)
  have hx₂_spec :=
    Classical.choose_spec (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p₂.rep_ne_zero)
  have hx₂ : x₂ ≠ 0 := norm_ne_zero_iff.mp (hx₂_spec.1 ▸ one_ne_zero)
  have hp₁ := norm_attaining_smul_dualityMap p₁.rep_ne_zero hx₁_spec.1 hx₁_spec.2
  have hp₂ := norm_attaining_smul_dualityMap p₂.rep_ne_zero hx₂_spec.1 hx₂_spec.2
  rw [dualLineMapOfReflexive_spec hX_refl T p₁ hx₁ hp₁.symm,
    dualLineMapOfReflexive_spec hX_refl T p₂ hx₂ hp₂.symm] at hSp
  obtain ⟨μ, hμ⟩ := (Projectivization.mk_eq_mk_iff' 𝕜 _ _ _ _).mp hSp
  have hkerY :
      ∀ w : Y, dualityMap 𝕜 (T (Projectivization.mk 𝕜 x₁ hx₁)).rep w = 0 ↔
        dualityMap 𝕜 (T (Projectivization.mk 𝕜 x₂ hx₂)).rep w = 0 := fun w ↦ by
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact dualityMap_ne_zero (𝕜 := 𝕜) (T (Projectivization.mk 𝕜 x₁ hx₁)).rep_ne_zero
        (by ext y; simp [← hμ])
    have hw := congrArg (fun g : StrongDual 𝕜 Y ↦ g w) hμ
    simp only [smul_apply, smul_eq_mul] at hw
    constructor
    · intro h0
      rw [← hw, mul_eq_zero] at h0
      exact h0.resolve_left hμ0
    · intro h0
      rw [← hw, h0, mul_zero]
  have hNY := (dualityMap_ker_eq_iff_outNeighborSet_eq (T _).rep_ne_zero (T _).rep_ne_zero).mp
    hkerY
  simp only [Projectivization.mk_rep] at hNY
  have hNX : (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 x₁ hx₁) =
      (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 x₂ hx₂) := by
    ext q
    simp only [Digraph.mem_outNeighborSet_iff]
    rw [← (T.map_rel_iff (a := Projectivization.mk 𝕜 x₁ hx₁) (b := q)),
      ← (T.map_rel_iff (a := Projectivization.mk 𝕜 x₂ hx₂) (b := q))]
    exact Set.ext_iff.mp hNY (T q)
  have hkerX := (dualityMap_ker_eq_iff_outNeighborSet_eq hx₁ hx₂).mpr hNX
  have hker_p : ∀ z : X, p₁.rep z = 0 ↔ p₂.rep z = 0 := fun z ↦ by
    have h1 : p₁.rep z = 0 ↔ dualityMap 𝕜 x₁ z = 0 := by
      rw [hp₁, smul_apply, smul_eq_mul, mul_eq_zero]
      exact or_iff_right (RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr p₁.rep_ne_zero).ne')
    have h2 : p₂.rep z = 0 ↔ dualityMap 𝕜 x₂ z = 0 := by
      rw [hp₂, smul_apply, smul_eq_mul, mul_eq_zero]
      exact or_iff_right (RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr p₂.rep_ne_zero).ne')
    exact h1.trans ((hkerX z).trans h2.symm)
  obtain ⟨ν, _, hEq⟩ := exists_smul_eq_of_ker_eq_strongDual p₂.rep_ne_zero
    (fun z ↦ (hker_p z).symm)
  rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨ν, hEq.symm⟩

/-- Incidence preservation for `dualLineMapOfReflexive`: for nonzero representatives
`f ∈ p.submodule`, `z ∈ q.submodule`, `g ∈ (dualLineMapOfReflexive hX_refl T p).submodule`, and
`y ∈ (T q).submodule`, `f z = 0 ↔ g y = 0`. -/
theorem dualLineMapOfReflexive_apply_eq_zero_iff {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [IsSmoothNorm Y]
    (hX_refl : Function.Surjective (inclusionInDoubleDual 𝕜 X))
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y))
    (p : ℙ 𝕜 (StrongDual 𝕜 X)) (q : ℙ 𝕜 X)
    {f : StrongDual 𝕜 X} (hfp : f ∈ p.submodule) (hf0 : f ≠ 0)
    {z : X} (hzq : z ∈ q.submodule) (hz0 : z ≠ 0)
    {g : StrongDual 𝕜 Y} (hgSp : g ∈ (dualLineMapOfReflexive hX_refl T p).submodule)
    (hg0 : g ≠ 0)
    {y : Y} (hyTq : y ∈ (T q).submodule) (hy0 : y ≠ 0) :
    f z = 0 ↔ g y = 0 := by
  let x : X :=
    Classical.choose (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p.rep_ne_zero)
  have hx_spec :=
    Classical.choose_spec (exists_norm_eq_one_apply_eq_opNorm_of_surjective hX_refl p.rep_ne_zero)
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hx_spec.1 ▸ one_ne_zero)
  have hp_eq : p.rep = (‖p.rep‖ : 𝕜) • dualityMap 𝕜 x :=
    norm_attaining_smul_dualityMap p.rep_ne_zero hx_spec.1 hx_spec.2
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hfp hzq hgSp hyTq
  obtain ⟨af, rfl⟩ := hfp
  obtain ⟨az, rfl⟩ := hzq
  obtain ⟨ag, rfl⟩ := hgSp
  obtain ⟨ay, rfl⟩ := hyTq
  have haf : af ≠ 0 := fun h0 ↦ hf0 (by simp [h0])
  have haz : az ≠ 0 := fun h0 ↦ hz0 (by simp [h0])
  have hag : ag ≠ 0 := fun h0 ↦ hg0 (by simp [h0])
  have hay : ay ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
  have h1 : (af • p.rep) (az • q.rep) = 0 ↔ dualityMap 𝕜 x q.rep = 0 := by
    rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hp_eq,
      smul_apply, smul_eq_mul, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    have hn : (‖p.rep‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr p.rep_ne_zero).ne'
    simp [haf, haz, hn]
  have hSp_eq : (dualLineMapOfReflexive hX_refl T p).rep =
      ((Projectivization.mk 𝕜 (dualityMap 𝕜 (T (Projectivization.mk 𝕜 x hx)).rep)
        (dualityMap_ne_zero (T _).rep_ne_zero))).rep := rfl
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜
    (dualityMap 𝕜 (T (Projectivization.mk 𝕜 x hx)).rep) (dualityMap_ne_zero (T _).rep_ne_zero)
  have h2 : (ag • (dualLineMapOfReflexive hX_refl T p).rep) (ay • (T q).rep) = 0 ↔
      dualityMap 𝕜 (T (Projectivization.mk 𝕜 x hx)).rep (T q).rep = 0 := by
    rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hSp_eq, ← hu,
      Units.smul_def, smul_apply, smul_eq_mul, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    simp [hag, hay, u.ne_zero]
  rw [h1, h2]
  have hadjX : dualityMap 𝕜 x q.rep = 0 ↔
      (diOrthograph 𝕜 X).Adj (Projectivization.mk 𝕜 x hx) q := by
    rw [← q.mk_rep, diOrthograph_adj_mk, Projectivization.mk_rep,
      isBirkhoffOrthogonal_iff_exists_dualitySet]
    simp only [mem_dualitySet_iff_eq_dualityMap, exists_eq_left]
  have hadjY : dualityMap 𝕜 (T (Projectivization.mk 𝕜 x hx)).rep (T q).rep = 0 ↔
      (diOrthograph 𝕜 Y).Adj (T (Projectivization.mk 𝕜 x hx)) (T q) := by
    rw [diOrthograph_adj, isBirkhoffOrthogonal_iff_exists_dualitySet]
    simp only [mem_dualitySet_iff_eq_dualityMap, exists_eq_left]
  exact hadjX.trans (T.map_rel_iff.symm.trans hadjY.symm)

/-- For smooth reflexive normed spaces `X` and `Y` over `𝕜 ∈ {ℝ, ℂ}`, the dual projective line
map `dualLineMapOfReflexive hX_refl T` induced by a di-orthograph isomorphism `T` is
surjective. -/
theorem dualLineMapOfReflexive_surjective_of_reflexive {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [IsSmoothNorm Y]
    (hX_refl : Function.Surjective (inclusionInDoubleDual 𝕜 X))
    (hY_refl : Function.Surjective (inclusionInDoubleDual 𝕜 Y))
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)) :
    Function.Surjective (dualLineMapOfReflexive hX_refl T) := by
  intro p'
  obtain ⟨y, hy_norm, hy_eval⟩ :=
    exists_norm_eq_one_apply_eq_opNorm_of_surjective hY_refl p'.rep_ne_zero
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (hy_norm ▸ one_ne_zero)
  let x : X := (T.symm (Projectivization.mk 𝕜 y hy)).rep
  have hx : x ≠ 0 := (T.symm _).rep_ne_zero
  refine ⟨Projectivization.mk 𝕜 (dualityMap 𝕜 x) (dualityMap_ne_zero hx), ?_⟩
  rw [dualLineMapOfReflexive_mk_dualityMap hX_refl T hx]
  have hTx : T (Projectivization.mk 𝕜 x hx) = Projectivization.mk 𝕜 y hy := by
    change T (Projectivization.mk 𝕜 (T.symm (Projectivization.mk 𝕜 y hy)).rep _) = _
    rw [Projectivization.mk_rep, T.apply_symm_apply]
  have hp' := norm_attaining_smul_dualityMap p'.rep_ne_zero hy_norm hy_eval
  have hkerY : ∀ w : Y, dualityMap 𝕜 (T (Projectivization.mk 𝕜 x hx)).rep w = 0 ↔
      p'.rep w = 0 := fun w ↦ by
    have hrep_eq : (T (Projectivization.mk 𝕜 x hx)).rep =
        (Projectivization.mk 𝕜 y hy).rep := by rw [hTx]
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 y hy
    rw [hrep_eq, ← hu, Units.smul_def, dualityMap_smul, hp']
    simp only [smul_apply, smul_eq_mul, mul_eq_zero]
    have hnorm : (‖p'.rep‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr p'.rep_ne_zero).ne'
    simp [hnorm]
  obtain ⟨μ, _, hEq⟩ := exists_smul_eq_of_ker_eq_strongDual p'.rep_ne_zero
    (fun w ↦ (hkerY w).symm)
  rw [← p'.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨μ, hEq.symm⟩

end DualLineMap

/-! ### Collineation and isomorphism rigidity -/

section IsomorphismTheorem

private lemma isCollineation_fwd_of_complete_smooth {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] [IsSmoothNorm Y]
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y))
    {p q r : ℙ 𝕜 X} (hr : r ∈ Projectivization.joinLine p q) :
    T r ∈ Projectivization.joinLine (T p) (T q) := by
  by_contra hnot
  let M : Submodule 𝕜 Y := (T p).submodule ⊔ (T q).submodule
  have : FiniteDimensional 𝕜 (T p).submodule := by
    rw [Projectivization.submodule_eq]
    exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton _)
  have : FiniteDimensional 𝕜 (T q).submodule := by
    rw [Projectivization.submodule_eq]
    exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton _)
  have : FiniteDimensional 𝕜 M := inferInstance
  have hTr_notMem : (T r).rep ∉ M := fun hmem ↦ hnot <| by
    rw [← (T r).mk_rep, ← Projectivization.Subspace.mem_submodule_iff _ (T r).rep_ne_zero,
      Projectivization.submodule_joinLine]
    exact hmem
  obtain ⟨g, y₀, hg_norm, hy₀_norm, hgy₀, hgM, hgTr⟩ :=
    exists_norm_attaining_annihilator_of_finiteDimensional hTr_notMem
  have hy₀_ne : y₀ ≠ 0 := norm_ne_zero_iff.mp (hy₀_norm ▸ one_ne_zero)
  have hg_dual : g ∈ TauCeti.dualitySet 𝕜 y₀ := by
    rw [TauCeti.mem_dualitySet_iff, hy₀_norm, hg_norm, hgy₀]
    exact ⟨by simp, rfl⟩
  let y₀Line : ℙ 𝕜 Y := Projectivization.mk 𝕜 y₀ hy₀_ne
  have hadj_Tp : (diOrthograph 𝕜 Y).Adj y₀Line (T p) := by
    rw [← (T p).mk_rep, diOrthograph_adj_mk, isBirkhoffOrthogonal_iff_exists_dualitySet]
    exact ⟨g, hg_dual, hgM (T p).rep (Submodule.mem_sup_left
      (by rw [Projectivization.submodule_eq]; exact Submodule.subset_span rfl))⟩
  have hadj_Tq : (diOrthograph 𝕜 Y).Adj y₀Line (T q) := by
    rw [← (T q).mk_rep, diOrthograph_adj_mk, isBirkhoffOrthogonal_iff_exists_dualitySet]
    exact ⟨g, hg_dual, hgM (T q).rep (Submodule.mem_sup_right
      (by rw [Projectivization.submodule_eq]; exact Submodule.subset_span rfl))⟩
  have hnadj_Tr : ¬ (diOrthograph 𝕜 Y).Adj y₀Line (T r) := by
    rw [← (T r).mk_rep, diOrthograph_adj_mk, isBirkhoffOrthogonal_iff_exists_dualitySet]
    rintro ⟨g', hg', hg'Tr⟩
    have hgg' : g' = g := (eq_dualityMap_of_mem_dualitySet hg').trans
      (eq_dualityMap_of_mem_dualitySet hg_dual).symm
    exact hgTr (hgg' ▸ hg'Tr)
  let w : ℙ 𝕜 X := T.symm y₀Line
  have hadj_p : (diOrthograph 𝕜 X).Adj w p :=
    (T.map_rel_iff (a := w) (b := p)).mp (by simpa [w] using hadj_Tp)
  have hadj_q : (diOrthograph 𝕜 X).Adj w q :=
    (T.map_rel_iff (a := w) (b := q)).mp (by simpa [w] using hadj_Tq)
  have hnadj_r : ¬ (diOrthograph 𝕜 X).Adj w r := fun h ↦
    hnadj_Tr (by simpa [w] using (T.map_rel_iff (a := w) (b := r)).mpr h)
  have hr_mem : r.rep ∈ p.submodule ⊔ q.submodule := by
    rw [← Projectivization.submodule_joinLine,
      Projectivization.Subspace.mem_submodule_iff _ r.rep_ne_zero]
    simpa only [Projectivization.mk_rep] using hr
  obtain ⟨vp, hvp, vq, hvq, hsum⟩ := Submodule.mem_sup.mp hr_mem
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hvp hvq
  obtain ⟨ap, rfl⟩ := hvp
  obtain ⟨aq, rfl⟩ := hvq
  rw [diOrthograph_adj] at hadj_p hadj_q hnadj_r
  have hadd : IsBirkhoffOrthogonal 𝕜 w.rep (ap • p.rep + aq • q.rep) :=
    (hadj_p.smul_right ap).add_right (hadj_q.smul_right aq)
  exact hnadj_r (hsum ▸ hadd)

/-- Every di-orthograph isomorphism `T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)` between
smooth Banach spaces over `𝕜 ∈ {ℝ, ℂ}` is a projective collineation (`IsCollineation T.toEquiv`),
without assuming reflexivity of `X` or `Y`. -/
theorem diOrthographIso_isCollineation {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X] [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] [IsSmoothNorm Y]
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)) :
    Projectivization.IsCollineation T.toEquiv := fun p q r ↦
  ⟨isCollineation_fwd_of_complete_smooth T, fun hr ↦ by
    have hback := isCollineation_fwd_of_complete_smooth T.symm hr
    simpa [T.symm_apply_apply] using hback⟩

private lemma diOrthograph_iso_semilinear_of_isSmoothNorm {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X] [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] [IsSmoothNorm Y]
    (hX : 3 ≤ Module.rank 𝕜 X)
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)) :
    ∃ (σ₀ : 𝕜 ≃+* 𝕜) (U : X ≃ₛₗ[σ₀.toRingHom] Y),
      (σ₀.toRingHom = RingHom.id 𝕜 ∨ σ₀.toRingHom = starRingEnd 𝕜) ∧
      (∀ x : X, ‖U x‖ = ‖x‖) ∧
      ∀ (x : X) (hx : x ≠ 0) (hUx : U x ≠ 0),
        T (Projectivization.mk 𝕜 x hx) = Projectivization.mk 𝕜 (U x) hUx := by
  have hcol : Projectivization.IsCollineation T.toEquiv := diOrthographIso_isCollineation T
  obtain ⟨σ₀, V, hTV⟩ := hcol.exists_semilinearEquiv hX
  have hV_orth : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y →
      IsBirkhoffOrthogonal 𝕜 (V x) (V y) := by
    intro x y hxy
    by_cases hx : x = 0
    · subst hx
      rw [map_zero]
      exact isBirkhoffOrthogonal_zero_left (V y)
    · by_cases hy : y = 0
      · subst hy
        rw [map_zero]
        exact isBirkhoffOrthogonal_zero_right (V x)
      · have hVx : V x ≠ 0 := fun h0 ↦ hx (V.injective (h0.trans (map_zero V).symm))
        have hVy : V y ≠ 0 := fun h0 ↦ hy (V.injective (h0.trans (map_zero V).symm))
        have hadjX : (diOrthograph 𝕜 X).Adj
            (Projectivization.mk 𝕜 x hx) (Projectivization.mk 𝕜 y hy) :=
          (diOrthograph_adj_mk hx hy).mpr hxy
        have hadjY := (T.map_rel_iff (a := Projectivization.mk 𝕜 x hx)
          (b := Projectivization.mk 𝕜 y hy)).mpr hadjX
        have hTVx : T (Projectivization.mk 𝕜 x hx) = Projectivization.mk 𝕜 (V x) hVx := by
          change T.toEquiv _ = _
          rw [hTV, Projectivization.semilinearMapEquiv_mk]
        have hTVy : T (Projectivization.mk 𝕜 y hy) = Projectivization.mk 𝕜 (V y) hVy := by
          change T.toEquiv _ = _
          rw [hTV, Projectivization.semilinearMapEquiv_mk]
        rw [hTVx, hTVy, diOrthograph_adj_mk] at hadjY
        exact hadjY
  have hV_ne : (V : X →ₛₗ[σ₀.toRingHom] Y) ≠ 0 := by
    obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hX
    intro h0
    have hv0 : V (v 0) = 0 := DFunLike.congr_fun h0 (v 0)
    exact hv.ne_zero 0 (V.injective (hv0.trans (map_zero V).symm))
  have hX2 : 2 ≤ Module.rank 𝕜 X := by
    calc (2 : Cardinal) ≤ 3 := by norm_num
      _ ≤ Module.rank 𝕜 X := hX
  have hσ := ringHom_eq_id_or_conj_of_preserves_birkhoffOrthogonal hX2
    (V : X →ₛₗ[σ₀.toRingHom] Y) hV_ne hV_orth
  obtain ⟨μ, hμ, hnorm⟩ := exists_smul_norm_map_eq_of_preserves_birkhoffOrthogonal hσ hV_ne hV_orth
  let Vₗ : X →ₛₗ[σ₀.toRingHom] Y := V.toLinearMap
  let Uₗ : X →ₛₗ[σ₀.toRingHom] Y := μ • Vₗ
  let U : X ≃ₛₗ[σ₀.toRingHom] Y :=
    { toFun := Uₗ
      map_add' := Uₗ.map_add
      map_smul' := Uₗ.map_smulₛₗ
      invFun := fun y ↦ V.symm (μ⁻¹ • y)
      left_inv := fun x ↦ by
        change V.symm (μ⁻¹ • (μ • V x)) = x
        rw [smul_smul, inv_mul_cancel₀ hμ, one_smul, V.symm_apply_apply]
      right_inv := fun y ↦ by
        change μ • V (V.symm (μ⁻¹ • y)) = y
        rw [V.apply_symm_apply, smul_smul, mul_inv_cancel₀ hμ, one_smul] }
  refine ⟨σ₀, U, hσ, hnorm, fun x hx hUx ↦ ?_⟩
  have hVx : V x ≠ 0 := fun h0 ↦ hx (V.injective (h0.trans (map_zero V).symm))
  have hTVx : T (Projectivization.mk 𝕜 x hx) = Projectivization.mk 𝕜 (V x) hVx := by
    change T.toEquiv _ = _
    rw [hTV, Projectivization.semilinearMapEquiv_mk]
  rw [hTVx, Projectivization.mk_eq_mk_iff']
  refine ⟨μ⁻¹, ?_⟩
  change μ⁻¹ • (μ • V x) = V x
  rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]

universe u v

/-- If `X` and `Y` are smooth Banach spaces over `𝕜 ∈ {ℝ, ℂ}` with `3 ≤ Module.rank 𝕜 X` and
`T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)` is a di-orthograph isomorphism, then
`Module.rank 𝕜 Y = Module.rank 𝕜 X` and there exist `σ = RingHom.id 𝕜` or `σ = starRingEnd 𝕜`
and a surjective `σ`-semilinear (hence linear or conjugate-linear) isometry `U : X →ₛₗ[σ] Y`
inducing `T` on projective lines. -/
theorem diOrthograph_iso_of_isSmoothNorm {𝕜 : Type u} {X Y : Type v} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X] [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] [IsSmoothNorm Y]
    (hX : 3 ≤ Module.rank 𝕜 X)
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)) :
    Module.rank 𝕜 Y = Module.rank 𝕜 X ∧
      ∃ (σ : 𝕜 →+* 𝕜) (U : X →ₛₗ[σ] Y),
        (σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) ∧
        Function.Surjective U ∧ (∀ x : X, ‖U x‖ = ‖x‖) ∧
        ∀ (x : X) (hx : x ≠ 0) (hUx : U x ≠ 0),
          T (Projectivization.mk 𝕜 x hx) = Projectivization.mk 𝕜 (U x) hUx := by
  obtain ⟨σ₀, U, hσ, hU_norm, hTU⟩ := diOrthograph_iso_semilinear_of_isSmoothNorm hX T
  have hrank : Module.rank 𝕜 Y = Module.rank 𝕜 X := by
    have hlift := @lift_rank_eq_of_equiv_equiv 𝕜 𝕜 X Y _ _ _ _ _ _
      σ₀.toRingHom U.toAddEquiv σ₀.bijective fun r m ↦ U.map_smulₛₗ r m
    simp only [Cardinal.lift_id] at hlift
    exact hlift.symm
  exact ⟨hrank, σ₀.toRingHom, U.toLinearMap, hσ, U.surjective, hU_norm, hTU⟩

/-- If `X` is finite-dimensional and smooth over `𝕜 ∈ {ℝ, ℂ}` with `3 ≤ Module.finrank 𝕜 X`,
then any di-orthograph isomorphism `T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)` forces `Y`
to be finite-dimensional and smooth of the same dimension
(`Module.finrank 𝕜 Y = Module.finrank 𝕜 X`) without assuming smoothness of `Y` in advance, and
`T` is induced by a surjective linear or conjugate-linear isometry `U`. -/
theorem diOrthograph_iso_of_finiteDimensional_isSmoothNorm {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [FiniteDimensional 𝕜 X] [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (hX : 3 ≤ Module.finrank 𝕜 X)
    (T : (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)) :
    FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = Module.finrank 𝕜 X ∧
      ∃ (σ : 𝕜 →+* 𝕜) (U : X →ₛₗ[σ] Y),
        (σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) ∧
        Function.Surjective U ∧ (∀ x : X, ‖U x‖ = ‖x‖) ∧
        ∀ (x : X) (hx : x ≠ 0) (hUx : U x ≠ 0),
          T (Projectivization.mk 𝕜 x hx) = Projectivization.mk 𝕜 (U x) hUx := by
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by decide) hX)
  have : Nontrivial Y := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact ⟨⟨(T (Projectivization.mk 𝕜 x hx)).rep, 0,
      (T (Projectivization.mk 𝕜 x hx)).rep_ne_zero⟩⟩
  have : FiniteDimensional 𝕜 Y := (finiteDimensional_iff_of_diOrthograph_iso T).mp ‹_›
  have : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X
  have : CompleteSpace Y := FiniteDimensional.completeSpace 𝕜 Y
  have : IsSmoothNorm Y := (isSmoothNorm_iff_of_diOrthograph_iso (by omega) T).mp ‹_›
  have hfin : Module.finrank 𝕜 Y = Module.finrank 𝕜 X := (finrank_eq_of_diOrthograph_iso T).symm
  have hrank : 3 ≤ Module.rank 𝕜 X := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hX
  obtain ⟨σ₀, U, hσ, hU_norm, hTU⟩ := diOrthograph_iso_semilinear_of_isSmoothNorm hrank T
  exact ⟨‹_›, hfin, σ₀.toRingHom, U.toLinearMap, hσ, U.surjective, hU_norm, hTU⟩

end IsomorphismTheorem

/-! ### Joint intended-domain non-vacuity witnesses -/

section Witnesses

/-- Fact instance `1 ≤ (3 : ℝ≥0∞)` used in the finite-dimensional `PiLp 3` witness. -/
scoped instance instFactOneLeThreeENNReal : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- The finite-dimensional smooth space `PiLp 3 (fun _ : Fin 3 ↦ ℝ)` admits no compatible inner
product space structure (violating the parallelogram law). -/
theorem not_innerProductSpace_piLp_three_fin_three_real :
    IsEmpty (InnerProductSpace ℝ (PiLp 3 (fun _ : Fin 3 ↦ ℝ))) := by
  refine ⟨fun inst ↦ ?_⟩
  let x : PiLp 3 (fun _ : Fin 3 ↦ ℝ) := PiLp.single 3 (0 : Fin 3) (1 : ℝ)
  let y : PiLp 3 (fun _ : Fin 3 ↦ ℝ) := PiLp.single 3 (1 : Fin 3) (1 : ℝ)
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y]
  have hxy_norm : ‖x + y‖ = (2 : ℝ) ^ (1 / (3 : ℝ)) := by
    rw [PiLp.norm_eq_sum (p := (3 : ℝ≥0∞)) (by norm_num)]
    have hsum : (∑ i : Fin 3, ‖(x + y) i‖ ^ ((3 : ℝ≥0∞).toReal)) = 2 := by
      rw [Fin.sum_univ_three]
      simp [x, y]
      norm_num
    rw [hsum]
    norm_num
  have hxy_sub_norm : ‖x - y‖ = (2 : ℝ) ^ (1 / (3 : ℝ)) := by
    rw [PiLp.norm_eq_sum (p := (3 : ℝ≥0∞)) (by norm_num)]
    have hsum : (∑ i : Fin 3, ‖(x - y) i‖ ^ ((3 : ℝ≥0∞).toReal)) = 2 := by
      rw [Fin.sum_univ_three]
      simp [x, y]
      norm_num
    rw [hsum]
    norm_num
  have hpara := @parallelogram_law_with_norm ℝ _ _ _ inst x y
  rw [hx, hy, hxy_norm, hxy_sub_norm] at hpara
  have hpow : ((2 : ℝ) ^ (1 / (3 : ℝ))) ^ 2 = 2 := by linarith
  have hcube1 : (((2 : ℝ) ^ (1 / (3 : ℝ))) ^ 2) ^ 3 = 8 := by rw [hpow]; norm_num
  have hcube2 : (((2 : ℝ) ^ (1 / (3 : ℝ))) ^ 2) ^ 3 = 4 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / (3 : ℝ))) 3,
      ← Real.rpow_mul (by positivity), show (1 / (3 : ℝ)) * ((3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
    norm_num
  linarith

/-- Finite-dimensional non-inner-product witness: `PiLp 3 (fun _ : Fin 3 ↦ ℝ)` is a
reflexive smooth real Banach space of dimension `3` (with no inner product structure) admitting a
nontrivial coordinate-swap di-orthograph automorphism satisfying the isomorphism rigidity
hypotheses and conclusions. -/
theorem piLp_three_fin_three_witness :
    let X := PiLp 3 (fun _ : Fin 3 ↦ ℝ)
    IsSmoothNorm X ∧ CompleteSpace X ∧
      Function.Surjective (inclusionInDoubleDual ℝ X) ∧
      3 ≤ Module.rank ℝ X ∧ IsEmpty (InnerProductSpace ℝ X) ∧
      ∃ T : (diOrthograph ℝ X).Iso (diOrthograph ℝ X),
        T ≠ RelIso.refl _ ∧
        Module.rank ℝ X = Module.rank ℝ X ∧
        ∃ (σ : ℝ →+* ℝ) (U : X →ₛₗ[σ] X),
          (σ = RingHom.id ℝ ∨ σ = starRingEnd ℝ) ∧
          Function.Surjective U ∧ (∀ x : X, ‖U x‖ = ‖x‖) ∧
          ∀ (x : X) (hx : x ≠ 0) (hUx : U x ≠ 0),
            T (Projectivization.mk ℝ x hx) = Projectivization.mk ℝ (U x) hUx := by
  intro X
  have : IsSmoothNorm X := PiLp.isSmoothNorm (ι := Fin 3) (p := 3) (by norm_num)
  have hfin : Module.finrank ℝ X = 3 := by
    rw [(WithLp.linearEquiv (3 : ℝ≥0∞) ℝ (Fin 3 → ℝ)).finrank_eq, Module.finrank_fin_fun]
  have hrank : 3 ≤ Module.rank ℝ X := by
    rw [← Module.finrank_eq_rank, hfin]
    exact le_rfl
  let e : X ≃ₗᵢ[ℝ] X := LinearIsometryEquiv.piLpCongrLeft 3 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)
  let T : (diOrthograph ℝ X).Iso (diOrthograph ℝ X) := diOrthograph.isoOfLinearIsometryEquiv e
  have hT_ne : T ≠ RelIso.refl _ := by
    intro hEq
    let v₀ : X := PiLp.single 3 (0 : Fin 3) (1 : ℝ)
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h := congrArg (fun f : X ↦ f 0) h0
      simp [v₀] at h
    have hpt := congrArg (fun φ : (diOrthograph ℝ X).Iso (diOrthograph ℝ X) ↦
      φ (Projectivization.mk ℝ v₀ hv₀)) hEq
    change T (Projectivization.mk ℝ v₀ hv₀) = Projectivization.mk ℝ v₀ hv₀ at hpt
    rw [diOrthograph.isoOfLinearIsometryEquiv_apply, Projectivization.mapEquiv_mk] at hpt
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp hpt
    have hev₀ : e v₀ = PiLp.single 3 (1 : Fin 3) (1 : ℝ) := by
      dsimp [e, v₀]
      rw [LinearIsometryEquiv.piLpCongrLeft_single]
      simp
    have h1 := congrArg (fun f : X ↦ f 1) hc
    change c • (v₀ : X) 1 = (e v₀) 1 at h1
    rw [hev₀] at h1
    simp [v₀] at h1
  refine ⟨‹_›, inferInstance, TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional,
    hrank, not_innerProductSpace_piLp_three_fin_three_real, T, hT_ne,
    diOrthograph_iso_of_isSmoothNorm hrank T⟩

private noncomputable def lpTwoComplexSwap :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let sw : ℕ ≃ ℕ := Equiv.swap 0 1
  let hsw : Set.univ.InjOn sw := sw.injective.injOn
  let mapFun : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 := fun f ↦
    ⟨f ∘ sw, (Set.indicator_univ (f ∘ sw)) ▸ (lp.memℓp f).indicator_comp hsw⟩
  { toFun := mapFun
    map_add' := fun f g ↦ by ext n; rfl
    map_smul' := fun c f ↦ by ext n; rfl
    invFun := mapFun
    left_inv := fun f ↦ by ext n; simp [mapFun, sw]
    right_inv := fun f ↦ by ext n; simp [mapFun, sw]
    norm_map' := fun f ↦ by
      have h1 : ‖mapFun f‖ ≤ ‖f‖ :=
        lp.norm_le_of_forall_eq_indicator_comp hsw fun _ ↦ by simp [mapFun]
      have h2 : ‖f‖ ≤ ‖mapFun f‖ := by
        have hback : mapFun (mapFun f) = f := by ext n; simp [mapFun, sw]
        simpa only [hback] using
          lp.norm_le_of_forall_eq_indicator_comp hsw
            (f := mapFun f) (f' := mapFun (mapFun f)) fun _ ↦ by simp [mapFun]
      exact le_antisymm h1 h2 }

private lemma lpTwoComplexSwap_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpTwoComplexSwap f n = f (Equiv.swap 0 1 n) :=
  rfl

/-- Infinite-dimensional witness: `lp (fun _ : ℕ ↦ ℂ) 2` is an infinite-dimensional reflexive
smooth complex Hilbert space admitting a nontrivial coordinate-swap di-orthograph automorphism
satisfying the isomorphism rigidity hypotheses and conclusions. -/
theorem lp_two_complex_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    IsSmoothNorm H ∧ CompleteSpace H ∧
      Function.Surjective (inclusionInDoubleDual ℂ H) ∧
      ¬ FiniteDimensional ℂ H ∧ 3 ≤ Module.rank ℂ H ∧
      ∃ T : (diOrthograph ℂ H).Iso (diOrthograph ℂ H),
        T ≠ RelIso.refl _ ∧
        Module.rank ℂ H = Module.rank ℂ H ∧
        ∃ (σ : ℂ →+* ℂ) (U : H →ₛₗ[σ] H),
          (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) ∧
          Function.Surjective U ∧ (∀ x : H, ‖U x‖ = ‖x‖) ∧
          ∀ (x : H) (hx : x ≠ 0) (hUx : U x ≠ 0),
            T (Projectivization.mk ℂ x hx) = Projectivization.mk ℂ (U x) hUx := by
  intro H
  have : IsSmoothNorm H := isSmoothNorm_of_innerProductSpace ℂ
  have hli_nat : LinearIndependent ℂ (fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 := congrArg (fun f : H ↦ f i) hc
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Pi.zero_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, lp.coeFn_single] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa [hi] using h0
    · intro j _ hji
      simp [hji.symm]
    · intro hni
      exact absurd hi hni
  have hall_rank : ∀ m : ℕ, (m : Cardinal) ≤ Module.rank ℂ H := fun m ↦ by
    rw [Module.le_rank_iff]
    exact ⟨fun i : Fin m ↦ lp.single 2 (i : ℕ) (1 : ℂ), hli_nat.comp Fin.val Fin.val_injective⟩
  have hinf : ¬ FiniteDimensional ℂ H := fun hfin ↦ by
    have hlt : Module.rank ℂ H < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.mpr hfin
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
    have hle := hall_rank (m + 1)
    rw [hm] at hle
    norm_cast at hle
    omega
  have hrank : 3 ≤ Module.rank ℂ H := hall_rank 3
  let T : (diOrthograph ℂ H).Iso (diOrthograph ℂ H) :=
    diOrthograph.isoOfLinearIsometryEquiv lpTwoComplexSwap
  have hT_ne : T ≠ RelIso.refl _ := by
    intro hEq
    let v₀ : H := lp.single 2 (0 : ℕ) (1 : ℂ)
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h := congrArg (fun f : H ↦ f 0) h0
      simp [v₀] at h
    have hpt := congrArg (fun φ : (diOrthograph ℂ H).Iso (diOrthograph ℂ H) ↦
      φ (Projectivization.mk ℂ v₀ hv₀)) hEq
    change T (Projectivization.mk ℂ v₀ hv₀) = Projectivization.mk ℂ v₀ hv₀ at hpt
    rw [diOrthograph.isoOfLinearIsometryEquiv_apply, Projectivization.mapEquiv_mk] at hpt
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hpt
    have hev₀ : lpTwoComplexSwap v₀ 1 = 1 := by
      rw [lpTwoComplexSwap_apply]
      simp [v₀]
    have h1 := congrArg (fun f : H ↦ f 1) hc
    change (c • v₀) 1 = (lpTwoComplexSwap v₀) 1 at h1
    rw [hev₀, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    simp [v₀] at h1
  refine ⟨‹_›, inferInstance,
    lp.surjective_inclusionInDoubleDual (by norm_num) ENNReal.ofNat_ne_top,
    hinf, hrank, T, hT_ne, diOrthograph_iso_of_isSmoothNorm hrank T⟩

end Witnesses

end Papers.arxiv_2109_09414
