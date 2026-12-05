module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Canonical Coordinates and Natural Equation for Lorentz Surfaces in $\mathbb
   R^3_1$", arXiv:2111.10599, https://arxiv.org/abs/2111.10599. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10599.LorentzSurface

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Isotropic Coordinate Changes, General Type, and Surface Kinds in Minkowski 3-Space

Section 3 of Kanchev, Kassabov, and Milousheva (`arXiv:2111.10599`) under standard Lean axioms:
first/second-order coordinate-change chain rules, direct vs. swapped isotropic coordinate-change
dichotomy, transformation laws for fundamental coefficients and curvatures, general-type surfaces,
first/second-kind classification, and Weingarten principal-curvature characterizations.

## Main declarations

- `coordPartial_comp_fin2`, `secondPartial_comp_fin2`, `isotropic_coordChange_classification`,
  `*_comp_direct`, `*_comp_prod`, `swapCoords`, `*_comp_swap`, `*_comp_swapped`,
  `IsGeneralTypeOn`, `IsFirstKindOn`, `IsSecondKindOn`, `isGeneralTypeOn_iff_*`,
  `isFirstKindOn_iff_*`, `isSecondKindOn_iff_*`.

## Source correspondence

- Kanchev, Kassabov, Milousheva (`arXiv:2111.10599`), Section 3 ((3.4)–(3.5), Definitions 3.1–3.2,
  Remark 3.1).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_10599

open PseudoEuclidean (coordPartial coordPartialScalar secondPartial IsPrincipalCurvature)

section CoordinateChanges

private lemma fderiv_fin2_coord_apply_single (φ : (Fin 2 → ℝ) → Fin 2 → ℝ) (q : Fin 2 → ℝ)
    (hφ : DifferentiableAt ℝ φ q) (i j : Fin 2) :
    fderiv ℝ φ q (Pi.single i 1) j = coordPartialScalar i (fun r ↦ φ r j) q := by
  have hc : HasFDerivAt (fun r ↦ φ r j)
      ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ φ q)) q :=
    (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp q hφ.hasFDerivAt
  rw [coordPartialScalar_eq_fderiv hc.differentiableAt i, hc.fderiv]; rfl

private lemma secondPartial_eq_fderiv_fderiv {m : ℕ} {f : (Fin 2 → ℝ) → Fin m → ℝ}
    {q : Fin 2 → ℝ} (hf : ContDiffAt ℝ 2 f q) (i j : Fin 2) :
    secondPartial i j f q = fderiv ℝ (fderiv ℝ f) q (Pi.single i 1) (Pi.single j 1) := by
  have hev := (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds
    (hev.mono fun y hy ↦ coordPartial_eq_fderiv hy j), coordPartial_eq_fderiv
    (hf.hasFDerivAt_fderiv_apply le_rfl (Pi.single j 1)).differentiableAt i,
    (hf.hasFDerivAt_fderiv_apply le_rfl (Pi.single j 1)).fderiv]; rfl

private lemma secondPartial_fin2_coord_eq {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {q : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ q) (i j k : Fin 2) :
    secondPartial i j φ q k = coordPartialScalar i (coordPartialScalar j (fun r ↦ φ r k)) q := by
  have hev := (hφ.eventually (by norm_num)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
  have hdj := (hφ.hasFDerivAt_fderiv_apply le_rfl (Pi.single j 1)).differentiableAt
    |>.congr_of_eventuallyEq (hev.mono fun y hy ↦ coordPartial_eq_fderiv hy j)
  rw [PseudoEuclidean.secondPartial_def, coordPartial_eq_fderiv hdj i,
    fderiv_fin2_coord_apply_single (coordPartial j φ) q hdj i k]
  exact PseudoEuclidean.coordPartialScalar_congr_of_nhds (hev.mono fun r hr ↦ by
    dsimp only; rw [coordPartial_eq_fderiv hr j, fderiv_fin2_coord_apply_single φ r hr j k])

/-- First-order chain rule for `coordPartial` along `φ : (Fin 2 → ℝ) → Fin 2 → ℝ`. -/
theorem coordPartial_comp_fin2 {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {q : Fin 2 → ℝ} (hx : DifferentiableAt ℝ x (φ q)) (hφ : DifferentiableAt ℝ φ q) (i : Fin 2) :
    coordPartial i (x ∘ φ) q =
      coordPartialScalar i (fun r ↦ φ r 0) q • coordPartial 0 x (φ q) +
        coordPartialScalar i (fun r ↦ φ r 1) q • coordPartial 1 x (φ q) := by
  rw [coordPartial_eq_fderiv (hx.comp q hφ) i, fderiv_comp q hx hφ, ContinuousLinearMap.comp_apply,
    fderiv_fin2_eq hx, fderiv_fin2_coord_apply_single φ q hφ i 0,
    fderiv_fin2_coord_apply_single φ q hφ i 1]

/-- Second-order chain rule for `secondPartial` along `φ : (Fin 2 → ℝ) → Fin 2 → ℝ`. -/
theorem secondPartial_comp_fin2 {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {q : Fin 2 → ℝ} (hx : ContDiffAt ℝ 2 x (φ q)) (hφ : ContDiffAt ℝ 2 φ q) (i j : Fin 2) :
    secondPartial i j (x ∘ φ) q =
      (coordPartialScalar i (fun r ↦ φ r 0) q * coordPartialScalar j (fun r ↦ φ r 0) q) •
          secondPartial 0 0 x (φ q) +
        (coordPartialScalar i (fun r ↦ φ r 0) q * coordPartialScalar j (fun r ↦ φ r 1) q +
          coordPartialScalar i (fun r ↦ φ r 1) q * coordPartialScalar j (fun r ↦ φ r 0) q) •
            secondPartial 0 1 x (φ q) +
        (coordPartialScalar i (fun r ↦ φ r 1) q * coordPartialScalar j (fun r ↦ φ r 1) q) •
            secondPartial 1 1 x (φ q) +
        (coordPartialScalar i (coordPartialScalar j (fun r ↦ φ r 0)) q • coordPartial 0 x (φ q) +
          coordPartialScalar i (coordPartialScalar j (fun r ↦ φ r 1)) q •
            coordPartial 1 x (φ q)) := by
  have hx1 := hx.differentiableAt (by norm_num); have hφ1 := hφ.differentiableAt (by norm_num)
  rw [secondPartial_eq_fderiv_fderiv (hx.comp q hφ) i j,
    TauCeti.fderiv_fderiv_comp_apply hx hφ (Pi.single i 1) (Pi.single j 1)]
  have hvec (k : Fin 2) : fderiv ℝ φ q (Pi.single k 1) =
      coordPartialScalar k (fun r ↦ φ r 0) q • Pi.single 0 1 +
        coordPartialScalar k (fun r ↦ φ r 1) q • Pi.single 1 1 := by
    ext a; fin_cases a <;> simp [fderiv_fin2_coord_apply_single φ q hφ1]
  have hsmul (a b : ℝ) (v : Fin 3 → ℝ) : a • (b • v) = (b * a) • v := by rw [smul_smul, mul_comm]
  rw [hvec i, hvec j, ← secondPartial_eq_fderiv_fderiv hφ i j, fderiv_fin2_eq hx1,
    secondPartial_fin2_coord_eq hφ i j 0, secondPartial_fin2_coord_eq hφ i j 1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_add, hsmul,
    ← secondPartial_eq_fderiv_fderiv hx, secondPartial_comm hx 1 0, add_smul]; abel

private lemma coeff_comp_general {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn 1 x D) {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {q : Fin 2 → ℝ}
    (hq : φ q ∈ D) (hφ : DifferentiableAt ℝ φ q) :
    coeffE (x ∘ φ) q = 2 * coordPartialScalar 0 (fun r ↦ φ r 0) q *
        coordPartialScalar 0 (fun r ↦ φ r 1) q * coeffF x (φ q) ∧
      coeffG (x ∘ φ) q = 2 * coordPartialScalar 1 (fun r ↦ φ r 0) q *
        coordPartialScalar 1 (fun r ↦ φ r 1) q * coeffF x (φ q) ∧
      coeffF (x ∘ φ) q = (coordPartialScalar 0 (fun r ↦ φ r 0) q *
          coordPartialScalar 1 (fun r ↦ φ r 1) q +
        coordPartialScalar 0 (fun r ↦ φ r 1) q *
          coordPartialScalar 1 (fun r ↦ φ r 0) q) * coeffF x (φ q) := by
  have hx1 := (hx.contDiffAt hq).differentiableAt one_ne_zero
  obtain ⟨hE, hG, _⟩ := hx.2.2 (φ q) hq; rw [coeffE_def] at hE; rw [coeffG_def] at hG
  refine ⟨?_, ?_, ?_⟩ <;> [rw [coeffE_def, coordPartial_comp_fin2 hx1 hφ 0];
      rw [coeffG_def, coordPartial_comp_fin2 hx1 hφ 1];
      rw [coeffF_def, coordPartial_comp_fin2 hx1 hφ 0, coordPartial_comp_fin2 hx1 hφ 1]] <;>
    · simp only [r31Inner_add_left, r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right,
        hE, hG, r31Inner_comm (coordPartial 1 x (φ q)), ← coeffF_def]; ring

/-- Classification of `C^1` isotropic coordinate changes on an open preconnected domain `Dtilde`:
either direct or swapped. -/
theorem isotropic_coordChange_classification {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)} (hDo : IsOpen Dtilde)
    (hDc : IsPreconnected Dtilde) (hφ : ContDiffOn ℝ 1 φ Dtilde) (hmap : Set.MapsTo φ Dtilde D)
    (hx : IsIsotropicSurfaceOn 2 x D) (hiso : IsIsotropicCoordsOn (x ∘ φ) Dtilde) :
    (∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q) ∨
    (∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 0) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 1) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 1) q * coordPartialScalar 1 (fun r ↦ φ r 0) q) := by
  have hx1 := hx.of_le one_le_two
  have hφ0 := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hφ
  have hφ1 := (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hφ
  have hpt : ∀ q ∈ Dtilde,
      (coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∨ coordPartialScalar 0 (fun r ↦ φ r 0) q = 0) ∧
      (coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 → coordPartialScalar 0 (fun r ↦ φ r 0) q ≠ 0) ∧
      (coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 → coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
        0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q) ∧
      (coordPartialScalar 0 (fun r ↦ φ r 0) q = 0 → coordPartialScalar 1 (fun r ↦ φ r 1) q = 0 ∧
        0 < coordPartialScalar 0 (fun r ↦ φ r 1) q * coordPartialScalar 1 (fun r ↦ φ r 0) q) := by
    intro q hq; have hφq := (hφ.contDiffAt (hDo.mem_nhds hq)).differentiableAt one_ne_zero
    obtain ⟨hEq, hGq, hFq⟩ := hiso q hq
    obtain ⟨hEc, hGc, hFc⟩ := coeff_comp_general hx1 (hmap hq) hφq
    have hFpos := (hx.2.2 (φ q) (hmap hq)).2.2; rw [hEc] at hEq; rw [hGc] at hGq; rw [hFc] at hFq
    have huv0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : 2 * (coordPartialScalar 0
      (fun r ↦ φ r 0) q * coordPartialScalar 0 (fun r ↦ φ r 1) q) * coeffF x (φ q) =
      0)).resolve_right hFpos.ne')).resolve_left (by norm_num)
    have huv1 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : 2 * (coordPartialScalar 1
      (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q) * coeffF x (φ q) =
      0)).resolve_right hFpos.ne')).resolve_left (by norm_num)
    have hpos := pos_of_mul_pos_left hFq hFpos.le
    refine ⟨(mul_eq_zero.mp huv0).symm, fun hv0 hu0 ↦ by rw [hu0, hv0] at hpos; linarith, ?_, ?_⟩
    · intro hv0; rw [hv0, zero_mul, add_zero] at hpos
      exact ⟨(mul_eq_zero.mp huv1).resolve_right (right_ne_zero_of_mul hpos.ne'), hpos⟩
    · intro hu0; rw [hu0, zero_mul, zero_add] at hpos
      exact ⟨(mul_eq_zero.mp huv1).resolve_left (right_ne_zero_of_mul hpos.ne'), hpos⟩
  rcases PseudoEuclidean.or_forall_eq_zero_of_isPreconnected hDc
      (contDiffOn_coordPartialScalar (k := 0) hDo hφ1 (by norm_num) 0).continuousOn
      (contDiffOn_coordPartialScalar (k := 0) hDo hφ0 (by norm_num) 0).continuousOn
      (fun q hq ↦ (hpt q hq).1) (fun q hq ↦ (hpt q hq).2.1) with hdir | hswap
  · exact Or.inl fun q hq ↦ ⟨hdir q hq, (hpt q hq).2.2.1 (hdir q hq)⟩
  · exact Or.inr fun q hq ↦ ⟨hswap q hq, (hpt q hq).2.2.2 (hswap q hq)⟩

section DirectTransformation
section Direct1
variable {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
  (hx : IsIsotropicSurfaceOn 1 x D) (hDo : IsOpen Dtilde) (hφ : ContDiffOn ℝ 1 φ Dtilde)
  (hmap : Set.MapsTo φ Dtilde D)
  (hdir : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∧
    coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
    0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q)
include hx hDo hφ hmap hdir
/-- `E = 0` under a direct isotropic coordinate change. -/
theorem coeffE_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) : coeffE (x ∘ φ) q = 0 := by
  rw [(coeff_comp_general hx (hmap hq) ((hφ.contDiffAt (hDo.mem_nhds hq)).differentiableAt
    one_ne_zero)).1, (hdir q hq).1, mul_zero, zero_mul]
/-- `G = 0` under a direct isotropic coordinate change. -/
theorem coeffG_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) : coeffG (x ∘ φ) q = 0 := by
  rw [(coeff_comp_general hx (hmap hq) ((hφ.contDiffAt (hDo.mem_nhds hq)).differentiableAt
    one_ne_zero)).2.1, (hdir q hq).2.1, mul_zero, zero_mul, zero_mul]
/-- `F̃ = F u' v'` under a direct isotropic coordinate change. -/
theorem coeffF_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffF (x ∘ φ) q = coordPartialScalar 0 (fun r ↦ φ r 0) q *
      coordPartialScalar 1 (fun r ↦ φ r 1) q * coeffF x (φ q) := by
  rw [(coeff_comp_general hx (hmap hq) ((hφ.contDiffAt (hDo.mem_nhds hq)).differentiableAt
    one_ne_zero)).2.2, (hdir q hq).1, zero_mul, add_zero]
/-- Preservation of `IsIsotropicCoordsOn` under a direct isotropic coordinate change. -/
theorem isIsotropicCoordsOn_comp_direct : IsIsotropicCoordsOn (x ∘ φ) Dtilde := fun q hq ↦
  ⟨coeffE_comp_direct hx hDo hφ hmap hdir hq, coeffG_comp_direct hx hDo hφ hmap hdir hq,
    coeffF_comp_direct hx hDo hφ hmap hdir hq ▸
      mul_pos (hdir q hq).2.2 (hx.2.2 (φ q) (hmap hq)).2.2⟩
/-- Preservation of `unitNormal` under a direct isotropic coordinate change. -/
theorem unitNormal_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    unitNormal (x ∘ φ) q = unitNormal x (φ q) := by
  have hx1 := (hx.contDiffAt (hmap hq)).differentiableAt one_ne_zero
  have hφq := (hφ.contDiffAt (hDo.mem_nhds hq)).differentiableAt one_ne_zero
  rw [unitNormal_isotropic (isIsotropicCoordsOn_comp_direct hx hDo hφ hmap hdir) hq,
    unitNormal_isotropic hx.2.2 (hmap hq), coeffF_comp_direct hx hDo hφ hmap hdir hq,
    coordPartial_comp_fin2 hx1 hφq 0, coordPartial_comp_fin2 hx1 hφq 1,
    (hdir q hq).1, (hdir q hq).2.1]
  simp only [zero_smul, zero_add, add_zero, r31Cross_smul_left, r31Cross_smul_right, smul_smul]
  congr 1; field_simp [left_ne_zero_of_mul (hdir q hq).2.2.ne',
    right_ne_zero_of_mul (hdir q hq).2.2.ne', (hx.2.2 (φ q) (hmap hq)).2.2.ne']
end Direct1

/-- Preservation of `IsIsotropicSurfaceOn` under a `C^n` direct isotropic coordinate change. -/
theorem isIsotropicSurfaceOn_comp_direct {n : WithTop ℕ∞} (hn : (1 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hDo : IsOpen Dtilde) (hφ : ContDiffOn ℝ n φ Dtilde)
    (hmap : Set.MapsTo φ Dtilde D)
    (hdir : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q) :
    IsIsotropicSurfaceOn n (x ∘ φ) Dtilde :=
  ⟨hDo, hx.2.1.comp hφ hmap,
    isIsotropicCoordsOn_comp_direct (hx.of_le hn) hDo (hφ.of_le hn) hmap hdir⟩

private lemma direct_secondPartial_vanish {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {Dtilde : Set (Fin 2 → ℝ)} (hDo : IsOpen Dtilde) (hφ : ContDiffOn ℝ 2 φ Dtilde)
    (hdir : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q)
    {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coordPartialScalar 0 (coordPartialScalar 0 (fun r ↦ φ r 1)) q = 0 ∧
      coordPartialScalar 0 (coordPartialScalar 1 (fun r ↦ φ r 0)) q = 0 ∧
      coordPartialScalar 0 (coordPartialScalar 1 (fun r ↦ φ r 1)) q = 0 ∧
      coordPartialScalar 1 (coordPartialScalar 1 (fun r ↦ φ r 0)) q = 0 := by
  have hφ1 : ContDiffAt ℝ 2 (fun r ↦ φ r 1) q := (ContinuousLinearMap.proj 1 :
    (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp q (hφ.contDiffAt (hDo.mem_nhds hq))
  have h01 := Filter.eventually_of_mem (hDo.mem_nhds hq) fun r hr ↦ (hdir r hr).1
  have h10 := Filter.eventually_of_mem (hDo.mem_nhds hq) fun r hr ↦ (hdir r hr).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds h01,
      PseudoEuclidean.coordPartialScalar_const]
  · rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds h10,
      PseudoEuclidean.coordPartialScalar_const]
  · rw [coordPartialScalar_comm hφ1 0 1, PseudoEuclidean.coordPartialScalar_congr_of_nhds h01,
      PseudoEuclidean.coordPartialScalar_const]
  · rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds h10,
      PseudoEuclidean.coordPartialScalar_const]

section Direct2
variable {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
  (hx : IsIsotropicSurfaceOn 2 x D) (hDo : IsOpen Dtilde) (hφ : ContDiffOn ℝ 2 φ Dtilde)
  (hmap : Set.MapsTo φ Dtilde D)
  (hdir : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∧
    coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
    0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q)
include hx hDo hφ hmap hdir
/-- `L̃ = L u'²` under a direct isotropic coordinate change. -/
theorem coeffL_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffL (x ∘ φ) q = coordPartialScalar 0 (fun r ↦ φ r 0) q ^ 2 * coeffL x (φ q) := by
  rw [coeffL_def, secondPartial_comp_fin2 (hx.contDiffAt (hmap hq))
    (hφ.contDiffAt (hDo.mem_nhds hq)) 0 0, unitNormal_comp_direct (hx.of_le one_le_two) hDo
    (hφ.of_le one_le_two) hmap hdir hq, (hdir q hq).1,
    (direct_secondPartial_vanish hDo hφ hdir hq).1]
  simp only [zero_mul, mul_zero, add_zero, zero_smul, r31Inner_add_left, r31Inner_smul_left,
    r31Inner_coordPartial_unitNormal, sq, ← coeffL_def]
/-- `M̃ = M u' v'` under a direct isotropic coordinate change. -/
theorem coeffM_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffM (x ∘ φ) q = coordPartialScalar 0 (fun r ↦ φ r 0) q *
      coordPartialScalar 1 (fun r ↦ φ r 1) q * coeffM x (φ q) := by
  have hvan := direct_secondPartial_vanish hDo hφ hdir hq
  rw [coeffM_def, secondPartial_comp_fin2 (hx.contDiffAt (hmap hq))
    (hφ.contDiffAt (hDo.mem_nhds hq)) 0 1, unitNormal_comp_direct (hx.of_le one_le_two) hDo
    (hφ.of_le one_le_two) hmap hdir hq, (hdir q hq).1, (hdir q hq).2.1, hvan.2.1, hvan.2.2.1]
  simp only [zero_mul, mul_zero, add_zero, zero_add, zero_smul, r31Inner_smul_left, ← coeffM_def]
/-- `Ñ = N v'²` under a direct isotropic coordinate change. -/
theorem coeffN_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffN (x ∘ φ) q = coordPartialScalar 1 (fun r ↦ φ r 1) q ^ 2 * coeffN x (φ q) := by
  rw [coeffN_def, secondPartial_comp_fin2 (hx.contDiffAt (hmap hq))
    (hφ.contDiffAt (hDo.mem_nhds hq)) 1 1, unitNormal_comp_direct (hx.of_le one_le_two) hDo
    (hφ.of_le one_le_two) hmap hdir hq, (hdir q hq).2.1,
    (direct_secondPartial_vanish hDo hφ hdir hq).2.2.2]
  simp only [zero_mul, mul_zero, add_zero, zero_add, zero_smul, r31Inner_add_left,
    r31Inner_smul_left, r31Inner_coordPartial_unitNormal, sq, ← coeffN_def]
/-- Invariance of `meanCurv` under a direct isotropic coordinate change. -/
theorem meanCurv_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    meanCurv (x ∘ φ) q = meanCurv x (φ q) := by
  have hs := isIsotropicSurfaceOn_comp_direct one_le_two hx hDo hφ hmap hdir
  rw [meanCurv_isotropic hs.2.2 hq (hs.contDiffAt hq), meanCurv_isotropic hx.2.2 (hmap hq)
    (hx.contDiffAt (hmap hq)), coeffM_comp_direct hx hDo hφ hmap hdir hq,
    coeffF_comp_direct (hx.of_le one_le_two) hDo (hφ.of_le one_le_two) hmap hdir hq]
  field_simp [left_ne_zero_of_mul (hdir q hq).2.2.ne',
    right_ne_zero_of_mul (hdir q hq).2.2.ne', (hx.2.2 (φ q) (hmap hq)).2.2.ne']
/-- Invariance of `gaussCurv` under a direct isotropic coordinate change. -/
theorem gaussCurv_comp_direct {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    gaussCurv (x ∘ φ) q = gaussCurv x (φ q) := by
  have hs := isIsotropicSurfaceOn_comp_direct one_le_two hx hDo hφ hmap hdir
  rw [gaussCurv_isotropic hs.2.2 hq (hs.contDiffAt hq), gaussCurv_isotropic hx.2.2 (hmap hq)
    (hx.contDiffAt (hmap hq)), coeffL_comp_direct hx hDo hφ hmap hdir hq,
    coeffM_comp_direct hx hDo hφ hmap hdir hq, coeffN_comp_direct hx hDo hφ hmap hdir hq,
    coeffF_comp_direct (hx.of_le one_le_two) hDo (hφ.of_le one_le_two) hmap hdir hq]
  field_simp [left_ne_zero_of_mul (hdir q hq).2.2.ne',
    right_ne_zero_of_mul (hdir q hq).2.2.ne', (hx.2.2 (φ q) (hmap hq)).2.2.ne']
end Direct2
end DirectTransformation

section ProductTransformation
private lemma contDiffOn_prod_coord_map {n : WithTop ℕ∞} {u v : ℝ → ℝ} {I J : Set ℝ}
    {Dtilde : Set (Fin 2 → ℝ)} (hu : ContDiffOn ℝ n u I) (hv : ContDiffOn ℝ n v J)
    (hsub : ∀ q ∈ Dtilde, q 0 ∈ I ∧ q 1 ∈ J) :
    ContDiffOn ℝ n (fun q : Fin 2 → ℝ ↦ ![u (q 0), v (q 1)]) Dtilde := by
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact hu.comp (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
      fun q hq ↦ (hsub q hq).1
  · exact hv.comp (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
      fun q hq ↦ (hsub q hq).2

private lemma prod_coord_partials {u v : ℝ → ℝ} (q : Fin 2 → ℝ) :
    coordPartialScalar 0 (fun r ↦ (![u (r 0), v (r 1)] : Fin 2 → ℝ) 0) q = deriv u (q 0) ∧
      coordPartialScalar 0 (fun r ↦ (![u (r 0), v (r 1)] : Fin 2 → ℝ) 1) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ (![u (r 0), v (r 1)] : Fin 2 → ℝ) 0) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ (![u (r 0), v (r 1)] : Fin 2 → ℝ) 1) q = deriv v (q 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [PseudoEuclidean.coordPartialScalar_def]
  · simp [Function.update_self]
  · rw [show (fun t ↦ (![u (Function.update q 0 t 0), v (Function.update q 0 t 1)] :
      Fin 2 → ℝ) 1) = fun _ ↦ v (q 1) from funext fun _ ↦ by simp [Function.update_of_ne],
      deriv_const]
  · rw [show (fun t ↦ (![u (Function.update q 1 t 0), v (Function.update q 1 t 1)] :
      Fin 2 → ℝ) 0) = fun _ ↦ u (q 0) from funext fun _ ↦ by simp [Function.update_of_ne],
      deriv_const]
  · simp [Function.update_self]

private lemma prod_dir_hyps {u v : ℝ → ℝ} {Dtilde : Set (Fin 2 → ℝ)}
    (hpos : ∀ q ∈ Dtilde, 0 < deriv u (q 0) * deriv v (q 1)) :
    ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ (![u (r 0), v (r 1)] : Fin 2 → ℝ) 1) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ (![u (r 0), v (r 1)] : Fin 2 → ℝ) 0) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ (![u (r 0), v (r 1)] : Fin 2 → ℝ) 0) q *
        coordPartialScalar 1 (fun r ↦ (![u (r 0), v (r 1)] : Fin 2 → ℝ) 1) q := fun q hq ↦ by
  obtain ⟨h00, h01, h10, h11⟩ := prod_coord_partials (u := u) (v := v) q
  rw [h01, h10, h00, h11]; exact ⟨rfl, rfl, hpos q hq⟩

section Prod1
variable {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {u v : ℝ → ℝ} {I J : Set ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
  (hx : IsIsotropicSurfaceOn 1 x D) (hDo : IsOpen Dtilde) (hu : ContDiffOn ℝ 1 u I)
  (hv : ContDiffOn ℝ 1 v J) (hsub : ∀ q ∈ Dtilde, q 0 ∈ I ∧ q 1 ∈ J)
  (hmap : Set.MapsTo (fun q ↦ ![u (q 0), v (q 1)]) Dtilde D)
  (hpos : ∀ q ∈ Dtilde, 0 < deriv u (q 0) * deriv v (q 1))
include hx hDo hu hv hsub hmap hpos
/-- Specialization of `coeffF_comp_direct` to `q ↦ ![u (q 0), v (q 1)]`. -/
theorem coeffF_comp_prod {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffF (x ∘ fun r ↦ ![u (r 0), v (r 1)]) q =
      deriv u (q 0) * deriv v (q 1) * coeffF x ![u (q 0), v (q 1)] := by
  obtain ⟨h00, _, _, h11⟩ := prod_coord_partials (u := u) (v := v) q
  rw [coeffF_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap (prod_dir_hyps hpos)
    hq, h00, h11]
/-- Preservation of `IsIsotropicCoordsOn` under `q ↦ ![u (q 0), v (q 1)]`. -/
theorem isIsotropicCoordsOn_comp_prod :
    IsIsotropicCoordsOn (x ∘ fun r ↦ ![u (r 0), v (r 1)]) Dtilde :=
  isIsotropicCoordsOn_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap
    (prod_dir_hyps hpos)
/-- Preservation of `unitNormal` under `q ↦ ![u (q 0), v (q 1)]`. -/
theorem unitNormal_comp_prod {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    unitNormal (x ∘ fun r ↦ ![u (r 0), v (r 1)]) q = unitNormal x ![u (q 0), v (q 1)] :=
  unitNormal_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap (prod_dir_hyps hpos) hq
end Prod1

/-- Preservation of `IsIsotropicSurfaceOn` under `q ↦ ![u (q 0), v (q 1)]`. -/
theorem isIsotropicSurfaceOn_comp_prod {n : WithTop ℕ∞} (hn : (1 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {u v : ℝ → ℝ} {I J : Set ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hDo : IsOpen Dtilde) (hu : ContDiffOn ℝ n u I)
    (hv : ContDiffOn ℝ n v J) (hsub : ∀ q ∈ Dtilde, q 0 ∈ I ∧ q 1 ∈ J)
    (hmap : Set.MapsTo (fun q ↦ ![u (q 0), v (q 1)]) Dtilde D)
    (hpos : ∀ q ∈ Dtilde, 0 < deriv u (q 0) * deriv v (q 1)) :
    IsIsotropicSurfaceOn n (x ∘ fun r ↦ ![u (r 0), v (r 1)]) Dtilde :=
  isIsotropicSurfaceOn_comp_direct hn hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap
    (prod_dir_hyps hpos)

section Prod2
variable {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {u v : ℝ → ℝ} {I J : Set ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
  (hx : IsIsotropicSurfaceOn 2 x D) (hDo : IsOpen Dtilde) (hu : ContDiffOn ℝ 2 u I)
  (hv : ContDiffOn ℝ 2 v J) (hsub : ∀ q ∈ Dtilde, q 0 ∈ I ∧ q 1 ∈ J)
  (hmap : Set.MapsTo (fun q ↦ ![u (q 0), v (q 1)]) Dtilde D)
  (hpos : ∀ q ∈ Dtilde, 0 < deriv u (q 0) * deriv v (q 1))
include hx hDo hu hv hsub hmap hpos
/-- Specialization of `coeffL_comp_direct` to `q ↦ ![u (q 0), v (q 1)]`. -/
theorem coeffL_comp_prod {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffL (x ∘ fun r ↦ ![u (r 0), v (r 1)]) q =
      deriv u (q 0) ^ 2 * coeffL x ![u (q 0), v (q 1)] :=
  (prod_coord_partials (u := u) (v := v) q).1 ▸
    coeffL_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap (prod_dir_hyps hpos) hq
/-- Specialization of `coeffM_comp_direct` to `q ↦ ![u (q 0), v (q 1)]`. -/
theorem coeffM_comp_prod {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffM (x ∘ fun r ↦ ![u (r 0), v (r 1)]) q =
      deriv u (q 0) * deriv v (q 1) * coeffM x ![u (q 0), v (q 1)] := by
  obtain ⟨h00, _, _, h11⟩ := prod_coord_partials (u := u) (v := v) q
  rw [coeffM_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap (prod_dir_hyps hpos)
    hq, h00, h11]
/-- Specialization of `coeffN_comp_direct` to `q ↦ ![u (q 0), v (q 1)]`. -/
theorem coeffN_comp_prod {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffN (x ∘ fun r ↦ ![u (r 0), v (r 1)]) q =
      deriv v (q 1) ^ 2 * coeffN x ![u (q 0), v (q 1)] :=
  (prod_coord_partials (u := u) (v := v) q).2.2.2 ▸
    coeffN_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap (prod_dir_hyps hpos) hq
/-- Invariance of `meanCurv` under `q ↦ ![u (q 0), v (q 1)]`. -/
theorem meanCurv_comp_prod {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    meanCurv (x ∘ fun r ↦ ![u (r 0), v (r 1)]) q = meanCurv x ![u (q 0), v (q 1)] :=
  meanCurv_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap (prod_dir_hyps hpos) hq
/-- Invariance of `gaussCurv` under `q ↦ ![u (q 0), v (q 1)]`. -/
theorem gaussCurv_comp_prod {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    gaussCurv (x ∘ fun r ↦ ![u (r 0), v (r 1)]) q = gaussCurv x ![u (q 0), v (q 1)] :=
  gaussCurv_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap (prod_dir_hyps hpos) hq
end Prod2
end ProductTransformation

section SwappedTransformation
/-- Coordinate-swapping involution `q ↦ ![q 1, q 0]` on `Fin 2 → ℝ`. -/
def swapCoords (q : Fin 2 → ℝ) : Fin 2 → ℝ := ![q 1, q 0]
/-- Definitional unfolding of `swapCoords`. -/
theorem swapCoords_def (q : Fin 2 → ℝ) : swapCoords q = ![q 1, q 0] := rfl
/-- Coordinate evaluation of `swapCoords`. -/
theorem swapCoords_apply (q : Fin 2 → ℝ) : swapCoords q = ![q 1, q 0] := rfl
/-- First coordinate of `swapCoords q`. -/
@[simp, grind =] theorem swapCoords_zero (q : Fin 2 → ℝ) : swapCoords q 0 = q 1 := rfl
/-- Second coordinate of `swapCoords q`. -/
@[simp, grind =] theorem swapCoords_one (q : Fin 2 → ℝ) : swapCoords q 1 = q 0 := rfl
/-- Involution identity `swapCoords (swapCoords q) = q`. -/
@[simp] theorem swapCoords_self (q : Fin 2 → ℝ) : swapCoords (swapCoords q) = q := by
  ext i; fin_cases i <;> rfl
/-- Composition identity `swapCoords ∘ swapCoords = id`. -/
@[simp] theorem swapCoords_comp_self : swapCoords ∘ swapCoords = id := funext swapCoords_self
/-- Smoothness of `swapCoords`. -/
theorem contDiff_swapCoords : ContDiff ℝ ⊤ swapCoords := by
  rw [contDiff_pi]; intro i; fin_cases i <;>
    exact (ContinuousLinearMap.proj _ : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
/-- Continuity of `swapCoords`. -/
theorem continuous_swapCoords : Continuous swapCoords := contDiff_swapCoords.continuous

private lemma update_swapCoords_0 (q : Fin 2 → ℝ) (t : ℝ) :
    swapCoords (Function.update q 0 t) = Function.update (swapCoords q) 1 t := by
  ext i; fin_cases i <;> simp [Function.update]
private lemma update_swapCoords_1 (q : Fin 2 → ℝ) (t : ℝ) :
    swapCoords (Function.update q 1 t) = Function.update (swapCoords q) 0 t := by
  ext i; fin_cases i <;> simp [Function.update]

private lemma coordPartial_comp_swapCoords {m : ℕ} (f : (Fin 2 → ℝ) → Fin m → ℝ)
    (q : Fin 2 → ℝ) :
    coordPartial 0 (f ∘ swapCoords) q = coordPartial 1 f (swapCoords q) ∧
      coordPartial 1 (f ∘ swapCoords) q = coordPartial 0 f (swapCoords q) := by
  constructor <;> rw [PseudoEuclidean.coordPartial_def, PseudoEuclidean.coordPartial_def]
  · simp_rw [Function.comp_apply, update_swapCoords_0]; rfl
  · simp_rw [Function.comp_apply, update_swapCoords_1]; rfl

private lemma coordPartialScalar_comp_swapCoords (g : (Fin 2 → ℝ) → ℝ) (r : Fin 2 → ℝ) :
    coordPartialScalar 0 (g ∘ swapCoords) r = coordPartialScalar 1 g (swapCoords r) ∧
      coordPartialScalar 1 (g ∘ swapCoords) r = coordPartialScalar 0 g (swapCoords r) := by
  constructor <;>
    rw [PseudoEuclidean.coordPartialScalar_def, PseudoEuclidean.coordPartialScalar_def]
  · simp_rw [Function.comp_apply, update_swapCoords_0]; rfl
  · simp_rw [Function.comp_apply, update_swapCoords_1]; rfl

private lemma secondPartial_comp_swapCoords (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (q : Fin 2 → ℝ) :
    secondPartial 0 0 (x ∘ swapCoords) q = secondPartial 1 1 x (swapCoords q) ∧
      secondPartial 0 1 (x ∘ swapCoords) q = secondPartial 1 0 x (swapCoords q) ∧
      secondPartial 1 1 (x ∘ swapCoords) q = secondPartial 0 0 x (swapCoords q) := by
  have hc0 : coordPartial 0 (x ∘ swapCoords) = coordPartial 1 x ∘ swapCoords :=
    funext fun r ↦ (coordPartial_comp_swapCoords x r).1
  have hc1 : coordPartial 1 (x ∘ swapCoords) = coordPartial 0 x ∘ swapCoords :=
    funext fun r ↦ (coordPartial_comp_swapCoords x r).2
  refine ⟨?_, ?_, ?_⟩ <;> [rw [PseudoEuclidean.secondPartial_def, hc0];
    rw [PseudoEuclidean.secondPartial_def, hc1]; rw [PseudoEuclidean.secondPartial_def, hc1]]
  · exact (coordPartial_comp_swapCoords _ q).1
  · exact (coordPartial_comp_swapCoords _ q).1
  · exact (coordPartial_comp_swapCoords _ q).2

/-- `Ẽ(q) = G(swap q)` under `swapCoords`. -/
theorem coeffE_comp_swap (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (q : Fin 2 → ℝ) :
    coeffE (x ∘ swapCoords) q = coeffG x (swapCoords q) := by
  rw [coeffE_def, coeffG_def, (coordPartial_comp_swapCoords x q).1]
/-- `G̃(q) = E(swap q)` under `swapCoords`. -/
theorem coeffG_comp_swap (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (q : Fin 2 → ℝ) :
    coeffG (x ∘ swapCoords) q = coeffE x (swapCoords q) := by
  rw [coeffG_def, coeffE_def, (coordPartial_comp_swapCoords x q).2]
/-- Invariance of `coeffF` under `swapCoords`. -/
theorem coeffF_comp_swap (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (q : Fin 2 → ℝ) :
    coeffF (x ∘ swapCoords) q = coeffF x (swapCoords q) := by
  rw [coeffF_def, coeffF_def, (coordPartial_comp_swapCoords x q).1,
    (coordPartial_comp_swapCoords x q).2, r31Inner_comm]
/-- Preservation of `IsIsotropicCoordsOn` under `swapCoords`. -/
theorem isIsotropicCoordsOn_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicCoordsOn x D) : IsIsotropicCoordsOn (x ∘ swapCoords) (swapCoords ⁻¹' D) :=
  fun q hq ↦ by
    obtain ⟨hE, hG, hF⟩ := hx (swapCoords q) hq
    rw [coeffE_comp_swap, coeffG_comp_swap, coeffF_comp_swap]; exact ⟨hG, hE, hF⟩
/-- Preservation of `IsIsotropicSurfaceOn` under `swapCoords`. -/
theorem isIsotropicSurfaceOn_comp_swap {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) :
    IsIsotropicSurfaceOn n (x ∘ swapCoords) (swapCoords ⁻¹' D) :=
  ⟨hx.1.preimage continuous_swapCoords, hx.2.1.comp (contDiff_swapCoords.of_le le_top).contDiffOn
    (Set.mapsTo_preimage swapCoords D), isIsotropicCoordsOn_comp_swap hx.2.2⟩
/-- Orientation reversal `unitNormal (x ∘ swapCoords) q = -unitNormal x (swapCoords q)`. -/
theorem unitNormal_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicCoordsOn x D) {q : Fin 2 → ℝ} (hq : swapCoords q ∈ D) :
    unitNormal (x ∘ swapCoords) q = -unitNormal x (swapCoords q) := by
  rw [unitNormal_isotropic (isIsotropicCoordsOn_comp_swap hx) hq, unitNormal_isotropic hx hq,
    coeffF_comp_swap, (coordPartial_comp_swapCoords x q).1, (coordPartial_comp_swapCoords x q).2,
    r31Cross_antisymm (coordPartial 1 x (swapCoords q)), smul_neg]
/-- `L̃ = -N` under `swapCoords`. -/
theorem coeffL_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicCoordsOn x D) {q : Fin 2 → ℝ} (hq : swapCoords q ∈ D) :
    coeffL (x ∘ swapCoords) q = -coeffN x (swapCoords q) := by
  rw [coeffL_def, (secondPartial_comp_swapCoords x q).1, unitNormal_comp_swap hx hq,
    r31Inner_neg_right, coeffN_def]
/-- `M̃ = -M` under `swapCoords`. -/
theorem coeffM_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn 2 x D) {q : Fin 2 → ℝ} (hq : swapCoords q ∈ D) :
    coeffM (x ∘ swapCoords) q = -coeffM x (swapCoords q) := by
  rw [coeffM_def, (secondPartial_comp_swapCoords x q).2.1,
    secondPartial_comm (hx.contDiffAt hq) 1 0, unitNormal_comp_swap hx.2.2 hq,
    r31Inner_neg_right, coeffM_def]
/-- `Ñ = -L` under `swapCoords`. -/
theorem coeffN_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicCoordsOn x D) {q : Fin 2 → ℝ} (hq : swapCoords q ∈ D) :
    coeffN (x ∘ swapCoords) q = -coeffL x (swapCoords q) := by
  rw [coeffN_def, (secondPartial_comp_swapCoords x q).2.2, unitNormal_comp_swap hx hq,
    r31Inner_neg_right, coeffL_def]
/-- Negation of `meanCurv` under `swapCoords`. -/
theorem meanCurv_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn 2 x D) {q : Fin 2 → ℝ} (hq : swapCoords q ∈ D) :
    meanCurv (x ∘ swapCoords) q = -meanCurv x (swapCoords q) := by
  have hs := isIsotropicSurfaceOn_comp_swap hx
  rw [meanCurv_isotropic hs.2.2 hq (hs.contDiffAt hq), meanCurv_isotropic hx.2.2 hq
    (hx.contDiffAt hq), coeffM_comp_swap hx hq, coeffF_comp_swap, neg_div]
/-- Invariance of `gaussCurv` under `swapCoords`. -/
theorem gaussCurv_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn 2 x D) {q : Fin 2 → ℝ} (hq : swapCoords q ∈ D) :
    gaussCurv (x ∘ swapCoords) q = gaussCurv x (swapCoords q) := by
  have hs := isIsotropicSurfaceOn_comp_swap hx
  rw [gaussCurv_isotropic hs.2.2 hq (hs.contDiffAt hq), gaussCurv_isotropic hx.2.2 hq
    (hx.contDiffAt hq), coeffM_comp_swap hx hq, coeffL_comp_swap hx.2.2 hq,
    coeffN_comp_swap hx.2.2 hq, coeffF_comp_swap]; ring

/-- Pre-composing a swapped isotropic coordinate change with `swapCoords` yields a direct change. -/
theorem swapped_to_direct_dir {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {Dtilde : Set (Fin 2 → ℝ)}
    (hsw : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 0) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 1) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 1) q * coordPartialScalar 1 (fun r ↦ φ r 0) q) :
    ∀ r ∈ swapCoords ⁻¹' Dtilde, coordPartialScalar 0 (fun s ↦ (φ ∘ swapCoords) s 1) r = 0 ∧
      coordPartialScalar 1 (fun s ↦ (φ ∘ swapCoords) s 0) r = 0 ∧
      0 < coordPartialScalar 0 (fun s ↦ (φ ∘ swapCoords) s 0) r *
        coordPartialScalar 1 (fun s ↦ (φ ∘ swapCoords) s 1) r := fun r hr ↦ by
  obtain ⟨ha, hb, hc⟩ := hsw (swapCoords r) hr
  refine ⟨(coordPartialScalar_comp_swapCoords (fun s ↦ φ s 1) r).1.trans hb,
    (coordPartialScalar_comp_swapCoords (fun s ↦ φ s 0) r).2.trans ha, ?_⟩
  rw [show (fun s ↦ (φ ∘ swapCoords) s 0) = (fun s ↦ φ s 0) ∘ swapCoords from rfl,
    show (fun s ↦ (φ ∘ swapCoords) s 1) = (fun s ↦ φ s 1) ∘ swapCoords from rfl,
    (coordPartialScalar_comp_swapCoords (fun s ↦ φ s 0) r).1,
    (coordPartialScalar_comp_swapCoords (fun s ↦ φ s 1) r).2, mul_comm]; exact hc

section Swapped1
variable {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
  (hx : IsIsotropicSurfaceOn 1 x D) (hDo : IsOpen Dtilde) (hφ : ContDiffOn ℝ 1 φ Dtilde)
  (hmap : Set.MapsTo φ Dtilde D)
  (hsw : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 0) q = 0 ∧
    coordPartialScalar 1 (fun r ↦ φ r 1) q = 0 ∧
    0 < coordPartialScalar 0 (fun r ↦ φ r 1) q * coordPartialScalar 1 (fun r ↦ φ r 0) q)
include hx hDo hφ hmap hsw
/-- `F̃ = F (∂_1 u) (∂_0 v)` under a swapped isotropic coordinate change. -/
theorem coeffF_comp_swapped {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffF (x ∘ φ) q = coordPartialScalar 1 (fun r ↦ φ r 0) q *
      coordPartialScalar 0 (fun r ↦ φ r 1) q * coeffF x (φ q) := by
  have hφq := (hφ.contDiffAt (hDo.mem_nhds hq)).differentiableAt one_ne_zero
  rw [(coeff_comp_general hx (hmap hq) hφq).2.2, (hsw q hq).1, zero_mul, zero_add,
    mul_comm (coordPartialScalar 0 (fun r ↦ φ r 1) q)]
/-- Preservation of `IsIsotropicCoordsOn` under a swapped isotropic coordinate change. -/
theorem isIsotropicCoordsOn_comp_swapped : IsIsotropicCoordsOn (x ∘ φ) Dtilde := by
  have hiso := isIsotropicCoordsOn_comp_direct hx (hDo.preimage continuous_swapCoords)
    (hφ.comp (contDiff_swapCoords.of_le le_top).contDiffOn (Set.mapsTo_preimage swapCoords Dtilde))
    (fun _ hr ↦ hmap hr) (swapped_to_direct_dir hsw)
  intro q hq; simpa only [Function.comp_assoc, swapCoords_comp_self, Function.comp_id] using
    isIsotropicCoordsOn_comp_swap hiso q (by simpa using hq)
/-- Orientation reversal `unitNormal (x ∘ φ) q = -unitNormal x (φ q)` under a swapped change. -/
theorem unitNormal_comp_swapped {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    unitNormal (x ∘ φ) q = -unitNormal x (φ q) := by
  have hx1 := (hx.contDiffAt (hmap hq)).differentiableAt one_ne_zero
  have hφq := (hφ.contDiffAt (hDo.mem_nhds hq)).differentiableAt one_ne_zero
  rw [unitNormal_isotropic (isIsotropicCoordsOn_comp_swapped hx hDo hφ hmap hsw) hq,
    unitNormal_isotropic hx.2.2 (hmap hq), coeffF_comp_swapped hx hDo hφ hmap hsw hq,
    coordPartial_comp_fin2 hx1 hφq 0, coordPartial_comp_fin2 hx1 hφq 1,
    (hsw q hq).1, (hsw q hq).2.1]
  simp only [zero_smul, zero_add, add_zero, r31Cross_smul_left, r31Cross_smul_right, smul_smul,
    r31Cross_antisymm (coordPartial 1 x (φ q)), smul_neg]
  congr 2; field_simp [left_ne_zero_of_mul (hsw q hq).2.2.ne',
    right_ne_zero_of_mul (hsw q hq).2.2.ne', (hx.2.2 (φ q) (hmap hq)).2.2.ne']
end Swapped1

/-- Preservation of `IsIsotropicSurfaceOn` under a `C^n` swapped isotropic coordinate change. -/
theorem isIsotropicSurfaceOn_comp_swapped {n : WithTop ℕ∞} (hn : (1 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hDo : IsOpen Dtilde) (hφ : ContDiffOn ℝ n φ Dtilde)
    (hmap : Set.MapsTo φ Dtilde D)
    (hsw : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 0) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 1) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 1) q * coordPartialScalar 1 (fun r ↦ φ r 0) q) :
    IsIsotropicSurfaceOn n (x ∘ φ) Dtilde :=
  ⟨hDo, hx.2.1.comp hφ hmap,
    isIsotropicCoordsOn_comp_swapped (hx.of_le hn) hDo (hφ.of_le hn) hmap hsw⟩

private lemma swapped_LMN_aux {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {D Dtilde : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn 2 x D) (hDo : IsOpen Dtilde)
    (hφ : ContDiffOn ℝ 2 φ Dtilde) (hmap : Set.MapsTo φ Dtilde D)
    (hsw : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 0) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 1) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 1) q * coordPartialScalar 1 (fun r ↦ φ r 0) q)
    {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffL (x ∘ φ) q = -(coordPartialScalar 0 (fun r ↦ φ r 1) q ^ 2 * coeffN x (φ q)) ∧
      coeffM (x ∘ φ) q = -(coordPartialScalar 1 (fun r ↦ φ r 0) q *
        coordPartialScalar 0 (fun r ↦ φ r 1) q * coeffM x (φ q)) ∧
      coeffN (x ∘ φ) q = -(coordPartialScalar 1 (fun r ↦ φ r 0) q ^ 2 * coeffL x (φ q)) := by
  have hpsi := hφ.comp (contDiff_swapCoords.of_le le_top).contDiffOn
    (Set.mapsTo_preimage swapCoords Dtilde)
  have hmap' : Set.MapsTo (φ ∘ swapCoords) (swapCoords ⁻¹' Dtilde) D := fun _ hr ↦ hmap hr
  have hDo' := hDo.preimage continuous_swapCoords; have hdir' := swapped_to_direct_dir hsw
  have hsurf := isIsotropicSurfaceOn_comp_direct one_le_two hx hDo' hpsi hmap' hdir'
  have hcomp : x ∘ φ = (x ∘ (φ ∘ swapCoords)) ∘ swapCoords :=
    funext fun r ↦ by simp only [Function.comp_apply, swapCoords_self]
  have hp0 := (coordPartialScalar_comp_swapCoords (fun s ↦ φ s 0) (swapCoords q)).1
  have hp1 := (coordPartialScalar_comp_swapCoords (fun s ↦ φ s 1) (swapCoords q)).2
  have hmem : swapCoords q ∈ swapCoords ⁻¹' Dtilde := by simpa using hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp, coeffL_comp_swap hsurf.2.2 hmem, coeffN_comp_direct hx hDo' hpsi hmap' hdir' hmem,
      show (fun r ↦ (φ ∘ swapCoords) r 1) = (fun s ↦ φ s 1) ∘ swapCoords from rfl, hp1,
      swapCoords_self]; simp
  · rw [hcomp, coeffM_comp_swap hsurf hmem, coeffM_comp_direct hx hDo' hpsi hmap' hdir' hmem,
      show (fun r ↦ (φ ∘ swapCoords) r 0) = (fun s ↦ φ s 0) ∘ swapCoords from rfl,
      show (fun r ↦ (φ ∘ swapCoords) r 1) = (fun s ↦ φ s 1) ∘ swapCoords from rfl, hp0, hp1,
      swapCoords_self]; simp
  · rw [hcomp, coeffN_comp_swap hsurf.2.2 hmem, coeffL_comp_direct hx hDo' hpsi hmap' hdir' hmem,
      show (fun r ↦ (φ ∘ swapCoords) r 0) = (fun s ↦ φ s 0) ∘ swapCoords from rfl, hp0,
      swapCoords_self]; simp

section Swapped2
variable {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
  (hx : IsIsotropicSurfaceOn 2 x D) (hDo : IsOpen Dtilde) (hφ : ContDiffOn ℝ 2 φ Dtilde)
  (hmap : Set.MapsTo φ Dtilde D)
  (hsw : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 0) q = 0 ∧
    coordPartialScalar 1 (fun r ↦ φ r 1) q = 0 ∧
    0 < coordPartialScalar 0 (fun r ↦ φ r 1) q * coordPartialScalar 1 (fun r ↦ φ r 0) q)
include hx hDo hφ hmap hsw
/-- `L̃ = -(∂_0 v)² * N` under a swapped isotropic coordinate change. -/
theorem coeffL_comp_swapped {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffL (x ∘ φ) q = -(coordPartialScalar 0 (fun r ↦ φ r 1) q ^ 2 * coeffN x (φ q)) :=
  (swapped_LMN_aux hx hDo hφ hmap hsw hq).1
/-- `M̃ = -(∂_1 u * ∂_0 v) * M` under a swapped isotropic coordinate change. -/
theorem coeffM_comp_swapped {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffM (x ∘ φ) q = -(coordPartialScalar 1 (fun r ↦ φ r 0) q *
      coordPartialScalar 0 (fun r ↦ φ r 1) q * coeffM x (φ q)) :=
  (swapped_LMN_aux hx hDo hφ hmap hsw hq).2.1
/-- `Ñ = -(∂_1 u)² * L` under a swapped isotropic coordinate change. -/
theorem coeffN_comp_swapped {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    coeffN (x ∘ φ) q = -(coordPartialScalar 1 (fun r ↦ φ r 0) q ^ 2 * coeffL x (φ q)) :=
  (swapped_LMN_aux hx hDo hφ hmap hsw hq).2.2
/-- Negation of `meanCurv` under a swapped isotropic coordinate change. -/
theorem meanCurv_comp_swapped {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    meanCurv (x ∘ φ) q = -meanCurv x (φ q) := by
  have hs := isIsotropicSurfaceOn_comp_swapped one_le_two hx hDo hφ hmap hsw
  rw [meanCurv_isotropic hs.2.2 hq (hs.contDiffAt hq), meanCurv_isotropic hx.2.2 (hmap hq)
    (hx.contDiffAt (hmap hq)), coeffM_comp_swapped hx hDo hφ hmap hsw hq,
    coeffF_comp_swapped (hx.of_le one_le_two) hDo (hφ.of_le one_le_two) hmap hsw hq]
  field_simp [left_ne_zero_of_mul (hsw q hq).2.2.ne',
    right_ne_zero_of_mul (hsw q hq).2.2.ne', (hx.2.2 (φ q) (hmap hq)).2.2.ne']
/-- Invariance of `gaussCurv` under a swapped isotropic coordinate change. -/
theorem gaussCurv_comp_swapped {q : Fin 2 → ℝ} (hq : q ∈ Dtilde) :
    gaussCurv (x ∘ φ) q = gaussCurv x (φ q) := by
  have hs := isIsotropicSurfaceOn_comp_swapped one_le_two hx hDo hφ hmap hsw
  rw [gaussCurv_isotropic hs.2.2 hq (hs.contDiffAt hq), gaussCurv_isotropic hx.2.2 (hmap hq)
    (hx.contDiffAt (hmap hq)), coeffL_comp_swapped hx hDo hφ hmap hsw hq,
    coeffM_comp_swapped hx hDo hφ hmap hsw hq, coeffN_comp_swapped hx hDo hφ hmap hsw hq,
    coeffF_comp_swapped (hx.of_le one_le_two) hDo (hφ.of_le one_le_two) hmap hsw hq]
  field_simp [left_ne_zero_of_mul (hsw q hq).2.2.ne',
    right_ne_zero_of_mul (hsw q hq).2.2.ne', (hx.2.2 (φ q) (hmap hq)).2.2.ne']
end Swapped2
end SwappedTransformation
end CoordinateChanges

section GeneralTypeAndKinds
/-- A surface `x` is of general type on `D` if `H^2 - K ≠ 0` everywhere on `D`. -/
def IsGeneralTypeOn (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ D, meanCurv x p ^ 2 - gaussCurv x p ≠ 0
/-- Definitional unfolding of `IsGeneralTypeOn`. -/
theorem isGeneralTypeOn_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (D : Set (Fin 2 → ℝ)) :
    IsGeneralTypeOn x D = (∀ p ∈ D, meanCurv x p ^ 2 - gaussCurv x p ≠ 0) := rfl
/-- Equivalence unfolding `IsGeneralTypeOn`. -/
@[simp, grind =] theorem isGeneralTypeOn_iff {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} :
    IsGeneralTypeOn x D ↔ ∀ p ∈ D, meanCurv x p ^ 2 - gaussCurv x p ≠ 0 := Iff.rfl
/-- Antitonicity of `IsGeneralTypeOn`. -/
theorem IsGeneralTypeOn.mono {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D D' : Set (Fin 2 → ℝ)}
    (h : IsGeneralTypeOn x D) (hsub : D' ⊆ D) : IsGeneralTypeOn x D' := fun p hp ↦ h p (hsub hp)

/-- On a `C^2` isotropic surface, general type is equivalent to `L ≠ 0` and `N ≠ 0` on `D`. -/
theorem isGeneralTypeOn_iff_coeffL_coeffN_ne_zero {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D)
    (hn : (2 : WithTop ℕ∞) ≤ n) :
    IsGeneralTypeOn x D ↔ ∀ p ∈ D, coeffL x p ≠ 0 ∧ coeffN x p ≠ 0 := by
  refine ⟨fun hgen p hp ↦ ?_, fun hLN p hp ↦ ?_⟩
  · have hne := hgen p hp
    rw [meanCurv_sq_sub_gaussCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hn)] at hne
    exact mul_ne_zero_iff.mp fun h0 ↦ hne (by rw [h0, zero_div])
  · rw [meanCurv_sq_sub_gaussCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hn)]
    exact div_ne_zero (mul_ne_zero (hLN p hp).1 (hLN p hp).2) (pow_ne_zero 2 (hx.2.2 p hp).2.2.ne')

/-- A surface `x` is of the first kind on `D` if `0 < H^2 - K` everywhere on `D`. -/
def IsFirstKindOn (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ D, 0 < meanCurv x p ^ 2 - gaussCurv x p
/-- Definitional unfolding of `IsFirstKindOn`. -/
theorem isFirstKindOn_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (D : Set (Fin 2 → ℝ)) :
    IsFirstKindOn x D = (∀ p ∈ D, 0 < meanCurv x p ^ 2 - gaussCurv x p) := rfl
/-- Equivalence unfolding `IsFirstKindOn`. -/
@[simp, grind =] theorem isFirstKindOn_iff {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} :
    IsFirstKindOn x D ↔ ∀ p ∈ D, 0 < meanCurv x p ^ 2 - gaussCurv x p := Iff.rfl
/-- Antitonicity of `IsFirstKindOn`. -/
theorem IsFirstKindOn.mono {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D D' : Set (Fin 2 → ℝ)}
    (h : IsFirstKindOn x D) (hsub : D' ⊆ D) : IsFirstKindOn x D' := fun p hp ↦ h p (hsub hp)
/-- Every surface of the first kind is of general type. -/
theorem IsFirstKindOn.isGeneralTypeOn {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (h : IsFirstKindOn x D) : IsGeneralTypeOn x D := fun p hp ↦ (h p hp).ne'

/-- On a `C^2` isotropic surface, first kind is equivalent to `0 < L * N` on `D`. -/
theorem isFirstKindOn_iff_coeffL_mul_coeffN_pos {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D)
    (hn : (2 : WithTop ℕ∞) ≤ n) :
    IsFirstKindOn x D ↔ ∀ p ∈ D, 0 < coeffL x p * coeffN x p := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hpos := h p hp; have hF2 := sq_pos_of_pos (hx.2.2 p hp).2.2
    rw [meanCurv_sq_sub_gaussCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hn)] at hpos
    rw [← div_mul_cancel₀ (coeffL x p * coeffN x p) hF2.ne']; exact mul_pos hpos hF2
  · rw [meanCurv_sq_sub_gaussCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hn)]
    exact div_pos (h p hp) (sq_pos_of_pos (hx.2.2 p hp).2.2)

/-- A surface `x` is of the second kind on `D` if `H^2 - K < 0` everywhere on `D`. -/
def IsSecondKindOn (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ D, meanCurv x p ^ 2 - gaussCurv x p < 0
/-- Definitional unfolding of `IsSecondKindOn`. -/
theorem isSecondKindOn_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (D : Set (Fin 2 → ℝ)) :
    IsSecondKindOn x D = (∀ p ∈ D, meanCurv x p ^ 2 - gaussCurv x p < 0) := rfl
/-- Equivalence unfolding `IsSecondKindOn`. -/
@[simp, grind =] theorem isSecondKindOn_iff {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} :
    IsSecondKindOn x D ↔ ∀ p ∈ D, meanCurv x p ^ 2 - gaussCurv x p < 0 := Iff.rfl
/-- Antitonicity of `IsSecondKindOn`. -/
theorem IsSecondKindOn.mono {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D D' : Set (Fin 2 → ℝ)}
    (h : IsSecondKindOn x D) (hsub : D' ⊆ D) : IsSecondKindOn x D' := fun p hp ↦ h p (hsub hp)
/-- Every surface of the second kind is of general type. -/
theorem IsSecondKindOn.isGeneralTypeOn {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (h : IsSecondKindOn x D) : IsGeneralTypeOn x D := fun p hp ↦ (h p hp).ne

/-- On a `C^2` isotropic surface, second kind is equivalent to `L * N < 0` on `D`. -/
theorem isSecondKindOn_iff_coeffL_mul_coeffN_neg {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D)
    (hn : (2 : WithTop ℕ∞) ≤ n) :
    IsSecondKindOn x D ↔ ∀ p ∈ D, coeffL x p * coeffN x p < 0 := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hneg := h p hp; have hF2 := sq_pos_of_pos (hx.2.2 p hp).2.2
    rw [meanCurv_sq_sub_gaussCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hn)] at hneg
    rw [← div_mul_cancel₀ (coeffL x p * coeffN x p) hF2.ne']; exact mul_neg_of_neg_of_pos hneg hF2
  · rw [meanCurv_sq_sub_gaussCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hn)]
    exact div_neg_of_neg_of_pos (h p hp) (sq_pos_of_pos (hx.2.2 p hp).2.2)

private lemma meanCurv_sq_sub_gaussCurv_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    meanCurv (Φ ∘ x) p ^ 2 - gaussCurv (Φ ∘ x) p = meanCurv x p ^ 2 - gaussCurv x p := by
  obtain ⟨A, b, hA, hmap⟩ := hΦ
  rw [meanCurv_comp_lorentzMotion hA hmap, gaussCurv_comp_lorentzMotion ⟨A, b, hA, hmap⟩,
    mul_pow, det_sq_eq_one_of_isLorentzLinear hA, one_mul]

/-- Invariance of `IsGeneralTypeOn` under any Lorentz motion. -/
theorem isGeneralTypeOn_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} :
    IsGeneralTypeOn (Φ ∘ x) D ↔ IsGeneralTypeOn x D := by
  simp only [isGeneralTypeOn_iff, meanCurv_sq_sub_gaussCurv_comp_lorentzMotion hΦ]
/-- Invariance of `IsFirstKindOn` under any Lorentz motion. -/
theorem isFirstKindOn_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} :
    IsFirstKindOn (Φ ∘ x) D ↔ IsFirstKindOn x D := by
  simp only [isFirstKindOn_iff, meanCurv_sq_sub_gaussCurv_comp_lorentzMotion hΦ]
/-- Invariance of `IsSecondKindOn` under any Lorentz motion. -/
theorem isSecondKindOn_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} :
    IsSecondKindOn (Φ ∘ x) D ↔ IsSecondKindOn x D := by
  simp only [isSecondKindOn_iff, meanCurv_sq_sub_gaussCurv_comp_lorentzMotion hΦ]

section KindCoordChange
variable {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
  (hx : IsIsotropicSurfaceOn 2 x D) (hDo : IsOpen Dtilde) (hφ : ContDiffOn ℝ 2 φ Dtilde)
  (hmap : Set.MapsTo φ Dtilde D)
  (hdir : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∧
    coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
    0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q)
include hx hDo hφ hmap hdir
/-- Preservation of `IsGeneralTypeOn` under a direct isotropic coordinate change. -/
theorem isGeneralTypeOn_comp_direct (hgen : IsGeneralTypeOn x D) :
    IsGeneralTypeOn (x ∘ φ) Dtilde := fun q hq ↦ by
  rw [meanCurv_comp_direct hx hDo hφ hmap hdir hq, gaussCurv_comp_direct hx hDo hφ hmap hdir hq]
  exact hgen (φ q) (hmap hq)
/-- Preservation of `IsFirstKindOn` under a direct isotropic coordinate change. -/
theorem isFirstKindOn_comp_direct (hfirst : IsFirstKindOn x D) :
    IsFirstKindOn (x ∘ φ) Dtilde := fun q hq ↦ by
  rw [meanCurv_comp_direct hx hDo hφ hmap hdir hq, gaussCurv_comp_direct hx hDo hφ hmap hdir hq]
  exact hfirst (φ q) (hmap hq)
/-- Preservation of `IsSecondKindOn` under a direct isotropic coordinate change. -/
theorem isSecondKindOn_comp_direct (hsec : IsSecondKindOn x D) :
    IsSecondKindOn (x ∘ φ) Dtilde := fun q hq ↦ by
  rw [meanCurv_comp_direct hx hDo hφ hmap hdir hq, gaussCurv_comp_direct hx hDo hφ hmap hdir hq]
  exact hsec (φ q) (hmap hq)
end KindCoordChange

/-- Preservation of `IsGeneralTypeOn` under `q ↦ ![u (q 0), v (q 1)]`. -/
theorem isGeneralTypeOn_comp_prod {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {u v : ℝ → ℝ} {I J : Set ℝ}
    {D Dtilde : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn 2 x D) (hDo : IsOpen Dtilde)
    (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v J) (hsub : ∀ q ∈ Dtilde, q 0 ∈ I ∧ q 1 ∈ J)
    (hmap : Set.MapsTo (fun q ↦ ![u (q 0), v (q 1)]) Dtilde D)
    (hpos : ∀ q ∈ Dtilde, 0 < deriv u (q 0) * deriv v (q 1)) (hgen : IsGeneralTypeOn x D) :
    IsGeneralTypeOn (x ∘ fun r ↦ ![u (r 0), v (r 1)]) Dtilde :=
  isGeneralTypeOn_comp_direct hx hDo (contDiffOn_prod_coord_map hu hv hsub) hmap
    (prod_dir_hyps hpos) hgen
/-- Preservation of `IsGeneralTypeOn` under `swapCoords`. -/
theorem isGeneralTypeOn_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn 2 x D) (hgen : IsGeneralTypeOn x D) :
    IsGeneralTypeOn (x ∘ swapCoords) (swapCoords ⁻¹' D) := fun q hq ↦ by
  rw [meanCurv_comp_swap hx hq, gaussCurv_comp_swap hx hq, neg_sq]; exact hgen (swapCoords q) hq
/-- Preservation of `IsFirstKindOn` under `swapCoords`. -/
theorem isFirstKindOn_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn 2 x D) (hfirst : IsFirstKindOn x D) :
    IsFirstKindOn (x ∘ swapCoords) (swapCoords ⁻¹' D) := fun q hq ↦ by
  rw [meanCurv_comp_swap hx hq, gaussCurv_comp_swap hx hq, neg_sq]; exact hfirst (swapCoords q) hq
/-- Preservation of `IsSecondKindOn` under `swapCoords`. -/
theorem isSecondKindOn_comp_swap {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn 2 x D) (hsec : IsSecondKindOn x D) :
    IsSecondKindOn (x ∘ swapCoords) (swapCoords ⁻¹' D) := fun q hq ↦ by
  rw [meanCurv_comp_swap hx hq, gaussCurv_comp_swap hx hq, neg_sq]; exact hsec (swapCoords q) hq
/-- Preservation of `IsGeneralTypeOn` under a swapped isotropic coordinate change. -/
theorem isGeneralTypeOn_comp_swapped {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {D Dtilde : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn 2 x D) (hDo : IsOpen Dtilde)
    (hφ : ContDiffOn ℝ 2 φ Dtilde) (hmap : Set.MapsTo φ Dtilde D)
    (hsw : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 0) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 1) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 1) q * coordPartialScalar 1 (fun r ↦ φ r 0) q)
    (hgen : IsGeneralTypeOn x D) : IsGeneralTypeOn (x ∘ φ) Dtilde := fun q hq ↦ by
  rw [meanCurv_comp_swapped hx hDo hφ hmap hsw hq, gaussCurv_comp_swapped hx hDo hφ hmap hsw hq,
    neg_sq]; exact hgen (φ q) (hmap hq)

private lemma isPrincipalCurvature_iff_sq {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) (c : ℝ) :
    IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c ↔
      (c - meanCurv x p) ^ 2 = meanCurv x p ^ 2 - gaussCurv x p := by
  rw [PseudoEuclidean.isPrincipalCurvature_iff, det_shapeOp_sub_smul hdet c]
  constructor <;> intro h <;> linarith

private lemma two_distinct_principal_iff_disc_pos {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    0 < meanCurv x p ^ 2 - gaussCurv x p ↔ ∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧
      IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c₁ ∧
      IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c₂ := by
  constructor
  · intro hpos
    refine ⟨meanCurv x p + Real.sqrt (meanCurv x p ^ 2 - gaussCurv x p),
      meanCurv x p - Real.sqrt (meanCurv x p ^ 2 - gaussCurv x p),
      by linarith [Real.sqrt_pos.mpr hpos], ?_, ?_⟩ <;>
      rw [isPrincipalCurvature_iff_sq hdet] <;> simpa [neg_sq] using Real.sq_sqrt hpos.le
  · rintro ⟨c₁, c₂, hne, hc₁, hc₂⟩; rw [isPrincipalCurvature_iff_sq hdet] at hc₁ hc₂
    by_contra hle; push Not at hle; rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [sq_nonneg (c₁ - meanCurv x p)]
    · rw [heq, sq_eq_zero_iff] at hc₁ hc₂; exact hne (by linarith)

private lemma no_real_principal_iff_disc_neg {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    meanCurv x p ^ 2 - gaussCurv x p < 0 ↔
      ∀ c : ℝ, ¬ IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c := by
  refine ⟨fun hsec c hc ↦ ?_, fun hno ↦ ?_⟩
  · rw [isPrincipalCurvature_iff_sq hdet] at hc; linarith [sq_nonneg (c - meanCurv x p)]
  · by_contra hge; push Not at hge
    apply hno (meanCurv x p + Real.sqrt (meanCurv x p ^ 2 - gaussCurv x p))
    rw [isPrincipalCurvature_iff_sq hdet]; simpa using Real.sq_sqrt hge

/-- First-kind surfaces have two distinct real principal curvatures at every point of `D`. -/
theorem isFirstKindOn_iff_two_distinct_principal {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsLorentzSurfaceOn n x D) :
    IsFirstKindOn x D ↔ ∀ p ∈ D, ∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧
      IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c₁ ∧
      IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c₂ :=
  ⟨fun h p hp ↦ (two_distinct_principal_iff_disc_pos (hx.2.2 p hp)).mp (h p hp),
    fun h p hp ↦ (two_distinct_principal_iff_disc_pos (hx.2.2 p hp)).mpr (h p hp)⟩
/-- Second-kind surfaces have no real principal curvatures at any point of `D`. -/
theorem isSecondKindOn_iff_no_real_principal {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsLorentzSurfaceOn n x D) :
    IsSecondKindOn x D ↔
      ∀ p ∈ D, ∀ c : ℝ, ¬ IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c :=
  ⟨fun h p hp ↦ (no_real_principal_iff_disc_neg (hx.2.2 p hp)).mp (h p hp),
    fun h p hp ↦ (no_real_principal_iff_disc_neg (hx.2.2 p hp)).mpr (h p hp)⟩
/-- General-type surfaces have either two distinct real or no real principal curvatures at each
point of `D`. -/
theorem isGeneralTypeOn_iff_distinct_or_no_real_principal {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsLorentzSurfaceOn n x D) :
    IsGeneralTypeOn x D ↔ ∀ p ∈ D,
      (∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧ IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c₁ ∧
        IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c₂) ∨
      (∀ c : ℝ, ¬ IsPrincipalCurvature minkowskiR31Sign x (unitNormal x) p c) := by
  refine ⟨fun hgen p hp ↦ ?_, fun hor p hp ↦ ?_⟩
  · rcases ne_iff_lt_or_gt.mp (hgen p hp) with hneg | hpos
    · exact Or.inr ((no_real_principal_iff_disc_neg (hx.2.2 p hp)).mp hneg)
    · exact Or.inl ((two_distinct_principal_iff_disc_pos (hx.2.2 p hp)).mp hpos)
  · rcases hor p hp with h1 | h2
    · exact ((two_distinct_principal_iff_disc_pos (hx.2.2 p hp)).mpr h1).ne'
    · exact ((no_real_principal_iff_disc_neg (hx.2.2 p hp)).mpr h2).ne
end GeneralTypeAndKinds

end Papers.arxiv_2111_10599
