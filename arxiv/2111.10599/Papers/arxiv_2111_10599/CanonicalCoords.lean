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

public import Papers.arxiv_2111_10599.CoordChanges

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Canonical Isotropic Coordinates of Lorentz Surfaces in Minkowski 3-Space

Section 3 of Kanchev, Kassabov, and Milousheva (`arXiv:2111.10599`) under standard Lean axioms:
coordinate rectangles, canonical isotropic coordinates, local existence and sign behavior,
uniqueness up to swap/sign/translation, and non-degenerate null curve / pseudo arc-length
characterizations.

## Main declarations

- `IsCoordRectAround`, `IsCanonicalCoordsOn`, `can_coord_exist_signs`, `can_coord_exist`,
  `can_coord_exist_firstKind_both_signs`, `can_coord_exist_secondKind_invariant_signs`,
  `can_coord_uniq`, `isGeneralTypeOn_iff_isotropic_curves_nondegenerate`,
  `isGeneralTypeOn_iff_regular_null_curves_nondegenerate`, `can_coord_iff_natural_param`.

## Source correspondence

- Kanchev, Kassabov, Milousheva (`arXiv:2111.10599`), Section 3 (Definition 3.3, Remark 3.2,
  Theorems 3.1–3.3).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_10599

open PseudoEuclidean (coordPartial coordPartialScalar secondPartial IsPrincipalCurvature)

private lemma contDiffOn_prod_coord_map {n : WithTop ℕ∞} {u v : ℝ → ℝ} {I J : Set ℝ}
    {Dtilde : Set (Fin 2 → ℝ)} (hu : ContDiffOn ℝ n u I) (hv : ContDiffOn ℝ n v J)
    (hsub : ∀ q ∈ Dtilde, q 0 ∈ I ∧ q 1 ∈ J) :
    ContDiffOn ℝ n (fun q : Fin 2 → ℝ ↦ ![u (q 0), v (q 1)]) Dtilde := by
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact hu.comp (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
      fun q hq ↦ (hsub q hq).1
  · exact hv.comp (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
      fun q hq ↦ (hsub q hq).2


section CoordinateRectanglesAndCanonicalCoords
/-- `D` is a coordinate rectangle around `p₀`. -/
def IsCoordRectAround (p₀ : Fin 2 → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  p₀ ∈ D ∧ ∀ p ∈ D,
    (∀ s ∈ Set.uIcc (p₀ 0) (p 0), ![s, p 1] ∈ D ∧ ![s, p₀ 1] ∈ D) ∧
    (∀ t ∈ Set.uIcc (p₀ 1) (p 1), ![p 0, t] ∈ D ∧ ![p₀ 0, t] ∈ D)
/-- Definitional unfolding of `IsCoordRectAround`. -/
theorem isCoordRectAround_def (p₀ : Fin 2 → ℝ) (D : Set (Fin 2 → ℝ)) :
    IsCoordRectAround p₀ D = (p₀ ∈ D ∧ ∀ p ∈ D,
      (∀ s ∈ Set.uIcc (p₀ 0) (p 0), ![s, p 1] ∈ D ∧ ![s, p₀ 1] ∈ D) ∧
      (∀ t ∈ Set.uIcc (p₀ 1) (p 1), ![p 0, t] ∈ D ∧ ![p₀ 0, t] ∈ D)) := rfl
/-- Equivalence unfolding `IsCoordRectAround`. -/
@[simp, grind =] theorem isCoordRectAround_iff {p₀ : Fin 2 → ℝ} {D : Set (Fin 2 → ℝ)} :
    IsCoordRectAround p₀ D ↔ p₀ ∈ D ∧ ∀ p ∈ D,
      (∀ s ∈ Set.uIcc (p₀ 0) (p 0), ![s, p 1] ∈ D ∧ ![s, p₀ 1] ∈ D) ∧
      (∀ t ∈ Set.uIcc (p₀ 1) (p 1), ![p 0, t] ∈ D ∧ ![p₀ 0, t] ∈ D) := Iff.rfl
/-- Base point membership in a coordinate rectangle. -/
theorem IsCoordRectAround.mem_base {p₀ : Fin 2 → ℝ} {D : Set (Fin 2 → ℝ)}
    (h : IsCoordRectAround p₀ D) : p₀ ∈ D := h.1
/-- Points along the horizontal axis segment stay in `D`. -/
theorem IsCoordRectAround.mem_axis_u {p₀ : Fin 2 → ℝ} {D : Set (Fin 2 → ℝ)}
    (h : IsCoordRectAround p₀ D) {p : Fin 2 → ℝ} (hp : p ∈ D) {s : ℝ}
    (hs : s ∈ Set.uIcc (p₀ 0) (p 0)) : ![s, p₀ 1] ∈ D := ((h.2 p hp).1 s hs).2
/-- Points along the vertical axis segment stay in `D`. -/
theorem IsCoordRectAround.mem_axis_v {p₀ : Fin 2 → ℝ} {D : Set (Fin 2 → ℝ)}
    (h : IsCoordRectAround p₀ D) {p : Fin 2 → ℝ} (hp : p ∈ D) {t : ℝ}
    (ht : t ∈ Set.uIcc (p₀ 1) (p 1)) : ![p₀ 0, t] ∈ D := ((h.2 p hp).2 t ht).2

private lemma continuous_mk_left (b : ℝ) : Continuous (fun s : ℝ ↦ ![s, b]) :=
  continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
private lemma continuous_mk_right (a : ℝ) : Continuous (fun t : ℝ ↦ ![a, t]) :=
  continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]

/-- Every coordinate rectangle around `p₀` is preconnected. -/
theorem IsCoordRectAround.isPreconnected {p₀ : Fin 2 → ℝ} {D : Set (Fin 2 → ℝ)}
    (h : IsCoordRectAround p₀ D) : IsPreconnected D := by
  let S : D → Set (Fin 2 → ℝ) := fun p ↦
    ((fun s : ℝ ↦ ![s, p.1 1]) '' Set.uIcc (p₀ 0) (p.1 0)) ∪
      ((fun t : ℝ ↦ ![p₀ 0, t]) '' Set.uIcc (p₀ 1) (p.1 1))
  have hS_pre : ∀ p : D, IsPreconnected (S p) := fun p ↦
    (isPreconnected_Icc.image _ (continuous_mk_left (p.1 1)).continuousOn).union ![p₀ 0, p.1 1]
      ⟨p₀ 0, Set.left_mem_uIcc, rfl⟩ ⟨p.1 1, Set.right_mem_uIcc, rfl⟩
      (isPreconnected_Icc.image _ (continuous_mk_right (p₀ 0)).continuousOn)
  have hD_eq : D = ⋃ p : D, S p := by
    ext q; simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hq ↦ ⟨q, hq, Or.inl ⟨q 0, Set.right_mem_uIcc, (fin2_eq_mk q).symm⟩⟩, ?_⟩
    rintro ⟨p, hp, ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · exact ((h.2 p hp).1 s hs).1
    · exact ((h.2 p hp).2 t ht).2
  rw [hD_eq]; exact isPreconnected_iUnion ⟨p₀, Set.mem_iInter.mpr fun p ↦
    Or.inr ⟨p₀ 1, Set.left_mem_uIcc, (fin2_eq_mk p₀).symm⟩⟩ hS_pre

private lemma mem_ball_fin2_iff {p₀ p : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) :
    p ∈ Metric.ball p₀ r ↔ |p 0 - p₀ 0| < r ∧ |p 1 - p₀ 1| < r := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_two, Real.dist_eq, Real.dist_eq]

/-- Every nonempty open ball `Metric.ball p₀ r` in `Fin 2 → ℝ` is a coordinate rectangle. -/
theorem isCoordRectAround_ball {p₀ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) :
    IsCoordRectAround p₀ (Metric.ball p₀ r) := by
  refine ⟨Metric.mem_ball_self hr, fun p hp ↦ ?_⟩; rw [mem_ball_fin2_iff hr] at hp
  have huIcc : ∀ {a x b : ℝ}, |x - a| < r → b ∈ Set.uIcc a x → |b - a| < r :=
    fun {a x b} hxa hb ↦ by
      have hlt : b ∈ Set.Icc (min a x) (max a x) := hb; rw [abs_sub_lt_iff] at hxa ⊢
      rcases le_total a x with hax | hxa_le <;>
        [rw [min_eq_left hax, max_eq_right hax] at hlt;
         rw [min_eq_right hxa_le, max_eq_left hxa_le] at hlt] <;>
        constructor <;> linarith [hlt.1, hlt.2]
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩⟩ <;> rw [mem_ball_fin2_iff hr]
  · exact ⟨huIcc hp.1 hs, hp.2⟩
  · exact ⟨huIcc hp.1 hs, by simpa using hr⟩
  · exact ⟨hp.1, huIcc hp.2 ht⟩
  · exact ⟨by simpa using hr, huIcc hp.2 ht⟩

/-- `Set.univ` is a coordinate rectangle around any point `p₀`. -/
theorem isCoordRectAround_univ (p₀ : Fin 2 → ℝ) : IsCoordRectAround p₀ Set.univ :=
  ⟨trivial, fun _ _ ↦ ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ ⟨trivial, trivial⟩⟩⟩

/-- The positive quadrant `{p | 0 < p 0 ∧ 0 < p 1}` is a coordinate rectangle around `p₀`. -/
theorem isCoordRectAround_pos_quadrant {p₀ : Fin 2 → ℝ} (hp₀ : 0 < p₀ 0 ∧ 0 < p₀ 1) :
    IsCoordRectAround p₀ {p : Fin 2 → ℝ | 0 < p 0 ∧ 0 < p 1} := by
  refine ⟨hp₀, fun p hp ↦ ?_⟩
  have hpos : ∀ {a x b : ℝ}, 0 < a → 0 < x → b ∈ Set.uIcc a x → 0 < b := fun ha hx hb ↦
    lt_of_lt_of_le (lt_min ha hx) (hb : _ ∈ Set.Icc _ _).1
  exact ⟨fun s hs ↦ ⟨⟨hpos hp₀.1 hp.1 hs, hp.2⟩, ⟨hpos hp₀.1 hp.1 hs, hp₀.2⟩⟩,
    fun t ht ↦ ⟨⟨hp.1, hpos hp₀.2 hp.2 ht⟩, ⟨hp₀.1, hpos hp₀.2 hp.2 ht⟩⟩⟩

/-- Preimage of a coordinate rectangle around `p₀` under `swapCoords`. -/
theorem isCoordRectAround_swapCoords {p₀ : Fin 2 → ℝ} {D : Set (Fin 2 → ℝ)}
    (h : IsCoordRectAround p₀ D) : IsCoordRectAround (swapCoords p₀) (swapCoords ⁻¹' D) := by
  refine ⟨by simpa only [Set.mem_preimage, swapCoords_self] using h.1, fun q hq ↦ ?_⟩
  have hq' := h.2 (swapCoords q) hq; refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · exact ⟨by simpa [swapCoords_def] using (hq'.2 s hs).1,
      by simpa [swapCoords_def] using (hq'.2 s hs).2⟩
  · exact ⟨by simpa [swapCoords_def] using (hq'.1 t ht).1,
      by simpa [swapCoords_def] using (hq'.1 t ht).2⟩

/-- Isotropic coordinates on `D` are canonical with base `p₀` and signs `(ε₁, ε₂)`. -/
def IsCanonicalCoordsOn (n : WithTop ℕ∞) (x : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (D : Set (Fin 2 → ℝ)) (p₀ : Fin 2 → ℝ) (ε₁ ε₂ : ℝ) : Prop :=
  IsIsotropicSurfaceOn n x D ∧ IsGeneralTypeOn x D ∧ p₀ ∈ D ∧ ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
    (∀ u : ℝ, ![u, p₀ 1] ∈ D → coeffL x ![u, p₀ 1] = ε₁) ∧
    (∀ v : ℝ, ![p₀ 0, v] ∈ D → coeffN x ![p₀ 0, v] = ε₂)
/-- Definitional unfolding of `IsCanonicalCoordsOn`. -/
theorem isCanonicalCoordsOn_def (n : WithTop ℕ∞) (x : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (D : Set (Fin 2 → ℝ)) (p₀ : Fin 2 → ℝ) (ε₁ ε₂ : ℝ) :
    IsCanonicalCoordsOn n x D p₀ ε₁ ε₂ =
      (IsIsotropicSurfaceOn n x D ∧ IsGeneralTypeOn x D ∧ p₀ ∈ D ∧ ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
        (∀ u : ℝ, ![u, p₀ 1] ∈ D → coeffL x ![u, p₀ 1] = ε₁) ∧
        (∀ v : ℝ, ![p₀ 0, v] ∈ D → coeffN x ![p₀ 0, v] = ε₂)) := rfl
/-- Equivalence unfolding `IsCanonicalCoordsOn`. -/
@[simp, grind =] theorem isCanonicalCoordsOn_iff {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} :
    IsCanonicalCoordsOn n x D p₀ ε₁ ε₂ ↔
      IsIsotropicSurfaceOn n x D ∧ IsGeneralTypeOn x D ∧ p₀ ∈ D ∧ ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
        (∀ u : ℝ, ![u, p₀ 1] ∈ D → coeffL x ![u, p₀ 1] = ε₁) ∧
        (∀ v : ℝ, ![p₀ 0, v] ∈ D → coeffN x ![p₀ 0, v] = ε₂) := Iff.rfl
/-- Weakening regularity of `IsCanonicalCoordsOn`. -/
theorem IsCanonicalCoordsOn.of_le {m n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) (hmn : m ≤ n) : IsCanonicalCoordsOn m x D p₀ ε₁ ε₂ :=
  ⟨h.1.of_le hmn, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
/-- Restriction of `IsCanonicalCoordsOn` to an open subset `D' ⊆ D` containing `p₀`. -/
theorem IsCanonicalCoordsOn.mono_of_mem {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D D' : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) (hD' : IsOpen D') (hsub : D' ⊆ D) (hp₀ : p₀ ∈ D') :
    IsCanonicalCoordsOn n x D' p₀ ε₁ ε₂ :=
  ⟨h.1.mono hD' hsub, h.2.1.mono hsub, hp₀, h.2.2.2.1, h.2.2.2.2.1,
    fun u hu ↦ h.2.2.2.2.2.1 u (hsub hu), fun v hv ↦ h.2.2.2.2.2.2 v (hsub hv)⟩
/-- Preservation of `IsCanonicalCoordsOn` under any proper Lorentz motion. -/
theorem isCanonicalCoordsOn_comp_properLorentzMotion {n : WithTop ℕ∞}
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hΦ : IsProperLorentzMotion Φ)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) : IsCanonicalCoordsOn n (Φ ∘ x) D p₀ ε₁ ε₂ :=
  ⟨isIsotropicSurfaceOn_comp_lorentzMotion h.1 hΦ.isLorentzMotion,
    (isGeneralTypeOn_comp_lorentzMotion hΦ.isLorentzMotion).mpr h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1,
    fun u hu ↦ by rw [coeffL_comp_properLorentzMotion hΦ]; exact h.2.2.2.2.2.1 u hu,
    fun v hv ↦ by rw [coeffN_comp_properLorentzMotion hΦ]; exact h.2.2.2.2.2.2 v hv⟩
/-- Sign negation of `IsCanonicalCoordsOn` under any non-proper Lorentz motion. -/
theorem isCanonicalCoordsOn_comp_nonProperLorentzMotion {n : WithTop ℕ∞}
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hΦ : IsNonProperLorentzMotion Φ)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) : IsCanonicalCoordsOn n (Φ ∘ x) D p₀ (-ε₁) (-ε₂) :=
  ⟨isIsotropicSurfaceOn_comp_lorentzMotion h.1 hΦ.isLorentzMotion,
    (isGeneralTypeOn_comp_lorentzMotion hΦ.isLorentzMotion).mpr h.2.1, h.2.2.1,
    by simp [h.2.2.2.1], by simp [h.2.2.2.2.1],
    fun u hu ↦ by rw [coeffL_comp_nonProperLorentzMotion hΦ, h.2.2.2.2.2.1 u hu],
    fun v hv ↦ by rw [coeffN_comp_nonProperLorentzMotion hΦ, h.2.2.2.2.2.2 v hv]⟩
/-- Transformation of `IsCanonicalCoordsOn` under `swapCoords`: `(ε₁, ε₂) ↦ (-ε₂, -ε₁)`. -/
theorem isCanonicalCoordsOn_comp_swapCoords {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) :
    IsCanonicalCoordsOn n (x ∘ swapCoords) (swapCoords ⁻¹' D) (swapCoords p₀) (-ε₂) (-ε₁) := by
  refine ⟨isIsotropicSurfaceOn_comp_swap h.1, isGeneralTypeOn_comp_swap (h.1.of_le hn) h.2.1,
    by simpa only [Set.mem_preimage, swapCoords_self] using h.2.2.1,
    by simp [h.2.2.2.2.1], by simp [h.2.2.2.1], fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hu' : swapCoords ![u, swapCoords p₀ 1] ∈ D := hu
    rw [coeffL_comp_swap h.1.2.2 hu']
    simp only [swapCoords_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h.2.2.2.2.2.2 u (by simpa [swapCoords_def] using hu')]
  · have hv' : swapCoords ![swapCoords p₀ 0, v] ∈ D := hv
    rw [coeffN_comp_swap h.1.2.2 hv']
    simp only [swapCoords_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h.2.2.2.2.2.1 v (by simpa [swapCoords_def] using hv')]

private lemma eq_const_on_uIcc_of_deriv_zero {g : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn g (Set.uIcc a b)) (hd : ∀ t ∈ Set.uIcc a b, deriv g t = 0)
    (hdiff : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ g t) : g b = g a := by
  rcases eq_or_ne a b with rfl | hab; · rfl
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hsub : Set.Icc a b ⊆ Set.uIcc a b := by rw [Set.uIcc_of_le hlt.le]
    obtain ⟨c, hcI, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt (hc.mono hsub)
      fun t ht ↦ (hdiff t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
    rw [hd c (hsub ⟨hcI.1.le, hcI.2.le⟩)] at hslope
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  · have hsub : Set.Icc b a ⊆ Set.uIcc a b := by rw [Set.uIcc_of_ge hgt.le]
    obtain ⟨c, hcI, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt (hc.mono hsub)
      fun t ht ↦ (hdiff t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
    rw [hd c (hsub ⟨hcI.1.le, hcI.2.le⟩)] at hslope
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
      (sub_ne_zero.mpr hgt.ne'))).symm

private lemma differentiableAt_slice_fin2 {f : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)}
    (hDo : IsOpen D) (hf : ContDiffOn ℝ 1 f D) (i : Fin 2) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update p i t)) (p i) :=
  ((hf.contDiffAt (hDo.mem_nhds hp)).differentiableAt one_ne_zero).comp_update i

private lemma slice_const_along_0 {f : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)} (hDo : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (h0 : ∀ q ∈ D, coordPartialScalar 0 f q = 0) {a b v : ℝ}
    (hmem : ∀ s ∈ Set.uIcc a b, ![s, v] ∈ D) : f ![b, v] = f ![a, v] := by
  have heq : ∀ s : ℝ, (fun t ↦ f ![t, v]) = fun t ↦ f (Function.update ![s, v] 0 t) :=
    fun s ↦ funext fun t ↦ by simp [update_fin2_zero]
  exact eq_const_on_uIcc_of_deriv_zero (g := fun s ↦ f ![s, v])
    (hf.continuousOn.comp (continuous_mk_left v).continuousOn fun s hs ↦ hmem s hs)
    (fun s hs ↦ by
      have h := h0 ![s, v] (hmem s hs); rw [PseudoEuclidean.coordPartialScalar_def] at h
      simpa [heq s] using h)
    (fun s hs ↦ by simpa [heq s] using differentiableAt_slice_fin2 hDo hf 0 (hmem s hs))

private lemma slice_const_along_1 {f : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)} (hDo : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (h1 : ∀ q ∈ D, coordPartialScalar 1 f q = 0) {u a b : ℝ}
    (hmem : ∀ t ∈ Set.uIcc a b, ![u, t] ∈ D) : f ![u, b] = f ![u, a] := by
  have heq : ∀ t : ℝ, (fun s ↦ f ![u, s]) = fun s ↦ f (Function.update ![u, t] 1 s) :=
    fun t ↦ funext fun s ↦ by simp [update_fin2_one]
  exact eq_const_on_uIcc_of_deriv_zero (g := fun t ↦ f ![u, t])
    (hf.continuousOn.comp (continuous_mk_right u).continuousOn fun t ht ↦ hmem t ht)
    (fun t ht ↦ by
      have h := h1 ![u, t] (hmem t ht); rw [PseudoEuclidean.coordPartialScalar_def] at h
      simpa [heq t] using h)
    (fun t ht ↦ by simpa [heq t] using differentiableAt_slice_fin2 hDo hf 1 (hmem t ht))

/-- For a `C^3` surface with constant mean curvature on a coordinate rectangle `D` around `p₀`,
canonicity is independent of the choice of base point `p₁ ∈ D`. -/
theorem isCanonicalCoordsOn_independent_of_base_of_const_meanCurv {n : WithTop ℕ∞}
    (hn : (3 : WithTop ℕ∞) ≤ n) {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    {p₀ p₁ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} (h : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂)
    (hrect : IsCoordRectAround p₀ D) (hH : ∃ c : ℝ, ∀ p ∈ D, meanCurv x p = c)
    (hp₁ : p₁ ∈ D) : IsCanonicalCoordsOn n x D p₁ ε₁ ε₂ := by
  obtain ⟨c, hc⟩ := hH; have hcod := satisfiesCodazziEqOn_of_isotropic h.1 hn
  have h12 : (1 : WithTop ℕ∞) + 2 ≤ n := le_trans (by decide) hn
  have hMF : ∀ q ∈ D, coeffM x q / coeffF x q = c := fun q hq ↦ by
    rw [← meanCurv_isotropic h.1.2.2 hq ((h.1.contDiffAt hq).of_le (le_trans (by decide) hn)),
      hc q hq]
  have hLv0 : ∀ q ∈ D, coordPartialScalar 1 (coeffL x) q = 0 := fun q hq ↦ by
    rw [(hcod q hq).1, PseudoEuclidean.coordPartialScalar_congr_of_nhds
      (Filter.eventually_of_mem (h.1.1.mem_nhds hq) hMF),
      PseudoEuclidean.coordPartialScalar_const, mul_zero]
  have hNu0 : ∀ q ∈ D, coordPartialScalar 0 (coeffN x) q = 0 := fun q hq ↦ by
    rw [(hcod q hq).2, PseudoEuclidean.coordPartialScalar_congr_of_nhds
      (Filter.eventually_of_mem (h.1.1.mem_nhds hq) hMF),
      PseudoEuclidean.coordPartialScalar_const, mul_zero]
  refine ⟨h.1, h.2.1, hp₁, h.2.2.2.1, h.2.2.2.2.1, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hmem : ∀ t ∈ Set.uIcc (p₀ 1) (p₁ 1), ![u, t] ∈ D :=
      fun t ht ↦ by simpa using ((hrect.2 ![u, p₁ 1] hu).2 t ht).1
    exact (slice_const_along_1 h.1.1 (contDiffOn_coeffL h.1 h12) hLv0 hmem).trans
      (h.2.2.2.2.2.1 u (hmem (p₀ 1) Set.left_mem_uIcc))
  · have hmem : ∀ s ∈ Set.uIcc (p₀ 0) (p₁ 0), ![s, v] ∈ D :=
      fun s hs ↦ by simpa using ((hrect.2 ![p₁ 0, v] hv).1 s hs).1
    exact (slice_const_along_0 h.1.1 (contDiffOn_coeffN h.1 h12) hNu0 hmem).trans
      (h.2.2.2.2.2.2 v (hmem (p₀ 0) Set.left_mem_uIcc))
end CoordinateRectanglesAndCanonicalCoords

section Existence
private lemma uIcc_subset_ball {a b r : ℝ} (ha : a ∈ Metric.ball a r) (hb : b ∈ Metric.ball a r) :
    Set.uIcc a b ⊆ Metric.ball a r := fun s hs ↦ by
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ha hb ⊢
  have h1 : min a b ≤ s ∧ s ≤ max a b := hs
  rcases le_total a b with h | h <;>
    [rw [min_eq_left h, max_eq_right h] at h1; rw [min_eq_right h, max_eq_left h] at h1] <;>
    constructor <;> linarith

private lemma hasDerivAt_const_add_intervalIntegral_ball {w : ℝ → ℝ} {a c δ u : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn w (Metric.ball a δ)) (hu : u ∈ Metric.ball a δ) :
    HasDerivAt (fun t ↦ c + ∫ s in a..t, w s) (w u) u := by
  let r' : ℝ := (|u - a| + δ) / 2
  have hu_lt : |u - a| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hr'_pos : 0 < r' := by dsimp [r']; linarith [abs_nonneg (u - a)]
  have hr'_lt : r' < δ := by dsimp [r']; linarith
  let w' : ℝ → ℝ := fun t ↦ w (max (a - r') (min (a + r') t))
  have hw'_cont : Continuous w' :=
    hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun t ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [le_max_left (a - r') (min (a + r') t),
        max_le (by linarith : a - r' ≤ a + r') (min_le_left (a + r') t)]
  have hw'_eq : ∀ t ∈ Metric.ball a r', w' t = w t := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    simp only [w', min_eq_right (by linarith : t ≤ a + r'), max_eq_right (by linarith : a - r' ≤ t)]
  have hur' : u ∈ Metric.ball a r' := by rw [Metric.mem_ball, Real.dist_eq]; dsimp [r']; linarith
  have hev : (fun t ↦ c + ∫ s in a..t, w s) =ᶠ[𝓝 u] (fun t ↦ c + ∫ s in a..t, w' s) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hur') fun t ht ↦
      congrArg (c + ·) (intervalIntegral.integral_congr fun s hs ↦
        (hw'_eq s (uIcc_subset_ball (Metric.mem_ball_self hr'_pos) ht hs)).symm)
  have hd := ((hw'_cont.integral_hasStrictDerivAt a u).hasDerivAt).const_add c
  rw [hw'_eq u hur'] at hd; exact hd.congr_of_eventuallyEq hev

private lemma contDiffOn_sqrt_abs_ne_zero {m : WithTop ℕ∞} {f : ℝ → ℝ} {I : Set ℝ}
    (hIo : IsOpen I) (hf : ContDiffOn ℝ m f I) (hne : ∀ s ∈ I, f s ≠ 0) :
    ContDiffOn ℝ m (fun s ↦ Real.sqrt |f s|) I := fun s hs ↦ by
  have ha := hf.contDiffAt (hIo.mem_nhds hs)
  rcases lt_or_gt_of_ne (hne s hs) with hneg | hpos
  · exact ((ha.neg.sqrt (neg_ne_zero.mpr (hne s hs))).congr_of_eventuallyEq
      ((ha.continuousAt.eventually (isOpen_Iio.mem_nhds hneg)).mono fun t ht ↦
        show Real.sqrt |f t| = Real.sqrt (-f t) from by rw [abs_of_neg ht])).contDiffWithinAt
  · exact ((ha.sqrt (hne s hs)).congr_of_eventuallyEq
      ((ha.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)).mono fun t ht ↦
        show Real.sqrt |f t| = Real.sqrt (f t) from by rw [abs_of_pos ht])).contDiffWithinAt

private lemma contDiffOn_integral_of_ball {k : ℕ∞} (hk : 2 ≤ k) {a δ : ℝ} (c : ℝ) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf_cd : ∀ (m : WithTop ℕ∞), m + 2 ≤ ↑(k + 1) →
      ContDiffOn ℝ m f (Metric.ball a δ)) (hne : ∀ s ∈ Metric.ball a δ, f s ≠ 0) :
    ContDiffOn ℝ (↑k) (fun t ↦ c + ∫ s in a..t, Real.sqrt |f s|) (Metric.ball a δ) := by
  have hk2 : (2 : WithTop ℕ∞) ≤ ↑(k + 1) := WithTop.coe_le_coe.mpr (le_trans hk le_self_add)
  have hw_cont : ContinuousOn (fun s ↦ Real.sqrt |f s|) (Metric.ball a δ) := fun s hs ↦
    (Real.continuous_sqrt.comp continuous_abs).continuousAt.comp_continuousWithinAt
      ((hf_cd 0 (by simpa using hk2)).continuousOn s hs)
  have hdiff : DifferentiableOn ℝ (fun t ↦ c + ∫ s in a..t, Real.sqrt |f s|) (Metric.ball a δ) :=
    fun t ht ↦ (hasDerivAt_const_add_intervalIntegral_ball hδ hw_cont ht).differentiableAt
      |>.differentiableWithinAt
  have hdeq : Set.EqOn (deriv fun t ↦ c + ∫ s in a..t, Real.sqrt |f s|)
      (fun s ↦ Real.sqrt |f s|) (Metric.ball a δ) :=
    fun t ht ↦ (hasDerivAt_const_add_intervalIntegral_ball hδ hw_cont ht).deriv
  cases k with
  | top =>
    change ContDiffOn ℝ ∞ _ (Metric.ball a δ)
    rw [contDiffOn_infty_iff_deriv_of_isOpen Metric.isOpen_ball]
    exact ⟨hdiff, (contDiffOn_sqrt_abs_ne_zero Metric.isOpen_ball (hf_cd ∞ (by simp)) hne).congr
      fun t ht ↦ hdeq ht⟩
  | coe n =>
    have hn2 : 2 ≤ n := by exact_mod_cast hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    change ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) _ (Metric.ball a δ)
    rw [contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball]
    refine ⟨hdiff, fun h ↦ absurd h WithTop.coe_ne_top,
      (contDiffOn_sqrt_abs_ne_zero Metric.isOpen_ball (hf_cd m ?_) hne).congr fun t ht ↦
        hdeq ht⟩
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : m + 2 ≤ m + 1 + 1) :
      (m : ℕ∞) + 2 ≤ ↑(m + 1) + 1)

private lemma same_sign_on_ball_ne_zero {f : ℝ → ℝ} {a δ s : ℝ}
    (hc : ContinuousOn f (Metric.ball a δ)) (hne : ∀ t ∈ Metric.ball a δ, f t ≠ 0)
    (hs : s ∈ Metric.ball a δ) (ha : a ∈ Metric.ball a δ) :
    (0 < f a → 0 < f s) ∧ (f a < 0 → f s < 0) := by
  have hsub := uIcc_subset_ball ha hs; have hiv := intermediate_value_uIcc (hc.mono hsub)
  refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩ <;> by_contra hle <;> push Not at hle
  · obtain ⟨c, hm, h0⟩ := hiv ⟨min_le_iff.mpr (Or.inr hle), le_max_iff.mpr (Or.inl hp.le)⟩
    exact hne c (hsub hm) h0
  · obtain ⟨c, hm, h0⟩ := hiv ⟨min_le_iff.mpr (Or.inl hn.le), le_max_iff.mpr (Or.inr hle)⟩
    exact hne c (hsub hm) h0

private lemma exist_axis_integral_homeo {k : ℕ∞} (hk : 2 ≤ k) {a c δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf_cd : ∀ (m : WithTop ℕ∞), m + 2 ≤ ↑(k + 1) →
      ContDiffOn ℝ m f (Metric.ball a δ)) (hne : ∀ s ∈ Metric.ball a δ, f s ≠ 0) :
    ∃ Θ : OpenPartialHomeomorph ℝ ℝ,
      (Θ : ℝ → ℝ) = (fun t ↦ c + ∫ s in a..t, Real.sqrt |f s|) ∧ a ∈ Θ.source ∧
      Θ.source ⊆ Metric.ball a δ ∧ ContDiffOn ℝ (↑k) Θ.symm Θ.target ∧ c ∈ Θ.target ∧
      (∀ y ∈ Θ.target, deriv Θ.symm y = 1 / Real.sqrt |f (Θ.symm y)| ∧ 0 < deriv Θ.symm y) ∧
      Θ.symm c = a := by
  have hk2 : (2 : WithTop ℕ∞) ≤ ↑(k + 1) := WithTop.coe_le_coe.mpr (le_trans hk le_self_add)
  have hk1 : (1 : WithTop ℕ∞) ≤ ↑k := le_trans one_le_two (WithTop.coe_le_coe.mpr hk)
  have hk0 : (↑k : WithTop ℕ∞) ≠ 0 := by rintro h; rw [h] at hk1; norm_num at hk1
  let w : ℝ → ℝ := fun s ↦ Real.sqrt |f s|
  have hw_cont : ContinuousOn w (Metric.ball a δ) := (Real.continuous_sqrt.comp
    continuous_abs).continuousOn.comp (hf_cd 0 (by simpa using hk2)).continuousOn
    fun _ _ ↦ Set.mem_univ _
  have hw_pos : ∀ s ∈ Metric.ball a δ, 0 < w s :=
    fun s hs ↦ Real.sqrt_pos.mpr (abs_pos.mpr (hne s hs))
  let E0 : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ w a * t, invFun := fun t ↦ t / w a
      left_inv := fun _ ↦ mul_div_cancel_left₀ _ (hw_pos a (Metric.mem_ball_self hδ)).ne'
      right_inv := fun _ ↦ mul_div_cancel₀ _ (hw_pos a (Metric.mem_ball_self hδ)).ne'
      map_add' := mul_add (w a), map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_id.div_const (w a) }
  have hfe : (E0 : ℝ →L[ℝ] ℝ) = fderiv ℝ (fun t ↦ c + ∫ s in a..t, w s) a := by
    ext; simp [E0, (hasDerivAt_const_add_intervalIntegral_ball hδ hw_cont
      (Metric.mem_ball_self hδ)).hasFDerivAt.fderiv, smul_eq_mul, mul_comm]
  obtain ⟨Θ, hΘ_eq, hΘ_src, hΘ_sub, hΘ_cd⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (contDiffOn_integral_of_ball hk c hδ hf_cd hne) Metric.isOpen_ball (Metric.mem_ball_self hδ)
    hk1 hfe
  refine ⟨Θ, hΘ_eq, hΘ_src, hΘ_sub, hΘ_cd,
    by simpa [hΘ_eq, intervalIntegral.integral_same] using Θ.map_source hΘ_src, fun y hy ↦ ?_, ?_⟩
  · have hsy := hΘ_sub (Θ.map_target hy)
    have hd_comp := (@hasDerivAt_const_add_intervalIntegral_ball w a c δ (Θ.symm y) hδ hw_cont
      hsy).comp y ((hΘ_cd.contDiffAt (Θ.open_target.mem_nhds hy)).differentiableAt hk0).hasDerivAt
    have hev : id =ᶠ[𝓝 y] (fun t ↦ c + ∫ s in a..t, w s) ∘ Θ.symm :=
      Filter.eventually_of_mem (Θ.open_target.mem_nhds hy) fun z hz ↦ by
        change z = c + ∫ s in a..Θ.symm z, Real.sqrt |f s|
        rw [← congrFun hΘ_eq (Θ.symm z)]; exact (Θ.right_inv hz).symm
    have hid := (hd_comp.congr_of_eventuallyEq hev).unique (hasDerivAt_id y)
    have hdeq : deriv Θ.symm y = 1 / w (Θ.symm y) :=
      eq_div_of_mul_eq (hw_pos _ hsy).ne' (by linarith)
    exact ⟨hdeq, hdeq ▸ div_pos one_pos (hw_pos _ hsy)⟩
  · have ha_eq : Θ a = c := by rw [hΘ_eq]; simp
    have hinv := Θ.left_inv hΘ_src; rw [ha_eq] at hinv; exact hinv

private lemma continuous_diag_fin2 (a b : ℝ) :
    Continuous (fun w : Fin 2 → ℝ ↦ ![a * w 0, b * w 1]) := continuous_pi fun i ↦ by
  fin_cases i <;> [exact continuous_const.mul (continuous_apply 0);
    exact continuous_const.mul (continuous_apply 1)]

private lemma fderiv_prod_isInvertible {u v : ℝ → ℝ} {q : Fin 2 → ℝ}
    (hu : DifferentiableAt ℝ u (q 0)) (hv : DifferentiableAt ℝ v (q 1))
    (ha : deriv u (q 0) ≠ 0) (hb : deriv v (q 1) ≠ 0) :
    (fderiv ℝ (fun r : Fin 2 → ℝ ↦ ![u (r 0), v (r 1)]) q).IsInvertible := by
  let a := deriv u (q 0); let b := deriv v (q 1)
  let E : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w ↦ ![a * w 0, b * w 1], invFun := fun w ↦ ![a⁻¹ * w 0, b⁻¹ * w 1]
      left_inv := fun w ↦ by ext i; fin_cases i <;>
        [simpa using inv_mul_cancel_left₀ ha (w 0); simpa using inv_mul_cancel_left₀ hb (w 1)]
      right_inv := fun w ↦ by ext i; fin_cases i <;>
        [simpa using mul_inv_cancel_left₀ ha (w 0); simpa using mul_inv_cancel_left₀ hb (w 1)]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
      continuous_toFun := continuous_diag_fin2 a b
      continuous_invFun := continuous_diag_fin2 a⁻¹ b⁻¹ }
  refine ⟨E, (hasFDerivAt_pi'' fun i ↦ by
    fin_cases i
    · refine (hu.hasDerivAt.hasFDerivAt.comp q (ContinuousLinearMap.proj 0 :
        (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_; ext w; simp [E, a, smul_eq_mul, mul_comm]
    · refine (hv.hasDerivAt.hasFDerivAt.comp q (ContinuousLinearMap.proj 1 :
        (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_; ext w; simp [E, b, smul_eq_mul, mul_comm]
    ).fderiv.symm⟩

private lemma sign_div_sqrt_abs {f : ℝ → ℝ} {a s δ : ℝ} (hc : ContinuousOn f (Metric.ball a δ))
    (hne : ∀ t ∈ Metric.ball a δ, f t ≠ 0) (hs : s ∈ Metric.ball a δ) (ha : a ∈ Metric.ball a δ) :
    (1 / Real.sqrt |f s|) ^ 2 * f s = if 0 < f a then 1 else -1 := by
  have hsign := same_sign_on_ball_ne_zero hc hne hs ha
  rw [div_pow, one_pow, Real.sq_sqrt (abs_nonneg _), one_div_mul_eq_div]
  split_ifs with h0
  · rw [abs_of_pos (hsign.1 h0), div_self (hsign.1 h0).ne']
  · have hlt := lt_of_le_of_ne (not_lt.mp h0) (hne a ha)
    rw [abs_of_neg (hsign.2 hlt), div_neg_eq_neg_div, div_self (hsign.2 hlt).ne]

/-- Local existence of canonical isotropic coordinates around `p₀` with explicit sign
preservation. -/
theorem can_coord_exist_signs {k : ℕ∞} (hk : 2 ≤ k) {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn (↑(k + 1)) x D)
    (hgen : IsGeneralTypeOn x D) {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ D) (q₀ : Fin 2 → ℝ) :
    ∃ Dtilde : Set (Fin 2 → ℝ), ∃ φ : (Fin 2 → ℝ) → Fin 2 → ℝ, ∃ ε₁ ε₂ : ℝ,
      IsOpen Dtilde ∧ IsCoordRectAround q₀ Dtilde ∧ ContDiffOn ℝ (↑k) φ Dtilde ∧
      Set.MapsTo φ Dtilde D ∧ φ q₀ = p₀ ∧ (∀ q ∈ Dtilde, (fderiv ℝ φ q).IsInvertible) ∧
      IsCanonicalCoordsOn (↑k) (x ∘ φ) Dtilde q₀ ε₁ ε₂ ∧
      (ε₁ = 1 ↔ 0 < coeffL x p₀) ∧ (ε₂ = 1 ↔ 0 < coeffN x p₀) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hx.1 p₀ hp₀
  have hmem_u : ∀ s ∈ Metric.ball (p₀ 0) δ, ![s, p₀ 1] ∈ D := fun s hs ↦
    hball ((mem_ball_fin2_iff hδ).mpr ⟨by simpa [Real.dist_eq] using hs, by simpa using hδ⟩)
  have hmem_v : ∀ t ∈ Metric.ball (p₀ 1) δ, ![p₀ 0, t] ∈ D := fun t ht ↦
    hball ((mem_ball_fin2_iff hδ).mpr ⟨by simpa using hδ, by simpa [Real.dist_eq] using ht⟩)
  have hk2 : (2 : WithTop ℕ∞) ≤ ↑(k + 1) := WithTop.coe_le_coe.mpr (le_trans hk le_self_add)
  have hk2' : (2 : WithTop ℕ∞) ≤ ↑k := WithTop.coe_le_coe.mpr hk
  have hk1 : (1 : WithTop ℕ∞) ≤ ↑k := le_trans one_le_two hk2'
  have hk0 : (↑k : WithTop ℕ∞) ≠ 0 := by rintro h; rw [h] at hk1; norm_num at hk1
  have hLN := (isGeneralTypeOn_iff_coeffL_coeffN_ne_zero hx hk2).mp hgen
  let fL : ℝ → ℝ := fun s ↦ coeffL x ![s, p₀ 1]; let fN : ℝ → ℝ := fun t ↦ coeffN x ![p₀ 0, t]
  have hfL_cd : ∀ (m : WithTop ℕ∞), m + 2 ≤ ↑(k + 1) →
      ContDiffOn ℝ m fL (Metric.ball (p₀ 0) δ) := fun m hm ↦ (contDiffOn_coeffL hx hm).comp
    (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiffOn_id; exact contDiffOn_const])
    hmem_u
  have hfN_cd : ∀ (m : WithTop ℕ∞), m + 2 ≤ ↑(k + 1) →
      ContDiffOn ℝ m fN (Metric.ball (p₀ 1) δ) := fun m hm ↦ (contDiffOn_coeffN hx hm).comp
    (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_id])
    hmem_v
  obtain ⟨Θu, _, _, hΘu_sub, hΘu_cd, hq0_tu, hdu_inv, hΘu_c⟩ := exist_axis_integral_homeo hk
    (c := q₀ 0) hδ hfL_cd fun s hs ↦ (hLN _ (hmem_u s hs)).1
  obtain ⟨Θv, _, _, hΘv_sub, hΘv_cd, hq0_tv, hdv_inv, hΘv_c⟩ := exist_axis_integral_homeo hk
    (c := q₀ 1) hδ hfN_cd fun t ht ↦ (hLN _ (hmem_v t ht)).2
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp Θu.open_target (q₀ 0) hq0_tu
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp Θv.open_target (q₀ 1) hq0_tv
  let r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  let Dtilde : Set (Fin 2 → ℝ) := Metric.ball q₀ r
  let φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun q ↦ ![Θu.symm (q 0), Θv.symm (q 1)]
  have hq_tu : ∀ q ∈ Dtilde, q 0 ∈ Θu.target := fun q hq ↦ hball₁ (by
    rw [mem_ball_fin2_iff hr] at hq
    rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hq.1 (min_le_left _ _))
  have hq_tv : ∀ q ∈ Dtilde, q 1 ∈ Θv.target := fun q hq ↦ hball₂ (by
    rw [mem_ball_fin2_iff hr] at hq
    rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hq.2 (min_le_right _ _))
  have hφ_map : Set.MapsTo φ Dtilde D := fun q hq ↦ hball ((mem_ball_fin2_iff hδ).mpr ⟨by
    simpa [φ, Metric.mem_ball, Real.dist_eq] using hΘu_sub (Θu.map_target (hq_tu q hq)), by
    simpa [φ, Metric.mem_ball, Real.dist_eq] using hΘv_sub (Θv.map_target (hq_tv q hq))⟩)
  have hpos_prod : ∀ q ∈ Dtilde, 0 < deriv Θu.symm (q 0) * deriv Θv.symm (q 1) :=
    fun q hq ↦ mul_pos (hdu_inv (q 0) (hq_tu q hq)).2 (hdv_inv (q 1) (hq_tv q hq)).2
  have hsub_prod : ∀ q ∈ Dtilde, q 0 ∈ Θu.target ∧ q 1 ∈ Θv.target :=
    fun q hq ↦ ⟨hq_tu q hq, hq_tv q hq⟩
  have hx2 := hx.of_le hk2; have hm0 : (0 : WithTop ℕ∞) + 2 ≤ ↑(k + 1) := by simpa using hk2
  let ε₁ : ℝ := if 0 < coeffL x p₀ then 1 else -1
  let ε₂ : ℝ := if 0 < coeffN x p₀ then 1 else -1
  refine ⟨Dtilde, φ, ε₁, ε₂, Metric.isOpen_ball, isCoordRectAround_ball hr,
    contDiffOn_prod_coord_map (hΘu_cd.mono hball₁) (hΘv_cd.mono hball₂) fun q hq ↦ ⟨by
      rw [mem_ball_fin2_iff hr] at hq; rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hq.1 (min_le_left _ _), by
      rw [mem_ball_fin2_iff hr] at hq; rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hq.2 (min_le_right _ _)⟩,
    hφ_map, by ext i; fin_cases i <;> [exact hΘu_c; exact hΘv_c],
    fun q hq ↦ fderiv_prod_isInvertible
      ((hΘu_cd.contDiffAt (Θu.open_target.mem_nhds (hq_tu q hq))).differentiableAt hk0)
      ((hΘv_cd.contDiffAt (Θv.open_target.mem_nhds (hq_tv q hq))).differentiableAt hk0)
      (hdu_inv (q 0) (hq_tu q hq)).2.ne' (hdv_inv (q 1) (hq_tv q hq)).2.ne',
    ⟨isIsotropicSurfaceOn_comp_prod hk1 (hx.of_le (WithTop.coe_le_coe.mpr le_self_add))
        Metric.isOpen_ball (hΘu_cd.mono fun _ h ↦ h) (hΘv_cd.mono fun _ h ↦ h)
        hsub_prod hφ_map hpos_prod,
      isGeneralTypeOn_comp_prod hx2 Metric.isOpen_ball
        ((hΘu_cd.mono fun _ h ↦ h).of_le hk2') ((hΘv_cd.mono fun _ h ↦ h).of_le hk2')
        hsub_prod hφ_map hpos_prod hgen,
      Metric.mem_ball_self hr, by simp only [ε₁]; split_ifs <;> norm_num,
      by simp only [ε₂]; split_ifs <;> norm_num, fun u hu ↦ ?_, fun v hv ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [φ]
    rw [coeffL_comp_prod hx2 Metric.isOpen_ball ((hΘu_cd.mono fun _ h ↦ h).of_le hk2')
      ((hΘv_cd.mono fun _ h ↦ h).of_le hk2') hsub_prod hφ_map hpos_prod hu]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hΘv_c]
    rw [show coeffL x ![Θu.symm u, p₀ 1] = fL (Θu.symm u) from rfl,
      (hdu_inv u (by simpa using hq_tu ![u, q₀ 1] hu)).1]
    have hL0 : coeffL x p₀ = fL (p₀ 0) := congrArg (coeffL x) (fin2_eq_mk p₀)
    simpa [ε₁, ← hL0] using
      sign_div_sqrt_abs (hfL_cd 0 hm0).continuousOn (fun s hs ↦ (hLN _ (hmem_u s hs)).1)
        (hΘu_sub (Θu.map_target (hq_tu ![u, q₀ 1] hu))) (Metric.mem_ball_self hδ)
  · dsimp only [φ]
    rw [coeffN_comp_prod hx2 Metric.isOpen_ball ((hΘu_cd.mono fun _ h ↦ h).of_le hk2')
      ((hΘv_cd.mono fun _ h ↦ h).of_le hk2') hsub_prod hφ_map hpos_prod hv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hΘu_c]
    rw [show coeffN x ![p₀ 0, Θv.symm v] = fN (Θv.symm v) from rfl,
      (hdv_inv v (by simpa using hq_tv ![q₀ 0, v] hv)).1]
    have hN0 : coeffN x p₀ = fN (p₀ 1) := congrArg (coeffN x) (fin2_eq_mk p₀)
    simpa [ε₂, ← hN0] using
      sign_div_sqrt_abs (hfN_cd 0 hm0).continuousOn (fun t ht ↦ (hLN _ (hmem_v t ht)).2)
        (hΘv_sub (Θv.map_target (hq_tv ![q₀ 0, v] hv))) (Metric.mem_ball_self hδ)
  · simp only [ε₁]; split_ifs with h0 <;>
      [simp [h0]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h0⟩]
  · simp only [ε₂]; split_ifs with h0 <;>
      [simp [h0]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h0⟩]

/-- Local existence of canonical isotropic coordinates around `p₀`. -/
theorem can_coord_exist {k : ℕ∞} (hk : 2 ≤ k) {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn (↑(k + 1)) x D)
    (hgen : IsGeneralTypeOn x D) {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ D) (q₀ : Fin 2 → ℝ) :
    ∃ Dtilde : Set (Fin 2 → ℝ), ∃ φ : (Fin 2 → ℝ) → Fin 2 → ℝ, ∃ ε₁ ε₂ : ℝ,
      IsOpen Dtilde ∧ IsCoordRectAround q₀ Dtilde ∧ ContDiffOn ℝ (↑k) φ Dtilde ∧
      Set.MapsTo φ Dtilde D ∧ φ q₀ = p₀ ∧ (∀ q ∈ Dtilde, (fderiv ℝ φ q).IsInvertible) ∧
      IsCanonicalCoordsOn (↑k) (x ∘ φ) Dtilde q₀ ε₁ ε₂ :=
  let ⟨Dtilde, φ, ε₁, ε₂, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    can_coord_exist_signs hk hx hgen hp₀ q₀
  ⟨Dtilde, φ, ε₁, ε₂, h1, h2, h3, h4, h5, h6, h7⟩

/-- On a surface of the first kind, both sign pairs `(1, 1)` and `(-1, -1)` are realized by
local canonical coordinate patches around `p₀`. -/
theorem can_coord_exist_firstKind_both_signs {k : ℕ∞} (hk : 2 ≤ k) {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn (↑(k + 1)) x D)
    (hfirst : IsFirstKindOn x D) {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ D) (q₀ : Fin 2 → ℝ) :
    (∃ Dtilde φ, IsOpen Dtilde ∧ IsCoordRectAround q₀ Dtilde ∧ ContDiffOn ℝ (↑k) φ Dtilde ∧
      Set.MapsTo φ Dtilde D ∧ φ q₀ = p₀ ∧ (∀ q ∈ Dtilde, (fderiv ℝ φ q).IsInvertible) ∧
      IsCanonicalCoordsOn (↑k) (x ∘ φ) Dtilde q₀ 1 1) ∧
    (∃ Dtilde φ, IsOpen Dtilde ∧ IsCoordRectAround q₀ Dtilde ∧ ContDiffOn ℝ (↑k) φ Dtilde ∧
      Set.MapsTo φ Dtilde D ∧ φ q₀ = p₀ ∧ (∀ q ∈ Dtilde, (fderiv ℝ φ q).IsInvertible) ∧
      IsCanonicalCoordsOn (↑k) (x ∘ φ) Dtilde q₀ (-1) (-1)) := by
  have hk2 : (2 : WithTop ℕ∞) ≤ ↑(k + 1) := WithTop.coe_le_coe.mpr (le_trans hk le_self_add)
  have hk2' : (2 : WithTop ℕ∞) ≤ ↑k := WithTop.coe_le_coe.mpr hk
  have hLN := (isFirstKindOn_iff_coeffL_mul_coeffN_pos hx hk2).mp hfirst p₀ hp₀
  let swapEq : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    { toFun := swapCoords, invFun := swapCoords, left_inv := swapCoords_self,
      right_inv := swapCoords_self, map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl,
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> rfl,
      continuous_toFun := continuous_swapCoords, continuous_invFun := continuous_swapCoords }
  have swap_patch : ∀ {ε₁ ε₂ : ℝ} {q₁ : Fin 2 → ℝ},
      (∃ Dtilde φ, IsOpen Dtilde ∧ IsCoordRectAround q₁ Dtilde ∧ ContDiffOn ℝ (↑k) φ Dtilde ∧
        Set.MapsTo φ Dtilde D ∧ φ q₁ = p₀ ∧ (∀ q ∈ Dtilde, (fderiv ℝ φ q).IsInvertible) ∧
        IsCanonicalCoordsOn (↑k) (x ∘ φ) Dtilde q₁ ε₁ ε₂) →
      ∃ Dtilde φ, IsOpen Dtilde ∧ IsCoordRectAround (swapCoords q₁) Dtilde ∧
        ContDiffOn ℝ (↑k) φ Dtilde ∧ Set.MapsTo φ Dtilde D ∧ φ (swapCoords q₁) = p₀ ∧
        (∀ q ∈ Dtilde, (fderiv ℝ φ q).IsInvertible) ∧
        IsCanonicalCoordsOn (↑k) (x ∘ φ) Dtilde (swapCoords q₁) (-ε₂) (-ε₁) := by
    rintro ε₁ ε₂ q₁ ⟨Dtilde, φ, hDo, hrect, hφ, hmap, hbase, hinv, hcan⟩
    refine ⟨swapCoords ⁻¹' Dtilde, φ ∘ swapCoords, hDo.preimage continuous_swapCoords,
      isCoordRectAround_swapCoords hrect,
      hφ.comp (contDiff_swapCoords.of_le le_top).contDiffOn (Set.mapsTo_preimage swapCoords Dtilde),
      fun _ h ↦ hmap h, by simpa using hbase, fun q hq ↦ ?_,
      by simpa [Function.comp_assoc] using isCanonicalCoordsOn_comp_swapCoords hk2' hcan⟩
    obtain ⟨E, hE⟩ := hinv (swapCoords q) hq
    have hd := (hφ.contDiffAt (hDo.mem_nhds hq)).differentiableAt
      (by rintro h; rw [h] at hk2'; norm_num at hk2')
    rw [(hd.hasFDerivAt.comp q swapEq.hasFDerivAt).fderiv, ← hE]; exact ⟨swapEq.trans E, rfl⟩
  have get_patch : ∀ q₁ : Fin 2 → ℝ, ∃ Dtilde φ, IsOpen Dtilde ∧ IsCoordRectAround q₁ Dtilde ∧
      ContDiffOn ℝ (↑k) φ Dtilde ∧ Set.MapsTo φ Dtilde D ∧ φ q₁ = p₀ ∧
      (∀ q ∈ Dtilde, (fderiv ℝ φ q).IsInvertible) ∧ IsCanonicalCoordsOn (↑k) (x ∘ φ) Dtilde q₁
        (if 0 < coeffL x p₀ then 1 else -1) (if 0 < coeffL x p₀ then 1 else -1) := fun q₁ ↦ by
    obtain ⟨D1, φ1, ε₁, ε₂, h1, h2, h3, h4, h5, h6, h7, hs1, hs2⟩ :=
      can_coord_exist_signs hk hx hfirst.isGeneralTypeOn hp₀ q₁
    by_cases hLp : 0 < coeffL x p₀
    · simp only [hLp, ↓reduceIte]
      have he1 : ε₁ = 1 := hs1.mpr hLp
      have he2 : ε₂ = 1 := hs2.mpr (pos_of_mul_pos_right hLN hLp.le)
      subst he1 he2; exact ⟨D1, φ1, h1, h2, h3, h4, h5, h6, h7⟩
    · have hLn := lt_of_le_of_ne (not_lt.mp hLp)
        ((isGeneralTypeOn_iff_coeffL_coeffN_ne_zero hx hk2).mp hfirst.isGeneralTypeOn p₀ hp₀).1
      have he1 : ε₁ = -1 := (eq_or_eq_neg_of_sq_eq_sq ε₁ 1
        (by simpa using h7.2.2.2.1)).resolve_left fun h ↦ absurd (hs1.mp h) hLp
      have he2 : ε₂ = -1 := (eq_or_eq_neg_of_sq_eq_sq ε₂ 1
        (by simpa using h7.2.2.2.2.1)).resolve_left
        fun h ↦ absurd (hs2.mp h) (not_lt_of_gt (neg_of_mul_pos_right hLN hLn.le))
      simp only [hLp, ↓reduceIte]; subst he1 he2; exact ⟨D1, φ1, h1, h2, h3, h4, h5, h6, h7⟩
  by_cases hLp : 0 < coeffL x p₀
  · have p1 := get_patch q₀; simp only [hLp, ↓reduceIte] at p1
    have p2 := get_patch (swapCoords q₀); simp only [hLp, ↓reduceIte] at p2
    exact ⟨p1, by simpa [swapCoords_self] using swap_patch p2⟩
  · have p2 := get_patch q₀; simp only [hLp, ↓reduceIte] at p2
    have p1 := get_patch (swapCoords q₀); simp only [hLp, ↓reduceIte] at p1
    exact ⟨by simpa [swapCoords_self] using swap_patch p1, p2⟩

/-- On a surface of the second kind, the canonical coordinate signs `(ε₁, ε₂)` are invariant
under any isotropic coordinate change. -/
theorem can_coord_exist_secondKind_invariant_signs {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hsec : IsSecondKindOn x D) {p₀ q₀ : Fin 2 → ℝ}
    (hp₀ : p₀ ∈ D) (hDo : IsOpen Dtilde) (hDc : IsPreconnected Dtilde)
    (hφ : ContDiffOn ℝ n φ Dtilde) (hmap : Set.MapsTo φ Dtilde D) (hφ_base : φ q₀ = p₀)
    {ε₁ ε₂ : ℝ} (hcan : IsCanonicalCoordsOn n (x ∘ φ) Dtilde q₀ ε₁ ε₂) :
    (0 < coeffL x p₀ → ε₁ = 1 ∧ ε₂ = -1) ∧ (coeffL x p₀ < 0 → ε₁ = -1 ∧ ε₂ = 1) := by
  have hx2 := hx.of_le hn
  have hLN := (isSecondKindOn_iff_coeffL_mul_coeffN_neg hx hn).mp hsec p₀ hp₀
  have hq₀_mk : ![q₀ 0, q₀ 1] = q₀ := (fin2_eq_mk q₀).symm
  have hL_ax : coeffL (x ∘ φ) q₀ = ε₁ := by
    simpa [hq₀_mk] using hcan.2.2.2.2.2.1 (q₀ 0) (by simpa [hq₀_mk] using hcan.2.2.1)
  have hN_ax : coeffN (x ∘ φ) q₀ = ε₂ := by
    simpa [hq₀_mk] using hcan.2.2.2.2.2.2 (q₀ 1) (by simpa [hq₀_mk] using hcan.2.2.1)
  have hsign : (0 < coeffL x p₀ → 0 < ε₁ ∧ ε₂ < 0) ∧ (coeffL x p₀ < 0 → ε₁ < 0 ∧ 0 < ε₂) := by
    rcases isotropic_coordChange_classification hDo hDc (hφ.of_le (le_trans one_le_two hn)) hmap hx2
        hcan.1.2.2 with hdir | hsw
    · rw [← hL_ax, ← hN_ax, coeffL_comp_direct hx2 hDo (hφ.of_le hn) hmap hdir hcan.2.2.1,
        coeffN_comp_direct hx2 hDo (hφ.of_le hn) hmap hdir hcan.2.2.1, hφ_base]
      have ha := left_ne_zero_of_mul (hdir q₀ hcan.2.2.1).2.2.ne'
      have hb := right_ne_zero_of_mul (hdir q₀ hcan.2.2.1).2.2.ne'
      exact ⟨fun hLp ↦ ⟨mul_pos (sq_pos_of_ne_zero ha) hLp,
          mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) (neg_of_mul_neg_right hLN hLp.le)⟩,
        fun hLn ↦ ⟨mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) hLn,
          mul_pos (sq_pos_of_ne_zero hb) (pos_of_mul_neg_right hLN hLn.le)⟩⟩
    · rw [← hL_ax, ← hN_ax, coeffL_comp_swapped hx2 hDo (hφ.of_le hn) hmap hsw hcan.2.2.1,
        coeffN_comp_swapped hx2 hDo (hφ.of_le hn) hmap hsw hcan.2.2.1, hφ_base]
      have ha := left_ne_zero_of_mul (hsw q₀ hcan.2.2.1).2.2.ne'
      have hb := right_ne_zero_of_mul (hsw q₀ hcan.2.2.1).2.2.ne'
      exact ⟨fun hLp ↦ ⟨neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha)
          (neg_of_mul_neg_right hLN hLp.le)), neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hb) hLp)⟩,
        fun hLn ↦ ⟨neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero ha)
          (pos_of_mul_neg_right hLN hLn.le)),
          neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) hLn)⟩⟩
  have he1 := eq_or_eq_neg_of_sq_eq_sq ε₁ 1 (by simpa using hcan.2.2.2.1)
  have he2 := eq_or_eq_neg_of_sq_eq_sq ε₂ 1 (by simpa using hcan.2.2.2.2.1)
  refine ⟨fun hLp ↦ ⟨?_, ?_⟩, fun hLn ↦ ⟨?_, ?_⟩⟩
  · rcases he1 with rfl | rfl <;> first | rfl | linarith [(hsign.1 hLp).1]
  · rcases he2 with rfl | rfl <;> first | rfl | linarith [(hsign.1 hLp).2]
  · rcases he1 with rfl | rfl <;> first | rfl | linarith [(hsign.2 hLn).1]
  · rcases he2 with rfl | rfl <;> first | rfl | linarith [(hsign.2 hLn).2]
end Existence

section Uniqueness
private lemma can_coord_uniq_direct {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
    {p₀ q₀ : Fin 2 → ℝ} {ε₁ ε₂ εtilde₁ εtilde₂ : ℝ}
    (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) (hDo : IsOpen Dtilde)
    (hDrect : IsCoordRectAround q₀ Dtilde) (hφ : ContDiffOn ℝ n φ Dtilde)
    (hmap : Set.MapsTo φ Dtilde D) (hφ_base : φ q₀ = p₀)
    (hdir : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q)
    (hcan : IsCanonicalCoordsOn n (x ∘ φ) Dtilde q₀ εtilde₁ εtilde₂) :
    ∃ δ : ℝ, δ ^ 2 = 1 ∧ ∀ q ∈ Dtilde,
      φ q 0 = δ * (q 0 - q₀ 0) + p₀ 0 ∧ φ q 1 = δ * (q 1 - q₀ 1) + p₀ 1 := by
  let f : (Fin 2 → ℝ) → ℝ := fun r ↦ φ r 0; let g : (Fin 2 → ℝ) → ℝ := fun r ↦ φ r 1
  have hφ2 := hφ.of_le hn; have hx2 := hx.1.of_le hn
  have hf2 : ContDiffOn ℝ 2 f Dtilde :=
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hφ2
  have hg2 : ContDiffOn ℝ 2 g Dtilde :=
    (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hφ2
  have hf1 := hf2.of_le one_le_two; have hg1 := hg2.of_le one_le_two
  have hu'1_cd := contDiffOn_coordPartialScalar (k := 1) hDo hf2 le_rfl 0
  have hv'0_cd := contDiffOn_coordPartialScalar (k := 1) hDo hg2 le_rfl 1
  have hu'1_0 : ∀ q ∈ Dtilde, coordPartialScalar 1 (coordPartialScalar 0 f) q = 0 := fun q hq ↦ by
    rw [coordPartialScalar_comm (hf2.contDiffAt (hDo.mem_nhds hq)) 1 0,
      PseudoEuclidean.coordPartialScalar_congr_of_nhds
        (Filter.eventually_of_mem (hDo.mem_nhds hq) fun r hr ↦ (hdir r hr).2.1),
      PseudoEuclidean.coordPartialScalar_const]
  have hv'0_0 : ∀ q ∈ Dtilde, coordPartialScalar 0 (coordPartialScalar 1 g) q = 0 := fun q hq ↦ by
    rw [coordPartialScalar_comm (hg2.contDiffAt (hDo.mem_nhds hq)) 0 1,
      PseudoEuclidean.coordPartialScalar_congr_of_nhds
        (Filter.eventually_of_mem (hDo.mem_nhds hq) fun r hr ↦ (hdir r hr).1),
      PseudoEuclidean.coordPartialScalar_const]
  have h0_base : φ ![q₀ 0, q₀ 1] = p₀ := by rw [← fin2_eq_mk q₀]; exact hφ_base
  have hu_sq : ∀ q ∈ Dtilde, coordPartialScalar 0 f q ^ 2 = 1 := fun q hq ↦ by
    have hm := ((hDrect.2 q hq).1 (q 0) Set.right_mem_uIcc).2
    have hq_mk : ![q 0, q 1] = q := (fin2_eq_mk q).symm
    have heq := slice_const_along_1 hDo hu'1_cd hu'1_0 fun t ht ↦ ((hDrect.2 q hq).2 t ht).1
    rw [hq_mk] at heq
    have hg_c : g ![q 0, q₀ 1] = p₀ 1 := by
      simpa [g, h0_base] using slice_const_along_0 hDo hg1 (fun r hr ↦ (hdir r hr).1)
        fun s hs ↦ ((hDrect.2 q hq).1 s hs).2
    have hL1 := coeffL_comp_direct hx2 hDo hφ2 hmap hdir hm
    have hax : φ ![q 0, q₀ 1] = ![f ![q 0, q₀ 1], p₀ 1] := by
      ext i; fin_cases i <;> [rfl; exact hg_c]
    rw [hcan.2.2.2.2.2.1 (q 0) hm, show coeffL x (φ ![q 0, q₀ 1]) = ε₁ from
      hax ▸ hx.2.2.2.2.2.1 _ (hax ▸ hmap hm)] at hL1
    have h4 : (coordPartialScalar 0 f ![q 0, q₀ 1] ^ 2) ^ 2 = 1 := by
      calc (coordPartialScalar 0 f ![q 0, q₀ 1] ^ 2) ^ 2
          = (coordPartialScalar 0 f ![q 0, q₀ 1] ^ 2 * ε₁) ^ 2 := by
            rw [mul_pow, hx.2.2.2.1, mul_one]
        _ = εtilde₁ ^ 2 := by rw [← hL1]
        _ = 1 := hcan.2.2.2.1
    rw [heq]; nlinarith [sq_nonneg (coordPartialScalar 0 f ![q 0, q₀ 1] ^ 2)]
  have hv_sq : ∀ q ∈ Dtilde, coordPartialScalar 1 g q ^ 2 = 1 := fun q hq ↦ by
    have hm := ((hDrect.2 q hq).2 (q 1) Set.right_mem_uIcc).2
    have hq_mk : ![q 0, q 1] = q := (fin2_eq_mk q).symm
    have heq := slice_const_along_0 hDo hv'0_cd hv'0_0 fun s hs ↦ ((hDrect.2 q hq).1 s hs).1
    rw [hq_mk] at heq
    have hf_c : f ![q₀ 0, q 1] = p₀ 0 := by
      simpa [f, h0_base] using slice_const_along_1 hDo hf1 (fun r hr ↦ (hdir r hr).2.1)
        fun t ht ↦ ((hDrect.2 q hq).2 t ht).2
    have hN1 := coeffN_comp_direct hx2 hDo hφ2 hmap hdir hm
    have hax : φ ![q₀ 0, q 1] = ![p₀ 0, g ![q₀ 0, q 1]] := by
      ext i; fin_cases i <;> [exact hf_c; rfl]
    rw [hcan.2.2.2.2.2.2 (q 1) hm, show coeffN x (φ ![q₀ 0, q 1]) = ε₂ from
      hax ▸ hx.2.2.2.2.2.2 _ (hax ▸ hmap hm)] at hN1
    have h4 : (coordPartialScalar 1 g ![q₀ 0, q 1] ^ 2) ^ 2 = 1 := by
      calc (coordPartialScalar 1 g ![q₀ 0, q 1] ^ 2) ^ 2
          = (coordPartialScalar 1 g ![q₀ 0, q 1] ^ 2 * ε₂) ^ 2 := by
            rw [mul_pow, hx.2.2.2.2.1, mul_one]
        _ = εtilde₂ ^ 2 := by rw [← hN1]
        _ = 1 := hcan.2.2.2.2.1
    rw [heq]; nlinarith [sq_nonneg (coordPartialScalar 1 g ![q₀ 0, q 1] ^ 2)]
  obtain ⟨δ, hδ_sq, hδ_u⟩ : ∃ δ : ℝ, δ ^ 2 = 1 ∧ ∀ q ∈ Dtilde, coordPartialScalar 0 f q = δ := by
    rcases PseudoEuclidean.or_forall_eq_zero_of_isPreconnected hDrect.isPreconnected
        (hu'1_cd.continuousOn.sub (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) Dtilde))
        (hu'1_cd.continuousOn.add (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) Dtilde))
        (fun q hq ↦ mul_eq_zero.mp (by dsimp; linarith [hu_sq q hq]))
        (fun q hq hm hp ↦ by dsimp at hm hp; linarith) with h1 | h1
    · exact ⟨1, one_pow 2, fun q hq ↦ sub_eq_zero.mp (h1 q hq)⟩
    · exact ⟨-1, by norm_num, fun q hq ↦ eq_neg_of_add_eq_zero_left (h1 q hq)⟩
  have hδ_v : ∀ q ∈ Dtilde, coordPartialScalar 1 g q = δ := fun q hq ↦ by
    have hv1 := hv_sq q hq; have hmul := (hdir q hq).2.2; rw [hδ_u q hq] at hmul
    rcases mul_eq_zero.mp (by linarith : (coordPartialScalar 1 g q - δ) *
        (coordPartialScalar 1 g q + δ) = 0) with hs | ha
    · exact sub_eq_zero.mp hs
    · have hn : coordPartialScalar 1 g q = -δ := eq_neg_of_add_eq_zero_left ha
      rw [hn] at hmul; linarith
  refine ⟨δ, hδ_sq, fun q hq ↦ ?_⟩
  let f₀ : (Fin 2 → ℝ) → ℝ := fun r ↦ f r - δ * r 0
  let g₀ : (Fin 2 → ℝ) → ℝ := fun r ↦ g r - δ * r 1
  have hf₀_cd : ContDiffOn ℝ 1 f₀ Dtilde := hf1.sub (contDiff_const.mul
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff).contDiffOn
  have hg₀_cd : ContDiffOn ℝ 1 g₀ Dtilde := hg1.sub (contDiff_const.mul
    (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff).contDiffOn
  have h1f := slice_const_along_0 hDo hf₀_cd (fun r hr ↦ by
    rw [PseudoEuclidean.coordPartialScalar_def]
    have hf' := (differentiableAt_slice_fin2 hDo hf1 0 hr).hasDerivAt
    rw [← PseudoEuclidean.coordPartialScalar_def] at hf'
    have h1 := (hf'.fun_sub ((hasDerivAt_id (r 0)).const_mul δ)).deriv
    simp only [id_eq, mul_one] at h1
    change deriv (fun t ↦ f (Function.update r 0 t) - δ * t) (r 0) = 0
    rw [h1, hδ_u r hr, sub_self]) (fun s hs ↦ ((hDrect.2 q hq).1 s hs).1)
  have h2f : f ![q₀ 0, q 1] = f q₀ := by
    simpa [← fin2_eq_mk q₀] using slice_const_along_1 hDo hf1 (fun r hr ↦ (hdir r hr).2.1)
      (fun t ht ↦ ((hDrect.2 q hq).2 t ht).2)
  have h1g := slice_const_along_1 hDo hg₀_cd (fun r hr ↦ by
    rw [PseudoEuclidean.coordPartialScalar_def]
    have hg' := (differentiableAt_slice_fin2 hDo hg1 1 hr).hasDerivAt
    rw [← PseudoEuclidean.coordPartialScalar_def] at hg'
    have h1 := (hg'.fun_sub ((hasDerivAt_id (r 1)).const_mul δ)).deriv
    simp only [id_eq, mul_one] at h1
    change deriv (fun t ↦ g (Function.update r 1 t) - δ * t) (r 1) = 0
    rw [h1, hδ_v r hr, sub_self]) (fun t ht ↦ ((hDrect.2 q hq).2 t ht).1)
  have h2g : g ![q 0, q₀ 1] = g q₀ := by
    simpa [← fin2_eq_mk q₀] using slice_const_along_0 hDo hg1 (fun r hr ↦ (hdir r hr).1)
      (fun s hs ↦ ((hDrect.2 q hq).1 s hs).2)
  have hq_mk : ![q 0, q 1] = q := (fin2_eq_mk q).symm
  dsimp only [f₀] at h1f; dsimp only [g₀] at h1g; rw [hq_mk] at h1f h1g
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1f h1g
  have hp0 : f q₀ = p₀ 0 := congrFun hφ_base 0; have hp1 : g q₀ = p₀ 1 := congrFun hφ_base 1
  exact ⟨by linarith, by linarith⟩

private lemma isCanonicalCoordsOn_affine_direct {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
    {p₀ q₀ : Fin 2 → ℝ} {ε₁ ε₂ δ : ℝ} (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂)
    (hDo : IsOpen Dtilde) (hDrect : IsCoordRectAround q₀ Dtilde) (hφ : ContDiffOn ℝ n φ Dtilde)
    (hmap : Set.MapsTo φ Dtilde D) (hδ : δ ^ 2 = 1)
    (hdir : ∀ q ∈ Dtilde, φ q 0 = δ * (q 0 - q₀ 0) + p₀ 0 ∧ φ q 1 = δ * (q 1 - q₀ 1) + p₀ 1) :
    IsCanonicalCoordsOn n (x ∘ φ) Dtilde q₀ ε₁ ε₂ := by
  have hu : ∀ q ∈ Dtilde, (fun r ↦ φ r 0) =ᶠ[𝓝 q] fun r ↦ δ * (r 0 - q₀ 0) + p₀ 0 :=
    fun q hq ↦ Filter.eventually_of_mem (hDo.mem_nhds hq) fun r hr ↦ (hdir r hr).1
  have hv : ∀ q ∈ Dtilde, (fun r ↦ φ r 1) =ᶠ[𝓝 q] fun r ↦ δ * (r 1 - q₀ 1) + p₀ 1 :=
    fun q hq ↦ Filter.eventually_of_mem (hDo.mem_nhds hq) fun r hr ↦ (hdir r hr).2
  have hp00 : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 0) q = δ := fun q hq ↦ by
    rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds (hu q hq),
      PseudoEuclidean.coordPartialScalar_def]; simp [Function.update_self]
  have hp11 : ∀ q ∈ Dtilde, coordPartialScalar 1 (fun r ↦ φ r 1) q = δ := fun q hq ↦ by
    rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds (hv q hq),
      PseudoEuclidean.coordPartialScalar_def]; simp [Function.update_self]
  have hpart : ∀ q ∈ Dtilde, coordPartialScalar 0 (fun r ↦ φ r 1) q = 0 ∧
      coordPartialScalar 1 (fun r ↦ φ r 0) q = 0 ∧
      0 < coordPartialScalar 0 (fun r ↦ φ r 0) q * coordPartialScalar 1 (fun r ↦ φ r 1) q :=
    fun q hq ↦ ⟨by rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds (hv q hq),
        PseudoEuclidean.coordPartialScalar_def]; simp [Function.update_of_ne],
      by rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds (hu q hq),
        PseudoEuclidean.coordPartialScalar_def]; simp [Function.update_of_ne],
      by rw [hp00 q hq, hp11 q hq, ← sq, hδ]; exact one_pos⟩
  have hx2 := hx.1.of_le hn; have hφ2 := hφ.of_le hn
  refine ⟨isIsotropicSurfaceOn_comp_direct (le_trans one_le_two hn) hx.1 hDo hφ hmap hpart,
    isGeneralTypeOn_comp_direct hx2 hDo hφ2 hmap hpart hx.2.1, hDrect.1, hx.2.2.2.1,
    hx.2.2.2.2.1, fun u hu_mem ↦ ?_, fun v hv_mem ↦ ?_⟩
  · have hφ_ax : φ ![u, q₀ 1] = ![φ ![u, q₀ 1] 0, p₀ 1] := by
      ext i; fin_cases i <;> [rfl; simp [(hdir ![u, q₀ 1] hu_mem).2]]
    rw [coeffL_comp_direct hx2 hDo hφ2 hmap hpart hu_mem, hp00 _ hu_mem, hδ, one_mul, hφ_ax]
    exact hx.2.2.2.2.2.1 _ (by simpa [← hφ_ax] using hmap hu_mem)
  · have hφ_ax : φ ![q₀ 0, v] = ![p₀ 0, φ ![q₀ 0, v] 1] := by
      ext i; fin_cases i <;> [simp [(hdir ![q₀ 0, v] hv_mem).1]; rfl]
    rw [coeffN_comp_direct hx2 hDo hφ2 hmap hpart hv_mem, hp11 _ hv_mem, hδ, one_mul, hφ_ax]
    exact hx.2.2.2.2.2.2 _ (by simpa [← hφ_ax] using hmap hv_mem)

/-- Uniqueness of canonical isotropic coordinates up to coordinate swap, sign `δ = ±1`, and
translation. -/
theorem can_coord_uniq {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {D Dtilde : Set (Fin 2 → ℝ)}
    {p₀ q₀ : Fin 2 → ℝ} {ε₁ ε₂ : ℝ} (hx : IsCanonicalCoordsOn n x D p₀ ε₁ ε₂)
    (hDo : IsOpen Dtilde) (hDrect : IsCoordRectAround q₀ Dtilde) (hφ : ContDiffOn ℝ n φ Dtilde)
    (hmap : Set.MapsTo φ Dtilde D) (hφ_base : φ q₀ = p₀) :
    (∃ εtilde₁ εtilde₂ : ℝ, IsCanonicalCoordsOn n (x ∘ φ) Dtilde q₀ εtilde₁ εtilde₂) ↔
      ∃ δ : ℝ, δ ^ 2 = 1 ∧
        ((∀ q ∈ Dtilde, φ q 0 = δ * (q 0 - q₀ 0) + p₀ 0 ∧ φ q 1 = δ * (q 1 - q₀ 1) + p₀ 1) ∨
         (∀ q ∈ Dtilde, φ q 0 = δ * (q 1 - q₀ 1) + p₀ 0 ∧ φ q 1 = δ * (q 0 - q₀ 0) + p₀ 1)) := by
  constructor
  · rintro ⟨εtilde₁, εtilde₂, hcan⟩
    rcases isotropic_coordChange_classification hDo hDrect.isPreconnected
        (hφ.of_le (le_trans one_le_two hn)) hmap (hx.1.of_le hn) hcan.1.2.2 with hdir | hsw
    · obtain ⟨δ, hδ, hlin⟩ := can_coord_uniq_direct hn hx hDo hDrect hφ hmap hφ_base hdir hcan
      exact ⟨δ, hδ, Or.inl hlin⟩
    · have hcan' := isCanonicalCoordsOn_comp_swapCoords hn hcan
      change IsCanonicalCoordsOn n (x ∘ (φ ∘ swapCoords)) _ _ _ _ at hcan'
      obtain ⟨δ, hδ, hlin⟩ := can_coord_uniq_direct hn hx (hDo.preimage continuous_swapCoords)
        (isCoordRectAround_swapCoords hDrect) (hφ.comp (contDiff_swapCoords.of_le le_top).contDiffOn
          (Set.mapsTo_preimage swapCoords Dtilde)) (fun _ h ↦ hmap h)
        (by simpa using hφ_base) (swapped_to_direct_dir hsw) hcan'
      exact ⟨δ, hδ, Or.inr fun q hq ↦ by simpa using hlin (swapCoords q) (by simpa using hq)⟩
  · rintro ⟨δ, hδ, hdir | hsw⟩
    · exact ⟨ε₁, ε₂, isCanonicalCoordsOn_affine_direct hn hx hDo hDrect hφ hmap hδ hdir⟩
    · have hpsi_can := isCanonicalCoordsOn_affine_direct hn hx
        (hDo.preimage continuous_swapCoords) (isCoordRectAround_swapCoords hDrect)
        (hφ.comp (contDiff_swapCoords.of_le le_top).contDiffOn
          (Set.mapsTo_preimage swapCoords Dtilde)) (fun _ h ↦ hmap h) hδ
        fun r hr ↦ by simpa using hsw (swapCoords r) hr
      exact ⟨-ε₂, -ε₁, by simpa only [Function.comp_assoc, swapCoords_comp_self, Function.comp_id,
        Set.preimage_preimage, swapCoords_self, Set.preimage_id'] using
        isCanonicalCoordsOn_comp_swapCoords hn hpsi_can⟩
end Uniqueness

section NaturalParameterization
private lemma r31Inner_unitNormal_of_isotropic {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    r31Inner (unitNormal x p) (unitNormal x p) = 1 :=
  r31Inner_unitNormal_self <| by
    rw [firstFundForm_det, (hx.2.2 p hp).1, (hx.2.2 p hp).2.1, zero_mul, zero_sub]
    exact neg_lt_zero.mpr (sq_pos_of_pos (hx.2.2 p hp).2.2)

/-- Squared pseudo-norm of `x_uu`: `⟨x_uu, x_uu⟩ = L^2`. -/
theorem r31Inner_secondPartial_zero_zero {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D)
    {p : Fin 2 → ℝ} (hp : p ∈ D) :
    r31Inner (secondPartial 0 0 x p) (secondPartial 0 0 x p) = coeffL x p ^ 2 := by
  rw [frenet_Xu hx hn hp]; have hX := (hx.2.2 p hp).1; rw [coeffE_def] at hX
  simp only [r31Inner_add_left, r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right,
    hX, r31Inner_coordPartial_unitNormal x p 0, r31Inner_comm (unitNormal x p) (coordPartial 0 x p),
    r31Inner_unitNormal_of_isotropic hx hp]; ring

/-- Squared pseudo-norm of `x_vv`: `⟨x_vv, x_vv⟩ = N^2`. -/
theorem r31Inner_secondPartial_one_one {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D)
    {p : Fin 2 → ℝ} (hp : p ∈ D) :
    r31Inner (secondPartial 1 1 x p) (secondPartial 1 1 x p) = coeffN x p ^ 2 := by
  rw [frenet_Yv hx hn hp]; have hY := (hx.2.2 p hp).2.1; rw [coeffG_def] at hY
  simp only [r31Inner_add_left, r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right,
    hY, r31Inner_coordPartial_unitNormal x p 1, r31Inner_comm (unitNormal x p) (coordPartial 1 x p),
    r31Inner_unitNormal_of_isotropic hx hp]; ring

/-- A `C^2` isotropic surface is of general type iff both isotropic coordinate curve families
satisfy `⟨x_uu, x_uu⟩ > 0` and `⟨x_vv, x_vv⟩ > 0`. -/
theorem isGeneralTypeOn_iff_isotropic_curves_nondegenerate {n : WithTop ℕ∞}
    (hn : (2 : WithTop ℕ∞) ≤ n) {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) :
    IsGeneralTypeOn x D ↔ ∀ p ∈ D,
      0 < r31Inner (secondPartial 0 0 x p) (secondPartial 0 0 x p) ∧
      0 < r31Inner (secondPartial 1 1 x p) (secondPartial 1 1 x p) := by
  rw [isGeneralTypeOn_iff_coeffL_coeffN_ne_zero hx hn]
  exact ⟨fun h p hp ↦ by rw [r31Inner_secondPartial_zero_zero hn hx hp,
    r31Inner_secondPartial_one_one hn hx hp]; exact ⟨sq_pos_of_ne_zero (h p hp).1,
    sq_pos_of_ne_zero (h p hp).2⟩, fun h p hp ↦ by
    obtain ⟨h1, h2⟩ := h p hp
    rw [r31Inner_secondPartial_zero_zero hn hx hp] at h1
    rw [r31Inner_secondPartial_one_one hn hx hp] at h2
    exact ⟨sq_pos_iff.mp h1, sq_pos_iff.mp h2⟩⟩

private lemma null_branch_dd_pos {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn 2 x D) {γ : ℝ → Fin 2 → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hγ : ContDiffOn ℝ 2 γ I) (hmap : Set.MapsTo γ I D) {t₀ δ : ℝ} (hδ : 0 < δ)
    (ht₀ : t₀ ∈ I) {w : ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ 2 w (Metric.ball t₀ δ)) (hw_ne : deriv w t₀ ≠ 0) (i : Fin 2)
    (hγ_at : deriv γ t₀ = deriv w t₀ • (Pi.single i 1 : Fin 2 → ℝ))
    (hev : deriv (x ∘ γ) =ᶠ[𝓝 t₀] fun s ↦ deriv w s • coordPartial i x (γ s))
    (hX0 : r31Inner (coordPartial i x (γ t₀)) (coordPartial i x (γ t₀)) = 0)
    (hfrenet : ∃ a c : ℝ, c ≠ 0 ∧ secondPartial i i x (γ t₀) =
      a • coordPartial i x (γ t₀) + c • unitNormal x (γ t₀)) :
    0 < r31Inner (deriv (deriv (x ∘ γ)) t₀) (deriv (deriv (x ∘ γ)) t₀) := by
  have hdw_diff := ((hw_cd.deriv_of_isOpen Metric.isOpen_ball
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).differentiableAt one_ne_zero
  have hX_cd := (contDiffOn_coordPartial hx.1 hx.2.1 (k := 1) le_rfl i).contDiffAt
    (hx.1.mem_nhds (hmap ht₀))
  have hdγ : HasDerivAt γ (deriv w t₀ • (Pi.single i 1 : Fin 2 → ℝ)) t₀ :=
    hγ_at ▸ ((hγ.contDiffAt (hIo.mem_nhds ht₀)).differentiableAt (by norm_num)).hasDerivAt
  have hdX : HasDerivAt (fun s ↦ coordPartial i x (γ s))
      (deriv w t₀ • secondPartial i i x (γ t₀)) t₀ := by
    have heq : fderiv ℝ (coordPartial i x) (γ t₀) (deriv w t₀ • (Pi.single i 1 : Fin 2 → ℝ)) =
        deriv w t₀ • secondPartial i i x (γ t₀) := by
      rw [map_smul, ← coordPartial_eq_fderiv (hX_cd.differentiableAt one_ne_zero) i,
        PseudoEuclidean.secondPartial_def]
    exact heq ▸ (hX_cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t₀ hdγ
  have hder : deriv (fun s ↦ deriv w s • coordPartial i x (γ s)) t₀ =
      deriv (deriv w) t₀ • coordPartial i x (γ t₀) +
        (deriv w t₀ * deriv w t₀) • secondPartial i i x (γ t₀) := by
    rw [show (fun s ↦ deriv w s • coordPartial i x (γ s)) =
      (fun s ↦ deriv w s) • (fun s ↦ coordPartial i x (γ s)) from rfl,
      (hdw_diff.hasDerivAt.smul hdX).deriv, smul_smul, add_comm]
  obtain ⟨a, c, hc, hfr⟩ := hfrenet
  rw [Filter.EventuallyEq.deriv_eq hev, hder, hfr]
  simp only [r31Inner_add_left, r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right,
    hX0, r31Inner_coordPartial_unitNormal x (γ t₀) i,
    r31Inner_comm (unitNormal x (γ t₀)) (coordPartial i x (γ t₀)),
    r31Inner_unitNormal_of_isotropic hx (hmap ht₀)]
  calc _ = (deriv w t₀ ^ 2 * c) ^ 2 := by ring
    _ > 0 := sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero 2 hw_ne) hc)

/-- A `C^2` isotropic surface is of general type iff every regular `C^2` null curve lying on it
is non-degenerate. -/
theorem isGeneralTypeOn_iff_regular_null_curves_nondegenerate {n : WithTop ℕ∞}
    (hn : (2 : WithTop ℕ∞) ≤ n) {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) :
    IsGeneralTypeOn x D ↔ ∀ (γ : ℝ → Fin 2 → ℝ) (I : Set ℝ), IsOpen I →
      ContDiffOn ℝ 2 γ I → Set.MapsTo γ I D →
      (∀ t ∈ I, deriv γ t ≠ 0 ∧ r31Inner (deriv (x ∘ γ) t) (deriv (x ∘ γ) t) = 0) →
      ∀ t ∈ I, 0 < r31Inner (deriv (deriv (x ∘ γ)) t) (deriv (deriv (x ∘ γ)) t) := by
  have hx2 := hx.of_le hn
  constructor
  · intro hgen γ I hIo hγ hmap hnull t₀ ht₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIo t₀ ht₀
    let u : ℝ → ℝ := fun t ↦ γ t 0; let v : ℝ → ℝ := fun t ↦ γ t 1
    have hu_cd : ContDiffOn ℝ 2 u (Metric.ball t₀ δ) :=
      ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hγ).mono hball
    have hv_cd : ContDiffOn ℝ 2 v (Metric.ball t₀ δ) :=
      ((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hγ).mono hball
    have hderiv_γ : ∀ s ∈ Metric.ball t₀ δ, deriv γ s = ![deriv u s, deriv v s] := fun s hs ↦ by
      have hdγ :=
        ((hγ.contDiffAt (hIo.mem_nhds (hball hs))).differentiableAt (by norm_num)).hasDerivAt
      ext i; fin_cases i
      · exact ((ContinuousLinearMap.proj 0 :
          (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hdγ).deriv.symm
      · exact ((ContinuousLinearMap.proj 1 :
          (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hdγ).deriv.symm
    have hderiv_xγ : ∀ s ∈ Metric.ball t₀ δ, deriv (x ∘ γ) s =
        deriv u s • coordPartial 0 x (γ s) + deriv v s • coordPartial 1 x (γ s) := fun s hs ↦ by
      have hdγ := (hγ.contDiffAt (hIo.mem_nhds (hball hs))).differentiableAt (by norm_num)
      have hdx := (hx2.contDiffAt (hmap (hball hs))).differentiableAt (by norm_num)
      have hcomp : deriv (x ∘ γ) s = fderiv ℝ x (γ s) (deriv γ s) :=
        (hdx.hasFDerivAt.comp s hdγ.hasFDerivAt).hasDerivAt.deriv
      rw [hcomp, fderiv_fin2_eq hdx, hderiv_γ s hs]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpt : ∀ s ∈ Metric.ball t₀ δ, (deriv v s = 0 ∨ deriv u s = 0) ∧
        (deriv v s = 0 → deriv u s ≠ 0) ∧ (deriv u s = 0 → deriv v s ≠ 0) := fun s hs ↦ by
      obtain ⟨hne, hnull_s⟩ := hnull s (hball hs); rw [hderiv_xγ s hs] at hnull_s
      obtain ⟨hE, hG, hF⟩ := hx.2.2 (γ s) (hmap (hball hs))
      rw [coeffE_def] at hE; rw [coeffG_def] at hG
      simp only [r31Inner_add_left, r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right,
        hE, hG, r31Inner_comm (coordPartial 1 x (γ s)), ← coeffF_def] at hnull_s
      have huv := (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        2 * (deriv u s * deriv v s) * coeffF x (γ s) = 0)).resolve_right hF.ne')).resolve_left
        (by norm_num)
      refine ⟨(mul_eq_zero.mp huv).symm, fun hv0 hu0 ↦ hne ?_, fun hu0 hv0 ↦ hne ?_⟩ <;>
        [rw [hderiv_γ s hs, hu0, hv0]; rw [hderiv_γ s hs, hu0, hv0]] <;>
        ext i <;> fin_cases i <;> rfl
    have hLN := (isGeneralTypeOn_iff_coeffL_coeffN_ne_zero hx hn).mp hgen
    rcases PseudoEuclidean.or_forall_eq_zero_of_isPreconnected (convex_ball t₀ δ).isPreconnected
        (hv_cd.deriv_of_isOpen Metric.isOpen_ball
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
        (hu_cd.deriv_of_isOpen Metric.isOpen_ball
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
        (fun s hs ↦ (hpt s hs).1) (fun s hs ↦ (hpt s hs).2.1) with hv0 | hu0
    · refine null_branch_dd_pos hx2 hIo hγ hmap hδ ht₀ hu_cd
        ((hpt t₀ (Metric.mem_ball_self hδ)).2.1 (hv0 t₀ (Metric.mem_ball_self hδ))) 0
        (by rw [hderiv_γ t₀ (Metric.mem_ball_self hδ), hv0 t₀ (Metric.mem_ball_self hδ)]
            ext i; fin_cases i <;> simp)
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
          fun s hs ↦ by rw [hderiv_xγ s hs, hv0 s hs, zero_smul, add_zero])
        (by rw [← coeffE_def]; exact (hx.2.2 (γ t₀) (hmap ht₀)).1)
        ⟨_, coeffL x (γ t₀), (hLN _ (hmap ht₀)).1, frenet_Xu hx2 le_rfl (hmap ht₀)⟩
    · refine null_branch_dd_pos hx2 hIo hγ hmap hδ ht₀ hv_cd
        ((hpt t₀ (Metric.mem_ball_self hδ)).2.2 (hu0 t₀ (Metric.mem_ball_self hδ))) 1
        (by rw [hderiv_γ t₀ (Metric.mem_ball_self hδ), hu0 t₀ (Metric.mem_ball_self hδ)]
            ext i; fin_cases i <;> simp)
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
          fun s hs ↦ by rw [hderiv_xγ s hs, hu0 s hs, zero_smul, zero_add])
        (by rw [← coeffG_def]; exact (hx.2.2 (γ t₀) (hmap ht₀)).2.1)
        ⟨_, coeffN x (γ t₀), (hLN _ (hmap ht₀)).2, frenet_Yv hx2 le_rfl (hmap ht₀)⟩
  · intro hcurve; rw [isGeneralTypeOn_iff_isotropic_curves_nondegenerate hn hx]
    intro p hp; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hx.1 p hp
    have haxis : ∀ (i : Fin 2) (γ : ℝ → Fin 2 → ℝ) (a : ℝ), p i = a →
        Set.MapsTo γ (Metric.ball a δ) D → ContDiffOn ℝ 2 γ (Metric.ball a δ) →
        (∀ s, HasDerivAt γ (Pi.single i 1 : Fin 2 → ℝ) s) →
        (∀ s ∈ Metric.ball a δ, r31Inner (coordPartial i x (γ s)) (coordPartial i x (γ s)) = 0) →
        (∀ s, coordPartial i x (γ s) = coordPartial i x (Function.update p i s)) →
        0 < r31Inner (secondPartial i i x p) (secondPartial i i x p) := by
      intro i γ a ha_eq hmap hγ_cd hdγ hnull heq
      have hderiv_xγ : ∀ s ∈ Metric.ball a δ, deriv (x ∘ γ) s = coordPartial i x (γ s) :=
        fun s hs ↦ by
          have hdx := (hx2.contDiffAt (hmap hs)).differentiableAt (by norm_num)
          have hcomp : deriv (x ∘ γ) s = fderiv ℝ x (γ s) (Pi.single i 1) :=
            (hdx.hasFDerivAt.comp_hasDerivAt s (hdγ s)).deriv
          rw [hcomp, ← coordPartial_eq_fderiv hdx i]
      have hdd : deriv (deriv (x ∘ γ)) a = secondPartial i i x p := by
        rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hderiv_xγ),
          PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_def, funext heq, ha_eq]
      rw [← hdd]; exact hcurve _ (Metric.ball a δ) Metric.isOpen_ball hγ_cd hmap
        (fun s hs ↦ ⟨by rw [(hdγ s).deriv]; simp, by rw [hderiv_xγ s hs]; exact hnull s hs⟩)
        a (Metric.mem_ball_self hδ)
    refine ⟨haxis 0 (fun s ↦ ![s, p 1]) (p 0) rfl
      (fun s hs ↦ hball ((mem_ball_fin2_iff hδ).mpr
        ⟨by simpa [Real.dist_eq] using hs, by simpa using hδ⟩))
      (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiffOn_id; exact contDiffOn_const])
      (fun s ↦ by
        rw [show (fun s : ℝ ↦ ![s, p 1]) = fun t : ℝ ↦ t • (Pi.single 0 1 : Fin 2 → ℝ) +
          p 1 • (Pi.single 1 1 : Fin 2 → ℝ) from funext fun t ↦ by ext i; fin_cases i <;> simp]
        simpa using (((hasDerivAt_id s).smul_const (Pi.single 0 1 : Fin 2 → ℝ)).add_const
          (p 1 • (Pi.single 1 1 : Fin 2 → ℝ))))
      (fun s hs ↦ by rw [← coeffE_def]; exact (hx.2.2 ![s, p 1] (hball ((mem_ball_fin2_iff hδ).mpr
        ⟨by simpa [Real.dist_eq] using hs, by simpa using hδ⟩))).1)
      (fun s ↦ congrArg (coordPartial 0 x) (by ext i; fin_cases i <;> simp [Function.update])),
      haxis 1 (fun t ↦ ![p 0, t]) (p 1) rfl
      (fun t ht ↦ hball ((mem_ball_fin2_iff hδ).mpr
        ⟨by simpa using hδ, by simpa [Real.dist_eq] using ht⟩))
      (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_id])
      (fun t ↦ by
        rw [show (fun t : ℝ ↦ ![p 0, t]) = fun s : ℝ ↦ p 0 • (Pi.single 0 1 : Fin 2 → ℝ) +
          s • (Pi.single 1 1 : Fin 2 → ℝ) from funext fun s ↦ by ext i; fin_cases i <;> simp]
        simpa using (((hasDerivAt_id t).smul_const (Pi.single 1 1 : Fin 2 → ℝ)).const_add
          (p 0 • (Pi.single 0 1 : Fin 2 → ℝ))))
      (fun t ht ↦ by rw [← coeffG_def]; exact (hx.2.2 ![p 0, t] (hball ((mem_ball_fin2_iff hδ).mpr
        ⟨by simpa using hδ, by simpa [Real.dist_eq] using ht⟩))).2.1)
      (fun t ↦ congrArg (coordPartial 1 x) (by ext i; fin_cases i <;> simp [Function.update]))⟩

private lemma sq_one_const_uIcc {g : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Set.uIcc a b))
    (hsq : ∀ s ∈ Set.uIcc a b, g s ^ 2 = 1) : g b = g a := by
  rcases PseudoEuclidean.or_forall_eq_zero_of_isPreconnected (isPreconnected_Icc :
      IsPreconnected (Set.uIcc a b))
      (hc.sub (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) (Set.uIcc a b)))
      (hc.add (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) (Set.uIcc a b)))
      (fun s hs ↦ mul_eq_zero.mp (by dsimp; linarith [hsq s hs]))
      (fun s hs hm hp ↦ by dsimp at hm hp; linarith) with h1 | h1
  · exact (sub_eq_zero.mp (h1 b Set.right_mem_uIcc)).trans
      (sub_eq_zero.mp (h1 a Set.left_mem_uIcc)).symm
  · exact (eq_neg_of_add_eq_zero_left (h1 b Set.right_mem_uIcc)).trans
      (eq_neg_of_add_eq_zero_left (h1 a Set.left_mem_uIcc)).symm

/-- Characterization of canonical isotropic coordinates via pseudo arc-length parameterization of
the coordinate null curves passing through `p₀`. -/
theorem can_coord_iff_natural_param {n : WithTop ℕ∞} (hn : (2 : WithTop ℕ∞) ≤ n)
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D)
    (hgen : IsGeneralTypeOn x D) {p₀ : Fin 2 → ℝ} (hrect : IsCoordRectAround p₀ D) :
    (∃ ε₁ ε₂ : ℝ, IsCanonicalCoordsOn n x D p₀ ε₁ ε₂) ↔
      (∀ u : ℝ, ![u, p₀ 1] ∈ D →
        r31Inner (secondPartial 0 0 x ![u, p₀ 1]) (secondPartial 0 0 x ![u, p₀ 1]) = 1) ∧
      (∀ v : ℝ, ![p₀ 0, v] ∈ D →
        r31Inner (secondPartial 1 1 x ![p₀ 0, v]) (secondPartial 1 1 x ![p₀ 0, v]) = 1) := by
  constructor
  · rintro ⟨ε₁, ε₂, hcan⟩
    exact ⟨fun u hu ↦ by rw [r31Inner_secondPartial_zero_zero hn hx hu,
        hcan.2.2.2.2.2.1 u hu, hcan.2.2.2.1],
      fun v hv ↦ by rw [r31Inner_secondPartial_one_one hn hx hv,
        hcan.2.2.2.2.2.2 v hv, hcan.2.2.2.2.1]⟩
  · rintro ⟨hu_nat, hv_nat⟩; have h02 : (0 : WithTop ℕ∞) + 2 ≤ n := le_trans (by decide) hn
    have hL_sq : ∀ u : ℝ, ![u, p₀ 1] ∈ D → coeffL x ![u, p₀ 1] ^ 2 = 1 :=
      fun u hu ↦ by rw [← r31Inner_secondPartial_zero_zero hn hx hu]; exact hu_nat u hu
    have hN_sq : ∀ v : ℝ, ![p₀ 0, v] ∈ D → coeffN x ![p₀ 0, v] ^ 2 = 1 :=
      fun v hv ↦ by rw [← r31Inner_secondPartial_one_one hn hx hv]; exact hv_nat v hv
    have hp₀_mk : ![p₀ 0, p₀ 1] = p₀ := (fin2_eq_mk p₀).symm
    refine ⟨coeffL x p₀, coeffN x p₀, hx, hgen, hrect.1,
      by simpa [hp₀_mk] using hL_sq (p₀ 0) (by simpa [hp₀_mk] using hrect.1),
      by simpa [hp₀_mk] using hN_sq (p₀ 1) (by simpa [hp₀_mk] using hrect.1), fun u hu ↦ ?_,
      fun v hv ↦ ?_⟩
    · have hsub : Set.uIcc (p₀ 0) u ⊆ {s | ![s, p₀ 1] ∈ D} :=
        fun s hs ↦ by simpa using ((hrect.2 ![u, p₀ 1] hu).1 s hs).2
      exact (sq_one_const_uIcc (((contDiffOn_coeffL hx h02).continuousOn.comp
        (continuous_mk_left (p₀ 1)).continuousOn fun _ h ↦ h).mono hsub)
        fun s hs ↦ hL_sq s (hsub hs)).trans (by simp only [Function.comp_apply, hp₀_mk])
    · have hsub : Set.uIcc (p₀ 1) v ⊆ {t | ![p₀ 0, t] ∈ D} :=
        fun t ht ↦ by simpa using ((hrect.2 ![p₀ 0, v] hv).2 t ht).2
      exact (sq_one_const_uIcc (((contDiffOn_coeffN hx h02).continuousOn.comp
        (continuous_mk_right (p₀ 0)).continuousOn fun _ h ↦ h).mono hsub)
        fun t ht ↦ hN_sq t (hsub ht)).trans (by simp only [Function.comp_apply, hp₀_mk])
end NaturalParameterization

end Papers.arxiv_2111_10599
