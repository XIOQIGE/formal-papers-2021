/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11605.StrongSmoothness
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Conjugate Duality and Cannarsa–Sinestrari Regularity (Lemma 3 and Theorem 2)

This module continues `Papers.arxiv_2104_11605.StrongSmoothness` with Sections 2.5–2.6 of
`main.tex` (`arXiv:2104.11605v1`, `main.tex:396–428`):

1. **Lemma 3 and finite-dimensional conjugate smoothness**:
   `restrictedFenchelConjugateEReal` and `restrictedFenchelConjugate` (plus dual wrappers via
   `InnerProductSpace.toDual`), the `(1 / α)`-strong smoothness and global differentiability of
   the restricted Legendre–Fenchel conjugate on nonempty subsets of finite-dimensional real
   Hilbert spaces (`isStronglySmoothOn_restrictedFenchelConjugate`), and the smooth-to-strongly-
   convex converse (`strongConvexOn_fenchelConjugate_of_isStronglySmoothOn`).
2. **Theorem 2 (Cannarsa–Sinestrari)**:
   equivalence on open convex subsets of finite-dimensional real Hilbert spaces between
   `σ`-strong smoothness (`IsStronglySmoothOn`) and simultaneous `σ`-semiconvexity and
   `σ`-semiconcavity (`IsSemiconvexOn`, `IsSemiconcaveOn`).

## Main declarations

* `restrictedFenchelConjugateEReal`, `restrictedFenchelConjugate`,
  `restrictedFenchelConjugateDualEReal`, `restrictedFenchelConjugateDual`,
  `restrictedFenchelConjugateEReal_empty`,
  `restrictedFenchelConjugate_finite_and_sSup`,
  `isStronglySmoothOn_restrictedFenchelConjugate`,
  `restrictedFenchelConjugateDual_finite_and_sSup`,
  `isStronglySmoothOn_restrictedFenchelConjugateDual`,
  `isStronglySmoothOn_restrictedFenchelConjugate_euclidean`,
  `strongConvexOn_fenchelConjugate_of_isStronglySmoothOn`
* `IsStronglySmoothOn.isSemiconvexOn_and_isSemiconcaveOn`,
  `IsStronglySmoothOn.convexOn_add_and_concaveOn_sub`,
  `isStronglySmoothOn_of_isSemiconvexOn_of_isSemiconcaveOn`,
  `isStronglySmoothOn_iff_isSemiconvexOn_and_isSemiconcaveOn`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, `main.tex:396–428`):

* `\label{lem4}` (`main.tex:396–409`): `restrictedFenchelConjugateEReal`,
  `restrictedFenchelConjugate`, `isStronglySmoothOn_restrictedFenchelConjugate`,
  `restrictedFenchelConjugateDualEReal`, `restrictedFenchelConjugateDual`,
  `restrictedFenchelConjugateDual_finite_and_sSup`,
  `isStronglySmoothOn_restrictedFenchelConjugateDual`,
  `strongConvexOn_fenchelConjugate_of_isStronglySmoothOn`.
* Theorem 2 (`main.tex:414–427`):
  `IsStronglySmoothOn.isSemiconvexOn_and_isSemiconcaveOn`,
  `isStronglySmoothOn_of_isSemiconvexOn_of_isSemiconcaveOn`,
  `isStronglySmoothOn_iff_isSemiconvexOn_and_isSemiconcaveOn`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11605

open Convex Filter Finset Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 5. Lemma 3 and conjugate smoothness -/

section Lemma3

/-- Extended-real Legendre–Fenchel conjugate of `Φ` restricted to `C` (extended by `⊤` off `C`)
with respect to the inner-product pairing `innerₗ E`. -/
noncomputable def restrictedFenchelConjugateEReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (Φ : E → ℝ) (y : E) : EReal :=
  @TauCeti.fenchelConjugate E E _ _ _ _ (innerₗ E)
    (fun x ↦ @ite _ (x ∈ C) (Classical.propDecidable _) (Φ x : EReal) ⊤) y

theorem restrictedFenchelConjugateEReal_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (Φ : E → ℝ) (y : E) :
    restrictedFenchelConjugateEReal C Φ y =
      @TauCeti.fenchelConjugate E E _ _ _ _ (innerₗ E)
        (fun x ↦ @ite _ (x ∈ C) (Classical.propDecidable _) (Φ x : EReal) ⊤) y := by
  rw [restrictedFenchelConjugateEReal]

/-- Real representative of the restricted Legendre–Fenchel conjugate `y ↦ (Φ*_C y).toReal`. -/
noncomputable def restrictedFenchelConjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (Φ : E → ℝ) (y : E) : ℝ :=
  (restrictedFenchelConjugateEReal C Φ y).toReal

theorem restrictedFenchelConjugate_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (Φ : E → ℝ) (y : E) :
    restrictedFenchelConjugate C Φ y = (restrictedFenchelConjugateEReal C Φ y).toReal := by
  rw [restrictedFenchelConjugate]

/-- Extended-real Legendre–Fenchel conjugate of `Φ` restricted to `C`, evaluated on the strong
dual `StrongDual ℝ E` via the Riesz isomorphism `(InnerProductSpace.toDual ℝ E).symm`. -/
noncomputable def restrictedFenchelConjugateDualEReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (Φ : E → ℝ)
    (y : StrongDual ℝ E) : EReal :=
  restrictedFenchelConjugateEReal C Φ ((InnerProductSpace.toDual ℝ E).symm y)

theorem restrictedFenchelConjugateDualEReal_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (Φ : E → ℝ) (y : StrongDual ℝ E) :
    restrictedFenchelConjugateDualEReal C Φ y =
      restrictedFenchelConjugateEReal C Φ ((InnerProductSpace.toDual ℝ E).symm y) := by
  rw [restrictedFenchelConjugateDualEReal]

/-- Real representative of the restricted Legendre–Fenchel conjugate on `StrongDual ℝ E`. -/
noncomputable def restrictedFenchelConjugateDual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (Φ : E → ℝ)
    (y : StrongDual ℝ E) : ℝ :=
  restrictedFenchelConjugate C Φ ((InnerProductSpace.toDual ℝ E).symm y)

theorem restrictedFenchelConjugateDual_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (Φ : E → ℝ) (y : StrongDual ℝ E) :
    restrictedFenchelConjugateDual C Φ y =
      restrictedFenchelConjugate C Φ ((InnerProductSpace.toDual ℝ E).symm y) := by
  rw [restrictedFenchelConjugateDual]

/-- Boundary sharpness when `C = ∅`: `StrongConvexOn ∅ α Φ` holds vacuously for every `α > 0`
and every `Φ`, while `restrictedFenchelConjugateEReal ∅ Φ y = ⊥` for every `y : E`, illustrating why
`C.Nonempty` is required for finiteness of the restricted conjugate. -/
theorem restrictedFenchelConjugateEReal_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (α : ℝ) (Φ : E → ℝ) (y : E) :
    StrongConvexOn (∅ : Set E) α Φ ∧ restrictedFenchelConjugateEReal ∅ Φ y = ⊥ := by
  refine ⟨⟨convex_empty, fun _ hx ↦ by simp at hx⟩, ?_⟩
  rw [restrictedFenchelConjugateEReal_def, TauCeti.fenchelConjugate_eq_bot_iff]
  intro x; simp

private lemma convexOn_exists_supporting_slope_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} {u : E → ℝ}
    (hC_ne : C.Nonempty) (hu : ConvexOn ℝ C u) :
    ∃ (c : E) (d : ℝ), ∀ x ∈ C, ⟪c, x⟫_ℝ + d ≤ u x := by
  classical
  obtain ⟨p₀, hp₀_ri⟩ := hC_ne.intrinsicInterior hu.1
  let A : AffineSubspace ℝ E := affineSpan ℝ C
  have hAne : Nonempty A := ⟨⟨p₀, subset_affineSpan ℝ C (intrinsicInterior_subset hp₀_ri)⟩⟩
  let p₀A : A := ⟨p₀, subset_affineSpan ℝ C (intrinsicInterior_subset hp₀_ri)⟩
  let ψ : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ p₀A
  let ΦA : A.direction → ℝ := fun v ↦ u (ψ v : E)
  let S : Set A.direction := (fun v : A.direction ↦ (ψ v : E)) ⁻¹' C
  have hS_conv : Convex ℝ S :=
    hu.1.affine_preimage (A.subtype.comp ψ.toAffineEquiv.toAffineMap)
  have hΦA_conv : ConvexOn ℝ S ΦA :=
    hu.comp_affineMap (A.subtype.comp ψ.toAffineEquiv.toAffineMap)
  let Ω : Set A.direction := interior S
  have h0_mem : (0 : A.direction) ∈ Ω := by
    obtain ⟨w, hw_int, hw_eq⟩ := mem_intrinsicInterior.mp hp₀_ri
    have hψ0 : ψ 0 = p₀A := by simp [ψ]
    have hp₀_int : p₀A ∈ interior ((↑) ⁻¹' C : Set A) := by
      have : w = p₀A := Subtype.ext hw_eq
      rwa [← this]
    exact preimage_interior_subset_interior_preimage ψ.continuous
      (show ψ 0 ∈ interior ((↑) ⁻¹' C : Set A) by rwa [hψ0])
  obtain ⟨q, hq⟩ := (hΦA_conv.subset interior_subset hS_conv.interior).exists_forall_add_inner_le
    isOpen_interior h0_mem
  have hq_all : ∀ v ∈ S, ΦA 0 + ⟪v, q⟫_ℝ ≤ ΦA v := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | _
    · simp
    · let g : ℝ → ℝ := fun t ↦ ΦA (t • v) - t * ⟪v, q⟫_ℝ
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ S := fun t ht ↦ by
        have hcomb : t • v = (1 - t) • (0 : A.direction) + t • v := by simp
        rw [hcomb]
        exact hS_conv (interior_subset h0_mem) hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
        have hcomp : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ ΦA (t • v)) :=
          ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ by
            simpa only [← smul_assoc, ← add_smul, smul_eq_mul] using
              hΦA_conv.2 (hseg s hs) (hseg t ht) ha hb hab⟩
        have hlin : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ t * ⟪v, q⟫_ℝ) :=
          ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ ↦ by
            simp only [smul_eq_mul]; ring_nf; rfl⟩
        exact hcomp.sub hlin
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_mem
      have hδ : ∃ δ ∈ Set.Ioo (0 : ℝ) 1, δ • v ∈ Ω := by
        let δ : ℝ := min (1 / 2) (r / (2 * (‖v‖ + 1)))
        refine ⟨δ, ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩, hr_ball ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : δ ≤ r / (2 * (‖v‖ + 1)) := min_le_right _ _
        have h2 : ‖v‖ < ‖v‖ + 1 := by linarith
        calc δ * ‖v‖ ≤ (r / (2 * (‖v‖ + 1))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ < (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_left h2 (by positivity)
          _ = r / 2 := by field_simp
          _ < r := by linarith
      obtain ⟨δ, hδ_Ioo, hδ_Ω⟩ := hδ
      have hmin_0 : g 0 ≤ g δ := by
        have hqδ := hq (δ • v) hδ_Ω
        simp only [g, zero_smul, zero_mul, sub_zero] at hqδ ⊢
        rw [inner_smul_left, RCLike.conj_to_real] at hqδ
        linarith
      have hg_1 : g 0 ≤ g 1 := by
        have hmid := hg_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          (sub_nonneg.mpr hδ_Ioo.2.le) hδ_Ioo.1.le (sub_add_cancel 1 δ)
        rw [show (1 - δ) • (0 : ℝ) + δ • (1 : ℝ) = δ by simp, smul_eq_mul, smul_eq_mul] at hmid
        nlinarith [hδ_Ioo.1]
      simp only [g, zero_smul, zero_mul, sub_zero, one_smul, one_mul] at hg_1
      linarith
  let qE : E := (q : A.direction)
  refine ⟨qE, ΦA 0 - ⟪qE, p₀⟫_ℝ, fun x hx ↦ ?_⟩
  let xA : A := ⟨x, subset_affineSpan ℝ C hx⟩
  let v : A.direction := ψ.symm xA
  have hψv : (ψ v : E) = x := by simp [v, xA]
  have hvS : v ∈ S := by
    change (ψ v : E) ∈ C
    rwa [hψv]
  have hv_eq : (v : E) = x - p₀ := by
    have h1 : ψ.symm xA = xA -ᵥ p₀A := rfl
    have h2 : (v : E) = ((xA -ᵥ p₀A : A.direction) : E) := congrArg Subtype.val h1
    simpa only [AffineSubspace.coe_vsub, vsub_eq_sub, xA, p₀A] using h2
  have h1 := hq_all v hvS
  have hΦ0 : ΦA 0 = u p₀ := by simp [ΦA, ψ, p₀A]
  have hΦv : ΦA v = u x := by simp [ΦA, hψv]
  have hin : ⟪v, q⟫_ℝ = ⟪qE, x - p₀⟫_ℝ := by
    rw [real_inner_comm]
    change ⟪(q : E), (v : E)⟫_ℝ = ⟪qE, x - p₀⟫_ℝ
    rw [hv_eq]
  rw [hΦ0, hΦv, hin, inner_sub_right] at h1
  linarith

private lemma strongConvexOn_affine_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} {α : ℝ} {Φ : E → ℝ}
    (hC_ne : C.Nonempty) (hΦ : StrongConvexOn C α Φ) :
    ∃ (c : E) (d : ℝ), ∀ x ∈ C, (α / 2) * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ + d ≤ Φ x := by
  have hshift : ConvexOn ℝ C (fun x ↦ Φ x - (α / 2) * ‖x‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hΦ
  obtain ⟨c, d, hcd⟩ := convexOn_exists_supporting_slope_of_nonempty hC_ne hshift
  refine ⟨c, d, fun x hx ↦ ?_⟩
  linarith [hcd x hx]

/-- On a finite-dimensional real Hilbert space, if `C.Nonempty`, `0 < α`, and
`StrongConvexOn C α Φ`, then `restrictedFenchelConjugateEReal C Φ y` is finite everywhere,
its real representative equals `sSup ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C)`, and for every `y`,
the set `(fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C` is bounded above. -/
theorem restrictedFenchelConjugate_finite_and_sSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC_ne : C.Nonempty)
    {α : ℝ} (hα : 0 < α) {Φ : E → ℝ} (hΦ : StrongConvexOn C α Φ) (y : E) :
    (restrictedFenchelConjugateEReal C Φ y ≠ ⊤ ∧
      restrictedFenchelConjugateEReal C Φ y ≠ ⊥) ∧
      BddAbove ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C) ∧
      restrictedFenchelConjugate C Φ y = sSup ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C) := by
  classical
  obtain ⟨c, d, hlb⟩ := strongConvexOn_affine_lower_bound hC_ne hΦ
  have hquad_bd : ∀ x ∈ C, ⟪y, x⟫_ℝ - Φ x ≤ ‖y - c‖ ^ 2 / (2 * α) - d := fun x hx ↦ by
    have hx_lb := hlb x hx
    have hdiff : ⟪y, x⟫_ℝ - ⟪c, x⟫_ℝ = ⟪y - c, x⟫_ℝ := (inner_sub_left y c x).symm
    have hcs : ⟪y - c, x⟫_ℝ ≤ ‖y - c‖ * ‖x‖ := real_inner_le_norm (y - c) x
    have hsq : 0 ≤ (α * ‖x‖ - ‖y - c‖) ^ 2 := sq_nonneg _
    have hquad_ineq : ‖y - c‖ * ‖x‖ ≤ (α / 2) * ‖x‖ ^ 2 + ‖y - c‖ ^ 2 / (2 * α) := by
      have hmul : 2 * α * (‖y - c‖ * ‖x‖) ≤
          2 * α * ((α / 2) * ‖x‖ ^ 2 + ‖y - c‖ ^ 2 / (2 * α)) := by
        have hid : 2 * α * ((α / 2) * ‖x‖ ^ 2 + ‖y - c‖ ^ 2 / (2 * α)) -
            2 * α * (‖y - c‖ * ‖x‖) = (α * ‖x‖ - ‖y - c‖) ^ 2 := by
          field_simp [hα.ne']
          ring
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    linarith
  have hne_bot : restrictedFenchelConjugateEReal C Φ y ≠ ⊥ := by
    obtain ⟨x₀, hx₀⟩ := hC_ne
    rw [restrictedFenchelConjugateEReal_def]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := x₀) (by simp [hx₀]) y
  have hle_top_bd :
      restrictedFenchelConjugateEReal C Φ y ≤ ((‖y - c‖ ^ 2 / (2 * α) - d : ℝ) : EReal) := by
    rw [restrictedFenchelConjugateEReal_def]
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    by_cases hx : x ∈ C
    · simp only [hx, ↓reduceIte, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [real_inner_comm]
      exact hquad_bd x hx
    · simp only [hx, ↓reduceIte, EReal.sub_top, bot_le]
  have hne_top : restrictedFenchelConjugateEReal C Φ y ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_top_bd
  have hbdd : BddAbove ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C) :=
    ⟨‖y - c‖ ^ 2 / (2 * α) - d, by rintro _ ⟨x, hx, rfl⟩; exact hquad_bd x hx⟩
  have hS_ne : ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hC_ne
    exact ⟨_, x₀, hx₀, rfl⟩
  have hsSup_eq : restrictedFenchelConjugate C Φ y = sSup ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C) := by
    refine le_antisymm ?_ ?_
    · have hle_ereal : restrictedFenchelConjugateEReal C Φ y ≤
          ((sSup ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C) : ℝ) : EReal) := by
        rw [restrictedFenchelConjugateEReal_def]
        refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
        by_cases hx : x ∈ C
        · simp only [hx, ↓reduceIte, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          rw [real_inner_comm]
          exact le_csSup hbdd ⟨x, hx, rfl⟩
        · simp only [hx, ↓reduceIte, EReal.sub_top, bot_le]
      rw [restrictedFenchelConjugate_def, ← EReal.coe_le_coe_iff,
        EReal.coe_toReal hne_top hne_bot]
      exact hle_ereal
    · refine csSup_le hS_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hsub : ((⟪y, x⟫_ℝ - Φ x : ℝ) : EReal) ≤ restrictedFenchelConjugateEReal C Φ y := by
        rw [restrictedFenchelConjugateEReal_def]
        have h := TauCeti.sub_le_fenchelConjugate (innerₗ E)
          (fun z ↦ @ite _ (z ∈ C) (Classical.propDecidable _) (Φ z : EReal) ⊤) x y
        simpa only [hx, ↓reduceIte, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub] using h
      rwa [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hsub
  exact ⟨⟨hne_top, hne_bot⟩, hbdd, hsSup_eq⟩

private lemma restrictedFenchelConjugate_exists_maximizer_seq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC_ne : C.Nonempty)
    {α : ℝ} (hα : 0 < α) {Φ : E → ℝ} (hΦ : StrongConvexOn C α Φ) (y : E) :
    ∃ g : E, (∀ z : E, restrictedFenchelConjugate C Φ y + ⟪g, z - y⟫_ℝ ≤
        restrictedFenchelConjugate C Φ z) ∧
      ∃ seq : ℕ → E, (∀ n, seq n ∈ C) ∧
        Tendsto seq atTop (𝓝 g) ∧
        Tendsto (fun n ↦ ⟪y, seq n⟫_ℝ - Φ (seq n)) atTop
          (𝓝 (restrictedFenchelConjugate C Φ y)) := by
  have hspec := restrictedFenchelConjugate_finite_and_sSup hC_ne hα hΦ y
  have hS_ne : ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hC_ne
    exact ⟨_, x₀, hx₀, rfl⟩
  have happrox : ∀ n : ℕ, ∃ x ∈ C,
      restrictedFenchelConjugate C Φ y - 1 / ((n : ℝ) + 1) < ⟪y, x⟫_ℝ - Φ x := fun n ↦ by
    have hlt : restrictedFenchelConjugate C Φ y - 1 / ((n : ℝ) + 1) <
        sSup ((fun x ↦ ⟪y, x⟫_ℝ - Φ x) '' C) := by
      rw [← hspec.2.2]
      exact sub_lt_self _ (by positivity)
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨x, hx, hx_lt⟩
  choose seq hseq_mem hseq_lt using happrox
  have hseq_le : ∀ n : ℕ, ⟪y, seq n⟫_ℝ - Φ (seq n) ≤ restrictedFenchelConjugate C Φ y := fun n ↦ by
    rw [hspec.2.2]
    exact le_csSup hspec.2.1 ⟨seq n, hseq_mem n, rfl⟩
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (α * ε ^ 2))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm1 : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    have hn1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hmid_mem : (1 / 2 : ℝ) • seq m + (1 / 2 : ℝ) • seq n ∈ C :=
      hΦ.1 (hseq_mem m) (hseq_mem n) (by norm_num) (by norm_num) (by norm_num)
    have hsc := hΦ.2 (hseq_mem m) (hseq_mem n)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_le : ⟪y, (1 / 2 : ℝ) • seq m + (1 / 2 : ℝ) • seq n⟫_ℝ -
        Φ ((1 / 2 : ℝ) • seq m + (1 / 2 : ℝ) • seq n) ≤
        restrictedFenchelConjugate C Φ y := by
      rw [hspec.2.2]
      exact le_csSup hspec.2.1 ⟨_, hmid_mem, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hmid_le
    simp only [smul_eq_mul] at hsc
    have hdiff_m := hseq_lt m
    have hdiff_n := hseq_lt n
    have hbound_sq : (α / 8) * ‖seq m - seq n‖ ^ 2 < 1 / ((N : ℝ) + 1) := by
      have hinv_m : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hm1
      have hinv_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hn1
      linarith
    have h1 : 1 / ((N : ℝ) + 1) < (α * ε ^ 2) / 8 := by
      have hNpos : 0 < (N : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hNpos (by positivity)]
      have hgt : 8 / (α * ε ^ 2) < (N : ℝ) := hN
      have hmul := mul_lt_mul_of_pos_left hgt (by positivity : 0 < α * ε ^ 2)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith [show 0 < α * ε ^ 2 by positivity]
    have h2 : (α / 8) * ‖seq m - seq n‖ ^ 2 < (α / 8) * ε ^ 2 := by linarith
    have h3 : ‖seq m - seq n‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left h2 (by positivity)
    rw [dist_eq_norm]
    exact (abs_lt_of_sq_lt_sq' h3 hε.le).2
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  have hval_lim : Tendsto (fun n ↦ ⟪y, seq n⟫_ℝ - Φ (seq n)) atTop
      (𝓝 (restrictedFenchelConjugate C Φ y)) := by
    have hlo : Tendsto (fun n : ℕ ↦ restrictedFenchelConjugate C Φ y - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (restrictedFenchelConjugate C Φ y)) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := restrictedFenchelConjugate C Φ y)).sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n ↦ (hseq_lt n).le) hseq_le
  refine ⟨g, fun z ↦ ?_, seq, hseq_mem, hg_lim, hval_lim⟩
  have hspec_z := restrictedFenchelConjugate_finite_and_sSup hC_ne hα hΦ z
  have hseq_z : ∀ n : ℕ, (⟪y, seq n⟫_ℝ - Φ (seq n)) + ⟪g, z - y⟫_ℝ +
      ⟪seq n - g, z - y⟫_ℝ ≤ restrictedFenchelConjugate C Φ z := fun n ↦ by
    have hle_sup : ⟪z, seq n⟫_ℝ - Φ (seq n) ≤ restrictedFenchelConjugate C Φ z := by
      rw [hspec_z.2.2]
      exact le_csSup hspec_z.2.1 ⟨seq n, hseq_mem n, rfl⟩
    have hid : ⟪z, seq n⟫_ℝ - Φ (seq n) =
        (⟪y, seq n⟫_ℝ - Φ (seq n)) + ⟪g, z - y⟫_ℝ + ⟪seq n - g, z - y⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (seq n) z, real_inner_comm (seq n) y]
      ring
    linarith
  have hlim_lhs : Tendsto (fun n ↦ (⟪y, seq n⟫_ℝ - Φ (seq n)) + ⟪g, z - y⟫_ℝ +
      ⟪seq n - g, z - y⟫_ℝ) atTop
      (𝓝 (restrictedFenchelConjugate C Φ y + ⟪g, z - y⟫_ℝ + 0)) := by
    have hzero : Tendsto (fun n ↦ ⟪seq n - g, z - y⟫_ℝ) atTop (𝓝 0) := by
      simpa only [sub_self, inner_zero_left] using
        ((hg_lim.sub (tendsto_const_nhds (x := g))).inner (tendsto_const_nhds (x := z - y)))
    exact (hval_lim.add (tendsto_const_nhds (x := ⟪g, z - y⟫_ℝ))).add hzero
  simpa only [add_zero] using le_of_tendsto hlim_lhs (Eventually.of_forall hseq_z)

/-- On a finite-dimensional real Hilbert space `E`, if `C : Set E` is nonempty, `0 < α`, and
`StrongConvexOn C α Φ` (with no continuity or closedness assumptions on `C` or `Φ`), then
`restrictedFenchelConjugate C Φ` is everywhere finite, convex on `Set.univ`, everywhere
differentiable, and `(1 / α)`-strongly smooth on `Set.univ`. -/
theorem isStronglySmoothOn_restrictedFenchelConjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC_ne : C.Nonempty)
    {α : ℝ} (hα : 0 < α) {Φ : E → ℝ} (hΦ : StrongConvexOn C α Φ) :
    (∀ y : E, restrictedFenchelConjugateEReal C Φ y ≠ ⊤ ∧
        restrictedFenchelConjugateEReal C Φ y ≠ ⊥) ∧
      ConvexOn ℝ Set.univ (restrictedFenchelConjugate C Φ) ∧
      Differentiable ℝ (restrictedFenchelConjugate C Φ) ∧
      IsStronglySmoothOn Set.univ (1 / α) (restrictedFenchelConjugate C Φ) := by
  classical
  let φEReal : E → EReal := fun y ↦ restrictedFenchelConjugateEReal C Φ y
  let φ : E → ℝ := restrictedFenchelConjugate C Φ
  have hfin : ∀ y : E, φEReal y ≠ ⊤ ∧ φEReal y ≠ ⊥ := fun y ↦
    (restrictedFenchelConjugate_finite_and_sSup hC_ne hα hΦ y).1
  have hepi : Convex ℝ {p : E × ℝ | φEReal p.1 ≤ p.2} := by
    have heq : φEReal = TauCeti.fenchelConjugate (innerₗ E)
        (fun x ↦ if x ∈ C then (Φ x : EReal) else ⊤) := by
      ext y; exact restrictedFenchelConjugateEReal_def C Φ y
    rw [heq]
    exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) _
  have hdom : {y : E | φEReal y ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun y ↦ (hfin y).1
  have hconv : ConvexOn ℝ Set.univ φ := by
    have hto := TauCeti.convexOn_toReal hepi fun y ↦ (hfin y).2
    rw [hdom] at hto
    exact hto
  choose g hg_sub seq hseq_mem hseq_lim hval_lim using
    fun y : E ↦ restrictedFenchelConjugate_exists_maximizer_seq hC_ne hα hΦ y
  have hg_mono : ∀ y z : E, α * ‖g y - g z‖ ^ 2 ≤ ⟪y - z, g y - g z⟫_ℝ := fun y z ↦ by
    have hlam : ∀ t : ℝ, 0 < t → t < 1 →
        (1 - t) * α * ‖g y - g z‖ ^ 2 ≤ ⟪y - z, g y - g z⟫_ℝ := fun t ht0 ht1 ↦ by
      have hseq_ineq : ∀ n : ℕ,
          (1 - t) * α * ‖seq y n - seq z n‖ ^ 2 ≤
            (φ y - (⟪y, seq y n⟫_ℝ - Φ (seq y n))) / t +
              (φ z - (⟪z, seq z n⟫_ℝ - Φ (seq z n))) / t +
              ⟪y - z, seq y n - seq z n⟫_ℝ := fun n ↦ by
        have hm1 : (1 - t) • seq y n + t • seq z n ∈ C :=
          hΦ.1 (hseq_mem y n) (hseq_mem z n) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
        have hm2 : t • seq y n + (1 - t) • seq z n ∈ C :=
          hΦ.1 (hseq_mem y n) (hseq_mem z n) ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
        have hsc1 := hΦ.2 (hseq_mem y n) (hseq_mem z n)
          (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
        have hsc2 := hΦ.2 (hseq_mem y n) (hseq_mem z n)
          ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
        simp only [smul_eq_mul] at hsc1 hsc2
        have hsy := restrictedFenchelConjugate_finite_and_sSup hC_ne hα hΦ y
        have hsz := restrictedFenchelConjugate_finite_and_sSup hC_ne hα hΦ z
        have hub1 : ⟪y, (1 - t) • seq y n + t • seq z n⟫_ℝ -
            Φ ((1 - t) • seq y n + t • seq z n) ≤ φ y := by
          dsimp only [φ]; rw [hsy.2.2]; exact le_csSup hsy.2.1 ⟨_, hm1, rfl⟩
        have hub2 : ⟪z, t • seq y n + (1 - t) • seq z n⟫_ℝ -
            Φ (t • seq y n + (1 - t) • seq z n) ≤ φ z := by
          dsimp only [φ]; rw [hsz.2.2]; exact le_csSup hsz.2.1 ⟨_, hm2, rfl⟩
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hub1 hub2
        have hinner_diff : ⟪y - z, seq y n - seq z n⟫_ℝ =
            ⟪y, seq y n⟫_ℝ - ⟪y, seq z n⟫_ℝ - ⟪z, seq y n⟫_ℝ + ⟪z, seq z n⟫_ℝ := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
        have hcomb : t * (1 - t) * α * ‖seq y n - seq z n‖ ^ 2 ≤
            (φ y - (⟪y, seq y n⟫_ℝ - Φ (seq y n))) +
              (φ z - (⟪z, seq z n⟫_ℝ - Φ (seq z n))) +
              t * ⟪y - z, seq y n - seq z n⟫_ℝ := by
          have hsc_sum : t * (1 - t) * α * ‖seq y n - seq z n‖ ^ 2 ≤
              Φ (seq y n) + Φ (seq z n) -
                (Φ ((1 - t) • seq y n + t • seq z n) + Φ (t • seq y n + (1 - t) • seq z n)) := by
            linarith
          have hin_sum : (1 - t) * ⟪y, seq y n⟫_ℝ + t * ⟪y, seq z n⟫_ℝ +
              (t * ⟪z, seq y n⟫_ℝ + (1 - t) * ⟪z, seq z n⟫_ℝ) =
              ⟪y, seq y n⟫_ℝ + ⟪z, seq z n⟫_ℝ - t * ⟪y - z, seq y n - seq z n⟫_ℝ := by
            rw [hinner_diff]; ring
          linarith
        have hmul := div_le_div_of_nonneg_right hcomb ht0.le
        have h1 : t * (1 - t) * α * ‖seq y n - seq z n‖ ^ 2 / t =
            (1 - t) * α * ‖seq y n - seq z n‖ ^ 2 := by
          field_simp [ht0.ne']
        have h2 : ((φ y - (⟪y, seq y n⟫_ℝ - Φ (seq y n))) +
            (φ z - (⟪z, seq z n⟫_ℝ - Φ (seq z n))) +
            t * ⟪y - z, seq y n - seq z n⟫_ℝ) / t =
            (φ y - (⟪y, seq y n⟫_ℝ - Φ (seq y n))) / t +
              (φ z - (⟪z, seq z n⟫_ℝ - Φ (seq z n))) / t +
              ⟪y - z, seq y n - seq z n⟫_ℝ := by
          field_simp [ht0.ne']
        linarith
      have hlim_lhs : Tendsto (fun n ↦ (1 - t) * α * ‖seq y n - seq z n‖ ^ 2) atTop
          (𝓝 ((1 - t) * α * ‖g y - g z‖ ^ 2)) :=
        (((hseq_lim y).sub (hseq_lim z)).norm.pow 2).const_mul ((1 - t) * α)
      have hlim_rhs : Tendsto (fun n ↦ (φ y - (⟪y, seq y n⟫_ℝ - Φ (seq y n))) / t +
            (φ z - (⟪z, seq z n⟫_ℝ - Φ (seq z n))) / t +
            ⟪y - z, seq y n - seq z n⟫_ℝ) atTop
          (𝓝 (0 + 0 + ⟪y - z, g y - g z⟫_ℝ)) := by
        have h1 : Tendsto (fun n ↦ (φ y - (⟪y, seq y n⟫_ℝ - Φ (seq y n))) / t) atTop (𝓝 0) := by
          have hsub : Tendsto (fun n ↦ φ y - (⟪y, seq y n⟫_ℝ - Φ (seq y n))) atTop (𝓝 0) := by
            have hv := hval_lim y
            change Tendsto (fun n ↦ ⟪y, seq y n⟫_ℝ - Φ (seq y n)) atTop (𝓝 (φ y)) at hv
            simpa only [sub_self] using (tendsto_const_nhds (x := φ y)).sub hv
          simpa only [zero_div] using hsub.div_const t
        have h2 : Tendsto (fun n ↦ (φ z - (⟪z, seq z n⟫_ℝ - Φ (seq z n))) / t) atTop (𝓝 0) := by
          have hsub : Tendsto (fun n ↦ φ z - (⟪z, seq z n⟫_ℝ - Φ (seq z n))) atTop (𝓝 0) := by
            have hv := hval_lim z
            change Tendsto (fun n ↦ ⟪z, seq z n⟫_ℝ - Φ (seq z n)) atTop (𝓝 (φ z)) at hv
            simpa only [sub_self] using (tendsto_const_nhds (x := φ z)).sub hv
          simpa only [zero_div] using hsub.div_const t
        have h3 : Tendsto (fun n ↦ ⟪y - z, seq y n - seq z n⟫_ℝ) atTop
            (𝓝 ⟪y - z, g y - g z⟫_ℝ) :=
          tendsto_const_nhds.inner ((hseq_lim y).sub (hseq_lim z))
        exact (h1.add h2).add h3
      simpa only [zero_add] using le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (Eventually.of_forall hseq_ineq)
    have hlim_t : Tendsto (fun t : ℝ ↦ (1 - t) * α * ‖g y - g z‖ ^ 2) (𝓝[>] 0)
        (𝓝 ((1 - 0) * α * ‖g y - g z‖ ^ 2)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * α * ‖g y - g z‖ ^ 2 ≤ ⟪y - z, g y - g z⟫_ℝ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hlam t ht.1 ht.2
    simpa only [sub_zero, one_mul] using le_of_tendsto hlim_t hev
  have hg_lip : ∀ y z : E, ‖g y - g z‖ ≤ (1 / α) * ‖y - z‖ := fun y z ↦ by
    rcases eq_or_ne (g y - g z) 0 with h0 | hne
    · rw [h0, norm_zero]; positivity
    · have hpos : 0 < ‖g y - g z‖ := norm_pos_iff.mpr hne
      have hcs : α * ‖g y - g z‖ ^ 2 ≤ ‖y - z‖ * ‖g y - g z‖ :=
        (hg_mono y z).trans (real_inner_le_norm (y - z) (g y - g z))
      have h1 : α * ‖g y - g z‖ ≤ ‖y - z‖ :=
        le_of_mul_le_mul_right (by nlinarith : (α * ‖g y - g z‖) * ‖g y - g z‖ ≤
          ‖y - z‖ * ‖g y - g z‖) hpos
      rw [one_div_mul_eq_div, le_div_iff₀ hα]
      linarith
  have hgrad : ∀ y : E, HasGradientAt φ (g y) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
    have hball : Metric.ball y (ε * α) ∈ 𝓝 y := Metric.ball_mem_nhds y (by positivity)
    filter_upwards [hball] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hlow : 0 ≤ φ z - φ y - ⟪g y, z - y⟫_ℝ := by linarith [hg_sub y z]
    have hupp : φ z - φ y - ⟪g y, z - y⟫_ℝ ≤ (1 / α) * ‖z - y‖ ^ 2 := by
      have hz_sub := hg_sub z y
      have h1 : φ z - φ y - ⟪g y, z - y⟫_ℝ ≤ ⟪g z - g y, z - y⟫_ℝ := by
        rw [inner_sub_left]
        have : y - z = -(z - y) := by abel
        rw [this, inner_neg_right] at hz_sub
        linarith
      have h2 := (real_inner_le_norm (g z - g y) (z - y)).trans
        (mul_le_mul_of_nonneg_right (hg_lip z y) (norm_nonneg _))
      linarith [show (1 / α * ‖z - y‖) * ‖z - y‖ = (1 / α) * ‖z - y‖ ^ 2 by ring]
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlow]
    have hmul : (1 / α) * ‖z - y‖ ≤ ε := by
      rw [one_div_mul_eq_div, div_le_iff₀ hα]
      exact hz.le
    calc φ z - φ y - ⟪g y, z - y⟫_ℝ ≤ (1 / α) * ‖z - y‖ ^ 2 := hupp
      _ = ((1 / α) * ‖z - y‖) * ‖z - y‖ := by ring
      _ ≤ ε * ‖z - y‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  have hdiff : Differentiable ℝ φ := fun y ↦ (hgrad y).differentiableAt
  have hfderiv_eq : ∀ y : E, fderiv ℝ φ y = InnerProductSpace.toDual ℝ E (g y) :=
    fun y ↦ (hgrad y).hasFDerivAt.fderiv
  have hc1 : ContDiffOn ℝ 1 φ Set.univ := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_univ]
    refine ⟨hdiff.differentiableOn, fun h ↦ by contradiction, ?_⟩
    rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 by rfl, contDiffOn_zero]
    refine (continuous_iff_continuousAt.mpr fun y ↦ ?_).continuousOn
    have hlip : LipschitzWith (Real.toNNReal (1 / α)) (fderiv ℝ φ) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, hfderiv_eq y₁, hfderiv_eq y₂, ← map_sub,
          LinearIsometryEquiv.norm_map, Real.coe_toNNReal _ (by positivity)]
        exact hg_lip y₁ y₂
    exact hlip.continuous.continuousAt
  refine ⟨hfin, hconv, hdiff, isStronglySmoothOn_def Set.univ (1 / α) φ |>.mpr
    ⟨by positivity, hc1, fun x _ y _ ↦ ?_⟩⟩
  rw [hfderiv_eq x, hfderiv_eq y, ← map_sub, LinearIsometryEquiv.norm_map]
  exact hg_lip x y

/-- Specialization of `isStronglySmoothOn_restrictedFenchelConjugate` to
`EuclideanSpace ℝ (Fin N)`. -/
theorem isStronglySmoothOn_restrictedFenchelConjugate_euclidean {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} (hC_ne : C.Nonempty) {α : ℝ} (hα : 0 < α)
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} (hΦ : StrongConvexOn C α Φ) :
    (∀ y : EuclideanSpace ℝ (Fin N), restrictedFenchelConjugateEReal C Φ y ≠ ⊤ ∧
        restrictedFenchelConjugateEReal C Φ y ≠ ⊥) ∧
      ConvexOn ℝ Set.univ (restrictedFenchelConjugate C Φ) ∧
      Differentiable ℝ (restrictedFenchelConjugate C Φ) ∧
      IsStronglySmoothOn Set.univ (1 / α) (restrictedFenchelConjugate C Φ) :=
  isStronglySmoothOn_restrictedFenchelConjugate hC_ne hα hΦ

/-- Dual-space supremum identity for `restrictedFenchelConjugateDual` on `StrongDual ℝ E`:
under `C.Nonempty`, `0 < α`, and `StrongConvexOn C α Φ`, the extended-real conjugate
`restrictedFenchelConjugateDualEReal C Φ y` is finite, `(fun x ↦ y x - Φ x) '' C` is bounded
above, and `restrictedFenchelConjugateDual C Φ y = sSup ((fun x ↦ y x - Φ x) '' C)`. -/
theorem restrictedFenchelConjugateDual_finite_and_sSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC_ne : C.Nonempty)
    {α : ℝ} (hα : 0 < α) {Φ : E → ℝ} (hΦ : StrongConvexOn C α Φ) (y : StrongDual ℝ E) :
    (restrictedFenchelConjugateDualEReal C Φ y ≠ ⊤ ∧
      restrictedFenchelConjugateDualEReal C Φ y ≠ ⊥) ∧
      BddAbove ((fun x ↦ y x - Φ x) '' C) ∧
      restrictedFenchelConjugateDual C Φ y = sSup ((fun x ↦ y x - Φ x) '' C) := by
  have hfn : (fun x ↦ ⟪(InnerProductSpace.toDual ℝ E).symm y, x⟫_ℝ - Φ x) =
      fun x ↦ y x - Φ x := by
    ext x; rw [InnerProductSpace.toDual_symm_apply]
  have h := restrictedFenchelConjugate_finite_and_sSup hC_ne hα hΦ
    ((InnerProductSpace.toDual ℝ E).symm y)
  rw [hfn] at h
  simpa only [restrictedFenchelConjugateDualEReal_def, restrictedFenchelConjugateDual_def] using h

/-- Dual-space regularity of the restricted Legendre–Fenchel conjugate on `StrongDual ℝ E`: under
`C.Nonempty`, `0 < α`, and `StrongConvexOn C α Φ`, `restrictedFenchelConjugateDual C Φ` is
everywhere finite, convex on `Set.univ`, everywhere Fréchet differentiable, and `(1 / α)`-strongly
smooth on `Set.univ`. -/
theorem isStronglySmoothOn_restrictedFenchelConjugateDual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC_ne : C.Nonempty)
    {α : ℝ} (hα : 0 < α) {Φ : E → ℝ} (hΦ : StrongConvexOn C α Φ) :
    (∀ y : StrongDual ℝ E, restrictedFenchelConjugateDualEReal C Φ y ≠ ⊤ ∧
        restrictedFenchelConjugateDualEReal C Φ y ≠ ⊥) ∧
      ConvexOn ℝ Set.univ (restrictedFenchelConjugateDual C Φ) ∧
      Differentiable ℝ (restrictedFenchelConjugateDual C Φ) ∧
      IsStronglySmoothOn Set.univ (1 / α) (restrictedFenchelConjugateDual C Φ) := by
  obtain ⟨hfin, hconv, hdiff, hsmooth⟩ := isStronglySmoothOn_restrictedFenchelConjugate hC_ne hα hΦ
  let e : StrongDual ℝ E →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hcomp_eq : restrictedFenchelConjugateDual C Φ = restrictedFenchelConjugate C Φ ∘ e := by
    ext y; exact restrictedFenchelConjugateDual_def C Φ y
  refine ⟨fun y ↦ hfin (e y), ?_, ?_, ?_⟩
  · rw [hcomp_eq]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa only [Function.comp_apply, map_add, map_smul, smul_eq_mul] using
      hconv.2 (Set.mem_univ (e x)) (Set.mem_univ (e y)) ha hb hab
  · rw [hcomp_eq]
    exact hdiff.comp e.differentiable
  · refine isStronglySmoothOn_def Set.univ (1 / α) (restrictedFenchelConjugateDual C Φ) |>.mpr
      ⟨by positivity, ?_, fun x _ y _ ↦ ?_⟩
    · rw [hcomp_eq]
      exact (hsmooth.contDiffOn.comp e.contDiff.contDiffOn (fun _ _ ↦ Set.mem_univ _))
    · have hfderiv_comp : ∀ z : StrongDual ℝ E,
          fderiv ℝ (restrictedFenchelConjugateDual C Φ) z =
            (fderiv ℝ (restrictedFenchelConjugate C Φ) (e z)).comp e := fun z ↦ by
        rw [hcomp_eq]
        exact ((hdiff (e z)).hasFDerivAt.comp z e.hasFDerivAt).fderiv
      rw [hfderiv_comp x, hfderiv_comp y, ← ContinuousLinearMap.sub_comp]
      have hsub_le :
          ‖(fderiv ℝ (restrictedFenchelConjugate C Φ) (e x) -
              fderiv ℝ (restrictedFenchelConjugate C Φ) (e y)).comp e‖ ≤
            ‖fderiv ℝ (restrictedFenchelConjugate C Φ) (e x) -
              fderiv ℝ (restrictedFenchelConjugate C Φ) (e y)‖ * ‖e‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have he_le : ‖e‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        have hnorm : ‖e v‖ = ‖v‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map v
        rw [hnorm, one_mul]
      have hlip := hsmooth.lipschitz_fderiv (Set.mem_univ (e x)) (Set.mem_univ (e y))
      have hnorm_exy : ‖e x - e y‖ = ‖x - y‖ := by
        change ‖(InnerProductSpace.toDual ℝ E).symm x - (InnerProductSpace.toDual ℝ E).symm y‖ =
          ‖x - y‖
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      calc ‖(fderiv ℝ (restrictedFenchelConjugate C Φ) (e x) -
              fderiv ℝ (restrictedFenchelConjugate C Φ) (e y)).comp e‖
          ≤ ‖fderiv ℝ (restrictedFenchelConjugate C Φ) (e x) -
              fderiv ℝ (restrictedFenchelConjugate C Φ) (e y)‖ * ‖e‖ := hsub_le
        _ ≤ ‖fderiv ℝ (restrictedFenchelConjugate C Φ) (e x) -
              fderiv ℝ (restrictedFenchelConjugate C Φ) (e y)‖ * 1 :=
            mul_le_mul_of_nonneg_left he_le (norm_nonneg _)
        _ ≤ (1 / α) * ‖e x - e y‖ := by simpa only [mul_one] using hlip
        _ = (1 / α) * ‖x - y‖ := by rw [hnorm_exy]

/-- Converse Fenchel–conjugate regularity: if `Φ : E → ℝ` is convex and `σ`-strongly smooth on
`Set.univ` (`0 < σ`), then its Fenchel conjugate
`y ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (Φ x : EReal)) y).toReal` is
`(1 / σ)`-strongly convex on its effective domain
`{y : E | TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (Φ x : EReal)) y ≠ ⊤}`. -/
theorem strongConvexOn_fenchelConjugate_of_isStronglySmoothOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {σ : ℝ} {Φ : E → ℝ}
    (hσ : 0 < σ) (hconv : ConvexOn ℝ Set.univ Φ) (hsmooth : IsStronglySmoothOn Set.univ σ Φ) :
    StrongConvexOn
      {y : E | TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (Φ x : EReal)) y ≠ ⊤}
      (1 / σ)
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (Φ x : EReal)) y).toReal) := by
  have hLip : TauCeti.HasLipschitzGrad σ Φ (gradient Φ) := by
    refine ⟨hσ.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · exact (hsmooth.differentiableAt isOpen_univ (mem_univ x)).hasGradientAt.hasFDerivAt
    · simpa only [gradient, ← map_sub, LinearIsometryEquiv.norm_map] using
        hsmooth.lipschitz_fderiv (mem_univ x) (mem_univ y)
  exact TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hσ hconv hLip

end Lemma3

/-! ### 6. Theorem 2 (`main.tex:414–427`): Cannarsa–Sinestrari equivalence -/

section Theorem2

/-- On an open convex subset `C` of a real Hilbert space, every `σ`-strongly smooth function `Φ` is
simultaneously `σ`-semiconvex and `σ`-semiconcave on `C` (i.e. `x ↦ Φ x + (σ / 2) * ‖x‖ ^ 2` is
convex and `x ↦ Φ x - (σ / 2) * ‖x‖ ^ 2` is concave on `C`). -/
theorem IsStronglySmoothOn.isSemiconvexOn_and_isSemiconcaveOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} {σ : ℝ}
    {Φ : E → ℝ} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hsmooth : IsStronglySmoothOn C σ Φ) :
    IsSemiconvexOn C σ Φ ∧ IsSemiconcaveOn C σ Φ := by
  have hupper_neg : ∀ ⦃f : E → ℝ⦄, IsStronglySmoothOn C σ f →
      ConvexOn ℝ C (fun x ↦ (σ / 2) * ‖x‖ ^ 2 - f x) := fun f hf ↦ by
    have hgrad : ∀ x ∈ C, HasGradientAt f (gradient f x) x := fun x hx ↦
      (hf.differentiableAt hC_open hx).hasGradientAt
    have hlip : LipschitzOnWith (Real.toNNReal σ) (gradient f) C :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal σ hf.nonneg]
        exact (isStronglySmoothOn_iff_gradient_lipschitz.mp hf).2.2 hx hy
    have hcont : ContinuousOn f C := fun x hx ↦
      (hf.differentiableAt hC_open hx).continuousAt.continuousWithinAt
    refine convexOn_half_norm_sq_sub_of_symm_second_diff hC_conv hcont fun x h hx hplus hminus ↦ ?_
    have habs := abs_symm_second_diff_le_of_lipschitzOnWith_gradient hC_conv hgrad hlip
      hx hplus hminus
    rw [Real.coe_toNNReal σ hf.nonneg] at habs
    exact (abs_le.mp habs).2
  have hconc : IsSemiconcaveOn C σ Φ :=
    isSemiconcaveOn_iff_convexOn_half_norm_sq_sub.mpr (hupper_neg hsmooth)
  have hconv : IsSemiconvexOn C σ Φ := by
    rw [isSemiconvexOn_iff_convexOn_add_norm_sq]
    have h1 := hupper_neg hsmooth.neg
    convert h1 using 2 with x
    simp only [Pi.neg_apply]
    ring
  exact ⟨hconv, hconc⟩

/-- Quadratic-shift regularity: on an open convex subset `C` of a real Hilbert space, if
`IsStronglySmoothOn C σ Φ`, then `x ↦ Φ x + (σ / 2) * ‖x‖ ^ 2` is convex on `C` and
`x ↦ Φ x - (σ / 2) * ‖x‖ ^ 2` is concave on `C`. -/
theorem IsStronglySmoothOn.convexOn_add_and_concaveOn_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} {σ : ℝ}
    {Φ : E → ℝ} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hsmooth : IsStronglySmoothOn C σ Φ) :
    ConvexOn ℝ C (fun x ↦ Φ x + (σ / 2) * ‖x‖ ^ 2) ∧
      ConcaveOn ℝ C (fun x ↦ Φ x - (σ / 2) * ‖x‖ ^ 2) := by
  have h := hsmooth.isSemiconvexOn_and_isSemiconcaveOn hC_open hC_conv
  exact ⟨isSemiconvexOn_iff_convexOn_add_norm_sq.mp h.1,
    isSemiconcaveOn_iff_concaveOn_sub_norm_sq.mp h.2⟩

/-- Cannarsa–Sinestrari converse: on an open convex subset `C` of a finite-dimensional real Hilbert
space, if `0 < σ`, `IsSemiconvexOn C σ Φ`, and `IsSemiconcaveOn C σ Φ`, then
`IsStronglySmoothOn C σ Φ`. -/
theorem isStronglySmoothOn_of_isSemiconvexOn_of_isSemiconcaveOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) {σ : ℝ} (hσ : 0 < σ) {Φ : E → ℝ}
    (hscv : IsSemiconvexOn C σ Φ) (hscc : IsSemiconcaveOn C σ Φ) :
    IsStronglySmoothOn C σ Φ := by
  have hconv : ConvexOn ℝ C (fun x ↦ Φ x + (σ / 2) * ‖x‖ ^ 2) :=
    isSemiconvexOn_iff_convexOn_add_norm_sq.mp hscv
  have hconc : ConvexOn ℝ C (fun x ↦ (σ / 2) * ‖x‖ ^ 2 - Φ x) :=
    isSemiconcaveOn_iff_convexOn_half_norm_sq_sub.mp hscc
  have hcont_add : ContinuousOn (fun x ↦ Φ x + (σ / 2) * ‖x‖ ^ 2) C := by
    simpa only [hC_open.interior_eq] using hconv.continuousOn_interior
  have hcont : ContinuousOn Φ C := by
    have hq : ContinuousOn (fun x : E ↦ (σ / 2) * ‖x‖ ^ 2) C :=
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn
    convert hcont_add.sub hq using 1
    ext x; simp only [Pi.sub_apply]; ring
  have hgrad : ∀ x ∈ C, HasGradientAt Φ (gradient Φ x) x := fun x hx ↦ by
    have hx_int : x ∈ interior C := by rwa [hC_open.interior_eq]
    obtain ⟨g, ⟨hg, _⟩, _⟩ := existsUnique_hasGradientAt_of_semiconvex_of_semiconcave hx_int
      (hcont.continuousAt (hC_open.mem_nhds hx)) hconv hconc
    rwa [hg.gradient]
  have hcont_grad : ContinuousOn (gradient Φ) C := fun x₀ hx₀ ↦ by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hC_open x₀ hx₀
    set r : ℝ := ρ / 3
    have hr : 0 < r := by positivity
    have h2r_sub : Metric.closedBall x₀ (2 * r) ⊆ C :=
      (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hball
    have hr_sub : Metric.closedBall x₀ r ⊆ C :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans h2r_sub
    obtain ⟨g, hg_grad, hg_lip⟩ := exists_lipschitzOnWith_gradient_on_closedBall hr hσ.le hσ.le
      (hcont.mono h2r_sub) (hconv.subset h2r_sub (convex_closedBall x₀ (2 * r)))
      (hconc.subset h2r_sub (convex_closedBall x₀ (2 * r)))
    have hge_eq : Set.EqOn (gradient Φ) g (Metric.closedBall x₀ r) := fun x hx ↦
      (hg_grad x hx).unique (hgrad x (hr_sub hx)) |>.symm
    have hlip_eq : LipschitzOnWith ⟨2 * σ + 4 * σ, by positivity⟩ (gradient Φ)
        (Metric.closedBall x₀ r) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [hge_eq hx, hge_eq hy]
      exact hg_lip.dist_le_mul x hx y hy
    exact (hlip_eq.continuousOn.continuousWithinAt
      (Metric.mem_closedBall_self hr.le)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x₀ hr))
  have hc1 : ContDiffOn ℝ 1 Φ C := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hC_open]
    refine ⟨fun x hx ↦ (hgrad x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by contradiction, ?_⟩
    rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 by rfl, contDiffOn_zero]
    have hcomp : fderiv ℝ Φ = (InnerProductSpace.toDual ℝ E) ∘ gradient Φ := by ext x v; simp
    rw [hcomp]
    exact (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hcont_grad
  have hball_lip : ∀ a ∈ C, ∀ b ∈ C,
      Metric.closedBall ((1 / 2 : ℝ) • (a + b)) (‖b - a‖) ⊆ C →
      ‖gradient Φ b - gradient Φ a‖ ≤ σ * ‖b - a‖ := by
    intro a ha b hb hmid_ball
    rcases eq_or_ne a b with rfl | hab
    · simp
    let m : E := (1 / 2 : ℝ) • (a + b)
    have h_ineq : ∀ v : E, ‖v‖ ≤ (1 / 2 : ℝ) * ‖b - a‖ →
        ⟪gradient Φ b - gradient Φ a, v⟫_ℝ ≤ σ * ‖v‖ ^ 2 + (σ / 4) * ‖b - a‖ ^ 2 := by
      intro v hv
      have hv_le : ‖v‖ ≤ ‖b - a‖ := hv.trans (by linarith [norm_nonneg (b - a)])
      have hu1_mem : m + v ∈ C := hmid_ball <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hv_le
      have hu2_mem : m - v ∈ C := hmid_ball <| by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_le
      have hba := quad_bounds_of_hasGradientAt_of_semiconvex_of_semiconcave ha (hgrad a ha)
        hconv hconc
      have hbb := quad_bounds_of_hasGradientAt_of_semiconvex_of_semiconcave hb (hgrad b hb)
        hconv hconc
      have ha_up := (hba (m + v) hu1_mem).2; have hb_lo := (hbb (m + v) hu1_mem).1
      have ha_lo := (hba (m - v) hu2_mem).1; have hb_up := (hbb (m - v) hu2_mem).2
      let d : E := (1 / 2 : ℝ) • (b - a)
      have hsub1 : (m + v) - a = d + v := by dsimp only [m, d]; module
      have hsub2 : (m + v) - b = -(d - v) := by dsimp only [m, d]; module
      have hsub3 : (m - v) - a = d - v := by dsimp only [m, d]; module
      have hsub4 : (m - v) - b = -(d + v) := by dsimp only [m, d]; module
      have hnorm_sum : ‖d + v‖ ^ 2 + ‖d - v‖ ^ 2 = 2 * ‖d‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
        linarith [norm_add_sq_real d v, norm_sub_sq_real d v]
      have hd_sq : ‖d‖ ^ 2 = (1 / 4 : ℝ) * ‖b - a‖ ^ 2 := by
        dsimp only [d]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
      rw [hsub1] at ha_up; rw [hsub2, norm_neg, inner_neg_right] at hb_lo
      rw [hsub3] at ha_lo; rw [hsub4, norm_neg, inner_neg_right] at hb_up
      have hlhs_eq : (Φ b - Φ a - ⟪gradient Φ b, d - v⟫_ℝ - ⟪gradient Φ a, d + v⟫_ℝ) +
          (Φ a - Φ b + ⟪gradient Φ a, d - v⟫_ℝ + ⟪gradient Φ b, d + v⟫_ℝ) =
          2 * ⟪gradient Φ b - gradient Φ a, v⟫_ℝ := by
        rw [inner_add_right, inner_add_right, inner_sub_right, inner_sub_right, inner_sub_left]
        ring
      have hsum2 : (σ / 2) * ‖d + v‖ ^ 2 + (σ / 2) * ‖d - v‖ ^ 2 =
          σ * ‖d‖ ^ 2 + σ * ‖v‖ ^ 2 := by
        have hmul : (σ / 2) * (‖d + v‖ ^ 2 + ‖d - v‖ ^ 2) =
            (σ / 2) * (2 * ‖d‖ ^ 2 + 2 * ‖v‖ ^ 2) := by rw [hnorm_sum]
        linarith
      have hσ_eq : σ * ‖d‖ ^ 2 = (σ / 4) * ‖b - a‖ ^ 2 := by rw [hd_sq]; ring
      linarith
    rcases eq_or_ne (gradient Φ b - gradient Φ a) 0 with h0 | hne
    · rw [h0, norm_zero]; positivity
    · set w : E := ((1 / 2 : ℝ) * ‖b - a‖ / ‖gradient Φ b - gradient Φ a‖) •
          (gradient Φ b - gradient Φ a)
      have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
      have hgn_pos : 0 < ‖gradient Φ b - gradient Φ a‖ := norm_pos_iff.mpr hne
      have hw_norm : ‖w‖ = (1 / 2 : ℝ) * ‖b - a‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hgn_pos.ne']
      have hw_in := h_ineq w hw_norm.le
      have hin_w : ⟪gradient Φ b - gradient Φ a, w⟫_ℝ =
          (1 / 2 : ℝ) * ‖b - a‖ * ‖gradient Φ b - gradient Φ a‖ := by
        dsimp only [w]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hgn_pos.ne']
      rw [hin_w, hw_norm] at hw_in
      have hrhs : σ * ((1 / 2 : ℝ) * ‖b - a‖) ^ 2 + (σ / 4) * ‖b - a‖ ^ 2 =
          (1 / 2 : ℝ) * (σ * ‖b - a‖ ^ 2) := by ring
      rw [hrhs] at hw_in
      exact le_of_mul_le_mul_left (by linarith :
        ((1 / 2 : ℝ) * ‖b - a‖) * ‖gradient Φ b - gradient Φ a‖ ≤
        ((1 / 2 : ℝ) * ‖b - a‖) * (σ * ‖b - a‖)) (by positivity : 0 < (1 / 2 : ℝ) * ‖b - a‖)
  refine isStronglySmoothOn_iff_gradient_lipschitz.mpr ⟨hσ.le, hc1, fun x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | _
  · simp
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ C := fun t ht ↦
    hC_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hseg_compact : IsCompact ((fun t : ℝ ↦ (1 - t) • x + t • y) '' Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  have hseg_sub : (fun t : ℝ ↦ (1 - t) • x + t • y) '' Icc 0 1 ⊆ C := by
    rintro _ ⟨t, ht, rfl⟩; exact hseg_mem t ht
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hseg_compact.exists_cthickening_subset_open hC_open hseg_sub
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ‖y - x‖ / δ)
  have hM_pos : 0 < M := by
    by_contra hM0; have hM0' : M = 0 := Nat.eq_zero_of_not_pos hM0
    rw [hM0', Nat.cast_zero] at hM
    exact (div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hδ_pos.le).not_gt hM
  let pts : ℕ → E := fun k ↦ (1 - (k : ℝ) / M) • x + ((k : ℝ) / M) • y
  have hpts_mem : ∀ k ≤ M, pts k ∈ C := fun k hk ↦
    hseg_mem ((k : ℝ) / M) ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg M),
      (div_le_one (Nat.cast_pos.mpr hM_pos)).mpr (Nat.cast_le.mpr hk)⟩
  have hpts_diff : ∀ k : ℕ, pts (k + 1) - pts k = ((1 : ℝ) / M) • (y - x) := fun k ↦ by
    dsimp only [pts]; rw [Nat.cast_succ]; module
  have hpts_step : ∀ k < M,
      Metric.closedBall ((1 / 2 : ℝ) • (pts k + pts (k + 1))) (‖pts (k + 1) - pts k‖) ⊆ C := by
    intro k hk z hz
    have hk_mem : pts k ∈ (fun t : ℝ ↦ (1 - t) • x + t • y) '' Icc 0 1 :=
      ⟨(k : ℝ) / M, ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg M),
        (div_le_one (Nat.cast_pos.mpr hM_pos)).mpr (Nat.cast_le.mpr hk.le)⟩, rfl⟩
    refine hδ_sub (Metric.closedBall_subset_cthickening hk_mem δ ?_)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hmid_diff : (1 / 2 : ℝ) • (pts k + pts (k + 1)) - pts k =
        ((1 / 2 : ℝ) / M) • (y - x) := by dsimp only [pts]; rw [Nat.cast_succ]; module
    have hnorm_step : ‖pts (k + 1) - pts k‖ = (1 / M : ℝ) * ‖y - x‖ := by
      rw [hpts_diff k, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm_mid : ‖(1 / 2 : ℝ) • (pts k + pts (k + 1)) - pts k‖ =
        ((1 / 2 : ℝ) / M) * ‖y - x‖ := by
      rw [hmid_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hdist_tri := norm_sub_le_norm_sub_add_norm_sub z ((1 / 2 : ℝ) • (pts k + pts (k + 1)))
      (pts k)
    have hM_mul : 2 * ‖y - x‖ < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM
    have hdiv : ‖y - x‖ / M ≤ δ / 2 :=
      (div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) (by norm_num)).mpr (by linarith)
    have h32 : ‖z - pts k‖ ≤ (3 / 2 : ℝ) * (‖y - x‖ / M) := by
      have hadd : (1 / M : ℝ) * ‖y - x‖ + ((1 / 2 : ℝ) / M) * ‖y - x‖ =
          (3 / 2 : ℝ) * (‖y - x‖ / M) := by ring
      linarith
    linarith
  have hchain : ‖gradient Φ x - gradient Φ y‖ ≤
      ∑ k ∈ Finset.range M, ‖gradient Φ (pts k) - gradient Φ (pts (k + 1))‖ := by
    have hsum : gradient Φ x - gradient Φ y =
        ∑ k ∈ Finset.range M, (gradient Φ (pts k) - gradient Φ (pts (k + 1))) := by
      have htel := Finset.sum_range_sub' (fun k ↦ gradient Φ (pts k)) M
      have hp0 : pts 0 = x := by simp [pts]
      have hpM : pts M = y := by
        dsimp only [pts]
        rw [div_self (Nat.cast_ne_zero.mpr hM_pos.ne'), sub_self, zero_smul, zero_add, one_smul]
      rw [hp0, hpM] at htel; exact htel.symm
    rw [hsum]; exact norm_sum_le _ _
  have hsum_le : ∑ k ∈ Finset.range M, ‖gradient Φ (pts k) - gradient Φ (pts (k + 1))‖ ≤
      ∑ k ∈ Finset.range M, σ * ‖pts (k + 1) - pts k‖ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [norm_sub_rev (gradient Φ (pts k)) (gradient Φ (pts (k + 1)))]
    exact hball_lip (pts k) (hpts_mem k hk.le) (pts (k + 1)) (hpts_mem (k + 1) hk)
      (hpts_step k hk)
  have hsum_eq : ∑ k ∈ Finset.range M, σ * ‖pts (k + 1) - pts k‖ = σ * ‖x - y‖ := by
    have hterm : ∀ k ∈ Finset.range M,
        σ * ‖pts (k + 1) - pts k‖ = σ * ((1 / M : ℝ) * ‖x - y‖) := fun k _ ↦ by
      rw [hpts_diff k, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hM_pos.ne']
  exact hchain.trans (hsum_le.trans_eq hsum_eq)

/-- **Cannarsa–Sinestrari equivalence**: on an open convex subset `C` of a finite-dimensional
real Hilbert space, for `0 < σ`, `IsStronglySmoothOn C σ Φ` holds if and only if
`IsSemiconvexOn C σ Φ ∧ IsSemiconcaveOn C σ Φ`. -/
theorem isStronglySmoothOn_iff_isSemiconvexOn_and_isSemiconcaveOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) {σ : ℝ} (hσ : 0 < σ) {Φ : E → ℝ} :
    IsStronglySmoothOn C σ Φ ↔ IsSemiconvexOn C σ Φ ∧ IsSemiconcaveOn C σ Φ :=
  ⟨fun h ↦ h.isSemiconvexOn_and_isSemiconcaveOn hC_open hC_conv,
    fun h ↦ isStronglySmoothOn_of_isSemiconvexOn_of_isSemiconcaveOn hC_open hC_conv hσ h.1 h.2⟩

end Theorem2

end Papers.arxiv_2104_11605
