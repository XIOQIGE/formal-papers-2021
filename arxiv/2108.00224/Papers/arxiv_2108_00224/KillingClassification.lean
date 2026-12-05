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

public import Papers.arxiv_2108_00224.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smooth Killing Field Classification on E_2^4

This module establishes the full classification of smooth pseudo-Riemannian Killing vector fields
on neutral pseudo-Euclidean 4-space `(E_2^4, e24Metric)` without restricting to linear vector
fields or nonnegative parameters. We identify the Levi-Civita covariant derivative of any smooth
vector field with its Fréchet derivative, prove via second-derivative symmetry and polarization
that every smooth Killing field of `e24Metric` has the affine Poincaré form
`x ↦ killingField24 a b c d e f x + v`, deduce the 6-parameter classification when `W 0 = 0`, and
exhibit concrete counterexamples for both omissions in the source statement.

## Main declarations

- `Papers.arxiv_2108_00224.e24Metric_leviCivitaConnection_eq_fderiv`
- `Papers.arxiv_2108_00224.exists_killingField24_add_const_of_isPseudoKillingField`
- `Papers.arxiv_2108_00224.exists_killingField24_of_isPseudoKillingField_zero`
- `Papers.arxiv_2108_00224.killingField24_translation_erratum`
- `Papers.arxiv_2108_00224.killingField24_negative_param_erratum`

## Source correspondence

- `main.tex` (`arXiv:2108.00224`, Section 2, Theorem 2,
  lines 295--315): full classification of smooth Killing vector fields on `E_2^4`
  (`exists_killingField24_add_const_of_isPseudoKillingField`,
  `exists_killingField24_of_isPseudoKillingField_zero`).

## Formalization notes

1. **Omitted constant translations**: Theorem 2 of `main.tex` (Section 2, lines 295--315) writes
   the general Killing vector field of `E_2^4` purely as the 6-parameter linear `so(2, 2)` family
   `killingField24 a b c d e f`, omitting constant translation Killing fields.
   `killingField24_translation_erratum` exhibits `x ↦ ![1, 0, 0, 0]` outside the linear family,
   and `exists_killingField24_of_isPseudoKillingField_zero` recovers the 6-parameter form under
   `W 0 = 0`.
2. **Unduly restricted parameter domain `ℝ₀⁺`**: Theorem 2 restricts `a, b, c, d, e, f` to `ℝ₀⁺`,
   omitting negative parameters; `killingField24_negative_param_erratum` shows that
   `killingField24 (-1) 0 0 0 0 0` is not represented by any tuple in `(ℝ₀⁺)⁶`.
-/

public section

open Bundle CovariantDerivative Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2108_00224

/-- On flat neutral pseudo-Euclidean 4-space `(E_2^4, e24Metric)`, the Levi-Civita covariant
derivative of any smooth vector field coincides with its Euclidean Fréchet derivative. -/
theorem e24Metric_leviCivitaConnection_eq_fderiv
    (W : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
    (hW : ContDiff ℝ ∞ (fun x ↦ (W x : Fin 4 → ℝ))) (x u : Fin 4 → ℝ) :
    e24Metric.leviCivitaConnection W x u = fderiv ℝ (fun y ↦ (W y : Fin 4 → ℝ)) x u := by
  let fW : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ W y
  let A : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ := fderiv ℝ fW x
  let X : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun _ ↦ u
  let uT : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := A u
  have hWdiff : DifferentiableAt ℝ fW x := (hW.differentiable (by simp)) x
  change e24Metric.leviCivitaConnection W x (X x) = uT
  rw [← sub_eq_zero]
  refine nondegenerate_e24Bilin.1 _ fun z ↦ ?_
  let Z : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun _ ↦ z
  have hXc := (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)
    (E := Fin 4 → ℝ) (V := X) (x := x)).2 (differentiableAt_const u)
  have hWc := (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)
    (E := Fin 4 → ℝ) (V := W) (x := x)).2 hWdiff
  have hZc := (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)
    (E := Fin 4 → ℝ) (V := Z) (x := x)).2 (differentiableAt_const z)
  have hkos := e24Metric.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
    hXc hWc hZc
  rw [e24Metric.koszul_apply] at hkos
  have hd1 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ e24Metric y (W y) (Z y)) x (X x) =
      e24Inner (A u) z := by
    have hL1 : (fun y ↦ e24Metric y (W y) (Z y)) = (e24BilinCLM.flip z) ∘ fW := funext fun _ ↦ rfl
    rw [hL1, mvfderiv_eq_fderiv,
      ((e24BilinCLM.flip z).hasFDerivAt.comp x hWdiff.hasFDerivAt).fderiv]
    rfl
  have hd2 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ e24Metric y (Z y) (X y)) x (W x) = 0 := by
    have hL2 : (fun y ↦ e24Metric y (Z y) (X y)) = fun _ ↦ e24Inner z u := funext fun _ ↦ rfl
    rw [hL2, mvfderiv_const]; rfl
  have hd3 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ e24Metric y (X y) (W y)) x (Z x) =
      e24Inner u (A z) := by
    have hL3 : (fun y ↦ e24Metric y (X y) (W y)) = (e24BilinCLM u) ∘ fW := funext fun _ ↦ rfl
    rw [hL3, mvfderiv_eq_fderiv, ((e24BilinCLM u).hasFDerivAt.comp x hWdiff.hasFDerivAt).fderiv]
    rfl
  rw [hd1, hd2, hd3, VectorField.mlieBracket_const_left_model_space u W x,
    VectorField.mlieBracket_const_model_space u z x,
    VectorField.mlieBracket_const_right_model_space W z x] at hkos
  simp only [X, Z, map_zero, zero_apply, sub_zero, e24Metric_apply,
    e24Inner_def, PseudoEuclidean.signedInner_neg_left, add_zero, sub_neg_eq_add] at hkos
  simp only [← e24Inner_def] at hkos
  let v : Fin 4 → ℝ := e24Metric.leviCivitaConnection W x u
  have hsub : (e24Bilin (v - A u)) z = e24Inner v z - e24Inner (A u) z := by
    rw [e24Bilin_def, ← PseudoEuclidean.signedInner_def, PseudoEuclidean.signedInner_sub_left]; rfl
  change (e24Bilin (v - A u)) z = 0
  rw [hsub]
  change 2 * e24Inner v z =
      e24Inner (A u) z - e24Inner u (A z) + e24Inner (A u) z + e24Inner (A z) u at hkos
  linarith [e24Inner_comm u (A z)]

/-- Every smooth pseudo-Riemannian Killing vector field on neutral pseudo-Euclidean 4-space
`(E_2^4, e24Metric)` is affine: it is the sum of a linear `so(2, 2)` Killing field
`killingField24 a b c d e f` and a constant translation vector `v`. -/
theorem exists_killingField24_add_const_of_isPseudoKillingField
    (W : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
    (hW : e24Metric.IsPseudoKillingField W) :
    ∃ (a b c d e f : ℝ) (v : Fin 4 → ℝ),
      ∀ x : Fin 4 → ℝ,
        (W x : Fin 4 → ℝ) = HAdd.hAdd (α := Fin 4 → ℝ) (killingField24 a b c d e f x) v := by
  let fW : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x ↦ W x
  obtain ⟨hW_sm, hskew⟩ := e24Metric.isPseudoKillingField_iff_skew.mp hW
  have hcd : ContDiff ℝ ∞ fW := (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mp hW_sm
  have hDskew : ∀ x u v : Fin 4 → ℝ,
      e24Inner (fderiv ℝ fW x u) v + e24Inner u (fderiv ℝ fW x v) = 0 := fun x u v ↦ by
    have hs : e24Inner (e24Metric.leviCivitaConnection W x u) v +
        e24Inner u (e24Metric.leviCivitaConnection W x v) = 0 := hskew x u v
    simpa only [e24Metric_leviCivitaConnection_eq_fderiv W hcd] using hs
  have hdf_diff : Differentiable ℝ (fderiv ℝ fW) :=
    (hcd.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp)
  have hd2_skew : ∀ x w u v : Fin 4 → ℝ,
      e24Inner (fderiv ℝ (fderiv ℝ fW) x w u) v +
        e24Inner u (fderiv ℝ (fderiv ℝ fW) x w v) = 0 := fun x w u v ↦ by
    let ev : (Fin 4 → ℝ) → ((Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
      fun z ↦ ContinuousLinearMap.apply ℝ (Fin 4 → ℝ) z
    let L : ((Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ) →L[ℝ] ℝ :=
      (e24BilinCLM.flip v).comp (ev u) + (e24BilinCLM u).comp (ev v)
    have hL0 : (fun y ↦ L (fderiv ℝ fW y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hDskew y u v
    have h1 : fderiv ℝ (fun y ↦ L (fderiv ℝ fW y)) x = L.comp (fderiv ℝ (fderiv ℝ fW) x) :=
      (L.hasFDerivAt.comp x (hdf_diff x).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun y ↦ L (fderiv ℝ fW y)) x = 0 := by rw [hL0]; exact fderiv_const_apply 0
    exact congr_arg (fun T ↦ T w) (h1.symm.trans h2)
  have hd2_zero : ∀ x : Fin 4 → ℝ, fderiv ℝ (fderiv ℝ fW) x = 0 := fun x ↦ by
    have hsym : ∀ w u : Fin 4 → ℝ,
        fderiv ℝ (fderiv ℝ fW) x w u = fderiv ℝ (fderiv ℝ fW) x u w :=
      (hcd.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; simp)).eq
    refine ContinuousLinearMap.ext fun w ↦ ContinuousLinearMap.ext fun u ↦ ?_
    refine nondegenerate_e24Bilin.1 (fderiv ℝ (fderiv ℝ fW) x w u) fun v ↦ ?_
    have e1 := hd2_skew x w u v; have e2 := hd2_skew x u v w; have e3 := hd2_skew x v w u
    rw [hsym u w, e24Inner_comm v] at e2; rw [hsym v w, hsym v u, e24Inner_comm w] at e3
    change e24Inner (fderiv ℝ (fderiv ℝ fW) x w u) v = 0
    linarith [e24Inner_comm u (fderiv ℝ (fderiv ℝ fW) x w v)]
  have hdf_const : ∀ x : Fin 4 → ℝ, fderiv ℝ fW x = fderiv ℝ fW 0 := fun x ↦
    convex_univ.is_const_of_fderivWithin_eq_zero hdf_diff.differentiableOn
      (fun y _ ↦ by rw [fderivWithin_univ]; exact hd2_zero y) (mem_univ x) (mem_univ 0)
  let L0 : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ := fderiv ℝ fW 0
  have haff : ∀ x : Fin 4 → ℝ, fW x = L0 x + fW 0 := fun x ↦ by
    have hg : ∀ y : Fin 4 → ℝ, HasFDerivAt (fun z ↦ fW z - L0 z) 0 y := fun y ↦ by
      have hsub := ((hcd.differentiable (by simp) y).hasFDerivAt).sub L0.hasFDerivAt
      rwa [hdf_const y, sub_self] at hsub
    have hconst := convex_univ.is_const_of_fderivWithin_eq_zero
      (fun y _ ↦ (hg y).differentiableAt.differentiableWithinAt)
      (fun y _ ↦ by rw [fderivWithin_univ]; exact (hg y).fderiv) (mem_univ x) (mem_univ 0)
    simp only [map_zero, sub_zero] at hconst; rw [← sub_eq_iff_eq_add', hconst]
  let M : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix' L0.toLinearMap
  have hML : ∀ u : Fin 4 → ℝ, M *ᵥ u = L0 u := fun u ↦ by
    change Matrix.toLin' M u = L0 u; rw [Matrix.toLin'_toMatrix']; rfl
  let WM : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun x ↦ M *ᵥ x
  have hM_kill : e24Metric.IsPseudoKillingField WM := by
    rw [e24Metric.isPseudoKillingField_iff_skew]
    have hMcd : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ (WM x : Fin 4 → ℝ)) := by
      simpa only [WM, hML] using L0.contDiff
    refine ⟨(contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr hMcd, fun x u v ↦ ?_⟩
    let u0 : Fin 4 → ℝ := u; let v0 : Fin 4 → ℝ := v
    change e24Inner (e24Metric.leviCivitaConnection WM x u0) v0 +
        e24Inner u0 (e24Metric.leviCivitaConnection WM x v0) = 0
    rw [e24Metric_leviCivitaConnection_eq_fderiv WM hMcd x u0,
      e24Metric_leviCivitaConnection_eq_fderiv WM hMcd x v0]
    have hfd : fderiv ℝ (fun y : Fin 4 → ℝ ↦ (WM y : Fin 4 → ℝ)) x = L0 := by
      simpa only [WM, hML] using L0.fderiv
    rw [hfd]; exact hDskew 0 u0 v0
  obtain ⟨a, b, c, d, e, f, hM⟩ := exists_killingField24_of_linear_isPseudoKillingField M hM_kill
  refine ⟨a, b, c, d, e, f, fW 0, fun x ↦ ?_⟩
  have hx : M *ᵥ x = killingMatrix24 a b c d e f *ᵥ x := congr_fun hM x
  change fW x = killingMatrix24 a b c d e f *ᵥ x + fW 0; rw [haff x, ← hML x, hx]

/-- Every smooth pseudo-Riemannian Killing vector field on `(E_2^4, e24Metric)` vanishing at the
origin lies in the 6-parameter linear `so(2, 2)` family `killingField24`. -/
theorem exists_killingField24_of_isPseudoKillingField_zero
    (W : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
    (hW : e24Metric.IsPseudoKillingField W) (hW0 : W 0 = 0) :
    ∃ a b c d e f : ℝ, W = killingField24 a b c d e f := by
  obtain ⟨a, b, c, d, e, f, v, h⟩ := exists_killingField24_add_const_of_isPseudoKillingField W hW
  have hv : v = 0 := by
    have h0 : (W 0 : Fin 4 → ℝ) = killingMatrix24 a b c d e f *ᵥ 0 + v := h 0
    have hw0 : (W 0 : Fin 4 → ℝ) = 0 := hW0
    rw [hw0, Matrix.mulVec_zero, zero_add] at h0; exact h0.symm
  refine ⟨a, b, c, d, e, f, funext fun x ↦ ?_⟩
  have hx : (W x : Fin 4 → ℝ) = killingMatrix24 a b c d e f *ᵥ x + v := h x
  rwa [hv, add_zero] at hx

/-- The constant unit translation vector field `x ↦ ![1, 0, 0, 0]` is a smooth Killing field of
`e24Metric` that does not belong to the linear 6-parameter family `killingField24`. -/
theorem killingField24_translation_erratum :
    let W : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun _ ↦ ![1, 0, 0, 0]
    e24Metric.IsPseudoKillingField W ∧ ∀ a b c d e f : ℝ, W ≠ killingField24 a b c d e f := by
  intro W; refine ⟨?_, fun a b c d e f h ↦ ?_⟩
  · rw [e24Metric.isPseudoKillingField_iff_skew]
    refine ⟨(contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr contDiff_const, fun x u v ↦ ?_⟩
    let u0 : Fin 4 → ℝ := u; let v0 : Fin 4 → ℝ := v
    change e24Inner (e24Metric.leviCivitaConnection W x u0) v0 +
        e24Inner u0 (e24Metric.leviCivitaConnection W x v0) = 0
    rw [e24Metric_leviCivitaConnection_eq_fderiv W contDiff_const x u0,
      e24Metric_leviCivitaConnection_eq_fderiv W contDiff_const x v0]
    have hfd : fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (![1, 0, 0, 0] : Fin 4 → ℝ)) x = 0 :=
      fderiv_const_apply ![1, 0, 0, 0]
    change e24Inner (fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (![1, 0, 0, 0] : Fin 4 → ℝ)) x u0) v0 +
        e24Inner u0 (fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (![1, 0, 0, 0] : Fin 4 → ℝ)) x v0) = 0
    rw [hfd]; simp [e24Inner_apply]
  · have h0 := congr_arg (fun F : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ↦
      (F 0 : Fin 4 → ℝ) 0) h
    simp [W, killingField24_apply] at h0

/-- The Killing field `killingField24 (-1) 0 0 0 0 0` is a smooth Killing field of `e24Metric`
that cannot be realized by any tuple of nonnegative parameters `(a, b, c, d, e, f)`. -/
theorem killingField24_negative_param_erratum :
    e24Metric.IsPseudoKillingField (killingField24 (-1) 0 0 0 0 0) ∧
      ∀ a b c d e f : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
        killingField24 (-1) 0 0 0 0 0 ≠ killingField24 a b c d e f := by
  refine ⟨isPseudoKillingField_killingField24 (-1) 0 0 0 0 0,
    fun a b c d e f ha hb hc hd he hf h ↦ ?_⟩
  have h0 := congr_arg (fun F : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ↦
    (F ![0, 0, 0, 1] : Fin 4 → ℝ) 0) h
  simp [killingField24_apply] at h0; linarith [ha, hb, hc, hd, he, hf]

end Papers.arxiv_2108_00224
