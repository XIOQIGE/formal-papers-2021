/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Karmakar, "CR-submanifolds of Some
   Lorentzian Manifolds and K-manifolds", arXiv:2106.04946, https://arxiv.org/abs/2106.04946.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.FramedMetric
public import Papers.arxiv_2106_04946.SManifold

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Counterexamples to Theorems 2.3.1 (`s ≥ 2`) and 2.3.2 for `arXiv:2106.04946` (§2.3)

Constructs the `4`-dimensional `s = 2` `S`-manifold `SManifold4` on `TauCeti.WithMetric
sManifold4Metric` over `ℝ⁴` (`η_α = dz_α + 2 y dx`), proves `sManifold4FramedPhi.IsSManifold`,
builds:
- `sManifold4TwoTwoCR` (`ι = id`, `dim D = 2`, `dim D^⊥ = 2`, totally geodesic) to disprove
  Theorem 2.3.1 (`thm_2_3_1_false`) for `s ≥ 2` even with `D ≠ ⊥`, `D^⊥ ≠ ⊥`;
- `sManifold4CounterexampleCR` (`ι = id`, `dim D = 3`, `dim D^⊥ = 1`, totally geodesic) to
  refute literal Theorem 2.3.2 (`thm_2_3_2_literal_false`) under standard Lean axioms;
together with joint non-vacuity witnesses on `SManifold4`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

/-! ### 1. `WithMetric` Connection Helper -/

section WithMetricConnection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem mpullback_toWithMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    (V : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) y) :
    mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g) V =
      fun z : F ↦ V (TauCeti.WithMetric.toWithMetric g z) := funext fun _ ↦ by
  rw [mpullback_apply, TauCeti.WithMetric.mfderiv_toWithMetric]
  exact (ContinuousLinearMap.IsInvertible.inverse_apply_eq
    ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩).2 rfl

omit [FiniteDimensional ℝ F] in
private theorem mpullback_ofWithMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    (V : Π z : F, TangentSpace 𝓘(ℝ, F) z) :
    mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.ofWithMetric (g := g)) V =
      fun y : TauCeti.WithMetric g ↦ V y.ofWithMetric := funext fun _ ↦ by
  rw [mpullback_apply, TauCeti.WithMetric.mfderiv_ofWithMetric]
  exact (ContinuousLinearMap.IsInvertible.inverse_apply_eq
    ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩).2 rfl

private theorem withMetric_differentiableAt_comp_toWithMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    {V : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) y}
    {x : TauCeti.WithMetric g} (hV : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% V) x) :
    DifferentiableAt ℝ (fun z : F ↦ V (TauCeti.WithMetric.toWithMetric g z)) x.ofWithMetric := by
  have hinv : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g)
      x.ofWithMetric).IsInvertible := by
    rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  have hmd := hV.mpullback_vectorField
    (TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞) x.ofWithMetric) hinv (by simp)
  rw [mpullback_toWithMetric] at hmd
  exact TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hmd

private theorem withMetric_leviCivitaConnection_eq_fderiv_add
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} (hG : ∀ z (v w : F), g.inner z v w = G z v w)
    (hGx : ∀ x : F, DifferentiableAt ℝ G x)
    {V : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) y}
    {x : TauCeti.WithMetric g} (hV : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% V) x)
    (u γ : F)
    (hγ : ∀ w : F, 2 * G x.ofWithMetric γ w =
      fderiv ℝ G x.ofWithMetric u (V x) w + fderiv ℝ G x.ofWithMetric (V x) w u -
        fderiv ℝ G x.ofWithMetric w u (V x)) :
    leviCivitaConnection 𝓘(ℝ, F) (TauCeti.WithMetric g) V x u =
      fderiv ℝ (fun z : F ↦ V (TauCeti.WithMetric.toWithMetric g z)) x.ofWithMetric u + γ := by
  let M := TauCeti.WithMetric g
  let C (a : F) : Π y : M, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
  let cfun (a : F) : Π z : F, TangentSpace 𝓘(ℝ, F) z := fun _ ↦ a
  have hof_c2 := TauCeti.WithMetric.contMDiff_ofWithMetric (k := 2) (g := g) x
  have hof_inv : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) x).IsInvertible := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  have hconst_md (a : F) : MDiffAt (T% (cfun a)) x.ofWithMetric :=
    (((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := cfun a)).2 contDiff_const)
      x.ofWithMetric).mdifferentiableAt (by simp)
  have hC_md (a : F) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% (C a)) x := by
    have hpb := (hconst_md a).mpullback_vectorField
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) x) hof_inv (by simp)
    rwa [mpullback_ofWithMetric] at hpb
  let V₀ : Π z : F, TangentSpace 𝓘(ℝ, F) z := fun z ↦ V (TauCeti.WithMetric.toWithMetric g z)
  have hV₀_diff := withMetric_differentiableAt_comp_toWithMetric g hV
  have hV₀_md : MDiffAt (T% V₀) x.ofWithMetric :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hV₀_diff
  have hrelC (a : F) : ∀ᶠ z in 𝓝 x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) z (C a z) = cfun a z.ofWithMetric :=
    Filter.Eventually.of_forall fun z ↦ TauCeti.WithMetric.mfderiv_ofWithMetric_apply z (C a z)
  have hrelV : ∀ᶠ z in 𝓝 x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) z (V z) = V₀ z.ofWithMetric :=
    Filter.Eventually.of_forall fun z ↦ TauCeti.WithMetric.mfderiv_ofWithMetric_apply z (V z)
  have hbr₁ : mlieBracket 𝓘(ℝ, F) (C u) V x = fderiv ℝ V₀ x.ofWithMetric u := by
    have h := TauCeti.mfderiv_mlieBracket_of_eventually_related hof_c2 (by simp)
      (hC_md u) hV (hconst_md u) hV₀_md (hrelC u) hrelV
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (mlieBracket_const_left_model_space u V₀ x.ofWithMetric)
  have hbr₂ (w : F) : mlieBracket 𝓘(ℝ, F) (C u) (C w) x = 0 := by
    have h := TauCeti.mfderiv_mlieBracket_of_eventually_related hof_c2 (by simp)
      (hC_md u) (hC_md w) (hconst_md u) (hconst_md w) (hrelC u) (hrelC w)
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (mlieBracket_const_model_space u w x.ofWithMetric)
  have hbr₃ (w : F) : mlieBracket 𝓘(ℝ, F) V (C w) x = -fderiv ℝ V₀ x.ofWithMetric w := by
    have h := TauCeti.mfderiv_mlieBracket_of_eventually_related hof_c2 (by simp)
      hV (hC_md w) hV₀_md (hconst_md w) hrelV (hrelC w)
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (mlieBracket_const_right_model_space V₀ w x.ofWithMetric)
  have hinner_pt (y : M) (a b : TangentSpace 𝓘(ℝ, F) y) : inner ℝ a b = G y.ofWithMetric a b := by
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; exact hG y.ofWithMetric a b
  have hcomm (a b : F) : G x.ofWithMetric a b = G x.ofWithMetric b a := by
    rw [← hG, ← hG]; exact g.symm x.ofWithMetric a b
  have hfd_inner (A B : F → F) (hA : DifferentiableAt ℝ A x.ofWithMetric)
      (hB : DifferentiableAt ℝ B x.ofWithMetric) (d : F) :
      mvfderiv 𝓘(ℝ, F) (fun y : M ↦ G y.ofWithMetric (A y.ofWithMetric) (B y.ofWithMetric)) x d =
        fderiv ℝ G x.ofWithMetric d (A x.ofWithMetric) (B x.ofWithMetric) +
          G x.ofWithMetric (fderiv ℝ A x.ofWithMetric d) (B x.ofWithMetric) +
          G x.ofWithMetric (A x.ofWithMetric) (fderiv ℝ B x.ofWithMetric d) := by
    have hcomp : mvfderiv 𝓘(ℝ, F)
        (fun y : M ↦ G y.ofWithMetric (A y.ofWithMetric) (B y.ofWithMetric)) x d =
        mvfderiv 𝓘(ℝ, F) (fun z : F ↦ G z (A z) (B z)) x.ofWithMetric d := by
      let d₀ : TangentSpace 𝓘(ℝ, F) x := d
      have h0 := TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply
        (g := g) (fun z : F ↦ G z (A z) (B z)) x d₀
      rwa [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h0
    rw [hcomp, mvfderiv_eq_fderiv]
    exact TauCeti.fderiv_bilin_apply (hGx x.ofWithMetric) hA hB d
  refine ext_inner_right ℝ fun w ↦ ?_
  let w0 : F := w
  have hk := two_inner_leviCivitaConnection_eq_koszul (I := 𝓘(ℝ, F)) (M := M)
    (hC_md u) hV (hC_md w0)
  rw [TauCeti.Manifold.koszul_apply,
    show (fun y : M ↦ inner ℝ (V y) (C w0 y)) =
      fun y ↦ G y.ofWithMetric (V₀ y.ofWithMetric) w0 from funext fun y ↦ hinner_pt y _ _,
    show (fun y : M ↦ inner ℝ (C w0 y) (C u y)) =
      fun y ↦ G y.ofWithMetric w0 u from funext fun y ↦ hinner_pt y _ _,
    show (fun y : M ↦ inner ℝ (C u y) (V y)) =
      fun y ↦ G y.ofWithMetric u (V₀ y.ofWithMetric) from funext fun y ↦ hinner_pt y _ _,
    hfd_inner V₀ (fun _ ↦ w0) hV₀_diff (differentiableAt_const w0) u,
    hfd_inner (fun _ ↦ w0) (fun _ ↦ u) (differentiableAt_const w0) (differentiableAt_const u) (V x),
    hfd_inner (fun _ ↦ u) V₀ (differentiableAt_const u) hV₀_diff w0, hbr₁, hbr₂, hbr₃] at hk
  have hV₀x : V₀ x.ofWithMetric = V x := by cases x; rfl
  rw [hV₀x] at hk
  let v2 : TangentSpace 𝓘(ℝ, F) x := fderiv ℝ V₀ x.ofWithMetric u
  let v3 : TangentSpace 𝓘(ℝ, F) x := -(fderiv ℝ V₀ x.ofWithMetric w0)
  let v5 : TangentSpace 𝓘(ℝ, F) x := fderiv ℝ V₀ x.ofWithMetric u + γ
  rw [hinner_pt x _ _, hinner_pt x v2 _, hinner_pt x v3 _] at hk
  rw [hinner_pt x _ w0, hinner_pt x v5 w0]
  dsimp only [C, v2, v3, v5] at hk ⊢
  have hzF (v : F) : (0 : F →L[ℝ] F) v = 0 := rfl
  have h0F' : (0 : F →L[ℝ] F) (V x) = 0 := rfl
  have h0R' : (0 : F →L[ℝ] ℝ) (V x) = 0 := rfl; have h0Ru : (0 : F →L[ℝ] ℝ) u = 0 := rfl
  simp only [fderiv_const_apply, hzF] at hk; rw [h0F'] at hk
  simp only [map_zero, inner_zero_left] at hk; rw [h0R', h0Ru] at hk
  simp only [sub_zero, add_zero, map_neg, neg_apply] at hk
  rw [hcomm u (fderiv ℝ V₀ x.ofWithMetric w0)] at hk
  have h_rhs : G x.ofWithMetric v5 w0 =
      G x.ofWithMetric (fderiv ℝ V₀ x.ofWithMetric u) w0 + G x.ofWithMetric γ w0 := by
    change G x.ofWithMetric (_ + _) w0 = _; rw [map_add, add_apply]
  dsimp only [M] at hk; rw [h_rhs]; linarith [hk, hγ w0]

end WithMetricConnection

/-! ### 2. The 4-Dimensional `s = 2` `S`-Manifold `SManifold4` -/

section SManifold4Model

/-- Four-dimensional base Euclidean space `(x, y, z₀, z₁)` for the `s = 2` `S`-manifold. -/
abbrev SManifold4Base : Type := EuclideanSpace ℝ (Fin 4)

private def s4CoordL (i : Fin 4) : SManifold4Base →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp]
private theorem s4CoordL_apply (i : Fin 4) (v : SManifold4Base) : s4CoordL i v = v i := rfl

private def s4Bilin0 : SManifold4Base →L[ℝ] SManifold4Base →L[ℝ] ℝ :=
  (s4CoordL 0).smulRight (s4CoordL 0) + (s4CoordL 1).smulRight (s4CoordL 1) +
    (s4CoordL 2).smulRight (s4CoordL 2) + (s4CoordL 3).smulRight (s4CoordL 3)

private def s4Bilin1 : SManifold4Base →L[ℝ] SManifold4Base →L[ℝ] ℝ :=
  (s4CoordL 2 + s4CoordL 3).smulRight (s4CoordL 0) +
    (s4CoordL 0).smulRight (s4CoordL 2 + s4CoordL 3)

private def s4Bilin2 : SManifold4Base →L[ℝ] SManifold4Base →L[ℝ] ℝ :=
  (s4CoordL 0).smulRight (s4CoordL 0)

/-- Bilinear form field defining `g = dx² + dy² + η₀² + η₁²` where `η_α = dz_α + 2 y dx`. -/
def s4Form (p : SManifold4Base) : SManifold4Base →L[ℝ] SManifold4Base →L[ℝ] ℝ :=
  s4Bilin0 + (2 * p 1) • s4Bilin1 + (8 * (p 1) ^ 2) • s4Bilin2

theorem s4Form_apply (p u v : SManifold4Base) :
    s4Form p u v = u 0 * v 0 + u 1 * v 1 +
      (u 2 + 2 * p 1 * u 0) * (v 2 + 2 * p 1 * v 0) +
      (u 3 + 2 * p 1 * u 0) * (v 3 + 2 * p 1 * v 0) := by
  simp only [s4Form, s4Bilin0, s4Bilin1, s4Bilin2, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, s4CoordL_apply, smul_eq_mul]; ring

private theorem contDiff_s4Form : ContDiff ℝ ∞ s4Form :=
  (contDiff_const.add ((contDiff_const.mul (s4CoordL 1).contDiff).smul_const s4Bilin1)).add
    ((contDiff_const.mul ((s4CoordL 1).contDiff.pow 2)).smul_const s4Bilin2)

private theorem isCoercive_s4Form (p : SManifold4Base) : IsCoercive (s4Form p) := by
  let k : ℝ := 2 * p 1; have hpos2 : 0 < 2 * (1 + 8 * k ^ 2) := by positivity
  refine ⟨(2 * (1 + 8 * k ^ 2))⁻¹, inv_pos.mpr hpos2, fun v ↦ ?_⟩
  have hnorm : ‖v‖ * ‖v‖ = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.isValue]; ring
  rw [mul_assoc, hnorm, s4Form_apply, inv_mul_le_iff₀ hpos2, show 2 * p 1 = k from rfl]
  have h1 : 0 ≤ (1 + 8 * k ^ 2) * (v 2 + k * v 0) ^ 2 - (v 2 + k * v 0) ^ 2 := by
    nlinarith [sq_nonneg k, sq_nonneg (v 2 + k * v 0)]
  have h2 : 0 ≤ (1 + 8 * k ^ 2) * (v 3 + k * v 0) ^ 2 - (v 3 + k * v 0) ^ 2 := by
    nlinarith [sq_nonneg k, sq_nonneg (v 3 + k * v 0)]
  nlinarith [sq_nonneg (v 1), sq_nonneg k, sq_nonneg (v 2 + 2 * k * v 0),
    sq_nonneg (v 3 + 2 * k * v 0), sq_nonneg (v 0)]

/-- Smooth Riemannian metric `g = dx² + dy² + η₀² + η₁²` on `ℝ⁴`. -/
def sManifold4Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, SManifold4Base) ∞ SManifold4Base
      (fun x : SManifold4Base ↦ TangentSpace 𝓘(ℝ, SManifold4Base) x) :=
  TauCeti.coerciveRiemannianMetric s4Form contDiff_s4Form
    (fun p u v ↦ by rw [s4Form_apply, s4Form_apply]; ring) isCoercive_s4Form

/-- Four-dimensional `s = 2` `S`-manifold `(ℝ⁴, g)` carrying `sManifold4Metric`. -/
abbrev SManifold4 : Type := TauCeti.WithMetric sManifold4Metric

private theorem s4_inner_eq (x : SManifold4) (u v : TangentSpace 𝓘(ℝ, SManifold4Base) x) :
    inner ℝ u v = s4Form x.ofWithMetric u v := by
  rw [TauCeti.WithMetric.inner_def (g := sManifold4Metric),
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := sManifold4Metric),
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := sManifold4Metric)]
  exact TauCeti.coerciveRiemannianMetric_inner _ _ _ _ x.ofWithMetric u v

private def s4EtaCLM (α : Fin 2) (p : SManifold4Base) : SManifold4Base →L[ℝ] ℝ :=
  (if α = 0 then s4CoordL 2 else s4CoordL 3) + (2 * p 1) • s4CoordL 0

@[simp]
private theorem s4EtaCLM_apply (α : Fin 2) (p v : SManifold4Base) :
    s4EtaCLM α p v = (if α = 0 then v 2 else v 3) + 2 * p 1 * v 0 := by
  fin_cases α <;> simp [s4EtaCLM, add_apply, smul_apply, smul_eq_mul]

private def s4PhiBaseCLM : SManifold4Base →L[ℝ] SManifold4Base :=
  (-(s4CoordL 1)).smulRight (EuclideanSpace.single 0 1) +
    (s4CoordL 0).smulRight (EuclideanSpace.single 1 1)

private def s4PhiCorrCLM : SManifold4Base →L[ℝ] SManifold4Base :=
  (s4CoordL 1).smulRight (EuclideanSpace.single 2 1 + EuclideanSpace.single 3 1)

private def s4PhiCLM (p : SManifold4Base) : SManifold4Base →L[ℝ] SManifold4Base :=
  s4PhiBaseCLM + (2 * p 1) • s4PhiCorrCLM

private theorem s4PhiCLM_apply (p v : SManifold4Base) (i : Fin 4) :
    s4PhiCLM p v i =
      match i with | 0 => -v 1 | 1 => v 0 | 2 => 2 * p 1 * v 1 | 3 => 2 * p 1 * v 1 := by
  simp only [s4PhiCLM, s4PhiBaseCLM, s4PhiCorrCLM, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, s4CoordL_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; fin_cases i <;> simp

private def s4XiVec (α : Fin 2) : SManifold4Base :=
  EuclideanSpace.single (if α = 0 then 2 else 3) 1

private theorem s4XiVec_apply (α : Fin 2) (i : Fin 4) :
    s4XiVec α i = if i = (if α = 0 then 2 else 3) then 1 else 0 := by
  rw [show s4XiVec α i =
    Pi.single (M := fun _ : Fin 4 ↦ ℝ) (if α = 0 then 2 else 3) 1 i from rfl, Pi.single_apply]

private theorem s4PhiCLM_xi (p : SManifold4Base) (α : Fin 2) : s4PhiCLM p (s4XiVec α) = 0 := by
  ext i; fin_cases α <;> fin_cases i <;> simp [s4PhiCLM_apply, s4XiVec_apply]

private theorem s4PhiCLM_sq (p v : SManifold4Base) :
    s4PhiCLM p (s4PhiCLM p v) = -v + ∑ α : Fin 2, s4EtaCLM α p v • s4XiVec α := by
  ext i; fin_cases i <;> simp [s4PhiCLM_apply, Fin.sum_univ_two, s4EtaCLM_apply, s4XiVec_apply]

private theorem contMDiff_ofWithMetric_pullback
    {W : Π y : SManifold4, TangentSpace 𝓘(ℝ, SManifold4Base) y}
    {V : Π z : SManifold4Base, TangentSpace 𝓘(ℝ, SManifold4Base) z}
    (hWV : W = fun y ↦ V y.ofWithMetric) (hV : ContDiff ℝ ∞ V) :
    ContMDiff 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base).tangent ∞ (T% W) := by
  have hpb := ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := V)).2 hV).mpullback_vectorField
    (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) (g := sManifold4Metric)) (fun _ ↦ by
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
    (by simp)
  rw [mpullback_ofWithMetric] at hpb
  rwa [show (T% W) = fun y ↦ ⟨y, V y.ofWithMetric⟩ from
    funext fun y ↦ congrArg (TotalSpace.mk y) (congrFun hWV y)]

/-- Smooth `2`-framed metric `φ`-structure on `SManifold4`. -/
def sManifold4FramedPhi : FramedMetricPhiStructure 2 𝓘(ℝ, SManifold4Base) SManifold4 where
  toFramedPhi x :=
    { φ := ((s4PhiCLM x.ofWithMetric).toLinearMap :
        TangentSpace 𝓘(ℝ, SManifold4Base) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, SManifold4Base) x)
      ξ := fun α ↦ (s4XiVec α : TangentSpace 𝓘(ℝ, SManifold4Base) x)
      η := fun α ↦ ((s4EtaCLM α x.ofWithMetric).toLinearMap :
        Module.Dual ℝ (TangentSpace 𝓘(ℝ, SManifold4Base) x))
      η_ξ α β := by
        change s4EtaCLM α x.ofWithMetric (s4XiVec β) = if α = β then 1 else 0
        fin_cases α <;> fin_cases β <;> simp [s4EtaCLM_apply, s4XiVec_apply]
      φ_ξ := s4PhiCLM_xi x.ofWithMetric, φ_apply_φ := s4PhiCLM_sq x.ofWithMetric }
  contMDiff_ξ α := contMDiff_ofWithMetric_pullback (V := fun _ ↦ s4XiVec α) rfl contDiff_const
  contMDiff_φ_apply X hX := by
    let X₀ : Π z : SManifold4Base, TangentSpace 𝓘(ℝ, SManifold4Base) z :=
      mpullback 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base)
        (TauCeti.WithMetric.toWithMetric sManifold4Metric) X
    have hX₀_cd : ContDiff ℝ ∞ X₀ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1
      (hX.mpullback_vectorField
        (TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞) (g := sManifold4Metric)) (fun _ ↦ by
          rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
        (by simp))
    exact contMDiff_ofWithMetric_pullback
      (V := fun z ↦ s4PhiBaseCLM (X₀ z) + (2 * z 1) • s4PhiCorrCLM (X₀ z))
      (funext fun y ↦ by cases y; simp [X₀, mpullback_toWithMetric]; rfl)
      ((s4PhiBaseCLM.contDiff.comp hX₀_cd).add
        ((contDiff_const.mul (s4CoordL 1).contDiff).smul (s4PhiCorrCLM.contDiff.comp hX₀_cd)))
  inner_φ_φ x u v := by
    rw [s4_inner_eq x _ _, s4_inner_eq x u v]
    let u0 : SManifold4Base := u; let v0 : SManifold4Base := v
    change s4Form x.ofWithMetric (s4PhiCLM x.ofWithMetric u0) (s4PhiCLM x.ofWithMetric v0) =
      s4Form x.ofWithMetric u0 v0 -
        ∑ α : Fin 2, s4EtaCLM α x.ofWithMetric u0 * s4EtaCLM α x.ofWithMetric v0
    rw [s4Form_apply, s4Form_apply]
    simp only [s4PhiCLM_apply, Fin.sum_univ_two, Fin.isValue, s4EtaCLM_apply, Fin.one_eq_zero_iff]
    norm_num; ring

private theorem fderiv_s4Form_apply (p d u v : SManifold4Base) :
    fderiv ℝ s4Form p d u v =
      2 * d 1 * (u 0 * (v 2 + v 3 + 4 * p 1 * v 0) + v 0 * (u 2 + u 3 + 4 * p 1 * u 0)) := by
  have h1 : HasFDerivAt (fun q : SManifold4Base ↦ 2 * q 1) ((2 : ℝ) • s4CoordL 1) p :=
    (((s4CoordL 1).hasFDerivAt (x := p)).const_mul 2).congr_fderiv (by ext q; simp [smul_eq_mul])
  have h2 : HasFDerivAt (fun q : SManifold4Base ↦ 8 * (q 1) ^ 2) ((16 * p 1) • s4CoordL 1) p :=
    ((((s4CoordL 1).hasFDerivAt (x := p)).pow 2).const_mul 8).congr_fderiv
      (by ext q; simp [smul_eq_mul]; ring)
  have hf : HasFDerivAt s4Form (((2 : ℝ) • s4CoordL 1).smulRight s4Bilin1 +
      ((16 * p 1) • s4CoordL 1).smulRight s4Bilin2) p :=
    ((h1.smul_const s4Bilin1).const_add s4Bilin0).add (h2.smul_const s4Bilin2)
  rw [hf.fderiv]; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    s4CoordL_apply, smul_eq_mul, s4Bilin1, s4Bilin2]; ring

private def s4Gamma (p u v : SManifold4Base) : SManifold4Base :=
  let su := u 2 + u 3 + 4 * p 1 * u 0; let sv := v 2 + v 3 + 4 * p 1 * v 0
  let g0 := u 1 * sv + v 1 * su; let g1 := -(u 0 * sv + v 0 * su)
  WithLp.toLp 2 ![g0, g1, u 1 * v 0 + v 1 * u 0 - 2 * p 1 * g0,
    u 1 * v 0 + v 1 * u 0 - 2 * p 1 * g0]

private theorem s4_leviCivitaConnection_eq
    {V : Π y : SManifold4, TangentSpace 𝓘(ℝ, SManifold4Base) y} {x : SManifold4}
    (hV : MDifferentiableAt 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base).tangent (T% V) x)
    (u : TangentSpace 𝓘(ℝ, SManifold4Base) x) :
    leviCivitaConnection 𝓘(ℝ, SManifold4Base) SManifold4 V x u =
      fderiv ℝ (fun z : SManifold4Base ↦ V (TauCeti.WithMetric.toWithMetric _ z))
        x.ofWithMetric u + s4Gamma x.ofWithMetric u (V x) := by
  let u0 : SManifold4Base := u; let v0 : SManifold4Base := V x
  refine withMetric_leviCivitaConnection_eq_fderiv_add sManifold4Metric
    (fun z v w ↦ TauCeti.coerciveRiemannianMetric_inner _ _ _ _ z v w)
    (fun z ↦ (contDiff_s4Form).differentiable (by simp) z)
    hV u0 (s4Gamma x.ofWithMetric u0 v0) fun w ↦ ?_
  change 2 * s4Form x.ofWithMetric (s4Gamma x.ofWithMetric u0 v0) w =
    fderiv ℝ s4Form x.ofWithMetric u0 v0 w +
      fderiv ℝ s4Form x.ofWithMetric v0 w u0 - fderiv ℝ s4Form x.ofWithMetric w u0 v0
  rw [s4Form_apply, fderiv_s4Form_apply, fderiv_s4Form_apply, fderiv_s4Form_apply]
  simp only [s4Gamma, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private theorem hasFDerivAt_s4PhiCLM (p : SManifold4Base) :
    HasFDerivAt s4PhiCLM (((2 : ℝ) • s4CoordL 1).smulRight s4PhiCorrCLM) p :=
  ((((((s4CoordL 1).hasFDerivAt (x := p)).const_mul 2).congr_fderiv
    (by ext v; simp [smul_eq_mul])).smul_const s4PhiCorrCLM).const_add s4PhiBaseCLM)

/-- Positive witness: `sManifold4FramedPhi` is a `2`-framed `S`-manifold. -/
theorem isSManifold_sManifold4FramedPhi : sManifold4FramedPhi.IsSManifold := by
  refine ⟨fun Y x u hY ↦ ?_, fun α x u ↦ ?_⟩
  · have hY₀ := withMetric_differentiableAt_comp_toWithMetric sManifold4Metric hY
    have hφY_md : MDifferentiableAt 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base).tangent
        (T% fun y ↦ sManifold4FramedPhi.φ y (Y y)) x :=
      let _ : T2Space SManifold4 := (TauCeti.WithMetric.homeomorph sManifold4Metric).symm.t2Space
      sManifold4FramedPhi.mdifferentiableAt_φ_apply hY
    let u0 : SManifold4Base := u; let y0 : SManifold4Base := Y x
    have hfd : fderiv ℝ (fun z : SManifold4Base ↦ s4PhiCLM z (Y (TauCeti.WithMetric.toWithMetric
          sManifold4Metric z))) x.ofWithMetric u0 = s4PhiCLM x.ofWithMetric (fderiv ℝ
          (fun z : SManifold4Base ↦ Y (TauCeti.WithMetric.toWithMetric sManifold4Metric z))
          x.ofWithMetric u0) + (2 * u0 1) • s4PhiCorrCLM y0 := by
      rw [((hasFDerivAt_s4PhiCLM x.ofWithMetric).clm_apply hY₀.hasFDerivAt).fderiv]; rfl
    have hinner : inner ℝ (sManifold4FramedPhi.φ x u) (sManifold4FramedPhi.φ x (Y x)) =
        u0 0 * y0 0 + u0 1 * y0 1 := by
      rw [s4_inner_eq x _ _]; change s4Form x.ofWithMetric (s4PhiCLM x.ofWithMetric u0)
        (s4PhiCLM x.ofWithMetric y0) = _; rw [s4Form_apply]; simp [s4PhiCLM_apply]; ring
    rw [FramedMetricPhiStructure.covDerivPhi_def, s4_leviCivitaConnection_eq hφY_md u,
      s4_leviCivitaConnection_eq hY u, hinner]
    change fderiv ℝ (fun z : SManifold4Base ↦
        s4PhiCLM z (Y (TauCeti.WithMetric.toWithMetric sManifold4Metric z))) x.ofWithMetric u0 +
      s4Gamma x.ofWithMetric u0 (s4PhiCLM x.ofWithMetric y0) - s4PhiCLM x.ofWithMetric (fderiv ℝ
        (fun z : SManifold4Base ↦ Y (TauCeti.WithMetric.toWithMetric sManifold4Metric z))
        x.ofWithMetric u0 + s4Gamma x.ofWithMetric u0 y0) = ∑ α : Fin 2, ((u0 0 * y0 0 +
        u0 1 * y0 1) • s4XiVec α + s4EtaCLM α x.ofWithMetric y0 • s4PhiCLM x.ofWithMetric
        (s4PhiCLM x.ofWithMetric u0))
    rw [hfd, map_add]
    have hcorr : ∀ j : Fin 4, s4PhiCorrCLM y0 j =
        match j with | 0 => 0 | 1 => 0 | 2 => y0 1 | 3 => y0 1 := fun j ↦ by
      rw [s4PhiCorrCLM, ContinuousLinearMap.smulRight_apply, s4CoordL_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]; fin_cases j <;> simp
    ext i; fin_cases i <;>
      simp [s4Gamma, s4PhiCLM_apply, hcorr, s4XiVec_apply, s4EtaCLM_apply, Fin.sum_univ_two] <;>
      ring
  · let u0 : SManifold4Base := u
    rw [s4_leviCivitaConnection_eq (sManifold4FramedPhi.mdifferentiableAt_ξ α x) u]
    have hconst : fderiv ℝ (fun _ : SManifold4Base ↦ s4XiVec α) x.ofWithMetric u0 = 0 := by
      rw [fderiv_const_apply]; rfl
    change fderiv ℝ (fun _ : SManifold4Base ↦ s4XiVec α) x.ofWithMetric u0 +
        s4Gamma x.ofWithMetric u0 (s4XiVec α) = -s4PhiCLM x.ofWithMetric u0
    rw [hconst, zero_add]
    ext i; fin_cases α <;> fin_cases i <;> simp [s4Gamma, s4XiVec_apply, s4PhiCLM_apply]

/-- Non-degeneracy of `sManifold4FramedPhi`: `φ ≠ 0`. -/
theorem exists_φ_ne_zero_sManifold4FramedPhi :
    ∃ (x : SManifold4) (u : TangentSpace 𝓘(ℝ, SManifold4Base) x),
      sManifold4FramedPhi.φ x u ≠ 0 := by
  refine ⟨TauCeti.WithMetric.toWithMetric sManifold4Metric 0,
    (EuclideanSpace.single 0 1 : SManifold4Base), fun h0 ↦ ?_⟩
  have hc := congrArg (fun v : SManifold4Base ↦ v 1) h0
  change (s4PhiCLM 0 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) 1 = 0 at hc
  simp [s4PhiCLM_apply] at hc

end SManifold4Model

/-! ### 3. The `2+2` Splitting CR-Submanifold and Theorem 2.3.1 Refutation (`s ≥ 2`) -/

section CounterexampleThm231

private theorem s4_idCR_isTotallyGeodesic
    (C : FramedCRSubmanifold 𝓘(ℝ, SManifold4Base) sManifold4FramedPhi
      (id : SManifold4 → SManifold4)) :
    IsTotallyGeodesic C.pseudoImm := by
  intro x u v
  have hm := (mem_normalSpace_iff _ id x _).mp
    (sff_mem_normalSpace C.pseudoImm x u v)
    (sff _ _ id C.pseudoImm x u v)
  rw [mfderiv_id, ContinuousLinearMap.id_apply, FramedCRSubmanifold.metricN_apply] at hm
  exact inner_self_eq_zero.mp hm

/-- First orthonormal horizontal frame vector `e₁ = ∂_x - 2 y (∂_{z₀} + ∂_{z₁})` on `SManifold4`. -/
def s4E1 (p : SManifold4Base) : SManifold4Base := WithLp.toLp 2 ![1, 0, -2 * p 1, -2 * p 1]

/-- Second orthonormal horizontal frame vector `e₂ = ∂_y` on `SManifold4`. -/
def s4E2 : SManifold4Base := WithLp.toLp 2 ![0, 1, 0, 0]

private theorem s4TwoTwo_isCompl (x : SManifold4) :
    IsCompl
      (LinearMap.ker (sManifold4FramedPhi.η x 0) ⊓
        LinearMap.ker (sManifold4FramedPhi.η x 1))
      (Submodule.span ℝ (Set.range (sManifold4FramedPhi.ξ x))) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff.2 ((Submodule.eq_bot_iff _).2 fun u ⟨huH, huV⟩ ↦ ?_),
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun u ↦ ?_)⟩
  · have hφu : sManifold4FramedPhi.φ x u = 0 := Submodule.span_induction
      (fun _ ⟨α, hα⟩ ↦ hα ▸ sManifold4FramedPhi.φ_ξ x α) (map_zero _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) huV
    have h2 := congrArg (sManifold4FramedPhi.φ x) hφu
    rw [map_zero, sManifold4FramedPhi.φ_apply_φ] at h2
    have h0 : sManifold4FramedPhi.η x 0 u = 0 := huH.1
    have h1 : sManifold4FramedPhi.η x 1 u = 0 := huH.2
    rw [Fin.sum_univ_two, h0, h1, zero_smul, zero_smul, add_zero, add_zero] at h2
    exact neg_eq_zero.mp h2
  · have hH : -sManifold4FramedPhi.φ x (sManifold4FramedPhi.φ x u) ∈
        LinearMap.ker (sManifold4FramedPhi.η x 0) ⊓
          LinearMap.ker (sManifold4FramedPhi.η x 1) :=
      Submodule.mem_inf.2
        ⟨by rw [LinearMap.mem_ker, map_neg, sManifold4FramedPhi.η_φ, neg_zero],
         by rw [LinearMap.mem_ker, map_neg, sManifold4FramedPhi.η_φ, neg_zero]⟩
    have hV : ∑ α : Fin 2, sManifold4FramedPhi.η x α u • sManifold4FramedPhi.ξ x α ∈
        Submodule.span ℝ (Set.range (sManifold4FramedPhi.ξ x)) :=
      Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    have hsum : -sManifold4FramedPhi.φ x (sManifold4FramedPhi.φ x u) +
        ∑ α : Fin 2, sManifold4FramedPhi.η x α u • sManifold4FramedPhi.ξ x α = u := by
      rw [sManifold4FramedPhi.φ_apply_φ]; simp [Fin.sum_univ_two]; abel
    rw [← hsum]
    exact Submodule.add_mem_sup hH hV

private theorem s4TwoTwo_clmProj_apply (x : SManifold4)
    (u : TangentSpace 𝓘(ℝ, SManifold4Base) x) :
    clmProjOfIsCompl (s4TwoTwo_isCompl x) u =
      -sManifold4FramedPhi.φ x (sManifold4FramedPhi.φ x u) := by
  have hH : -sManifold4FramedPhi.φ x (sManifold4FramedPhi.φ x u) ∈
      LinearMap.ker (sManifold4FramedPhi.η x 0) ⊓
        LinearMap.ker (sManifold4FramedPhi.η x 1) :=
    Submodule.mem_inf.2
      ⟨by rw [LinearMap.mem_ker, map_neg, sManifold4FramedPhi.η_φ, neg_zero],
       by rw [LinearMap.mem_ker, map_neg, sManifold4FramedPhi.η_φ, neg_zero]⟩
  have hV : ∑ α : Fin 2, sManifold4FramedPhi.η x α u • sManifold4FramedPhi.ξ x α ∈
      Submodule.span ℝ (Set.range (sManifold4FramedPhi.ξ x)) :=
    Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have hsum : -sManifold4FramedPhi.φ x (sManifold4FramedPhi.φ x u) +
      ∑ α : Fin 2, sManifold4FramedPhi.η x α u • sManifold4FramedPhi.ξ x α = u := by
    rw [sManifold4FramedPhi.φ_apply_φ]; simp [Fin.sum_univ_two]; abel
  nth_rw 1 [← hsum]
  rw [map_add, clmProjOfIsCompl_of_left _ hH, clmProjOfIsCompl_of_right _ hV, add_zero]

/-- Proper `2 + 2` totally geodesic CR-submanifold `id : SManifold4 → SManifold4` of
`sManifold4FramedPhi` (`s = 2`) with `D = ker η₀ ∩ ker η₁ = span{e₁, e₂}` (`dim = 2`) and
`D^⊥ = span{ξ₀, ξ₁}` (`dim = 2`). -/
@[expose] def sManifold4TwoTwoCR :
    FramedCRSubmanifold 𝓘(ℝ, SManifold4Base) sManifold4FramedPhi
      (id : SManifold4 → SManifold4) where
  isImmersion := TauCeti.IsIsometricImmersion.id 𝓘(ℝ, SManifold4Base) SManifold4 ∞
  ξ_mem_range x α := ⟨sManifold4FramedPhi.ξ x α, by simp [mfderiv_id]⟩
  horiz x :=
    LinearMap.ker (sManifold4FramedPhi.η x 0) ⊓ LinearMap.ker (sManifold4FramedPhi.η x 1)
  vert x := Submodule.span ℝ (Set.range (sManifold4FramedPhi.ξ x))
  isCompl := fun x ↦ by exact s4TwoTwo_isCompl x
  orthogonal x u _ hu hv := by
    refine Submodule.span_induction (fun _ ⟨α, hα⟩ ↦ ?_) (inner_zero_right u)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hv
    rw [← hα, sManifold4FramedPhi.inner_ξ_right]
    fin_cases α
    · exact hu.1
    · exact hu.2
  contMDiff_projH := by
    let _ : T2Space SManifold4 :=
      (TauCeti.WithMetric.homeomorph sManifold4Metric).symm.t2Space
    exact (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦
      ((sManifold4FramedPhi.contMDiff_φ_apply
        (sManifold4FramedPhi.contMDiff_φ_apply hs)).neg_section).congr fun x ↦
        congrArg (TotalSpace.mk' SManifold4Base x) (s4TwoTwo_clmProj_apply x (s x))
  φ_horiz x u _ := ⟨sManifold4FramedPhi.φ x u, Submodule.mem_inf.2
    ⟨by rw [LinearMap.mem_ker, sManifold4FramedPhi.η_φ],
     by rw [LinearMap.mem_ker, sManifold4FramedPhi.η_φ]⟩, by simp [mfderiv_id]⟩
  φ_vert x u hu := by
    rw [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
    refine Submodule.span_induction (fun _ ⟨α, hα⟩ ↦ ?_) (by simp [(normalSpace _ _ _).zero_mem])
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (normalSpace _ _ _).add_mem ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact (normalSpace _ _ _).smul_mem r ha) hu
    rw [← hα, sManifold4FramedPhi.φ_ξ]
    exact (normalSpace _ _ _).zero_mem

@[simp]
theorem sManifold4TwoTwoCR_horiz (x : SManifold4) :
    sManifold4TwoTwoCR.horiz x =
      LinearMap.ker (sManifold4FramedPhi.η x 0) ⊓
        LinearMap.ker (sManifold4FramedPhi.η x 1) := rfl

@[simp]
theorem sManifold4TwoTwoCR_vert (x : SManifold4) :
    sManifold4TwoTwoCR.vert x = Submodule.span ℝ (Set.range (sManifold4FramedPhi.ξ x)) := rfl

theorem sManifold4TwoTwoCR_finrank_vert (x : SManifold4) :
    Module.finrank ℝ (sManifold4TwoTwoCR.vert x) = 2 := by
  rw [sManifold4TwoTwoCR_vert, finrank_span_eq_card (sManifold4FramedPhi.linearIndependent_ξ x),
    Fintype.card_fin]

theorem sManifold4TwoTwoCR_finrank_horiz (x : SManifold4) :
    Module.finrank ℝ (sManifold4TwoTwoCR.horiz x) = 2 := by
  have hadd := Submodule.finrank_add_eq_of_isCompl (sManifold4TwoTwoCR.isCompl x)
  have hts : Module.finrank ℝ (TangentSpace 𝓘(ℝ, SManifold4Base) x) = 4 := by
    change Module.finrank ℝ SManifold4Base = 4
    rw [finrank_euclideanSpace_fin]
  rw [sManifold4TwoTwoCR_finrank_vert, hts] at hadd
  omega

theorem sManifold4TwoTwoCR_horiz_ne_bot (x : SManifold4) :
    sManifold4TwoTwoCR.horiz x ≠ ⊥ := by
  intro h; have hf := sManifold4TwoTwoCR_finrank_horiz x; rw [h, finrank_bot] at hf; omega

theorem sManifold4TwoTwoCR_vert_ne_bot (x : SManifold4) :
    sManifold4TwoTwoCR.vert x ≠ ⊥ := by
  intro h; have hf := sManifold4TwoTwoCR_finrank_vert x; rw [h, finrank_bot] at hf; omega

theorem sManifold4TwoTwoCR_isTotallyGeodesic :
    IsTotallyGeodesic sManifold4TwoTwoCR.pseudoImm :=
  s4_idCR_isTotallyGeodesic sManifold4TwoTwoCR

theorem sManifold4TwoTwoCR_isTotallyUmbilical :
    IsTotallyUmbilical sManifold4TwoTwoCR.pseudoImm :=
  sManifold4TwoTwoCR_isTotallyGeodesic.isTotallyUmbilical

/-- Explicit spanning description `D = span{e₁, e₂}` for `sManifold4TwoTwoCR`. -/
theorem sManifold4TwoTwoCR_horiz_eq_span (x : SManifold4) :
    sManifold4TwoTwoCR.horiz x = Submodule.span ℝ
      ({(s4E1 x.ofWithMetric : TangentSpace 𝓘(ℝ, SManifold4Base) x),
        (s4E2 : TangentSpace 𝓘(ℝ, SManifold4Base) x)} :
          Set (TangentSpace 𝓘(ℝ, SManifold4Base) x)) := by
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr ?_)
  · let u0 : SManifold4Base := u
    have h0 : s4EtaCLM 0 x.ofWithMetric u0 = 0 := hu.1
    have h1 : s4EtaCLM 1 x.ofWithMetric u0 = 0 := hu.2
    rw [s4EtaCLM_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
    rw [s4EtaCLM_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at h1
    have heq : u0 = u0 0 • s4E1 x.ofWithMetric + u0 1 • s4E2 := by
      ext i; fin_cases i
      · simp [s4E1, s4E2]
      · simp [s4E1, s4E2]
      · change u0 2 = u0 0 * s4E1 x.ofWithMetric 2 + u0 1 * s4E2 2
        simp [s4E1, s4E2]; linarith
      · change u0 3 = u0 0 * s4E1 x.ofWithMetric 3 + u0 1 * s4E2 3
        simp [s4E1, s4E2]; linarith
    let e₁ : TangentSpace 𝓘(ℝ, SManifold4Base) x := s4E1 x.ofWithMetric
    let e₂ : TangentSpace 𝓘(ℝ, SManifold4Base) x := s4E2
    change u ∈ _
    rw [show u = u0 0 • e₁ + u0 1 • e₂ from heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e₁ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  · intro w hw
    rcases hw with rfl | rfl
    · refine Submodule.mem_inf.2 ⟨?_, ?_⟩ <;>
        (change s4EtaCLM _ x.ofWithMetric (s4E1 x.ofWithMetric) = 0
         simp [s4EtaCLM_apply, s4E1])
    · refine Submodule.mem_inf.2 ⟨?_, ?_⟩ <;>
        (change s4EtaCLM _ x.ofWithMetric s4E2 = 0; simp [s4EtaCLM_apply, s4E2])

/-- **Refutation of Theorem 2.3.1 (`L606`) for `s ≥ 2`**: even for proper (`D ≠ ⊥`, `D^⊥ ≠ ⊥`),
totally umbilical (indeed totally geodesic) CR-submanifolds of a non-degenerate (`φ ≠ 0`)
connected nonempty `S`-manifold with `2 ≤ s`, `dim D^⊥` need not equal `1`, witnessed by
`sManifold4TwoTwoCR` (`dim D = 2`, `dim D^⊥ = 2`) on `SManifold4`. -/
theorem thm_2_3_1_false :
    ¬ (∀ {s : ℕ} {E_N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
        [FiniteDimensional ℝ E_N] {H_N : Type} [TopologicalSpace H_N]
        {I_N : ModelWithCorners ℝ E_N H_N} {N : Type} [TopologicalSpace N] [ChartedSpace H_N N]
        [IsManifold I_N ∞ N] [T2Space N] [ConnectedSpace N] [Nonempty N]
        [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
        [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
        {E_M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
        {H_M : Type} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
        {M : Type} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M] [T2Space M]
        [ConnectedSpace M] [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
        [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
        {S : FramedMetricPhiStructure s I_N N} {ι : M → N} (C : FramedCRSubmanifold I_M S ι),
        2 ≤ s → S.IsSManifold →
        (∃ (x : M) (u : TangentSpace I_M x), S.φ (ι x) (mfderiv I_M I_N ι x u) ≠ 0) →
        (∀ x : M, C.horiz x ≠ ⊥) → (∀ x : M, C.vert x ≠ ⊥) →
        IsTotallyUmbilical C.pseudoImm →
        ∀ x : M, Module.finrank ℝ (C.vert x) = 1) := by
  intro hclaim
  let h4 := (TauCeti.WithMetric.homeomorph sManifold4Metric).symm
  let _ : T2Space SManifold4 := h4.t2Space
  let _ : Nonempty SManifold4 := ⟨TauCeti.WithMetric.toWithMetric sManifold4Metric 0⟩
  let _ : ConnectedSpace SManifold4 := h4.surjective.connectedSpace h4.continuous
  obtain ⟨x₀, u₀, hu₀⟩ := exists_φ_ne_zero_sManifold4FramedPhi
  have h1 := hclaim sManifold4TwoTwoCR (le_refl 2) isSManifold_sManifold4FramedPhi
    ⟨x₀, u₀, by simpa [mfderiv_id] using hu₀⟩ sManifold4TwoTwoCR_horiz_ne_bot
    sManifold4TwoTwoCR_vert_ne_bot sManifold4TwoTwoCR_isTotallyUmbilical
    (TauCeti.WithMetric.toWithMetric sManifold4Metric 0)
  rw [sManifold4TwoTwoCR_finrank_vert] at h1
  norm_num at h1

/-- Joint non-vacuity witness for `sManifold4TwoTwoCR`: `s = 2` `S`-manifold, `φ ≠ 0`,
proper (`dim D = 2`, `dim D^⊥ = 2`), totally geodesic and totally umbilical, and `IsAllXiVert`. -/
theorem sManifold4TwoTwoCR_witness :
    sManifold4FramedPhi.IsSManifold ∧
      (∃ (x : SManifold4) (u : TangentSpace 𝓘(ℝ, SManifold4Base) x),
        sManifold4FramedPhi.φ x u ≠ 0) ∧
      IsTotallyGeodesic sManifold4TwoTwoCR.pseudoImm ∧
      IsTotallyUmbilical sManifold4TwoTwoCR.pseudoImm ∧
      sManifold4TwoTwoCR.IsAllXiVert ∧
      (∀ x : SManifold4, Module.finrank ℝ (sManifold4TwoTwoCR.horiz x) = 2) ∧
      (∀ x : SManifold4, Module.finrank ℝ (sManifold4TwoTwoCR.vert x) = 2) :=
  ⟨isSManifold_sManifold4FramedPhi, exists_φ_ne_zero_sManifold4FramedPhi,
    sManifold4TwoTwoCR_isTotallyGeodesic, sManifold4TwoTwoCR_isTotallyUmbilical,
    fun x α ↦ by
      have hξ : sManifold4TwoTwoCR.ξ_tan x α = sManifold4FramedPhi.ξ x α := by
        apply sManifold4TwoTwoCR.pseudoImm.mfderiv_injective x
        rw [sManifold4TwoTwoCR.mfderiv_ξ_tan]
        simp [mfderiv_id]
      rw [hξ, sManifold4TwoTwoCR_vert]
      exact Submodule.subset_span ⟨α, rfl⟩,
    sManifold4TwoTwoCR_finrank_horiz, sManifold4TwoTwoCR_finrank_vert⟩

end CounterexampleThm231

/-! ### 4. The Rotating-Splitting CR-Submanifold and Literal Theorem 2.3.2 Refutation -/

section CounterexampleThm232

/-- Rotating horizontal characteristic direction `v₁ = cos z₀ ξ₀ + sin z₀ ξ₁`. -/
def s4V1 (p : SManifold4Base) : SManifold4Base :=
  WithLp.toLp 2 ![0, 0, Real.cos (p 2), Real.sin (p 2)]

private def s4V2 (p : SManifold4Base) : SManifold4Base :=
  WithLp.toLp 2 ![0, 0, -Real.sin (p 2), Real.cos (p 2)]

private theorem s4Form_v2_v2 (p : SManifold4Base) : s4Form p (s4V2 p) (s4V2 p) = 1 := by
  rw [s4Form_apply]; simp only [s4V2, Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq (p 2)]

private theorem s4Form_v1_v1 (p : SManifold4Base) : s4Form p (s4V1 p) (s4V1 p) = 1 := by
  rw [s4Form_apply]; simp only [s4V1, Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq (p 2)]

private theorem s4Form_v1_v2 (p : SManifold4Base) : s4Form p (s4V1 p) (s4V2 p) = 0 := by
  rw [s4Form_apply]; simp only [s4V1, s4V2, Matrix.cons_val]; ring

private def s4V2Field : Π y : SManifold4, TangentSpace 𝓘(ℝ, SManifold4Base) y :=
  fun y ↦ s4V2 y.ofWithMetric

private theorem contDiff_s4V2 : ContDiff ℝ ∞ s4V2 := by
  have h2 : ContDiff ℝ ∞ (fun p : SManifold4Base ↦ p 2) := (s4CoordL 2).contDiff
  rw [show s4V2 = fun p ↦ (-Real.sin (p 2)) • (EuclideanSpace.single 2 1 : SManifold4Base) +
      (Real.cos (p 2)) • (EuclideanSpace.single 3 1 : SManifold4Base) from by
    ext p i; fin_cases i <;> simp [s4V2]]
  exact ((Real.contDiff_sin.comp h2).neg.smul contDiff_const).add
    ((Real.contDiff_cos.comp h2).smul contDiff_const)

private theorem contMDiff_s4V2 :
    ContMDiff 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base).tangent ∞ (T% s4V2Field) :=
  contMDiff_ofWithMetric_pullback (W := s4V2Field) rfl contDiff_s4V2

private def s4Horiz (x : SManifold4) : Submodule ℝ (TangentSpace 𝓘(ℝ, SManifold4Base) x) :=
  LinearMap.ker ((s4Form x.ofWithMetric (s4V2 x.ofWithMetric)).toLinearMap :
    TangentSpace 𝓘(ℝ, SManifold4Base) x →ₗ[ℝ] ℝ)

private def s4Vert (x : SManifold4) : Submodule ℝ (TangentSpace 𝓘(ℝ, SManifold4Base) x) :=
  ℝ ∙ s4V2Field x

private theorem s4_isCompl (x : SManifold4) : IsCompl (s4Horiz x) (s4Vert x) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff.2 ((Submodule.eq_bot_iff _).2 fun u ⟨huH, huV⟩ ↦ ?_),
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun u ↦ ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huV
    have h0 : s4Form x.ofWithMetric (s4V2 x.ofWithMetric) (c • s4V2 x.ofWithMetric) = 0 := huH
    rw [map_smul, smul_eq_mul, s4Form_v2_v2, mul_one] at h0; simp [h0]
  · let u0 : SManifold4Base := u; let c : ℝ := s4Form x.ofWithMetric (s4V2 x.ofWithMetric) u0
    have hH : u - c • s4V2Field x ∈ s4Horiz x := by
      change s4Form x.ofWithMetric (s4V2 x.ofWithMetric) (u0 - c • s4V2 x.ofWithMetric) = 0
      rw [map_sub, map_smul, smul_eq_mul, s4Form_v2_v2, mul_one, sub_self]
    simpa [sub_add_cancel] using Submodule.add_mem_sup hH
      (Submodule.smul_mem (s4Vert x) c (Submodule.mem_span_singleton_self _))

private theorem s4_clmProj_apply (y : SManifold4) (w : TangentSpace 𝓘(ℝ, SManifold4Base) y) :
    clmProjOfIsCompl (s4_isCompl y) w = w - inner ℝ (s4V2Field y) w • s4V2Field y := by
  let w0 : SManifold4Base := w; let c : ℝ := inner ℝ (s4V2Field y) w
  have hmemH : w - c • s4V2Field y ∈ s4Horiz y := by
    change s4Form y.ofWithMetric (s4V2 y.ofWithMetric) (w0 - c • s4V2 y.ofWithMetric) = 0
    rw [map_sub, map_smul, smul_eq_mul, s4Form_v2_v2, mul_one]
    dsimp [c, w0]; rw [s4_inner_eq y (s4V2Field y) w]; exact sub_self _
  have h := map_add (clmProjOfIsCompl (s4_isCompl y)) (w - c • s4V2Field y) (c • s4V2Field y)
  rwa [sub_add_cancel, clmProjOfIsCompl_of_left _ hmemH, clmProjOfIsCompl_of_right _
    (Submodule.smul_mem (s4Vert y) c (Submodule.mem_span_singleton_self _)), add_zero] at h

/-- The rotating-splitting CR-submanifold `id : SManifold4 → SManifold4` with `s = 2`,
`D = span{e₁, e₂, cos z₀ ξ₀ + sin z₀ ξ₁} = ker g(v₂, ·)`, and `D^⊥ = ℝ ∙ v₂` where
`v₂ = -sin z₀ ξ₀ + cos z₀ ξ₁`. -/
def sManifold4CounterexampleCR :
    FramedCRSubmanifold 𝓘(ℝ, SManifold4Base) sManifold4FramedPhi
      (id : SManifold4 → SManifold4) where
  isImmersion := TauCeti.IsIsometricImmersion.id 𝓘(ℝ, SManifold4Base) SManifold4 ∞
  ξ_mem_range x α := ⟨sManifold4FramedPhi.ξ x α, by simp [mfderiv_id]⟩
  horiz := s4Horiz; vert := s4Vert; isCompl := s4_isCompl
  orthogonal x _ _ hu hv := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [real_inner_smul_right, real_inner_comm, s4_inner_eq x _ _]
    have h0 : s4Form x.ofWithMetric (s4V2 x.ofWithMetric) _ = 0 := hu
    change c * s4Form x.ofWithMetric (s4V2 x.ofWithMetric) _ = 0; rw [h0, mul_zero]
  contMDiff_projH :=
    let _ : T2Space SManifold4 := (TauCeti.WithMetric.homeomorph sManifold4Metric).symm.t2Space
    (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦
      (hs.sub_section ((ContMDiff.inner_bundle (IB := 𝓘(ℝ, SManifold4Base)) (F := SManifold4Base)
        (E := fun y : SManifold4 ↦ TangentSpace 𝓘(ℝ, SManifold4Base) y) (b := id)
        contMDiff_s4V2 hs).smul_section contMDiff_s4V2)).congr fun y ↦
        congrArg (TotalSpace.mk' SManifold4Base y) (s4_clmProj_apply y (s y))
  φ_horiz x u _ := by
    refine ⟨sManifold4FramedPhi.φ x u, ?_, by simp [mfderiv_id]⟩
    let u0 : SManifold4Base := u
    change s4Form x.ofWithMetric (s4V2 x.ofWithMetric) (s4PhiCLM x.ofWithMetric u0) = 0
    rw [s4Form_apply]; simp [s4V2, s4PhiCLM_apply]
  φ_vert x u hu := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hz : sManifold4FramedPhi.φ x (s4V2Field x) = 0 := by
      change s4PhiCLM x.ofWithMetric (s4V2 x.ofWithMetric) = 0
      ext i; fin_cases i <;> simp [s4PhiCLM_apply, s4V2]
    rw [mfderiv_id, ContinuousLinearMap.id_apply, id_eq, map_smul, hz, smul_zero]
    exact (normalSpace _ _ _).zero_mem

/-- Explicit spanning description `D = span{e₁, e₂, cos z₀ ξ₀ + sin z₀ ξ₁}` for
`sManifold4CounterexampleCR`. -/
theorem sManifold4CounterexampleCR_horiz_eq_span (x : SManifold4) :
    sManifold4CounterexampleCR.horiz x = Submodule.span ℝ
      ({(s4E1 x.ofWithMetric : TangentSpace 𝓘(ℝ, SManifold4Base) x), (s4E2 :
        TangentSpace 𝓘(ℝ, SManifold4Base) x), (s4V1 x.ofWithMetric :
        TangentSpace 𝓘(ℝ, SManifold4Base) x)} : Set (TangentSpace 𝓘(ℝ, SManifold4Base) x)) := by
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr ?_)
  · let u0 : SManifold4Base := u
    let c₂ : ℝ := s4Form x.ofWithMetric (s4V1 x.ofWithMetric) u0
    have hu0 : s4Form x.ofWithMetric (s4V2 x.ofWithMetric) u0 = 0 := hu
    rw [s4Form_apply] at hu0
    have h0' : (-Real.sin (x.ofWithMetric 2)) * (u0 2 + 2 * x.ofWithMetric 1 * u0 0) +
        Real.cos (x.ofWithMetric 2) * (u0 3 + 2 * x.ofWithMetric 1 * u0 0) = 0 := by
      simpa [s4V2] using hu0
    have hc2 : c₂ = (u0 2 + 2 * x.ofWithMetric 1 * u0 0) * Real.cos (x.ofWithMetric 2) +
        (u0 3 + 2 * x.ofWithMetric 1 * u0 0) * Real.sin (x.ofWithMetric 2) := by
      dsimp [c₂]; rw [s4Form_apply]; simp only [s4V1, Matrix.cons_val]; ring
    have heq : u0 = u0 0 • s4E1 x.ofWithMetric + u0 1 • s4E2 + c₂ • s4V1 x.ofWithMetric := by
      ext i; have hsc := Real.sin_sq_add_cos_sq (x.ofWithMetric 2); fin_cases i
      · simp [s4E1, s4E2, s4V1]
      · simp [s4E1, s4E2, s4V1]
      · change u0 2 = _
        simp only [s4E1, s4E2, s4V1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; rw [hc2]
        linear_combination -(u0 2 + 2 * x.ofWithMetric 1 * u0 0) * hsc -
          Real.sin (x.ofWithMetric 2) * h0'
      · change u0 3 = _
        simp only [s4E1, s4E2, s4V1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; rw [hc2]
        linear_combination -(u0 3 + 2 * x.ofWithMetric 1 * u0 0) * hsc +
          Real.cos (x.ofWithMetric 2) * h0'
    let e₁ : TangentSpace 𝓘(ℝ, SManifold4Base) x := s4E1 x.ofWithMetric
    let e₂ : TangentSpace 𝓘(ℝ, SManifold4Base) x := s4E2
    let v₁ : TangentSpace 𝓘(ℝ, SManifold4Base) x := s4V1 x.ofWithMetric
    change u ∈ _; rw [show u = u0 0 • e₁ + u0 1 • e₂ + c₂ • v₁ from heq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e₁ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Set.mem_insert e₂ _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
  · intro w hw; rcases hw with rfl | rfl | rfl <;> change s4Form _ _ _ = 0 <;> rw [s4Form_apply]
    · simp [s4V2, s4E1]
    · simp [s4V2, s4E2]
    · simp only [s4V2, s4V1, Matrix.cons_val]; ring

private theorem sManifold4CounterexampleCR_rhs_zero (x : SManifold4)
    {Y W Z : TangentSpace 𝓘(ℝ, SManifold4Base) x} (hZ : Z ∈ sManifold4CounterexampleCR.vert x) :
    inner ℝ (sff sManifold4CounterexampleCR.metricM sManifold4CounterexampleCR.metricN
        id sManifold4CounterexampleCR.pseudoImm x W Y)
        (sManifold4FramedPhi.φ x (mfderiv 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base) id x Z)) +
      inner ℝ (sManifold4FramedPhi.φ x (mfderiv 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base) id x W))
        (sManifold4FramedPhi.φ x (mfderiv 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base) id x Z)) *
        ∑ α : Fin 2, sManifold4FramedPhi.η x α
          (mfderiv 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base) id x Y) = 0 := by
  obtain ⟨c, hZc⟩ := Submodule.mem_span_singleton.mp hZ
  have hz : sManifold4FramedPhi.φ x (s4V2Field x) = 0 := by
    change s4PhiCLM x.ofWithMetric (s4V2 x.ofWithMetric) = 0
    ext i; fin_cases i <;> simp [s4PhiCLM_apply, s4V2]
  rw [show sManifold4FramedPhi.φ x
      (mfderiv 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base) id x Z) = 0 from by
    rw [mfderiv_id, ContinuousLinearMap.id_apply, ← hZc, map_smul, hz, smul_zero],
    inner_zero_right, inner_zero_right, zero_mul, add_zero]

private theorem not_isDistribLeafTotallyGeodesic_sManifold4CounterexampleCR :
    ¬ IsDistribLeafTotallyGeodesic sManifold4CounterexampleCR.metricM
      sManifold4CounterexampleCR.vert := by
  intro hTG
  let p₀Base : SManifold4Base := WithLp.toLp 2 ![0, 0, Real.pi / 4, 0]
  let p₀ : SManifold4 := TauCeti.WithMetric.toWithMetric sManifold4Metric p₀Base
  have hcov_mem := hTG isOpen_univ (contMDiff_s4V2.mdifferentiable (by simp)).mdifferentiableOn
    (contMDiff_s4V2.mdifferentiable (by simp)).mdifferentiableOn
    (fun y _ ↦ Submodule.mem_span_singleton_self _)
    (fun y _ ↦ Submodule.mem_span_singleton_self _) p₀ (Set.mem_univ p₀)
  have hZ_at : MDifferentiableAt 𝓘(ℝ, SManifold4Base) 𝓘(ℝ, SManifold4Base).tangent
      (T% s4V2Field) p₀ := (contMDiff_s4V2 p₀).mdifferentiableAt (by simp)
  rw [leviCivitaConnection_ofRiemannianBundle_eq hZ_at,
    s4_leviCivitaConnection_eq hZ_at (s4V2Field p₀)] at hcov_mem
  have hfderiv_v2 : fderiv ℝ s4V2 p₀Base (s4V2 p₀Base) =
      Real.sin (Real.pi / 4) • s4V1 p₀Base := by
    have h2 := (s4CoordL 2).hasFDerivAt (x := p₀Base)
    have hcos := ((Real.hasDerivAt_cos (p₀Base 2)).comp_hasFDerivAt p₀Base h2).congr_fderiv
      (g' := (-Real.sin (p₀Base 2)) • s4CoordL 2) (by ext v; simp [smul_eq_mul])
    have hsin := (((Real.hasDerivAt_sin (p₀Base 2)).neg).comp_hasFDerivAt p₀Base h2).congr_fderiv
      (g' := (-Real.cos (p₀Base 2)) • s4CoordL 2) (by ext v; simp [smul_eq_mul])
    have hV2_fd : HasFDerivAt s4V2 _ p₀Base :=
      ((hsin.smul_const (EuclideanSpace.single 2 1 : SManifold4Base)).add
        (hcos.smul_const (EuclideanSpace.single 3 1 : SManifold4Base))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by ext i; fin_cases i <;> simp [s4V2])
    rw [hV2_fd.fderiv]; ext i; have hp2 : p₀Base 2 = Real.pi / 4 := rfl
    fin_cases i <;> simp [s4V1, s4V2, hp2, ContinuousLinearMap.smulRight_apply]
  have hgam0 : s4Gamma p₀Base (s4V2 p₀Base) (s4V2 p₀Base) = 0 := by
    ext i; fin_cases i <;> simp [s4Gamma, s4V2]
  have hp₀_of : p₀.ofWithMetric = p₀Base := rfl
  let v1p : TangentSpace 𝓘(ℝ, SManifold4Base) p₀ := s4V1 p₀Base
  have hcov' : Real.sin (Real.pi / 4) • v1p ∈ sManifold4CounterexampleCR.vert p₀ := by
    have heq : Real.sin (Real.pi / 4) • v1p =
        (fderiv ℝ (fun z ↦ s4V2Field (TauCeti.WithMetric.toWithMetric sManifold4Metric z))
          p₀.ofWithMetric (s4V2Field p₀) +
          s4Gamma p₀.ofWithMetric (s4V2Field p₀) (s4V2Field p₀) :
          TangentSpace 𝓘(ℝ, SManifold4Base) p₀) := by
      change Real.sin (Real.pi / 4) • s4V1 p₀Base = fderiv ℝ s4V2 p₀Base (s4V2 p₀Base) +
        s4Gamma p₀Base (s4V2 p₀Base) (s4V2 p₀Base)
      rw [hfderiv_v2, hgam0, add_zero]
    exact heq ▸ hcov_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hcov'
  have hin := congrArg (fun w ↦ inner ℝ w v1p) hc
  have h12 : inner ℝ (s4V2Field p₀) v1p = 0 := by
    rw [real_inner_comm, s4_inner_eq p₀ _ _]; exact s4Form_v1_v2 p₀Base
  have h11 : inner ℝ v1p v1p = 1 := by rw [s4_inner_eq p₀ _ _]; exact s4Form_v1_v1 p₀Base
  rw [real_inner_smul_left, real_inner_smul_left, h12, h11, mul_zero, mul_one,
    Real.sin_pi_div_four] at hin
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos; linarith

theorem sManifold4CounterexampleCR_finrank_vert (x : SManifold4) :
    Module.finrank ℝ (sManifold4CounterexampleCR.vert x) = 1 := by
  have hne : s4V2Field x ≠ 0 := fun h0 ↦ by
    have h1 : inner ℝ (s4V2Field x) (s4V2Field x) = 1 := by
      rw [s4_inner_eq x _ _]; exact s4Form_v2_v2 x.ofWithMetric
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  exact finrank_span_singleton hne

theorem sManifold4CounterexampleCR_finrank_horiz (x : SManifold4) :
    Module.finrank ℝ (sManifold4CounterexampleCR.horiz x) = 3 := by
  have hadd := Submodule.finrank_add_eq_of_isCompl (sManifold4CounterexampleCR.isCompl x)
  have hts : Module.finrank ℝ (TangentSpace 𝓘(ℝ, SManifold4Base) x) = 4 := by
    change Module.finrank ℝ SManifold4Base = 4
    rw [finrank_euclideanSpace_fin]
  rw [sManifold4CounterexampleCR_finrank_vert, hts] at hadd
  omega

theorem sManifold4CounterexampleCR_horiz_ne_bot (x : SManifold4) :
    sManifold4CounterexampleCR.horiz x ≠ ⊥ := by
  intro h; have hf := sManifold4CounterexampleCR_finrank_horiz x
  rw [h, finrank_bot] at hf; omega

theorem sManifold4CounterexampleCR_vert_ne_bot (x : SManifold4) :
    sManifold4CounterexampleCR.vert x ≠ ⊥ := by
  intro h; have hf := sManifold4CounterexampleCR_finrank_vert x
  rw [h, finrank_bot] at hf; omega

theorem sManifold4CounterexampleCR_isTotallyGeodesic :
    IsTotallyGeodesic sManifold4CounterexampleCR.pseudoImm :=
  s4_idCR_isTotallyGeodesic sManifold4CounterexampleCR

/-- **Refutation of literal Theorem 2.3.2 (`L631`) for `s ≥ 2`**: without `IsAllXiSplit`, even
for proper (`D ≠ ⊥`, `D^⊥ ≠ ⊥`) CR-submanifolds the condition
`⟪h(W, Y), φ(dι Z)⟫ + ⟪φ(dι W), φ(dι Z)⟫ * ∑ α, η_α(dι Y) = 0` can hold identically while
`D^⊥` is NOT totally geodesic in `M`, witnessed by `sManifold4CounterexampleCR` (`s = 2`,
`IsSManifold`, `φ ≠ 0`, totally geodesic submanifold, `dim D = 3`, `dim D^⊥ = 1`). -/
theorem thm_2_3_2_literal_false :
    ¬ (∀ {s : ℕ} {E_N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
        [FiniteDimensional ℝ E_N] {H_N : Type} [TopologicalSpace H_N]
        {I_N : ModelWithCorners ℝ E_N H_N} {N : Type} [TopologicalSpace N] [ChartedSpace H_N N]
        [IsManifold I_N ∞ N] [T2Space N] [ConnectedSpace N] [Nonempty N]
        [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
        [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
        {E_M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
        {H_M : Type} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
        {M : Type} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M] [T2Space M]
        [ConnectedSpace M] [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
        [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
        {S : FramedMetricPhiStructure s I_N N} {ι : M → N} (C : FramedCRSubmanifold I_M S ι),
        2 ≤ s → S.IsSManifold →
        (∃ (x : M) (u : TangentSpace I_M x), S.φ (ι x) (mfderiv I_M I_N ι x u) ≠ 0) →
        (∀ x : M, C.horiz x ≠ ⊥) → (∀ x : M, C.vert x ≠ ⊥) →
        (IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
          ∀ (x : M) {Y W Z : TangentSpace I_M x}, Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
            inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) + inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) *
              ∑ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x Y) = 0)) := by
  intro hclaim
  let h4 := (TauCeti.WithMetric.homeomorph sManifold4Metric).symm
  let _ : T2Space SManifold4 := h4.t2Space
  let _ : Nonempty SManifold4 := ⟨TauCeti.WithMetric.toWithMetric sManifold4Metric 0⟩
  let _ : ConnectedSpace SManifold4 := h4.surjective.connectedSpace h4.continuous
  obtain ⟨x₀, u₀, hu₀⟩ := exists_φ_ne_zero_sManifold4FramedPhi
  exact not_isDistribLeafTotallyGeodesic_sManifold4CounterexampleCR
    ((hclaim sManifold4CounterexampleCR (le_refl 2) isSManifold_sManifold4FramedPhi
      ⟨x₀, u₀, by simpa [mfderiv_id] using hu₀⟩ sManifold4CounterexampleCR_horiz_ne_bot
      sManifold4CounterexampleCR_vert_ne_bot).mpr
      fun x Y W Z _ _ hZ ↦ sManifold4CounterexampleCR_rhs_zero x hZ)

/-- Joint non-vacuity witness on `SManifold4` (`s = 2`): `sManifold4FramedPhi` is a
non-degenerate `S`-manifold (`φ ≠ 0`), `sManifold4CounterexampleCR` is proper (`dim D = 3`,
`dim D^⊥ = 1`) and totally geodesic, and `¬ sManifold4CounterexampleCR.IsAllXiSplit`
(at `z₀ = π / 4`). -/
theorem sManifold4_nonvacuity :
    sManifold4FramedPhi.IsSManifold ∧
      (∃ (x : SManifold4) (u : TangentSpace 𝓘(ℝ, SManifold4Base) x),
        sManifold4FramedPhi.φ x u ≠ 0) ∧
      (∀ x : SManifold4, sManifold4CounterexampleCR.horiz x ≠ ⊥) ∧
      (∀ x : SManifold4, sManifold4CounterexampleCR.vert x ≠ ⊥) ∧
      (∀ x : SManifold4, Module.finrank ℝ (sManifold4CounterexampleCR.horiz x) = 3) ∧
      (∀ x : SManifold4, Module.finrank ℝ (sManifold4CounterexampleCR.vert x) = 1) ∧
      IsTotallyGeodesic sManifold4CounterexampleCR.pseudoImm ∧
      ¬ sManifold4CounterexampleCR.IsAllXiSplit := by
  refine ⟨isSManifold_sManifold4FramedPhi, exists_φ_ne_zero_sManifold4FramedPhi,
    sManifold4CounterexampleCR_horiz_ne_bot, sManifold4CounterexampleCR_vert_ne_bot,
    sManifold4CounterexampleCR_finrank_horiz, sManifold4CounterexampleCR_finrank_vert,
    sManifold4CounterexampleCR_isTotallyGeodesic, ?_⟩
  · intro hsplit
    let p₀Base : SManifold4Base := WithLp.toLp 2 ![0, 0, Real.pi / 4, 0]
    let p₀ : SManifold4 := TauCeti.WithMetric.toWithMetric sManifold4Metric p₀Base
    let ξ₀ : TangentSpace 𝓘(ℝ, SManifold4Base) p₀ := sManifold4CounterexampleCR.ξ_tan p₀ 0
    let xi0 : TangentSpace 𝓘(ℝ, SManifold4Base) p₀ := s4XiVec 0
    let v1p : TangentSpace 𝓘(ℝ, SManifold4Base) p₀ := s4V1 p₀Base
    have hp₀_of : p₀.ofWithMetric = p₀Base := rfl; have hp2 : p₀Base 2 = Real.pi / 4 := rfl
    have hξ0 : ξ₀ = xi0 := by
      simpa [ξ₀, xi0, sManifold4CounterexampleCR, sManifold4FramedPhi,
        FramedMetricPhiStructure.ξ_def, mfderiv_id] using
        sManifold4CounterexampleCR.mfderiv_ξ_tan p₀ 0
    have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
    rcases hsplit p₀ 0 with hH | hV
    · have h0 : s4Form p₀.ofWithMetric (s4V2 p₀.ofWithMetric) ξ₀ = 0 := hH
      rw [hξ0] at h0; change s4Form p₀.ofWithMetric (s4V2 p₀.ofWithMetric) (s4XiVec 0) = 0 at h0
      rw [hp₀_of, s4Form_apply] at h0
      simp only [s4V2, s4XiVec_apply, Fin.isValue, hp2, Real.sin_pi_div_four] at h0
      norm_num at h0
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hV; change c • s4V2Field p₀ = ξ₀ at hc
      have h0 := congrArg (fun w ↦ inner ℝ w v1p) hc
      have h12 : inner ℝ (s4V2Field p₀) v1p = 0 := by
        rw [real_inner_comm, s4_inner_eq p₀ _ _]; exact s4Form_v1_v2 p₀Base
      have hξv1 : inner ℝ ξ₀ v1p = Real.cos (Real.pi / 4) := by
        rw [hξ0, s4_inner_eq p₀ xi0 v1p, show s4Form p₀.ofWithMetric xi0 v1p =
          s4Form p₀Base (s4XiVec 0) (s4V1 p₀Base) from rfl, s4Form_apply]
        simp [s4XiVec_apply, s4V1, hp2]
      rw [real_inner_smul_left, h12, mul_zero, hξv1, Real.cos_pi_div_four] at h0; linarith

end CounterexampleThm232

end Papers.arxiv_2106_04946

end
