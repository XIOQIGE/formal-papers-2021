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

public import Papers.arxiv_2106_04946.GKM

import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# GKM-Manifold Example Audit, CR-Submanifolds, and Refutations for `arXiv:2106.04946` (§2.4)

Formalizes the §2.4 constructions and refutations (`main.tex` `L650–L696`):
- Parameterized `7`-dimensional `s = 3` Kenmotsu `S`-manifold family `GKM7 c₁ c₂ hc`
  (`gkm7FramedPhi`, specializing at `(0, 1)` to `gkm7Weight 0 1 = kenmotsuS7Weight`).
- Audit `gkm_example_discrepancies` (`L681–L696`) and repaired frame `gkm7Frame` on `GKM7`.
- Totally geodesic `6D` hypersurface `gkm6Embed : GKM6 → GKM7 0 1 _` (`x₃ = 0`) with
  `gkm6HorizCR` (`IsAllXiHorizontal`, `dim = 5, 1`) and
  `gkm6VertCR` (`IsAllXiVert`, `dim = 2, 4`).
- Refutations `thm_2_4_1_false` and `thm_2_4_2_literal_false`, plus non-vacuity witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

section Helpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))

private def modelConst (a : F) : Π z : F, TangentSpace 𝓘(ℝ, F) z := fun _ ↦ a
private def wmConst (a : F) : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
private lemma model_const_mdiff (a z : F) :
    MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% (modelConst a)) z :=
  (((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := modelConst a)).2 contDiff_const)
    z).mdifferentiableAt (by simp)
private lemma wm_mpullback_ofWithMetric (V : Π z : F, TangentSpace 𝓘(ℝ, F) z) :
    mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.ofWithMetric (g := g)) V =
      fun y : TauCeti.WithMetric g ↦ V y.ofWithMetric := funext fun _ ↦ by
  rw [mpullback_apply, TauCeti.WithMetric.mfderiv_ofWithMetric]
  exact (ContinuousLinearMap.IsInvertible.inverse_apply_eq ⟨.refl ℝ F, rfl⟩).2 rfl
private lemma wm_mpullback_toWithMetric
    (s : Π x : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) x) :
    mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g) s =
      fun z : F ↦ s (TauCeti.WithMetric.toWithMetric g z) := funext fun _ ↦ by
  rw [mpullback_apply, TauCeti.WithMetric.mfderiv_toWithMetric]
  exact (ContinuousLinearMap.IsInvertible.inverse_apply_eq ⟨.refl ℝ F, rfl⟩).2 rfl
private lemma wm_constField_contMDiff [FiniteDimensional ℝ F] (a : F) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (T% (wmConst g a)) := by
  have hpb := ((contMDiff_vectorSpace_iff_contDiff (n := ∞)
    (V := modelConst a)).2 contDiff_const).mpullback_vectorField
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) (g := g))
      (fun _ ↦ by rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨.refl ℝ F, rfl⟩) (by simp)
  rwa [wm_mpullback_ofWithMetric] at hpb
private lemma wm_constField_mdiff [FiniteDimensional ℝ F] (a : F) (x : TauCeti.WithMetric g) :
    MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% (wmConst g a)) x :=
  (wm_constField_contMDiff g a x).mdifferentiableAt (by simp)
private lemma wm_mlieBracket_constField [FiniteDimensional ℝ F] (a b : F)
    (x : TauCeti.WithMetric g) : mlieBracket 𝓘(ℝ, F) (wmConst g a) (wmConst g b) x = 0 := by
  have hrel (v : F) : ∀ᶠ y in 𝓝 x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) y (wmConst g v y) =
      modelConst v y.ofWithMetric :=
    Filter.Eventually.of_forall fun y ↦ TauCeti.WithMetric.mfderiv_ofWithMetric_apply y v
  have h := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (TauCeti.WithMetric.contMDiff_ofWithMetric (k := 2) (g := g) x) (by simp)
    (wm_constField_mdiff g a x) (wm_constField_mdiff g b x) (model_const_mdiff a x.ofWithMetric)
    (model_const_mdiff b x.ofWithMetric) (hrel a) (hrel b)
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
  exact h.trans (mlieBracket_const_model_space a b x.ofWithMetric)

private lemma wm_differentiableAt_comp_toWithMetric [FiniteDimensional ℝ F]
    {V : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) y}
    {x : TauCeti.WithMetric g} (hV : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% V) x) :
    DifferentiableAt ℝ (fun z : F ↦ V (TauCeti.WithMetric.toWithMetric g z)) x.ofWithMetric := by
  have hinv : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g)
      x.ofWithMetric).IsInvertible := by
    rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨.refl ℝ F, rfl⟩
  have hmd := hV.mpullback_vectorField
    (TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞) x.ofWithMetric) hinv (by simp)
  rw [wm_mpullback_toWithMetric] at hmd
  exact TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hmd

private lemma wm_leviCivitaConnection_eq_fderiv_add [FiniteDimensional ℝ F]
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
  have hC_md (a : F) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% (C a)) x :=
    wm_constField_mdiff g a x
  have hof_c2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) 2 (TauCeti.WithMetric.ofWithMetric (g := g)) x :=
    TauCeti.WithMetric.contMDiff_ofWithMetric (k := 2) x
  let V₀ : Π z : F, TangentSpace 𝓘(ℝ, F) z := fun z ↦ V (TauCeti.WithMetric.toWithMetric g z)
  have hV₀_diff := wm_differentiableAt_comp_toWithMetric g hV
  have hV₀_md : MDiffAt (T% V₀) x.ofWithMetric :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hV₀_diff
  have hrelC (a : F) : ∀ᶠ z in 𝓝 x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) z (C a z) = modelConst a z.ofWithMetric :=
    Filter.Eventually.of_forall fun z ↦ TauCeti.WithMetric.mfderiv_ofWithMetric_apply z a
  have hrelV : ∀ᶠ z in 𝓝 x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) z (V z) = V₀ z.ofWithMetric :=
    Filter.Eventually.of_forall fun z ↦ TauCeti.WithMetric.mfderiv_ofWithMetric_apply z (V z)
  have hbr₁ : mlieBracket 𝓘(ℝ, F) (C u) V x = fderiv ℝ V₀ x.ofWithMetric u := by
    have h := TauCeti.mfderiv_mlieBracket_of_eventually_related hof_c2 (by simp)
      (hC_md u) hV (model_const_mdiff u x.ofWithMetric) hV₀_md (hrelC u) hrelV
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (mlieBracket_const_left_model_space u V₀ x.ofWithMetric)
  have hbr₂ (w : F) : mlieBracket 𝓘(ℝ, F) (C u) (C w) x = 0 :=
    wm_mlieBracket_constField g u w x
  have hbr₃ (w : F) : mlieBracket 𝓘(ℝ, F) V (C w) x = -fderiv ℝ V₀ x.ofWithMetric w := by
    have h := TauCeti.mfderiv_mlieBracket_of_eventually_related hof_c2 (by simp)
      hV (hC_md w) hV₀_md (model_const_mdiff w x.ofWithMetric) hrelV (hrelC w)
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (mlieBracket_const_right_model_space V₀ w x.ofWithMetric)
  have hinner_pt (y : M) (a b : TangentSpace 𝓘(ℝ, F) y) : inner ℝ a b = G y.ofWithMetric a b := by
    let a0 : F := a; let b0 : F := b
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; exact hG y.ofWithMetric a0 b0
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
    change fderiv ℝ (fun z : F ↦ G z (A z) (B z)) x.ofWithMetric d = _
    rw [TauCeti.fderiv_bilin_apply (hGx x.ofWithMetric) hA hB]
  refine ext_inner_right ℝ fun w ↦ ?_
  let w0 : F := w
  have hk := two_inner_leviCivitaConnection_eq_koszul (I := 𝓘(ℝ, F)) (M := M)
    (hC_md u) hV (hC_md w0)
  rw [TauCeti.Manifold.koszul_apply,
    show (fun y : M ↦ inner ℝ (V y) (C w0 y)) =
      fun y : M ↦ G y.ofWithMetric (V₀ y.ofWithMetric) w0 from funext fun y ↦ hinner_pt y _ _,
    show (fun y : M ↦ inner ℝ (C w0 y) (C u y)) =
      fun y : M ↦ G y.ofWithMetric w0 u from funext fun y ↦ hinner_pt y _ _,
    show (fun y : M ↦ inner ℝ (C u y) (V y)) =
      fun y : M ↦ G y.ofWithMetric u (V₀ y.ofWithMetric) from funext fun y ↦ hinner_pt y _ _,
    hfd_inner V₀ (fun _ ↦ w0) hV₀_diff (differentiableAt_const w0) u,
    hfd_inner (fun _ ↦ w0) (fun _ ↦ u) (differentiableAt_const w0) (differentiableAt_const u) (V x),
    hfd_inner (fun _ ↦ u) V₀ (differentiableAt_const u) hV₀_diff w0,
    hbr₁, hbr₂ w0, hbr₃ w0] at hk
  simp only [fderiv_const_apply, map_zero, zero_apply, add_zero, inner_zero_left, sub_zero] at hk
  have hV₀x : V₀ x.ofWithMetric = V x := by cases x; rfl
  rw [hV₀x] at hk
  let v2 : TangentSpace 𝓘(ℝ, F) x := fderiv ℝ V₀ x.ofWithMetric u
  let v3 : TangentSpace 𝓘(ℝ, F) x := -(fderiv ℝ V₀ x.ofWithMetric w0)
  let v5 : TangentSpace 𝓘(ℝ, F) x := fderiv ℝ V₀ x.ofWithMetric u + γ
  rw [hinner_pt x _ _, hinner_pt x v2 _, hinner_pt x v3 _] at hk
  rw [hinner_pt x _ w0, hinner_pt x v5 w0]
  dsimp only [C, v2, v3, v5] at hk ⊢
  have h0R' : (0 : F →L[ℝ] ℝ) (V x) = 0 := rfl
  have h0F' : (0 : F →L[ℝ] F) (V x) = 0 := rfl; have h0Ru : (0 : F →L[ℝ] ℝ) u = 0 := rfl
  rw [h0F', h0R'] at hk; simp only [map_neg, neg_apply, map_zero, h0Ru, add_zero] at hk
  rw [hcomm u (fderiv ℝ V₀ x.ofWithMetric w0)] at hk; dsimp only [M, w0] at hk
  have h_rhs : G x.ofWithMetric (fderiv ℝ V₀ x.ofWithMetric u + γ) w =
      G x.ofWithMetric (fderiv ℝ V₀ x.ofWithMetric u) w + G x.ofWithMetric γ w := by
    rw [map_add]; rfl
  rw [h_rhs]; linarith [hk, hγ w0]

end Helpers

/-! ### 1. Parameterized `(c₁, c₂)` Kenmotsu `S`-Manifold Family `GKM7` -/

section GKM7Model

/-- Seven-dimensional base Euclidean space for the §2.4 Kenmotsu `S`-manifold model. -/
abbrev GKM7Base : Type := KenmotsuS7Base

private def gkm7CoordL (i : Fin 7) : GKM7Base →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp]
private theorem gkm7CoordL_apply (i : Fin 7) (v : GKM7Base) : gkm7CoordL i v = v i := rfl

/-- Conformal factor `1 / (f₁² + f₂²) = exp(2(z₀ + z₁ + z₂)) / (c₁² + c₂²)` (§2.4). -/
@[expose] def gkm7Weight (c₁ c₂ : ℝ) (p : GKM7Base) : ℝ :=
  Real.exp (2 * (p 4 + p 5 + p 6)) / (c₁ ^ 2 + c₂ ^ 2)

theorem gkm7Weight_zero_one : gkm7Weight 0 1 = kenmotsuS7Weight :=
  funext fun p ↦ by
    change Real.exp (2 * (p 4 + p 5 + p 6)) / (0 ^ 2 + 1 ^ 2) =
      Real.exp (2 * (p 4 + p 5 + p 6))
    norm_num

private def gkm7VertBilin : GKM7Base →L[ℝ] GKM7Base →L[ℝ] ℝ :=
  (gkm7CoordL 4).smulRight (gkm7CoordL 4) + (gkm7CoordL 5).smulRight (gkm7CoordL 5) +
    (gkm7CoordL 6).smulRight (gkm7CoordL 6)

/-- Bilinear form field defining the repaired `GKM7` metric:
`g(p)(u, v) = (exp(2(z₀ + z₁ + z₂)) / (c₁² + c₂²)) ∑_{j < 4} uⱼ vⱼ + ∑_{j ≥ 4} uⱼ vⱼ`. -/
def gkm7Form (c₁ c₂ : ℝ) (p : GKM7Base) : GKM7Base →L[ℝ] GKM7Base →L[ℝ] ℝ :=
  (gkm7Weight c₁ c₂ p • gkm7CoordL 0).smulRight (gkm7CoordL 0) +
    (gkm7Weight c₁ c₂ p • gkm7CoordL 1).smulRight (gkm7CoordL 1) +
    (gkm7Weight c₁ c₂ p • gkm7CoordL 2).smulRight (gkm7CoordL 2) +
    (gkm7Weight c₁ c₂ p • gkm7CoordL 3).smulRight (gkm7CoordL 3) +
    gkm7VertBilin

/-- Evaluation formula for `gkm7Form`. -/
theorem gkm7Form_apply (c₁ c₂ : ℝ) (p u v : GKM7Base) :
    gkm7Form c₁ c₂ p u v =
      gkm7Weight c₁ c₂ p * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) +
        (u 4 * v 4 + u 5 * v 5 + u 6 * v 6) := by
  simp only [gkm7Form, gkm7VertBilin, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    gkm7CoordL_apply, smul_eq_mul]; ring

theorem gkm7Form_zero_one : gkm7Form 0 1 = kenmotsuS7Form := by
  ext p u v
  rw [gkm7Form_apply, kenmotsuS7Form_apply, gkm7Weight_zero_one]

private theorem contDiff_gkm7Weight (c₁ c₂ : ℝ) : ContDiff ℝ ω (gkm7Weight c₁ c₂) :=
  ((contDiff_const.mul (((gkm7CoordL 4).contDiff.add (gkm7CoordL 5).contDiff).add
    (gkm7CoordL 6).contDiff)).exp).div_const _

private theorem contDiff_gkm7Form (c₁ c₂ : ℝ) : ContDiff ℝ ∞ (gkm7Form c₁ c₂) := by
  have hterm (i : Fin 7) : ContDiff ℝ ∞ fun p : GKM7Base ↦
      (gkm7Weight c₁ c₂ p • gkm7CoordL i).smulRight (gkm7CoordL i) :=
    (((contDiff_gkm7Weight c₁ c₂).of_le le_top).smul
      (contDiff_const (c := gkm7CoordL i))).smulRight contDiff_const
  exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add contDiff_const

private theorem isCoercive_gkm7Form (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (p : GKM7Base) :
    IsCoercive (gkm7Form c₁ c₂ p) := by
  have hwpos : 0 < gkm7Weight c₁ c₂ p :=
    div_pos (Real.exp_pos _) (lt_of_le_of_ne (by positivity) hc.symm)
  refine ⟨min (gkm7Weight c₁ c₂ p) 1, lt_min hwpos one_pos, fun v ↦ ?_⟩
  have hnorm : ‖v‖ * ‖v‖ = (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3) +
      (v 4 * v 4 + v 5 * v 5 + v 6 * v 6) := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc,
      Fin.isValue]; ring
  rw [mul_assoc, hnorm, gkm7Form_apply]
  have h1 : min (gkm7Weight c₁ c₂ p) 1 ≤ gkm7Weight c₁ c₂ p := min_le_left _ _
  have h2 : min (gkm7Weight c₁ c₂ p) 1 ≤ 1 := min_le_right _ _
  have hsH : 0 ≤ v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hsV : 0 ≤ v 4 * v 4 + v 5 * v 5 + v 6 * v 6 := by
    nlinarith [sq_nonneg (v 4), sq_nonneg (v 5), sq_nonneg (v 6)]
  nlinarith

/-- Smooth Riemannian metric `gkm7Form c₁ c₂` on `ℝ⁷`. -/
def gkm7Metric (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    ContMDiffRiemannianMetric 𝓘(ℝ, GKM7Base) ∞ GKM7Base
      (fun x : GKM7Base ↦ TangentSpace 𝓘(ℝ, GKM7Base) x) :=
  TauCeti.coerciveRiemannianMetric (gkm7Form c₁ c₂) (contDiff_gkm7Form c₁ c₂)
    (fun p u v ↦ by rw [gkm7Form_apply, gkm7Form_apply]; ring) (isCoercive_gkm7Form c₁ c₂ hc)

/-- Inner product of `gkm7Metric` on `GKM7Base` evaluates to `gkm7Form`. -/
theorem gkm7Metric_inner (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (z : GKM7Base)
    (u v : TangentSpace 𝓘(ℝ, GKM7Base) z) :
    (gkm7Metric c₁ c₂ hc).inner z u v =
      gkm7Form c₁ c₂ z (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) z u)
        (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) z v) :=
  TauCeti.coerciveRiemannianMetric_inner _ _ _ _ z u v

/-- Seven-dimensional §2.4 manifold `(ℝ⁷, gkm7Metric c₁ c₂ hc)`. -/
abbrev GKM7 (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) : Type :=
  TauCeti.WithMetric (gkm7Metric c₁ c₂ hc)

/-- Riemannian inner product on `GKM7` in terms of `gkm7Form`. -/
theorem gkm7_inner_eq {c₁ c₂ : ℝ} {hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0} (x : GKM7 c₁ c₂ hc)
    (u v : TangentSpace 𝓘(ℝ, GKM7Base) x) :
    inner ℝ u v = gkm7Form c₁ c₂ x.ofWithMetric
      (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x u)
      (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x v) := by
  rw [TauCeti.WithMetric.inner_def (g := gkm7Metric c₁ c₂ hc),
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := gkm7Metric c₁ c₂ hc),
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := gkm7Metric c₁ c₂ hc)]
  exact gkm7Metric_inner c₁ c₂ hc x.ofWithMetric _ _

private def gkm7PhiCLM : GKM7Base →L[ℝ] GKM7Base :=
  ((EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.constr ℝ
    ![EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1,
      EuclideanSpace.single 3 1, -EuclideanSpace.single 2 1, 0, 0, 0]).toContinuousLinearMap

private theorem gkm7PhiCLM_apply (v : GKM7Base) (i : Fin 7) :
    gkm7PhiCLM v i =
      match i with | 0 => -v 1 | 1 => v 0 | 2 => -v 3 | 3 => v 2 | 4 | 5 | 6 => 0 := by
  have hv : v = ∑ j : Fin 7, v j • (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis j := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, gkm7PhiCLM, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.constr_basis, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, Fin.isValue]
  fin_cases i <;> simp

private def gkm7XiVec (α : Fin 3) : GKM7Base :=
  EuclideanSpace.single ⟨α.1 + 4, by omega⟩ 1

private theorem gkm7XiVec_apply (α : Fin 3) (i : Fin 7) :
    gkm7XiVec α i = if i.1 = α.1 + 4 then 1 else 0 := by
  rw [show gkm7XiVec α i = Pi.single (M := fun _ : Fin 7 ↦ ℝ) ⟨α.1 + 4, by omega⟩ 1 i
      from rfl, Pi.single_apply]
  simp only [Fin.ext_iff]

private theorem gkm7PhiCLM_xi (α : Fin 3) : gkm7PhiCLM (gkm7XiVec α) = 0 := by
  ext i; fin_cases α <;> fin_cases i <;> simp [gkm7PhiCLM_apply, gkm7XiVec_apply]

private theorem gkm7PhiCLM_sq (v : GKM7Base) :
    gkm7PhiCLM (gkm7PhiCLM v) =
      -v + ∑ α : Fin 3, gkm7CoordL ⟨α.1 + 4, by omega⟩ v • gkm7XiVec α := by
  ext i; fin_cases i <;> simp [gkm7PhiCLM_apply, Fin.sum_univ_three, gkm7XiVec_apply]

/-- Smooth `3`-framed metric `φ`-structure on `GKM7 c₁ c₂ hc`. -/
def gkm7FramedPhi (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    FramedMetricPhiStructure 3 𝓘(ℝ, GKM7Base) (GKM7 c₁ c₂ hc) where
  toFramedPhi x :=
    { φ := (gkm7PhiCLM.toLinearMap :
        TangentSpace 𝓘(ℝ, GKM7Base) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, GKM7Base) x)
      ξ := fun α ↦ (gkm7XiVec α : TangentSpace 𝓘(ℝ, GKM7Base) x)
      η := fun α ↦ ((gkm7CoordL ⟨α.1 + 4, by omega⟩).toLinearMap :
        Module.Dual ℝ (TangentSpace 𝓘(ℝ, GKM7Base) x))
      η_ξ α β := by
        change gkm7XiVec β ⟨α.1 + 4, by omega⟩ = if α = β then 1 else 0
        fin_cases α <;> fin_cases β <;> simp [gkm7XiVec_apply]
      φ_ξ := gkm7PhiCLM_xi
      φ_apply_φ := gkm7PhiCLM_sq }
  contMDiff_ξ α := wm_constField_contMDiff (gkm7Metric c₁ c₂ hc) (gkm7XiVec α)
  contMDiff_φ_apply X hX := by
    let g7 := gkm7Metric c₁ c₂ hc
    let X₀ : Π z : GKM7Base, TangentSpace 𝓘(ℝ, GKM7Base) z :=
      mpullback 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base) (TauCeti.WithMetric.toWithMetric g7) X
    have hX₀ : ContMDiff 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base).tangent ∞ (T% X₀) :=
      hX.mpullback_vectorField (TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞) (g := g7))
        (fun _ ↦ by rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨.refl ℝ _, rfl⟩) (by simp)
    let φX₀ : Π z : GKM7Base, TangentSpace 𝓘(ℝ, GKM7Base) z := fun z ↦ gkm7PhiCLM (X₀ z)
    have hφX₀ : ContMDiff 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base).tangent ∞ (T% φX₀) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := φX₀)).2
        (gkm7PhiCLM.contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX₀))
    have hpb := hφX₀.mpullback_vectorField
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) (g := g7))
      (fun _ ↦ by rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨.refl ℝ _, rfl⟩) (by simp)
    have heq : (fun y : GKM7 c₁ c₂ hc ↦ φX₀ y.ofWithMetric) = fun y ↦ gkm7PhiCLM (X y) :=
      funext fun y ↦ by cases y; simp [φX₀, X₀, wm_mpullback_toWithMetric]; rfl
    rwa [wm_mpullback_ofWithMetric, heq] at hpb
  inner_φ_φ x u v := by
    rw [gkm7_inner_eq x _ _, gkm7_inner_eq x u v]
    let u0 : GKM7Base := tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x u
    let v0 : GKM7Base := tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x v
    change gkm7Form c₁ c₂ x.ofWithMetric (gkm7PhiCLM u0) (gkm7PhiCLM v0) =
      gkm7Form c₁ c₂ x.ofWithMetric u0 v0 -
        ∑ α : Fin 3, u0 ⟨α.1 + 4, by omega⟩ * v0 ⟨α.1 + 4, by omega⟩
    have h0 : (⟨(0 : Fin 3).1 + 4, by omega⟩ : Fin 7) = 4 := rfl
    have h1 : (⟨(1 : Fin 3).1 + 4, by omega⟩ : Fin 7) = 5 := rfl
    have h2 : (⟨(2 : Fin 3).1 + 4, by omega⟩ : Fin 7) = 6 := rfl
    rw [gkm7Form_apply, gkm7Form_apply]
    simp only [gkm7PhiCLM_apply, Fin.sum_univ_three, Fin.isValue, h0, h1, h2]; ring

@[simp] theorem gkm7FramedPhi_φ_apply {c₁ c₂ : ℝ} {hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0}
    (x : GKM7 c₁ c₂ hc) (u : TangentSpace 𝓘(ℝ, GKM7Base) x) (i : Fin 7) :
    tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x ((gkm7FramedPhi c₁ c₂ hc).φ x u) i =
      match i with
      | 0 => -(tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x u 1)
      | 1 => tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x u 0
      | 2 => -(tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x u 3)
      | 3 => tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x u 2
      | 4 | 5 | 6 => 0 :=
  gkm7PhiCLM_apply u i

@[simp] theorem gkm7FramedPhi_ξ_apply {c₁ c₂ : ℝ} {hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0}
    (x : GKM7 c₁ c₂ hc) (α : Fin 3) (i : Fin 7) :
    tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x ((gkm7FramedPhi c₁ c₂ hc).ξ x α) i =
      if i.1 = α.1 + 4 then 1 else 0 :=
  gkm7XiVec_apply α i

@[simp] theorem gkm7FramedPhi_η_apply {c₁ c₂ : ℝ} {hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0}
    (x : GKM7 c₁ c₂ hc) (α : Fin 3) (u : TangentSpace 𝓘(ℝ, GKM7Base) x) :
    (gkm7FramedPhi c₁ c₂ hc).η x α u =
      tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x u ⟨α.1 + 4, by omega⟩ := by
  rw [FramedMetricPhiStructure.η_def]
  exact gkm7CoordL_apply _ _

private theorem fderiv_gkm7Form_apply (c₁ c₂ : ℝ) (p u a b : GKM7Base) :
    fderiv ℝ (gkm7Form c₁ c₂) p u a b =
      2 * (u 4 + u 5 + u 6) * gkm7Weight c₁ c₂ p *
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) := by
  have hd : DifferentiableAt ℝ (gkm7Form c₁ c₂) p :=
    (contDiff_gkm7Form c₁ c₂).differentiable (by simp) p
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hd a b u]
  let L : GKM7Base →L[ℝ] ℝ := gkm7CoordL 4 + gkm7CoordL 5 + gkm7CoordL 6
  have hsum : HasFDerivAt (fun q : GKM7Base ↦ q 4 + q 5 + q 6) L p :=
    ((gkm7CoordL 4).hasFDerivAt.add (gkm7CoordL 5).hasFDerivAt).add (gkm7CoordL 6).hasFDerivAt
  have hw : HasFDerivAt (gkm7Weight c₁ c₂) ((2 * gkm7Weight c₁ c₂ p) • L) p := by
    have heq : gkm7Weight c₁ c₂ =
        fun q ↦ Real.exp (2 * (q 4 + q 5 + q 6)) * (c₁ ^ 2 + c₂ ^ 2)⁻¹ :=
      funext fun q ↦ div_eq_mul_inv _ _
    rw [heq]
    exact ((hsum.const_mul 2).exp.mul_const (c₁ ^ 2 + c₂ ^ 2)⁻¹).congr_fderiv <| by
      ext v; simp; ring
  have hform_eq : (fun q ↦ gkm7Form c₁ c₂ q a b) =
      fun q ↦ (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) * gkm7Weight c₁ c₂ q +
        (a 4 * b 4 + a 5 * b 5 + a 6 * b 6) :=
    funext fun q ↦ by rw [gkm7Form_apply, mul_comm]
  have hf : HasFDerivAt (fun q ↦ gkm7Form c₁ c₂ q a b)
      ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) • ((2 * gkm7Weight c₁ c₂ p) • L)) p := by
    rw [hform_eq]; exact (hw.const_mul _).add_const _
  rw [hf.fderiv]; simp only [smul_apply, add_apply, gkm7CoordL_apply, smul_eq_mul, L]; ring

private def gkm7Gamma (c₁ c₂ : ℝ) (p u v : GKM7Base) : GKM7Base :=
  WithLp.toLp 2 fun i : Fin 7 ↦ match i with
    | 0 => (u 4 + u 5 + u 6) * v 0 + (v 4 + v 5 + v 6) * u 0
    | 1 => (u 4 + u 5 + u 6) * v 1 + (v 4 + v 5 + v 6) * u 1
    | 2 => (u 4 + u 5 + u 6) * v 2 + (v 4 + v 5 + v 6) * u 2
    | 3 => (u 4 + u 5 + u 6) * v 3 + (v 4 + v 5 + v 6) * u 3
    | 4 | 5 | 6 => -gkm7Weight c₁ c₂ p * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3)

private theorem gkm7_leviCivitaConnection_eq {c₁ c₂ : ℝ} {hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0}
    {V : Π y : GKM7 c₁ c₂ hc, TangentSpace 𝓘(ℝ, GKM7Base) y} {x : GKM7 c₁ c₂ hc}
    (hV : MDifferentiableAt 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base).tangent (T% V) x)
    (u : TangentSpace 𝓘(ℝ, GKM7Base) x) :
    leviCivitaConnection 𝓘(ℝ, GKM7Base) (GKM7 c₁ c₂ hc) V x u =
      fderiv ℝ (fun z : GKM7Base ↦ V (TauCeti.WithMetric.toWithMetric _ z))
        x.ofWithMetric u + gkm7Gamma c₁ c₂ x.ofWithMetric u (V x) := by
  let u0 : GKM7Base := u; let v0 : GKM7Base := V x
  refine wm_leviCivitaConnection_eq_fderiv_add (gkm7Metric c₁ c₂ hc)
    (fun z v w ↦ TauCeti.coerciveRiemannianMetric_inner _ _ _ _ z v w)
    (fun z ↦ (contDiff_gkm7Form c₁ c₂).differentiable (by simp) z)
    hV u0 (gkm7Gamma c₁ c₂ x.ofWithMetric u0 v0) fun w ↦ ?_
  change 2 * gkm7Form c₁ c₂ x.ofWithMetric (gkm7Gamma c₁ c₂ x.ofWithMetric u0 v0) w =
    fderiv ℝ (gkm7Form c₁ c₂) x.ofWithMetric u0 v0 w +
      fderiv ℝ (gkm7Form c₁ c₂) x.ofWithMetric v0 w u0 -
      fderiv ℝ (gkm7Form c₁ c₂) x.ofWithMetric w u0 v0
  rw [gkm7Form_apply, fderiv_gkm7Form_apply, fderiv_gkm7Form_apply, fderiv_gkm7Form_apply]
  simp only [gkm7Gamma]; ring

/-- Positive witness: `gkm7FramedPhi c₁ c₂ hc` is a Kenmotsu `S`-manifold for all
`c₁² + c₂² ≠ 0`. -/
theorem isKenmotsuSManifold_gkm7FramedPhi (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    (gkm7FramedPhi c₁ c₂ hc).IsKenmotsuSManifold := by
  refine ⟨fun Y x u hY ↦ ?_, fun α x u ↦ ?_⟩
  · have hY₀ := wm_differentiableAt_comp_toWithMetric (gkm7Metric c₁ c₂ hc) hY
    have hφY_md : MDifferentiableAt 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base).tangent
        (T% fun y ↦ (gkm7FramedPhi c₁ c₂ hc).φ y (Y y)) x := by
      let _ : T2Space (GKM7 c₁ c₂ hc) :=
        (TauCeti.WithMetric.homeomorph (gkm7Metric c₁ c₂ hc)).symm.t2Space
      exact (gkm7FramedPhi c₁ c₂ hc).mdifferentiableAt_φ_apply hY
    let u0 : GKM7Base := u; let y0 : GKM7Base := Y x
    have hfd : fderiv ℝ (fun z : GKM7Base ↦
          gkm7PhiCLM (Y (TauCeti.WithMetric.toWithMetric _ z))) x.ofWithMetric u0 =
        gkm7PhiCLM (fderiv ℝ (fun z : GKM7Base ↦
          Y (TauCeti.WithMetric.toWithMetric _ z)) x.ofWithMetric u0) :=
      DFunLike.congr_fun
        ((gkm7PhiCLM.hasFDerivAt.comp x.ofWithMetric hY₀.hasFDerivAt).fderiv) u0
    have hinner : inner ℝ ((gkm7FramedPhi c₁ c₂ hc).φ x u) (Y x) =
        gkm7Weight c₁ c₂ x.ofWithMetric *
          ((-u0 1) * y0 0 + u0 0 * y0 1 + (-u0 3) * y0 2 + u0 2 * y0 3) := by
      rw [gkm7_inner_eq x ((gkm7FramedPhi c₁ c₂ hc).φ x u) (Y x),
        FramedMetricPhiStructure.φ_def]
      dsimp only [gkm7FramedPhi]
      change gkm7Form c₁ c₂ x.ofWithMetric (gkm7PhiCLM u0) y0 = _
      rw [gkm7Form_apply]; simp [gkm7PhiCLM_apply]
    rw [FramedMetricPhiStructure.covDerivPhi_def, gkm7_leviCivitaConnection_eq hφY_md u,
      gkm7_leviCivitaConnection_eq hY u, hinner]
    simp_rw [FramedMetricPhiStructure.φ_def, FramedMetricPhiStructure.ξ_def,
      FramedMetricPhiStructure.η_def]
    dsimp only [gkm7FramedPhi]
    change fderiv ℝ (fun z : GKM7Base ↦
          gkm7PhiCLM (Y (TauCeti.WithMetric.toWithMetric _ z))) x.ofWithMetric u0 +
        gkm7Gamma c₁ c₂ x.ofWithMetric u0 (gkm7PhiCLM y0) -
      gkm7PhiCLM (fderiv ℝ (fun z : GKM7Base ↦
          Y (TauCeti.WithMetric.toWithMetric _ z)) x.ofWithMetric u0 +
        gkm7Gamma c₁ c₂ x.ofWithMetric u0 y0) =
      ∑ α : Fin 3, ((gkm7Weight c₁ c₂ x.ofWithMetric *
        ((-u0 1) * y0 0 + u0 0 * y0 1 + (-u0 3) * y0 2 + u0 2 * y0 3)) • gkm7XiVec α -
        (y0 ⟨α.1 + 4, by omega⟩) • gkm7PhiCLM u0)
    rw [hfd, map_add, add_sub_add_left_eq_sub]; ext i
    fin_cases i <;>
      simp [gkm7Gamma, gkm7PhiCLM_apply, gkm7XiVec_apply, Fin.sum_univ_three] <;> ring
  · let u0 : GKM7Base := u
    rw [gkm7_leviCivitaConnection_eq ((gkm7FramedPhi c₁ c₂ hc).mdifferentiableAt_ξ α x) u]
    have hconst : fderiv ℝ (fun _ : GKM7Base ↦ gkm7XiVec α) x.ofWithMetric u0 = 0 := by
      rw [fderiv_const_apply]; rfl
    simp_rw [FramedMetricPhiStructure.φ_def, FramedMetricPhiStructure.ξ_def]
    dsimp only [gkm7FramedPhi]
    change fderiv ℝ (fun _ : GKM7Base ↦ gkm7XiVec α) x.ofWithMetric u0 +
        gkm7Gamma c₁ c₂ x.ofWithMetric u0 (gkm7XiVec α) =
      -gkm7PhiCLM (gkm7PhiCLM u0)
    rw [hconst, zero_add]; ext i
    fin_cases α <;> fin_cases i <;> simp [gkm7Gamma, gkm7XiVec_apply, gkm7PhiCLM_apply]

/-- Canonical unit-parameter `(c₁ = 0, c₂ = 1)` Kenmotsu `S`-manifold witness on `GKM7`. -/
theorem isKenmotsuSManifold_gkm7FramedPhi_zero_one :
    (gkm7FramedPhi 0 1 (by norm_num)).IsKenmotsuSManifold :=
  isKenmotsuSManifold_gkm7FramedPhi 0 1 (by norm_num)

/-- Non-degeneracy of `gkm7FramedPhi c₁ c₂ hc`: `φ ≠ 0`. -/
theorem exists_φ_ne_zero_gkm7FramedPhi (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    ∃ (p : GKM7 c₁ c₂ hc) (u : TangentSpace 𝓘(ℝ, GKM7Base) p),
      (gkm7FramedPhi c₁ c₂ hc).φ p u ≠ 0 := by
  refine ⟨TauCeti.WithMetric.toWithMetric (gkm7Metric c₁ c₂ hc) 0,
    (EuclideanSpace.single 0 1 : GKM7Base), fun h0 ↦ ?_⟩
  have h1 : (gkm7PhiCLM (EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) 1 = 0 := by
    have hc' := congrArg (fun v : GKM7Base ↦ v 1) (h0 : gkm7PhiCLM _ = 0)
    change _ = (0 : GKM7Base) 1 at hc'
    rwa [show (0 : GKM7Base) 1 = 0 from rfl] at hc'
  simp [gkm7PhiCLM_apply] at h1

/-- Negative witness: `gkm7FramedPhi c₁ c₂ hc` is not an `S`-manifold. -/
theorem not_isSManifold_gkm7FramedPhi (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    ¬ (gkm7FramedPhi c₁ c₂ hc).IsSManifold := fun hS ↦
  (hS.not_isKenmotsuSManifold (by norm_num) (exists_φ_ne_zero_gkm7FramedPhi c₁ c₂ hc))
    (isKenmotsuSManifold_gkm7FramedPhi c₁ c₂ hc)

/-- Negative witness: `gkm7FramedPhi c₁ c₂ hc` does not satisfy unrepaired `(1.26)`. -/
theorem not_unrepaired_kenmotsu_gkm7FramedPhi (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    ¬ (∀ ⦃Y : Π x : GKM7 c₁ c₂ hc, TangentSpace 𝓘(ℝ, GKM7Base) x⦄
        (x : GKM7 c₁ c₂ hc) (u : TangentSpace 𝓘(ℝ, GKM7Base) x),
        MDifferentiableAt 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base).tangent (T% Y) x →
          (gkm7FramedPhi c₁ c₂ hc).covDerivPhi Y x u =
            ∑ α : Fin 3, (inner ℝ ((gkm7FramedPhi c₁ c₂ hc).φ x u) (Y x) •
                (gkm7FramedPhi c₁ c₂ hc).ξ x α -
              (gkm7FramedPhi c₁ c₂ hc).η x α (Y x) •
                (gkm7FramedPhi c₁ c₂ hc).φ x ((gkm7FramedPhi c₁ c₂ hc).φ x u))) :=
  not_unrepaired_kenmotsu_of_exists_phi_ne_zero (by norm_num)
    (exists_φ_ne_zero_gkm7FramedPhi c₁ c₂ hc)
    (isKenmotsuSManifold_gkm7FramedPhi c₁ c₂ hc).cov_ξ_eq

end GKM7Model

/-! ### 2. Section 2.4 Example Frame and Discrepancies on `GKM7` -/

section ExampleAudit
private lemma gkm7Weight_eq (c₁ c₂ : ℝ) (p : GKM7Base) :
    gkm7Weight c₁ c₂ p = Real.exp (2 * (p 4 + p 5 + p 6)) / (c₁ ^ 2 + c₂ ^ 2) := rfl

/-- First coefficient `f₁(z₁, z₂, z₃) = e^{-(z₁+z₂+z₃)} (c₂ cos t - c₁ sin t)` (§2.4, `L691`). -/
@[expose] def gkm7F1 (c₁ c₂ : ℝ) (p : GKM7Base) : ℝ :=
  let t := p 4 + p 5 + p 6
  c₂ * Real.exp (-t) * Real.cos t - c₁ * Real.exp (-t) * Real.sin t

/-- Second coefficient `f₂(z₁, z₂, z₃) = e^{-(z₁+z₂+z₃)} (c₁ cos t + c₂ sin t)` (§2.4, `L692`). -/
@[expose] def gkm7F2 (c₁ c₂ : ℝ) (p : GKM7Base) : ℝ :=
  let t := p 4 + p 5 + p 6
  c₁ * Real.exp (-t) * Real.cos t + c₂ * Real.exp (-t) * Real.sin t

private lemma gkm7Weight_mul_f_sq (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (p : GKM7Base) :
    gkm7Weight c₁ c₂ p * (gkm7F1 c₁ c₂ p ^ 2 + gkm7F2 c₁ c₂ p ^ 2) = 1 := by
  let t := p 4 + p 5 + p 6
  have hsq : gkm7F1 c₁ c₂ p ^ 2 + gkm7F2 c₁ c₂ p ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * (Real.exp (-t) * Real.exp (-t)) := by
    dsimp [gkm7F1, gkm7F2]
    linear_combination (c₁ ^ 2 + c₂ ^ 2) * Real.exp (-t) * Real.exp (-t) *
      Real.cos_sq_add_sin_sq t
  rw [gkm7Weight_eq, hsq, show Real.exp (2 * t) / (c₁ ^ 2 + c₂ ^ 2) *
      ((c₁ ^ 2 + c₂ ^ 2) * (Real.exp (-t) * Real.exp (-t))) =
      Real.exp (2 * t + (-t + -t)) * ((c₁ ^ 2 + c₂ ^ 2) / (c₁ ^ 2 + c₂ ^ 2)) by
      rw [Real.exp_add, Real.exp_add]; ring,
    show 2 * t + (-t + -t) = 0 by ring, Real.exp_zero, div_self hc, mul_one]
private def gkm7FrameVec (c₁ c₂ : ℝ) (p : GKM7Base) (i : Fin 7) : GKM7Base :=
  match i with
  | 0 => WithLp.toLp 2 ![gkm7F1 c₁ c₂ p, gkm7F2 c₁ c₂ p, 0, 0, 0, 0, 0]
  | 1 => WithLp.toLp 2 ![-gkm7F2 c₁ c₂ p, gkm7F1 c₁ c₂ p, 0, 0, 0, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 0, gkm7F1 c₁ c₂ p, gkm7F2 c₁ c₂ p, 0, 0, 0]
  | 3 => WithLp.toLp 2 ![0, 0, -gkm7F2 c₁ c₂ p, gkm7F1 c₁ c₂ p, 0, 0, 0]
  | 4 => EuclideanSpace.single 4 1
  | 5 => EuclideanSpace.single 5 1
  | 6 => EuclideanSpace.single 6 1

/-- Repaired orthonormal frame `e₁..e₇` (`0..6`) on `GKM7 c₁ c₂ hc` (`∂/∂x₂` fixed to `∂/∂x₁`). -/
def gkm7Frame (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (x : GKM7 c₁ c₂ hc)
    (i : Fin 7) : TangentSpace 𝓘(ℝ, GKM7Base) x :=
  (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x).symm (gkm7FrameVec c₁ c₂ x.ofWithMetric i)

/-- Literal printed vector `e₂ = -f₂ ∂/∂x₂ + f₁ ∂/∂y₁` from §2.4 (`L685`). -/
@[expose] def gkm7E2Lit (c₁ c₂ : ℝ) (p : GKM7Base) : GKM7Base :=
  WithLp.toLp 2 ![0, gkm7F1 c₁ c₂ p, -gkm7F2 c₁ c₂ p, 0, 0, 0, 0]

/-- Literal printed bilinear form `(1 / (f₁² + f₂²)) (∑_{j<4} uⱼ vⱼ + 3 u₄ v₄) + u₅ v₅ + u₆ v₆`
coming from `\sum_{i=1}^s (dx_i² + dy_i² + dz_1²)` with `s = 3` (`L693`). -/
@[expose] def gkm7FormLit (c₁ c₂ : ℝ) (p u v : GKM7Base) : ℝ :=
  (1 / (gkm7F1 c₁ c₂ p ^ 2 + gkm7F2 c₁ c₂ p ^ 2)) *
    (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + 3 * (u 4 * v 4)) +
    (u 5 * v 5 + u 6 * v 6)

/-- The repaired frame `gkm7Frame c₁ c₂ hc x` is orthonormal on `GKM7 c₁ c₂ hc`. -/
theorem orthonormal_gkm7Frame (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (x : GKM7 c₁ c₂ hc) :
    Orthonormal ℝ (gkm7Frame c₁ c₂ hc x) := by
  rw [orthonormal_iff_ite]; intro i j
  have hw := gkm7Weight_mul_f_sq c₁ c₂ hc x.ofWithMetric
  have hw1 : gkm7Weight c₁ c₂ x.ofWithMetric *
      (gkm7F1 c₁ c₂ x.ofWithMetric * gkm7F1 c₁ c₂ x.ofWithMetric +
        gkm7F2 c₁ c₂ x.ofWithMetric * gkm7F2 c₁ c₂ x.ofWithMetric) = 1 := by
    simpa [sq] using hw
  have hw2 := hw1
  rw [add_comm (gkm7F1 c₁ c₂ x.ofWithMetric * gkm7F1 c₁ c₂ x.ofWithMetric)] at hw2
  have h01 (a b : ℝ) : -(a * b) + b * a = 0 := by ring
  rw [gkm7_inner_eq, gkm7Form_apply]
  simp only [gkm7Frame, ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [gkm7FrameVec, h01, hw1, hw2]

/-- Action of `φ` on the repaired orthonormal frame `gkm7Frame` (`L695`). -/
theorem gkm7Frame_phi (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (x : GKM7 c₁ c₂ hc) :
    ((gkm7FramedPhi c₁ c₂ hc).φ x (gkm7Frame c₁ c₂ hc x 0) = gkm7Frame c₁ c₂ hc x 1) ∧
      ((gkm7FramedPhi c₁ c₂ hc).φ x (gkm7Frame c₁ c₂ hc x 1) = -gkm7Frame c₁ c₂ hc x 0) ∧
      ((gkm7FramedPhi c₁ c₂ hc).φ x (gkm7Frame c₁ c₂ hc x 2) = gkm7Frame c₁ c₂ hc x 3) ∧
      ((gkm7FramedPhi c₁ c₂ hc).φ x (gkm7Frame c₁ c₂ hc x 3) = -gkm7Frame c₁ c₂ hc x 2) ∧
      ((gkm7FramedPhi c₁ c₂ hc).φ x (gkm7Frame c₁ c₂ hc x 4) = 0) ∧
      ((gkm7FramedPhi c₁ c₂ hc).φ x (gkm7Frame c₁ c₂ hc x 5) = 0) ∧
      ((gkm7FramedPhi c₁ c₂ hc).φ x (gkm7Frame c₁ c₂ hc x 6) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x).injective; ext k; rw [gkm7FramedPhi_φ_apply]
     simp only [gkm7Frame, map_neg, map_zero, ContinuousLinearEquiv.apply_symm_apply,
       PiLp.neg_apply, PiLp.zero_apply]; fin_cases k <;> simp [gkm7FrameVec])

/-- Identification of `e₅..e₇` (`gkm7Frame x (4 + α)`) with `ξ α` and `η α u = ⟪u, e_{4+α}⟫`. -/
theorem gkm7Frame_xi_eta (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (x : GKM7 c₁ c₂ hc) :
    (∀ α : Fin 3, gkm7Frame c₁ c₂ hc x ⟨α.1 + 4, by omega⟩ = (gkm7FramedPhi c₁ c₂ hc).ξ x α) ∧
      (∀ (α : Fin 3) (u : TangentSpace 𝓘(ℝ, GKM7Base) x),
        (gkm7FramedPhi c₁ c₂ hc).η x α u =
          inner ℝ u (gkm7Frame c₁ c₂ hc x ⟨α.1 + 4, by omega⟩)) := by
  have hξ (α : Fin 3) :
      gkm7Frame c₁ c₂ hc x ⟨α.1 + 4, by omega⟩ = (gkm7FramedPhi c₁ c₂ hc).ξ x α := by
    apply (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) x).injective; ext i
    rw [gkm7FramedPhi_ξ_apply]; simp only [gkm7Frame, ContinuousLinearEquiv.apply_symm_apply]
    fin_cases α <;> fin_cases i <;> simp [gkm7FrameVec]
  exact ⟨hξ, fun α u ↦ by rw [hξ α, (gkm7FramedPhi c₁ c₂ hc).inner_ξ_right x u α]⟩

/-- **Audit of §2.4 Example (`L681–L696`)**:
1. Literal `e₂ = -f₂ ∂/∂x₂ + f₁ ∂/∂y₁` fails orthogonality to `e₃` at `c₁ = 1, c₂ = 1, p = 0`.
2. Literal metric coefficient `3 / (f₁² + f₂²)` on `dz₁²` equals `3 ≠ 1` at
   `c₁ = 0, c₂ = 1, p = 0`.
3. Every `gkm7FramedPhi c₁ c₂ hc` is neither an `S`-manifold nor satisfies unrepaired `(1.26)`. -/
theorem gkm_example_discrepancies :
    (let p₀ := TauCeti.WithMetric.toWithMetric (gkm7Metric 1 1 (by norm_num)) (0 : GKM7Base);
      gkm7Form 1 1 0 (gkm7E2Lit 1 1 0)
        (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) p₀ (gkm7Frame 1 1 (by norm_num) p₀ 2)) ≠ 0) ∧
      gkm7FormLit 0 1 0 (EuclideanSpace.single 4 1) (EuclideanSpace.single 4 1) ≠ 1 ∧
      (∀ (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0), ¬ (gkm7FramedPhi c₁ c₂ hc).IsSManifold) ∧
      (∀ (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0),
        ¬ (∀ ⦃Y : Π x : GKM7 c₁ c₂ hc, TangentSpace 𝓘(ℝ, GKM7Base) x⦄
            (x : GKM7 c₁ c₂ hc) (u : TangentSpace 𝓘(ℝ, GKM7Base) x),
            MDifferentiableAt 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base).tangent (T% Y) x →
              (gkm7FramedPhi c₁ c₂ hc).covDerivPhi Y x u =
                ∑ α : Fin 3, (inner ℝ ((gkm7FramedPhi c₁ c₂ hc).φ x u) (Y x) •
                    (gkm7FramedPhi c₁ c₂ hc).ξ x α -
                  (gkm7FramedPhi c₁ c₂ hc).η x α (Y x) •
                    (gkm7FramedPhi c₁ c₂ hc).φ x ((gkm7FramedPhi c₁ c₂ hc).φ x u)))) := by
  refine ⟨?_, ?_, not_isSManifold_gkm7FramedPhi, not_unrepaired_kenmotsu_gkm7FramedPhi⟩
  · intro p₀ h0; simp [p₀, gkm7Form_apply, gkm7Weight_eq, gkm7E2Lit, gkm7Frame,
      gkm7FrameVec, gkm7F1, gkm7F2] at h0
  · simp [gkm7FormLit, gkm7F1, gkm7F2]

end ExampleAudit

/-! ### 3. Proper 6D Hypersurface `GKM6` (`x₃ = 0`) and Its Two CR-Submanifolds -/

section GKM6Hypersurface

/-- Six-dimensional base Euclidean space `(x₀, x₁, x₂, z₀, z₁, z₂)` for the `x₃ = 0`
hypersurface of `GKM7 0 1 _`. -/
abbrev GKM6Base : Type := EuclideanSpace ℝ (Fin 6)

/-- Linear inclusion `ℝ⁶ →L[ℝ] ℝ⁷` inserting `0` at coordinate `3`. -/
def gkm6EmbedCLM : GKM6Base →L[ℝ] GKM7Base :=
  ({ toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, v 2, 0, v 3, v 4, v 5]
     map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
     map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } :
    GKM6Base →ₗ[ℝ] GKM7Base).toContinuousLinearMap

private theorem gkm6EmbedCLM_apply (v : GKM6Base) (i : Fin 7) :
    gkm6EmbedCLM v i = match i with
      | 0 => v 0 | 1 => v 1 | 2 => v 2 | 3 => 0 | 4 => v 3 | 5 => v 4 | 6 => v 5 := by
  fin_cases i <;> rfl
private theorem gkm6EmbedCLM_injective : Function.Injective gkm6EmbedCLM := fun _ _ huv ↦ by
  ext i; have h := congrArg (fun w : GKM7Base ↦ w (match i with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 6)) huv
  fin_cases i <;> simpa [gkm6EmbedCLM_apply] using h
private theorem gkm6EmbedCLM_mfderiv (x : GKM6Base) (u : TangentSpace 𝓘(ℝ, GKM6Base) x) :
    tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6EmbedCLM x)
        (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6EmbedCLM x u) =
      gkm6EmbedCLM (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u) := by
  rw [mfderiv_eq_fderiv, gkm6EmbedCLM.hasFDerivAt.fderiv]; rfl
private theorem gkm6EmbedCLM_mfderiv_injective (x : GKM6Base) :
    Function.Injective (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6EmbedCLM x) :=
  fun _ _ huv ↦ (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).injective <| gkm6EmbedCLM_injective
    (by rw [← gkm6EmbedCLM_mfderiv, ← gkm6EmbedCLM_mfderiv, huv])

/-- Pullback Riemannian metric on `ℝ⁶` from `gkm7Metric 0 1 _` along `gkm6EmbedCLM`. -/
def gkm6Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, GKM6Base) ∞ GKM6Base
      (fun x : GKM6Base ↦ TangentSpace 𝓘(ℝ, GKM6Base) x) :=
  (gkm7Metric 0 1 (by norm_num)).pullback gkm6EmbedCLM gkm6EmbedCLM.contDiff.contMDiff
    gkm6EmbedCLM_mfderiv_injective

/-- Six-dimensional totally geodesic hypersurface `(ℝ⁶, gkm6Metric)`. -/
abbrev GKM6 : Type := TauCeti.WithMetric gkm6Metric

/-- Smooth isometric embedding `gkm6Embed : GKM6 → GKM7 0 1 _` (`x₃ = 0`). -/
def gkm6Embed : GKM6 → GKM7 0 1 (by norm_num) := fun x ↦
  TauCeti.WithMetric.toWithMetric (gkm7Metric 0 1 (by norm_num)) (gkm6EmbedCLM x.ofWithMetric)

private theorem gkm6Embed_mfderiv (x : GKM6) (u : TangentSpace 𝓘(ℝ, GKM6Base) x) :
    tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x)
        (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x u) =
      gkm6EmbedCLM (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u) := by
  rw [show gkm6Embed = TauCeti.WithMetric.toWithMetric (gkm7Metric 0 1 (by norm_num)) ∘
      (gkm6EmbedCLM ∘ TauCeti.WithMetric.ofWithMetric (g := gkm6Metric)) from rfl,
    ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := gkm7Metric 0 1 (by norm_num))
      (gkm6EmbedCLM x.ofWithMetric)).comp x ((gkm6EmbedCLM.hasFDerivAt
      (x := x.ofWithMetric)).hasMFDerivAt.comp x
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := gkm6Metric) x))).mfderiv]; rfl

private theorem gkm6_inner_eq (x : GKM6) (u v : TangentSpace 𝓘(ℝ, GKM6Base) x) :
    inner ℝ u v = gkm7Form 0 1 (gkm6EmbedCLM x.ofWithMetric)
      (gkm6EmbedCLM (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u))
      (gkm6EmbedCLM (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x v)) := by
  let u₀ : TangentSpace 𝓘(ℝ, GKM6Base) x.ofWithMetric := tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u
  let v₀ : TangentSpace 𝓘(ℝ, GKM6Base) x.ofWithMetric := tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x v
  rw [TauCeti.WithMetric.inner_def (g := gkm6Metric),
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := gkm6Metric),
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := gkm6Metric)]
  have hp := ContMDiffRiemannianMetric.pullback_inner (gkm7Metric 0 1 (by norm_num)) gkm6EmbedCLM
    gkm6EmbedCLM.contDiff.contMDiff gkm6EmbedCLM_mfderiv_injective x.ofWithMetric u₀ v₀
  rwa [gkm7Metric_inner, gkm6EmbedCLM_mfderiv, gkm6EmbedCLM_mfderiv] at hp

/-- `gkm6Embed` is a smooth Riemannian isometric immersion `GKM6 → GKM7 0 1 _`. -/
theorem gkm6Embed_isIsometricImmersion :
    TauCeti.IsIsometricImmersion 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) ∞ gkm6Embed := by
  rw [TauCeti.isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  exact ⟨(TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞)
      (g := gkm7Metric 0 1 (by norm_num))).comp (gkm6EmbedCLM.contDiff.contMDiff.comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) (g := gkm6Metric))),
    fun x u v ↦ by rw [gkm7_inner_eq, gkm6Embed_mfderiv, gkm6Embed_mfderiv, gkm6_inner_eq]; rfl⟩

private lemma gkm7_inner_cov_const_e3 (a b : GKM6Base) (z : GKM7 0 1 (by norm_num)) :
    inner ℝ (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, GKM7Base) (GKM7 0 1 (by norm_num))
        (wmConst (gkm7Metric 0 1 (by norm_num)) (gkm6EmbedCLM b)) z
        (gkm6EmbedCLM a : TangentSpace 𝓘(ℝ, GKM7Base) z))
      (EuclideanSpace.single 3 1 : TangentSpace 𝓘(ℝ, GKM7Base) z) = 0 := by
  let g7 := gkm7Metric 0 1 (by norm_num)
  let e₃ : GKM7Base := EuclideanSpace.single 3 1
  have hk := two_inner_leviCivitaConnection_eq_koszul (I := 𝓘(ℝ, GKM7Base)) (M := GKM7 0 1 _)
    (wm_constField_mdiff g7 (gkm6EmbedCLM a) z) (wm_constField_mdiff g7 (gkm6EmbedCLM b) z)
    (wm_constField_mdiff g7 e₃ z)
  rw [TauCeti.Manifold.koszul_apply] at hk
  have horth (c : GKM6Base) : (fun y : GKM7 0 1 (by norm_num) ↦
      inner ℝ (wmConst g7 (gkm6EmbedCLM c) y) (wmConst g7 e₃ y)) = 0 := funext fun y ↦ by
    rw [Pi.zero_apply, gkm7_inner_eq, gkm7Form_apply]
    simp [wmConst, show tangentSpaceCastModel 𝓘(ℝ, GKM7Base) y (gkm6EmbedCLM c) = gkm6EmbedCLM c
      from rfl, show tangentSpaceCastModel 𝓘(ℝ, GKM7Base) y e₃ = e₃ from rfl,
      e₃, gkm6EmbedCLM_apply]
  have hmvf : mvfderiv 𝓘(ℝ, GKM7Base) (fun y : GKM7 0 1 (by norm_num) ↦
      inner ℝ (wmConst g7 (gkm6EmbedCLM a) y) (wmConst g7 (gkm6EmbedCLM b) y)) z
      (wmConst g7 e₃ z) = 0 := by
    let L : GKM7Base →L[ℝ] ℝ :=
      EuclideanSpace.proj 4 + EuclideanSpace.proj 5 + EuclideanSpace.proj 6
    have hsum : HasFDerivAt (fun q : GKM7Base ↦ q 4 + q 5 + q 6) L z.ofWithMetric :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) 4).hasFDerivAt.add
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) 5).hasFDerivAt).add
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) 6).hasFDerivAt
    let c₁ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2; let c₂ := a 3 * b 3 + a 4 * b 4 + a 5 * b 5
    have hfn : (fun q : GKM7Base ↦ gkm7Form 0 1 q (gkm6EmbedCLM a) (gkm6EmbedCLM b)) =
        fun q ↦ Real.exp (2 * (q 4 + q 5 + q 6)) * c₁ + c₂ := funext fun q ↦ by
      simp only [gkm7Form_apply, gkm7Weight_eq, c₁, c₂, gkm6EmbedCLM_apply]; ring
    have hfd := (((hsum.const_mul 2).exp).mul_const c₁).add_const c₂
    rw [show (fun y : GKM7 0 1 (by norm_num) ↦
        inner ℝ (wmConst g7 (gkm6EmbedCLM a) y) (wmConst g7 (gkm6EmbedCLM b) y)) =
        (fun p ↦ gkm7Form 0 1 p (gkm6EmbedCLM a) (gkm6EmbedCLM b)) ∘
          TauCeti.WithMetric.ofWithMetric from funext fun y ↦ by rw [gkm7_inner_eq]; rfl,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply (g := g7),
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply, mvfderiv_eq_fderiv, hfn, hfd.fderiv]
    change (c₁ • Real.exp (2 * (z.ofWithMetric 4 + z.ofWithMetric 5 + z.ofWithMetric 6)) •
      (2 : ℝ) • L) e₃ = 0
    simp [L, e₃]
  simp only [horth b, show (fun y : GKM7 0 1 (by norm_num) ↦ inner ℝ (wmConst g7 e₃ y)
      (wmConst g7 (gkm6EmbedCLM a) y)) = 0 from funext fun y ↦ (real_inner_comm _ _).trans
      (congrFun (horth a) y), mvfderiv_zero, zero_apply, hmvf, wm_mlieBracket_constField,
    inner_zero_left] at hk
  dsimp only [g7, e₃, wmConst] at hk; linarith

/-- `gkm6Embed` is **totally geodesic** (`h = 0`) in `GKM7 0 1 _`. -/
theorem gkm6Embed_isTotallyGeodesic :
    IsTotallyGeodesic (isPseudoRiemannianImmersion_ofRiemannianBundle
      gkm6Embed_isIsometricImmersion) := by
  let himm := isPseudoRiemannianImmersion_ofRiemannianBundle gkm6Embed_isIsometricImmersion
  let gN :=
    ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, GKM7Base) (GKM7 0 1 (by norm_num))
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, GKM6Base) GKM6
  intro x u v
  let u₀ := tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u
  let v₀ := tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x v
  let V_N := wmConst (gkm7Metric 0 1 (by norm_num)) (gkm6EmbedCLM v₀)
  let E₃ : TangentSpace 𝓘(ℝ, GKM7Base) (gkm6Embed x) := EuclideanSpace.single 3 1
  have hE₃ : tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x) E₃ =
      (EuclideanSpace.single 3 1 : GKM7Base) := rfl
  let W_N := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, GKM7Base) (GKM7 0 1 (by norm_num))
    V_N (gkm6Embed x) (gkm6EmbedCLM u₀)
  have hs := sff_eq_normalProj_of_section himm (wm_constField_mdiff gkm6Metric v₀ x) u
  have hcongr : (fun y ↦ mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed y
      (wmConst gkm6Metric v₀ y)) = fun y ↦ V_N (gkm6Embed y) := funext fun y ↦
    (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed y)).injective (gkm6Embed_mfderiv y _)
  have hUeq : mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x u =
      (gkm6EmbedCLM u₀ : TangentSpace 𝓘(ℝ, GKM7Base) (gkm6Embed x)) :=
    (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x)).injective (gkm6Embed_mfderiv x u)
  rw [show wmConst gkm6Metric v₀ x = v from rfl, hcongr,
    ambientCov_comp_apply himm (wm_constField_mdiff _ (gkm6EmbedCLM v₀) (gkm6Embed x)) u,
    leviCivitaConnection_ofRiemannianBundle_eq
      (wm_constField_mdiff _ (gkm6EmbedCLM v₀) (gkm6Embed x)), hUeq] at hs
  have hinner_e3 : inner ℝ (sff gM gN gkm6Embed himm x u v) E₃ = 0 := by
    have htan : inner ℝ (tangentProj gM gN gkm6Embed x W_N) E₃ = 0 := by
      rw [tangentProj_def, ContinuousLinearMap.comp_apply, gkm7_inner_eq, gkm6Embed_mfderiv,
        gkm7Form_apply, hE₃]; simp [gkm6EmbedCLM_apply]
    have hin := congrArg (fun t ↦ inner ℝ t E₃)
      (tangentProj_add_normalProj (g_M := gM) (g_N := gN) (f := gkm6Embed) x W_N)
    rw [inner_add_left, htan, zero_add, ← hs] at hin
    exact hin.trans (gkm7_inner_cov_const_e3 u₀ v₀ (gkm6Embed x))
  let svec := tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x) (sff gM gN gkm6Embed himm x u v)
  have hw : 0 < gkm7Weight 0 1 (gkm6Embed x).ofWithMetric := by
    rw [gkm7Weight_eq]; norm_num; exact Real.exp_pos _
  have hzero (i : Fin 6) : gkm7Form 0 1 (gkm6Embed x).ofWithMetric
      (gkm6EmbedCLM (EuclideanSpace.single i 1)) svec = 0 := by
    have h := apply_mfderiv_sff_eq_zero himm x u v
      ((tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).symm (EuclideanSpace.single i 1))
    rwa [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, gkm7_inner_eq, gkm6Embed_mfderiv,
      ContinuousLinearEquiv.apply_symm_apply] at h
  have h3 : svec 3 = 0 := by
    have h3' : gkm7Weight 0 1 (gkm6Embed x).ofWithMetric * svec 3 = 0 := by
      simpa [gkm7_inner_eq, gkm7Form_apply, hE₃] using hinner_e3
    exact (mul_eq_zero.mp h3').resolve_left hw.ne'
  apply (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x)).injective; rw [map_zero]; ext j
  fin_cases j
  · simpa [gkm7Form_apply, gkm6EmbedCLM_apply, hw.ne'] using hzero 0
  · simpa [gkm7Form_apply, gkm6EmbedCLM_apply, hw.ne'] using hzero 1
  · simpa [gkm7Form_apply, gkm6EmbedCLM_apply, hw.ne'] using hzero 2
  · exact h3
  · simpa [gkm7Form_apply, gkm6EmbedCLM_apply] using hzero 3
  · simpa [gkm7Form_apply, gkm6EmbedCLM_apply] using hzero 4
  · simpa [gkm7Form_apply, gkm6EmbedCLM_apply] using hzero 5

private def gkm6CoordSub (x : GKM6) (S : Finset (Fin 6)) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, GKM6Base) x) where
  carrier := {u | ∀ i ∉ S, tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := by simp
  smul_mem' r _ ha i hi := by simp [ha i hi]
private def gkm6CoordProjCLM (S : Finset (Fin 6)) : GKM6Base →L[ℝ] GKM6Base :=
  ∑ i ∈ S, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1)
private lemma gkm6CoordProjCLM_apply (S : Finset (Fin 6)) (v : GKM6Base) (j : Fin 6) :
    gkm6CoordProjCLM S v j = if j ∈ S then v j else 0 := by
  simp only [gkm6CoordProjCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj]
  change (∑ i ∈ S, v i • (EuclideanSpace.single i 1 : GKM6Base)).ofLp j = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp
private lemma gkm6_isCompl (x : GKM6) (S : Finset (Fin 6)) :
    IsCompl (gkm6CoordSub x S) (gkm6CoordSub x Sᶜ) := by
  refine isCompl_iff.2 ⟨disjoint_iff.2 ((Submodule.eq_bot_iff _).2 fun u ⟨h1, h2⟩ ↦
      (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).injective <| by
        rw [map_zero]; ext i
        by_cases hi : i ∈ S <;> [exact h2 i (by simpa using hi); exact h1 i hi]),
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun u ↦ ?_)⟩
  let u₁ := (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).symm
    (gkm6CoordProjCLM S (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u))
  rw [← add_sub_cancel u₁ u]; exact Submodule.add_mem_sup (fun i hi ↦ by
    simp [u₁, gkm6CoordProjCLM_apply, hi])
    (fun i hi ↦ by simp [u₁, gkm6CoordProjCLM_apply, show i ∈ S by simpa using hi])

private lemma gkm6_clmProj_apply (S : Finset (Fin 6)) (x : GKM6)
    (u : TangentSpace 𝓘(ℝ, GKM6Base) x) : clmProjOfIsCompl (gkm6_isCompl x S) u =
      (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).symm
        (gkm6CoordProjCLM S (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u)) := by
  let u₁ := (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).symm
    (gkm6CoordProjCLM S (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u))
  have h1 : u₁ ∈ gkm6CoordSub x S := fun i hi ↦ by simp [u₁, gkm6CoordProjCLM_apply, hi]
  have h2 : u - u₁ ∈ gkm6CoordSub x Sᶜ := fun i hi ↦ by
    simp [u₁, gkm6CoordProjCLM_apply, show i ∈ S by simpa using hi]
  have h := map_add (clmProjOfIsCompl (gkm6_isCompl x S)) u₁ (u - u₁)
  rwa [add_sub_cancel, clmProjOfIsCompl_of_left _ h1,
    clmProjOfIsCompl_of_right _ h2, add_zero] at h

private lemma gkm6_contMDiff_projH (S : Finset (Fin 6)) :
    ContMDiff 𝓘(ℝ, GKM6Base) (𝓘(ℝ, GKM6Base).prod 𝓘(ℝ, GKM6Base →L[ℝ] GKM6Base)) ∞
      (fun x : GKM6 ↦ TotalSpace.mk' (GKM6Base →L[ℝ] GKM6Base)
        (E := fun y : GKM6 ↦ TangentSpace 𝓘(ℝ, GKM6Base) y →L[ℝ] TangentSpace 𝓘(ℝ, GKM6Base) y) x
        (clmProjOfIsCompl (gkm6_isCompl x S))) := by
  let _ : T2Space GKM6 := (TauCeti.WithMetric.homeomorph gkm6Metric).symm.t2Space
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦ ?_
  let s₀ := mpullback 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM6Base) (TauCeti.WithMetric.toWithMetric gkm6Metric) s
  have hs₀ : ContDiff ℝ ∞ s₀ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 <|
    hs.mpullback_vectorField (TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞))
      (fun _ ↦ by rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨.refl ℝ _, rfl⟩) (by simp)
  let ps₀ : Π z : GKM6Base, TangentSpace 𝓘(ℝ, GKM6Base) z := fun z ↦ gkm6CoordProjCLM S (s₀ z)
  have hpb := ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := ps₀)).2
      ((gkm6CoordProjCLM S).contDiff.comp hs₀)).mpullback_vectorField
    (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) (g := gkm6Metric))
    (fun _ ↦ by rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨.refl ℝ _, rfl⟩) (by simp)
  rw [wm_mpullback_ofWithMetric] at hpb
  refine hpb.congr fun y ↦ congrArg (TotalSpace.mk' GKM6Base y) <|
    (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) y).injective ?_
  rw [gkm6_clmProj_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (gkm6CoordProjCLM S) (congrFun (wm_mpullback_toWithMetric gkm6Metric s) _).symm
private lemma gkm6_orthogonal (x : GKM6) (S : Finset (Fin 6))
    {u v : TangentSpace 𝓘(ℝ, GKM6Base) x}
    (hu : u ∈ gkm6CoordSub x S) (hv : v ∈ gkm6CoordSub x Sᶜ) : inner ℝ u v = 0 := by
  rw [gkm6_inner_eq, gkm7Form_apply]
  have h0 (i : Fin 6) : tangentSpaceCastModel _ x u i * tangentSpaceCastModel _ x v i = 0 := by
    by_cases hi : i ∈ S <;> [rw [hv i (by simpa using hi), mul_zero]; rw [hu i hi, zero_mul]]
  simp [gkm6EmbedCLM_apply, h0 0, h0 1, h0 2, h0 3, h0 4, h0 5]
private lemma gkm6CoordSub_finrank (x : GKM6) (S : Finset (Fin 6)) :
    Module.finrank ℝ (gkm6CoordSub x S) = S.card := by
  let e : gkm6CoordSub x S ≃ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun u i ↦ tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u.1 i.1
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      invFun := fun f ↦ ⟨(tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).symm
          (WithLp.toLp 2 fun j ↦ if hj : j ∈ S then f ⟨j, hj⟩ else 0), fun j hj ↦ by simp [hj]⟩
      left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext <| (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).injective
        (by ext j; simp only [ContinuousLinearEquiv.apply_symm_apply]
            split_ifs with hj <;> [rfl; exact (hu j hj).symm])
      right_inv := fun f ↦ by ext ⟨j, hj⟩; simp [hj] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
private lemma gkm6_ξ_mem_range (x : GKM6) (α : Fin 3) :
    (gkm7FramedPhi 0 1 _).ξ (gkm6Embed x) α ∈
      LinearMap.range (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x).toLinearMap := by
  refine ⟨(tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).symm
    (EuclideanSpace.single ⟨α.1 + 3, by omega⟩ 1), ?_⟩
  apply (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x)).injective; ext i
  change tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x)
    (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x _) i = _
  rw [gkm6Embed_mfderiv, ContinuousLinearEquiv.apply_symm_apply, gkm7FramedPhi_ξ_apply]
  fin_cases α <;> fin_cases i <;> simp [gkm6EmbedCLM_apply]
private lemma gkm6_φ_horiz_two (x : GKM6) (S : Finset (Fin 6)) (h0 : (0 : Fin 6) ∈ S)
    (h1 : (1 : Fin 6) ∈ S) {u : TangentSpace 𝓘(ℝ, GKM6Base) x}
    (hu2 : tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u 2 = 0) :
    ∃ v ∈ gkm6CoordSub x S, mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x v =
      (gkm7FramedPhi 0 1 (by norm_num)).φ (gkm6Embed x)
        (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x u) := by
  let u' := tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u
  refine ⟨(tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x).symm
      (WithLp.toLp 2 ![-u' 1, u' 0, 0, 0, 0, 0]), fun i hi ↦ by fin_cases i <;> simp_all,
    (tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x)).injective <| by
      ext i; rw [gkm6Embed_mfderiv, gkm7FramedPhi_φ_apply, gkm6Embed_mfderiv,
        ContinuousLinearEquiv.apply_symm_apply]
      fin_cases i <;> simp [gkm6EmbedCLM_apply, u', hu2]⟩
private lemma gkm6_φ_vert_of_01 (x : GKM6) {u : TangentSpace 𝓘(ℝ, GKM6Base) x}
    (hu0 : tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u 0 = 0)
    (hu1 : tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x u 1 = 0) :
    (gkm7FramedPhi 0 1 _).φ (gkm6Embed x)
        (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x u) ∈
      normalSpace (I_M := 𝓘(ℝ, GKM6Base))
        (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, GKM7Base) (GKM7 0 1 _))
        gkm6Embed x :=
  (mem_normalSpace_iff _ _ _ _).2 fun w ↦ by
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, gkm7_inner_eq, gkm6Embed_mfderiv,
      gkm7Form_apply]
    simp only [gkm7FramedPhi_φ_apply, gkm6Embed_mfderiv, gkm6EmbedCLM_apply, hu0, hu1, neg_zero,
      mul_zero, zero_mul, add_zero]
private def gkm6CoordCR (S : Finset (Fin 6)) (h0 : (0 : Fin 6) ∈ S) (h1 : (1 : Fin 6) ∈ S)
    (h2 : (2 : Fin 6) ∉ S) :
    FramedCRSubmanifold 𝓘(ℝ, GKM6Base) (gkm7FramedPhi 0 1 (by norm_num)) gkm6Embed where
  isImmersion := gkm6Embed_isIsometricImmersion; ξ_mem_range := gkm6_ξ_mem_range
  horiz x := gkm6CoordSub x S; vert x := gkm6CoordSub x Sᶜ; isCompl x := gkm6_isCompl x S
  orthogonal x _ _ hu hv := gkm6_orthogonal x S hu hv; contMDiff_projH := gkm6_contMDiff_projH S
  φ_horiz x _ hu := gkm6_φ_horiz_two x S h0 h1 (hu 2 h2)
  φ_vert x _ hu := gkm6_φ_vert_of_01 x (hu 0 (by simp [h0])) (hu 1 (by simp [h1]))

/-- Proper `ξ`-horizontal `6`-dimensional CR-submanifold `gkm6HorizCR` of `GKM7 0 1 _` with
`D = span{∂₀, ∂₁, ∂₃, ∂₄, ∂₅}` (`dim = 5`) and `D^⊥ = ℝ ∙ ∂₂` (`dim = 1`). -/
def gkm6HorizCR :
    FramedCRSubmanifold 𝓘(ℝ, GKM6Base) (gkm7FramedPhi 0 1 (by norm_num)) gkm6Embed :=
  gkm6CoordCR {0, 1, 3, 4, 5} (by simp) (by simp) (by simp)

/-- Proper `ξ`-vertical `6`-dimensional CR-submanifold `gkm6VertCR` of `GKM7 0 1 _` with
`D = span{∂₀, ∂₁}` (`dim = 2`) and `D^⊥ = span{∂₂, ∂₃, ∂₄, ∂₅}` (`dim = 4`). -/
def gkm6VertCR : FramedCRSubmanifold 𝓘(ℝ, GKM6Base) (gkm7FramedPhi 0 1 (by norm_num)) gkm6Embed :=
  gkm6CoordCR {0, 1} (by simp) (by simp) (by simp)

theorem gkm6HorizCR_finrank_horiz (x : GKM6) : Module.finrank ℝ (gkm6HorizCR.horiz x) = 5 := by
  change Module.finrank ℝ (gkm6CoordSub x {0, 1, 3, 4, 5}) = 5; rw [gkm6CoordSub_finrank]; decide
theorem gkm6HorizCR_finrank_vert (x : GKM6) : Module.finrank ℝ (gkm6HorizCR.vert x) = 1 := by
  change Module.finrank ℝ (gkm6CoordSub x {0, 1, 3, 4, 5}ᶜ) = 1; rw [gkm6CoordSub_finrank]; decide
theorem gkm6VertCR_finrank_horiz (x : GKM6) : Module.finrank ℝ (gkm6VertCR.horiz x) = 2 := by
  change Module.finrank ℝ (gkm6CoordSub x {0, 1}) = 2; rw [gkm6CoordSub_finrank]; decide
theorem gkm6VertCR_finrank_vert (x : GKM6) : Module.finrank ℝ (gkm6VertCR.vert x) = 4 := by
  change Module.finrank ℝ (gkm6CoordSub x {0, 1}ᶜ) = 4; rw [gkm6CoordSub_finrank]; decide

private lemma gkm6_ξ_tan_coord (C : FramedCRSubmanifold 𝓘(ℝ, GKM6Base)
    (gkm7FramedPhi 0 1 (by norm_num)) gkm6Embed) (x : GKM6) (α : Fin 3) (i : Fin 6) :
    tangentSpaceCastModel 𝓘(ℝ, GKM6Base) x (C.ξ_tan x α) i = if i.1 = α.1 + 3 then 1 else 0 := by
  have hm := congrArg (fun w ↦ tangentSpaceCastModel 𝓘(ℝ, GKM7Base) (gkm6Embed x) w
    (match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 6)) (C.mfderiv_ξ_tan x α)
  rw [gkm6Embed_mfderiv, gkm7FramedPhi_ξ_apply] at hm
  fin_cases i <;> fin_cases α <;> simpa [gkm6EmbedCLM_apply] using hm

theorem gkm6HorizCR_isAllXiHorizontal : gkm6HorizCR.IsAllXiHorizontal := fun x α i hi ↦ by
  rw [gkm6_ξ_tan_coord]; fin_cases α <;> fin_cases i <;> simp_all
theorem gkm6VertCR_isAllXiVert : gkm6VertCR.IsAllXiVert := fun x α i hi ↦ by
  rw [gkm6_ξ_tan_coord]; fin_cases α <;> fin_cases i <;> simp_all

theorem gkm6HorizCR_isTotallyGeodesic : IsTotallyGeodesic gkm6HorizCR.pseudoImm :=
  gkm6Embed_isTotallyGeodesic
theorem gkm6VertCR_isTotallyGeodesic : IsTotallyGeodesic gkm6VertCR.pseudoImm :=
  gkm6Embed_isTotallyGeodesic

theorem gkm6VertCR_isDistribLeafTotallyGeodesic :
    IsDistribLeafTotallyGeodesic gkm6VertCR.metricM gkm6VertCR.vert := by
  let _ : T2Space (GKM7 0 1 (by norm_num)) :=
    (TauCeti.WithMetric.homeomorph (gkm7Metric 0 1 (by norm_num))).symm.t2Space
  exact (gkm6VertCR.thm_2_4_2_of_isAllXiVert isKenmotsuSManifold_gkm7FramedPhi_zero_one
    gkm6VertCR_isAllXiVert).2 fun x Y W Z _ _ _ ↦ by
      rw [gkm6VertCR_isTotallyGeodesic x W Y, inner_zero_left]

end GKM6Hypersurface

/-! ### 4. Refutations of Theorem 2.4.1 & Literal Theorem 2.4.2 and Non-Vacuity Witnesses -/

section RefutationsAndWitnesses

private lemma gkm6_phi_mfderiv_ne_zero :
    ∃ (p₀ : GKM6) (u₀ : TangentSpace 𝓘(ℝ, GKM6Base) p₀),
      (gkm7FramedPhi 0 1 (by norm_num)).φ (gkm6Embed p₀)
        (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed p₀ u₀) ≠ 0 :=
  ⟨TauCeti.WithMetric.toWithMetric gkm6Metric 0,
    (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) _).symm (EuclideanSpace.single 0 1), fun h0 ↦ by
      have hc := congrArg (fun w ↦ tangentSpaceCastModel 𝓘(ℝ, GKM7Base) _ w 1) h0
      rw [gkm7FramedPhi_φ_apply, gkm6Embed_mfderiv] at hc; simp [gkm6EmbedCLM_apply] at hc⟩
private lemma not_isDistribLeafTG_gkm6HorizCR :
    ¬ IsDistribLeafTotallyGeodesic gkm6HorizCR.metricM gkm6HorizCR.vert := fun hTG ↦ by
  let p₀ : GKM6 := TauCeti.WithMetric.toWithMetric gkm6Metric 0
  have hf := gkm6HorizCR_finrank_vert p₀
  rw [gkm6HorizCR.xiHorizontal_vert_eq_bot_of_isDistribLeafTotallyGeodesic_isKenmotsuSManifold
    (by norm_num) isKenmotsuSManifold_gkm7FramedPhi_zero_one gkm6HorizCR_isAllXiHorizontal hTG,
    finrank_bot] at hf; omega

/-- **Refutation of Theorem 2.4.1** (`L651`): `(GKM7 0 1 _, gkm7FramedPhi 0 1 _)` is a Kenmotsu
`S`-manifold satisfying `⟪(∇̄_{ξ_j} φ) W, ξ_j⟫ = 0` for all `j` and differentiable `W`, and
`gkm6VertCR` is a proper (`D ≠ ⊥`, `D^⊥ ≠ ⊥`) totally geodesic CR-submanifold, yet `∇̄ φ ≠ 0`,
ambient `∇̄ ξ ≠ 0`, `∇̄ P_φ ≠ 0`, and submanifold `∇ ξ_tan ≠ 0`. -/
theorem thm_2_4_1_false :
    let S := gkm7FramedPhi 0 1 (by norm_num)
    S.IsKenmotsuSManifold ∧
      (∀ (j : Fin 3) {W : Π y : GKM7 0 1 (by norm_num), TangentSpace 𝓘(ℝ, GKM7Base) y}
        {x : GKM7 0 1 (by norm_num)},
        MDifferentiableAt 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base).tangent (T% W) x →
          inner ℝ (S.covDerivPhi W x (S.ξ x j)) (S.ξ x j) = 0) ∧
      IsTotallyGeodesic gkm6VertCR.pseudoImm ∧
      (∀ x : GKM6, gkm6VertCR.horiz x ≠ ⊥) ∧ (∀ x : GKM6, gkm6VertCR.vert x ≠ ⊥) ∧
      (¬ ∀ (Y : Π y : GKM7 0 1 (by norm_num), TangentSpace 𝓘(ℝ, GKM7Base) y)
          (x : GKM7 0 1 (by norm_num)) (u : TangentSpace 𝓘(ℝ, GKM7Base) x),
          MDifferentiableAt 𝓘(ℝ, GKM7Base) 𝓘(ℝ, GKM7Base).tangent (T% Y) x →
            S.covDerivPhi Y x u = 0) ∧
      (¬ ∀ (α : Fin 3) (x : GKM7 0 1 (by norm_num)) (u : TangentSpace 𝓘(ℝ, GKM7Base) x),
          CovariantDerivative.leviCivitaConnection 𝓘(ℝ, GKM7Base) (GKM7 0 1 (by norm_num))
            (fun y ↦ S.ξ y α) x u = 0) ∧
      (¬ ∀ (Y : Π y : GKM6, TangentSpace 𝓘(ℝ, GKM6Base) y)
          (x : GKM6) (u : TangentSpace 𝓘(ℝ, GKM6Base) x),
          MDifferentiableAt 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM6Base).tangent (T% Y) x →
            gkm6VertCR.covDerivTanPhi Y x u = 0) ∧
      (¬ ∀ (α : Fin 3) (x : GKM6) (u : TangentSpace 𝓘(ℝ, GKM6Base) x),
          gkm6VertCR.metricM.leviCivitaConnection (fun y ↦ gkm6VertCR.ξ_tan y α) x u = 0) := by
  dsimp only
  let S := gkm7FramedPhi 0 1 (by norm_num); let hK := isKenmotsuSManifold_gkm7FramedPhi_zero_one
  let p₀ : GKM6 := TauCeti.WithMetric.toWithMetric gkm6Metric 0
  let u₀ : TangentSpace 𝓘(ℝ, GKM6Base) p₀ :=
    (tangentSpaceCastModel 𝓘(ℝ, GKM6Base) p₀).symm (EuclideanSpace.single 0 1)
  let p₁ := gkm6Embed p₀; let v₁ := mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed p₀ u₀
  have hu₀ : u₀ ≠ 0 := fun h ↦ by
    simpa [u₀] using congrArg (fun w ↦ tangentSpaceCastModel 𝓘(ℝ, GKM6Base) p₀ w 0) h
  have hv₁ : v₁ ≠ 0 := fun h ↦
    hu₀ (gkm6Embed_isIsometricImmersion.mfderiv_injective p₀ (h.trans (map_zero _).symm))
  have hη (α : Fin 3) : S.η p₁ α v₁ = 0 := by
    rw [gkm7FramedPhi_η_apply, gkm6Embed_mfderiv]; fin_cases α <;> simp [u₀, gkm6EmbedCLM_apply]
  have hφ2 : S.φ p₁ (S.φ p₁ v₁) = -v₁ := by rw [S.φ_apply_φ]; simp [hη]
  have hφv₁ : S.φ p₁ v₁ ≠ 0 := fun h ↦
    hv₁ (by have h0 := congrArg (S.φ p₁) h; rwa [hφ2, map_zero, neg_eq_zero] at h0)
  have hcon :
      gkm6VertCR.metricM.leviCivitaConnection (fun y ↦ gkm6VertCR.ξ_tan y 0) p₀ u₀ = u₀ := by
    rw [leviCivitaConnection_ofRiemannianBundle_eq (gkm6VertCR.mdifferentiableAt_ξ_tan 0 p₀),
      gkm6VertCR.leviCivitaConnection_ξ_tan_eq_tangentRetract_cov_ξ 0 p₀ u₀, hK.cov_ξ_eq 0 p₁ v₁,
      hφ2, neg_neg, tangentRetract_mfderiv gkm6VertCR.pseudoImm p₀ u₀]
  refine ⟨hK, fun j _ _ hW ↦ inner_covDerivPhi_ξ_eq_zero_of_isKenmotsuSManifold hK j hW,
    gkm6VertCR_isTotallyGeodesic,
    fun x h ↦ by have hf := gkm6VertCR_finrank_horiz x; rw [h, finrank_bot] at hf; omega,
    fun x h ↦ by have hf := gkm6VertCR_finrank_vert x; rw [h, finrank_bot] at hf; omega,
    fun h ↦ hφv₁ (by
      have h0 := h (fun y ↦ S.ξ y 0) p₁ v₁ (S.mdifferentiableAt_ξ 0 p₁)
      rwa [S.covDerivPhi_ξ 0 p₁ v₁, hK.cov_ξ_eq 0 p₁ v₁, map_neg, neg_neg, S.φ_φ_φ,
        neg_eq_zero] at h0),
    fun h ↦ hv₁ (by have h0 := h 0 p₁ v₁; rwa [hK.cov_ξ_eq 0 p₁ v₁, hφ2, neg_neg] at h0),
    fun h ↦ hφv₁ (by
      have h0 := h _ p₀ u₀ (gkm6VertCR.mdifferentiableAt_ξ_tan 0 p₀)
      change gkm6VertCR.metricM.leviCivitaConnection (fun y ↦ gkm6VertCR.tanPhi y
          (gkm6VertCR.ξ_tan y 0)) p₀ u₀ - gkm6VertCR.tanPhi p₀
          (gkm6VertCR.metricM.leviCivitaConnection (fun y ↦ gkm6VertCR.ξ_tan y 0) p₀ u₀) =
        0 at h0
      rw [show (fun y ↦ gkm6VertCR.tanPhi y (gkm6VertCR.ξ_tan y 0)) = 0 from
          funext fun y ↦ gkm6VertCR.tanPhi_ξ_tan y 0,
        gkm6VertCR.metricM.leviCivitaConnection.isCovariantDerivativeOnUniv.zero
          (Set.mem_univ p₀), zero_apply, zero_sub, neg_eq_zero, hcon] at h0
      simpa [gkm6VertCR.mfderiv_tanPhi_of_mem_horiz (show u₀ ∈ gkm6VertCR.horiz p₀ from
          fun i hi ↦ by fin_cases i <;> simp_all [u₀])] using
        congrArg (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed p₀) h0),
    fun h ↦ hu₀ (hcon ▸ h 0 p₀ u₀)⟩

/-- **Refutation of literal Theorem 2.4.2 (`L663`)**: even for proper (`D ≠ ⊥`, `D^⊥ ≠ ⊥`),
totally geodesic, `IsAllXiSplit` (indeed `IsAllXiHorizontal`) CR-submanifolds of a non-degenerate
Kenmotsu `S`-manifold, the condition `⟪h(W, Y), φ(dι Z)⟫ + ⟪φ(dι W), dι Z⟫ ∑ η_α(dι Y) = 0`
does not imply that `D^⊥` has totally geodesic leaves, witnessed by `gkm6HorizCR`. -/
theorem thm_2_4_2_literal_false :
    ¬ (∀ {s : ℕ} {E_N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
        [FiniteDimensional ℝ E_N] {H_N : Type} [TopologicalSpace H_N]
        {I_N : ModelWithCorners ℝ E_N H_N} {N : Type} [TopologicalSpace N] [ChartedSpace H_N N]
        [IsManifold I_N ∞ N] [T2Space N] [ConnectedSpace N] [Nonempty N]
        [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
        [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
        {E_M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
        {H_M : Type} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
        {M : Type} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
        [T2Space M] [ConnectedSpace M] [Nonempty M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
        [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
        {S : FramedMetricPhiStructure s I_N N} {ι : M → N} (C : FramedCRSubmanifold I_M S ι),
        0 < s → S.IsKenmotsuSManifold →
        (∃ (x : M) (u : TangentSpace I_M x), S.φ (ι x) (mfderiv I_M I_N ι x u) ≠ 0) →
        (∀ x : M, C.horiz x ≠ ⊥) → (∀ x : M, C.vert x ≠ ⊥) →
        IsTotallyGeodesic C.pseudoImm → C.IsAllXiSplit →
        (IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
          ∀ (x : M) {Y W Z : TangentSpace I_M x}, Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
            inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
                (S.φ (ι x) (mfderiv I_M I_N ι x Z)) +
              inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W)) (mfderiv I_M I_N ι x Z) *
                ∑ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x Y) = 0)) := by
  intro hclaim
  let h7 := (TauCeti.WithMetric.homeomorph (gkm7Metric 0 1 (by norm_num))).symm
  let h6 := (TauCeti.WithMetric.homeomorph gkm6Metric).symm
  let _ : T2Space (GKM7 0 1 (by norm_num)) := h7.t2Space; let _ : T2Space GKM6 := h6.t2Space
  let _ : Nonempty (GKM7 0 1 (by norm_num)) := ⟨TauCeti.WithMetric.toWithMetric _ 0⟩
  let _ : Nonempty GKM6 := ⟨TauCeti.WithMetric.toWithMetric gkm6Metric 0⟩
  let _ : ConnectedSpace (GKM7 0 1 (by norm_num)) := h7.surjective.connectedSpace h7.continuous
  let _ : ConnectedSpace GKM6 := h6.surjective.connectedSpace h6.continuous
  refine not_isDistribLeafTG_gkm6HorizCR ((hclaim gkm6HorizCR (by norm_num)
    isKenmotsuSManifold_gkm7FramedPhi_zero_one gkm6_phi_mfderiv_ne_zero
    (fun x h ↦ by have hf := gkm6HorizCR_finrank_horiz x; rw [h, finrank_bot] at hf; omega)
    (fun x h ↦ by have hf := gkm6HorizCR_finrank_vert x; rw [h, finrank_bot] at hf; omega)
    gkm6HorizCR_isTotallyGeodesic (FramedCRSubmanifold.isAllXiSplit_of_isAllXiHorizontal
      gkm6HorizCR_isAllXiHorizontal)).mpr fun x {Y W Z} _ hW _ ↦ ?_)
  have h2 := (mem_normalSpace_iff gkm6HorizCR.metricN gkm6Embed x _).mp
    (gkm6HorizCR.φ_vert x hW) Z
  rw [FramedCRSubmanifold.metricN_apply gkm6HorizCR, real_inner_comm] at h2
  simp [gkm6HorizCR_isTotallyGeodesic x W Y, h2]

/-- Joint non-vacuity witness for `gkm6HorizCR`: `dim D = 5, dim D^⊥ = 1`, `IsAllXiHorizontal`,
totally geodesic, nonvanishing `φ`, and `¬ IsDistribLeafTotallyGeodesic vert`. -/
theorem gkm_witness_gkm6HorizCR :
    (gkm7FramedPhi 0 1 (by norm_num)).IsKenmotsuSManifold ∧
      (∃ (x : GKM6) (u : TangentSpace 𝓘(ℝ, GKM6Base) x),
        (gkm7FramedPhi 0 1 (by norm_num)).φ (gkm6Embed x)
          (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x u) ≠ 0) ∧
      IsTotallyGeodesic gkm6HorizCR.pseudoImm ∧
      IsMixedTotallyGeodesic gkm6HorizCR.pseudoImm gkm6HorizCR.horiz gkm6HorizCR.vert ∧
      gkm6HorizCR.IsAllXiHorizontal ∧
      (∀ x : GKM6, Module.finrank ℝ (gkm6HorizCR.horiz x) = 5) ∧
      (∀ x : GKM6, Module.finrank ℝ (gkm6HorizCR.vert x) = 1) ∧
      ¬ IsDistribLeafTotallyGeodesic gkm6HorizCR.metricM gkm6HorizCR.vert :=
  ⟨isKenmotsuSManifold_gkm7FramedPhi_zero_one, gkm6_phi_mfderiv_ne_zero,
    gkm6HorizCR_isTotallyGeodesic, fun x _ _ _ _ ↦ gkm6HorizCR_isTotallyGeodesic x _ _,
    gkm6HorizCR_isAllXiHorizontal, gkm6HorizCR_finrank_horiz, gkm6HorizCR_finrank_vert,
    not_isDistribLeafTG_gkm6HorizCR⟩

/-- Joint non-vacuity witness for `gkm6VertCR`: `dim D = 2, dim D^⊥ = 4`, `IsAllXiVert`,
totally geodesic, nonvanishing `φ`, and totally geodesic vertical leaves. -/
theorem gkm_witness_gkm6VertCR :
    (gkm7FramedPhi 0 1 (by norm_num)).IsKenmotsuSManifold ∧
      (∃ (x : GKM6) (u : TangentSpace 𝓘(ℝ, GKM6Base) x),
        (gkm7FramedPhi 0 1 (by norm_num)).φ (gkm6Embed x)
          (mfderiv 𝓘(ℝ, GKM6Base) 𝓘(ℝ, GKM7Base) gkm6Embed x u) ≠ 0) ∧
      IsTotallyGeodesic gkm6VertCR.pseudoImm ∧
      IsMixedTotallyGeodesic gkm6VertCR.pseudoImm gkm6VertCR.horiz gkm6VertCR.vert ∧
      gkm6VertCR.IsAllXiVert ∧
      (∀ x : GKM6, Module.finrank ℝ (gkm6VertCR.horiz x) = 2) ∧
      (∀ x : GKM6, Module.finrank ℝ (gkm6VertCR.vert x) = 4) ∧
      IsDistribLeafTotallyGeodesic gkm6VertCR.metricM gkm6VertCR.vert :=
  ⟨isKenmotsuSManifold_gkm7FramedPhi_zero_one, gkm6_phi_mfderiv_ne_zero,
    gkm6VertCR_isTotallyGeodesic, fun x _ _ _ _ ↦ gkm6VertCR_isTotallyGeodesic x _ _,
    gkm6VertCR_isAllXiVert, gkm6VertCR_finrank_horiz, gkm6VertCR_finrank_vert,
    gkm6VertCR_isDistribLeafTotallyGeodesic⟩

end RefutationsAndWitnesses

end Papers.arxiv_2106_04946

end
