module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova, "Almost
   paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional
   space-forms", arXiv:2104.11053, https://arxiv.org/abs/2104.11053. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11053.ConeExtension
public import Papers.arxiv_2104_11053.HyperbolicMain
public import Papers.arxiv_2104_11053.Models2D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Hyperbolic Extension Models and Errata Counterexamples

This module instantiates the general Section 3 theory on the two concrete 2-dimensional
paracomplex space-forms from `Models2D` and supplies compiling genuine-carrier counterexamples for
the three errata documented in `README.md#formalization-notes`:

1. **Model A (`hyp_flatParacomplex2D_instance`)**: Hyperbolic extension over the flat `𝒲₀` model
   `flatParacomplex2D`, establishing para-Sasaki-like (`IsParaSasakian`) and strict `ℱ₄`
   membership, explicit `R_{1221} = 1`, Ricci/para-`η`-Einstein/`$*$`-Ricci formulas, and scalar
   curvatures `τ = -2`, `τ^* = 0`.
2. **Model B (`hyp_conformalParacomplex2D_instance`)**: Hyperbolic extension over the conformal
   flat `𝒲₁ \ 𝒲₀` model `conformalParacomplex2D`, proving strict `(ℱ₁ ⊕ ℱ₄) \ (ℱ₁ ∪ ℱ₄)`
   membership, `¬ IsParaSasakian`, explicit `R_{1221} = 1`, non-zero off-diagonal Ricci and
   `$*$`-Ricci components `ρ_{01} = θ'₁`, `ρ_{02} = θ'₂`, scalar curvatures `τ = -2`, `τ^* = 0`,
   and explicit refutation of Theorem 3.4(2) and Theorem 3.4(3) (witnessing necessity of `𝒲₀`).
3. **Compiled errata counterexamples**:
   - `erratum_Fi3_lambda_mu_counterexample`: refutes `λ = F_{110} = -F_{220}` (on
     `HypManifold flatParacomplex2D`, where `F_{110} = F_{220} = -1`) and `μ = F_{120} = -F_{210}`
     (on `ConeManifold flatParacomplex2D` at `t = 1`, where `F_{120} = F_{210} = -1`) in
     `\eqref{Fi3}` (`main.tex:355,361`).
   - `erratum_Fijk14_counterexample`: refutes the printed `F^4_{212} = (1/2) θ₀` in `\eqref{Fijk14}`
     (`main.tex:918`) on `HypManifold flatParacomplex2D`, where `F^4(e₂, e₁, e₂) = 0 ≠ -1` (typo
     for `F^4_{220}`).
   - `erratum_S_Rijkl_counterexample`: refutes the printed `+(1/2) θ'₁ θ'₂` term in
     `\eqref{S-Rijkl}` (`main.tex:939`) on `HypManifold conformalParacomplex2D` at `x = 0, t = 1`
     with orthonormal `P`-basis `(e2_0 + e2_1)/√2`, `(e2_0 - e2_1)/√2`, where the true curvature
     `R_{1221} = 1` differs from the printed expression `1 - sinh(2) + e^{-2}`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2104_11053

section ConcreteModels

/-! ### Instantiation on Model A (`flatParacomplex2D`, `k' = 0`, `𝒲₀`) -/

/-- The hyperbolic extension `(𝒮(𝒩), φ, ξ, η, g)` over `flatParacomplex2D` (`k' = 0`, `𝒲₀`)
is para-Sasaki-like (`IsParaSasakian`), belongs strictly to `ℱ₄`, satisfies `R_{1221} = 1`,
has para-`η`-Einstein Ricci tensor `ρ = -2 η ⊗ η` and `$*$`-Ricci tensor `ρ^* = -(g̃ - η ⊗ η)`,
and has constant scalar curvatures `τ = -2`, `τ^* = 0`. -/
theorem hyp_flatParacomplex2D_instance :
    (hypApapR flatParacomplex2D).IsParaSasakian ∧
    IsInClassSet (hypApapR flatParacomplex2D) {3} ∧
    ¬ IsInClassSet (hypApapR flatParacomplex2D) {0} ∧
    (∀ (p : HypManifold flatParacomplex2D)
      (e'₁ e'₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2)
      (hPe₁ : flatParacomplex2D.P p.ofWithMetric.2 e'₁ = e'₂)
      (hPe₂ : flatParacomplex2D.P p.ofWithMetric.2 e'₂ = e'₁)
      (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
      (he₁₂ : inner ℝ e'₁ e'₂ = 0),
      let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
      hypR1221 flatParacomplex2D (fun _ ↦ 0) p B = 1) ∧
    (∀ (p : HypManifold flatParacomplex2D) (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E2)) p),
      ricci p u v = -2 * (hypApapR flatParacomplex2D).η p u *
          (hypApapR flatParacomplex2D).η p v ∧
        starRicci (hypApapR flatParacomplex2D) p u v =
          -(assocMetric (hypApapR flatParacomplex2D) p u v -
            (hypApapR flatParacomplex2D).η p u * (hypApapR flatParacomplex2D).η p v)) ∧
    ∀ p : HypManifold flatParacomplex2D,
      scalarCurv (I := 𝓘(ℝ).prod 𝓘(ℝ, E2)) p = -2 ∧
      starScalarCurv (hypApapR flatParacomplex2D) p = 0 := by
  have : Fact (Module.finrank ℝ E2 = 2) := ⟨E2_dim⟩
  have hcls := hyp_classification_F1_F4 flatParacomplex2D
  have hth := hyp_w0_ricci_starRicci_iff flatParacomplex2D flatParacomplex2D_isSpaceForm2D
  have hcor := hyp_w0_scalarCurv_properties flatParacomplex2D flatParacomplex2D_isSpaceForm2D
    flatParacomplex2D_isW0
  have hcurv := hyp_curvature_properties flatParacomplex2D flatParacomplex2D_isSpaceForm2D
  refine ⟨hyp_isParaSasakian_of_isW0 flatParacomplex2D flatParacomplex2D_isW0,
    hcls.2.1.mpr flatParacomplex2D_isW0, hcls.2.2, ?_, ?_, ?_⟩
  · intro p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    dsimp only
    rw [hypR1221_eq_of_isW0 flatParacomplex2D (fun _ ↦ 0) flatParacomplex2D_isW0]
    ring
  · intro p u v
    have h1 := hth.1.mp flatParacomplex2D_isW0 p u v
    have h2 := hth.2.mp flatParacomplex2D_isW0 p u v
    simp only [zero_mul, add_zero, zero_sub] at h1 h2
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  · intro p
    exact ⟨(hcor p).2.2.1.mp rfl, hcurv.2 p⟩

/-! ### Instantiation on Model B (`conformalParacomplex2D`, `k' = 0`, `𝒲₁ \ 𝒲₀`) -/

private theorem conformal_leeSharp_eq (z : ConformalModel2D) :
    leeSharp conformalParacomplex2D z =
      (2 * Real.exp (-2 * z.ofWithMetric 0)) • ofE2 z e2_0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_leeSharp, conformalParacomplex2D_leeFormTheta, real_inner_smul_left,
    conformalModel2D_inner, toE2_ofE2, inner_e2_0_left]
  have hexp : Real.exp (-2 * z.ofWithMetric 0) * conformalFactor2D z.ofWithMetric = 1 := by
    simp only [conformalFactor2D_def, ← Real.exp_add]
    have h0 : -2 * z.ofWithMetric 0 + 2 * z.ofWithMetric 0 = 0 := by ring
    rw [h0, Real.exp_zero]
  calc 2 * (toE2 w) 0
      = 2 * (Real.exp (-2 * z.ofWithMetric 0) * conformalFactor2D z.ofWithMetric) *
          (toE2 w) 0 := by rw [hexp, mul_one]
    _ = 2 * Real.exp (-2 * z.ofWithMetric 0) *
          (conformalFactor2D z.ofWithMetric * (toE2 w) 0) := by ring

private theorem conformal_leviCivita_leeSharp_const (y : ConformalModel2D) (u : E2) :
    leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D (leeSharp conformalParacomplex2D) y
        (ofE2 y u) =
      ofE2 y (-(2 * Real.exp (-2 * y.ofWithMetric 0)) • paracomplexLinear2D u) := by
  let f : ConformalModel2D → ℝ := fun z ↦ 2 * Real.exp (-2 * z.ofWithMetric 0)
  have hL_eq : (leeSharp conformalParacomplex2D :
        Π z : ConformalModel2D, TangentSpace 𝓘(ℝ, E2) z) =
      f • (fun z : ConformalModel2D ↦ ofE2 z e2_0) := funext conformal_leeSharp_eq
  have hconst0 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (T% (fun z : ConformalModel2D ↦ ofE2 z e2_0)) := by
    intro y₀
    rw [contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, E2))]
    simp_rw [trivializationAt_conformalModel2D_snd, toE2_ofE2]
    exact contMDiffAt_const
  have hp0 : ∀ v : E2, (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ) v = v 0 := fun v ↦ by
    simp [inner_e2_0_left]
  have hf_md : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ) f y := by
    have heq : f = fun z : ConformalModel2D ↦
        2 * Real.exp (-2 * (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ) z.ofWithMetric) :=
      funext fun z ↦ by simp [f, hp0]
    rw [heq]
    have hcont : ContDiff ℝ ∞ (fun x : E2 ↦
        2 * Real.exp (-2 * (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ) x)) :=
      contDiff_const.mul ((contDiff_const.mul (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ).contDiff).exp)
    exact (hcont.contMDiff.contMDiffAt.comp y
      TauCeti.WithMetric.contMDiff_ofWithMetric.contMDiffAt).mdifferentiableAt (by simp)
  have hf_deriv : mvfderiv 𝓘(ℝ, E2) f y (ofE2 y u) =
      -4 * Real.exp (-2 * y.ofWithMetric 0) * u 0 := by
    let p0 : E2 →L[ℝ] ℝ := innerSL ℝ e2_0
    have heq : f = (fun y ↦ 2 * (Real.exp ∘ fun x ↦ -2 * p0 x) y) ∘
        TauCeti.WithMetric.ofWithMetric :=
      funext fun z ↦ by simp [f, p0, hp0]
    rw [heq]
    have h1 : HasFDerivAt (fun x : E2 ↦ -2 * p0 x) ((-2 : ℝ) • p0) y.ofWithMetric :=
      (p0.hasFDerivAt (x := y.ofWithMetric)).const_mul (-2 : ℝ)
    have h2 := ((Real.hasDerivAt_exp (-2 * p0 y.ofWithMetric)).comp_hasFDerivAt
      y.ofWithMetric h1).const_mul 2
    have hcomp := h2.hasMFDerivAt.comp y (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric y)
    have h := DFunLike.congr_fun hcomp.mfderiv (ofE2 y u)
    change mvfderiv 𝓘(ℝ, E2) ((fun y ↦ 2 * (Real.exp ∘ fun x ↦ -2 * p0 x) y) ∘
        TauCeti.WithMetric.ofWithMetric) y (ofE2 y u) = _ at h
    rw [h]
    change 2 * (Real.exp (-2 * p0 y.ofWithMetric) * (-2 * p0 u)) =
      -4 * Real.exp (-2 * y.ofWithMetric 0) * u 0
    rw [hp0, hp0]
    ring
  rw [hL_eq,
    (leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D).covariantDerivative_smul_section_apply
      hf_md (hconst0.mdifferentiableAt (by simp)) (ofE2 y u),
    conformalModel2D_leviCivita_const y u e2_0, hf_deriv]
  change ofE2 y (f y • conformalChristoffel2D u e2_0 +
      (-4 * Real.exp (-2 * y.ofWithMetric 0) * u 0) • e2_0) =
    ofE2 y (-(2 * Real.exp (-2 * y.ofWithMetric 0)) • paracomplexLinear2D u)
  congr 1
  ext i
  have hu0 : inner ℝ u e2_0 = u 0 := inner_e2_0_right u
  fin_cases i
  · change f y * conformalChristoffel2D u e2_0 0 +
        (-4 * Real.exp (-2 * y.ofWithMetric 0) * u 0) * e2_0 0 =
      -(2 * Real.exp (-2 * y.ofWithMetric 0)) * paracomplexLinear2D u 0
    simp only [f, conformalChristoffel2D_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e2_0_apply_zero, paracomplexLinear2D_apply_zero, hu0, mul_one]
    ring
  · change f y * conformalChristoffel2D u e2_0 1 +
        (-4 * Real.exp (-2 * y.ofWithMetric 0) * u 0) * e2_0 1 =
      -(2 * Real.exp (-2 * y.ofWithMetric 0)) * paracomplexLinear2D u 1
    simp only [f, conformalChristoffel2D_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e2_0_apply_zero, e2_0_apply_one, paracomplexLinear2D_apply_one, mul_zero,
      sub_zero, add_zero, one_mul]
    ring

private theorem conformal_P_leeSharp_apply (z : ConformalModel2D) :
    conformalParacomplex2D.P z (leeSharp conformalParacomplex2D z) =
      leeSharp conformalParacomplex2D z := by
  rw [conformal_leeSharp_eq]
  change conformalP z ((2 * Real.exp (-2 * z.ofWithMetric 0)) • ofE2 z e2_0) = _
  rw [map_smul, conformalP_apply, toE2_ofE2, paracomplexLinear2D_e2_0]

private theorem conformal_P_leeSharp_eq_leeSharp :
    (fun z : ConformalModel2D ↦
      conformalParacomplex2D.P z (leeSharp conformalParacomplex2D z)) =
      leeSharp conformalParacomplex2D :=
  funext conformal_P_leeSharp_apply

private theorem conformal_leviCivita_P_leeSharp_const (y : ConformalModel2D) (u : E2) :
    leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D
        (fun z ↦ conformalParacomplex2D.P z (leeSharp conformalParacomplex2D z)) y
        (ofE2 y u) =
      ofE2 y (-(2 * Real.exp (-2 * y.ofWithMetric 0)) • paracomplexLinear2D u) := by
  rw [conformal_P_leeSharp_eq_leeSharp]
  exact conformal_leviCivita_leeSharp_const y u

private lemma conformal_hypPhiBasis_theta_sq (p : HypManifold conformalParacomplex2D)
    (e'₁ e'₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2)
    (hPe₁ : conformalParacomplex2D.P p.ofWithMetric.2 e'₁ = e'₂)
    (hPe₂ : conformalParacomplex2D.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    let cInv := (conformalFactor2D p.ofWithMetric.2.ofWithMetric)⁻¹
    let θ1 := conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
    let θ2 := conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
    θ2 = θ1 ∧
    θ1 ^ 2 = 2 * cInv *
      (Real.cosh (2 * tCoord p.ofWithMetric.1) - Real.sinh (2 * tCoord p.ofWithMetric.1)) := by
  let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  let u₁ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2 := (toHyp (B.e 1)).2
  let u₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2 := (toHyp (B.e 2)).2
  have hPu₁ : conformalParacomplex2D.P p.ofWithMetric.2 u₁ = u₂ := by
    have h1 := congrArg (fun v ↦ (toHyp v).2) B.φ_e1
    rw [hypApapR_φ] at h1; simpa [u₁, u₂] using h1
  have hcpos : conformalFactor2D p.ofWithMetric.2.ofWithMetric ≠ 0 := (conformalFactor2D_pos _).ne'
  have hu2_as_P : toE2 u₂ = paracomplexLinear2D (toE2 u₁) := by
    have h := congrArg toE2 hPu₁
    change toE2 (conformalP p.ofWithMetric.2 u₁) = toE2 u₂ at h
    rw [conformalP_apply, toE2_ofE2] at h; exact h.symm
  have hu2_0 : toE2 u₂ 0 = toE2 u₁ 0 := by rw [hu2_as_P]; simp
  have hu2_1 : toE2 u₂ 1 = -toE2 u₁ 1 := by rw [hu2_as_P]; simp
  have hcomp := hypPhiBasis_h_components p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have hu₁_norm : inner ℝ u₁ u₁ = Real.cosh (2 * tCoord p.ofWithMetric.1) := hcomp.1
  have hu₁₂_inner : inner ℝ u₁ u₂ = -Real.sinh (2 * tCoord p.ofWithMetric.1) := hcomp.2.2
  have hu_euc1 : ((toE2 u₁ 0) ^ 2 + (toE2 u₁ 1) ^ 2) *
      conformalFactor2D p.ofWithMetric.2.ofWithMetric =
      Real.cosh (2 * tCoord p.ofWithMetric.1) := by
    have h := hu₁_norm
    rw [conformalModel2D_inner] at h
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h
    linarith
  have hu_euc12 : ((toE2 u₁ 0) * (toE2 u₂ 0) + (toE2 u₁ 1) * (toE2 u₂ 1)) *
      conformalFactor2D p.ofWithMetric.2.ofWithMetric =
      -Real.sinh (2 * tCoord p.ofWithMetric.1) := by
    have h := hu₁₂_inner
    rw [conformalModel2D_inner] at h
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h
    linarith
  have hu1_sq_sum : conformalFactor2D p.ofWithMetric.2.ofWithMetric * (2 * (toE2 u₁ 0) ^ 2) =
      Real.cosh (2 * tCoord p.ofWithMetric.1) - Real.sinh (2 * tCoord p.ofWithMetric.1) := by
    rw [hu2_0, hu2_1] at hu_euc12; linarith
  have hθ_def : ∀ v : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2,
      conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 v = 2 * (toE2 v) 0 :=
    conformalParacomplex2D_leeFormTheta p.ofWithMetric.2
  have hθ2_eq_θ1 : conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 u₂ =
      conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 u₁ := by
    rw [hθ_def, hθ_def, hu2_0]
  have hθ_sq : (conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 u₁) ^ 2 =
      2 * (conformalFactor2D p.ofWithMetric.2.ofWithMetric)⁻¹ *
        (Real.cosh (2 * tCoord p.ofWithMetric.1) - Real.sinh (2 * tCoord p.ofWithMetric.1)) := by
    have hsq : (conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 u₁) ^ 2 =
        4 * (toE2 u₁ 0) ^ 2 := by rw [hθ_def]; ring
    rw [hsq]
    field_simp [hcpos]
    linarith
  exact ⟨hθ2_eq_θ1, hθ_sq⟩

private lemma ofE2_smul (y : ConformalModel2D) (c : ℝ) (w : E2) :
    ofE2 y (c • w) = c • ofE2 y w := rfl

private lemma conformal_leviCivita_leeSharp_at (y : ConformalModel2D)
    (v : TangentSpace 𝓘(ℝ, E2) y) :
    leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D
        (leeSharp conformalParacomplex2D) y v =
      (-(2 * Real.exp (-2 * y.ofWithMetric 0))) • conformalParacomplex2D.P y v := by
  have h := conformal_leviCivita_leeSharp_const y (toE2 v)
  rw [ofE2_toE2] at h
  rw [h, ofE2_smul]
  change (-(2 * Real.exp (-2 * y.ofWithMetric 0))) •
      ofE2 y (paracomplexLinear2D (toE2 v)) =
    (-(2 * Real.exp (-2 * y.ofWithMetric 0))) • conformalP y v
  rw [conformalP_apply]

section HypHorLiftHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private lemma hypHorLift_congr_at {Q : AlmostParacomplexMetricStructure J N}
    {A B : Π y : N, TangentSpace J y} {p : HypManifold Q}
    (h : A p.ofWithMetric.2 = B p.ofWithMetric.2) :
    hypHorLift A p = hypHorLift B p := by
  apply hyp_ext_tan <;> simp only [toHyp_hypHorLift, h]

private lemma hypHorLift_eq_ofHyp_at {Q : AlmostParacomplexMetricStructure J N}
    {A : Π y : N, TangentSpace J y} {p : HypManifold Q} {w : TangentSpace J p.ofWithMetric.2}
    (h : A p.ofWithMetric.2 = w) :
    hypHorLift A p = ofHyp p (0, w) := by
  apply hyp_ext_tan <;> simp only [toHyp_hypHorLift, toHyp_ofHyp, h]

private lemma hypHorLift_eq_smul_ofHyp_at {Q : AlmostParacomplexMetricStructure J N}
    {A : Π y : N, TangentSpace J y} {p : HypManifold Q}
    (c : ℝ) {w : TangentSpace J p.ofWithMetric.2}
    (h : A p.ofWithMetric.2 = c • w) :
    hypHorLift A p = c • ofHyp p (0, w) := by
  apply hyp_ext_tan <;>
    simp only [toHyp_hypHorLift, toHyp_smul, toHyp_ofHyp, Prod.smul_fst, Prod.smul_snd,
      smul_zero, h]

private lemma hypHorLift_eq_zero_at {Q : AlmostParacomplexMetricStructure J N}
    {A : Π y : N, TangentSpace J y} {p : HypManifold Q}
    (h : A p.ofWithMetric.2 = 0) :
    hypHorLift A p = 0 := by
  apply hyp_ext_tan <;> simp only [toHyp_hypHorLift, toHyp_zero, h]

private lemma hyp_leviCivita_hor_leeSharp {Q : AlmostParacomplexMetricStructure J N}
    [Fact (Module.finrank ℝ F = 2)]
    (p : HypManifold Q) (v : TangentSpace J p.ofWithMetric.2)
    (hPY : Q.P p.ofWithMetric.2 (leeSharp Q p.ofWithMetric.2) = leeSharp Q p.ofWithMetric.2)
    (c : ℝ)
    (hlc : ∀ (X : Π y : N, TangentSpace J y),
      ContMDiff J J.tangent ∞ (T% X) → X p.ofWithMetric.2 = v →
      leviCivitaConnection J N (leeSharp Q) p.ofWithMetric.2 (X p.ofWithMetric.2) =
        c • Q.P p.ofWithMetric.2 v) :
    leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift (leeSharp Q)) p
        (ofHyp p (0, v)) =
      c • ofHyp p (0, Q.P p.ofWithMetric.2 v) -
        inner ℝ (ofHyp p (0, v)) (hypHorLift (leeSharp Q) p) • hypXi p := by
  obtain ⟨X, hX, hXp⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v
  have hXlift : hypHorLift (Q := Q) X p = ofHyp p (0, v) := hypHorLift_eq_ofHyp_at hXp
  have hNabla := hyp_leviCivita_hor_hor Q hX (contMDiff_leeSharp Q) p
  have hPL_eq : hypHorLift (Q := Q) (fun z ↦ Q.P z (leeSharp Q z)) p =
      hypHorLift (leeSharp Q) p :=
    hypHorLift_congr_at hPY
  rw [hXlift, hPL_eq] at hNabla
  have hN' : hypHorLift (Q := Q) (fun y ↦ leviCivitaConnection J N (leeSharp Q) y (X y)) p =
      c • ofHyp p (0, Q.P p.ofWithMetric.2 v) :=
    hypHorLift_eq_smul_ofHyp_at c (hlc X hX hXp)
  have hzero : hypHorLift (Q := Q) (fun y ↦
      inner ℝ (ofHyp p (0, v)) (hypHorLift (leeSharp Q) p) • leeSharp Q y -
      inner ℝ (ofHyp p (0, v)) (hypHorLift (leeSharp Q) p) • Q.P y (leeSharp Q y)) p = 0 :=
    hypHorLift_eq_zero_at (by rw [hPY, sub_self])
  rw [hNabla, hN', hzero, smul_zero, add_zero]

end HypHorLiftHelpers

private lemma conformal_hyp_leviCivita_hor_leeSharp (p : HypManifold conformalParacomplex2D)
    (v : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2) :
    leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2)) (HypManifold conformalParacomplex2D)
        (hypHorLift (leeSharp conformalParacomplex2D)) p (ofHyp p (0, v)) =
      (-(2 * Real.exp (-2 * p.ofWithMetric.2.ofWithMetric 0))) •
          ofHyp p (0, conformalParacomplex2D.P p.ofWithMetric.2 v) -
        inner ℝ (ofHyp p (0, v)) (hypHorLift (leeSharp conformalParacomplex2D) p) • hypXi p := by
  have : Fact (Module.finrank ℝ E2 = 2) := ⟨E2_dim⟩
  exact hyp_leviCivita_hor_leeSharp p v (conformal_P_leeSharp_apply p.ofWithMetric.2)
    (-(2 * Real.exp (-2 * p.ofWithMetric.2.ofWithMetric 0)))
    (fun X _ hXp ↦ by rw [hXp]; exact conformal_leviCivita_leeSharp_at p.ofWithMetric.2 v)

private lemma conformal_hyp_leeSharp_grad_terms_of_basis
    (p : HypManifold conformalParacomplex2D)
    (B : PhiBasis3 (hypApapR conformalParacomplex2D) p) :
    let cInv := (conformalFactor2D p.ofWithMetric.2.ofWithMetric)⁻¹
    inner ℝ (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2))
        (HypManifold conformalParacomplex2D) (hypHorLift (leeSharp conformalParacomplex2D))
        p (B.e 1)) (B.e 1) = 0 ∧
    inner ℝ (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2))
        (HypManifold conformalParacomplex2D)
        (hypHorLift (fun y ↦ conformalParacomplex2D.P y (leeSharp conformalParacomplex2D y)))
        p (B.e 2)) (B.e 1) = -(2 * cInv) := by
  let u₁ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2 := (toHyp (B.e 1)).2
  let u₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2 := (toHyp (B.e 2)).2
  have hη1 : (toHyp (B.e 1)).1 = 0 := by have h := B.η_e1; rwa [hypApapR_η] at h
  have hη2 : (toHyp (B.e 2)).1 = 0 := by have h := B.η_e2; rwa [hypApapR_η] at h
  have hBe1 : B.e 1 = ofHyp p (0, u₁) :=
    hyp_ext_tan (hη1.trans (congrArg Prod.fst (toHyp_ofHyp p (0, u₁))).symm)
      (congrArg Prod.snd (toHyp_ofHyp p (0, u₁))).symm
  have hBe2 : B.e 2 = ofHyp p (0, u₂) :=
    hyp_ext_tan (hη2.trans (congrArg Prod.fst (toHyp_ofHyp p (0, u₂))).symm)
      (congrArg Prod.snd (toHyp_ofHyp p (0, u₂))).symm
  have hPu₁ : conformalParacomplex2D.P p.ofWithMetric.2 u₁ = u₂ := by
    have h1 := congrArg (fun v ↦ (toHyp v).2) B.φ_e1
    rw [hypApapR_φ] at h1; simpa [u₁, u₂] using h1
  have hPu₂ : conformalParacomplex2D.P p.ofWithMetric.2 u₂ = u₁ := by
    have h2 := congrArg (fun v ↦ (toHyp v).2) B.φ_e2
    rw [hypApapR_φ] at h2; simpa [u₁, u₂] using h2
  have hexp_inv : Real.exp (-2 * p.ofWithMetric.2.ofWithMetric 0) =
      (conformalFactor2D p.ofWithMetric.2.ofWithMetric)⁻¹ := by
    have he0 : Real.exp (-2 * p.ofWithMetric.2.ofWithMetric 0) *
        conformalFactor2D p.ofWithMetric.2.ofWithMetric = 1 := by
      simp only [conformalFactor2D_def, ← Real.exp_add]
      have h0 : -2 * p.ofWithMetric.2.ofWithMetric 0 +
          2 * p.ofWithMetric.2.ofWithMetric 0 = 0 := by ring
      rw [h0, Real.exp_zero]
    exact eq_inv_of_mul_eq_one_left he0
  have hxi : inner ℝ (hypXi p) (B.e 1) = 0 := by
    rw [hBe1, hypManifold_inner]; simp
  change inner ℝ _ (B.e 1) = 0 ∧ inner ℝ _ (B.e 1) = _
  refine ⟨?_, ?_⟩
  · rw [hBe1, conformal_hyp_leviCivita_hor_leeSharp p u₁, ← hBe1, hPu₁, ← hBe2]
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      B.inner_ne (by decide : (2 : Fin 3) ≠ 1), hxi, mul_zero, sub_self]
  · rw [conformal_P_leeSharp_eq_leeSharp, hBe2, conformal_hyp_leviCivita_hor_leeSharp p u₂,
      hPu₂, ← hBe1]
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      B.inner_self 1, hxi, mul_one, mul_zero, sub_zero, hexp_inv]

private lemma conformal_hyp_leeSharp_grad_terms (p : HypManifold conformalParacomplex2D)
    (e'₁ e'₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2)
    (hPe₁ : conformalParacomplex2D.P p.ofWithMetric.2 e'₁ = e'₂)
    (hPe₂ : conformalParacomplex2D.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    let cInv := (conformalFactor2D p.ofWithMetric.2.ofWithMetric)⁻¹
    inner ℝ (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2))
        (HypManifold conformalParacomplex2D) (hypHorLift (leeSharp conformalParacomplex2D))
        p (B.e 1)) (B.e 1) = 0 ∧
    inner ℝ (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2))
        (HypManifold conformalParacomplex2D)
        (hypHorLift (fun y ↦ conformalParacomplex2D.P y (leeSharp conformalParacomplex2D y)))
        p (B.e 2)) (B.e 1) = -(2 * cInv) :=
  conformal_hyp_leeSharp_grad_terms_of_basis p
    (hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂)

private theorem hypR1221_conformalParacomplex2D (p : HypManifold conformalParacomplex2D)
    (e'₁ e'₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2)
    (hPe₁ : conformalParacomplex2D.P p.ofWithMetric.2 e'₁ = e'₂)
    (hPe₂ : conformalParacomplex2D.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    hypR1221 conformalParacomplex2D (fun _ ↦ 0) p B = 1 := by
  have hg := conformal_hyp_leeSharp_grad_terms p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have ht := conformal_hypPhiBasis_theta_sq p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  dsimp only at hg ht
  obtain ⟨hTerm1, hTerm2⟩ := hg
  obtain ⟨hθ2_eq_θ1, hθ_sq⟩ := ht
  dsimp only
  rw [hypR1221_def]
  dsimp only
  rw [hTerm1, hTerm2, hθ2_eq_θ1]
  have hcs : Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
      Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  set ch := Real.cosh (2 * tCoord p.ofWithMetric.1)
  set sh := Real.sinh (2 * tCoord p.ofWithMetric.1)
  set cInv := (conformalFactor2D p.ofWithMetric.2.ofWithMetric)⁻¹
  set θ1 := conformalParacomplex2D.leeFormTheta p.ofWithMetric.2
    (toHyp ((hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂).e 1)).2
  calc 0 * ch + 1 + (1 / 2 : ℝ) * sh * (0 + -(2 * cInv)) +
        (1 / 2 : ℝ) * sh * (ch * θ1 + sh * θ1) * θ1
      = 1 - sh * cInv + (1 / 2 : ℝ) * sh * (ch + sh) * θ1 ^ 2 := by ring
    _ = 1 - sh * cInv + sh * cInv * (ch ^ 2 - sh ^ 2) := by rw [hθ_sq]; ring
    _ = 1 := by rw [hcs]; ring

/-- Concrete instantiation on Model B (`conformalParacomplex2D`, `k' = 0`, `𝒲₁ \ 𝒲₀`):
1. `(𝒮(𝒩), φ, ξ, η, g)` belongs strictly to `(ℱ₁ ⊕ ℱ₄) \ (ℱ₁ ∪ ℱ₄)` and is NOT para-Sasaki-like;
2. `hypR1221 = 1` identically in any adapted `φ`-basis;
3. `τ = -2` and `τ^* = 0` everywhere;
4. Both conclusions (2) and (3) of Theorem 3.4 fail on `conformalParacomplex2D` (witnessing
   necessity of the `𝒲₀` hypothesis via non-zero off-diagonal components `ρ_{01} = θ'₁`,
   `ρ_{02} = θ'₂`). -/
theorem hyp_conformalParacomplex2D_instance :
    IsInClassSet (hypApapR conformalParacomplex2D) {0, 3} ∧
    ¬ IsInClassSet (hypApapR conformalParacomplex2D) {3} ∧
    ¬ IsInClassSet (hypApapR conformalParacomplex2D) {0} ∧
    ¬ (hypApapR conformalParacomplex2D).IsParaSasakian ∧
    (∀ (p : HypManifold conformalParacomplex2D)
      (e'₁ e'₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2)
      (hPe₁ : conformalParacomplex2D.P p.ofWithMetric.2 e'₁ = e'₂)
      (hPe₂ : conformalParacomplex2D.P p.ofWithMetric.2 e'₂ = e'₁)
      (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
      (he₁₂ : inner ℝ e'₁ e'₂ = 0),
      let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
      hypR1221 conformalParacomplex2D (fun _ ↦ 0) p B = 1) ∧
    (∀ p : HypManifold conformalParacomplex2D,
      scalarCurv (I := 𝓘(ℝ).prod 𝓘(ℝ, E2)) p = -2 ∧
      starScalarCurv (hypApapR conformalParacomplex2D) p = 0) ∧
    (¬ ∀ (p : HypManifold conformalParacomplex2D)
        (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E2)) p),
        ricci p u v = -2 * (hypApapR conformalParacomplex2D).η p u *
          (hypApapR conformalParacomplex2D).η p v) ∧
    (¬ ∀ (p : HypManifold conformalParacomplex2D)
        (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E2)) p),
        starRicci (hypApapR conformalParacomplex2D) p u v =
          -(assocMetric (hypApapR conformalParacomplex2D) p u v -
            (hypApapR conformalParacomplex2D).η p u *
              (hypApapR conformalParacomplex2D).η p v)) := by
  have : Fact (Module.finrank ℝ E2 = 2) := ⟨E2_dim⟩
  have : Nonempty ConformalModel2D :=
    ⟨TauCeti.WithMetric.toWithMetric conformalMetric2D 0⟩
  have hcls := hyp_classification_F1_F4 conformalParacomplex2D
  have hps := hyp_isParaSasakian_iff conformalParacomplex2D
  have hth := hyp_w0_ricci_starRicci_iff conformalParacomplex2D conformalParacomplex2D_isSpaceForm2D
  have hcurv := hyp_curvature_properties conformalParacomplex2D conformalParacomplex2D_isSpaceForm2D
  refine ⟨hcls.1, fun hF4 ↦ conformalParacomplex2D_not_isW0 (hcls.2.1.mp hF4), hcls.2.2,
    fun hPS ↦ conformalParacomplex2D_not_isW0 (hps.mp hPS), ?_, ?_, ?_, ?_⟩
  · exact hypR1221_conformalParacomplex2D
  · intro p
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      conformalParacomplex2D.exists_orthonormalPBasis_of_dim_two E2_dim p.ofWithMetric.2
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hric := (hyp_ricci_starRicci_scalar conformalParacomplex2D
      conformalParacomplex2D_isSpaceForm2D p B).2.2.1
    rw [hypR1221_conformalParacomplex2D] at hric
    refine ⟨?_, hcurv.2 p⟩
    linarith
  · intro hric
    apply conformalParacomplex2D_not_isW0
    exact hth.1.mpr fun p u v ↦ by simpa using hric p u v
  · intro hsric
    apply conformalParacomplex2D_not_isW0
    exact hth.2.mpr fun p u v ↦ by simpa using hsric p u v

/-! ### Compiled Genuine-Carrier Counterexamples for `README.md#formalization-notes` -/

/-- Counterexample 1 (`README.md#formalization-notes` §1, `\eqref{Fi3}`, `main.tex:355,361`):
1. On `HypManifold flatParacomplex2D` (in `ℱ₄`, where `θ₀ = -2 ≠ 0`),
   `F_{110} = F_{220} = -1`, refuting the printed equality `λ = F_{110} = -F_{220}`; the general
   `ℱ₈` projection coefficient is `λ = (1/2)(F_{110} - F_{220}) = 0`.
2. On `ConeManifold flatParacomplex2D` at `t = 1` (in `ℱ₅`, where `θ^*_0 = -2 ≠ 0`),
   `F_{120} = F_{210} = -1`, refuting the printed equality `μ = F_{120} = -F_{210}`; the general
   `ℱ₉` projection coefficient is `μ = (1/2)(F_{120} - F_{210}) = 0`. -/
theorem erratum_Fi3_lambda_mu_counterexample :
    (∃ (p : HypManifold flatParacomplex2D)
      (B : PhiBasis3 (hypApapR flatParacomplex2D) p),
      fComp (hypApapR flatParacomplex2D) B 1 1 0 = -1 ∧
      fComp (hypApapR flatParacomplex2D) B 1 1 0 ≠
        -fComp (hypApapR flatParacomplex2D) B 2 2 0 ∧
      (1 / 2 : ℝ) * (fComp (hypApapR flatParacomplex2D) B 1 1 0 -
        fComp (hypApapR flatParacomplex2D) B 2 2 0) = 0) ∧
    (∃ (p : ConeManifold flatParacomplex2D)
      (B : PhiBasis3 (coneApapR flatParacomplex2D) p),
      fComp (coneApapR flatParacomplex2D) B 1 2 0 = -1 ∧
      fComp (coneApapR flatParacomplex2D) B 1 2 0 ≠
        -fComp (coneApapR flatParacomplex2D) B 2 1 0 ∧
      (1 / 2 : ℝ) * (fComp (coneApapR flatParacomplex2D) B 1 2 0 -
        fComp (coneApapR flatParacomplex2D) B 2 1 0) = 0) := by
  have : Fact (Module.finrank ℝ E2 = 2) := ⟨E2_dim⟩
  let t₀ : RPos := ⟨1, zero_lt_one⟩
  constructor
  · let p : HypManifold flatParacomplex2D :=
      TauCeti.WithMetric.toWithMetric (HypMetric flatParacomplex2D) (t₀, 0)
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      flatParacomplex2D.exists_orthonormalPBasis_of_dim_two E2_dim p.ofWithMetric.2
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hf := (hyp_fComp_and_leeForms flatParacomplex2D p B).1
    have h110 : fComp (hypApapR flatParacomplex2D) B 1 1 0 = -1 := by rw [hf]; simp
    have h220 : fComp (hypApapR flatParacomplex2D) B 2 2 0 = -1 := by rw [hf]; simp
    refine ⟨p, B, h110, ?_, ?_⟩ <;> rw [h110, h220] <;> norm_num
  · let p : ConeManifold flatParacomplex2D :=
      TauCeti.WithMetric.toWithMetric (ConeMetric flatParacomplex2D) (t₀, 0)
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      flatParacomplex2D.exists_orthonormalPBasis_of_dim_two E2_dim p.ofWithMetric.2
    let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hη1 : (toCone (B.e 1)).1 = 0 := by have h := B.η_e1; rwa [coneApapR_η] at h
    have hη2 : (toCone (B.e 2)).1 = 0 := by have h := B.η_e2; rwa [coneApapR_η] at h
    have hBe1_hor : B.e 1 = ofCone p (0, (toCone (B.e 1)).2) :=
      cone_ext_tan (hη1.trans (congrArg Prod.fst (toCone_ofCone p (0, (toCone (B.e 1)).2))).symm)
        (congrArg Prod.snd (toCone_ofCone p (0, (toCone (B.e 1)).2))).symm
    have hBe2_hor : B.e 2 = ofCone p (0, (toCone (B.e 2)).2) :=
      cone_ext_tan (hη2.trans (congrArg Prod.fst (toCone_ofCone p (0, (toCone (B.e 2)).2))).symm)
        (congrArg Prod.snd (toCone_ofCone p (0, (toCone (B.e 2)).2))).symm
    let u₁ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2 := (toCone (B.e 1)).2
    let u₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2 := (toCone (B.e 2)).2
    obtain ⟨X₁, hX₁, hX₁p⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E2) E2 ∞ u₁
    obtain ⟨X₂, hX₂, hX₂p⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E2) E2 ∞ u₂
    have hBe1 : B.e 1 = coneHorLift X₁ p := by
      rw [hBe1_hor]; apply cone_ext_tan <;> simp [u₁, hX₁p]
    have hBe2 : B.e 2 = coneHorLift X₂ p := by
      rw [hBe2_hor]; apply cone_ext_tan <;> simp [u₂, hX₂p]
    have hBe0 : B.e 0 = coneXi p := B.e0_eq_ξ.trans (coneApapR_ξ _ p)
    have ht1 : tCoord p.ofWithMetric.1 = 1 := rfl
    have h120 : fComp (coneApapR flatParacomplex2D) B 1 2 0 = -1 := by
      rw [fComp_def, hBe1, hBe2, hBe0,
        tensorFPt_eq_tensorF (coneApapR flatParacomplex2D) _ (contMDiff_coneHorLift hX₂) p,
        (cone_tensorF_components hX₁ hX₂ p 0).2.1, ← hBe1, ← hBe2, ← coneApapR_φ, B.φ_e2,
        B.inner_self 1, ht1]
      norm_num
    have h210 : fComp (coneApapR flatParacomplex2D) B 2 1 0 = -1 := by
      rw [fComp_def, hBe1, hBe2, hBe0,
        tensorFPt_eq_tensorF (coneApapR flatParacomplex2D) _ (contMDiff_coneHorLift hX₁) p,
        (cone_tensorF_components hX₂ hX₁ p 0).2.1, ← hBe1, ← hBe2, ← coneApapR_φ, B.φ_e1,
        B.inner_self 2, ht1]
      norm_num
    refine ⟨p, B, h120, ?_, ?_⟩ <;> rw [h120, h210] <;> norm_num

/-- Counterexample 2 (`README.md#formalization-notes` §2, `\eqref{Fijk14}`, `main.tex:918`):
On `HypManifold flatParacomplex2D`, `F^4(e₂, e₁, e₂) = 0 ≠ -1 = (1/2) θ₀` (refuting the printed
`F^4_{212} = (1/2) θ₀`, which was a typographical error for `F^4_{220} = (1/2) θ₀`). -/
theorem erratum_Fijk14_counterexample :
    ∃ (p : HypManifold flatParacomplex2D)
      (B : PhiBasis3 (hypApapR flatParacomplex2D) p),
      gmgComponent3D (hypApapR flatParacomplex2D) B 3 (B.e 2) (B.e 1) (B.e 2) = 0 ∧
      (1 / 2 : ℝ) * leeFormTheta3 (hypApapR flatParacomplex2D) p (B.e 0) = -1 ∧
      gmgComponent3D (hypApapR flatParacomplex2D) B 3 (B.e 2) (B.e 1) (B.e 2) ≠
        (1 / 2 : ℝ) * leeFormTheta3 (hypApapR flatParacomplex2D) p (B.e 0) ∧
      gmgComponent3D (hypApapR flatParacomplex2D) B 3 (B.e 2) (B.e 2) (B.e 0) =
        (1 / 2 : ℝ) * leeFormTheta3 (hypApapR flatParacomplex2D) p (B.e 0) := by
  have : Fact (Module.finrank ℝ E2 = 2) := ⟨E2_dim⟩
  let t₀ : RPos := ⟨1, zero_lt_one⟩
  let p : HypManifold flatParacomplex2D :=
    TauCeti.WithMetric.toWithMetric (HypMetric flatParacomplex2D) (t₀, 0)
  obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
    flatParacomplex2D.exists_orthonormalPBasis_of_dim_two E2_dim p.ofWithMetric.2
  let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have hl := hyp_fComp_and_leeForms flatParacomplex2D p B
  have h212 : gmgComponent3D (hypApapR flatParacomplex2D) B 3 (B.e 2) (B.e 1) (B.e 2) = 0 := by
    simp [gmgComponent3D_def, PhiBasis3.coord_def, B.inner_ne (by decide : (2 : Fin 3) ≠ 0),
      B.inner_ne (by decide : (1 : Fin 3) ≠ 0)]
  have hθ0 : (1 / 2 : ℝ) * leeFormTheta3 (hypApapR flatParacomplex2D) p (B.e 0) = -1 := by
    rw [hl.2.1]; norm_num
  have h220 : gmgComponent3D (hypApapR flatParacomplex2D) B 3 (B.e 2) (B.e 2) (B.e 0) =
      (1 / 2 : ℝ) * leeFormTheta3 (hypApapR flatParacomplex2D) p (B.e 0) := by
    simp only [gmgComponent3D_def, PhiBasis3.coord_def, B.inner_self,
      B.inner_ne (by decide : (2 : Fin 3) ≠ 1), B.inner_ne (by decide : (2 : Fin 3) ≠ 0),
      B.inner_ne (by decide : (0 : Fin 3) ≠ 1), B.inner_ne (by decide : (0 : Fin 3) ≠ 2),
      hl.1, hl.2.1]
    norm_num
  exact ⟨p, B, h212, hθ0, by linarith, h220⟩

private lemma erratum_S_Rijkl_counterexample_aux :
    Real.exp (-2) < Real.sinh 2 := by
  rw [Real.sinh_eq]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp2_gt : 4 < Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hexp_neg_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Counterexample 3 (`README.md#formalization-notes` §3, `\eqref{S-Rijkl}`, `main.tex:939`):
At `x = 0 ∈ ConformalModel2D` and `t = 1` on `HypManifold conformalParacomplex2D` with the
orthonormal `P`-basis `e'₁ = (1/√2)(e2_0 + e2_1)`, `e'₂ = (1/√2)(e2_0 - e2_1)`, the actual
curvature component is `R(e₁, e₂, e₂, e₁) = 1`, whereas the printed formula
`k' cosh(2t) + 1 + (1/2) sinh(2t) {g(∇_{e₁} θ'♯, e₁) + g(∇_{e₂} P θ'♯, e₁)} + (1/2) θ'₁ θ'₂`
equals `1 - sinh(2) + exp(-2) ≠ 1`. -/
theorem erratum_S_Rijkl_counterexample :
    ∃ (p : HypManifold conformalParacomplex2D)
      (B : PhiBasis3 (hypApapR conformalParacomplex2D) p),
      let r1221 := (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2))
        (HypManifold conformalParacomplex2D)).riemannCurvatureTensor p
        (B.e 1) (B.e 2) (B.e 2) (B.e 1)
      let θ1 := conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
      let θ2 := conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
      let printedR1221 := 0 * Real.cosh (2 * tCoord p.ofWithMetric.1) + 1 +
        (1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1) *
          (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2))
              (HypManifold conformalParacomplex2D) (hypHorLift (leeSharp conformalParacomplex2D))
              p (B.e 1)) (B.e 1) +
            inner ℝ (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2))
              (HypManifold conformalParacomplex2D)
              (hypHorLift (fun y ↦ conformalParacomplex2D.P y
                (leeSharp conformalParacomplex2D y))) p (B.e 2)) (B.e 1)) +
        (1 / 2 : ℝ) * θ1 * θ2
      r1221 = 1 ∧ printedR1221 ≠ r1221 := by
  have : Fact (Module.finrank ℝ E2 = 2) := ⟨E2_dim⟩
  let t₀ : RPos := ⟨1, zero_lt_one⟩
  let x₀ : ConformalModel2D := TauCeti.WithMetric.toWithMetric conformalMetric2D 0
  let p : HypManifold conformalParacomplex2D :=
    TauCeti.WithMetric.toWithMetric (HypMetric conformalParacomplex2D) (t₀, x₀)
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_sq : s * s = (1 / 2 : ℝ) := by
    dsimp only [s]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hcf0 : conformalFactor2D x₀.ofWithMetric = 1 := by
    simp [x₀, conformalFactor2D_def]
  have he10 : inner ℝ e2_1 e2_0 = 0 := (real_inner_comm _ _).trans inner_e2_0_e2_1
  let e'₁ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2 := ofE2 x₀ (s • (e2_0 + e2_1))
  let e'₂ : TangentSpace 𝓘(ℝ, E2) p.ofWithMetric.2 := ofE2 x₀ (s • (e2_0 - e2_1))
  have hPe₁ : conformalParacomplex2D.P p.ofWithMetric.2 e'₁ = e'₂ := by
    change conformalP x₀ (ofE2 x₀ (s • (e2_0 + e2_1))) = ofE2 x₀ (s • (e2_0 - e2_1))
    rw [conformalP_apply, toE2_ofE2, map_smul, map_add, paracomplexLinear2D_e2_0,
      paracomplexLinear2D_e2_1, ← sub_eq_add_neg]
  have hPe₂ : conformalParacomplex2D.P p.ofWithMetric.2 e'₂ = e'₁ := by
    change conformalP x₀ (ofE2 x₀ (s • (e2_0 - e2_1))) = ofE2 x₀ (s • (e2_0 + e2_1))
    rw [conformalP_apply, toE2_ofE2, map_smul, map_sub, paracomplexLinear2D_e2_0,
      paracomplexLinear2D_e2_1, sub_neg_eq_add]
  have he₁₁ : inner ℝ e'₁ e'₁ = 1 := by
    change inner ℝ (ofE2 x₀ (s • (e2_0 + e2_1))) (ofE2 x₀ (s • (e2_0 + e2_1))) = 1
    rw [conformalModel2D_inner, toE2_ofE2]
    rw [hcf0, one_mul, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, inner_add_right, inner_e2_0_e2_0, inner_e2_1_e2_1, inner_e2_0_e2_1,
      he10]
    linarith [hs_sq]
  have he₂₂ : inner ℝ e'₂ e'₂ = 1 := by
    change inner ℝ (ofE2 x₀ (s • (e2_0 - e2_1))) (ofE2 x₀ (s • (e2_0 - e2_1))) = 1
    rw [conformalModel2D_inner, toE2_ofE2]
    rw [hcf0, one_mul, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, inner_sub_right, inner_e2_0_e2_0, inner_e2_1_e2_1, inner_e2_0_e2_1,
      he10]
    linarith [hs_sq]
  have he₁₂ : inner ℝ e'₁ e'₂ = 0 := by
    change inner ℝ (ofE2 x₀ (s • (e2_0 + e2_1))) (ofE2 x₀ (s • (e2_0 - e2_1))) = 0
    rw [conformalModel2D_inner, toE2_ofE2]
    change conformalFactor2D x₀.ofWithMetric *
      inner ℝ (s • (e2_0 + e2_1)) (s • (e2_0 - e2_1)) = 0
    rw [hcf0, one_mul, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_right, inner_sub_right, inner_e2_0_e2_0, inner_e2_1_e2_1, inner_e2_0_e2_1,
      he10]
    ring
  let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have hg := conformal_hyp_leeSharp_grad_terms p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have ht := conformal_hypPhiBasis_theta_sq p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  dsimp only at hg ht
  obtain ⟨hT1, hT2⟩ := hg
  obtain ⟨hθ2_eq_θ1, hθ_sq⟩ := ht
  have hR_true : (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, E2))
      (HypManifold conformalParacomplex2D)).riemannCurvatureTensor p
      (B.e 1) (B.e 2) (B.e 2) (B.e 1) = 1 := by
    rw [hyp_riemannCurvatureTensor_phiBasis conformalParacomplex2D
        conformalParacomplex2D_isSpaceForm2D p B 1 2 2 1, hypRiemannComp_1_2_2_1]
    exact hypR1221_conformalParacomplex2D p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  refine ⟨p, B, hR_true, ?_⟩
  rw [hR_true, hT1, hT2, hθ2_eq_θ1]
  have ht2 : tCoord (p.ofWithMetric.1) = 1 := rfl
  have hcfp : conformalFactor2D p.ofWithMetric.2.ofWithMetric = 1 := hcf0
  have h21 : (2 : ℝ) * 1 = 2 := mul_one 2
  rw [hcfp, inv_one, ht2, h21] at hθ_sq ⊢
  intro heq
  have hθ_sq' : (1 / 2 : ℝ) *
        conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2 *
        conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2 =
      Real.cosh 2 - Real.sinh 2 := by
    rw [mul_assoc, ← sq]
    have hsq : conformalParacomplex2D.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2 ^ 2 =
        2 * (Real.cosh 2 - Real.sinh 2) := hθ_sq
    rw [hsq]
    ring
  dsimp only [B] at heq hθ_sq'
  rw [hθ_sq'] at heq
  have h0 : (Real.cosh 2 - Real.sinh 2) - Real.sinh 2 = 0 := by linarith [heq]
  have hexp_neg2 : Real.cosh 2 - Real.sinh 2 = Real.exp (-2) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [hexp_neg2] at h0
  linarith [erratum_S_Rijkl_counterexample_aux]

end ConcreteModels

end Papers.arxiv_2104_11053
