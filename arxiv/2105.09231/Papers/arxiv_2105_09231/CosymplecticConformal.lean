module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punam Gupta, "On Cosymplectic Conformal
   Connections", arXiv:2105.09231 (v1), https://arxiv.org/abs/2105.09231. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09231.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Cosymplectic Conformal Connections (Section 3)

Formalization of Section 3 (`Equations (3.1)–(3.15)` and `Propositions 3.1–3.2`) of
`arXiv:2105.09231v1` (*On Cosymplectic Conformal Connections* by Punam Gupta), together with
smoothness (`ContMDiffCovariantDerivative`) of `cosymplecticAffineConnection` and
`cosymplecticConformalConnection`, a `3`-dimensional counterexample on `standardCosymplecticR3`
showing necessity of `4 ≤ dim M`, and a non-trivial `5`-dimensional/linear witness `p(x) = x₀`.

## Main declarations

- `Papers.arxiv_2105_09231.contMDiffCovariantDerivative_cosymplecticAffineConnection`,
  `Papers.arxiv_2105_09231.contMDiffCovariantDerivative_cosymplecticConformalConnection`:
  smoothness of the affine and cosymplectic conformal connections.
- `Papers.arxiv_2105_09231.cosymplecticAffineConnection_derivBilinearTensor_rescaledMetric`,
  `Papers.arxiv_2105_09231.cosymplecticAffineConnection_torsion`,
  `Papers.arxiv_2105_09231.eq_cosymplecticAffineConnection_of_metric_torsion`:
  Koszul characterization (`Equations (3.1)–(3.3)`).
- `Papers.arxiv_2105_09231.covDerivPhiOf_cosymplecticAffineConnection`,
  `Papers.arxiv_2105_09231.cosymplecticAffineConnection_ξ`,
  `Papers.arxiv_2105_09231.contraction_covDerivPhiOf_eq_zero`: covariant derivatives of `φ` and
  `ξ` (`Equation (3.4)`) and the repaired contraction (`Equation (3.6)`).
- `Papers.arxiv_2105_09231.proposition_3_1`,
  `Papers.arxiv_2105_09231.cosymplecticConformalConnection_satisfiesContactConformalConditions`,
  `Papers.arxiv_2105_09231.proposition_3_2`: uniqueness, existence, and horizontal metric
  compatibility (`Propositions 3.1` and `3.2`).
- `Papers.arxiv_2105_09231.counterexample_3d_cosymplectic_conformal`,
  `Papers.arxiv_2105_09231.nontrivial_cosymplecticConformalConnection_witness`: `3`-dimensional
  counterexample on `standardCosymplecticR3` and non-trivial `p(x) = x₀` witness on
  `flatCosymplectic5`.
-/

public section

open Bundle CovariantDerivative TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

section Helpers

private theorem mdifferentiableAt_exp_two_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {p : M → ℝ} {x : M} (hp : MDiffAt p x) :
    MDiffAt (fun y ↦ Real.exp (2 * p y)) x := by
  have hexp : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (2 * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  exact ((hexp.differentiable one_ne_zero _).mdifferentiableAt).comp x hp

private theorem mvfderiv_exp_two_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {p : M → ℝ} {x : M} (hp : MDiffAt p x) (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.exp (2 * p y)) x w =
      2 * Real.exp (2 * p x) * mvfderiv I p x w := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * p x)) (p x) := by
    simpa [mul_comm] using ((hasDerivAt_id (p x)).const_mul 2).exp
  have hcomp := (hd.hasFDerivAt.hasMFDerivAt.comp x hp.hasMFDerivAt).mfderiv
  let f' : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.exp (2 * p x))
  let g' : TangentSpace I x →L[ℝ] ℝ := mvfderiv I p x
  have hcomp' : mfderiv I 𝓘(ℝ) (fun y ↦ Real.exp (2 * p y)) x = f'.comp g' := hcomp
  have hw := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w) hcomp'
  have hf' (r : ℝ) : f' r = r * (2 * Real.exp (2 * p x)) := by
    simp [f', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact (hw.trans (hf' (g' w))).trans (mul_comm _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_inner_bundle
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ⟪U x, V x⟫) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hV

private theorem mdiffAt_inner_bundle
    {U V : Π x : M, TangentSpace I x} {x : M}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    MDiffAt (fun y ↦ ⟪U y, V y⟫) x :=
  TauCeti.Manifold.mdifferentiableAt_inner hU hV

variable [FiniteDimensional ℝ E]

private theorem mdifferentiableAt_rescaledMetricCLM
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ rescaledMetricCLM p y (σ y) (τ y)) x := by
  intro σ τ hσ hτ
  have hfun : (fun y ↦ rescaledMetricCLM p y (σ y) (τ y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪σ y, τ y⟫ :=
    funext fun y ↦ rescaledMetricCLM_apply p y (σ y) (τ y)
  rw [hfun]
  have hp' : MDiffAt p x := hp.contMDiffAt.mdifferentiableAt (by simp)
  exact (mdifferentiableAt_exp_two_mul hp').mul (mdiffAt_inner_bundle hσ hτ)

private theorem mdifferentiableAt_rescaledHorizMetricCLM
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ rescaledHorizMetricCLM S p y (σ y) (τ y)) x := by
  intro σ τ hσ hτ
  have hfun : (fun y ↦ rescaledHorizMetricCLM S p y (σ y) (τ y)) =
      fun y ↦ Real.exp (2 * p y) * (⟪σ y, τ y⟫ - ⟪σ y, S.ξ y⟫ * ⟪τ y, S.ξ y⟫) := by
    funext y
    simp only [rescaledHorizMetricCLM_apply, horizInner_apply, S.inner_ξ_right]
  rw [hfun]
  have hp' : MDiffAt p x := hp.contMDiffAt.mdifferentiableAt (by simp)
  have hξ' : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  exact (mdifferentiableAt_exp_two_mul hp').mul
    ((mdiffAt_inner_bundle hσ hτ).sub
      ((mdiffAt_inner_bundle hσ hξ').mul (mdiffAt_inner_bundle hτ hξ')))

private theorem contMDiff_cosymplecticAffineOneForm_apply
    (S : AlmostContactMetricStructure I M) {P Q σ X : Π x : M, TangentSpace I x}
    (hP : CMDiff ∞ (T% P)) (hQ : CMDiff ∞ (T% Q))
    (hσ : CMDiff ∞ (T% σ)) (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ cosymplecticAffineOneForm S P Q x (σ x) (X x)) := by
  have hPσ := contMDiff_inner_bundle hP hσ
  have hPX := contMDiff_inner_bundle hP hX
  have hQσ := contMDiff_inner_bundle hQ hσ
  have hQX := contMDiff_inner_bundle hQ hX
  have hXσ := contMDiff_inner_bundle hX hσ
  have hηX := S.contMDiff_η_apply hX
  have hησ := S.contMDiff_η_apply hσ
  have hφX : CMDiff ∞ (T% fun x ↦ S.φ x (X x)) :=
    (S.contMDiff_φ_apply hX).congr fun x ↦ by simp [S.φ_def]
  have hφσ : CMDiff ∞ (T% fun x ↦ S.φ x (σ x)) :=
    (S.contMDiff_φ_apply hσ).congr fun x ↦ by simp [S.φ_def]
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ.congr fun x ↦ by simp [S.ξ_def]
  have hφXσ := contMDiff_inner_bundle hφX hσ
  have hprojX : CMDiff ∞ (T% fun x ↦ horizProj S x (X x)) :=
    (hX.sub_section (hηX.smul_section hξ)).congr fun x ↦ by simp [horizProj_apply]
  have hprojσ : CMDiff ∞ (T% fun x ↦ horizProj S x (σ x)) :=
    (hσ.sub_section (hησ.smul_section hξ)).congr fun x ↦ by simp [horizProj_apply]
  have hhor := hXσ.sub (hηX.mul hησ)
  refine (((((hPσ.smul_section hprojX).add_section (hPX.smul_section hprojσ)).sub_section
    (hhor.smul_section hP)).add_section (hQσ.smul_section hφX)).add_section
    (hQX.smul_section hφσ)).sub_section (hφXσ.smul_section hQ) |>.congr fun x ↦ ?_
  simp [cosymplecticAffineOneForm_apply, horizInner_apply, phiForm_apply]

end Helpers

/-! ### Smoothness (`ContMDiffCovariantDerivative`) -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffCovariantDerivative_addOneForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : ContMDiffCovariantDerivative cov ∞]
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hA : ∀ ⦃σ X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% σ) → CMDiff ∞ (T% X) →
      CMDiff ∞ (T% fun x ↦ A x (σ x) (X x))) :
    ContMDiffCovariantDerivative (cov.addOneForm A) ∞ := by
  rw [← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
  refine ⟨fun {σ} hσ ↦ ?_⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (hσ.of_le le_self_add)
  have hcovσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (cov σ x)) :=
    contMDiffOn_univ.mp (hcov.contMDiff.contMDiff (by simpa using hσ))
  have hAσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (A x (σ x))) :=
    (contMDiff_hom_iff (I := I) (M := M) (fun x ↦ A x (σ x))).mpr fun X hX ↦ hA hσ' hX
  exact (hcovσ.add_section hAσ).contMDiffOn

omit [T2Space M] in
private theorem contMDiff_mgradient_infty {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    CMDiff ∞ (T% (mgradient I p)) := by
  have hp' : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) p := by simpa using hp
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using inferInstanceAs (IsManifold I ∞ M)
  exact contMDiff_mgradient (I := I) (n := ∞) hp'

/-- Smoothness (`ContMDiffCovariantDerivative`) of `cosymplecticAffineConnection S p q`
when `p` and `q` are `C^∞`. -/
theorem contMDiffCovariantDerivative_cosymplecticAffineConnection
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} {q : Π x : M, TangentSpace I x}
    (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hq : CMDiff ∞ (T% q)) :
    ContMDiffCovariantDerivative (cosymplecticAffineConnection S p q) ∞ := by
  rw [cosymplecticAffineConnection_def]
  exact contMDiffCovariantDerivative_addOneForm (leviCivitaConnection I M)
    (cosymplecticAffineOneForm S (mgradient I p) q) fun {σ X} hσ hX ↦
      contMDiff_cosymplecticAffineOneForm_apply S (contMDiff_mgradient_infty hp) hq hσ hX

/-- Smoothness (`ContMDiffCovariantDerivative`) of `cosymplecticConformalConnection S p`
when `p` is `C^∞`. -/
theorem contMDiffCovariantDerivative_cosymplecticConformalConnection
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ContMDiffCovariantDerivative (cosymplecticConformalConnection S p) ∞ := by
  rw [cosymplecticConformalConnection_def]
  have hq : CMDiff ∞ (T% fun x ↦ cosymplecticGradQ S p x) :=
    (S.contMDiff_φ_apply (contMDiff_mgradient_infty hp)).congr fun x ↦ by
      simp [cosymplecticGradQ_apply, S.φ_def]
  exact contMDiffCovariantDerivative_cosymplecticAffineConnection S hp hq

end Smoothness

/-! ### Equations `(3.1)–(3.3)`: Koszul Characterization of `cosymplecticAffineConnection` -/

section KoszulCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_cosymplecticAffineOneForm
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x)
    (x : M) (y₀ x₀ z : TangentSpace I x) :
    ⟪cosymplecticAffineOneForm S P Q x y₀ x₀, z⟫ =
      ⟪P x, y₀⟫ * horizInner S x x₀ z + ⟪P x, x₀⟫ * horizInner S x y₀ z -
        horizInner S x x₀ y₀ * ⟪P x, z⟫ +
        ⟪Q x, y₀⟫ * phiForm S x x₀ z + ⟪Q x, x₀⟫ * phiForm S x y₀ z -
        phiForm S x x₀ y₀ * ⟪Q x, z⟫ := by
  simp only [cosymplecticAffineOneForm_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, horizProj_apply, S.inner_ξ_left, horizInner_apply, phiForm_apply]

/-- **Equation `(3.1)` converse**: `cosymplecticAffineConnection S p q` satisfies
`D_k(e^{2p} g_{ji}) = 2 e^{2p} p_k η_j η_i` for any smooth `p` and arbitrary `q`. -/
theorem cosymplecticAffineConnection_derivBilinearTensor_rescaledMetric
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (q : Π x : M, TangentSpace I x) (x : M) (u v w : TangentSpace I x) :
    (cosymplecticAffineConnection S p q).derivBilinearTensor (rescaledMetricCLM p) x u v w =
      2 * Real.exp (2 * p x) * mvfderiv I p x w * S.η x u * S.η x v := by
  obtain ⟨Y, hY, hYu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, hZv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hp' : MDiffAt p x := hp.contMDiffAt.mdifferentiableAt (by simp)
  have hexp : MDiffAt (fun y ↦ Real.exp (2 * p y)) x := mdifferentiableAt_exp_two_mul hp'
  have hYZ_in : MDiffAt (fun y ↦ ⟪Y y, Z y⟫) x := mdiffAt_inner_bundle hYd hZd
  have hfun : (fun y ↦ rescaledMetricCLM p y (Y y) (Z y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪Y y, Z y⟫ :=
    funext fun y ↦ rescaledMetricCLM_apply p y (Y y) (Z y)
  obtain ⟨W, _, hWw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    W hYd hZd
  rw [← hYu, ← hZv, (cosymplecticAffineConnection S p q).derivBilinearTensor_apply
    (mdifferentiableAt_rescaledMetricCLM hp x) hYd hZd w, hfun, mvfderiv_fun_mul hexp hYZ_in]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_exp_two_mul hp', rescaledMetricCLM_apply,
    cosymplecticAffineConnection_apply, inner_add_left, inner_add_right, hYu, hZv]
  dsimp only at hm
  rw [hWw, hYu, hZv] at hm
  rw [hm, inner_cosymplecticAffineOneForm, inner_mgradient, inner_mgradient, inner_mgradient]
  have hphi : phiForm S x v u = -phiForm S x u v := by
    rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]
  rw [real_inner_comm (cosymplecticAffineOneForm _ _ _ _ v w) u,
    inner_cosymplecticAffineOneForm, hphi, inner_mgradient, inner_mgradient, inner_mgradient]
  simp only [horizInner_apply]
  rw [real_inner_comm u v]
  ring

/-- **Equation `(3.2)` converse**: `cosymplecticAffineConnection S p q` has torsion
`T(u, v) = -2 φ_{ji} q^h`. -/
theorem cosymplecticAffineConnection_torsion
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (q : Π x : M, TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    (cosymplecticAffineConnection S p q).torsion x u v = -(2 * phiForm S x u v) • q x := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have htor_lc : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) -
      mlieBracket I X Y x = 0 := by
    have h0 := (leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (torsion_leviCivitaConnection_eq_zero I (M := M)) hXd hYd
    rw [h0, sub_self]
  rw [← hXu, ← hYv, (cosymplecticAffineConnection S p q).torsion_apply hXd hYd]
  simp only [cosymplecticAffineConnection_apply, hXu, hYv]
  have hdiff : leviCivitaConnection I M Y x u +
      cosymplecticAffineOneForm S (mgradient I p) q x v u -
      (leviCivitaConnection I M X x v +
        cosymplecticAffineOneForm S (mgradient I p) q x u v) -
      mlieBracket I X Y x =
      cosymplecticAffineOneForm S (mgradient I p) q x v u -
        cosymplecticAffineOneForm S (mgradient I p) q x u v := by
    rw [hXu, hYv] at htor_lc
    rw [← zero_add (cosymplecticAffineOneForm S (mgradient I p) q x v u - _), ← htor_lc]
    module
  rw [hdiff, cosymplecticAffineOneForm_apply, cosymplecticAffineOneForm_apply]
  have hhi : horizInner S x u v = horizInner S x v u := by
    simp [horizInner_apply, real_inner_comm, mul_comm]
  have hphi : phiForm S x v u = -phiForm S x u v := by
    rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]
  rw [hhi, hphi]
  module

/-- **Koszul derivation (`Equation (3.3)`)**: on any almost contact metric manifold `(M, S)` with
smooth `p`, any affine connection `cov` satisfying `(3.1)` and `(3.2)` agrees with
`cosymplecticAffineConnection S p q` on every differentiable vector field (hence `difference = 0`).
-/
theorem eq_cosymplecticAffineConnection_of_metric_torsion
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {q : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hmetric : ∀ (x : M) (u v w : TangentSpace I x),
      cov.derivBilinearTensor (rescaledMetricCLM p) x u v w =
        2 * Real.exp (2 * p x) * mvfderiv I p x w * S.η x u * S.η x v)
    (htorsion : ∀ (x : M) (u v : TangentSpace I x),
      cov.torsion x u v = -(2 * phiForm S x u v) • q x) :
    (∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
        cov Y x = cosymplecticAffineConnection S p q Y x) ∧
      cov.difference (cosymplecticAffineConnection S p q) = 0 := by
  have hp' : ∀ x, MDiffAt p x := fun x ↦ hp.contMDiffAt.mdifferentiableAt (by simp)
  have hmetric_rel : ∀ (x : M) {U V W : Π y : M, TangentSpace I y},
      MDiffAt (T% U) x → MDiffAt (T% V) x → MDiffAt (T% W) x →
      ⟪cov V x (U x) - leviCivitaConnection I M V x (U x), W x⟫ +
        ⟪V x, cov W x (U x) - leviCivitaConnection I M W x (U x)⟫ =
      2 * mvfderiv I p x (U x) * horizInner S x (V x) (W x) := by
    intro x U V W hU hV hW
    have hm := hmetric x (V x) (W x) (U x)
    have hfun : (fun y ↦ rescaledMetricCLM p y (V y) (W y)) =
        fun y ↦ Real.exp (2 * p y) * ⟪V y, W y⟫ :=
      funext fun y ↦ rescaledMetricCLM_apply p y (V y) (W y)
    have hexp : MDiffAt (fun y ↦ Real.exp (2 * p y)) x := mdifferentiableAt_exp_two_mul (hp' x)
    rw [cov.derivBilinearTensor_apply (mdifferentiableAt_rescaledMetricCLM hp x) hV hW (U x),
      hfun, mvfderiv_fun_mul hexp (mdiffAt_inner_bundle hV hW)] at hm
    simp only [rescaledMetricCLM_apply, add_apply, smul_apply, smul_eq_mul,
      mvfderiv_exp_two_mul (hp' x)] at hm
    have hmc := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      U hV hW
    dsimp only at hmc
    rw [hmc] at hm
    have hexp_pos : (0 : ℝ) < Real.exp (2 * p x) := Real.exp_pos _
    have hscaled : Real.exp (2 * p x) *
        (⟪cov V x (U x) - leviCivitaConnection I M V x (U x), W x⟫ +
          ⟪V x, cov W x (U x) - leviCivitaConnection I M W x (U x)⟫ -
          2 * mvfderiv I p x (U x) * horizInner S x (V x) (W x)) = 0 := by
      rw [horizInner_apply]
      simp only [inner_sub_left, inner_sub_right]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left hexp_pos.ne')
  have htor_rel : ∀ (x : M) {U V : Π y : M, TangentSpace I y},
      MDiffAt (T% U) x → MDiffAt (T% V) x →
      (cov V x (U x) - leviCivitaConnection I M V x (U x)) -
        (cov U x (V x) - leviCivitaConnection I M U x (V x)) =
      -(2 * phiForm S x (U x) (V x)) • q x := by
    intro x U V hU hV
    have h1 := cov.torsion_apply hU hV
    have h2 := (leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (torsion_leviCivitaConnection_eq_zero I (M := M)) hU hV
    rw [htorsion x (U x) (V x)] at h1
    have hsub : (cov V x (U x) - leviCivitaConnection I M V x (U x)) -
        (cov U x (V x) - leviCivitaConnection I M U x (V x)) =
        cov V x (U x) - cov U x (V x) - mlieBracket I U V x := by
      rw [← h2]; abel
    rw [hsub, ← h1]
  have hmain : ∀ {Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% Y) x → cov Y x = cosymplecticAffineConnection S p q Y x := by
    intro Y x hY
    ext u
    refine ext_inner_right ℝ fun z ↦ ?_
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
    have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
    have e1 := hmetric_rel x hXd hY hZd
    have e2 := hmetric_rel x hY hXd hZd
    have e3 := hmetric_rel x hZd hXd hY
    have t12 := congrArg (⟪·, Z x⟫) (htor_rel x hXd hY)
    have t31 := congrArg (⟪·, Y x⟫) (htor_rel x hXd hZd)
    have t32 := congrArg (⟪·, X x⟫) (htor_rel x hY hZd)
    simp only [inner_sub_left, real_inner_smul_left] at t12 t31 t32
    rw [real_inner_comm _ (Y x)] at e1
    rw [real_inner_comm _ (X x)] at e2
    rw [real_inner_comm _ (X x)] at e3
    simp only [inner_sub_left] at e1 e2 e3
    have hdiff_inner : 2 * ⟪cov Y x (X x) - leviCivitaConnection I M Y x (X x), Z x⟫ =
        2 * ⟪cosymplecticAffineOneForm S (mgradient I p) q x (Y x) (X x), Z x⟫ := by
      rw [inner_sub_left, inner_cosymplecticAffineOneForm, inner_mgradient, inner_mgradient,
        inner_mgradient]
      linarith
    rw [cosymplecticAffineConnection_apply, inner_add_left]
    rw [hXu, hZz, inner_sub_left] at hdiff_inner
    linarith
  exact ⟨hmain, CovariantDerivative.difference_eq_zero_of_forall fun _ _ hY ↦ hmain hY⟩

/-- If `cov` has the form `(leviCivitaConnection I M).addOneForm A` and satisfies `(3.1)–(3.2)`,
then `cov = cosymplecticAffineConnection S p q` as covariant derivatives. -/
theorem eq_cosymplecticAffineConnection_of_addOneForm
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {q : Π x : M, TangentSpace I x}
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hmetric : ∀ (x : M) (u v w : TangentSpace I x),
      ((leviCivitaConnection I M).addOneForm A).derivBilinearTensor
        (rescaledMetricCLM p) x u v w =
        2 * Real.exp (2 * p x) * mvfderiv I p x w * S.η x u * S.η x v)
    (htorsion : ∀ (x : M) (u v : TangentSpace I x),
      ((leviCivitaConnection I M).addOneForm A).torsion x u v = -(2 * phiForm S x u v) • q x) :
    (leviCivitaConnection I M).addOneForm A = cosymplecticAffineConnection S p q := by
  obtain ⟨h, -⟩ := eq_cosymplecticAffineConnection_of_metric_torsion S hp hmetric htorsion
  ext σ x v
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (σ x)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hYv' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v) (h hYd)
  simpa [CovariantDerivative.addOneForm_apply, cosymplecticAffineConnection_apply, hYv] using hYv'

end KoszulCharacterization

/-! ### Equations `(3.4)–(3.14)`: Covariant Derivatives of `φ` and `ξ` & Contraction -/

section PhiAndXiEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise algebraic expansion of the `cosymplecticAffineOneForm` contribution to `D φ`
(`Equation (3.4)`). -/
theorem cosymplecticAffineOneForm_phi_comm
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    cosymplecticAffineOneForm S P Q x (S.φ x v) u -
        S.φ x (cosymplecticAffineOneForm S P Q x v u) =
      (⟪P x, S.φ x v⟫ + ⟪Q x, v⟫) • horizProj S x u +
        horizInner S x u v • (S.φ x (P x) - Q x) +
        (⟪Q x, S.φ x v⟫ - ⟪P x, v⟫) • S.φ x u +
        phiForm S x u v • (P x + S.φ x (Q x)) := by
  simp only [cosymplecticAffineOneForm_apply, map_sub, map_add, map_smul, horizProj_apply,
    horizInner_apply, phiForm_apply, S.φ_apply_φ, S.η_φ, S.φ_ξ, S.inner_φ_φ', S.inner_φ_left,
    sub_zero, smul_zero]
  module

/-- **Equation `(3.4)`**: on a cosymplectic manifold `(M, S)`, the covariant derivative of `φ`
with respect to `cosymplecticAffineConnection S p q`. -/
theorem covDerivPhiOf_cosymplecticAffineConnection
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) (p : M → ℝ)
    (q X Y : Π x : M, TangentSpace I x) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivPhiOf (cosymplecticAffineConnection S p q) S X Y x =
      (⟪mgradient I p x, S.φ x (Y x)⟫ + ⟪q x, Y x⟫) • horizProj S x (X x) +
        horizInner S x (X x) (Y x) • (S.φ x (mgradient I p x) - q x) +
        (⟪q x, S.φ x (Y x)⟫ - ⟪mgradient I p x, Y x⟫) • S.φ x (X x) +
        phiForm S x (X x) (Y x) • (mgradient I p x + S.φ x (q x)) := by
  have h0 : S.covDerivPhi X Y x = 0 := by
    simpa using hcos.covDerivPhi_eq hX hY x
  have h1 : covDerivPhiOf (cosymplecticAffineConnection S p q) S X Y x =
      S.covDerivPhi X Y x +
        (cosymplecticAffineOneForm S (mgradient I p) q x (S.φ x (Y x)) (X x) -
          S.φ x (cosymplecticAffineOneForm S (mgradient I p) q x (Y x) (X x))) := by
    simp only [covDerivPhiOf_apply, cosymplecticAffineConnection_apply,
      AlmostContactMetricStructure.covDerivPhi_def, map_add]
    abel
  rw [h1, h0, zero_add, cosymplecticAffineOneForm_phi_comm]

/-- Covariant derivative of `ξ` under `cosymplecticAffineConnection S p q` on a cosymplectic
manifold: `D_u ξ = dp(ξ) • horizProj(u) + η(q) • φ(u)` (`lines 455–457`). -/
theorem cosymplecticAffineConnection_ξ
    [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) (p : M → ℝ)
    (q : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    cosymplecticAffineConnection S p q S.ξ x u =
      mvfderiv I p x (S.ξ x) • horizProj S x u + S.η x (q x) • S.φ x u := by
  have hξ : leviCivitaConnection I M S.ξ x u = 0 := by
    simpa using hcos.covDeriv_ξ x u
  rw [cosymplecticAffineConnection_apply, hξ, zero_add, cosymplecticAffineOneForm_apply,
    inner_mgradient]
  simp only [horizProj_apply, S.η_ξ, one_smul, sub_self, smul_zero, horizInner_apply,
    mul_one, S.φ_ξ, phiForm_apply, S.inner_ξ_right, S.η_φ, zero_smul]
  module

/-- **Repaired contraction (`Equation (3.6)`)**: tracing the `(3.4)` expression over an orthonormal
basis yields `((dim M : ℝ) - 3) * (⟪P, φ v⟫ + ⟪Q, v⟫) + 2 * η(v) * η(Q) = 0`. -/
theorem contraction_covDerivPhiOf_eq_zero
    (S : AlmostContactMetricStructure I M) (x : M) (P Q : TangentSpace I x)
    (hvan : ∀ u v : TangentSpace I x,
      (⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x u +
        horizInner S x u v • (S.φ x P - Q) +
        (⟪Q, S.φ x v⟫ - ⟪P, v⟫) • S.φ x u +
        phiForm S x u v • (P + S.φ x Q) = 0)
    (v : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 3) * (⟪P, S.φ x v⟫ + ⟪Q, v⟫) + 2 * S.η x v * S.η x Q = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum_zero : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x (b i) +
        horizInner S x (b i) v • (S.φ x P - Q) +
        (⟪Q, S.φ x v⟫ - ⟪P, v⟫) • S.φ x (b i) +
        phiForm S x (b i) v • (P + S.φ x Q), b i⟫ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hvan (b i) v, inner_zero_left]
  have hparseval : ∀ a₁ a₂ : TangentSpace I x,
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), ⟪a₁, b i⟫ * ⟪b i, a₂⟫ = ⟪a₁, a₂⟫ :=
    fun a₁ a₂ ↦ b.sum_inner_mul_inner a₁ a₂
  have h1 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x (b i), b i⟫ =
      ((Module.finrank ℝ E : ℝ) - 1) * (⟪P, S.φ x v⟫ + ⟪Q, v⟫) := by
    have hterm : ∀ i, ⟪(⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x (b i), b i⟫ =
        (⟪P, S.φ x v⟫ + ⟪Q, v⟫) * (1 - ⟪S.ξ x, b i⟫ * ⟪b i, S.ξ x⟫) := fun i ↦ by
      rw [real_inner_smul_left, horizProj_apply, inner_sub_left, real_inner_smul_left,
        b.inner_eq_one, S.inner_ξ_right, S.inner_ξ_left]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hparseval (S.ξ x) (S.ξ x), S.inner_ξ_ξ]
    have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
        (Module.finrank ℝ E : ℝ) := by
      rw [Fintype.card_fin]; rfl
    rw [hcard]
    ring
  have h2 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪horizInner S x (b i) v • (S.φ x P - Q), b i⟫ =
      -(⟪P, S.φ x v⟫ + ⟪Q, v⟫) + S.η x v * S.η x Q := by
    have hterm : ∀ i, ⟪horizInner S x (b i) v • (S.φ x P - Q), b i⟫ =
        ⟪horizProj S x v, b i⟫ * ⟪b i, S.φ x P - Q⟫ := fun i ↦ by
      simp only [real_inner_smul_left, horizInner_apply, horizProj_apply, inner_sub_left,
        S.inner_ξ_left, real_inner_comm (b i) v, real_inner_comm ((S.φ x) P - Q) (b i)]
      ring
    simp_rw [hterm, hparseval (horizProj S x v) (S.φ x P - Q), horizProj_apply, inner_sub_left,
      real_inner_smul_left, inner_sub_right, S.inner_ξ_left, S.η_φ]
    rw [real_inner_comm ((S.φ x) P) v, S.inner_φ_left, real_inner_comm Q v]
    ring
  have h3 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪Q, S.φ x v⟫ - ⟪P, v⟫) • S.φ x (b i), b i⟫ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, S.inner_φ_self, mul_zero]
  have h4 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪phiForm S x (b i) v • (P + S.φ x Q), b i⟫ =
      -(⟪P, S.φ x v⟫ + ⟪Q, v⟫) + S.η x v * S.η x Q := by
    have hterm : ∀ i, ⟪phiForm S x (b i) v • (P + S.φ x Q), b i⟫ =
        -(⟪S.φ x v, b i⟫ * ⟪b i, P + S.φ x Q⟫) := fun i ↦ by
      rw [real_inner_smul_left, phiForm_apply, S.inner_φ_left, neg_mul,
        real_inner_comm (b i) (S.φ x v), real_inner_comm (P + S.φ x Q) (b i)]
    simp_rw [hterm, Finset.sum_neg_distrib, hparseval (S.φ x v) (P + S.φ x Q), inner_add_right,
      S.inner_φ_φ', real_inner_comm (S.φ x v) P, real_inner_comm v Q]
    ring
  simp only [inner_add_left, Finset.sum_add_distrib] at hsum_zero
  rw [h1, h2, h3, h4] at hsum_zero
  linarith

/-- Consequence of the repaired contraction for `4 ≤ dim M`: `η(Q) = 0` and `Q = φ P`. -/
theorem eq_phi_of_contraction_of_four_le
    (S : AlmostContactMetricStructure I M) (hdim : 4 ≤ Module.finrank ℝ E)
    (x : M) (P Q : TangentSpace I x)
    (hvan : ∀ u v : TangentSpace I x,
      (⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x u +
        horizInner S x u v • (S.φ x P - Q) +
        (⟪Q, S.φ x v⟫ - ⟪P, v⟫) • S.φ x u +
        phiForm S x u v • (P + S.φ x Q) = 0) :
    S.η x Q = 0 ∧ Q = S.φ x P := by
  have hcon := contraction_covDerivPhiOf_eq_zero S x P Q hvan
  have hξ := hcon (S.ξ x)
  rw [S.φ_ξ, inner_zero_right, zero_add, S.inner_ξ_right, S.η_ξ, mul_one] at hξ
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hηQ : S.η x Q = 0 := by
    have hmul : ((Module.finrank ℝ E : ℝ) - 1) * S.η x Q = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn1
  have hn3 : (Module.finrank ℝ E : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hQ : Q = S.φ x P := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hv := hcon v
    rw [hηQ, mul_zero, add_zero] at hv
    have hsum : ⟪P, S.φ x v⟫ + ⟪Q, v⟫ = 0 := (mul_eq_zero.mp hv).resolve_left hn3
    rw [S.inner_φ_left]
    linarith
  exact ⟨hηQ, hQ⟩

/-- **Equations `(3.12)–(3.14)`**: when `η(∇p) = 0` and `q = cosymplecticGradQ S p`, we have
`∇p = -φ(q)`, `⟪∇p, q⟫ = 0`, and `‖∇p‖² = ‖q‖²`. -/
theorem mgradient_eq_neg_phi_cosymplecticGradQ
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (hξp : mvfderiv I p x (S.ξ x) = 0) :
    mgradient I p x = -S.φ x (cosymplecticGradQ S p x) ∧
      ⟪mgradient I p x, cosymplecticGradQ S p x⟫ = 0 ∧
      ⟪mgradient I p x, mgradient I p x⟫ = ⟪cosymplecticGradQ S p x, cosymplecticGradQ S p x⟫ := by
  have hηp : S.η x (mgradient I p x) = 0 := by
    rw [← S.inner_ξ_left, inner_mgradient_right, hξp]
  refine ⟨?_, ?_, ?_⟩
  · rw [cosymplecticGradQ_apply, S.φ_apply_φ, hηp, zero_smul, add_zero, neg_neg]
  · rw [cosymplecticGradQ_apply, real_inner_comm, S.inner_φ_self]
  · rw [cosymplecticGradQ_apply, S.inner_φ_φ', hηp, mul_zero, sub_zero]

end PhiAndXiEquations

/-! ### Propositions `3.1` and `3.2` -/

section Propositions31And32

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Proposition 3.1 (repaired, `4 ≤ dim M`)**: on a cosymplectic manifold `(M, S)` of dimension
`n ≥ 4`, any affine connection `cov` satisfying `SatisfiesContactConformalConditions S p q cov`
for smooth `p` forces `L_ξ p = 0`, `q = φ(∇p)`, and equality with `cosymplecticConformalConnection`
on all differentiable vector fields (with
`cov.difference (cosymplecticConformalConnection S p) = 0`). -/
theorem proposition_3_1
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {q : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : SatisfiesContactConformalConditions S p q cov) :
    (∀ x : M, mvfderiv I p x (S.ξ x) = 0) ∧
      (∀ x : M, q x = cosymplecticGradQ S p x) ∧
      (∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
        cov Y x = cosymplecticConformalConnection S p Y x) ∧
      cov.difference (cosymplecticConformalConnection S p) = 0 := by
  rcases satisfiesContactConformalConditions_iff.mp h with ⟨hmetric, hphi, hxi, htor⟩
  have heq := eq_cosymplecticAffineConnection_of_metric_torsion S hp hmetric htor
  have hvan : ∀ x (u v : TangentSpace I x),
      (⟪mgradient I p x, S.φ x v⟫ + ⟪q x, v⟫) • horizProj S x u +
        horizInner S x u v • (S.φ x (mgradient I p x) - q x) +
        (⟪q x, S.φ x v⟫ - ⟪mgradient I p x, v⟫) • S.φ x u +
        phiForm S x u v • (mgradient I p x + S.φ x (q x)) = 0 := by
    intro x u v
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY x
    have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
    have hcov_phi : covDerivPhiOf cov S X Y x =
        covDerivPhiOf (cosymplecticAffineConnection S p q) S X Y x := by
      simp only [covDerivPhiOf_apply, heq.1 hφY, heq.1 hYd]
    have h0 := hphi hX hY x
    rw [hcov_phi, covDerivPhiOf_cosymplecticAffineConnection hcos p q X Y hX hY x,
      hXu, hYv] at h0
    exact h0
  have hq : ∀ x : M, S.η x (q x) = 0 ∧ q x = cosymplecticGradQ S p x := fun x ↦ by
    simpa only [cosymplecticGradQ_apply] using
      eq_phi_of_contraction_of_four_le S hdim x (mgradient I p x) (q x) (hvan x)
  have hξp : ∀ x : M, mvfderiv I p x (S.ξ x) = 0 := by
    intro x
    have h1 : ∀ u : TangentSpace I x,
        mvfderiv I p x (S.ξ x) • horizProj S x u = 0 := by
      intro u
      have hu0 : cov S.ξ x u = 0 := hxi x u
      rw [heq.1 (S.mdifferentiableAt_ξ x), cosymplecticAffineConnection_ξ hcos p q x u,
        (hq x).1, zero_smul, add_zero] at hu0
      exact hu0
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hsum : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        ⟪mvfderiv I p x (S.ξ x) • horizProj S x (b i), b i⟫ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [h1 (b i), inner_zero_left]
    have hparseval :
        ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), ⟪S.ξ x, b i⟫ * ⟪b i, S.ξ x⟫ =
          ⟪S.ξ x, S.ξ x⟫ :=
      b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
    have hterm : ∀ i, ⟪mvfderiv I p x (S.ξ x) • horizProj S x (b i), b i⟫ =
        mvfderiv I p x (S.ξ x) * (1 - ⟪S.ξ x, b i⟫ * ⟪b i, S.ξ x⟫) := fun i ↦ by
      rw [real_inner_smul_left, horizProj_apply, inner_sub_left, real_inner_smul_left,
        b.inner_eq_one, S.inner_ξ_right, S.inner_ξ_left]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hparseval, S.inner_ξ_ξ] at hsum
    have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
        (Module.finrank ℝ E : ℝ) := by
      rw [Fintype.card_fin]; rfl
    rw [hcard] at hsum
    have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
      linarith
    exact (mul_eq_zero.mp hsum).resolve_right hn1
  have hq_fun : q = cosymplecticGradQ S p := funext fun x ↦ (hq x).2
  have hcon : ∀ {Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% Y) x → cov Y x = cosymplecticConformalConnection S p Y x := by
    intro Y x hY
    rw [cosymplecticConformalConnection_def, ← hq_fun]
    exact heq.1 hY
  exact ⟨hξp, fun x ↦ (hq x).2, hcon,
    CovariantDerivative.difference_eq_zero_of_forall fun _ _ hY ↦ hcon hY⟩

/-- Companion to `proposition_3_1` yielding literal connection equality when `cov` has the form
`(leviCivitaConnection I M).addOneForm A`. -/
theorem proposition_3_1_of_addOneForm
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {q : Π x : M, TangentSpace I x}
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (h : SatisfiesContactConformalConditions S p q ((leviCivitaConnection I M).addOneForm A)) :
    (∀ x : M, mvfderiv I p x (S.ξ x) = 0) ∧
      (∀ x : M, q x = cosymplecticGradQ S p x) ∧
      (leviCivitaConnection I M).addOneForm A = cosymplecticConformalConnection S p := by
  obtain ⟨hξp, hq, hcon, _⟩ := proposition_3_1 hcos hdim hp h
  refine ⟨hξp, hq, ?_⟩
  ext σ x v
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (σ x)
  have hYv' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
    (hcon (hY.contMDiffAt.mdifferentiableAt (by simp)))
  simpa [CovariantDerivative.addOneForm_apply, cosymplecticConformalConnection_apply, hYv]
    using hYv'

/-- **Proposition 3.1 converse**: for any smooth `p : M → ℝ` with `L_ξ p = 0` on a cosymplectic
manifold `(M, S)`, `cosymplecticConformalConnection S p` satisfies all four conditions of
`SatisfiesContactConformalConditions` and is an `IsCosymplecticConformalConnection`. -/
theorem cosymplecticConformalConnection_satisfiesContactConformalConditions
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ x : M, mvfderiv I p x (S.ξ x) = 0) :
    SatisfiesContactConformalConditions S p (cosymplecticGradQ S p)
        (cosymplecticConformalConnection S p) ∧
      IsCosymplecticConformalConnection S (cosymplecticConformalConnection S p) := by
  have hηp : ∀ x : M, S.η x (mgradient I p x) = 0 := fun x ↦ by
    rw [← S.inner_ξ_left, inner_mgradient_right, hξp x]
  refine ⟨satisfiesContactConformalConditions_iff.mpr ⟨?_, ?_, ?_, ?_⟩,
    isCosymplecticConformalConnection_iff.mpr ⟨p, hp, hηp, rfl⟩⟩
  · intro x u v w
    rw [cosymplecticConformalConnection_def]
    exact cosymplecticAffineConnection_derivBilinearTensor_rescaledMetric S hp _ x u v w
  · intro X Y hX hY x
    rw [cosymplecticConformalConnection_def,
      covDerivPhiOf_cosymplecticAffineConnection hcos p _ X Y hX hY x]
    obtain ⟨hm, _, _⟩ := mgradient_eq_neg_phi_cosymplecticGradQ S p x (hξp x)
    have hq_left : ∀ v, ⟪mgradient I p x, S.φ x v⟫ + ⟪cosymplecticGradQ S p x, v⟫ = 0 := fun v ↦ by
      rw [cosymplecticGradQ_apply, S.inner_φ_left]
      ring
    have hq_φ : ∀ v, ⟪cosymplecticGradQ S p x, S.φ x v⟫ - ⟪mgradient I p x, v⟫ = 0 := fun v ↦ by
      rw [cosymplecticGradQ_apply, S.inner_φ_φ', hηp x, zero_mul, sub_zero, sub_self]
    have h2' : S.φ x (mgradient I p x) - cosymplecticGradQ S p x = 0 := by
      rw [cosymplecticGradQ_apply, sub_self]
    have h4' : mgradient I p x + S.φ x (cosymplecticGradQ S p x) = 0 := by
      rw [hm, neg_add_cancel]
    rw [hq_left (Y x), zero_smul, h2', smul_zero, add_zero, hq_φ (Y x), zero_smul, zero_add,
      h4', smul_zero, add_zero]
  · intro x u
    have hηq : S.η x (cosymplecticGradQ S p x) = 0 := by rw [cosymplecticGradQ_apply, S.η_φ]
    rw [cosymplecticConformalConnection_def,
      cosymplecticAffineConnection_ξ hcos p _ x u, hξp x, hηq, zero_smul, zero_smul, add_zero]
  · intro x u v
    rw [cosymplecticConformalConnection_def]
    exact cosymplecticAffineConnection_torsion S p _ x u v

/-- **Proposition 3.2**: on a cosymplectic manifold `(M, S)`, for any smooth `p` with `L_ξ p = 0`,
`cosymplecticConformalConnection S p` preserves the conformally rescaled horizontal metric:
`D_k(e^{2p}(g_{ji} - η_j η_i)) = 0`. -/
theorem proposition_3_2
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ x : M, mvfderiv I p x (S.ξ x) = 0)
    (x : M) (u v w : TangentSpace I x) :
    (cosymplecticConformalConnection S p).derivBilinearTensor
      (rescaledHorizMetricCLM S p) x u v w = 0 := by
  obtain ⟨Y, hY, hYu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, hZv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hD := satisfiesContactConformalConditions_iff.mp
    (cosymplecticConformalConnection_satisfiesContactConformalConditions hcos hp hξp).1
  have hDg := hD.1 x u v w
  have hη_deriv : ∀ (V : Π y : M, TangentSpace I y), CMDiff ∞ (T% V) →
      mvfderiv I (fun y ↦ S.η y (V y)) x w =
        S.η x (cosymplecticConformalConnection S p V x w) := by
    intro V hV
    have hη_eq : (fun y ↦ S.η y (V y)) = fun y ↦ ⟪V y, S.ξ y⟫ :=
      funext fun y ↦ (S.inner_ξ_right y (V y)).symm
    obtain ⟨W, _, hWw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      W (hV.contMDiffAt.mdifferentiableAt (by simp)) (S.mdifferentiableAt_ξ x)
    dsimp only at hm
    have hξ0 : leviCivitaConnection I M S.ξ x w = 0 := by
      simpa using hcos.covDeriv_ξ x w
    rw [hWw, hξ0, inner_zero_right, add_zero] at hm
    rw [hη_eq, hm, cosymplecticConformalConnection_apply, S.inner_ξ_right, map_add]
    have hηA : S.η x (cosymplecticAffineOneForm S (mgradient I p)
        (cosymplecticGradQ S p) x (V x) w) = 0 := by
      have hηp : S.η x (mgradient I p x) = 0 := by
        rw [← S.inner_ξ_left, inner_mgradient_right, hξp x]
      have hηq : S.η x (cosymplecticGradQ S p x) = 0 := by rw [cosymplecticGradQ_apply, S.η_φ]
      simp only [cosymplecticAffineOneForm_apply, map_sub, map_add, map_smul, horizProj_apply,
        S.η_ξ, smul_eq_mul, mul_one, sub_self, S.η_φ, hηp, hηq, mul_zero, add_zero]
    simp only [hηA, add_zero]
  have hp' : MDiffAt p x := hp.contMDiffAt.mdifferentiableAt (by simp)
  have hexp : MDiffAt (fun y ↦ Real.exp (2 * p y)) x := mdifferentiableAt_exp_two_mul hp'
  have hfun1 : (fun y ↦ rescaledMetricCLM p y (Y y) (Z y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪Y y, Z y⟫ :=
    funext fun y ↦ rescaledMetricCLM_apply p y (Y y) (Z y)
  have hfun2 : (fun y ↦ rescaledHorizMetricCLM S p y (Y y) (Z y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪Y y, Z y⟫ -
        Real.exp (2 * p y) * (S.η y (Y y) * S.η y (Z y)) := by
    funext y
    simp only [rescaledHorizMetricCLM_apply, horizInner_apply]
    ring
  have hηY : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY x
  have hηZ : MDiffAt (fun y ↦ S.η y (Z y)) x := S.mdifferentiableAt_η_apply hZ x
  have hηYZ : MDiffAt (fun y ↦ S.η y (Y y) * S.η y (Z y)) x := hηY.mul hηZ
  have hres_diff : MDiffAt (fun y ↦ Real.exp (2 * p y) * ⟪Y y, Z y⟫) x :=
    hexp.mul (mdiffAt_inner_bundle hYd hZd)
  have hη_mul_diff : MDiffAt (fun y ↦ Real.exp (2 * p y) * (S.η y (Y y) * S.η y (Z y))) x :=
    hexp.mul hηYZ
  rw [← hYu, ← hZv, (cosymplecticConformalConnection S p).derivBilinearTensor_apply
      (mdifferentiableAt_rescaledHorizMetricCLM S hp x) hYd hZd w]
  rw [← hYu, ← hZv, (cosymplecticConformalConnection S p).derivBilinearTensor_apply
      (mdifferentiableAt_rescaledMetricCLM hp x) hYd hZd w] at hDg
  rw [hfun2, mvfderiv_fun_sub hres_diff hη_mul_diff, mvfderiv_fun_mul hexp hηYZ,
    mvfderiv_fun_mul hηY hηZ]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [mvfderiv_exp_two_mul hp', hη_deriv Y hY, hη_deriv Z hZ]
  rw [hfun1] at hDg
  simp only [rescaledHorizMetricCLM_apply, rescaledMetricCLM_apply, horizInner_apply, hYu, hZv]
    at hDg ⊢
  linarith

end Propositions31And32

/-! ### `3`-Dimensional Counterexample and Non-Trivial `5`-Dimensional Witness -/

section Witnesses

private theorem three_dim_phi_affine_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (hdim : Module.finrank ℝ E = 3)
    (x : M) (Q : TangentSpace I x) (hηQ : S.η x Q = 0) (u v : TangentSpace I x) :
    ⟪Q, v⟫ • horizProj S x u - horizInner S x u v • Q +
      ⟪Q, S.φ x v⟫ • S.φ x u + phiForm S x u v • S.φ x Q = 0 := by
  obtain ⟨b, hb2, hb01, hb10, hb20⟩ := S.exists_phiOrthonormalBasis hdim x
  have hparseval : ∀ a₁ a₂ : TangentSpace I x,
      ⟪a₁, a₂⟫ = ⟪a₁, b 0⟫ * ⟪b 0, a₂⟫ + ⟪a₁, b 1⟫ * ⟪b 1, a₂⟫ + ⟪a₁, b 2⟫ * ⟪b 2, a₂⟫ := by
    intro a₁ a₂
    simpa [Fin.sum_univ_three] using (b.sum_inner_mul_inner a₁ a₂).symm
  have hcomm_b : ∀ (a : TangentSpace I x) (j : Fin 3), ⟪a, b j⟫ = ⟪b j, a⟫ :=
    fun a j ↦ real_inner_comm (b j) a
  have hη : ∀ a : TangentSpace I x, S.η x a = ⟪b 2, a⟫ := fun a ↦ by
    rw [← S.inner_ξ_left, hb2]
  have hφ0 : ∀ a : TangentSpace I x, ⟪b 0, S.φ x a⟫ = -⟪b 1, a⟫ := fun a ↦ by
    rw [S.inner_φ_right, hb01]
  have hφ1 : ∀ a : TangentSpace I x, ⟪b 1, S.φ x a⟫ = ⟪b 0, a⟫ := fun a ↦ by
    rw [S.inner_φ_right, hb10, inner_neg_left, neg_neg]
  have hφ2 : ∀ a : TangentSpace I x, ⟪b 2, S.φ x a⟫ = 0 := fun a ↦ by
    rw [S.inner_φ_right, hb20, inner_zero_left, neg_zero]
  have hQ2 : ⟪b 2, Q⟫ = 0 := by rw [← hη, hηQ]
  have hk : ∀ k : Fin 3,
      ⟪⟪Q, v⟫ • horizProj S x u - horizInner S x u v • Q +
        ⟪Q, S.φ x v⟫ • S.φ x u + phiForm S x u v • S.φ x Q, b k⟫ = 0 := by
    intro k
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, horizProj_apply,
      horizInner_apply, phiForm_apply]
    rw [hparseval Q v, hparseval u v, hparseval Q (S.φ x v), hparseval (S.φ x u) v]
    simp only [hcomm_b]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [hφ0, hφ1, hφ2, hη, hQ2, ← hb2,
        b.inner_eq_zero (show (0 : Fin 3) ≠ 2 by decide),
        b.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide), b.inner_eq_one] <;>
      ring
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [← b.sum_repr' z, inner_sum, inner_zero_left]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [real_inner_smul_right, hk k, mul_zero]

/-- **`3`-dimensional counterexample** (`README.md` `## Formalization Notes`, item 4): on
`standardCosymplecticR3` (`dim = 3`), with `p = 0`, there exists a smooth nonzero horizontal
vector field `q` such that `cosymplecticAffineConnection standardCosymplecticR3 (fun _ ↦ 0) q`
satisfies all four axioms of `SatisfiesContactConformalConditions`, even though
`q 0 ≠ cosymplecticGradQ ... 0` and
`cosymplecticAffineConnection ... ≠ cosymplecticConformalConnection ...`. -/
theorem counterexample_3d_cosymplectic_conformal :
    ∃ q : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
      CMDiff ∞ (T% q) ∧
      SatisfiesContactConformalConditions standardCosymplecticR3 (fun _ ↦ 0) q
        (cosymplecticAffineConnection standardCosymplecticR3 (fun _ ↦ 0) q) ∧
      q 0 ≠ cosymplecticGradQ standardCosymplecticR3 (fun _ ↦ 0) 0 ∧
      cosymplecticAffineConnection standardCosymplecticR3 (fun _ ↦ 0) q ≠
        cosymplecticConformalConnection standardCosymplecticR3 (fun _ ↦ 0) := by
  let S := standardCosymplecticR3
  obtain ⟨b, -, hb01, -, -⟩ :=
    S.exists_phiOrthonormalBasis (by simp) (0 : EuclideanSpace ℝ (Fin 3))
  let e0 : EuclideanSpace ℝ (Fin 3) := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0 (b 0)
  let X : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm e0
  have hX : CMDiff ∞ (T% X) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X)).2 contDiff_const
  let q : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    fun x ↦ S.φ x (X x)
  have hq_smooth : CMDiff ∞ (T% q) := S.contMDiff_φ_apply hX
  have hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) := contMDiff_const
  have hcos := isCosymplectic_standardCosymplecticR3
  have hηq : ∀ x : EuclideanSpace ℝ (Fin 3), S.η x (q x) = 0 := fun x ↦ S.η_φ x (X x)
  have hq0_eq : q 0 = b 1 := by
    dsimp only [q, X, e0]
    rw [ContinuousLinearEquiv.symm_apply_apply, hb01]
  have hsat : SatisfiesContactConformalConditions S (fun _ ↦ 0) q
      (cosymplecticAffineConnection S (fun _ ↦ 0) q) := by
    refine satisfiesContactConformalConditions_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro x u v w
      exact cosymplecticAffineConnection_derivBilinearTensor_rescaledMetric S hp q x u v w
    · intro U V hU hV x
      rw [covDerivPhiOf_cosymplecticAffineConnection hcos _ q U V hU hV x]
      have hm0 : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x = 0 := by
        rw [mgradient_const, Pi.zero_apply]
      rw [hm0, inner_zero_left, zero_add, map_zero, zero_sub, inner_zero_left, sub_zero,
        zero_add]
      convert three_dim_phi_affine_eq_zero S (by simp) x (q x) (hηq x) (U x) (V x) using 1
      module
    · intro x u
      have hm0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x (S.ξ x) = 0 := by
        simp [mvfderiv_const]
      rw [cosymplecticAffineConnection_ξ hcos _ q x u, hm0, hηq x, zero_smul, zero_smul, add_zero]
    · intro x u v
      exact cosymplecticAffineConnection_torsion S _ q x u v
  refine ⟨q, hq_smooth, hsat, ?_, ?_⟩
  · have hm0 : cosymplecticGradQ S (fun _ ↦ 0) 0 = 0 := by
      rw [cosymplecticGradQ_apply, mgradient_const, Pi.zero_apply, map_zero]
    rw [hm0, hq0_eq]
    intro hb1
    have hnorm := b.norm_eq_one 1
    rw [hb1, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · intro heq
    have hm0 : cosymplecticGradQ S (fun _ ↦ 0) 0 = 0 := by
      rw [cosymplecticGradQ_apply, mgradient_const, Pi.zero_apply, map_zero]
    have htor := congrArg (fun cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ↦
        cov.torsion 0 (b 0) (b 1)) heq
    rw [cosymplecticAffineConnection_torsion, cosymplecticConformalConnection_def,
      cosymplecticAffineConnection_torsion, hm0, smul_zero, phiForm_apply, hb01, b.inner_eq_one,
      mul_one, hq0_eq] at htor
    have hdot := congrArg (⟪·, b 1⟫) htor
    rw [real_inner_smul_left, b.inner_eq_one, inner_zero_left] at hdot
    norm_num at hdot

private def flatPhi5CLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2, 0]
      map_add' u v := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c v := by ext i; fin_cases i <;> simp }

private theorem flatPhi5CLM_apply (v : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    flatPhi5CLM v i = match i with
      | 0 => -v 1 | 1 => v 0 | 2 => -v 3 | 3 => v 2 | 4 => 0 := by
  fin_cases i <;> rfl

private theorem flatPhi5CLM_sq (v : EuclideanSpace ℝ (Fin 5)) :
    flatPhi5CLM (flatPhi5CLM v) = -v + v 4 • EuclideanSpace.single (4 : Fin 5) 1 := by
  ext i; fin_cases i <;> simp [flatPhi5CLM_apply]

private theorem inner_flatPhi5CLM (u v : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (flatPhi5CLM u) (flatPhi5CLM v) = inner ℝ u v - u 4 * v 4 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five,
    flatPhi5CLM_apply, star_trivial]
  ring

/-- Standard flat `5`-dimensional cosymplectic almost contact metric structure on
`EuclideanSpace ℝ (Fin 5)`, with `ξ = e₄`, `η(v) = v₄`, and
`φ(v₀, v₁, v₂, v₃, v₄) = (-v₁, v₀, -v₃, v₂, 0)`. -/
def flatCosymplectic5 :
    AlmostContactMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) where
  toAlmostContact _ :=
    { φ := flatPhi5CLM.toLinearMap
      ξ := EuclideanSpace.single (4 : Fin 5) 1
      η := (EuclideanSpace.proj (4 : Fin 5)).toLinearMap
      η_ξ := by change (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 4 = 1; simp
      φ_apply_φ := flatPhi5CLM_sq }
  contMDiff_ξ :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun _ : EuclideanSpace ℝ (Fin 5) ↦ EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).2
      contDiff_const
  contMDiff_φ_apply X hX :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun x : EuclideanSpace ℝ (Fin 5) ↦ flatPhi5CLM (X x))).2
      (flatPhi5CLM.contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X)).1 hX))
  inner_φ_φ _ := inner_flatPhi5CLM

/-- The `5`-dimensional flat structure `flatCosymplectic5` is cosymplectic. -/
theorem isCosymplectic_flatCosymplectic5 : flatCosymplectic5.IsCosymplectic := by
  rw [AlmostContactMetricStructure.isCosymplectic_iff]
  intro X Y _ hY x
  let Y' : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun y ↦ Y y
  let u : EuclideanSpace ℝ (Fin 5) := X x
  have hY' : DifferentiableAt ℝ Y' x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := Y)).1 hY).differentiable (by simp) x
  have h1 := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 5))
    (V := fun y : EuclideanSpace ℝ (Fin 5) ↦ flatPhi5CLM (Y y))
    (flatPhi5CLM.differentiableAt.comp x hY') u
  have h2 := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 5))
    (V := Y) hY' u
  apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x).injective
  rw [AlmostContactMetricStructure.covDerivPhi_def, map_sub, map_zero]
  change tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5))
        (fun y : EuclideanSpace ℝ (Fin 5) ↦ flatPhi5CLM (Y y)) x
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x).symm u)) -
    flatPhi5CLM (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) Y x
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x).symm u))) = 0
  rw [h1, h2]
  change (fderiv ℝ (flatPhi5CLM ∘ Y') x) u - flatPhi5CLM ((fderiv ℝ Y' x) u) = 0
  rw [fderiv_comp x flatPhi5CLM.differentiableAt hY', flatPhi5CLM.fderiv,
    ContinuousLinearMap.comp_apply, sub_self]

/-- **Non-trivial `5`-dimensional cosymplectic conformal witness**: on `flatCosymplectic5`
(`dim ≥ 4`) with `p(x) = x₀`, `p` is smooth with `L_ξ p = 0`,
`cosymplecticConformalConnection flatCosymplectic5 p` satisfies
`SatisfiesContactConformalConditions` and `IsCosymplecticConformalConnection`, is distinct from
the Levi-Civita connection, and has nonzero torsion. -/
theorem nontrivial_cosymplecticConformalConnection_witness :
    let p : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ x 0
    4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) ∧
      flatCosymplectic5.IsCosymplectic ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 𝓘(ℝ) ∞ p ∧
      (∀ x : EuclideanSpace ℝ (Fin 5),
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p x (flatCosymplectic5.ξ x) = 0) ∧
      SatisfiesContactConformalConditions flatCosymplectic5 p
        (cosymplecticGradQ flatCosymplectic5 p)
        (cosymplecticConformalConnection flatCosymplectic5 p) ∧
      IsCosymplecticConformalConnection flatCosymplectic5
        (cosymplecticConformalConnection flatCosymplectic5 p) ∧
      cosymplecticConformalConnection flatCosymplectic5 p ≠
        leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) ∧
      (cosymplecticConformalConnection flatCosymplectic5 p).torsion ≠ 0 := by
  let p : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ x 0
  have hdim : 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by simp
  have hpL : p = (EuclideanSpace.proj (0 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) := rfl
  have hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 𝓘(ℝ) ∞ p := by
    rw [hpL]
    exact (EuclideanSpace.proj (0 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.contMDiff
  have hmvf : ∀ (x : EuclideanSpace ℝ (Fin 5))
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p x v = (EuclideanSpace.proj (0 : Fin 5)) v :=
    fun x v ↦ by
      have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 𝓘(ℝ) p x
          (EuclideanSpace.proj (0 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) := by
        rw [hpL]
        exact (EuclideanSpace.proj (0 : Fin 5) :
          EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
      have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x →L[ℝ] ℝ ↦ L v)
        h1.mfderiv
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact h2
  have hξ_eq : ∀ x : EuclideanSpace ℝ (Fin 5),
      flatCosymplectic5.ξ x = EuclideanSpace.single (4 : Fin 5) 1 := fun _ ↦ rfl
  have hξp : ∀ x : EuclideanSpace ℝ (Fin 5),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p x (flatCosymplectic5.ξ x) = 0 := fun x ↦ by
    rw [hmvf x, hξ_eq x]
    change (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0 = 0
    simp
  let e0 : ∀ x : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x :=
    fun _ ↦ EuclideanSpace.single (0 : Fin 5) 1
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 5),
      mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p x = e0 x := fun x ↦ by
    symm; rw [eq_mgradient_iff]; intro v; rw [hmvf x v]
    let v' : EuclideanSpace ℝ (Fin 5) := v
    change inner ℝ (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) v' = v' 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five]
    simp
  have hsat := cosymplecticConformalConnection_satisfiesContactConformalConditions
    isCosymplectic_flatCosymplectic5 hp hξp
  have htor : (cosymplecticConformalConnection flatCosymplectic5 p).torsion ≠ 0 := by
    intro htor0
    let u0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (0 : EuclideanSpace ℝ (Fin 5)) :=
      EuclideanSpace.single (0 : Fin 5) 1
    let u1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (0 : EuclideanSpace ℝ (Fin 5)) :=
      EuclideanSpace.single (1 : Fin 5) 1
    have hval := congrArg (fun T : ∀ x : EuclideanSpace ℝ (Fin 5),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x ↦ T 0 u0 u1) htor0
    rw [Pi.zero_apply, zero_apply, zero_apply, cosymplecticConformalConnection_def,
      cosymplecticAffineConnection_torsion, cosymplecticGradQ_apply, hgrad 0] at hval
    have hφ0 : flatCosymplectic5.φ 0 u0 = u1 := by
      change flatPhi5CLM (EuclideanSpace.single (0 : Fin 5) 1) = EuclideanSpace.single (1 : Fin 5) 1
      ext j
      fin_cases j <;> simp [flatPhi5CLM_apply]
    have hphi01 : phiForm flatCosymplectic5 0 u0 u1 = 1 := by
      rw [phiForm_apply, hφ0]
      change inner ℝ (EuclideanSpace.single (1 : Fin 5) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)) = 1
      simp
    rw [show e0 0 = u0 from rfl, hφ0, hphi01, mul_one, neg_smul, neg_eq_zero] at hval
    have h1' := congrArg (⟪·, u1⟫) hval
    rw [real_inner_smul_left, inner_zero_left] at h1'
    have hu11 : ⟪u1, u1⟫ = 1 := by
      change inner ℝ (EuclideanSpace.single (1 : Fin 5) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)) = 1
      simp
    linarith
  have hne : cosymplecticConformalConnection flatCosymplectic5 p ≠
      leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) :=
    fun heq ↦ htor (by rw [heq, torsion_leviCivitaConnection_eq_zero])
  exact ⟨hdim, isCosymplectic_flatCosymplectic5, hp, hξp, hsat.1, hsat.2, hne, htor⟩

end Witnesses

end Papers.arxiv_2105_09231
