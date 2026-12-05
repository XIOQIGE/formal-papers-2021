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

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import PaperLib.Geometry.Riemannian.WeylSchouten
public import Papers.arxiv_2105_09231.Defs
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Schouten
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Conformal and Complex Conformal Connections on Riemannian and Kähler Manifolds

Formalization of `Definition 1.1`, `Equations (1.1)–(1.3)`, and `Theorems 1.2–1.3` (`Section 1`,
lines 83–186) of `arXiv:2105.09231v1` (*On Cosymplectic Conformal Connections* by Punam Gupta),
together with:
- the prose characterizations of Levi-Civita connections and the Riemannian conformal connection
  (`Equation (1.2)`) and its curvature formula (`lines 93–133`);
- the repaired Weyl conformal flatness characterization (`Theorem 1.2`) via
  `PaperLib.Geometry.Riemannian.WeylSchouten`, plus a `4`-dimensional counterexample refuting
  the literal Schouten-tensor typo `C_{ji} = p_{ji}`;
- Yano's complex conformal connection on Kähler manifolds (`Theorem 1.3`, repaired `4 ≤ dim M`)
  with a `2`-dimensional counterexample on `EuclideanSpace ℝ (Fin 2)`.

(`Theorem 1.4` on vanishing of the Kähler Bochner curvature tensor is formalized in
`Papers/arxiv_2105_09231/KahlerBochner.lean`.)

## Source correspondence

- `main.tex` (`arXiv:2105.09231v1`), Section 1 (lines 83–186):
  `Definition 1.1`, `Equations (1.1)–(1.3)`, and `Theorems 1.2–1.3`.

## Formalization notes

- In `Theorem 1.2` (`line 149`), the text prints `C_{ji} = p_{ji}` instead of the negative
  Schouten tensor `C_{ji} = -P_{ji}`; see `not_weylTheorem_with_pji_subst`.
- In `Theorem 1.3` (`lines 156–183`), uniqueness and `q = J(∇p)` fail in real dimension `2`; see
  `counterexample_2d_kahler_conformal`.
-/

public section

open Bundle CovariantDerivative Riemannian.Tensor TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

private theorem exists_smooth_mdiff_section_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {x : M} (v : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) ∧ MDiffAt (T% X) x ∧ X x = v := by
  obtain ⟨X, hX, hXv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  exact ⟨X, hX, hX.contMDiffAt.mdifferentiableAt (by simp), hXv⟩

/-! ### Section 1.1: Properties of Conformal and Homothetic Mappings (`Definition 1.1`) -/

section ConformalMappingsProps

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I₁ x)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I₂ y)]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₃ P]
  [RiemannianBundle (fun z : P ↦ TangentSpace I₃ z)]

/-- The identity diffeomorphism is a conformal mapping with scale factor `0`. -/
theorem isConformalMappingWith_refl :
    IsConformalMappingWith (Diffeomorph.refl I₁ M ∞) (fun _ ↦ 0) := by
  rw [isConformalMappingWith_iff]
  refine ⟨contMDiff_const, fun x u v ↦ ?_⟩
  rw [Diffeomorph.coe_refl, mfderiv_id]
  change ⟪u, v⟫ = Real.exp (2 * 0) * ⟪u, v⟫
  simp

/-- The identity diffeomorphism is a homothetic mapping. -/
theorem isHomotheticMapping_refl :
    IsHomotheticMapping (I₁ := I₁) (M := M) (Diffeomorph.refl I₁ M ∞) :=
  isHomotheticMapping_iff.mpr ⟨0, isConformalMappingWith_refl⟩

/-- Every homothetic mapping is conformal. -/
theorem IsHomotheticMapping.isConformalMapping {f : M ≃ₘ^∞⟮I₁, I₂⟯ N}
    (hf : IsHomotheticMapping f) : IsConformalMapping f :=
  let ⟨c, hc⟩ := isHomotheticMapping_iff.mp hf
  isConformalMapping_iff.mpr ⟨fun _ ↦ c, hc⟩

/-- Composition of conformal mappings is conformal, with scale factor `p₁ + p₂ ∘ f₁`. -/
theorem IsConformalMappingWith.trans {f₁ : M ≃ₘ^∞⟮I₁, I₂⟯ N} {f₂ : N ≃ₘ^∞⟮I₂, I₃⟯ P}
    {p₁ : M → ℝ} {p₂ : N → ℝ} (hf₁ : IsConformalMappingWith f₁ p₁)
    (hf₂ : IsConformalMappingWith f₂ p₂) :
    IsConformalMappingWith (f₁.trans f₂) (fun x ↦ p₁ x + p₂ (f₁ x)) := by
  rw [isConformalMappingWith_iff] at hf₁ hf₂ ⊢
  refine ⟨hf₁.1.add (hf₂.1.comp f₁.contMDiff), fun x u v ↦ ?_⟩
  have hcomp : mfderiv I₁ I₃ (f₁.trans f₂) x =
      (mfderiv I₂ I₃ f₂ (f₁ x)).comp (mfderiv I₁ I₂ f₁ x) := by
    rw [Diffeomorph.coe_trans]
    exact f₁.mfderiv_comp_diffeomorph (by simp) f₂ x
  have hinner : ⟪mfderiv I₁ I₃ (f₁.trans f₂) x u, mfderiv I₁ I₃ (f₁.trans f₂) x v⟫ =
      ⟪mfderiv I₂ I₃ f₂ (f₁ x) (mfderiv I₁ I₂ f₁ x u),
        mfderiv I₂ I₃ f₂ (f₁ x) (mfderiv I₁ I₂ f₁ x v)⟫ :=
    congrArg (fun L : TangentSpace I₁ x →L[ℝ] TangentSpace I₃ ((f₁.trans f₂) x) ↦
      ⟪L u, L v⟫) hcomp
  rw [hinner, hf₂.2 (f₁ x), hf₁.2 x u v, mul_add, Real.exp_add]
  ring

/-- Composition of conformal mappings is conformal. -/
theorem IsConformalMapping.trans {f₁ : M ≃ₘ^∞⟮I₁, I₂⟯ N} {f₂ : N ≃ₘ^∞⟮I₂, I₃⟯ P}
    (hf₁ : IsConformalMapping f₁) (hf₂ : IsConformalMapping f₂) :
    IsConformalMapping (f₁.trans f₂) :=
  let ⟨_, hp₁⟩ := isConformalMapping_iff.mp hf₁
  let ⟨_, hp₂⟩ := isConformalMapping_iff.mp hf₂
  isConformalMapping_iff.mpr ⟨_, hp₁.trans hp₂⟩

/-- Composition of homothetic mappings is homothetic. -/
theorem IsHomotheticMapping.trans {f₁ : M ≃ₘ^∞⟮I₁, I₂⟯ N} {f₂ : N ≃ₘ^∞⟮I₂, I₃⟯ P}
    (hf₁ : IsHomotheticMapping f₁) (hf₂ : IsHomotheticMapping f₂) :
    IsHomotheticMapping (f₁.trans f₂) := by
  rcases isHomotheticMapping_iff.mp hf₁ with ⟨c₁, hc₁⟩
  rcases isHomotheticMapping_iff.mp hf₂ with ⟨c₂, hc₂⟩
  exact isHomotheticMapping_iff.mpr ⟨c₁ + c₂, hc₁.trans hc₂⟩

/-- The inverse of a conformal mapping with factor `p` is conformal with factor `-p ∘ f⁻¹`. -/
theorem IsConformalMappingWith.symm {f : M ≃ₘ^∞⟮I₁, I₂⟯ N} {p : M → ℝ}
    (hf : IsConformalMappingWith f p) :
    IsConformalMappingWith f.symm (fun y ↦ -p (f.symm y)) := by
  rw [isConformalMappingWith_iff] at hf ⊢
  refine ⟨(hf.1.comp f.symm.contMDiff).neg, fun y u v ↦ ?_⟩
  have hu : mfderiv I₁ I₂ f (f.symm y) (mfderiv I₂ I₁ f.symm y u) = u := by
    have h := f.mfderiv_apply_mfderiv_symm_apply (by simp) (f.symm y)
    rw [f.apply_symm_apply y] at h
    exact h u
  have hv : mfderiv I₁ I₂ f (f.symm y) (mfderiv I₂ I₁ f.symm y v) = v := by
    have h := f.mfderiv_apply_mfderiv_symm_apply (by simp) (f.symm y)
    rw [f.apply_symm_apply y] at h
    exact h v
  have hfg : ⟪u, v⟫ =
      Real.exp (2 * p (f.symm y)) * ⟪mfderiv I₂ I₁ f.symm y u, mfderiv I₂ I₁ f.symm y v⟫ := by
    have h := hf.2 (f.symm y) (mfderiv I₂ I₁ f.symm y u) (mfderiv I₂ I₁ f.symm y v)
    rw [hu, hv] at h
    have hpt : ∀ z : N, z = y → @inner ℝ (TangentSpace I₂ z) _ u v = ⟪u, v⟫ := by
      rintro z rfl; rfl
    exact (hpt (f (f.symm y)) (f.apply_symm_apply y)).symm.trans h
  have hexp : Real.exp (2 * -p (f.symm y)) = (Real.exp (2 * p (f.symm y)))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [hexp, hfg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- The inverse of a conformal mapping is conformal. -/
theorem IsConformalMapping.symm {f : M ≃ₘ^∞⟮I₁, I₂⟯ N} (hf : IsConformalMapping f) :
    IsConformalMapping f.symm :=
  let ⟨_, hp⟩ := isConformalMapping_iff.mp hf
  isConformalMapping_iff.mpr ⟨_, hp.symm⟩

/-- The inverse of a homothetic mapping is homothetic. -/
theorem IsHomotheticMapping.symm {f : M ≃ₘ^∞⟮I₁, I₂⟯ N} (hf : IsHomotheticMapping f) :
    IsHomotheticMapping f.symm :=
  let ⟨c, hc⟩ := isHomotheticMapping_iff.mp hf
  isHomotheticMapping_iff.mpr ⟨-c, hc.symm⟩

end ConformalMappingsProps

/-! ### Section 1.2: Levi-Civita and Riemannian Conformal Connections (`lines 93–133`) -/

section RiemannianConformalConnection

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

private theorem mdifferentiableAt_rescaledMetricCLM
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ rescaledMetricCLM p y (σ y) (τ y)) x := by
  intro σ τ hσ hτ
  have hfun : (fun y ↦ rescaledMetricCLM p y (σ y) (τ y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪σ y, τ y⟫ :=
    funext fun y ↦ rescaledMetricCLM_apply p y (σ y) (τ y)
  rw [hfun]
  exact (mdifferentiableAt_exp_two_mul (hp.contMDiffAt.mdifferentiableAt (by simp))).mul
    (TauCeti.Manifold.mdifferentiableAt_inner hσ hτ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [instR : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A linear connection is symmetric (`cov.torsion = 0`) and metric-compatible if and only if
it is a Levi-Civita connection (`lines 101–103`). -/
theorem torsion_eq_zero_and_isMetricCompatible_iff_isLeviCivitaConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (cov.torsion = 0 ∧ cov.IsMetricCompatible (M := M) (V := TangentSpace I)) ↔
      cov.IsLeviCivitaConnection (I := I) (M := M) :=
  ⟨fun ⟨ht, hm⟩ ↦ ⟨hm, ht⟩, fun h ↦ ⟨h.torsion, h.isMetricCompatible⟩⟩

/-- Pointwise evaluation of `conformalAffineConnection I M p`. -/
@[simp]
theorem conformalAffineConnection_apply (p : M → ℝ) (Y : Π x : M, TangentSpace I x)
    (x : M) (v : TangentSpace I x) :
    conformalAffineConnection I M p Y x v =
      leviCivitaConnection I M Y x v +
        conformalConnectionTensor I (fun y ↦ Real.exp (2 * p y)) x (Y x) v := by
  rw [conformalAffineConnection_def, CovariantDerivative.addOneForm_apply, add_apply]

/-- `conformalAffineConnection` evaluates explicitly to
`∇_v Y + dp(v) Y + dp(Y) v - ⟪Y, v⟫ ∇p` (`Equation (1.2)`). -/
theorem conformalAffineConnection_apply_of_mdifferentiableAt (p : M → ℝ) (x : M)
    (Y : Π y : M, TangentSpace I y) (v : TangentSpace I x) :
    conformalAffineConnection I M p Y x v =
      leviCivitaConnection I M Y x v +
        mvfderiv I p x v • Y x + mvfderiv I p x (Y x) • v -
        ⟪Y x, v⟫ • mgradient I p x := by
  rw [conformalAffineConnection_apply, conformalConnectionTensor_exp_two_mul_apply]
  module

/-- The Riemannian conformal connection `conformalAffineConnection I M p` is torsion-free
(`Γ_{ji}^h` is symmetric). -/
theorem torsion_conformalAffineConnection_eq_zero (p : M → ℝ) :
    (conformalAffineConnection I M p).torsion = 0 := by
  rw [conformalAffineConnection_def]
  exact (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1
    (CovariantDerivative.isTorsionFree_addOneForm
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
        (torsion_leviCivitaConnection_eq_zero I (M := M)))
      (conformalConnectionTensor_comm _))

omit instR [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffCovariantDerivative_addOneForm [T2Space M]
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

/-- Smoothness (`ContMDiffCovariantDerivative`) of `conformalAffineConnection I M p`
when `p` is `C^∞`. -/
theorem contMDiffCovariantDerivative_conformalAffineConnection [T2Space M]
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ContMDiffCovariantDerivative (conformalAffineConnection I M p) ∞ := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using inferInstanceAs (IsManifold I ∞ M)
  have hf0 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (2 * p y)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hp)
  have hf : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) (fun y ↦ Real.exp (2 * p y)) :=
    hf0.of_le (by simp)
  rw [conformalAffineConnection_def]
  exact contMDiffCovariantDerivative_addOneForm (leviCivitaConnection I M) _ fun {σ X} hσ hX ↦
    contMDiff_conformalConnectionTensor_apply (n := ∞) hf (fun _ ↦ (Real.exp_pos _).ne') hσ hX

private theorem derivBilinearTensor_addOneForm_rescaledMetricCLM [T2Space M]
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) (u v w : TangentSpace I x) :
    ((leviCivitaConnection I M).addOneForm A).derivBilinearTensor (rescaledMetricCLM p) x u v w =
      Real.exp (2 * p x) *
        (2 * mvfderiv I p x w * ⟪u, v⟫ - ⟪A x u w, v⟫ - ⟪u, A x v w⟫) := by
  have hp' : MDiffAt p x := hp.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨Y, -, hYd, hYu⟩ := exists_smooth_mdiff_section_eq u
  obtain ⟨Z, -, hZd, hZv⟩ := exists_smooth_mdiff_section_eq v
  obtain ⟨W, -, -, hWw⟩ := exists_smooth_mdiff_section_eq w
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    W hYd hZd
  dsimp only at hm
  rw [hWw, hYu, hZv] at hm
  have hfun : (fun y ↦ rescaledMetricCLM p y (Y y) (Z y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪Y y, Z y⟫ :=
    funext fun y ↦ rescaledMetricCLM_apply p y (Y y) (Z y)
  rw [← hYu, ← hZv,
    ((leviCivitaConnection I M).addOneForm A).derivBilinearTensor_apply
      (mdifferentiableAt_rescaledMetricCLM hp x) hYd hZd w,
    hfun, mvfderiv_fun_mul (mdifferentiableAt_exp_two_mul hp')
      (TauCeti.Manifold.mdifferentiableAt_inner hYd hZd)]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_exp_two_mul hp',
    rescaledMetricCLM_apply, CovariantDerivative.addOneForm_apply,
    inner_add_left, inner_add_right, hYu, hZv]
  rw [hm]
  ring

/-- On a smooth manifold with smooth `p`, `conformalAffineConnection I M p` preserves the
conformally rescaled metric `rescaledMetricCLM p` (`D_k(e^{2p} g_{ji}) = 0`, lines 121–124). -/
theorem derivBilinearTensor_rescaledMetricCLM_conformalAffineConnection [T2Space M]
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) :
    (conformalAffineConnection I M p).derivBilinearTensor (rescaledMetricCLM p) x = 0 := by
  ext u v w
  rw [conformalAffineConnection_def,
    derivBilinearTensor_addOneForm_rescaledMetricCLM hp _ x u v w]
  simp only [conformalConnectionTensor_exp_two_mul_apply, inner_sub_left, inner_add_left,
    inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_mgradient, inner_mgradient_right, zero_apply]
  rw [real_inner_comm w v]
  ring

/-- The Riemannian conformal connection `conformalAffineConnection I M p` is the Levi-Civita
connection of the conformally rescaled metric `g.rescale (fun x ↦ exp (2 * p x))`. -/
theorem conformalAffineConnection_eq_leviCivitaConnection_rescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    let hf : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (2 * p y)) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hp)
    conformalAffineConnection I M p Y x =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
        leviCivitaConnection I M Y x) := by
  obtain ⟨_⟩ := instR
  dsimp only at hg
  subst hg
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  intro hf
  ext u
  have hres := Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_rescale_apply
    g (by simp) hf (fun _ ↦ Real.exp_pos _) (Y := Y) (x := x) hY u
  rw [conformalAffineConnection_apply]
  exact hres.symm

/-- The Riemannian symmetric `(0, 2)`-tensor `p₂(u, v) = Hess p(u, v) - dp(u) dp(v) +
(1/2) ‖∇p‖² ⟪u, v⟫` governing the conformal change of Riemann curvature (`Equation (1.3)`). -/
def conformalRiemannianP2 (p : M → ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  hessian I p x u v - mvfderiv I p x u * mvfderiv I p x v +
    (1 / 2 : ℝ) * conformalLambda I p x * ⟪u, v⟫

theorem conformalRiemannianP2_def (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    conformalRiemannianP2 p x u v =
      hessian I p x u v - mvfderiv I p x u * mvfderiv I p x v +
        (1 / 2 : ℝ) * conformalLambda I p x * ⟪u, v⟫ := by rfl

/-- Metric-raised endomorphism `p_k^h = p_{kt} g^{th}` of `conformalRiemannianP2`. -/
def conformalRiemannianPOp (p : M → ℝ) (x : M) (u : TangentSpace I x) : TangentSpace I x :=
  leviCivitaConnection I M (mgradient I p) x u -
    mvfderiv I p x u • mgradient I p x +
    ((1 / 2 : ℝ) * conformalLambda I p x) • u

theorem conformalRiemannianPOp_def (p : M → ℝ) (x : M) (u : TangentSpace I x) :
    conformalRiemannianPOp p x u =
      leviCivitaConnection I M (mgradient I p) x u -
        mvfderiv I p x u • mgradient I p x +
        ((1 / 2 : ℝ) * conformalLambda I p x) • u := by rfl

@[simp]
theorem inner_conformalRiemannianPOp_left (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    ⟪conformalRiemannianPOp p x u, v⟫ = conformalRiemannianP2 p x u v := by
  rw [conformalRiemannianPOp_def, conformalRiemannianP2_def, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hessian_def, inner_mgradient]

/-- **Curvature formula under conformal change** (`lines 125–133`): the Riemann curvature tensor
of the rescaled metric `e^{2p} g` (matching `conformalAffineConnection I M p`) satisfies
`R^(e^{2p}g)(u, v) w = K(u, v) w - (p₂(v, w) • u - p₂(u, w) • v + ⟪v, w⟫ • pOp u - ⟪u, w⟫ • pOp v)`.
(Here `-conformalRiemannianP2` matches the paper's `p_{ji}` sign under `R(u, v) w`.) -/
theorem curvatureTensor_conformal_rescale [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) (u v w : TangentSpace I x) :
    let hf : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (2 * p y)) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hp)
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      (leviCivitaConnection I M).curvatureTensor x u v w) =
    (leviCivitaConnection I M).curvatureTensor x u v w -
      (conformalRiemannianP2 p x v w • u - conformalRiemannianP2 p x u w • v +
        ⟪v, w⟫ • conformalRiemannianPOp p x u - ⟪u, w⟫ • conformalRiemannianPOp p x v) := by
  obtain ⟨_⟩ := instR
  dsimp only at hg
  subst hg
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  intro hf
  have hcurv := Bundle.ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_rescale
    g hf (fun _ ↦ Real.exp_pos _) (fun _ ↦ rfl) x u v w
  refine hcurv.trans ?_
  rw [conformalRiemannianP2_def, conformalRiemannianP2_def, conformalRiemannianPOp_def,
    conformalRiemannianPOp_def, conformalLambda_apply, real_inner_self_eq_norm_sq]
  module

/-- Curvature tensor of `conformalAffineConnection I M p` equals the curvature tensor of
`g.rescale (fun y ↦ exp (2 * p y))`. -/
theorem curvatureTensor_conformalAffineConnection [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) (u v w : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_conformalAffineConnection hp
    (conformalAffineConnection I M p).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w -
        (conformalRiemannianP2 p x v w • u - conformalRiemannianP2 p x u w • v +
          ⟪v, w⟫ • conformalRiemannianPOp p x u - ⟪u, w⟫ • conformalRiemannianPOp p x v) := by
  intro _
  have hf : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (2 * p y)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hp)
  have h1 : ∀ {Y : Π y : M, TangentSpace I y} {y : M}, MDiffAt (T% Y) y →
      conformalAffineConnection I M p Y y =
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
          ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
          leviCivitaConnection I M Y y) :=
    fun hY ↦ conformalAffineConnection_eq_leviCivitaConnection_rescale g hg hp hY
  obtain ⟨X, hX, -, rfl⟩ := exists_smooth_mdiff_section_eq u
  obtain ⟨Y, hY, -, rfl⟩ := exists_smooth_mdiff_section_eq v
  obtain ⟨Z, hZ, -, rfl⟩ := exists_smooth_mdiff_section_eq w
  have hcurv := curvatureTensor_conformal_rescale g hg hp x (X x) (Y x) (Z x)
  rw [← hcurv]
  have hcov_res :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
        (leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x)) =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
        (leviCivitaConnection I M).curvatureOperator X Y Z x) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩
    exact (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ
  have hZ_diff : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hXZ_diff : MDiffAt (T% fun y ↦
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
        leviCivitaConnection I M Z y (X y))) x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩
    exact ((leviCivitaConnection I M).contMDiff_apply hX (by simpa using hZ)).mdifferentiableAt
      (by simp)
  have hYZ_diff : MDiffAt (T% fun y ↦
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
        leviCivitaConnection I M Z y (Y y))) x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩
    exact ((leviCivitaConnection I M).contMDiff_apply hY (by simpa using hZ)).mdifferentiableAt
      (by simp)
  rw [(conformalAffineConnection I M p).curvatureTensor_apply x hX hY hZ, hcov_res]
  exact CovariantDerivative.curvatureOperator_congr_covariantDerivative
    (cov := conformalAffineConnection I M p)
    (cov' := (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(g.rescale _ hf fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      leviCivitaConnection I M))
    (fun σ y hσ ↦ h1 hσ) hZ_diff hXZ_diff hYZ_diff

end RiemannianConformalConnection

/-! ### Theorem 1.2: Weyl Conformal Curvature Characterization and Erratum Counterexample -/

section Theorem12

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [instR : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Repaired negative Schouten tensor
`C_{ji} = -P_{ji} = -(n - 2)⁻¹ (K_{ji} - K / (2(n - 1)) g_{ji})` of `Theorem 1.2`. -/
def riemannianSchoutenNeg (x : M) (u v : TangentSpace I x) : ℝ :=
  -(leviCivitaConnection I M).schoutenTensor x u v

@[simp]
theorem riemannianSchoutenNeg_apply (x : M) (u v : TangentSpace I x) :
    riemannianSchoutenNeg x u v = -(leviCivitaConnection I M).schoutenTensor x u v := by rfl

/-- Metric-raised endomorphism `C_k^h = C_{kt} g^{th}` of `riemannianSchoutenNeg`. -/
def riemannianSchoutenNegOp (x : M) (u : TangentSpace I x) : TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rieszDual (I := I) x (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ riemannianSchoutenNeg x u v
      map_add' := fun v₁ v₂ ↦ by simp only [riemannianSchoutenNeg_apply, map_add, neg_add]
      map_smul' := fun c v ↦ by
        simp only [riemannianSchoutenNeg_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_neg] })

@[simp]
theorem inner_riemannianSchoutenNegOp_left (x : M) (u v : TangentSpace I x) :
    ⟪riemannianSchoutenNegOp x u, v⟫ = riemannianSchoutenNeg x u v := by
  simp [riemannianSchoutenNegOp]

/-- The `(1, 3)` Weyl conformal curvature tensor
`C_{kji}^h = K_{kji}^h + δ_k^h C_{ji} - δ_j^h C_{ki} + C_k^h g_{ji} - C_j^h g_{ki}`
(`Theorem 1.2`). -/
def riemannianWeylTensor (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  (leviCivitaConnection I M).curvatureTensor x u v w +
    riemannianSchoutenNeg x v w • u - riemannianSchoutenNeg x u w • v +
    ⟪v, w⟫ • riemannianSchoutenNegOp x u - ⟪u, w⟫ • riemannianSchoutenNegOp x v

theorem riemannianWeylTensor_def (x : M) (u v w : TangentSpace I x) :
    riemannianWeylTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        riemannianSchoutenNeg x v w • u - riemannianSchoutenNeg x u w • v +
        ⟪v, w⟫ • riemannianSchoutenNegOp x u - ⟪u, w⟫ • riemannianSchoutenNegOp x v := by rfl

/-- Pairing `riemannianWeylTensor` with `z` matches `(leviCivitaConnection I M).weylTensor`
identically. -/
theorem inner_riemannianWeylTensor_eq_weylTensor (x : M) (u v w z : TangentSpace I x) :
    ⟪riemannianWeylTensor x u v w, z⟫ = (leviCivitaConnection I M).weylTensor x u v w z := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hPs := (IsMetricCompatible.schoutenTensor_isSymm _ hmc ht x).eq
  simp only [RingHom.id_apply] at hPs
  rw [riemannianWeylTensor_def, weylTensor_apply, riemannCurvatureTensor_apply,
    LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_riemannianSchoutenNegOp_left, riemannianSchoutenNeg_apply, innerₗ_apply_apply]
  rw [hPs v w, hPs u w]
  ring

/-- **Theorem 1.2 (repaired, `4 ≤ dim M`)**: on a boundaryless smooth Riemannian manifold `(M, g)`
of dimension `n ≥ 4`, `g` is locally conformally flat if and only if `riemannianWeylTensor = 0`. -/
theorem isLocallyConformallyFlat_iff_riemannianWeylTensor_eq_zero [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric) (hn : 4 ≤ Module.finrank ℝ E) :
    g.IsLocallyConformallyFlat ↔
      ∀ (x : M) (u v w : TangentSpace I x), riemannianWeylTensor x u v w = 0 := by
  obtain ⟨_⟩ := instR
  dsimp only at hg
  subst hg
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  rw [g.isLocallyConformallyFlat_iff_weylTensor_eq_zero_of_boundaryless hn]
  constructor
  · intro hW x u v w
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_riemannianWeylTensor_eq_weylTensor, hW x, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply, inner_zero_left]
  · intro hRW _ x
    ext u v w z
    rw [← inner_riemannianWeylTensor_eq_weylTensor, hRW x u v w, inner_zero_left,
      LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mgradient_eq_of_riemannianBundle_eq
    {g : RiemannianMetric (fun x : M ↦ TangentSpace I x)} (hg : RiemannianBundle.g = g)
    (f : M → ℝ) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g⟩;
      mgradient I f) = mgradient I f := by
  obtain ⟨_⟩ := instR
  dsimp only at hg
  subst hg
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_eq_of_riemannianBundle_eq
    {g : RiemannianMetric (fun x : M ↦ TangentSpace I x)} (hg : RiemannianBundle.g = g)
    (x : M) (a b : TangentSpace I x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g⟩;
      inner ℝ a b) = inner ℝ a b := by
  obtain ⟨_⟩ := instR
  dsimp only at hg
  subst hg
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem norm_eq_of_riemannianBundle_eq
    {g : RiemannianMetric (fun x : M ↦ TangentSpace I x)} (hg : RiemannianBundle.g = g)
    (x : M) (a : TangentSpace I x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g⟩;
      ‖a‖) = ‖a‖ := by
  obtain ⟨_⟩ := instR
  dsimp only at hg
  subst hg
  rfl

omit [T2Space M] in
private theorem leviCivitaConnection_eq_of_riemannianBundle_eq
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : RiemannianBundle.g = g.toRiemannianMetric) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩;
      leviCivitaConnection I M) = leviCivitaConnection I M := by
  obtain ⟨_⟩ := instR
  dsimp only at hg
  subst hg
  rfl

private theorem weyl_pji_counterexample_curv :
    let E4 := EuclideanSpace ℝ (Fin 4)
    let f : E4 → ℝ := fun x ↦ Real.exp (2 * x 0)
    let hf : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ f :=
      Real.contDiff_exp.comp_contMDiff
        (contMDiff_const.mul
          (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contMDiff)
    let g := ((riemannianMetricVectorSpace E4).ofLE le_top).rescale f hf (fun _ ↦ Real.exp_pos _)
    let x₀ : E4 := 0
    let u : TangentSpace 𝓘(ℝ, E4) x₀ :=
      (tangentSpaceCastModel 𝓘(ℝ, E4) x₀).symm (EuclideanSpace.single (1 : Fin 4) 1)
    let v : TangentSpace 𝓘(ℝ, E4) x₀ :=
      (tangentSpaceCastModel 𝓘(ℝ, E4) x₀).symm (EuclideanSpace.single (2 : Fin 4) 1)
    (let _ : RiemannianBundle (fun x : E4 ↦ TangentSpace 𝓘(ℝ, E4) x) := ⟨g.toRiemannianMetric⟩;
      (leviCivitaConnection 𝓘(ℝ, E4) E4).curvatureTensor x₀ u v u) ≠ 0 := by
  intro E4 f hf g x₀ u v
  let g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E4) ∞ E4 (fun x : E4 ↦ TangentSpace 𝓘(ℝ, E4) x) :=
    (riemannianMetricVectorSpace E4).ofLE le_top
  let φ : E4 → ℝ := fun x ↦ x 0
  have hfφ : ∀ x, f x = Real.exp (2 * φ x) := fun _ ↦ rfl
  have hcurv0 : (leviCivitaConnection 𝓘(ℝ, E4) E4).curvatureTensor x₀ u v u = 0 := by
    rw [TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
    simp
  have hmvf : ∀ (y : E4) (w : TangentSpace 𝓘(ℝ, E4) y),
      mvfderiv 𝓘(ℝ, E4) φ y w = (let w' : E4 := w; w' 0) := by
    intro y w
    have h1 : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ) φ y
        (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) :=
      (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
    have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ ↦ L w) h1.mfderiv
    rw [mvfderiv_apply_eq_mfderiv_apply]
    exact h2
  have hgrad : ∀ y : E4, mgradient 𝓘(ℝ, E4) φ y =
      (tangentSpaceCastModel 𝓘(ℝ, E4) y).symm (EuclideanSpace.single (0 : Fin 4) 1) := by
    intro y
    symm
    rw [eq_mgradient_iff]
    intro w
    rw [hmvf y w]
    let w' : E4 := w
    have h1 : ⟪(tangentSpaceCastModel 𝓘(ℝ, E4) y).symm (EuclideanSpace.single (0 : Fin 4) 1), w⟫ =
        inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) w' := rfl
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [w']
  have hcov_grad : leviCivitaConnection 𝓘(ℝ, E4) E4 (mgradient 𝓘(ℝ, E4) φ) x₀ = 0 := by
    have hconst : mgradient 𝓘(ℝ, E4) φ =
        fun y : E4 ↦ (tangentSpaceCastModel 𝓘(ℝ, E4) y).symm
          (EuclideanSpace.single (0 : Fin 4) 1) := funext hgrad
    rw [hconst]
    exact TauCeti.Manifold.leviCivitaConnection_const_model_space
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) x₀
  have hnorm_grad : ‖mgradient 𝓘(ℝ, E4) φ x₀‖ ^ 2 = 1 := by
    rw [hgrad x₀, ← real_inner_self_eq_norm_sq]
    change inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 1
    simp
  have hu0 : mvfderiv 𝓘(ℝ, E4) φ x₀ u = 0 := by
    rw [hmvf x₀ u]
    change (EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : E4) 0 = 0
    simp
  have hv0 : mvfderiv 𝓘(ℝ, E4) φ x₀ v = 0 := by
    rw [hmvf x₀ v]
    change (EuclideanSpace.single (2 : Fin 4) (1 : ℝ) : E4) 0 = 0
    simp
  have huu : inner ℝ u u = 1 := by
    change inner ℝ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = 1
    simp
  have hvu : inner ℝ v u = 0 := by
    change inner ℝ (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp
  have hg₀ : RiemannianBundle.g = g₀.toRiemannianMetric := by
    rw [Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]
    rfl
  have hcurv := Bundle.ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_rescale
    g₀ hf (fun _ ↦ Real.exp_pos _) hfφ x₀ u v u
  have hg_eq : g = g₀.rescale f hf (fun _ ↦ Real.exp_pos _) := rfl
  intro h0
  rw [hg_eq, hcurv] at h0
  simp only [hessian_def] at h0
  have hcurv_eq :=
    Bundle.ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_eq_of_riemannianBundle_eq
      hg₀ x₀
  rw [hcurv_eq,
    leviCivitaConnection_eq_of_riemannianBundle_eq hg₀,
    mgradient_eq_of_riemannianBundle_eq hg₀,
    norm_eq_of_riemannianBundle_eq hg₀] at h0
  simp_rw [inner_eq_of_riemannianBundle_eq hg₀] at h0
  rw [hcurv0, hcov_grad, hu0, hv0, hnorm_grad, huu, hvu] at h0
  simp only [zero_apply, inner_zero_left, zero_smul, add_zero, sub_zero, smul_zero, zero_mul,
    one_smul, zero_sub, neg_neg] at h0
  have hv2 := congrArg (fun z : TangentSpace 𝓘(ℝ, E4) x₀ ↦ (let z' : E4 := z; z' 2)) h0
  change (EuclideanSpace.single (2 : Fin 4) (1 : ℝ) : E4) 2 = (0 : E4) 2 at hv2
  simp at hv2

/-- **Counterexample to literal `C_{ji} = p_{ji}` in `Theorem 1.2`**
(`README.md` `## Formalization Notes`, item 1): on `E = EuclideanSpace ℝ (Fin 4)`, take the
conformally flat metric `g = g₀.rescale (fun x ↦ exp (2 * x 0))` and its flattening conformal
factor `p(x) = -x 0`. Then `g` is locally conformally flat and `e^{2p} g = g₀` is flat Euclidean,
yet the literal formula `K_{kji}^h + δ_k^h p_{ji} - ... = 2 • K_{kji}^h` is nonzero at `x₀ = 0`
since `K(e₁, e₂) e₁ = e₂ ≠ 0`. -/
theorem not_weylTheorem_with_pji_subst :
    let E4 := EuclideanSpace ℝ (Fin 4)
    let f : E4 → ℝ := fun x ↦ Real.exp (2 * x 0)
    let hf : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ f :=
      Real.contDiff_exp.comp_contMDiff
        (contMDiff_const.mul
          (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contMDiff)
    let g := ((riemannianMetricVectorSpace E4).ofLE le_top).rescale f hf (fun _ ↦ Real.exp_pos _)
    let p : E4 → ℝ := fun x ↦ -x 0
    g.IsLocallyConformallyFlat ∧
      ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ p ∧
      (∀ hp_exp : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y ↦ Real.exp (2 * p y)),
        g.rescale (fun y ↦ Real.exp (2 * p y)) hp_exp (fun _ ↦ Real.exp_pos _) =
          (riemannianMetricVectorSpace E4).ofLE le_top) ∧
      let _ : RiemannianBundle (fun x : E4 ↦ TangentSpace 𝓘(ℝ, E4) x) := ⟨g.toRiemannianMetric⟩
      ∃ (x : E4) (u v w : TangentSpace 𝓘(ℝ, E4) x),
        (leviCivitaConnection 𝓘(ℝ, E4) E4).curvatureTensor x u v w +
          conformalRiemannianP2 p x v w • u - conformalRiemannianP2 p x u w • v +
          ⟪v, w⟫ • conformalRiemannianPOp p x u -
          ⟪u, w⟫ • conformalRiemannianPOp p x v ≠ 0 := by
  intro E4 f hf g p
  have hp : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ p :=
    (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contMDiff.neg
  have hflat : ∀ hp_exp : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y ↦ Real.exp (2 * p y)),
      g.rescale (fun y ↦ Real.exp (2 * p y)) hp_exp (fun _ ↦ Real.exp_pos _) =
        (riemannianMetricVectorSpace E4).ofLE le_top := fun hp_exp ↦ by
    apply ContMDiffRiemannianMetric.ext; intro b v w
    rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.rescale_inner,
      ← mul_assoc, ← Real.exp_add]
    have hexp : 2 * p b + 2 * b 0 = 0 := by dsimp only [p]; ring
    simp [hexp]
  have hres0 :
      (let _ : RiemannianBundle (fun z : E4 ↦ TangentSpace 𝓘(ℝ, E4) z) :=
        ⟨(g.rescale (fun y ↦ Real.exp (2 * p y))
          (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hp))
          (fun _ ↦ Real.exp_pos _)).toRiemannianMetric⟩;
        (leviCivitaConnection 𝓘(ℝ, E4) E4).curvatureTensor (0 : E4)) = 0 := by
    have hg₀ : RiemannianBundle.g =
        (g.rescale (fun y ↦ Real.exp (2 * p y))
          (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hp))
          (fun _ ↦ Real.exp_pos _)).toRiemannianMetric := by
      rw [hflat, ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl
    rw [ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_eq_of_riemannianBundle_eq
      hg₀ 0, TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  refine ⟨TauCeti.Manifold.isLocallyConformallyFlat_rescale_model_space hf
      (fun _ ↦ Real.exp_pos _), hp, hflat, ?_⟩
  let _ : RiemannianBundle (fun x : E4 ↦ TangentSpace 𝓘(ℝ, E4) x) := ⟨g.toRiemannianMetric⟩
  let x₀ : E4 := 0
  let u : TangentSpace 𝓘(ℝ, E4) x₀ :=
    (tangentSpaceCastModel 𝓘(ℝ, E4) x₀).symm (EuclideanSpace.single (1 : Fin 4) 1)
  let v : TangentSpace 𝓘(ℝ, E4) x₀ :=
    (tangentSpaceCastModel 𝓘(ℝ, E4) x₀).symm (EuclideanSpace.single (2 : Fin 4) 1)
  refine ⟨x₀, u, v, u, ?_⟩
  have hcurv_res := curvatureTensor_conformal_rescale g rfl hp x₀ u v u
  dsimp only at hcurv_res
  rw [hres0] at hcurv_res
  simp only [LinearMap.zero_apply] at hcurv_res
  have hP := (sub_eq_zero.mp hcurv_res.symm).symm
  rw [show (leviCivitaConnection 𝓘(ℝ, E4) E4).curvatureTensor x₀ u v u +
        conformalRiemannianP2 p x₀ v u • u - conformalRiemannianP2 p x₀ u u • v +
        ⟪v, u⟫ • conformalRiemannianPOp p x₀ u - ⟪u, u⟫ • conformalRiemannianPOp p x₀ v =
      (leviCivitaConnection 𝓘(ℝ, E4) E4).curvatureTensor x₀ u v u +
        (conformalRiemannianP2 p x₀ v u • u - conformalRiemannianP2 p x₀ u u • v +
          ⟪v, u⟫ • conformalRiemannianPOp p x₀ u -
          ⟪u, u⟫ • conformalRiemannianPOp p x₀ v) from by module,
    hP, ← two_smul ℝ]
  exact smul_ne_zero two_ne_zero weyl_pji_counterexample_curv

end Theorem12

/-! ### Theorem 1.3: Yano's Complex Conformal Connection (`lines 156–183`) -/

section Theorem13

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Fundamental Kähler `2`-form `φ_{ji} = ⟪J u, v⟫` (`lines 169–170`). -/
def kahlerOmega (J : SmoothAlmostComplexStructure I M) (x : M) (u v : TangentSpace I x) : ℝ :=
  ⟪J x u, v⟫

@[simp]
theorem kahlerOmega_apply (J : SmoothAlmostComplexStructure I M) (x : M)
    (u v : TangentSpace I x) :
    kahlerOmega J x u v = ⟪J x u, v⟫ := by rfl

variable [FiniteDimensional ℝ E]

/-- The `J`-rotated gradient `q^h = J(∇p)` (`q_i = -p_t φ_i^t`, line 181). -/
def kahlerGradQ (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M) :
    TangentSpace I x :=
  J x (mgradient I p x)

@[simp]
theorem kahlerGradQ_apply (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M) :
    kahlerGradQ J p x = J x (mgradient I p x) := by rfl

/-- Difference `(1, 2)`-tensor `A_{ji}^h = δ_j^h p_i + δ_i^h p_j - g_{ji} p^h +
φ_j^h U_i + φ_i^h U_j - φ_{ji} U^h` on an almost Hermitian manifold. -/
def kahlerAffineOneForm (J : SmoothAlmostComplexStructure I M)
    (P Q : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  mkBilinCLM
    (fun y₀ x₀ ↦
      ⟪P x, y₀⟫ • x₀ + ⟪P x, x₀⟫ • y₀ - ⟪x₀, y₀⟫ • P x +
        ⟪Q x, y₀⟫ • J x x₀ + ⟪Q x, x₀⟫ • J x y₀ - kahlerOmega J x x₀ y₀ • Q x)
    (fun y₁ y₂ x₀ ↦ by
      simp only [kahlerOmega_apply, inner_add_right, map_add, smul_add, add_smul, sub_eq_add_neg,
        neg_add_rev]
      module)
    (fun c y₀ x₀ ↦ by
      simp only [kahlerOmega_apply, real_inner_smul_right, map_smul, smul_sub, smul_add, smul_smul]
      module)
    (fun y₀ x₁ x₂ ↦ by
      simp only [kahlerOmega_apply, inner_add_left, inner_add_right, map_add, smul_add, add_smul,
        sub_eq_add_neg, neg_add_rev]
      module)
    (fun c y₀ x₀ ↦ by
      simp only [kahlerOmega_apply, real_inner_smul_left, real_inner_smul_right, map_smul,
        smul_sub, smul_add, smul_smul]
      module)

@[simp]
theorem kahlerAffineOneForm_apply (J : SmoothAlmostComplexStructure I M)
    (P Q : Π x : M, TangentSpace I x) (x : M) (y₀ x₀ : TangentSpace I x) :
    kahlerAffineOneForm J P Q x y₀ x₀ =
      ⟪P x, y₀⟫ • x₀ + ⟪P x, x₀⟫ • y₀ - ⟪x₀, y₀⟫ • P x +
        ⟪Q x, y₀⟫ • J x x₀ + ⟪Q x, x₀⟫ • J x y₀ - kahlerOmega J x x₀ y₀ • Q x := by
  simp [kahlerAffineOneForm]

/-- The rescaled fundamental `2`-form `e^{2p} φ_{ji}` as a continuous bilinear form on `T_x M`. -/
def rescaledOmegaCLM (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  Real.exp (2 * p x) •
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ kahlerOmega J x u v
            map_add' := fun v₁ v₂ ↦ by simp [kahlerOmega, inner_add_right]
            map_smul' := fun c v ↦ by simp [kahlerOmega, real_inner_smul_right] }
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp [kahlerOmega, inner_add_left]
        map_smul' := fun c u ↦ by
          ext v; simp [kahlerOmega, real_inner_smul_left] }

@[simp]
theorem rescaledOmegaCLM_apply (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    rescaledOmegaCLM J p x u v = Real.exp (2 * p x) * kahlerOmega J x u v := by
  simp [rescaledOmegaCLM]

/-- Axioms characterizing Yano's complex conformal connection (`Theorem 1.3`, lines 161–168):
`D_k(e^{2p} g_{ji}) = 0`, `D_k(e^{2p} φ_{ji}) = 0`, and `T(u, v) = -2 φ_{ji} U^h`. -/
def SatisfiesComplexConformalConditions (J : SmoothAlmostComplexStructure I M) (p : M → ℝ)
    (U : Π x : M, TangentSpace I x)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  (∀ x : M, cov.derivBilinearTensor (rescaledMetricCLM p) x = 0) ∧
    (∀ x : M, cov.derivBilinearTensor (rescaledOmegaCLM J p) x = 0) ∧
    (∀ (x : M) (u v : TangentSpace I x), cov.torsion x u v = -(2 * kahlerOmega J x u v) • U x)

@[simp]
theorem satisfiesComplexConformalConditions_iff {J : SmoothAlmostComplexStructure I M}
    {p : M → ℝ} {U : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} :
    SatisfiesComplexConformalConditions J p U cov ↔
      (∀ x : M, cov.derivBilinearTensor (rescaledMetricCLM p) x = 0) ∧
        (∀ x : M, cov.derivBilinearTensor (rescaledOmegaCLM J p) x = 0) ∧
        (∀ (x : M) (u v : TangentSpace I x),
          cov.torsion x u v = -(2 * kahlerOmega J x u v) • U x) := by rfl

private theorem inner_kahlerAffineOneForm (J : SmoothAlmostComplexStructure I M)
    (hJ : J.IsRiemannianHermitian) (P Q : Π x : M, TangentSpace I x)
    (x : M) (y₀ x₀ z : TangentSpace I x) :
    ⟪kahlerAffineOneForm J P Q x y₀ x₀, z⟫ =
      ⟪P x, y₀⟫ * ⟪x₀, z⟫ + ⟪P x, x₀⟫ * ⟪y₀, z⟫ - ⟪x₀, y₀⟫ * ⟪P x, z⟫ +
        ⟪Q x, y₀⟫ * kahlerOmega J x x₀ z + ⟪Q x, x₀⟫ * kahlerOmega J x y₀ z -
        kahlerOmega J x x₀ y₀ * ⟪Q x, z⟫ := by
  have _ := hJ
  simp only [kahlerAffineOneForm_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, kahlerOmega_apply]

private theorem contraction_kahler_phi_eq_zero
    (J : SmoothAlmostComplexStructure I M) (hJ : J.IsRiemannianHermitian)
    (x : M) (P Q : TangentSpace I x)
    (hvan : ∀ w v : TangentSpace I x,
      (⟪P, J x v⟫ + ⟪Q, v⟫) • w + ⟪w, v⟫ • (J x P - Q) +
        (⟪Q, J x v⟫ - ⟪P, v⟫) • J x w + kahlerOmega J x w v • (P + J x Q) = 0)
    (v : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 2) * (⟪P, J x v⟫ + ⟪Q, v⟫) = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum_zero : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪P, J x v⟫ + ⟪Q, v⟫) • b i + ⟪b i, v⟫ • (J x P - Q) +
        (⟪Q, J x v⟫ - ⟪P, v⟫) • J x (b i) + kahlerOmega J x (b i) v • (P + J x Q), b i⟫ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hvan (b i) v, inner_zero_left]
  have hpv : ∀ a₁ a₂ : TangentSpace I x,
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), ⟪a₁, b i⟫ * ⟪b i, a₂⟫ = ⟪a₁, a₂⟫ :=
    fun a₁ a₂ ↦ b.sum_inner_mul_inner a₁ a₂
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) := by rw [Fintype.card_fin]; rfl
  have h1 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪P, J x v⟫ + ⟪Q, v⟫) • b i, b i⟫ =
      (Module.finrank ℝ E : ℝ) * (⟪P, J x v⟫ + ⟪Q, v⟫) := by
    simp only [real_inner_smul_left, b.inner_eq_one, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have h2 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪⟪b i, v⟫ • (J x P - Q), b i⟫ = -(⟪P, J x v⟫ + ⟪Q, v⟫) := by
    have ht : ∀ i, ⟪⟪b i, v⟫ • (J x P - Q), b i⟫ = ⟪v, b i⟫ * ⟪b i, J x P - Q⟫ := fun i ↦ by
      rw [real_inner_smul_left, real_inner_comm (b i) v, real_inner_comm (J x P - Q) (b i)]
    simp_rw [ht, hpv v (J x P - Q), inner_sub_right, hJ.inner_apply_right x v P,
      real_inner_comm (J x v) P, real_inner_comm v Q]
    ring
  have h3 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪Q, J x v⟫ - ⟪P, v⟫) • J x (b i), b i⟫ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, hJ.inner_apply_self, mul_zero]
  have h4 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪kahlerOmega J x (b i) v • (P + J x Q), b i⟫ = -(⟪P, J x v⟫ + ⟪Q, v⟫) := by
    have ht : ∀ i, ⟪kahlerOmega J x (b i) v • (P + J x Q), b i⟫ =
        -(⟪J x v, b i⟫ * ⟪b i, P + J x Q⟫) := fun i ↦ by
      rw [real_inner_smul_left, kahlerOmega_apply, hJ.inner_apply_left, neg_mul,
        real_inner_comm (b i) (J x v), real_inner_comm (P + J x Q) (b i)]
    simp_rw [ht, Finset.sum_neg_distrib, hpv (J x v) (P + J x Q), inner_add_right,
      hJ.inner_apply, real_inner_comm (J x v) P, real_inner_comm v Q]
  simp only [inner_add_left, Finset.sum_add_distrib] at hsum_zero
  rw [h1, h2, h3, h4] at hsum_zero
  linarith

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem mdifferentiableAt_rescaledOmegaCLM
    (J : SmoothAlmostComplexStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ rescaledOmegaCLM J p y (σ y) (τ y)) x := by
  intro σ τ hσ hτ
  have hfun : (fun y ↦ rescaledOmegaCLM J p y (σ y) (τ y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪J y (σ y), τ y⟫ :=
    funext fun y ↦ rescaledOmegaCLM_apply J p y (σ y) (τ y)
  rw [hfun]
  exact (mdifferentiableAt_exp_two_mul (hp.contMDiffAt.mdifferentiableAt (by simp))).mul
    (TauCeti.Manifold.mdifferentiableAt_inner (J.mdifferentiableAt_apply hσ) hτ)

/-- General affine connection solving `D_k(e^{2p} g_{ji}) = 0` and `T = -2 ω ⊗ U`. -/
def kahlerAffineConnection (J : SmoothAlmostComplexStructure I M)
    (p : M → ℝ) (U : Π x : M, TangentSpace I x) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm (kahlerAffineOneForm J (mgradient I p) U)

theorem kahlerAffineConnection_def (J : SmoothAlmostComplexStructure I M)
    (p : M → ℝ) (U : Π x : M, TangentSpace I x) :
    kahlerAffineConnection J p U =
      (leviCivitaConnection I M).addOneForm (kahlerAffineOneForm J (mgradient I p) U) := by rfl

@[simp]
theorem kahlerAffineConnection_apply (J : SmoothAlmostComplexStructure I M)
    (p : M → ℝ) (U Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    kahlerAffineConnection J p U Y x v =
      leviCivitaConnection I M Y x v + kahlerAffineOneForm J (mgradient I p) U x (Y x) v := by
  rw [kahlerAffineConnection_def, CovariantDerivative.addOneForm_apply, add_apply]

/-- Yano's **complex conformal connection** (`Theorem 1.3`, lines 171–183):
`kahlerAffineConnection J p (kahlerGradQ J p)`. -/
def complexConformalConnection (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  kahlerAffineConnection J p (kahlerGradQ J p)

theorem complexConformalConnection_def (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) :
    complexConformalConnection J p = kahlerAffineConnection J p (kahlerGradQ J p) := by rfl

@[simp]
theorem complexConformalConnection_apply (J : SmoothAlmostComplexStructure I M) (p : M → ℝ)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    complexConformalConnection J p Y x v =
      leviCivitaConnection I M Y x v +
        kahlerAffineOneForm J (mgradient I p) (kahlerGradQ J p) x (Y x) v := by
  simp [complexConformalConnection]

private theorem kahlerAffineConnection_derivRescaledMetric [T2Space M]
    (J : SmoothAlmostComplexStructure I M) (hJ : J.IsRiemannianHermitian)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (U : Π x : M, TangentSpace I x) (x : M) :
    (kahlerAffineConnection J p U).derivBilinearTensor (rescaledMetricCLM p) x = 0 := by
  ext u v w
  rw [kahlerAffineConnection_def,
    derivBilinearTensor_addOneForm_rescaledMetricCLM hp _ x u v w]
  have hom_skew : kahlerOmega J x v u = -kahlerOmega J x u v := by
    rw [kahlerOmega_apply, kahlerOmega_apply, hJ.inner_apply_left, real_inner_comm]
  have hcomm : ⟪u, kahlerAffineOneForm J (mgradient I p) U x v w⟫ =
      ⟪kahlerAffineOneForm J (mgradient I p) U x v w, u⟫ := real_inner_comm _ _
  rw [inner_kahlerAffineOneForm J hJ, hcomm, inner_kahlerAffineOneForm J hJ,
    hom_skew, inner_mgradient, inner_mgradient, inner_mgradient, real_inner_comm u v]
  simp only [zero_apply]
  ring

private theorem kahlerAffineConnection_torsion [T2Space M]
    (J : SmoothAlmostComplexStructure I M) (hJ : J.IsRiemannianHermitian)
    (p : M → ℝ) (U : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    (kahlerAffineConnection J p U).torsion x u v = -(2 * kahlerOmega J x u v) • U x := by
  obtain ⟨X, -, hXd, hXu⟩ := exists_smooth_mdiff_section_eq u
  obtain ⟨Y, -, hYd, hYv⟩ := exists_smooth_mdiff_section_eq v
  have htor_lc : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) -
      mlieBracket I X Y x = 0 := by
    have h0 := (leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (torsion_leviCivitaConnection_eq_zero I (M := M)) hXd hYd
    rw [h0, sub_self]
  rw [← hXu, ← hYv, (kahlerAffineConnection J p U).torsion_apply hXd hYd]
  simp only [kahlerAffineConnection_apply, hXu, hYv]
  have hdiff : leviCivitaConnection I M Y x u +
      kahlerAffineOneForm J (mgradient I p) U x v u -
      (leviCivitaConnection I M X x v +
        kahlerAffineOneForm J (mgradient I p) U x u v) - mlieBracket I X Y x =
      kahlerAffineOneForm J (mgradient I p) U x v u -
        kahlerAffineOneForm J (mgradient I p) U x u v := by
    rw [hXu, hYv] at htor_lc
    rw [← zero_add (kahlerAffineOneForm J (mgradient I p) U x v u - _), ← htor_lc]
    module
  have hom_skew : kahlerOmega J x v u = -kahlerOmega J x u v := by
    rw [kahlerOmega_apply, kahlerOmega_apply, hJ.inner_apply_left, real_inner_comm]
  rw [hdiff, kahlerAffineOneForm_apply, kahlerAffineOneForm_apply, hom_skew, real_inner_comm u v]
  module

private theorem eq_kahlerAffineConnection_of_metric_torsion [T2Space M]
    (J : SmoothAlmostComplexStructure I M) (hJ : J.IsRiemannianHermitian)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) {U : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hmetric : ∀ x : M, cov.derivBilinearTensor (rescaledMetricCLM p) x = 0)
    (htorsion : ∀ (x : M) (u v : TangentSpace I x),
      cov.torsion x u v = -(2 * kahlerOmega J x u v) • U x) :
    (∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
        cov Y x = kahlerAffineConnection J p U Y x) ∧
      cov.difference (kahlerAffineConnection J p U) = 0 := by
  have hp' : ∀ x, MDiffAt p x := fun x ↦ hp.contMDiffAt.mdifferentiableAt (by simp)
  have hmetric_rel : ∀ (x : M) {A B C : Π y : M, TangentSpace I y},
      MDiffAt (T% A) x → MDiffAt (T% B) x → MDiffAt (T% C) x →
      ⟪cov B x (A x) - leviCivitaConnection I M B x (A x), C x⟫ +
        ⟪B x, cov C x (A x) - leviCivitaConnection I M C x (A x)⟫ =
      2 * mvfderiv I p x (A x) * ⟪B x, C x⟫ := by
    intro x A B C hA hB hC
    have hm := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        (TangentSpace I x →L[ℝ] ℝ) ↦ L (B x) (C x) (A x)) (hmetric x)
    simp only [zero_apply] at hm
    have hfun : (fun y ↦ rescaledMetricCLM p y (B y) (C y)) =
        fun y ↦ Real.exp (2 * p y) * ⟪B y, C y⟫ :=
      funext fun y ↦ rescaledMetricCLM_apply p y (B y) (C y)
    rw [cov.derivBilinearTensor_apply (mdifferentiableAt_rescaledMetricCLM hp x)
        hB hC (A x), hfun,
      mvfderiv_fun_mul (mdifferentiableAt_exp_two_mul (hp' x))
        (TauCeti.Manifold.mdifferentiableAt_inner hB hC)] at hm
    simp only [rescaledMetricCLM_apply, add_apply, smul_apply, smul_eq_mul,
      mvfderiv_exp_two_mul (hp' x)] at hm
    have hmc := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      A hB hC
    dsimp only at hmc
    rw [hmc] at hm
    have hscaled : Real.exp (2 * p x) *
        (⟪cov B x (A x) - leviCivitaConnection I M B x (A x), C x⟫ +
          ⟪B x, cov C x (A x) - leviCivitaConnection I M C x (A x)⟫ -
          2 * mvfderiv I p x (A x) * ⟪B x, C x⟫) = 0 := by
      simp only [inner_sub_left, inner_sub_right]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left (Real.exp_pos _).ne')
  have htor_rel : ∀ (x : M) {A B : Π y : M, TangentSpace I y},
      MDiffAt (T% A) x → MDiffAt (T% B) x →
      (cov B x (A x) - leviCivitaConnection I M B x (A x)) -
        (cov A x (B x) - leviCivitaConnection I M A x (B x)) =
      -(2 * kahlerOmega J x (A x) (B x)) • U x := by
    intro x A B hA hB
    have h1 := cov.torsion_apply hA hB
    have h2 := (leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (torsion_leviCivitaConnection_eq_zero I (M := M)) hA hB
    rw [htorsion x (A x) (B x)] at h1
    have hsub : (cov B x (A x) - leviCivitaConnection I M B x (A x)) -
        (cov A x (B x) - leviCivitaConnection I M A x (B x)) =
        cov B x (A x) - cov A x (B x) - mlieBracket I A B x := by rw [← h2]; abel
    rw [hsub, ← h1]
  have hmain : ∀ {Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% Y) x → cov Y x = kahlerAffineConnection J p U Y x := by
    intro Y x hY
    ext u
    refine ext_inner_right ℝ fun z ↦ ?_
    obtain ⟨X, -, hXd, hXu⟩ := exists_smooth_mdiff_section_eq u
    obtain ⟨Z, -, hZd, hZz⟩ := exists_smooth_mdiff_section_eq z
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
        2 * ⟪kahlerAffineOneForm J (mgradient I p) U x (Y x) (X x), Z x⟫ := by
      rw [inner_sub_left, inner_kahlerAffineOneForm J hJ, inner_mgradient, inner_mgradient,
        inner_mgradient]
      linarith
    rw [kahlerAffineConnection_apply, inner_add_left]
    rw [hXu, hZz, inner_sub_left] at hdiff_inner
    linarith
  exact ⟨hmain, CovariantDerivative.difference_eq_zero_of_forall fun _ _ hY ↦ hmain hY⟩

private theorem kahlerAffineConnection_derivRescaledOmega_iff [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (U : Π x : M, TangentSpace I x)
    (x : M) (u v w : TangentSpace I x) :
    (kahlerAffineConnection J p U).derivBilinearTensor (rescaledOmegaCLM J p) x u v w =
      -Real.exp (2 * p x) *
        ⟪(⟪mgradient I p x, J x v⟫ + ⟪U x, v⟫) • w +
          ⟪w, v⟫ • (J x (mgradient I p x) - U x) +
          (⟪U x, J x v⟫ - ⟪mgradient I p x, v⟫) • J x w +
          kahlerOmega J x w v • (mgradient I p x + J x (U x)), u⟫ := by
  have hJ := hK.isRiemannianHermitian
  obtain ⟨Y, -, hYd, hYu⟩ := exists_smooth_mdiff_section_eq u
  obtain ⟨Z, -, hZd, hZv⟩ := exists_smooth_mdiff_section_eq v
  obtain ⟨W, -, -, hWw⟩ := exists_smooth_mdiff_section_eq w
  have hp' : MDiffAt p x := hp.contMDiffAt.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ rescaledOmegaCLM J p y (Y y) (Z y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪J y (Y y), Z y⟫ :=
    funext fun y ↦ rescaledOmegaCLM_apply J p y (Y y) (Z y)
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    W (J.mdifferentiableAt_apply hYd) hZd
  dsimp only at hm
  have hpar : leviCivitaConnection I M (fun y ↦ J y (Y y)) x (W x) =
      J x (leviCivitaConnection I M Y x (W x)) := by
    have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
    have h0 := hK.leviCivita_hom_eq_zero x (W x) (Y x)
    rw [(leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hYd (W x),
      sub_eq_zero] at h0
    exact h0
  rw [hpar, hWw, hYu, hZv] at hm
  rw [← hYu, ← hZv, (kahlerAffineConnection J p U).derivBilinearTensor_apply
    (mdifferentiableAt_rescaledOmegaCLM J hp x) hYd hZd w, hfun,
    mvfderiv_fun_mul (mdifferentiableAt_exp_two_mul hp')
      (TauCeti.Manifold.mdifferentiableAt_inner (J.mdifferentiableAt_apply hYd) hZd)]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_exp_two_mul hp',
    rescaledOmegaCLM_apply, kahlerAffineConnection_apply, kahlerOmega_apply, hYu, hZv]
  rw [hm, map_add, inner_add_left, inner_add_right,
    hJ.inner_apply_left x (kahlerAffineOneForm J (mgradient I p) U x u w) v,
    ← inner_mgradient (I := I) (f := p) w]
  have hA1 : ⟪kahlerAffineOneForm J (mgradient I p) U x u w, J x v⟫ =
      ⟪mgradient I p x, u⟫ * ⟪w, J x v⟫ + ⟪mgradient I p x, w⟫ * ⟪u, J x v⟫ -
        ⟪w, u⟫ * ⟪mgradient I p x, J x v⟫ +
        ⟪U x, u⟫ * ⟪J x w, J x v⟫ + ⟪U x, w⟫ * ⟪J x u, J x v⟫ -
        ⟪J x w, u⟫ * ⟪U x, J x v⟫ := by
    rw [inner_kahlerAffineOneForm J hJ, kahlerOmega_apply, kahlerOmega_apply, kahlerOmega_apply]
  have hA2 : ⟪J x u, kahlerAffineOneForm J (mgradient I p) U x v w⟫ =
      ⟪mgradient I p x, v⟫ * ⟪w, J x u⟫ + ⟪mgradient I p x, w⟫ * ⟪v, J x u⟫ -
        ⟪w, v⟫ * ⟪mgradient I p x, J x u⟫ +
        ⟪U x, v⟫ * ⟪J x w, J x u⟫ + ⟪U x, w⟫ * ⟪J x v, J x u⟫ -
        ⟪J x w, v⟫ * ⟪U x, J x u⟫ := by
    have hcomm : ⟪J x u, kahlerAffineOneForm J (mgradient I p) U x v w⟫ =
        ⟪kahlerAffineOneForm J (mgradient I p) U x v w, J x u⟫ := real_inner_comm _ _
    rw [hcomm, inner_kahlerAffineOneForm J hJ, kahlerOmega_apply,
      kahlerOmega_apply, kahlerOmega_apply]
  dsimp only at hA1 hA2 ⊢
  rw [hA1, hA2]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hJ.inner_apply x]
  have h1 : ⟪w, J x v⟫ = -⟪J x w, v⟫ := hJ.inner_apply_right x w v
  have h2 : ⟪u, J x v⟫ = -⟪J x u, v⟫ := hJ.inner_apply_right x u v
  have h3 : ⟪w, J x u⟫ = -⟪J x w, u⟫ := hJ.inner_apply_right x w u
  have h4 : ⟪v, J x u⟫ = ⟪J x u, v⟫ := real_inner_comm _ _
  have h5 : ⟪J x (mgradient I p x), u⟫ = -⟪mgradient I p x, J x u⟫ := by
    rw [hJ.inner_apply_left, real_inner_comm]
  have h6 : ⟪J x (U x), u⟫ = -⟪U x, J x u⟫ := by
    rw [hJ.inner_apply_left, real_inner_comm]
  have h7 : ⟪w, u⟫ = ⟪u, w⟫ := real_inner_comm _ _
  have h8 : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm _ _
  have h9 : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-- **Theorem 1.3 (repaired, `4 ≤ dim M`)**: on a Kähler manifold `(M, J, g)` of real dimension
`n ≥ 4`, any affine connection `cov` satisfying `SatisfiesComplexConformalConditions J p U cov`
for smooth `p` forces `U = J(∇p)` (`q = kahlerGradQ J p`) and equality with
`complexConformalConnection J p`. -/
theorem theorem_1_3 [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {U : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : SatisfiesComplexConformalConditions J p U cov) :
    (∀ x : M, U x = kahlerGradQ J p x) ∧
      (∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
        cov Y x = complexConformalConnection J p Y x) ∧
      cov.difference (complexConformalConnection J p) = 0 := by
  have hJ := hK.isRiemannianHermitian
  rcases satisfiesComplexConformalConditions_iff.mp h with ⟨hmetric, homega, htorsion⟩
  have heq := eq_kahlerAffineConnection_of_metric_torsion J hJ hp hmetric htorsion
  have hvan : ∀ x (w v : TangentSpace I x),
      (⟪mgradient I p x, J x v⟫ + ⟪U x, v⟫) • w +
        ⟪w, v⟫ • (J x (mgradient I p x) - U x) +
        (⟪U x, J x v⟫ - ⟪mgradient I p x, v⟫) • J x w +
        kahlerOmega J x w v • (mgradient I p x + J x (U x)) = 0 := by
    intro x w v
    refine ext_inner_left ℝ fun u ↦ ?_
    have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        (TangentSpace I x →L[ℝ] ℝ) ↦ L u v w) (homega x)
    simp only [zero_apply] at h0
    obtain ⟨U₀, -, hU₀d, hU₀u⟩ := exists_smooth_mdiff_section_eq u
    obtain ⟨V₀, -, hV₀d, hV₀v⟩ := exists_smooth_mdiff_section_eq v
    have hcov_om : cov.derivBilinearTensor (rescaledOmegaCLM J p) x u v w =
        (kahlerAffineConnection J p U).derivBilinearTensor (rescaledOmegaCLM J p) x u v w := by
      rw [← hU₀u, ← hV₀v,
        cov.derivBilinearTensor_apply (mdifferentiableAt_rescaledOmegaCLM J hp x) hU₀d hV₀d w,
        (kahlerAffineConnection J p U).derivBilinearTensor_apply
          (mdifferentiableAt_rescaledOmegaCLM J hp x) hU₀d hV₀d w,
        heq.1 hU₀d, heq.1 hV₀d]
    rw [hcov_om, kahlerAffineConnection_derivRescaledOmega_iff hK hp U x u v w] at h0
    have hres := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne')
    simpa only [inner_zero_right, real_inner_comm u] using hres
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hU : ∀ x : M, U x = kahlerGradQ J p x := fun x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hv := contraction_kahler_phi_eq_zero J hJ x (mgradient I p x) (U x) (hvan x) v
    have hsum : ⟪mgradient I p x, J x v⟫ + ⟪U x, v⟫ = 0 := (mul_eq_zero.mp hv).resolve_left hn2
    rw [kahlerGradQ_apply, hJ.inner_apply_left]
    linarith
  have hU_fun : U = kahlerGradQ J p := funext hU
  have hcon : ∀ {Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% Y) x → cov Y x = complexConformalConnection J p Y x := by
    intro Y x hY
    rw [complexConformalConnection_def, ← hU_fun]
    exact heq.1 hY
  exact ⟨hU, hcon, CovariantDerivative.difference_eq_zero_of_forall fun _ _ hY ↦ hcon hY⟩

/-- Companion to `theorem_1_3` yielding literal connection equality when `cov` has the form
`(leviCivitaConnection I M).addOneForm A`. -/
theorem theorem_1_3_of_addOneForm [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {U : Π x : M, TangentSpace I x}
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (h : SatisfiesComplexConformalConditions J p U ((leviCivitaConnection I M).addOneForm A)) :
    (∀ x : M, U x = kahlerGradQ J p x) ∧
      (leviCivitaConnection I M).addOneForm A = complexConformalConnection J p := by
  obtain ⟨hU, hcon, _⟩ := theorem_1_3 hK hdim hp h
  refine ⟨hU, ?_⟩
  ext σ x v
  obtain ⟨Y, -, hYd, hYv⟩ := exists_smooth_mdiff_section_eq (σ x)
  have hYv' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v) (hcon hYd)
  simpa [CovariantDerivative.addOneForm_apply, complexConformalConnection_apply, hYv] using hYv'

/-- **Theorem 1.3 converse (existence)**: on any Kähler manifold `(M, J, g)` and for any smooth
function `p : M → ℝ`, `complexConformalConnection J p` satisfies all three conditions of
`SatisfiesComplexConformalConditions`. -/
theorem complexConformalConnection_satisfiesComplexConformalConditions [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    SatisfiesComplexConformalConditions J p (kahlerGradQ J p)
      (complexConformalConnection J p) := by
  have hJ := hK.isRiemannianHermitian
  refine satisfiesComplexConformalConditions_iff.mpr ⟨?_, ?_, ?_⟩
  · exact fun x ↦ by
      rw [complexConformalConnection_def]
      exact kahlerAffineConnection_derivRescaledMetric J hJ hp _ x
  · intro x; ext u v w
    rw [complexConformalConnection_def,
      kahlerAffineConnection_derivRescaledOmega_iff hK hp _ x u v w]
    have h1 : ⟪mgradient I p x, J x v⟫ + ⟪kahlerGradQ J p x, v⟫ = 0 := by
      rw [kahlerGradQ_apply, hJ.inner_apply_left]; ring
    have h2 : J x (mgradient I p x) - kahlerGradQ J p x = 0 := by rw [kahlerGradQ_apply, sub_self]
    have h3 : ⟪kahlerGradQ J p x, J x v⟫ - ⟪mgradient I p x, v⟫ = 0 := by
      rw [kahlerGradQ_apply, hJ.inner_apply, sub_self]
    have h4 : mgradient I p x + J x (kahlerGradQ J p x) = 0 := by
      rw [kahlerGradQ_apply, J.apply_apply, add_neg_cancel]
    rw [h1, zero_smul, h2, smul_zero, add_zero, h3, zero_smul, zero_add, h4, smul_zero, add_zero,
      inner_zero_left, mul_zero, zero_apply, zero_apply, zero_apply]
  · exact fun x u v ↦ by
      rw [complexConformalConnection_def]; exact kahlerAffineConnection_torsion J hJ p _ x u v

private def rot2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 ![-v 1, v 0]
      map_add' u v := by ext i; fin_cases i <;> simp; ring
      map_smul' c v := by ext i; fin_cases i <;> simp }

private theorem rot2CLM_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    rot2CLM v i = match i with | 0 => -v 1 | 1 => v 0 := by
  fin_cases i <;> rfl

private theorem rot2CLM_sq (v : EuclideanSpace ℝ (Fin 2)) : rot2CLM (rot2CLM v) = -v := by
  ext i; fin_cases i <;> simp [rot2CLM_apply]

private theorem inner_rot2CLM (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot2CLM u) (rot2CLM v) = inner ℝ u v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    rot2CLM_apply, star_trivial]
  ring

/-- Standard flat Kähler almost complex structure `J(v₀, v₁) = (-v₁, v₀)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def flatKahler2 :
    SmoothAlmostComplexStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  SmoothAlmostComplexStructure.const rot2CLM rot2CLM_sq

private theorem flatKahler2_apply (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    flatKahler2 x v = rot2CLM v :=
  SmoothAlmostComplexStructure.const_apply rot2CLM rot2CLM_sq x v

private theorem isKahlerStructure_flatKahler2 : flatKahler2.IsKahlerStructure := by
  rw [SmoothAlmostComplexStructure.isKahlerStructure_iff]
  refine ⟨fun x u v ↦ ?_, fun x u v ↦ ?_⟩
  · rw [flatKahler2_apply, flatKahler2_apply]
    exact inner_rot2CLM u v
  · let a : EuclideanSpace ℝ (Fin 2) := v
    let V : Π y : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y := fun _ ↦ a
    have hV : MDiffAt (T% V) x :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := V)).2
        contDiff_const).mdifferentiableAt (by simp)
    have hJm := flatKahler2.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
    have h1 := (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).hom_apply
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      hJm hV u
    have hV0 : leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) V x u = 0 := by
      rw [TauCeti.Manifold.leviCivitaConnection_const_model_space a x, zero_apply]
    have hJV_eq : (fun y ↦ flatKahler2.toEndomorphism y (V y)) =
        fun _ ↦ rot2CLM a := funext fun y ↦ flatKahler2_apply y a
    have hJV0 : leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) (fun y ↦ flatKahler2.toEndomorphism y (V y)) x u = 0 := by
      rw [hJV_eq, TauCeti.Manifold.leviCivitaConnection_const_model_space (rot2CLM a) x,
        zero_apply]
    rw [hV0, hJV0, map_zero, sub_self] at h1
    exact h1

/-- **`2`-dimensional counterexample** (`README.md` `## Formalization Notes`, item 2): on
`EuclideanSpace ℝ (Fin 2)` with the standard flat Kähler structure `flatKahler2`, taking `p = 0`
and constant `U = e₀ ≠ 0` yields a smooth connection `kahlerAffineConnection flatKahler2 0 U`
satisfying all three axioms of `Theorem 1.3`, while `U 0 ≠ kahlerGradQ flatKahler2 0 0 = 0` and
`kahlerAffineConnection flatKahler2 0 U ≠ complexConformalConnection flatKahler2 0`. -/
theorem counterexample_2d_kahler_conformal :
    let U : Π x : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
      fun _ ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _).symm
        (EuclideanSpace.single (0 : Fin 2) 1)
    flatKahler2.IsKahlerStructure ∧
      CMDiff ∞ (T% U) ∧
      SatisfiesComplexConformalConditions flatKahler2 (fun _ ↦ 0) U
        (kahlerAffineConnection flatKahler2 (fun _ ↦ 0) U) ∧
      U 0 ≠ kahlerGradQ flatKahler2 (fun _ ↦ 0) 0 ∧
      kahlerAffineConnection flatKahler2 (fun _ ↦ 0) U ≠
        complexConformalConnection flatKahler2 (fun _ ↦ 0) := by
  intro U
  have hK : flatKahler2.IsKahlerStructure := isKahlerStructure_flatKahler2
  have hJ_herm : flatKahler2.IsRiemannianHermitian := hK.isRiemannianHermitian
  have hU_smooth : CMDiff ∞ (T% U) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := U)).2 contDiff_const
  have hp0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := contMDiff_const
  have hsat : SatisfiesComplexConformalConditions flatKahler2 (fun _ ↦ 0) U
      (kahlerAffineConnection flatKahler2 (fun _ ↦ 0) U) := by
    refine satisfiesComplexConformalConditions_iff.mpr ⟨?_, ?_, ?_⟩
    · exact kahlerAffineConnection_derivRescaledMetric flatKahler2 hJ_herm hp0 U
    · intro x
      ext u v w
      rw [kahlerAffineConnection_derivRescaledOmega_iff hK hp0 U x u v w]
      have hm0 : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by
        rw [mgradient_const, Pi.zero_apply]
      have hJ0 : flatKahler2 x 0 = 0 := (flatKahler2.toEndomorphism x).map_zero
      rw [hm0, inner_zero_left, zero_add, hJ0, zero_sub, inner_zero_left, sub_zero, zero_add]
      have hUx (a : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
          ⟪U x, a⟫ = (let a' : EuclideanSpace ℝ (Fin 2) := a; a' 0) := by
        let a' : EuclideanSpace ℝ (Fin 2) := a
        change inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) a' = a' 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [a']
      let w' : EuclideanSpace ℝ (Fin 2) := w
      let v' : EuclideanSpace ℝ (Fin 2) := v
      have hwv : ⟪w, v⟫ = w' 0 * v' 0 + w' 1 * v' 1 := by
        change inner ℝ w' v' = _
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [mul_comm, w', v']
      have hom_wv : kahlerOmega flatKahler2 x w v = -w' 1 * v' 0 + w' 0 * v' 1 := by
        rw [kahlerOmega_apply, flatKahler2_apply]
        change inner ℝ (rot2CLM w') v' = _
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [rot2CLM_apply, star_trivial]
        ring
      have hvan2 : (⟪U x, v⟫ • w + ⟪w, v⟫ • -U x + ⟪U x, flatKahler2 x v⟫ • flatKahler2 x w +
          kahlerOmega flatKahler2 x w v • flatKahler2 x (U x)) = 0 := by
        rw [hUx v, hUx (flatKahler2 x v), hwv, hom_wv, flatKahler2_apply, flatKahler2_apply,
          flatKahler2_apply]
        dsimp only
        let z0 : EuclideanSpace ℝ (Fin 2) := 0
        change (v' 0 • w' +
            (w' 0 * v' 0 + w' 1 * v' 1) • -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
            rot2CLM v' 0 • rot2CLM w' +
            (-w' 1 * v' 0 + w' 0 * v' 1) •
              rot2CLM (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = z0
        ext k; fin_cases k <;> (simp only [z0, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          PiLp.zero_apply, smul_eq_mul, rot2CLM_apply, PiLp.single_apply]; norm_num; ring)
      rw [hvan2, inner_zero_left, mul_zero, zero_apply, zero_apply, zero_apply]
    · exact kahlerAffineConnection_torsion flatKahler2 hJ_herm _ U
  have hUne : U 0 ≠ kahlerGradQ flatKahler2 (fun _ ↦ 0) 0 := by
    have hm0 : kahlerGradQ flatKahler2 (fun _ ↦ 0) 0 = 0 := by
      rw [kahlerGradQ_apply, mgradient_const, Pi.zero_apply]
      exact (flatKahler2.toEndomorphism 0).map_zero
    rw [hm0]; intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    change (1 : ℝ) = 0 at h0'; exact one_ne_zero h0'
  have hne : kahlerAffineConnection flatKahler2 (fun _ ↦ 0) U ≠
      complexConformalConnection flatKahler2 (fun _ ↦ 0) := by
    intro heq
    let u0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0).symm
        (EuclideanSpace.single (0 : Fin 2) 1)
    let u1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0).symm
        (EuclideanSpace.single (1 : Fin 2) 1)
    have htor := congrArg (fun cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ↦
        cov.torsion 0 u0 u1) heq
    have hm0 : kahlerGradQ flatKahler2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 0 = 0 := by
      rw [kahlerGradQ_apply, mgradient_const, Pi.zero_apply]
      exact (flatKahler2.toEndomorphism 0).map_zero
    rw [complexConformalConnection_def, kahlerAffineConnection_torsion flatKahler2 hJ_herm,
      kahlerAffineConnection_torsion flatKahler2 hJ_herm, hm0, smul_zero] at htor
    have hJ0 : flatKahler2 0 u0 = u1 := by
      rw [flatKahler2_apply]; change rot2CLM (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      ext i; fin_cases i <;> (simp only [rot2CLM_apply, PiLp.single_apply]; norm_num)
    have hom01 : kahlerOmega flatKahler2 0 u0 u1 = 1 := by
      rw [kahlerOmega_apply, hJ0]; change inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1; simp
    rw [hom01, mul_one] at htor; have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) htor
    change (-2 : ℝ) * 1 = 0 at h0'; norm_num at h0'
  exact ⟨hK, hU_smooth, hsat, hUne, hne⟩

end Theorem13

end Papers.arxiv_2105_09231

end
