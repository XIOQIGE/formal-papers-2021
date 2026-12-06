module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Nirabhra Basu, Arindam
   Bhattacharyya, "Characteristics of almost conformal Ricci solitons on Sasakian manifold",
   arXiv:2104.04801 (v1), https://arxiv.org/abs/2104.04801. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.SasakianSphere
public import Papers.arxiv_2104_04801.Basic

import Papers.arxiv_2104_04801.CurvatureRigidity
import Papers.arxiv_2104_04801.PotentialCharacterization

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Sphere.Connected

/-!
# Constructive Witnesses and Source-Discrepancy Counterexamples

Positive witnesses, sharpness examples, and Lean-verified counterexamples on canonical
Riemannian and Sasakian manifolds for `arXiv:2104.04801v1`:

1. **Odd unit spheres `S²ⁿ⁺¹` (`stdSphereSasakianStructure n`)**:
   - Positive constant-potential conformal gradient Ricci soliton witness (`f = 0, p = 0`),
     instantiating `const_potential_iff_of_finrank`,
     `const_potential_of_const_lam_const_pressure`, `exists_ne_half_pressure_of_finrank`, and
     `ricciTensor_eq_two_mul_finrank_inner_of_sasakian`.
   - Non-constant height-function witness `(f, p = 2 f, λ = const)` solving the conformal
     gradient Ricci soliton equation on `S²ⁿ⁺¹`, instantiating
     `lam_add_potential_sub_half_pressure_const`, `curvatureTensor_mgradient_eq_of_sasakian`,
     and `ricciTensor_eq_two_mul_finrank_inner_of_sasakian`, while refuting the literal
     constant-`p`-omitting statements of Lemma 3.1 (Eq. 3.10), Theorem 3.2, and Corollary 3.1.
   - Non-constant soliton-parameter witness `(f, p = 0, λ = const - f)` solving the almost
     conformal gradient Ricci soliton equation on `S²ⁿ⁺¹` with non-constant `λ` and `f`,
     instantiating `lam_add_potential_sub_half_pressure_const` and
     `curvatureTensor_mgradient_eq_of_const_pressure`.
2. **One-dimensional Sasakian real line `ℝ` (`n = 0`)**:
   - Explicit Sasakian structure `realSasakianStructure`.
   - Quadratic counterexample `f(t) = -t² / 2` with `λ = 1 = p / 2 ≠ 0`, refuting literal
     Theorem 3.1 in dimension `1` (`n = 0`).
   - Concurrent vector field `V(t) = t` giving a conformal Ricci soliton with `p = 0`, `λ = 2`,
     instantiating `isAlmostConformalGradientRicciSoliton_of_concurrent` and
     `lam_eq_and_solitonRegime_of_concurrent_sasakian` in dimension `1` (`n = 0`).
3. **Euclidean `ℝ³` radial concurrent soliton**:
   - Radial concurrent field `V(x) = x` solving both the conformal Ricci soliton and conformal
     gradient Ricci soliton equations (`f(x) = ‖x‖² / 2`, `p = 0`, `λ = 4 / 3`), instantiating
     `isAlmostConformalGradientRicciSoliton_of_concurrent` in flat `ℝ³`.

## Source correspondence
- `main.tex` (`arXiv:2104.04801v1`):
  positive sharpness witnesses and literal-statement counterexamples for Theorems 3.1, 3.2, 3.3,
  Lemma 3.1, and Corollary 3.1 (see `FiveDimExample.lean` for the Section 3 five-dimensional
  example).

## Formalization notes
- See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_04801

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### Section A: Odd Unit Spheres `S²ⁿ⁺¹` (`stdSphereSasakianStructure n`) -/

section SphereWitnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem mem_sphere_single {m : ℕ} (i : Fin m) :
    EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  simp

/-- Positive constant-potential witness on `S²ⁿ⁺¹`: `f = 0`, `p = 0`, and
`λ = 2n + 1 / (2n + 1)` satisfy the conformal gradient Ricci soliton equation on the round
unit sphere `S²ⁿ⁺¹` with its standard Sasakian structure. -/
theorem isConformalGradientRicciSoliton_sphere_const (n : ℕ) :
    IsConformalGradientRicciSoliton (𝓡 (2 * n + 1)) (M := Metric.sphere
        (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1)
      (fun _ ↦ 0) ((2 * (n : ℝ)) + 1 / (2 * (n : ℝ) + 1)) (fun _ ↦ 0) := by
  rw [isConformalGradientRicciSoliton_iff]
  refine ⟨contMDiff_const, fun x u v ↦ ?_⟩
  rw [hessian_const, ricciTensor_sphere, finrank_euclideanSpace_fin]
  have hdim : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hdim]
  ring

/-- Positive joint-inhabitation witness on `S²ⁿ⁺¹` (`1 ≤ n`) for the constant-potential
rigidity theorems: `stdSphereSasakianStructure n` is Sasakian and Einstein with `Ric = 2n g`, the
constant soliton `(0, 2n + 1 / (2n + 1), 0)` satisfies `λ ≠ p / 2`, every almost conformal
gradient Ricci soliton on `S²ⁿ⁺¹` has constant potential iff `λ = p / 2 + 2n + 1 / (2n + 1)`,
and every constant-pressure conformal gradient Ricci soliton has constant potential. -/
theorem sphere_const_soliton_witness {n : ℕ} (hn : 1 ≤ n) :
    let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1
    let lam : ℝ := 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1)
    (stdSphereSasakianStructure n).IsSasakian ∧
    IsConformalGradientRicciSoliton (𝓡 (2 * n + 1)) (M := M) (fun _ ↦ 0) lam (fun _ ↦ 0) ∧
    (¬ ∀ _ : M, lam = (0 : ℝ) / 2) ∧
    (∀ {f' lam' p' : M → ℝ},
      IsAlmostConformalGradientRicciSoliton (𝓡 (2 * n + 1)) f' lam' p' →
      ((∀ x y : M, f' x = f' y) ↔
        ∀ x : M, lam' x = p' x / 2 + (2 * n : ℝ) + 1 / (2 * (n : ℝ) + 1))) ∧
    (∀ {f' : M → ℝ} {lam' p₀ : ℝ},
      IsConformalGradientRicciSoliton (𝓡 (2 * n + 1)) f' lam' (fun _ ↦ p₀) →
      ∀ x y : M, f' x = f' y) ∧
    (∀ (x : M) (u v : TangentSpace (𝓡 (2 * n + 1)) x),
      (leviCivitaConnection (𝓡 (2 * n + 1)) M).ricciTensor x u v =
        (2 * n : ℝ) * inner ℝ u v) := by
  dsimp only
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  have hS := isSasakian_stdSphereSasakianStructure n
  have hsol := isConformalGradientRicciSoliton_sphere_const n
  have hsol' : IsAlmostConformalGradientRicciSoliton (𝓡 (2 * n + 1))
      (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 ↦ (0 : ℝ))
      (fun _ ↦ 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1)) (fun _ ↦ 0) :=
    (isConformalGradientRicciSoliton_def _).mp hsol
  have hne := exists_ne_half_pressure_of_finrank hn hS finrank_euclideanSpace_fin hsol'
  have hric := ricciTensor_eq_two_mul_finrank_inner_of_sasakian finrank_euclideanSpace_fin hS hsol'
  refine ⟨hS, hsol, hne, ?_, ?_, hric⟩
  · intro f' lam' p' hsol_f
    exact const_potential_iff_of_finrank hn hS finrank_euclideanSpace_fin hsol_f
  · intro f' lam' p₀ hsol_f
    exact const_potential_of_const_lam_const_pressure hn finrank_euclideanSpace_fin hS hsol_f

/-- Non-constant height-function conformal gradient Ricci soliton witness on `S²ⁿ⁺¹`:
`f(q) = ⟪e₀, q⟫`, `p = 2 f`, and constant `λ = 2n + 1 / (2n + 1)` satisfy the conformal
gradient Ricci soliton equation on the Sasakian sphere `S²ⁿ⁺¹`. -/
theorem isConformalGradientRicciSoliton_sphere_height (n : ℕ) :
    IsConformalGradientRicciSoliton (𝓡 (2 * n + 1))
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 ↦
        inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2))))
      ((2 * (n : ℝ)) + 1 / (2 * (n : ℝ) + 1))
      (fun q ↦ 2 * inner ℝ (EuclideanSpace.single 0 (1 : ℝ))
        (q : EuclideanSpace ℝ (Fin (2 * n + 2)))) := by
  rw [isConformalGradientRicciSoliton_iff]
  refine ⟨(innerSL ℝ (EuclideanSpace.single (0 : Fin (2 * n + 2))
        (1 : ℝ))).contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top), fun x u v ↦ ?_⟩
  rw [hessian_inner_coe_sphere, ricciTensor_sphere, finrank_euclideanSpace_fin]
  have hdim : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hdim]
  ring

/-- Non-constant soliton-parameter witness on `S²ⁿ⁺¹`: `f(q) = ⟪e₀, q⟫`, constant pressure
`p = 0`, and non-constant `λ(q) = 2n + 1 / (2n + 1) - f(q)` satisfy the almost conformal
gradient Ricci soliton equation on `S²ⁿ⁺¹`. -/
theorem isAlmostConformalGradientRicciSoliton_sphere_height (n : ℕ) :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2)))
    IsAlmostConformalGradientRicciSoliton (𝓡 (2 * n + 1))
      f (fun q ↦ 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1) - f q) (fun _ ↦ 0) := by
  dsimp only
  have hf : ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 ↦
        inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2)))) :=
    (innerSL ℝ (EuclideanSpace.single (0 : Fin (2 * n + 2))
      (1 : ℝ))).contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)
  rw [isAlmostConformalGradientRicciSoliton_iff]
  refine ⟨hf, contMDiff_const.sub hf, fun x u v ↦ ?_⟩
  rw [hessian_inner_coe_sphere, ricciTensor_sphere, finrank_euclideanSpace_fin]
  have hdim : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hdim]
  ring

/-- On `S²ⁿ⁺¹`, the height function `f(q) = ⟪e₀, q⟫` and `λ + f` are non-constant while
`λ + f - p / 2` stays constant for `p = 2 f` and constant `λ`. -/
theorem exists_sphere_height_nonconst (n : ℕ) :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2)))
    let lam : ℝ := 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1)
    ∃ p₁ p₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1,
      f p₁ ≠ f p₂ ∧ lam + f p₁ ≠ lam + f p₂ := by
  dsimp only
  let p₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_single 0⟩
  let p₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 :=
    ⟨EuclideanSpace.single 1 (1 : ℝ), mem_sphere_single 1⟩
  have h1 : inner ℝ (EuclideanSpace.single (0 : Fin (2 * n + 2)) (1 : ℝ)) (p₁ : _) = 1 := by
    simp [p₁]
  have h2 : inner ℝ (EuclideanSpace.single (0 : Fin (2 * n + 2)) (1 : ℝ)) (p₂ : _) = 0 := by
    have h01 : (1 : Fin (2 * n + 2)) ≠ 0 := by
      intro h
      exact absurd (congrArg Fin.val h) (by simp)
    simp [p₂, EuclideanSpace.inner_single_left]
  refine ⟨p₁, p₂, ?_, ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h1, h2]; intro h; linarith

/-- Positive instantiation of the repaired constancy, curvature, and Einstein-rigidity results on
the non-constant height-function Sasakian sphere witnesses (`1 ≤ n`), for both non-constant
pressure `(p = 2 f, λ = const)` and non-constant `λ` (`p = 0, λ = const - f`). -/
theorem sphere_height_repaired_witness {n : ℕ} (hn : 1 ≤ n) :
    let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1
    let f : M → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2)))
    let lam₀ : ℝ := 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1)
    (∀ x y : M, lam₀ + f x - (2 * f x) / 2 = lam₀ + f y - (2 * f y) / 2) ∧
    (∀ x y : M, (lam₀ - f x) + f x - (0 : ℝ) / 2 = (lam₀ - f y) + f y - (0 : ℝ) / 2) ∧
    (∀ (x : M) (u v : TangentSpace (𝓡 (2 * n + 1)) x),
      (leviCivitaConnection (𝓡 (2 * n + 1)) M).ricciTensor x u v =
        (2 * n : ℝ) * inner ℝ u v) ∧
    (∀ (x : M) (u v : TangentSpace (𝓡 (2 * n + 1)) x),
      (leviCivitaConnection (𝓡 (2 * n + 1)) M).curvatureTensor x u v
          (mgradient (𝓡 (2 * n + 1)) f x) =
        mvfderiv (𝓡 (2 * n + 1)) (fun z ↦ lam₀ - (2 * f z) / 2) x u • v -
          mvfderiv (𝓡 (2 * n + 1)) (fun z ↦ lam₀ - (2 * f z) / 2) x v • u -
          covDerivRicciOperator (𝓡 (2 * n + 1)) x u v +
          covDerivRicciOperator (𝓡 (2 * n + 1)) x v u) := by
  dsimp only
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  have hS := isSasakian_stdSphereSasakianStructure n
  have hsol1 : IsAlmostConformalGradientRicciSoliton (𝓡 (2 * n + 1))
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 ↦
        inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2))))
      (fun _ ↦ 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1))
      (fun q ↦ 2 * inner ℝ (EuclideanSpace.single 0 (1 : ℝ))
        (q : EuclideanSpace ℝ (Fin (2 * n + 2)))) :=
    (isConformalGradientRicciSoliton_def _).mp (isConformalGradientRicciSoliton_sphere_height n)
  have hsol2 := isAlmostConformalGradientRicciSoliton_sphere_height n
  refine ⟨lam_add_potential_sub_half_pressure_const hn finrank_euclideanSpace_fin hS hsol1,
    lam_add_potential_sub_half_pressure_const hn finrank_euclideanSpace_fin hS hsol2,
    ricciTensor_eq_two_mul_finrank_inner_of_sasakian finrank_euclideanSpace_fin hS hsol1,
    curvatureTensor_mgradient_eq_of_sasakian hS hsol1⟩

private theorem derivRicciTensor_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (q : Metric.sphere (0 : E) 1) :
    (leviCivitaConnection (𝓡 m) (Metric.sphere (0 : E) 1)).derivRicciTensor q = 0 := by
  rw [CovariantDerivative.derivRicciTensor_def]
  exact (isMetricCompatible_leviCivitaConnection (I := 𝓡 m)
    (M := Metric.sphere (0 : E) 1)).derivBilinearTensor_eq_zero_of_eq_mul_inner
    ((m : ℝ) - 1) (fun y w z ↦ ricciTensor_sphere y w z) q

private theorem covDerivRicciOperator_sphere {n : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1)
    (u v : TangentSpace (𝓡 (2 * n + 1)) q) :
    covDerivRicciOperator (𝓡 (2 * n + 1)) q u v = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_covDerivRicciOperator, derivRicciTensor_sphere q]
  simp

private theorem sphere_height_curvature {n : ℕ} (hn : 1 ≤ n) :
    let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1
    let f : M → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2)))
    ∃ (q : M) (u v : TangentSpace (𝓡 (2 * n + 1)) q),
      (leviCivitaConnection (𝓡 (2 * n + 1)) M).curvatureTensor q u v
          (mgradient (𝓡 (2 * n + 1)) f q) = -v ∧
      (leviCivitaConnection (𝓡 (2 * n + 1)) M).curvatureTensor q u v
          (mgradient (𝓡 (2 * n + 1)) f q) ≠ 0 := by
  dsimp only
  let a : EuclideanSpace ℝ (Fin (2 * n + 2)) := EuclideanSpace.single 0 (1 : ℝ)
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 :=
    ⟨EuclideanSpace.single 1 (1 : ℝ), mem_sphere_single 1⟩
  let i2 : Fin (2 * n + 2) := ⟨2, by omega⟩
  have h12 : (1 : Fin (2 * n + 2)) ≠ i2 := by simp [Fin.ext_iff, i2]
  have h02 : (0 : Fin (2 * n + 2)) ≠ i2 := by simp [Fin.ext_iff, i2]
  have hu_mem : EuclideanSpace.single (0 : Fin (2 * n + 2)) (1 : ℝ) ∈
      (ℝ ∙ (q : EuclideanSpace ℝ (Fin (2 * n + 2))))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [q, EuclideanSpace.inner_single_left]
  have hv_mem : EuclideanSpace.single i2 (1 : ℝ) ∈
      (ℝ ∙ (q : EuclideanSpace ℝ (Fin (2 * n + 2))))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [q, EuclideanSpace.inner_single_left, h12]
  let u : TangentSpace (𝓡 (2 * n + 1)) q :=
    (TauCeti.sphereTangentEquiv q).symm ⟨EuclideanSpace.single 0 (1 : ℝ), hu_mem⟩
  let v : TangentSpace (𝓡 (2 * n + 1)) q :=
    (TauCeti.sphereTangentEquiv q).symm ⟨EuclideanSpace.single i2 (1 : ℝ), hv_mem⟩
  have hdu : mvfderiv (𝓡 (2 * n + 1))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 →
        EuclideanSpace ℝ (Fin (2 * n + 2))) q u = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hdv : mvfderiv (𝓡 (2 * n + 1))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 →
        EuclideanSpace ℝ (Fin (2 * n + 2))) q v = EuclideanSpace.single i2 (1 : ℝ) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hdgrad : mvfderiv (𝓡 (2 * n + 1))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 →
        EuclideanSpace ℝ (Fin (2 * n + 2))) q
      (mgradient (𝓡 (2 * n + 1))
        (fun r : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 ↦
          inner ℝ a (r : EuclideanSpace ℝ (Fin (2 * n + 2)))) q) =
      EuclideanSpace.single 0 (1 : ℝ) := by
    rw [mvfderiv_coe_mgradient_inner_coe_sphere]
    have haq : inner ℝ a (q : EuclideanSpace ℝ (Fin (2 * n + 2))) = 0 := by
      simp [a, q, EuclideanSpace.inner_single_left]
    simp [haq, a]
  have hR : (leviCivitaConnection (𝓡 (2 * n + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1)).curvatureTensor q u v
      (mgradient (𝓡 (2 * n + 1))
        (fun r : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 ↦
          inner ℝ a (r : EuclideanSpace ℝ (Fin (2 * n + 2)))) q) = -v := by
    rw [curvatureTensor_sphere, inner_tangentSpace_sphere, inner_tangentSpace_sphere,
      hdu, hdv, hdgrad]
    have hvg : inner ℝ (EuclideanSpace.single i2 (1 : ℝ))
        (EuclideanSpace.single (0 : Fin (2 * n + 2)) (1 : ℝ)) = 0 := by
      simp [EuclideanSpace.inner_single_left, h02.symm]
    have hug : inner ℝ (EuclideanSpace.single (0 : Fin (2 * n + 2)) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin (2 * n + 2)) (1 : ℝ)) = 1 := by simp
    rw [hvg, hug, zero_smul, one_smul, zero_sub]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrArg (TauCeti.sphereTangentEquiv q) hv0
    rw [LinearIsometryEquiv.apply_symm_apply, map_zero] at h0
    have hval := congrArg (fun z : (ℝ ∙ (q : EuclideanSpace ℝ (Fin (2 * n + 2))))ᗮ ↦
      (z : EuclideanSpace ℝ (Fin (2 * n + 2))) i2) h0
    simp at hval
  refine ⟨q, u, v, hR, ?_⟩
  rw [hR]
  exact neg_ne_zero.mpr hv_ne

/-- Counterexample on the Sasakian sphere `S²ⁿ⁺¹` (`1 ≤ n`) with non-constant height potential
`f(q) = ⟪e₀, q⟫`, `p = 2 f`, and constant `λ = 2n + 1 / (2n + 1)`: at `q = e₁`,
`R(u, v)(∇f) = -v ≠ 0 = (u λ) v - (v λ) u - (∇_u Q) v + (∇_v Q) u`, refuting the curvature
identity without the pressure-gradient term. -/
theorem not_literal_lemma31_sphere_height {n : ℕ} (hn : 1 ≤ n) :
    let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1
    let f : M → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2)))
    let lam : ℝ := 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1)
    (stdSphereSasakianStructure n).IsSasakian ∧
    IsConformalGradientRicciSoliton (𝓡 (2 * n + 1)) f lam (fun q ↦ 2 * f q) ∧
    ∃ (q : M) (u v : TangentSpace (𝓡 (2 * n + 1)) q),
      (leviCivitaConnection (𝓡 (2 * n + 1)) M).curvatureTensor q u v
          (mgradient (𝓡 (2 * n + 1)) f q) ≠
        mvfderiv (𝓡 (2 * n + 1)) (fun _ ↦ lam) q u • v -
          mvfderiv (𝓡 (2 * n + 1)) (fun _ ↦ lam) q v • u -
          covDerivRicciOperator (𝓡 (2 * n + 1)) q u v +
          covDerivRicciOperator (𝓡 (2 * n + 1)) q v u ∧
      (leviCivitaConnection (𝓡 (2 * n + 1)) M).curvatureTensor q u v
          (mgradient (𝓡 (2 * n + 1)) f q) = -v ∧
      (leviCivitaConnection (𝓡 (2 * n + 1)) M).curvatureTensor q u v
          (mgradient (𝓡 (2 * n + 1)) f q) ≠ 0 ∧
      covDerivRicciOperator (𝓡 (2 * n + 1)) q u v = 0 ∧
      covDerivRicciOperator (𝓡 (2 * n + 1)) q v u = 0 := by
  dsimp only
  have h1 := isSasakian_stdSphereSasakianStructure n
  have h2 := isConformalGradientRicciSoliton_sphere_height n
  rcases sphere_height_curvature hn with ⟨q, u, v, hR, hRne⟩
  have hquv := covDerivRicciOperator_sphere q u v
  have hqvu := covDerivRicciOperator_sphere q v u
  refine ⟨h1, h2, q, u, v, ?_, hR, hRne, hquv, hqvu⟩
  rw [mvfderiv_const, zero_apply, zero_smul, hquv, hqvu]
  simpa using hRne

/-- Combined counterexample on the Sasakian sphere `S²ⁿ⁺¹` refuting literal Theorem 3.2 and
Corollary 3.1 when `p` is not assumed constant: the non-constant height function
`f(q) = ⟪e₀, q⟫` with `p = 2 f` and constant `λ = 2n + 1 / (2n + 1)` gives both a conformal
gradient Ricci soliton and an almost conformal gradient Ricci soliton with non-constant `f` and
non-constant `λ + f`. -/
theorem not_literal_theorem32_and_corollary31_sphere_height (n : ℕ) :
    let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1
    let f : M → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2)))
    let lam : ℝ := 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1)
    (stdSphereSasakianStructure n).IsSasakian ∧
      IsConformalGradientRicciSoliton (𝓡 (2 * n + 1)) f lam (fun q ↦ 2 * f q) ∧
      IsAlmostConformalGradientRicciSoliton (𝓡 (2 * n + 1)) f (fun _ ↦ lam) (fun q ↦ 2 * f q) ∧
      ∃ p₁ p₂ : M, f p₁ ≠ f p₂ ∧ lam + f p₁ ≠ lam + f p₂ := by
  dsimp only
  have h1 := isSasakian_stdSphereSasakianStructure n
  have h2 := isConformalGradientRicciSoliton_sphere_height n
  have h3 := (isConformalGradientRicciSoliton_def _).mp h2
  have h4 := exists_sphere_height_nonconst n
  exact ⟨h1, h2, h3, h4⟩

/-- Sharpness witness on `S²ⁿ⁺¹` (`1 ≤ n`) inhabiting the non-constant-potential branch of
`const_potential_iff_of_finrank`: the almost conformal gradient Ricci soliton
`(f, λ, p) = (⟪e₀, ·⟫, 2n + 1 / (2n + 1) - f, 0)` has non-constant potential `f` and
satisfies `¬ ∀ x, λ x = p x / 2 + 2n + 1 / (2n + 1)`. -/
theorem sphere_height_nonconst_potential_witness {n : ℕ} (hn : 1 ≤ n) :
    let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1
    let f : M → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin (2 * n + 2)))
    let lam : M → ℝ := fun q ↦ 2 * (n : ℝ) + 1 / (2 * (n : ℝ) + 1) - f q
    let p : M → ℝ := fun _ ↦ 0
    (stdSphereSasakianStructure n).IsSasakian ∧
      IsAlmostConformalGradientRicciSoliton (𝓡 (2 * n + 1)) f lam p ∧
      (¬ ∀ x y : M, f x = f y) ∧
      (¬ ∀ x : M, lam x = p x / 2 + (2 * n : ℝ) + 1 / (2 * (n : ℝ) + 1)) := by
  dsimp only
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  have hS := isSasakian_stdSphereSasakianStructure n
  have hsol := isAlmostConformalGradientRicciSoliton_sphere_height n
  have hnonconst : ¬ ∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1,
      inner ℝ (EuclideanSpace.single (0 : Fin (2 * n + 2)) (1 : ℝ))
          (x : EuclideanSpace ℝ (Fin (2 * n + 2))) =
        inner ℝ (EuclideanSpace.single (0 : Fin (2 * n + 2)) (1 : ℝ))
          (y : EuclideanSpace ℝ (Fin (2 * n + 2))) := by
    intro hconst
    obtain ⟨p₁, p₂, hne, _⟩ := exists_sphere_height_nonconst n
    exact hne (hconst p₁ p₂)
  have hnot_thresh :=
    (const_potential_iff_of_finrank hn hS finrank_euclideanSpace_fin hsol).not.mp hnonconst
  exact ⟨hS, hsol, hnonconst, hnot_thresh⟩

/-- Universal disproof of the literal statement of Lemma 3.1 (`main.tex:249`, Equation 3.10)
even when restricting to `1 ≤ n`, `[Nonempty M]`, `[CompactSpace M]`, and
`[PreconnectedSpace M]`: specialized to `n = 1` on `S³ ⊂ EuclideanSpace ℝ (Fin 4)` with
`stdSphereSasakianStructure 1`. -/
theorem not_literal_lemma31 :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [Nonempty M] [CompactSpace M] [PreconnectedSpace M]
        {S : AlmostContactMetricStructure I M} {n : ℕ},
        1 ≤ n → Module.finrank ℝ E = 2 * n + 1 → S.IsSasakian →
        ∀ {f lam p : M → ℝ}, IsAlmostConformalGradientRicciSoliton I f lam p →
        ∀ (x : M) (u v : TangentSpace I x),
          (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
            mvfderiv I lam x u • v - mvfderiv I lam x v • u -
              covDerivRicciOperator I x u v + covDerivRicciOperator I x v u) := by
  intro h
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_single 0⟩⟩
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  obtain ⟨hS, hsol, q, u, v, hne, _⟩ := not_literal_lemma31_sphere_height (n := 1) (by omega)
  exact hne (h (I := 𝓡 3) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (S := stdSphereSasakianStructure 1) (n := 1) (by omega) finrank_euclideanSpace_fin
    hS ((isConformalGradientRicciSoliton_def _).mp hsol) q u v)

/-- Universal disproof of the literal statement of Theorem 3.2 (`main.tex:294`) even when
restricting to `1 ≤ n`, `[Nonempty M]`, `[CompactSpace M]`, and `[PreconnectedSpace M]`:
specialized to `n = 1` on `S³ ⊂ EuclideanSpace ℝ (Fin 4)` with `stdSphereSasakianStructure 1`. -/
theorem not_literal_theorem32 :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [Nonempty M] [CompactSpace M] [PreconnectedSpace M]
        {S : AlmostContactMetricStructure I M} {n : ℕ},
        1 ≤ n → Module.finrank ℝ E = 2 * n + 1 → S.IsSasakian →
        ∀ {f lam p : M → ℝ}, IsAlmostConformalGradientRicciSoliton I f lam p →
        ∀ x y : M, lam x + f x = lam y + f y) := by
  intro h
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_single 0⟩⟩
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  obtain ⟨hS, _, hsol, p₁, p₂, _, hne⟩ := not_literal_theorem32_and_corollary31_sphere_height 1
  exact hne (h (I := 𝓡 3) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (S := stdSphereSasakianStructure 1) (n := 1) (by omega) finrank_euclideanSpace_fin
    hS hsol p₁ p₂)

/-- Universal disproof of the literal statement of Corollary 3.1 (`main.tex:340`) even when
restricting to `1 ≤ n`, `[Nonempty M]`, `[CompactSpace M]`, and `[PreconnectedSpace M]`:
specialized to `n = 1` on `S³ ⊂ EuclideanSpace ℝ (Fin 4)` with `stdSphereSasakianStructure 1`. -/
theorem not_literal_corollary31 :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [Nonempty M] [CompactSpace M] [PreconnectedSpace M]
        {S : AlmostContactMetricStructure I M} {n : ℕ},
        1 ≤ n → Module.finrank ℝ E = 2 * n + 1 → S.IsSasakian →
        ∀ {f : M → ℝ} {lam : ℝ} {p : M → ℝ}, IsConformalGradientRicciSoliton I f lam p →
        ∀ x y : M, f x = f y) := by
  intro h
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_single 0⟩⟩
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  obtain ⟨hS, hsol, _, p₁, p₂, hne, _⟩ := not_literal_theorem32_and_corollary31_sphere_height 1
  exact hne (h (I := 𝓡 3) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (S := stdSphereSasakianStructure 1) (n := 1) (by omega) finrank_euclideanSpace_fin
    hS hsol p₁ p₂)

end SphereWitnesses

/-! ### Section B: One-Dimensional Sasakian Real Line (`n = 0`) -/

section RealLineWitnesses

/-- The canonical `1`-dimensional (`n = 0`) Sasakian almost contact metric structure on `ℝ`:
`φ = 0`, `ξ = 1`, and `η(v) = v`. -/
@[nolint defsWithUnderscore]
def realSasakianStructure : AlmostContactMetricStructure 𝓘(ℝ, ℝ) ℝ where
  toAlmostContact t :=
    { φ := 0
      ξ := (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1
      η := (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).toLinearMap
      η_ξ := by simp
      φ_apply_φ u := by
        apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective
        simp only [LinearMap.zero_apply, map_add, map_neg, map_smul]
        change 0 = -(tangentSpaceCastModel 𝓘(ℝ, ℝ) t u) +
          tangentSpaceCastModel 𝓘(ℝ, ℝ) t u •
            tangentSpaceCastModel 𝓘(ℝ, ℝ) t ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1)
        simp }
  contMDiff_ξ :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (1 : ℝ))).2 contDiff_const
  contMDiff_φ_apply _ _ :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun _ : ℝ ↦ (0 : ℝ))).2 contDiff_const
  inner_φ_φ t u v := by
    simp only [LinearMap.zero_apply, inner_zero_left]
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change (0 : ℝ) = inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t u)
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) t v) -
      tangentSpaceCastModel 𝓘(ℝ, ℝ) t u * tangentSpaceCastModel 𝓘(ℝ, ℝ) t v
    simp [mul_comm]

/-- The `1`-dimensional line `ℝ` with `realSasakianStructure` is a Sasakian manifold (`n = 0`). -/
theorem isSasakian_realSasakianStructure : realSasakianStructure.IsSasakian := by
  rw [AlmostContactMetricStructure.isSasakian_iff_covDerivPhi]
  intro X Y _ hY x
  rw [AlmostContactMetricStructure.covDerivPhi_def]
  have hzero : (fun y : ℝ ↦ realSasakianStructure.φ y (Y y)) = 0 := rfl
  rw [hzero, (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).zero]
  change 0 - (0 : TangentSpace 𝓘(ℝ, ℝ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) x) _ = _
  rw [LinearMap.zero_apply, sub_zero]
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
  rw [map_zero, map_sub, map_smul, map_smul]
  have hξ : tangentSpaceCastModel 𝓘(ℝ, ℝ) x (realSasakianStructure.ξ x) = 1 := by
    change tangentSpaceCastModel 𝓘(ℝ, ℝ) x ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm 1) = 1
    simp
  have hη : realSasakianStructure.η x (Y x) = tangentSpaceCastModel 𝓘(ℝ, ℝ) x (Y x) := rfl
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, hξ, hη]
  change (0 : ℝ) = inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ) x (X x))
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) x (Y x)) • (1 : ℝ) -
    tangentSpaceCastModel 𝓘(ℝ, ℝ) x (Y x) • tangentSpaceCastModel 𝓘(ℝ, ℝ) x (X x)
  simp [mul_comm]

/-- Counterexample in dimension `1` (`n = 0`): on `ℝ` with `realSasakianStructure`,
`f(t) = -t² / 2`, `p = 2`, and `λ = 1 = p / 2 ≠ 0` satisfy the conformal gradient Ricci soliton
equation, yet `f 0 ≠ f 1`. -/
theorem not_literal_theorem31_realLine :
    let f : ℝ → ℝ := fun t ↦ -(t ^ 2) / 2
    let p : ℝ → ℝ := fun _ ↦ 2
    let lam : ℝ := 1
    realSasakianStructure.IsSasakian ∧
      IsConformalGradientRicciSoliton 𝓘(ℝ, ℝ) f lam p ∧
      (∀ t : ℝ, lam = p t / 2) ∧ lam ≠ 0 ∧ f 0 ≠ f 1 := by
  dsimp only
  let f : ℝ → ℝ := fun t ↦ -(t ^ 2) / 2
  have hf_diff : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun t : ℝ ↦ -(t ^ 2) / 2)
    fun_prop
  have hgrad : ∀ y : ℝ, mgradient 𝓘(ℝ, ℝ) f y =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm (-y) := by
    intro y
    symm
    rw [eq_mgradient_iff]
    intro v
    rw [mvfderiv_eq_fderiv, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    have hfd : HasDerivAt f (-y) y := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert (hsq.neg.div_const 2) using 1
      ring
    change inner ℝ (-y) (tangentSpaceCastModel 𝓘(ℝ, ℝ) y v) =
      fderiv ℝ f y (tangentSpaceCastModel 𝓘(ℝ, ℝ) y v)
    rw [hfd.hasFDerivAt.fderiv]
    simp [mul_comm]
  refine ⟨isSasakian_realSasakianStructure, ?_, fun _ ↦ by norm_num, one_ne_zero, by norm_num⟩
  rw [isConformalGradientRicciSoliton_iff]
  refine ⟨hf_diff.contMDiff, fun x u v ↦ ?_⟩
  rw [hessian_def, ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero, Module.finrank_self]
  have hmgrad_eq : mgradient 𝓘(ℝ, ℝ) f = fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm (-y) :=
    funext hgrad
  have hcov := leviCivitaConnection_eq_fderiv_model_space (F := ℝ)
    (V := mgradient 𝓘(ℝ, ℝ) f) (x := x)
    (by rw [hmgrad_eq]; exact differentiableAt_id.neg) (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hcov
  have hfv : fderiv ℝ (mgradient 𝓘(ℝ, ℝ) f) x (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u) =
      -tangentSpaceCastModel 𝓘(ℝ, ℝ) x u := by
    rw [hmgrad_eq]
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    change fderiv ℝ (fun y : ℝ ↦ -y) x (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u) = _
    rw [hneg.hasFDerivAt.fderiv]
    simp [smul_eq_mul]
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ) x
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ (mgradient 𝓘(ℝ, ℝ) f) x u))
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) x v) = _
  rw [hcov, hfv, inner_neg_left]
  norm_num
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  rfl

/-- Universal disproof of the literal statement of Theorem 3.1 (`main.tex:181`), specialized to
`n = 0` on the Sasakian real line `(ℝ, realSasakianStructure)`: even with `[Nonempty M]`,
`[PreconnectedSpace M]`, and everywhere nonzero `λ`, `λ = p / 2` does not imply `f` is
constant. -/
theorem not_literal_theorem31 :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [Nonempty M] [PreconnectedSpace M]
        {S : AlmostContactMetricStructure I M} {n : ℕ},
        Module.finrank ℝ E = 2 * n + 1 → S.IsSasakian →
        ∀ {f lam p : M → ℝ}, IsAlmostConformalGradientRicciSoliton I f lam p →
        (∀ x : M, lam x = p x / 2) → (∀ x : M, lam x ≠ 0) →
        ∀ x y : M, f x = f y) := by
  intro h
  obtain ⟨hS, hsol, hhalf, hne0, hfne⟩ := not_literal_theorem31_realLine
  exact hfne (h (I := 𝓘(ℝ, ℝ)) (M := ℝ) (S := realSasakianStructure) (n := 0)
    (by simp) hS ((isConformalGradientRicciSoliton_def _).mp hsol) hhalf (fun _ ↦ hne0) 0 1)

/-- The radial vector field `V(t) = t` on the `1`-dimensional Sasakian line `ℝ` (`n = 0`). -/
@[nolint defsWithUnderscore]
def realRadial (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm t

/-- Sharpness witness for `n = 0`: `realRadial` is a concurrent vector field on `ℝ`. -/
theorem isConcurrentVectorField_realRadial : IsConcurrentVectorField 𝓘(ℝ, ℝ) realRadial := by
  rw [isConcurrentVectorField_iff]
  refine ⟨(contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := realRadial)).2
      contDiff_id, fun x u ↦ ?_⟩
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
  have hcov := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) (V := realRadial)
    (x := x) differentiableAt_id (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hcov
  rw [hcov]
  change fderiv ℝ id x (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u) = _
  simp

/-- Sharpness witness for `n = 0`: `(realRadial, λ = 2)` is a conformal Ricci soliton with
`p = 0` on the `1`-dimensional Sasakian line `ℝ`, matching `λ = (2 * 0 + 1) + 1 / 1 = 2`. -/
theorem isConformalRicciSoliton_realRadial :
    IsConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial 2 (fun _ ↦ 0) := by
  rw [isConformalRicciSoliton_iff]
  refine ⟨isConcurrentVectorField_realRadial.contMDiff, fun x u v ↦ ?_⟩
  rw [lieDerivMetric_apply, isConcurrentVectorField_realRadial.covDeriv_eq,
    isConcurrentVectorField_realRadial.covDeriv_eq,
    ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply, LinearMap.zero_apply,
    mul_zero, add_zero, Module.finrank_self, real_inner_comm v u]
  norm_num
  ring

/-- Generalization of `isConformalRicciSoliton_realRadial` for arbitrary constant conformal
pressure `p₀ : ℝ`: `(realRadial, 2 + p₀ / 2, p₀)` is a conformal Ricci soliton on `ℝ`. -/
theorem isConformalRicciSoliton_realRadial_of_eq {lam p₀ : ℝ} (h : lam = 2 + p₀ / 2) :
    IsConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial lam (fun _ ↦ p₀) := by
  rw [isConformalRicciSoliton_iff]
  refine ⟨isConcurrentVectorField_realRadial.contMDiff, fun x u v ↦ ?_⟩
  rw [lieDerivMetric_apply, isConcurrentVectorField_realRadial.covDeriv_eq,
    isConcurrentVectorField_realRadial.covDeriv_eq,
    ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply, LinearMap.zero_apply,
    mul_zero, add_zero, Module.finrank_self, real_inner_comm v u, h]
  norm_num
  ring

/-- Instantiation of the concurrent-soliton reduction and Sasakian parameter/regime theorems on
`(ℝ, realSasakianStructure, realRadial)` (`n = 0`): `realRadial` induces an almost conformal
gradient Ricci soliton with potential `(1 / 2) ‖realRadial‖²`, parameter `λ = 2`, and
shrinking regime. -/
theorem realRadial_concurrent_witness (t : ℝ) :
    IsAlmostConformalGradientRicciSoliton 𝓘(ℝ, ℝ)
        (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖realRadial x‖ ^ 2) (fun _ ↦ 2) (fun _ ↦ 0) ∧
      (2 : ℝ) = (2 * (0 : ℕ) + 1) + ((0 : ℝ) / 2 + 1 / (2 * (0 : ℕ) + 1)) ∧
      solitonRegimeOfReal (2 : ℝ) = .shrinking := by
  have hsol : IsAlmostConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial (fun _ ↦ 2) (fun _ ↦ 0) :=
    (isConformalRicciSoliton_def _).mp isConformalRicciSoliton_realRadial
  have hgrad := isAlmostConformalGradientRicciSoliton_of_concurrent
    isConcurrentVectorField_realRadial hsol
  have hreg := lam_eq_and_solitonRegime_of_concurrent_sasakian (n := 0)
    (by simp) isSasakian_realSasakianStructure isConcurrentVectorField_realRadial hsol t
  refine ⟨hgrad, ?_, hreg.2.1.mpr (by norm_num)⟩
  simpa using hreg.1

/-- Constructive witness on `(ℝ, realSasakianStructure, realRadial)` (`n = 0`, `m = 1`)
exhibiting all three soliton regimes of Theorem 3.3 via
`lam_eq_and_solitonRegime_of_concurrent_sasakian`: shrinking (`p₀ = 0, λ = 2`), steady
(`p₀ = -4, λ = 0`), and expanding (`p₀ = -6, λ = -1`). -/
theorem realRadial_concurrent_regimes_witness :
    (IsConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial 2 (fun _ ↦ 0) ∧
      IsAlmostConformalGradientRicciSoliton 𝓘(ℝ, ℝ)
        (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖realRadial x‖ ^ 2) (fun _ ↦ 2) (fun _ ↦ 0) ∧
      solitonRegimeOfReal (2 : ℝ) = .shrinking) ∧
    (IsConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial 0 (fun _ ↦ -4) ∧
      IsAlmostConformalGradientRicciSoliton 𝓘(ℝ, ℝ)
        (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖realRadial x‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ -4) ∧
      solitonRegimeOfReal (0 : ℝ) = .steady) ∧
    (IsConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial (-1) (fun _ ↦ -6) ∧
      IsAlmostConformalGradientRicciSoliton 𝓘(ℝ, ℝ)
        (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖realRadial x‖ ^ 2) (fun _ ↦ -1) (fun _ ↦ -6) ∧
      solitonRegimeOfReal (-1 : ℝ) = .expanding) := by
  have hs1 : IsConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial 2 (fun _ ↦ 0) :=
    isConformalRicciSoliton_realRadial_of_eq (by norm_num)
  have hs2 : IsConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial 0 (fun _ ↦ -4) :=
    isConformalRicciSoliton_realRadial_of_eq (by norm_num)
  have hs3 : IsConformalRicciSoliton 𝓘(ℝ, ℝ) realRadial (-1) (fun _ ↦ -6) :=
    isConformalRicciSoliton_realRadial_of_eq (by norm_num)
  have ha1 := (isConformalRicciSoliton_def _).mp hs1
  have ha2 := (isConformalRicciSoliton_def _).mp hs2
  have ha3 := (isConformalRicciSoliton_def _).mp hs3
  have hr1 := lam_eq_and_solitonRegime_of_concurrent_sasakian (n := 0) (by simp)
    isSasakian_realSasakianStructure isConcurrentVectorField_realRadial ha1 0
  have hr2 := lam_eq_and_solitonRegime_of_concurrent_sasakian (n := 0) (by simp)
    isSasakian_realSasakianStructure isConcurrentVectorField_realRadial ha2 0
  have hr3 := lam_eq_and_solitonRegime_of_concurrent_sasakian (n := 0) (by simp)
    isSasakian_realSasakianStructure isConcurrentVectorField_realRadial ha3 0
  exact ⟨⟨hs1, isAlmostConformalGradientRicciSoliton_of_concurrent
      isConcurrentVectorField_realRadial ha1, hr1.2.1.mpr (by norm_num)⟩,
    ⟨hs2, isAlmostConformalGradientRicciSoliton_of_concurrent
      isConcurrentVectorField_realRadial ha2, hr2.2.2.1.mpr (by norm_num)⟩,
    ⟨hs3, isAlmostConformalGradientRicciSoliton_of_concurrent
      isConcurrentVectorField_realRadial ha3, hr3.2.2.2.mpr (by norm_num)⟩⟩

end RealLineWitnesses

/-! ### Section C: Euclidean `ℝ³` Radial Concurrent Soliton -/

section Euclidean3Witnesses

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radial vector field `V(x) = x` on `EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore]
def euclidean3Radial (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm x

/-- `euclidean3Radial` is a concurrent vector field on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isConcurrentVectorField_euclidean3Radial :
    IsConcurrentVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) euclidean3Radial := by
  rw [isConcurrentVectorField_iff]
  refine ⟨(contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := euclidean3Radial)).2 contDiff_id, fun x u ↦ ?_⟩
  apply (tangentSpaceCastModel 𝓘(ℝ, E3) x).injective
  have hcov := leviCivitaConnection_eq_fderiv_model_space (F := E3) (V := euclidean3Radial)
    (x := x) differentiableAt_id (tangentSpaceCastModel 𝓘(ℝ, E3) x u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hcov
  rw [hcov]
  change fderiv ℝ id x (tangentSpaceCastModel 𝓘(ℝ, E3) x u) = _
  simp

/-- `euclidean3Radial` defines a conformal Ricci soliton on `EuclideanSpace ℝ (Fin 3)` with
`p = 0` and `λ = 4 / 3`. -/
theorem isConformalRicciSoliton_euclidean3Radial :
    IsConformalRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) euclidean3Radial (4 / 3 : ℝ)
      (fun _ ↦ 0) := by
  rw [isConformalRicciSoliton_iff]
  refine ⟨isConcurrentVectorField_euclidean3Radial.contMDiff, fun x u v ↦ ?_⟩
  rw [lieDerivMetric_apply, isConcurrentVectorField_euclidean3Radial.covDeriv_eq,
    isConcurrentVectorField_euclidean3Radial.covDeriv_eq,
    ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply, LinearMap.zero_apply,
    mul_zero, add_zero, finrank_euclideanSpace_fin, real_inner_comm v u]
  norm_num
  ring

/-- `f(x) = ‖x‖² / 2` satisfies the conformal gradient Ricci soliton equation on
`EuclideanSpace ℝ (Fin 3)` with `p = 0` and `λ = 4 / 3`. -/
theorem isConformalGradientRicciSoliton_euclidean3Radial :
    IsConformalGradientRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (4 / 3 : ℝ)
      (fun _ ↦ 0) := by
  rw [isConformalGradientRicciSoliton_def,
    isAlmostConformalGradientRicciSoliton_iff_isAlmostConformalRicciSoliton]
  have hfn : (fun x : E3 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : E3 ↦ (1 / 2 : ℝ) * inner ℝ x x := by
    funext x; rw [real_inner_self_eq_norm_sq]
  have hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : E3 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    rw [hfn]
    exact (contDiff_const.mul
      ((contDiff_inner (𝕜 := ℝ)).comp (contDiff_id.prodMk contDiff_id))).contMDiff
  have hgrad : mgradient 𝓘(ℝ, E3) (fun x : E3 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = euclidean3Radial := by
    funext x
    have hsmul : (fun y : E3 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
        (1 / 2 : ℝ) • fun y : E3 ↦ ‖y‖ ^ 2 := rfl
    rw [hsmul, mgradient_smul, Pi.smul_apply, mgradient_norm_sq_model_space]
    apply (tangentSpaceCastModel 𝓘(ℝ, E3) x).injective
    change (tangentSpaceCastModel 𝓘(ℝ, E3) x) ((1 / 2 : ℝ) • ((2 : ℕ) • x)) =
      (tangentSpaceCastModel 𝓘(ℝ, E3) x) ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change (1 / 2 : ℝ) • ((2 : ℕ) • x) = x
    rw [← Nat.cast_smul_eq_nsmul ℝ 2 x, smul_smul]
    norm_num
  refine ⟨hf, ?_⟩
  rw [hgrad, ← isConformalRicciSoliton_def]
  exact isConformalRicciSoliton_euclidean3Radial

/-- Instantiation of the concurrent-to-gradient soliton reduction on `EuclideanSpace ℝ (Fin 3)`:
`isAlmostConformalGradientRicciSoliton_of_concurrent` produces the conformal gradient soliton
with potential `(1 / 2) ‖euclidean3Radial‖²`, `λ = 4 / 3`, and `p = 0`. -/
theorem euclidean3Radial_concurrent_reduction :
    IsAlmostConformalGradientRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖euclidean3Radial x‖ ^ 2)
      (fun _ ↦ (4 / 3 : ℝ)) (fun _ ↦ 0) :=
  isAlmostConformalGradientRicciSoliton_of_concurrent
    isConcurrentVectorField_euclidean3Radial
    ((isConformalRicciSoliton_def _).mp isConformalRicciSoliton_euclidean3Radial)

end Euclidean3Witnesses

end Papers.arxiv_2104_04801
