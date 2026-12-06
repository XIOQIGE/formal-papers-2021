module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Santu Dey, Arindam
   Bhattacharyya, "On trans-Sasakian $3$-manifolds as $\eta$-Einstein solitons",
   arXiv:2104.04791, https://arxiv.org/abs/2104.04791. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04791.CurvatureConditions
public import Papers.arxiv_2104_04791.Defs
public import Papers.arxiv_2104_04791.RicciParallel
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Explicit Riemannian Witnesses and Counterexamples for `arXiv:2104.04791`

Concrete `3`-dimensional Riemannian geometries illustrating and testing Ganguly, Dey, and
Bhattacharyya (`arXiv:2104.04791`):

1. **Thurston's `Nil` geometry** (`TauCeti.Manifold.nilSasakianStructure`, `(α, β) = (1/2, 0)`):
   expanding $\eta$-Einstein soliton `(g, ξ, 1/4, -1)` with `r = -1/2` (Theorem 3.1 witness).
2. **Flat cosymplectic `ℝ³`** (`TauCeti.Manifold.standardCosymplecticR3`, `(α, β) = (0, 0)`):
   admits non-constant collinear soliton `(g, η₀(x) ξ, 0, -1)` (refuting Theorem 3.2 at `α = 0`).
3. **Hyperbolic `3`-space `ℍ³`** (`TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`,
   `(α, β) = (0, -1)`): steady soliton `(g, ξ, 0, -1)` with `S(ξ, X) · R = 0` and
   `r = -6 ≠ -8 = 6λ + 8β` (refuting Theorem 8.1).
4. **Rescaled hyperbolic `3`-space `(ℍ³, (1/4) g)`** (`(α, β) = (0, -2)`, isometric to Example 3.1
   `ds² = e^{-4w}(du² + dv²) + dw²`): shrinking soliton `(g, ξ, -2, -2)` with `Ric(eᵢ, eᵢ) = -8`,
   `r = -24`, `μ = -2` (correcting Example 3.1), and torse-forming `ξ` with `f = -2 > -4 = α² - β²`
   yet `λ = -2 < 0` (refuting Theorem 9.1).
5. **Product geometry `S² × ℝ`** (`(α, β) = (0, 0)`): steady soliton `(g, ξ, 0, 1)` with
   `Ric ≠ 0`, `∇ Ric = 0`, and `R(ξ, X) = 0`, yet `λ = 0` and non-Einstein (refuting Corollary 4.5
   without `α ≠ 0` and Theorem 5.1 without `α² ≠ β²`).

## Source correspondence & Formalization Notes
- `main.tex` (`arXiv:2104.04791`): Example 3.1 (`main.tex:268-319`),
  Theorem 3.2 (`main.tex:354-356`), Corollary 4.5 (`main.tex:428-430`), Theorem 5.1
  (`main.tex:461-463`), Theorem 8.1 (`main.tex:680-682`), Theorem 9.1 (`main.tex:733-735`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Metric Module VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_04791

/-! ### 1. Positive Intended-Domain Witness on Thurston's `Nil` Geometry -/

section NilWitness

/-- Thurston's `3`-dimensional model geometry `TauCeti.Nil` with its standard `(1/2)`-Sasakian
structure admits the expanding $\eta$-Einstein soliton `(g, ξ, 1/4, -1)`. -/
theorem isEtaEinsteinSoliton_nilSasakianStructure :
    IsEtaEinsteinSoliton 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Manifold.nilSasakianStructure
      TauCeti.Manifold.nilSasakianStructure.ξ (1 / 4) (-1) where
  contMDiff := TauCeti.Manifold.nilSasakianStructure.contMDiff_ξ
  soliton_eq p u v := by
    have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
    have hTS : TauCeti.Manifold.nilSasakianStructure.IsTransSasakian (fun _ ↦ 1 / 2) (fun _ ↦ 0) :=
      TauCeti.Manifold.isTransSasakian_nilSasakianStructure
    rw [lieDerivMetric_ξ_of_isTransSasakian hTS p u v,
      hTS.ricciTensor_const hdim p u v, TauCeti.Manifold.scalarCurvature_nil p]
    ring

/-- The soliton `(g, ξ, 1/4, -1)` on `TauCeti.Nil` is expanding (`λ = 1/4 > 0`). -/
theorem isExpandingSoliton_nilSasakianStructure : IsExpandingSoliton (1 / 4) := by
  rw [isExpandingSoliton_iff]; norm_num

/-- Joint non-vacuity witness for `theorem_3_1` on `TauCeti.Nil`. -/
theorem nilSasakianStructure_theorem_3_1_witness :
    TauCeti.Manifold.IsEtaEinstein 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun p u ↦ TauCeti.Manifold.nilSasakianStructure.η p u)
      (fun _ ↦ (6 * (1 / 4 : ℝ) + 4 * 0 + 2 * (-1)) / 2 - (1 / 4) - 0)
      (fun _ ↦ 0 - (-1)) ∧
    (∀ p : TauCeti.Nil,
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).scalarCurvature p = -1 / 2) ∧
    IsExpandingSoliton (1 / 4) := by
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  obtain ⟨hEE, hr, _, _, hexp⟩ := theorem_3_1
    TauCeti.Manifold.isTransSasakian_nilSasakianStructure hdim
    isEtaEinsteinSoliton_nilSasakianStructure
  refine ⟨hEE, fun p ↦ ?_, ?_⟩
  · rw [hr p]
    change 6 * (1 / 4 : ℝ) + 4 * (0 : ℝ) + 2 * (-1) = -1 / 2; norm_num
  · exact hexp.2 (by change (0 : ℝ) * (0 + 1) < (1 / 2 : ℝ) ^ 2; norm_num)

/-- Thurston's `3`-dimensional geometry `TauCeti.Nil` has cyclic parallel Ricci tensor:
`Ric(ξ, ξ) = 1/2 ≠ 0` and `(∇_u Ric)(v, w) + (∇_v Ric)(w, u) + (∇_w Ric)(u, v) = 0` by
skew-symmetry of `φ` at `b = 0`. -/
theorem hasCyclicParallelRicciTensor_nil :
    HasCyclicParallelRicciTensor 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := by
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hTS : TauCeti.Manifold.nilSasakianStructure.IsTransSasakian (fun _ ↦ 1 / 2) (fun _ ↦ 0) :=
    TauCeti.Manifold.isTransSasakian_nilSasakianStructure
  refine ⟨⟨(1 : TauCeti.Nil), TauCeti.Manifold.nilSasakianStructure.ξ 1,
    TauCeti.Manifold.nilSasakianStructure.ξ 1, ?_⟩, fun p u v w ↦ ?_⟩
  · rw [hTS.ricciTensor_ξ_const hdim 1 (TauCeti.Manifold.nilSasakianStructure.ξ 1),
      TauCeti.Manifold.nilSasakianStructure.η_ξ]
    norm_num
  · rw [derivRicciTensor_eq_of_reeb_soliton hTS hdim isEtaEinsteinSoliton_nilSasakianStructure,
      derivRicciTensor_eq_of_reeb_soliton hTS hdim isEtaEinsteinSoliton_nilSasakianStructure,
      derivRicciTensor_eq_of_reeb_soliton hTS hdim isEtaEinsteinSoliton_nilSasakianStructure]
    have hskew1 : inner ℝ (TauCeti.Manifold.nilSasakianStructure.φ p v) u =
        -inner ℝ (TauCeti.Manifold.nilSasakianStructure.φ p u) v := by
      rw [TauCeti.Manifold.nilSasakianStructure.inner_φ_left, real_inner_comm]
    have hskew2 : inner ℝ (TauCeti.Manifold.nilSasakianStructure.φ p w) v =
        -inner ℝ (TauCeti.Manifold.nilSasakianStructure.φ p v) w := by
      rw [TauCeti.Manifold.nilSasakianStructure.inner_φ_left, real_inner_comm]
    have hskew3 : inner ℝ (TauCeti.Manifold.nilSasakianStructure.φ p u) w =
        -inner ℝ (TauCeti.Manifold.nilSasakianStructure.φ p w) u := by
      rw [TauCeti.Manifold.nilSasakianStructure.inner_φ_left, real_inner_comm]
    rw [hskew1, hskew2, hskew3]
    ring

/-- Positive intended-domain realization of Theorem 4.4 (`theorem_4_3`) and Corollary 4.5
(`corollary_4_2`) on `TauCeti.Nil`
(`a = 1/2 ≠ 0, b = 0, λ = 1/4, μ = -1 ≠ b`). -/
theorem nilSasakianStructure_section_4_3_realization :
    TauCeti.Manifold.nilSasakianStructure.IsAlphaSasakian (fun _ ↦ 1 / 2) ∧
      IsExpandingSoliton (1 / 4) := by
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hTS : TauCeti.Manifold.nilSasakianStructure.IsTransSasakian (fun _ ↦ 1 / 2) (fun _ ↦ 0) :=
    TauCeti.Manifold.isTransSasakian_nilSasakianStructure
  exact ⟨theorem_4_3 hTS hdim isEtaEinsteinSoliton_nilSasakianStructure
      hasCyclicParallelRicciTensor_nil (by norm_num),
    corollary_4_2 hTS hdim isEtaEinsteinSoliton_nilSasakianStructure
      hasCyclicParallelRicciTensor_nil (by norm_num) (by norm_num)⟩

/-- Positive intended-domain witness for `theorem_3_2` on preconnected `TauCeti.Nil`
(`a = 1/2 ≠ 0, b = 0, fn = 1`). -/
theorem nilSasakianStructure_theorem_3_2_witness :
    ∃ c : ℝ,
      (∀ _ : TauCeti.Nil, (1 : ℝ) = c) ∧
      TauCeti.Manifold.IsEtaEinstein 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun p u ↦ TauCeti.Manifold.nilSasakianStructure.η p u)
        (fun _ ↦ (2 * (1 / 4 : ℝ) + 2 * (-1) + 4 * ((1 / 2) ^ 2 - 0 ^ 2)) / 2 -
          (1 / 4) - c * 0)
        (fun _ ↦ c * 0 - (-1)) ∧
      (∀ p : TauCeti.Nil,
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).scalarCurvature p =
          2 * (1 / 4 : ℝ) + 2 * (-1) + 4 * ((1 / 2 : ℝ) ^ 2 - 0 ^ 2)) := by
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hξ_eq : ((fun _ : TauCeti.Nil ↦ (1 : ℝ)) • TauCeti.Manifold.nilSasakianStructure.ξ) =
      TauCeti.Manifold.nilSasakianStructure.ξ := by
    ext p; simp
  have hsol : IsEtaEinsteinSoliton 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Manifold.nilSasakianStructure
      ((fun _ : TauCeti.Nil ↦ (1 : ℝ)) • TauCeti.Manifold.nilSasakianStructure.ξ)
      (1 / 4) (-1) := by
    rw [hξ_eq]
    exact isEtaEinsteinSoliton_nilSasakianStructure
  exact theorem_3_2 TauCeti.Manifold.isTransSasakian_nilSasakianStructure hdim
    contMDiff_const hsol (by norm_num)

end NilWitness

/-! ### 2. Theorem 3.2 Counterexample on Flat Cosymplectic `ℝ³` -/

section FlatCounterexample

/-- The non-constant collinear vector field `V(x) = η₀(x) ξ(x)` on flat cosymplectic `ℝ³`. -/
@[nolint defsWithUnderscore] def linearCollinearField (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  TauCeti.Manifold.standardCosymplecticR3.η 0 x • TauCeti.Manifold.standardCosymplecticR3.ξ x

/-- Flat cosymplectic `ℝ³` (`α = 0, β = 0`) admits the $\eta$-Einstein soliton
`(g, η₀(x) ξ, 0, -1)` whose potential field is pointwise collinear with `ξ`. -/
theorem isEtaEinsteinSoliton_linearCollinearField :
    IsEtaEinsteinSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      TauCeti.Manifold.standardCosymplecticR3 linearCollinearField 0 (-1) where
  contMDiff := by
    let η0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (TauCeti.Manifold.standardCosymplecticR3.η
        (0 : EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap
    exact η0.contDiff.contMDiff.smul_section TauCeti.Manifold.standardCosymplecticR3.contMDiff_ξ
  soliton_eq x u v := by
    let S := TauCeti.Manifold.standardCosymplecticR3
    have hcos := TauCeti.Manifold.isCosymplectic_standardCosymplecticR3
    have hξ_cov (y w : EuclideanSpace ℝ (Fin 3)) :
        leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          S.ξ y w = 0 := by rw [hcos.covDeriv_ξ y w]; simp
    let ξVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun z ↦ (tangentSpaceCastModel (𝓡 3) z) (S.ξ z)
    have hξ_diff : Differentiable ℝ ξVec :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1
        (S.contMDiff_ξ (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))))).differentiable (by simp)
    have hξ_const (y : EuclideanSpace ℝ (Fin 3)) : ξVec y = ξVec 0 := by
      refine convex_univ.is_const_of_fderivWithin_eq_zero hξ_diff.differentiableOn
        (fun z _ ↦ ?_) trivial trivial
      rw [fderivWithin_univ]; ext w
      have hc := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
        (F := EuclideanSpace ℝ (Fin 3)) (V := S.ξ) (hξ_diff z) w
      change ((fderiv ℝ S.ξ z) w).ofLp _ =
        ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w).ofLp _
      have h0 : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          S.ξ z) ((tangentSpaceCastModel (𝓡 3) z).symm w) = 0 :=
        hξ_cov z ((tangentSpaceCastModel (𝓡 3) z).symm w)
      rw [← hc, h0, map_zero]; rfl
    have hη_eq (y w : EuclideanSpace ℝ (Fin 3)) : S.η 0 w = S.η y w := by
      rw [← S.inner_ξ_left 0 w, ← S.inner_ξ_left y w]
      exact congrArg (inner ℝ · w) (hξ_const y).symm
    let η0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (S.η (0 : EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap
    have hη0_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) η0 x :=
      (η0.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcov (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
        leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          linearCollinearField x w = S.η x w • S.ξ x := by
      have hleib := congrArg (· w) ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).isCovariantDerivativeOnUniv.leibniz
        (S.mdifferentiableAt_ξ x) hη0_md)
      have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y ↦ η0 y) x w = η0 w := by
        rw [mvfderiv_eq_fderiv, η0.fderiv]; rfl
      change (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) ((fun y ↦ η0 y) • S.ξ) x) w = S.η x w • S.ξ x
      rw [hleib, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, hξ_cov x w, smul_zero, zero_add, hmv]
      exact congrArg (· • S.ξ x) (hη_eq x w)
    have hlie : TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        linearCollinearField x u v = 2 * S.η x u * S.η x v := by
      rw [TauCeti.Manifold.lieDerivMetric_apply, hcov u, hcov v,
        real_inner_smul_left, real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right]
      ring
    have hric : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).ricciTensor x u v = 0 := by
      rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space x]; rfl
    rw [hlie, hric, TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space x]
    ring

/-- The coefficient function `x ↦ standardCosymplecticR3.η 0 x` of `linearCollinearField` is
non-constant on `ℝ³`, refuting Theorem 3.2 when `α = 0`. -/
theorem not_exists_const_linearCollinearField :
    ¬ ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3),
      TauCeti.Manifold.standardCosymplecticR3.η 0 x = c := by
  rintro ⟨c, hc⟩
  have h0 : (TauCeti.Manifold.standardCosymplecticR3.η (0 : EuclideanSpace ℝ (Fin 3)))
      (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3))) = c :=
    hc (0 : EuclideanSpace ℝ (Fin 3))
  have h1 := hc (TauCeti.Manifold.standardCosymplecticR3.ξ 0)
  rw [LinearMap.map_zero] at h0
  rw [TauCeti.Manifold.standardCosymplecticR3.η_ξ] at h1
  linarith

end FlatCounterexample

private abbrev H2 := EuclideanSpace ℝ (Fin 2)
private abbrev P3 := WithLp 2 (H2 × ℝ)
private abbrev IH3 := 𝓘(ℝ, P3)
private abbrev H3 := TauCeti.UpperHalfSpace H2

/-! ### 3. Theorem 6.2 & Theorem 8.1 Counterexamples on Hyperbolic `3`-Space `ℍ³` -/

section HyperbolicCounterexample

private def h3PhiCLM : P3 →L[ℝ] P3 where
  toFun a :=
    WithLp.toLp 2 (EuclideanSpace.single 0 (-a.fst 1) + EuclideanSpace.single 1 (a.fst 0), 0)
  map_add' a b := by
    apply (WithLp.ext_iff 2).2; refine Prod.ext ?_ (by simp)
    ext i; fin_cases i <;> simp [EuclideanSpace.single]; ring
  map_smul' c a := by
    apply (WithLp.ext_iff 2).2; refine Prod.ext ?_ (by simp)
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  cont := by
    refine ((WithLp.prodContinuousLinearEquiv 2 ℝ H2 ℝ).symm.continuous).comp
      (.prodMk ?_ continuous_const)
    have hp0 : Continuous (fun a : P3 ↦ a.fst 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (WithLp.continuous_fst 2 H2 ℝ)
    have hp1 : Continuous (fun a : P3 ↦ a.fst 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (WithLp.continuous_fst 2 H2 ℝ)
    have h1 : Continuous (fun a : P3 ↦ (-a.fst 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
      hp1.neg.smul continuous_const
    have h2 : Continuous (fun a : P3 ↦ (a.fst 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
      hp0.smul continuous_const
    convert h1.add h2 using 1
    ext a i; fin_cases i <;> simp [EuclideanSpace.single]

private theorem h3PhiCLM_apply (a : P3) :
    h3PhiCLM a =
      WithLp.toLp 2 (EuclideanSpace.single 0 (-a.fst 1) + EuclideanSpace.single 1 (a.fst 0), 0) :=
  rfl

private theorem h3PhiCLM_sq (a : P3) :
    h3PhiCLM (h3PhiCLM a) = -a + a.snd • WithLp.toLp 2 (0, 1) := by
  rw [h3PhiCLM_apply, h3PhiCLM_apply]
  apply (WithLp.ext_iff 2).2; refine Prod.ext ?_ (by simp)
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private theorem inner_p3_eq (a b : P3) :
    inner ℝ a b = a.fst 0 * b.fst 0 + a.fst 1 * b.fst 1 + a.snd * b.snd := by
  rw [WithLp.prod_inner_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp; ring

private theorem inner_h3PhiCLM (a b : P3) :
    inner ℝ (h3PhiCLM a) (h3PhiCLM b) = inner ℝ a b - a.snd * b.snd := by
  rw [h3PhiCLM_apply, h3PhiCLM_apply, inner_p3_eq, inner_p3_eq]
  simp [EuclideanSpace.single]; ring

private theorem inner_h3PhiCLM_left (a b : P3) :
    inner ℝ (h3PhiCLM a) b = -inner ℝ a (h3PhiCLM b) := by
  rw [h3PhiCLM_apply, h3PhiCLM_apply, inner_p3_eq, inner_p3_eq]
  simp [EuclideanSpace.single]

private def h3BasisVec : Fin 3 → P3
  | 0 => WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)
  | 1 => WithLp.toLp 2 (EuclideanSpace.single 1 1, 0)
  | 2 => WithLp.toLp 2 (0, 1)

private theorem h3_tangent_decomp (x : H3) (v : TangentSpace IH3 x) :
    v = (TauCeti.UpperHalfSpace.height x ^ 2 *
          inner ℝ v (TauCeti.UpperHalfSpace.constantField (h3BasisVec 0) x)) •
          TauCeti.UpperHalfSpace.constantField (h3BasisVec 0) x +
      ((TauCeti.UpperHalfSpace.height x ^ 2 *
          inner ℝ v (TauCeti.UpperHalfSpace.constantField (h3BasisVec 1) x)) •
          TauCeti.UpperHalfSpace.constantField (h3BasisVec 1) x +
        (TauCeti.UpperHalfSpace.height x ^ 2 *
          inner ℝ v (TauCeti.UpperHalfSpace.constantField (h3BasisVec 2) x)) •
          TauCeti.UpperHalfSpace.constantField (h3BasisVec 2) x) := by
  have ht := (TauCeti.UpperHalfSpace.height_pos x).ne'
  have hc (k : Fin 3) :
      TauCeti.UpperHalfSpace.height x ^ 2 *
        inner ℝ v (TauCeti.UpperHalfSpace.constantField (h3BasisVec k) x) =
      inner ℝ (tangentSpaceCastModel IH3 x v) (h3BasisVec k) := by
    rw [TauCeti.UpperHalfSpace.inner_def, TauCeti.UpperHalfSpace.constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    field_simp [ht]
  rw [hc 0, hc 1, hc 2]
  apply (tangentSpaceCastModel IH3 x).injective
  simp only [map_add, map_smul, TauCeti.UpperHalfSpace.constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  apply (WithLp.ext_iff 2).2
  refine Prod.ext ?_ (by rw [inner_p3_eq]; simp [h3BasisVec, EuclideanSpace.single])
  ext i; fin_cases i <;> simp [h3BasisVec, EuclideanSpace.inner_single_right]

private theorem contMDiff_height_h3 :
    ContMDiff IH3 𝓘(ℝ) ∞ (TauCeti.UpperHalfSpace.height (E := H2)) := by
  have heq : (TauCeti.UpperHalfSpace.height (E := H2)) =
      (WithLp.sndL 2 ℝ H2 ℝ) ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun y ↦ (TauCeti.UpperHalfSpace.snd_coe y).symm
  rw [heq]
  exact (WithLp.sndL 2 ℝ H2 ℝ).contDiff.contMDiff.comp
    (TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top)

private theorem contMDiff_h3_coord {X : Π x : H3, TangentSpace IH3 x}
    (hX : ContMDiff IH3 (IH3.prod IH3) ∞ (T% X)) (k : Fin 3) :
    ContMDiff IH3 𝓘(ℝ) ∞ fun x : H3 ↦
      TauCeti.UpperHalfSpace.height x ^ 2 *
        inner ℝ (X x) (TauCeti.UpperHalfSpace.constantField (h3BasisVec k) x) :=
  (contMDiff_height_h3.pow 2).mul
    (ContMDiff.inner_bundle (IB := IH3) (F := P3) (E := fun y : H3 ↦ TangentSpace IH3 y)
      hX (TauCeti.UpperHalfSpace.contMDiff_constantField (h3BasisVec k)))

private def h3Phi (x : H3) : TangentSpace IH3 x →ₗ[ℝ] TangentSpace IH3 x where
  toFun v := (tangentSpaceCastModel IH3 x).symm (h3PhiCLM (tangentSpaceCastModel IH3 x v))
  map_add' u v := by simp
  map_smul' c v := by simp

private def h3Xi (x : H3) : TangentSpace IH3 x :=
  TauCeti.UpperHalfSpace.height x •
    TauCeti.UpperHalfSpace.constantField (WithLp.toLp 2 (0, 1)) x

private def h3Eta (x : H3) : Module.Dual ℝ (TangentSpace IH3 x) where
  toFun v := (tangentSpaceCastModel IH3 x v).snd / TauCeti.UpperHalfSpace.height x
  map_add' u v := by simp [add_div]
  map_smul' c v := by simp [mul_div_assoc]

private theorem h3Phi_constantField (a : P3) (x : H3) :
    h3Phi x (TauCeti.UpperHalfSpace.constantField a x) =
      TauCeti.UpperHalfSpace.constantField (h3PhiCLM a) x := by
  apply (tangentSpaceCastModel IH3 x).injective
  simp [h3Phi, TauCeti.UpperHalfSpace.constantField_apply]

private theorem inner_h3Phi (x : H3) (u v : TangentSpace IH3 x) :
    inner ℝ (h3Phi x u) (h3Phi x v) = inner ℝ u v - h3Eta x u * h3Eta x v := by
  rw [TauCeti.UpperHalfSpace.inner_def, TauCeti.UpperHalfSpace.inner_def]
  simp only [h3Phi, h3Eta, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply, inner_h3PhiCLM]
  field_simp [(TauCeti.UpperHalfSpace.height_pos x).ne']

/-- The standard `(-1)`-Kenmotsu (`α = 0, β = -1`) almost contact metric structure on hyperbolic
`3`-space `ℍ³ = TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` with
`ξ(x) = height(x) • ∂_t`. -/
@[nolint defsWithUnderscore] def upperHalfSpaceKenmotsu :
    TauCeti.Manifold.AlmostContactMetricStructure
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) where
  toAlmostContact x :=
    { φ := h3Phi x
      ξ := h3Xi x
      η := h3Eta x
      η_ξ := by
        simp only [h3Eta, h3Xi, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          TauCeti.UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
          WithLp.toLp_snd, smul_eq_mul]
        exact mul_one_div_cancel (TauCeti.UpperHalfSpace.height_pos x).ne'
      φ_apply_φ v := by
        apply (tangentSpaceCastModel IH3 x).injective
        simp only [h3Phi, h3Eta, h3Xi, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_neg,
          map_smul, ContinuousLinearEquiv.apply_symm_apply, h3PhiCLM_sq,
          TauCeti.UpperHalfSpace.constantField_apply, smul_smul]
        rw [div_mul_cancel₀ _ (TauCeti.UpperHalfSpace.height_pos x).ne'] }
  contMDiff_ξ :=
    contMDiff_height_h3.smul_section
      (TauCeti.UpperHalfSpace.contMDiff_constantField (WithLp.toLp 2 (0, 1)))
  contMDiff_φ_apply X hX := by
    change ContMDiff IH3 IH3.tangent ∞ (T% fun x ↦ h3Phi x (X x))
    have hfun : (fun x : H3 ↦ h3Phi x (X x)) =
        (fun x ↦ TauCeti.UpperHalfSpace.height x ^ 2 *
            inner ℝ (X x) (TauCeti.UpperHalfSpace.constantField (h3BasisVec 0) x)) •
          TauCeti.UpperHalfSpace.constantField (h3PhiCLM (h3BasisVec 0)) +
        ((fun x ↦ TauCeti.UpperHalfSpace.height x ^ 2 *
            inner ℝ (X x) (TauCeti.UpperHalfSpace.constantField (h3BasisVec 1) x)) •
          TauCeti.UpperHalfSpace.constantField (h3PhiCLM (h3BasisVec 1)) +
        (fun x ↦ TauCeti.UpperHalfSpace.height x ^ 2 *
            inner ℝ (X x) (TauCeti.UpperHalfSpace.constantField (h3BasisVec 2) x)) •
          TauCeti.UpperHalfSpace.constantField (h3PhiCLM (h3BasisVec 2))) := by
      funext x; conv_lhs => rw [h3_tangent_decomp x (X x)]
      simp only [map_add, map_smul, h3Phi_constantField, Pi.add_apply, Pi.smul_apply']
    have hfun_pt (x : H3) := congrFun hfun x
    simp_rw [hfun_pt]
    have hterm (k : Fin 3) := (contMDiff_h3_coord hX k).smul_section
      (TauCeti.UpperHalfSpace.contMDiff_constantField (h3PhiCLM (h3BasisVec k)))
    exact (hterm 0).add_section ((hterm 1).add_section (hterm 2))
  inner_φ_φ x u v := inner_h3Phi x u v

/-- Explicit formula `ξ(x) = height(x) • constantField (0, 1) x` for `upperHalfSpaceKenmotsu`. -/
theorem upperHalfSpaceKenmotsu_ξ_apply (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    upperHalfSpaceKenmotsu.ξ x =
      TauCeti.UpperHalfSpace.height x •
        TauCeti.UpperHalfSpace.constantField (WithLp.toLp 2 (0, 1)) x := by
  simp only [TauCeti.Manifold.AlmostContactMetricStructure.ξ_def, upperHalfSpaceKenmotsu, h3Xi]

private theorem h3_covDerivPhi_const (a b : P3) (x : H3) :
    upperHalfSpaceKenmotsu.covDerivPhi
        (TauCeti.UpperHalfSpace.constantField a) (TauCeti.UpperHalfSpace.constantField b) x =
      (-1 : ℝ) •
        (inner ℝ (upperHalfSpaceKenmotsu.φ x (TauCeti.UpperHalfSpace.constantField a x))
            (TauCeti.UpperHalfSpace.constantField b x) • upperHalfSpaceKenmotsu.ξ x -
          upperHalfSpaceKenmotsu.η x (TauCeti.UpperHalfSpace.constantField b x) •
            upperHalfSpaceKenmotsu.φ x (TauCeti.UpperHalfSpace.constantField a x)) := by
  have hφb : (fun y : H3 ↦ upperHalfSpaceKenmotsu.φ y (TauCeti.UpperHalfSpace.constantField b y)) =
      TauCeti.UpperHalfSpace.constantField (h3PhiCLM b) :=
    funext fun y ↦ h3Phi_constantField b y
  rw [TauCeti.Manifold.AlmostContactMetricStructure.covDerivPhi_def, hφb]
  change leviCivitaConnection IH3 H3 (TauCeti.UpperHalfSpace.constantField (h3PhiCLM b)) x
        (TauCeti.UpperHalfSpace.constantField a x) -
      h3Phi x (leviCivitaConnection IH3 H3 (TauCeti.UpperHalfSpace.constantField b) x
        (TauCeti.UpperHalfSpace.constantField a x)) =
    (-1 : ℝ) • (inner ℝ (h3Phi x (TauCeti.UpperHalfSpace.constantField a x))
        (TauCeti.UpperHalfSpace.constantField b x) • h3Xi x -
      h3Eta x (TauCeti.UpperHalfSpace.constantField b x) •
        h3Phi x (TauCeti.UpperHalfSpace.constantField a x))
  apply (tangentSpaceCastModel IH3 x).injective
  simp only [TauCeti.UpperHalfSpace.constantField_apply, map_sub, map_smul,
    TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply, h3Phi, h3Xi, h3Eta,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.UpperHalfSpace.inner_def]
  rw [inner_h3PhiCLM_left]
  simp only [h3PhiCLM_apply]
  have hzero : WithLp.toLp 2 (EuclideanSpace.single 0 (-(WithLp.toLp 2 (0, 1) : P3).fst.ofLp 1) +
      EuclideanSpace.single 1 ((WithLp.toLp 2 (0, 1) : P3).fst.ofLp 0), 0) = (0 : P3) := by
    apply (WithLp.ext_iff 2).2; refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [hzero, smul_zero, zero_sub]
  have ht := (TauCeti.UpperHalfSpace.height_pos x).ne'
  have hh : (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹ * TauCeti.UpperHalfSpace.height x =
      (TauCeti.UpperHalfSpace.height x)⁻¹ := by field_simp [ht]
  simp only [div_eq_mul_inv, smul_smul, mul_assoc, hh, WithLp.toLp_snd]
  module

/-- Hyperbolic `3`-space `ℍ³` with `upperHalfSpaceKenmotsu` is trans-Sasakian of constant type
`(0, -1)` (a `(-1)`-Kenmotsu manifold). -/
theorem isTransSasakian_upperHalfSpaceKenmotsu :
    upperHalfSpaceKenmotsu.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ -1) := by
  refine ⟨contMDiff_const, contMDiff_const, fun X Y _ hY x ↦ ?_⟩
  let f (k : Fin 3) : H3 → ℝ := fun y ↦ TauCeti.UpperHalfSpace.height y ^ 2 *
    inner ℝ (Y y) (TauCeti.UpperHalfSpace.constantField (h3BasisVec k) y)
  have hf (k : Fin 3) := contMDiff_h3_coord hY k
  have hc (k : Fin 3) :=
    TauCeti.UpperHalfSpace.contMDiff_constantField (E := H2) (h3BasisVec k)
  have hY_eq : Y = f 0 • TauCeti.UpperHalfSpace.constantField (h3BasisVec 0) +
      (f 1 • TauCeti.UpperHalfSpace.constantField (h3BasisVec 1) +
        f 2 • TauCeti.UpperHalfSpace.constantField (h3BasisVec 2)) :=
    funext fun y ↦ h3_tangent_decomp y (Y y)
  let a : P3 := tangentSpaceCastModel IH3 x (X x)
  have hXp : X x = TauCeti.UpperHalfSpace.constantField a x := by
    apply (tangentSpaceCastModel IH3 x).injective
    simp [a, TauCeti.UpperHalfSpace.constantField_apply]
  have hcov_eq : ∀ Z : Π y : H3, TangentSpace IH3 y,
      upperHalfSpaceKenmotsu.covDerivPhi X Z x =
        upperHalfSpaceKenmotsu.covDerivPhi (TauCeti.UpperHalfSpace.constantField a) Z x :=
    fun Z ↦ by simp only [TauCeti.Manifold.AlmostContactMetricStructure.covDerivPhi_def, hXp]
  have hsmul : ∀ (g : H3 → ℝ) (V : Π y : H3, TangentSpace IH3 y), (g • V) x = g x • V x :=
    fun _ _ ↦ rfl
  have hterm (k : Fin 3) := (hf k).smul_section (hc k)
  rw [hcov_eq Y, hY_eq,
    upperHalfSpaceKenmotsu.covDerivPhi_add_right _ (hterm 0) ((hterm 1).add_section (hterm 2)) x,
    upperHalfSpaceKenmotsu.covDerivPhi_add_right _ (hterm 1) (hterm 2) x,
    upperHalfSpaceKenmotsu.covDerivPhi_smul_right _ (hf 0) (hc 0) x,
    upperHalfSpaceKenmotsu.covDerivPhi_smul_right _ (hf 1) (hc 1) x,
    upperHalfSpaceKenmotsu.covDerivPhi_smul_right _ (hf 2) (hc 2) x,
    h3_covDerivPhi_const a (h3BasisVec 0) x, h3_covDerivPhi_const a (h3BasisVec 1) x,
    h3_covDerivPhi_const a (h3BasisVec 2) x]
  simp only [zero_smul, zero_add, hXp, Pi.add_apply, hsmul,
    inner_add_right, inner_smul_right, map_add, map_smul]
  module

/-- The Ricci tensor of hyperbolic `3`-space `ℍ³` is `Ric(u, v) = -2 ⟪u, v⟫`. -/
theorem ricciTensor_upperHalfSpace (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
    (u v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).ricciTensor x u v =
      -2 * inner ℝ u v := by
  rw [TauCeti.UpperHalfSpace.ricciTensor_eq x u v]; simp

/-- The scalar curvature of hyperbolic `3`-space `ℍ³` is identically `-6`. -/
theorem scalarCurvature_upperHalfSpace (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).scalarCurvature x = -6 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace IH3 x)
  rw [(leviCivitaConnection IH3 H3).scalarCurvature_eq_sum x b]
  simp only [ricciTensor_upperHalfSpace, b.inner_eq_one, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, (tangentSpaceCastModel IH3 x).toLinearEquiv.finrank_eq,
    nsmul_eq_mul]
  have hfin : Module.finrank ℝ P3 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (H2 × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    simp
  rw [hfin]; norm_num

/-- Hyperbolic `3`-space `ℍ³` with `upperHalfSpaceKenmotsu` admits the steady $\eta$-Einstein
soliton `(g, ξ, 0, -1)`. -/
theorem isEtaEinsteinSoliton_upperHalfSpaceKenmotsu :
    IsEtaEinsteinSoliton 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      upperHalfSpaceKenmotsu upperHalfSpaceKenmotsu.ξ 0 (-1) where
  contMDiff := upperHalfSpaceKenmotsu.contMDiff_ξ
  soliton_eq x u v := by
    rw [lieDerivMetric_ξ_of_isTransSasakian isTransSasakian_upperHalfSpaceKenmotsu x u v,
      ricciTensor_upperHalfSpace x u v, scalarCurvature_upperHalfSpace x]
    ring

/-- Hyperbolic `3`-space `ℍ³` is Einstein semi-symmetric (`R · E = 0`). -/
theorem isEinsteinSemiSymmetric_upperHalfSpace :
    IsEinsteinSemiSymmetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) := by
  intro x u v p q
  simp only [einsteinTensor_apply, ricciTensor_upperHalfSpace, scalarCurvature_upperHalfSpace]
  ring

/-- Hyperbolic `3`-space `ℍ³` has parallel Ricci tensor (`∇ Ric = 0`). -/
theorem derivRicciTensor_upperHalfSpace_eq_zero
    (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
    (u v w : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).derivRicciTensor x v w u = 0 := by
  have hdim : Module.finrank ℝ P3 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (H2 × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    simp
  rw [derivRicciTensor_eq_of_reeb_soliton isTransSasakian_upperHalfSpaceKenmotsu hdim
    isEtaEinsteinSoliton_upperHalfSpaceKenmotsu x u v w]
  ring

/-- Hyperbolic `3`-space `ℍ³` has Codazzi type Ricci tensor (`Ric = -2 g ≠ 0`, `∇ Ric = 0`). -/
theorem hasCodazziRicciTensor_upperHalfSpace :
    HasCodazziRicciTensor 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) := by
  let x₀ : H3 := TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
  refine ⟨⟨x₀, upperHalfSpaceKenmotsu.ξ x₀, upperHalfSpaceKenmotsu.ξ x₀, ?_⟩, fun x u v w ↦ ?_⟩
  · rw [ricciTensor_upperHalfSpace, upperHalfSpaceKenmotsu.inner_ξ_ξ]
    norm_num
  · rw [derivRicciTensor_upperHalfSpace_eq_zero, derivRicciTensor_upperHalfSpace_eq_zero]

/-- Hyperbolic `3`-space `ℍ³` has cyclic parallel Ricci tensor (`Ric = -2 g ≠ 0`, `∇ Ric = 0`),
realizing Theorem 4.6 (`theorem_4_4`) at `(a, b, λ, μ) = (0, -1, 0, -1)` with `b = -1 ≠ 0`. -/
theorem hasCyclicParallelRicciTensor_upperHalfSpace :
    HasCyclicParallelRicciTensor 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :=
  ⟨hasCodazziRicciTensor_upperHalfSpace.1, fun x u v w ↦ by
    simp [derivRicciTensor_upperHalfSpace_eq_zero]⟩

/-- **Theorem 6.2 counterexample** (`theorem_6_1_counterexample`): `ℍ³` with
`upperHalfSpaceKenmotsu` (`α = 0, β = -1`,
`α² - β² = -1 ≠ 0`) is Einstein semi-symmetric (`R · E = 0`) and admits the steady
$\eta$-Einstein soliton `(g, ξ, 0, -1)`, yet `r = -6 ≠ -2 = 2 * 0 + (-1) + (-1)` and
`¬ IsShrinkingSoliton 0` despite `μ = -1 > -3 = 3 * (-1)`. -/
theorem theorem_6_1_counterexample (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    IsEinsteinSemiSymmetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) ∧
    IsEtaEinsteinSoliton 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      upperHalfSpaceKenmotsu upperHalfSpaceKenmotsu.ξ 0 (-1) ∧
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).scalarCurvature x ≠
      2 * (0 : ℝ) + (-1) + (-1) ∧
    (-1 : ℝ) > 3 * (-1 : ℝ) ∧
    ¬ IsShrinkingSoliton (0 : ℝ) := by
  refine ⟨isEinsteinSemiSymmetric_upperHalfSpace, isEtaEinsteinSoliton_upperHalfSpaceKenmotsu, ?_,
    by norm_num, by rw [isShrinkingSoliton_iff]; norm_num⟩
  rw [scalarCurvature_upperHalfSpace x]; norm_num

/-- Hyperbolic `3`-space `ℍ³` satisfies `(S(ξ, X) · R)(Y, Z) W = 0` identically for all tangent
vectors `X, Y, Z, W`, where `A(U) = Ric(X, U) ξ - Ric(ξ, U) X`. -/
theorem ricciWedgeDerivationCurvature_upperHalfSpaceKenmotsu
    (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
    (X Y Z W : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x) :
    let cov := leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
    let A : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x →
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x := fun U ↦
      cov.ricciTensor x X U • upperHalfSpaceKenmotsu.ξ x -
        cov.ricciTensor x (upperHalfSpaceKenmotsu.ξ x) U • X
    A (cov.curvatureTensor x Y Z W) -
      cov.curvatureTensor x (A Y) Z W -
      cov.curvatureTensor x Y (A Z) W -
      cov.curvatureTensor x Y Z (A W) = 0 := by
  dsimp only
  simp only [TauCeti.UpperHalfSpace.curvatureTensor_eq, ricciTensor_upperHalfSpace,
    inner_sub_left, inner_sub_right, inner_smul_right, real_inner_comm]
  module

/-- **Theorem 8.1 counterexample**: `ℍ³` with `upperHalfSpaceKenmotsu` (`α = 0, β = -1`) admits the
$\eta$-Einstein soliton `(g, ξ, 0, -1)` and satisfies `S(ξ, X) · R = 0`, yet its scalar curvature is
`r = -6 ≠ -8 = 6 * 0 + 8 * (-1)`. -/
theorem theorem_8_1_counterexample (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    IsEtaEinsteinSoliton 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      upperHalfSpaceKenmotsu upperHalfSpaceKenmotsu.ξ 0 (-1) ∧
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).scalarCurvature x = -6 ∧
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).scalarCurvature x ≠
      6 * (0 : ℝ) + 8 * (-1) := by
  refine ⟨isEtaEinsteinSoliton_upperHalfSpaceKenmotsu, scalarCurvature_upperHalfSpace x, ?_⟩
  rw [scalarCurvature_upperHalfSpace x]; norm_num

/-- Positive intended-domain witness for `theorem_5_1` on `ℍ³`
(`a = 0, b = -1, a² ≠ b², R(ξ, u) · S = 0`). -/
theorem upperHalfSpaceKenmotsu_theorem_5_1_witness :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).IsEinstein ∧
    ∀ x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)),
      (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).scalarCurvature x =
        6 * (0 : ℝ) + 6 * (-1) := by
  have hdim : Module.finrank ℝ P3 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (H2 × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    simp
  have hRS : ∀ (x : H3) (u p q : TangentSpace IH3 x),
      (leviCivitaConnection IH3 H3).ricciTensor x
          ((leviCivitaConnection IH3 H3).curvatureTensor x (upperHalfSpaceKenmotsu.ξ x) u p) q +
        (leviCivitaConnection IH3 H3).ricciTensor x p
          ((leviCivitaConnection IH3 H3).curvatureTensor x
            (upperHalfSpaceKenmotsu.ξ x) u q) = 0 := by
    intro x u p q
    simp only [ricciTensor_upperHalfSpace, TauCeti.UpperHalfSpace.curvatureTensor_eq,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm]
    ring
  exact theorem_5_1 isTransSasakian_upperHalfSpaceKenmotsu hdim
    isEtaEinsteinSoliton_upperHalfSpaceKenmotsu hRS (by norm_num)

end HyperbolicCounterexample

/-! ### 4. Example 3.1 & Theorem 9.1 Counterexample on Rescaled `ℍ³` (`c = 1/4`, type `(0, -2)`) -/

section RescaledHyperbolicExample31

/-- Hyperbolic `3`-space `ℍ³` equipped with the constantly rescaled metric `(1 / 4) g_{ℍ³}`,
isometric to Example 3.1's `ds² = e^{-4w}(du² + dv²) + dw²` via `t = e^{2w}`. -/
@[nolint defsWithUnderscore]
def RescaledUpperHalfSpace : Type := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))

@[nolint defsWithUnderscore]
instance : TopologicalSpace RescaledUpperHalfSpace :=
  inferInstanceAs (TopologicalSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))))
@[nolint defsWithUnderscore]
instance : ChartedSpace (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) RescaledUpperHalfSpace :=
  inferInstanceAs
    (ChartedSpace (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))))
instance : T2Space RescaledUpperHalfSpace :=
  inferInstanceAs (T2Space (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))))
instance : IsManifold 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞ RescaledUpperHalfSpace :=
  inferInstanceAs
    (IsManifold 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))))

private def toH3 (x : RescaledUpperHalfSpace) : H3 := x
private def tangentToH3 {x : RescaledUpperHalfSpace} (v : TangentSpace IH3 x) :
    TangentSpace IH3 (toH3 x) := v
private def tangentFromH3 {x : RescaledUpperHalfSpace} (v : TangentSpace IH3 (toH3 x)) :
    TangentSpace IH3 x := v

private def rescaledH3MetricOnH3 :
    Bundle.ContMDiffRiemannianMetric IH3 ∞ P3 (fun x : H3 ↦ TangentSpace IH3 x) :=
  ((TauCeti.UpperHalfSpace.riemannianMetric (E := H2)).ofLE le_top).rescale
    (fun _ ↦ (1 / 4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)

/-- The constantly rescaled smooth Riemannian metric `(1 / 4) g_{ℍ³}` on
`RescaledUpperHalfSpace`. -/
@[nolint defsWithUnderscore] def rescaledH3Metric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
      (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (fun x : RescaledUpperHalfSpace ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x) :=
  rescaledH3MetricOnH3

/-- The constantly rescaled metric `(1 / 4) g_{ℍ³}` on `RescaledUpperHalfSpace`. -/
@[nolint defsWithUnderscore] instance instRiemannianBundleRescaledUpperHalfSpace :
    RiemannianBundle
      (fun x : RescaledUpperHalfSpace ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x) :=
  ⟨rescaledH3Metric.toRiemannianMetric⟩

/-- Smoothness of the constantly rescaled metric `(1 / 4) g_{ℍ³}`. -/
instance instIsContMDiffRiemannianBundleRescaledUpperHalfSpace :
    IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
      (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (fun x : RescaledUpperHalfSpace ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x) :=
  Bundle.instIsContMDiffRiemannianBundle rescaledH3Metric

private theorem inner_rescaledUpperHalfSpace (x : RescaledUpperHalfSpace)
    (u v : TangentSpace IH3 x) :
    inner ℝ u v = (1 / 4 : ℝ) *
      inner ℝ (tangentSpaceCastModel IH3 (toH3 x) (tangentToH3 u))
        (tangentSpaceCastModel IH3 (toH3 x) (tangentToH3 v)) /
        TauCeti.UpperHalfSpace.height (toH3 x) ^ 2 := by
  change rescaledH3MetricOnH3.inner (toH3 x) (tangentToH3 u) (tangentToH3 v) = _
  rw [rescaledH3MetricOnH3, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.UpperHalfSpace.riemannianMetric_inner]
  ring

private theorem inner_rescaledUpperHalfSpace_h3 (x : RescaledUpperHalfSpace)
    (u v : TangentSpace IH3 (toH3 x)) :
    inner ℝ (tangentFromH3 u) (tangentFromH3 v) = (1 / 4 : ℝ) *
      inner ℝ (tangentSpaceCastModel IH3 (toH3 x) u) (tangentSpaceCastModel IH3 (toH3 x) v) /
        TauCeti.UpperHalfSpace.height (toH3 x) ^ 2 :=
  inner_rescaledUpperHalfSpace x (tangentFromH3 u) (tangentFromH3 v)

private theorem riemannianBundle_eq_of_inner {B : Type*} {E : B → Type*}
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    (r₁ r₂ : RiemannianBundle E) (h : ∀ x v w, r₁.g.inner x v w = r₂.g.inner x v w) :
    r₁ = r₂ := by
  obtain ⟨⟨g₁, _, _, _, _⟩⟩ := r₁
  obtain ⟨⟨g₂, _, _, _, _⟩⟩ := r₂
  have hg : g₁ = g₂ := by ext x v w; exact h x v w
  subst hg; rfl

private theorem leviCivitaConnection_rescaledUpperHalfSpace_apply
    {Y : Π x : RescaledUpperHalfSpace, TangentSpace IH3 x}
    (hY : ContMDiff IH3 IH3.tangent ∞ (T% Y)) (x : RescaledUpperHalfSpace) :
    leviCivitaConnection IH3 RescaledUpperHalfSpace Y x =
      leviCivitaConnection IH3 H3 (Y : Π y : H3, TangentSpace IH3 y) (toH3 x) := by
  let Y' : Π y : H3, TangentSpace IH3 y := Y
  have hY' : ContMDiff IH3 IH3.tangent ∞ (T% Y') := hY
  have h := (TauCeti.UpperHalfSpace.riemannianMetric
    (E := H2)).leviCivitaConnection_rescale_const_apply
    (by decide : (1 : WithTop ℕ∞) ≤ ω) (by norm_num : (0 : ℝ) < 1 / 4) (Y := Y') (x := toH3 x)
    (hY'.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0))
  have h_h3 :
      (let _ : RiemannianBundle (fun y : H3 ↦ TangentSpace IH3 y) :=
          ⟨rescaledH3MetricOnH3.toRiemannianMetric⟩;
        leviCivitaConnection IH3 H3 Y' (toH3 x)) =
      leviCivitaConnection IH3 H3 Y' (toH3 x) := by
    convert h using 3
    apply riemannianBundle_eq_of_inner
    intro y a b
    change rescaledH3MetricOnH3.inner y a b =
      ((TauCeti.UpperHalfSpace.riemannianMetric (E := H2)).rescale
        (fun _ ↦ (1 / 4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)).inner y a b
    rw [rescaledH3MetricOnH3, Bundle.ContMDiffRiemannianMetric.rescale_inner,
      Bundle.ContMDiffRiemannianMetric.rescale_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  exact h_h3

private theorem inner_h3BasisVec (i j : Fin 3) :
    inner ℝ (h3BasisVec i) (h3BasisVec j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> (rw [inner_p3_eq]; simp [h3BasisVec, EuclideanSpace.single])

/-- Orthonormal frame `{e₁, e₂, e₃}` on `(ℍ³, (1 / 4) g)` corresponding to Example 3.1's frame
`e₁ = e^{2w} ∂_u`, `e₂ = e^{2w} ∂_v`, `e₃ = ∂_w` under `t = e^{2w}`. -/
@[nolint defsWithUnderscore] def example31Frame (i : Fin 3) (x : RescaledUpperHalfSpace) :
    TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x :=
  tangentFromH3 ((2 * TauCeti.UpperHalfSpace.height (toH3 x)) •
    TauCeti.UpperHalfSpace.constantField (h3BasisVec i) (toH3 x))

/-- The frame `example31Frame` is orthonormal at every point of `RescaledUpperHalfSpace`. -/
theorem orthonormal_example31Frame (x : RescaledUpperHalfSpace) :
    Orthonormal ℝ (fun i : Fin 3 ↦ example31Frame i x) := by
  have ht := (TauCeti.UpperHalfSpace.height_pos (toH3 x)).ne'
  have hcast (k : Fin 3) : (tangentSpaceCastModel IH3 (toH3 x))
      ((tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (H2 × ℝ)) (toH3 x)).symm (h3BasisVec k)) =
      h3BasisVec k :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  rw [orthonormal_iff_ite]; intro i j
  simp only [example31Frame, inner_rescaledUpperHalfSpace_h3,
    TauCeti.UpperHalfSpace.constantField_apply, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [hcast i, hcast j, inner_h3BasisVec]
  split_ifs <;> (field_simp [ht]; norm_num)

/-- The `(-2)`-Kenmotsu (`α = 0, β = -2`) almost contact metric structure on `(ℍ³, (1 / 4) g)`
modeling Example 3.1 of `arXiv:2104.04791`. -/
@[nolint defsWithUnderscore] def example31Structure :
    TauCeti.Manifold.AlmostContactMetricStructure
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) RescaledUpperHalfSpace where
  toAlmostContact x :=
    { φ :=
        { toFun := fun v ↦ tangentFromH3 (h3Phi (toH3 x) (tangentToH3 v))
          map_add' := fun u v ↦ by
            change tangentFromH3 (h3Phi (toH3 x) (tangentToH3 u + tangentToH3 v)) = _
            rw [map_add]; rfl
          map_smul' := fun c v ↦ by
            change tangentFromH3 (h3Phi (toH3 x) (c • tangentToH3 v)) = _
            rw [map_smul]; rfl }
      ξ := example31Frame 2 x
      η :=
        { toFun := fun v ↦ (1 / 2 : ℝ) * h3Eta (toH3 x) (tangentToH3 v)
          map_add' := fun u v ↦ by
            change (1 / 2 : ℝ) * h3Eta (toH3 x) (tangentToH3 u + tangentToH3 v) = _
            rw [map_add, mul_add]
          map_smul' := fun c v ↦ by
            change (1 / 2 : ℝ) * h3Eta (toH3 x) (c • tangentToH3 v) = _
            rw [map_smul, smul_eq_mul]; dsimp; ring }
      η_ξ := by
        simp [example31Frame, tangentToH3, tangentFromH3, h3Eta, h3BasisVec]
        field_simp [(TauCeti.UpperHalfSpace.height_pos (toH3 x)).ne']
      φ_apply_φ v := by
        change tangentFromH3 (h3Phi (toH3 x) (tangentToH3
          (tangentFromH3 (h3Phi (toH3 x) (tangentToH3 v))))) = _
        apply (tangentSpaceCastModel IH3 (toH3 x)).injective
        simp only [tangentToH3, tangentFromH3, h3Phi, h3Eta, example31Frame, h3BasisVec,
          LinearMap.coe_mk, AddHom.coe_mk, TauCeti.UpperHalfSpace.constantField_apply]
        have hcast0 : (tangentSpaceCastModel IH3 (toH3 x)).symm
            ((tangentSpaceCastModel IH3 (toH3 x)) v) = v :=
          ContinuousLinearEquiv.symm_apply_apply _ _
        have hcast1 : (tangentSpaceCastModel IH3 (toH3 x))
            ((tangentSpaceCastModel IH3 (toH3 x)).symm
              (h3PhiCLM ((tangentSpaceCastModel IH3 (toH3 x)) v))) =
            h3PhiCLM ((tangentSpaceCastModel IH3 (toH3 x)) v) :=
          ContinuousLinearEquiv.apply_symm_apply _ _
        rw [hcast1, h3PhiCLM_sq, map_add, map_neg, map_smul, hcast0]
        congr 1; congr 1
        change WithLp.snd ((tangentSpaceCastModel IH3 (toH3 x)) v) •
            (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (H2 × ℝ)) (toH3 x)).symm (WithLp.toLp 2 (0, 1)) =
          (1 / 2 * (WithLp.snd ((tangentSpaceCastModel IH3 (toH3 x)) v) /
              TauCeti.UpperHalfSpace.height (toH3 x))) •
            (2 * TauCeti.UpperHalfSpace.height (toH3 x)) •
              (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (H2 × ℝ)) (toH3 x)).symm (WithLp.toLp 2 (0, 1))
        rw [smul_smul]
        congr 1
        field_simp [(TauCeti.UpperHalfSpace.height_pos (toH3 x)).ne'] }
  contMDiff_ξ :=
    (contMDiff_const.mul contMDiff_height_h3).smul_section
      (TauCeti.UpperHalfSpace.contMDiff_constantField (E := H2) (h3BasisVec 2))
  contMDiff_φ_apply X hX := upperHalfSpaceKenmotsu.contMDiff_φ_apply hX
  inner_φ_φ x u v := by
    have hl : inner ℝ (tangentFromH3 (h3Phi (toH3 x) (tangentToH3 u)))
        (tangentFromH3 (h3Phi (toH3 x) (tangentToH3 v))) =
        (1 / 4 : ℝ) *
          inner ℝ (h3Phi (toH3 x) (tangentToH3 u)) (h3Phi (toH3 x) (tangentToH3 v)) := by
      rw [inner_rescaledUpperHalfSpace_h3, TauCeti.UpperHalfSpace.inner_def]
      ring
    have hr : inner ℝ u v = (1 / 4 : ℝ) * inner ℝ (tangentToH3 u) (tangentToH3 v) := by
      rw [inner_rescaledUpperHalfSpace, TauCeti.UpperHalfSpace.inner_def]
      ring
    change inner ℝ (tangentFromH3 (h3Phi (toH3 x) (tangentToH3 u)))
      (tangentFromH3 (h3Phi (toH3 x) (tangentToH3 v))) =
      inner ℝ u v - ((1 / 2 : ℝ) * h3Eta (toH3 x) (tangentToH3 u)) *
        ((1 / 2 : ℝ) * h3Eta (toH3 x) (tangentToH3 v))
    rw [hl, hr, inner_h3Phi]
    ring

/-- `example31Structure` on `(ℍ³, (1 / 4) g)` is trans-Sasakian of constant type `(0, -2)`. -/
theorem isTransSasakian_example31Structure :
    example31Structure.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ -2) := by
  refine ⟨contMDiff_const, contMDiff_const, fun X Y hX hY x ↦ ?_⟩
  let X' : Π y : H3, TangentSpace IH3 y := X
  let Y' : Π y : H3, TangentSpace IH3 y := Y
  have hX' : ContMDiff IH3 IH3.tangent ∞ (T% X') := hX
  have hY' : ContMDiff IH3 IH3.tangent ∞ (T% Y') := hY
  have hφY : ContMDiff IH3 IH3.tangent ∞ (T% fun y ↦ example31Structure.φ y (Y y)) :=
    example31Structure.contMDiff_φ_apply hY
  have hcov1 : tangentToH3 (leviCivitaConnection IH3 RescaledUpperHalfSpace
      (fun y ↦ example31Structure.φ y (Y y)) x (X x)) =
      leviCivitaConnection IH3 H3 (fun y ↦ upperHalfSpaceKenmotsu.φ y (Y' y))
        (toH3 x) (X' (toH3 x)) :=
    DFunLike.congr_fun (leviCivitaConnection_rescaledUpperHalfSpace_apply hφY x) (X x)
  have hcov2 : tangentToH3 (example31Structure.φ x
      (leviCivitaConnection IH3 RescaledUpperHalfSpace Y x (X x))) =
      upperHalfSpaceKenmotsu.φ (toH3 x)
        (leviCivitaConnection IH3 H3 Y' (toH3 x) (X' (toH3 x))) :=
    congrArg (h3Phi (toH3 x))
      (DFunLike.congr_fun (leviCivitaConnection_rescaledUpperHalfSpace_apply hY x) (X x))
  have hcov_eq : tangentToH3 (example31Structure.covDerivPhi X Y x) =
      upperHalfSpaceKenmotsu.covDerivPhi X' Y' (toH3 x) := by
    change tangentToH3 (leviCivitaConnection IH3 RescaledUpperHalfSpace
        (fun y ↦ example31Structure.φ y (Y y)) x (X x)) -
      tangentToH3 (example31Structure.φ x
        (leviCivitaConnection IH3 RescaledUpperHalfSpace Y x (X x))) =
      leviCivitaConnection IH3 H3 (fun y ↦ upperHalfSpaceKenmotsu.φ y (Y' y))
        (toH3 x) (X' (toH3 x)) -
      upperHalfSpaceKenmotsu.φ (toH3 x)
        (leviCivitaConnection IH3 H3 Y' (toH3 x) (X' (toH3 x)))
    rw [hcov1, hcov2]
  have h1 : tangentToH3 (inner ℝ (example31Structure.φ x (X x)) (Y x) • example31Structure.ξ x) =
      (1 / 2 : ℝ) •
        (inner ℝ (upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x))) (Y' (toH3 x)) •
          upperHalfSpaceKenmotsu.ξ (toH3 x)) := by
    have hin : inner ℝ (example31Structure.φ x (X x)) (Y x) =
        (1 / 4 : ℝ) * inner ℝ (upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x))) (Y' (toH3 x)) := by
      rw [inner_rescaledUpperHalfSpace, TauCeti.UpperHalfSpace.inner_def]
      change (1 / 4 : ℝ) *
        ⟪(tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) (toH3 x))
            ((upperHalfSpaceKenmotsu.φ (toH3 x)) (X' (toH3 x))),
          (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) (toH3 x))
            (Y' (toH3 x))⟫_ℝ /
        TauCeti.UpperHalfSpace.height (toH3 x) ^ 2 = _
      ring
    rw [hin]
    change ((1 / 4 : ℝ) * inner ℝ (upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x))) (Y' (toH3 x))) •
        ((2 * TauCeti.UpperHalfSpace.height (toH3 x)) •
          TauCeti.UpperHalfSpace.constantField (h3BasisVec 2) (toH3 x)) =
      (1 / 2 : ℝ) •
        (inner ℝ (upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x))) (Y' (toH3 x)) •
          (TauCeti.UpperHalfSpace.height (toH3 x) •
            TauCeti.UpperHalfSpace.constantField (h3BasisVec 2) (toH3 x)))
    module
  have h2 : tangentToH3 (example31Structure.η x (Y x) • example31Structure.φ x (X x)) =
      (1 / 2 : ℝ) •
        (upperHalfSpaceKenmotsu.η (toH3 x) (Y' (toH3 x)) •
          upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x))) := by
    change ((1 / 2 : ℝ) * upperHalfSpaceKenmotsu.η (toH3 x) (Y' (toH3 x))) •
        upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x)) =
      (1 / 2 : ℝ) •
        (upperHalfSpaceKenmotsu.η (toH3 x) (Y' (toH3 x)) •
          upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x)))
    module
  have hrhs : tangentToH3 ((-2 : ℝ) •
      (inner ℝ (example31Structure.φ x (X x)) (Y x) • example31Structure.ξ x -
        example31Structure.η x (Y x) • example31Structure.φ x (X x))) =
      (-1 : ℝ) •
        (inner ℝ (upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x))) (Y' (toH3 x)) •
          upperHalfSpaceKenmotsu.ξ (toH3 x) -
        upperHalfSpaceKenmotsu.η (toH3 x) (Y' (toH3 x)) •
          upperHalfSpaceKenmotsu.φ (toH3 x) (X' (toH3 x))) := by
    change (-2 : ℝ) •
        (tangentToH3 (inner ℝ (example31Structure.φ x (X x)) (Y x) • example31Structure.ξ x) -
          tangentToH3 (example31Structure.η x (Y x) • example31Structure.φ x (X x))) = _
    rw [h1, h2]
    module
  have hTS := isTransSasakian_upperHalfSpaceKenmotsu.covDerivPhi_eq hX' hY' (toH3 x)
  simp only [zero_smul, zero_add] at hTS
  simp only [zero_smul, zero_add]
  exact hcov_eq.trans (hTS.trans hrhs.symm)

private theorem rescaledUpperHalfSpace_ricci_eq (x : RescaledUpperHalfSpace)
    (u v : TangentSpace IH3 x) :
    (leviCivitaConnection IH3 RescaledUpperHalfSpace).ricciTensor x u v =
      (leviCivitaConnection IH3 H3).ricciTensor (toH3 x) (tangentToH3 u) (tangentToH3 v) := by
  let g0 := (TauCeti.UpperHalfSpace.riemannianMetric (E := H2)).ofLE (m := ∞) le_top
  have h := g0.ricciTensor_leviCivitaConnection_rescale_const
    (by norm_num : (0 : ℝ) < 1 / 4) (toH3 x)
  have h' := DFunLike.congr_fun (DFunLike.congr_fun h (tangentToH3 u)) (tangentToH3 v)
  have h_h3 :
      (let _ : RiemannianBundle (fun y : H3 ↦ TangentSpace IH3 y) :=
          ⟨rescaledH3MetricOnH3.toRiemannianMetric⟩;
        (leviCivitaConnection IH3 H3).ricciTensor (toH3 x) (tangentToH3 u) (tangentToH3 v)) =
      (leviCivitaConnection IH3 H3).ricciTensor (toH3 x) (tangentToH3 u) (tangentToH3 v) := by
    convert h' using 5
    · apply riemannianBundle_eq_of_inner; intro y a b; rfl
    · apply riemannianBundle_eq_of_inner; intro y a b
      change (TauCeti.UpperHalfSpace.riemannianMetric (E := H2)).inner y a b =
        ((TauCeti.UpperHalfSpace.riemannianMetric (E := H2)).ofLE (m := ∞) le_top).inner y a b
      rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  exact h_h3

/-- `example31Structure` on `(ℍ³, (1 / 4) g)` admits the shrinking $\eta$-Einstein soliton
`(g, ξ, -2, -2)`. -/
theorem isEtaEinsteinSoliton_example31Structure :
    IsEtaEinsteinSoliton 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      example31Structure example31Structure.ξ (-2) (-2) where
  contMDiff := example31Structure.contMDiff_ξ
  soliton_eq x u v := by
    have hric (a b : TangentSpace IH3 x) :
        (leviCivitaConnection IH3 RescaledUpperHalfSpace).ricciTensor x a b =
          -8 * inner ℝ a b := by
      rw [rescaledUpperHalfSpace_ricci_eq x a b,
        ricciTensor_upperHalfSpace (toH3 x) (tangentToH3 a) (tangentToH3 b),
        inner_rescaledUpperHalfSpace, TauCeti.UpperHalfSpace.inner_def]
      ring
    have hscal : (leviCivitaConnection IH3 RescaledUpperHalfSpace).scalarCurvature x = -24 := by
      let b := stdOrthonormalBasis ℝ (TangentSpace IH3 x)
      rw [CovariantDerivative.scalarCurvature_eq_sum _ x b]
      have hterm (i) : (leviCivitaConnection IH3 RescaledUpperHalfSpace).ricciTensor x
          (b i) (b i) = -8 := by
        rw [hric (b i) (b i), real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdim : Module.finrank ℝ (TangentSpace IH3 x) = 3 := by
        change Module.finrank ℝ P3 = 3
        rw [(WithLp.linearEquiv 2 ℝ (H2 × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
        simp
      rw [hdim]; norm_num
    rw [lieDerivMetric_ξ_of_isTransSasakian isTransSasakian_example31Structure x u v,
      hric u v, hscal]
    ring

/-- **Example 3.1 errata correction**: on `(ℍ³, (1 / 4) g)` (`ds² = e^{-4w}(du² + dv²) + dw²`),
`Ric(e₁, e₁) = -8 ≠ 0`, `Ric(e₂, e₂) = -8 ≠ 0`, `Ric(e₃, e₃) = -8`, `r = -24 ≠ -8`, and
`μ = -2 ≠ 6`. -/
theorem example31_curvature_and_errata (x : RescaledUpperHalfSpace) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        RescaledUpperHalfSpace).ricciTensor x (example31Frame 0 x) (example31Frame 0 x) = -8 ∧
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        RescaledUpperHalfSpace).ricciTensor x (example31Frame 1 x) (example31Frame 1 x) = -8 ∧
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        RescaledUpperHalfSpace).ricciTensor x (example31Frame 2 x) (example31Frame 2 x) = -8 ∧
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        RescaledUpperHalfSpace).scalarCurvature x = -24 ∧
    (-2 : ℝ) ≠ 6 := by
  have hdim : Module.finrank ℝ P3 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (H2 × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    simp
  have hric (u v : TangentSpace IH3 x) :
      (leviCivitaConnection IH3 RescaledUpperHalfSpace).ricciTensor x u v = -8 * inner ℝ u v := by
    have hsol := isEtaEinsteinSoliton_example31Structure.soliton_eq x u v
    rw [lieDerivMetric_ξ_of_isTransSasakian isTransSasakian_example31Structure x u v,
      scalarCurvature_eq_six_mul_of_reeb_soliton isTransSasakian_example31Structure hdim
        isEtaEinsteinSoliton_example31Structure x] at hsol
    linarith
  have horth := orthonormal_example31Frame x
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · rw [hric, real_inner_self_eq_norm_sq, horth.1 0]; norm_num
  · rw [hric, real_inner_self_eq_norm_sq, horth.1 1]; norm_num
  · rw [hric, real_inner_self_eq_norm_sq, horth.1 2]; norm_num
  · rw [scalarCurvature_eq_six_mul_of_reeb_soliton isTransSasakian_example31Structure hdim
      isEtaEinsteinSoliton_example31Structure x]; norm_num

/-- On `(ℍ³, (1 / 4) g)` with `example31Structure`, the printed parameters `(λ, μ) = (-2, 6)`
in Example 3.1 (`main.tex:318`) do not satisfy the $\eta$-Einstein soliton equation. -/
theorem not_isEtaEinsteinSoliton_example31Structure_printed :
    ¬ IsEtaEinsteinSoliton 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      example31Structure example31Structure.ξ (-2) 6 := by
  intro hsol
  have hdim : Module.finrank ℝ P3 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (H2 × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    simp
  have x₀ : RescaledUpperHalfSpace :=
    TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
  have h6 := scalarCurvature_eq_six_mul_of_reeb_soliton isTransSasakian_example31Structure hdim
    hsol x₀
  have hex := (example31_curvature_and_errata x₀).2.2.2.1
  linarith

/-- On `(ℍ³, (1 / 4) g)` with `example31Structure` (`α = 0, β = -2`), the Reeb vector field `ξ`
is torse-forming (`∇_u ξ = -2 u + 2 η(u) ξ`) with potential `f = -2` and `1`-form `γ = 2 η`. -/
theorem isTorseFormingField_example31Structure :
    IsTorseFormingField 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      example31Structure.ξ (fun _ ↦ -2)
      (fun x ↦ (2 : ℝ) • (example31Structure.η x).toContinuousLinearMap) where
  toManifold := (Manifold.isTorseFormingField_iff _ _ _ _).mpr fun x u ↦ by
    rw [isTransSasakian_example31Structure.covDeriv_ξ x u]
    simp only [neg_zero, zero_smul, zero_add, smul_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
    module
  contMDiff_V := example31Structure.contMDiff_ξ
  contMDiff_f := contMDiff_const
  contMDiff_gamma_apply _ hX := contMDiff_const.mul (example31Structure.contMDiff_η_apply hX)

/-- **Theorem 9.1 counterexample**: on `(ℍ³, (1 / 4) g)` with `example31Structure`, the Reeb field
`ξ` is torse-forming (`IsTorseFormingField`, `∇_X ξ = -2 X + 2 η(X) ξ`) with
`f = -2 > -4 = α² - β²`, yet the soliton `(g, ξ, -2, -2)` is shrinking
(`¬ IsExpandingSoliton (-2)`). -/
theorem torseForming_and_theorem_9_1_counterexample :
    IsTorseFormingField 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      example31Structure.ξ (fun _ ↦ -2)
      (fun x ↦ (2 : ℝ) • (example31Structure.η x).toContinuousLinearMap) ∧
    (-2 : ℝ) > (0 : ℝ) ^ 2 - (-2 : ℝ) ^ 2 ∧
    IsEtaEinsteinSoliton 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      example31Structure example31Structure.ξ (-2) (-2) ∧
    ¬ IsExpandingSoliton (-2) := by
  refine ⟨isTorseFormingField_example31Structure, by norm_num,
    isEtaEinsteinSoliton_example31Structure, ?_⟩
  rw [isExpandingSoliton_iff]; norm_num

end RescaledHyperbolicExample31

/-! ### 5. Theorem 7.1 Scalar Curvature Errata Counterexample on Rescaled `Nil` (`c = 1/4`) -/

section RescaledNilTheorem71Counterexample

/-- Thurston's `3`-dimensional `Nil` manifold equipped with the constantly rescaled metric
`(1 / 4) g_{Nil}`, turning the `(1/2)`-Sasakian structure into a `1`-Sasakian manifold
(`a = 1, b = 0`) with `B(ξ, X) · S = 0`, `λ = 1`, `μ = -4`, and `r = -2 ≠ -6`. -/
@[nolint defsWithUnderscore] def RescaledNil : Type := TauCeti.Nil

@[nolint defsWithUnderscore] instance : TopologicalSpace RescaledNil :=
  inferInstanceAs (TopologicalSpace TauCeti.Nil)
@[nolint defsWithUnderscore] instance : ChartedSpace (ℝ × ℝ × ℝ) RescaledNil :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ) TauCeti.Nil)
instance : T2Space RescaledNil :=
  inferInstanceAs (T2Space TauCeti.Nil)
instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ RescaledNil :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil)

private def toNil (p : RescaledNil) : TauCeti.Nil := p
private def nilTangentTo {p : RescaledNil} (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toNil p) := v
private def nilTangentFrom {p : RescaledNil} (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toNil p)) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := v

private def rescaledNilMetricOnNil :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  (TauCeti.Nil.riemannianMetric.ofLE le_top).rescale
    (fun _ ↦ (1 / 4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)

/-- The constantly rescaled smooth Riemannian metric `(1 / 4) g_{Nil}` on `RescaledNil`. -/
@[nolint defsWithUnderscore] def rescaledNilMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : RescaledNil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  rescaledNilMetricOnNil

/-- The constantly rescaled metric `(1 / 4) g_{Nil}` on `RescaledNil`. -/
@[nolint defsWithUnderscore] instance instRiemannianBundleRescaledNil :
    RiemannianBundle (fun p : RescaledNil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  ⟨rescaledNilMetric.toRiemannianMetric⟩

/-- Smoothness of the constantly rescaled metric `(1 / 4) g_{Nil}`. -/
instance instIsContMDiffRiemannianBundleRescaledNil :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : RescaledNil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContMDiffRiemannianBundle rescaledNilMetric

private theorem inner_rescaledNil (p : RescaledNil)
    (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    inner ℝ u v = (1 / 4 : ℝ) * inner ℝ (nilTangentTo u) (nilTangentTo v) := by
  change rescaledNilMetricOnNil.inner (toNil p) (nilTangentTo u) (nilTangentTo v) = _
  rw [rescaledNilMetricOnNil, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

private theorem leviCivitaConnection_rescaledNil_apply
    {Y : Π p : RescaledNil, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p}
    (hY : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% Y)) (p : RescaledNil) :
    leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil Y p =
      leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil
        (Y : Π q : TauCeti.Nil, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) (toNil p) := by
  let Y' : Π q : TauCeti.Nil, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := Y
  have hY' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% Y') := hY
  have h := TauCeti.Nil.riemannianMetric.leviCivitaConnection_rescale_const_apply
    (by decide : (1 : WithTop ℕ∞) ≤ ω) (by norm_num : (0 : ℝ) < 1 / 4) (Y := Y') (x := toNil p)
    (hY'.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0))
  have h_nil :
      (let _ : RiemannianBundle (fun q : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :=
          ⟨rescaledNilMetricOnNil.toRiemannianMetric⟩;
        leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil Y' (toNil p)) =
      leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil Y' (toNil p) := by
    convert h using 3
    apply riemannianBundle_eq_of_inner
    intro q a b
    change rescaledNilMetricOnNil.inner q a b =
      (TauCeti.Nil.riemannianMetric.rescale
        (fun _ ↦ (1 / 4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)).inner q a b
    rw [rescaledNilMetricOnNil, Bundle.ContMDiffRiemannianMetric.rescale_inner,
      Bundle.ContMDiffRiemannianMetric.rescale_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  exact h_nil

/-- The `1`-Sasakian (`α = 1, β = 0`) almost contact metric structure on `(Nil, (1 / 4) g_{Nil})`
obtained by rescaling `TauCeti.Manifold.nilSasakianStructure`. -/
@[nolint defsWithUnderscore] def rescaledNilStructure :
    TauCeti.Manifold.AlmostContactMetricStructure 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil where
  toAlmostContact p :=
    { φ :=
        { toFun := fun v ↦
            nilTangentFrom (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (nilTangentTo v))
          map_add' := fun u v ↦ by
            change nilTangentFrom
              (TauCeti.Manifold.nilSasakianStructure.φ (toNil p)
                (nilTangentTo u + nilTangentTo v)) = _
            rw [map_add]; rfl
          map_smul' := fun c v ↦ by
            change nilTangentFrom
              (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (c • nilTangentTo v)) = _
            rw [map_smul]; rfl }
      ξ := nilTangentFrom ((2 : ℝ) • TauCeti.Manifold.nilSasakianStructure.ξ (toNil p))
      η :=
        { toFun := fun v ↦
            (1 / 2 : ℝ) * TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v)
          map_add' := fun u v ↦ by
            change (1 / 2 : ℝ) *
              TauCeti.Manifold.nilSasakianStructure.η (toNil p)
                (nilTangentTo u + nilTangentTo v) = _
            rw [map_add, mul_add]
          map_smul' := fun c v ↦ by
            change (1 / 2 : ℝ) *
              TauCeti.Manifold.nilSasakianStructure.η (toNil p) (c • nilTangentTo v) = _
            rw [map_smul, smul_eq_mul]; dsimp; ring }
      η_ξ := by
        change (1 / 2 : ℝ) *
          TauCeti.Manifold.nilSasakianStructure.η (toNil p)
            ((2 : ℝ) • TauCeti.Manifold.nilSasakianStructure.ξ (toNil p)) = 1
        rw [map_smul, TauCeti.Manifold.nilSasakianStructure.η_ξ, smul_eq_mul]
        norm_num
      φ_apply_φ v := by
        change nilTangentFrom (TauCeti.Manifold.nilSasakianStructure.φ (toNil p)
          (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (nilTangentTo v))) = _
        rw [TauCeti.Manifold.nilSasakianStructure.φ_apply_φ]
        change nilTangentFrom (-nilTangentTo v +
            TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v) •
              TauCeti.Manifold.nilSasakianStructure.ξ (toNil p)) =
          -v + ((1 / 2 : ℝ) *
              TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v)) •
            nilTangentFrom ((2 : ℝ) • TauCeti.Manifold.nilSasakianStructure.ξ (toNil p))
        change -nilTangentTo v +
            TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v) •
              TauCeti.Manifold.nilSasakianStructure.ξ (toNil p) =
          -nilTangentTo v + ((1 / 2 : ℝ) *
              TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v)) •
            ((2 : ℝ) • TauCeti.Manifold.nilSasakianStructure.ξ (toNil p))
        module }
  contMDiff_ξ :=
    (contMDiff_const (c := (2 : ℝ))).smul_section
      TauCeti.Manifold.nilSasakianStructure.contMDiff_ξ
  contMDiff_φ_apply X hX := TauCeti.Manifold.nilSasakianStructure.contMDiff_φ_apply hX
  inner_φ_φ p u v := by
    have hl : inner ℝ (nilTangentFrom
          (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (nilTangentTo u)))
        (nilTangentFrom
          (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (nilTangentTo v))) =
        (1 / 4 : ℝ) * inner ℝ
          (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (nilTangentTo u))
          (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (nilTangentTo v)) :=
      inner_rescaledNil p _ _
    have hr : inner ℝ u v = (1 / 4 : ℝ) * inner ℝ (nilTangentTo u) (nilTangentTo v) :=
      inner_rescaledNil p u v
    change inner ℝ (nilTangentFrom
          (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (nilTangentTo u)))
        (nilTangentFrom
          (TauCeti.Manifold.nilSasakianStructure.φ (toNil p) (nilTangentTo v))) =
      inner ℝ u v -
        ((1 / 2 : ℝ) * TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo u)) *
          ((1 / 2 : ℝ) * TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v))
    have hφ := TauCeti.Manifold.nilSasakianStructure.inner_φ_φ
      (toNil p) (nilTangentTo u) (nilTangentTo v)
    rw [hl, hr]
    change (1 / 4 : ℝ) *
        inner ℝ ((TauCeti.Manifold.nilSasakianStructure.toAlmostContact (toNil p)).φ
          (nilTangentTo u))
          ((TauCeti.Manifold.nilSasakianStructure.toAlmostContact (toNil p)).φ
            (nilTangentTo v)) = _
    rw [hφ]
    change (1 / 4 : ℝ) * (inner ℝ (nilTangentTo u) (nilTangentTo v) -
        TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo u) *
          TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v)) =
      (1 / 4 : ℝ) * inner ℝ (nilTangentTo u) (nilTangentTo v) -
        ((1 / 2 : ℝ) * TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo u)) *
          ((1 / 2 : ℝ) * TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v))
    ring

/-- `rescaledNilStructure` on `(Nil, (1 / 4) g_{Nil})` is trans-Sasakian of constant type
`(1, 0)` (a `1`-Sasakian manifold). -/
theorem isTransSasakian_rescaledNilStructure :
    rescaledNilStructure.IsTransSasakian (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨contMDiff_const, contMDiff_const, fun X Y hX hY p ↦ ?_⟩
  let X' : Π q : TauCeti.Nil, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := X
  let Y' : Π q : TauCeti.Nil, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := Y
  have hX' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% X') := hX
  have hY' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% Y') := hY
  have hφY : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
      (T% fun q ↦ rescaledNilStructure.φ q (Y q)) :=
    rescaledNilStructure.contMDiff_φ_apply hY
  have hcov1 : nilTangentTo (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil
      (fun q ↦ rescaledNilStructure.φ q (Y q)) p (X p)) =
      leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil
        (fun q ↦ TauCeti.Manifold.nilSasakianStructure.φ q (Y' q)) (toNil p) (X' (toNil p)) :=
    DFunLike.congr_fun (leviCivitaConnection_rescaledNil_apply hφY p) (X p)
  have hcov2 : nilTangentTo (rescaledNilStructure.φ p
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil Y p (X p))) =
      TauCeti.Manifold.nilSasakianStructure.φ (toNil p)
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil Y' (toNil p) (X' (toNil p))) :=
    congrArg (TauCeti.Manifold.nilSasakianStructure.φ (toNil p))
      (DFunLike.congr_fun (leviCivitaConnection_rescaledNil_apply hY p) (X p))
  have hcov_eq : nilTangentTo (rescaledNilStructure.covDerivPhi X Y p) =
      TauCeti.Manifold.nilSasakianStructure.covDerivPhi X' Y' (toNil p) := by
    change nilTangentTo (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil
        (fun q ↦ rescaledNilStructure.φ q (Y q)) p (X p)) -
      nilTangentTo (rescaledNilStructure.φ p
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil Y p (X p))) =
      leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil
        (fun q ↦ TauCeti.Manifold.nilSasakianStructure.φ q (Y' q)) (toNil p) (X' (toNil p)) -
      TauCeti.Manifold.nilSasakianStructure.φ (toNil p)
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil Y' (toNil p) (X' (toNil p)))
    rw [hcov1, hcov2]
  have h1 : nilTangentTo
      (inner ℝ (X p) (Y p) • rescaledNilStructure.ξ p) =
      (1 / 2 : ℝ) •
        (inner ℝ (X' (toNil p)) (Y' (toNil p)) •
          TauCeti.Manifold.nilSasakianStructure.ξ (toNil p)) := by
    have hin : inner ℝ (X p) (Y p) =
        (1 / 4 : ℝ) * inner ℝ (X' (toNil p)) (Y' (toNil p)) :=
      inner_rescaledNil p _ _
    rw [hin]
    change ((1 / 4 : ℝ) * inner ℝ (X' (toNil p)) (Y' (toNil p))) •
        ((2 : ℝ) • TauCeti.Manifold.nilSasakianStructure.ξ (toNil p)) =
      (1 / 2 : ℝ) •
        (inner ℝ (X' (toNil p)) (Y' (toNil p)) •
          TauCeti.Manifold.nilSasakianStructure.ξ (toNil p))
    module
  have h2 : nilTangentTo (rescaledNilStructure.η p (Y p) • X p) =
      (1 / 2 : ℝ) •
        (TauCeti.Manifold.nilSasakianStructure.η (toNil p) (Y' (toNil p)) • X' (toNil p)) := by
    change ((1 / 2 : ℝ) *
        TauCeti.Manifold.nilSasakianStructure.η (toNil p) (Y' (toNil p))) • X' (toNil p) =
      (1 / 2 : ℝ) •
        (TauCeti.Manifold.nilSasakianStructure.η (toNil p) (Y' (toNil p)) • X' (toNil p))
    module
  have hrhs : nilTangentTo ((1 : ℝ) •
      (inner ℝ (X p) (Y p) • rescaledNilStructure.ξ p -
        rescaledNilStructure.η p (Y p) • X p) +
      (0 : ℝ) • (inner ℝ (rescaledNilStructure.φ p (X p)) (Y p) • rescaledNilStructure.ξ p -
        rescaledNilStructure.η p (Y p) • rescaledNilStructure.φ p (X p))) =
      (1 / 2 : ℝ) •
        (inner ℝ (X' (toNil p)) (Y' (toNil p)) •
          TauCeti.Manifold.nilSasakianStructure.ξ (toNil p) -
        TauCeti.Manifold.nilSasakianStructure.η (toNil p) (Y' (toNil p)) • X' (toNil p)) := by
    simp only [one_smul, zero_smul, add_zero]
    change nilTangentTo (inner ℝ (X p) (Y p) • rescaledNilStructure.ξ p) -
      nilTangentTo (rescaledNilStructure.η p (Y p) • X p) = _
    rw [h1, h2]
    module
  have hTS := TauCeti.Manifold.isTransSasakian_nilSasakianStructure.covDerivPhi_eq hX' hY' (toNil p)
  simp only [Pi.zero_apply, zero_smul, add_zero] at hTS
  exact hcov_eq.trans (hTS.trans hrhs.symm)

private theorem rescaledNil_ricci_eq (p : RescaledNil)
    (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil).ricciTensor p u v =
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).ricciTensor
        (toNil p) (nilTangentTo u) (nilTangentTo v) := by
  let g0 := TauCeti.Nil.riemannianMetric.ofLE (m := ∞) le_top
  have h := g0.ricciTensor_leviCivitaConnection_rescale_const
    (by norm_num : (0 : ℝ) < 1 / 4) (toNil p)
  have h' := DFunLike.congr_fun (DFunLike.congr_fun h (nilTangentTo u)) (nilTangentTo v)
  have h_nil :
      (let _ : RiemannianBundle (fun q : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :=
          ⟨rescaledNilMetricOnNil.toRiemannianMetric⟩;
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).ricciTensor
          (toNil p) (nilTangentTo u) (nilTangentTo v)) =
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil).ricciTensor
        (toNil p) (nilTangentTo u) (nilTangentTo v) := by
    convert h' using 5
    · apply riemannianBundle_eq_of_inner; intro q a b; rfl
    · apply riemannianBundle_eq_of_inner; intro q a b
      change TauCeti.Nil.riemannianMetric.inner q a b =
        (TauCeti.Nil.riemannianMetric.ofLE (m := ∞) le_top).inner q a b
      rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  exact h_nil

private theorem rescaledNil_ricci_formula (p : RescaledNil)
    (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil).ricciTensor p u v =
      -2 * inner ℝ u v + 4 * rescaledNilStructure.η p u * rescaledNilStructure.η p v := by
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hTS := TauCeti.Manifold.isTransSasakian_nilSasakianStructure
  rw [rescaledNil_ricci_eq p u v, hTS.ricciTensor_const hdim (toNil p) (nilTangentTo u)
    (nilTangentTo v), TauCeti.Manifold.scalarCurvature_nil (toNil p), inner_rescaledNil]
  change (-1 / 2 / 2 - ((1 / 2) ^ 2 - (0 : ℝ) ^ 2)) * inner ℝ (nilTangentTo u) (nilTangentTo v) -
      (-1 / 2 / 2 - 3 * ((1 / 2) ^ 2 - (0 : ℝ) ^ 2)) *
        TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo u) *
        TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v) =
    -2 * ((1 / 4 : ℝ) * inner ℝ (nilTangentTo u) (nilTangentTo v)) +
      4 * ((1 / 2 : ℝ) * TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo u)) *
        ((1 / 2 : ℝ) * TauCeti.Manifold.nilSasakianStructure.η (toNil p) (nilTangentTo v))
  ring

private theorem rescaledNil_scalarCurvature (p : RescaledNil) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil).scalarCurvature p = -2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p)
  rw [CovariantDerivative.scalarCurvature_eq_sum _ p b]
  simp only [rescaledNil_ricci_formula, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow,
    mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsum : ∑ i, 4 * rescaledNilStructure.η p (b i) * rescaledNilStructure.η p (b i) = 4 := by
    have hη_sq (i) :
        4 * rescaledNilStructure.η p (b i) * rescaledNilStructure.η p (b i) =
          4 * ‖b.repr (rescaledNilStructure.ξ p) i‖ ^ 2 := by
      rw [← rescaledNilStructure.inner_ξ_right, OrthonormalBasis.repr_apply_apply,
        real_inner_comm, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hη_sq, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq,
      LinearIsometryEquiv.norm_map, rescaledNilStructure.norm_ξ]
    norm_num
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) = 3 := by
    change Module.finrank ℝ (ℝ × ℝ × ℝ) = 3
    simp [Module.finrank_prod]
  rw [hsum, hdim]; norm_num

/-- `rescaledNilStructure` on `(Nil, (1 / 4) g_{Nil})` admits the expanding $\eta$-Einstein
soliton `(g, ξ, 1, -4)`. -/
theorem isEtaEinsteinSoliton_rescaledNilStructure :
    IsEtaEinsteinSoliton 𝓘(ℝ, ℝ × ℝ × ℝ) rescaledNilStructure rescaledNilStructure.ξ 1 (-4) where
  contMDiff := rescaledNilStructure.contMDiff_ξ
  soliton_eq p u v := by
    rw [lieDerivMetric_ξ_of_isTransSasakian isTransSasakian_rescaledNilStructure p u v,
      rescaledNil_ricci_formula p u v, rescaledNil_scalarCurvature p]
    ring

/-- **Theorem 7.1 counterexample**: on `(Nil, (1 / 4) g_{Nil})` with `rescaledNilStructure`
(`a = 1, b = 0`), the soliton `(g, ξ, 1, -4)` satisfies `B(ξ, u) v = 0` (hence
`B(ξ, u) · S = 0`), is non-Einstein, and has scalar curvature `r = -2 ≠ -6 = 10λ + 2μ + 12b - 8`,
refuting the printed coefficient `10` in Equation (7.10) (`main.tex`, line 626). -/
theorem theorem_7_1_counterexample :
    IsEtaEinsteinSoliton 𝓘(ℝ, ℝ × ℝ × ℝ) rescaledNilStructure rescaledNilStructure.ξ 1 (-4) ∧
    (∀ (p : RescaledNil) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p),
      cBochnerCurvatureTensor 𝓘(ℝ, ℝ × ℝ × ℝ) rescaledNilStructure
        p (rescaledNilStructure.ξ p) u v = 0) ∧
    (∀ p : RescaledNil,
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil).scalarCurvature p = -2) ∧
    (-2 : ℝ) ≠ 10 * 1 + 2 * (-4) + 12 * 0 - 8 ∧
    ¬ (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil).IsEinstein := by
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hB : ∀ (p : RescaledNil) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p),
      cBochnerCurvatureTensor 𝓘(ℝ, ℝ × ℝ × ℝ) rescaledNilStructure
        p (rescaledNilStructure.ξ p) u v = 0 := by
    intro p u v
    have hξ_ric (z : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil).ricciTensor p
          (rescaledNilStructure.ξ p) z = 2 * rescaledNilStructure.η p z := by
      rw [rescaledNil_ricci_formula, rescaledNilStructure.inner_ξ_left, rescaledNilStructure.η_ξ]
      ring
    have hξ_op : TauCeti.Manifold.ricciOperator 𝓘(ℝ, ℝ × ℝ × ℝ) p (rescaledNilStructure.ξ p) =
        (2 : ℝ) • rescaledNilStructure.ξ p := by
      apply (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p)).injective
      ext z
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
        TauCeti.Manifold.inner_ricciOperator, hξ_ric z, inner_smul_left,
        RCLike.conj_to_real, rescaledNilStructure.inner_ξ_left]
    simp only [cBochnerCurvatureTensor_apply, rescaledNilStructure.φ_ξ, rescaledNilStructure.η_ξ,
      rescaledNilStructure.inner_ξ_left, map_zero, LinearMap.zero_apply, inner_zero_left,
      zero_smul, one_mul,
      curvatureTensor_ξ_left isTransSasakian_rescaledNilStructure hdim p u v,
      rescaledNil_scalarCurvature p, hξ_ric, hξ_op]
    norm_num only
    module
  refine ⟨isEtaEinsteinSoliton_rescaledNilStructure, hB, rescaledNil_scalarCurvature,
    by norm_num, fun hEin ↦ ?_⟩
  let cov := leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) RescaledNil
  rw [cov.isEinstein_iff] at hEin
  have p0 : RescaledNil := (1 : TauCeti.Nil)
  have hpos : 1 ≤ Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p0) := by
    change 1 ≤ Module.finrank ℝ (ℝ × ℝ × ℝ)
    simp [Module.finrank_prod]
  have hEin0 := hEin p0
  rw [cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul p0 hpos] at hEin0
  obtain ⟨f, hf⟩ := hEin0
  obtain ⟨e, he2, -, -, -⟩ := rescaledNilStructure.exists_phiOrthonormalBasis hdim p0
  have hη0 : rescaledNilStructure.η p0 (e 0) = 0 := by
    rw [← rescaledNilStructure.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have h0 := DFunLike.congr_fun (DFunLike.congr_fun hf (e 0)) (e 0)
  have hξ := DFunLike.congr_fun (DFunLike.congr_fun hf (rescaledNilStructure.ξ p0))
    (rescaledNilStructure.ξ p0)
  change cov.ricciTensor p0 (e 0) (e 0) = f * inner ℝ (e 0) (e 0) at h0
  change cov.ricciTensor p0 (rescaledNilStructure.ξ p0) (rescaledNilStructure.ξ p0) =
    f * inner ℝ (rescaledNilStructure.ξ p0) (rescaledNilStructure.ξ p0) at hξ
  rw [rescaledNil_ricci_formula, e.inner_eq_one, hη0] at h0
  rw [rescaledNil_ricci_formula, rescaledNilStructure.inner_ξ_ξ, rescaledNilStructure.η_ξ] at hξ
  linarith

end RescaledNilTheorem71Counterexample

end Papers.arxiv_2104_04791
