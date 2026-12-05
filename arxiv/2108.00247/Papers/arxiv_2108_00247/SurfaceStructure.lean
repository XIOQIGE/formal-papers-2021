module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SurfaceCarriers
public import PaperLib.Analysis.MvPolynomial.SphericalBernstein
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Orthogonal Structure and Differential Equation on the Paraboloid Surface

This module formalizes the polynomial subspaces, Stone--Weierstrass density, orthogonal
Jacobi--spherical-harmonic basis (Proposition 3.1), exact dimension formula, and second-order
eigenfunction differential equation (Proposition 3.2) on the surface $\mathbb{V}_0^{d+1}$
(`main.tex:579--659`) of Yuan Xu, *Fourier orthogonal series on a paraboloid*
(`arXiv:2108.00247v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_00247.surfacePolyEval`,
  `Papers.arxiv_2108_00247.surfacePolyEval_range_topologicalClosure`,
  `Papers.arxiv_2108_00247.surfacePolyLeSubmodule`,
  `Papers.arxiv_2108_00247.surfaceOrthSubmodule`,
  `Papers.arxiv_2108_00247.surfaceBasisFun`,
  `Papers.arxiv_2108_00247.surfaceBasisNormSq`,
  `Papers.arxiv_2108_00247.surfaceOrthBasis`, and
  `Papers.arxiv_2108_00247.finrank_surfaceOrthSubmodule`.
* `Papers.arxiv_2108_00247.sphereLaplaceBeltrami`,
  `Papers.arxiv_2108_00247.surfaceParaboloidDiffOp`,
  `Papers.arxiv_2108_00247.surfaceEigenvalue`,
  `Papers.arxiv_2108_00247.surfaceBasis_pde`, and
  `Papers.arxiv_2108_00247.surfaceEigenvalue_ne_of_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 2. Polynomial Subspaces, Orthogonal Basis, and Dimension -/

/-- Evaluation algebra homomorphism from polynomials in `(x, t) ∈ ℝ^d × ℝ` to continuous
functions on `paraboloidSurface d`. -/
def surfacePolyEval (d : ℕ) : MvPolynomial (Fin d ⊕ Unit) ℝ →ₐ[ℝ] C(paraboloidSurface d, ℝ) :=
  MvPolynomial.aeval (Sum.elim
    (fun i ↦ ⟨fun p ↦ p.1.1 i,
      (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_subtype_val)⟩)
    (fun _ ↦ ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩))

/-- Definitional unfolding of `surfacePolyEval`. -/
theorem surfacePolyEval_def (d : ℕ) :
    surfacePolyEval d = MvPolynomial.aeval (Sum.elim
      (fun i ↦ ⟨fun p ↦ p.1.1 i,
        (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_subtype_val)⟩)
      (fun _ ↦ ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩)) := by rfl

@[simp]
theorem surfacePolyEval_apply (d : ℕ) (P : MvPolynomial (Fin d ⊕ Unit) ℝ)
    (p : paraboloidSurface d) :
    surfacePolyEval d P p = MvPolynomial.eval (Sum.elim (fun i ↦ p.1.1 i) (fun _ ↦ p.1.2)) P := by
  rw [surfacePolyEval_def, ← ContinuousMap.evalAlgHom_apply ℝ ℝ p, MvPolynomial.comp_aeval_apply]
  simp only [ContinuousMap.evalAlgHom_apply, MvPolynomial.aeval_eq_eval]
  have hf : (fun s : Fin d ⊕ Unit ↦ (Sum.elim
      (fun i ↦ (⟨fun q ↦ q.1.1 i,
        (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_subtype_val)⟩ :
          C(paraboloidSurface d, ℝ)))
      (fun _ ↦ ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩) s) p) =
      Sum.elim (fun i ↦ p.1.1 i) (fun _ ↦ p.1.2) := by
    ext (i | _) <;> rfl
  rw [hf]

theorem surfacePolyEval_X_inl (d : ℕ) (i : Fin d) (p : paraboloidSurface d) :
    surfacePolyEval d (MvPolynomial.X (Sum.inl i)) p = p.1.1 i := by simp

theorem surfacePolyEval_X_inr (d : ℕ) (u : Unit) (p : paraboloidSurface d) :
    surfacePolyEval d (MvPolynomial.X (Sum.inr u)) p = p.1.2 := by simp

/-- Polynomial restrictions separate points on `paraboloidSurface d`. -/
theorem surfacePolyEval_range_separatesPoints (d : ℕ) :
    (surfacePolyEval d).range.SeparatesPoints := by
  intro p q hpq
  have hval : p.1 ≠ q.1 := Subtype.coe_ne_coe.mpr hpq
  by_cases hfst : p.1.1 ≠ q.1.1
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, p.1.1 i ≠ q.1.1 i := by
      by_contra! h; exact hfst (PiLp.ext h)
    exact ⟨surfacePolyEval d (MvPolynomial.X (Sum.inl i)),
      Set.mem_image_of_mem _ (AlgHom.mem_range_self _ _), by simpa using hi⟩
  · push Not at hfst
    have hsnd : p.1.2 ≠ q.1.2 := fun hs ↦ hval (Prod.ext hfst hs)
    exact ⟨surfacePolyEval d (MvPolynomial.X (Sum.inr ())),
      Set.mem_image_of_mem _ (AlgHom.mem_range_self _ _), by simpa using hsnd⟩

/-- Stone--Weierstrass uniform density of restricted polynomials in `C(paraboloidSurface d, ℝ)`. -/
theorem surfacePolyEval_range_topologicalClosure (d : ℕ) :
    (surfacePolyEval d).range.topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (surfacePolyEval_range_separatesPoints d)

/-- Subspace of polynomials of total degree at most `n` in `(x, t)` restricted to
`paraboloidSurface d`. -/
def surfacePolyLeSubmodule (d n : ℕ) : Submodule ℝ C(paraboloidSurface d, ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin d ⊕ Unit) ℝ n).map (surfacePolyEval d).toLinearMap

/-- Definitional unfolding of `surfacePolyLeSubmodule`. -/
theorem surfacePolyLeSubmodule_def (d n : ℕ) :
    surfacePolyLeSubmodule d n =
      (MvPolynomial.restrictTotalDegree (Fin d ⊕ Unit) ℝ n).map (surfacePolyEval d).toLinearMap :=
  by rfl

@[simp]
theorem mem_surfacePolyLeSubmodule_iff {d n : ℕ} {f : C(paraboloidSurface d, ℝ)} :
    f ∈ surfacePolyLeSubmodule d n ↔
      ∃ P : MvPolynomial (Fin d ⊕ Unit) ℝ, P.totalDegree ≤ n ∧ surfacePolyEval d P = f := by
  rw [surfacePolyLeSubmodule_def, Submodule.mem_map]; simp [MvPolynomial.mem_restrictTotalDegree]

theorem surfacePolyLeSubmodule_mono {d m n : ℕ} (hmn : m ≤ n) :
    surfacePolyLeSubmodule d m ≤ surfacePolyLeSubmodule d n := by
  rintro f hf; obtain ⟨P, hP, rfl⟩ := mem_surfacePolyLeSubmodule_iff.mp hf
  exact mem_surfacePolyLeSubmodule_iff.mpr ⟨P, hP.trans hmn, rfl⟩

/-- Finite-dimensionality of `surfacePolyLeSubmodule d n`. -/
instance instFiniteDimensionalSurfacePolyLeSubmodule (d n : ℕ) :
    FiniteDimensional ℝ (surfacePolyLeSubmodule d n) := by
  rw [surfacePolyLeSubmodule_def]; infer_instance

/-- Continuous linear functional `f ↦ ∫ f * g ∂(paraboloidSurfaceMeasure d β γ)` when the measure
is finite, and `0` outside the integrable parameter range. -/
def surfaceInnerRight (d : ℕ) (β γ : ℝ) (g : C(paraboloidSurface d, ℝ)) :
    C(paraboloidSurface d, ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact if h : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) then
    { toFun := fun f ↦ ∫ p, f p * g p ∂(paraboloidSurfaceMeasure d β γ)
      map_add' := fun f₁ f₂ ↦ by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add
          ((f₁.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((f₂.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply,
          integral_const_mul] }
  else 0

@[simp]
theorem surfaceInnerRight_apply {d : ℕ} {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ)
    (g f : C(paraboloidSurface d, ℝ)) :
    surfaceInnerRight d β γ g f = ∫ p, f p * g p ∂(paraboloidSurfaceMeasure d β γ) := by
  classical
  have hfin : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  simp [surfaceInnerRight, hfin]

/-- Orthogonal polynomial subspace of exact degree `n` on `paraboloidSurface d` with respect to
`paraboloidSurfaceMeasure d β γ`. -/
def surfaceOrthSubmodule (d : ℕ) (β γ : ℝ) (n : ℕ) : Submodule ℝ C(paraboloidSurface d, ℝ) :=
  surfacePolyLeSubmodule d n ⊓
    ⨅ m < n, ⨅ g ∈ surfacePolyLeSubmodule d m, LinearMap.ker (surfaceInnerRight d β γ g)

/-- Definitional unfolding of `surfaceOrthSubmodule`. -/
theorem surfaceOrthSubmodule_def (d : ℕ) (β γ : ℝ) (n : ℕ) :
    surfaceOrthSubmodule d β γ n =
      surfacePolyLeSubmodule d n ⊓
        ⨅ m < n, ⨅ g ∈ surfacePolyLeSubmodule d m, LinearMap.ker (surfaceInnerRight d β γ g) :=
  by rfl

theorem surfaceOrthSubmodule_le_surfacePolyLeSubmodule (d : ℕ) (β γ : ℝ) (n : ℕ) :
    surfaceOrthSubmodule d β γ n ≤ surfacePolyLeSubmodule d n := by
  rw [surfaceOrthSubmodule_def]; exact inf_le_left

@[simp]
theorem surfaceOrthSubmodule_zero (d : ℕ) (β γ : ℝ) :
    surfaceOrthSubmodule d β γ 0 = surfacePolyLeSubmodule d 0 := by
  rw [surfaceOrthSubmodule_def]; simp

/-- Integral orthogonality characterization of `surfaceOrthSubmodule d β γ n` for
`-(((d : ℝ) + 1) / 2) < β` and `-1 < γ`. -/
theorem mem_surfaceOrthSubmodule_iff {d : ℕ} {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β)
    (hγ : -1 < γ) {n : ℕ} {f : C(paraboloidSurface d, ℝ)} :
    f ∈ surfaceOrthSubmodule d β γ n ↔
      f ∈ surfacePolyLeSubmodule d n ∧
        ∀ m < n, ∀ g ∈ surfacePolyLeSubmodule d m,
          ∫ p, f p * g p ∂(paraboloidSurfaceMeasure d β γ) = 0 := by
  rw [surfaceOrthSubmodule_def, Submodule.mem_inf]
  simp [Submodule.mem_iInf, LinearMap.mem_ker, surfaceInnerRight_apply hβ hγ]

/-- Finite-dimensionality of `surfaceOrthSubmodule d β γ n`. -/
instance instFiniteDimensionalSurfaceOrthSubmodule (d : ℕ) (β γ : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (surfaceOrthSubmodule d β γ n) :=
  Module.Finite.of_injective
    (Submodule.inclusion (surfaceOrthSubmodule_le_surfacePolyLeSubmodule d β γ n))
    (Submodule.inclusion_injective _)

/-- Distinct-degree spaces `surfaceOrthSubmodule d β γ n` and `surfaceOrthSubmodule d β γ n'`
are orthogonal with respect to `paraboloidSurfaceMeasure d β γ`. -/
theorem integral_mul_eq_zero_of_mem_surfaceOrthSubmodule_of_ne {d : ℕ} {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {n n' : ℕ} (hne : n ≠ n')
    {f g : C(paraboloidSurface d, ℝ)} (hf : f ∈ surfaceOrthSubmodule d β γ n)
    (hg : g ∈ surfaceOrthSubmodule d β γ n') :
    ∫ p, f p * g p ∂(paraboloidSurfaceMeasure d β γ) = 0 := by
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · have h := (mem_surfaceOrthSubmodule_iff hβ hγ).mp hg |>.2 n hlt f
      ((mem_surfaceOrthSubmodule_iff hβ hγ).mp hf).1
    simpa [mul_comm] using h
  · exact (hne rfl).elim
  · exact (mem_surfaceOrthSubmodule_iff hβ hγ).mp hf |>.2 n' hgt g
      ((mem_surfaceOrthSubmodule_iff hβ hγ).mp hg).1

/-- Linear equivalence between homogeneous harmonic polynomials of degree `m` on `ℝ^d` (`1 ≤ d`)
and spherical harmonics of degree `m` on `S^{d - 1}`. -/
def sphericalHarmonicPolyEquiv {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    MvPolynomial.harmonicSubmodule (Fin d) ℝ m ≃ₗ[ℝ]
      MvPolynomial.sphericalHarmonicSubmodule (Fin d) m :=
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  (LinearEquiv.ofInjective (MvPolynomial.harmonicSphereRestriction (Fin d) m)
    (MvPolynomial.harmonicSphereRestriction_injective m)).trans
    (LinearEquiv.ofEq _ _ (MvPolynomial.sphericalHarmonicSubmodule_def (σ := Fin d) m).symm)

@[simp]
theorem coe_sphericalHarmonicPolyEquiv_apply {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (P : MvPolynomial.harmonicSubmodule (Fin d) ℝ m) :
    ((sphericalHarmonicPolyEquiv hd m P : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) :
      C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) = MvPolynomial.sphereEval P.1 := by
  change (MvPolynomial.harmonicSphereRestriction (Fin d) m P : C(_, ℝ)) = _
  exact MvPolynomial.harmonicSphereRestriction_coe m P

private def liftTimePoly (d : ℕ) : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
  Polynomial.aeval (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Sum.inr ()))

private lemma totalDegree_liftTimePoly_le (d : ℕ) (Q : ℝ[X]) :
    (liftTimePoly d Q).totalDegree ≤ Q.natDegree := by
  have hlin : (1 - MvPolynomial.C (2 : ℝ) *
      MvPolynomial.X (Sum.inr () : Fin d ⊕ Unit)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  have hk_le : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, liftTimePoly, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact ((MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left k hlin)).trans
    hk_le

/-- Jacobi--spherical-harmonic orthogonal basis function on `paraboloidSurface d`. -/
def surfaceBasisFun (d : ℕ) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ) :
    C(paraboloidSurface d, ℝ) :=
  if hd : 1 ≤ d then
    ⟨fun p ↦
      (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * p.1.2) *
        MvPolynomial.eval (fun i ↦ p.1.1 i)
          ((sphericalHarmonicPolyEquiv hd m).symm Y : MvPolynomial (Fin d) ℝ),
      ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).continuous.comp
        (continuous_const.sub
          (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))).mul
        (by
          have h := (surfacePolyEval d (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit)
            ((sphericalHarmonicPolyEquiv hd m).symm Y : MvPolynomial (Fin d) ℝ))).continuous
          have heq : (fun p : paraboloidSurface d ↦ MvPolynomial.eval (fun i ↦ p.1.1 i)
              ((sphericalHarmonicPolyEquiv hd m).symm Y : MvPolynomial (Fin d) ℝ)) =
              surfacePolyEval d (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit)
                ((sphericalHarmonicPolyEquiv hd m).symm Y : MvPolynomial (Fin d) ℝ)) := by
            ext p; rw [surfacePolyEval_apply, MvPolynomial.eval_rename]; rfl
          rwa [heq])⟩
  else 0

/-- Definitional unfolding of `surfaceBasisFun`. -/
theorem surfaceBasisFun_def (d : ℕ) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ) (p : paraboloidSurface d) :
    surfaceBasisFun d β γ Y n p =
      if hd : 1 ≤ d then
        (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * p.1.2) *
          MvPolynomial.eval (fun i ↦ p.1.1 i)
            ((sphericalHarmonicPolyEquiv hd m).symm Y : MvPolynomial (Fin d) ℝ)
      else 0 := by
  rw [surfaceBasisFun]; split_ifs <;> rfl

@[simp]
theorem surfaceBasisFun_apply {d : ℕ} (hd : 1 ≤ d) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ) (p : paraboloidSurface d) :
    surfaceBasisFun d β γ Y n p =
      (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * p.1.2) *
        MvPolynomial.eval (fun i ↦ p.1.1 i)
          ((sphericalHarmonicPolyEquiv hd m).symm Y : MvPolynomial (Fin d) ℝ) := by
  rw [surfaceBasisFun_def]; split_ifs; rfl

/-- Evaluation of `surfaceBasisFun` via any harmonic polynomial representative `P` of `Y`. -/
theorem surfaceBasisFun_apply_of_sphereEval {d : ℕ} (hd : 1 ≤ d) (β γ : ℝ) {m : ℕ}
    {Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m)
    (hPY : MvPolynomial.sphereEval P = (Y : C(_, ℝ))) (n : ℕ) (p : paraboloidSurface d) :
    surfaceBasisFun d β γ Y n p =
      (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * p.1.2) *
        MvPolynomial.eval (fun i ↦ p.1.1 i) P := by
  have heq : sphericalHarmonicPolyEquiv hd m ⟨P, hP⟩ = Y :=
    Subtype.ext ((coe_sphericalHarmonicPolyEquiv_apply hd m ⟨P, hP⟩).trans hPY)
  rw [surfaceBasisFun_apply hd, ← heq, LinearEquiv.symm_apply_apply]

/-- Polar representation of `surfaceBasisFun` at every `p : paraboloidSurface d`, including the
vertex `p.1.2 = 0`. -/
theorem surfaceBasisFun_apply_unitDir (d : ℕ) (hd : 1 ≤ d) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ) (p : paraboloidSurface d) :
    surfaceBasisFun d β γ Y n p =
      (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * p.1.2) *
        p.1.2 ^ ((m : ℝ) / 2) *
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) (surfaceUnitDir d hd p) := by
  obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2
  rw [surfaceBasisFun_apply_of_sphereEval hd β γ hP hPY n p, mul_assoc]; congr 1
  have hsmul : (fun i : Fin d ↦ p.1.1 i) =
      Real.sqrt p.1.2 • fun i : Fin d ↦ (surfaceUnitDir d hd p : EuclideanSpace ℝ (Fin d)) i := by
    ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (sqrt_smul_surfaceUnitDir d hd p).symm
  rw [hsmul, (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1.eval_smul, ← hPY,
    MvPolynomial.sphereEval_apply]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m,
    ← Real.rpow_mul (paraboloidSurface_snd_nonneg d p), show (1 / 2 : ℝ) * m = (m : ℝ) / 2 by ring]

theorem surfaceBasisFun_paraboloidSurfaceMk (d : ℕ) (hd : 1 ≤ d) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    surfaceBasisFun d β γ Y n (paraboloidSurfaceMk d ξ t ht) =
      (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t) *
        t ^ ((m : ℝ) / 2) * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ξ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [surfaceBasisFun_apply_unitDir d hd β γ Y n]; simp only [coe_paraboloidSurfaceMk,
      paraboloidSurfaceMap_apply]
    rcases eq_or_ne m 0 with rfl | hm
    · obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2
      have hP0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hP0
      rw [← hPY, hP0]; simp
    · have hm2 : ((m : ℝ) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hm) two_ne_zero
      simp [Real.zero_rpow hm2]
  · rw [surfaceBasisFun_apply_unitDir d hd β γ Y n,
      surfaceUnitDir_paraboloidSurfaceMk d hd ξ ht ht0]; simp [coe_paraboloidSurfaceMk]

/-- Every `surfaceBasisFun d β γ Y n` with `m ≤ n` belongs to `surfacePolyLeSubmodule d n`. -/
theorem surfaceBasisFun_mem_surfacePolyLeSubmodule (d : ℕ) (β γ : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) :
    surfaceBasisFun d β γ Y n ∈ surfacePolyLeSubmodule d n := by
  by_cases hd : 1 ≤ d
  · set α : ℝ := β + (m : ℝ) + ((d : ℝ) - 1) / 2
    set J := Polynomial.jacobiPoly ℝ α γ (n - m)
    refine mem_surfacePolyLeSubmodule_iff.mpr
      ⟨liftTimePoly d J * MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit)
          ((sphericalHarmonicPolyEquiv hd m).symm Y : MvPolynomial (Fin d) ℝ), ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (liftTimePoly d J).totalDegree ≤ n - m :=
        (totalDegree_liftTimePoly_le d J).trans (Polynomial.natDegree_jacobiPoly_le ℝ α γ (n - m))
      have hP := ((sphericalHarmonicPolyEquiv hd m).symm Y).2
      have h2 : (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit)
          ((sphericalHarmonicPolyEquiv hd m).symm Y : MvPolynomial (Fin d) ℝ)).totalDegree ≤ m :=
        (MvPolynomial.totalDegree_rename_le (Sum.inl : Fin d → Fin d ⊕ Unit) _).trans
          (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1.totalDegree_le
      omega
    · ext p
      rw [map_mul, ContinuousMap.mul_apply, surfaceBasisFun_apply hd]
      congr 1
      · rw [surfacePolyEval_apply, liftTimePoly, ← MvPolynomial.aeval_eq_eval]
        have hev := (Polynomial.aeval_algHom_apply
          (MvPolynomial.aeval (Sum.elim (fun i ↦ p.1.1 i) (fun _ ↦ p.1.2)))
          (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Sum.inr ())) J).symm
        simpa [Polynomial.coe_aeval_eq_eval] using hev
      · rw [surfacePolyEval_apply, MvPolynomial.eval_rename]; rfl
  · have hzero : surfaceBasisFun d β γ Y n = 0 := by ext p; simp [surfaceBasisFun_def, hd]
    rw [hzero]; exact Submodule.zero_mem _

/-- Squared norm `(c_{β + (d - 1) / 2, γ} / c_{m + β + (d - 1) / 2, γ}) *
normalizedJacobiNormSq (m + β + (d - 1) / 2) γ (n - m)` of `surfaceBasisFun`. -/
def surfaceBasisNormSq (d : ℕ) (β γ : ℝ) (m n : ℕ) : ℝ :=
  (Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ /
      Polynomial.jacobiBetaConst ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ) *
    Polynomial.normalizedJacobiNormSq ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ (n - m)

/-- Definitional unfolding of `surfaceBasisNormSq`. -/
theorem surfaceBasisNormSq_def (d : ℕ) (β γ : ℝ) (m n : ℕ) :
    surfaceBasisNormSq d β γ m n =
      (Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ /
          Polynomial.jacobiBetaConst ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ) *
        Polynomial.normalizedJacobiNormSq ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ (n - m) := by rfl

/-- Strict positivity of `surfaceBasisNormSq d β γ m n` for `-(((d : ℝ) + 1) / 2) < β` and
`-1 < γ`. -/
theorem surfaceBasisNormSq_pos {d : ℕ} {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ)
    (m n : ℕ) : 0 < surfaceBasisNormSq d β γ m n := by
  rw [surfaceBasisNormSq_def]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_pos (div_pos (Polynomial.jacobiBetaConst_pos (by linarith) hγ)
    (Polynomial.jacobiBetaConst_pos (by linarith) hγ))
    (Polynomial.normalizedJacobiNormSq_pos (by linarith) hγ (n - m))

theorem surfaceBasisNormSq_ne_zero {d : ℕ} {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ)
    (m n : ℕ) : surfaceBasisNormSq d β γ m n ≠ 0 := (surfaceBasisNormSq_pos hβ hγ m n).ne'

@[simp]
theorem surfaceBasisNormSq_zero {d : ℕ} {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) :
    surfaceBasisNormSq d β γ 0 0 = 1 := by
  rw [surfaceBasisNormSq_def, Nat.cast_zero, zero_add, Nat.sub_self,
    div_self (Polynomial.jacobiBetaConst_pos (by linarith) hγ).ne',
    Polynomial.normalizedJacobiNormSq_zero (by linarith) hγ, one_mul]

/-- Exact weighted inner product between `surfaceBasisFun d β γ Y n` and
`surfaceBasisFun d β γ Y' n'`. -/
theorem integral_surfaceBasisFun_mul {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {m m' n n' : ℕ} (hmn : m ≤ n)
    (hm'n' : m' ≤ n') (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m)
    (Y' : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m') :
    ∫ p, surfaceBasisFun d β γ Y n p * surfaceBasisFun d β γ Y' n' p
        ∂(paraboloidSurfaceMeasure d β γ) =
      if hm : m = m' then
        if n = n' then
          surfaceBasisNormSq d β γ m n *
            ⟪MvPolynomial.sphericalHarmonicEquivLp m Y,
              MvPolynomial.sphericalHarmonicEquivLp m (hm ▸ Y')⟫
        else 0
      else 0 := by
  change ∫ p, (surfaceBasisFun d β γ Y n * surfaceBasisFun d β γ Y' n') p
    ∂(paraboloidSurfaceMeasure d β γ) = _
  rw [integral_paraboloidSurfaceMeasure_continuous hβ hγ]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ *
        (∫ ξ, (surfaceBasisFun d β γ Y n * surfaceBasisFun d β γ Y' n')
          (paraboloidSurfaceClamp d ξ t) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t) *
        (Polynomial.jacobiPoly ℝ (β + (m' : ℝ) + ((d : ℝ) - 1) / 2) γ (n' - m')).eval
          (1 - 2 * t) *
        (t ^ (β + ((d : ℝ) - 1) / 2) * t ^ ((m : ℝ) / 2) * t ^ ((m' : ℝ) / 2)) * (1 - t) ^ γ) *
        ∫ ξ, (Y : C(_, ℝ)) ξ * (Y' : C(_, ℝ)) ξ
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have hsp : (fun ξ ↦ (surfaceBasisFun d β γ Y n * surfaceBasisFun d β γ Y' n')
        (paraboloidSurfaceClamp d ξ t)) = fun ξ ↦
        ((Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t) *
          t ^ ((m : ℝ) / 2) *
          ((Polynomial.jacobiPoly ℝ (β + (m' : ℝ) + ((d : ℝ) - 1) / 2) γ (n' - m')).eval
            (1 - 2 * t) * t ^ ((m' : ℝ) / 2))) * ((Y : C(_, ℝ)) ξ * (Y' : C(_, ℝ)) ξ) := by
      ext ξ
      simp only [ContinuousMap.mul_apply, paraboloidSurfaceClamp_of_mem_Icc d ξ ht,
        surfaceBasisFun_paraboloidSurfaceMk d hd β γ _ _ ξ ht]; ring
    rw [hsp, integral_const_mul]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const]
  have hpow : ∀ (m : ℕ) (k k' : ℕ),
      (∫ t in (0 : ℝ)..1,
        (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ k).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ k').eval (1 - 2 * t) *
          (t ^ (β + ((d : ℝ) - 1) / 2) * t ^ ((m : ℝ) / 2) * t ^ ((m : ℝ) / 2)) * (1 - t) ^ γ) =
      ∫ t in (0 : ℝ)..1,
        (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ k).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ k').eval (1 - 2 * t) *
          t ^ ((m : ℝ) + β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ := by
    intro m k k'
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t _ ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [show β + (m : ℝ) + ((d : ℝ) - 1) / 2 = (m : ℝ) + β + ((d : ℝ) - 1) / 2 by ring,
      ← Real.rpow_add ht.1, ← Real.rpow_add ht.1,
      show β + ((d : ℝ) - 1) / 2 + (m : ℝ) / 2 + (m : ℝ) / 2 =
        (m : ℝ) + β + ((d : ℝ) - 1) / 2 by ring]
  split_ifs with hm hnn
  · subst hm; subst hnn
    set α : ℝ := (m : ℝ) + β + ((d : ℝ) - 1) / 2
    have hα : -1 < α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc_ne := (Polynomial.jacobiBetaConst_pos hα hγ).ne'
    have hj := Polynomial.jacobiBetaConst_mul_integral_jacobiPoly_one_sub_two_mul hα hγ
      (n - m) (n - m)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hj
    rw [← MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral, surfaceBasisNormSq_def,
      hpow m (n - m) (n - m),
      show (∫ t in (0 : ℝ)..1, (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) *
        (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) * t ^ α * (1 - t) ^ γ) =
        Polynomial.normalizedJacobiNormSq α γ (n - m) / Polynomial.jacobiBetaConst α γ from
        (eq_div_iff hc_ne).mpr (by rw [mul_comm]; exact hj)]
    dsimp [α]; field_simp [hc_ne]
  · subst hm
    set α : ℝ := (m : ℝ) + β + ((d : ℝ) - 1) / 2
    have hα : -1 < α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc_ne := (Polynomial.jacobiBetaConst_pos hα hγ).ne'
    have hj := Polynomial.jacobiBetaConst_mul_integral_jacobiPoly_one_sub_two_mul hα hγ
      (n - m) (n' - m)
    rw [ite_eq_right_iff.mpr (fun hsub ↦ (hnn (by omega)).elim)] at hj
    rw [hpow m (n - m) (n' - m), (mul_eq_zero.mp hj).resolve_left hc_ne, zero_mul, mul_zero]
  · obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2
    obtain ⟨P', hP', hP'Y'⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y'.2
    have hsp : (∫ ξ, (Y : C(_, ℝ)) ξ * (Y' : C(_, ℝ)) ξ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) = 0 := by
      simp_rw [← hPY, ← hP'Y']
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hP hP' hm
    rw [hsp, mul_zero, mul_zero]

private lemma sphericalHarmonic_eval_eq_sum {d m : ℕ} (hd : 1 ≤ d) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m)
    (p : paraboloidSurface d) :
    MvPolynomial.eval (fun i ↦ p.1.1 i) H =
      ∑ l : ι, ⟪b l, MvPolynomial.sphericalHarmonicEquivLp m
          (sphericalHarmonicPolyEquiv hd m ⟨H, hH⟩)⟫ *
        MvPolynomial.eval (fun i ↦ p.1.1 i)
          ((sphericalHarmonicPolyEquiv hd m).symm
            ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b l))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Y := sphericalHarmonicPolyEquiv hd m ⟨H, hH⟩
  have hY_exp := congrArg (MvPolynomial.sphericalHarmonicEquivLp m).symm
    (b.sum_repr' (MvPolynomial.sphericalHarmonicEquivLp m Y))
  rw [LinearEquiv.symm_apply_apply, map_sum] at hY_exp
  have hHY : (sphericalHarmonicPolyEquiv hd m).symm Y = ⟨H, hH⟩ :=
    (sphericalHarmonicPolyEquiv hd m).symm_apply_apply ⟨H, hH⟩
  have hlin := congrArg (fun Z ↦ MvPolynomial.eval (fun i ↦ p.1.1 i)
    ((sphericalHarmonicPolyEquiv hd m).symm Z : MvPolynomial (Fin d) ℝ)) hY_exp
  rw [hHY, map_sum, Submodule.coe_sum, map_sum] at hlin
  rw [← hlin]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsm : ((sphericalHarmonicPolyEquiv hd m).symm
      ((MvPolynomial.sphericalHarmonicEquivLp m).symm
        (⟪b l, MvPolynomial.sphericalHarmonicEquivLp m Y⟫ • b l)) :
        MvPolynomial (Fin d) ℝ) =
      ⟪b l, MvPolynomial.sphericalHarmonicEquivLp m Y⟫ •
        ((sphericalHarmonicPolyEquiv hd m).symm
          ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b l)) :
          MvPolynomial (Fin d) ℝ) := by simp [map_smul]
  change MvPolynomial.eval (fun i ↦ p.1.1 i)
    ((sphericalHarmonicPolyEquiv hd m).symm
      ((MvPolynomial.sphericalHarmonicEquivLp m).symm
        (⟪b l, MvPolynomial.sphericalHarmonicEquivLp m Y⟫ • b l)) :
        MvPolynomial (Fin d) ℝ) = _
  rw [hsm, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

private lemma harmonic_monomial_eq_sum_surfaceBasisFun {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    (m e : ℕ) {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m) :
    ∃ (cj : Fin (e + 1) → ℝ) (cl : ι m → ℝ),
      surfacePolyEval d
        (MvPolynomial.X (Sum.inr ()) ^ e *
          MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) H) =
        ∑ u : Fin (e + 1), ∑ l : ι m, (cj u * cl l) •
          surfaceBasisFun d β γ ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b m l))
            (m + u.1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set α : ℝ := β + (m : ℝ) + ((d : ℝ) - 1) / 2
  have hα : -1 < α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let q : ℝ[X] := (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ e
  have h1 : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hq_deg : q.degree < ((e + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr
      (Nat.lt_succ_of_le (Polynomial.natDegree_pow_le.trans
        (by simpa using Nat.mul_le_mul_left e h1))))
  have hq_jac := Polynomial.poly_eq_sum_jacobiPoly hα hγ (e + 1) hq_deg
  let cj : Fin (e + 1) → ℝ := fun u ↦ (Polynomial.jacobiNormSq α γ u)⁻¹ *
    ∫ x in (-1 : ℝ)..1, Polynomial.jacobiWeight α γ x * q.eval x *
      (Polynomial.jacobiPoly ℝ α γ u).eval x
  let cl : ι m → ℝ := fun l ↦
    ⟪b m l, MvPolynomial.sphericalHarmonicEquivLp m (sphericalHarmonicPolyEquiv hd m ⟨H, hH⟩)⟫
  refine ⟨cj, cl, ?_⟩
  ext p
  simp only [map_mul, map_pow, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    surfacePolyEval_X_inr, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hHp : surfacePolyEval d (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) H) p =
      MvPolynomial.eval (fun i ↦ p.1.1 i) H := by
    rw [surfacePolyEval_apply, MvPolynomial.eval_rename]; rfl
  have hqp : p.1.2 ^ e = q.eval (1 - 2 * p.1.2) := by
    simp only [q, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]; ring
  have hq_sum : q.eval (1 - 2 * p.1.2) =
      ∑ u : Fin (e + 1), cj u * (Polynomial.jacobiPoly ℝ α γ u).eval (1 - 2 * p.1.2) := by
    conv_lhs => rw [hq_jac]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, cj]
  rw [hHp, hqp, hq_sum, sphericalHarmonic_eval_eq_sum hd (b m) hH p, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hbf := surfaceBasisFun_apply hd β γ
    ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b m l)) (m + u.1) p
  rw [Nat.add_sub_cancel_left] at hbf
  rw [hbf]; dsimp only [α, cl]; ring

private lemma span_surfaceBasisFun_eq_surfacePolyLeSubmodule {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    (n : ℕ) :
    Submodule.span ℝ (Set.range fun idx : Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1 ↦
      surfaceBasisFun d β γ
        ((MvPolynomial.sphericalHarmonicEquivLp idx.2.1.1).symm (b idx.2.1.1 idx.2.2)) idx.1.1) =
      surfacePolyLeSubmodule d n := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let S : Submodule ℝ C(paraboloidSurface d, ℝ) := Submodule.span ℝ
    (Set.range fun idx : Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1 ↦
      surfaceBasisFun d β γ
        ((MvPolynomial.sphericalHarmonicEquivLp idx.2.1.1).symm (b idx.2.1.1 idx.2.2)) idx.1.1)
  change S = surfacePolyLeSubmodule d n
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨⟨⟨k, hkn⟩, ⟨m, hmk⟩, l⟩, rfl⟩
    exact surfacePolyLeSubmodule_mono (Nat.lt_succ_iff.mp hkn)
      (surfaceBasisFun_mem_surfacePolyLeSubmodule d β γ (Nat.lt_succ_iff.mp hmk) _)
  · have hharm_mem : ∀ (m e : ℕ), m + e ≤ n → ∀ H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m,
        surfacePolyEval d
          (MvPolynomial.X (Sum.inr ()) ^ e *
            MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) H) ∈ S := by
      intro m e hme H hH
      obtain ⟨cj, cl, heq⟩ := harmonic_monomial_eq_sum_surfaceBasisFun hd hβ hγ b m e hH
      rw [heq]
      refine Submodule.sum_mem S fun u _ ↦ Submodule.sum_mem S fun l _ ↦
        Submodule.smul_mem S _ ?_
      exact Submodule.subset_span ⟨⟨⟨m + u.1,
        Nat.lt_succ_of_le ((Nat.add_le_add_left (Nat.lt_succ_iff.mp u.2) m).trans hme)⟩,
        ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m u.1)⟩, l⟩, rfl⟩
    have hnormSq : surfacePolyEval d
        (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) (MvPolynomial.normSq (Fin d) ℝ)) =
        surfacePolyEval d (MvPolynomial.X (Sum.inr ())) := by
      ext p; rw [surfacePolyEval_apply, MvPolynomial.eval_rename, surfacePolyEval_X_inr]
      change MvPolynomial.eval (fun i : Fin d ↦ p.1.1 i) (MvPolynomial.normSq (Fin d) ℝ) = p.1.2
      rw [MvPolynomial.eval_normSq, ← EuclideanSpace.real_norm_sq_eq, paraboloidSurface_norm_sq]
    have hhom_mem : ∀ (r k : ℕ), r + k ≤ n →
        ∀ R ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ r,
        surfacePolyEval d
          (MvPolynomial.X (Sum.inr ()) ^ k *
            MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) R) ∈ S := by
      intro r k hrk
      let T : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
        S.comap ((LinearMap.mulLeft ℝ (surfacePolyEval d (MvPolynomial.X (Sum.inr ()) ^ k))).comp
          ((surfacePolyEval d).toLinearMap.comp
            (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit)).toLinearMap))
      suffices hle : MvPolynomial.homogeneousSubmodule (Fin d) ℝ r ≤ T from fun R hR ↦ by
        simpa [T, map_mul] using hle hR
      rw [MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow]
      refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
      rintro _ ⟨H, hH, rfl⟩
      change surfacePolyEval d (MvPolynomial.X (Sum.inr ()) ^ k) *
        surfacePolyEval d (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit)
          (MvPolynomial.normSq (Fin d) ℝ ^ j * H)) ∈ S
      have heq : surfacePolyEval d (MvPolynomial.X (Sum.inr ()) ^ k) *
          surfacePolyEval d (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit)
            (MvPolynomial.normSq (Fin d) ℝ ^ j * H)) =
          surfacePolyEval d (MvPolynomial.X (Sum.inr ()) ^ (k + j) *
            MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) H) := by
        simp only [map_mul, map_pow, hnormSq, pow_add, mul_assoc]
      rw [heq]; exact hharm_mem (r - 2 * j) (k + j) (by omega) H hH
    rintro f hf
    obtain ⟨P, hPn, rfl⟩ := mem_surfacePolyLeSubmodule_iff.mp hf
    rw [P.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hs_deg : (s.sum fun _ e ↦ e) ≤ n := (MvPolynomial.le_totalDegree hs).trans hPn
    let sx : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ s (Sum.inl i)
    let k : ℕ := s (Sum.inr ())
    have hsx_apply : ∀ i : Fin d, sx i = s (Sum.inl i) := fun _ ↦ rfl
    have hsum_eq : (sx.sum fun _ e ↦ e) + k = s.sum fun _ e ↦ e := by
      have h1 : (sx.sum fun _ e ↦ e) = ∑ i : Fin d, sx i :=
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)
      have h2 : (s.sum fun _ e ↦ e) = ∑ x : Fin d ⊕ Unit, s x :=
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)
      rw [h1, h2, Fintype.sum_sum_type, show (∑ u : Unit, s (Sum.inr u)) = k by simp [k]]
      simp [hsx_apply]
    have hmon_eq : surfacePolyEval d (MvPolynomial.monomial s (P.coeff s)) =
        P.coeff s • surfacePolyEval d (MvPolynomial.X (Sum.inr ()) ^ k *
          MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) (MvPolynomial.monomial sx 1)) := by
      ext p
      simp only [ContinuousMap.smul_apply, smul_eq_mul, map_mul, map_pow, ContinuousMap.mul_apply,
        ContinuousMap.pow_apply, surfacePolyEval_apply, MvPolynomial.eval_monomial,
        MvPolynomial.eval_rename, one_mul]
      congr 1
      simp only [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton, Sum.elim_inl,
        Sum.elim_inr, hsx_apply, k]
      simp [mul_comm]
    rw [hmon_eq]
    have hdeg_sx : sx.degree = sx.sum fun _ e ↦ e := by
      rw [Finsupp.degree_eq_sum,
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
    have hmem_hom : MvPolynomial.monomial sx (1 : ℝ) ∈
        MvPolynomial.homogeneousSubmodule (Fin d) ℝ (sx.sum fun _ e ↦ e) :=
      MvPolynomial.isHomogeneous_monomial (1 : ℝ) hdeg_sx
    exact Submodule.smul_mem _ _ (hhom_mem (sx.sum fun _ e ↦ e) k (by omega) _ hmem_hom)

/-- Every `surfaceBasisFun d β γ Y n` (`1 ≤ d`, `m ≤ n`) belongs to
`surfaceOrthSubmodule d β γ n`. -/
theorem surfaceBasisFun_mem_surfaceOrthSubmodule {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {m n : ℕ} (hmn : m ≤ n)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) :
    surfaceBasisFun d β γ Y n ∈ surfaceOrthSubmodule d β γ n := by
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  refine (mem_surfaceOrthSubmodule_iff hβ hγ).mpr
    ⟨surfaceBasisFun_mem_surfacePolyLeSubmodule d β γ hmn Y, fun r hrn ↦ ?_⟩
  let b := fun k ↦ stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) k)
  rw [← span_surfaceBasisFun_eq_surfacePolyLeSubmodule hd hβ hγ b r]
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨⟨⟨k, hkr⟩, ⟨m', hm'k⟩, l⟩, rfl⟩
    rw [integral_surfaceBasisFun_mul hd hβ hγ hmn (Nat.lt_succ_iff.mp hm'k)]
    split_ifs with hm hnk <;> first | omega | rfl
  · simp
  · intro f₁ f₂ _ _ ih₁ ih₂
    have hmul : (fun p ↦ surfaceBasisFun d β γ Y n p * (f₁ + f₂) p) =
        fun p ↦ (surfaceBasisFun d β γ Y n * f₁) p + (surfaceBasisFun d β γ Y n * f₂) p := by
      ext p; simp [mul_add]
    rw [hmul, integral_add
      ((surfaceBasisFun d β γ Y n * f₁).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((surfaceBasisFun d β γ Y n * f₂).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    change (∫ p, surfaceBasisFun d β γ Y n p * f₁ p ∂paraboloidSurfaceMeasure d β γ) +
      (∫ p, surfaceBasisFun d β γ Y n p * f₂ p ∂paraboloidSurfaceMeasure d β γ) = 0
    rw [ih₁, ih₂, add_zero]
  · intro c f _ ih
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, ih,
      mul_zero]

/-- Orthogonal decomposition of `surfacePolyLeSubmodule d n` into exact-degree subspaces
`surfaceOrthSubmodule d β γ k` (`k ≤ n`). -/
theorem surfacePolyLeSubmodule_eq_biSup_surfaceOrthSubmodule {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ) :
    surfacePolyLeSubmodule d n = ⨆ (k : ℕ) (_ : k ≤ n), surfaceOrthSubmodule d β γ k := by
  refine le_antisymm ?_ (iSup_le fun k ↦ iSup_le fun hkn ↦
    (surfaceOrthSubmodule_le_surfacePolyLeSubmodule d β γ k).trans
      (surfacePolyLeSubmodule_mono hkn))
  let b := fun m ↦ stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m)
  rw [← span_surfaceBasisFun_eq_surfacePolyLeSubmodule hd hβ hγ b n, Submodule.span_le]
  rintro _ ⟨⟨⟨k, hkn⟩, ⟨m, hmk⟩, l⟩, rfl⟩
  exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (Nat.lt_succ_iff.mp hkn)
    (surfaceBasisFun_mem_surfaceOrthSubmodule hd hβ hγ (Nat.lt_succ_iff.mp hmk) _))

private lemma pairwise_integral_basisLe {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    [∀ m, DecidableEq (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    (n : ℕ) (i j : Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) :
    ∫ p, surfaceBasisFun d β γ
          ((MvPolynomial.sphericalHarmonicEquivLp i.2.1.1).symm (b i.2.1.1 i.2.2)) i.1.1 p *
        surfaceBasisFun d β γ
          ((MvPolynomial.sphericalHarmonicEquivLp j.2.1.1).symm (b j.2.1.1 j.2.2)) j.1.1 p
        ∂(paraboloidSurfaceMeasure d β γ) =
      if i = j then surfaceBasisNormSq d β γ i.2.1.1 i.1.1 else 0 := by
  rcases i with ⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩
  rcases j with ⟨⟨k₂, hk₂⟩, ⟨m₂, hm₂⟩, l₂⟩
  rw [integral_surfaceBasisFun_mul hd hβ hγ (Nat.lt_succ_iff.mp hm₁) (Nat.lt_succ_iff.mp hm₂)]
  by_cases hmeq : m₁ = m₂
  · subst hmeq
    by_cases hkeq : k₁ = k₂
    · subst hkeq
      by_cases hleq : l₁ = l₂
      · subst hleq
        simp [LinearEquiv.apply_symm_apply, (b m₁).orthonormal.1 l₁]
      · have hne : (⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩ :
            Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) ≠ ⟨⟨k₁, hk₂⟩, ⟨m₁, hm₂⟩, l₂⟩ := by
          intro h; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq] at h; exact hleq h
        simp [hne, LinearEquiv.apply_symm_apply, (b m₁).orthonormal.2 hleq]
    · have hne : (⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩ :
          Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) ≠ ⟨⟨k₂, hk₂⟩, ⟨m₁, hm₂⟩, l₂⟩ := by
        intro h; simp only [Sigma.mk.inj_iff] at h; exact hkeq (Fin.ext_iff.mp h.1)
      simp [hkeq, hne]
  · have hne : (⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩ :
        Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) ≠ ⟨⟨k₂, hk₂⟩, ⟨m₂, hm₂⟩, l₂⟩ := by
      intro h; rcases h with ⟨⟩; exact hmeq rfl
    simp [hmeq, hne]

/-- Orthogonal basis `{Q_{m, l}^n}` of `surfaceOrthSubmodule d β γ n` constructed from any family
of spherical-harmonic orthonormal bases `b`. -/
def surfaceOrthBasis {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -(((d : ℝ) + 1) / 2) < β)
    (hγ : -1 < γ) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    (n : ℕ) : Module.Basis (Σ m : Fin (n + 1), ι m.1) ℝ (surfaceOrthSubmodule d β γ n) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  let v : (Σ m : Fin (n + 1), ι m.1) → surfaceOrthSubmodule d β γ n := fun idx ↦
    ⟨surfaceBasisFun d β γ ((MvPolynomial.sphericalHarmonicEquivLp idx.1.1).symm
        (b idx.1.1 idx.2)) n,
      surfaceBasisFun_mem_surfaceOrthSubmodule hd1 hβ hγ (Nat.lt_succ_iff.mp idx.1.2) _⟩
  let e : (Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) → C(paraboloidSurface d, ℝ) :=
    fun idx ↦ surfaceBasisFun d β γ
      ((MvPolynomial.sphericalHarmonicEquivLp idx.2.1.1).symm (b idx.2.1.1 idx.2.2)) idx.1.1
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have hval := congrArg (fun x : surfaceOrthSubmodule d β γ n ↦ (x : C(paraboloidSurface d, ℝ)))
      hc
    have hint : ∫ p, (∑ j, c j • (v j : C(paraboloidSurface d, ℝ))) p *
          (v i : C(paraboloidSurface d, ℝ)) p ∂(paraboloidSurfaceMeasure d β γ) = 0 := by
      have hsum_coe : (∑ j, c j • (v j : C(paraboloidSurface d, ℝ))) =
          ((∑ j, c j • v j : surfaceOrthSubmodule d β γ n) : C(paraboloidSurface d, ℝ)) := by
        simp
      rw [hsum_coe, hval]; simp
    have hsum_fn : (fun p ↦ (∑ j, c j • (v j : C(paraboloidSurface d, ℝ))) p *
          (v i : C(paraboloidSurface d, ℝ)) p) =
        fun p ↦ ∑ j, c j * ((v j : C(paraboloidSurface d, ℝ)) *
          (v i : C(paraboloidSurface d, ℝ))) p := by
      ext p; simp [Finset.sum_mul, mul_assoc]
    rw [hsum_fn, integral_finsetSum (f := fun j p ↦ c j * ((v j : C(paraboloidSurface d, ℝ)) *
        (v i : C(paraboloidSurface d, ℝ))) p) _ fun j _ ↦
      (((v j : C(paraboloidSurface d, ℝ)) * (v i : C(paraboloidSurface d, ℝ))).continuous
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul (c j)] at hint
    have hv_ij : ∀ j, ∫ p, (v j : C(paraboloidSurface d, ℝ)) p *
          (v i : C(paraboloidSurface d, ℝ)) p ∂(paraboloidSurfaceMeasure d β γ) =
        if j = i then surfaceBasisNormSq d β γ j.1.1 n else 0 := fun j ↦ by
      simpa [v, e, Sigma.mk.inj_iff] using
        pairwise_integral_basisLe hd1 hβ hγ b n ⟨⟨n, Nat.lt_succ_self n⟩, j⟩
          ⟨⟨n, Nat.lt_succ_self n⟩, i⟩
    simp_rw [integral_const_mul] at hint
    change (∑ j, c j * ∫ p, (v j : C(paraboloidSurface d, ℝ)) p *
      (v i : C(paraboloidSurface d, ℝ)) p ∂paraboloidSurfaceMeasure d β γ) = 0 at hint
    simp_rw [hv_ij, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hint
    exact (mul_eq_zero.mp hint).resolve_right (surfaceBasisNormSq_ne_zero hβ hγ i.1.1 n)
  · rintro ⟨f, hf⟩ -
    obtain ⟨hf_le, hf_orth⟩ := (mem_surfaceOrthSubmodule_iff hβ hγ).mp hf
    rw [← span_surfaceBasisFun_eq_surfacePolyLeSubmodule hd1 hβ hγ b n,
      Submodule.mem_span_range_iff_exists_fun] at hf_le
    obtain ⟨c, hc⟩ := hf_le
    have hc_lt : ∀ idx : Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1,
        idx.1.1 < n → c idx = 0 := by
      intro idx hlt
      have he_mem : e idx ∈ surfacePolyLeSubmodule d idx.1.1 :=
        surfaceBasisFun_mem_surfacePolyLeSubmodule d β γ (Nat.lt_succ_iff.mp idx.2.1.2) _
      have h0 := hf_orth idx.1.1 hlt (e idx) he_mem
      rw [← hc] at h0
      have hsum_fn : (fun p ↦ (∑ j, c j • e j) p * e idx p) =
          fun p ↦ ∑ j, c j * (e j * e idx) p := by
        ext p; simp [Finset.sum_mul, mul_assoc]
      rw [hsum_fn, integral_finsetSum (f := fun j p ↦ c j * (e j * e idx) p) _ fun j _ ↦
        (((e j * e idx).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)).const_mul (c j)] at h0
      simp_rw [integral_const_mul] at h0
      have hpair : ∀ j, ∫ p, (e j * e idx) p ∂paraboloidSurfaceMeasure d β γ =
          if j = idx then surfaceBasisNormSq d β γ j.2.1.1 j.1.1 else 0 := fun j ↦
        pairwise_integral_basisLe hd1 hβ hγ b n j idx
      change (∑ j, c j * ∫ p, (e j * e idx) p ∂paraboloidSurfaceMeasure d β γ) = 0 at h0
      simp_rw [hpair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact (mul_eq_zero.mp h0).resolve_right (surfaceBasisNormSq_ne_zero hβ hγ _ _)
    have hf_top : (⟨f, hf⟩ : surfaceOrthSubmodule d β γ n) =
        ∑ j : Σ m : Fin (n + 1), ι m.1, c ⟨⟨n, Nat.lt_succ_self n⟩, j⟩ • v j := by
      ext1; rw [Submodule.coe_sum]
      calc f = ∑ j, c j • e j := hc.symm
        _ = ∑ j : Σ m : Fin (n + 1), ι m.1, c ⟨⟨n, Nat.lt_succ_self n⟩, j⟩ •
            (v j : C(paraboloidSurface d, ℝ)) := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
          · intro k _ hkn
            exact Finset.sum_eq_zero fun j _ ↦ by
              rw [hc_lt ⟨k, j⟩ (lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (Fin.val_ne_of_ne hkn)),
                zero_smul]
          · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hf_top]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

@[simp]
theorem coe_surfaceOrthBasis_apply {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    (n : ℕ) (idx : Σ m : Fin (n + 1), ι m.1) :
    ((surfaceOrthBasis hd hβ hγ b n idx : surfaceOrthSubmodule d β γ n) :
        C(paraboloidSurface d, ℝ)) =
      surfaceBasisFun d β γ
        ((MvPolynomial.sphericalHarmonicEquivLp idx.1.1).symm (b idx.1.1 idx.2)) n := by
  rw [surfaceOrthBasis, Module.Basis.mk_apply]

/-- Orthogonality and squared-norm formula for `surfaceOrthBasis` in
`paraboloidSurfaceMeasure d β γ`. -/
theorem integral_surfaceOrthBasis_mul {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    [∀ m, DecidableEq (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))
    (n : ℕ) (i j : Σ m : Fin (n + 1), ι m.1) :
    ∫ p, ((surfaceOrthBasis hd hβ hγ b n i : surfaceOrthSubmodule d β γ n) : C(_, ℝ)) p *
        ((surfaceOrthBasis hd hβ hγ b n j : surfaceOrthSubmodule d β γ n) : C(_, ℝ)) p
        ∂(paraboloidSurfaceMeasure d β γ) =
      if i = j then surfaceBasisNormSq d β γ i.1.1 n else 0 := by
  rw [coe_surfaceOrthBasis_apply, coe_surfaceOrthBasis_apply]
  simpa [Sigma.mk.inj_iff] using
    pairwise_integral_basisLe (by omega) hβ hγ b n ⟨⟨n, Nat.lt_succ_self n⟩, i⟩
      ⟨⟨n, Nat.lt_succ_self n⟩, j⟩

private lemma sum_multichoose_eq_choose {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), d.multichoose m = Nat.choose (N + d) N := by
  induction N with
  | zero => rw [Finset.sum_range_one, Nat.multichoose_zero_right, Nat.choose_zero_right]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.multichoose_eq, show d + (k + 1) - 1 = k + d by omega,
      show k + 1 + d = (k + d) + 1 by omega, show k + 1 = k.succ by rfl,
      ← Nat.choose_succ_succ (k + d) k]

private lemma multichoose_le_add_two {d : ℕ} (hd : 1 ≤ d) (e : ℕ) :
    d.multichoose e ≤ d.multichoose (e + 2) := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq,
    show d + (e + 2) - 1 = (d + e - 1) + 1 + 1 by omega]
  have h1 : (d + e - 1).choose e ≤ ((d + e - 1) + 1).choose (e + 1) := by
    rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
  have h2 : ((d + e - 1) + 1).choose (e + 1) ≤ (((d + e - 1) + 1) + 1).choose (e + 2) := by
    rw [show e + 2 = (e + 1) + 1 by rfl, Nat.choose_succ_succ]; exact Nat.le_add_right _ _
  exact h1.trans h2

private lemma sum_finrank_harmonicSubmodule_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) =
      Nat.choose (n + d) n - (if 2 ≤ n then Nat.choose (n + d - 2) (n - 2) else 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rcases n with _ | _ | k
  · rw [Finset.sum_range_one, MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1),
      Fintype.card_fin]; simp
  · rw [Finset.sum_range_succ, Finset.sum_range_one,
      MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1),
      MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin]
    have h1 := sum_multichoose_eq_choose hd 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp [Nat.multichoose_zero_right, Nat.multichoose_one_right] at h1 ⊢
  · have hadd : ∑ m ∈ Finset.range (k + 1), d.multichoose m +
        ∑ m ∈ Finset.range (k + 3), Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) =
        ∑ m ∈ Finset.range (k + 3), d.multichoose m := by
      induction k with
      | zero =>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1),
          MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl,
          MvPolynomial.finrank_harmonicSubmodule_add_two 0, Fintype.card_fin,
          Nat.multichoose_zero_right, Nat.multichoose_one_right]
        have hle : d.multichoose 0 ≤ d.multichoose 2 := multichoose_le_add_two hd 0
        rw [Nat.multichoose_zero_right] at hle
        rw [show (0 : ℕ) + 2 = 2 from rfl]; omega
      | succ r ih =>
        rw [Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ _ (r + 3),
          Finset.sum_range_succ _ (r + 3),
          show r + 3 = (r + 1) + 2 by rfl,
          MvPolynomial.finrank_harmonicSubmodule_add_two (r + 1), Fintype.card_fin]
        have hle := multichoose_le_add_two hd (r + 1)
        have hsub : d.multichoose (r + 1) + (d.multichoose ((r + 1) + 2) - d.multichoose (r + 1)) =
            d.multichoose ((r + 1) + 2) := Nat.add_sub_cancel' hle
        linarith
    rw [sum_multichoose_eq_choose hd k, sum_multichoose_eq_choose hd (k + 2)] at hadd
    have h2 : 2 ≤ k + 2 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
      show k + 2 + d - 2 = k + d by omega, show k + 2 - 2 = k by omega]
    exact eq_tsub_of_add_eq (by rw [add_comm]; exact hadd)

/-- Dimension formula
`dim V_n(V_0^{d + 1}, ϖ_{β, γ}) = choose (n + d) n - choose (n + d - 2) (n - 2)`
for `2 ≤ d`, `-(((d : ℝ) + 1) / 2) < β`, and `-1 < γ`. -/
theorem finrank_surfaceOrthSubmodule {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (n : ℕ) :
    Module.finrank ℝ (surfaceOrthSubmodule d β γ n) =
      Nat.choose (n + d) n - (if 2 ≤ n then Nat.choose (n + d - 2) (n - 2) else 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let b := fun m ↦ stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m)
  rw [Module.finrank_eq_card_basis (surfaceOrthBasis hd hβ hγ b n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (f := fun m ↦ Fintype.card
      (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m))))]
  simp_rw [Fintype.card_fin, MvPolynomial.finrank_sphericalHarmonicLpSubmodule]
  exact sum_finrank_harmonicSubmodule_eq (by omega) n

/-- Concrete dimension witness: `dim V_2(V_0^4, ϖ_{0, 0}) = 9` at `d = 3`, `n = 2`. -/
theorem finrank_surfaceOrthSubmodule_three_two :
    Module.finrank ℝ (surfaceOrthSubmodule 3 0 0 2) = 9 := by
  rw [finrank_surfaceOrthSubmodule (by decide) (by norm_num) (by norm_num) 2]; decide

/-! ## 3. Second-Order Differential Operator and Non-Eigenfunction Property -/

/-- Zero-homogeneous radial extension of `F : S^{d - 1} → ℝ` to `ℝ^d`, vanishing at `0`. -/
def sphereRadialExt {d : ℕ} (F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hy : y = 0 then 0
  else F ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg y),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩

/-- Spherical Laplace--Beltrami operator on `S^{d - 1}`, defined as the Euclidean Laplacian of
`sphereRadialExt F` restricted to `S^{d - 1}`. -/
def sphereLaplaceBeltrami {d : ℕ} (F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  Laplacian.laplacian (sphereRadialExt F) (ξ : EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `sphereLaplaceBeltrami`. -/
theorem sphereLaplaceBeltrami_def {d : ℕ} (F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLaplaceBeltrami F ξ =
      Laplacian.laplacian (sphereRadialExt F) (ξ : EuclideanSpace ℝ (Fin d)) := by rfl

private lemma contDiffAt_sphereRadialExt_sphericalHarmonic {d m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ContDiffAt ℝ 2 (sphereRadialExt fun η ↦ (Y : C(_, ℝ)) η) (ξ : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2
  have hPhom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  have hxnorm : ‖(ξ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hxne : (ξ : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hxnorm; norm_num at hxnorm
  have hfeq : (sphereRadialExt fun η ↦ (Y : C(_, ℝ)) η) =ᶠ[𝓝 (ξ : EuclideanSpace ℝ (Fin d))]
      fun y : EuclideanSpace ℝ (Fin d) ↦
        (‖y‖ ^ 2) ^ (-(m : ℝ) / 2) * MvPolynomial.eval (fun i ↦ y i) P := by
    filter_upwards [isOpen_ne.mem_nhds hxne] with y hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [sphereRadialExt, hy, ↓reduceDIte, ← hPY, MvPolynomial.sphereEval_apply]
    have hsc := hPhom.eval_smul ‖y‖⁻¹ (fun i ↦ y i)
    simp only [Pi.smul_def, PiLp.smul_apply, smul_eq_mul] at hsc ⊢
    rw [hsc]; congr 1
    rw [← Real.rpow_natCast (‖y‖) 2, ← Real.rpow_mul hyn.le,
      show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by push_cast; ring,
      Real.rpow_neg hyn.le, Real.rpow_natCast, inv_pow]
  have hrad : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2) ^ (-(m : ℝ) / 2))
      (ξ : EuclideanSpace ℝ (Fin d)) :=
    (Real.contDiffAt_rpow_const (Or.inl (by rw [hxnorm]; norm_num))).comp _
      (contDiff_norm_sq ℝ).contDiffAt
  have hP_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ y i) P)
      (ξ : EuclideanSpace ℝ (Fin d)) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff.contDiffAt
  exact (hrad.mul hP_cd).congr_of_eventuallyEq hfeq

/-- Spherical harmonics of degree `m` are eigenfunctions of `sphereLaplaceBeltrami` with
eigenvalue `-m (m + d - 2)`. -/
theorem sphereLaplaceBeltrami_sphericalHarmonic {d m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLaplaceBeltrami (fun η ↦ (Y : C(_, ℝ)) η) ξ =
      -((m : ℝ) * ((m : ℝ) + (d : ℝ) - 2)) * (Y : C(_, ℝ)) ξ := by
  obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2
  have hxnorm : ‖(ξ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hxne : (ξ : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hxnorm; norm_num at hxnorm
  have hfeq : (sphereRadialExt fun η ↦ (Y : C(_, ℝ)) η) =ᶠ[𝓝 (ξ : EuclideanSpace ℝ (Fin d))]
      fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ (‖y‖⁻¹ • y) i) P := by
    filter_upwards [isOpen_ne.mem_nhds hxne] with y hy
    simp [sphereRadialExt, hy, ← hPY, MvPolynomial.sphereEval_apply]
  rw [sphereLaplaceBeltrami_def, TauCeti.laplacian_eq_traceL_iteratedFDeriv,
    (hfeq.iteratedFDeriv ℝ 2).eq_of_nhds, ← TauCeti.laplacian_eq_traceL_iteratedFDeriv,
    MvPolynomial.laplacian_radial_extension_eq hP ξ, ← hPY, MvPolynomial.sphereEval_apply]

/-- Second-order differential operator on `S^{d - 1} × ℝ` associated to the paraboloid surface
at `β = -1 / 2`. -/
def surfaceParaboloidDiffOp (d : ℕ) (γ : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ → ℝ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) : ℝ :=
  t * (1 - t) * deriv (deriv (u ξ)) t +
    ((d : ℝ) / 2 - (γ + (d : ℝ) / 2 + 1) * t) * deriv (u ξ) t +
    ((1 - t) / (4 * t)) * sphereLaplaceBeltrami (fun η ↦ u η t) ξ

/-- Definitional unfolding of `surfaceParaboloidDiffOp`. -/
theorem surfaceParaboloidDiffOp_def (d : ℕ) (γ : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ → ℝ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    surfaceParaboloidDiffOp d γ u ξ t =
      t * (1 - t) * deriv (deriv (u ξ)) t +
        ((d : ℝ) / 2 - (γ + (d : ℝ) / 2 + 1) * t) * deriv (u ξ) t +
        ((1 - t) / (4 * t)) * sphereLaplaceBeltrami (fun η ↦ u η t) ξ := by rfl

@[simp]
theorem surfaceParaboloidDiffOp_apply (d : ℕ) (γ : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ → ℝ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    surfaceParaboloidDiffOp d γ u ξ t =
      t * (1 - t) * deriv (deriv (u ξ)) t +
        ((d : ℝ) / 2 - (γ + (d : ℝ) / 2 + 1) * t) * deriv (u ξ) t +
        ((1 - t) / (4 * t)) * sphereLaplaceBeltrami (fun η ↦ u η t) ξ := by rfl

/-- Eigenvalue `-(n (n + γ + d / 2) - m (n + (γ + d - 1) / 2))` of `surfaceParaboloidDiffOp d γ`
on `surfaceBasisFun d (-1 / 2) γ Y n`. -/
def surfaceEigenvalue (d : ℕ) (γ : ℝ) (n m : ℕ) : ℝ :=
  -((n : ℝ) * ((n : ℝ) + γ + (d : ℝ) / 2) - (m : ℝ) * ((n : ℝ) + (γ + (d : ℝ) - 1) / 2))

/-- Definitional unfolding of `surfaceEigenvalue`. -/
theorem surfaceEigenvalue_def (d : ℕ) (γ : ℝ) (n m : ℕ) :
    surfaceEigenvalue d γ n m =
      -((n : ℝ) * ((n : ℝ) + γ + (d : ℝ) / 2) -
        (m : ℝ) * ((n : ℝ) + (γ + (d : ℝ) - 1) / 2)) := by rfl

@[simp]
theorem surfaceEigenvalue_apply (d : ℕ) (γ : ℝ) (n m : ℕ) :
    surfaceEigenvalue d γ n m =
      -((n : ℝ) * ((n : ℝ) + γ + (d : ℝ) / 2) -
        (m : ℝ) * ((n : ℝ) + (γ + (d : ℝ) - 1) / 2)) := by rfl

/-- Polar representation of `surfaceBasisFun` on `S^{d - 1} × ℝ`. -/
def surfaceBasisPolar (d : ℕ) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) : ℝ :=
  (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t) *
    t ^ ((m : ℝ) / 2) * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ξ

/-- Definitional unfolding of `surfaceBasisPolar`. -/
theorem surfaceBasisPolar_def (d : ℕ) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    surfaceBasisPolar d β γ Y n ξ t =
      (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t) *
        t ^ ((m : ℝ) / 2) * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ξ := by rfl

@[simp]
theorem surfaceBasisPolar_apply (d : ℕ) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    surfaceBasisPolar d β γ Y n ξ t =
      (Polynomial.jacobiPoly ℝ (β + (m : ℝ) + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t) *
        t ^ ((m : ℝ) / 2) * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ξ := by rfl

theorem surfaceBasisPolar_eq_surfaceBasisFun {d : ℕ} (hd : 1 ≤ d) (β γ : ℝ) {m : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) (n : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    surfaceBasisPolar d β γ Y n ξ t =
      surfaceBasisFun d β γ Y n (paraboloidSurfaceMk d ξ t ht) :=
  (surfaceBasisFun_paraboloidSurfaceMk d hd β γ Y n ξ ht).symm

/-- Differential equation satisfied by `surfaceBasisPolar d (-1 / 2) γ Y n` for `2 ≤ d`,
`-1 < γ`, `m ≤ n`, `ξ ∈ S^{d - 1}`, and `0 < t`. -/
theorem surfaceBasis_pde {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ) {m n : ℕ} (hmn : m ≤ n)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : 0 < t) :
    surfaceParaboloidDiffOp d γ (surfaceBasisPolar d (-1 / 2) γ Y n) ξ t =
      surfaceEigenvalue d γ n m * surfaceBasisPolar d (-1 / 2) γ Y n ξ t := by
  let _ := hd; let _ := hγ
  set a : ℝ := -1 / 2 + (m : ℝ) + ((d : ℝ) - 1) / 2
  set k : ℕ := n - m
  let J : ℝ[X] := Polynomial.jacobiPoly ℝ a γ k
  let g : ℝ → ℝ := fun s ↦ J.eval (1 - 2 * s)
  let r : ℝ := (m : ℝ) / 2
  have hlin_d : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) s := fun s ↦
    ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv (by ring)
  have hg_d1 : ∀ s : ℝ, HasDerivAt (fun u ↦ J.eval (1 - 2 * u))
      (-2 * J.derivative.eval (1 - 2 * s)) s := fun s ↦ by
    change HasDerivAt (J.eval ∘ fun u : ℝ ↦ 1 - 2 * u) (-2 * J.derivative.eval (1 - 2 * s)) s
    exact ((J.hasDerivAt (1 - 2 * s)).comp s (hlin_d s)).congr_deriv (by ring)
  have hg_d2 : HasDerivAt (fun s ↦ -2 * J.derivative.eval (1 - 2 * s))
      (4 * J.derivative.derivative.eval (1 - 2 * t)) t := by
    change HasDerivAt (fun s ↦ -2 * (J.derivative.eval ∘ fun u : ℝ ↦ 1 - 2 * u) s) _ t
    exact (((J.derivative.hasDerivAt (1 - 2 * t)).comp t (hlin_d t)).const_mul (-2 : ℝ)).congr_deriv
      (by ring)
  have hode_eval := congrArg (Polynomial.eval (1 - 2 * t)) (Polynomial.jacobiPoly_ode ℝ a γ k)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at hode_eval
  have hg_ode : t * (1 - t) * (4 * J.derivative.derivative.eval (1 - 2 * t)) =
      -((a + 1 - (a + γ + 2) * t) * (-2 * J.derivative.eval (1 - 2 * t)) +
        (k : ℝ) * ((k : ℝ) + a + γ + 1) * g t) := by
    dsimp [g, J] at hode_eval ⊢; linarith
  have hf_d1 : ∀ᶠ s in 𝓝 t, HasDerivAt (fun u ↦ g u * u ^ r * (Y : C(_, ℝ)) ξ)
      ((-2 * J.derivative.eval (1 - 2 * s) * s ^ r + g s * (r * s ^ (r - 1))) *
        (Y : C(_, ℝ)) ξ) s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact ((hg_d1 s).mul (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))).mul_const _
  have hu_d1 : deriv (surfaceBasisPolar d (-1 / 2) γ Y n ξ) t =
      (-2 * J.derivative.eval (1 - 2 * t) * t ^ r + g t * (r * t ^ (r - 1))) *
        (Y : C(_, ℝ)) ξ := by
    have hfun : surfaceBasisPolar d (-1 / 2) γ Y n ξ = fun u ↦ g u * u ^ r * (Y : C(_, ℝ)) ξ := by
      ext u; rfl
    rw [hfun]; exact (hf_d1.self_of_nhds).deriv
  have hu_d2 : deriv (deriv (surfaceBasisPolar d (-1 / 2) γ Y n ξ)) t =
      (4 * J.derivative.derivative.eval (1 - 2 * t) * t ^ r +
        2 * (-2 * J.derivative.eval (1 - 2 * t)) * (r * t ^ (r - 1)) +
        g t * (r * (r - 1) * t ^ (r - 2))) * (Y : C(_, ℝ)) ξ := by
    have hfun : surfaceBasisPolar d (-1 / 2) γ Y n ξ = fun u ↦ g u * u ^ r * (Y : C(_, ℝ)) ξ := by
      ext u; rfl
    have hdeq : deriv (surfaceBasisPolar d (-1 / 2) γ Y n ξ) =ᶠ[𝓝 t] fun s ↦
        (-2 * J.derivative.eval (1 - 2 * s) * s ^ r + g s * (r * s ^ (r - 1))) *
          (Y : C(_, ℝ)) ξ := by
      rw [hfun]; exact hf_d1.mono fun s hs ↦ hs.deriv
    rw [hdeq.deriv_eq]
    have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ r) (r * t ^ (r - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hp2 : HasDerivAt (fun s : ℝ ↦ r * s ^ (r - 1)) (r * ((r - 1) * t ^ (r - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul r
    have hd_all : HasDerivAt (fun s ↦
          (-2 * J.derivative.eval (1 - 2 * s) * s ^ r + g s * (r * s ^ (r - 1))) *
            (Y : C(_, ℝ)) ξ)
        ((4 * J.derivative.derivative.eval (1 - 2 * t) * t ^ r +
          -2 * J.derivative.eval (1 - 2 * t) * (r * t ^ (r - 1)) +
          (-2 * J.derivative.eval (1 - 2 * t) * (r * t ^ (r - 1)) +
            g t * (r * ((r - 1) * t ^ (r - 1 - 1))))) * (Y : C(_, ℝ)) ξ) t :=
      ((hg_d2.mul hp1).add ((hg_d1 t).mul hp2)).mul_const ((Y : C(_, ℝ)) ξ)
    rw [hd_all.deriv]; congr 1
    rw [show r - 1 - 1 = r - 2 by ring]; ring
  have hlb : sphereLaplaceBeltrami (fun η ↦ surfaceBasisPolar d (-1 / 2) γ Y n η t) ξ =
      (g t * t ^ r) * (-((m : ℝ) * ((m : ℝ) + (d : ℝ) - 2)) * (Y : C(_, ℝ)) ξ) := by
    have hsc : (sphereRadialExt fun η ↦ surfaceBasisPolar d (-1 / 2) γ Y n η t) =
        (g t * t ^ r) • sphereRadialExt fun η ↦ (Y : C(_, ℝ)) η := by
      ext y; by_cases hy : y = 0 <;> simp [sphereRadialExt, hy, g, J, a, k, r]
    rw [sphereLaplaceBeltrami_def, hsc,
      InnerProductSpace.laplacian_smul _ (contDiffAt_sphereRadialExt_sphericalHarmonic Y ξ),
      smul_eq_mul, ← sphereLaplaceBeltrami_def, sphereLaplaceBeltrami_sphericalHarmonic]
  have hr1 : t ^ (r - 1) = t ^ r / t := by rw [Real.rpow_sub ht, Real.rpow_one]
  have hr2 : t ^ (r - 2) = t ^ r / t ^ 2 := by rw [Real.rpow_sub ht, Real.rpow_two]
  have hk_cast : (k : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  have ht_ne : t ≠ 0 := ht.ne'
  have hcoeff :
      t * (1 - t) * (4 * J.derivative.derivative.eval (1 - 2 * t) +
        2 * (-2 * J.derivative.eval (1 - 2 * t)) * (r / t) + g t * (r * (r - 1) / t ^ 2)) +
      ((d : ℝ) / 2 - (γ + (d : ℝ) / 2 + 1) * t) *
        (-2 * J.derivative.eval (1 - 2 * t) + g t * (r / t)) +
      (1 - t) / (4 * t) * (g t * (-((m : ℝ) * ((m : ℝ) + (d : ℝ) - 2)))) =
      surfaceEigenvalue d γ n m * g t := by
    rw [surfaceEigenvalue_apply]
    set j0 := g t; set j1 := J.derivative.eval (1 - 2 * t)
    set j2 := J.derivative.derivative.eval (1 - 2 * t)
    have h1 : t * (1 - t) * (4 * j2) =
        -((a + 1 - (a + γ + 2) * t) * (-2 * j1) + (k : ℝ) * ((k : ℝ) + a + γ + 1) * j0) :=
      hg_ode
    rw [hk_cast] at h1
    have h1' : t * (1 - t) * (4 * j2) =
        -((-1 / 2 + (m : ℝ) + ((d : ℝ) - 1) / 2 + 1 -
          (-1 / 2 + (m : ℝ) + ((d : ℝ) - 1) / 2 + γ + 2) * t) * (-2 * j1) +
        ((n : ℝ) - (m : ℝ)) * (((n : ℝ) - (m : ℝ)) +
          (-1 / 2 + (m : ℝ) + ((d : ℝ) - 1) / 2) + γ + 1) * j0) := by
      dsimp only [a] at h1; exact h1
    refine mul_right_cancel₀ (by positivity : (4 * t : ℝ) ≠ 0) ?_
    have h4t : (t * (1 - t) * (4 * j2 + 2 * (-2 * j1) * (r / t) + j0 * (r * (r - 1) / t ^ 2)) +
        ((d : ℝ) / 2 - (γ + (d : ℝ) / 2 + 1) * t) * (-2 * j1 + j0 * (r / t)) +
        (1 - t) / (4 * t) * (j0 * (-((m : ℝ) * ((m : ℝ) + (d : ℝ) - 2))))) * (4 * t) =
        4 * t * (t * (1 - t) * (4 * j2)) +
          4 * ((1 - t) * (2 * (-2 * j1) * r + j0 * (r * (r - 1) / t)) * t) +
          4 * t * (((d : ℝ) / 2 - (γ + (d : ℝ) / 2 + 1) * t) * (-2 * j1)) +
          4 * (((d : ℝ) / 2 - (γ + (d : ℝ) / 2 + 1) * t) * (j0 * r)) +
          (1 - t) * (j0 * (-((m : ℝ) * ((m : ℝ) + (d : ℝ) - 2)))) := by
      field_simp [ht_ne]; ring
    rw [h4t, h1']; dsimp only [r]; field_simp [ht_ne]; ring
  rw [surfaceParaboloidDiffOp_apply, hu_d1, hu_d2, hlb, surfaceBasisPolar_apply, hr1, hr2]
  change t * (1 - t) * ((4 * J.derivative.derivative.eval (1 - 2 * t) * t ^ r +
      2 * (-2 * J.derivative.eval (1 - 2 * t)) * (r * (t ^ r / t)) +
      g t * (r * (r - 1) * (t ^ r / t ^ 2))) * (Y : C(_, ℝ)) ξ) +
    ((d : ℝ) / 2 - (γ + (d : ℝ) / 2 + 1) * t) *
      ((-2 * J.derivative.eval (1 - 2 * t) * t ^ r + g t * (r * (t ^ r / t))) *
        (Y : C(_, ℝ)) ξ) +
    (1 - t) / (4 * t) * ((g t * t ^ r) * (-((m : ℝ) * ((m : ℝ) + (d : ℝ) - 2)) *
      (Y : C(_, ℝ)) ξ)) =
    surfaceEigenvalue d γ n m * (g t * t ^ r * (Y : C(_, ℝ)) ξ)
  linear_combination (t ^ r * (Y : C(_, ℝ)) ξ) * hcoeff

/-- Differential equation on `Set.Ioo (0 : ℝ) 1` for `surfaceBasisFun d (-1 / 2) γ Y n` composed
with `paraboloidSurfaceClamp`. -/
theorem surfaceBasisFun_pde_on_Ioo {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ) {m n : ℕ}
    (hmn : m ≤ n) (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    surfaceParaboloidDiffOp d γ
        (fun η s ↦ surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceClamp d η s)) ξ t =
      surfaceEigenvalue d γ n m *
        surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceMk d ξ t ⟨ht.1.le, ht.2.le⟩) := by
  have hd1_eq :
      deriv (fun s ↦ surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceClamp d ξ s)) =ᶠ[𝓝 t]
        deriv (surfaceBasisPolar d (-1 / 2) γ Y n ξ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    rw [paraboloidSurfaceClamp_of_mem_Icc d ξ ⟨hu.1.le, hu.2.le⟩,
      surfaceBasisPolar_eq_surfaceBasisFun (by omega) (-1 / 2) γ Y n ξ ⟨hu.1.le, hu.2.le⟩]
  have hsp : (fun η ↦ surfaceBasisFun d (-1 / 2) γ Y n (paraboloidSurfaceClamp d η t)) =
      fun η ↦ surfaceBasisPolar d (-1 / 2) γ Y n η t := by
    ext η; rw [paraboloidSurfaceClamp_of_mem_Icc d η ⟨ht.1.le, ht.2.le⟩,
      surfaceBasisPolar_eq_surfaceBasisFun (by omega) (-1 / 2) γ Y n η ⟨ht.1.le, ht.2.le⟩]
  rw [surfaceParaboloidDiffOp_apply, hd1_eq.self_of_nhds, hd1_eq.deriv_eq, hsp,
    ← surfaceParaboloidDiffOp_apply, surfaceBasis_pde hd hγ hmn Y ξ ht.1,
    surfaceBasisPolar_eq_surfaceBasisFun (by omega) (-1 / 2) γ Y n ξ ⟨ht.1.le, ht.2.le⟩]

/-- Distinct spherical-harmonic degrees `m₁ ≠ m₂` yield distinct eigenvalues
`surfaceEigenvalue d γ n m₁ ≠ surfaceEigenvalue d γ n m₂` for `2 ≤ d`, `-1 < γ`, `m₁ ≤ n`,
and `m₂ ≤ n`. -/
theorem surfaceEigenvalue_ne_of_ne {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ) {n m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (hne : m₁ ≠ m₂) :
    surfaceEigenvalue d γ n m₁ ≠ surfaceEigenvalue d γ n m₂ := by
  let _ := hm₁; let _ := hm₂
  have hn1 : 1 ≤ n := by omega
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_cast : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hfac : 0 < (n : ℝ) + (γ + (d : ℝ) - 1) / 2 := by linarith
  have hm_ne : (m₁ : ℝ) - (m₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  intro heq
  have hdiff : surfaceEigenvalue d γ n m₁ - surfaceEigenvalue d γ n m₂ =
      ((m₁ : ℝ) - (m₂ : ℝ)) * ((n : ℝ) + (γ + (d : ℝ) - 1) / 2) := by
    rw [surfaceEigenvalue_apply, surfaceEigenvalue_apply]; ring
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero hm_ne hfac.ne' hdiff.symm

end Papers.arxiv_2108_00247
