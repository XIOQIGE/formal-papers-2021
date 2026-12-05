module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07916.MinkowskiFrame
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Characterization of Soliton Solutions to the Curve Shortening Flow

This module defines the Curve Shortening Flow `\eqref{sysCSF}` and its soliton solutions on `Hyp2`,
introduces the Lie algebra generators `{A₁, A₂, A₃}` of `\mathfrak{o}_1(3)` and the explicit
one-parameter isometry families `M₁, M₂, M₃` (`\eqref{1.1}`) as well as the general exponential flow
`lorentzFlowOfVec`, proves Theorem `c2t1` (`soliton_iff_exists_vec`), and formalizes the Section 4
graph coordinate system `\eqref{ex1}` together with its concrete initial data witness.

## Main declarations

- `Papers.«arxiv-2101.07916».IsCSFSolution`, `Papers.«arxiv-2101.07916».IsCSFSoliton`: Curve
  Shortening Flow `\eqref{sysCSF}` and soliton definitions (Definition 2.1).
- `Papers.«arxiv-2101.07916».lieA1`, `Papers.«arxiv-2101.07916».lieA2`,
  `Papers.«arxiv-2101.07916».lieA3`, `Papers.«arxiv-2101.07916».lieGen`: basis of
  `\mathfrak{o}_1(3)` and infinitesimal generator `B(v)`.
- `Papers.«arxiv-2101.07916».lieM1`, `Papers.«arxiv-2101.07916».lieM2`,
  `Papers.«arxiv-2101.07916».lieM3`, `Papers.«arxiv-2101.07916».lorentzFlowOfVec`: explicit flows
  `\eqref{1.1}` and general one-parameter Lorentz subgroup.
- `Papers.«arxiv-2101.07916».soliton_iff_exists_vec` (Theorem `c2t1`): characterization of CSF
  solitons via `⟨T(s), v⟩_L = k(s)`.
- `Papers.«arxiv-2101.07916».hyp2GraphChart`, `Papers.«arxiv-2101.07916».chart_arcLength_eq`,
  `Papers.«arxiv-2101.07916».chart_curvature_eq`,
  `Papers.«arxiv-2101.07916».section4_fig7_initial_cond`: Section 4 graph coordinate ODEs
  `\eqref{ex1}` and Figure 7 initial condition.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916`), Section 2 (`\eqref{sysCSF}`
  at L134-L140, Definition at L142-L144, Theorem `\ref{c2t1}` at L155-L161), Section 3 (Proof of
  Theorem `\ref{c2t1}` at L172-L248), Section 4 (`\eqref{ex1}` at L890-L908, Figure 7 initial
  condition at L978-L986).

## Formalization notes

None for the definitions and statements in this file.
-/

open MeasureTheory Set Filter Topology NormedSpace
open scoped InnerProductSpace Manifold

namespace Papers.arxiv_2101_07916

open TauCeti

public noncomputable section

/-! ### Curve Shortening Flow, Solitons, and Lie Algebra `\mathfrak{o}_1(3)` -/

/-- A one-parameter family of curves `Xhat : ℝ → ℝ → Hyp2` (`(s, t) ↦ \hat{X}(s, t)`) is a
solution to the Curve Shortening Flow `\eqref{sysCSF}` with initial condition `X` on `I × J`. -/
def IsCSFSolution (X : ℝ → Hyp2) (Xhat : ℝ → ℝ → Hyp2) (I J : Set ℝ) : Prop :=
  IsArcLengthCurve X I ∧ IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
    (∀ t ∈ J, IsArcLengthCurve (fun s ↦ Xhat s t) I) ∧
    (∀ s ∈ I, Xhat s 0 = X s) ∧
    (∀ s ∈ I, ∀ t ∈ J,
      DifferentiableAt ℝ (fun τ ↦ (Xhat s τ : Minkowski3)) t ∧
      TauCeti.lorentzForm (deriv (fun τ ↦ (Xhat s τ : Minkowski3)) t)
        (normalVec (fun u ↦ Xhat u t) s) = geodesicCurv (fun u ↦ Xhat u t) s)

lemma isCSFSolution_def (X : ℝ → Hyp2) (Xhat : ℝ → ℝ → Hyp2) (I J : Set ℝ) :
    IsCSFSolution X Xhat I J =
      (IsArcLengthCurve X I ∧ IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
        (∀ t ∈ J, IsArcLengthCurve (fun s ↦ Xhat s t) I) ∧
        (∀ s ∈ I, Xhat s 0 = X s) ∧
        (∀ s ∈ I, ∀ t ∈ J,
          DifferentiableAt ℝ (fun τ ↦ (Xhat s τ : Minkowski3)) t ∧
          TauCeti.lorentzForm (deriv (fun τ ↦ (Xhat s τ : Minkowski3)) t)
            (normalVec (fun u ↦ Xhat u t) s) = geodesicCurv (fun u ↦ Xhat u t) s)) := by rfl

/-- An arc-length curve `X : I → ℍ²` is a **soliton solution to the CSF** if there is a
differentiable 1-parameter family of isometries `M : J → O₁⁺(3)` with `M(0) = 1` such that
`Xhat(s, t) = M(t) X(s)` solves the Curve Shortening Flow with initial condition `X`. -/
def IsCSFSoliton (X : ℝ → Hyp2) (I : Set ℝ) : Prop :=
  ∃ (J : Set ℝ) (M : ℝ → TauCeti.Mostow.LorentzGroup 1),
    M 0 = 1 ∧
    DifferentiableOn ℝ (fun t ↦ (M t).toContinuousLinearEquiv.toContinuousLinearMap) J ∧
    IsCSFSolution X (fun s t ↦ hyperboloidMapLorentz (M t) (X s)) I J

lemma isCSFSoliton_def (X : ℝ → Hyp2) (I : Set ℝ) :
    IsCSFSoliton X I =
      (∃ (J : Set ℝ) (M : ℝ → TauCeti.Mostow.LorentzGroup 1),
        M 0 = 1 ∧
        DifferentiableOn ℝ (fun t ↦ (M t).toContinuousLinearEquiv.toContinuousLinearMap) J ∧
        IsCSFSolution X (fun s t ↦ hyperboloidMapLorentz (M t) (X s)) I J) := by rfl

/-- First Lie algebra generator `A₁` of `\mathfrak{o}_1(3)`: spatial rotation in `(x₂, x₃)`. -/
def lieA1 : Minkowski3 →L[ℝ] Minkowski3 :=
  ContinuousLinearMap.mk
    { toFun := fun v ↦ mkMinkowski3 0 (v.2 1) (-v.2 0)
      map_add' := fun u v ↦ by
        apply minkowski3_ext
        · simp
        · simp
        · simp only [mkMinkowski3_snd_one, Prod.snd_add, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        apply minkowski3_ext
        · simp
        · simp
        · simp only [mkMinkowski3_snd_one, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
    (minkowski3Equiv.symm.continuous.comp (continuous_const.prodMk
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).prodMk
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).neg))))

@[simp]
theorem lieA1_apply (v : Minkowski3) :
    lieA1 v = mkMinkowski3 0 (v.2 1) (-v.2 0) := by rfl

/-- Second Lie algebra generator `A₂` of `\mathfrak{o}_1(3)`: parabolic generator. -/
def lieA2 : Minkowski3 →L[ℝ] Minkowski3 :=
  ContinuousLinearMap.mk
    { toFun := fun v ↦ mkMinkowski3 (v.2 1) (v.2 1) (v.1 - v.2 0)
      map_add' := fun u v ↦ by
        apply minkowski3_ext
        · simp
        · simp
        · simp only [mkMinkowski3_snd_one, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        apply minkowski3_ext
        · simp
        · simp
        · simp only [mkMinkowski3_snd_one, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring }
    (minkowski3Equiv.symm.continuous.comp
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).prodMk
        (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).prodMk
          (continuous_fst.sub
            ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd)))))

@[simp]
theorem lieA2_apply (v : Minkowski3) :
    lieA2 v = mkMinkowski3 (v.2 1) (v.2 1) (v.1 - v.2 0) := by rfl

/-- Third Lie algebra generator `A₃` of `\mathfrak{o}_1(3)`: hyperbolic boost in `(x₁, x₂)`. -/
def lieA3 : Minkowski3 →L[ℝ] Minkowski3 :=
  ContinuousLinearMap.mk
    { toFun := fun v ↦ mkMinkowski3 (v.2 0) v.1 0
      map_add' := fun u v ↦ by apply minkowski3_ext <;> simp
      map_smul' := fun c u ↦ by apply minkowski3_ext <;> simp }
    (minkowski3Equiv.symm.continuous.comp
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).prodMk
        (continuous_fst.prodMk continuous_const)))

@[simp]
theorem lieA3_apply (v : Minkowski3) :
    lieA3 v = mkMinkowski3 (v.2 0) v.1 0 := by rfl

/-- Any Lorentz skew-adjoint operator `L` (`⟨L u, w⟩_L + ⟨u, L w⟩_L = 0`) is a linear combination
`c₁ A₁ + c₂ A₂ + c₃ A₃` of the basis `{A₁, A₂, A₃}` of `\mathfrak{o}_1(3)`. -/
theorem exists_coeffs_of_skewLorentz (L : Minkowski3 →ₗ[ℝ] Minkowski3)
    (hL : ∀ u w, TauCeti.lorentzForm (L u) w + TauCeti.lorentzForm u (L w) = 0) :
    ∃ c₁ c₂ c₃ : ℝ,
      ∀ u : Minkowski3, L u = c₁ • lieA1 u + c₂ • lieA2 u + c₃ • lieA3 u := by
  let e0 := mkMinkowski3 1 0 0
  let e1 := mkMinkowski3 0 1 0
  let e2 := mkMinkowski3 0 0 1
  have h00 : (L e0).1 = 0 := by
    have h := hL e0 e0
    simp only [lorentzForm_minkowski3, e0, mkMinkowski3_fst, mkMinkowski3_snd_zero,
      mkMinkowski3_snd_one, mul_one, mul_zero, add_zero] at h
    linarith
  have h11 : (L e1).2 0 = 0 := by
    have h := hL e1 e1
    simp only [lorentzForm_minkowski3, e1, mkMinkowski3_fst, mkMinkowski3_snd_zero,
      mkMinkowski3_snd_one, mul_zero, neg_zero, zero_add, mul_one, add_zero] at h
    linarith
  have h22 : (L e2).2 1 = 0 := by
    have h := hL e2 e2
    simp only [lorentzForm_minkowski3, e2, mkMinkowski3_fst, mkMinkowski3_snd_zero,
      mkMinkowski3_snd_one, mul_zero, neg_zero, zero_add, add_zero, mul_one] at h
    linarith
  have h01 : (L e0).2 0 = (L e1).1 := by
    have h := hL e0 e1
    simp only [lorentzForm_minkowski3, e0, e1, mkMinkowski3_fst, mkMinkowski3_snd_zero,
      mkMinkowski3_snd_one, mul_zero, mul_one, neg_zero, zero_add, add_zero] at h
    linarith
  have h02 : (L e0).2 1 = (L e2).1 := by
    have h := hL e0 e2
    simp only [lorentzForm_minkowski3, e0, e2, mkMinkowski3_fst, mkMinkowski3_snd_zero,
      mkMinkowski3_snd_one, mul_zero, mul_one, neg_zero, zero_add, add_zero] at h
    linarith
  have h12 : (L e1).2 1 = -((L e2).2 0) := by
    have h := hL e1 e2
    simp only [lorentzForm_minkowski3, e1, e2, mkMinkowski3_fst, mkMinkowski3_snd_zero,
      mkMinkowski3_snd_one, mul_zero, neg_zero, zero_add, add_zero, mul_one] at h
    linarith
  refine ⟨(L e2).2 0 - (L e2).1, (L e2).1, (L e1).1, fun u ↦ ?_⟩
  have hu : u = u.1 • e0 + u.2 0 • e1 + u.2 1 • e2 := by
    apply minkowski3_ext <;> simp [e0, e1, e2]
  conv_lhs => rw [hu]
  simp only [map_add, map_smul]
  apply minkowski3_ext
  · simp [e0, e1, e2, h00]; ring
  · simp [e0, e1, e2, h01, h11]; ring
  · simp [e0, e1, e2, h02, h12, h22]; ring

/-- Fundamental Lie algebra bracket/curvature identity for `A₁, A₂, A₃`:
`⟨(c₁ A₁ + c₂ A₂ + c₃ A₃) X, N⟩_L = -⟨X ×_L N, (c₁ + c₂, c₂, -c₃)⟩_L`. -/
theorem lorentzForm_lieComb_eq (c₁ c₂ c₃ : ℝ) (X N : Minkowski3) :
    TauCeti.lorentzForm (c₁ • lieA1 X + c₂ • lieA2 X + c₃ • lieA3 X) N =
      -TauCeti.lorentzForm (TauCeti.Hyperboloid.lorentzCross X N)
        (mkMinkowski3 (c₁ + c₂) c₂ (-c₃)) := by
  simp only [lorentzForm_minkowski3, lorentzCross_eq_mkMinkowski3, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lieA1_apply,
    lieA2_apply, lieA3_apply, mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
  ring

/-- The infinitesimal generator `B(v) ∈ \mathfrak{o}_1(3)` associated to `v ∈ ℝ_1^3`. -/
def lieGen (v : Minkowski3) : Minkowski3 →L[ℝ] Minkowski3 :=
  (v.1 - v.2 0) • lieA1 + v.2 0 • lieA2 - v.2 1 • lieA3

lemma lieGen_def (v : Minkowski3) :
    lieGen v = (v.1 - v.2 0) • lieA1 + v.2 0 • lieA2 - v.2 1 • lieA3 := by rfl

@[simp]
theorem lieGen_apply (v u : Minkowski3) :
    lieGen v u = (v.1 - v.2 0) • lieA1 u + v.2 0 • lieA2 u - v.2 1 • lieA3 u := by
  simp [lieGen_def]

/-- `lieGen v` is Lorentz skew-adjoint for every `v : Minkowski3`. -/
theorem lorentzForm_lieGen_skew (v u w : Minkowski3) :
    TauCeti.lorentzForm (lieGen v u) w + TauCeti.lorentzForm u (lieGen v w) = 0 := by
  simp only [lieGen_apply, lorentzForm_minkowski3, lieA1_apply, lieA2_apply, lieA3_apply,
    Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkMinkowski3_fst,
    mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
  ring

/-- Curvature identity for `lieGen v`: `⟨B(v) X, N⟩_L = -⟨X ×_L N, v⟩_L`. -/
theorem lorentzForm_lieGen_eq (v X N : Minkowski3) :
    TauCeti.lorentzForm (lieGen v X) N =
      -TauCeti.lorentzForm (TauCeti.Hyperboloid.lorentzCross X N) v := by
  have h := lorentzForm_lieComb_eq (v.1 - v.2 0) (v.2 0) (-v.2 1) X N
  have hv : mkMinkowski3 (v.1 - v.2 0 + v.2 0) (v.2 0) (-(-v.2 1)) = v := by
    apply minkowski3_ext <;> simp
  rw [hv] at h
  have hl : (v.1 - v.2 0) • lieA1 X + v.2 0 • lieA2 X + (-v.2 1) • lieA3 X = lieGen v X := by
    simp [lieGen_apply, sub_eq_add_neg, neg_smul]
  rwa [hl] at h

/-- First explicit 1-parameter isometry family `M₁(t)` from `\eqref{1.1}` (rotation). -/
def lieM1 (θ : ℝ) : TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv :=
    { toFun := fun v ↦ mkMinkowski3 v.1
        (Real.cos θ * v.2 0 + Real.sin θ * v.2 1)
        (-Real.sin θ * v.2 0 + Real.cos θ * v.2 1)
      invFun := fun v ↦ mkMinkowski3 v.1
        (Real.cos θ * v.2 0 - Real.sin θ * v.2 1)
        (Real.sin θ * v.2 0 + Real.cos θ * v.2 1)
      left_inv := fun v ↦ by
        apply minkowski3_ext
        · simp
        · simp only [mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
          have h := Real.cos_sq_add_sin_sq θ; linear_combination v.2 0 * h
        · simp only [mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
          have h := Real.cos_sq_add_sin_sq θ; linear_combination v.2 1 * h
      right_inv := fun v ↦ by
        apply minkowski3_ext
        · simp
        · simp only [mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
          have h := Real.cos_sq_add_sin_sq θ; linear_combination v.2 0 * h
        · simp only [mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
          have h := Real.cos_sq_add_sin_sq θ; linear_combination v.2 1 * h
      map_add' := fun u v ↦ by
        apply minkowski3_ext
        · simp
        · simp only [mkMinkowski3_snd_zero, Prod.snd_add, PiLp.add_apply]; ring
        · simp only [mkMinkowski3_snd_one, Prod.snd_add, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        apply minkowski3_ext
        · simp
        · simp only [mkMinkowski3_snd_zero, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring
        · simp only [mkMinkowski3_snd_one, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
  map_lorentzForm' u v := by
    rw [lorentzForm_minkowski3, lorentzForm_minkowski3]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    have h := Real.cos_sq_add_sin_sq θ
    linear_combination (u.2 0 * v.2 0 + u.2 1 * v.2 1) * h
  time_pos' := by simp

/-- Second explicit 1-parameter isometry family `M₂(t)` from `\eqref{1.1}` (parabolic). -/
def lieM2 (θ : ℝ) : TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv :=
    { toFun := fun v ↦ mkMinkowski3
        ((1 + θ ^ 2 / 2) * v.1 - (θ ^ 2 / 2) * v.2 0 + θ * v.2 1)
        ((θ ^ 2 / 2) * v.1 + (1 - θ ^ 2 / 2) * v.2 0 + θ * v.2 1)
        (θ * v.1 - θ * v.2 0 + v.2 1)
      invFun := fun v ↦ mkMinkowski3
        ((1 + θ ^ 2 / 2) * v.1 - (θ ^ 2 / 2) * v.2 0 - θ * v.2 1)
        ((θ ^ 2 / 2) * v.1 + (1 - θ ^ 2 / 2) * v.2 0 - θ * v.2 1)
        (-θ * v.1 + θ * v.2 0 + v.2 1)
      left_inv := fun v ↦ by
        apply minkowski3_ext <;>
          (simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]; ring)
      right_inv := fun v ↦ by
        apply minkowski3_ext <;>
          (simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]; ring)
      map_add' := fun u v ↦ by
        apply minkowski3_ext <;>
          (simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
            Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)
      map_smul' := fun c u ↦ by
        apply minkowski3_ext <;>
          (simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
            Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
  map_lorentzForm' u v := by
    rw [lorentzForm_minkowski3, lorentzForm_minkowski3]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    ring
  time_pos' := by
    change 0 < (1 + θ ^ 2 / 2) * 1 - θ ^ 2 / 2 * (0 : EuclideanSpace ℝ (Fin 2)) 0 +
      θ * (0 : EuclideanSpace ℝ (Fin 2)) 1
    simp only [PiLp.zero_apply, mul_one, mul_zero, sub_zero, add_zero]
    positivity

@[simp]
theorem lieM1_apply (θ : ℝ) (v : Minkowski3) :
    lieM1 θ v = mkMinkowski3 v.1
      (Real.cos θ * v.2 0 + Real.sin θ * v.2 1)
      (-Real.sin θ * v.2 0 + Real.cos θ * v.2 1) := by rfl

@[simp]
theorem lieM2_apply (θ : ℝ) (v : Minkowski3) :
    lieM2 θ v = mkMinkowski3
      ((1 + θ ^ 2 / 2) * v.1 - (θ ^ 2 / 2) * v.2 0 + θ * v.2 1)
      ((θ ^ 2 / 2) * v.1 + (1 - θ ^ 2 / 2) * v.2 0 + θ * v.2 1)
      (θ * v.1 - θ * v.2 0 + v.2 1) := by rfl

/-- Third explicit 1-parameter isometry family `M₃(t)` from `\eqref{1.1}` (hyperbolic boost). -/
def lieM3 (θ : ℝ) : TauCeti.Mostow.LorentzGroup 1 :=
  TauCeti.Mostow.LorentzGroup.boost θ

@[simp]
theorem lieM3_apply (θ : ℝ) (v : Minkowski3) :
    lieM3 θ v = mkMinkowski3
      (Real.cosh θ * v.1 + Real.sinh θ * v.2 0)
      (Real.sinh θ * v.1 + Real.cosh θ * v.2 0) (v.2 1) := by
  have h := TauCeti.Mostow.LorentzGroup.boost_apply (m := 1) θ v.1 v.2
  rw [Prod.eta] at h
  change TauCeti.Mostow.LorentzGroup.boost θ v = _
  rw [h]
  apply minkowski3_ext
  · simp
  · simp
  · simpa using TauCeti.Mostow.hypConsCLM_succ (m := 1)
      (Real.sinh θ * v.1 + Real.cosh θ * v.2 0) (TauCeti.Mostow.hypTailCLM 1 v.2) 0

theorem lieM1_zero : lieM1 0 = 1 := by
  apply TauCeti.Mostow.LorentzGroup.ext
  refine LinearEquiv.ext fun v ↦ ?_
  change lieM1 0 v = (1 : TauCeti.Mostow.LorentzGroup 1) v
  apply minkowski3_ext <;> simp

theorem lieM2_zero : lieM2 0 = 1 := by
  apply TauCeti.Mostow.LorentzGroup.ext
  refine LinearEquiv.ext fun v ↦ ?_
  change lieM2 0 v = (1 : TauCeti.Mostow.LorentzGroup 1) v
  apply minkowski3_ext <;> simp

theorem lieM3_zero : lieM3 0 = 1 :=
  TauCeti.Mostow.LorentzGroup.boost_zero

theorem hasDerivAt_lieM1_apply (a : ℝ) (x : Minkowski3) (t : ℝ) :
    HasDerivAt (fun τ ↦ lieM1 (a * τ) x) (a • lieM1 (a * t) (lieA1 x)) t := by
  rw [hasDerivAt_minkowski3_iff]
  have hf : HasDerivAt (fun τ ↦ a * τ) a t := by simpa using (hasDerivAt_id' t).const_mul a
  refine ⟨?_, ?_, ?_⟩
  · simpa using hasDerivAt_const t x.1
  · have hcos := (Real.hasDerivAt_cos (a * t)).comp t hf
    have hsin := (Real.hasDerivAt_sin (a * t)).comp t hf
    have hc := (hcos.mul_const (x.2 0)).add (hsin.mul_const (x.2 1))
    refine hc.congr_deriv ?_
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, lieM1_apply, lieA1_apply,
      mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    ring
  · have hcos := (Real.hasDerivAt_cos (a * t)).comp t hf
    have hsin := (Real.hasDerivAt_sin (a * t)).comp t hf
    have hc := (hsin.neg.mul_const (x.2 0)).add (hcos.mul_const (x.2 1))
    refine hc.congr_deriv ?_
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, lieM1_apply, lieA1_apply,
      mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    ring

theorem hasDerivAt_lieM2_apply (a : ℝ) (x : Minkowski3) (t : ℝ) :
    HasDerivAt (fun τ ↦ lieM2 (a * τ) x) (a • lieM2 (a * t) (lieA2 x)) t := by
  rw [hasDerivAt_minkowski3_iff]
  have hf : HasDerivAt (fun τ ↦ a * τ) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have hf2 : HasDerivAt (fun τ ↦ (a * τ) ^ 2 / 2) (a * (a * t)) t := by
    have h := (hf.pow 2).div_const 2
    refine h.congr_deriv ?_; ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ((hasDerivAt_const t (1 : ℝ)).add hf2).mul_const x.1
    have h2 := hf2.mul_const (x.2 0)
    have h3 := hf.mul_const (x.2 1)
    refine ((h1.sub h2).add h3).congr_deriv ?_
    simp only [Prod.smul_fst, smul_eq_mul, lieM2_apply, lieA2_apply,
      mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    ring
  · have h1 := hf2.mul_const x.1
    have h2 := ((hasDerivAt_const t (1 : ℝ)).sub hf2).mul_const (x.2 0)
    have h3 := hf.mul_const (x.2 1)
    refine ((h1.add h2).add h3).congr_deriv ?_
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, lieM2_apply, lieA2_apply,
      mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    ring
  · have h1 := hf.mul_const x.1
    have h2 := hf.mul_const (x.2 0)
    have h3 := hasDerivAt_const t (x.2 1)
    refine ((h1.sub h2).add h3).congr_deriv ?_
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, lieM2_apply, lieA2_apply,
      mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    ring

theorem hasDerivAt_lieM3_apply (a : ℝ) (x : Minkowski3) (t : ℝ) :
    HasDerivAt (fun τ ↦ lieM3 (a * τ) x) (a • lieM3 (a * t) (lieA3 x)) t := by
  have heq : (fun τ ↦ lieM3 (a * τ) x) = fun τ ↦
      mkMinkowski3 (Real.cosh (a * τ) * x.1 + Real.sinh (a * τ) * x.2 0)
        (Real.sinh (a * τ) * x.1 + Real.cosh (a * τ) * x.2 0) (x.2 1) :=
    funext fun τ ↦ lieM3_apply (a * τ) x
  rw [heq, hasDerivAt_minkowski3_iff]
  have hf : HasDerivAt (fun τ ↦ a * τ) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have hch := (Real.hasDerivAt_cosh (a * t)).comp t hf
  have hsh := (Real.hasDerivAt_sinh (a * t)).comp t hf
  refine ⟨?_, ?_, ?_⟩
  · refine ((hch.mul_const x.1).add (hsh.mul_const (x.2 0))).congr_deriv ?_
    simp only [Prod.smul_fst, smul_eq_mul, lieM3_apply, lieA3_apply,
      mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    ring
  · refine ((hsh.mul_const x.1).add (hch.mul_const (x.2 0))).congr_deriv ?_
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, lieM3_apply, lieA3_apply,
      mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    ring
  · simp only [mkMinkowski3_snd_one, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
      lieM3_apply, lieA3_apply, mul_zero]
    exact hasDerivAt_const t (x.2 1)

/-- The 1-parameter subgroup `t ↦ exp(t • lieGen v)` inside `LorentzGroup 1`. -/
noncomputable def lorentzFlowOfVec (v : Minkowski3) (t : ℝ) : TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv := (ContinuousLinearMap.expEquiv (t • lieGen v)).toLinearEquiv
  map_lorentzForm' u w := by
    let φ : ℝ → ℝ := fun r ↦
      TauCeti.lorentzForm (exp (r • lieGen v) u) (exp (r • lieGen v) w)
    have hφ_deriv : ∀ r : ℝ, HasDerivAt φ 0 r := fun r ↦ by
      have hdu : HasDerivAt (fun τ ↦ exp (τ • lieGen v) u)
          (lieGen v (exp (r • lieGen v) u)) r := by
        have h := (hasDerivAt_exp_smul_const' (lieGen v) r).clm_apply (hasDerivAt_const r u)
        exact h.congr_deriv (by rw [_root_.mul_apply_eq_comp, map_zero, add_zero])
      have hdw : HasDerivAt (fun τ ↦ exp (τ • lieGen v) w)
          (lieGen v (exp (r • lieGen v) w)) r := by
        have h := (hasDerivAt_exp_smul_const' (lieGen v) r).clm_apply (hasDerivAt_const r w)
        exact h.congr_deriv (by rw [_root_.mul_apply_eq_comp, map_zero, add_zero])
      have hd := hasDerivAt_lorentzForm hdu hdw
      rwa [lorentzForm_lieGen_skew v (exp (r • lieGen v) u) (exp (r • lieGen v) w)] at hd
    have hconst : φ t = φ 0 :=
      is_const_of_deriv_eq_zero (fun r ↦ (hφ_deriv r).differentiableAt)
        (fun r ↦ (hφ_deriv r).deriv) t 0
    simpa [φ] using hconst
  time_pos' := by
    let e0 : Minkowski3 := (1, 0)
    let ψ : ℝ → ℝ := fun r ↦ (exp (r • lieGen v) e0).1
    have hψ_cont : Continuous ψ := by
      exact continuous_fst.comp
        ((differentiable_exp_smul_const ℝ (lieGen v)).continuous.clm_apply continuous_const)
    have hψ_sq : ∀ r : ℝ, TauCeti.lorentzForm (exp (r • lieGen v) e0)
        (exp (r • lieGen v) e0) = -1 := by
      intro r
      let φ : ℝ → ℝ := fun τ ↦
        TauCeti.lorentzForm (exp (τ • lieGen v) e0) (exp (τ • lieGen v) e0)
      have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ 0 τ := fun τ ↦ by
        have hdu : HasDerivAt (fun s ↦ exp (s • lieGen v) e0)
            (lieGen v (exp (τ • lieGen v) e0)) τ := by
          have h := (hasDerivAt_exp_smul_const' (lieGen v) τ).clm_apply (hasDerivAt_const τ e0)
          exact h.congr_deriv (by rw [_root_.mul_apply_eq_comp, map_zero, add_zero])
        have hd := hasDerivAt_lorentzForm hdu hdu
        rwa [lorentzForm_lieGen_skew] at hd
      have hconst : φ r = φ 0 :=
        is_const_of_deriv_eq_zero (fun τ ↦ (hφ_deriv τ).differentiableAt)
          (fun τ ↦ (hφ_deriv τ).deriv) r 0
      simpa [φ, e0, lorentzForm_minkowski3] using hconst
    have hψ_ne : ∀ r : ℝ, ψ r ≠ 0 := by
      intro r hr
      have h := hψ_sq r
      rw [TauCeti.lorentzForm_apply, show (exp (r • lieGen v) e0).1 = ψ r from rfl, hr,
        zero_mul, sub_zero] at h
      linarith [real_inner_self_nonneg (x := (exp (r • lieGen v) e0).2)]
    have hψ0 : ψ 0 = 1 := by simp [ψ, e0]
    by_contra hle
    push Not at hle
    have hle' : ψ t ≤ 0 := by simpa [ψ, e0] using hle
    have hivt : (0 : ℝ) ∈ ψ '' uIcc 0 t := by
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t]
        have hmem0 : (0 : ℝ) ∈ Icc (ψ t) (ψ 0) := ⟨hle', by linarith⟩
        exact intermediate_value_Icc' h0t hψ_cont.continuousOn hmem0
      · rw [uIcc_of_ge ht0]
        have hmem0 : (0 : ℝ) ∈ Icc (ψ t) (ψ 0) := ⟨hle', by linarith⟩
        exact intermediate_value_Icc ht0 hψ_cont.continuousOn hmem0
    obtain ⟨r, -, hr0⟩ := hivt
    exact hψ_ne r hr0

@[simp]
theorem lorentzFlowOfVec_apply (v : Minkowski3) (t : ℝ) (u : Minkowski3) :
    lorentzFlowOfVec v t u = exp (t • lieGen v) u := by
  dsimp [lorentzFlowOfVec]
  exact ContinuousLinearMap.expEquiv_apply (t • lieGen v) u

@[simp]
theorem lorentzFlowOfVec_zero (v : Minkowski3) : lorentzFlowOfVec v 0 = 1 := by
  apply TauCeti.Mostow.LorentzGroup.ext
  refine LinearEquiv.ext fun u ↦ ?_
  change lorentzFlowOfVec v 0 u = (1 : TauCeti.Mostow.LorentzGroup 1) u
  simp

theorem differentiable_lorentzFlowOfVec (v : Minkowski3) :
    Differentiable ℝ
      (fun t ↦ (lorentzFlowOfVec v t).toContinuousLinearEquiv.toContinuousLinearMap) := by
  have heq : (fun t ↦ (lorentzFlowOfVec v t).toContinuousLinearEquiv.toContinuousLinearMap) =
      fun t ↦ exp (t • lieGen v) := by
    funext t
    apply ContinuousLinearMap.ext
    intro u
    exact (congrArg (fun f : Minkowski3 → Minkowski3 ↦ f u)
      (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv (lorentzFlowOfVec v t))).trans
      (lorentzFlowOfVec_apply v t u)
  rw [heq]
  exact fun t ↦ (hasDerivAt_exp_smul_const (lieGen v) t).differentiableAt

theorem hasDerivAt_lorentzFlowOfVec_apply (v x : Minkowski3) (t : ℝ) :
    HasDerivAt (fun τ ↦ lorentzFlowOfVec v τ x) (lorentzFlowOfVec v t (lieGen v x)) t := by
  have heq : (fun τ ↦ lorentzFlowOfVec v τ x) = fun τ ↦ exp (τ • lieGen v) x :=
    funext fun τ ↦ lorentzFlowOfVec_apply v τ x
  rw [heq, lorentzFlowOfVec_apply]
  have hd := (hasDerivAt_exp_smul_const (lieGen v) t).clm_apply (hasDerivAt_const t x)
  exact hd.congr_deriv (by rw [_root_.mul_apply_eq_comp, map_zero, add_zero])

/-! ### Theorem `c2t1`: Characterization of CSF Solitons -/

/-- **Theorem `\ref{c2t1}` (da Silva & Tenenblat, 2021)**: A regular arc-length curve `X : I → ℍ²`
is a soliton solution to the Curve Shortening Flow if and only if there exists a nonzero vector
`v ∈ ℝ_1^3 \ {0}` such that `k(s) = ⟨T(s), v⟩_L` for all `s ∈ I`. -/
theorem soliton_iff_exists_vec {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I) :
    IsCSFSoliton X I ↔
      ∃ v : Minkowski3, v ≠ 0 ∧
        ∀ s ∈ I, TauCeti.lorentzForm (tangentVec X s) v = geodesicCurv X s := by
  constructor
  · rintro ⟨J, M, hM0, hMd, -, hJopen, hJconv, hJ0, _, _, hcsf⟩
    have hd0 := (hMd 0 hJ0).differentiableAt (hJopen.mem_nhds hJ0)
    let L : Minkowski3 →L[ℝ] Minkowski3 :=
      deriv (fun t ↦ (M t).toContinuousLinearEquiv.toContinuousLinearMap) 0
    have hL_skew : ∀ u w, TauCeti.lorentzForm (L u) w + TauCeti.lorentzForm u (L w) = 0 := by
      intro u w
      have hMeq : ∀ z : Minkowski3, (fun t ↦ M t z) =
          fun t ↦ (M t).toContinuousLinearEquiv.toContinuousLinearMap z := fun z ↦ by
        funext t
        exact congrArg (fun f : Minkowski3 → Minkowski3 ↦ f z)
          (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv (M t)).symm
      have hdu : HasDerivAt (fun t ↦ M t u) (L u) 0 := by
        rw [hMeq u]
        exact (hd0.hasDerivAt.clm_apply (hasDerivAt_const 0 u)).congr_deriv
          (by rw [map_zero, add_zero])
      have hdw : HasDerivAt (fun t ↦ M t w) (L w) 0 := by
        rw [hMeq w]
        exact (hd0.hasDerivAt.clm_apply (hasDerivAt_const 0 w)).congr_deriv
          (by rw [map_zero, add_zero])
      have hd := hasDerivAt_lorentzForm hdu hdw
      have hev : (fun t ↦ TauCeti.lorentzForm (M t u) (M t w)) =
          fun _ ↦ TauCeti.lorentzForm u w :=
        funext fun t ↦ (M t).map_lorentzForm u w
      have h0 := hd.unique ((hasDerivAt_const 0 (TauCeti.lorentzForm u w)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by rw [hev]))
      simpa [hM0, TauCeti.Mostow.LorentzGroup.one_apply] using h0
    obtain ⟨c₁, c₂, c₃, hL_eq⟩ := exists_coeffs_of_skewLorentz L.toLinearMap hL_skew
    let v0 : Minkowski3 := mkMinkowski3 (c₁ + c₂) c₂ (-c₃)
    have hk_eq : ∀ s ∈ I, geodesicCurv X s = TauCeti.lorentzForm (tangentVec X s) v0 := by
      intro s hs
      obtain ⟨_, hcsf0⟩ := hcsf s hs 0 hJ0
      have hmap_eq : (fun t ↦ ((hyperboloidMapLorentz (M t) (X s) : Hyp2) : Minkowski3)) =
          fun t ↦ (M t).toContinuousLinearEquiv.toContinuousLinearMap (X s : Minkowski3) := by
        funext t
        exact (coe_hyperboloidMapLorentz (M t) (X s)).trans
          (congrArg (fun f : Minkowski3 → Minkowski3 ↦ f (X s : Minkowski3))
            (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv (M t)).symm)
      have hdX : HasDerivAt (fun t ↦ ((hyperboloidMapLorentz (M t) (X s) : Hyp2) : Minkowski3))
          (L (X s : Minkowski3)) 0 := by
        rw [hmap_eq]
        exact (hd0.hasDerivAt.clm_apply (hasDerivAt_const 0 (X s : Minkowski3))).congr_deriv
          (by rw [map_zero, add_zero])
      have hdet0 : lorentzDet (M 0).toLinearEquiv.toLinearMap = 1 :=
        lorentzGroup_det_eq_one_of_continuousOn hJconv hJ0 hM0 hMd.continuousOn hJ0
      have hsub := hX.comp_lorentzGroup (M 0) hdet0
      have hN0 : normalVec (fun u ↦ hyperboloidMapLorentz (M 0) (X u)) s = normalVec X s := by
        rw [hsub.2.2.1 s hs, hM0, TauCeti.Mostow.LorentzGroup.one_apply]
      have hk0 : geodesicCurv (fun u ↦ hyperboloidMapLorentz (M 0) (X u)) s = geodesicCurv X s := by
        rw [hsub.2.2.2 s hs]
      rw [hdX.deriv, hN0, hk0] at hcsf0
      have hLX : L (X s : Minkowski3) =
          c₁ • lieA1 (X s : Minkowski3) + c₂ • lieA2 (X s : Minkowski3) +
            c₃ • lieA3 (X s : Minkowski3) := hL_eq (X s : Minkowski3)
      rw [← hcsf0, hLX, lorentzForm_lieComb_eq,
        hX.lorentzCross_self_normalVec hs, map_neg, neg_apply, neg_neg]
    by_cases hv0 : v0 = 0
    · obtain ⟨s₀, hs₀⟩ := hX.nonempty
      refine ⟨normalVec X s₀, ?_, fun s hs ↦ ?_⟩
      · intro h0
        have h1 := hX.lorentzForm_normalVec_self hs₀
        rw [h0] at h1
        simp only [map_zero] at h1
        norm_num at h1
      · have hk_zero : ∀ r ∈ I, geodesicCurv X r = 0 := fun r hr ↦ by
          rw [hk_eq r hr, hv0, map_zero]
        have hN_diff : DifferentiableOn ℝ (normalVec X) I := fun x hx ↦
          (frenet_normal_deriv hX hx).differentiableAt.differentiableWithinAt
        have hN_const : ∀ r ∈ I, normalVec X r = normalVec X s₀ := fun r hr ↦
          hX.convex.is_const_of_fderivWithin_eq_zero hN_diff (fun x hx ↦ by
            have hd := frenet_normal_deriv hX hx
            rw [hk_zero x hx, neg_zero, zero_smul] at hd
            rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hX.isOpen.uniqueDiffWithinAt hx)]
            simp) hr hs₀
        rw [hk_zero s hs, ← hN_const s hs, lorentzForm_tangentVec_normalVec]
    · exact ⟨v0, hv0, fun s hs ↦ (hk_eq s hs).symm⟩
  · rintro ⟨v, _, hv⟩
    refine ⟨univ, lorentzFlowOfVec v, lorentzFlowOfVec_zero v,
      (differentiable_lorentzFlowOfVec v).differentiableOn, ?_⟩
    refine ⟨hX, isOpen_univ, convex_univ, mem_univ 0, fun t _ ↦ ?_, fun s _ ↦ ?_, fun s hs t _ ↦ ?_⟩
    · have hdet : lorentzDet (lorentzFlowOfVec v t).toLinearEquiv.toLinearMap = 1 :=
        lorentzGroup_det_eq_one_of_continuousOn convex_univ (mem_univ 0) (lorentzFlowOfVec_zero v)
          (differentiable_lorentzFlowOfVec v).continuous.continuousOn (mem_univ t)
      exact (hX.comp_lorentzGroup (lorentzFlowOfVec v t) hdet).1
    · exact Subtype.ext (by
        rw [coe_hyperboloidMapLorentz, lorentzFlowOfVec_zero,
          TauCeti.Mostow.LorentzGroup.one_apply])
    · have hd := hasDerivAt_lorentzFlowOfVec_apply v (X s : Minkowski3) t
      have hmap_eq : (fun τ ↦ ((hyperboloidMapLorentz (lorentzFlowOfVec v τ) (X s) : Hyp2) :
          Minkowski3)) = fun τ ↦ lorentzFlowOfVec v τ (X s : Minkowski3) := by
        funext τ; exact coe_hyperboloidMapLorentz (lorentzFlowOfVec v τ) (X s)
      rw [← hmap_eq] at hd
      have hdet : lorentzDet (lorentzFlowOfVec v t).toLinearEquiv.toLinearMap = 1 :=
        lorentzGroup_det_eq_one_of_continuousOn convex_univ (mem_univ 0) (lorentzFlowOfVec_zero v)
          (differentiable_lorentzFlowOfVec v).continuous.continuousOn (mem_univ t)
      have hcomp := hX.comp_lorentzGroup (lorentzFlowOfVec v t) hdet
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv, hcomp.2.2.1 s hs, hcomp.2.2.2 s hs,
        (lorentzFlowOfVec v t).map_lorentzForm, lorentzForm_lieGen_eq,
        hX.lorentzCross_self_normalVec hs, map_neg, neg_apply, neg_neg, hv s hs]

/-! ### Section 4 Graph Coordinate ODEs `\eqref{ex1}` -/

/-- Graph parametrization `χ(u, w) = (√(1 + u² + w²), u, w)` of `ℍ²`. -/
def hyp2GraphChart (u w : ℝ) : Hyp2 :=
  TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![u, w])

lemma hyp2GraphChart_def (u w : ℝ) :
    hyp2GraphChart u w = TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![u, w]) := by rfl

@[simp]
theorem coe_hyp2GraphChart (u w : ℝ) :
    (hyp2GraphChart u w : Minkowski3) =
      mkMinkowski3 (Real.sqrt (1 + u ^ 2 + w ^ 2)) u w := by
  rw [hyp2GraphChart_def, TauCeti.Hyperboloid.coe_parametrization]
  apply minkowski3_ext <;> simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, add_assoc]

/-- Arc-length characterization in Section 4 graph coordinates `\eqref{ex1}`:
for a `C¹` curve `X(s) = χ(u(s), w(s))`, `⟨X'(s), X'(s)⟩_L = 1` if and only if
`(u')² + (w')² + (u' w - u w')² = 1 + u² + w²`. -/
theorem chart_arcLength_eq {u w : ℝ → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hw : DifferentiableAt ℝ w s) :
    TauCeti.lorentzForm (deriv (fun r ↦ (hyp2GraphChart (u r) (w r) : Minkowski3)) s)
        (deriv (fun r ↦ (hyp2GraphChart (u r) (w r) : Minkowski3)) s) = 1 ↔
      deriv u s ^ 2 + deriv w s ^ 2 + (deriv u s * w s - u s * deriv w s) ^ 2 =
        1 + u s ^ 2 + w s ^ 2 := by
  let ρ : ℝ → ℝ := fun r ↦ Real.sqrt (1 + u r ^ 2 + w r ^ 2)
  have hpos : 0 < 1 + u s ^ 2 + w s ^ 2 := by positivity
  have hρ_deriv : HasDerivAt ρ
      ((u s * deriv u s + w s * deriv w s) / ρ s) s := by
    have hinner : HasDerivAt (fun r ↦ 1 + u r ^ 2 + w r ^ 2)
        (2 * (u s * deriv u s + w s * deriv w s)) s := by
      have h1 := ((hasDerivAt_const s (1 : ℝ)).add (hu.hasDerivAt.pow 2)).add
        (hw.hasDerivAt.pow 2)
      refine h1.congr_deriv ?_; ring
    have hs := hinner.sqrt hpos.ne'
    refine hs.congr_deriv ?_
    change (2 * (u s * deriv u s + w s * deriv w s)) / (2 * ρ s) = _
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  have hX_deriv : HasDerivAt (fun r ↦ (hyp2GraphChart (u r) (w r) : Minkowski3))
      (mkMinkowski3 ((u s * deriv u s + w s * deriv w s) / ρ s) (deriv u s) (deriv w s)) s := by
    have heq : (fun r ↦ (hyp2GraphChart (u r) (w r) : Minkowski3)) =
        fun r ↦ mkMinkowski3 (ρ r) (u r) (w r) := funext fun r ↦ coe_hyp2GraphChart (u r) (w r)
    rw [heq, hasDerivAt_minkowski3_iff]
    exact ⟨hρ_deriv, hu.hasDerivAt, hw.hasDerivAt⟩
  rw [hX_deriv.deriv, lorentzForm_mkMinkowski3]
  have hρsq : ρ s ^ 2 = 1 + u s ^ 2 + w s ^ 2 := Real.sq_sqrt hpos.le
  have hρne : ρ s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hid : -(((u s * deriv u s + w s * deriv w s) / ρ s) *
        ((u s * deriv u s + w s * deriv w s) / ρ s)) +
      deriv u s * deriv u s + deriv w s * deriv w s - 1 =
      (deriv u s ^ 2 + deriv w s ^ 2 + (deriv u s * w s - u s * deriv w s) ^ 2 -
        (1 + u s ^ 2 + w s ^ 2)) / ρ s ^ 2 := by
    field_simp [hρne]
    linear_combination (deriv u s ^ 2 + deriv w s ^ 2 - 1) * hρsq
  constructor
  · intro h
    have hz : (deriv u s ^ 2 + deriv w s ^ 2 + (deriv u s * w s - u s * deriv w s) ^ 2 -
        (1 + u s ^ 2 + w s ^ 2)) / ρ s ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 hρne))
  · intro h
    have hz : (deriv u s ^ 2 + deriv w s ^ 2 + (deriv u s * w s - u s * deriv w s) ^ 2 -
        (1 + u s ^ 2 + w s ^ 2)) / ρ s ^ 2 = 0 := by rw [sub_eq_zero.mpr h, zero_div]
    linarith

/-- Curvature formula in Section 4 graph coordinates `\eqref{ex1}`:
if `X(s) = χ(u(s), w(s))` is `C²` near `s` and unit speed at `s`, then
`w'' u' - u'' w' + u w' - u' w = k(s) √(1 + u² + w²)`. -/
theorem chart_curvature_eq {u w : ℝ → ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ 2 u s) (hw : ContDiffAt ℝ 2 w s)
    (hunit : deriv u s ^ 2 + deriv w s ^ 2 + (deriv u s * w s - u s * deriv w s) ^ 2 =
      1 + u s ^ 2 + w s ^ 2) :
    deriv (deriv w) s * deriv u s - deriv (deriv u) s * deriv w s +
        u s * deriv w s - deriv u s * w s =
      geodesicCurv (fun r ↦ hyp2GraphChart (u r) (w r)) s *
        Real.sqrt (1 + u s ^ 2 + w s ^ 2) := by
  let ρ : ℝ → ℝ := fun r ↦ Real.sqrt (1 + u r ^ 2 + w r ^ 2)
  let ρ' : ℝ → ℝ := fun r ↦ (u r * deriv u r + w r * deriv w r) / ρ r
  let X : ℝ → Hyp2 := fun r ↦ hyp2GraphChart (u r) (w r)
  have hpos : ∀ r : ℝ, 0 < 1 + u r ^ 2 + w r ^ 2 := fun r ↦ by positivity
  have h1u : ContDiffAt ℝ 1 (deriv u) s := by
    have hd : ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ u r 1) s :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp _
        (hu.fderiv_right (m := 1) (by norm_num)))
    simpa using hd
  have h1w : ContDiffAt ℝ 1 (deriv w) s := by
    have hd : ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ w r 1) s :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp _
        (hw.fderiv_right (m := 1) (by norm_num)))
    simpa using hd
  have hu0 : DifferentiableAt ℝ u s := hu.differentiableAt two_ne_zero
  have hw0 : DifferentiableAt ℝ w s := hw.differentiableAt two_ne_zero
  have hd1u : DifferentiableAt ℝ (deriv u) s := h1u.differentiableAt one_ne_zero
  have hd1w : DifferentiableAt ℝ (deriv w) s := h1w.differentiableAt one_ne_zero
  have hcu : ∀ᶠ r in 𝓝 s, DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ w r :=
    ((hu.eventually (by simp)).and (hw.eventually (by simp))).mono fun r hr ↦
      ⟨hr.1.differentiableAt two_ne_zero, hr.2.differentiableAt two_ne_zero⟩
  have hρ_deriv_at : ∀ {r : ℝ}, DifferentiableAt ℝ u r → DifferentiableAt ℝ w r →
      HasDerivAt ρ (ρ' r) r := fun {r} hur hwr ↦ by
    have hinner : HasDerivAt (fun q ↦ 1 + u q ^ 2 + w q ^ 2)
        (2 * (u r * deriv u r + w r * deriv w r)) r := by
      have h1 := ((hasDerivAt_const r (1 : ℝ)).add (hur.hasDerivAt.pow 2)).add
        (hwr.hasDerivAt.pow 2)
      refine h1.congr_deriv ?_; ring
    have hs := hinner.sqrt (hpos r).ne'
    refine hs.congr_deriv ?_
    change (2 * (u r * deriv u r + w r * deriv w r)) / (2 * ρ r) = ρ' r
    dsimp only [ρ']
    field_simp [(Real.sqrt_pos.mpr (hpos r)).ne']
  have hT_eq : tangentVec X =ᶠ[𝓝 s] fun r ↦ mkMinkowski3 (ρ' r) (deriv u r) (deriv w r) := by
    filter_upwards [hcu] with r hr
    have heq : (fun q ↦ (X q : Minkowski3)) = fun q ↦ mkMinkowski3 (ρ q) (u q) (w q) :=
      funext fun q ↦ coe_hyp2GraphChart (u q) (w q)
    have hdX : HasDerivAt (fun q ↦ (X q : Minkowski3))
        (mkMinkowski3 (ρ' r) (deriv u r) (deriv w r)) r := by
      rw [heq, hasDerivAt_minkowski3_iff]
      exact ⟨hρ_deriv_at hr.1 hr.2, hr.1.hasDerivAt, hr.2.hasDerivAt⟩
    rw [tangentVec_def]
    exact hdX.deriv
  have hρ_s : HasDerivAt ρ (ρ' s) s := hρ_deriv_at hu0 hw0
  have hnum_s : HasDerivAt (fun r ↦ u r * deriv u r + w r * deriv w r)
      (deriv u s ^ 2 + u s * deriv (deriv u) s +
        (deriv w s ^ 2 + w s * deriv (deriv w) s)) s := by
    have h1 := (hu0.hasDerivAt.mul hd1u.hasDerivAt).add (hw0.hasDerivAt.mul hd1w.hasDerivAt)
    refine h1.congr_deriv ?_; ring
  let numVal : ℝ := deriv u s ^ 2 + u s * deriv (deriv u) s +
    (deriv w s ^ 2 + w s * deriv (deriv w) s)
  let ρ''Val : ℝ := (numVal * ρ s - (u s * deriv u s + w s * deriv w s) * ρ' s) / ρ s ^ 2
  have hρne : ρ s ≠ 0 := (Real.sqrt_pos.mpr (hpos s)).ne'
  have hρ'_s : HasDerivAt ρ' ρ''Val s := hnum_s.div hρ_s hρne
  have hdT_s : HasDerivAt (tangentVec X)
      (mkMinkowski3 ρ''Val (deriv (deriv u) s) (deriv (deriv w) s)) s :=
    (hasDerivAt_minkowski3_iff.mpr ⟨hρ'_s, hd1u.hasDerivAt, hd1w.hasDerivAt⟩).congr_of_eventuallyEq
      hT_eq
  have hTs : tangentVec X s = mkMinkowski3 (ρ' s) (deriv u s) (deriv w s) := hT_eq.self_of_nhds
  have hXs : (X s : Minkowski3) = mkMinkowski3 (ρ s) (u s) (w s) := coe_hyp2GraphChart (u s) (w s)
  have hNs : normalVec X s =
      mkMinkowski3 (-(u s * deriv w s - w s * deriv u s))
        (w s * ρ' s - ρ s * deriv w s) (ρ s * deriv u s - u s * ρ' s) := by
    rw [normalVec_def, hXs, hTs, lorentzCross_eq_mkMinkowski3]
    simp
  have hcurv : geodesicCurv X s =
      -(ρ''Val * -(u s * deriv w s - w s * deriv u s)) +
        deriv (deriv u) s * (w s * ρ' s - ρ s * deriv w s) +
        deriv (deriv w) s * (ρ s * deriv u s - u s * ρ' s) := by
    rw [geodesicCurv_def, hdT_s.deriv, hNs, lorentzForm_mkMinkowski3]
  have hρsq : ρ s ^ 2 = 1 + u s ^ 2 + w s ^ 2 := Real.sq_sqrt (hpos s).le
  have h1 : ρ' s * ρ s = u s * deriv u s + w s * deriv w s := by
    dsimp only [ρ']; field_simp [hρne]
  have h2 : ρ''Val * ρ s =
      (numVal * (1 + u s ^ 2 + w s ^ 2) - (u s * deriv u s + w s * deriv w s) ^ 2) /
        (1 + u s ^ 2 + w s ^ 2) := by
    dsimp only [ρ''Val, ρ']
    rw [← hρsq]
    field_simp [hρne]
  have hsimp : geodesicCurv X s * ρ s =
      deriv (deriv w) s * deriv u s - deriv (deriv u) s * deriv w s +
        u s * deriv w s - deriv u s * w s := by
    have hmul : geodesicCurv X s * ρ s =
        (ρ''Val * ρ s) * (u s * deriv w s - w s * deriv u s) +
          deriv (deriv u) s * (w s * (ρ' s * ρ s) - ρ s ^ 2 * deriv w s) +
          deriv (deriv w) s * (ρ s ^ 2 * deriv u s - u s * (ρ' s * ρ s)) := by
      rw [hcurv]; ring
    rw [hmul, h1, h2, hρsq]
    dsimp only [numVal]
    have hne : 1 + u s ^ 2 + w s ^ 2 ≠ 0 := (hpos s).ne'
    field_simp [hne]
    linear_combination (u s * deriv w s - deriv u s * w s) * hunit
  exact hsimp.symm

/-- Section 4 initial data witness (`u(0) = w(0) = 0`, `u'(0) = -1/√2`, `w'(0) = 1/√2` for
`v = (0, 0, 1)`): gives unit speed, tangent vector `(0, -1/√2, 1/√2)`, and `τ(0) = 1/√2 ≠ ±1`,
producing a non-constant curvature soliton. -/
theorem section4_fig7_initial_cond :
    let u₀ : ℝ := 0
    let w₀ : ℝ := 0
    let du₀ : ℝ := -(1 / Real.sqrt 2)
    let dw₀ : ℝ := 1 / Real.sqrt 2
    let t₀ : Minkowski3 := mkMinkowski3 ((u₀ * du₀ + w₀ * dw₀) / Real.sqrt (1 + u₀ ^ 2 + w₀ ^ 2))
      du₀ dw₀
    du₀ ^ 2 + dw₀ ^ 2 + (du₀ * w₀ - u₀ * dw₀) ^ 2 = 1 + u₀ ^ 2 + w₀ ^ 2 ∧
      t₀ = mkMinkowski3 0 (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) ∧
      TauCeti.lorentzForm t₀ (mkMinkowski3 0 0 1) = 1 / Real.sqrt 2 ∧
      TauCeti.lorentzForm t₀ (mkMinkowski3 0 0 1) ≠ 1 ∧
      TauCeti.lorentzForm t₀ (mkMinkowski3 0 0 1) ≠ -1 := by
  intro u₀ w₀ du₀ dw₀ t₀
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [u₀, w₀, du₀, dw₀]
    field_simp [hne]
    nlinarith [h2]
  · dsimp only [t₀, u₀, w₀, du₀, dw₀]
    apply minkowski3_ext <;> simp
  · dsimp only [t₀, u₀, w₀, du₀, dw₀]
    rw [lorentzForm_mkMinkowski3]; ring
  · dsimp only [t₀, u₀, w₀, du₀, dw₀]
    rw [lorentzForm_mkMinkowski3]
    intro h
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 :=
      congrArg (· ^ 2) (by linarith : 1 / Real.sqrt 2 = 1)
    rw [div_pow, one_pow, h2] at hsq
    norm_num at hsq
  · dsimp only [t₀, u₀, w₀, du₀, dw₀]
    rw [lorentzForm_mkMinkowski3]
    intro h
    have hsq : (1 / Real.sqrt 2) ^ 2 = (-1 : ℝ) ^ 2 :=
      congrArg (· ^ 2) (by linarith : 1 / Real.sqrt 2 = -1)
    rw [div_pow, one_pow, h2] at hsq
    norm_num at hsq

end

end Papers.arxiv_2101_07916
