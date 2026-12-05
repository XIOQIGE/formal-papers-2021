module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.Geometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curvature Flow, Inverse Curvature Flow, Self-Similar Transformations, and Duality

This module formalizes the curvature flow (CF) and inverse curvature flow (ICF) equations
`\eqref{cficf}` on $Q_+^2$, self-similar and homothety evolutions, Proposition `c3p1`
(`\eqref{TYkhat}`), the curvature and associated curve of the dual curve `-Y`, and the repaired
duality Remark `c3t0` (using `-\hat{Y}(\cdot, +t)`).

## Main declarations

- `IsCurvatureFlow`, `IsInverseCurvatureFlow`: CF and ICF equations `\eqref{cficf}`.
- `isCurvatureFlow_const_of_isParabolaOn`: stationary trivial CF solution for parabolas (`k ≡ 0`).
- `IsSelfSimilarEvolution`, `IsHomothetyEvolution`: self-similar and homothety evolutions.
- `prop_c3p1`: transformation `\eqref{TYkhat}` of $T$, $Y$, and $k$ under `f(t) M(t) X(s)`.
- `isSpacelikeCurveOn_negAssoc`, `frame_negAssoc`, `negAssoc_curvature_eq_inv`,
  `negAssoc_assocCurve_eq_neg`: geometry of the dual spacelike curve `-Y`.
- `remark_c3t0`: CF/ICF equivalence (repaired from `-\hat{Y}(\cdot, -t)` to `-\hat{Y}(\cdot, t)`).

## Source correspondence

- `Self_similar_cone2021.tex` Section 1 (`\eqref{cficf}`, line 100 stationary parabola CF
  solution, `Remark 1.1`, lines 87–144) and Section 2 (`Proposition 2.1`, lines 239–263).
  (`Remark 1.1` is formalized with `-\hat{Y}(\cdot, t)` rather than `-\hat{Y}(\cdot, -t)`;
  counterexample in `Errata.lean`.)
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2109_03677

/-! ### 1. Curvature Flow, Inverse Curvature Flow, and Self-Similar Evolutions -/

/-- A 1-parameter family `Xhat : ℝ → ℝ → Fin 3 → ℝ` (parametrized as `Xhat u t`) is a solution
to the curvature flow `\eqref{cficf}` on `I × J` with initial condition `X`. -/
def IsCurvatureFlow (Xhat : ℝ → ℝ → Fin 3 → ℝ) (X : ℝ → Fin 3 → ℝ) (I J : Set ℝ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧
  IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
  (∀ t ∈ J, IsSpacelikeCurveOn (fun u ↦ Xhat u t) I) ∧
  (∀ u ∈ I, Xhat u 0 = X u) ∧
  (∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (Xhat u) t) ∧
  (∀ u ∈ I, ∀ t ∈ J,
    minkowski3Inner (deriv (Xhat u) t) (assocCurve (fun v ↦ Xhat v t) u) =
      curvature (fun v ↦ Xhat v t) u)

lemma isCurvatureFlow_iff (Xhat : ℝ → ℝ → Fin 3 → ℝ) (X : ℝ → Fin 3 → ℝ) (I J : Set ℝ) :
    IsCurvatureFlow Xhat X I J ↔
      IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
      (∀ t ∈ J, IsSpacelikeCurveOn (fun u ↦ Xhat u t) I) ∧
      (∀ u ∈ I, Xhat u 0 = X u) ∧
      (∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (Xhat u) t) ∧
      (∀ u ∈ I, ∀ t ∈ J,
        minkowski3Inner (deriv (Xhat u) t) (assocCurve (fun v ↦ Xhat v t) u) =
          curvature (fun v ↦ Xhat v t) u) := Iff.rfl

lemma IsCurvatureFlow.mk {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (h1 : IsOpen I) (h2 : I.OrdConnected) (h3 : I.Nonempty)
    (h4 : IsOpen J) (h5 : J.OrdConnected) (h6 : (0 : ℝ) ∈ J)
    (h7 : ∀ t ∈ J, IsSpacelikeCurveOn (fun u ↦ Xhat u t) I)
    (h8 : ∀ u ∈ I, Xhat u 0 = X u)
    (h9 : ∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (Xhat u) t)
    (h10 : ∀ u ∈ I, ∀ t ∈ J,
      minkowski3Inner (deriv (Xhat u) t) (assocCurve (fun v ↦ Xhat v t) u) =
        curvature (fun v ↦ Xhat v t) u) :
    IsCurvatureFlow Xhat X I J := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

lemma IsCurvatureFlow.isOpen_time {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (h : IsCurvatureFlow Xhat X I J) : IsOpen J := h.2.2.2.1
lemma IsCurvatureFlow.ordConnected_time {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsCurvatureFlow Xhat X I J) : J.OrdConnected := h.2.2.2.2.1
lemma IsCurvatureFlow.zero_mem_time {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsCurvatureFlow Xhat X I J) : (0 : ℝ) ∈ J := h.2.2.2.2.2.1
lemma IsCurvatureFlow.spacelike {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (h : IsCurvatureFlow Xhat X I J) {t : ℝ} (ht : t ∈ J) :
    IsSpacelikeCurveOn (fun u ↦ Xhat u t) I := h.2.2.2.2.2.2.1 t ht
lemma IsCurvatureFlow.init {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (h : IsCurvatureFlow Xhat X I J) {u : ℝ} (hu : u ∈ I) : Xhat u 0 = X u :=
  h.2.2.2.2.2.2.2.1 u hu
lemma IsCurvatureFlow.differentiableAt {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsCurvatureFlow Xhat X I J) {u : ℝ} (hu : u ∈ I) {t : ℝ}
    (ht : t ∈ J) : DifferentiableAt ℝ (Xhat u) t := h.2.2.2.2.2.2.2.2.1 u hu t ht
lemma IsCurvatureFlow.eq {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (h : IsCurvatureFlow Xhat X I J) {u : ℝ} (hu : u ∈ I) {t : ℝ} (ht : t ∈ J) :
    minkowski3Inner (deriv (Xhat u) t) (assocCurve (fun v ↦ Xhat v t) u) =
      curvature (fun v ↦ Xhat v t) u := h.2.2.2.2.2.2.2.2.2 u hu t ht

/-- A 1-parameter family `Xhat` is a solution to the inverse curvature flow `\eqref{cficf}` on
`I × J` with initial condition `X`. -/
def IsInverseCurvatureFlow (Xhat : ℝ → ℝ → Fin 3 → ℝ) (X : ℝ → Fin 3 → ℝ)
    (I J : Set ℝ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧
  IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
  (∀ t ∈ J, IsSpacelikeCurveOn (fun u ↦ Xhat u t) I) ∧
  (∀ u ∈ I, ∀ t ∈ J, curvature (fun v ↦ Xhat v t) u ≠ 0) ∧
  (∀ u ∈ I, Xhat u 0 = X u) ∧
  (∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (Xhat u) t) ∧
  (∀ u ∈ I, ∀ t ∈ J,
    minkowski3Inner (deriv (Xhat u) t) (assocCurve (fun v ↦ Xhat v t) u) =
      -(curvature (fun v ↦ Xhat v t) u)⁻¹)

lemma IsInverseCurvatureFlow.mk {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (h1 : IsOpen I) (h2 : I.OrdConnected) (h3 : I.Nonempty)
    (h4 : IsOpen J) (h5 : J.OrdConnected) (h6 : (0 : ℝ) ∈ J)
    (h7 : ∀ t ∈ J, IsSpacelikeCurveOn (fun u ↦ Xhat u t) I)
    (h8 : ∀ u ∈ I, ∀ t ∈ J, curvature (fun v ↦ Xhat v t) u ≠ 0)
    (h9 : ∀ u ∈ I, Xhat u 0 = X u)
    (h10 : ∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (Xhat u) t)
    (h11 : ∀ u ∈ I, ∀ t ∈ J,
      minkowski3Inner (deriv (Xhat u) t) (assocCurve (fun v ↦ Xhat v t) u) =
        -(curvature (fun v ↦ Xhat v t) u)⁻¹) :
    IsInverseCurvatureFlow Xhat X I J := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

lemma IsInverseCurvatureFlow.isOpen_time {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsInverseCurvatureFlow Xhat X I J) : IsOpen J := h.2.2.2.1
lemma IsInverseCurvatureFlow.ordConnected_time {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsInverseCurvatureFlow Xhat X I J) : J.OrdConnected := h.2.2.2.2.1
lemma IsInverseCurvatureFlow.zero_mem_time {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsInverseCurvatureFlow Xhat X I J) : (0 : ℝ) ∈ J := h.2.2.2.2.2.1
lemma IsInverseCurvatureFlow.spacelike {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsInverseCurvatureFlow Xhat X I J) {t : ℝ} (ht : t ∈ J) :
    IsSpacelikeCurveOn (fun u ↦ Xhat u t) I := h.2.2.2.2.2.2.1 t ht
lemma IsInverseCurvatureFlow.curvature_ne_zero {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsInverseCurvatureFlow Xhat X I J) {u : ℝ} (hu : u ∈ I) {t : ℝ}
    (ht : t ∈ J) : curvature (fun v ↦ Xhat v t) u ≠ 0 := h.2.2.2.2.2.2.2.1 u hu t ht
lemma IsInverseCurvatureFlow.init {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsInverseCurvatureFlow Xhat X I J) {u : ℝ} (hu : u ∈ I) :
    Xhat u 0 = X u := h.2.2.2.2.2.2.2.2.1 u hu
lemma IsInverseCurvatureFlow.differentiableAt {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (h : IsInverseCurvatureFlow Xhat X I J) {u : ℝ} (hu : u ∈ I) {t : ℝ}
    (ht : t ∈ J) : DifferentiableAt ℝ (Xhat u) t := h.2.2.2.2.2.2.2.2.2.1 u hu t ht
lemma IsInverseCurvatureFlow.eq {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (h : IsInverseCurvatureFlow Xhat X I J) {u : ℝ} (hu : u ∈ I) {t : ℝ} (ht : t ∈ J) :
    minkowski3Inner (deriv (Xhat u) t) (assocCurve (fun v ↦ Xhat v t) u) =
      -(curvature (fun v ↦ Xhat v t) u)⁻¹ := h.2.2.2.2.2.2.2.2.2.2 u hu t ht

/-- A self-similar evolution `Xhat u t = f t • (M t) (X u)` by positive scalings and
$Q_+^2$-preserving Lorentz isometries. -/
def IsSelfSimilarEvolution (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (M : ℝ → O13)
    (X : ℝ → Fin 3 → ℝ) (I J : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ f J ∧ (∀ t ∈ J, 0 < f t) ∧ f 0 = 1 ∧
  (∀ i j : Fin 3, ContDiffOn ℝ ∞
    (fun t ↦ (((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') i j) J) ∧
  (∀ t ∈ J, IsPosLightConeIsometry (M t)) ∧ M 0 = 1 ∧
  (∀ u ∈ I, ∀ t ∈ J, Xhat u t = f t • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u))

lemma IsSelfSimilarEvolution.mk {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (h1 : ContDiffOn ℝ ∞ f J) (h2 : ∀ t ∈ J, 0 < f t) (h3 : f 0 = 1)
    (h4 : ∀ i j : Fin 3, ContDiffOn ℝ ∞
      (fun t ↦ (((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') i j) J)
    (h5 : ∀ t ∈ J, IsPosLightConeIsometry (M t)) (h6 : M 0 = 1)
    (h7 : ∀ u ∈ I, ∀ t ∈ J, Xhat u t = f t • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u)) :
    IsSelfSimilarEvolution Xhat f M X I J := ⟨h1, h2, h3, h4, h5, h6, h7⟩

lemma IsSelfSimilarEvolution.contDiff_f {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (h : IsSelfSimilarEvolution Xhat f M X I J) :
    ContDiffOn ℝ ∞ f J := h.1
lemma IsSelfSimilarEvolution.f_pos {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (h : IsSelfSimilarEvolution Xhat f M X I J)
    {t : ℝ} (ht : t ∈ J) : 0 < f t := h.2.1 t ht
lemma IsSelfSimilarEvolution.f_zero {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (h : IsSelfSimilarEvolution Xhat f M X I J) :
    f 0 = 1 := h.2.2.1
lemma IsSelfSimilarEvolution.contDiff_M {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (h : IsSelfSimilarEvolution Xhat f M X I J)
    (i j : Fin 3) : ContDiffOn ℝ ∞
      (fun t ↦ (((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') i j) J :=
  h.2.2.2.1 i j
lemma IsSelfSimilarEvolution.isPosIso_M {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (h : IsSelfSimilarEvolution Xhat f M X I J)
    {t : ℝ} (ht : t ∈ J) : IsPosLightConeIsometry (M t) := h.2.2.2.2.1 t ht
lemma IsSelfSimilarEvolution.M_zero {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (h : IsSelfSimilarEvolution Xhat f M X I J) :
    M 0 = 1 := h.2.2.2.2.2.1
lemma IsSelfSimilarEvolution.eq {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (h : IsSelfSimilarEvolution Xhat f M X I J)
    {u : ℝ} (hu : u ∈ I) {t : ℝ} (ht : t ∈ J) :
    Xhat u t = f t • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u) :=
  h.2.2.2.2.2.2 u hu t ht

/-- A homothety evolution `Xhat u t = f t • X u`. -/
def IsHomothetyEvolution (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f : ℝ → ℝ)
    (X : ℝ → Fin 3 → ℝ) (I J : Set ℝ) : Prop :=
  IsSelfSimilarEvolution Xhat f (fun _ ↦ 1) X I J

lemma isHomothetyEvolution_iff (Xhat : ℝ → ℝ → Fin 3 → ℝ) (f : ℝ → ℝ)
    (X : ℝ → Fin 3 → ℝ) (I J : Set ℝ) :
    IsHomothetyEvolution Xhat f X I J ↔
      ContDiffOn ℝ ∞ f J ∧ (∀ t ∈ J, 0 < f t) ∧ f 0 = 1 ∧
        (∀ u ∈ I, ∀ t ∈ J, Xhat u t = f t • X u) := by
  simp only [IsHomothetyEvolution, IsSelfSimilarEvolution, contDiffOn_const, implies_true,
    isPosLightConeIsometry_one, o13_one_apply, true_and]

/-- A differentiable function on an open `OrdConnected` interval `J` with zero derivative is
constant on `J`. -/
lemma eq_const_of_hasDerivAt_zero_on {g : ℝ → ℝ} {J : Set ℝ}
    (hJ_ord : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hg : ∀ t ∈ J, HasDerivAt g 0 t) :
    ∀ t ∈ J, g t = g t₀ := fun t ht ↦ by
  rcases eq_or_ne t t₀ with rfl | hne
  · rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn g (Icc t t₀) := fun s hs ↦
        (hg s (hJ_ord.out ht ht₀ hs)).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Ioo t t₀, HasDerivAt g 0 s := fun s hs ↦
        hg s (hJ_ord.out ht ht₀ (Ioo_subset_Icc_self hs))
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont hdiff
      have h0 : g t₀ - g t = 0 := by rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc; linarith
      linarith
    · have hcont : ContinuousOn g (Icc t₀ t) := fun s hs ↦
        (hg s (hJ_ord.out ht₀ ht hs)).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Ioo t₀ t, HasDerivAt g 0 s := fun s hs ↦
        hg s (hJ_ord.out ht₀ ht (Ioo_subset_Icc_self hs))
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hgt hcont hdiff
      have h0 : g t - g t₀ = 0 := by rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hc; linarith
      linarith

/-- Smoothness of `unitTangent` and `assocCurve` for any spacelike curve on `I`. -/
lemma contDiffOn_unitTangent_of_isSpacelike {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) : ContDiffOn ℝ ∞ (unitTangent X) I := by
  have h1 : ContDiffOn ℝ ∞ (deriv X) I := by
    have hs : ContDiffOn ℝ (∞ + 1) X I := by simpa using hX.contDiffOn
    exact hs.deriv_of_isOpen hX.isOpen (by simp)
  have hinner : ContDiffOn ℝ ∞ (fun u ↦ minkowski3Inner (deriv X u) (deriv X u)) I := by
    have hc : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun u ↦ deriv X u i) I := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffOn.comp
        h1 (mapsTo_univ _ _)
    have heq : (fun u ↦ minkowski3Inner (deriv X u) (deriv X u)) =
        fun u ↦ -(deriv X u 0 * deriv X u 0) + deriv X u 1 * deriv X u 1 +
          deriv X u 2 * deriv X u 2 := by
      funext u; simp only [minkowski3Inner_apply]; ring
    rw [heq]
    exact ((((hc 0).mul (hc 0)).neg).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))
  have hsqrt : ContDiffOn ℝ ∞ (fun u ↦ Real.sqrt (minkowski3Inner (deriv X u) (deriv X u))) I :=
    hinner.sqrt (fun u hu ↦ (hX.inner_deriv_pos hu).ne')
  have hinv : ContDiffOn ℝ ∞ (fun u ↦ (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹)
      I :=
    hsqrt.inv (fun u hu ↦ (Real.sqrt_pos.mpr (hX.inner_deriv_pos hu)).ne')
  exact (hinv.smul h1).congr fun u _ ↦ unitTangent_def X u

lemma contDiffOn_assocCurve_of_isSpacelike_any {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) : ContDiffOn ℝ ∞ (assocCurve X) I := by
  have h1 : ContDiffOn ℝ ∞ (deriv X) I := by
    have hs : ContDiffOn ℝ (∞ + 1) X I := by simpa using hX.contDiffOn
    exact hs.deriv_of_isOpen hX.isOpen (by simp)
  have hT : ContDiffOn ℝ ∞ (unitTangent X) I := contDiffOn_unitTangent_of_isSpacelike hX
  have hdT : ContDiffOn ℝ ∞ (deriv (unitTangent X)) I := by
    have hs : ContDiffOn ℝ (∞ + 1) (unitTangent X) I := by simpa using hT
    exact hs.deriv_of_isOpen hX.isOpen (by simp)
  have hinner : ContDiffOn ℝ ∞ (fun u ↦ minkowski3Inner (deriv X u) (deriv X u)) I := by
    have hc : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun u ↦ deriv X u i) I := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffOn.comp
        h1 (mapsTo_univ _ _)
    have heq : (fun u ↦ minkowski3Inner (deriv X u) (deriv X u)) =
        fun u ↦ -(deriv X u 0 * deriv X u 0) + deriv X u 1 * deriv X u 1 +
          deriv X u 2 * deriv X u 2 := by
      funext u; simp only [minkowski3Inner_apply]; ring
    rw [heq]
    exact ((((hc 0).mul (hc 0)).neg).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))
  have hinv : ContDiffOn ℝ ∞ (fun u ↦ (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹)
      I :=
    (hinner.sqrt (fun u hu ↦ (hX.inner_deriv_pos hu).ne')).inv
      (fun u hu ↦ (Real.sqrt_pos.mpr (hX.inner_deriv_pos hu)).ne')
  exact (((contDiffOn_curvature_of_isSpacelike hX).smul hX.contDiffOn).sub
    (hinv.smul hdT)).congr fun u _ ↦ by
      simp [assocCurve_def, arcDerivUnitTangent_def]

/-! ### 2. Transformation Under Scalings and Isometries (`Proposition c3p1`) -/

private lemma hasDerivAt_o13_comp {Z : ℝ → Fin 3 → ℝ} {Z' : Fin 3 → ℝ} {u : ℝ}
    (M : O13) (hZ : HasDerivAt Z Z' u) :
    HasDerivAt (fun v ↦ (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (Z v))
      ((M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) Z') u := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ((M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt u hZ

/-- Transformation of `IsSpacelikeCurveOn`, `unitTangent`, `curvature`, and `assocCurve` under
scaling `c > 0` and $Q_+^2$-preserving isometry `M`. -/
theorem isSpacelikeCurveOn_smul_o13 {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {c : ℝ} (hc : 0 < c) {M : O13}
    (hM : IsPosLightConeIsometry M) :
    IsSpacelikeCurveOn (fun u ↦ c • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u)) I := by
  refine IsSpacelikeCurveOn.mk hX.isOpen hX.ordConnected hX.nonempty ?_ ?_ ?_
  · let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      c • ((M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toContinuousLinearMap
    exact L.contDiff.contDiffOn.comp hX.contDiffOn (mapsTo_univ _ _)
  · intro u hu
    have hp := (isPosLightConeIsometry_iff M).mp hM _ (hX.mem_posLightCone hu)
    rw [mem_posLightCone_iff] at hp ⊢
    refine ⟨smul_ne_zero hc.ne' hp.1, ?_, by simpa [Pi.smul_apply] using mul_pos hc hp.2.2⟩
    simp only [minkowski3Inner_smul_left, minkowski3Inner_smul_right, hp.2.1, mul_zero]
  · intro u hu
    have hd : deriv (fun v ↦ c • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X v)) u =
        c • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (deriv X u) :=
      ((hasDerivAt_o13_comp M (hX.hasDerivAt_X hu)).const_smul c).deriv
    rw [hd, minkowski3Inner_smul_left, minkowski3Inner_smul_right, o13_apply_inner]
    exact mul_pos hc (mul_pos hc (hX.inner_deriv_pos hu))

theorem frame_smul_o13 {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {c : ℝ} (hc : 0 < c) (M : O13) {u : ℝ} (hu : u ∈ I) :
    let Z : ℝ → Fin 3 → ℝ := fun v ↦ c • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X v)
    unitTangent Z u = (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (unitTangent X u) ∧
    arcDerivUnitTangent Z u = c⁻¹ • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
      (arcDerivUnitTangent X u) ∧
    curvature Z u = curvature X u / c ^ 2 ∧
    assocCurve Z u = c⁻¹ • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (assocCurve X u) := by
  intro Z
  have hT_ev : ∀ v ∈ I, unitTangent Z v =
      (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (unitTangent X v) := fun v hv ↦ by
    have hd : deriv Z v = c • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (deriv X v) :=
      ((hasDerivAt_o13_comp M (hX.hasDerivAt_X hv)).const_smul c).deriv
    rw [unitTangent_def, hd, minkowski3Inner_smul_left, minkowski3Inner_smul_right, o13_apply_inner]
    have hsq : Real.sqrt (c * (c * minkowski3Inner (deriv X v) (deriv X v))) =
        c * Real.sqrt (minkowski3Inner (deriv X v) (deriv X v)) := by
      rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hc.le hc.le), Real.sqrt_mul_self hc.le]
    rw [hsq, mul_inv, smul_smul, ← map_smul, unitTangent_def]
    congr 1
    rw [mul_assoc, mul_comm (Real.sqrt _)⁻¹ c, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hTu := hT_ev u hu
  have hT_nhds : unitTangent Z =ᶠ[𝓝 u] fun v ↦
      (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (unitTangent X v) := by
    filter_upwards [hX.isOpen.mem_nhds hu] with v hv
    exact hT_ev v hv
  have hTdiff : HasDerivAt (unitTangent X) (deriv (unitTangent X) u) u :=
    ((contDiffOn_unitTangent_of_isSpacelike hX).differentiableOn (by simp) u
      hu).differentiableAt (hX.isOpen.mem_nhds hu) |>.hasDerivAt
  have hdTZ : deriv (unitTangent Z) u =
      (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (deriv (unitTangent X) u) := by
    rw [hT_nhds.deriv_eq]
    exact (hasDerivAt_o13_comp M hTdiff).deriv
  have hdZu : deriv Z u = c • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (deriv X u) :=
    ((hasDerivAt_o13_comp M (hX.hasDerivAt_X hu)).const_smul c).deriv
  have harc : arcDerivUnitTangent Z u =
      c⁻¹ • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (arcDerivUnitTangent X u) := by
    rw [arcDerivUnitTangent_def, hdZu, hdTZ, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
      o13_apply_inner]
    have hsq : Real.sqrt (c * (c * minkowski3Inner (deriv X u) (deriv X u))) =
        c * Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) := by
      rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hc.le hc.le), Real.sqrt_mul_self hc.le]
    rw [hsq, mul_inv, arcDerivUnitTangent_def, map_smul, smul_smul, mul_comm c⁻¹]
  have hcurv : curvature Z u = curvature X u / c ^ 2 := by
    rw [curvature_def, harc, minkowski3Inner_smul_left, minkowski3Inner_smul_right, o13_apply_inner,
      curvature_def]
    ring
  have hassoc : assocCurve Z u =
      c⁻¹ • (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (assocCurve X u) := by
    rw [assocCurve_def, hcurv, harc, assocCurve_def, map_sub, map_smul, smul_sub]
    dsimp only [Z]
    rw [smul_smul, smul_smul]
    congr 1; congr 1
    field_simp [hc.ne']
  exact ⟨hTu, harc, hcurv, hassoc⟩

/-- **Proposition `c3p1`** (`\eqref{TYkhat}`, lines 239–245): for a self-similar evolution
$\hat{X}(s,t) = f(t) M(t) X(s)$, the unit tangent, associated curve, and curvature transform as
$\hat{T}^t = M(t) T$, $\hat{Y}^t = f(t)^{-1} M(t) Y$, and $\hat{k}^t = k / f(t)^2$. -/
theorem prop_c3p1 {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hss : IsSelfSimilarEvolution Xhat f M X I J)
    {s : ℝ} (hs : s ∈ I) {t : ℝ} (ht : t ∈ J) :
    unitTangent (fun u ↦ Xhat u t) s =
      (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (unitTangent X s) ∧
    assocCurve (fun u ↦ Xhat u t) s =
      (f t)⁻¹ • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (assocCurve X s) ∧
    curvature (fun u ↦ Xhat u t) s = curvature X s / f t ^ 2 := by
  have heq : (fun u ↦ Xhat u t) =ᶠ[𝓝 s]
      fun u ↦ f t • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u) := by
    filter_upwards [hX.isOpen.mem_nhds hs] with u hu
    exact hss.eq hu ht
  let Z : ℝ → Fin 3 → ℝ := fun u ↦ f t • (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u)
  have hd_eq : deriv (fun u ↦ Xhat u t) =ᶠ[𝓝 s] deriv Z := heq.deriv
  have hT_ev : unitTangent (fun u ↦ Xhat u t) =ᶠ[𝓝 s] unitTangent Z := by
    filter_upwards [hd_eq] with u hu
    simp only [unitTangent_def, hu]
  have harc_eq : arcDerivUnitTangent (fun u ↦ Xhat u t) s = arcDerivUnitTangent Z s := by
    simp only [arcDerivUnitTangent_def, hd_eq.eq_of_nhds, hT_ev.deriv_eq]
  have hcurv_eq : curvature (fun u ↦ Xhat u t) s = curvature Z s := by
    simp only [curvature_def, harc_eq]
  have hassoc_eq : assocCurve (fun u ↦ Xhat u t) s = assocCurve Z s := by
    rw [assocCurve_def, hcurv_eq, heq.eq_of_nhds, harc_eq, assocCurve_def]
  obtain ⟨hT, _, hk, hY⟩ := frame_smul_o13 hX (hss.f_pos ht) (M t) hs
  exact ⟨hT_ev.eq_of_nhds.trans hT, hassoc_eq.trans hY, hcurv_eq.trans hk⟩

/-! ### 3. Associated Dual Curve `-Y` and CF/ICF Duality (`Remark c3t0`) -/

/-- Derivative of the associated curve in an arbitrary parameter `u`:
`Y'(u) = (-‖X'(u)‖ * k(u)) • T(u)`. -/
theorem hasDerivAt_assocCurve_of_isSpacelike {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    HasDerivAt (assocCurve X)
      (-(Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) * curvature X u) •
        unitTangent X u) u := by
  have hYdiff : HasDerivAt (assocCurve X) (deriv (assocCurve X) u) u :=
    ((contDiffOn_assocCurve_of_isSpacelike_any hX).differentiableOn (by simp) u
      hu).differentiableAt (hX.isOpen.mem_nhds hu) |>.hasDerivAt
  have hp : 0 < minkowski3Inner (deriv X u) (deriv X u) := hX.inner_deriv_pos hu
  have hsqrt : Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) ≠ 0 :=
    (Real.sqrt_pos.mpr hp).ne'
  have hTdiff : HasDerivAt (unitTangent X)
      (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) •
        (curvature X u • X u - assocCurve X u)) u := by
    have hd := ((contDiffOn_unitTangent_of_isSpacelike hX).differentiableOn (by simp) u
      hu).differentiableAt (hX.isOpen.mem_nhds hu) |>.hasDerivAt
    refine hd.congr_deriv ?_
    rw [show curvature X u • X u - assocCurve X u = arcDerivUnitTangent X u by
      rw [assocCurve_def]; abel]
    rw [arcDerivUnitTangent_def, smul_smul, mul_inv_cancel₀ hsqrt, one_smul]
  have hXY_const : (fun t ↦ minkowski3Inner (X t) (assocCurve X t)) =ᶠ[𝓝 u] fun _ ↦ 1 := by
    filter_upwards [hX.isOpen.mem_nhds hu] with t ht; exact minkowski3Inner_X_assocCurve hX ht
  have hYY_const : (fun t ↦ minkowski3Inner (assocCurve X t) (assocCurve X t)) =ᶠ[𝓝 u]
      fun _ ↦ 0 := by
    filter_upwards [hX.isOpen.mem_nhds hu] with t ht; exact minkowski3Inner_assocCurve_self hX ht
  have hTY_const : (fun t ↦ minkowski3Inner (unitTangent X t) (assocCurve X t)) =ᶠ[𝓝 u]
      fun _ ↦ 0 := by
    filter_upwards [hX.isOpen.mem_nhds hu] with t ht
    rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX ht
  have hX' : HasDerivAt X
      (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) • unitTangent X u) u := by
    refine (hX.hasDerivAt_X hu).congr_deriv ?_
    rw [unitTangent_def, smul_smul, mul_inv_cancel₀ hsqrt, one_smul]
  have hdXY := (hasDerivAt_minkowski3Inner hX' hYdiff).unique
    ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hXY_const)
  have hdYY := (hasDerivAt_minkowski3Inner hYdiff hYdiff).unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hYY_const)
  have hdTY := (hasDerivAt_minkowski3Inner hTdiff hYdiff).unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hTY_const)
  rw [minkowski3Inner_smul_left, minkowski3Inner_comm (unitTangent X u) (assocCurve X u),
    minkowski3Inner_assocCurve_unitTangent hX hu, mul_zero, zero_add] at hdXY
  rw [minkowski3Inner_comm (deriv (assocCurve X) u) (assocCurve X u)] at hdYY
  have hT'Y : minkowski3Inner
      (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) •
        (curvature X u • X u - assocCurve X u)) (assocCurve X u) =
      Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) * curvature X u := by
    simp only [minkowski3Inner_smul_left, minkowski3Inner_sub_left, minkowski3Inner_X_assocCurve
      hX hu, minkowski3Inner_assocCurve_self hX hu]
    ring
  rw [hT'Y] at hdTY
  have hexp := eq_frame_linearCombo (mem_posLightCone_iff.mp (hX.mem_posLightCone hu)).2.1
    (minkowski3Inner_assocCurve_self hX hu) (minkowski3Inner_unitTangent_self hX hu)
    (minkowski3Inner_X_unitTangent hX hu)
    (by rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX hu)
    (minkowski3Inner_X_assocCurve hX hu) (deriv (assocCurve X) u)
  have h_X : minkowski3Inner (deriv (assocCurve X) u) (X u) = 0 := by
    rw [minkowski3Inner_comm]; exact hdXY
  have h_Y : minkowski3Inner (deriv (assocCurve X) u) (assocCurve X u) = 0 := by
    rw [minkowski3Inner_comm]; linarith
  have h_T : minkowski3Inner (deriv (assocCurve X) u) (unitTangent X u) =
      -(Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) * curvature X u) := by
    rw [minkowski3Inner_comm]; linarith
  rw [h_Y, h_T, h_X, zero_smul, zero_smul, zero_add, add_zero] at hexp
  rwa [← hexp]

/-- When `k(u) ≠ 0` on `I`, the negated associated curve `-Y` is a spacelike curve on $Q_+^2$. -/
theorem isSpacelikeCurveOn_negAssoc {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk : ∀ u ∈ I, curvature X u ≠ 0) :
    IsSpacelikeCurveOn (fun u ↦ -assocCurve X u) I := by
  refine IsSpacelikeCurveOn.mk hX.isOpen hX.ordConnected hX.nonempty
    (contDiffOn_assocCurve_of_isSpacelike_any hX).neg ?_ ?_
  · intro u hu
    exact neg_mem_posLightCone_iff.mpr (assocCurve_mem_negLightCone hX hu)
  · intro u hu
    have hd : deriv (fun v ↦ -assocCurve X v) u =
        (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) * curvature X u) •
          unitTangent X u := by
      have h := (hasDerivAt_assocCurve_of_isSpacelike hX hu).fun_neg
      simpa only [neg_smul, neg_neg] using h.deriv
    rw [hd, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
      minkowski3Inner_unitTangent_self hX hu, mul_one]
    have hp := hX.inner_deriv_pos hu
    have hsp := (Real.sqrt_pos.mpr hp).ne'
    exact mul_self_pos.mpr (mul_ne_zero hsp (hk u hu))

/-- Moving frame, curvature `1 / k`, and associated curve `-X` for the dual curve `-Y`. -/
theorem frame_negAssoc {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk : ∀ u ∈ I, curvature X u ≠ 0)
    {u : ℝ} (hu : u ∈ I) :
    let W : ℝ → Fin 3 → ℝ := fun v ↦ -assocCurve X v
    unitTangent W u = (if 0 < curvature X u then (1 : ℝ) else -1) • unitTangent X u ∧
    curvature W u = (curvature X u)⁻¹ ∧
    assocCurve W u = -X u := by
  intro W
  have hk_cont : ContinuousOn (curvature X) I :=
    (contDiffOn_curvature_of_isSpacelike hX).continuousOn
  have hdW : ∀ v ∈ I, deriv W v =
      (Real.sqrt (minkowski3Inner (deriv X v) (deriv X v)) * curvature X v) •
        unitTangent X v := fun v hv ↦ by
    simpa only [W, neg_smul, neg_neg] using
      (hasDerivAt_assocCurve_of_isSpacelike hX hv).fun_neg.deriv
  have hnorm : ∀ v ∈ I,
      Real.sqrt (minkowski3Inner (deriv W v) (deriv W v)) =
        Real.sqrt (minkowski3Inner (deriv X v) (deriv X v)) * |curvature X v| := fun v hv ↦ by
    rw [hdW v hv, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
      minkowski3Inner_unitTangent_self hX hv, mul_one, ← sq, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  let σ : ℝ := if 0 < curvature X u then 1 else -1
  have hsign_ev : unitTangent W =ᶠ[𝓝 u] fun v ↦ σ • unitTangent X v := by
    have hopen : IsOpen {v ∈ I | 0 < curvature X v} :=
      hk_cont.isOpen_inter_preimage hX.isOpen isOpen_Ioi
    have hopen_neg : IsOpen {v ∈ I | curvature X v < 0} :=
      hk_cont.isOpen_inter_preimage hX.isOpen isOpen_Iio
    have hTu : ∀ v ∈ I, unitTangent W v =
        (curvature X v / |curvature X v|) • unitTangent X v := fun v hv ↦ by
      have hnorm_v := hnorm v hv
      rw [unitTangent_def, hnorm_v, hdW v hv, smul_smul]
      congr 1
      have hsp := (Real.sqrt_pos.mpr (hX.inner_deriv_pos hv)).ne'
      have hkp := abs_ne_zero.mpr (hk v hv)
      field_simp [hsp, hkp]
    rcases lt_or_gt_of_ne (hk u hu) with hneg | hpos
    · have hσ : σ = -1 := by simp [σ, hneg.not_gt]
      filter_upwards [hopen_neg.mem_nhds ⟨hu, hneg⟩] with v ⟨hv, hvn⟩
      rw [hTu v hv, hσ, abs_of_neg hvn, div_neg_eq_neg_div, div_self hvn.ne]
    · have hσ : σ = 1 := by simp [σ, hpos]
      filter_upwards [hopen.mem_nhds ⟨hu, hpos⟩] with v ⟨hv, hvp⟩
      rw [hTu v hv, hσ, abs_of_pos hvp, div_self hvp.ne']
  have hTu : unitTangent W u = σ • unitTangent X u := hsign_ev.eq_of_nhds
  have hTdiff : HasDerivAt (unitTangent X)
      (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) •
        (curvature X u • X u - assocCurve X u)) u := by
    have hd := ((contDiffOn_unitTangent_of_isSpacelike hX).differentiableOn (by simp) u
      hu).differentiableAt (hX.isOpen.mem_nhds hu) |>.hasDerivAt
    refine hd.congr_deriv ?_
    rw [show curvature X u • X u - assocCurve X u = arcDerivUnitTangent X u by
      rw [assocCurve_def]; abel]
    rw [arcDerivUnitTangent_def, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hX.inner_deriv_pos hu)).ne', one_smul]
  have hdTW : deriv (unitTangent W) u =
      (σ * Real.sqrt (minkowski3Inner (deriv X u) (deriv X u))) •
        (curvature X u • X u - assocCurve X u) := by
    rw [hsign_ev.deriv_eq, (hTdiff.fun_const_smul σ).deriv, smul_smul]
  have hσ_abs : σ / |curvature X u| = (curvature X u)⁻¹ := by
    rcases lt_or_gt_of_ne (hk u hu) with hneg | hpos
    · simp [σ, hneg.not_gt, abs_of_neg hneg]
    · simp [σ, hpos, abs_of_pos hpos]
  have harcW : arcDerivUnitTangent W u = (curvature X u)⁻¹ • W u - (-X u) := by
    rw [arcDerivUnitTangent_def, hnorm u hu, hdTW, smul_smul]
    have hsp := (Real.sqrt_pos.mpr (hX.inner_deriv_pos hu)).ne'
    have hmul : (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) * |curvature X u|)⁻¹ *
        (σ * Real.sqrt (minkowski3Inner (deriv X u) (deriv X u))) = (curvature X u)⁻¹ := by
      rw [← hσ_abs]
      have habs := abs_ne_zero.mpr (hk u hu)
      field_simp [hsp, habs]
    rw [hmul, smul_sub, smul_smul, inv_mul_cancel₀ (hk u hu), one_smul]
    simp only [W, smul_neg]
    abel
  have hkW : curvature W u = (curvature X u)⁻¹ := by
    rw [curvature_def, harcW]
    have hWW : minkowski3Inner (W u) (W u) = 0 := by
      dsimp only [W]
      rw [minkowski3Inner_neg_left, minkowski3Inner_neg_right, neg_neg,
        minkowski3Inner_assocCurve_self hX hu]
    have hXX : minkowski3Inner (-X u) (-X u) = 0 := by
      rw [minkowski3Inner_neg_left, minkowski3Inner_neg_right, neg_neg]
      exact (mem_posLightCone_iff.mp (hX.mem_posLightCone hu)).2.1
    have hWX : minkowski3Inner (W u) (-X u) = 1 := by
      dsimp only [W]
      rw [minkowski3Inner_neg_left, minkowski3Inner_neg_right, neg_neg, minkowski3Inner_comm]
      exact minkowski3Inner_X_assocCurve hX hu
    simp only [minkowski3Inner_sub_left, minkowski3Inner_sub_right, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_comm (-X u) (W u), hWW, hXX, hWX]
    ring
  have hassocW : assocCurve W u = -X u := by
    rw [assocCurve_def, hkW, harcW]; abel
  exact ⟨hTu, hkW, hassocW⟩

theorem negAssoc_curvature_eq_inv {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk : ∀ u ∈ I, curvature X u ≠ 0)
    {u : ℝ} (hu : u ∈ I) :
    curvature (fun v ↦ -assocCurve X v) u = (curvature X u)⁻¹ :=
  (frame_negAssoc hX hk hu).2.1

theorem negAssoc_assocCurve_eq_neg {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk : ∀ u ∈ I, curvature X u ≠ 0)
    {u : ℝ} (hu : u ∈ I) :
    assocCurve (fun v ↦ -assocCurve X v) u = -X u :=
  (frame_negAssoc hX hk hu).2.2

/-- **Repaired Remark `c3t0`** (`\label{c3t0}`, lines 131–137): a smooth 1-parameter family of
spacelike curves $\hat{X}(u, t)$ on $I \times J$ with initial condition $X$ and nonvanishing
curvature is a solution to the CF on $I \times J$ if and only if $-\hat{Y}(u, +t)$ (NOT
$-\hat{Y}(u, -t)$) is a solution to the ICF on $I \times J$ with initial condition $-Y$. -/
theorem remark_c3t0 {Xhat : ℝ → ℝ → Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hsp : ∀ t ∈ J, IsSpacelikeCurveOn (fun v ↦ Xhat v t) I)
    (hinit : ∀ u ∈ I, Xhat u 0 = X u)
    (hk : ∀ u ∈ I, ∀ t ∈ J, curvature (fun v ↦ Xhat v t) u ≠ 0)
    (hXdiff : ∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (Xhat u) t)
    (hYdiff : ∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (fun τ ↦ assocCurve (fun v ↦ Xhat v τ) u) t) :
    IsCurvatureFlow Xhat X I J ↔
      IsInverseCurvatureFlow (fun u t ↦ -assocCurve (fun v ↦ Xhat v t) u)
        (fun u ↦ -assocCurve X u) I J := by
  let Yhat : ℝ → ℝ → Fin 3 → ℝ := fun u t ↦ assocCurve (fun v ↦ Xhat v t) u
  have hdt_sum : ∀ u ∈ I, ∀ t ∈ J,
      minkowski3Inner (deriv (fun τ ↦ -Yhat u τ) t) (-Xhat u t) =
        -minkowski3Inner (deriv (Xhat u) t) (Yhat u t) := fun u hu t ht ↦ by
    have hconst : (fun τ ↦ minkowski3Inner (Xhat u τ) (Yhat u τ)) =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [hJ_open.mem_nhds ht] with τ hτ
      exact minkowski3Inner_X_assocCurve (hsp τ hτ) hu
    have hd := (hasDerivAt_minkowski3Inner (hXdiff u hu t ht).hasDerivAt
      (hYdiff u hu t ht).hasDerivAt).unique
      ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst)
    change minkowski3Inner (deriv (Xhat u) t) (Yhat u t) +
        minkowski3Inner (Xhat u t) (deriv (Yhat u) t) = 0 at hd
    have hneg : deriv (fun τ ↦ -Yhat u τ) t = -deriv (Yhat u) t :=
      (hYdiff u hu t ht).hasDerivAt.fun_neg.deriv
    rw [minkowski3Inner_comm (Xhat u t) (deriv (Yhat u) t)] at hd
    rw [hneg, minkowski3Inner_neg_left, minkowski3Inner_neg_right, neg_neg]
    linarith
  have hinitY : ∀ u ∈ I, -Yhat u 0 = -assocCurve X u := fun u hu ↦ by
    have heq : (fun v ↦ Xhat v 0) =ᶠ[𝓝 u] X := by
      filter_upwards [hI_open.mem_nhds hu] with v hv; exact hinit v hv
    have hd1 : deriv (fun v ↦ Xhat v 0) =ᶠ[𝓝 u] deriv X := heq.deriv
    have hT1 : unitTangent (fun v ↦ Xhat v 0) =ᶠ[𝓝 u] unitTangent X := by
      filter_upwards [hd1] with v hv; simp only [unitTangent_def, hv]
    have harc : arcDerivUnitTangent (fun v ↦ Xhat v 0) u = arcDerivUnitTangent X u := by
      simp only [arcDerivUnitTangent_def, hd1.eq_of_nhds, hT1.deriv_eq]
    have hk0 : curvature (fun v ↦ Xhat v 0) u = curvature X u := by
      simp only [curvature_def, harc]
    simp only [Yhat, assocCurve_def]
    rw [hk0, heq.eq_of_nhds, harc]
  constructor
  · intro hCF
    refine IsInverseCurvatureFlow.mk hI_open hI_ord hI_ne hJ_open hJ_ord h0J ?_ ?_ hinitY ?_ ?_
    · intro t ht; exact isSpacelikeCurveOn_negAssoc (hsp t ht) (fun v hv ↦ hk v hv t ht)
    · intro u hu t ht
      rw [negAssoc_curvature_eq_inv (hsp t ht) (fun v hv ↦ hk v hv t ht) hu]
      exact inv_ne_zero (hk u hu t ht)
    · intro u hu t ht; exact (hYdiff u hu t ht).neg
    · intro u hu t ht
      rw [negAssoc_assocCurve_eq_neg (hsp t ht) (fun v hv ↦ hk v hv t ht) hu,
        negAssoc_curvature_eq_inv (hsp t ht) (fun v hv ↦ hk v hv t ht) hu, inv_inv,
        hdt_sum u hu t ht, hCF.eq hu ht]
  · intro hICF
    refine IsCurvatureFlow.mk hI_open hI_ord hI_ne hJ_open hJ_ord h0J hsp hinit hXdiff ?_
    intro u hu t ht
    have h1 := hICF.eq hu ht
    rw [negAssoc_assocCurve_eq_neg (hsp t ht) (fun v hv ↦ hk v hv t ht) hu,
      negAssoc_curvature_eq_inv (hsp t ht) (fun v hv ↦ hk v hv t ht) hu, inv_inv,
      hdt_sum u hu t ht] at h1
    linarith

/-- **Trivial curvature flow solution (`Self_similar_cone2021.tex`, line 100)**: if
`X : ℝ → Fin 3 → ℝ` is a parabola (`k ≡ 0`) on `I`, then the stationary family
`Xhat u t = X u` on `I × J` (for any open, order-connected time interval `J` containing `0`) is a
solution to the curvature flow `\eqref{cficf}`. -/
theorem isCurvatureFlow_const_of_isParabolaOn {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (hP : IsParabolaOn X I) (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J) :
    IsCurvatureFlow (fun u _ ↦ X u) X I J := by
  obtain ⟨hX, hk⟩ := isParabolaOn_iff.mp hP
  refine IsCurvatureFlow.mk hX.isOpen hX.ordConnected hX.nonempty hJ_open hJ_ord h0J
    (fun _ _ ↦ hX) (fun _ _ ↦ rfl) (fun u _ t _ ↦ differentiableAt_const (X u))
    (fun u hu _ _ ↦ ?_)
  rw [deriv_const, minkowski3Inner_zero_left, hk u hu]

end Papers.arxiv_2109_03677
