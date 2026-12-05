module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa E. Danis, Jue Yan, "A new direct
   discontinuous Galerkin method with interface correction for two-dimensional compressible
   Navier-Stokes equations", arXiv:2104.09767 (v1), https://arxiv.org/abs/2104.09767, DOI:
   https://doi.org/10.1016/j.jcp.2021.110904. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09767.TimeAndExamples

import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Modal Reconstruction, DDGIC Evolution Operator, and SSP-RK3 Free-Stream Preservation

Connects the elementwise `L²(K)` orthonormal polynomial basis (`orthonormalPolyBasis`), broken
vector DG space (`nsDGSpace`), semi-discrete Navier–Stokes DDGIC modal right-hand side
(`nsDDGICModalRHS`), boundary operators (`inflowFarfieldGhostState`), and 3-stage SSP-RK3 time
integration (`ddgICSSPRK3Step`) from Sections 2.1, 2.2, 2.3, and 3 of Mustafa E. Danis and Jue Yan,
*A new direct discontinuous Galerkin method with interface correction for two-dimensional
compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Modal polynomial reconstruction & `(V_h^k)^4` embedding**: `modalReconstruct`,
  `modalReconstruct_def`, `modalReconstruct_mem`, `constModalCoeffs`,
  `modalReconstruct_constModalCoeffs`, `piecewiseModalReconstruct`,
  `piecewiseModalReconstruct_mem_nsDGSpace`.
- **Global DDGIC modal operator & SSP-RK3 step**: `ddgICModalOperator`, `ddgICModalSSPRK3Step`,
  `ddgICModalSSPRK3Step_eq_stageOut`, `ddgICModalSSPRK3Step_strong_stability`,
  `ddgICSSPRK3Step_eq_self_of_zero`.
- **Constant-state free-stream equilibrium (`k = 0`)**:
  `sum_edgeLength_smul_triangleEdgeNormal_eq_zero`, `nsDDGICModalRHS_eq_zero_of_const`,
  `ddgICModalOperator_const`.
- **Non-vacuity witness**: `witnessTriLower_freeStream_k0_preserved`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex`:
  - Section 2.1 (``, line 130) & Section 2.2 (``,
    line 440): `modalReconstruct`, `piecewiseModalReconstruct_mem_nsDGSpace`,
    `ddgICModalOperator`.
  - Section 3 (``, line 580): `ddgICModalSSPRK3Step`,
    `ddgICModalSSPRK3Step_eq_stageOut`, `ddgICModalSSPRK3Step_strong_stability`,
    `nsDDGICModalRHS_eq_zero_of_const`, `witnessTriLower_freeStream_k0_preserved`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open MeasureTheory PaperLib Set
open scoped InnerProductSpace Matrix Polynomial

/-! ### 1. Modal Reconstruction and Global DDGIC Evolution Under SSP-RK3 -/

section ModalDGAndSSP

/-- Steady-state preservation for `ddgICSSPRK3Step`: whenever `L c₀ = 0`, all three Shu–Osher
stages and the final SSP-RK3 state equal `c₀`. -/
theorem ddgICSSPRK3Step_eq_self_of_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V → V} (Δt : ℝ) {c₀ : V} (hL : L c₀ = 0) : ddgICSSPRK3Step L Δt c₀ = c₀ := by
  let Y := fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt c₀ i
  have hst := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L Δt c₀)
  have h0 : Y 0 = c₀ := by
    have h := (hst 0).symm
    rw [Fin.sum_univ_three, shuOsherRK3Tableau_matrix_of_le (by decide : (0 : Fin 3) ≤ 0),
      shuOsherRK3Tableau_matrix_of_le (by decide : (0 : Fin 3) ≤ 1),
      shuOsherRK3Tableau_matrix_of_le (by decide : (0 : Fin 3) ≤ 2)] at h
    simpa only [zero_smul, add_zero, smul_zero] using h
  have h1 : Y 1 = c₀ := by
    have h := (hst 1).symm
    rw [Fin.sum_univ_three, shuOsherRK3Tableau_matrix_one_zero,
      shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2)] at h
    change Y 1 = c₀ + Δt • ((1 : ℝ) • L (Y 0) + (0 : ℝ) • L (Y 1) + (0 : ℝ) • L (Y 2)) at h
    simpa only [h0, hL, one_smul, zero_smul, add_zero, smul_zero] using h
  have h2 : Y 2 = c₀ := by
    have h := (hst 2).symm
    rw [Fin.sum_univ_three, shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3))] at h
    change Y 2 = c₀ + Δt • ((1 / 4 : ℝ) • L (Y 0) + (1 / 4 : ℝ) • L (Y 1) +
      (0 : ℝ) • L (Y 2)) at h
    simpa only [h0, h1, hL, zero_smul, smul_zero, add_zero] using h
  rw [ddgICSSPRK3Step_def, shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply,
    Fin.sum_univ_three]
  change c₀ + Δt • (shuOsherRK3Tableau.weights 0 • L (Y 0) +
    shuOsherRK3Tableau.weights 1 • L (Y 1) + shuOsherRK3Tableau.weights 2 • L (Y 2)) = c₀
  simp [h0, h1, h2, hL]

/-- Local polynomial reconstruction `Q_h|_T(x) = ∑ j, c j m * φ_j(x)` from modal coefficients
`c : Fin (polyBasisDim k) → Fin 4 → ℝ` (`Eqn_sol_exp_scalar`, `Sec_Num_examples`). -/
noncomputable def modalReconstruct (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (c : Fin (polyBasisDim k) → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) : ℝ :=
  ∑ j : Fin (polyBasisDim k), c j m * orthonormalPolyBasis T k j x

theorem modalReconstruct_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (c : Fin (polyBasisDim k) → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) :
    modalReconstruct T k c x m =
      ∑ j : Fin (polyBasisDim k), c j m * orthonormalPolyBasis T k j x := rfl

/-- Each reconstructed conserved component `modalReconstruct T k c · m` lies in `P_k(ℝ²)`. -/
theorem modalReconstruct_mem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (c : Fin (polyBasisDim k) → Fin 4 → ℝ) (m : Fin 4) :
    (fun x ↦ modalReconstruct T k c x m) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k := by
  have hsum : (fun x ↦ modalReconstruct T k c x m) =
      ∑ j : Fin (polyBasisDim k), c j m • orthonormalPolyBasis T k j := by
    ext x
    simp [modalReconstruct_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (c j m) (orthonormalPolyBasis_mem T k j)

/-- Elementwise `L²(T)` projection modal coefficients `c j m = ∫_T Q₀ m φ_j(x) dx` representing
a spatially uniform conserved state `Q₀ : Fin 4 → ℝ` on triangle `T`. -/
noncomputable def constModalCoeffs (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (Q₀ : Fin 4 → ℝ) (j : Fin (polyBasisDim k)) (m : Fin 4) : ℝ :=
  triL2Inner T (fun _ ↦ Q₀ m) (orthonormalPolyBasis T k j)

/-- Reconstructing `constModalCoeffs T k Q₀` recovers `Q₀` identically at every point `x`. -/
theorem modalReconstruct_constModalCoeffs (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (Q₀ : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    modalReconstruct T k (constModalCoeffs T k Q₀) x = Q₀ := by
  ext m
  have hp : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Q₀ m) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C (Q₀ m),
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le k),
      fun _ ↦ by simp⟩
  simpa [modalReconstruct_def, constModalCoeffs] using (orthonormalPolyBasis_repr T hp x).symm

/-- Global broken polynomial field in `(V_h^k)^4` glued from modal coefficients `c` across `mesh`.
-/
noncomputable def piecewiseModalReconstruct
    (mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) (k : ℕ)
    (c : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim k) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) : ℝ :=
  piecewisePolyFun mesh (fun T ↦ ⟨fun y ↦ modalReconstruct T k (c T) y m,
    modalReconstruct_mem T k (c T) m⟩) x

/-- For every conforming triangulation `mesh` of `Ω`, `piecewiseModalReconstruct mesh k c` belongs
to the vector DG space `nsDGSpace Ω mesh k`. -/
theorem piecewiseModalReconstruct_mem_nsDGSpace {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} (k : ℕ)
    (hconf : FiniteElement.TaylorHood.IsConformingTriangulation2D Ω mesh)
    (c : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim k) → Fin 4 → ℝ) :
    piecewiseModalReconstruct mesh k c ∈ nsDGSpace Ω mesh k :=
  mem_nsDGSpace_iff.mpr fun m ↦ mem_scalarDGSpace_of_piecewisePoly hconf
    (fun T ↦ ⟨fun y ↦ modalReconstruct T k (c T) y m, modalReconstruct_mem T k (c T) m⟩)

/-- Global semi-discrete 2D compressible Navier–Stokes DDGIC modal evolution operator
(`Eqn_DDGIC_ns2d`, `Sec_Num_examples` line 580) acting on modal coefficients `c`. Interior edges
coupled via `nbr T e = some T'` read exterior traces from `modalReconstruct T' k (c T')`, while
boundary edges (`none`) evaluate `(Qbc, dQbc, d2Qbc)`. -/
noncomputable def ddgICModalOperator (k : ℕ) (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ)
    (hEdge : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ)
    (nbr : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      Option (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))))
    (Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (c : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim k) → Fin 4 → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Fin (polyBasisDim k) → Fin 4 → ℝ :=
  let Q := modalReconstruct T k (c T)
  nsDDGICModalRHS T k γ Pr μ β₀ β₁ (hEdge T) Q
    (fun e ↦ match nbr T e with | some T' => modalReconstruct T' k (c T') | none => Qbc T e Q)
    (fun e x m ↦ match nbr T e with
      | some T' => scalarSpatialGrad (fun y ↦ modalReconstruct T' k (c T') y m) x
      | none => dQbc T e Q x m)
    (fun e x m ↦ match nbr T e with
      | some T' => scalarSpatialHess (fun y ↦ modalReconstruct T' k (c T') y m) x
      | none => d2Qbc T e Q x m)

/-- 3-stage SSP-RK3 time step advancing DDGIC modal coefficients under `ddgICModalOperator`
(`Sec_Num_examples`, line 580). -/
noncomputable def ddgICModalSSPRK3Step (k : ℕ) (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ)
    (hEdge : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ)
    (nbr : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      Option (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))))
    (Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (Δt : ℝ)
    (c₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim k) → Fin 4 → ℝ) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim k) → Fin 4 → ℝ :=
  ddgICSSPRK3Step (ddgICModalOperator k γ Pr μ β₀ β₁ hEdge nbr Qbc dQbc d2Qbc) Δt c₀

/-- `ddgICModalSSPRK3Step` coincides with the 3rd-order `shuOsherRK3Tableau` stage readout. -/
theorem ddgICModalSSPRK3Step_eq_stageOut (k : ℕ) (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ)
    (hEdge : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ)
    (nbr : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      Option (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))))
    (Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (Δt : ℝ)
    (c₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim k) → Fin 4 → ℝ) :
    let L := ddgICModalOperator k γ Pr μ β₀ β₁ hEdge nbr Qbc dQbc d2Qbc
    ddgICModalSSPRK3Step k γ Pr μ β₀ β₁ hEdge nbr Qbc dQbc d2Qbc Δt c₀ =
      shuOsherRK3Tableau.stageOut L Δt c₀
        (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt c₀ i) ∧
      shuOsherRK3Tableau.IsOrderThree :=
  ddgICSSPRK3Step_eq_stageOut _ Δt c₀

/-- Strong stability preservation for `ddgICModalSSPRK3Step`. -/
theorem ddgICModalSSPRK3Step_strong_stability {k : ℕ} {γ Pr : ℝ} {μ : (Fin 4 → ℝ) → ℝ}
    {β₀ β₁ : ℝ} {hEdge : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ}
    {nbr : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      Option (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))}
    {Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {dQbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {d2Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ}
    {J : (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim k) → Fin 4 → ℝ) → ℝ}
    {τ_FE Δt : ℝ}
    (c₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim k) → Fin 4 → ℝ)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE,
      ∀ u, J (forwardEulerStep (ddgICModalOperator k γ Pr μ β₀ β₁ hEdge nbr Qbc dQbc d2Qbc) τ u) ≤
        J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    J (ddgICModalSSPRK3Step k γ Pr μ β₀ β₁ hEdge nbr Qbc dQbc d2Qbc Δt c₀) ≤ J c₀ :=
  ddgICSSPRK3Step_strong_stability c₀ hJ hFE hΔt_nonneg hΔt_le

end ModalDGAndSSP

/-! ### 2. Free-Stream Constant-State Preservation (`k = 0`) -/

section FreeStreamPreservation

private lemma const_of_mem_polyFunSubmodule_zero {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 0)
    (x : EuclideanSpace ℝ (Fin 2)) : p x = p 0 := by
  obtain ⟨P, hP_deg, hP_eq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  have hP0 : P.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP_deg)
  have hev : ∀ y : Fin 2 → ℝ, MvPolynomial.eval y P = ∑ d ∈ P.support, P.coeff d := fun y ↦ by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hs := (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd).trans_eq hP0
    rw [Nat.le_zero, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two,
      Nat.add_eq_zero_iff] at hs
    simp [Fin.prod_univ_two, hs.1, hs.2]
  rw [hP_eq x, hP_eq 0, hev, hev]

/-- Geometric outward-normal balance `∑ e, edgeLength T e • triangleEdgeNormal T e = 0` on every
nondegenerate planar triangle `T`. -/
theorem sum_edgeLength_smul_triangleEdgeNormal_eq_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ e : Fin 3, edgeLength T e • triangleEdgeNormal T e = 0 := by
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun e ↦ WithLp.toLp 2 ![-(edgeVector T e 1), edgeVector T e 0]
  have hs0 : edgeStart T 0 = T.points 1 := rfl
  have hs1 : edgeStart T 1 = T.points 2 := rfl
  have hs2 : edgeStart T 2 = T.points 0 := rfl
  have he0 : edgeEnd T 0 = T.points 2 := rfl
  have he1 : edgeEnd T 1 = T.points 0 := rfl
  have he2 : edgeEnd T 2 = T.points 1 := rfl
  have hdet : ∀ e : Fin 3, ⟪w e, T.points e - edgeStart T e⟫_ℝ = triangleSignedDet T := fun e ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [w, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, edgeVector_def, PiLp.sub_apply, triangleSignedDet_def]
    fin_cases e <;> dsimp
    · rw [hs0, he0]; ring
    · rw [hs1, he1]; ring
    · rw [hs2, he2]; ring
  have hterm : ∀ e : Fin 3, edgeLength T e • triangleEdgeNormal T e =
      (if 0 < triangleSignedDet T then (-1 : ℝ) else 1) • w e := fun e ↦ by
    rw [triangleEdgeNormal_def]
    dsimp only
    rw [hdet e, smul_smul, mul_div_cancel₀ _ (edgeLength_pos T e).ne']
  simp_rw [hterm, ← Finset.smul_sum]
  have hw0 : ∑ e : Fin 3, w e = 0 := by
    ext i
    rw [Fin.sum_univ_three]
    simp only [w, PiLp.add_apply, PiLp.zero_apply, edgeVector_def, PiLp.sub_apply, hs0, hs1, hs2,
      he0, he1, he2]
    fin_cases i <;> dsimp <;> ring
  rw [hw0, smul_zero]

/-- Free-stream vanishing of `nsDDGICModalRHS` at degree `k = 0` on constant state `Q₀` with
matching constant exterior traces `(QExt = Q₀, dQExt = 0, d2QExt = 0)`. -/
theorem nsDDGICModalRHS_eq_zero_of_const (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ) (Q₀ : Fin 4 → ℝ)
    (j : Fin (polyBasisDim 0)) (l : Fin 4) :
    nsDDGICModalRHS T 0 γ Pr μ β₀ β₁ hEdge (fun _ ↦ Q₀)
      (fun _ _ ↦ Q₀) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) j l = 0 := by
  have hc : ∀ x, orthonormalPolyBasis T 0 j x = orthonormalPolyBasis T 0 j 0 :=
    const_of_mem_polyFunSubmodule_zero (orthonormalPolyBasis_mem T 0 j)
  have hg : ∀ x, scalarSpatialGrad (orthonormalPolyBasis T 0 j) x = 0 := fun x ↦ by
    rw [show orthonormalPolyBasis T 0 j = fun _ ↦ orthonormalPolyBasis T 0 j 0 from funext hc]
    ext i; fin_cases i <;> simp [scalarSpatialGrad_zero, scalarSpatialGrad_one]
  have hQs : ∀ x m, scalarSpatialGrad (fun _ ↦ Q₀ m) x = 0 := fun x m ↦ by
    ext i; fin_cases i <;> simp [scalarSpatialGrad_zero, scalarSpatialGrad_one]
  have hQh : ∀ x m, scalarSpatialHess (fun _ ↦ Q₀ m) x = 0 := fun x m ↦ by
    ext a b; simp [scalarSpatialHess_apply]
  have hflux : ∀ e x,
      (laxFriedrichsConvFlux γ Q₀ Q₀ (triangleEdgeNormal T e) l -
        nsViscousNumFlux γ Pr μ β₀ β₁ (hEdge e) Q₀ Q₀
          (fun m ↦ scalarSpatialGrad (fun _ ↦ Q₀ m) x) (fun _ ↦ 0)
          (fun m ↦ scalarSpatialHess (fun _ ↦ Q₀ m) x) (fun _ ↦ 0)
          (triangleEdgeNormal T e) l) *
        orthonormalPolyBasis T 0 j x =
      orthonormalPolyBasis T 0 j 0 *
        (convFluxX γ Q₀ l * triangleEdgeNormal T e 0 +
          convFluxY γ Q₀ l * triangleEdgeNormal T e 1) := fun e x ↦ by
    have hm0 : (fun m : Fin 4 ↦ scalarSpatialGrad (fun _ ↦ Q₀ m) x) = fun _ ↦ 0 := by
      ext m i; exact congrArg (· i) (hQs x m)
    have hm2 : (fun m : Fin 4 ↦ scalarSpatialHess (fun _ ↦ Q₀ m) x) = fun _ ↦ 0 := by
      ext m a b; rw [hQh x m]
    have hvisc : nsViscousNumFlux γ Pr μ β₀ β₁ (hEdge e) Q₀ Q₀
        (fun m ↦ scalarSpatialGrad (fun _ ↦ Q₀ m) x) (fun _ ↦ 0)
        (fun m ↦ scalarSpatialHess (fun _ ↦ Q₀ m) x) (fun _ ↦ 0)
        (triangleEdgeNormal T e) l = 0 := by
      rw [hm0, hm2, nsViscousNumFlux_def]
      simp
    rw [laxFriedrichsConvFlux_consistent, hvisc, sub_zero, hc x]
    ring
  rw [nsDDGICModalRHS_def]
  have hvol : (∫ x in T.closedInterior,
      ((convFluxX γ Q₀ l - viscousFluxX γ Pr (μ Q₀) Q₀ (spatialFieldGrad (fun _ ↦ Q₀) x) l) *
          scalarSpatialGrad (orthonormalPolyBasis T 0 j) x 0 +
        (convFluxY γ Q₀ l - viscousFluxY γ Pr (μ Q₀) Q₀ (spatialFieldGrad (fun _ ↦ Q₀) x) l) *
          scalarSpatialGrad (orthonormalPolyBasis T 0 j) x 1)) = 0 := by simp [hg]
  have hic : (∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦ nsInterfaceCorrection γ Pr μ Q₀ Q₀
      (scalarSpatialGrad (orthonormalPolyBasis T 0 j) x) (triangleEdgeNormal T e) l)) = 0 := by
    simp [triangleEdgeIntegral_def]
  have he : ∀ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
      (laxFriedrichsConvFlux γ Q₀ Q₀ (triangleEdgeNormal T e) l -
        nsViscousNumFlux γ Pr μ β₀ β₁ (hEdge e) Q₀ Q₀
          (fun m ↦ scalarSpatialGrad (fun _ ↦ Q₀ m) x) (fun _ ↦ 0)
          (fun m ↦ scalarSpatialHess (fun _ ↦ Q₀ m) x) (fun _ ↦ 0)
          (triangleEdgeNormal T e) l) * orthonormalPolyBasis T 0 j x) =
      orthonormalPolyBasis T 0 j 0 *
        (convFluxX γ Q₀ l * (edgeLength T e * triangleEdgeNormal T e 0) +
          convFluxY γ Q₀ l * (edgeLength T e * triangleEdgeNormal T e 1)) := fun e ↦ by
    simp_rw [hflux e]
    rw [triangleEdgeIntegral_def, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  have hedge : (∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
      (laxFriedrichsConvFlux γ Q₀ Q₀ (triangleEdgeNormal T e) l -
        nsViscousNumFlux γ Pr μ β₀ β₁ (hEdge e) Q₀ Q₀
          (fun m ↦ scalarSpatialGrad (fun _ ↦ Q₀ m) x) (fun _ ↦ 0)
          (fun m ↦ scalarSpatialHess (fun _ ↦ Q₀ m) x) (fun _ ↦ 0)
          (triangleEdgeNormal T e) l) * orthonormalPolyBasis T 0 j x)) = 0 := by
    simp_rw [he, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hnorm := sum_edgeLength_smul_triangleEdgeNormal_eq_zero T
    have hn0 : (∑ e : Fin 3, edgeLength T e * triangleEdgeNormal T e 0) = 0 := by
      have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hnorm
      simpa [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] using hc0
    have hn1 : (∑ e : Fin 3, edgeLength T e * triangleEdgeNormal T e 1) = 0 := by
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hnorm
      simpa [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] using hc1
    rw [hn0, hn1]
    ring
  dsimp only at hvol hedge hic ⊢
  rw [hvol, hedge, hic]
  ring

/-- Global `k = 0` free-stream equilibrium: `ddgICModalOperator` vanishes identically on
`fun T ↦ constModalCoeffs T 0 Q₀` whenever boundary edges match `(Q₀, 0, 0)`. -/
theorem ddgICModalOperator_const (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ)
    (hEdge : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ)
    (nbr : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      Option (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))))
    (Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2Qbc : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) →
      EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (Q₀ : Fin 4 → ℝ)
    (hQbc : ∀ T e, nbr T e = none → Qbc T e (fun _ ↦ Q₀) = fun _ ↦ Q₀)
    (hdQbc : ∀ T e, nbr T e = none → dQbc T e (fun _ ↦ Q₀) = 0)
    (hd2Qbc : ∀ T e, nbr T e = none → d2Qbc T e (fun _ ↦ Q₀) = 0) :
    ddgICModalOperator 0 γ Pr μ β₀ β₁ hEdge nbr Qbc dQbc d2Qbc
      (fun T ↦ constModalCoeffs T 0 Q₀) = 0 := by
  ext T j l
  have hrec : ∀ K, modalReconstruct K 0 (constModalCoeffs K 0 Q₀) = fun _ ↦ Q₀ :=
    fun K ↦ funext (modalReconstruct_constModalCoeffs K 0 Q₀)
  have hExt : (fun e ↦ match nbr T e with
      | some T' => modalReconstruct T' 0 (constModalCoeffs T' 0 Q₀)
      | none => Qbc T e (modalReconstruct T 0 (constModalCoeffs T 0 Q₀))) = fun _ _ ↦ Q₀ := by
    ext e x m
    cases hnbr : nbr T e with
    | some T' => simp [hrec T']
    | none => simp [hrec T, hQbc T e hnbr]
  have hdExt : (fun e x m ↦ match nbr T e with
      | some T' =>
          scalarSpatialGrad (fun y ↦ modalReconstruct T' 0 (constModalCoeffs T' 0 Q₀) y m) x
      | none => dQbc T e (modalReconstruct T 0 (constModalCoeffs T 0 Q₀)) x m) =
      fun _ _ _ ↦ 0 := by
    ext e x m i
    cases hnbr : nbr T e with
    | some T' =>
      fin_cases i <;> simp [hrec T', scalarSpatialGrad_zero, scalarSpatialGrad_one]
    | none => simp [hrec T, hdQbc T e hnbr]
  have hd2Ext : (fun e x m ↦ match nbr T e with
      | some T' =>
          scalarSpatialHess (fun y ↦ modalReconstruct T' 0 (constModalCoeffs T' 0 Q₀) y m) x
      | none => d2Qbc T e (modalReconstruct T 0 (constModalCoeffs T 0 Q₀)) x m) =
      fun _ _ _ ↦ 0 := by
    ext e x m a b
    cases hnbr : nbr T e with
    | some T' => simp [hrec T', scalarSpatialHess_apply]
    | none => simp [hrec T, hd2Qbc T e hnbr]
  dsimp only [ddgICModalOperator]
  rw [hExt, hdExt, hd2Ext, hrec T]
  exact nsDDGICModalRHS_eq_zero_of_const T γ Pr μ β₀ β₁ (hEdge T) Q₀ j l

end FreeStreamPreservation

/-! ### 3. Concrete Non-Vacuity Witness -/

section NonVacuityWitnesses

/-- Concrete `k = 0` free-stream preservation witness on `witnessTriLower` for air (`airGamma`,
`airPrandtl`) with Sutherland viscosity and inflow boundary trace
`Qinf = inflowFarfieldGhostState airGamma 1 2 (-1) 2 = witnessState`: the modal projection
reconstructs `witnessState`, embeds in `nsDGSpace`, annihilates `ddgICModalOperator`, and stays
exactly fixed under `ddgICModalSSPRK3Step` at half the CFL bound. -/
theorem witnessTriLower_freeStream_k0_preserved :
    let mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := {witnessTriLower}
    let hne : mesh.Nonempty := Finset.singleton_nonempty witnessTriLower
    let Qinf := inflowFarfieldGhostState airGamma 1 2 (-1) 2
    let c₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin (polyBasisDim 0) → Fin 4 → ℝ :=
      fun T ↦ constModalCoeffs T 0 Qinf
    let Δt := cflTimeStepBound hne (fun _ ↦ soundSpeed airGamma Qinf) (fun _ ↦ ‖velVec Qinf‖)
      (fun _ ↦ sutherlandViscosityState 1 1 1 1 Qinf) (minVolumeQuadWeight 0) (1 / 10) / 2
    let nbr : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 →
      Option (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := fun _ _ ↦ none
    let L := ddgICModalOperator 0 airGamma airPrandtl (sutherlandViscosityState 1 1 1 1)
      (scalarDDGBeta0 0) (scalarDDGBeta1 0) (fun T _ ↦ inscribedDiameter T) nbr
      (fun _ _ _ _ ↦ Qinf) (fun _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    Qinf = witnessState ∧ IsAdmissibleState Qinf ∧
      (∀ x, modalReconstruct witnessTriLower 0 (c₀ witnessTriLower) x = witnessState) ∧
      piecewiseModalReconstruct mesh 0 c₀ ∈
        nsDGSpace witnessTriLower.closedInterior mesh 0 ∧
      ddgICCFLCondition hne (fun _ ↦ soundSpeed airGamma Qinf) (fun _ ↦ ‖velVec Qinf‖)
        (fun _ ↦ sutherlandViscosityState 1 1 1 1 Qinf) (minVolumeQuadWeight 0) (1 / 10) Δt ∧
      L c₀ = 0 ∧
      ddgICModalSSPRK3Step 0 airGamma airPrandtl (sutherlandViscosityState 1 1 1 1)
        (scalarDDGBeta0 0) (scalarDDGBeta1 0) (fun T _ ↦ inscribedDiameter T) nbr
        (fun _ _ _ _ ↦ Qinf) (fun _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) Δt c₀ = c₀ := by
  intro mesh hne Qinf c₀ Δt nbr L
  have hQinf : Qinf = witnessState := by
    have hγ0 : airGamma - 1 ≠ 0 := (sub_pos.mpr one_lt_airGamma).ne'
    have hEq := inflowFarfieldGhostState_eq_conservedOfPrimitives hγ0 one_ne_zero 2 (-1) 2
    have he5 : (2 : ℝ) / ((airGamma - 1) * 1) = 5 := by rw [airGamma_def]; norm_num
    change inflowFarfieldGhostState airGamma 1 2 (-1) 2 = witnessState
    rw [hEq, he5, ← witnessState_def]
  have hAdm : IsAdmissibleState Qinf := by rw [hQinf]; exact witnessState_isAdmissible
  have hL0 : L c₀ = 0 := ddgICModalOperator_const airGamma airPrandtl
    (sutherlandViscosityState 1 1 1 1) (scalarDDGBeta0 0) (scalarDDGBeta1 0)
    (fun T _ ↦ inscribedDiameter T) nbr (fun _ _ _ _ ↦ Qinf) (fun _ _ _ _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ 0) Qinf (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  refine ⟨hQinf, hAdm, fun x ↦ (modalReconstruct_constModalCoeffs _ 0 Qinf x).trans hQinf, ?_, ?_,
    hL0, ddgICSSPRK3Step_eq_self_of_zero Δt hL0⟩
  · exact piecewiseModalReconstruct_mem_nsDGSpace 0 witnessTriLower_isShapeRegular.2.1 c₀
  · exact ddgICCFLCondition_half_bound hne _ (fun _ _ ↦ soundSpeed_pos one_lt_airGamma hAdm)
      (fun _ _ ↦ norm_nonneg _) (minVolumeQuadWeight_pos 0) (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
