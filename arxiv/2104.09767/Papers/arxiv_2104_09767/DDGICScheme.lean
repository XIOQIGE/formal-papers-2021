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

public import Papers.arxiv_2104_09767.ScalarDDGIC
public import Papers.arxiv_2104_09767.DiffusionMatrices

/-!
# New DDGIC Scheme for 2D Compressible Navier–Stokes and General `N`-Equation Systems

Formalization of the new direct discontinuous Galerkin method with interface correction (DDGIC) for
two-dimensional compressible Navier–Stokes equations and general `N`-component conservation laws
with nonlinear diffusion from Section 2.2 (including Section 2.2.2 and Remark 4) of Mustafa E. Danis
and Jue Yan, *A new direct discontinuous Galerkin method with interface correction for
two-dimensional compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Vector DG polynomial space & traces**: `nsDGSpace`, `mem_nsDGSpace_iff`, `stateJump`,
  `stateJump_apply`, `stateJump_self`, `stateJump_swap`, `stateAvg`, `stateAvg_apply`,
  `stateAvg_self`, `stateAvg_comm`, `nsDDGGradFlux`, `nsDDGGradFlux_apply`,
  `nsDDGGradFlux_consistent`, `nsDDGGradFlux_swap_neg`.
- **Compressible Navier–Stokes viscous numerical flux & interface correction**:
  `nsViscousNumFlux`, `nsViscousNumFlux_def`, `nsViscousNumFlux_zero`, `nsViscousNumFlux_one`,
  `nsViscousNumFlux_two`, `nsViscousNumFlux_three`, `nsViscousNumFlux_consistent`,
  `nsViscousNumFlux_swap_neg`, `nsInterfaceCorrection`, `nsInterfaceCorrection_def`,
  `nsInterfaceCorrection_zero`, `nsInterfaceCorrection_one`, `nsInterfaceCorrection_two`,
  `nsInterfaceCorrection_three`, `nsInterfaceCorrection_self`, `nsInterfaceCorrection_swap_neg`.
- **Semi-discrete Navier–Stokes DDG & DDGIC modal equations**:
  `IsNSWeakModalOnElement`, `nsDDGICModalRHS`, `IsNSDDGICModalOnElement`,
  `isNSDDGICModalOnElement_iff_eq_rhs`, `isNSDDGICModalOnElement_iff_weak_of_eq_trace`,
  `nsDDGIC_interior_edge_conservation`.
- **General `N`-equation framework (Remark 4)**: `systemDirectionVector`,
  `systemViscousNumFlux`, `systemViscousNumFlux_swap_neg`, `systemInterfaceCorrection`,
  `systemInterfaceCorrection_self`, `systemInterfaceCorrection_swap_neg`,
  `nsViscousNumFlux_eq_systemViscousNumFlux`,
  `nsInterfaceCorrection_eq_systemInterfaceCorrection`.
- **Non-vacuity witnesses**: `witnessState_nsViscousNumFlux_consistent`,
  `witnessUnitSquare_nsInterfaceCorrection_symm`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex`:
  - Section 2.2 (``, ``, lines 270–288): `nsDGSpace`,
    `IsNSWeakModalOnElement`.
  - Section 2.2.2 (``, ``,
    ``, ``, ``,
    ``, lines 382–450): `nsDDGGradFlux`, `nsViscousNumFlux`,
    `nsInterfaceCorrection`, `nsDDGICModalRHS`, `IsNSDDGICModalOnElement`,
    `nsDDGIC_interior_edge_conservation`.
  - Remark 4 (lines 452–477): `systemDirectionVector`, `systemViscousNumFlux`,
    `systemInterfaceCorrection`, `nsViscousNumFlux_eq_systemViscousNumFlux`,
    `nsInterfaceCorrection_eq_systemInterfaceCorrection`.

## Formalization Notes

In Remark 4 (line 469), the general `N`-system interface correction formula displays the gradient
jump `\llbracket \nabla \bQ^{(n)}_h \rrbracket` (a `2`-vector) multiplying the scalar column vector
`(\bxi^{(ln)} \cdot \nabla \phi_j)_{l=1}^N`, whereas the scalar formula (`Eqn_DDGIC_scalar`,
line 196) and the 4-component Navier–Stokes formula (`eq:Icorr_NS`, lines 429–435) multiply by the
scalar state jump `\llbracket \bQ^{(n)}_h \rrbracket`; `systemInterfaceCorrection` uses the scalar
state jump `scalarJump (QMinus n) (QPlus n)`, matching `nsInterfaceCorrection`
(`nsInterfaceCorrection_eq_systemInterfaceCorrection`).
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open MeasureTheory Set
open scoped InnerProductSpace Matrix

/-! ### 1. Vector DG Space `(V_h^k)^4`, State Jumps/Averages, and Componentwise DDG Gradient Flux -/

section VectorDGSpaceAndTraces

/-- Four-component broken polynomial space `(V_h^k)^4` for the 2D compressible Navier–Stokes
conserved state `Q_h = (ρ_h, (ρ u)_h, (ρ v)_h, E_h)`. -/
noncomputable def nsDGSpace (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) where
  carrier := {Q | ∀ m : Fin 4, (fun x ↦ Q x m) ∈ scalarDGSpace Ω mesh k}
  zero_mem' := fun _ ↦ Submodule.zero_mem _
  add_mem' := fun h₁ h₂ m ↦ Submodule.add_mem _ (h₁ m) (h₂ m)
  smul_mem' := fun c {_} h m ↦ Submodule.smul_mem _ c (h m)

@[simp, grind =]
theorem mem_nsDGSpace_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))} {k : ℕ}
    {Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ} :
    Q ∈ nsDGSpace Ω mesh k ↔ ∀ m : Fin 4, (fun x ↦ Q x m) ∈ scalarDGSpace Ω mesh k :=
  Iff.rfl

/-- Componentwise state jump `⟦Q_h⟧ = Q_h^+ - Q_h^-` for an `N`-component system. -/
def stateJump {N : ℕ} (QMinus QPlus : Fin N → ℝ) (m : Fin N) : ℝ :=
  scalarJump (QMinus m) (QPlus m)

@[simp, grind =]
theorem stateJump_apply {N : ℕ} (QMinus QPlus : Fin N → ℝ) (m : Fin N) :
    stateJump QMinus QPlus m = QPlus m - QMinus m := rfl

@[simp, grind =]
theorem stateJump_self {N : ℕ} (Q : Fin N → ℝ) : stateJump Q Q = 0 := by
  ext m; simp

theorem stateJump_swap {N : ℕ} (QMinus QPlus : Fin N → ℝ) :
    stateJump QPlus QMinus = -stateJump QMinus QPlus := by
  ext m; simp only [stateJump_apply, Pi.neg_apply]; ring

/-- Componentwise state average `{{Q_h}} = (Q_h^+ + Q_h^-) / 2` for an `N`-component system. -/
noncomputable def stateAvg {N : ℕ} (QMinus QPlus : Fin N → ℝ) (m : Fin N) : ℝ :=
  scalarAvg (QMinus m) (QPlus m)

@[simp, grind =]
theorem stateAvg_apply {N : ℕ} (QMinus QPlus : Fin N → ℝ) (m : Fin N) :
    stateAvg QMinus QPlus m = (QPlus m + QMinus m) / 2 := rfl

@[simp, grind =]
theorem stateAvg_self {N : ℕ} (Q : Fin N → ℝ) : stateAvg Q Q = Q := by
  ext m; simp only [stateAvg_apply]; ring

theorem stateAvg_comm {N : ℕ} (QMinus QPlus : Fin N → ℝ) :
    stateAvg QPlus QMinus = stateAvg QMinus QPlus := by
  ext m; simp only [stateAvg_apply]; ring

/-- Componentwise linear DDG gradient numerical flux `\widehat{∇ Q_h^(m)}` (`eq:numvisc_flux_bQ`)
applied independently to each conserved component `m : Fin N`. -/
noncomputable def nsDDGGradFlux {N : ℕ} (β₀ β₁ h_e : ℝ) (QMinus QPlus : Fin N → ℝ)
    (dQMinus dQPlus : Fin N → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (m : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  ddgGradFlux β₀ β₁ h_e (QMinus m) (QPlus m) (dQMinus m) (dQPlus m) (d2QMinus m) (d2QPlus m) n

@[simp, grind =]
theorem nsDDGGradFlux_apply {N : ℕ} (β₀ β₁ h_e : ℝ) (QMinus QPlus : Fin N → ℝ)
    (dQMinus dQPlus : Fin N → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (m : Fin N) :
    nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n m =
      ddgGradFlux β₀ β₁ h_e (QMinus m) (QPlus m) (dQMinus m) (dQPlus m)
        (d2QMinus m) (d2QPlus m) n := rfl

/-- Consistency of `nsDDGGradFlux` along continuous traces. -/
theorem nsDDGGradFlux_consistent {N : ℕ} (β₀ β₁ h_e : ℝ) (Q : Fin N → ℝ)
    (dQ : Fin N → EuclideanSpace ℝ (Fin 2)) (d2Q : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (m : Fin N) :
    nsDDGGradFlux β₀ β₁ h_e Q Q dQ dQ d2Q d2Q n m = dQ m := by
  simp

theorem nsDDGGradFlux_swap_neg {N : ℕ} (β₀ β₁ h_e : ℝ) (QMinus QPlus : Fin N → ℝ)
    (dQMinus dQPlus : Fin N → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (m : Fin N) :
    nsDDGGradFlux β₀ β₁ h_e QPlus QMinus dQPlus dQMinus d2QPlus d2QMinus (-n) m =
      nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n m :=
  ddgGradFlux_swap_neg β₀ β₁ h_e (QMinus m) (QPlus m) (dQMinus m) (dQPlus m)
    (d2QMinus m) (d2QPlus m) n

end VectorDGSpaceAndTraces

/-! ### 2. New Viscous Numerical Flux and Interface Correction for 2D Compressible Navier–Stokes -/

section NSViscousFluxAndInterfaceCorrection

/-- New DDGIC viscous numerical flux `\widehat{F_v}(Q_h, ∇Q_h) · n` (`eq:Fvhat_NS`) for 2D
compressible Navier–Stokes under dynamic viscosity law `μ : (Fin 4 → ℝ) → ℝ`, evaluated at the
interface average `{{Q_h}} = stateAvg QMinus QPlus`. -/
noncomputable def nsViscousNumFlux (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (dQMinus dQPlus : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) : ℝ :=
  let Qavg := stateAvg QMinus QPlus
  ∑ m : Fin 4,
    ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n m,
      nsDirectionVector γ Pr (μ Qavg) Qavg l m n⟫_ℝ

theorem nsViscousNumFlux_def (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (dQMinus dQPlus : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsViscousNumFlux γ Pr μ β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n l =
      ∑ m : Fin 4,
        ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n m,
          nsDirectionVector γ Pr (μ (stateAvg QMinus QPlus)) (stateAvg QMinus QPlus) l m n⟫_ℝ :=
  rfl

/-- Continuity equation (`l = 0`) viscous numerical flux vanishes identically
(`eq:Fvhat_NS`, row 1). -/
@[simp, grind =]
theorem nsViscousNumFlux_zero (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (dQMinus dQPlus : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsViscousNumFlux γ Pr μ β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 0 = 0 := by
  simp [nsViscousNumFlux_def]

/-- `x`-momentum (`l = 1`) viscous numerical flux (`Eqn_x_mom_diff_numFlux` & `eq:Fvhat_NS`, row 2)
reduces to the three terms `m = 0, 1, 2`. -/
theorem nsViscousNumFlux_one (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (dQMinus dQPlus : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsViscousNumFlux γ Pr μ β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 1 =
      let Qavg := stateAvg QMinus QPlus
      ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 0,
          nsDirectionVector γ Pr (μ Qavg) Qavg 1 0 n⟫_ℝ +
        ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 1,
          nsDirectionVector γ Pr (μ Qavg) Qavg 1 1 n⟫_ℝ +
        ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 2,
          nsDirectionVector γ Pr (μ Qavg) Qavg 1 2 n⟫_ℝ := by
  rw [nsViscousNumFlux_def, Fin.sum_univ_four]
  simp [nsDirectionVector_one_three, add_assoc]

/-- `y`-momentum (`l = 2`) viscous numerical flux (`eq:Fvhat_NS`, row 3) reduces to the three terms
`m = 0, 1, 2`. -/
theorem nsViscousNumFlux_two (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (dQMinus dQPlus : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsViscousNumFlux γ Pr μ β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 2 =
      let Qavg := stateAvg QMinus QPlus
      ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 0,
          nsDirectionVector γ Pr (μ Qavg) Qavg 2 0 n⟫_ℝ +
        ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 1,
          nsDirectionVector γ Pr (μ Qavg) Qavg 2 1 n⟫_ℝ +
        ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 2,
          nsDirectionVector γ Pr (μ Qavg) Qavg 2 2 n⟫_ℝ := by
  rw [nsViscousNumFlux_def, Fin.sum_univ_four]
  simp [nsDirectionVector_two_three, add_assoc]

/-- Total energy (`l = 3`) viscous numerical flux (`eq:Fvhat_NS`, row 4) sums all four conserved
gradient fluxes `m = 0, 1, 2, 3`. -/
theorem nsViscousNumFlux_three (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (dQMinus dQPlus : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsViscousNumFlux γ Pr μ β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 3 =
      let Qavg := stateAvg QMinus QPlus
      ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 0,
          nsDirectionVector γ Pr (μ Qavg) Qavg 3 0 n⟫_ℝ +
        ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 1,
          nsDirectionVector γ Pr (μ Qavg) Qavg 3 1 n⟫_ℝ +
        ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 2,
          nsDirectionVector γ Pr (μ Qavg) Qavg 3 2 n⟫_ℝ +
        ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n 3,
          nsDirectionVector γ Pr (μ Qavg) Qavg 3 3 n⟫_ℝ := by
  rw [nsViscousNumFlux_def, Fin.sum_univ_four]

/-- Exact PDE consistency of `nsViscousNumFlux`: when interior and exterior traces agree
(`Q^- = Q^+ = Q`, `∇Q^- = ∇Q^+`, `∇²Q^- = ∇²Q^+`), `nsViscousNumFlux` equals the exact physical
normal viscous flux `n_1 f_v(Q, ∇Q) + n_2 g_v(Q, ∇Q)`. -/
theorem nsViscousNumFlux_consistent (γ : ℝ) {Pr : ℝ} (hPr : Pr ≠ 0) (μ : (Fin 4 → ℝ) → ℝ)
    (β₀ β₁ h_e : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0)
    (dQ : Fin 4 → EuclideanSpace ℝ (Fin 2)) (d2Q : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsViscousNumFlux γ Pr μ β₀ β₁ h_e Q Q dQ dQ d2Q d2Q n l =
      n 0 * viscousFluxX γ Pr (μ Q) Q (fun m i ↦ dQ m i) l +
        n 1 * viscousFluxY γ Pr (μ Q) Q (fun m i ↦ dQ m i) l := by
  rw [nsViscousNumFlux_def, stateAvg_self,
    nsViscousNormal_eq_sum_inner_nsDirectionVector γ hPr (μ Q) hρ (fun m i ↦ dQ m i) n l]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heq : WithLp.toLp 2 (fun i ↦ dQ m i) = dQ m := by ext i; rfl
  rw [nsDDGGradFlux_consistent, heq]

/-- Conservation (skew-symmetry) of `nsViscousNumFlux` across an interior interface when swapping
`(Q^-, Q^+)` and reversing `n ↦ -n`. -/
theorem nsViscousNumFlux_swap_neg (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (dQMinus dQPlus : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsViscousNumFlux γ Pr μ β₀ β₁ h_e QPlus QMinus dQPlus dQMinus d2QPlus d2QMinus (-n) l =
      -nsViscousNumFlux γ Pr μ β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n l := by
  rw [nsViscousNumFlux_def, nsViscousNumFlux_def, stateAvg_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hneg : nsDirectionVector γ Pr (μ (stateAvg QMinus QPlus)) (stateAvg QMinus QPlus) l m (-n) =
      -nsDirectionVector γ Pr (μ (stateAvg QMinus QPlus)) (stateAvg QMinus QPlus) l m n := by
    ext i
    simp [nsDirectionVector_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [nsDDGGradFlux_swap_neg, hneg, inner_neg_right]

/-- New DDGIC interface correction vector `I_corr(Q_h, φ_j) · n` (`eq:Icorr_NS`) for 2D
compressible Navier–Stokes:
`(1 / 2) ∑_{m=0}^3 ⟦Q_h^(m)⟧ (ξ^(lm)({{Q_h}}, n) · ∇φ_j)`. -/
noncomputable def nsInterfaceCorrection (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) : ℝ :=
  let Qavg := stateAvg QMinus QPlus
  (1 / 2 : ℝ) * ∑ m : Fin 4,
    stateJump QMinus QPlus m * ⟪nsDirectionVector γ Pr (μ Qavg) Qavg l m n, gradPhi⟫_ℝ

theorem nsInterfaceCorrection_def (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsInterfaceCorrection γ Pr μ QMinus QPlus gradPhi n l =
      (1 / 2 : ℝ) * ∑ m : Fin 4,
        stateJump QMinus QPlus m *
          ⟪nsDirectionVector γ Pr (μ (stateAvg QMinus QPlus)) (stateAvg QMinus QPlus) l m n,
            gradPhi⟫_ℝ :=
  rfl

/-- Continuity equation (`l = 0`) interface correction vanishes (`eq:Icorr_NS`, row 1). -/
@[simp, grind =]
theorem nsInterfaceCorrection_zero (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsInterfaceCorrection γ Pr μ QMinus QPlus gradPhi n 0 = 0 := by
  simp [nsInterfaceCorrection_def]

/-- `x`-momentum (`l = 1`) interface correction (`eq:Icorr_NS`, row 2). -/
theorem nsInterfaceCorrection_one (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsInterfaceCorrection γ Pr μ QMinus QPlus gradPhi n 1 =
      let Qavg := stateAvg QMinus QPlus
      (1 / 2 : ℝ) *
        ⟪stateJump QMinus QPlus 0 • nsDirectionVector γ Pr (μ Qavg) Qavg 1 0 n +
          stateJump QMinus QPlus 1 • nsDirectionVector γ Pr (μ Qavg) Qavg 1 1 n +
          stateJump QMinus QPlus 2 • nsDirectionVector γ Pr (μ Qavg) Qavg 1 2 n, gradPhi⟫_ℝ := by
  rw [nsInterfaceCorrection_def, Fin.sum_univ_four]
  simp [nsDirectionVector_one_three, inner_add_left, real_inner_smul_left, add_assoc]

/-- `y`-momentum (`l = 2`) interface correction (`eq:Icorr_NS`, row 3). -/
theorem nsInterfaceCorrection_two (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsInterfaceCorrection γ Pr μ QMinus QPlus gradPhi n 2 =
      let Qavg := stateAvg QMinus QPlus
      (1 / 2 : ℝ) *
        ⟪stateJump QMinus QPlus 0 • nsDirectionVector γ Pr (μ Qavg) Qavg 2 0 n +
          stateJump QMinus QPlus 1 • nsDirectionVector γ Pr (μ Qavg) Qavg 2 1 n +
          stateJump QMinus QPlus 2 • nsDirectionVector γ Pr (μ Qavg) Qavg 2 2 n, gradPhi⟫_ℝ := by
  rw [nsInterfaceCorrection_def, Fin.sum_univ_four]
  simp [nsDirectionVector_two_three, inner_add_left, real_inner_smul_left, add_assoc]

/-- Total energy (`l = 3`) interface correction (`eq:Icorr_NS`, row 4). -/
theorem nsInterfaceCorrection_three (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsInterfaceCorrection γ Pr μ QMinus QPlus gradPhi n 3 =
      let Qavg := stateAvg QMinus QPlus
      (1 / 2 : ℝ) *
        ⟪stateJump QMinus QPlus 0 • nsDirectionVector γ Pr (μ Qavg) Qavg 3 0 n +
          stateJump QMinus QPlus 1 • nsDirectionVector γ Pr (μ Qavg) Qavg 3 1 n +
          stateJump QMinus QPlus 2 • nsDirectionVector γ Pr (μ Qavg) Qavg 3 2 n +
          stateJump QMinus QPlus 3 • nsDirectionVector γ Pr (μ Qavg) Qavg 3 3 n, gradPhi⟫_ℝ := by
  rw [nsInterfaceCorrection_def, Fin.sum_univ_four]
  simp only [inner_add_left, real_inner_smul_left]

/-- Consistency of `nsInterfaceCorrection`: vanishes whenever `Q^- = Q^+`. -/
@[simp]
theorem nsInterfaceCorrection_self (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (Q : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsInterfaceCorrection γ Pr μ Q Q gradPhi n l = 0 := by
  simp [nsInterfaceCorrection_def]

/-- Symmetry of `nsInterfaceCorrection` under swapping `(Q^-, Q^+)` and reversing `n ↦ -n`:
both `⟦Q_h^(m)⟧` and `ξ^(lm)` negate, so their product is invariant. -/
theorem nsInterfaceCorrection_swap_neg (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsInterfaceCorrection γ Pr μ QPlus QMinus gradPhi (-n) l =
      nsInterfaceCorrection γ Pr μ QMinus QPlus gradPhi n l := by
  rw [nsInterfaceCorrection_def, nsInterfaceCorrection_def, stateAvg_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hneg : nsDirectionVector γ Pr (μ (stateAvg QMinus QPlus)) (stateAvg QMinus QPlus) l m (-n) =
      -nsDirectionVector γ Pr (μ (stateAvg QMinus QPlus)) (stateAvg QMinus QPlus) l m n := by
    ext i
    simp [nsDirectionVector_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hneg, inner_neg_left, stateJump_apply, stateJump_apply]
  ring

end NSViscousFluxAndInterfaceCorrection

/-! ### 3. Semi-Discrete Compressible Navier–Stokes DDG and DDGIC Modal Equations -/

section NSSchemeFormulation

/-- Preliminary semi-discrete modal DG ODE (`Eqn_weak_ns2d`, without interface correction) on
element `T` for modal derivatives `c' j l = dQ̂_{j}^{(l)}/dt` tested against `φ_j`. -/
def IsNSWeakModalOnElement (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (c' : Fin (polyBasisDim k) → Fin 4 → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (QExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : Prop :=
  ∀ (j : Fin (polyBasisDim k)) (l : Fin 4),
    c' j l =
      (∫ x in T.closedInterior,
        ((convFluxX γ (Q t x) l -
            viscousFluxX γ Pr (μ (Q t x)) (Q t x) (spatialFieldGrad (Q t) x) l) *
          scalarSpatialGrad (orthonormalPolyBasis T k j) x 0 +
         (convFluxY γ (Q t x) l -
            viscousFluxY γ Pr (μ (Q t x)) (Q t x) (spatialFieldGrad (Q t) x) l) *
          scalarSpatialGrad (orthonormalPolyBasis T k j) x 1)) -
      ∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
        (laxFriedrichsConvFlux γ (Q t x) (QExt t e x) (triangleEdgeNormal T e) l -
          nsViscousNumFlux γ Pr μ β₀ β₁ (hEdge e) (Q t x) (QExt t e x)
            (fun m ↦ scalarSpatialGrad (fun y ↦ Q t y m) x) (dQExt t e x)
            (fun m ↦ scalarSpatialHess (fun y ↦ Q t y m) x) (d2QExt t e x)
            (triangleEdgeNormal T e) l) *
        orthonormalPolyBasis T k j x)

/-- Elementwise spatial operator `L_K(Q_h)` giving the right-hand side of the semi-discrete
2D compressible Navier–Stokes DDGIC modal equation (`Eqn_DDGIC_ns2d`) on triangle `T`. -/
noncomputable def nsDDGICModalRHS (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (QExt : Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQExt : Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QExt : Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (j : Fin (polyBasisDim k)) (l : Fin 4) : ℝ :=
  (∫ x in T.closedInterior,
    ((convFluxX γ (Q x) l - viscousFluxX γ Pr (μ (Q x)) (Q x) (spatialFieldGrad Q x) l) *
      scalarSpatialGrad (orthonormalPolyBasis T k j) x 0 +
     (convFluxY γ (Q x) l - viscousFluxY γ Pr (μ (Q x)) (Q x) (spatialFieldGrad Q x) l) *
      scalarSpatialGrad (orthonormalPolyBasis T k j) x 1)) -
  (∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
    (laxFriedrichsConvFlux γ (Q x) (QExt e x) (triangleEdgeNormal T e) l -
      nsViscousNumFlux γ Pr μ β₀ β₁ (hEdge e) (Q x) (QExt e x)
        (fun m ↦ scalarSpatialGrad (fun y ↦ Q y m) x) (dQExt e x)
        (fun m ↦ scalarSpatialHess (fun y ↦ Q y m) x) (d2QExt e x)
        (triangleEdgeNormal T e) l) *
    orthonormalPolyBasis T k j x)) -
  ∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
    nsInterfaceCorrection γ Pr μ (Q x) (QExt e x)
      (scalarSpatialGrad (orthonormalPolyBasis T k j) x) (triangleEdgeNormal T e) l)

theorem nsDDGICModalRHS_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (QExt : Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQExt : Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QExt : Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (j : Fin (polyBasisDim k)) (l : Fin 4) :
    nsDDGICModalRHS T k γ Pr μ β₀ β₁ hEdge Q QExt dQExt d2QExt j l =
      (∫ x in T.closedInterior,
        ((convFluxX γ (Q x) l - viscousFluxX γ Pr (μ (Q x)) (Q x) (spatialFieldGrad Q x) l) *
          scalarSpatialGrad (orthonormalPolyBasis T k j) x 0 +
         (convFluxY γ (Q x) l - viscousFluxY γ Pr (μ (Q x)) (Q x) (spatialFieldGrad Q x) l) *
          scalarSpatialGrad (orthonormalPolyBasis T k j) x 1)) -
      (∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
        (laxFriedrichsConvFlux γ (Q x) (QExt e x) (triangleEdgeNormal T e) l -
          nsViscousNumFlux γ Pr μ β₀ β₁ (hEdge e) (Q x) (QExt e x)
            (fun m ↦ scalarSpatialGrad (fun y ↦ Q y m) x) (dQExt e x)
            (fun m ↦ scalarSpatialHess (fun y ↦ Q y m) x) (d2QExt e x)
            (triangleEdgeNormal T e) l) *
        orthonormalPolyBasis T k j x)) -
      ∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
        nsInterfaceCorrection γ Pr μ (Q x) (QExt e x)
          (scalarSpatialGrad (orthonormalPolyBasis T k j) x) (triangleEdgeNormal T e) l) :=
  rfl

/-- Complete semi-discrete Navier–Stokes DDGIC modal ODE (`Eqn_DDGIC_ns2d`) on element `T`
incorporating the local Lax–Friedrichs convective flux (`eq:LaxFriedrichs`), the new viscous
numerical flux (`eq:Fvhat_NS`), and the interface correction (`eq:Icorr_NS`). -/
def IsNSDDGICModalOnElement (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (c' : Fin (polyBasisDim k) → Fin 4 → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (QExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : Prop :=
  ∀ (j : Fin (polyBasisDim k)) (l : Fin 4),
    c' j l = nsDDGICModalRHS T k γ Pr μ β₀ β₁ hEdge (Q t) (QExt t) (dQExt t) (d2QExt t) j l

/-- Characterization of `IsNSDDGICModalOnElement` via `nsDDGICModalRHS`. -/
theorem isNSDDGICModalOnElement_iff_eq_rhs
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (c' : Fin (polyBasisDim k) → Fin 4 → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (QExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) :
    IsNSDDGICModalOnElement T k γ Pr μ β₀ β₁ hEdge c' Q QExt dQExt d2QExt t ↔
      ∀ (j : Fin (polyBasisDim k)) (l : Fin 4),
        c' j l =
          nsDDGICModalRHS T k γ Pr μ β₀ β₁ hEdge (Q t) (QExt t) (dQExt t) (d2QExt t) j l :=
  Iff.rfl

/-- Along continuous traces `QExt t e x = Q t x`, the interface correction vanishes identically so
`IsNSDDGICModalOnElement` coincides with `IsNSWeakModalOnElement`. -/
theorem isNSDDGICModalOnElement_iff_weak_of_eq_trace
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (c' : Fin (polyBasisDim k) → Fin 4 → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (QExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) (htrace : ∀ (e : Fin 3) (x : EuclideanSpace ℝ (Fin 2)), QExt t e x = Q t x) :
    IsNSDDGICModalOnElement T k γ Pr μ β₀ β₁ hEdge c' Q QExt dQExt d2QExt t ↔
      IsNSWeakModalOnElement T k γ Pr μ β₀ β₁ hEdge c' Q QExt dQExt d2QExt t := by
  simp only [IsNSDDGICModalOnElement, nsDDGICModalRHS, IsNSWeakModalOnElement, htrace,
    nsInterfaceCorrection_self, triangleEdgeIntegral_def, intervalIntegral.integral_zero,
    mul_zero, Finset.sum_const_zero, sub_zero]

/-- Interior-edge conservation and interface-correction symmetry of the 2D compressible
Navier–Stokes DDGIC scheme across a shared edge between `T₁` (`e₁`) and `T₂` (`e₂`) with
`n₂ = -n₁`: for constant test mode `φ = 1` (`∇φ = 0`), the total boundary contributions from `T₁`
and `T₂` cancel identically (discrete local conservation), and for general test gradients
`(dv₁, dv₂)`, the two `1/2` interface corrections combine into the average-gradient pairing. -/
theorem nsDDGIC_interior_edge_conservation
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {e₁ e₂ : Fin 3}
    (hs : edgeStart T₁ e₁ = edgeEnd T₂ e₂) (he : edgeEnd T₁ e₁ = edgeStart T₂ e₂)
    (hn : triangleEdgeNormal T₂ e₂ = -triangleEdgeNormal T₁ e₁)
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQ₁ dQ₂ : EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2Q₁ d2Q₂ : EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (dv₁ dv₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (l : Fin 4)
    (hi₁ : Continuous (fun x ↦
      nsInterfaceCorrection γ Pr μ (Q₁ x) (Q₂ x) (dv₁ x) (triangleEdgeNormal T₁ e₁) l))
    (hi₂ : Continuous (fun x ↦
      nsInterfaceCorrection γ Pr μ (Q₂ x) (Q₁ x) (dv₂ x) (triangleEdgeNormal T₂ e₂) l)) :
    (triangleEdgeIntegral T₁ e₁ (fun x ↦
        laxFriedrichsConvFlux γ (Q₁ x) (Q₂ x) (triangleEdgeNormal T₁ e₁) l -
          nsViscousNumFlux γ Pr μ β₀ β₁ h_e (Q₁ x) (Q₂ x) (dQ₁ x) (dQ₂ x) (d2Q₁ x) (d2Q₂ x)
            (triangleEdgeNormal T₁ e₁) l) +
      triangleEdgeIntegral T₂ e₂ (fun x ↦
        laxFriedrichsConvFlux γ (Q₂ x) (Q₁ x) (triangleEdgeNormal T₂ e₂) l -
          nsViscousNumFlux γ Pr μ β₀ β₁ h_e (Q₂ x) (Q₁ x) (dQ₂ x) (dQ₁ x) (d2Q₂ x) (d2Q₁ x)
            (triangleEdgeNormal T₂ e₂) l) = 0) ∧
    (triangleEdgeIntegral T₁ e₁ (fun x ↦
        nsInterfaceCorrection γ Pr μ (Q₁ x) (Q₂ x) (dv₁ x) (triangleEdgeNormal T₁ e₁) l) +
      triangleEdgeIntegral T₂ e₂ (fun x ↦
        nsInterfaceCorrection γ Pr μ (Q₂ x) (Q₁ x) (dv₂ x) (triangleEdgeNormal T₂ e₂) l) =
      triangleEdgeIntegral T₁ e₁ (fun x ↦
        ∑ m : Fin 4, stateJump (Q₁ x) (Q₂ x) m *
          ⟪nsDirectionVector γ Pr (μ (stateAvg (Q₁ x) (Q₂ x))) (stateAvg (Q₁ x) (Q₂ x)) l m
              (triangleEdgeNormal T₁ e₁),
            (1 / 2 : ℝ) • (dv₁ x + dv₂ x)⟫_ℝ)) := by
  have hflux_neg : ∀ x,
      laxFriedrichsConvFlux γ (Q₂ x) (Q₁ x) (triangleEdgeNormal T₂ e₂) l -
        nsViscousNumFlux γ Pr μ β₀ β₁ h_e (Q₂ x) (Q₁ x) (dQ₂ x) (dQ₁ x) (d2Q₂ x) (d2Q₁ x)
          (triangleEdgeNormal T₂ e₂) l =
      (-1 : ℝ) * (laxFriedrichsConvFlux γ (Q₁ x) (Q₂ x) (triangleEdgeNormal T₁ e₁) l -
        nsViscousNumFlux γ Pr μ β₀ β₁ h_e (Q₁ x) (Q₂ x) (dQ₁ x) (dQ₂ x) (d2Q₁ x) (d2Q₂ x)
          (triangleEdgeNormal T₁ e₁) l) := fun x ↦ by
    have hLF : laxFriedrichsConvFlux γ (Q₂ x) (Q₁ x) (-triangleEdgeNormal T₁ e₁) l =
        -laxFriedrichsConvFlux γ (Q₁ x) (Q₂ x) (triangleEdgeNormal T₁ e₁) l := by
      have h0 := congrFun (laxFriedrichsConvFlux_normal_conservation γ (Q₁ x) (Q₂ x)
        (triangleEdgeNormal T₁ e₁)) l
      simp only [Pi.add_apply, Pi.zero_apply] at h0
      linarith
    rw [hn, hLF, nsViscousNumFlux_swap_neg]
    ring
  have hic_eq : ∀ x,
      nsInterfaceCorrection γ Pr μ (Q₂ x) (Q₁ x) (dv₂ x) (triangleEdgeNormal T₂ e₂) l =
        nsInterfaceCorrection γ Pr μ (Q₁ x) (Q₂ x) (dv₂ x) (triangleEdgeNormal T₁ e₁) l :=
    fun x ↦ by rw [hn, nsInterfaceCorrection_swap_neg]
  constructor
  · rw [← triangleEdgeIntegral_swap hs he, funext hflux_neg, triangleEdgeIntegral_smul]
    ring
  · have hi₂' : Continuous (fun x ↦
        nsInterfaceCorrection γ Pr μ (Q₁ x) (Q₂ x) (dv₂ x) (triangleEdgeNormal T₁ e₁) l) :=
      hi₂.congr hic_eq
    rw [← triangleEdgeIntegral_swap hs he, funext hic_eq, ← triangleEdgeIntegral_add T₁ e₁ hi₁ hi₂']
    refine congrArg (triangleEdgeIntegral T₁ e₁) (funext fun x ↦ ?_)
    simp only [nsInterfaceCorrection_def, real_inner_smul_right, inner_add_right]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

end NSSchemeFormulation

/-! ### 4. General `N`-Component Conservation Laws with Nonlinear Diffusion (Remark 4) -/

section GeneralNSystemFramework

/-- Adjoint direction vector `ξ^(ln)(Q) = A^(ln)(Q)^T n` for an `N`-component system with diffusion
matrix family `A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def systemDirectionVector {N : ℕ}
    (A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Fin N → ℝ) (l m : Fin N) (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((A Q l m)ᵀ *ᵥ n.ofLp)

@[simp, grind =]
theorem systemDirectionVector_apply {N : ℕ}
    (A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Fin N → ℝ) (l m : Fin N) (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    systemDirectionVector A Q l m n i = ((A Q l m)ᵀ *ᵥ n.ofLp) i := rfl

/-- General `N`-equation viscous numerical flux (Remark 4):
`(\widehat{F_v} · n)_l = ∑_{m=1}^N \widehat{∇Q_h^(m)} · ξ^(lm)({{Q_h}}, n)`. -/
noncomputable def systemViscousNumFlux {N : ℕ}
    (A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (β₀ β₁ h_e : ℝ) (QMinus QPlus : Fin N → ℝ)
    (dQMinus dQPlus : Fin N → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin N) : ℝ :=
  ∑ m : Fin N,
    ⟪nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n m,
      systemDirectionVector A (stateAvg QMinus QPlus) l m n⟫_ℝ

theorem systemViscousNumFlux_swap_neg {N : ℕ}
    (A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (β₀ β₁ h_e : ℝ) (QMinus QPlus : Fin N → ℝ)
    (dQMinus dQPlus : Fin N → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin N) :
    systemViscousNumFlux A β₀ β₁ h_e QPlus QMinus dQPlus dQMinus d2QPlus d2QMinus (-n) l =
      -systemViscousNumFlux A β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n l := by
  simp only [systemViscousNumFlux, stateAvg_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hneg : systemDirectionVector A (stateAvg QMinus QPlus) l m (-n) =
      -systemDirectionVector A (stateAvg QMinus QPlus) l m n := by
    ext i
    simp [systemDirectionVector_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [nsDDGGradFlux_swap_neg, hneg, inner_neg_right]

/-- General `N`-equation interface correction (repaired Remark 4 using scalar state jumps
`⟦Q_h^(m)⟧` rather than gradient jumps `⟦∇Q_h^(m)⟧`):
`(I_corr(Q_h, φ_j) · n)_l = (1 / 2) ∑_{m=1}^N ⟦Q_h^(m)⟧ (ξ^(lm)({{Q_h}}, n) · ∇φ_j)`. -/
noncomputable def systemInterfaceCorrection {N : ℕ}
    (A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (QMinus QPlus : Fin N → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin N,
    stateJump QMinus QPlus m *
      ⟪systemDirectionVector A (stateAvg QMinus QPlus) l m n, gradPhi⟫_ℝ

@[simp]
theorem systemInterfaceCorrection_self {N : ℕ}
    (A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Fin N → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin N) :
    systemInterfaceCorrection A Q Q gradPhi n l = 0 := by
  simp [systemInterfaceCorrection]

theorem systemInterfaceCorrection_swap_neg {N : ℕ}
    (A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (QMinus QPlus : Fin N → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin N) :
    systemInterfaceCorrection A QPlus QMinus gradPhi (-n) l =
      systemInterfaceCorrection A QMinus QPlus gradPhi n l := by
  simp only [systemInterfaceCorrection, stateAvg_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hneg : systemDirectionVector A (stateAvg QMinus QPlus) l m (-n) =
      -systemDirectionVector A (stateAvg QMinus QPlus) l m n := by
    ext i
    simp [systemDirectionVector_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hneg, inner_neg_left, stateJump_apply, stateJump_apply]
  ring

/-- The 4-component compressible Navier–Stokes viscous numerical flux `nsViscousNumFlux` is an
exact specialization of the general `N`-system `systemViscousNumFlux` for `N = 4`. -/
theorem nsViscousNumFlux_eq_systemViscousNumFlux (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (β₀ β₁ h_e : ℝ) (QMinus QPlus : Fin 4 → ℝ)
    (dQMinus dQPlus : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2QMinus d2QPlus : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsViscousNumFlux γ Pr μ β₀ β₁ h_e QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n l =
      systemViscousNumFlux (fun Q ↦ diffusionMatrix γ Pr (μ Q) Q) β₀ β₁ h_e
        QMinus QPlus dQMinus dQPlus d2QMinus d2QPlus n l :=
  rfl

/-- The 4-component compressible Navier–Stokes interface correction `nsInterfaceCorrection` is an
exact specialization of the general `N`-system `systemInterfaceCorrection` for `N = 4`. -/
theorem nsInterfaceCorrection_eq_systemInterfaceCorrection (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (QMinus QPlus : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2))
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsInterfaceCorrection γ Pr μ QMinus QPlus gradPhi n l =
      systemInterfaceCorrection (fun Q ↦ diffusionMatrix γ Pr (μ Q) Q) QMinus QPlus gradPhi n l :=
  rfl

end GeneralNSystemFramework

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Consistency of `nsViscousNumFlux` on `witnessState` with air constants and Sutherland
viscosity. -/
theorem witnessState_nsViscousNumFlux_consistent
    (dQ : Fin 4 → EuclideanSpace ℝ (Fin 2)) (d2Q : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsViscousNumFlux airGamma airPrandtl (sutherlandViscosityState 1 1 1 1) 4 0 1
        witnessState witnessState dQ dQ d2Q d2Q n l =
      n 0 * viscousFluxX airGamma airPrandtl
          (sutherlandViscosityState 1 1 1 1 witnessState) witnessState (fun m i ↦ dQ m i) l +
        n 1 * viscousFluxY airGamma airPrandtl
          (sutherlandViscosityState 1 1 1 1 witnessState) witnessState (fun m i ↦ dQ m i) l :=
  nsViscousNumFlux_consistent airGamma airPrandtl_pos.ne' (sutherlandViscosityState 1 1 1 1)
    4 0 1 witnessState_isAdmissible.density_ne_zero dQ d2Q n l

/-- Interior-edge symmetry of `nsInterfaceCorrection` across the shared diagonal of
`witnessUnitSquareTriangulation` for air with Sutherland viscosity. -/
theorem witnessUnitSquare_nsInterfaceCorrection_symm
    (Q₁ Q₂ : Fin 4 → ℝ) (gradPhi : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    nsInterfaceCorrection airGamma airPrandtl (sutherlandViscosityState 1 1 1 1)
        Q₂ Q₁ gradPhi (triangleEdgeNormal witnessTriUpper 2) l =
      nsInterfaceCorrection airGamma airPrandtl (sutherlandViscosityState 1 1 1 1)
        Q₁ Q₂ gradPhi (triangleEdgeNormal witnessTriLower 1) l := by
  rw [witnessUnitSquare_shared_diagonal.2.2, nsInterfaceCorrection_swap_neg]

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
