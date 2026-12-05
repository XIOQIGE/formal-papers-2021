module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_00152.SpatialDG

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete DG Operator, Semi-Discrete Energy Dissipation, and IEQ Formulation

This module formalizes the Riesz-represented discrete elliptic operator $L_h : V_h \to V_h$, the
semi-discrete DG scheme and its exact energy dissipation law, the invariant energy quadratization
(IEQ) auxiliary factor $H(w) = \Phi'(w)/\sqrt{\Phi(w)+C_0}$, the modified quadratic energy
$E(q_h, U) = \frac{1}{2}\|q_h\|^2 + \|U\|^2$, the linearized and nonlinear semi-discrete IEQ
systems with their exact energy dissipation laws, and a non-stationary intended-domain witness on
`dgSubmodule` in Lean under standard Lean axioms for Hailiang Liu and Peimeng Yin, *Energy
stable Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows*
(`arXiv:2101.00152v1`).

## Main declarations

* `Papers.arxiv_2101_00152.existsUnique_dgDiscreteOp`,
  `Papers.arxiv_2101_00152.dgDiscreteOp`,
  `Papers.arxiv_2101_00152.inner_dgDiscreteOp_comm`,
  `Papers.arxiv_2101_00152.dgBilinearForm_dgDiscreteOp_eq_inner`,
  `Papers.arxiv_2101_00152.meshDiscreteOp`:
  Riesz existence, uniqueness, and self-adjointness of the discrete operator $L_h$.
* `Papers.arxiv_2101_00152.semiDiscreteEnergy`,
  `Papers.arxiv_2101_00152.IsSemiDiscreteDGEqAt`,
  `Papers.arxiv_2101_00152.IsSemiDiscreteDGSol`,
  `Papers.arxiv_2101_00152.hasDerivAt_semiDiscreteEnergy_dgSubmodule`:
  semi-discrete free energy $\mathcal{E}(u_h, q_h)$ and exact semi-discrete dissipation law
  $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u_h, q_h) = -\|u_{ht}\|_{L^2}^2 \le 0$.
* `Papers.arxiv_2101_00152.ieqAuxFactor`, `Papers.arxiv_2101_00152.ieqInitAux`,
  `Papers.arxiv_2101_00152.modifiedEnergy`,
  `Papers.arxiv_2101_00152.modifiedEnergy_orthogonalProjectionOnto_le`,
  `Papers.arxiv_2101_00152.modifiedEnergy_eq_semiDiscreteEnergy_add`,
  `Papers.arxiv_2101_00152.lpSmulTop`,
  `Papers.arxiv_2101_00152.IsLinearizedSemiDiscreteEqAt`,
  `Papers.arxiv_2101_00152.IsLinearizedSemiDiscreteSol`,
  `Papers.arxiv_2101_00152.IsIEQSemiDiscreteSol`,
  `Papers.arxiv_2101_00152.hasDerivAt_modifiedEnergy_of_linearizedSemiDiscrete`,
  `Papers.arxiv_2101_00152.hasDerivAt_modifiedEnergy_of_ieqSemiDiscrete`,
  `Papers.arxiv_2101_00152.exists_nonstationary_ieqSemiDiscreteSol_dgSubmodule`:
  IEQ auxiliary factor, modified energy equivalence, bounded $L^\infty$ multiplication operator on
  $L^2$, semi-discrete IEQ and linearized semi-discrete dissipation laws, and a non-stationary
  exponential mode witness on `dgSubmodule`.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 2, equations `(2.2)` and `(2.4)`: `semiDiscreteEnergy`, `IsSemiDiscreteDGEqAt`,
  `IsSemiDiscreteDGSol`, `hasDerivAt_semiDiscreteEnergy_dgSubmodule`.
* Section 3, equations `(3.1)`--`(3.4)`: `ieqAuxFactor`, `ieqInitAux`, `modifiedEnergy`,
  `modifiedEnergy_eq_semiDiscreteEnergy_add`, `IsIEQSemiDiscreteSol`,
  `IsLinearizedSemiDiscreteSol`, `hasDerivAt_modifiedEnergy_of_linearizedSemiDiscrete`,
  `hasDerivAt_modifiedEnergy_of_ieqSemiDiscrete`, `dgDiscreteOp`,
  `existsUnique_dgDiscreteOp`, `inner_dgDiscreteOp_comm`.

## Formalization Notes

None for Sections 2--3 (`(2.2)`--`(3.4)`).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Discrete Operator $L_h : V_h \to V_h$ and Semi-Discrete DG Dissipation -/

section DiscreteOperatorAndSemiDiscreteDG

section SemiDiscreteDefs

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Vh : Submodule ℝ (Lp ℝ 2 μ)}

/-- Semi-discrete free energy $\mathcal{E}(u_h, q_h) = \frac{1}{2}\|q_h\|_{L^2}^2 +
\int_\Omega \Phi(u_h)\,\mathrm{d}\mu$. -/
def semiDiscreteEnergy (Phi : ℝ → ℝ) (u_h q_h : Vh) : ℝ :=
  (1 / 2 : ℝ) * ‖(q_h : Lp ℝ 2 μ)‖ ^ 2 + ∫ x, Phi ((u_h : Lp ℝ 2 μ) x) ∂μ

theorem semiDiscreteEnergy_def (Phi : ℝ → ℝ) (u_h q_h : Vh) :
    semiDiscreteEnergy Phi u_h q_h =
      (1 / 2 : ℝ) * ‖(q_h : Lp ℝ 2 μ)‖ ^ 2 + ∫ x, Phi ((u_h : Lp ℝ 2 μ) x) ∂μ :=
  rfl

/-- Pointwise-in-time semi-discrete DG equations at time `t` with time derivative `u_ht`:
$\langle u_{ht}, \phi \rangle = -G(q_h, \phi) - \int \Phi'(u_h)\,\phi\,\mathrm{d}\mu$ and
$\langle q_h, \psi \rangle = G(u_h, \psi)$ for all $\phi, \psi \in V_h$. -/
def IsSemiDiscreteDGEqAt (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (Phi : ℝ → ℝ) (u_h q_h : ℝ → Vh)
    (u_ht : Vh) (t : ℝ) : Prop :=
  HasDerivAt u_h u_ht t ∧
    (∀ φ : Vh, ⟪(u_ht : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
      -G (q_h t) φ - ∫ x, deriv Phi ((u_h t : Lp ℝ 2 μ) x) * (φ : Lp ℝ 2 μ) x ∂μ) ∧
    (∀ ψ : Vh, ⟪(q_h t : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (u_h t) ψ)

theorem isSemiDiscreteDGEqAt_def (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (Phi : ℝ → ℝ) (u_h q_h : ℝ → Vh)
    (u_ht : Vh) (t : ℝ) :
    IsSemiDiscreteDGEqAt G Phi u_h q_h u_ht t =
      (HasDerivAt u_h u_ht t ∧
        (∀ φ : Vh, ⟪(u_ht : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          -G (q_h t) φ - ∫ x, deriv Phi ((u_h t : Lp ℝ 2 μ) x) * (φ : Lp ℝ 2 μ) x ∂μ) ∧
        (∀ ψ : Vh, ⟪(q_h t : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (u_h t) ψ)) :=
  rfl

@[simp, grind =]
theorem isSemiDiscreteDGEqAt_iff {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {Phi : ℝ → ℝ} {u_h q_h : ℝ → Vh}
    {u_ht : Vh} {t : ℝ} :
    IsSemiDiscreteDGEqAt G Phi u_h q_h u_ht t ↔
      HasDerivAt u_h u_ht t ∧
        (∀ φ : Vh, ⟪(u_ht : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          -G (q_h t) φ - ∫ x, deriv Phi ((u_h t : Lp ℝ 2 μ) x) * (φ : Lp ℝ 2 μ) x ∂μ) ∧
        (∀ ψ : Vh, ⟪(q_h t : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (u_h t) ψ) :=
  Iff.rfl

/-- Global-in-time semi-discrete DG solution predicate. -/
def IsSemiDiscreteDGSol (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (Phi : ℝ → ℝ) (u_h q_h : ℝ → Vh) : Prop :=
  ∀ t : ℝ, ∃ u_ht : Vh, IsSemiDiscreteDGEqAt G Phi u_h q_h u_ht t

theorem isSemiDiscreteDGSol_def (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (Phi : ℝ → ℝ) (u_h q_h : ℝ → Vh) :
    IsSemiDiscreteDGSol G Phi u_h q_h =
      ∀ t : ℝ, ∃ u_ht : Vh, IsSemiDiscreteDGEqAt G Phi u_h q_h u_ht t :=
  rfl

@[simp, grind =]
theorem isSemiDiscreteDGSol_iff {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {Phi : ℝ → ℝ} {u_h q_h : ℝ → Vh} :
    IsSemiDiscreteDGSol G Phi u_h q_h ↔
      ∀ t : ℝ, ∃ u_ht : Vh, IsSemiDiscreteDGEqAt G Phi u_h q_h u_ht t :=
  Iff.rfl

end SemiDiscreteDefs

section DiscreteOp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]

/-- Existence and uniqueness of the discrete operator $L_h v \in V_h$ satisfying
$\langle L_h v, \phi \rangle = G(v, \phi)$ for all $\phi \in V_h$. -/
theorem existsUnique_dgDiscreteOp (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (v : Vh) :
    ∃! w : Vh, ∀ φ : Vh, ⟪(w : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ = G v φ := by
  have : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let ℓ : StrongDual ℝ Vh := (G v).toContinuousLinearMap
  let w : Vh := (InnerProductSpace.toDual ℝ Vh).symm ℓ
  refine ⟨w, fun φ ↦ ?_, fun w' hw' ↦ ?_⟩
  · change ⟪w, φ⟫_ℝ = G v φ
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  · apply ext_inner_right ℝ
    intro φ
    change ⟪(w' : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ = ⟪(w : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ
    rw [hw' φ]
    symm
    change ⟪w, φ⟫_ℝ = G v φ
    rw [InnerProductSpace.toDual_symm_apply]
    rfl

/-- Discrete operator $L_h : V_h \to V_h$ associated to a bilinear form $G : V_h \times V_h \to
\mathbb{R}$ via $\langle L_h v, \phi \rangle_{L^2} = G(v, \phi)$. -/
def dgDiscreteOp (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) : Vh →ₗ[ℝ] Vh :=
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  { toFun := fun v ↦ (InnerProductSpace.toDual ℝ Vh).symm (G v).toContinuousLinearMap
    map_add' := fun v₁ v₂ ↦ by
      apply (InnerProductSpace.toDual ℝ Vh).injective
      ext φ
      simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply,
        LinearMap.coe_toContinuousLinearMap']
    map_smul' := fun c v ↦ by
      apply (InnerProductSpace.toDual ℝ Vh).injective
      ext φ
      simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply,
        LinearMap.coe_toContinuousLinearMap', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        map_smul] }

@[simp, grind =]
theorem inner_dgDiscreteOp_left (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (v φ : Vh) :
    ⟪(dgDiscreteOp G v : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ = G v φ := by
  change ⟪dgDiscreteOp G v, φ⟫_ℝ = G v φ
  dsimp only [dgDiscreteOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem eq_dgDiscreteOp_iff (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) {v w : Vh} :
    w = dgDiscreteOp G v ↔ ∀ φ : Vh, ⟪(w : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ = G v φ := by
  constructor
  · rintro rfl φ
    exact inner_dgDiscreteOp_left G v φ
  · intro hw
    exact (existsUnique_dgDiscreteOp G v).unique hw (inner_dgDiscreteOp_left G v)

theorem inner_dgDiscreteOp_comm (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (hG_symm : ∀ w v : Vh, G w v = G v w) (w v : Vh) :
    ⟪(dgDiscreteOp G w : Lp ℝ 2 μ), (v : Lp ℝ 2 μ)⟫_ℝ =
      ⟪(w : Lp ℝ 2 μ), (dgDiscreteOp G v : Lp ℝ 2 μ)⟫_ℝ := by
  rw [inner_dgDiscreteOp_left, hG_symm w v, real_inner_comm, inner_dgDiscreteOp_left]

@[grind =]
theorem inner_dgDiscreteOp_right (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (hG_symm : ∀ w v : Vh, G w v = G v w) (w v : Vh) :
    ⟪(w : Lp ℝ 2 μ), (dgDiscreteOp G v : Lp ℝ 2 μ)⟫_ℝ = G w v := by
  rw [← inner_dgDiscreteOp_comm G hG_symm, inner_dgDiscreteOp_left]

theorem dgBilinearForm_dgDiscreteOp_eq_inner (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (hG_symm : ∀ w v : Vh, G w v = G v w) (w v : Vh) :
    G (dgDiscreteOp G w) v =
      ⟪(dgDiscreteOp G w : Lp ℝ 2 μ), (dgDiscreteOp G v : Lp ℝ 2 μ)⟫_ℝ := by
  rw [inner_dgDiscreteOp_right G hG_symm]

end DiscreteOp

section ConcreteDGScheme

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Discrete operator $L_h : V_h \to V_h$ for the concrete penalty-free DG bilinear form. -/
def meshDiscreteOp (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d]) :
    dgSubmodule hmesh k →ₗ[ℝ] dgSubmodule hmesh k :=
  dgDiscreteOp (dgBilinearForm hmesh k a θ bdryPartner)

@[simp, grind =]
theorem inner_meshDiscreteOp_left (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (v φ : dgSubmodule hmesh k) :
    ⟪(meshDiscreteOp hmesh k a θ bdryPartner v : Lp ℝ 2 (volume.restrict Ω)),
        (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ =
      dgBilinearForm hmesh k a θ bdryPartner v φ :=
  inner_dgDiscreteOp_left _ v φ

theorem inner_meshDiscreteOp_comm (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    (w v : dgSubmodule hmesh k) :
    ⟪(meshDiscreteOp hmesh k a θ bdryPartner w : Lp ℝ 2 (volume.restrict Ω)),
        (v : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ =
      ⟪(w : Lp ℝ 2 (volume.restrict Ω)),
        (meshDiscreteOp hmesh k a θ bdryPartner v : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ :=
  inner_dgDiscreteOp_comm _ (dgBilinearForm_symm hmesh k a θ bdryPartner) w v

private lemma setIntegral_dgSubmodule_compose_eq_sum
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (Phi : ℝ → ℝ) (hPhi : Continuous Phi) (v : dgSubmodule hmesh k) :
    ∫ x, Phi ((v : Lp ℝ 2 (volume.restrict Ω)) x) ∂(volume.restrict Ω) =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        Phi ((dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x) := by
  have hint : IntegrableOn (fun x ↦ Phi ((v : Lp ℝ 2 (volume.restrict Ω)) x)) Ω volume := by
    have hcell_int : ∀ T ∈ mesh,
        IntegrableOn (fun x ↦ Phi ((v : Lp ℝ 2 (volume.restrict Ω)) x))
          T.closedInterior volume := by
      intro T hT
      have hp_cont : Continuous (dgCellPoly hmesh hT v : Euc[d] → ℝ) :=
        (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (dgCellPoly hmesh hT v).2).1.continuous
      have hcomp_int : IntegrableOn
          (fun x ↦ Phi ((dgCellPoly hmesh hT v : Euc[d] → ℝ) x)) T.closedInterior volume :=
        (hPhi.comp hp_cont).continuousOn.integrableOn_compact
          (FiniteElement.isCompact_closedInterior T)
      exact hcomp_int.congr_fun_ae ((ae_eq_dgCellPoly hmesh hT v).symm.mono fun x hx ↦
        congrArg Phi hx)
    have hunion : IntegrableOn (fun x ↦ Phi ((v : Lp ℝ 2 (volume.restrict Ω)) x))
        (⋃ T ∈ mesh, T.closedInterior) volume :=
      (integrableOn_finset_iUnion.mpr hcell_int)
    rw [hmesh.iUnion_closedInterior] at hunion
    exact (integrableOn_congr_set_ae hmesh.ae_eq_closure).mpr hunion
  change ∫ x in Ω, Phi ((v : Lp ℝ 2 (volume.restrict Ω)) x) = _
  rw [hmesh.setIntegral_eq_sum_closedInterior hint, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  exact setIntegral_eq_dgCellPoly hmesh T.2 v (fun _ y ↦ Phi y)

private lemma hasDerivAt_integral_potential_dgSubmodule
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {Phi : ℝ → ℝ} (hPhi : ContDiff ℝ 1 Phi)
    {u_h : ℝ → dgSubmodule hmesh k} {u_ht : dgSubmodule hmesh k} {t : ℝ}
    (hu : HasDerivAt u_h u_ht t) :
    HasDerivAt
      (fun s ↦ ∫ x, Phi ((u_h s : Lp ℝ 2 (volume.restrict Ω)) x) ∂(volume.restrict Ω))
      (∫ x, deriv Phi ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
        (u_ht : Lp ℝ 2 (volume.restrict Ω)) x ∂(volume.restrict Ω)) t := by
  have heq_fun : (fun s ↦
      ∫ x, Phi ((u_h s : Lp ℝ 2 (volume.restrict Ω)) x) ∂(volume.restrict Ω)) =
      fun s ↦ ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        Phi ((dgCellPoly hmesh T.2 (u_h s) : Euc[d] → ℝ) x) :=
    funext fun s ↦ setIntegral_dgSubmodule_compose_eq_sum hmesh Phi hPhi.continuous (u_h s)
  rw [heq_fun]
  let b := Module.finBasis ℝ (dgSubmodule hmesh k)
  have hcell_deriv : ∀ T ∈ mesh.attach,
      HasDerivAt
        (fun s ↦ ∫ x in T.1.closedInterior, Phi ((dgCellPoly hmesh T.2 (u_h s) : Euc[d] → ℝ) x))
        (∫ x in T.1.closedInterior,
          deriv Phi ((dgCellPoly hmesh T.2 (u_h t) : Euc[d] → ℝ) x) *
            (dgCellPoly hmesh T.2 u_ht : Euc[d] → ℝ) x) t := by
    intro T _
    let F : dgSubmodule hmesh k → Euc[d] → ℝ := fun v x ↦
      Phi ((dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x)
    have hcell_contDiff : ContDiff ℝ 1
        (fun p : dgSubmodule hmesh k × Euc[d] ↦ (dgCellPoly hmesh T.2 p.1 : Euc[d] → ℝ) p.2) := by
      have hexpand : (fun p : dgSubmodule hmesh k × Euc[d] ↦
          (dgCellPoly hmesh T.2 p.1 : Euc[d] → ℝ) p.2) =
          fun p ↦ ∑ i, (b.equivFun p.1 i) *
            (dgCellPoly hmesh T.2 (b i) : Euc[d] → ℝ) p.2 := by
        ext p
        have hrepr : p.1 = ∑ i, (b.equivFun p.1 i) • b i := (b.sum_equivFun p.1).symm
        conv_lhs => rw [hrepr, map_sum]
        simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, SetLike.val_smul,
          Pi.smul_apply, smul_eq_mul]
      rw [hexpand]
      refine ContDiff.sum fun i _ ↦ ?_
      let L : (dgSubmodule hmesh k × Euc[d]) →L[ℝ] ℝ :=
        (LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp b.equivFun.toLinearMap)).comp
          (ContinuousLinearMap.fst ℝ (dgSubmodule hmesh k) Euc[d])
      have hc1 : ContDiff ℝ 1 (fun p : dgSubmodule hmesh k × Euc[d] ↦ b.equivFun p.1 i) :=
        L.contDiff
      have hc2 : ContDiff ℝ 1
          (fun p : dgSubmodule hmesh k × Euc[d] ↦
            (dgCellPoly hmesh T.2 (b i) : Euc[d] → ℝ) p.2) :=
        ((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
          (dgCellPoly hmesh T.2 (b i)).2).contDiff.of_le (m := 1) le_top).comp contDiff_snd
      exact hc1.mul hc2
    have hF_cd : ContDiffOn ℝ 1 F.uncurry (Set.univ ×ˢ T.1.closedInterior) :=
      (hPhi.comp hcell_contDiff).contDiffOn
    have hI := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := u_h t)
      Filter.univ_mem (FiniteElement.isCompact_closedInterior T.1)
      (FiniteElement.isCompact_closedInterior T.1).measure_lt_top.ne Subset.rfl hF_cd
    have hcomp : HasDerivAt (fun s ↦ ∫ x in T.1.closedInterior, F (u_h s) x)
        ((∫ x in T.1.closedInterior, fderiv ℝ (fun v ↦ F v x) (u_h t)) u_ht) t :=
      hI.comp_hasDerivAt t hu
    have hderiv_val : (∫ x in T.1.closedInterior, fderiv ℝ (fun v ↦ F v x) (u_h t)) u_ht =
        ∫ x in T.1.closedInterior,
          deriv Phi ((dgCellPoly hmesh T.2 (u_h t) : Euc[d] → ℝ) x) *
            (dgCellPoly hmesh T.2 u_ht : Euc[d] → ℝ) x := by
      have hint_fderiv : IntegrableOn (fun x ↦ fderiv ℝ (fun v ↦ F v x) (u_h t))
          T.1.closedInterior volume := by
        have hcon : ContinuousOn (fun x ↦ fderiv ℝ (fun v ↦ F v x) (u_h t)) T.1.closedInterior :=
          (hF_cd.fderiv_left isOpen_univ (n := 0)).continuousOn.comp
            (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨trivial, hx⟩
        exact hcon.integrableOn_compact (FiniteElement.isCompact_closedInterior T.1)
      rw [ContinuousLinearMap.integral_apply hint_fderiv u_ht]
      refine setIntegral_congr_fun (FiniteElement.isClosed_closedInterior T.1).measurableSet
        fun x _ ↦ ?_
      let Lx : dgSubmodule hmesh k →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x
            map_add' := fun v₁ v₂ ↦ by simp [map_add]
            map_smul' := fun c v ↦ by simp [map_smul] }
      have hLx : HasFDerivAt (fun v ↦ (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x) Lx (u_h t) :=
        Lx.hasFDerivAt
      have hPhi_d : HasDerivAt Phi (deriv Phi ((dgCellPoly hmesh T.2 (u_h t) : Euc[d] → ℝ) x))
          ((dgCellPoly hmesh T.2 (u_h t) : Euc[d] → ℝ) x) :=
        (hPhi.differentiable one_ne_zero _).hasDerivAt
      have hFx : HasFDerivAt (fun v ↦ F v x)
          (deriv Phi ((dgCellPoly hmesh T.2 (u_h t) : Euc[d] → ℝ) x) • Lx) (u_h t) :=
        hPhi_d.comp_hasFDerivAt (u_h t) hLx
      rw [hFx.fderiv]
      rfl
    rw [hderiv_val] at hcomp
    exact hcomp
  have hsum := HasDerivAt.sum fun T hT ↦ hcell_deriv T hT
  have hsum' : HasDerivAt
      (fun s ↦ ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        Phi ((dgCellPoly hmesh T.2 (u_h s) : Euc[d] → ℝ) x))
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        deriv Phi ((dgCellPoly hmesh T.2 (u_h t) : Euc[d] → ℝ) x) *
          (dgCellPoly hmesh T.2 u_ht : Euc[d] → ℝ) x) t := by
    convert hsum using 1
    ext s
    simp [Finset.sum_apply]
  have hrhs : (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        deriv Phi ((dgCellPoly hmesh T.2 (u_h t) : Euc[d] → ℝ) x) *
          (dgCellPoly hmesh T.2 u_ht : Euc[d] → ℝ) x) =
      ∫ x, deriv Phi ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
        (u_ht : Lp ℝ 2 (volume.restrict Ω)) x ∂(volume.restrict Ω) := by
    have hint_glob : IntegrableOn (fun x ↦
        deriv Phi ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
          (u_ht : Lp ℝ 2 (volume.restrict Ω)) x) Ω volume := by
      have hcell_int : ∀ T ∈ mesh, IntegrableOn (fun x ↦
          deriv Phi ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
            (u_ht : Lp ℝ 2 (volume.restrict Ω)) x) T.closedInterior volume := by
        intro T hT
        have hc1 : Continuous (fun x ↦
            deriv Phi ((dgCellPoly hmesh hT (u_h t) : Euc[d] → ℝ) x)) :=
          (hPhi.continuous_deriv le_rfl).comp
            (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (dgCellPoly hmesh hT (u_h t)).2).1.continuous
        have hc2 : Continuous (dgCellPoly hmesh hT u_ht : Euc[d] → ℝ) :=
          (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (dgCellPoly hmesh hT u_ht).2).1.continuous
        have hcomp : IntegrableOn (fun x ↦
            deriv Phi ((dgCellPoly hmesh hT (u_h t) : Euc[d] → ℝ) x) *
              (dgCellPoly hmesh hT u_ht : Euc[d] → ℝ) x) T.closedInterior volume :=
          (hc1.mul hc2).continuousOn.integrableOn_compact
            (FiniteElement.isCompact_closedInterior T)
        refine hcomp.congr_fun_ae ?_
        filter_upwards [ae_eq_dgCellPoly hmesh hT (u_h t),
          ae_eq_dgCellPoly hmesh hT u_ht] with x hx1 hx2
        rw [hx1, hx2]
      have hunion := integrableOn_finset_iUnion.mpr hcell_int
      rw [hmesh.iUnion_closedInterior] at hunion
      exact (integrableOn_congr_set_ae hmesh.ae_eq_closure).mpr hunion
    change _ = ∫ x in Ω, deriv Phi ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
      (u_ht : Lp ℝ 2 (volume.restrict Ω)) x
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_glob]
    conv_rhs =>
      rw [← Finset.sum_attach mesh fun T ↦ ∫ x in T.closedInterior,
        deriv Phi ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
          (u_ht : Lp ℝ 2 (volume.restrict Ω)) x]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_dgCellPoly hmesh T.2 (u_h t),
      ae_eq_dgCellPoly hmesh T.2 u_ht] with x hx1 hx2
    rw [hx1, hx2]
  rwa [hrhs] at hsum'

/-- **Semi-discrete energy dissipation law** on the concrete DG space `dgSubmodule hmesh k`:
along any semi-discrete DG solution $(u_h, q_h)$ with symmetric bilinear form $G$ and
$C^1$ potential $\Phi$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u_h(t), q_h(t)) = -\|u_{ht}(t)\|_{L^2(\Omega)}^2 \le 0$.
-/
theorem hasDerivAt_semiDiscreteEnergy_dgSubmodule
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (G : dgSubmodule hmesh k →ₗ[ℝ] dgSubmodule hmesh k →ₗ[ℝ] ℝ)
    (hG_symm : ∀ w v : dgSubmodule hmesh k, G w v = G v w)
    {Phi : ℝ → ℝ} (hPhi : ContDiff ℝ 1 Phi)
    {u_h q_h : ℝ → dgSubmodule hmesh k} (hsol : IsSemiDiscreteDGSol G Phi u_h q_h) (t : ℝ) :
    ∃ u_ht : dgSubmodule hmesh k,
      IsSemiDiscreteDGEqAt G Phi u_h q_h u_ht t ∧
      HasDerivAt (fun s ↦ semiDiscreteEnergy Phi (u_h s) (q_h s))
        (-‖(u_ht : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2) t ∧
      -‖(u_ht : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 ≤ 0 := by
  obtain ⟨u_ht, hu_deriv, h22a, h22b⟩ := hsol t
  refine ⟨u_ht, ⟨hu_deriv, h22a, h22b⟩, ?_, neg_nonpos.mpr (sq_nonneg _)⟩
  have hq_eq : ∀ s : ℝ, q_h s = dgDiscreteOp G (u_h s) := fun s ↦ by
    obtain ⟨_, _, _, hqs⟩ := hsol s
    exact (eq_dgDiscreteOp_iff G).mpr hqs
  let hL_cont : dgSubmodule hmesh k →L[ℝ] dgSubmodule hmesh k :=
    LinearMap.toContinuousLinearMap (dgDiscreteOp G)
  have hq_deriv : HasDerivAt q_h (dgDiscreteOp G u_ht) t := by
    have heq : q_h = fun s ↦ hL_cont (u_h s) := funext hq_eq
    rw [heq]
    exact hL_cont.hasFDerivAt.comp_hasDerivAt t hu_deriv
  have hq_norm_deriv : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖(q_h s : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2)
      ⟪(dgDiscreteOp G u_ht : Lp ℝ 2 (volume.restrict Ω)),
        (q_h t : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ t := by
    have hsq : (fun s ↦ (1 / 2 : ℝ) * ‖(q_h s : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2) =
        fun s ↦ (1 / 2 : ℝ) * ⟪q_h s, q_h s⟫_ℝ := by
      ext s; rw [real_inner_self_eq_norm_sq]; rfl
    rw [hsq]
    have hd := (HasDerivAt.inner ℝ hq_deriv hq_deriv).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    change (1 / 2 : ℝ) * (⟪q_h t, dgDiscreteOp G u_ht⟫_ℝ + ⟪dgDiscreteOp G u_ht, q_h t⟫_ℝ) =
      ⟪dgDiscreteOp G u_ht, q_h t⟫_ℝ
    rw [real_inner_comm (q_h t) (dgDiscreteOp G u_ht)]
    ring
  have hPhi_deriv := hasDerivAt_integral_potential_dgSubmodule hmesh hPhi hu_deriv
  have hsum := hq_norm_deriv.add hPhi_deriv
  have hcancel :
      ⟪(dgDiscreteOp G u_ht : Lp ℝ 2 (volume.restrict Ω)),
          (q_h t : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ +
        ∫ x, deriv Phi ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
          (u_ht : Lp ℝ 2 (volume.restrict Ω)) x ∂(volume.restrict Ω) =
      -‖(u_ht : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 := by
    rw [inner_dgDiscreteOp_left, hG_symm u_ht (q_h t)]
    have heq := h22a u_ht
    rw [real_inner_self_eq_norm_sq] at heq
    linarith
  rwa [hcancel] at hsum

end ConcreteDGScheme

end DiscreteOperatorAndSemiDiscreteDG

/-! ### 2. IEQ Auxiliary Variable, Linearized Semi-Discrete Scheme, and Energy Dissipation -/

section IEQSemiDiscrete

/-- IEQ auxiliary factor $H(w) = \frac{\Phi'(w)}{\sqrt{\Phi(w) + C_0}}$. -/
def ieqAuxFactor (Phi : ℝ → ℝ) (C₀ w : ℝ) : ℝ :=
  deriv Phi w / Real.sqrt (Phi w + C₀)

theorem ieqAuxFactor_def (Phi : ℝ → ℝ) (C₀ w : ℝ) :
    ieqAuxFactor Phi C₀ w = deriv Phi w / Real.sqrt (Phi w + C₀) :=
  rfl

/-- IEQ auxiliary initial function $U_0(x) = \sqrt{\Phi(u_0(x)) + C_0}$. -/
def ieqInitAux {α : Type*} (Phi : ℝ → ℝ) (C₀ : ℝ) (u₀ : α → ℝ) (x : α) : ℝ :=
  Real.sqrt (Phi (u₀ x) + C₀)

theorem ieqInitAux_def {α : Type*} (Phi : ℝ → ℝ) (C₀ : ℝ) (u₀ : α → ℝ) (x : α) :
    ieqInitAux Phi C₀ u₀ x = Real.sqrt (Phi (u₀ x) + C₀) :=
  rfl

theorem ieqAuxFactor_mul_sqrt {Phi : ℝ → ℝ} {C₀ w : ℝ} (hw : 0 < Phi w + C₀) :
    ieqAuxFactor Phi C₀ w * Real.sqrt (Phi w + C₀) = deriv Phi w := by
  rw [ieqAuxFactor_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hw).ne']

theorem hasDerivAt_sqrt_potential_add {Phi w : ℝ → ℝ} {w' t C₀ : ℝ}
    (hPhi : HasDerivAt Phi (deriv Phi (w t)) (w t)) (hw : HasDerivAt w w' t)
    (hpos : 0 < Phi (w t) + C₀) :
    HasDerivAt (fun s ↦ Real.sqrt (Phi (w s) + C₀))
      ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (w t) * w') t := by
  have hcomp : HasDerivAt (fun s ↦ Phi (w s) + C₀) (deriv Phi (w t) * w') t := by
    simpa only [Function.comp_def] using (hPhi.comp t hw).add_const C₀
  have hsq := hcomp.sqrt hpos.ne'
  convert hsq using 1
  rw [ieqAuxFactor_def]
  ring

section AbstractIEQ

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Modified quadratic energy $E(q_h, U) = \frac{1}{2}\|q_h\|_{L^2}^2 + \|U\|_{L^2}^2$. -/
def modifiedEnergy (q_h U : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ‖q_h‖ ^ 2 + ‖U‖ ^ 2

theorem modifiedEnergy_def (q_h U : Lp ℝ 2 μ) :
    modifiedEnergy q_h U = (1 / 2 : ℝ) * ‖q_h‖ ^ 2 + ‖U‖ ^ 2 :=
  rfl

theorem modifiedEnergy_nonneg (q_h U : Lp ℝ 2 μ) : 0 ≤ modifiedEnergy q_h U := by
  rw [modifiedEnergy_def]
  positivity

theorem modifiedEnergy_orthogonalProjectionOnto_le {Vh : Submodule ℝ (Lp ℝ 2 μ)}
    [Vh.HasOrthogonalProjection] (q_h U : Lp ℝ 2 μ) :
    modifiedEnergy q_h (Vh.orthogonalProjectionOnto U : Lp ℝ 2 μ) ≤ modifiedEnergy q_h U := by
  simp only [modifiedEnergy_def, add_le_add_iff_left]
  have hle : ‖(Vh.orthogonalProjectionOnto U : Lp ℝ 2 μ)‖ ≤ ‖U‖ := by
    simpa using Submodule.norm_starProjection_apply_le Vh U
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Exact equivalence between the modified quadratic energy and the shifted original semi-discrete
energy when $U = \sqrt{\Phi(u_h) + C_0}$ $\mu$-a.e. on a finite-measure space:
$E(q_h, U) = \mathcal{E}(u_h, q_h) + C_0 |\Omega|$. -/
theorem modifiedEnergy_eq_semiDiscreteEnergy_add [IsFiniteMeasure μ]
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} (Phi : ℝ → ℝ) (C₀ : ℝ) (u_h q_h : Vh) (U : Lp ℝ 2 μ)
    (hU : (U : α → ℝ) =ᵐ[μ] fun x ↦ Real.sqrt (Phi ((u_h : Lp ℝ 2 μ) x) + C₀))
    (hnn : ∀ x, 0 ≤ Phi ((u_h : Lp ℝ 2 μ) x) + C₀)
    (hint : Integrable (fun x ↦ Phi ((u_h : Lp ℝ 2 μ) x)) μ) :
    modifiedEnergy (q_h : Lp ℝ 2 μ) U =
      semiDiscreteEnergy Phi u_h q_h + C₀ * μ.real Set.univ := by
  rw [modifiedEnergy_def, semiDiscreteEnergy_def]
  simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hU_int : ∫ x, ‖(U : α → ℝ) x‖ ^ 2 ∂μ =
      ∫ x, Phi ((u_h : Lp ℝ 2 μ) x) ∂μ + C₀ * μ.real Set.univ := by
    have hae : (fun x ↦ ‖(U : α → ℝ) x‖ ^ 2) =ᵐ[μ]
        fun x ↦ Phi ((u_h : Lp ℝ 2 μ) x) + C₀ := by
      filter_upwards [hU] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hnn x)]
    rw [integral_congr_ae hae, integral_add hint (integrable_const C₀), integral_const,
      smul_eq_mul, mul_comm C₀]
  rw [hU_int]
  ring

lemma memLp_mul_top {h : α → ℝ} (hh : MemLp h (∞ : ℝ≥0∞) μ) (f : Lp ℝ 2 μ) :
    MemLp (fun x ↦ h x * (f : α → ℝ) x) 2 μ := by
  have hm : MemLp (fun x ↦ (f : α → ℝ) x * h x) 2 μ :=
    (Lp.memLp f).fun_mul hh
  simpa only [mul_comm] using hm

/-- Pointwise multiplication by an $L^\infty(\mu)$ scalar function as a bounded linear operator
on $L^2(\mu)$. -/
def lpSmulTop {h : α → ℝ} (hh : MemLp h (∞ : ℝ≥0∞) μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let lm : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f ↦ (memLp_mul_top hh f).toLp (fun x ↦ h x * (f : α → ℝ) x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_top hh (f + g)).coeFn_toLp,
          (memLp_mul_top hh f).coeFn_toLp,
          (memLp_mul_top hh g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mul_top hh f).toLp _) ((memLp_mul_top hh g).toLp _)]
          with x hfg hf hg hadd1 hadd2
        simp only [Pi.add_apply] at hfg hf hg hadd1 hadd2 ⊢
        rw [hfg, hadd1, hadd2, hf, hg, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_top hh (c • f)).coeFn_toLp,
          (memLp_mul_top hh f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul_top hh f).toLp _)]
          with x hcf hf hsm1 hsm2
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hcf hf hsm1 hsm2 ⊢
        rw [hcf, hsm1, hsm2, hf]
        ring }
  lm.mkContinuous (eLpNorm h (∞ : ℝ≥0∞) μ).toReal fun f ↦ by
    dsimp only [lm]
    change ‖(memLp_mul_top hh f).toLp (fun x ↦ h x * (f : α → ℝ) x)‖ ≤ _
    have htop_lt : eLpNorm h (∞ : ℝ≥0∞) μ < (∞ : ℝ≥0∞) := hh.eLpNorm_lt_top
    have hle := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm
      (p := (∞ : ℝ≥0∞)) (q := 2) (r := 2) (· * ·) 1
      (fun hf1 hg1 ↦ (hf1.aemeasurable.mul hg1.aemeasurable).aestronglyMeasurable)
      hh.aestronglyMeasurable (Lp.aestronglyMeasurable f) (by simp)
    have hle' : eLpNorm (fun x ↦ h x * f x) 2 μ ≤
        eLpNorm h (∞ : ℝ≥0∞) μ * eLpNorm (f : α → ℝ) 2 μ := by
      simpa using hle
    have htoReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top htop_lt.ne (Lp.eLpNorm_lt_top f).ne) hle'
    rw [ENNReal.toReal_mul] at htoReal
    rw [Lp.norm_def, eLpNorm_congr_ae (memLp_mul_top hh f).coeFn_toLp]
    simpa [Lp.norm_def] using htoReal

theorem coeFn_lpSmulTop_ae {h : α → ℝ} (hh : MemLp h (∞ : ℝ≥0∞) μ) (f : Lp ℝ 2 μ) :
    (lpSmulTop hh f : α → ℝ) =ᵐ[μ] fun x ↦ h x * f x := by
  simpa [lpSmulTop] using (memLp_mul_top hh f).coeFn_toLp

theorem inner_lpSmulTop_left {h : α → ℝ} (hh : MemLp h (∞ : ℝ≥0∞) μ) (f g : Lp ℝ 2 μ) :
    ⟪lpSmulTop hh f, g⟫_ℝ = ∫ x, h x * (f : α → ℝ) x * (g : α → ℝ) x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSmulTop_ae hh f] with x hx
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx]
  ring

theorem inner_lpSmulTop_comm {h : α → ℝ} (hh : MemLp h (∞ : ℝ≥0∞) μ) (f g : Lp ℝ 2 μ) :
    ⟪lpSmulTop hh f, g⟫_ℝ = ⟪f, lpSmulTop hh g⟫_ℝ := by
  rw [inner_lpSmulTop_left, real_inner_comm, inner_lpSmulTop_left]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

/-- Pointwise-in-time linearized semi-discrete IEQ equations at time `t` with derivatives
`u_ht` and `U_t`:
1. $\langle u_{ht}, \phi \rangle = -G(\phi, q_h) - \int H(u_h^*) U \phi\,\mathrm{d}\mu$,
2. $\langle q_h, \psi \rangle = G(u_h, \psi)$,
3. $U_t = \frac{1}{2} H(u_h^*) u_{ht}$ $\mu$-a.e. -/
def IsLinearizedSemiDiscreteEqAt {Vh : Submodule ℝ (Lp ℝ 2 μ)} (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (Phi : ℝ → ℝ) (C₀ : ℝ) (u_star : ℝ → α → ℝ) (u_h q_h : ℝ → Vh) (U : ℝ → Lp ℝ 2 μ)
    (u_ht : Vh) (U_t : Lp ℝ 2 μ) (t : ℝ) : Prop :=
  HasDerivAt u_h u_ht t ∧
    HasDerivAt U U_t t ∧
    (∀ φ : Vh, ⟪(u_ht : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
      -G φ (q_h t) -
        ∫ x, ieqAuxFactor Phi C₀ (u_star t x) * (U t : α → ℝ) x * (φ : Lp ℝ 2 μ) x ∂μ) ∧
    (∀ ψ : Vh, ⟪(q_h t : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (u_h t) ψ) ∧
    ((U_t : α → ℝ) =ᵐ[μ] fun x ↦ (1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u_star t x) *
      (u_ht : Lp ℝ 2 μ) x)

theorem isLinearizedSemiDiscreteEqAt_def {Vh : Submodule ℝ (Lp ℝ 2 μ)}
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (Phi : ℝ → ℝ) (C₀ : ℝ) (u_star : ℝ → α → ℝ)
    (u_h q_h : ℝ → Vh) (U : ℝ → Lp ℝ 2 μ) (u_ht : Vh) (U_t : Lp ℝ 2 μ) (t : ℝ) :
    IsLinearizedSemiDiscreteEqAt G Phi C₀ u_star u_h q_h U u_ht U_t t =
      (HasDerivAt u_h u_ht t ∧
        HasDerivAt U U_t t ∧
        (∀ φ : Vh, ⟪(u_ht : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          -G φ (q_h t) -
            ∫ x, ieqAuxFactor Phi C₀ (u_star t x) * (U t : α → ℝ) x *
              (φ : Lp ℝ 2 μ) x ∂μ) ∧
        (∀ ψ : Vh, ⟪(q_h t : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (u_h t) ψ) ∧
        ((U_t : α → ℝ) =ᵐ[μ] fun x ↦ (1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u_star t x) *
          (u_ht : Lp ℝ 2 μ) x)) :=
  rfl

@[simp, grind =]
theorem isLinearizedSemiDiscreteEqAt_iff {Vh : Submodule ℝ (Lp ℝ 2 μ)}
    {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {Phi : ℝ → ℝ} {C₀ : ℝ} {u_star : ℝ → α → ℝ}
    {u_h q_h : ℝ → Vh} {U : ℝ → Lp ℝ 2 μ} {u_ht : Vh} {U_t : Lp ℝ 2 μ} {t : ℝ} :
    IsLinearizedSemiDiscreteEqAt G Phi C₀ u_star u_h q_h U u_ht U_t t ↔
      HasDerivAt u_h u_ht t ∧
        HasDerivAt U U_t t ∧
        (∀ φ : Vh, ⟪(u_ht : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          -G φ (q_h t) -
            ∫ x, ieqAuxFactor Phi C₀ (u_star t x) * (U t : α → ℝ) x *
              (φ : Lp ℝ 2 μ) x ∂μ) ∧
        (∀ ψ : Vh, ⟪(q_h t : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (u_h t) ψ) ∧
        ((U_t : α → ℝ) =ᵐ[μ] fun x ↦ (1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u_star t x) *
          (u_ht : Lp ℝ 2 μ) x) :=
  Iff.rfl

/-- Global-in-time linearized semi-discrete IEQ solution predicate. -/
def IsLinearizedSemiDiscreteSol {Vh : Submodule ℝ (Lp ℝ 2 μ)} (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (Phi : ℝ → ℝ) (C₀ : ℝ) (u_star : ℝ → α → ℝ) (u_h q_h : ℝ → Vh) (U : ℝ → Lp ℝ 2 μ) :
    Prop :=
  ∀ t : ℝ, ∃ (u_ht : Vh) (U_t : Lp ℝ 2 μ),
    IsLinearizedSemiDiscreteEqAt G Phi C₀ u_star u_h q_h U u_ht U_t t

theorem isLinearizedSemiDiscreteSol_def {Vh : Submodule ℝ (Lp ℝ 2 μ)}
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (Phi : ℝ → ℝ) (C₀ : ℝ) (u_star : ℝ → α → ℝ)
    (u_h q_h : ℝ → Vh) (U : ℝ → Lp ℝ 2 μ) :
    IsLinearizedSemiDiscreteSol G Phi C₀ u_star u_h q_h U =
      ∀ t : ℝ, ∃ (u_ht : Vh) (U_t : Lp ℝ 2 μ),
        IsLinearizedSemiDiscreteEqAt G Phi C₀ u_star u_h q_h U u_ht U_t t :=
  rfl

@[simp, grind =]
theorem isLinearizedSemiDiscreteSol_iff {Vh : Submodule ℝ (Lp ℝ 2 μ)}
    {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {Phi : ℝ → ℝ} {C₀ : ℝ} {u_star : ℝ → α → ℝ}
    {u_h q_h : ℝ → Vh} {U : ℝ → Lp ℝ 2 μ} :
    IsLinearizedSemiDiscreteSol G Phi C₀ u_star u_h q_h U ↔
      ∀ t : ℝ, ∃ (u_ht : Vh) (U_t : Lp ℝ 2 μ),
        IsLinearizedSemiDiscreteEqAt G Phi C₀ u_star u_h q_h U u_ht U_t t :=
  Iff.rfl

/-- Global-in-time semi-discrete IEQ solution predicate (the nonlinear IEQ system obtained when
$u_h^* = u_h$). -/
def IsIEQSemiDiscreteSol {Vh : Submodule ℝ (Lp ℝ 2 μ)} (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (Phi : ℝ → ℝ) (C₀ : ℝ) (u_h q_h : ℝ → Vh) (U : ℝ → Lp ℝ 2 μ) : Prop :=
  IsLinearizedSemiDiscreteSol G Phi C₀ (fun t ↦ (u_h t : Lp ℝ 2 μ)) u_h q_h U

theorem isIEQSemiDiscreteSol_def {Vh : Submodule ℝ (Lp ℝ 2 μ)} (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (Phi : ℝ → ℝ) (C₀ : ℝ) (u_h q_h : ℝ → Vh) (U : ℝ → Lp ℝ 2 μ) :
    IsIEQSemiDiscreteSol G Phi C₀ u_h q_h U =
      IsLinearizedSemiDiscreteSol G Phi C₀ (fun t ↦ (u_h t : Lp ℝ 2 μ)) u_h q_h U :=
  rfl

@[simp, grind =]
theorem isIEQSemiDiscreteSol_iff {Vh : Submodule ℝ (Lp ℝ 2 μ)}
    {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {Phi : ℝ → ℝ} {C₀ : ℝ}
    {u_h q_h : ℝ → Vh} {U : ℝ → Lp ℝ 2 μ} :
    IsIEQSemiDiscreteSol G Phi C₀ u_h q_h U ↔
      IsLinearizedSemiDiscreteSol G Phi C₀ (fun t ↦ (u_h t : Lp ℝ 2 μ)) u_h q_h U :=
  Iff.rfl

/-- **Modified energy dissipation law for the linearized semi-discrete IEQ scheme**:
along any solution $(u_h, q_h, U)$ of the linearized semi-discrete system,
$\frac{\mathrm{d}}{\mathrm{d}t}E(q_h(t), U(t)) = -\|u_{ht}(t)\|_{L^2}^2 \le 0$. -/
theorem hasDerivAt_modifiedEnergy_of_linearizedSemiDiscrete
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    {Phi : ℝ → ℝ} {C₀ : ℝ} {u_star : ℝ → α → ℝ}
    {u_h q_h : ℝ → Vh} {U : ℝ → Lp ℝ 2 μ}
    (hsol : IsLinearizedSemiDiscreteSol G Phi C₀ u_star u_h q_h U) (t : ℝ) :
    ∃ (u_ht : Vh) (U_t : Lp ℝ 2 μ),
      IsLinearizedSemiDiscreteEqAt G Phi C₀ u_star u_h q_h U u_ht U_t t ∧
      HasDerivAt (fun s ↦ modifiedEnergy (q_h s : Lp ℝ 2 μ) (U s))
        (-‖(u_ht : Lp ℝ 2 μ)‖ ^ 2) t ∧
      -‖(u_ht : Lp ℝ 2 μ)‖ ^ 2 ≤ 0 := by
  obtain ⟨u_ht, U_t, hu_deriv, hU_deriv, h33a, h33b, h33c⟩ := hsol t
  refine ⟨u_ht, U_t, ⟨hu_deriv, hU_deriv, h33a, h33b, h33c⟩, ?_, neg_nonpos.mpr (sq_nonneg _)⟩
  have hq_eq : ∀ s : ℝ, q_h s = dgDiscreteOp G (u_h s) := fun s ↦ by
    obtain ⟨_, _, _, _, _, hqs, _⟩ := hsol s
    exact (eq_dgDiscreteOp_iff G).mpr hqs
  let hL_cont : Vh →L[ℝ] Vh := LinearMap.toContinuousLinearMap (dgDiscreteOp G)
  have hq_deriv : HasDerivAt q_h (dgDiscreteOp G u_ht) t := by
    have heq : q_h = fun s ↦ hL_cont (u_h s) := funext hq_eq
    rw [heq]
    exact hL_cont.hasFDerivAt.comp_hasDerivAt t hu_deriv
  have hq_norm_deriv : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖(q_h s : Lp ℝ 2 μ)‖ ^ 2)
      ⟪(dgDiscreteOp G u_ht : Lp ℝ 2 μ), (q_h t : Lp ℝ 2 μ)⟫_ℝ t := by
    have hsq : (fun s ↦ (1 / 2 : ℝ) * ‖(q_h s : Lp ℝ 2 μ)‖ ^ 2) =
        fun s ↦ (1 / 2 : ℝ) * ⟪q_h s, q_h s⟫_ℝ := by
      ext s; rw [real_inner_self_eq_norm_sq]; rfl
    rw [hsq]
    have hd := (HasDerivAt.inner ℝ hq_deriv hq_deriv).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    change (1 / 2 : ℝ) * (⟪q_h t, dgDiscreteOp G u_ht⟫_ℝ + ⟪dgDiscreteOp G u_ht, q_h t⟫_ℝ) =
      ⟪dgDiscreteOp G u_ht, q_h t⟫_ℝ
    rw [real_inner_comm (q_h t) (dgDiscreteOp G u_ht)]
    ring
  have hU_norm_deriv : HasDerivAt (fun s ↦ ‖U s‖ ^ 2) (2 * ⟪U t, U_t⟫_ℝ) t := by
    have hsq : (fun s ↦ ‖U s‖ ^ 2) = fun s ↦ ⟪U s, U s⟫_ℝ := by
      ext s; rw [real_inner_self_eq_norm_sq]
    rw [hsq]
    have hd := HasDerivAt.inner ℝ hU_deriv hU_deriv
    refine hd.congr_deriv ?_
    rw [real_inner_comm U_t (U t)]
    ring
  have hU_inner : 2 * ⟪U t, U_t⟫_ℝ =
      ∫ x, ieqAuxFactor Phi C₀ (u_star t x) * (U t : α → ℝ) x * (u_ht : Lp ℝ 2 μ) x ∂μ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h33c] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx]
    ring
  have hsum := hq_norm_deriv.add hU_norm_deriv
  have hcancel :
      ⟪(dgDiscreteOp G u_ht : Lp ℝ 2 μ), (q_h t : Lp ℝ 2 μ)⟫_ℝ + 2 * ⟪U t, U_t⟫_ℝ =
        -‖(u_ht : Lp ℝ 2 μ)‖ ^ 2 := by
    rw [inner_dgDiscreteOp_left, hU_inner]
    have heq := h33a u_ht
    rw [real_inner_self_eq_norm_sq] at heq
    linarith
  rwa [hcancel] at hsum

/-- **Modified energy dissipation law for the semi-discrete IEQ scheme**:
along any solution $(u_h, q_h, U)$ of the semi-discrete IEQ system,
$\frac{\mathrm{d}}{\mathrm{d}t}E(q_h(t), U(t)) = -\|u_{ht}(t)\|_{L^2}^2 \le 0$. -/
theorem hasDerivAt_modifiedEnergy_of_ieqSemiDiscrete
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    {Phi : ℝ → ℝ} {C₀ : ℝ} {u_h q_h : ℝ → Vh} {U : ℝ → Lp ℝ 2 μ}
    (hsol : IsIEQSemiDiscreteSol G Phi C₀ u_h q_h U) (t : ℝ) :
    ∃ (u_ht : Vh) (U_t : Lp ℝ 2 μ),
      IsLinearizedSemiDiscreteEqAt G Phi C₀ (fun s ↦ (u_h s : Lp ℝ 2 μ)) u_h q_h U u_ht U_t t ∧
      HasDerivAt (fun s ↦ modifiedEnergy (q_h s : Lp ℝ 2 μ) (U s))
        (-‖(u_ht : Lp ℝ 2 μ)‖ ^ 2) t ∧
      -‖(u_ht : Lp ℝ 2 μ)‖ ^ 2 ≤ 0 :=
  hasDerivAt_modifiedEnergy_of_linearizedSemiDiscrete G hsol t

end AbstractIEQ

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness on `dgSubmodule` -/

section NonVacuityWitness

private lemma dgBilinearFormNeumann_neg_one_const {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c : ℝ) (v : dgSubmodule hmesh k) :
    dgBilinearFormNeumann hmesh k (-1) (dgConst hmesh k c) v =
      ⟪(dgConst hmesh k c : Lp ℝ 2 (volume.restrict Ω)),
        (v : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
  have hsmooth := dgBilinearFormNeumann_eq_setIntegral_of_smooth hmesh k (-1)
    (dgConst hmesh k c) v
    (fun p hp x _ ↦ by
      simp only [dgCellPoly_dgConst]
      exact ⟨trivial, trivial⟩)
    (fun p hp x _ ↦ by
      simp only [dgCellPoly_dgConst]
      change ⟪∇ (Function.const Euc[d] c) x,
        FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ = 0
      simp)
  rw [hsmooth]
  have hint_glob : IntegrableOn
      (fun x ↦ (v : Lp ℝ 2 (volume.restrict Ω)) x *
        (dgConst hmesh k c : Lp ℝ 2 (volume.restrict Ω)) x) Ω volume :=
    (Lp.memLp (v : Lp ℝ 2 (volume.restrict Ω))).integrable_mul
      (Lp.memLp (dgConst hmesh k c : Lp ℝ 2 (volume.restrict Ω)))
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  change _ = ∫ x in Ω, (v : Lp ℝ 2 (volume.restrict Ω)) x *
    (dgConst hmesh k c : Lp ℝ 2 (volume.restrict Ω)) x
  rw [hmesh.setIntegral_eq_sum_closedInterior hint_glob]
  conv_rhs =>
    rw [← Finset.sum_attach mesh fun T ↦ ∫ x in T.closedInterior,
      (v : Lp ℝ 2 (volume.restrict Ω)) x *
        (dgConst hmesh k c : Lp ℝ 2 (volume.restrict Ω)) x]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hlap : Δ (dgCellPoly hmesh T.2 (dgConst hmesh k c) : Euc[d] → ℝ) = 0 := by
    rw [dgCellPoly_dgConst]
    ext x
    simp [InnerProductSpace.laplacian_const]
  rw [hlap]
  simp only [Pi.zero_apply, dgCellPoly_dgConst, zero_add, neg_mul, one_mul, neg_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_dgCellPoly hmesh T.2 (dgConst hmesh k c),
    ae_eq_dgCellPoly hmesh T.2 v] with x hxc hxv
  rw [hxc, hxv, dgCellPoly_dgConst, mul_comm]

private lemma hasDerivAt_sqrt_exp_quad_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt ((1 / 2 : ℝ) * Real.exp (-4 * s) + 1) • v)
      ((-Real.exp (-4 * t) / Real.sqrt ((1 / 2 : ℝ) * Real.exp (-4 * t) + 1)) • v) t := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.exp (-4 * s) + 1
  have hg_pos : 0 < g t := by positivity
  have hg_d : HasDerivAt g (-2 * Real.exp (-4 * t)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ -4 * s) (-4) t := by
      simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
    convert ((HasDerivAt.exp hmul).const_mul (1 / 2 : ℝ)).add_const 1 using 1
    ring
  have hsq' : HasDerivAt (fun s ↦ Real.sqrt (g s)) (-Real.exp (-4 * t) / Real.sqrt (g t)) t := by
    convert hg_d.sqrt hg_pos.ne' using 1
    field_simp [(Real.sqrt_pos.mpr hg_pos).ne']
  exact hsq'.smul_const v

/-- **Non-vacuity witness on `dgSubmodule hmesh k`**: for every $(\sigma, Q)$-conforming simplicial
mesh and degree $k \ge 0$, with $a = -1$, $\Phi(w) = \frac{1}{2} w^2$, and $C_0 = 1$, the
non-stationary exponential spatial mode $u_h(t) = e^{-2 t} \mathbf{1}_\Omega$,
$q_h(t) = e^{-2 t} \mathbf{1}_\Omega$, and
$U(t) = \sqrt{\frac{1}{2} e^{-4 t} + 1}\,\mathbf{1}_\Omega$
is a genuine solution of both the semi-discrete DG scheme and the semi-discrete IEQ scheme on
`dgSubmodule hmesh k`, with strictly negative energy dissipation at every $t \in \mathbb{R}$. -/
theorem exists_nonstationary_ieqSemiDiscreteSol_dgSubmodule
    {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    let Phi : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let C₀ : ℝ := 1
    let G := dgBilinearFormNeumann hmesh k (-1)
    ∃ (u_h q_h : ℝ → dgSubmodule hmesh k) (U : ℝ → Lp ℝ 2 (volume.restrict Ω)),
      IsSemiDiscreteDGSol G Phi u_h q_h ∧
      IsIEQSemiDiscreteSol G Phi C₀ u_h q_h U ∧
      (∀ t : ℝ, u_h t ≠ 0 ∧
        deriv (fun s ↦ semiDiscreteEnergy Phi (u_h s) (q_h s)) t < 0) := by
  intro Phi C₀ G
  let oneDG : dgSubmodule hmesh k := dgConst hmesh k 1
  let oneL2 : Lp ℝ 2 (volume.restrict Ω) := (oneDG : Lp ℝ 2 (volume.restrict Ω))
  let u_h : ℝ → dgSubmodule hmesh k := fun t ↦ Real.exp (-2 * t) • oneDG
  let U : ℝ → Lp ℝ 2 (volume.restrict Ω) :=
    fun t ↦ Real.sqrt ((1 / 2 : ℝ) * Real.exp (-4 * t) + 1) • oneL2
  have hone_ne : oneDG ≠ 0 := dgConst_ne_zero hmesh k one_ne_zero
  have honeL2_ne : oneL2 ≠ 0 := fun h0 ↦ hone_ne (Subtype.ext h0)
  have hPhi_deriv : ∀ w : ℝ, deriv Phi w = w := fun w ↦ by
    have hsq : HasDerivAt Phi ((1 / 2 : ℝ) * (2 * w)) w := by
      simpa [Phi] using (hasDerivAt_pow 2 w).const_mul (1 / 2 : ℝ)
    exact (hsq.congr_deriv (by ring)).deriv
  have hPhi_cd : ContDiff ℝ 1 Phi := contDiff_const.mul (contDiff_id.pow 2)
  have hdgConst_smul : ∀ c : ℝ, c • oneDG = dgConst hmesh k c := fun c ↦
    (dgCellPolyEquiv hmesh k).injective (by ext T x; simp [oneDG, map_smul, dgCellPoly_dgConst])
  have hu_deriv : ∀ t : ℝ, HasDerivAt u_h ((-2 * Real.exp (-2 * t)) • oneDG) t := fun t ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    exact ((HasDerivAt.exp hmul).congr_deriv (by ring)).smul_const oneDG
  have h_ae_u : ∀ t : ℝ, ((u_h t : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω))
      =ᵐ[volume.restrict Ω] fun _ ↦ Real.exp (-2 * t) := fun t ↦ by
    dsimp only [u_h]; rw [hdgConst_smul]; exact ae_eq_dgConst hmesh k (Real.exp (-2 * t))
  have h_ae_U : ∀ t : ℝ, (U t : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦
      Real.sqrt ((1 / 2 : ℝ) * Real.exp (-4 * t) + 1) := fun t ↦ by
    filter_upwards [Lp.coeFn_smul (Real.sqrt ((1 / 2 : ℝ) * Real.exp (-4 * t) + 1)) oneL2,
      ae_eq_dgConst hmesh k 1] with x hx1 hx2
    simp only [Pi.smul_apply, smul_eq_mul] at hx1
    rw [hx1, hx2, mul_one]
  have h_semi : IsSemiDiscreteDGSol G Phi u_h u_h := fun t ↦ by
    refine ⟨(-2 * Real.exp (-2 * t)) • oneDG, hu_deriv t, fun φ ↦ ?_, fun ψ ↦ ?_⟩
    · have hG : G (u_h t) φ =
          ⟪(u_h t : Lp ℝ 2 (volume.restrict Ω)), (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
        dsimp only [u_h]; rw [hdgConst_smul]
        exact dgBilinearFormNeumann_neg_one_const hmesh k (Real.exp (-2 * t)) φ
      have hint : ∫ x, deriv Phi ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
            (φ : Lp ℝ 2 (volume.restrict Ω)) x ∂(volume.restrict Ω) =
          ⟪(u_h t : Lp ℝ 2 (volume.restrict Ω)), (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
        rw [L2.inner_def]
        exact integral_congr_ae (.of_forall fun _ ↦ by
          simp only [hPhi_deriv, RCLike.inner_apply, conj_trivial, mul_comm])
      rw [hG, hint]
      have hsm : ((-2 * Real.exp (-2 * t)) • oneDG : Lp ℝ 2 (volume.restrict Ω)) =
          (-2 : ℝ) • (u_h t : Lp ℝ 2 (volume.restrict Ω)) := by
        simp only [u_h, SetLike.val_smul, smul_smul]
      change ⟪((-2 * Real.exp (-2 * t)) • oneDG : Lp ℝ 2 (volume.restrict Ω)),
        (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ = _
      rw [hsm, real_inner_smul_left]; ring
    · dsimp only [u_h]; rw [hdgConst_smul, dgBilinearFormNeumann_neg_one_const]
  have h_ieq : IsIEQSemiDiscreteSol G Phi C₀ u_h u_h U := fun t ↦ by
    let u_ht : dgSubmodule hmesh k := (-2 * Real.exp (-2 * t)) • oneDG
    let U_t : Lp ℝ 2 (volume.restrict Ω) :=
      (-Real.exp (-4 * t) / Real.sqrt ((1 / 2 : ℝ) * Real.exp (-4 * t) + 1)) • oneL2
    refine ⟨u_ht, U_t, hu_deriv t, hasDerivAt_sqrt_exp_quad_aux oneL2 t, fun φ ↦ ?_, fun ψ ↦ ?_, ?_⟩
    · have hG : G φ (u_h t) =
          ⟪(u_h t : Lp ℝ 2 (volume.restrict Ω)), (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
        rw [dgBilinearFormNeumann_symm]; dsimp only [u_h]; rw [hdgConst_smul]
        exact dgBilinearFormNeumann_neg_one_const hmesh k (Real.exp (-2 * t)) φ
      have hH_ae : ∀ᵐ x ∂(volume.restrict Ω),
          ieqAuxFactor Phi C₀ ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
            (U t : Euc[d] → ℝ) x = (u_h t : Lp ℝ 2 (volume.restrict Ω)) x := by
        filter_upwards [h_ae_u t, h_ae_U t] with x hxu hxU
        rw [hxu, hxU, ieqAuxFactor_def, hPhi_deriv]
        have hsq_eq : Phi (Real.exp (-2 * t)) + C₀ = (1 / 2 : ℝ) * Real.exp (-4 * t) + 1 := by
          simp only [Phi, C₀]; rw [← Real.exp_nat_mul]; ring_nf
        rw [hsq_eq, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
      have hint : ∫ x, ieqAuxFactor Phi C₀ ((u_h t : Lp ℝ 2 (volume.restrict Ω)) x) *
            (U t : Euc[d] → ℝ) x * (φ : Lp ℝ 2 (volume.restrict Ω)) x ∂(volume.restrict Ω) =
          ⟪(u_h t : Lp ℝ 2 (volume.restrict Ω)), (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hH_ae] with x hx
        simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hG, hint]
      have hsm : (u_ht : Lp ℝ 2 (volume.restrict Ω)) =
          (-2 : ℝ) • (u_h t : Lp ℝ 2 (volume.restrict Ω)) := by
        simp only [u_ht, u_h, SetLike.val_smul, smul_smul]
      rw [hsm, real_inner_smul_left]; ring
    · dsimp only [u_h]; rw [hdgConst_smul, dgBilinearFormNeumann_neg_one_const]
    · filter_upwards [Lp.coeFn_smul
        (-Real.exp (-4 * t) / Real.sqrt ((1 / 2 : ℝ) * Real.exp (-4 * t) + 1)) oneL2,
        Lp.coeFn_smul (-2 * Real.exp (-2 * t)) oneL2,
        ae_eq_dgConst hmesh k 1, h_ae_u t] with x hx1 hx2 hx3 hxu
      simp only [U_t, u_ht, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
      change (U_t : Euc[d] → ℝ) x = _
      rw [hx1, show ((u_ht : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω)) x =
        ((-2 * Real.exp (-2 * t)) • oneL2) x from rfl, hx2, hx3, hxu, ieqAuxFactor_def, hPhi_deriv]
      have hsq_eq : Phi (Real.exp (-2 * t)) + C₀ = (1 / 2 : ℝ) * Real.exp (-4 * t) + 1 := by
        simp only [Phi, C₀]; rw [← Real.exp_nat_mul]; ring_nf
      rw [hsq_eq, mul_one]
      have hsqrt_ne : Real.sqrt ((1 / 2 : ℝ) * Real.exp (-4 * t) + 1) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp4 : Real.exp (-4 * t) = Real.exp (-2 * t) * Real.exp (-2 * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp4]; field_simp [hsqrt_ne]
  refine ⟨u_h, u_h, U, h_semi, h_ieq, fun t ↦ ⟨smul_ne_zero (Real.exp_pos _).ne' hone_ne, ?_⟩⟩
  obtain ⟨u_ht, hEq, hder, _⟩ :=
    hasDerivAt_semiDiscreteEnergy_dgSubmodule hmesh G
      (dgBilinearFormNeumann_symm hmesh k (-1)) hPhi_cd h_semi t
  rw [hder.deriv, hEq.1.unique (hu_deriv t)]
  have hnz : ((-2 * Real.exp (-2 * t)) • oneDG : Lp ℝ 2 (volume.restrict Ω)) ≠ 0 := by
    change (-2 * Real.exp (-2 * t)) • oneL2 ≠ 0
    exact smul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne') honeL2_ne
  exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hnz))

end NonVacuityWitness

end IEQSemiDiscrete

end Papers.arxiv_2101_00152

end
