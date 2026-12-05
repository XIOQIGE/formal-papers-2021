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

public import Papers.arxiv_2104_09767.BoundaryConditions
public import Papers.arxiv_2104_09767.Incompatibility

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Compiled-Source Statement Discrepancies, Counterexamples, and Repaired Identities

Machine-checked counterexamples on physically admissible two-dimensional compressible Navier–Stokes
states (`airGamma = 1.4`, `airPrandtl = 0.72`, `witnessState ∈ admissibleStateSet`) and sharp
repaired theorems corresponding to the five statement discrepancies documented in
`README.md#formalization-notes` for
Mustafa E. Danis and Jue Yan, *A new direct discontinuous Galerkin method with interface correction
for two-dimensional compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Discrepancy 1 (`sec:2.2`, lines 232–234 — `y`-convective flux `g_c(Q)`)**:
  `printedConvFluxY`, `rot90State`, `rot90Flux`, `convFluxY_rot90_eq`,
  `printedConvFluxY_ne_convFluxY`, `printedConvFluxY_not_rot90_invariant`.
- **Discrepancy 2 (Remark 3 & Appendix A, lines 378 & 953–996 vs line 264 — momentum
  antiderivatives under Sutherland viscosity)**:
  `errata_momentum_antiderivative_sutherland_vs_const`.
- **Discrepancy 3 (Remark 4, line 469 — gradient jump vs scalar state jump in general `N`-system
  interface correction)**:
  `printedRemark4VectorFactor`, `errata_remark4_gradJump_vs_stateJump`.
- **Discrepancy 4 (`BC:adiabatic_wall`, lines 548 & 555 — adiabatic wall ghost energy and kinetic
  gradient factor `1/2`)**:
  `printedAdiabaticWallGhostState`, `printedAdiabaticWallGhostGrad`,
  `printedAdiabaticWallGhostState_internalEnergy_ne`,
  `printedAdiabaticWallGhostGrad_heat_flux_ne_zero`.
- **Discrepancy 5 (`BC:symmetry_plane`, line 572 — symmetry-plane ghost gradient transformation)**:
  `componentwiseReflectedGrad`, `mirrorSymmetricField_fderiv_eq_symmetryPlaneGhostGrad`,
  `componentwiseReflectedGrad_ne_symmetryPlaneGhostGrad`.

## Source correspondence

- `README.md#formalization-notes` (Items 1–5) and
  `A_New_DDGIC_method_for_compressible_NS.tex`:
  - Lines 232–234 (``): `printedConvFluxY`, `convFluxY_rot90_eq`,
    `printedConvFluxY_ne_convFluxY`, `printedConvFluxY_not_rot90_invariant`.
  - Lines 264, 378, 953–996 (``, Remark 3, ``):
    `errata_momentum_antiderivative_sutherland_vs_const`.
  - Line 469 (Remark 4): `printedRemark4VectorFactor`, `errata_remark4_gradJump_vs_stateJump`.
  - Lines 548, 555 (``): `printedAdiabaticWallGhostState`,
    `printedAdiabaticWallGhostGrad`, `printedAdiabaticWallGhostState_internalEnergy_ne`,
    `printedAdiabaticWallGhostGrad_heat_flux_ne_zero`.
  - Line 572 (``): `componentwiseReflectedGrad`,
    `mirrorSymmetricField_fderiv_eq_symmetryPlaneGhostGrad`,
    `componentwiseReflectedGrad_ne_symmetryPlaneGhostGrad`.

## Formalization Notes

See `README.md#formalization-notes` for full prose descriptions and source line references.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open scoped InnerProductSpace Matrix Topology

/-! ### 1. Discrepancy 1: `y`-Direction Convective Flux `g_c(Q)` (`sec:2.2`, lines 232–234) -/

section ConvectiveFluxYDiscrepancy

/-- Verbatim displayed `y`-convective flux vector `g_c(Q) = (ρ u, ρ u v, ρ v² + p, u (E + p))^T`
from Section 2.2 (lines 232–234), where `u` appears in place of `v` in the first and fourth
entries. -/
noncomputable def printedConvFluxY (γ : ℝ) (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Q 1, Q 0 * velX Q * velY Q, Q 0 * velY Q ^ 2 + pressure γ Q,
    velX Q * (Q 3 + pressure γ Q)]

/-- `90°` spatial coordinate swap `(ρ, ρ u, ρ v, E) ↦ (ρ, ρ v, ρ u, E)` exchanging `x`- and
`y`-momenta. -/
def rot90State (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Q 0, Q 2, Q 1, Q 3]

/-- Corresponding `90°` flux-component swap `(F_0, F_1, F_2, F_3) ↦ (F_0, F_2, F_1, F_3)`. -/
def rot90Flux (F : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![F 0, F 2, F 1, F 3]

@[simp] private lemma rot90State_zero (Q : Fin 4 → ℝ) : rot90State Q 0 = Q 0 := rfl
@[simp] private lemma rot90State_one (Q : Fin 4 → ℝ) : rot90State Q 1 = Q 2 := rfl
@[simp] private lemma rot90State_two (Q : Fin 4 → ℝ) : rot90State Q 2 = Q 1 := rfl
@[simp] private lemma rot90State_three (Q : Fin 4 → ℝ) : rot90State Q 3 = Q 3 := rfl

@[simp] private lemma rot90Flux_zero (F : Fin 4 → ℝ) : rot90Flux F 0 = F 0 := rfl
@[simp] private lemma rot90Flux_one (F : Fin 4 → ℝ) : rot90Flux F 1 = F 2 := rfl
@[simp] private lemma rot90Flux_two (F : Fin 4 → ℝ) : rot90Flux F 2 = F 1 := rfl
@[simp] private lemma rot90Flux_three (F : Fin 4 → ℝ) : rot90Flux F 3 = F 3 := rfl

/-- Repaired rotational covariance: swapping `(x, u) ↔ (y, v)` maps `convFluxX` onto `convFluxY`. -/
theorem convFluxY_rot90_eq (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    convFluxY γ Q = rot90Flux (convFluxX γ (rot90State Q)) := by
  have hp : pressure γ (rot90State Q) = pressure γ Q := by
    rw [pressure_eq_totalEnergy_sub_kinetic γ hρ,
      pressure_eq_totalEnergy_sub_kinetic γ (show rot90State Q 0 ≠ 0 from hρ)]
    simp only [rot90State_zero, rot90State_three, velX_def, velY_def, rot90State_one,
      rot90State_two]
    ring
  ext m
  fin_cases m
  · simp
  · simp only [Fin.mk_one, convFluxY_one, rot90Flux_one, convFluxX_two, velX_def, velY_def,
      rot90State_zero, rot90State_one, rot90State_two]
  · simp [velX_def, velY_def, hp]
  · simp [velX_def, velY_def, hp]

/-- Counterexample on the physically admissible state `witnessState` (`ρ = 1, u = 2, v = -1,
e = 5`, `γ = airGamma = 1.4`): `printedConvFluxY` disagrees with `convFluxY` in both mass and
energy components (`2 ≠ -1` and `19 ≠ -9.5`). -/
theorem printedConvFluxY_ne_convFluxY :
    IsAdmissibleState witnessState ∧
      printedConvFluxY airGamma witnessState 0 ≠ convFluxY airGamma witnessState 0 ∧
      printedConvFluxY airGamma witnessState 3 ≠ convFluxY airGamma witnessState 3 := by
  refine ⟨witnessState_isAdmissible, ?_, ?_⟩
  · simp [printedConvFluxY, convFluxY_zero, witnessState_def]
    norm_num
  · rw [convFluxY_three, witnessState_pressure_air]
    change velX witnessState * (witnessState 3 + pressure airGamma witnessState) ≠
      velY witnessState * (witnessState 3 + 2)
    rw [witnessState_pressure_air]
    simp [velX_def, velY_def, witnessState_def]
    norm_num

/-- `printedConvFluxY` violates `(x, u) ↔ (y, v)` rotational invariance on `witnessState`. -/
theorem printedConvFluxY_not_rot90_invariant :
    printedConvFluxY airGamma witnessState ≠
      rot90Flux (convFluxX airGamma (rot90State witnessState)) := by
  intro heq
  rw [← convFluxY_rot90_eq airGamma witnessState_isAdmissible.density_ne_zero] at heq
  exact printedConvFluxY_ne_convFluxY.2.1 (congrFun heq 0)

end ConvectiveFluxYDiscrepancy

/-! ### 2. Discrepancy 2: Momentum Antiderivative Under Sutherland Viscosity (Remark 3 & App. A) -/

section MomentumAntiderivativeDiscrepancy

/-- Under the paper's standing Sutherland viscosity law (`sec:2.2`, line 264) on the open admissible
state set `admissibleStateSet`, neither `B^(2)` nor `B^(3)` exists (`∂A^(22)_{00}/∂E > 0 =
∂A^(24)_{00}/∂(ρ u)`), whereas under constant viscosity `μ(Q) = μ₀` both `momentumAntiderivX μ₀`
and `momentumAntiderivY μ₀` are compatible antiderivatives. -/
theorem errata_momentum_antiderivative_sutherland_vs_const {μ₀ : ℝ} :
    witnessState ∈ admissibleStateSet ∧
      (¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
          IsCompatibleAntiderivativeOn airGamma airPrandtl (sutherlandViscosityState 1 1 1 1) 1
            admissibleStateSet B) ∧
      (¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
          IsCompatibleAntiderivativeOn airGamma airPrandtl (sutherlandViscosityState 1 1 1 1) 2
            admissibleStateSet B) ∧
      IsCompatibleAntiderivativeOn airGamma airPrandtl (fun _ ↦ μ₀) 1 admissibleStateSet
        (momentumAntiderivX μ₀) ∧
      IsCompatibleAntiderivativeOn airGamma airPrandtl (fun _ ↦ μ₀) 2 admissibleStateSet
        (momentumAntiderivY μ₀) :=
  ⟨witnessState_isAdmissible,
   witnessState_sutherland_momentumX_incompatible,
   witnessState_sutherland_momentumY_incompatible,
   isCompatibleAntiderivativeOn_momentumX_const airGamma airPrandtl μ₀
     (fun _ hQ ↦ hQ.density_ne_zero),
   isCompatibleAntiderivativeOn_momentumY_const airGamma airPrandtl μ₀
     (fun _ hQ ↦ hQ.density_ne_zero)⟩

end MomentumAntiderivativeDiscrepancy

/-! ### 3. Discrepancy 3: Gradient Jump vs State Jump in Remark 4 (line 469) -/

section Remark4Discrepancy

/-- Vector-valued expression obtained by literally multiplying the gradient jump
`⟦∇Q_h^(n)⟧ ∈ ℝ²` by the scalar pairing `ξ^(ln)({{Q_h}}, n) · ∇φ_j ∈ ℝ` in Remark 4 (line 469). -/
noncomputable def printedRemark4VectorFactor {N : ℕ}
    (A : (Fin N → ℝ) → Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (QMinus QPlus : Fin N → ℝ)
    (dQMinus dQPlus : Fin N → EuclideanSpace ℝ (Fin 2))
    (gradPhi n : EuclideanSpace ℝ (Fin 2)) (l : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • ∑ m : Fin N,
    (⟪systemDirectionVector A (stateAvg QMinus QPlus) l m n, gradPhi⟫_ℝ) •
      (dQPlus m - dQMinus m)

/-- On piecewise-constant discontinuous admissible states across an interior edge (`Q^- =
witnessState`, `Q^+ = conservedOfPrimitives 2 4 (-1) 5`, `∇Q^- = ∇Q^+ = 0`), any formula weighted
by `⟦∇Q_h^(n)⟧` vanishes identically, whereas the 4-component Navier–Stokes interface correction
`nsInterfaceCorrection` (`eq:Icorr_NS`) and repaired `systemInterfaceCorrection` agree and are
strictly nonzero. -/
theorem errata_remark4_gradJump_vs_stateJump :
    let QMinus := witnessState
    let QPlus := conservedOfPrimitives 2 4 (-1) 5
    let dQZero : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gradPhi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let A := fun Q : Fin 4 → ℝ ↦ diffusionMatrix airGamma airPrandtl 1 Q
    IsAdmissibleState QMinus ∧ IsAdmissibleState QPlus ∧
      printedRemark4VectorFactor A QMinus QPlus dQZero dQZero gradPhi n 1 = 0 ∧
      nsInterfaceCorrection airGamma airPrandtl (fun _ ↦ 1) QMinus QPlus gradPhi n 1 =
        systemInterfaceCorrection A QMinus QPlus gradPhi n 1 ∧
      nsInterfaceCorrection airGamma airPrandtl (fun _ ↦ 1) QMinus QPlus gradPhi n 1 ≠ 0 := by
  intro QMinus QPlus dQZero n gradPhi A
  have hadmPlus : IsAdmissibleState QPlus :=
    isAdmissibleState_conservedOfPrimitives (by norm_num) (by norm_num)
  refine ⟨witnessState_isAdmissible, hadmPlus, ?_, rfl, ?_⟩
  · simp [printedRemark4VectorFactor, dQZero]
  · rw [nsInterfaceCorrection_def, Fin.sum_univ_four]
    have havg0 : stateAvg QMinus QPlus 0 = 3 / 2 := by
      simp [stateAvg_apply, QMinus, QPlus, witnessState_def]; norm_num
    have havg1 : stateAvg QMinus QPlus 1 = 5 := by
      simp [stateAvg_apply, QMinus, QPlus, witnessState_def]; norm_num
    have havg2 : stateAvg QMinus QPlus 2 = -3 / 2 := by
      simp [stateAvg_apply, QMinus, QPlus, witnessState_def]; norm_num
    have hj0 : stateJump QMinus QPlus 0 = 1 := by
      simp [stateJump_apply, QMinus, QPlus, witnessState_def]; norm_num
    have hj1 : stateJump QMinus QPlus 1 = 6 := by
      simp [stateJump_apply, QMinus, QPlus, witnessState_def]; norm_num
    have hj2 : stateJump QMinus QPlus 2 = -1 := by
      simp [stateJump_apply, QMinus, QPlus, witnessState_def]; norm_num
    rw [hj0, hj1, hj2]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      nsDirectionVector_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      diffusionMatrix_one_zero_00, diffusionMatrix_one_zero_10,
      diffusionMatrix_one_one_00, diffusionMatrix_one_one_10,
      diffusionMatrix_one_two_00, diffusionMatrix_one_two_10,
      diffusionMatrix_one_three, Matrix.zero_apply,
      velX_def, velY_def, havg0, havg1, havg2, n, gradPhi]
    norm_num

end Remark4Discrepancy

/-! ### 4. Discrepancy 4: Adiabatic Viscous Wall Ghost State & Gradient (`BC:adiabatic_wall`) -/

section AdiabaticWallDiscrepancy

/-- Verbatim displayed adiabatic-wall ghost state (`BC:adiabatic_wall`, lines 543–548) when `p_h^+`
is evaluated from the prose condition `p_h^+ = p_h^-`. -/
noncomputable def printedAdiabaticWallGhostState (γ : ℝ) (QMinus : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![QMinus 0, 0, 0,
    (2 * pressure γ QMinus - pressure γ QMinus) / (γ - 1) +
      (1 / 2 : ℝ) * QMinus 0 * (velX QMinus ^ 2 + velY QMinus ^ 2)]

/-- Verbatim displayed adiabatic-wall ghost gradient (`BC:adiabatic_wall`, lines 550–556), omitting
the `1/2` factor in front of `∂_{x_i}(ρ_h^- [(u_h^-)^2 + (v_h^-)^2])`. -/
noncomputable def printedAdiabaticWallGhostGrad (QMinus : Fin 4 → ℝ) (DQMinus : Fin 4 → Fin 2 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) (i : Fin 2) : ℝ :=
  match m with
  | 0 => DQMinus 0 i
  | 1 => DQMinus 1 i
  | 2 => DQMinus 2 i
  | 3 =>
      DQMinus 0 i * internalEnergy QMinus +
        QMinus 0 * wallProjectedEnergyGrad QMinus DQMinus n i +
        (2 * velX QMinus * DQMinus 1 i + 2 * velY QMinus * DQMinus 2 i -
          (velX QMinus ^ 2 + velY QMinus ^ 2) * DQMinus 0 i)

/-- Counterexample on `witnessState` (`u = 2, v = -1 ≠ 0`): `printedAdiabaticWallGhostState` changes
specific internal energy across the wall (`e^+ = 15/2 ≠ 5 = e^-`), whereas `adiabaticWallGhostState`
preserves `e^+ = e^-`. -/
theorem printedAdiabaticWallGhostState_internalEnergy_ne :
    IsAdmissibleState witnessState ∧
      internalEnergy (printedAdiabaticWallGhostState airGamma witnessState) ≠
        internalEnergy witnessState ∧
      internalEnergy (adiabaticWallGhostState witnessState) = internalEnergy witnessState := by
  refine ⟨witnessState_isAdmissible, ?_,
    adiabaticWallGhostState_internalEnergy witnessState_isAdmissible.density_ne_zero⟩
  have he_in : internalEnergy witnessState = 5 := by
    rw [witnessState_def, internalEnergy_conservedOfPrimitives one_ne_zero]
  have he_pr : internalEnergy (printedAdiabaticWallGhostState airGamma witnessState) = 15 / 2 := by
    rw [internalEnergy_def]
    have hvx : velX (printedAdiabaticWallGhostState airGamma witnessState) = 0 := by
      simp [velX_def, printedAdiabaticWallGhostState]
    have hvy : velY (printedAdiabaticWallGhostState airGamma witnessState) = 0 := by
      simp [velY_def, printedAdiabaticWallGhostState]
    have hd0 : printedAdiabaticWallGhostState airGamma witnessState 0 = witnessState 0 := rfl
    have hd3 : printedAdiabaticWallGhostState airGamma witnessState 3 =
        (2 * pressure airGamma witnessState - pressure airGamma witnessState) / (airGamma - 1) +
          (1 / 2 : ℝ) * witnessState 0 * (velX witnessState ^ 2 + velY witnessState ^ 2) := rfl
    rw [hvx, hvy, hd0, hd3, witnessState_pressure_air, airGamma_def]
    simp [velX_def, velY_def, witnessState_def]
    norm_num
  rw [he_pr, he_in]
  norm_num

/-- Counterexample on `witnessState` and unit wall normal `n = (0, -1)` with nonzero normal
`x`-momentum derivative `DQMinus 1 1 = 1`: omitting `1/2` in `printedAdiabaticWallGhostGrad`
produces a nonzero normal internal-energy derivative (`∇e^+ · n ≠ 0`), violating `∂_n e_h^+ = 0`,
whereas `adiabaticWallGhostGrad` gives exact zero normal heat flux. -/
theorem printedAdiabaticWallGhostGrad_heat_flux_ne_zero :
    let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let DQMinus : Fin 4 → Fin 2 → ℝ := fun m i ↦ if m = 1 ∧ i = 1 then 1 else 0
    IsAdmissibleState witnessState ∧ ‖n‖ = 1 ∧
      ⟪WithLp.toLp 2
          (internalEnergyGrad witnessState (printedAdiabaticWallGhostGrad witnessState DQMinus n)),
        n⟫_ℝ ≠ 0 ∧
      ⟪WithLp.toLp 2
          (internalEnergyGrad witnessState (adiabaticWallGhostGrad witnessState DQMinus n)),
        n⟫_ℝ = 0 := by
  intro n DQMinus
  have hn : ‖n‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg n) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [n]
  refine ⟨witnessState_isAdmissible, hn, ?_, ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [internalEnergyGrad_def, printedAdiabaticWallGhostGrad, wallProjectedEnergyGrad_def,
      PiLp.inner_apply, velX_def, velY_def, witnessState_def, DQMinus, n]
    norm_num
  · have heq : WithLp.toLp 2
        (internalEnergyGrad witnessState (adiabaticWallGhostGrad witnessState DQMinus n)) =
        wallProjectedEnergyGrad witnessState DQMinus n := by
      ext i
      exact internalEnergyGrad_adiabaticWall_eq witnessState_isAdmissible.density_ne_zero
        DQMinus n i
    rw [heq, inner_wallProjectedEnergyGrad_normal witnessState DQMinus hn]

end AdiabaticWallDiscrepancy

/-! ### 5. Discrepancy 5: Symmetry-Plane Ghost Gradient (`BC:symmetry_plane`, line 572) -/

section SymmetryPlaneDiscrepancy

/-- Componentwise scalar normal-derivative reflection
`∇Q_h^{+(m)} = ∇Q_h^{-(m)} - 2 (∇Q_h^{-(m)} · n) n`. -/
noncomputable def componentwiseReflectedGrad (n : EuclideanSpace ℝ (Fin 2))
    (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) (m : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  reflectAcrossNormal n (dQMinus m)

private lemma scalarSpatialGrad_coord (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    scalarSpatialGrad u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  fin_cases i <;> rfl

/-- Exact Fréchet chain-rule verification for `symmetryPlaneGhostGrad` across all four conserved
components `m : Fin 4`: for any differentiable interior state field `Q` at a non-vacuum
symmetry-plane point `x₀` (`reflectAcrossNormal n x₀ = x₀`, `Q x₀ 0 ≠ 0`), the spatial gradient of
the mirror-image field `Q^+(x) = symmetryPlaneGhostState n (Q (reflectAcrossNormal n x))` equals
`symmetryPlaneGhostGrad n dQMinus m`. -/
theorem mirrorSymmetricField_fderiv_eq_symmetryPlaneGhostGrad
    {n x₀ : EuclideanSpace ℝ (Fin 2)} {Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hx₀ : reflectAcrossNormal n x₀ = x₀) (hQ : DifferentiableAt ℝ Q x₀) (hρ : Q x₀ 0 ≠ 0)
    (m : Fin 4) :
    let QPlus : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
      fun x ↦ symmetryPlaneGhostState n (Q (reflectAcrossNormal n x))
    let dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ scalarSpatialGrad (fun y ↦ Q y k) x₀
    scalarSpatialGrad (fun x ↦ QPlus x m) x₀ = symmetryPlaneGhostGrad n dQMinus m := by
  intro QPlus dQMinus
  let Rclm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
      ((2 : ℝ) • innerSL ℝ n).smulRight n
  have hR_eq : ∀ x, Rclm x = reflectAcrossNormal n x := fun x ↦ by
    ext i
    simp only [Rclm, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_comm n x, reflectAcrossNormal_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hRx₀ : Rclm x₀ = x₀ := (hR_eq x₀).trans hx₀
  have hinner : ∀ (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      ⟪u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = u i := fun u i ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp
  have hscalar : ∀ (k : Fin 4), (∀ x, QPlus x k = Q (Rclm x) k) →
      scalarSpatialGrad (fun x ↦ QPlus x k) x₀ = reflectAcrossNormal n (dQMinus k) := by
    intro k hfun_eq
    have hQk_R : HasFDerivAt (fun y ↦ Q y k) (fderiv ℝ (fun y ↦ Q y k) x₀) (Rclm x₀) := by
      rw [hRx₀]
      rw [differentiableAt_pi] at hQ
      exact (hQ k).hasFDerivAt
    have hfun : (fun x ↦ QPlus x k) = (fun y ↦ Q y k) ∘ Rclm := funext hfun_eq
    ext i
    rw [scalarSpatialGrad_coord, hfun, (hQk_R.comp x₀ Rclm.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    simp only [reflectAcrossNormal_def, dQMinus, Rclm, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
      Pi.smul_apply, innerSL_apply_apply, map_sub, map_smul, smul_eq_mul, PiLp.sub_apply,
      PiLp.smul_apply]
    have hinner2 : ⟪scalarSpatialGrad (fun y ↦ Q y k) x₀, n⟫_ℝ =
        fderiv ℝ (fun y ↦ Q y k) x₀ n := by
      have hn_sum : n = n 0 • EuclideanSpace.single 0 1 + n 1 • EuclideanSpace.single 1 1 := by
        ext j; fin_cases j <;> simp
      nth_rw 2 [hn_sum]
      rw [map_add, map_smul, map_smul, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, scalarSpatialGrad_zero, scalarSpatialGrad_one,
        smul_eq_mul]
    rw [hinner n i, hinner2, ← scalarSpatialGrad_coord]
    ring
  have hmom_cases : ∀ (a : Fin 2),
      scalarSpatialGrad (fun x ↦ QPlus x (if a = 0 then 1 else 2)) x₀ =
        let col0 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 0, dQMinus 2 0])
        let col1 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 1, dQMinus 2 1])
        reflectAcrossNormal n (WithLp.toLp 2 ![col0 a, col1 a]) := by
    intro a
    have hne_nhds : ∀ᶠ x in 𝓝 x₀, Q (Rclm x) 0 ≠ 0 := by
      have hc : ContinuousAt (fun x ↦ Q (Rclm x) 0) x₀ :=
        ((continuous_apply 0).continuousAt.comp
          (by rw [hRx₀]; exact hQ.continuousAt)).comp Rclm.continuous.continuousAt
      exact hc.eventually_ne (by rw [hRx₀]; exact hρ)
    let mom : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ Q y 1 • EuclideanSpace.single 0 1 + Q y 2 • EuclideanSpace.single 1 1
    have hmom_val : ∀ y, mom y = WithLp.toLp 2 ![Q y 1, Q y 2] := fun y ↦ by
      ext j; fin_cases j <;> simp [mom]
    have hev_a : (fun x ↦ QPlus x (if a = 0 then 1 else 2)) =ᶠ[𝓝 x₀]
        fun x ↦ ⟪EuclideanSpace.single a (1 : ℝ), Rclm (mom (Rclm x))⟫_ℝ := by
      filter_upwards [hne_nhds] with x hx0
      have hq_smul : Q (Rclm x) 0 • velVec (Q (Rclm x)) = mom (Rclm x) := by
        rw [hmom_val]
        ext j
        fin_cases j
        · change Q (Rclm x) 0 * (Q (Rclm x) 1 / Q (Rclm x) 0) = Q (Rclm x) 1
          exact mul_div_cancel₀ _ hx0
        · change Q (Rclm x) 0 * (Q (Rclm x) 2 / Q (Rclm x) 0) = Q (Rclm x) 2
          exact mul_div_cancel₀ _ hx0
      have hRmom : Q (Rclm x) 0 • Rclm (velVec (Q (Rclm x))) = Rclm (mom (Rclm x)) := by
        rw [← hq_smul, map_smul]
      rw [real_inner_comm, hinner (Rclm (mom (Rclm x))) a]
      have ha_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v a) hRmom
      fin_cases a
      · simpa [QPlus, symmetryPlaneGhostState_def, hR_eq] using ha_eq
      · simpa [QPlus, symmetryPlaneGhostState_def, hR_eq] using ha_eq
    have hQ1 : DifferentiableAt ℝ (fun y ↦ Q y 1) x₀ := (differentiableAt_pi.mp hQ) 1
    have hQ2 : DifferentiableAt ℝ (fun y ↦ Q y 2) x₀ := (differentiableAt_pi.mp hQ) 2
    let Dmom : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (fderiv ℝ (fun y ↦ Q y 1) x₀).smulRight (EuclideanSpace.single 0 1) +
        (fderiv ℝ (fun y ↦ Q y 2) x₀).smulRight (EuclideanSpace.single 1 1)
    have hDmom : HasFDerivAt mom Dmom x₀ :=
      (hQ1.hasFDerivAt.smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
        (hQ2.hasFDerivAt.smul_const (EuclideanSpace.single 1 (1 : ℝ)))
    have hDmom_R : HasFDerivAt mom Dmom (Rclm x₀) := by rwa [hRx₀]
    have hcomp : HasFDerivAt (fun x ↦ Rclm (mom (Rclm x))) ((Rclm.comp Dmom).comp Rclm) x₀ :=
      (Rclm.hasFDerivAt.comp (Rclm x₀) hDmom_R).comp x₀ Rclm.hasFDerivAt
    have hproj : HasFDerivAt
        (fun x ↦ ⟪EuclideanSpace.single a (1 : ℝ), Rclm (mom (Rclm x))⟫_ℝ)
        ((innerSL ℝ (EuclideanSpace.single a (1 : ℝ))).comp
          ((Rclm.comp Dmom).comp Rclm)) x₀ :=
      (innerSL ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x₀ hcomp
    have hDmom_basis : ∀ j : Fin 2,
        Dmom (EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 ![dQMinus 1 j, dQMinus 2 j] := by
      intro j
      ext b
      fin_cases j <;> fin_cases b <;> simp [Dmom, dQMinus, scalarSpatialGrad_coord]
    ext i
    rw [scalarSpatialGrad_coord, hev_a.fderiv_eq, hproj.fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hRe_i : Rclm (EuclideanSpace.single i (1 : ℝ)) =
        (reflectAcrossNormal n (EuclideanSpace.single i (1 : ℝ)) 0) • EuclideanSpace.single 0 1 +
          (reflectAcrossNormal n (EuclideanSpace.single i (1 : ℝ)) 1) •
            EuclideanSpace.single 1 1 := by
      rw [← hR_eq]
      ext j; fin_cases j <;> simp
    nth_rw 1 [hRe_i]
    rw [map_add, map_smul, map_smul, hDmom_basis 0, hDmom_basis 1, map_add, map_smul, map_smul,
      hR_eq, hR_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [reflectAcrossNormal_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    fin_cases i <;> fin_cases a <;> simp <;> ring
  fin_cases m
  · exact hscalar 0 fun x ↦ by simp [QPlus, hR_eq]
  · simpa [symmetryPlaneGhostGrad_one] using hmom_cases 0
  · simpa [symmetryPlaneGhostGrad_two] using hmom_cases 1
  · exact hscalar 3 fun x ↦ by simp [QPlus, hR_eq]

/-- Counterexample on symmetry plane `y = 0` (`n = (0, -1)`): when tangential `x`-derivative of
normal momentum `∂_x(ρ v)^- = 1`, the mirror-odd normal momentum `(ρ v)^+(x, y) = -(ρ v)^-(x, -y)`
satisfies `∂_x(ρ v)^+ = -1`, which `symmetryPlaneGhostGrad` reproduces (`-1`), whereas
`componentwiseReflectedGrad` gives `+1`. -/
theorem componentwiseReflectedGrad_ne_symmetryPlaneGhostGrad :
    let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun m ↦ if m = 2 then WithLp.toLp 2 ![1, 0] else 0
    ‖n‖ = 1 ∧
      symmetryPlaneGhostGrad n dQMinus 2 0 = -1 ∧
      componentwiseReflectedGrad n dQMinus 2 0 = 1 ∧
      componentwiseReflectedGrad n dQMinus 2 ≠ symmetryPlaneGhostGrad n dQMinus 2 := by
  intro n dQMinus
  have hn : ‖n‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg n) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [n]
  have hsym : symmetryPlaneGhostGrad n dQMinus 2 0 = -1 := by
    simp [symmetryPlaneGhostGrad_two, reflectAcrossNormal_def, PiLp.inner_apply, Fin.sum_univ_two,
      dQMinus, n]
    norm_num
  have hcomp : componentwiseReflectedGrad n dQMinus 2 0 = 1 := by
    simp [componentwiseReflectedGrad, reflectAcrossNormal_def, PiLp.inner_apply, Fin.sum_univ_two,
      dQMinus, n]
  refine ⟨hn, hsym, hcomp, fun heq ↦ ?_⟩
  have h0 : componentwiseReflectedGrad n dQMinus 2 0 = symmetryPlaneGhostGrad n dQMinus 2 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  linarith

end SymmetryPlaneDiscrepancy

end Papers.arxiv_2104_09767
