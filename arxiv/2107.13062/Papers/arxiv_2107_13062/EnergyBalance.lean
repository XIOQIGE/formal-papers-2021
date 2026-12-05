module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062, https://arxiv.org/abs/2107.13062, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2107_13062.LocalParameterization

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy Balance and Equations of Motion for a Peridynamic Kirchhoff--Love Shell

Rate-form continuum energy balance, stress-based peridynamic strain-power regularization,
through-thickness Kirchhoff--Love kinetic-energy and kinetic-power reduction, Fubini
antisymmetrization of state-based midsurface stress powers, weak balance of linear momentum,
topological and discrete nodal-quadrature localization to the strong peridynamic shell equations of
motion, and global balance of linear momentum in Masoud Behzadinasab, Mert Alaydin, Nathaniel
Trask, and Yuri Bazilevs, *A General-Purpose, Inelastic, Rotation-Free Kirchhoff--Love Shell
Formulation for Peridynamics* (`arXiv:2107.13062`, `main.tex`,
Section 3.1).

## Main declarations

* **3D energy balance and kinetic energy**: `Papers.arxiv_2107_13062.IsEnergyBalanced`,
  `Papers.arxiv_2107_13062.kineticEnergy3D`, `Papers.arxiv_2107_13062.kineticEnergy3D_nonneg`,
  `Papers.arxiv_2107_13062.kineticEnergy3D_eq_zero_iff_ae`,
  `Papers.arxiv_2107_13062.kineticPower3D`,
  `Papers.arxiv_2107_13062.hasDerivAt_kineticEnergyDensity`,
  `Papers.arxiv_2107_13062.hasDerivAt_kineticEnergy3D`,
  `Papers.arxiv_2107_13062.hasDerivAt_sum_kineticEnergy`.
* **Tensor double contraction and stress-based strain power**:
  `Papers.arxiv_2107_13062.tensorColon`,
  `Papers.arxiv_2107_13062.tensorColon_eq_trace_transpose_mul`,
  `Papers.arxiv_2107_13062.tensorColon_symm_transpose_right`,
  `Papers.arxiv_2107_13062.tensorColon_outer3`,
  `Papers.arxiv_2107_13062.bondStrainPowerDensity`,
  `Papers.arxiv_2107_13062.IsNormalizedWeight`,
  `Papers.arxiv_2107_13062.IsNormalizedWeight.integrable`,
  `Papers.arxiv_2107_13062.integral_mul_const_of_isNormalizedWeight`,
  `Papers.arxiv_2107_13062.pdStrainPowerDensity`,
  `Papers.arxiv_2107_13062.pdStrainPowerDensity_const_of_isNormalizedWeight`,
  `Papers.arxiv_2107_13062.totalStrainPower3D`,
  `Papers.arxiv_2107_13062.totalStrainPower3D_stress_based`.
* **Through-thickness Kirchhoff--Love kinetic reduction**:
  `Papers.arxiv_2107_13062.areaMassDensity`,
  `Papers.arxiv_2107_13062.klKineticPowerDensity`,
  `Papers.arxiv_2107_13062.through_thickness_kinetic_energy`,
  `Papers.arxiv_2107_13062.through_thickness_kinetic_power`,
  `Papers.arxiv_2107_13062.transKineticPower2D`,
  `Papers.arxiv_2107_13062.rotKineticPower2D`,
  `Papers.arxiv_2107_13062.transKineticPower2D_add_rotKineticPower2D`,
  `Papers.arxiv_2107_13062.sum_klKineticPowerDensity`.
* **Force-state antisymmetrization, weak form, localization, and global momentum**:
  `Papers.arxiv_2107_13062.vel2DState`, `Papers.arxiv_2107_13062.strainPower2D_fubini_antisymm`,
  `Papers.arxiv_2107_13062.strainPower2D_fubini_antisymm_of_integrable`,
  `Papers.arxiv_2107_13062.sum_inner_vel2DState_antisymm`,
  `Papers.arxiv_2107_13062.totalForceState`,
  `Papers.arxiv_2107_13062.pdMomentumResidualCont`, `Papers.arxiv_2107_13062.pdWeakBalanceCont`,
  `Papers.arxiv_2107_13062.pdStrongEOMCont`,
  `Papers.arxiv_2107_13062.pdWeakBalanceCont_of_isEnergyBalanced`,
  `Papers.arxiv_2107_13062.pdMomentumResidualDisc`, `Papers.arxiv_2107_13062.pdWeakBalanceDisc`,
  `Papers.arxiv_2107_13062.pdStrongEOMDisc`,
  `Papers.arxiv_2107_13062.pdWeakBalanceDisc_of_isEnergyBalanced`,
  `Papers.arxiv_2107_13062.forall_continuous_integral_inner_eq_zero_iff`,
  `Papers.arxiv_2107_13062.pdStrongEOMCont_iff_forall_continuous_weakBalance`,
  `Papers.arxiv_2107_13062.forall_sum_area_mul_inner_eq_zero_iff`,
  `Papers.arxiv_2107_13062.pdStrongEOMDisc_iff_forall_weakBalance`,
  `Papers.arxiv_2107_13062.integral_internalForceDensity_eq_zero`,
  `Papers.arxiv_2107_13062.integral_rho2D_smul_vDot2D_eq_bodyForce`,
  `Papers.arxiv_2107_13062.sum_internalForce_eq_zero`,
  `Papers.arxiv_2107_13062.sum_area_rho2D_smul_vDot2D_eq_bodyForce`,
  `Papers.arxiv_2107_13062.unitInterval_continuum_benchmark`,
  `Papers.arxiv_2107_13062.planarStencil_equilibrium_benchmark`.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{sec:balance_laws}`,
  lines 373--514): `\label{eqn:energy_balace}` (`IsEnergyBalanced`), `\label{eqn:kinetic_E}`
  (`kineticEnergy3D`, `hasDerivAt_kineticEnergy3D`),
  `\label{eqn:Udef}`--`\label{eqn:U_stress_based}` (`tensorColon`, `bondStrainPowerDensity`,
  `IsNormalizedWeight`, `pdStrainPowerDensity`, `totalStrainPower3D`,
  `totalStrainPower3D_stress_based`), `\label{eqn:K_P}`--`\label{eqn:kinetic_E_trans_rot}`
  (`areaMassDensity`, `through_thickness_kinetic_power`, `transKineticPower2D`, `rotKineticPower2D`,
  `transKineticPower2D_add_rotKineticPower2D`), `\label{eqn:U_T_based_1}`--`\label{eqn:T_rot}`
  (`vel2DState`, `strainPower2D_fubini_antisymm`, `sum_inner_vel2DState_antisymm`), and
  `\label{eq:WeakForm}`--`\label{eqn:PD_EOM}` (`totalForceState`, `pdWeakBalanceCont`,
  `pdStrongEOMCont`, `pdStrongEOMCont_iff_forall_continuous_weakBalance`,
  `pdStrongEOMDisc_iff_forall_weakBalance`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2107_13062

/-! ### Rate-form energy balance, kinetic energy, and stress-based strain power -/

/-- Rate-form mechanical energy balance $\dot{\mathcal{K}} + \dot{\mathcal{U}} =
\mathcal{W}_{\mathrm{supp}}$ equating kinetic power plus internal strain power to supplied power. -/
def IsEnergyBalanced (KDot UDot WSupp : ℝ) : Prop := KDot + UDot = WSupp

@[simp, grind =] theorem isEnergyBalanced_iff (KDot UDot WSupp : ℝ) :
    IsEnergyBalanced KDot UDot WSupp ↔ KDot + UDot = WSupp := Iff.rfl
/-- Zero rates and zero supplied power satisfy energy balance. -/
theorem isEnergyBalanced_zero : IsEnergyBalanced 0 0 0 := add_zero 0
theorem IsEnergyBalanced.add {K₁ U₁ W₁ K₂ U₂ W₂ : ℝ}
    (h₁ : IsEnergyBalanced K₁ U₁ W₁) (h₂ : IsEnergyBalanced K₂ U₂ W₂) :
    IsEnergyBalanced (K₁ + K₂) (U₁ + U₂) (W₁ + W₂) := by
  rw [isEnergyBalanced_iff] at h₁ h₂ ⊢; linarith

/-- Pointwise time derivative $\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{1}{2}\rho\langle\mathbf{v},
\mathbf{v}\rangle\right) = \rho\langle\dot{\mathbf{v}}, \mathbf{v}\rangle$ in `Vec3`. -/
theorem hasDerivAt_kineticEnergyDensity (rhoP : ℝ) {v : ℝ → Vec3} {vDot : Vec3} {t₀ : ℝ}
    (hv : HasDerivAt v vDot t₀) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * rhoP * ⟪v t, v t⟫_ℝ) (rhoP * ⟪vDot, v t₀⟫_ℝ) t₀ := by
  refine ((hv.inner ℝ hv).const_mul ((1 / 2 : ℝ) * rhoP)).congr_deriv ?_
  rw [real_inner_comm (v t₀) vDot]; ring

/-- Discrete nodal-quadrature time derivative of three-dimensional kinetic energy over `s`. -/
theorem hasDerivAt_sum_kineticEnergy {B : Type*} (s : Finset B) (rho vol : B → ℝ)
    {v : ℝ → B → Vec3} {vDot : B → Vec3} {t₀ : ℝ}
    (hv : ∀ p ∈ s, HasDerivAt (fun t ↦ v t p) (vDot p) t₀) :
    HasDerivAt (fun t ↦ ∑ p ∈ s, (1 / 2 : ℝ) * rho p * ⟪v t p, v t p⟫_ℝ * vol p)
      (∑ p ∈ s, rho p * ⟪vDot p, v t₀ p⟫_ℝ * vol p) t₀ :=
  HasDerivAt.fun_sum fun p hp ↦
    (hasDerivAt_kineticEnergyDensity (rho p) (hv p hp)).mul_const (vol p)

/-- Frobenius double contraction $\boldsymbol{\tau} : \mathbf{L} = \sum_{i,j=0}^2 \tau_{ij} L_{ij}$
of two $3 \times 3$ tensors on $\mathbb{R}^3$. -/
def tensorColon (τ L : Mat3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, τ i j * L i j

theorem tensorColon_def (τ L : Mat3) :
    tensorColon τ L = ∑ i : Fin 3, ∑ j : Fin 3, τ i j * L i j := rfl
@[simp, grind =] theorem tensorColon_zero_left (L : Mat3) : tensorColon 0 L = 0 := by
  simp only [tensorColon_def, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
@[simp, grind =] theorem tensorColon_zero_right (τ : Mat3) : tensorColon τ 0 = 0 := by
  simp only [tensorColon_def, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
/-- Symmetry $\boldsymbol{\tau} : \mathbf{L} = \mathbf{L} : \boldsymbol{\tau}$ of `tensorColon`. -/
theorem tensorColon_comm (τ L : Mat3) : tensorColon τ L = tensorColon L τ :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Trace identity $\boldsymbol{\tau} : \mathbf{L} =
\mathrm{tr}(\boldsymbol{\tau}^{\mathsf{T}} \mathbf{L})$. -/
theorem tensorColon_eq_trace_transpose_mul (τ L : Mat3) : tensorColon τ L = (τᵀ * L).trace := by
  rw [tensorColon_def, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl
@[simp, grind =] theorem tensorColon_transpose (τ L : Mat3) :
    tensorColon τᵀ Lᵀ = tensorColon τ L := by
  rw [tensorColon_def, tensorColon_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl
@[simp, grind =] theorem tensorColon_one_left (L : Mat3) : tensorColon 1 L = L.trace := by
  rw [tensorColon_eq_trace_transpose_mul, transpose_one, one_mul]
@[simp, grind =] theorem tensorColon_one_right (τ : Mat3) : tensorColon τ 1 = τ.trace := by
  rw [tensorColon_comm, tensorColon_one_left]
theorem tensorColon_add_left (τ₁ τ₂ L : Mat3) :
    tensorColon (τ₁ + τ₂) L = tensorColon τ₁ L + tensorColon τ₂ L := by
  simp only [tensorColon_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
theorem tensorColon_add_right (τ L₁ L₂ : Mat3) :
    tensorColon τ (L₁ + L₂) = tensorColon τ L₁ + tensorColon τ L₂ := by
  simp only [tensorColon_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
theorem tensorColon_smul_left (c : ℝ) (τ L : Mat3) :
    tensorColon (c • τ) L = c * tensorColon τ L := by
  simp only [tensorColon_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem tensorColon_smul_right (c : ℝ) (τ L : Mat3) :
    tensorColon τ (c • L) = c * tensorColon τ L := by
  simp only [tensorColon_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- A symmetric stress tensor $\boldsymbol{\tau}$ contracts identically with $\mathbf{L}$,
$\mathbf{L}^{\mathsf{T}}$, and $\frac{1}{2}(\mathbf{L} + \mathbf{L}^{\mathsf{T}})$. -/
theorem tensorColon_symm_transpose_right {τ : Mat3} (hτ : τ.IsSymm) (L : Mat3) :
    tensorColon τ Lᵀ = tensorColon τ L ∧
      tensorColon τ ((1 / 2 : ℝ) • (L + Lᵀ)) = tensorColon τ L := by
  have ht : tensorColon τ Lᵀ = tensorColon τ L := by
    nth_rw 1 [← hτ.eq]; exact tensorColon_transpose τ L
  exact ⟨ht, by rw [tensorColon_smul_right, tensorColon_add_right, ht]; ring⟩

/-- Rank-one dyadic contraction $\boldsymbol{\tau} : (\mathbf{u} \otimes \mathbf{v}) =
\langle \mathbf{u}, \boldsymbol{\tau}\mathbf{v} \rangle$. -/
theorem tensorColon_outer3 (τ : Mat3) (u v : Vec3) :
    tensorColon τ (outer3 u v) = ⟪u, matMulVec3 τ v⟫_ℝ := by
  simp only [tensorColon_def, outer3_apply, inner_vec3_eq_sum, matMulVec3_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tensorColon_self_nonneg (τ : Mat3) : 0 ≤ tensorColon τ τ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
@[simp, grind =] theorem tensorColon_self_eq_zero_iff (τ : Mat3) :
    tensorColon τ τ = 0 ↔ τ = 0 := by
  rw [tensorColon_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp only [Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero]⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (τ i j)).mp h
  ext i j
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_self_nonneg (τ i k)).mp (hi i (Finset.mem_univ i)) j (Finset.mem_univ j))

/-- Bond-associated strain-power density $\dot{\mathcal{U}}_{\langle \mathrm{P}-\mathrm{Q} \rangle}
= \boldsymbol{\tau}_{\langle \mathrm{P}-\mathrm{Q} \rangle} :
\mathbf{L}_{\langle \mathrm{P}-\mathrm{Q} \rangle}$. -/
def bondStrainPowerDensity {B : Type*} (τ L : B → B → Mat3) (p q : B) : ℝ :=
  tensorColon (τ p q) (L p q)

theorem bondStrainPowerDensity_def {B : Type*} (τ L : B → B → Mat3) (p q : B) :
    bondStrainPowerDensity τ L p q = tensorColon (τ p q) (L p q) := rfl
@[simp, grind =] theorem bondStrainPowerDensity_zero_left {B : Type*} (L : B → B → Mat3) (p q : B) :
    bondStrainPowerDensity 0 L p q = 0 := tensorColon_zero_left (L p q)
@[simp, grind =] theorem bondStrainPowerDensity_zero_right {B : Type*} (τ : B → B → Mat3)
    (p q : B) : bondStrainPowerDensity τ 0 p q = 0 := tensorColon_zero_right (τ p q)

section Continuum3D

variable {B : Type*} [MeasurableSpace B]

/-- Total three-dimensional continuum kinetic energy $\mathcal{K}_{(\mathcal{B})} =
\int_{\mathcal{B}^{\mathrm{3D}}} \frac{1}{2}\rho_{(\mathrm{P})}\langle\mathbf{v}_{(\mathrm{P})},
\mathbf{v}_{(\mathrm{P})}\rangle\,\mathrm{dP}$. -/
noncomputable def kineticEnergy3D (μ : Measure B) (rho : B → ℝ) (v : B → Vec3) : ℝ :=
  ∫ p, (1 / 2 : ℝ) * rho p * ⟪v p, v p⟫_ℝ ∂μ

theorem kineticEnergy3D_def (μ : Measure B) (rho : B → ℝ) (v : B → Vec3) :
    kineticEnergy3D μ rho v = ∫ p, (1 / 2 : ℝ) * rho p * ⟪v p, v p⟫_ℝ ∂μ := rfl
theorem kineticEnergy3D_eq_integral_norm_sq (μ : Measure B) (rho : B → ℝ) (v : B → Vec3) :
    kineticEnergy3D μ rho v = ∫ p, (1 / 2 : ℝ) * rho p * ‖v p‖ ^ 2 ∂μ := by
  simp only [kineticEnergy3D_def, real_inner_self_eq_norm_sq]
@[simp, grind =] theorem kineticEnergy3D_zero_vel (μ : Measure B) (rho : B → ℝ) :
    kineticEnergy3D μ rho 0 = 0 := by
  simp only [kineticEnergy3D_def, Pi.zero_apply, inner_zero_right, mul_zero, integral_zero]
@[simp, grind =] theorem kineticEnergy3D_zero_density (μ : Measure B) (v : B → Vec3) :
    kineticEnergy3D μ 0 v = 0 := by
  simp only [kineticEnergy3D_def, Pi.zero_apply, mul_zero, zero_mul, integral_zero]
@[simp, grind =] theorem kineticEnergy3D_zero_measure (rho : B → ℝ) (v : B → Vec3) :
    kineticEnergy3D (0 : Measure B) rho v = 0 := integral_zero_measure _
theorem kineticEnergy3D_smul_vel (μ : Measure B) (rho : B → ℝ) (c : ℝ) (v : B → Vec3) :
    kineticEnergy3D μ rho (c • v) = c ^ 2 * kineticEnergy3D μ rho v := by
  rw [kineticEnergy3D_def, kineticEnergy3D_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring

/-- Nonnegativity of `kineticEnergy3D` when `rho` is `μ`-a.e. nonnegative. -/
theorem kineticEnergy3D_nonneg {μ : Measure B} {rho : B → ℝ}
    (hrho : ∀ᵐ p ∂μ, 0 ≤ rho p) (v : B → Vec3) : 0 ≤ kineticEnergy3D μ rho v := by
  rw [kineticEnergy3D_eq_integral_norm_sq]
  exact integral_nonneg_of_ae (hrho.mono fun _ hp ↦ by positivity)

/-- Under `μ`-a.e. positive mass density and integrable kinetic-energy density,
`kineticEnergy3D μ rho v = 0` holds iff `v =ᵐ[μ] 0`. -/
theorem kineticEnergy3D_eq_zero_iff_ae {μ : Measure B} {rho : B → ℝ} {v : B → Vec3}
    (hrho : ∀ᵐ p ∂μ, 0 < rho p)
    (hint : Integrable (fun p ↦ (1 / 2 : ℝ) * rho p * ⟪v p, v p⟫_ℝ) μ) :
    kineticEnergy3D μ rho v = 0 ↔ v =ᵐ[μ] 0 := by
  have hnn : 0 ≤ᵐ[μ] fun p ↦ (1 / 2 : ℝ) * rho p * ⟪v p, v p⟫_ℝ :=
    hrho.mono fun p hp ↦ by dsimp only [Pi.zero_apply]; rw [real_inner_self_eq_norm_sq]; positivity
  rw [kineticEnergy3D_def, integral_eq_zero_iff_of_nonneg_ae hnn hint]
  refine ⟨fun hz ↦ (hz.and hrho).mono fun p ⟨hpz, hpr⟩ ↦ ?_, fun hv ↦ hv.mono fun p hp ↦ by
    simp only [Pi.zero_apply] at hp ⊢; rw [hp, inner_zero_right, mul_zero]⟩
  dsimp only [Pi.zero_apply] at hpz ⊢; rw [real_inner_self_eq_norm_sq] at hpz
  have hhalf : (0 : ℝ) < (1 / 2 : ℝ) * rho p := by positivity
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hpz).resolve_left hhalf.ne'))

/-- Three-dimensional continuum kinetic power $\dot{\mathcal{K}}_{(\mathcal{B})}$. -/
noncomputable def kineticPower3D (μ : Measure B) (rho : B → ℝ) (vDot v : B → Vec3) : ℝ :=
  ∫ p, rho p * ⟪vDot p, v p⟫_ℝ ∂μ
theorem kineticPower3D_def (μ : Measure B) (rho : B → ℝ) (vDot v : B → Vec3) :
    kineticPower3D μ rho vDot v = ∫ p, rho p * ⟪vDot p, v p⟫_ℝ ∂μ := rfl

/-- Dominated-convergence time derivative of `kineticEnergy3D μ rho (v t)`. -/
theorem hasDerivAt_kineticEnergy3D {μ : Measure B} {rho : B → ℝ} {v vDot : ℝ → B → Vec3}
    {bound : B → ℝ} {s : Set ℝ} {t₀ : ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun p ↦ (1 / 2 : ℝ) * rho p * ⟪v t p, v t p⟫_ℝ) μ)
    (hF_int : Integrable (fun p ↦ (1 / 2 : ℝ) * rho p * ⟪v t₀ p, v t₀ p⟫_ℝ) μ)
    (hF'_meas : AEStronglyMeasurable (fun p ↦ rho p * ⟪vDot t₀ p, v t₀ p⟫_ℝ) μ)
    (h_bound : ∀ᵐ p ∂μ, ∀ t ∈ s, ‖rho p * ⟪vDot t p, v t p⟫_ℝ‖ ≤ bound p)
    (h_bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ p ∂μ, ∀ t ∈ s, HasDerivAt (fun τ ↦ v τ p) (vDot t p) t) :
    Integrable (fun p ↦ rho p * ⟪vDot t₀ p, v t₀ p⟫_ℝ) μ ∧
      HasDerivAt (fun t ↦ kineticEnergy3D μ rho (v t))
        (kineticPower3D μ rho (vDot t₀) (v t₀)) t₀ := by
  simpa only [kineticEnergy3D_def, kineticPower3D_def] using
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
      h_bound_int (h_diff.mono fun p hp t ht ↦ hasDerivAt_kineticEnergyDensity (rho p) (hp t ht))

/-- Normalization constraint $\int \alpha_{\langle \mathrm{P}-\mathrm{Q} \rangle}\,\mathrm{dQ} = 1$
on the peridynamic weighting kernel `α`. -/
def IsNormalizedWeight (μ : Measure B) (α : B → B → ℝ) : Prop := ∀ p, ∫ q, α p q ∂μ = 1
@[simp, grind =] theorem isNormalizedWeight_iff (μ : Measure B) (α : B → B → ℝ) :
    IsNormalizedWeight μ α ↔ ∀ p, ∫ q, α p q ∂μ = 1 := Iff.rfl
/-- Every normalized weighting kernel `α` is `μ`-integrable in its neighbor argument at each `p`. -/
theorem IsNormalizedWeight.integrable {μ : Measure B} {α : B → B → ℝ}
    (hα : IsNormalizedWeight μ α) (p : B) : Integrable (α p) μ := by
  by_contra hni; have hz : ∫ q, α p q ∂μ = 0 := integral_undef hni; linarith [hα p]
/-- Partition-of-unity reproduction $\int \alpha_{\langle \mathrm{P}-\mathrm{Q} \rangle} u_0 \,
\mathrm{dQ} = u_0$ for any constant bond strain-power value `u₀`. -/
theorem integral_mul_const_of_isNormalizedWeight {μ : Measure B} {α : B → B → ℝ}
    (hα : IsNormalizedWeight μ α) (p : B) (u₀ : ℝ) : ∫ q, α p q * u₀ ∂μ = u₀ := by
  rw [integral_mul_const, hα p, one_mul]
/-- Peridynamically regularized strain-power density $\dot{\mathcal{U}}_{(\mathrm{P})}$. -/
noncomputable def pdStrainPowerDensity (μ : Measure B) (α uBond : B → B → ℝ) (p : B) : ℝ :=
  ∫ q, α p q * uBond p q ∂μ
theorem pdStrainPowerDensity_def (μ : Measure B) (α uBond : B → B → ℝ) (p : B) :
    pdStrainPowerDensity μ α uBond p = ∫ q, α p q * uBond p q ∂μ := rfl
@[simp, grind =] theorem pdStrainPowerDensity_zero (μ : Measure B) (α : B → B → ℝ) (p : B) :
    pdStrainPowerDensity μ α 0 p = 0 := by
  simp only [pdStrainPowerDensity_def, Pi.zero_apply, mul_zero, integral_zero]
/-- Under `IsNormalizedWeight μ α`, constant bond strain-power `u₀` across `q` reproduces `u₀`. -/
theorem pdStrainPowerDensity_const_of_isNormalizedWeight {μ : Measure B} {α uBond : B → B → ℝ}
    (hα : IsNormalizedWeight μ α) {p : B} {u₀ : ℝ} (hu : ∀ q, uBond p q = u₀) :
    pdStrainPowerDensity μ α uBond p = u₀ := by
  simp only [pdStrainPowerDensity_def, hu]; exact integral_mul_const_of_isNormalizedWeight hα p u₀
/-- Total three-dimensional continuum strain power $\dot{\mathcal{U}}_{(\mathcal{B})}$. -/
noncomputable def totalStrainPower3D (μ : Measure B) (uDensity : B → ℝ) : ℝ := ∫ p, uDensity p ∂μ
theorem totalStrainPower3D_def (μ : Measure B) (uDensity : B → ℝ) :
    totalStrainPower3D μ uDensity = ∫ p, uDensity p ∂μ := rfl
@[simp, grind =] theorem totalStrainPower3D_zero (μ : Measure B) : totalStrainPower3D μ 0 = 0 :=
  integral_zero B ℝ
/-- Double-integral stress-based representation $\dot{\mathcal{U}}_{(\mathcal{B})} =
\int \int \alpha_{\langle \mathrm{P}-\mathrm{Q} \rangle}
\boldsymbol{\tau}_{\langle \mathrm{P}-\mathrm{Q} \rangle} :
\mathbf{L}_{\langle \mathrm{P}-\mathrm{Q} \rangle} \, \mathrm{dQ} \, \mathrm{dP}$. -/
theorem totalStrainPower3D_stress_based (μ : Measure B) (α : B → B → ℝ) (τ L : B → B → Mat3) :
    totalStrainPower3D μ (pdStrainPowerDensity μ α (bondStrainPowerDensity τ L)) =
      ∫ p, ∫ q, α p q * tensorColon (τ p q) (L p q) ∂μ ∂μ := rfl
/-- Under `IsNormalizedWeight μ α` on `(B, μ)`, homogeneous stress `τ₀` and velocity gradient `L₀`
yield total strain power `(μ.real Set.univ) * (τ₀ : L₀)`. -/
theorem totalStrainPower3D_const_of_isNormalizedWeight {μ : Measure B}
    {α : B → B → ℝ} (hα : IsNormalizedWeight μ α) (τ₀ L₀ : Mat3) :
    totalStrainPower3D μ
      (pdStrainPowerDensity μ α (bondStrainPowerDensity (fun _ _ ↦ τ₀) (fun _ _ ↦ L₀))) =
        μ.real Set.univ * tensorColon τ₀ L₀ := by
  have hpt : ∀ p, pdStrainPowerDensity μ α
      (bondStrainPowerDensity (fun _ _ ↦ τ₀) (fun _ _ ↦ L₀)) p = tensorColon τ₀ L₀ :=
    fun p ↦ pdStrainPowerDensity_const_of_isNormalizedWeight hα fun _ ↦ rfl
  simp only [totalStrainPower3D_def, hpt, integral_const, smul_eq_mul]
end Continuum3D

/-! ### Through-thickness Kirchhoff--Love kinetic reduction -/

/-- Shell mass per unit midsurface area
$\rho^{\mathrm{2D}}_{(\mathrm{P})} = \rho h_{(\mathrm{P})}$. -/
def areaMassDensity (rho h : ℝ) : ℝ := rho * h
theorem areaMassDensity_def (rho h : ℝ) : areaMassDensity rho h = rho * h := rfl
@[simp, grind =] theorem areaMassDensity_zero_left (h : ℝ) : areaMassDensity 0 h = 0 := zero_mul h
@[simp, grind =] theorem areaMassDensity_zero_right (rho : ℝ) : areaMassDensity rho 0 = 0 :=
  mul_zero rho
theorem areaMassDensity_nonneg {rho h : ℝ} (hr : 0 ≤ rho) (hh : 0 ≤ h) :
    0 ≤ areaMassDensity rho h := mul_nonneg hr hh
theorem areaMassDensity_pos {rho h : ℝ} (hr : 0 < rho) (hh : 0 < h) :
    0 < areaMassDensity rho h := mul_pos hr hh

private lemma integral_neg_one_to_one_quadratic (c₀ c₁ c₂ : ℝ) :
    ∫ ξ₃ in (-1 : ℝ)..1, (c₀ + c₁ * ξ₃ + c₂ * ξ₃ ^ 2) = 2 * c₀ + (2 / 3 : ℝ) * c₂ := by
  let G : ℝ → ℝ := fun x ↦ c₀ * x + c₁ / 2 * x ^ 2 + c₂ / 3 * x ^ 3
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt G (c₀ + c₁ * x + c₂ * x ^ 2) x := fun x _ ↦
    ((((hasDerivAt_id x).const_mul c₀).add ((hasDerivAt_pow 2 x).const_mul (c₁ / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (c₂ / 3))).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2) volume (-1) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp only [G]; ring

private lemma inner_klProfile_expand (h : ℝ) (u₀ u₁ v₀ v₁ : Vec3) (ξ₃ : ℝ) :
    ⟪u₀ + (h / 2 * ξ₃) • u₁, v₀ + (h / 2 * ξ₃) • v₁⟫_ℝ =
      ⟪u₀, v₀⟫_ℝ + (h / 2 * (⟪u₀, v₁⟫_ℝ + ⟪u₁, v₀⟫_ℝ)) * ξ₃ +
        (h ^ 2 / 4 * ⟪u₁, v₁⟫_ℝ) * ξ₃ ^ 2 := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]; ring

/-- Through-thickness Kirchhoff--Love kinetic power per unit midsurface area. -/
noncomputable def klKineticPowerDensity (rho h : ℝ) (a2D v2D nDDot nDot : Vec3) : ℝ :=
  ∫ ξ₃ in (-1 : ℝ)..1, rho * ⟪a2D + (h / 2 * ξ₃) • nDDot, v2D + (h / 2 * ξ₃) • nDot⟫_ℝ * (h / 2)
theorem klKineticPowerDensity_def (rho h : ℝ) (a2D v2D nDDot nDot : Vec3) :
    klKineticPowerDensity rho h a2D v2D nDDot nDot = ∫ ξ₃ in (-1 : ℝ)..1,
      rho * ⟪a2D + (h / 2 * ξ₃) • nDDot, v2D + (h / 2 * ξ₃) • nDot⟫_ℝ * (h / 2) := rfl

/-- Exact through-thickness Kirchhoff--Love kinetic energy per unit midsurface area. -/
theorem through_thickness_kinetic_energy (rho h : ℝ) (v2D nDot : Vec3) :
    ∫ ξ₃ in (-1 : ℝ)..1,
      (1 / 2 : ℝ) * rho * ⟪v2D + (h / 2 * ξ₃) • nDot, v2D + (h / 2 * ξ₃) • nDot⟫_ℝ * (h / 2) =
        (1 / 2 : ℝ) * areaMassDensity rho h * ⟪v2D, v2D⟫_ℝ +
          (1 / 2 : ℝ) * (areaMassDensity rho h * h ^ 2 / 12) * ⟪nDot, nDot⟫_ℝ := by
  have hexp : (fun ξ₃ : ℝ ↦
      (1 / 2 : ℝ) * rho * ⟪v2D + (h / 2 * ξ₃) • nDot, v2D + (h / 2 * ξ₃) • nDot⟫_ℝ * (h / 2)) =
      fun ξ₃ : ℝ ↦ (rho * h / 4 * ⟪v2D, v2D⟫_ℝ) +
        (rho * h ^ 2 / 8 * (⟪v2D, nDot⟫_ℝ + ⟪nDot, v2D⟫_ℝ)) * ξ₃ +
        (rho * h ^ 3 / 16 * ⟪nDot, nDot⟫_ℝ) * ξ₃ ^ 2 := by
    ext ξ₃; rw [inner_klProfile_expand]; ring
  rw [hexp, integral_neg_one_to_one_quadratic, areaMassDensity_def]; ring

/-- **Through-thickness Kirchhoff--Love kinetic-power reduction**: integrating
$\rho \langle \dot{\mathbf{v}}^{\mathrm{3D}}, \mathbf{v}^{\mathrm{3D}} \rangle \frac{h}{2}$ over
$\xi_3 \in [-1, 1]$ yields $\rho^{\mathrm{2D}} \langle \dot{\mathbf{v}}^{\mathrm{2D}},
\mathbf{v}^{\mathrm{2D}} \rangle + \frac{\rho^{\mathrm{2D}} h^2}{12}
\langle \ddot{\mathbf{n}}, \dot{\mathbf{n}} \rangle$. -/
theorem through_thickness_kinetic_power (rho h : ℝ) (a2D v2D nDDot nDot : Vec3) :
    ∫ ξ₃ in (-1 : ℝ)..1,
      rho * ⟪a2D + (h / 2 * ξ₃) • nDDot, v2D + (h / 2 * ξ₃) • nDot⟫_ℝ * (h / 2) =
        areaMassDensity rho h * ⟪a2D, v2D⟫_ℝ +
          (areaMassDensity rho h * h ^ 2 / 12) * ⟪nDDot, nDot⟫_ℝ := by
  have hexp : (fun ξ₃ : ℝ ↦
      rho * ⟪a2D + (h / 2 * ξ₃) • nDDot, v2D + (h / 2 * ξ₃) • nDot⟫_ℝ * (h / 2)) =
      fun ξ₃ : ℝ ↦ (rho * (h / 2) * ⟪a2D, v2D⟫_ℝ) +
        (rho * (h ^ 2 / 4) * (⟪a2D, nDot⟫_ℝ + ⟪nDDot, v2D⟫_ℝ)) * ξ₃ +
        (rho * (h ^ 3 / 8) * ⟪nDDot, nDot⟫_ℝ) * ξ₃ ^ 2 := by
    ext ξ₃; rw [inner_klProfile_expand]; ring
  rw [hexp, integral_neg_one_to_one_quadratic, areaMassDensity_def]; ring

theorem klKineticPowerDensity_eq (rho h : ℝ) (a2D v2D nDDot nDot : Vec3) :
    klKineticPowerDensity rho h a2D v2D nDDot nDot = areaMassDensity rho h * ⟪a2D, v2D⟫_ℝ +
      (areaMassDensity rho h * h ^ 2 / 12) * ⟪nDDot, nDot⟫_ℝ :=
  through_thickness_kinetic_power rho h a2D v2D nDDot nDot

/-! ### Midsurface velocity state, Fubini antisymmetrization, weak form, and localization -/

section DiscreteShell

variable {P : Type*}

/-- Discrete nodal-quadrature decomposition of the shell kinetic power over `s`. -/
theorem sum_klKineticPowerDensity (s : Finset P) (area rho h : P → ℝ)
    (vDot2D v2D nDDot nDot : P → Vec3) :
    (∑ p ∈ s, areaMassDensity (rho p) (h p) * ⟪vDot2D p, v2D p⟫_ℝ * area p) +
      (∑ p ∈ s, (areaMassDensity (rho p) (h p) * h p ^ 2 / 12) * ⟪nDDot p, nDot p⟫_ℝ * area p) =
        ∑ p ∈ s, klKineticPowerDensity (rho p) (h p) (vDot2D p) (v2D p) (nDDot p) (nDot p) *
          area p := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [klKineticPowerDensity_eq, add_mul]

/-- Midsurface peridynamic velocity state $\mathbf{v}^{\mathrm{2D}}_{\langle \mathrm{P}-\mathrm{Q}
\rangle} = \mathbf{v}^{\mathrm{2D}}_{(\mathrm{Q})} - \mathbf{v}^{\mathrm{2D}}_{(\mathrm{P})}$. -/
def vel2DState (v2D : P → Vec3) (p q : P) : Vec3 := v2D q - v2D p
theorem vel2DState_def (v2D : P → Vec3) (p q : P) : vel2DState v2D p q = v2D q - v2D p := rfl
@[simp, grind =] theorem vel2DState_self (v2D : P → Vec3) (p : P) : vel2DState v2D p p = 0 :=
  sub_self (v2D p)
@[simp, grind =] theorem vel2DState_zero (p q : P) : vel2DState (0 : P → Vec3) p q = 0 := sub_zero 0
theorem vel2DState_swap (v2D : P → Vec3) (p q : P) : vel2DState v2D q p = -vel2DState v2D p q :=
  (neg_sub (v2D q) (v2D p)).symm
@[simp] theorem vel2DState_const (c : Vec3) (p q : P) : vel2DState (fun _ ↦ c) p q = 0 := sub_self c
theorem vel2DState_add (u v : P → Vec3) (p q : P) :
    vel2DState (u + v) p q = vel2DState u p q + vel2DState v p q := by
  simp only [vel2DState_def, Pi.add_apply]; abel
theorem vel2DState_smul (c : ℝ) (v : P → Vec3) (p q : P) :
    vel2DState (c • v) p q = c • vel2DState v p q := by
  simp only [vel2DState_def, Pi.smul_apply, smul_sub]
theorem vel2DState_cocycle (v2D : P → Vec3) (p q r : P) :
    vel2DState v2D p q + vel2DState v2D q r = vel2DState v2D p r := by
  simp only [vel2DState_def]; abel

/-- **Discrete nodal-quadrature Fubini antisymmetrization** over `s : Finset P`. -/
theorem sum_inner_vel2DState_antisymm (s : Finset P) (T : P → P → Vec3) (v2D : P → Vec3)
    (area : P → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s, ⟪T p q, vel2DState v2D p q⟫_ℝ * area q * area p =
      ∑ p ∈ s, ⟪∑ q ∈ s, area q • (T q p - T p q), v2D p⟫_ℝ * area p := by
  have hsplit : ∑ p ∈ s, ∑ q ∈ s, ⟪T p q, vel2DState v2D p q⟫_ℝ * area q * area p =
      (∑ p ∈ s, ∑ q ∈ s, ⟪T p q, v2D q⟫_ℝ * area q * area p) -
        ∑ p ∈ s, ∑ q ∈ s, ⟪T p q, v2D p⟫_ℝ * area q * area p := by
    simp only [vel2DState_def, inner_sub_right, sub_mul, Finset.sum_sub_distrib]
  have hswap : (∑ p ∈ s, ∑ q ∈ s, ⟪T p q, v2D q⟫_ℝ * area q * area p) =
      ∑ p ∈ s, ∑ q ∈ s, ⟪T q p, v2D p⟫_ℝ * area q * area p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib, sum_inner, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, inner_sub_left]; ring

/-- Total peridynamic shell force state $\mathbf{T}_{\langle \mathrm{P}-\mathrm{Q} \rangle} =
\mathbf{T}^{\mathrm{int}}_{\langle \mathrm{P}-\mathrm{Q} \rangle} +
\mathbf{T}^{\mathrm{rot}}_{\langle \mathrm{P}-\mathrm{Q} \rangle}$. -/
def totalForceState (TInt TRot : P → P → Vec3) (p q : P) : Vec3 := TInt p q + TRot p q
theorem totalForceState_def (TInt TRot : P → P → Vec3) (p q : P) :
    totalForceState TInt TRot p q = TInt p q + TRot p q := rfl
@[simp, grind =] theorem totalForceState_zero_left (TRot : P → P → Vec3) (p q : P) :
    totalForceState 0 TRot p q = TRot p q := zero_add (TRot p q)
@[simp, grind =] theorem totalForceState_zero_right (TInt : P → P → Vec3) (p q : P) :
    totalForceState TInt 0 p q = TInt p q := add_zero (TInt p q)
theorem totalForceState_diff (TInt TRot : P → P → Vec3) (p q : P) :
    totalForceState TInt TRot q p - totalForceState TInt TRot p q =
      (TInt q p - TInt p q) + (TRot q p - TRot p q) := by
  simp only [totalForceState_def]; abel

/-- Discrete nodal-quadrature linear-momentum residual at node `p`. -/
noncomputable def pdMomentumResidualDisc (s : Finset P) (area rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) : Vec3 :=
  rho2D p • vDot2D p + (∑ q ∈ s, area q • (T q p - T p q)) - rho2D p • b p
theorem pdMomentumResidualDisc_def (s : Finset P) (area rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) : pdMomentumResidualDisc s area rho2D vDot2D T b p =
      rho2D p • vDot2D p + (∑ q ∈ s, area q • (T q p - T p q)) - rho2D p • b p := rfl

/-- Discrete nodal-quadrature weak balance of linear momentum over node set `s`. -/
def pdWeakBalanceDisc (s : Finset P) (area rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b v2D : P → Vec3) : Prop :=
  ∑ p ∈ s, area p * ⟪pdMomentumResidualDisc s area rho2D vDot2D T b p, v2D p⟫_ℝ = 0
@[simp, grind =] theorem pdWeakBalanceDisc_iff (s : Finset P) (area rho2D : P → ℝ)
    (vDot2D : P → Vec3) (T : P → P → Vec3) (b v2D : P → Vec3) :
    pdWeakBalanceDisc s area rho2D vDot2D T b v2D ↔
      ∑ p ∈ s, area p * ⟪pdMomentumResidualDisc s area rho2D vDot2D T b p, v2D p⟫_ℝ = 0 := Iff.rfl

/-- Discrete nodal-quadrature strong peridynamic equation of motion at node `p`. -/
def pdStrongEOMDisc (s : Finset P) (area rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) : Prop :=
  rho2D p • vDot2D p = (∑ q ∈ s, area q • (T p q - T q p)) + rho2D p • b p
@[simp, grind =] theorem pdStrongEOMDisc_iff (s : Finset P) (area rho2D : P → ℝ)
    (vDot2D : P → Vec3) (T : P → P → Vec3) (b : P → Vec3) (p : P) :
    pdStrongEOMDisc s area rho2D vDot2D T b p ↔
      rho2D p • vDot2D p = (∑ q ∈ s, area q • (T p q - T q p)) + rho2D p • b p := Iff.rfl
@[simp, grind =] theorem pdMomentumResidualDisc_eq_zero_iff (s : Finset P) (area rho2D : P → ℝ)
    (vDot2D : P → Vec3) (T : P → P → Vec3) (b : P → Vec3) (p : P) :
    pdMomentumResidualDisc s area rho2D vDot2D T b p = 0 ↔
      pdStrongEOMDisc s area rho2D vDot2D T b p := by
  have hneg : (∑ q ∈ s, area q • (T p q - T q p)) = -∑ q ∈ s, area q • (T q p - T p q) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_neg, neg_sub]
  rw [pdMomentumResidualDisc_def, pdStrongEOMDisc_iff, hneg, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- **Discrete derivation of the nodal-quadrature weak form from rate-form energy balance**. -/
theorem pdWeakBalanceDisc_of_isEnergyBalanced (s : Finset P) (area rho2D : P → ℝ)
    (vDot2D b v2D : P → Vec3) (TInt TRot : P → P → Vec3) {KRot : ℝ}
    (hbal : IsEnergyBalanced ((∑ p ∈ s, rho2D p * ⟪vDot2D p, v2D p⟫_ℝ * area p) + KRot)
      (∑ p ∈ s, ∑ q ∈ s, ⟪TInt p q, vel2DState v2D p q⟫_ℝ * area q * area p)
      (∑ p ∈ s, ⟪rho2D p • b p, v2D p⟫_ℝ * area p))
    (hKRot : KRot = ∑ p ∈ s, ⟪∑ q ∈ s, area q • (TRot q p - TRot p q), v2D p⟫_ℝ * area p) :
    pdWeakBalanceDisc s area rho2D vDot2D (totalForceState TInt TRot) b v2D := by
  rw [isEnergyBalanced_iff, hKRot, sum_inner_vel2DState_antisymm] at hbal
  rw [pdWeakBalanceDisc_iff, ← sub_eq_zero.mpr hbal]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsum : ∑ q ∈ s, area q • (totalForceState TInt TRot q p - totalForceState TInt TRot p q) =
      (∑ q ∈ s, area q • (TInt q p - TInt p q)) + ∑ q ∈ s, area q • (TRot q p - TRot p q) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [totalForceState_diff, smul_add]
  rw [pdMomentumResidualDisc_def, hsum, inner_sub_left, inner_add_left, inner_add_left,
    real_inner_smul_left]; ring

/-- **Discrete nodal-quadrature localization**: on any finite node set `s` with positive nodal
areas `area`, $\sum_{\mathrm{P} \in s} A_{(\mathrm{P})} \langle \mathbf{R}_{(\mathrm{P})},
\mathbf{v}_{(\mathrm{P})} \rangle = 0$ holds for all `v : P → Vec3` iff `∀ p ∈ s, R p = 0`. -/
theorem forall_sum_area_mul_inner_eq_zero_iff {s : Finset P} {area : P → ℝ}
    (harea : ∀ p ∈ s, 0 < area p) (R : P → Vec3) :
    (∀ v : P → Vec3, ∑ p ∈ s, area p * ⟪R p, v p⟫_ℝ = 0) ↔ ∀ p ∈ s, R p = 0 := by
  refine ⟨fun hweak p hp ↦ ?_, fun hR0 v ↦
    Finset.sum_eq_zero fun p hp ↦ by rw [hR0 p hp, inner_zero_left, mul_zero]⟩
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦ by
    rw [real_inner_self_eq_norm_sq]; exact mul_nonneg (harea q hq).le (sq_nonneg _)).mp (hweak R)
  have hp0 := hterms p hp; rw [real_inner_self_eq_norm_sq] at hp0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp0).resolve_left (harea p hp).ne'))

/-- **Localization of the discrete nodal-quadrature weak form to `pdStrongEOMDisc`**. -/
theorem pdStrongEOMDisc_iff_forall_weakBalance {s : Finset P} {area : P → ℝ}
    (harea : ∀ p ∈ s, 0 < area p) (rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b : P → Vec3) :
    (∀ v2D : P → Vec3, pdWeakBalanceDisc s area rho2D vDot2D T b v2D) ↔
      ∀ p ∈ s, pdStrongEOMDisc s area rho2D vDot2D T b p := by
  simp only [pdWeakBalanceDisc_iff, ← pdMomentumResidualDisc_eq_zero_iff]
  exact forall_sum_area_mul_inner_eq_zero_iff harea (pdMomentumResidualDisc s area rho2D vDot2D T b)

/-- **Discrete global balance of linear momentum**: internal peridynamic force states exert zero
net resultant force on any finite node set `s` with nodal areas `area`. -/
theorem sum_internalForce_eq_zero (s : Finset P) (area : P → ℝ) (T : P → P → Vec3) :
    ∑ p ∈ s, ∑ q ∈ s, (area p * area q) • (T p q - T q p) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  have hswap : (∑ p ∈ s, ∑ q ∈ s, (area p * area q) • T p q) =
      ∑ p ∈ s, ∑ q ∈ s, (area p * area q) • T q p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  rw [hswap, sub_self]

/-- Discrete global Newton's second law: summing `pdStrongEOMDisc` weighted by nodal areas cancels
all internal bond forces. -/
theorem sum_area_rho2D_smul_vDot2D_eq_bodyForce {s : Finset P} {area rho2D : P → ℝ}
    {vDot2D b : P → Vec3} {T : P → P → Vec3}
    (heom : ∀ p ∈ s, pdStrongEOMDisc s area rho2D vDot2D T b p) :
    ∑ p ∈ s, (area p * rho2D p) • vDot2D p = ∑ p ∈ s, (area p * rho2D p) • b p := by
  have hstep : ∑ p ∈ s, (area p * rho2D p) • vDot2D p =
      (∑ p ∈ s, ∑ q ∈ s, (area p * area q) • (T p q - T q p)) +
        ∑ p ∈ s, (area p * rho2D p) • b p := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mul_smul, heom p hp, smul_add, Finset.smul_sum, mul_smul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ (mul_smul (area p) _ _).symm)
  rw [hstep, sum_internalForce_eq_zero, zero_add]

end DiscreteShell

section MidsurfaceCont
variable {P : Type*} [MeasurableSpace P]

/-- Midsurface translational kinetic power $\dot{\mathcal{K}}^{\mathrm{tran}}_{(\mathcal{B})}$. -/
noncomputable def transKineticPower2D (μ : Measure P) (rho2D : P → ℝ) (vDot2D v2D : P → Vec3) : ℝ :=
  ∫ p, rho2D p * ⟪vDot2D p, v2D p⟫_ℝ ∂μ
theorem transKineticPower2D_def (μ : Measure P) (rho2D : P → ℝ) (vDot2D v2D : P → Vec3) :
    transKineticPower2D μ rho2D vDot2D v2D = ∫ p, rho2D p * ⟪vDot2D p, v2D p⟫_ℝ ∂μ := rfl
@[simp, grind =] theorem transKineticPower2D_zero_right (μ : Measure P) (rho2D : P → ℝ)
    (vDot2D : P → Vec3) : transKineticPower2D μ rho2D vDot2D 0 = 0 := by
  simp only [transKineticPower2D_def, Pi.zero_apply, inner_zero_right, mul_zero, integral_zero]
/-- Midsurface rotational kinetic power $\dot{\mathcal{K}}^{\mathrm{rot}}_{(\mathcal{B})}$. -/
noncomputable def rotKineticPower2D (μ : Measure P) (rho2D h : P → ℝ) (nDDot nDot : P → Vec3) : ℝ :=
  ∫ p, (rho2D p * h p ^ 2 / 12) * ⟪nDDot p, nDot p⟫_ℝ ∂μ
theorem rotKineticPower2D_def (μ : Measure P) (rho2D h : P → ℝ) (nDDot nDot : P → Vec3) :
    rotKineticPower2D μ rho2D h nDDot nDot =
      ∫ p, (rho2D p * h p ^ 2 / 12) * ⟪nDDot p, nDot p⟫_ℝ ∂μ := rfl
@[simp, grind =] theorem rotKineticPower2D_zero_right (μ : Measure P) (rho2D h : P → ℝ)
    (nDDot : P → Vec3) : rotKineticPower2D μ rho2D h nDDot 0 = 0 := by
  simp only [rotKineticPower2D_def, Pi.zero_apply, inner_zero_right, mul_zero, integral_zero]
/-- Surface-integral decomposition of the Kirchhoff--Love shell kinetic power. -/
theorem transKineticPower2D_add_rotKineticPower2D (μ : Measure P) (rho h : P → ℝ)
    (vDot2D v2D nDDot nDot : P → Vec3)
    (htrans : Integrable (fun p ↦ areaMassDensity (rho p) (h p) * ⟪vDot2D p, v2D p⟫_ℝ) μ)
    (hrot : Integrable
      (fun p ↦ (areaMassDensity (rho p) (h p) * h p ^ 2 / 12) * ⟪nDDot p, nDot p⟫_ℝ) μ) :
    transKineticPower2D μ (fun p ↦ areaMassDensity (rho p) (h p)) vDot2D v2D +
      rotKineticPower2D μ (fun p ↦ areaMassDensity (rho p) (h p)) h nDDot nDot =
        ∫ p, klKineticPowerDensity (rho p) (h p) (vDot2D p) (v2D p) (nDDot p) (nDot p) ∂μ := by
  rw [transKineticPower2D_def, rotKineticPower2D_def, ← integral_add htrans hrot]
  exact integral_congr_ae (Eventually.of_forall fun p ↦
    (klKineticPowerDensity_eq (rho p) (h p) (vDot2D p) (v2D p) (nDDot p) (nDot p)).symm)
/-- Continuous peridynamic shell linear-momentum residual at material point `p`. -/
noncomputable def pdMomentumResidualCont (μ : Measure P) (rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) : Vec3 :=
  rho2D p • vDot2D p + (∫ q, (T q p - T p q) ∂μ) - rho2D p • b p
theorem pdMomentumResidualCont_def (μ : Measure P) (rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) : pdMomentumResidualCont μ rho2D vDot2D T b p =
      rho2D p • vDot2D p + (∫ q, (T q p - T p q) ∂μ) - rho2D p • b p := rfl

/-- Continuous weak form of linear-momentum balance over `(P, μ)`. -/
def pdWeakBalanceCont (μ : Measure P) (rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b v2D : P → Vec3) : Prop :=
  ∫ p, ⟪pdMomentumResidualCont μ rho2D vDot2D T b p, v2D p⟫_ℝ ∂μ = 0
@[simp, grind =] theorem pdWeakBalanceCont_iff (μ : Measure P) (rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b v2D : P → Vec3) : pdWeakBalanceCont μ rho2D vDot2D T b v2D ↔
      ∫ p, ⟪pdMomentumResidualCont μ rho2D vDot2D T b p, v2D p⟫_ℝ ∂μ = 0 := Iff.rfl

/-- Continuous pointwise strong peridynamic equation of motion at material point `p`. -/
def pdStrongEOMCont (μ : Measure P) (rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) : Prop :=
  rho2D p • vDot2D p = (∫ q, (T p q - T q p) ∂μ) + rho2D p • b p
@[simp, grind =] theorem pdStrongEOMCont_iff (μ : Measure P) (rho2D : P → ℝ) (vDot2D : P → Vec3)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) : pdStrongEOMCont μ rho2D vDot2D T b p ↔
      rho2D p • vDot2D p = (∫ q, (T p q - T q p) ∂μ) + rho2D p • b p := Iff.rfl
@[simp, grind =] theorem pdMomentumResidualCont_eq_zero_iff (μ : Measure P) (rho2D : P → ℝ)
    (vDot2D : P → Vec3) (T : P → P → Vec3) (b : P → Vec3) (p : P) :
    pdMomentumResidualCont μ rho2D vDot2D T b p = 0 ↔ pdStrongEOMCont μ rho2D vDot2D T b p := by
  have hneg : ∫ q, (T p q - T q p) ∂μ = -∫ q, (T q p - T p q) ∂μ := by
    rw [show (fun q ↦ T p q - T q p) = fun q ↦ -(T q p - T p q) from funext fun _ ↦
      (neg_sub _ _).symm, integral_neg]
  rw [pdMomentumResidualCont_def, pdStrongEOMCont_iff, hneg, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

end MidsurfaceCont

section FubiniCont
variable {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]

/-- Continuous Fubini antisymmetrization (scalar-integrand form) for any `SFinite` measure `μ`. -/
theorem integral_inner_vel2DState_eq_integral_inner_diff (T : P → P → Vec3) (v2D : P → Vec3)
    (hTq : Integrable (Function.uncurry fun p q ↦ ⟪T p q, v2D q⟫_ℝ) (μ.prod μ))
    (hTp : Integrable (Function.uncurry fun p q ↦ ⟪T p q, v2D p⟫_ℝ) (μ.prod μ)) :
    ∫ p, ∫ q, ⟪T p q, vel2DState v2D p q⟫_ℝ ∂μ ∂μ =
      ∫ p, (∫ q, ⟪T q p - T p q, v2D p⟫_ℝ ∂μ) ∂μ := by
  have hsub1 : (∫ p, ∫ q, ⟪T p q, vel2DState v2D p q⟫_ℝ ∂μ ∂μ) =
      (∫ p, ∫ q, ⟪T p q, v2D q⟫_ℝ ∂μ ∂μ) - ∫ p, ∫ q, ⟪T p q, v2D p⟫_ℝ ∂μ ∂μ := by
    simp only [vel2DState_def, inner_sub_right]; exact integral_integral_sub hTq hTp
  have hsub2 : (∫ p, ∫ q, ⟪T q p, v2D p⟫_ℝ ∂μ ∂μ) - (∫ p, ∫ q, ⟪T p q, v2D p⟫_ℝ ∂μ ∂μ) =
      ∫ p, (∫ q, ⟪T q p - T p q, v2D p⟫_ℝ ∂μ) ∂μ := by
    simp only [inner_sub_left]; exact (integral_integral_sub hTq.swap hTp).symm
  rw [hsub1, integral_integral_swap hTq, hsub2]

/-- **Continuous Fubini antisymmetrization of midsurface peridynamic stress power**. -/
theorem strainPower2D_fubini_antisymm (T : P → P → Vec3) (v2D : P → Vec3)
    (hTq : Integrable (Function.uncurry fun p q ↦ ⟪T p q, v2D q⟫_ℝ) (μ.prod μ))
    (hTp : Integrable (Function.uncurry fun p q ↦ ⟪T p q, v2D p⟫_ℝ) (μ.prod μ))
    (hT : ∀ᵐ p ∂μ, Integrable (fun q ↦ T q p - T p q) μ) :
    ∫ p, ∫ q, ⟪T p q, vel2DState v2D p q⟫_ℝ ∂μ ∂μ =
      ∫ p, ⟪∫ q, (T q p - T p q) ∂μ, v2D p⟫_ℝ ∂μ := by
  rw [integral_inner_vel2DState_eq_integral_inner_diff T v2D hTq hTp]
  refine integral_congr_ae (hT.mono fun p hp ↦ ?_)
  simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (v2D p)] using
    (innerSL ℝ (v2D p)).integral_comp_comm hp

/-- Specialization of `strainPower2D_fubini_antisymm` when `T` is product-integrable on `P × P`. -/
theorem strainPower2D_fubini_antisymm_of_integrable (T : P → P → Vec3) (v2D : P → Vec3)
    (hT : Integrable (Function.uncurry T) (μ.prod μ))
    (hTq : Integrable (Function.uncurry fun p q ↦ ⟪T p q, v2D q⟫_ℝ) (μ.prod μ))
    (hTp : Integrable (Function.uncurry fun p q ↦ ⟪T p q, v2D p⟫_ℝ) (μ.prod μ)) :
    ∫ p, ∫ q, ⟪T p q, vel2DState v2D p q⟫_ℝ ∂μ ∂μ =
      ∫ p, ⟪∫ q, (T q p - T p q) ∂μ, v2D p⟫_ℝ ∂μ :=
  strainPower2D_fubini_antisymm T v2D hTq hTp (hT.swap.sub hT).prod_right_ae

/-- **Continuous derivation of the weak form from rate-form energy balance**. -/
theorem pdWeakBalanceCont_of_isEnergyBalanced {rho2D : P → ℝ} {vDot2D b v2D : P → Vec3}
    {TInt TRot : P → P → Vec3} {KRot : ℝ}
    (hbal : IsEnergyBalanced (transKineticPower2D μ rho2D vDot2D v2D + KRot)
      (∫ p, ∫ q, ⟪TInt p q, vel2DState v2D p q⟫_ℝ ∂μ ∂μ) (∫ p, ⟪rho2D p • b p, v2D p⟫_ℝ ∂μ))
    (hKRot : KRot = ∫ p, ⟪∫ q, (TRot q p - TRot p q) ∂μ, v2D p⟫_ℝ ∂μ)
    (hTInt_q : Integrable (Function.uncurry fun p q ↦ ⟪TInt p q, v2D q⟫_ℝ) (μ.prod μ))
    (hTInt_p : Integrable (Function.uncurry fun p q ↦ ⟪TInt p q, v2D p⟫_ℝ) (μ.prod μ))
    (hTInt_slice : ∀ᵐ p ∂μ, Integrable (fun q ↦ TInt q p - TInt p q) μ)
    (hTRot_slice : ∀ᵐ p ∂μ, Integrable (fun q ↦ TRot q p - TRot p q) μ)
    (hint_trans : Integrable (fun p ↦ rho2D p * ⟪vDot2D p, v2D p⟫_ℝ) μ)
    (hint_rot : Integrable (fun p ↦ ⟪∫ q, (TRot q p - TRot p q) ∂μ, v2D p⟫_ℝ) μ)
    (hint_int : Integrable (fun p ↦ ⟪∫ q, (TInt q p - TInt p q) ∂μ, v2D p⟫_ℝ) μ)
    (hint_supp : Integrable (fun p ↦ ⟪rho2D p • b p, v2D p⟫_ℝ) μ) :
    pdWeakBalanceCont μ rho2D vDot2D (totalForceState TInt TRot) b v2D := by
  rw [isEnergyBalanced_iff, hKRot, strainPower2D_fubini_antisymm TInt v2D hTInt_q hTInt_p
    hTInt_slice, transKineticPower2D_def] at hbal
  have htr : Integrable (fun p ↦ rho2D p * ⟪vDot2D p, v2D p⟫_ℝ +
      ⟪∫ q, (TRot q p - TRot p q) ∂μ, v2D p⟫_ℝ) μ := Integrable.add hint_trans hint_rot
  have htri : Integrable (fun p ↦ (rho2D p * ⟪vDot2D p, v2D p⟫_ℝ +
      ⟪∫ q, (TRot q p - TRot p q) ∂μ, v2D p⟫_ℝ) +
      ⟪∫ q, (TInt q p - TInt p q) ∂μ, v2D p⟫_ℝ) μ := Integrable.add htr hint_int
  rw [← integral_add hint_trans hint_rot, ← integral_add htr hint_int] at hbal
  have hzero : ∫ p, (((rho2D p * ⟪vDot2D p, v2D p⟫_ℝ +
      ⟪∫ q, (TRot q p - TRot p q) ∂μ, v2D p⟫_ℝ) +
      ⟪∫ q, (TInt q p - TInt p q) ∂μ, v2D p⟫_ℝ) - ⟪rho2D p • b p, v2D p⟫_ℝ) ∂μ = 0 := by
    rw [integral_sub htri hint_supp, hbal, sub_self]
  rw [pdWeakBalanceCont_iff, ← hzero]
  refine integral_congr_ae ((hTInt_slice.and hTRot_slice).mono fun p ⟨hi, hr⟩ ↦ ?_); dsimp only
  have htot : ∫ q, (totalForceState TInt TRot q p - totalForceState TInt TRot p q) ∂μ =
      (∫ q, (TInt q p - TInt p q) ∂μ) + ∫ q, (TRot q p - TRot p q) ∂μ := by
    simp only [totalForceState_diff]; exact integral_add hi hr
  rw [pdMomentumResidualCont_def, htot, inner_sub_left, inner_add_left, inner_add_left,
    real_inner_smul_left]; ring

/-- **Continuous global balance of linear momentum**: for any `SFinite` measure `μ` and
product-integrable force state `T`, $\int (\int (\mathbf{T}_{\langle \mathrm{P}-\mathrm{Q}\rangle} -
\mathbf{T}_{\langle \mathrm{Q}-\mathrm{P}\rangle}) \, \mathrm{dQ}) \, \mathrm{dP} = \mathbf{0}$. -/
theorem integral_internalForceDensity_eq_zero {T : P → P → Vec3}
    (hT : Integrable (Function.uncurry T) (μ.prod μ)) :
    ∫ p, (∫ q, (T p q - T q p) ∂μ) ∂μ = 0 := by
  refine (integral_integral_sub hT hT.swap).trans ?_
  dsimp only [Function.uncurry, Function.comp_apply, Prod.swap]
  rw [integral_integral_swap hT, sub_self]

/-- Integrating `pdStrongEOMCont` over `(P, μ)` eliminates internal bond forces. -/
theorem integral_rho2D_smul_vDot2D_eq_bodyForce {rho2D : P → ℝ} {vDot2D b : P → Vec3}
    {T : P → P → Vec3} (heom : ∀ᵐ p ∂μ, pdStrongEOMCont μ rho2D vDot2D T b p)
    (hT : Integrable (Function.uncurry T) (μ.prod μ))
    (hb : Integrable (fun p ↦ rho2D p • b p) μ) :
    ∫ p, rho2D p • vDot2D p ∂μ = ∫ p, rho2D p • b p ∂μ := by
  have hint_int : Integrable (fun p ↦ ∫ q, (T p q - T q p) ∂μ) μ :=
    (hT.sub hT.swap).integral_prod_left
  rw [integral_congr_ae (heom.mono fun _ hp ↦ hp), integral_add hint_int hb,
    integral_internalForceDensity_eq_zero hT, zero_add]

end FubiniCont

section TopologicalLocalization
variable {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
  {μ : Measure P} [μ.IsOpenPosMeasure] [IsFiniteMeasure μ]

/-- **Continuous topological localization**: on any topological space `P` with a finite
Borel-compatible measure `μ` satisfying `[μ.IsOpenPosMeasure]`, a continuous residual field
`R : P → Vec3` satisfies $\int \langle \mathbf{R}(p), \mathbf{v}(p) \rangle \, \mathrm{d}\mu = 0$
for all continuous `v : P → Vec3` iff `∀ p : P, R p = 0`. -/
theorem forall_continuous_integral_inner_eq_zero_iff {R : P → Vec3} (hR : Continuous R) :
    (∀ v : P → Vec3, Continuous v → ∫ p, ⟪R p, v p⟫_ℝ ∂μ = 0) ↔ ∀ p : P, R p = 0 := by
  refine ⟨fun hweak p ↦ ?_, fun hR0 v _ ↦ by simp only [hR0, inner_zero_left, integral_zero]⟩
  let v : P → Vec3 := fun q ↦ ((1 : ℝ) + ‖R q‖ ^ 2)⁻¹ • R q
  have hpos : ∀ q : P, 0 < (1 : ℝ) + ‖R q‖ ^ 2 := fun _ ↦ by positivity
  have hv_cont : Continuous v :=
    (Continuous.inv₀ (continuous_const.add (hR.norm.pow 2)) fun q ↦ (hpos q).ne').smul hR
  let g : P → ℝ := fun q ↦ ⟪R q, v q⟫_ℝ
  have hg_eq : ∀ q : P, g q = ‖R q‖ ^ 2 / ((1 : ℝ) + ‖R q‖ ^ 2) := fun q ↦ by
    dsimp only [g, v]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div]
  have hg_cont : Continuous g := hR.inner hv_cont
  have hg_nn : 0 ≤ g := fun q ↦ by rw [hg_eq q]; exact div_nonneg (sq_nonneg _) (hpos q).le
  have hg_int : Integrable g μ := Integrable.of_mem_Icc 0 1 hg_cont.measurable.aemeasurable
    (Eventually.of_forall fun q ↦ ⟨hg_nn q, by rw [hg_eq q, div_le_one (hpos q)]; linarith⟩)
  have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp (hweak v hv_cont)
  have hp0 : ‖R p‖ ^ 2 / ((1 : ℝ) + ‖R p‖ ^ 2) = 0 := by
    rw [← hg_eq p]; exact congrFun (μ.eq_of_ae_eq hae hg_cont continuous_const) p
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hp0).resolve_right (hpos p).ne'))
/-- **Localization of the continuous weak form to `pdStrongEOMCont`**. -/
theorem pdStrongEOMCont_iff_forall_continuous_weakBalance {rho2D : P → ℝ} {vDot2D : P → Vec3}
    {T : P → P → Vec3} {b : P → Vec3}
    (hR : Continuous (pdMomentumResidualCont μ rho2D vDot2D T b)) :
    (∀ v2D : P → Vec3, Continuous v2D → pdWeakBalanceCont μ rho2D vDot2D T b v2D) ↔
      ∀ p : P, pdStrongEOMCont μ rho2D vDot2D T b p := by
  simp only [pdWeakBalanceCont_iff, ← pdMomentumResidualCont_eq_zero_iff]
  exact forall_continuous_integral_inner_eq_zero_iff hR
end TopologicalLocalization

/-! ### Intended-domain continuum and discrete shell benchmarks -/

/-- Continuum benchmark on `(0, 1]` equipped with restricted Lebesgue measure, witnessing joint
satisfaction of `IsNormalizedWeight`, `strainPower2D_fubini_antisymm_of_integrable`, and
`integral_internalForceDensity_eq_zero` for a linear peridynamic bond force state. -/
theorem unitInterval_continuum_benchmark (c : ℝ) :
    let μ01 : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    let T : ℝ → ℝ → Vec3 := fun p q ↦ (c * (q - p)) • vec3Mk 1 0 0
    let v2D : ℝ → Vec3 := fun p ↦ p • vec3Mk 1 0 0
    IsNormalizedWeight μ01 (fun _ _ ↦ 1) ∧
      (∫ p, ∫ q, ⟪T p q, vel2DState v2D p q⟫_ℝ ∂μ01 ∂μ01 =
        ∫ p, ⟪∫ q, (T q p - T p q) ∂μ01, v2D p⟫_ℝ ∂μ01) ∧
      (∫ p, (∫ q, (T p q - T q p) ∂μ01) ∂μ01 = 0) := by
  intro μ01 T v2D
  have hα : IsNormalizedWeight μ01 (fun _ _ ↦ 1) := fun _ ↦ by
    simp only [μ01, integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]
  have hp_ae : ∀ᵐ p ∂μ01, p ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hp_int : Integrable (fun p : ℝ ↦ p) μ01 :=
    Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable (hp_ae.mono fun _ hp ↦ ⟨hp.1.le, hp.2⟩)
  have hp2_int : Integrable (fun p : ℝ ↦ p ^ 2) μ01 :=
    Integrable.of_mem_Icc 0 1 (measurable_id.pow_const 2).aemeasurable
      (hp_ae.mono fun p hp ↦ ⟨sq_nonneg p, by nlinarith [hp.1, hp.2]⟩)
  have hv_int : Integrable v2D μ01 := hp_int.smul_const (vec3Mk 1 0 0)
  have hT_int : Integrable (Function.uncurry T) (μ01.prod μ01) := by
    refine (((hv_int.comp_snd μ01).sub (hv_int.comp_fst μ01)).smul c).congr (Eventually.of_forall
      fun ⟨p, q⟩ ↦ ?_)
    ext i; simp only [Function.uncurry, T, v2D, Pi.smul_apply, Pi.sub_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]; ring
  have hTq_int : Integrable (Function.uncurry fun p q ↦ ⟪T p q, v2D q⟫_ℝ) (μ01.prod μ01) := by
    refine (((hp2_int.comp_snd μ01).const_mul c).sub
      ((hp_int.mul_prod hp_int).const_mul c)).congr (Eventually.of_forall fun ⟨p, q⟩ ↦ ?_)
    simp only [Function.uncurry, T, v2D, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right,
      inner_vec3Mk]; ring
  have hTp_int : Integrable (Function.uncurry fun p q ↦ ⟪T p q, v2D p⟫_ℝ) (μ01.prod μ01) := by
    refine (((hp_int.mul_prod hp_int).const_mul c).sub
      ((hp2_int.comp_fst μ01).const_mul c)).congr (Eventually.of_forall fun ⟨p, q⟩ ↦ ?_)
    simp only [Function.uncurry, T, v2D, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right,
      inner_vec3Mk]; ring
  exact ⟨hα, strainPower2D_fubini_antisymm_of_integrable T v2D hT_int hTq_int hTp_int,
    integral_internalForceDensity_eq_zero hT_int⟩

/-- Concrete spring-like bond force state on the 4-point planar shell stencil `planarStencil`,
witnessing discrete weak/strong localization and global momentum balance. -/
theorem planarStencil_equilibrium_benchmark (c rho0 h0 : ℝ) (hrho0 : 0 < rho0) (hh0 : 0 < h0) :
    let T : Fin 4 → Fin 4 → Vec3 := fun p q ↦ c • (planarStencil q - planarStencil p)
    let area : Fin 4 → ℝ := fun _ ↦ 1
    let rho2D : Fin 4 → ℝ := fun _ ↦ areaMassDensity rho0 h0
    0 < areaMassDensity rho0 h0 ∧
      (∀ p ∈ (Finset.univ : Finset (Fin 4)), pdStrongEOMDisc Finset.univ area rho2D 0 T
        (fun q ↦ (8 * c / areaMassDensity rho0 h0) • planarStencil q) p) ∧
      (∀ v2D : Fin 4 → Vec3, pdWeakBalanceDisc Finset.univ area rho2D 0 T
        (fun q ↦ (8 * c / areaMassDensity rho0 h0) • planarStencil q) v2D) ∧
      ∑ p : Fin 4, ∑ q : Fin 4, (area p * area q) • (T p q - T q p) = 0 := by
  intro T area rho2D
  have hrho2D_pos : 0 < areaMassDensity rho0 h0 := areaMassDensity_pos hrho0 hh0
  have harea : ∀ p ∈ (Finset.univ : Finset (Fin 4)), 0 < area p := fun _ _ ↦ zero_lt_one
  have hsum_q : ∀ p : Fin 4,
      ∑ q : Fin 4, area q • (T p q - T q p) = (-8 * c) • planarStencil p := fun p ↦ by
    have hcenter := sum_sub_neighborhoodCenter (Finset.univ_nonempty (α := Fin 4)) planarStencil
    rw [neighborhoodCenter_planarStencil] at hcenter; simp only [sub_zero] at hcenter
    have hterm : ∀ q : Fin 4, area q • (T p q - T q p) =
        (2 * c) • planarStencil q - (2 * c) • planarStencil p := fun q ↦ by
      ext i; simp only [area, T, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hcard : ∑ _q : Fin 4, (2 * c) • planarStencil p = (8 * c) • planarStencil p := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]; exact congrArg (· • planarStencil p) (by norm_num; ring)
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hcenter, smul_zero, hcard, zero_sub, ← neg_smul, neg_mul]
  have hstrong : ∀ p ∈ (Finset.univ : Finset (Fin 4)), pdStrongEOMDisc Finset.univ area rho2D 0 T
      (fun q ↦ (8 * c / areaMassDensity rho0 h0) • planarStencil q) p := fun p _ ↦ by
    rw [pdStrongEOMDisc_iff, hsum_q p]; dsimp only [rho2D, Pi.zero_apply]
    rw [smul_zero, smul_smul, mul_div_cancel₀ _ hrho2D_pos.ne', ← add_smul]
    simp only [neg_mul, neg_add_cancel, zero_smul]
  exact ⟨hrho2D_pos, hstrong,
    (pdStrongEOMDisc_iff_forall_weakBalance harea rho2D 0 T _).mpr hstrong,
    sum_internalForce_eq_zero Finset.univ area T⟩

end Papers.arxiv_2107_13062
