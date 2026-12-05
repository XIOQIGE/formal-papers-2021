module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Kou, Aurelio Hurtado-de-Mendoza,
   Saumitra Joshi, Soledad Le Clainche, Esteban Ferrer, "Eigensolution analysis of immersed
   boundary method based on volume penalization: applications to high-order schemes",
   arXiv:2107.10155 (v1), https://arxiv.org/abs/2107.10155, DOI:
   https://doi.org/10.1016/j.jcp.2021.110817. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2107_10155.BlochGlobalOperator

import Mathlib.Topology.Order.IntermediateValue

/-!
# Fully-Discrete RK3 Eigensolution Analysis and Critical Penalization Stability (`arxiv-2107.10155`)

Formalization of Sections 3.4 and 4.1 (Eqs. (22)–(24)) of Jiaqing Kou, Aurelio Hurtado-de-Mendoza,
Saumitra Joshi, Soledad Le Clainche, and Esteban Ferrer, *Eigensolution analysis of immersed
boundary method based on volume penalization: applications to high-order schemes*
(`arXiv:2107.10155v1`, `ms.tex`, lines 408–485 and 487–536).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10155`:

* **Three-stage third-order explicit Runge–Kutta (RK3) amplification operator (Section 3.4,
  Eq. (22))**: `rk3AmplificationMatrix`, `rk3StabilityPoly`, `rk3StabilityPolyReal`,
  `rk3StabilityPoly_ofReal`, `rk3AmplificationMatrix_zero_dt`,
  `rk3AmplificationMatrix_mulVec_of_eigenvector`,
  `explicitRK3_stageOut_linear_eq_rk3AmplificationMatrix`,
  `shuOsherRK3_linear_eq_rk3AmplificationMatrix`.
* **Fully-discrete modified wavenumber and spectral stability equivalence (Section 3.4, Eq. (23))**:
  `fullyDiscreteModifiedFrequency`, `fullyDiscreteModifiedWavenumber`,
  `exp_neg_I_mul_fullyDiscreteModifiedFrequency`, `fullyDiscreteModifiedWavenumber_re_eq`,
  `fullyDiscreteModifiedWavenumber_im_eq`, `fullyDiscreteModifiedWavenumber_im_le_zero_iff`,
  `fullyDiscreteModifiedWavenumber_im_pos_iff`.
* **CFL number definition and Section 4.1 time-step benchmark (Section 3.4, Eq. (24))**:
  `cflNumber`, `timeStepOfCFL`, `cflNumber_timeStepOfCFL`, `timeStepOfCFL_cflNumber`,
  `witness_cfl_benchmark_P3`.
* **RK3 real stability interval and critical penalization parameter bounds
  `0.4 Δt < η_critical < 0.5 Δt` (Sections 3.4 & 4.1)**:
  `rk3RealCharPoly`, `strictMono_rk3RealCharPoly`, `rk3StabilityPolyReal_neg_abs_le_one_iff`,
  `rk3StabilityPolyReal_neg_abs_lt_one_iff`, `existsUnique_rk3_critical_root`,
  `rk3_pure_solid_mode_stable_at_half_dt`, `rk3_solid_mode_critical_bounds`.

## Source correspondence

* `ms.tex` (`arXiv:2107.10155v1`):
  - Eq. (22) (three-stage third-order Runge–Kutta amplification matrix `A`, lines 410–412):
    `rk3AmplificationMatrix`, `rk3StabilityPoly`, `rk3StabilityPolyReal`,
    `rk3AmplificationMatrix_mulVec_of_eigenvector`,
    `explicitRK3_stageOut_linear_eq_rk3AmplificationMatrix`,
    `shuOsherRK3_linear_eq_rk3AmplificationMatrix`.
  - Eq. (23) (fully-discrete modified wavenumber `k*_m = (i ln λ_m) / (c Δt)`, lines 414–418):
    `fullyDiscreteModifiedFrequency`, `fullyDiscreteModifiedWavenumber`,
    `exp_neg_I_mul_fullyDiscreteModifiedFrequency`, `fullyDiscreteModifiedWavenumber_re_eq`,
    `fullyDiscreteModifiedWavenumber_im_eq`, `fullyDiscreteModifiedWavenumber_im_le_zero_iff`,
    `fullyDiscreteModifiedWavenumber_im_pos_iff`.
  - Eq. (24) (CFL number `CFL = c Δt (2P + 1) / h`, lines 421–423 & 513):
    `cflNumber`, `timeStepOfCFL`, `cflNumber_timeStepOfCFL`, `timeStepOfCFL_cflNumber`,
    `witness_cfl_benchmark_P3`.
  - Critical penalization parameter bounds `0.4 Δt < η_critical < 0.5 Δt` and CFL monotonicity
    (lines 443, 484, 513): `rk3RealCharPoly`, `strictMono_rk3RealCharPoly`,
    `rk3StabilityPolyReal_neg_abs_le_one_iff`, `existsUnique_rk3_critical_root`,
    `rk3_pure_solid_mode_stable_at_half_dt`, `rk3_solid_mode_critical_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2107_10155

/-! ### 1. Explicit Three-Stage Third-Order Runge–Kutta (RK3) Amplification Operator -/

section RK3Operator

/-- Three-stage, third-order explicit Runge–Kutta (RK3) stability polynomial
`R₃(z) = 1 + z + (1 / 2) z² + (1 / 6) z³` on `ℂ`. -/
noncomputable def rk3StabilityPoly (z : ℂ) : ℂ :=
  1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3

/-- Definitional equality for `rk3StabilityPoly`. -/
theorem rk3StabilityPoly_def :
    rk3StabilityPoly = fun z : ℂ ↦ 1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3 := rfl

/-- Pointwise evaluation formula for `rk3StabilityPoly`. -/
@[simp, grind =]
theorem rk3StabilityPoly_apply (z : ℂ) :
    rk3StabilityPoly z = 1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3 := rfl

/-- Real-valued RK3 stability polynomial `R₃(x) = 1 + x + (1 / 2) x² + (1 / 6) x³` on `ℝ`. -/
noncomputable def rk3StabilityPolyReal (x : ℝ) : ℝ :=
  1 + x + (1 / 2 : ℝ) * x ^ 2 + (1 / 6 : ℝ) * x ^ 3

/-- Definitional equality for `rk3StabilityPolyReal`. -/
theorem rk3StabilityPolyReal_def :
    rk3StabilityPolyReal = fun x : ℝ ↦ 1 + x + (1 / 2 : ℝ) * x ^ 2 + (1 / 6 : ℝ) * x ^ 3 := rfl

/-- Pointwise evaluation formula for `rk3StabilityPolyReal`. -/
@[simp, grind =]
theorem rk3StabilityPolyReal_apply (x : ℝ) :
    rk3StabilityPolyReal x = 1 + x + (1 / 2 : ℝ) * x ^ 2 + (1 / 6 : ℝ) * x ^ 3 := rfl

/-- Compatibility of `rk3StabilityPoly` and `rk3StabilityPolyReal` on real arguments. -/
theorem rk3StabilityPoly_ofReal (x : ℝ) :
    rk3StabilityPoly (x : ℂ) = (rk3StabilityPolyReal x : ℂ) := by
  rw [rk3StabilityPoly_apply, rk3StabilityPolyReal_apply]
  push_cast
  ring

/-- Fully-discrete three-stage, third-order explicit Runge–Kutta amplification matrix
`A = I + Δt M + (1 / 2) (Δt M)² + (1 / 6) (Δt M)³`. -/
noncomputable def rk3AmplificationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 + (dt : ℂ) • M + ((1 / 2 : ℝ) : ℂ) • ((dt : ℂ) • M) ^ 2 +
    ((1 / 6 : ℝ) : ℂ) • ((dt : ℂ) • M) ^ 3

/-- Definitional equality for `rk3AmplificationMatrix`. -/
theorem rk3AmplificationMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (M : Matrix ι ι ℂ) :
    rk3AmplificationMatrix dt M =
      1 + (dt : ℂ) • M + ((1 / 2 : ℝ) : ℂ) • ((dt : ℂ) • M) ^ 2 +
        ((1 / 6 : ℝ) : ℂ) • ((dt : ℂ) • M) ^ 3 := rfl

/-- Pointwise evaluation formula for `rk3AmplificationMatrix`. -/
@[simp, grind =]
theorem rk3AmplificationMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (M : Matrix ι ι ℂ) :
    rk3AmplificationMatrix dt M =
      1 + (dt : ℂ) • M + ((1 / 2 : ℝ) : ℂ) • ((dt : ℂ) • M) ^ 2 +
        ((1 / 6 : ℝ) : ℂ) • ((dt : ℂ) • M) ^ 3 := rfl

/-- At zero time step `Δt = 0`, the RK3 amplification matrix equals the identity `1`. -/
theorem rk3AmplificationMatrix_zero_dt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    rk3AmplificationMatrix 0 M = 1 := by
  simp [rk3AmplificationMatrix_apply]

/-- Spectral mapping property of RK3: every eigenpair `(lam, v)` of the semi-discrete operator `M`
is an eigenpair of `rk3AmplificationMatrix dt M` with amplification factor `R₃(Δt * lam)`. -/
theorem rk3AmplificationMatrix_mulVec_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (M : Matrix ι ι ℂ) {v : ι → ℂ} {lam : ℂ}
    (hEig : M *ᵥ v = lam • v) :
    rk3AmplificationMatrix dt M *ᵥ v = rk3StabilityPoly ((dt : ℂ) * lam) • v := by
  set B : Matrix ι ι ℂ := (dt : ℂ) • M
  set z : ℂ := (dt : ℂ) * lam
  have hB1 : B *ᵥ v = z • v := by
    rw [Matrix.smul_mulVec, hEig, smul_smul]
  have hB2 : (B ^ 2) *ᵥ v = (z ^ 2) • v := by
    rw [sq, ← Matrix.mulVec_mulVec, hB1, Matrix.mulVec_smul, hB1, smul_smul, sq]
  have hB3 : (B ^ 3) *ᵥ v = (z ^ 3) • v := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hB2, Matrix.mulVec_smul, hB1, smul_smul, ← pow_succ]
  rw [rk3AmplificationMatrix_apply, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, hB1, Matrix.smul_mulVec, hB2, Matrix.smul_mulVec, hB3, smul_smul, smul_smul,
    rk3StabilityPoly_apply]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Every explicit, node-consistent, third-order 3-stage Runge–Kutta `ButcherTableau 3` applied to
the linear semi-discrete system `u' = M u` advances `u₀` by `rk3AmplificationMatrix dt M *ᵥ u₀`. -/
theorem explicitRK3_stageOut_linear_eq_rk3AmplificationMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ButcherTableau 3} (hExp : T.IsExplicit) (hNode : T.IsNodeConsistent)
    (hOrd : T.IsOrderThree) (dt : ℝ) (M : Matrix ι ι ℂ) (u₀ : ι → ℂ)
    {Y : Fin 3 → ι → ℂ} (hStage : T.IsStageSolution (fun u ↦ M *ᵥ u) dt u₀ Y) :
    T.stageOut (fun u ↦ M *ᵥ u) dt u₀ Y = rk3AmplificationMatrix dt M *ᵥ u₀ := by
  have h00 : T.matrix 0 0 = 0 := hExp 0 0 (by decide)
  have h01 : T.matrix 0 1 = 0 := hExp 0 1 (by decide)
  have h02 : T.matrix 0 2 = 0 := hExp 0 2 (by decide)
  have h11 : T.matrix 1 1 = 0 := hExp 1 1 (by decide)
  have h12 : T.matrix 1 2 = 0 := hExp 1 2 (by decide)
  have h22 : T.matrix 2 2 = 0 := hExp 2 2 (by decide)
  have hc0 : T.nodes 0 = 0 := by
    have h := hNode 0
    rw [Fin.sum_univ_three, h00, h01, h02] at h
    linarith
  have hc1 : T.nodes 1 = T.matrix 1 0 := by
    have h := hNode 1
    rw [Fin.sum_univ_three, h11, h12] at h
    linarith
  have hc2 : T.nodes 2 = T.matrix 2 0 + T.matrix 2 1 := by
    have h := hNode 2
    rw [Fin.sum_univ_three, h22] at h
    linarith
  have hb1 : T.weights 0 + T.weights 1 + T.weights 2 = 1 := by
    have h := ButcherTableau.isOrderOne_iff.mp hOrd.isOrderOne
    rwa [Fin.sum_univ_three] at h
  have hb2 : T.weights 1 * T.matrix 1 0 +
      T.weights 2 * (T.matrix 2 0 + T.matrix 2 1) = 1 / 2 := by
    have h := (ButcherTableau.isOrderTwo_iff.mp hOrd.isOrderTwo).2
    rw [Fin.sum_univ_three, hc0, hc1, hc2] at h
    linarith
  have hb3 : T.weights 2 * T.matrix 2 1 * T.matrix 1 0 = 1 / 6 := by
    have h := (ButcherTableau.isOrderThree_iff.mp hOrd).2.2
    simp only [Fin.sum_univ_three, hc0, hc1, h01, h02, h11, h12, h22] at h
    linarith
  have hS := ButcherTableau.isStageSolution_iff_forall.mp hStage
  have hY0 : Y 0 = u₀ := by
    have h := (hS 0).symm
    rw [Fin.sum_univ_three, h00, h01, h02] at h
    simpa using h
  have hY1 : Y 1 = u₀ + (dt * T.matrix 1 0) • (M *ᵥ u₀) := by
    have h := (hS 1).symm
    rw [Fin.sum_univ_three, hY0, h11, h12] at h
    simpa [smul_smul] using h
  have hMY1 : M *ᵥ Y 1 = M *ᵥ u₀ + (dt * T.matrix 1 0) • (M *ᵥ (M *ᵥ u₀)) := by
    rw [hY1, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hY2 : Y 2 = u₀ + (dt * (T.matrix 2 0 + T.matrix 2 1)) • (M *ᵥ u₀) +
      (dt ^ 2 * T.matrix 2 1 * T.matrix 1 0) • (M *ᵥ (M *ᵥ u₀)) := by
    have h := (hS 2).symm
    rw [Fin.sum_univ_three, hY0, hMY1, h22, zero_smul, add_zero] at h
    rw [h]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hMY2 : M *ᵥ Y 2 = M *ᵥ u₀ + (dt * (T.matrix 2 0 + T.matrix 2 1)) • (M *ᵥ (M *ᵥ u₀)) +
      (dt ^ 2 * T.matrix 2 1 * T.matrix 1 0) • (M *ᵥ (M *ᵥ (M *ᵥ u₀))) := by
    rw [hY2, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hB2 : (((dt : ℂ) • M) ^ 2) *ᵥ u₀ = (dt ^ 2 : ℝ) • (M *ᵥ (M *ᵥ u₀)) := by
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have hB3 : (((dt : ℂ) • M) ^ 3) *ᵥ u₀ = (dt ^ 3 : ℝ) • (M *ᵥ (M *ᵥ (M *ᵥ u₀))) := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hB2, Matrix.smul_mulVec, Matrix.mulVec_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_three, hY0, hMY1, hMY2,
    rk3AmplificationMatrix_apply, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hB2, Matrix.smul_mulVec, hB3]
  have hb1c : (T.weights 0 : ℂ) + (T.weights 1 : ℂ) + (T.weights 2 : ℂ) = 1 := by
    have hc := congrArg Complex.ofReal hb1
    push_cast at hc
    exact hc
  have hb2c : (T.weights 1 : ℂ) * (T.matrix 1 0 : ℂ) +
      (T.weights 2 : ℂ) * ((T.matrix 2 0 : ℂ) + (T.matrix 2 1 : ℂ)) = 1 / 2 := by
    have hc := congrArg Complex.ofReal hb2
    push_cast at hc
    exact hc
  have hb3c : (T.weights 2 : ℂ) * (T.matrix 2 1 : ℂ) * (T.matrix 1 0 : ℂ) = 1 / 6 := by
    have hc := congrArg Complex.ofReal hb3
    push_cast at hc
    exact hc
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination
    (dt : ℂ) * (M *ᵥ u₀) i * hb1c +
    (dt : ℂ) ^ 2 * (M *ᵥ (M *ᵥ u₀)) i * hb2c +
    (dt : ℂ) ^ 3 * (M *ᵥ (M *ᵥ (M *ᵥ u₀))) i * hb3c

/-- Specialization to the 3-stage, 3rd-order Shu–Osher Runge–Kutta scheme (`shuOsherStages` with
`shuOsherRK3Alpha`, `shuOsherRK3Beta`): one time step of `u' = M u` equals
`rk3AmplificationMatrix dt M *ᵥ u₀`. -/
theorem shuOsherRK3_linear_eq_rk3AmplificationMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (M : Matrix ι ι ℂ) (u₀ : ι → ℂ) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun u ↦ M *ᵥ u) dt u₀ 3 =
      rk3AmplificationMatrix dt M *ᵥ u₀ := by
  rw [shuOsherStages_three_eq_stageOut]
  exact explicitRK3_stageOut_linear_eq_rk3AmplificationMatrix
    shuOsherRK3Tableau_isExplicit shuOsherRK3Tableau_isNodeConsistent
    shuOsherRK3Tableau_isOrderThree dt M u₀
    (shuOsherRK3Tableau_isStageSolution (fun u ↦ M *ᵥ u) dt u₀)

end RK3Operator

/-! ### 2. Fully-Discrete Modified Wavenumber and Spectral Stability (Section 3.4, Eq. (23)) -/

section FullyDiscreteWavenumber

/-- Fully-discrete modified complex angular frequency `ω*_m = (i ln λ_m) / Δt` associated with
amplification eigenvalue `λ_m = exp(-i ω*_m Δt)`. -/
noncomputable def fullyDiscreteModifiedFrequency (dt : ℝ) (lam : ℂ) : ℂ :=
  Complex.I * Complex.log lam / (dt : ℂ)

/-- Definitional equality for `fullyDiscreteModifiedFrequency`. -/
theorem fullyDiscreteModifiedFrequency_def (dt : ℝ) :
    fullyDiscreteModifiedFrequency dt = fun lam : ℂ ↦ Complex.I * Complex.log lam / (dt : ℂ) := rfl

/-- Pointwise evaluation formula for `fullyDiscreteModifiedFrequency`. -/
@[simp, grind =]
theorem fullyDiscreteModifiedFrequency_apply (dt : ℝ) (lam : ℂ) :
    fullyDiscreteModifiedFrequency dt lam = Complex.I * Complex.log lam / (dt : ℂ) := rfl

/-- Fully-discrete modified complex wavenumber `k*_m = ω*_m / c = (i ln λ_m) / (c Δt)`. -/
noncomputable def fullyDiscreteModifiedWavenumber (c dt : ℝ) (lam : ℂ) : ℂ :=
  fullyDiscreteModifiedFrequency dt lam / (c : ℂ)

/-- Definitional equality for `fullyDiscreteModifiedWavenumber`. -/
theorem fullyDiscreteModifiedWavenumber_def (c dt : ℝ) :
    fullyDiscreteModifiedWavenumber c dt =
      fun lam : ℂ ↦ fullyDiscreteModifiedFrequency dt lam / (c : ℂ) := rfl

/-- Pointwise evaluation formula for `fullyDiscreteModifiedWavenumber`. -/
@[simp, grind =]
theorem fullyDiscreteModifiedWavenumber_apply (c dt : ℝ) (lam : ℂ) :
    fullyDiscreteModifiedWavenumber c dt lam =
      fullyDiscreteModifiedFrequency dt lam / (c : ℂ) := rfl

/-- Exponential recovery `exp(-i ω*_m Δt) = λ_m` for nonzero time step `Δt ≠ 0` and nonzero
amplification eigenvalue `λ_m ≠ 0`. -/
theorem exp_neg_I_mul_fullyDiscreteModifiedFrequency {dt : ℝ} (hdt : dt ≠ 0)
    {lam : ℂ} (hlam : lam ≠ 0) :
    Complex.exp (-Complex.I * fullyDiscreteModifiedFrequency dt lam * (dt : ℂ)) = lam := by
  have hdtc : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have harg :
      -Complex.I * fullyDiscreteModifiedFrequency dt lam * (dt : ℂ) = Complex.log lam := by
    rw [fullyDiscreteModifiedFrequency_apply]
    calc
      -Complex.I * (Complex.I * Complex.log lam / (dt : ℂ)) * (dt : ℂ)
        = (-(Complex.I * Complex.I)) * Complex.log lam * ((dt : ℂ) / (dt : ℂ)) := by ring
      _ = 1 * Complex.log lam * 1 := by simp [div_self hdtc]
      _ = Complex.log lam := by ring
  rw [harg, Complex.exp_log hlam]

/-- Real part of `fullyDiscreteModifiedWavenumber`:
`Re(k*_m) = Re(ω*_m) / c = Re(i ln λ_m) / (c Δt)`. -/
theorem fullyDiscreteModifiedWavenumber_re_eq (c dt : ℝ) (lam : ℂ) :
    (fullyDiscreteModifiedWavenumber c dt lam).re =
        (fullyDiscreteModifiedFrequency dt lam).re / c ∧
      (fullyDiscreteModifiedWavenumber c dt lam).re =
        (Complex.I * Complex.log lam).re / (c * dt) := by
  have hre1 :
      (fullyDiscreteModifiedWavenumber c dt lam).re =
        (fullyDiscreteModifiedFrequency dt lam).re / c := by
    rw [fullyDiscreteModifiedWavenumber_apply, Complex.div_ofReal_re]
  have hfreq :
      (fullyDiscreteModifiedFrequency dt lam).re = (Complex.I * Complex.log lam).re / dt := by
    rw [fullyDiscreteModifiedFrequency_apply, Complex.div_ofReal_re]
  have hre2 :
      (fullyDiscreteModifiedWavenumber c dt lam).re =
        (Complex.I * Complex.log lam).re / (c * dt) := by
    rw [hre1, hfreq, div_div, mul_comm dt c]
  exact ⟨hre1, hre2⟩

/-- Imaginary part of `fullyDiscreteModifiedWavenumber`:
`Im(k*_m) = Im(ω*_m) / c = Im(i ln λ_m) / (c Δt) = ln ‖λ_m‖ / (c Δt)`. -/
theorem fullyDiscreteModifiedWavenumber_im_eq (c dt : ℝ) (lam : ℂ) :
    (fullyDiscreteModifiedWavenumber c dt lam).im =
        (fullyDiscreteModifiedFrequency dt lam).im / c ∧
      (fullyDiscreteModifiedWavenumber c dt lam).im =
        (Complex.I * Complex.log lam).im / (c * dt) ∧
      (fullyDiscreteModifiedWavenumber c dt lam).im = Real.log ‖lam‖ / (c * dt) := by
  have him1 :
      (fullyDiscreteModifiedWavenumber c dt lam).im =
        (fullyDiscreteModifiedFrequency dt lam).im / c := by
    rw [fullyDiscreteModifiedWavenumber_apply, Complex.div_ofReal_im]
  have hfreq :
      (fullyDiscreteModifiedFrequency dt lam).im = (Complex.I * Complex.log lam).im / dt := by
    rw [fullyDiscreteModifiedFrequency_apply, Complex.div_ofReal_im]
  have him2 :
      (fullyDiscreteModifiedWavenumber c dt lam).im =
        (Complex.I * Complex.log lam).im / (c * dt) := by
    rw [him1, hfreq, div_div, mul_comm dt c]
  have him_log : (Complex.I * Complex.log lam).im = Real.log ‖lam‖ := by
    simp [Complex.log_re]
  exact ⟨him1, him2, him2.trans (by rw [him_log])⟩

/-- Fully-discrete modal stability equivalence (`0 < c`, `0 < Δt`):
`Im(k*_m) ≤ 0 ↔ ‖λ_m‖ ≤ 1`. -/
theorem fullyDiscreteModifiedWavenumber_im_le_zero_iff {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (lam : ℂ) :
    (fullyDiscreteModifiedWavenumber c dt lam).im ≤ 0 ↔ ‖lam‖ ≤ 1 := by
  have hcdt : 0 < c * dt := mul_pos hc hdt
  rw [(fullyDiscreteModifiedWavenumber_im_eq c dt lam).2.2, div_nonpos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact (Real.log_nonpos_iff (norm_nonneg lam)).mp h1
  · intro hle
    exact Or.inr ⟨(Real.log_nonpos_iff (norm_nonneg lam)).mpr hle, hcdt.le⟩

/-- Fully-discrete modal instability equivalence (`0 < c`, `0 < Δt`):
`0 < Im(k*_m) ↔ 1 < ‖λ_m‖`. -/
theorem fullyDiscreteModifiedWavenumber_im_pos_iff {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (lam : ℂ) :
    0 < (fullyDiscreteModifiedWavenumber c dt lam).im ↔ 1 < ‖lam‖ := by
  have hcdt : 0 < c * dt := mul_pos hc hdt
  rw [(fullyDiscreteModifiedWavenumber_im_eq c dt lam).2.2, div_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact (Real.log_pos_iff (norm_nonneg lam)).mp h1
    · linarith
  · intro hgt
    exact Or.inl ⟨(Real.log_pos_iff (norm_nonneg lam)).mpr hgt, hcdt⟩

end FullyDiscreteWavenumber

/-! ### 3. CFL Number Definition and Time-Step Benchmark -/

section CFLNumber

/-- Courant–Friedrichs–Lewy (CFL) number `CFL = c * Δt * (2P + 1) / h`. -/
noncomputable def cflNumber (c dt h : ℝ) (P : ℕ) : ℝ :=
  c * dt * (2 * (P : ℝ) + 1) / h

/-- Definitional equality for `cflNumber`. -/
theorem cflNumber_def (c dt h : ℝ) (P : ℕ) :
    cflNumber c dt h P = c * dt * (2 * (P : ℝ) + 1) / h := rfl

/-- Pointwise evaluation formula for `cflNumber`. -/
@[simp, grind =]
theorem cflNumber_apply (c dt h : ℝ) (P : ℕ) :
    cflNumber c dt h P = c * dt * (2 * (P : ℝ) + 1) / h := rfl

/-- Time step `Δt = CFL * h / (c * (2P + 1))` determined from a target CFL number. -/
noncomputable def timeStepOfCFL (cfl c h : ℝ) (P : ℕ) : ℝ :=
  cfl * h / (c * (2 * (P : ℝ) + 1))

/-- Definitional equality for `timeStepOfCFL`. -/
theorem timeStepOfCFL_def (cfl c h : ℝ) (P : ℕ) :
    timeStepOfCFL cfl c h P = cfl * h / (c * (2 * (P : ℝ) + 1)) := rfl

/-- Pointwise evaluation formula for `timeStepOfCFL`. -/
@[simp, grind =]
theorem timeStepOfCFL_apply (cfl c h : ℝ) (P : ℕ) :
    timeStepOfCFL cfl c h P = cfl * h / (c * (2 * (P : ℝ) + 1)) := rfl

/-- Recovering `cfl` from `timeStepOfCFL cfl c h P` when `c ≠ 0` and `h ≠ 0`. -/
theorem cflNumber_timeStepOfCFL {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) (P : ℕ) (cfl : ℝ) :
    cflNumber c (timeStepOfCFL cfl c h P) h P = cfl := by
  have hP : 2 * (P : ℝ) + 1 ≠ 0 := by positivity
  rw [cflNumber_apply, timeStepOfCFL_apply]
  field_simp [hc, hh, hP]

/-- Recovering `dt` from `cflNumber c dt h P` when `c ≠ 0` and `h ≠ 0`. -/
theorem timeStepOfCFL_cflNumber {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) (P : ℕ) (dt : ℝ) :
    timeStepOfCFL (cflNumber c dt h P) c h P = dt := by
  have hP : 2 * (P : ℝ) + 1 ≠ 0 := by positivity
  rw [timeStepOfCFL_apply, cflNumber_apply]
  field_simp [hc, hh, hP]

/-- Verified CFL time-step benchmark (`N = 40`, `h = 2 / 40 = 0.05`, `c = 1`, `P = 3`,
`CFL_max = 0.91`): CFL fractions `0.1`, `0.5`, and `0.7` of `CFL_max` yield exact time steps
`Δt = 6.5e-4`, `0.00325`, and `0.00455`. -/
theorem witness_cfl_benchmark_P3 :
    let h : ℝ := 2 / 40
    let cflMax : ℝ := 0.91
    timeStepOfCFL (0.1 * cflMax) 1 h 3 = 6.5e-4 ∧
      timeStepOfCFL (0.5 * cflMax) 1 h 3 = 0.00325 ∧
      timeStepOfCFL (0.7 * cflMax) 1 h 3 = 0.00455 := by
  intro h cflMax
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [timeStepOfCFL_apply]
    norm_num [h, cflMax]

end CFLNumber

/-! ### 4. RK3 Real Stability Interval and Critical Penalization Parameter Bounds -/

section CriticalPenalization

/-- Characteristic cubic `p(x) = x³ - 3x² + 6x - 12` governing the negative-real stability
threshold of the explicit 3-stage, 3rd-order Runge–Kutta method (`R₃(-x) = -1`). -/
def rk3RealCharPoly (x : ℝ) : ℝ :=
  x ^ 3 - 3 * x ^ 2 + 6 * x - 12

/-- Definitional equality for `rk3RealCharPoly`. -/
theorem rk3RealCharPoly_def :
    rk3RealCharPoly = fun x : ℝ ↦ x ^ 3 - 3 * x ^ 2 + 6 * x - 12 := rfl

/-- Pointwise evaluation formula for `rk3RealCharPoly`. -/
@[simp, grind =]
theorem rk3RealCharPoly_apply (x : ℝ) :
    rk3RealCharPoly x = x ^ 3 - 3 * x ^ 2 + 6 * x - 12 := rfl

/-- `rk3RealCharPoly` is strictly increasing on all of `ℝ` because its derivative
`3(x - 1)² + 3` is strictly positive everywhere. -/
theorem strictMono_rk3RealCharPoly : StrictMono rk3RealCharPoly := by
  intro a b hab
  rw [rk3RealCharPoly_apply, rk3RealCharPoly_apply]
  have hdiff :
      (b ^ 3 - 3 * b ^ 2 + 6 * b - 12) - (a ^ 3 - 3 * a ^ 2 + 6 * a - 12) =
        (b - a) * ((b - 1) ^ 2 + (b - 1) * (a - 1) + (a - 1) ^ 2 + 3) := by ring
  have hquad : 0 < (b - 1) ^ 2 + (b - 1) * (a - 1) + (a - 1) ^ 2 + 3 := by
    nlinarith [sq_nonneg ((b - 1) + (a - 1) / 2), sq_nonneg (a - 1)]
  have hpos : 0 < (b - a) * ((b - 1) ^ 2 + (b - 1) * (a - 1) + (a - 1) ^ 2 + 3) :=
    mul_pos (sub_pos.mpr hab) hquad
  linarith

/-- Upper bound `rk3StabilityPolyReal (-x) ≤ 1` for every `0 ≤ x`. -/
theorem rk3StabilityPolyReal_neg_le_one {x : ℝ} (hx : 0 ≤ x) :
    rk3StabilityPolyReal (-x) ≤ 1 := by
  rw [rk3StabilityPolyReal_apply]
  have hfac :
      1 - (1 + (-x) + (1 / 2 : ℝ) * (-x) ^ 2 + (1 / 6 : ℝ) * (-x) ^ 3) =
        x * ((x - 3 / 2) ^ 2 / 6 + 5 / 8) := by ring
  have hquad : 0 < (x - 3 / 2) ^ 2 / 6 + 5 / 8 := by positivity
  have hnonneg : 0 ≤ x * ((x - 3 / 2) ^ 2 / 6 + 5 / 8) := mul_nonneg hx hquad.le
  linarith

/-- Strict upper bound `rk3StabilityPolyReal (-x) < 1` for every `0 < x`. -/
theorem rk3StabilityPolyReal_neg_lt_one {x : ℝ} (hx : 0 < x) :
    rk3StabilityPolyReal (-x) < 1 := by
  rw [rk3StabilityPolyReal_apply]
  have hfac :
      1 - (1 + (-x) + (1 / 2 : ℝ) * (-x) ^ 2 + (1 / 6 : ℝ) * (-x) ^ 3) =
        x * ((x - 3 / 2) ^ 2 / 6 + 5 / 8) := by ring
  have hquad : 0 < (x - 3 / 2) ^ 2 / 6 + 5 / 8 := by positivity
  have hpos : 0 < x * ((x - 3 / 2) ^ 2 / 6 + 5 / 8) := mul_pos hx hquad
  linarith

/-- Exact identity `rk3StabilityPolyReal (-x) + 1 = -rk3RealCharPoly x / 6`. -/
theorem rk3StabilityPolyReal_neg_add_one (x : ℝ) :
    rk3StabilityPolyReal (-x) + 1 = -rk3RealCharPoly x / 6 := by
  rw [rk3StabilityPolyReal_apply, rk3RealCharPoly_apply]
  ring

/-- Characterization of RK3 negative-real stability (`0 ≤ x`):
`|R₃(-x)| ≤ 1 ↔ x³ - 3x² + 6x - 12 ≤ 0`. -/
theorem rk3StabilityPolyReal_neg_abs_le_one_iff {x : ℝ} (hx : 0 ≤ x) :
    |rk3StabilityPolyReal (-x)| ≤ 1 ↔ rk3RealCharPoly x ≤ 0 := by
  rw [abs_le]
  have hupper := rk3StabilityPolyReal_neg_le_one hx
  have hlower : -1 ≤ rk3StabilityPolyReal (-x) ↔ rk3RealCharPoly x ≤ 0 := by
    have hsum := rk3StabilityPolyReal_neg_add_one x
    constructor <;> intro h <;> linarith
  exact ⟨fun h ↦ hlower.mp h.1, fun h ↦ ⟨hlower.mpr h, hupper⟩⟩

/-- Characterization of strict RK3 negative-real damping (`0 < x`):
`|R₃(-x)| < 1 ↔ x³ - 3x² + 6x - 12 < 0`. -/
theorem rk3StabilityPolyReal_neg_abs_lt_one_iff {x : ℝ} (hx : 0 < x) :
    |rk3StabilityPolyReal (-x)| < 1 ↔ rk3RealCharPoly x < 0 := by
  rw [abs_lt]
  have hupper := rk3StabilityPolyReal_neg_lt_one hx
  have hlower : -1 < rk3StabilityPolyReal (-x) ↔ rk3RealCharPoly x < 0 := by
    have hsum := rk3StabilityPolyReal_neg_add_one x
    constructor <;> intro h <;> linarith
  exact ⟨fun h ↦ hlower.mp h.1, fun h ↦ ⟨hlower.mpr h, hupper⟩⟩

/-- Existence and uniqueness of the RK3 negative-real stability root `xCrit ∈ (2.51, 2.52)`
satisfying `rk3RealCharPoly xCrit = 0` and `|R₃(-x)| ≤ 1 ↔ x ≤ xCrit` for all `0 ≤ x`. -/
theorem existsUnique_rk3_critical_root :
    ∃! xCrit : ℝ,
      rk3RealCharPoly xCrit = 0 ∧
        xCrit ∈ Set.Ioo (2.51 : ℝ) 2.52 ∧
        ∀ {x : ℝ}, 0 ≤ x → (|rk3StabilityPolyReal (-x)| ≤ 1 ↔ x ≤ xCrit) := by
  have hcont : Continuous rk3RealCharPoly := by
    rw [rk3RealCharPoly_def]
    fun_prop
  have hlo : rk3RealCharPoly 2.51 < 0 := by
    rw [rk3RealCharPoly_apply]
    norm_num
  have hhi : 0 < rk3RealCharPoly 2.52 := by
    rw [rk3RealCharPoly_apply]
    norm_num
  have hle : (2.51 : ℝ) ≤ 2.52 := by norm_num
  have hivt := intermediate_value_Icc hle hcont.continuousOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc (rk3RealCharPoly 2.51) (rk3RealCharPoly 2.52) :=
    ⟨hlo.le, hhi.le⟩
  rcases hivt hmem0 with ⟨xCrit, hxIcc, hxRoot⟩
  have hxIoo : xCrit ∈ Set.Ioo (2.51 : ℝ) 2.52 := by
    refine ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  refine ⟨xCrit, ⟨hxRoot, hxIoo, ?_⟩, ?_⟩
  · intro x hx
    rw [rk3StabilityPolyReal_neg_abs_le_one_iff hx, ← hxRoot]
    exact strictMono_rk3RealCharPoly.le_iff_le
  · intro y ⟨hyRoot, _, _⟩
    exact strictMono_rk3RealCharPoly.injective (hyRoot.trans hxRoot.symm)

/-- Pure stiff solid mode stability at the classical threshold `η = 0.5 Δt`: for `0 < Δt` and
`0.5 * Δt ≤ η`, the eigenvalue `λ = -1 / η` satisfies `‖R₃(Δt λ)‖ < 1` (in particular, at
`η = 0.5 * Δt`, `‖R₃(-2)‖ = 1 / 3 < 1`). -/
theorem rk3_pure_solid_mode_stable_at_half_dt {dt η : ℝ} (hdt : 0 < dt) (hη : 0.5 * dt ≤ η) :
    ‖rk3StabilityPoly ((dt : ℂ) * (-(1 / (η : ℂ))))‖ < 1 := by
  have hηpos : 0 < η := by linarith
  have hxpos : 0 < dt / η := div_pos hdt hηpos
  have hxle2 : dt / η ≤ 2 := by
    rw [div_le_iff₀ hηpos]
    linarith
  have hchar : rk3RealCharPoly (dt / η) < 0 := by
    have h2 : rk3RealCharPoly 2 < 0 := by
      rw [rk3RealCharPoly_apply]
      norm_num
    exact (strictMono_rk3RealCharPoly.monotone hxle2).trans_lt h2
  have harg : (dt : ℂ) * (-(1 / (η : ℂ))) = ((-(dt / η) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, rk3StabilityPoly_ofReal, Complex.norm_real, Real.norm_eq_abs,
    rk3StabilityPolyReal_neg_abs_lt_one_iff hxpos]
  exact hchar

/-- **Critical penalization parameter theorem**: for any time step `Δt > 0`
and positive spatial diagonal damping `dFR > 0` satisfying `0.02 ≤ Δt * dFR ≤ 0.51`, there exists
a unique critical penalization threshold `η_critical(dFR)` such that:
1. `0.4 * Δt < η_critical(dFR) < 0.5 * Δt`,
2. the solid-mode eigenvalue `λ(η) = -(1 / η + dFR)` is RK3-stable (`‖R₃(Δt λ(η))‖ ≤ 1`)
   for `0 ≤ dFR`, `Δt * dFR ≤ 0.51`, and `η > 0` if and only if `η_critical(dFR) ≤ η`,
3. `η_critical(dFR)` is strictly increasing in the spatial CFL-scaled damping `dFR`. -/
theorem rk3_solid_mode_critical_bounds {dt : ℝ} (hdt : 0 < dt) :
    ∃ ηCrit : ℝ → ℝ,
      (∀ {dFR : ℝ}, 0.02 ≤ dt * dFR → dt * dFR ≤ 0.51 →
        0.4 * dt < ηCrit dFR ∧ ηCrit dFR < 0.5 * dt) ∧
      (∀ {dFR η : ℝ}, 0 ≤ dFR → dt * dFR ≤ 0.51 → 0 < η →
        (‖rk3StabilityPoly ((dt : ℂ) * (-((1 / η + dFR : ℝ) : ℂ)))‖ ≤ 1 ↔
          ηCrit dFR ≤ η)) ∧
      (∀ {dFR₁ dFR₂ : ℝ}, dt * dFR₁ ≤ 0.51 → dt * dFR₂ ≤ 0.51 → dFR₁ < dFR₂ →
        ηCrit dFR₁ < ηCrit dFR₂) := by
  rcases existsUnique_rk3_critical_root with ⟨xCrit, ⟨_, hxIoo, hxStab⟩, _⟩
  refine ⟨fun dFR ↦ dt / (xCrit - dt * dFR), ?_, ?_, ?_⟩
  · intro dFR hlo hhi
    have hden_pos : 0 < xCrit - dt * dFR := by linarith [hxIoo.1]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden_pos]
      nlinarith [hxIoo.2]
    · rw [div_lt_iff₀ hden_pos]
      nlinarith [hxIoo.1]
  · intro dFR η hdFR hhi hη
    have hpos_diff : 0 < xCrit - dt * dFR := by linarith [hxIoo.1]
    have hx_nonneg : 0 ≤ dt / η + dt * dFR := by
      have : 0 < dt / η := div_pos hdt hη
      have : 0 ≤ dt * dFR := mul_nonneg hdt.le hdFR
      linarith
    have harg :
        (dt : ℂ) * (-((1 / η + dFR : ℝ) : ℂ)) =
          ((-(dt / η + dt * dFR) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, rk3StabilityPoly_ofReal, Complex.norm_real, Real.norm_eq_abs, hxStab hx_nonneg]
    constructor
    · intro hle
      rw [div_le_iff₀ hpos_diff]
      have hdiv_le : dt / η ≤ xCrit - dt * dFR := by linarith
      have hmul : dt ≤ (xCrit - dt * dFR) * η := (div_le_iff₀ hη).mp hdiv_le
      linarith
    · intro hη_ge
      have hmul : dt ≤ η * (xCrit - dt * dFR) := (div_le_iff₀ hpos_diff).mp hη_ge
      have hdiv : dt / η ≤ xCrit - dt * dFR := (div_le_iff₀ hη).mpr (by linarith)
      linarith
  · intro dFR₁ dFR₂ h1 h2 hlt
    have hden1 : 0 < xCrit - dt * dFR₁ := by linarith [hxIoo.1]
    have hden2 : 0 < xCrit - dt * dFR₂ := by linarith [hxIoo.1]
    have hden_lt : xCrit - dt * dFR₂ < xCrit - dt * dFR₁ := by nlinarith
    exact div_lt_div_of_pos_left hdt hden2 hden_lt

end CriticalPenalization

end Papers.arxiv_2107_10155
