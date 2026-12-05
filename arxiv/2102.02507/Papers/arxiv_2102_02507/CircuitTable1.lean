module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héléna Schourick, Damien Tromeur-Dervout, and Laurent Chedot, "Aitken-Schwarz heterogeneous
Domain Decomposition for EMT-TS Simulation", arXiv:2102.02507 (v1),
https://arxiv.org/abs/2102.02507. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2102_02507.Modeling
public import Papers.arxiv_2102_02507.CircuitDefs
public import Papers.arxiv_2102_02507.CircuitDDM

/-!
# Table 1 Spectral Verification and Realified TS Lifting (`arXiv:2102.02507`, §3)

Verification of the realified `28 × 28` dynamic-phasor (TS) RMS conjugate eigenvalue pairs,
exact and interval-bounded Table 1 eigenvalues, divergence and step-size modulus reduction across
all five Table 1 configurations, well-posedness of one-step Aitken acceleration on the benchmark
RLC circuit, and explicit counterexamples for three compiled-source discrepancies in Section 3 of
Schourick, Tromeur-Dervout, and Chedot (*Aitken-Schwarz heterogeneous Domain Decomposition for
EMT-TS Simulation*, `arXiv:2102.02507v1`). Formalized under standard Lean axioms.

## Main declarations

- **Realified `28 × 28` TS spectral lifting**: `RlcCircuit.paper_ts_realified_subdomain_isUnit`,
  `RlcCircuit.paper_ts_realified_rms_noOv_eigenvalues`,
  `RlcCircuit.paper_ts_realified_rms_ov_eigenvalues`.
- **Verified Table 1 numerical bounds & divergence**: `RlcCircuit.paper_rms_k0_dt2e4`,
  `RlcCircuit.paper_rms_k0_dt2e3`, `RlcCircuit.paper_ras_emt_dt2e4_bounds`,
  `RlcCircuit.paper_rms_k1_dt2e4_bounds`, `RlcCircuit.paper_rms_k1_dt2e3_bounds`,
  `RlcCircuit.paper_table1_divergent`, `RlcCircuit.paper_step_increase_reduces_modulus`,
  `RlcCircuit.paper_table1_aitken_well_posed`.
- **Source discrepancy counterexamples**: `RlcCircuit.coupling_typo_counterexample`,
  `RlcCircuit.fig1_noOv_subdomain1_singular`, `RlcCircuit.paper_rms_k1_dt2e3_im_ne_0188`.

## Source correspondence

- `DD26_EMTTS_v1.tex`, Section 3 (``):
  - Table 1 (lines 739–763, ``):
    `RlcCircuit.paper_ts_realified_rms_noOv_eigenvalues`,
    `RlcCircuit.paper_ts_realified_rms_ov_eigenvalues`, `RlcCircuit.paper_rms_k0_dt2e4`,
    `RlcCircuit.paper_rms_k0_dt2e3`, `RlcCircuit.paper_ras_emt_dt2e4_bounds`,
    `RlcCircuit.paper_rms_k1_dt2e4_bounds`, `RlcCircuit.paper_rms_k1_dt2e3_bounds`,
    `RlcCircuit.paper_table1_divergent`, `RlcCircuit.paper_step_increase_reduces_modulus`,
    `RlcCircuit.paper_table1_aitken_well_posed`.

## Formalization notes

See `Papers/arxiv_2102_02507/README.md` (`## Formalization Notes`) for three documented
discrepancies in `arXiv:2102.02507v1`:
1. Section 3, line 355 writes `E_i = R_{i,e} H R_{i,e}^T` instead of `R_i H R_{i,e}^T`
   (`RlcCircuit.coupling_typo_counterexample`).
2. Figure 1, compiled eq. (17) (line 347, the 14th equation of Figure 1) lists `i₆₇ - i₇₁ = 0`
   (omitting node 1 KCL `i₇₁ - i₁₂ = 0`), under which the Figure 2 non-overlapping subdomain
   matrix `A₁` is singular (`RlcCircuit.fig1_noOv_subdomain1_singular`).
3. Table 1, row `TS k = 1, ΔT = 2·10⁻³` (line 755) prints `-1.28888 ± 0.188i`, whereas the exact
   eigenvalue is `-1.2888255... ± 0.4882035...i` (`RlcCircuit.paper_rms_k1_dt2e3_im_ne_0188`).
-/

@[expose] public section

namespace Papers.arxiv_2102_02507.RlcCircuit

open Matrix

private lemma paperParams_L1 : paperParams.L1 = (7 : ℂ) / 10 := rfl
private lemma paperParams_L2 : paperParams.L2 = (7 : ℂ) / 10 := rfl
private lemma paperParams_C1 : paperParams.C1 = (1 : ℂ) / 1000000 := rfl
private lemma paperParams_C2 : paperParams.C2 = (1 : ℂ) / 1000000 := rfl
private lemma paperParams_R1 : paperParams.R1 = 77 := rfl
private lemma paperParams_R2 : paperParams.R2 = 77 := rfl
private lemma paperParams_Zs : paperParams.Zs = (1 : ℂ) / 1000000 := rfl

private lemma omega1Own_eq :
    omega1Own = ({.v1, .v2, .v3, .v7, .i12, .i23, .i34, .i71} : Finset Var) := rfl

private lemma fig1SystemMatrix_apply {K : Type*} [CommRing K] (p : Params K) (s : K) (r c : Var) :
    fig1SystemMatrix p s r c = s * massMatrix p r c + fig1ConductanceMatrix p r c := rfl

private lemma fig1ConductanceMatrix_eq {K : Type*} [CommRing K] (p : Params K) :
    fig1ConductanceMatrix p = of fun r c ↦
      match r, c with
      | .i12, .i71 => -1
      | .i12, .i12 => 0
      | .i12, .i67 => 1
      | r, c => conductanceMatrix p r c := rfl

/-! ### 1. Realified 28 × 28 TS RMS Conjugate Eigenvalue Pairs (`k = 1`) -/

section RealifiedTsSpectrum

private lemma phasorComplexMatrix_paperParamsReal_one (r : ℝ) :
    LinearDae.phasorComplexMatrix (systemMatrix paperParamsReal r)
      (massMatrix paperParamsReal) 1 paperOmega0 =
      systemMatrix paperParams ((r : ℂ) + Complex.I * (paperOmega0 : ℂ)) := by
  rw [LinearDae.phasorComplexMatrix_def, systemMatrix_map_add_mul_massMatrix_map,
    paperParamsReal_map_eq]
  simp

private lemma phasorComplexMatrix_paperParamsReal_neg_one (r : ℝ) :
    LinearDae.phasorComplexMatrix (systemMatrix paperParamsReal r)
      (massMatrix paperParamsReal) (-1) paperOmega0 =
      systemMatrix paperParams ((r : ℂ) - Complex.I * (paperOmega0 : ℂ)) := by
  rw [LinearDae.phasorComplexMatrix_def, systemMatrix_map_add_mul_massMatrix_map,
    paperParamsReal_map_eq]
  simp [sub_eq_add_neg]

private lemma complex_add_I_omega0_ne_zero {r : ℝ} (hr : r ≠ 0) :
    (r : ℂ) + Complex.I * (paperOmega0 : ℂ) ≠ 0 := by
  intro h
  apply hr
  simpa using congrArg Complex.re h

private lemma complex_sub_I_omega0_ne_zero {r : ℝ} (hr : r ≠ 0) :
    (r : ℂ) - Complex.I * (paperOmega0 : ℂ) ≠ 0 := by
  intro h
  apply hr
  simpa using congrArg Complex.re h

/-- Invertibility of the `28 × 28` doubled subdomain matrices of `LinearDae.phasorRealBlock` for
the benchmark circuit at any `r ≠ 0` (both without overlap and with overlap 1). -/
theorem paper_ts_realified_subdomain_isUnit (r : ℝ) (hr : r ≠ 0) :
    let M := LinearDae.phasorRealBlock (systemMatrix paperParamsReal r)
      (massMatrix paperParamsReal) 1 paperOmega0
    IsUnit (subdomainMatrix M (omega1Own.disjSum omega1Own)) ∧
    IsUnit (subdomainMatrix M (omega2Own.disjSum omega2Own)) ∧
    IsUnit (subdomainMatrix M (omega1Ov.disjSum omega1Ov)) ∧
    IsUnit (subdomainMatrix M (omega2Ov.disjSum omega2Ov)) := by
  have hC1 : paperParams.C1 ≠ 0 := by simp [paperParams_C1]
  have hsPlus : (r : ℂ) + Complex.I * (paperOmega0 : ℂ) ≠ 0 := complex_add_I_omega0_ne_zero hr
  dsimp only
  rw [LinearDae.isUnit_subdomainMatrix_phasorRealBlock_iff,
    LinearDae.isUnit_subdomainMatrix_phasorRealBlock_iff,
    LinearDae.isUnit_subdomainMatrix_phasorRealBlock_iff,
    LinearDae.isUnit_subdomainMatrix_phasorRealBlock_iff,
    phasorComplexMatrix_paperParamsReal_one]
  exact ⟨isUnit_subdomain1_noOv paperParams _, isUnit_subdomain2_noOv paperParams _ hC1 hsPlus,
    isUnit_subdomain1_ov paperParams _, isUnit_subdomain2_ov paperParams _ hC1 hsPlus⟩

/-- For every `r : ℝ` with `r ≠ 0`, whenever `lamPlus := rmsEigenvalue paperParams (r + i ω₀)`
and `lamMinus := rmsEigenvalue paperParams (r - i ω₀)` are nonzero, both `lamPlus` and `lamMinus`
are complex eigenvalues of the complexified `28 × 28` non-overlapping TS RMS error operator. -/
theorem paper_ts_realified_rms_noOv_eigenvalues (r : ℝ) (hr : r ≠ 0)
    (hPlus : rmsEigenvalue paperParams ((r : ℂ) + Complex.I * (paperOmega0 : ℂ)) ≠ 0)
    (hMinus : rmsEigenvalue paperParams ((r : ℂ) - Complex.I * (paperOmega0 : ℂ)) ≠ 0) :
    let lamPlus := rmsEigenvalue paperParams ((r : ℂ) + Complex.I * (paperOmega0 : ℂ))
    let lamMinus := rmsEigenvalue paperParams ((r : ℂ) - Complex.I * (paperOmega0 : ℂ))
    let P28 := rmsErrorOp
      (LinearDae.phasorRealBlock (systemMatrix paperParamsReal r)
        (massMatrix paperParamsReal) 1 paperOmega0)
      (omega1Own.disjSum omega1Own) (omega1Own.disjSum omega1Own) (ext1NoOv.disjSum ext1NoOv)
      (omega2Own.disjSum omega2Own) (omega2Own.disjSum omega2Own) (ext2NoOv.disjSum ext2NoOv)
    (∃ v : Var ⊕ Var → ℂ, v ≠ 0 ∧ P28.map Complex.ofReal *ᵥ v = lamPlus • v) ∧
    (∃ v : Var ⊕ Var → ℂ, v ≠ 0 ∧ P28.map Complex.ofReal *ᵥ v = lamMinus • v) := by
  have hC1 : paperParams.C1 ≠ 0 := by simp [paperParams_C1]
  have hsPlus := complex_add_I_omega0_ne_zero hr
  have hsMinus := complex_sub_I_omega0_ne_zero hr
  have hW₁ : IsUnit (subdomainMatrix
      (LinearDae.phasorComplexMatrix (systemMatrix paperParamsReal r)
        (massMatrix paperParamsReal) 1 paperOmega0) omega1Own) := by
    rw [phasorComplexMatrix_paperParamsReal_one]
    exact isUnit_subdomain1_noOv paperParams _
  have hW₂ : IsUnit (subdomainMatrix
      (LinearDae.phasorComplexMatrix (systemMatrix paperParamsReal r)
        (massMatrix paperParamsReal) 1 paperOmega0) omega2Own) := by
    rw [phasorComplexMatrix_paperParamsReal_one]
    exact isUnit_subdomain2_noOv paperParams _ hC1 hsPlus
  constructor
  · obtain ⟨z, hz0, hzeig⟩ :=
      rmsErrorOp_noOv_eigenvalue paperParams ((r : ℂ) + Complex.I * (paperOmega0 : ℂ))
        hC1 hsPlus hPlus
    rw [← phasorComplexMatrix_paperParamsReal_one r] at hzeig
    exact (LinearDae.rmsErrorOp_phasorRealBlock_eigenvalue_iff
      (systemMatrix paperParamsReal r) (massMatrix paperParamsReal) 1 paperOmega0
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv hW₁ hW₂ _).mpr
      (Or.inl ⟨z, hz0, hzeig⟩)
  · obtain ⟨z, hz0, hzeig⟩ :=
      rmsErrorOp_noOv_eigenvalue paperParams ((r : ℂ) - Complex.I * (paperOmega0 : ℂ))
        hC1 hsMinus hMinus
    rw [← phasorComplexMatrix_paperParamsReal_neg_one r] at hzeig
    exact (LinearDae.rmsErrorOp_phasorRealBlock_eigenvalue_iff
      (systemMatrix paperParamsReal r) (massMatrix paperParamsReal) 1 paperOmega0
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv hW₁ hW₂ _).mpr
      (Or.inr ⟨z, hz0, hzeig⟩)

/-- For every `r : ℝ` with `r ≠ 0`, whenever `lamPlus := rmsEigenvalue paperParams (r + i ω₀)`
and `lamMinus := rmsEigenvalue paperParams (r - i ω₀)` are nonzero, both `lamPlus` and `lamMinus`
are complex eigenvalues of the complexified `28 × 28` overlap-1 TS RMS error operator. -/
theorem paper_ts_realified_rms_ov_eigenvalues (r : ℝ) (hr : r ≠ 0)
    (hPlus : rmsEigenvalue paperParams ((r : ℂ) + Complex.I * (paperOmega0 : ℂ)) ≠ 0)
    (hMinus : rmsEigenvalue paperParams ((r : ℂ) - Complex.I * (paperOmega0 : ℂ)) ≠ 0) :
    let lamPlus := rmsEigenvalue paperParams ((r : ℂ) + Complex.I * (paperOmega0 : ℂ))
    let lamMinus := rmsEigenvalue paperParams ((r : ℂ) - Complex.I * (paperOmega0 : ℂ))
    let P28 := rmsErrorOp
      (LinearDae.phasorRealBlock (systemMatrix paperParamsReal r)
        (massMatrix paperParamsReal) 1 paperOmega0)
      (omega1Ov.disjSum omega1Ov) (omega1Own.disjSum omega1Own) (ext1Ov.disjSum ext1Ov)
      (omega2Ov.disjSum omega2Ov) (omega2Own.disjSum omega2Own) (ext2Ov.disjSum ext2Ov)
    (∃ v : Var ⊕ Var → ℂ, v ≠ 0 ∧ P28.map Complex.ofReal *ᵥ v = lamPlus • v) ∧
    (∃ v : Var ⊕ Var → ℂ, v ≠ 0 ∧ P28.map Complex.ofReal *ᵥ v = lamMinus • v) := by
  have hC1 : paperParams.C1 ≠ 0 := by simp [paperParams_C1]
  have hsPlus := complex_add_I_omega0_ne_zero hr
  have hsMinus := complex_sub_I_omega0_ne_zero hr
  have hW₁ : IsUnit (subdomainMatrix
      (LinearDae.phasorComplexMatrix (systemMatrix paperParamsReal r)
        (massMatrix paperParamsReal) 1 paperOmega0) omega1Ov) := by
    rw [phasorComplexMatrix_paperParamsReal_one]
    exact isUnit_subdomain1_ov paperParams _
  have hW₂ : IsUnit (subdomainMatrix
      (LinearDae.phasorComplexMatrix (systemMatrix paperParamsReal r)
        (massMatrix paperParamsReal) 1 paperOmega0) omega2Ov) := by
    rw [phasorComplexMatrix_paperParamsReal_one]
    exact isUnit_subdomain2_ov paperParams _ hC1 hsPlus
  constructor
  · obtain ⟨z, hz0, hzeig⟩ :=
      rmsErrorOp_ov_eigenvalue paperParams ((r : ℂ) + Complex.I * (paperOmega0 : ℂ))
        hC1 hsPlus hPlus
    rw [← phasorComplexMatrix_paperParamsReal_one r] at hzeig
    exact (LinearDae.rmsErrorOp_phasorRealBlock_eigenvalue_iff
      (systemMatrix paperParamsReal r) (massMatrix paperParamsReal) 1 paperOmega0
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov hW₁ hW₂ _).mpr
      (Or.inl ⟨z, hz0, hzeig⟩)
  · obtain ⟨z, hz0, hzeig⟩ :=
      rmsErrorOp_ov_eigenvalue paperParams ((r : ℂ) - Complex.I * (paperOmega0 : ℂ))
        hC1 hsMinus hMinus
    rw [← phasorComplexMatrix_paperParamsReal_neg_one r] at hzeig
    exact (LinearDae.rmsErrorOp_phasorRealBlock_eigenvalue_iff
      (systemMatrix paperParamsReal r) (massMatrix paperParamsReal) 1 paperOmega0
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov hW₁ hW₂ _).mpr
      (Or.inr ⟨z, hz0, hzeig⟩)

end RealifiedTsSpectrum

/-! ### 2. Verified Table 1 Numerical Values, Divergence, and Step-Size Trend -/

section Table1Verification

/-- Exact RMS eigenvalue for `TS k = 0` at `ΔT = 2 · 10⁻⁴` (`s = 5000`):
`λ_RMS = -36.770000005` (Table 1 reports `-36.77 ± 0i`). -/
theorem paper_rms_k0_dt2e4 :
    rmsEigenvalue paperParams (5000 : ℂ) = (-7354000001 : ℂ) / 200000000 := by
  simp [rmsEigenvalue_def, paperParams_L1, paperParams_L2, paperParams_C1, paperParams_C2,
    paperParams_R1, paperParams_R2, paperParams_Zs]
  norm_num

/-- Exact RMS eigenvalue for `TS k = 0` at `ΔT = 2 · 10⁻³` (`s = 500`):
`λ_RMS = -1.4270000005` (Table 1 reports `-1.427 ± 0i`). -/
theorem paper_rms_k0_dt2e3 :
    rmsEigenvalue paperParams (500 : ℂ) = (-2854000001 : ℂ) / 2000000000 := by
  simp [rmsEigenvalue_def, paperParams_L1, paperParams_L2, paperParams_C1, paperParams_C2,
    paperParams_R1, paperParams_R2, paperParams_Zs]
  norm_num

/-- Verified bounds for the EMT RAS eigenvalue at `Δt = 2 · 10⁻⁴` (`s = 5000`):
`λ_RAS = ± i * √(36.770000005)`, with imaginary magnitude strictly inside `(6.0638, 6.0639)`
(Table 1 reports `± 6.0638i`). -/
theorem paper_ras_emt_dt2e4_bounds :
    ∃ r : ℝ, (Complex.I * (r : ℂ)) ^ 2 = rmsEigenvalue paperParams (5000 : ℂ) ∧
      (6.0638 : ℝ) < r ∧ r < (6.0639 : ℝ) := by
  refine ⟨Real.sqrt (7354000001 / 200000000), ?_, ?_, ?_⟩
  · rw [paper_rms_k0_dt2e4, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Verified real and imaginary part bounds for `TS k = 1` at `ΔT = 2 · 10⁻⁴`
(`s = 5000 + 100π i`): `Re λ ∈ (-36.6319, -36.6318)` and `Im λ ∈ (-4.4467, -4.4466)`
(Table 1 reports `-36.6318 ± 4.4466i`, with conjugate pair from the realified block). -/
theorem paper_rms_k1_dt2e4_bounds :
    let lam := rmsEigenvalue paperParams ((5000 : ℂ) + Complex.I * (paperOmega0 : ℂ))
    (-36.6319 : ℝ) < lam.re ∧ lam.re < (-36.6318 : ℝ) ∧
    (-4.4467 : ℝ) < lam.im ∧ lam.im < (-4.4466 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  dsimp only
  have hre : (rmsEigenvalue paperParams ((5000 : ℂ) + Complex.I * (paperOmega0 : ℂ))).re =
      -(1 + (1 / 1000000 : ℝ) * ((1 / 1000000 : ℝ) + 77 + 77) * 5000 +
        (1 / 1000000 : ℝ) * ((7 / 10 : ℝ) + 7 / 10) *
          (5000 ^ 2 - (2 * Real.pi * 50) ^ 2)) := by
    simp [rmsEigenvalue_def, paperParams_L1, paperParams_L2, paperParams_C1, paperParams_C2,
      paperParams_R1, paperParams_R2, paperParams_Zs, paperOmega0_def, sq]
  have him : (rmsEigenvalue paperParams ((5000 : ℂ) + Complex.I * (paperOmega0 : ℂ))).im =
      -((1 / 1000000 : ℝ) * ((1 / 1000000 : ℝ) + 77 + 77) * (2 * Real.pi * 50) +
        (1 / 1000000 : ℝ) * ((7 / 10 : ℝ) + 7 / 10) * (2 * 5000 * (2 * Real.pi * 50))) := by
    simp [rmsEigenvalue_def, paperParams_L1, paperParams_L2, paperParams_C1, paperParams_C2,
      paperParams_R1, paperParams_R2, paperParams_Zs, paperOmega0_def, sq]
    ring
  rw [hre, him]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Verified real and imaginary part bounds for `TS k = 1` at `ΔT = 2 · 10⁻³`
(`s = 500 + 100π i`): `Re λ ∈ (-1.2889, -1.2888)` and `Im λ ∈ (-0.4883, -0.4881)`. -/
theorem paper_rms_k1_dt2e3_bounds :
    let lam := rmsEigenvalue paperParams ((500 : ℂ) + Complex.I * (paperOmega0 : ℂ))
    (-1.2889 : ℝ) < lam.re ∧ lam.re < (-1.2888 : ℝ) ∧
    (-0.4883 : ℝ) < lam.im ∧ lam.im < (-0.4881 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  dsimp only
  have hre : (rmsEigenvalue paperParams ((500 : ℂ) + Complex.I * (paperOmega0 : ℂ))).re =
      -(1 + (1 / 1000000 : ℝ) * ((1 / 1000000 : ℝ) + 77 + 77) * 500 +
        (1 / 1000000 : ℝ) * ((7 / 10 : ℝ) + 7 / 10) *
          (500 ^ 2 - (2 * Real.pi * 50) ^ 2)) := by
    simp [rmsEigenvalue_def, paperParams_L1, paperParams_L2, paperParams_C1, paperParams_C2,
      paperParams_R1, paperParams_R2, paperParams_Zs, paperOmega0_def, sq]
  have him : (rmsEigenvalue paperParams ((500 : ℂ) + Complex.I * (paperOmega0 : ℂ))).im =
      -((1 / 1000000 : ℝ) * ((1 / 1000000 : ℝ) + 77 + 77) * (2 * Real.pi * 50) +
        (1 / 1000000 : ℝ) * ((7 / 10 : ℝ) + 7 / 10) * (2 * 500 * (2 * Real.pi * 50))) := by
    simp [rmsEigenvalue_def, paperParams_L1, paperParams_L2, paperParams_C1, paperParams_C2,
      paperParams_R1, paperParams_R2, paperParams_Zs, paperOmega0_def, sq]
    ring
  rw [hre, him]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Divergence of all five Table 1 configurations: every dominant eigenvalue has modulus strictly
greater than `1` (Section 3, line 762). -/
theorem paper_table1_divergent :
    1 < ‖rmsEigenvalue paperParams (5000 : ℂ)‖ ∧
    1 < ‖rmsEigenvalue paperParams (500 : ℂ)‖ ∧
    1 < ‖rmsEigenvalue paperParams ((5000 : ℂ) + Complex.I * (paperOmega0 : ℂ))‖ ∧
    1 < ‖rmsEigenvalue paperParams ((500 : ℂ) + Complex.I * (paperOmega0 : ℂ))‖ := by
  have h1 : 1 < ‖rmsEigenvalue paperParams (5000 : ℂ)‖ := by
    rw [paper_rms_k0_dt2e4]
    have hre : (1 : ℝ) < |((-7354000001 : ℂ) / 200000000).re| := by norm_num
    exact lt_of_lt_of_le hre (Complex.abs_re_le_norm _)
  have h2 : 1 < ‖rmsEigenvalue paperParams (500 : ℂ)‖ := by
    rw [paper_rms_k0_dt2e3]
    have hre : (1 : ℝ) < |((-2854000001 : ℂ) / 2000000000).re| := by norm_num
    exact lt_of_lt_of_le hre (Complex.abs_re_le_norm _)
  have h3 : 1 < ‖rmsEigenvalue paperParams ((5000 : ℂ) + Complex.I * (paperOmega0 : ℂ))‖ := by
    have ⟨_, hhi, _, _⟩ := paper_rms_k1_dt2e4_bounds
    have hre : (1 : ℝ) < |(rmsEigenvalue paperParams ((5000 : ℂ) +
        Complex.I * (paperOmega0 : ℂ))).re| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact lt_of_lt_of_le hre (Complex.abs_re_le_norm _)
  have h4 : 1 < ‖rmsEigenvalue paperParams ((500 : ℂ) + Complex.I * (paperOmega0 : ℂ))‖ := by
    have ⟨_, hhi, _, _⟩ := paper_rms_k1_dt2e3_bounds
    have hre : (1 : ℝ) < |(rmsEigenvalue paperParams ((500 : ℂ) +
        Complex.I * (paperOmega0 : ℂ))).re| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact lt_of_lt_of_le hre (Complex.abs_re_le_norm _)
  exact ⟨h1, h2, h3, h4⟩

/-- Beneficial effect of increasing the TS time step from `ΔT = 2 · 10⁻⁴` to `ΔT = 2 · 10⁻³`
(Section 3, line 762): the modulus of the dominant RMS eigenvalue decreases strictly for both
`k = 0` and `k = 1`. -/
theorem paper_step_increase_reduces_modulus :
    ‖rmsEigenvalue paperParams (500 : ℂ)‖ < ‖rmsEigenvalue paperParams (5000 : ℂ)‖ ∧
    ‖rmsEigenvalue paperParams ((500 : ℂ) + Complex.I * (paperOmega0 : ℂ))‖ <
      ‖rmsEigenvalue paperParams ((5000 : ℂ) + Complex.I * (paperOmega0 : ℂ))‖ := by
  constructor
  · rw [paper_rms_k0_dt2e3, paper_rms_k0_dt2e4]
    have hL : ‖((-2854000001 : ℂ) / 2000000000)‖ = (2854000001 : ℝ) / 2000000000 := by
      rw [show ((-2854000001 : ℂ) / 2000000000) = (((-2854000001 : ℝ) / 2000000000 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hR : ‖((-7354000001 : ℂ) / 200000000)‖ = (7354000001 : ℝ) / 200000000 := by
      rw [show ((-7354000001 : ℂ) / 200000000) = (((-7354000001 : ℝ) / 200000000 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [hL, hR]
    norm_num
  · have ⟨hlo1, hhi1, hilo1, hihi1⟩ := paper_rms_k1_dt2e3_bounds
    have ⟨_, hhi2, _, _⟩ := paper_rms_k1_dt2e4_bounds
    set z1 := rmsEigenvalue paperParams ((500 : ℂ) + Complex.I * (paperOmega0 : ℂ))
    set z2 := rmsEigenvalue paperParams ((5000 : ℂ) + Complex.I * (paperOmega0 : ℂ))
    have hnorm1_le : ‖z1‖ ≤ |z1.re| + |z1.im| := Complex.norm_le_abs_re_add_abs_im z1
    have h1_lt : ‖z1‖ < 2 := by
      have habsre : |z1.re| < 1.2889 := by rw [abs_of_neg (by linarith)]; linarith
      have habsim : |z1.im| < 0.4883 := by rw [abs_of_neg (by linarith)]; linarith
      linarith
    have h2_gt : (36 : ℝ) < ‖z2‖ := by
      have hre : (36 : ℝ) < |z2.re| := by rw [abs_of_neg (by linarith)]; linarith
      exact lt_of_lt_of_le hre (Complex.abs_re_le_norm z2)
    linarith

private lemma aitken_well_posed_of_one_lt_norm (s : ℂ) (hs : s ≠ 0)
    (hnorm : 1 < ‖rmsEigenvalue paperParams s‖) :
    rmsEigenvalue paperParams s ≠ 1 ∧
    IsUnit (systemMatrix paperParams s) ∧
    IsUnit (1 - rasErrorOp (systemMatrix paperParams s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv) ∧
    IsUnit (1 - rasErrorOp (systemMatrix paperParams s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov) ∧
    IsUnit (1 - rmsErrorOp (systemMatrix paperParams s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv) ∧
    IsUnit (1 - rmsErrorOp (systemMatrix paperParams s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov) := by
  have hC1 : paperParams.C1 ≠ 0 := by simp [paperParams_C1]
  have hne : rmsEigenvalue paperParams s ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  exact ⟨hne,
    isUnit_systemMatrix paperParams s hC1 hs hne,
    isUnit_one_sub_rasErrorOp_noOv paperParams s hC1 hs hne,
    isUnit_one_sub_rasErrorOp_ov paperParams s hC1 hs hne,
    isUnit_one_sub_rmsErrorOp_noOv paperParams s hC1 hs hne,
    isUnit_one_sub_rmsErrorOp_ov paperParams s hC1 hs hne⟩

/-- Well-posedness of the global linear system `H(s)` and one-step Aitken acceleration across all
four Table 1 frequency parameters `s ∈ {5000, 500, 5000 + i ω₀, 500 + i ω₀}`: since
`1 < ‖λ_RMS(s)‖` by `paper_table1_divergent`, we have `λ_RMS(s) ≠ 1`, so `H(s)`, `1 - P_RAS(s)`,
and `1 - P_RMS(s)` are all invertible for both no-overlap and overlap-1 decompositions. -/
theorem paper_table1_aitken_well_posed (s : ℂ)
    (hs : s ∈ ({(5000 : ℂ), 500,
      5000 + Complex.I * (paperOmega0 : ℂ), 500 + Complex.I * (paperOmega0 : ℂ)} : Set ℂ)) :
    rmsEigenvalue paperParams s ≠ 1 ∧
    IsUnit (systemMatrix paperParams s) ∧
    IsUnit (1 - rasErrorOp (systemMatrix paperParams s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv) ∧
    IsUnit (1 - rasErrorOp (systemMatrix paperParams s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov) ∧
    IsUnit (1 - rmsErrorOp (systemMatrix paperParams s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv) ∧
    IsUnit (1 - rmsErrorOp (systemMatrix paperParams s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov) := by
  have ⟨h1, h2, h3, h4⟩ := paper_table1_divergent
  rcases hs with rfl | rfl | rfl | rfl
  · exact aitken_well_posed_of_one_lt_norm _ (by norm_num) h1
  · exact aitken_well_posed_of_one_lt_norm _ (by norm_num) h2
  · have hs0 : (5000 : ℂ) + Complex.I * (paperOmega0 : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    exact aitken_well_posed_of_one_lt_norm _ hs0 h3
  · have hs0 : (500 : ℂ) + Complex.I * (paperOmega0 : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    exact aitken_well_posed_of_one_lt_norm _ hs0 h4

end Table1Verification

/-! ### 3. Compiled-Source Discrepancy Counterexamples (`arXiv:2102.02507v1`) -/

section DiscrepancyCounterexamples

/-- Counterexample for the Section 3 coupling-matrix formula (`DD26_EMTTS_v1.tex`, Section 3,
line 355): the printed formula `E_i = R_{i,e} H R_{i,e}ᵀ` has dimension `|E_i| × |E_i|` and
disagrees with the true external coupling matrix `R_i H R_{i,e}ᵀ` (dimension `|W_i| × |E_i|`),
even when `|W_i| = |E_i| = 1`. -/
theorem coupling_typo_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 5, 7]
    let W : Finset (Fin 2) := {0}
    let E : Finset (Fin 2) := {1}
    ((indexRestrict E : Matrix _ _ ℝ) * H * (indexRestrict E : Matrix _ _ ℝ)ᵀ)
        ⟨1, by decide⟩ ⟨1, by decide⟩ ≠
      couplingMatrix H W E ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  dsimp only
  rw [couplingMatrix_apply]
  have hlhs : ((indexRestrict ({1} : Finset (Fin 2)) : Matrix _ _ ℝ) *
      (!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℝ) *
      (indexRestrict ({1} : Finset (Fin 2)) : Matrix _ _ ℝ)ᵀ)
        ⟨1, by decide⟩ ⟨1, by decide⟩ = 7 := by
    rw [← subdomainMatrix_def, subdomainMatrix_apply]
    rfl
  rw [hlhs]
  change (7 : ℝ) ≠ 3
  norm_num

/-- Counterexample for Figure 1 compiled eq. (17) (`DD26_EMTTS_v1.tex`, Figure 1, line 347,
the 14th equation of Figure 1): under the literal Figure 1 KCL listing (containing
`i₆₇ - i₇₁ = 0` and omitting `i₇₁ - i₁₂ = 0`), the non-overlapping `Ω₁` subdomain matrix
`R₁ H_fig1 R₁ᵀ` has a nonzero kernel vector (constant current `i₁₂ = i₂₃ = i₃₄ = 1`, `v₂ = Z_s`,
`v₃ = Z_s + L₁ s`, `v₁ = v₇ = i₇₁ = 0`) and is therefore singular for every parameter choice `p`
and frequency `s`. -/
theorem fig1_noOv_subdomain1_singular {K : Type*} [CommRing K] [Nontrivial K]
    (p : Params K) (s : K) :
    ∃ y : {k // k ∈ omega1Own} → K, y ≠ 0 ∧
      subdomainMatrix (fig1SystemMatrix p s) omega1Own *ᵥ y = 0 := by
  let y : {k // k ∈ omega1Own} → K := fun k ↦
    match k.1 with
    | .v1 => 0
    | .v7 => 0
    | .i71 => 0
    | .i12 => 1
    | .i23 => 1
    | .i34 => 1
    | .v2 => p.Zs
    | .v3 => p.Zs + p.L1 * s
    | _ => 0
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    have h12 := congrFun hy0 ⟨.i12, by decide⟩
    simp [y] at h12
  · ext ⟨k, hk⟩
    rw [mulVec, dotProduct, finset_sum_omega1Own, Pi.zero_apply]
    cases k <;> simp [omega1Own_eq] at hk <;>
      simp [y, subdomainMatrix_apply, fig1SystemMatrix_apply, fig1ConductanceMatrix_eq,
        massMatrix_def, conductanceMatrix_def]
    ring

/-- Counterexample for Table 1, row `TS k = 1, ΔT = 2 · 10⁻³` (`DD26_EMTTS_v1.tex`, Table 1,
line 755): the imaginary part of the exact RMS eigenvalue is `-0.4882035...`, not `±0.188` (it
differs from `-0.188` by more than `0.3`). -/
theorem paper_rms_k1_dt2e3_im_ne_0188 :
    let lam := rmsEigenvalue paperParams ((500 : ℂ) + Complex.I * (paperOmega0 : ℂ))
    |(lam.im - (-0.188 : ℝ))| > (0.3 : ℝ) ∧ |(lam.im - (0.188 : ℝ))| > (0.6 : ℝ) := by
  have ⟨_, _, hlo, hhi⟩ := paper_rms_k1_dt2e3_bounds
  dsimp only at hlo hhi ⊢
  constructor
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_neg (by linarith)]
    linarith

end DiscrepancyCounterexamples

end Papers.arxiv_2102_02507.RlcCircuit
