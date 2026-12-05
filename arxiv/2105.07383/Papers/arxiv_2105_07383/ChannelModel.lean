module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saksham Bhushan, Sai Teja Suggala, Arzad A.
   Kherani, Sreejith T. V., "Dimensioning an Indoor SISO RIS-system: Approximations and Equivalence
   Models", arXiv:2105.07383 (v1), https://arxiv.org/abs/2105.07383. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2105_07383.Defs

import PaperLib.Analysis.Matrix.LogDetLoewner
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# RIS-Assisted MIMO/SISO Channel Model and Corridor Path-Loss Scaling

This module formalizes the Reconfigurable Intelligent Surface (RIS) assisted wireless channel
model, achievable rate expressions and optimization over unit-modulus phase shifts, SISO
phase-equalization optimality, single-RIS free-space corridor path-loss geometry, and spatial
scaling and symmetry laws, building on `Papers.arxiv_2105_07383.Defs`,
`Matrix.det_one_add_mul_comm`, and `Matrix.PosSemidef.one_le_re_det_one_add`.

## Main declarations

* **MIMO achievable rate equivalence, determinant reality, and dimension-mismatch witness**:
  `mimoAchievableRate_eq_conj`, `mimoRate_errata_dim_mismatch_witness`, `mimoGram_det_im_zero`,
  `one_le_mimoGram_det_re`, and `mimoAchievableRate_nonneg`.
* **MIMO phase optimization (Section II, Eq. `(2)`)**:
  `unitModulusPhases`, `mimoMaxRate`, `isCompact_unitModulusPhases`,
  `exists_isMaxOn_mimoAchievableRate`, `mimoMaxRate_isGreatest`, and `mimoMaxRate_siso`.
* **SISO specialization and optimal phase equalization**:
  `effectiveChannel_siso`, `mimoAchievableRate_siso`, `norm_sisoEffectiveScalar_le`,
  `sisoOptimalPhase`, `norm_sisoEffectiveScalar_optimal`, `sisoMaxRate_isGreatest`,
  `sisoMaxRate_passive_eq`, and `sisoDirectRate_lt_optimal`.
* **Intended-domain benchmark channel instantiations**:
  `sisoBenchmark256`, `sisoBenchmark256_strict_rate_gain`,
  `sisoBenchmark256_operating_snr_gain`, `mimoBenchmark2x2`,
  `mimoBenchmark2x2_maxRate_isGreatest`, and `mimoBenchmark2x2_maxRate_pos`.
* **Single-RIS corridor power, Euclidean geometry, scaling, and reflection symmetry**:
  `risAdditionalPower_nonneg`, `risAdditionalPower_pos_of_ne_zero`, `risAdditionalPower_pos`,
  `risAdditionalPower_eq_euclidean_dist_sq`, `le_totalReceivedPower`, `lt_totalReceivedPower`,
  `normalizedExactPower_nonneg`, `normalizedExactPower_pos`, `risAdditionalPower_scaling_ratio`,
  `risAdditionalPower_scaling`, `risAdditionalPower_system_equivalence`, and
  `normalizedExactPower_symm`.

## Source correspondence

`arXiv:2105.07383v1` (`main.tex`):
* Section II (`\label{sec:netk_scenario}`, Eqs. `\eqref{eq_C}` and `\eqref{eq_rate}`, operating
  SNR `P_t = 30 dBm`, `σ^2 = -100 dBm`, SISO phase equalization):
  `mimoAchievableRate_eq_conj`, `mimoGram_det_im_zero`, `one_le_mimoGram_det_re`,
  `mimoAchievableRate_nonneg`, `unitModulusPhases`, `mimoMaxRate`, `isCompact_unitModulusPhases`,
  `exists_isMaxOn_mimoAchievableRate`, `mimoMaxRate_isGreatest`, `mimoMaxRate_siso`,
  `effectiveChannel_siso`, `mimoAchievableRate_siso`, `norm_sisoEffectiveScalar_le`,
  `sisoOptimalPhase`, `norm_sisoEffectiveScalar_optimal`, `sisoMaxRate_isGreatest`,
  `sisoMaxRate_passive_eq`, `sisoDirectRate_lt_optimal`, `sisoBenchmark256_operating_snr_gain`,
  `mimoBenchmark2x2_maxRate_isGreatest`, and `mimoBenchmark2x2_maxRate_pos`.
* Section III (Eqs. `\eqref{eq_T}`, `\eqref{eq:P_ris_avg}`, `(5)`, `\eqref{eq:symmetry}`, and
  line 838): `risAdditionalPower_nonneg`, `risAdditionalPower_pos_of_ne_zero`,
  `risAdditionalPower_pos`, `risAdditionalPower_eq_euclidean_dist_sq`, `le_totalReceivedPower`,
  `lt_totalReceivedPower`, `normalizedExactPower_nonneg`, `normalizedExactPower_pos`,
  `risAdditionalPower_scaling_ratio`, `risAdditionalPower_scaling`,
  `risAdditionalPower_system_equivalence`, and `normalizedExactPower_symm`.

## Formalization notes

* In Section II, Eq. `\eqref{eq_rate}` (`main.tex` lines 132–134) writes
  $R = \max_{\Phi} \log_2 \big| I_{N_r} + \frac{P_t}{\sigma^2} C^\dagger(\Phi) C(\Phi) \big|$.
  Because $C(\Phi) = G \Phi H + D \in \mathbb{C}^{N_r \times N_t}$, the Gram matrix
  $C^\dagger(\Phi) C(\Phi)$ has size $N_t \times N_t$ while $I_{N_r}$ has size $N_r \times N_r$.
  When $N_t \ne N_r$ (witnessed by `mimoRate_errata_dim_mismatch_witness` for $N_t = 2, N_r = 1$),
  the matrix sum is ill-typed unless either $I_{N_r}$ is paired with $C(\Phi) C^\dagger(\Phi)$ or
  $I_{N_t}$ is paired with $C^\dagger(\Phi) C(\Phi)$; both forms yield the same determinant by
  Sylvester's determinant identity (`mimoAchievableRate_eq_conj`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_07383

/-! ### 1. MIMO/SISO RIS Channel Model and Achievable Rate -/

/-- Equivalence of the receiver-side (`Nr × Nr`) and transmitter-side (`Nt × Nt`) MIMO achievable
rate formulas by Sylvester's (Weinstein–Aronszajn) determinant identity
`det (I + A * B) = det (I + B * A)`, deduced from `Matrix.det_one_add_mul_comm`. -/
theorem mimoAchievableRate_eq_conj {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (snr : ℝ) (φ : Fin N → ℂ) :
    mimoAchievableRate sys snr φ = mimoAchievableRateConj sys snr φ := by
  rw [mimoAchievableRate_def, mimoAchievableRateConj_def]
  have hDet :
      (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det =
        (1 + (snr : ℂ) • ((effectiveChannel sys φ)ᴴ * effectiveChannel sys φ)).det := by
    rw [← Matrix.smul_mul,
      Matrix.det_one_add_mul_comm ((snr : ℂ) • effectiveChannel sys φ) (effectiveChannel sys φ)ᴴ,
      Matrix.mul_smul]
  rw [hDet]

/-- Concrete witness for the dimension mismatch in `I_{Nr} + (P_t / σ^2) Cᴴ C` when `Nt = 2` and
`Nr = 1`: `I_{Nr}` is a `1 × 1` matrix while `Cᴴ C` is a non-diagonal `2 × 2` matrix (`1 ≠ 2`). -/
theorem mimoRate_errata_dim_mismatch_witness :
    ∃ (sys : RisMimoChannel 2 1 2) (φ : Fin 2 → ℂ),
      let C : Matrix (Fin 1) (Fin 2) ℂ := effectiveChannel sys φ
      let idNr : Matrix (Fin 1) (Fin 1) ℂ := 1
      let gramTx : Matrix (Fin 2) (Fin 2) ℂ := Cᴴ * C
      Fintype.card (Fin 1) ≠ Fintype.card (Fin 2) ∧
        IsEmpty (Fin 1 ≃ Fin 2) ∧
        idNr 0 0 = 1 ∧
        gramTx 0 1 ≠ 0 := by
  refine ⟨⟨1, Matrix.of (fun _ _ ↦ 1), 0⟩, fun _ ↦ 1, ?_⟩
  refine ⟨by decide, ⟨fun e ↦ by have h := Fintype.card_congr e; simp at h⟩, by simp, ?_⟩
  simp [Matrix.mul_apply, effectiveChannel_apply]

/-- For every real SNR, the matrix `1 + (snr : ℂ) • (C * Cᴴ)` is Hermitian, so its determinant
has zero imaginary part (`det.im = 0`). Thus the real-part projection `.det.re` in
`mimoAchievableRate` drops no imaginary component. -/
theorem mimoGram_det_im_zero {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (snr : ℝ) (φ : Fin N → ℂ) :
    (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det.im = 0 := by
  have hHerm :
      (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).IsHermitian :=
    Matrix.isHermitian_one.add
      ((Matrix.isHermitian_mul_conjTranspose_self (effectiveChannel sys φ)).smul
        (isSelfAdjoint_iff.mpr (Complex.conj_ofReal snr)))
  have hStar :
      starRingEnd ℂ (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det =
        (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det := by
    change star (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det = _
    rw [← Matrix.det_conjTranspose, hHerm.eq]
  exact Complex.conj_eq_iff_im.mp hStar

open scoped ComplexOrder in
/-- For `0 ≤ snr`, the MIMO Gram matrix `(snr : ℂ) • (C * Cᴴ)` is positive semidefinite, so
`1 ≤ (1 + (snr : ℂ) • (C * Cᴴ)).det.re`. Together with `mimoGram_det_im_zero`, the capacity
determinant is real and `≥ 1`. -/
theorem one_le_mimoGram_det_re {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    {snr : ℝ} (hsnr : 0 ≤ snr) (φ : Fin N → ℂ) :
    1 ≤ (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det.re := by
  rw [Complex.coe_smul]
  have hCC : (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self (effectiveChannel sys φ)ᴴ
  have hDet := Matrix.PosSemidef.one_le_re_det_one_add (hCC.smul hsnr)
  rwa [RCLike.re_eq_complex_re] at hDet

/-- Nonnegativity of `mimoAchievableRate sys snr φ` when `0 ≤ snr` for every RIS phase vector
`φ : Fin N → ℂ`. -/
theorem mimoAchievableRate_nonneg {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    {snr : ℝ} (hsnr : 0 ≤ snr) (φ : Fin N → ℂ) :
    0 ≤ mimoAchievableRate sys snr φ := by
  rw [mimoAchievableRate_def]
  exact Real.logb_nonneg (by norm_num) (one_le_mimoGram_det_re sys hsnr φ)

/-! ### 2. SISO Specialization and Exact Phase Equalization -/

private lemma complex_mul_star_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma norm_unitDir (z : ℂ) :
    ‖if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)‖ = 1 := by
  by_cases hz : z = 0 <;> simp [hz]

private lemma norm_mul_unitDir (z : ℂ) :
    (‖z‖ : ℂ) * (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private lemma unitDir_mul_conj (z : ℂ) :
    (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) *
      starRingEnd ℂ (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir]
  norm_num

/-- Entrywise identification of the `1 × 1` MIMO effective channel with `sisoEffectiveScalar`. -/
theorem effectiveChannel_siso {N : ℕ} (sys : RisMimoChannel 1 1 N) (φ : Fin N → ℂ) :
    effectiveChannel sys φ 0 0 =
      sisoEffectiveScalar (fun i ↦ sys.G 0 i) (fun i ↦ sys.H i 0) (sys.D 0 0) φ := by
  simp [effectiveChannel_apply, sisoEffectiveScalar_def, add_comm]

/-- Reduction of the general MIMO achievable rate to `sisoAchievableRate` when `Nt = Nr = 1`. -/
@[simp, grind =]
theorem mimoAchievableRate_siso {N : ℕ} (sys : RisMimoChannel 1 1 N)
    (snr : ℝ) (φ : Fin N → ℂ) :
    mimoAchievableRate sys snr φ =
      sisoAchievableRate (fun i ↦ sys.G 0 i) (fun i ↦ sys.H i 0) (sys.D 0 0) snr φ := by
  rw [mimoAchievableRate_def, sisoAchievableRate_def, Matrix.det_fin_one]
  have hEntry :
      (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)) 0 0 =
        1 + (snr : ℂ) *
          ((‖sisoEffectiveScalar (fun i ↦ sys.G 0 i) (fun i ↦ sys.H i 0) (sys.D 0 0) φ‖ ^ 2 :
            ℝ) : ℂ) := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.conjTranspose_apply, effectiveChannel_siso,
      complex_mul_star_eq_norm_sq]
  rw [hEntry, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]

/-- Triangle-inequality upper bound on the SISO effective channel magnitude for passive RIS
reflection coefficients (`∀ i, ‖φ i‖ ≤ 1`). -/
theorem norm_sisoEffectiveScalar_le {N : ℕ} (g h : Fin N → ℂ) (d : ℂ)
    {φ : Fin N → ℂ} (hφ : ∀ i : Fin N, ‖φ i‖ ≤ 1) :
    ‖sisoEffectiveScalar g h d φ‖ ≤ ‖d‖ + ∑ i : Fin N, ‖g i‖ * ‖h i‖ := by
  rw [sisoEffectiveScalar_def]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_mul]
  simpa using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hφ i) (norm_nonneg (g i))) (norm_nonneg (h i))

/-- Explicit unit-modulus phase-equalizing RIS reflection vector aligning every reflected path
`g i * φ i * h i` with the phase of the direct path `d`. -/
noncomputable def sisoOptimalPhase {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) : Fin N → ℂ :=
  fun i ↦
    (if d = 0 then (1 : ℂ) else d / (‖d‖ : ℂ)) *
      starRingEnd ℂ (if g i * h i = 0 then (1 : ℂ) else (g i * h i) / (‖g i * h i‖ : ℂ))

/-- Definitional unfolding of `sisoOptimalPhase`. -/
theorem sisoOptimalPhase_def {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) :
    sisoOptimalPhase g h d = fun i ↦
      (if d = 0 then (1 : ℂ) else d / (‖d‖ : ℂ)) *
        starRingEnd ℂ (if g i * h i = 0 then (1 : ℂ) else (g i * h i) / (‖g i * h i‖ : ℂ)) := by
  ext i
  rw [sisoOptimalPhase]

@[simp, grind =]
theorem norm_sisoOptimalPhase {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) (i : Fin N) :
    ‖sisoOptimalPhase g h d i‖ = 1 := by
  rw [sisoOptimalPhase_def, norm_mul, Complex.norm_conj, norm_unitDir, norm_unitDir, one_mul]

/-- Coherent phase alignment: `sisoOptimalPhase` achieves the exact triangle-inequality upper bound
`‖d‖ + ∑ i, ‖g i‖ * ‖h i‖`. -/
@[simp, grind =]
theorem norm_sisoEffectiveScalar_optimal {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) :
    ‖sisoEffectiveScalar g h d (sisoOptimalPhase g h d)‖ =
      ‖d‖ + ∑ i : Fin N, ‖g i‖ * ‖h i‖ := by
  set u : ℂ := if d = 0 then (1 : ℂ) else d / (‖d‖ : ℂ)
  have huNorm : ‖u‖ = 1 := norm_unitDir d
  have hdEq : d = (‖d‖ : ℂ) * u := (norm_mul_unitDir d).symm
  have hTerm : ∀ i : Fin N,
      g i * sisoOptimalPhase g h d i * h i = ((‖g i‖ * ‖h i‖ : ℝ) : ℂ) * u := by
    intro i
    set v : ℂ := if g i * h i = 0 then (1 : ℂ) else (g i * h i) / (‖g i * h i‖ : ℂ)
    have hvConj : v * starRingEnd ℂ v = 1 := unitDir_mul_conj (g i * h i)
    have hghEq : g i * h i = (‖g i * h i‖ : ℂ) * v := (norm_mul_unitDir (g i * h i)).symm
    calc
      g i * sisoOptimalPhase g h d i * h i
          = (g i * h i) * (u * starRingEnd ℂ v) := by rw [sisoOptimalPhase_def]; ring
      _ = ((‖g i * h i‖ : ℂ) * v) * (u * starRingEnd ℂ v) := by nth_rw 1 [hghEq]
      _ = (‖g i * h i‖ : ℂ) * u * (v * starRingEnd ℂ v) := by ring
      _ = ((‖g i‖ * ‖h i‖ : ℝ) : ℂ) * u := by
            rw [hvConj, mul_one, norm_mul, Complex.ofReal_mul]
  have hSum :
      sisoEffectiveScalar g h d (sisoOptimalPhase g h d) =
        ((‖d‖ + ∑ i : Fin N, ‖g i‖ * ‖h i‖ : ℝ) : ℂ) * u := by
    rw [sisoEffectiveScalar_def]
    simp_rw [hTerm, ← Finset.sum_mul]
    nth_rw 1 [hdEq]
    rw [← add_mul]
    push_cast
    rfl
  rw [hSum, norm_mul, huNorm, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  exact add_nonneg (norm_nonneg d)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg (g i)) (norm_nonneg (h i)))

private lemma sisoAchievableRate_le_optimal {N : ℕ} (g h : Fin N → ℂ) (d : ℂ)
    {snr : ℝ} (hsnr : 0 ≤ snr) {φ : Fin N → ℂ} (hφ : ∀ i : Fin N, ‖φ i‖ ≤ 1) :
    sisoAchievableRate g h d snr φ ≤
      Real.logb 2 (1 + snr * (‖d‖ + ∑ i : Fin N, ‖g i‖ * ‖h i‖) ^ 2) := by
  rw [sisoAchievableRate_def]
  have hSq :
      ‖sisoEffectiveScalar g h d φ‖ ^ 2 ≤ (‖d‖ + ∑ i : Fin N, ‖g i‖ * ‖h i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sisoEffectiveScalar_le g h d hφ) 2
  have hArgPos : 0 < 1 + snr * ‖sisoEffectiveScalar g h d φ‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hsnr (sq_nonneg _))
  exact Real.logb_le_logb_of_le (by norm_num) hArgPos
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSq hsnr))

/-- Global optimality of unit-modulus RIS phase equalization for SISO achievable rate when
`0 ≤ snr`. -/
theorem sisoMaxRate_isGreatest {N : ℕ} (g h : Fin N → ℂ) (d : ℂ)
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    IsGreatest
      {r | ∃ φ : Fin N → ℂ, (∀ i, ‖φ i‖ = 1) ∧ r = sisoAchievableRate g h d snr φ}
      (Real.logb 2 (1 + snr * (‖d‖ + ∑ i : Fin N, ‖g i‖ * ‖h i‖) ^ 2)) := by
  refine ⟨⟨sisoOptimalPhase g h d, norm_sisoOptimalPhase g h d, ?_⟩, ?_⟩
  · rw [sisoAchievableRate_def, norm_sisoEffectiveScalar_optimal]
  · rintro r ⟨φ, hφ, rfl⟩
    exact sisoAchievableRate_le_optimal g h d hsnr fun i ↦ (hφ i).le

/-- Global optimality of `sisoOptimalPhase` over all passive RIS reflection vectors
`‖φ i‖ ≤ 1` when `0 ≤ snr`. -/
theorem sisoMaxRate_passive_eq {N : ℕ} (g h : Fin N → ℂ) (d : ℂ)
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    IsGreatest
      {r | ∃ φ : Fin N → ℂ, (∀ i, ‖φ i‖ ≤ 1) ∧ r = sisoAchievableRate g h d snr φ}
      (Real.logb 2 (1 + snr * (‖d‖ + ∑ i : Fin N, ‖g i‖ * ‖h i‖) ^ 2)) := by
  refine ⟨⟨sisoOptimalPhase g h d, fun i ↦ (norm_sisoOptimalPhase g h d i).le, ?_⟩, ?_⟩
  · rw [sisoAchievableRate_def, norm_sisoEffectiveScalar_optimal]
  · rintro r ⟨φ, hφ, rfl⟩
    exact sisoAchievableRate_le_optimal g h d hsnr hφ

/-- Strict throughput gain of optimal RIS phase equalization over the direct link (`φ = 0`)
whenever `0 < snr` and at least one reflected path has nonzero gain (`0 < ∑ i, ‖g i‖ * ‖h i‖`). -/
theorem sisoDirectRate_lt_optimal {N : ℕ} (g h : Fin N → ℂ) (d : ℂ)
    {snr : ℝ} (hsnr : 0 < snr) (hgh : 0 < ∑ i : Fin N, ‖g i‖ * ‖h i‖) :
    sisoAchievableRate g h d snr 0 <
      sisoAchievableRate g h d snr (sisoOptimalPhase g h d) := by
  rw [sisoAchievableRate_def, sisoAchievableRate_def, sisoEffectiveScalar_zero_phase,
    norm_sisoEffectiveScalar_optimal]
  set B : ℝ := ∑ i : Fin N, ‖g i‖ * ‖h i‖
  have hSqLt : ‖d‖ ^ 2 < (‖d‖ + B) ^ 2 := by
    have hExpand : (‖d‖ + B) ^ 2 = ‖d‖ ^ 2 + (2 * ‖d‖ * B + B ^ 2) := by ring
    have hDiffPos : 0 < 2 * ‖d‖ * B + B ^ 2 :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg d)) hgh.le)
        (sq_pos_of_pos hgh)
    linarith
  have hArgLt : 1 + snr * ‖d‖ ^ 2 < 1 + snr * (‖d‖ + B) ^ 2 :=
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hSqLt hsnr)
  have hArgPos : 0 < 1 + snr * ‖d‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hsnr.le (sq_nonneg _))
  exact Real.logb_lt_logb (by norm_num) hArgPos hArgLt

/-! ### 3. MIMO Phase Optimization (Section II, Eq. `(2)`) -/

/-- Set of unit-modulus RIS reflection vectors `φ : Fin N → ℂ` (`‖φ i‖ = 1` for all `i`). -/
@[expose]
def unitModulusPhases (N : ℕ) : Set (Fin N → ℂ) :=
  {φ | ∀ i : Fin N, ‖φ i‖ = 1}

@[simp, grind =]
theorem mem_unitModulusPhases_iff {N : ℕ} (φ : Fin N → ℂ) :
    φ ∈ unitModulusPhases N ↔ ∀ i : Fin N, ‖φ i‖ = 1 :=
  Iff.rfl

/-- Maximum MIMO achievable spectral efficiency (bits/s/Hz) over unit-modulus RIS phase shifts
`Φ = diag(φ)` with `‖φ i‖ = 1`. -/
noncomputable def mimoMaxRate {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N) (snr : ℝ) : ℝ :=
  sSup ((mimoAchievableRate sys snr) '' unitModulusPhases N)

/-- Definitional unfolding of `mimoMaxRate`. -/
theorem mimoMaxRate_def {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N) (snr : ℝ) :
    mimoMaxRate sys snr = sSup ((mimoAchievableRate sys snr) '' unitModulusPhases N) := by
  rw [mimoMaxRate]

/-- Compactness of the unit-modulus RIS phase torus `(S^1)^N ⊆ (Fin N → ℂ)`. -/
theorem isCompact_unitModulusPhases (N : ℕ) : IsCompact (unitModulusPhases N) := by
  have hEq :
      unitModulusPhases N = Set.univ.pi (fun _ : Fin N ↦ Metric.sphere (0 : ℂ) 1) := by
    ext φ
    simp [mem_unitModulusPhases_iff]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

private lemma continuous_mimoGramDetRe {Nt Nr N : ℕ}
    (sys : RisMimoChannel Nt Nr N) (snr : ℝ) :
    Continuous
      (fun φ : Fin N → ℂ ↦
        (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det.re) := by
  have hDiag : Continuous (Matrix.diagonal : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) :=
    continuous_matrix fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa using continuous_apply i
      · simp [hij, continuous_const]
  have hC : Continuous (effectiveChannel sys) := by
    rw [show effectiveChannel sys = fun φ ↦ sys.G * Matrix.diagonal φ * sys.H + sys.D from
      funext (effectiveChannel_def sys)]
    exact ((continuous_const.matrix_mul hDiag).matrix_mul continuous_const).add continuous_const
  have hGram :
      Continuous
        (fun φ : Fin N → ℂ ↦
          (1 : Matrix (Fin Nr) (Fin Nr) ℂ) +
            (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)) :=
    continuous_const.add
      ((continuous_const : Continuous fun _ : Fin N → ℂ ↦ (snr : ℂ)).smul
        (hC.matrix_mul hC.matrix_conjTranspose))
  exact Complex.continuous_re.comp hGram.matrix_det

private lemma exists_isMaxOn_logb_two_comp {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsCompact C) (hne : C.Nonempty) {g : X → ℝ} (hg : Continuous g)
    (hgpos : ∀ x ∈ C, 0 < g x) :
    ∃ x ∈ C, IsMaxOn (fun x ↦ Real.logb 2 (g x)) C x :=
  hC.exists_isMaxOn hne (ContinuousOn.logb hg.continuousOn fun x hx ↦ (hgpos x hx).ne')

open scoped ComplexOrder in
/-- Existence of a globally rate-maximizing unit-modulus RIS phase configuration over
`unitModulusPhases N` when `0 ≤ snr`. -/
theorem exists_isMaxOn_mimoAchievableRate {Nt Nr N : ℕ}
    (sys : RisMimoChannel Nt Nr N) {snr : ℝ} (hsnr : 0 ≤ snr) :
    ∃ φ ∈ unitModulusPhases N,
      IsMaxOn (mimoAchievableRate sys snr) (unitModulusPhases N) φ := by
  have hEq :
      mimoAchievableRate sys snr =
        fun φ ↦ Real.logb 2
          ((1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det.re) := by
    ext φ
    exact mimoAchievableRate_def sys snr φ
  have hPos : ∀ φ ∈ unitModulusPhases N,
      0 < (1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det.re := by
    intro φ _
    rw [Complex.coe_smul]
    have hCC : (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using
        Matrix.posSemidef_conjTranspose_mul_self (effectiveChannel sys φ)ᴴ
    have hDet := Matrix.PosSemidef.one_le_re_det_one_add (hCC.smul hsnr)
    rw [RCLike.re_eq_complex_re] at hDet
    exact zero_lt_one.trans_le hDet
  rw [hEq]
  exact exists_isMaxOn_logb_two_comp (isCompact_unitModulusPhases N)
    ⟨fun _ ↦ 1, fun _ ↦ norm_one⟩ (continuous_mimoGramDetRe sys snr) hPos

/-- Attainment of `mimoMaxRate sys snr` as the greatest achievable MIMO rate over
`unitModulusPhases N` when `0 ≤ snr`. -/
theorem mimoMaxRate_isGreatest {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    IsGreatest ((mimoAchievableRate sys snr) '' unitModulusPhases N) (mimoMaxRate sys snr) := by
  obtain ⟨φ₀, hφ₀, hmax⟩ := exists_isMaxOn_mimoAchievableRate sys hsnr
  have hmem :
      mimoAchievableRate sys snr φ₀ ∈ (mimoAchievableRate sys snr) '' unitModulusPhases N :=
    ⟨φ₀, hφ₀, rfl⟩
  have hub :
      mimoAchievableRate sys snr φ₀ ∈
        upperBounds ((mimoAchievableRate sys snr) '' unitModulusPhases N) := by
    rintro r ⟨φ, hφ, rfl⟩
    exact hmax hφ
  have hSup : mimoMaxRate sys snr = mimoAchievableRate sys snr φ₀ := by
    rw [mimoMaxRate_def]
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)
  rw [hSup]
  exact ⟨hmem, hub⟩

/-- Closed-form evaluation of `mimoMaxRate` in the SISO specialization (`Nt = Nr = 1`) for
`0 ≤ snr`: `mimoMaxRate sys snr = log₂(1 + snr * (‖D₀₀‖ + ∑ i, ‖G₀ᵢ‖ * ‖Hᵢ₀‖)²)`. -/
theorem mimoMaxRate_siso {N : ℕ} (sys : RisMimoChannel 1 1 N) {snr : ℝ} (hsnr : 0 ≤ snr) :
    mimoMaxRate sys snr =
      Real.logb 2 (1 + snr * (‖sys.D 0 0‖ + ∑ i : Fin N, ‖sys.G 0 i‖ * ‖sys.H i 0‖) ^ 2) := by
  have hSet :
      (mimoAchievableRate sys snr) '' unitModulusPhases N =
        {r | ∃ φ : Fin N → ℂ, (∀ i, ‖φ i‖ = 1) ∧
          r = sisoAchievableRate (fun i ↦ sys.G 0 i) (fun i ↦ sys.H i 0) (sys.D 0 0) snr φ} := by
    ext r
    simp [mem_unitModulusPhases_iff, mimoAchievableRate_siso, eq_comm]
  have h1 := mimoMaxRate_isGreatest sys hsnr
  rw [hSet] at h1
  exact h1.unique (sisoMaxRate_isGreatest _ _ _ hsnr)

/-! ### 4. Concrete Intended-Domain Benchmark Instantiations -/

/-- Non-degenerate 256-element SISO RIS channel benchmark (`Nt = 1`, `Nr = 1`, `N = 256`). -/
noncomputable def sisoBenchmark256 : RisMimoChannel 1 1 256 where
  H := Matrix.of (fun i _ ↦ (((i : ℕ) + 1 : ℝ) : ℂ) / 256)
  G := Matrix.of (fun _ j ↦ Complex.I / (((j : ℕ) + 1 : ℝ) : ℂ))
  D := Matrix.of (fun _ _ ↦ (1 + Complex.I) / 4)

/-- Definitional unfolding of `sisoBenchmark256`. -/
theorem sisoBenchmark256_def :
    sisoBenchmark256 =
      ⟨Matrix.of (fun i _ ↦ (((i : ℕ) + 1 : ℝ) : ℂ) / 256),
       Matrix.of (fun _ j ↦ Complex.I / (((j : ℕ) + 1 : ℝ) : ℂ)),
       Matrix.of (fun _ _ ↦ (1 + Complex.I) / 4)⟩ := by
  rw [sisoBenchmark256]

@[simp, grind =]
theorem sisoBenchmark256_H_apply (i : Fin 256) (j : Fin 1) :
    sisoBenchmark256.H i j = (((i : ℕ) + 1 : ℝ) : ℂ) / 256 := by rw [sisoBenchmark256]; rfl

@[simp, grind =]
theorem sisoBenchmark256_G_apply (i : Fin 1) (j : Fin 256) :
    sisoBenchmark256.G i j = Complex.I / (((j : ℕ) + 1 : ℝ) : ℂ) := by rw [sisoBenchmark256]; rfl

@[simp, grind =]
theorem sisoBenchmark256_D_apply (i j : Fin 1) :
    sisoBenchmark256.D i j = (1 + Complex.I) / 4 := by rw [sisoBenchmark256]; rfl

/-- Strict cascade gain positivity for `sisoBenchmark256`, witnessing the hypotheses of
`sisoDirectRate_lt_optimal` on a 256-element SISO RIS system. -/
private lemma sisoBenchmark256_cascadeGain_pos :
    0 < ∑ i : Fin 256, ‖sisoBenchmark256.G 0 i‖ * ‖sisoBenchmark256.H i 0‖ := by
  refine Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ⟨0, Finset.mem_univ 0, ?_⟩
  simp

/-- Strict achievable rate improvement on `sisoBenchmark256` at `snr = 100`. -/
theorem sisoBenchmark256_strict_rate_gain :
    sisoAchievableRate (fun i ↦ sisoBenchmark256.G 0 i) (fun i ↦ sisoBenchmark256.H i 0)
      (sisoBenchmark256.D 0 0) 100 0 <
    sisoAchievableRate (fun i ↦ sisoBenchmark256.G 0 i) (fun i ↦ sisoBenchmark256.H i 0)
      (sisoBenchmark256.D 0 0) 100
      (sisoOptimalPhase (fun i ↦ sisoBenchmark256.G 0 i) (fun i ↦ sisoBenchmark256.H i 0)
        (sisoBenchmark256.D 0 0)) :=
  sisoDirectRate_lt_optimal _ _ _ (by norm_num) sisoBenchmark256_cascadeGain_pos

/-- Strict achievable rate improvement on `sisoBenchmark256` at the operating SNR
`snr = 10 ^ 13` (`P_t = 30 dBm = 1 W`, `σ^2 = -100 dBm = 10^{-13} W`). -/
theorem sisoBenchmark256_operating_snr_gain :
    sisoAchievableRate (fun i ↦ sisoBenchmark256.G 0 i) (fun i ↦ sisoBenchmark256.H i 0)
      (sisoBenchmark256.D 0 0) (10 ^ 13) 0 <
    sisoAchievableRate (fun i ↦ sisoBenchmark256.G 0 i) (fun i ↦ sisoBenchmark256.H i 0)
      (sisoBenchmark256.D 0 0) (10 ^ 13)
      (sisoOptimalPhase (fun i ↦ sisoBenchmark256.G 0 i) (fun i ↦ sisoBenchmark256.H i 0)
        (sisoBenchmark256.D 0 0)) :=
  sisoDirectRate_lt_optimal _ _ _ (by norm_num) sisoBenchmark256_cascadeGain_pos

/-- Non-degenerate `2 × 2` MIMO RIS channel benchmark with `N = 4` RIS elements. -/
noncomputable def mimoBenchmark2x2 : RisMimoChannel 2 2 4 where
  H := Matrix.of (fun i j ↦ (((i : ℕ) + 1 : ℝ) : ℂ) + Complex.I * (((j : ℕ) : ℝ) : ℂ))
  G := Matrix.of (fun i j ↦ (1 : ℂ) / (((i : ℕ) + (j : ℕ) + 1 : ℝ) : ℂ))
  D := Matrix.of (fun i j ↦ if i = j then (2 : ℂ) else Complex.I)

/-- Definitional unfolding of `mimoBenchmark2x2`. -/
theorem mimoBenchmark2x2_def :
    mimoBenchmark2x2 =
      ⟨Matrix.of (fun i j ↦ (((i : ℕ) + 1 : ℝ) : ℂ) + Complex.I * (((j : ℕ) : ℝ) : ℂ)),
       Matrix.of (fun i j ↦ (1 : ℂ) / (((i : ℕ) + (j : ℕ) + 1 : ℝ) : ℂ)),
       Matrix.of (fun i j ↦ if i = j then (2 : ℂ) else Complex.I)⟩ := by
  rw [mimoBenchmark2x2]

@[simp, grind =]
theorem mimoBenchmark2x2_H_apply (i : Fin 4) (j : Fin 2) :
    mimoBenchmark2x2.H i j =
      (((i : ℕ) + 1 : ℝ) : ℂ) + Complex.I * (((j : ℕ) : ℝ) : ℂ) := by
  rw [mimoBenchmark2x2]; rfl

@[simp, grind =]
theorem mimoBenchmark2x2_G_apply (i : Fin 2) (j : Fin 4) :
    mimoBenchmark2x2.G i j = (1 : ℂ) / (((i : ℕ) + (j : ℕ) + 1 : ℝ) : ℂ) := by
  rw [mimoBenchmark2x2]; rfl

@[simp, grind =]
theorem mimoBenchmark2x2_D_apply (i j : Fin 2) :
    mimoBenchmark2x2.D i j = if i = j then (2 : ℂ) else Complex.I := by
  rw [mimoBenchmark2x2]; rfl

/-- Nonsingularity of the direct `2 × 2` channel matrix in `mimoBenchmark2x2` (`det D = 5 ≠ 0`). -/
theorem mimoBenchmark2x2_det_D_ne_zero : mimoBenchmark2x2.D.det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [mimoBenchmark2x2_D_apply, ↓reduceIte]
  norm_num

/-- Equality of receiver-side and transmitter-side MIMO achievable rates on `mimoBenchmark2x2`. -/
theorem mimoBenchmark2x2_rate_eq_conj :
    mimoAchievableRate mimoBenchmark2x2 100 (fun _ ↦ 1) =
      mimoAchievableRateConj mimoBenchmark2x2 100 (fun _ ↦ 1) :=
  mimoAchievableRate_eq_conj mimoBenchmark2x2 100 (fun _ ↦ 1)

/-- Greatest-element attainment of `mimoMaxRate` on the `2 × 2` MIMO benchmark channel
`mimoBenchmark2x2` at operating SNR `10 ^ 13`. -/
theorem mimoBenchmark2x2_maxRate_isGreatest :
    IsGreatest ((mimoAchievableRate mimoBenchmark2x2 (10 ^ 13)) '' unitModulusPhases 4)
      (mimoMaxRate mimoBenchmark2x2 (10 ^ 13)) :=
  mimoMaxRate_isGreatest mimoBenchmark2x2 (by norm_num)

open scoped ComplexOrder in
/-- Strict positivity of `mimoMaxRate mimoBenchmark2x2 (10 ^ 13)` on the `2 × 2` MIMO benchmark
channel at operating SNR `10 ^ 13`, witnessing non-vacuity and strict positive throughput. -/
theorem mimoBenchmark2x2_maxRate_pos :
    0 < mimoMaxRate mimoBenchmark2x2 (10 ^ 13) := by
  let φ : Fin 4 → ℂ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 2) ℂ := effectiveChannel mimoBenchmark2x2 φ
  let M : Matrix (Fin 2) (Fin 2) ℂ := C * Cᴴ
  let snr : ℝ := 10 ^ 13
  have hsnr : 0 < snr := by positivity
  have hMpsd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Cᴴ
  have hMdet_nonneg : 0 ≤ M.det.re := (Complex.nonneg_iff.mp hMpsd.det_nonneg).1
  have hM00 : (M 0 0).re = ‖C 0 0‖ ^ 2 + ‖C 0 1‖ ^ 2 := by
    have h00 : M 0 0 = C 0 0 * star (C 0 0) + C 0 1 * star (C 0 1) := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    rw [h00, complex_mul_star_eq_norm_sq, complex_mul_star_eq_norm_sq,
      ← Complex.ofReal_add, Complex.ofReal_re]
  have hM11 : (M 1 1).re = ‖C 1 0‖ ^ 2 + ‖C 1 1‖ ^ 2 := by
    have h11 : M 1 1 = C 1 0 * star (C 1 0) + C 1 1 * star (C 1 1) := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    rw [h11, complex_mul_star_eq_norm_sq, complex_mul_star_eq_norm_sq,
      ← Complex.ofReal_add, Complex.ofReal_re]
  have hC00 : C 0 0 = 6 := by
    simp only [C, φ, effectiveChannel_apply, mimoBenchmark2x2_G_apply,
      mimoBenchmark2x2_H_apply, mimoBenchmark2x2_D_apply, Fin.sum_univ_four]
    norm_num
  have hM00_pos : 0 < (M 0 0).re := by
    rw [hM00, hC00]
    norm_num
    positivity
  have hM11_nonneg : 0 ≤ (M 1 1).re := by
    rw [hM11]
    positivity
  have hDetEq :
      (1 + (snr : ℂ) • M).det.re =
        1 + snr * ((M 0 0).re + (M 1 1).re) + snr ^ 2 * M.det.re := by
    rw [Matrix.det_fin_two]
    have hAlg :
        (1 + (snr : ℂ) • M) 0 0 * (1 + (snr : ℂ) • M) 1 1 -
            (1 + (snr : ℂ) • M) 0 1 * (1 + (snr : ℂ) • M) 1 0 =
          1 + (snr : ℂ) * (M 0 0 + M 1 1) +
            ((snr ^ 2 : ℝ) : ℂ) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_apply, smul_eq_mul,
        zero_add, Complex.ofReal_pow]
      ring
    rw [hAlg, ← Matrix.det_fin_two]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hOneLt : 1 < (1 + (snr : ℂ) • M).det.re := by
    rw [hDetEq]
    have h1 : 0 < snr * ((M 0 0).re + (M 1 1).re) :=
      mul_pos hsnr (add_pos_of_pos_of_nonneg hM00_pos hM11_nonneg)
    have h2 : 0 ≤ snr ^ 2 * M.det.re := mul_nonneg (sq_nonneg snr) hMdet_nonneg
    linarith
  have hRatePos : 0 < mimoAchievableRate mimoBenchmark2x2 (10 ^ 13) φ := by
    rw [mimoAchievableRate_def]
    exact Real.logb_pos (by norm_num) hOneLt
  have hLeMax :
      mimoAchievableRate mimoBenchmark2x2 (10 ^ 13) φ ≤
        mimoMaxRate mimoBenchmark2x2 (10 ^ 13) :=
    mimoBenchmark2x2_maxRate_isGreatest.2 ⟨φ, fun _ ↦ norm_one, rfl⟩
  exact hRatePos.trans_le hLeMax

/-! ### 5. Single-RIS Corridor Power, Euclidean Geometry, Scaling, and Symmetry -/

private lemma euclidean2_dist_sq (a b y z : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[y, z] ^ 2 = (a - y) ^ 2 + (b - z) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

@[simp]
theorem risAdditionalPower_nonneg {S r z y : ℝ} (hS : 0 ≤ S) :
    0 ≤ risAdditionalPower S r z y :=
  div_nonneg hS (mul_nonneg (by positivity) (by positivity))

/-- Strict positivity of `risAdditionalPower` when `0 < S` and both squared-distance factors are
nonzero. -/
theorem risAdditionalPower_pos_of_ne_zero {S r z y : ℝ} (hS : 0 < S)
    (h1 : y ^ 2 + z ^ 2 ≠ 0) (h2 : (r - y) ^ 2 + z ^ 2 ≠ 0) :
    0 < risAdditionalPower S r z y :=
  div_pos hS (mul_pos (lt_of_le_of_ne (by positivity) h1.symm)
    (lt_of_le_of_ne (by positivity) h2.symm))

/-- Strict positivity of `risAdditionalPower` when `0 < S` and `z ≠ 0`. -/
theorem risAdditionalPower_pos {S r z y : ℝ} (hS : 0 < S) (hz : z ≠ 0) :
    0 < risAdditionalPower S r z y :=
  risAdditionalPower_pos_of_ne_zero hS (by positivity) (by positivity)

/-- Planar Euclidean distance-squared formulation of `risAdditionalPower`: with transmitter at
`!₂[0, 0]`, receiver at `!₂[r, 0]`, and RIS element at `!₂[y, z]` in `EuclideanSpace ℝ (Fin 2)`,
`risAdditionalPower S r z y` equals `S / (dist Tx RIS ^ 2 * dist Rx RIS ^ 2)`. -/
theorem risAdditionalPower_eq_euclidean_dist_sq (S r z y : ℝ) :
    risAdditionalPower S r z y =
      S / (dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[y, z] ^ 2 *
        dist (!₂[r, 0] : EuclideanSpace ℝ (Fin 2)) !₂[y, z] ^ 2) := by
  rw [risAdditionalPower_def, euclidean2_dist_sq 0 0 y z, euclidean2_dist_sq r 0 y z]
  ring

/-- Adding a passive RIS (`0 ≤ S`) never decreases total received power relative to the direct
line-of-sight link. -/
theorem le_totalReceivedPower {Plos S r z y : ℝ} (hS : 0 ≤ S) :
    Plos ≤ totalReceivedPower Plos S r z y :=
  le_add_of_nonneg_right (risAdditionalPower_nonneg hS)

/-- Strict received power improvement over the direct line-of-sight link when `0 < S` and
`z ≠ 0`. -/
theorem lt_totalReceivedPower {Plos S r z y : ℝ} (hS : 0 < S) (hz : z ≠ 0) :
    Plos < totalReceivedPower Plos S r z y :=
  lt_add_of_pos_right Plos (risAdditionalPower_pos hS hz)

@[grind <=]
theorem normalizedExactPower_nonneg {S q p : ℝ} (hS : 0 ≤ S) :
    0 ≤ normalizedExactPower S q p :=
  risAdditionalPower_nonneg hS

/-- Strict positivity of `normalizedExactPower` when `0 < S` and `q ≠ 0`. -/
theorem normalizedExactPower_pos {S q p : ℝ} (hS : 0 < S) (hq : q ≠ 0) :
    0 < normalizedExactPower S q p :=
  risAdditionalPower_pos hS hq

/-- Spatial scaling law for single-RIS additional power with respect to the transmitter-receiver
distance `r ≠ 0` and lateral offset `z ≠ 0`:
`P_RIS(r, z; y) = (1 / r ^ 4) * P_RIS(1, z / r; y / r)`. -/
theorem risAdditionalPower_scaling (S : ℝ) {r z : ℝ} (hr : r ≠ 0) (hz : z ≠ 0) (y : ℝ) :
    risAdditionalPower S r z y =
      (1 / r ^ 4) * normalizedExactPower S (z / r) (y / r) := by
  rw [risAdditionalPower_def, normalizedExactPower_eq,
    show ((y / r) ^ 2 + (z / r) ^ 2) * ((1 - y / r) ^ 2 + (z / r) ^ 2) =
      ((y ^ 2 + z ^ 2) * ((r - y) ^ 2 + z ^ 2)) / r ^ 4 by field_simp]
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr
  have hDen : (y ^ 2 + z ^ 2) * ((r - y) ^ 2 + z ^ 2) ≠ 0 := by positivity
  field_simp

/-- Ratio form of the spatial scaling law for `r ≠ 0` and `z ≠ 0`:
`P_RIS(r, z; y) = ((z / r) / z) ^ 4 * P_RIS(1, z / r; y / r)`. -/
theorem risAdditionalPower_scaling_ratio (S : ℝ) {r z : ℝ} (hr : r ≠ 0) (hz : z ≠ 0) (y : ℝ) :
    risAdditionalPower S r z y =
      ((z / r) / z) ^ 4 * risAdditionalPower S 1 (z / r) (y / r) := by
  rw [risAdditionalPower_scaling S hr hz y, normalizedExactPower_def]
  field_simp

/-- Scale-equivalence invariance between two corridor geometries with identical normalized
height `q ≠ 0` and normalized horizontal coordinate `p`:
`r₁ ^ 4 * risAdditionalPower S r₁ (q * r₁) (p * r₁) =
r₂ ^ 4 * risAdditionalPower S r₂ (q * r₂) (p * r₂)` for `r₁ ≠ 0`, `r₂ ≠ 0`, and `q ≠ 0`. -/
theorem risAdditionalPower_system_equivalence (S : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) {q : ℝ} (hq : q ≠ 0) (p : ℝ) :
    r₁ ^ 4 * risAdditionalPower S r₁ (q * r₁) (p * r₁) =
      r₂ ^ 4 * risAdditionalPower S r₂ (q * r₂) (p * r₂) := by
  rw [risAdditionalPower_scaling S hr₁ (mul_ne_zero hq hr₁) (p * r₁),
    risAdditionalPower_scaling S hr₂ (mul_ne_zero hq hr₂) (p * r₂),
    mul_div_cancel_right₀ q hr₁, mul_div_cancel_right₀ p hr₁,
    mul_div_cancel_right₀ q hr₂, mul_div_cancel_right₀ p hr₂]
  have h1 : r₁ ^ 4 ≠ 0 := pow_ne_zero 4 hr₁
  have h2 : r₂ ^ 4 ≠ 0 := pow_ne_zero 4 hr₂
  field_simp

/-- Midpoint reflection symmetry `p ↦ 1 - p` of the normalized single-RIS additional power:
`normalizedExactPower S q (1 - p) = normalizedExactPower S q p`. -/
theorem normalizedExactPower_symm (S q p : ℝ) :
    normalizedExactPower S q (1 - p) = normalizedExactPower S q p := by
  simp only [normalizedExactPower_eq]
  ring

end Papers.arxiv_2105_07383
