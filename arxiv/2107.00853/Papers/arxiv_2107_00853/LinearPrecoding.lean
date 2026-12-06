module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_00853.PowerConstraints

/-!
# Reference Linear Precoding Methods: MRT, ZF, and RZF

Formalization of the reduced channel bridge and the reference multi-user MIMO downlink linear
precoding methods—Maximum Ratio Transmission (MRT), Zero-Forcing (ZF), and Regularized Zero-Forcing
(RZF)—following Sections 2.2.1–2.2.3 (lines 475–587) of Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov,
Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Channel reduction and matrix helpers**:
  `Papers.arxiv_2107_00853.truncLeftUnitary_mul_channel`,
  `Papers.arxiv_2107_00853.isUnit_real_diagonal`,
  `Papers.arxiv_2107_00853.conjTranspose_real_diagonal`,
  `Papers.arxiv_2107_00853.inv_diagonal_of_ne_zero`,
  `Papers.arxiv_2107_00853.frobenius_quadratic_sub_eq`,
  `Papers.arxiv_2107_00853.eq_of_frobenius_quadratic_le`.
- **Maximum Ratio Transmission (§2.2.1)**: `Papers.arxiv_2107_00853.mrtMatrix` (`_def`,
  `_apply`), `Papers.arxiv_2107_00853.mrtPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.mrtPerAntennaPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.hasTotalPower_mrtPrecoder`,
  `Papers.arxiv_2107_00853.hasPerAntennaPower_mrtPerAntennaPrecoder`,
  `Papers.arxiv_2107_00853.mimoOutput_conjDetector_mrt`,
  `Papers.arxiv_2107_00853.re_trace_mul_mrtPrecoder_le`,
  `Papers.arxiv_2107_00853.singleUser_conjEffSINR_mrtPrecoder_eq_suSINR`.
- **Zero-Forcing (§2.2.2)**: `Papers.arxiv_2107_00853.zfMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.zfPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.zfPerAntennaPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.hasTotalPower_zfPrecoder`,
  `Papers.arxiv_2107_00853.hasPerAntennaPower_zfPerAntennaPrecoder`,
  `Papers.arxiv_2107_00853.mul_zfMatrix_eq_one`,
  `Papers.arxiv_2107_00853.mimoOutput_conjDetector_zf`,
  `Papers.arxiv_2107_00853.zfMatrix_diag_mul_eq`,
  `Papers.arxiv_2107_00853.zfMatrix_channel_mul_truncSingMatrix`,
  `Papers.arxiv_2107_00853.totalPowerNormalize_zfMatrix_diag_mul`,
  `Papers.arxiv_2107_00853.perAntennaNormalize_zfMatrix_diag_mul`,
  `Papers.arxiv_2107_00853.singleUser_conjEffSINR_zfPrecoder_eq_suSINR`.
- **Regularized Zero-Forcing (§2.2.3)**: `Papers.arxiv_2107_00853.rzfMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.rzfPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.rzfPerAntennaPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.hasTotalPower_rzfPrecoder`,
  `Papers.arxiv_2107_00853.hasPerAntennaPower_rzfPerAntennaPrecoder`,
  `Papers.arxiv_2107_00853.posDef_mul_conjTranspose_add_smul`,
  `Papers.arxiv_2107_00853.isUnit_mul_conjTranspose_add_smul`,
  `Papers.arxiv_2107_00853.rzfMatrix_eq_inv_mul`,
  `Papers.arxiv_2107_00853.rzfObjective` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.rzfObjective_sub_eq`,
  `Papers.arxiv_2107_00853.rzfObjective_rzfMatrix_le`,
  `Papers.arxiv_2107_00853.eq_rzfMatrix_of_rzfObjective_le`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex` (`arXiv:2107.00853v6`):
- Section 2.2.1 (lines 479–495): MRT precoding, output form, and real signal trace optimality.
- Section 2.2.2 (Eq. (28), lines 501–532): ZF precoding,
  interference cancellation, and diagonal scaling invariance (Theorem 2.6).
- Section 2.2.3 (Eqs. (31), (33), lines 536–587): RZF positive
  definiteness, dual form, and completing-the-square optimality and uniqueness (Theorem 2.7,
  updated from `F` to `V` in `v6`).

## Formalization notes

See `Papers/arxiv_2107_00853/README.md` (`## Formalization Notes`) and `NormalizationErrata.lean`
for counterexamples demonstrating that Theorems 2.6 and 2.7 require unnormalized precoding
matrices rather than total-power normalized
precoders.
-/

public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Channel reduction bridge and diagonal matrix helpers -/

section ChannelBridge

/-- Multiplying the row-stacked channel `H` on the left by the truncated left singular matrix `Ũ`
yields the reduced channel `F = Ũ H = S̃ Ṽ`. -/
theorem truncLeftUnitary_mul_channel {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k)) :
    truncLeftUnitary U hLR * rowStackChannel H = truncSingMatrix s hLR * truncRightSing V hLR := by
  have hDecomp := (mainChannelDecomposition hSVD).1
  have hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ :=
    fun k ↦ (isUserReducedSVD_iff _ _ _ _).mp (hSVD k) |>.1
  rw [hDecomp]
  simp only [← Matrix.mul_assoc]
  exact truncLeftUnitary_mul_globalSing_mul_globalRightSing hLR hU

/-- A complex diagonal matrix with nonzero real diagonal entries is invertible (`IsUnit`). -/
theorem isUnit_real_diagonal {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {d : ιL → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal fun i ↦ (d i : ℂ)) :=
  Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (Complex.ofReal_ne_zero.mpr (hd i)))

/-- A complex diagonal matrix with real diagonal entries is Hermitian. -/
theorem conjTranspose_real_diagonal {ιL : Type*} [DecidableEq ιL] (d : ιL → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ))ᴴ = Matrix.diagonal fun i ↦ (d i : ℂ) := by
  rw [Matrix.diagonal_conjTranspose]
  simp

/-- The inverse of a diagonal matrix with nonzero complex entries is the diagonal matrix of
entrywise inverses. -/
theorem inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
  obtain ⟨u, rfl⟩ := Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (hd i)
  rw [Matrix.inv_diagonal, Ring.inverse_unit]
  congr 1
  ext i
  exact eq_inv_of_mul_eq_one_right (congr_fun u.mul_inv i)

end ChannelBridge

/-! ### Maximum Ratio Transmission (MRT) -/

section MRT

/-- Unnormalized Maximum Ratio Transmission (MRT) precoding matrix `W_MRT^0(V) = Vᴴ`. -/
@[expose]
def mrtMatrix {ιL : Type*} {T : ℕ} (V : Matrix ιL (Fin T) ℂ) : Matrix (Fin T) ιL ℂ :=
  Vᴴ

/-- Definitional equality for `mrtMatrix`. -/
theorem mrtMatrix_def {ιL : Type*} {T : ℕ} (V : Matrix ιL (Fin T) ℂ) :
    mrtMatrix V = Vᴴ := rfl

/-- Entrywise evaluation of `mrtMatrix`. -/
@[simp, grind =]
theorem mrtMatrix_apply {ιL : Type*} {T : ℕ} (V : Matrix ιL (Fin T) ℂ) (t : Fin T) (l : ιL) :
    mrtMatrix V t l = star (V l t) := rfl

/-- Total-power normalized MRT precoding matrix `W_MRT(V) = μ Vᴴ`. -/
@[expose]
noncomputable def mrtPrecoder {ιL : Type*} [Fintype ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) : Matrix (Fin T) ιL ℂ :=
  totalPowerNormalize (mrtMatrix V) P

/-- Definitional equality for `mrtPrecoder`. -/
theorem mrtPrecoder_def {ιL : Type*} [Fintype ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) :
    mrtPrecoder V P = totalPowerNormalize (mrtMatrix V) P := rfl

/-- Entrywise evaluation of `mrtPrecoder`. -/
@[simp, grind =]
theorem mrtPrecoder_apply {ιL : Type*} [Fintype ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) (t : Fin T) (l : ιL) :
    mrtPrecoder V P t l = (totalPowerScale (mrtMatrix V) P : ℂ) * star (V l t) := rfl

/-- Per-antenna normalized MRT precoding matrix. -/
@[expose]
noncomputable def mrtPerAntennaPrecoder {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) : Matrix (Fin T) ιL ℂ :=
  perAntennaNormalize (mrtMatrix V) P

/-- Definitional equality for `mrtPerAntennaPrecoder`. -/
theorem mrtPerAntennaPrecoder_def {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) :
    mrtPerAntennaPrecoder V P = perAntennaNormalize (mrtMatrix V) P := rfl

/-- Entrywise evaluation of `mrtPerAntennaPrecoder`. -/
@[simp, grind =]
theorem mrtPerAntennaPrecoder_apply {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) (t : Fin T) (l : ιL) :
    mrtPerAntennaPrecoder V P t l = (perAntennaScale (mrtMatrix V) P : ℂ) * star (V l t) := rfl

/-- Total-power normalized MRT satisfies `HasTotalPower` whenever `0 ≤ P`. -/
theorem hasTotalPower_mrtPrecoder {ιL : Type*} [Fintype ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (mrtPrecoder V P) P :=
  hasTotalPower_totalPowerNormalize (mrtMatrix V) hP

/-- Per-antenna normalized MRT satisfies `HasPerAntennaPower` whenever `0 ≤ P`. -/
theorem hasPerAntennaPower_mrtPerAntennaPrecoder {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (V : Matrix ιL (Fin T) ℂ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (mrtPerAntennaPrecoder V P) P :=
  hasPerAntennaPower_perAntennaNormalize (mrtMatrix V) hP

/-- Under Conjugate Detection and MRT precoding, the system output equals
`r = μ (Ṽ Ṽᴴ) x + ñ`. -/
theorem mimoOutput_conjDetector_mrt {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0)
    (P : ℝ) (x : (Σ k, Fin (L k)) → ℂ) (n : (Σ k, Fin (R k)) → ℂ) :
    mimoOutput (conjDetector s U hLR) (rowStackChannel H)
        (mrtPrecoder (truncRightSing V hLR) P) x n =
      (totalPowerScale (mrtMatrix (truncRightSing V hLR)) P : ℂ) •
          ((truncRightSing V hLR * (truncRightSing V hLR)ᴴ) *ᵥ x) +
        effectiveNoise s U hLR n := by
  rw [mimoOutput_conjDetector hLR hSVD hs, ← effectiveNoise_eq_inv_mul_trunc, mrtPrecoder_def,
    totalPowerNormalize_def, mrtMatrix_def, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]

/-- MRT maximizes the real signal trace `Re tr(V W)` over all precoders `W` satisfying the total
transmit power constraint `HasTotalPower W P`. -/
theorem re_trace_mul_mrtPrecoder_le {ιL : Type*} [Fintype ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ) {P : ℝ}
    (hW : HasTotalPower W P) :
    (V * W).trace.re ≤ (V * mrtPrecoder V P).trace.re := by
  have hCS : (V * W).trace.re ≤ ‖Vᴴ‖ * ‖W‖ := by
    have htr : (V * W).trace = ⟪Vᴴ, W⟫_ℂ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [htr, ← RCLike.re_eq_complex_re]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm Vᴴ W)
  have hW_norm : ‖W‖ ≤ Real.sqrt P :=
    Real.le_sqrt_of_sq_le ((hasTotalPower_iff_frobenius_sq_le W P).mp hW)
  have hBound : (V * W).trace.re ≤ ‖Vᴴ‖ * Real.sqrt P :=
    hCS.trans (mul_le_mul_of_nonneg_left hW_norm (norm_nonneg Vᴴ))
  have hMRT : (V * mrtPrecoder V P).trace.re = ‖Vᴴ‖ * Real.sqrt P := by
    rw [mrtPrecoder_def, totalPowerNormalize_def, totalPowerScale_eq_div_frobenius, mrtMatrix_def,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hVV : (V * Vᴴ).trace = ((‖Vᴴ‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : (V * Vᴴ).trace = ⟪Vᴴ, Vᴴ⟫_ℂ := by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [h1, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hVV, ← Complex.ofReal_mul, Complex.ofReal_re]
    by_cases hV0 : ‖Vᴴ‖ = 0
    · simp [hV0]
    · rw [sq, ← mul_assoc, div_mul_cancel₀ _ hV0, mul_comm]
  exact hBound.trans_eq hMRT.symm

/-- In the single-user case (`K = 1`) with row-orthonormal `V` (`V * Vᴴ = 1`), total-power
normalized MRT precoding `mrtPrecoder V P` achieves `conjEffSINR = suSINR` (Eq. (22)). -/
theorem singleUser_conjEffSINR_mrtPrecoder_eq_suSINR {T : ℕ} {L : Fin 1 → ℕ}
    (V : Matrix (Σ k : Fin 1, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k : Fin 1, Fin (L k)) → ℝ) (σ P : ℝ)
    (hV : V * Vᴴ = 1) (hL0 : 0 < L 0) (hP : 0 ≤ P) (hσ : σ ≠ 0)
    (hs : ∀ kl : Σ k : Fin 1, Fin (L k), s kl ≠ 0) :
    conjEffSINR (mrtPrecoder V P) V s σ 0 = suSINR (fun l ↦ s ⟨0, l⟩) σ P := by
  refine singleUser_conjEffSINR_eq_suSINR (mrtPrecoder V P) V s σ P hV ?_ hL0 hP hσ hs
  have hVH_sq : ‖Vᴴ‖ ^ 2 = (L 0 : ℝ) := by
    apply Complex.ofReal_injective
    have htr : ((‖Vᴴ‖ ^ 2 : ℝ) : ℂ) = (V * Vᴴ).trace := by
      have hInner := Matrix.frobenius_inner_eq_trace_conjTranspose_mul Vᴴ Vᴴ
      rw [Matrix.conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K] at hInner
      exact_mod_cast hInner
    rw [htr, hV, Matrix.trace_one, card_sigma_fin, totalAntennas_def, Fin.sum_univ_one]
    simp
  have hVH : ‖Vᴴ‖ = Real.sqrt (L 0 : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg Vᴴ), hVH_sq]
  rw [mrtPrecoder_def, totalPowerNormalize_def, totalPowerScale_eq_div_frobenius, mrtMatrix_def,
    hVH, ← Real.sqrt_div hP]

end MRT

/-! ### Zero-Forcing (ZF) -/

section ZF

/-- Unnormalized Zero-Forcing (ZF) precoding matrix `W_ZF^0(V) = Vᴴ (V Vᴴ)⁻¹`. -/
@[expose]
noncomputable def zfMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) : Matrix (Fin T) ιL ℂ :=
  Vᴴ * (V * Vᴴ)⁻¹

/-- Definitional equality for `zfMatrix`. -/
theorem zfMatrix_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) :
    zfMatrix V = Vᴴ * (V * Vᴴ)⁻¹ := rfl

/-- Entrywise evaluation of `zfMatrix`. -/
@[simp, grind =]
theorem zfMatrix_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (t : Fin T) (l : ιL) :
    zfMatrix V t l = (Vᴴ * (V * Vᴴ)⁻¹) t l := rfl

/-- Total-power normalized ZF precoding matrix `W_ZF(V) = μ Vᴴ (V Vᴴ)⁻¹`. -/
@[expose]
noncomputable def zfPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) : Matrix (Fin T) ιL ℂ :=
  totalPowerNormalize (zfMatrix V) P

/-- Definitional equality for `zfPrecoder`. -/
theorem zfPrecoder_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) :
    zfPrecoder V P = totalPowerNormalize (zfMatrix V) P := rfl

/-- Entrywise evaluation of `zfPrecoder`. -/
@[simp, grind =]
theorem zfPrecoder_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (P : ℝ) (t : Fin T) (l : ιL) :
    zfPrecoder V P t l = (totalPowerScale (zfMatrix V) P : ℂ) * zfMatrix V t l := rfl

/-- Per-antenna normalized ZF precoding matrix. -/
@[expose]
noncomputable def zfPerAntennaPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (P : ℝ) : Matrix (Fin T) ιL ℂ :=
  perAntennaNormalize (zfMatrix V) P

/-- Definitional equality for `zfPerAntennaPrecoder`. -/
theorem zfPerAntennaPrecoder_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (P : ℝ) :
    zfPerAntennaPrecoder V P = perAntennaNormalize (zfMatrix V) P := rfl

/-- Entrywise evaluation of `zfPerAntennaPrecoder`. -/
@[simp, grind =]
theorem zfPerAntennaPrecoder_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (P : ℝ) (t : Fin T) (l : ιL) :
    zfPerAntennaPrecoder V P t l = (perAntennaScale (zfMatrix V) P : ℂ) * zfMatrix V t l := rfl

/-- Total-power normalized ZF satisfies `HasTotalPower` whenever `0 ≤ P`. -/
theorem hasTotalPower_zfPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (zfPrecoder V P) P :=
  hasTotalPower_totalPowerNormalize (zfMatrix V) hP

/-- Per-antenna normalized ZF satisfies `HasPerAntennaPower` whenever `0 ≤ P`. -/
theorem hasPerAntennaPower_zfPerAntennaPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} [NeZero T] (V : Matrix ιL (Fin T) ℂ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (zfPerAntennaPrecoder V P) P :=
  hasPerAntennaPower_perAntennaNormalize (zfMatrix V) hP

/-- Right-inverse identity `V * zfMatrix V = 1` when `V * Vᴴ` is invertible. -/
theorem mul_zfMatrix_eq_one {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ)) :
    V * zfMatrix V = 1 := by
  rw [zfMatrix_def, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV)

/-- Under Conjugate Detection and ZF precoding, inter-user interference vanishes completely and the
system output equals `r = μ x + ñ`. -/
theorem mimoOutput_conjDetector_zf {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0)
    (hV : IsUnit (truncRightSing V hLR * (truncRightSing V hLR)ᴴ))
    (P : ℝ) (x : (Σ k, Fin (L k)) → ℂ) (n : (Σ k, Fin (R k)) → ℂ) :
    mimoOutput (conjDetector s U hLR) (rowStackChannel H)
        (zfPrecoder (truncRightSing V hLR) P) x n =
      (totalPowerScale (zfMatrix (truncRightSing V hLR)) P : ℂ) • x +
        effectiveNoise s U hLR n := by
  rw [mimoOutput_conjDetector hLR hSVD hs, ← effectiveNoise_eq_inv_mul_trunc, zfPrecoder_def,
    totalPowerNormalize_def, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    mul_zfMatrix_eq_one hV, Matrix.one_mulVec]

/-- Left-scaling `V` by a real invertible diagonal matrix `S` satisfies
`zfMatrix (S * V) * S = zfMatrix V`. -/
theorem zfMatrix_diag_mul_eq {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {d : ιL → ℝ} (hd : ∀ i, d i ≠ 0) (hV : IsUnit (V * Vᴴ)) :
    zfMatrix (Matrix.diagonal (fun i ↦ (d i : ℂ)) * V) *
        Matrix.diagonal (fun i ↦ (d i : ℂ)) =
      zfMatrix V := by
  set S : Matrix ιL ιL ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hSH : Sᴴ = S := conjTranspose_real_diagonal d
  have hS : IsUnit S := isUnit_real_diagonal hd
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hV_det : IsUnit (V * Vᴴ).det := (Matrix.isUnit_iff_isUnit_det (V * Vᴴ)).mp hV
  have hSV_inv : ((S * V) * (S * V)ᴴ)⁻¹ = S⁻¹ * (V * Vᴴ)⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc ((S * V) * (S * V)ᴴ) * (S⁻¹ * (V * Vᴴ)⁻¹ * S⁻¹)
        = S * ((V * Vᴴ) * (S * S⁻¹)) * (V * Vᴴ)⁻¹ * S⁻¹ := by
          rw [Matrix.conjTranspose_mul, hSH]
          simp only [Matrix.mul_assoc]
      _ = S * ((V * Vᴴ) * (V * Vᴴ)⁻¹) * S⁻¹ := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = S * S⁻¹ := by
          rw [Matrix.mul_nonsing_inv (V * Vᴴ) hV_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv S hS_det
  calc zfMatrix (S * V) * S
      = (S * V)ᴴ * ((S * V) * (S * V)ᴴ)⁻¹ * S := by rw [zfMatrix_def]
    _ = Vᴴ * S * (S⁻¹ * (V * Vᴴ)⁻¹ * S⁻¹) * S := by
        rw [hSV_inv, Matrix.conjTranspose_mul, hSH]
    _ = Vᴴ * (S * S⁻¹) * (V * Vᴴ)⁻¹ * (S⁻¹ * S) := by
        simp only [Matrix.mul_assoc]
    _ = Vᴴ * (1 : Matrix ιL ιL ℂ) * (V * Vᴴ)⁻¹ * (1 : Matrix ιL ιL ℂ) := by
        rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det]
    _ = zfMatrix V := by
        simp only [Matrix.mul_one, zfMatrix_def]

/-- Channel-decomposition form of ZF invariance: for `F = Ũ * H = S̃ * Ṽ`,
`zfMatrix F * S̃ = zfMatrix Ṽ`. -/
theorem zfMatrix_channel_mul_truncSingMatrix {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0)
    (hV : IsUnit (truncRightSing V hLR * (truncRightSing V hLR)ᴴ)) :
    zfMatrix (truncLeftUnitary U hLR * rowStackChannel H) * truncSingMatrix s hLR =
      zfMatrix (truncRightSing V hLR) := by
  rw [truncLeftUnitary_mul_channel hLR hSVD, truncSingMatrix_def]
  exact zfMatrix_diag_mul_eq (truncRightSing V hLR) (fun kl ↦ hs kl.1 kl.2) hV

/-- Total-power normalization of `zfMatrix (S * V) * S` coincides with `zfPrecoder V P`. -/
theorem totalPowerNormalize_zfMatrix_diag_mul {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {d : ιL → ℝ} (hd : ∀ i, d i ≠ 0) (hV : IsUnit (V * Vᴴ))
    (P : ℝ) :
    totalPowerNormalize
        (zfMatrix (Matrix.diagonal (fun i ↦ (d i : ℂ)) * V) *
          Matrix.diagonal (fun i ↦ (d i : ℂ))) P =
      zfPrecoder V P := by
  rw [zfMatrix_diag_mul_eq V hd hV, zfPrecoder_def]

/-- Per-antenna normalization of `zfMatrix (S * V) * S` coincides with
`zfPerAntennaPrecoder V P`. -/
theorem perAntennaNormalize_zfMatrix_diag_mul {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} [NeZero T] (V : Matrix ιL (Fin T) ℂ) {d : ιL → ℝ} (hd : ∀ i, d i ≠ 0)
    (hV : IsUnit (V * Vᴴ)) (P : ℝ) :
    perAntennaNormalize
        (zfMatrix (Matrix.diagonal (fun i ↦ (d i : ℂ)) * V) *
          Matrix.diagonal (fun i ↦ (d i : ℂ))) P =
      zfPerAntennaPrecoder V P := by
  rw [zfMatrix_diag_mul_eq V hd hV, zfPerAntennaPrecoder_def]

/-- In the single-user case (`K = 1`) with row-orthonormal `V` (`V * Vᴴ = 1`), total-power
normalized ZF precoding `zfPrecoder V P` coincides with `mrtPrecoder V P` and achieves
`conjEffSINR = suSINR` (Eq. (22)). -/
theorem singleUser_conjEffSINR_zfPrecoder_eq_suSINR {T : ℕ} {L : Fin 1 → ℕ}
    (V : Matrix (Σ k : Fin 1, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k : Fin 1, Fin (L k)) → ℝ) (σ P : ℝ)
    (hV : V * Vᴴ = 1) (hL0 : 0 < L 0) (hP : 0 ≤ P) (hσ : σ ≠ 0)
    (hs : ∀ kl : Σ k : Fin 1, Fin (L k), s kl ≠ 0) :
    conjEffSINR (zfPrecoder V P) V s σ 0 = suSINR (fun l ↦ s ⟨0, l⟩) σ P := by
  have hZF_eq : zfPrecoder V P = mrtPrecoder V P := by
    rw [zfPrecoder_def, zfMatrix_def, hV, inv_one, Matrix.mul_one, ← mrtMatrix_def,
      ← mrtPrecoder_def]
  rw [hZF_eq]
  exact singleUser_conjEffSINR_mrtPrecoder_eq_suSINR V s σ P hV hL0 hP hσ hs

end ZF

/-! ### Regularized Zero-Forcing (RZF) -/

section RZF

/-- Unnormalized Regularized Zero-Forcing (RZF) precoding matrix
`W_RZF^0(V, λ) = Vᴴ (V Vᴴ + λ I)⁻¹`. -/
@[expose]
noncomputable def rzfMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (lam : ℝ) : Matrix (Fin T) ιL ℂ :=
  Vᴴ * (V * Vᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ))⁻¹

/-- Definitional equality for `rzfMatrix`. -/
theorem rzfMatrix_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (lam : ℝ) :
    rzfMatrix V lam = Vᴴ * (V * Vᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ))⁻¹ := rfl

/-- Entrywise evaluation of `rzfMatrix`. -/
@[simp, grind =]
theorem rzfMatrix_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (lam : ℝ) (t : Fin T) (l : ιL) :
    rzfMatrix V lam t l = (Vᴴ * (V * Vᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ))⁻¹) t l := rfl

/-- Total-power normalized RZF precoding matrix `W_RZF(V, λ) = μ Vᴴ (V Vᴴ + λ I)⁻¹`. -/
@[expose]
noncomputable def rzfPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (lam P : ℝ) : Matrix (Fin T) ιL ℂ :=
  totalPowerNormalize (rzfMatrix V lam) P

/-- Definitional equality for `rzfPrecoder`. -/
theorem rzfPrecoder_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (lam P : ℝ) :
    rzfPrecoder V lam P = totalPowerNormalize (rzfMatrix V lam) P := rfl

/-- Entrywise evaluation of `rzfPrecoder`. -/
@[simp, grind =]
theorem rzfPrecoder_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (lam P : ℝ) (t : Fin T) (l : ιL) :
    rzfPrecoder V lam P t l = (totalPowerScale (rzfMatrix V lam) P : ℂ) * rzfMatrix V lam t l :=
  rfl

/-- Per-antenna normalized RZF precoding matrix. -/
@[expose]
noncomputable def rzfPerAntennaPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (lam P : ℝ) : Matrix (Fin T) ιL ℂ :=
  perAntennaNormalize (rzfMatrix V lam) P

/-- Definitional equality for `rzfPerAntennaPrecoder`. -/
theorem rzfPerAntennaPrecoder_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (lam P : ℝ) :
    rzfPerAntennaPrecoder V lam P = perAntennaNormalize (rzfMatrix V lam) P := rfl

/-- Entrywise evaluation of `rzfPerAntennaPrecoder`. -/
@[simp, grind =]
theorem rzfPerAntennaPrecoder_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (lam P : ℝ) (t : Fin T) (l : ιL) :
    rzfPerAntennaPrecoder V lam P t l =
      (perAntennaScale (rzfMatrix V lam) P : ℂ) * rzfMatrix V lam t l := rfl

/-- Total-power normalized RZF satisfies `HasTotalPower` whenever `0 ≤ P`. -/
theorem hasTotalPower_rzfPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (lam : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (rzfPrecoder V lam P) P :=
  hasTotalPower_totalPowerNormalize (rzfMatrix V lam) hP

/-- Per-antenna normalized RZF satisfies `HasPerAntennaPower` whenever `0 ≤ P`. -/
theorem hasPerAntennaPower_rzfPerAntennaPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} [NeZero T] (V : Matrix ιL (Fin T) ℂ) (lam : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (rzfPerAntennaPrecoder V lam P) P :=
  hasPerAntennaPower_perAntennaNormalize (rzfMatrix V lam) hP

/-- For `0 < lam`, the regularized Gram matrix `V * Vᴴ + λ I` is Hermitian positive definite. -/
theorem posDef_mul_conjTranspose_add_smul {ιL m : Type*} [DecidableEq ιL]
    [Fintype m] (V : Matrix ιL m ℂ) {lam : ℝ} (hlam : 0 < lam) :
    (V * Vᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ)).PosDef := by
  have hPSD : (V * Vᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  have hsmul : (lam : ℂ) • (1 : Matrix ιL ιL ℂ) = lam • (1 : Matrix ιL ιL ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact Matrix.PosDef.posSemidef_add hPSD (Matrix.PosDef.one.smul hlam)

/-- For `0 < lam`, the regularized Gram matrix `V * Vᴴ + λ I` is invertible. -/
theorem isUnit_mul_conjTranspose_add_smul {ιL m : Type*} [Fintype ιL] [DecidableEq ιL]
    [Fintype m] (V : Matrix ιL m ℂ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (V * Vᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ)) :=
  (posDef_mul_conjTranspose_add_smul V hlam).isUnit

/-- Dual-form RZF matrix identity `Vᴴ (V Vᴴ + λ I)⁻¹ = (Vᴴ V + λ I)⁻¹ Vᴴ` for `0 < lam`. -/
theorem rzfMatrix_eq_inv_mul {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {lam : ℝ} (hlam : 0 < lam) :
    rzfMatrix V lam =
      (Vᴴ * V + (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ))⁻¹ * Vᴴ := by
  set A : Matrix ιL ιL ℂ := V * Vᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ)
  set B : Matrix (Fin T) (Fin T) ℂ := Vᴴ * V + (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_mul_conjTranspose_add_smul V hlam)
  have hB_unit : IsUnit B := by
    have h1 := isUnit_mul_conjTranspose_add_smul Vᴴ hlam
    simpa [B, Matrix.conjTranspose_conjTranspose] using h1
  have hB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hInter : B * Vᴴ = Vᴴ * A := by
    simp only [A, B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [rzfMatrix_def]
  calc Vᴴ * A⁻¹
      = (B⁻¹ * B) * Vᴴ * A⁻¹ := by rw [Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
    _ = B⁻¹ * (B * Vᴴ) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (Vᴴ * A) * A⁻¹ := by rw [hInter]
    _ = B⁻¹ * Vᴴ * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * Vᴴ := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]

/-- Regularized least-squares objective `J(W) = ‖F W - I‖^2 + λ ‖W‖^2` (Eq. (33)). -/
@[expose]
noncomputable def rzfObjective {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (F : Matrix ιL (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ) (lam : ℝ) : ℝ :=
  ‖F * W - (1 : Matrix ιL ιL ℂ)‖ ^ 2 + lam * ‖W‖ ^ 2

/-- Definitional equality for `rzfObjective`. -/
theorem rzfObjective_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (F : Matrix ιL (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ) (lam : ℝ) :
    rzfObjective F W lam = ‖F * W - (1 : Matrix ιL ιL ℂ)‖ ^ 2 + lam * ‖W‖ ^ 2 := rfl

/-- Evaluation of `rzfObjective`. -/
@[simp, grind =]
theorem rzfObjective_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (F : Matrix ιL (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ) (lam : ℝ) :
    rzfObjective F W lam = ‖F * W - (1 : Matrix ιL ιL ℂ)‖ ^ 2 + lam * ‖W‖ ^ 2 := rfl

/-- Completing-the-square identity for the Frobenius quadratic objective
`‖A W - C‖² + λ ‖W‖²` around any stationary point `W₀` satisfying
`Aᴴ (A W₀ - C) + λ W₀ = 0`. -/
theorem frobenius_quadratic_sub_eq {m ιL : Type*} [Fintype m] [Fintype ιL] {T : ℕ}
    (A : Matrix m (Fin T) ℂ) (C : Matrix m ιL ℂ) (W₀ W : Matrix (Fin T) ιL ℂ) (lam : ℝ)
    (hNorm : Aᴴ * (A * W₀ - C) + (lam : ℂ) • W₀ = 0) :
    ‖A * W - C‖ ^ 2 + lam * ‖W‖ ^ 2 =
      (‖A * W₀ - C‖ ^ 2 + lam * ‖W₀‖ ^ 2) + ‖A * (W - W₀)‖ ^ 2 + lam * ‖W - W₀‖ ^ 2 := by
  classical
  set D : Matrix (Fin T) ιL ℂ := W - W₀
  have hW : W = W₀ + D := (add_sub_cancel W₀ W).symm
  have hAW : A * W - C = (A * W₀ - C) + A * D := by
    rw [hW, Matrix.mul_add]
    abel
  have h1 : ‖A * W - C‖ ^ 2 =
      ‖A * W₀ - C‖ ^ 2 + 2 * RCLike.re ⟪A * W₀ - C, A * D⟫_ℂ + ‖A * D‖ ^ 2 := by
    rw [hAW, norm_add_sq (𝕜 := ℂ)]
  have h2 : ‖W‖ ^ 2 = ‖W₀‖ ^ 2 + 2 * RCLike.re ⟪W₀, D⟫_ℂ + ‖D‖ ^ 2 := by
    rw [hW, norm_add_sq (𝕜 := ℂ)]
  have hCross : RCLike.re ⟪A * W₀ - C, A * D⟫_ℂ + lam * RCLike.re ⟪W₀, D⟫_ℂ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hlam_re : lam * RCLike.re (W₀ᴴ * D).trace =
        RCLike.re (((lam : ℂ) • W₀)ᴴ * D).trace := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]
      simp
    rw [hlam_re, ← map_add, ← Matrix.trace_add]
    have hConj : (A * W₀ - C)ᴴ * (A * D) = (Aᴴ * (A * W₀ - C))ᴴ * D := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hConj, ← Matrix.add_mul, ← Matrix.conjTranspose_add, hNorm, Matrix.conjTranspose_zero,
      Matrix.zero_mul, Matrix.trace_zero, map_zero]
  rw [h1, h2]
  linarith

/-- Uniqueness helper: if `‖M‖² + λ ‖W - W₀‖² ≤ 0` with `0 < λ`, then `W = W₀`. -/
theorem eq_of_frobenius_quadratic_le {m ιL : Type*} [Fintype m] [Fintype ιL] {T : ℕ}
    (M : Matrix m ιL ℂ) {W W₀ : Matrix (Fin T) ιL ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hle : ‖M‖ ^ 2 + lam * ‖W - W₀‖ ^ 2 ≤ 0) :
    W = W₀ := by
  have h1 : 0 ≤ ‖M‖ ^ 2 := sq_nonneg _
  have hmul : lam * ‖W - W₀‖ ^ 2 ≤ 0 := by linarith
  have hsq : ‖W - W₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul hlam
  have hnorm : ‖W - W₀‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Exact completing-the-square identity for the RZF objective around `W* = rzfMatrix F lam`:
`J(W) = J(W*) + ‖F (W - W*)‖^2 + λ ‖W - W*‖^2`. -/
theorem rzfObjective_sub_eq {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (F : Matrix ιL (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ) {lam : ℝ} (hlam : 0 < lam) :
    rzfObjective F W lam =
      rzfObjective F (rzfMatrix F lam) lam +
        ‖F * (W - rzfMatrix F lam)‖ ^ 2 + lam * ‖W - rzfMatrix F lam‖ ^ 2 := by
  set W₀ : Matrix (Fin T) ιL ℂ := rzfMatrix F lam
  set B : Matrix (Fin T) (Fin T) ℂ := Fᴴ * F + (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)
  have hB_unit : IsUnit B := by
    have h1 := isUnit_mul_conjTranspose_add_smul Fᴴ hlam
    simpa [B, Matrix.conjTranspose_conjTranspose] using h1
  have hB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hNorm : Fᴴ * (F * W₀ - 1) + (lam : ℂ) • W₀ = 0 := by
    have hW₀ : W₀ = B⁻¹ * Fᴴ := rzfMatrix_eq_inv_mul F hlam
    calc Fᴴ * (F * W₀ - 1) + (lam : ℂ) • W₀
        = B * W₀ - Fᴴ := by
          simp only [B, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul,
            Matrix.one_mul, Matrix.mul_assoc]
          abel
      _ = B * (B⁻¹ * Fᴴ) - Fᴴ := by rw [hW₀]
      _ = (B * B⁻¹) * Fᴴ - Fᴴ := by rw [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin T) (Fin T) ℂ) * Fᴴ - Fᴴ := by rw [Matrix.mul_nonsing_inv B hB]
      _ = 0 := by rw [Matrix.one_mul, sub_self]
  exact frobenius_quadratic_sub_eq F 1 W₀ W lam hNorm

/-- Global optimality of `rzfMatrix F lam` for `rzfObjective`. -/
theorem rzfObjective_rzfMatrix_le {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (F : Matrix ιL (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ) {lam : ℝ} (hlam : 0 < lam) :
    rzfObjective F (rzfMatrix F lam) lam ≤ rzfObjective F W lam := by
  rw [rzfObjective_sub_eq F W hlam]
  have h1 : 0 ≤ ‖F * (W - rzfMatrix F lam)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * ‖W - rzfMatrix F lam‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- Uniqueness of the global minimizer of `rzfObjective`. -/
theorem eq_rzfMatrix_of_rzfObjective_le {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (F : Matrix ιL (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ) {lam : ℝ} (hlam : 0 < lam)
    (hW : rzfObjective F W lam ≤ rzfObjective F (rzfMatrix F lam) lam) :
    W = rzfMatrix F lam := by
  rw [rzfObjective_sub_eq F W hlam] at hW
  exact eq_of_frobenius_quadratic_le (F * (W - rzfMatrix F lam)) hlam (by linarith)

end RZF

end Papers.arxiv_2107_00853
