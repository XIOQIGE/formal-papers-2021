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

public import Papers.arxiv_2107_00853.WienerPrecoding

/-!
# Adaptive Regularized Zero-Forcing (ARZF) Precoding

Formalization of Adaptive Regularized Zero-Forcing (ARZF, `\eqref{ARZF}`), weighted regularized
least-squares optimality and uniqueness (Theorem 2.8 `\label{theorem_ARZF}`), arithmetic-mean and
uniform-singular-value relations with WRZF, and RZF scaling equivalence (Theorem 2.9
`\eqref{ARZF-RZF}`), together with concrete 2-user witness verification for all precoding methods,
following Section 2.3.1 (lines 618–704) of Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov, Troshin,
Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Adaptive Regularized Zero-Forcing (§2.3.1)**:
  `Papers.arxiv_2107_00853.arzfRegMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.arzfMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.arzfPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.arzfPerAntennaPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.arzfBaselineRegParam` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.hasTotalPower_arzfPrecoder`,
  `Papers.arxiv_2107_00853.hasPerAntennaPower_arzfPerAntennaPrecoder`,
  `Papers.arxiv_2107_00853.posDef_mul_conjTranspose_add_arzfRegMatrix`,
  `Papers.arxiv_2107_00853.isUnit_mul_conjTranspose_add_arzfRegMatrix`,
  `Papers.arxiv_2107_00853.arzfMatrix_eq_inv_mul`,
  `Papers.arxiv_2107_00853.arzfObjective` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.arzfObjective_sub_eq`,
  `Papers.arxiv_2107_00853.arzfObjective_arzfMatrix_le`,
  `Papers.arxiv_2107_00853.eq_arzfMatrix_of_arzfObjective_le`,
  `Papers.arxiv_2107_00853.wrzfRegParam_eq_avg`,
  `Papers.arxiv_2107_00853.wrzfMatrix_eq_arzfMatrix_of_const_sing`,
  `Papers.arxiv_2107_00853.wrzfPrecoder_eq_arzfPrecoder_of_const_sing`,
  `Papers.arxiv_2107_00853.arzfMatrix_eq_rzfMatrix_mul_diag`,
  `Papers.arxiv_2107_00853.arzfMatrix_channel_eq_rzfMatrix_mul_truncSingMatrix`,
  `Papers.arxiv_2107_00853.arzfPrecoder_eq_totalPowerNormalize_rzfMatrix_mul_diag`.
- **Concrete 2-user witness verification**:
  `Papers.arxiv_2107_00853.witness_truncLeftUnitary_mul_channel`,
  `Papers.arxiv_2107_00853.witness_hasTotalPower_mrtPrecoder`,
  `Papers.arxiv_2107_00853.witness_mimoOutput_conjDetector_mrt`,
  `Papers.arxiv_2107_00853.witness_re_trace_mul_mrtPrecoder_le`,
  `Papers.arxiv_2107_00853.witness_isUnit_truncRightSing_mul_conjTranspose`,
  `Papers.arxiv_2107_00853.witness_mimoOutput_conjDetector_zf`,
  `Papers.arxiv_2107_00853.witness_zfMatrix_channel_mul_truncSingMatrix`,
  `Papers.arxiv_2107_00853.witness_rzfObjective_rzfMatrix_le`,
  `Papers.arxiv_2107_00853.witness_rzfObjective_rzfMatrix_V_le`,
  `Papers.arxiv_2107_00853.witness_rzfPrecoder_wiener_optimal`,
  `Papers.arxiv_2107_00853.witness_rzfPrecoder_reduced_channel_wiener_optimal`,
  `Papers.arxiv_2107_00853.witness_wrzfPrecoder_wiener_optimal`,
  `Papers.arxiv_2107_00853.witness_arzfObjective_arzfMatrix_le`,
  `Papers.arxiv_2107_00853.witness_arzfMatrix_channel_eq_rzfMatrix_mul_truncSingMatrix`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex` (`arXiv:2107.00853v6`),
Section 2.3.1 (lines 618–704):
- ARZF definition and positive definiteness (`\eqref{ARZF}`, lines 621–623): `arzfRegMatrix`,
  `arzfMatrix`, `arzfPrecoder`, `arzfPerAntennaPrecoder`, `arzfBaselineRegParam`,
  `posDef_mul_conjTranspose_add_arzfRegMatrix`, `isUnit_mul_conjTranspose_add_arzfRegMatrix`.
- Weighted regularized least-squares optimality (Theorem 2.8 `\label{theorem_ARZF}`,
  `\eqref{prob_quadratic_S}`, lines 654–671, Remarks 5–6): `arzfMatrix_eq_inv_mul`, `arzfObjective`,
  `arzfObjective_sub_eq`, `arzfObjective_arzfMatrix_le`, `eq_arzfMatrix_of_arzfObjective_le`.
- Relations with WRZF and RZF (lines 685–704, Theorem 2.9 `\eqref{ARZF-RZF}`, Remark 7):
  `wrzfRegParam_eq_avg`, `wrzfMatrix_eq_arzfMatrix_of_const_sing`,
  `wrzfPrecoder_eq_arzfPrecoder_of_const_sing`, `arzfMatrix_eq_rzfMatrix_mul_diag`,
  `arzfMatrix_channel_eq_rzfMatrix_mul_truncSingMatrix`,
  `arzfPrecoder_eq_totalPowerNormalize_rzfMatrix_mul_diag`.
- Concrete 2-user witness verification (also instantiating `v6` Theorem 2.7 `\label{theorem_RZF}`
  `\eqref{J}` at lines 559–564 and Remark 4 `\eqref{prob_constr_opt}` at lines 591–593 on `Ṽ`):
  `witness_rzfObjective_rzfMatrix_V_le`, `witness_rzfPrecoder_reduced_channel_wiener_optimal`,
  and the remaining `witness_*` theorems.

## Formalization notes

See `Papers/arxiv_2107_00853/README.md` (`## Formalization Notes`) and `NormalizationErrata.lean`
for counterexamples demonstrating that Theorems 2.8 and 2.9
(`\eqref{ARZF-RZF}`) require unnormalized precoding matrices rather than total-power normalized
precoders.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Adaptive Regularized Zero-Forcing (ARZF) -/

section ARZF

/-- Diagonal adaptive regularization matrix `λ S⁻² = diag(λ s_l⁻²)` for ARZF
(`\eqref{ARZF}`). -/
noncomputable def arzfRegMatrix {ιL : Type*} [DecidableEq ιL]
    (s : ιL → ℝ) (lam : ℝ) : Matrix ιL ιL ℂ :=
  Matrix.diagonal fun l ↦ ((lam * (s l ^ 2)⁻¹ : ℝ) : ℂ)

/-- Definitional equality for `arzfRegMatrix`. -/
theorem arzfRegMatrix_def {ιL : Type*} [DecidableEq ιL]
    (s : ιL → ℝ) (lam : ℝ) :
    arzfRegMatrix s lam = Matrix.diagonal fun l ↦ ((lam * (s l ^ 2)⁻¹ : ℝ) : ℂ) := rfl

/-- Entrywise evaluation of `arzfRegMatrix`. -/
@[simp, grind =]
theorem arzfRegMatrix_apply {ιL : Type*} [DecidableEq ιL]
    (s : ιL → ℝ) (lam : ℝ) (i j : ιL) :
    arzfRegMatrix s lam i j = if i = j then ((lam * (s i ^ 2)⁻¹ : ℝ) : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Unnormalized Adaptive Regularized Zero-Forcing (ARZF) precoding matrix
`W_ARZF^0(V, s, λ) = Vᴴ (V Vᴴ + λ S⁻²)⁻¹`. -/
noncomputable def arzfMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam : ℝ) : Matrix (Fin T) ιL ℂ :=
  Vᴴ * (V * Vᴴ + arzfRegMatrix s lam)⁻¹

/-- Definitional equality for `arzfMatrix`. -/
theorem arzfMatrix_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam : ℝ) :
    arzfMatrix V s lam = Vᴴ * (V * Vᴴ + arzfRegMatrix s lam)⁻¹ := rfl

/-- Entrywise evaluation of `arzfMatrix`. -/
@[simp, grind =]
theorem arzfMatrix_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam : ℝ) (t : Fin T) (l : ιL) :
    arzfMatrix V s lam t l = (Vᴴ * (V * Vᴴ + arzfRegMatrix s lam)⁻¹) t l := rfl

/-- Total-power normalized ARZF precoding matrix
`W_ARZF(V, s, λ) = μ Vᴴ (V Vᴴ + λ S⁻²)⁻¹` (`\eqref{ARZF}`). -/
noncomputable def arzfPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam P : ℝ) : Matrix (Fin T) ιL ℂ :=
  totalPowerNormalize (arzfMatrix V s lam) P

/-- Definitional equality for `arzfPrecoder`. -/
theorem arzfPrecoder_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam P : ℝ) :
    arzfPrecoder V s lam P = totalPowerNormalize (arzfMatrix V s lam) P := rfl

/-- Entrywise evaluation of `arzfPrecoder`. -/
@[simp, grind =]
theorem arzfPrecoder_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam P : ℝ) (t : Fin T) (l : ιL) :
    arzfPrecoder V s lam P t l =
      (totalPowerScale (arzfMatrix V s lam) P : ℂ) * arzfMatrix V s lam t l := rfl

/-- Per-antenna normalized ARZF precoding matrix. -/
noncomputable def arzfPerAntennaPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam P : ℝ) : Matrix (Fin T) ιL ℂ :=
  perAntennaNormalize (arzfMatrix V s lam) P

/-- Definitional equality for `arzfPerAntennaPrecoder`. -/
theorem arzfPerAntennaPrecoder_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam P : ℝ) :
    arzfPerAntennaPrecoder V s lam P = perAntennaNormalize (arzfMatrix V s lam) P := rfl

/-- Entrywise evaluation of `arzfPerAntennaPrecoder`. -/
@[simp, grind =]
theorem arzfPerAntennaPrecoder_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam P : ℝ) (t : Fin T) (l : ιL) :
    arzfPerAntennaPrecoder V s lam P t l =
      (perAntennaScale (arzfMatrix V s lam) P : ℂ) * arzfMatrix V s lam t l := rfl

/-- Baseline scalar regularization factor `λ = L σ² / P` for ARZF (`\eqref{ARZF}`). -/
noncomputable def arzfBaselineRegParam (L : ℕ) (σ P : ℝ) : ℝ :=
  (L : ℝ) * σ ^ 2 / P

/-- Definitional equality for `arzfBaselineRegParam`. -/
theorem arzfBaselineRegParam_def (L : ℕ) (σ P : ℝ) :
    arzfBaselineRegParam L σ P = (L : ℝ) * σ ^ 2 / P := rfl

/-- Evaluation of `arzfBaselineRegParam`. -/
@[simp, grind =]
theorem arzfBaselineRegParam_apply (L : ℕ) (σ P : ℝ) :
    arzfBaselineRegParam L σ P = (L : ℝ) * σ ^ 2 / P := rfl

/-- Total-power normalized ARZF satisfies `HasTotalPower` whenever `0 ≤ P`. -/
theorem hasTotalPower_arzfPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (arzfPrecoder V s lam P) P :=
  hasTotalPower_totalPowerNormalize (arzfMatrix V s lam) hP

/-- Per-antenna normalized ARZF satisfies `HasPerAntennaPower` whenever `0 ≤ P`. -/
theorem hasPerAntennaPower_arzfPerAntennaPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} [NeZero T] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (lam : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (arzfPerAntennaPrecoder V s lam P) P :=
  hasPerAntennaPower_perAntennaNormalize (arzfMatrix V s lam) hP

/-- For nonzero singular values `s l ≠ 0` and `0 < lam`, `V * Vᴴ + λ S⁻²` is Hermitian positive
definite. -/
theorem posDef_mul_conjTranspose_add_arzfRegMatrix {ιL : Type*} [DecidableEq ιL]
    {T : ℕ} (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    (V * Vᴴ + arzfRegMatrix s lam).PosDef := by
  have hPSD : (V * Vᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  have hDiag : (arzfRegMatrix s lam).PosDef := by
    rw [arzfRegMatrix_def, Matrix.posDef_diagonal_iff]
    intro l
    have hpos : 0 < lam * (s l ^ 2)⁻¹ := by
      have hsl : s l ≠ 0 := hs l
      positivity
    exact Complex.zero_lt_real.mpr hpos
  exact Matrix.PosDef.posSemidef_add hPSD hDiag

/-- For nonzero singular values `s l ≠ 0` and `0 < lam`, `V * Vᴴ + λ S⁻²` is invertible. -/
theorem isUnit_mul_conjTranspose_add_arzfRegMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (V * Vᴴ + arzfRegMatrix s lam) :=
  (posDef_mul_conjTranspose_add_arzfRegMatrix V hs hlam).isUnit

private lemma isUnit_conjTranspose_mul_diagSq_mul_add_smul {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] {T : ℕ} (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Vᴴ * Matrix.diagonal (fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) * V +
      (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)) := by
  set S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
  have hSH : Sᴴ = S := conjTranspose_real_diagonal s
  have hS2 : S * S = Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext l; push_cast; ring
  have hEq : Vᴴ * Matrix.diagonal (fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) * V +
      (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) =
      (S * V)ᴴ * (S * V) + (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) := by
    rw [Matrix.conjTranspose_mul, hSH, ← hS2]; simp only [Matrix.mul_assoc]
  rw [hEq]
  simpa [Matrix.conjTranspose_conjTranspose] using isUnit_mul_conjTranspose_add_smul (S * V)ᴴ hlam

/-- Dual-form ARZF matrix identity
`Vᴴ (V Vᴴ + λ S⁻²)⁻¹ = (Vᴴ S² V + λ I)⁻¹ Vᴴ S²` for `s l ≠ 0` and `0 < lam`. -/
theorem arzfMatrix_eq_inv_mul {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    arzfMatrix V s lam =
      (Vᴴ * Matrix.diagonal (fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) * V +
        (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ))⁻¹ *
        Vᴴ * Matrix.diagonal (fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) := by
  set S2 : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)
  set A : Matrix ιL ιL ℂ := V * Vᴴ + arzfRegMatrix s lam
  set B : Matrix (Fin T) (Fin T) ℂ := Vᴴ * S2 * V + (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_mul_conjTranspose_add_arzfRegMatrix V hs hlam)
  have hB : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp (isUnit_conjTranspose_mul_diagSq_mul_add_smul V s hlam)
  have hS2_reg : S2 * arzfRegMatrix s lam = (lam : ℂ) • (1 : Matrix ιL ιL ℂ) := by
    rw [arzfRegMatrix_def, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, ← Complex.ofReal_mul]
      have hsi : s i ≠ 0 := hs i
      field_simp
    · simp [hij]
  have hInter : B * Vᴴ = Vᴴ * S2 * A := by
    calc B * Vᴴ
        = Vᴴ * S2 * V * Vᴴ + (lam : ℂ) • Vᴴ := by
          simp only [B, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = Vᴴ * (S2 * V * Vᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ)) := by
          simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Vᴴ * (S2 * V * Vᴴ + S2 * arzfRegMatrix s lam) := by rw [hS2_reg]
      _ = Vᴴ * S2 * A := by simp only [A, Matrix.mul_add, Matrix.mul_assoc]
  rw [arzfMatrix_def]
  calc Vᴴ * A⁻¹
      = (B⁻¹ * B) * Vᴴ * A⁻¹ := by rw [Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
    _ = B⁻¹ * (B * Vᴴ) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (Vᴴ * S2 * A) * A⁻¹ := by rw [hInter]
    _ = B⁻¹ * Vᴴ * S2 * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * Vᴴ * S2 := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]

/-- Weighted regularized least-squares objective
`J_S(W) = ‖S (V W - I)‖^2 + λ ‖W‖^2` (`\eqref{prob_quadratic_S}`). -/
noncomputable def arzfObjective {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (W : Matrix (Fin T) ιL ℂ) (lam : ℝ) : ℝ :=
  ‖Matrix.diagonal (fun l ↦ (s l : ℂ)) * (V * W - (1 : Matrix ιL ιL ℂ))‖ ^ 2 + lam * ‖W‖ ^ 2

/-- Definitional equality for `arzfObjective`. -/
theorem arzfObjective_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (W : Matrix (Fin T) ιL ℂ) (lam : ℝ) :
    arzfObjective V s W lam =
      ‖Matrix.diagonal (fun l ↦ (s l : ℂ)) * (V * W - (1 : Matrix ιL ιL ℂ))‖ ^ 2 +
        lam * ‖W‖ ^ 2 := rfl

/-- Evaluation of `arzfObjective`. -/
@[simp, grind =]
theorem arzfObjective_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (W : Matrix (Fin T) ιL ℂ) (lam : ℝ) :
    arzfObjective V s W lam =
      ‖Matrix.diagonal (fun l ↦ (s l : ℂ)) * (V * W - (1 : Matrix ιL ιL ℂ))‖ ^ 2 +
        lam * ‖W‖ ^ 2 := rfl

/-- Exact completing-the-square identity for the ARZF objective around `W* = arzfMatrix V s lam`:
`J_S(W) = J_S(W*) + ‖S (V (W - W*))‖^2 + λ ‖W - W*‖^2`. -/
theorem arzfObjective_sub_eq {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (W : Matrix (Fin T) ιL ℂ) {lam : ℝ} (hlam : 0 < lam) :
    arzfObjective V s W lam =
      arzfObjective V s (arzfMatrix V s lam) lam +
        ‖Matrix.diagonal (fun l ↦ (s l : ℂ)) * (V * (W - arzfMatrix V s lam))‖ ^ 2 +
        lam * ‖W - arzfMatrix V s lam‖ ^ 2 := by
  set S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
  set S2 : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)
  set W₀ : Matrix (Fin T) ιL ℂ := arzfMatrix V s lam
  set B : Matrix (Fin T) (Fin T) ℂ :=
    Vᴴ * S2 * V + (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)
  have hSH : Sᴴ = S := conjTranspose_real_diagonal s
  have hS2 : S * S = S2 := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext l
    push_cast
    ring
  have hB : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp (isUnit_conjTranspose_mul_diagSq_mul_add_smul V s hlam)
  have hNorm : (S * V)ᴴ * ((S * V) * W₀ - S) + (lam : ℂ) • W₀ = 0 := by
    have hW₀ : W₀ = B⁻¹ * Vᴴ * S2 := arzfMatrix_eq_inv_mul V hs hlam
    calc (S * V)ᴴ * ((S * V) * W₀ - S) + (lam : ℂ) • W₀
        = (Vᴴ * S) * (S * V * W₀ - S) + (lam : ℂ) • W₀ := by
          rw [Matrix.conjTranspose_mul, hSH, Matrix.mul_assoc]
      _ = (Vᴴ * (S * S) * V + (lam : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)) * W₀ -
            Vᴴ * (S * S) := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_assoc]
          abel
      _ = B * W₀ - Vᴴ * S2 := by rw [hS2]
      _ = B * (B⁻¹ * Vᴴ * S2) - Vᴴ * S2 := by rw [hW₀]
      _ = (B * B⁻¹) * Vᴴ * S2 - Vᴴ * S2 := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin T) (Fin T) ℂ) * Vᴴ * S2 - Vᴴ * S2 := by
          rw [Matrix.mul_nonsing_inv B hB]
      _ = 0 := by rw [Matrix.one_mul, sub_self]
  have hQuad := frobenius_quadratic_sub_eq (S * V) S W₀ W lam hNorm
  have hRewrite : ∀ M : Matrix (Fin T) ιL ℂ, S * (V * M - 1) = (S * V) * M - S := fun M ↦ by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  simpa only [arzfObjective_def, hRewrite, Matrix.mul_assoc, S] using hQuad

/-- Global optimality of `arzfMatrix V s lam` for `arzfObjective`. -/
theorem arzfObjective_arzfMatrix_le {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (W : Matrix (Fin T) ιL ℂ) {lam : ℝ} (hlam : 0 < lam) :
    arzfObjective V s (arzfMatrix V s lam) lam ≤ arzfObjective V s W lam := by
  rw [arzfObjective_sub_eq V hs W hlam]
  have h1 : 0 ≤ ‖Matrix.diagonal (fun l ↦ (s l : ℂ)) * (V * (W - arzfMatrix V s lam))‖ ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ lam * ‖W - arzfMatrix V s lam‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- Uniqueness of the global minimizer of `arzfObjective`. -/
theorem eq_arzfMatrix_of_arzfObjective_le {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (W : Matrix (Fin T) ιL ℂ) {lam : ℝ} (hlam : 0 < lam)
    (hW : arzfObjective V s W lam ≤ arzfObjective V s (arzfMatrix V s lam) lam) :
    W = arzfMatrix V s lam := by
  rw [arzfObjective_sub_eq V hs W hlam] at hW
  exact eq_of_frobenius_quadratic_le
    (Matrix.diagonal (fun l ↦ (s l : ℂ)) * (V * (W - arzfMatrix V s lam))) hlam (by linarith)

/-- The WRZF scalar regularization parameter equals the baseline ARZF regularization parameter
times the arithmetic mean of inverse squared singular values:
`(σ² / P) ∑ s_l⁻² = (L σ² / P) * (1 / L) ∑ s_l⁻²`. -/
theorem wrzfRegParam_eq_avg {ιL : Type*} [Fintype ιL] [Nonempty ιL] (s : ιL → ℝ) (σ P : ℝ) :
    wrzfRegParam s σ P =
      arzfBaselineRegParam (Fintype.card ιL) σ P *
        ((∑ l : ιL, (s l ^ 2)⁻¹) / (Fintype.card ιL : ℝ)) := by
  rw [wrzfRegParam_def, arzfBaselineRegParam_def]
  have hne : (Fintype.card ιL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- When all active singular values are equal (`∀ l, s l = c`), unnormalized WRZF and baseline
ARZF matrices coincide. -/
theorem wrzfMatrix_eq_arzfMatrix_of_const_sing {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} {c : ℝ} (hs : ∀ l, s l = c)
    (σ P : ℝ) :
    wrzfMatrix V s σ P = arzfMatrix V s (arzfBaselineRegParam (Fintype.card ιL) σ P) := by
  rw [wrzfMatrix_def, rzfMatrix_def, arzfMatrix_def]
  have hReg : (wrzfRegParam s σ P : ℂ) • (1 : Matrix ιL ιL ℂ) =
      arzfRegMatrix s (arzfBaselineRegParam (Fintype.card ιL) σ P) := by
    rw [arzfRegMatrix_def]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.diagonal_apply_eq, wrzfRegParam_def, arzfBaselineRegParam_def, hs,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast; ring
    · simp [hij]
  rw [hReg]

/-- When all active singular values are equal (`∀ l, s l = c`), total-power normalized WRZF and
baseline ARZF precoders coincide. -/
theorem wrzfPrecoder_eq_arzfPrecoder_of_const_sing {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} {c : ℝ} (hs : ∀ l, s l = c)
    (σ P : ℝ) :
    wrzfPrecoder V s σ P =
      arzfPrecoder V s (arzfBaselineRegParam (Fintype.card ιL) σ P) P := by
  rw [wrzfPrecoder_def, arzfPrecoder_def, wrzfMatrix_eq_arzfMatrix_of_const_sing V hs σ P]

/-- Relation between ARZF and RZF (`\label{ARZF-RZF}`, `\eqref{ARZF-RZF}`):
`W_ARZF^0(V, s, λ) = W_RZF^0(S V, λ) S` when all `s l ≠ 0`. -/
theorem arzfMatrix_eq_rzfMatrix_mul_diag {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) (lam : ℝ) :
    arzfMatrix V s lam =
      rzfMatrix (Matrix.diagonal (fun l ↦ (s l : ℂ)) * V) lam *
        Matrix.diagonal (fun l ↦ (s l : ℂ)) := by
  set S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
  have hSH : Sᴴ = S := conjTranspose_real_diagonal s
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_real_diagonal hs)
  have hInner : (S * V) * (S * V)ᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ) =
      S * (V * Vᴴ + arzfRegMatrix s lam) * S := by
    have hReg : S * arzfRegMatrix s lam * S = (lam : ℂ) • (1 : Matrix ιL ιL ℂ) := by
      rw [arzfRegMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, ← Complex.ofReal_mul]
        have hsi : s i ≠ 0 := hs i
        field_simp
      · simp [hij]
    calc (S * V) * (S * V)ᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ)
        = S * (V * Vᴴ) * S + S * arzfRegMatrix s lam * S := by
          simp only [Matrix.conjTranspose_mul, hSH, hReg, Matrix.mul_assoc]
      _ = S * (V * Vᴴ + arzfRegMatrix s lam) * S := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  symm
  calc rzfMatrix (S * V) lam * S
      = (S * V)ᴴ * ((S * V) * (S * V)ᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ))⁻¹ * S := by
        rw [rzfMatrix_def]
    _ = (S * V)ᴴ * (S * (V * Vᴴ + arzfRegMatrix s lam) * S)⁻¹ * S := by rw [hInner]
    _ = Vᴴ * S * (S * ((V * Vᴴ + arzfRegMatrix s lam) * S))⁻¹ * S := by
        rw [Matrix.conjTranspose_mul, hSH]
        simp only [Matrix.mul_assoc]
    _ = Vᴴ * S * (S⁻¹ * (V * Vᴴ + arzfRegMatrix s lam)⁻¹ * S⁻¹) * S := by
        rw [Matrix.mul_inv_rev S ((V * Vᴴ + arzfRegMatrix s lam) * S),
          Matrix.mul_inv_rev (V * Vᴴ + arzfRegMatrix s lam) S]
    _ = Vᴴ * (S * S⁻¹) * (V * Vᴴ + arzfRegMatrix s lam)⁻¹ * (S⁻¹ * S) := by
        simp only [Matrix.mul_assoc]
    _ = Vᴴ * (1 : Matrix ιL ιL ℂ) * (V * Vᴴ + arzfRegMatrix s lam)⁻¹ * (1 : Matrix ιL ιL ℂ) := by
        rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det]
    _ = arzfMatrix V s lam := by
        simp only [Matrix.mul_one, arzfMatrix_def]

/-- Channel-decomposition form of Theorem 2.9 (`\eqref{ARZF-RZF}`): for `F = Ũ * H = S̃ * Ṽ`,
`arzfMatrix Ṽ s̃ lam = rzfMatrix F lam * S̃`. -/
theorem arzfMatrix_channel_eq_rzfMatrix_mul_truncSingMatrix {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0)
    (lam : ℝ) :
    arzfMatrix (truncRightSing V hLR) (fun kl ↦ truncSingVals s hLR kl.1 kl.2) lam =
      rzfMatrix (truncLeftUnitary U hLR * rowStackChannel H) lam * truncSingMatrix s hLR := by
  rw [truncLeftUnitary_mul_channel hLR hSVD, truncSingMatrix_def]
  exact arzfMatrix_eq_rzfMatrix_mul_diag (truncRightSing V hLR) (fun kl ↦ hs kl.1 kl.2) lam

/-- Total-power normalized ARZF precoder expressed via `rzfMatrix (S * V) lam * S`. -/
theorem arzfPrecoder_eq_totalPowerNormalize_rzfMatrix_mul_diag {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] {T : ℕ} (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (lam P : ℝ) :
    arzfPrecoder V s lam P =
      totalPowerNormalize
        (rzfMatrix (Matrix.diagonal (fun l ↦ (s l : ℂ)) * V) lam *
          Matrix.diagonal (fun l ↦ (s l : ℂ))) P := by
  rw [arzfPrecoder_def, arzfMatrix_eq_rzfMatrix_mul_diag V hs lam]

end ARZF

/-! ### Concrete 2-user witness verification -/

section Witness

private lemma witness_truncSingVals_ne_zero :
    ∀ (k : Fin 2) (l : Fin (witnessL k)),
      truncSingVals witnessSing witnessL_le_witnessR k l ≠ 0 := by
  intro k l
  fin_cases k <;> fin_cases l <;> simp

/-- Channel reduction bridge instantiated on the concrete 2-user witness. -/
theorem witness_truncLeftUnitary_mul_channel :
    truncLeftUnitary witnessU witnessL_le_witnessR * rowStackChannel witnessH =
      truncSingMatrix witnessSing witnessL_le_witnessR *
        truncRightSing witnessV witnessL_le_witnessR :=
  truncLeftUnitary_mul_channel witnessL_le_witnessR witness_isUserReducedSVD

/-- Total power feasibility of MRT precoding instantiated on the concrete 2-user witness. -/
theorem witness_hasTotalPower_mrtPrecoder {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (mrtPrecoder (truncRightSing witnessV witnessL_le_witnessR) P) P :=
  hasTotalPower_mrtPrecoder (truncRightSing witnessV witnessL_le_witnessR) hP

/-- Conjugate-detection output under MRT precoding instantiated on the concrete 2-user witness. -/
theorem witness_mimoOutput_conjDetector_mrt (P : ℝ)
    (x : (Σ k, Fin (witnessL k)) → ℂ) (n : (Σ k, Fin (witnessR k)) → ℂ) :
    mimoOutput (conjDetector witnessSing witnessU witnessL_le_witnessR)
        (rowStackChannel witnessH)
        (mrtPrecoder (truncRightSing witnessV witnessL_le_witnessR) P) x n =
      (totalPowerScale (mrtMatrix (truncRightSing witnessV witnessL_le_witnessR)) P : ℂ) •
          ((truncRightSing witnessV witnessL_le_witnessR *
            (truncRightSing witnessV witnessL_le_witnessR)ᴴ) *ᵥ x) +
        effectiveNoise witnessSing witnessU witnessL_le_witnessR n :=
  mimoOutput_conjDetector_mrt witnessL_le_witnessR witness_isUserReducedSVD
    witness_truncSingVals_ne_zero P x n

/-- MRT real signal trace optimality instantiated on the concrete 2-user witness. -/
theorem witness_re_trace_mul_mrtPrecoder_le
    (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) {P : ℝ}
    (hW : HasTotalPower W P) :
    (truncRightSing witnessV witnessL_le_witnessR * W).trace.re ≤
      (truncRightSing witnessV witnessL_le_witnessR *
        mrtPrecoder (truncRightSing witnessV witnessL_le_witnessR) P).trace.re :=
  re_trace_mul_mrtPrecoder_le (truncRightSing witnessV witnessL_le_witnessR) W hW

/-- The truncated right singular Gram matrix `Ṽ * Ṽᴴ` is invertible on the concrete 2-user
witness, showing joint consistency of ZF, RZF, WRZF, and ARZF hypotheses. -/
theorem witness_isUnit_truncRightSing_mul_conjTranspose :
    IsUnit (truncRightSing witnessV witnessL_le_witnessR *
      (truncRightSing witnessV witnessL_le_witnessR)ᴴ) := by
  let e : Fin 2 ≃ Σ k : Fin 2, Fin (witnessL k) :=
    { toFun := fun i ↦ ⟨i, 0⟩
      invFun := fun kl ↦ kl.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, l⟩ ↦ by fin_cases k <;> fin_cases l <;> rfl }
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  refine Ne.isUnit ?_
  simp [e, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat]

/-- Conjugate-detection output under ZF precoding instantiated on the concrete 2-user witness. -/
theorem witness_mimoOutput_conjDetector_zf (P : ℝ)
    (x : (Σ k, Fin (witnessL k)) → ℂ) (n : (Σ k, Fin (witnessR k)) → ℂ) :
    mimoOutput (conjDetector witnessSing witnessU witnessL_le_witnessR)
        (rowStackChannel witnessH)
        (zfPrecoder (truncRightSing witnessV witnessL_le_witnessR) P) x n =
      (totalPowerScale (zfMatrix (truncRightSing witnessV witnessL_le_witnessR)) P : ℂ) • x +
        effectiveNoise witnessSing witnessU witnessL_le_witnessR n :=
  mimoOutput_conjDetector_zf witnessL_le_witnessR witness_isUserReducedSVD
    witness_truncSingVals_ne_zero witness_isUnit_truncRightSing_mul_conjTranspose P x n

/-- Theorem 2.6 instantiated on the concrete 2-user witness. -/
theorem witness_zfMatrix_channel_mul_truncSingMatrix :
    zfMatrix (truncLeftUnitary witnessU witnessL_le_witnessR * rowStackChannel witnessH) *
        truncSingMatrix witnessSing witnessL_le_witnessR =
      zfMatrix (truncRightSing witnessV witnessL_le_witnessR) :=
  zfMatrix_channel_mul_truncSingMatrix witnessL_le_witnessR witness_isUserReducedSVD
    witness_truncSingVals_ne_zero witness_isUnit_truncRightSing_mul_conjTranspose

/-- Theorem 2.7 instantiated on the concrete 2-user witness. -/
theorem witness_rzfObjective_rzfMatrix_le
    (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) {lam : ℝ} (hlam : 0 < lam) :
    rzfObjective
        (truncLeftUnitary witnessU witnessL_le_witnessR * rowStackChannel witnessH)
        (rzfMatrix
          (truncLeftUnitary witnessU witnessL_le_witnessR * rowStackChannel witnessH) lam)
        lam ≤
      rzfObjective
        (truncLeftUnitary witnessU witnessL_le_witnessR * rowStackChannel witnessH) W lam :=
  rzfObjective_rzfMatrix_le
    (truncLeftUnitary witnessU witnessL_le_witnessR * rowStackChannel witnessH) W hlam

/-- Theorem 2.7 instantiated on the concrete 2-user witness for the
reduced channel `Ṽ` (`\eqref{J}`). -/
theorem witness_rzfObjective_rzfMatrix_V_le
    (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) {lam : ℝ} (hlam : 0 < lam) :
    rzfObjective (truncRightSing witnessV witnessL_le_witnessR)
        (rzfMatrix (truncRightSing witnessV witnessL_le_witnessR) lam) lam ≤
      rzfObjective (truncRightSing witnessV witnessL_le_witnessR) W lam :=
  rzfObjective_rzfMatrix_le (truncRightSing witnessV witnessL_le_witnessR) W hlam

/-- Transmit Wiener Filter optimality of RZF (`\eqref{prob_constr_opt}`) instantiated on the
concrete 2-user witness. -/
theorem witness_rzfPrecoder_wiener_optimal {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    let F : Matrix (Σ k, Fin (witnessL k)) (Fin 4) ℂ :=
      truncSingMatrix witnessSing witnessL_le_witnessR *
        truncRightSing witnessV witnessL_le_witnessR
    let lam : ℝ := (totalAntennas witnessL : ℝ) * σ ^ 2 / P
    let WOpt : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ := rzfPrecoder F lam P
    let μOpt : ℝ := totalPowerScale (rzfMatrix F lam) P
    HasTotalPower WOpt P ∧ 0 < μOpt ∧
      ∀ (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) (μ : ℝ),
        HasTotalPower W P → 0 < μ →
          mseObjective ((μOpt⁻¹ : ℂ) • truncLeftUnitary witnessU witnessL_le_witnessR)
              (rowStackChannel witnessH) WOpt σ ≤
            mseObjective ((μ⁻¹ : ℂ) • truncLeftUnitary witnessU witnessL_le_witnessR)
              (rowStackChannel witnessH) W σ :=
  rzfPrecoder_wiener_optimal witnessL_le_witnessR witness_isUserReducedSVD
    ⟨⟨0, 0⟩⟩ witness_truncSingVals_ne_zero hσ hP

/-- Transmit Wiener Filter optimality of `W_RZF(Ṽ)` (Remark 4 `\eqref{prob_constr_opt}`)
instantiated on the concrete 2-user witness. -/
theorem witness_rzfPrecoder_reduced_channel_wiener_optimal {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    let V₀ : Matrix (Σ k, Fin (witnessL k)) (Fin 4) ℂ :=
      truncRightSing witnessV witnessL_le_witnessR
    let lam : ℝ := (totalAntennas witnessL : ℝ) * σ ^ 2 / P
    let WOpt : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ := rzfPrecoder V₀ lam P
    let μOpt : ℝ := totalPowerScale (rzfMatrix V₀ lam) P
    HasTotalPower WOpt P ∧ 0 < μOpt ∧
      ∀ (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) (μ : ℝ),
        HasTotalPower W P → 0 < μ →
          mseObjective
              ((μOpt⁻¹ : ℂ) •
                (1 : Matrix (Σ k, Fin (witnessL k)) (Σ k, Fin (witnessL k)) ℂ))
              V₀ WOpt σ ≤
            mseObjective
              ((μ⁻¹ : ℂ) •
                (1 : Matrix (Σ k, Fin (witnessL k)) (Σ k, Fin (witnessL k)) ℂ))
              V₀ W σ :=
  rzfPrecoder_reduced_channel_wiener_optimal witnessL_le_witnessR witness_isUserReducedSVD
    ⟨⟨0, 0⟩⟩ hσ hP

/-- Transmit Wiener Filter optimality of WRZF under Conjugate Detection instantiated on the
concrete 2-user witness. -/
theorem witness_wrzfPrecoder_wiener_optimal {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    let sTrunc : (Σ k, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    let WOpt : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ :=
      wrzfPrecoder (truncRightSing witnessV witnessL_le_witnessR) sTrunc σ P
    let μOpt : ℝ :=
      totalPowerScale (wrzfMatrix (truncRightSing witnessV witnessL_le_witnessR) sTrunc σ P) P
    HasTotalPower WOpt P ∧ 0 < μOpt ∧
      ∀ (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) (μ : ℝ),
        HasTotalPower W P → 0 < μ →
          mseObjective
              ((μOpt⁻¹ : ℂ) • conjDetector witnessSing witnessU witnessL_le_witnessR)
              (rowStackChannel witnessH) WOpt σ ≤
            mseObjective
              ((μ⁻¹ : ℂ) • conjDetector witnessSing witnessU witnessL_le_witnessR)
              (rowStackChannel witnessH) W σ :=
  wrzfPrecoder_wiener_optimal witnessL_le_witnessR witness_isUserReducedSVD
    ⟨⟨0, 0⟩⟩ witness_truncSingVals_ne_zero hσ hP

/-- Theorem 2.8 instantiated on the concrete 2-user witness. -/
theorem witness_arzfObjective_arzfMatrix_le
    (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) {lam : ℝ} (hlam : 0 < lam) :
    arzfObjective (truncRightSing witnessV witnessL_le_witnessR)
        (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
        (arzfMatrix (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam) lam ≤
      arzfObjective (truncRightSing witnessV witnessL_le_witnessR)
        (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) W lam :=
  arzfObjective_arzfMatrix_le (truncRightSing witnessV witnessL_le_witnessR)
    (fun kl ↦ witness_truncSingVals_ne_zero kl.1 kl.2) W hlam

/-- Theorem 2.9 (`\eqref{ARZF-RZF}`) instantiated on the concrete 2-user witness. -/
theorem witness_arzfMatrix_channel_eq_rzfMatrix_mul_truncSingMatrix (lam : ℝ) :
    arzfMatrix (truncRightSing witnessV witnessL_le_witnessR)
        (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam =
      rzfMatrix (truncLeftUnitary witnessU witnessL_le_witnessR * rowStackChannel witnessH) lam *
        truncSingMatrix witnessSing witnessL_le_witnessR :=
  arzfMatrix_channel_eq_rzfMatrix_mul_truncSingMatrix witnessL_le_witnessR
    witness_isUserReducedSVD witness_truncSingVals_ne_zero lam

end Witness

end Papers.arxiv_2107_00853
