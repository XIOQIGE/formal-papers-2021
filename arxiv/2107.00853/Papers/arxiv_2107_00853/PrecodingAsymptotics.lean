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

public import Papers.arxiv_2107_00853.AdaptivePrecoding
public import Papers.arxiv_2107_00853.ResolventAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Low-Noise and High-Noise Asymptotics of ARZF Precoding

Formalization of the low-noise (`λ → 0⁺`) and high-noise (`λ → +∞`) asymptotic regimes of
Adaptive Regularized Zero-Forcing (ARZF) precoding (Theorem 2.12 `\label{theorem_as}`), together
with concrete 2-user witness verification, following Section 2.3.2 (lines 764–778) of Bobrov,
Chinyaev, Kuznetsov, Lu, Minenkov, Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Low-noise (`λ → 0⁺`) ARZF asymptotics (`\label{theorem_as}`, part 1)**:
  `Papers.arxiv_2107_00853.arzfMatrix_sub_zfMatrix_norm_le`,
  `Papers.arxiv_2107_00853.arzfMatrix_tendsto_zfMatrix`,
  `Papers.arxiv_2107_00853.arzfMatrix_sub_zfMatrix_isBigO`,
  `Papers.arxiv_2107_00853.arzfPrecoder_sub_zfPrecoder_isBigO`,
  `Papers.arxiv_2107_00853.arzfPerAntennaPrecoder_sub_zfPerAntennaPrecoder_isBigO`.
- **High-noise (`λ → +∞`) ARZF asymptotics (`\label{theorem_as}`, part 2)**:
  `Papers.arxiv_2107_00853.arzfMatrix_eq_inv_smul_inv`,
  `Papers.arxiv_2107_00853.smul_arzfMatrix_eq`,
  `Papers.arxiv_2107_00853.smul_arzfMatrix_sub_mrt_mul_sq_isBigO`,
  `Papers.arxiv_2107_00853.arzfMatrix_atTop_isBigO`,
  `Papers.arxiv_2107_00853.arzfMatrix_tendsto_zero`,
  `Papers.arxiv_2107_00853.totalPowerNormalize_pos_smul`,
  `Papers.arxiv_2107_00853.perAntennaNormalize_pos_smul`,
  `Papers.arxiv_2107_00853.arzfPrecoder_atTop_isBigO`,
  `Papers.arxiv_2107_00853.arzfPerAntennaPrecoder_atTop_isBigO`.
- **Concrete 2-user witness verification**:
  `Papers.arxiv_2107_00853.witness_arzfMatrix_tendsto_zfMatrix`,
  `Papers.arxiv_2107_00853.witness_arzfMatrix_sub_zfMatrix_isBigO`,
  `Papers.arxiv_2107_00853.witness_arzfPrecoder_sub_zfPrecoder_isBigO`,
  `Papers.arxiv_2107_00853.witness_arzfPerAntennaPrecoder_sub_zfPerAntennaPrecoder_isBigO`,
  `Papers.arxiv_2107_00853.witness_smul_arzfMatrix_sub_mrt_mul_sq_isBigO`,
  `Papers.arxiv_2107_00853.witness_arzfMatrix_atTop_isBigO`,
  `Papers.arxiv_2107_00853.witness_arzfMatrix_tendsto_zero`,
  `Papers.arxiv_2107_00853.witness_arzfPrecoder_atTop_isBigO`,
  `Papers.arxiv_2107_00853.witness_arzfPerAntennaPrecoder_atTop_isBigO`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`), Section 2.3.2, Theorem 2.12 (`\label{theorem_as}`, lines 765–776):
- Low-noise regime (`λ → 0⁺`): `arzfMatrix_sub_zfMatrix_norm_le`, `arzfMatrix_tendsto_zfMatrix`,
  `arzfMatrix_sub_zfMatrix_isBigO`, `arzfPrecoder_sub_zfPrecoder_isBigO`, and
  `arzfPerAntennaPrecoder_sub_zfPerAntennaPrecoder_isBigO`.
- High-noise regime (`λ → +∞`): `arzfMatrix_eq_inv_smul_inv`, `smul_arzfMatrix_eq`,
  `smul_arzfMatrix_sub_mrt_mul_sq_isBigO`, `arzfMatrix_atTop_isBigO`, `arzfMatrix_tendsto_zero`,
  `totalPowerNormalize_pos_smul`, `perAntennaNormalize_pos_smul`, `arzfPrecoder_atTop_isBigO`, and
  `arzfPerAntennaPrecoder_atTop_isBigO`.

## Formalization notes

In Theorem 2.12 (`\label{theorem_as}`, line 771), the source writes
`W_ARZF(V) = W_MRT(V) S² + O(λ⁻¹)` as `λ → +∞`. For the unnormalized matrix
`W_ARZF^0(V, s, λ) = Vᴴ (V Vᴴ + λ S⁻²)⁻¹`, factoring out `λ` yields
`W_ARZF^0(V, s, λ) = λ⁻¹ W_MRT^0(V) S² + O(λ⁻²)` (equivalently
`λ W_ARZF^0(V, s, λ) = W_MRT^0(V) S² + O(λ⁻¹)`, and `W_ARZF^0(V, s, λ) → 0`). Under total-power
or per-antenna normalization, positive homogeneity of degree `0` cancels `λ⁻¹` for `λ > 0`, so
`W_ARZF(V, s, λ, P)` approaches `totalPowerNormalize (W_MRT^0(V) S²) P = W_MRT(S² V, P)` (and
correspondingly for per-antenna normalization) at rate `O(λ⁻¹)`, rather than `W_MRT(V, P) S²`
(which violates the transmit power constraint when `S ≠ I`). See `Papers/arxiv_2107_00853/README.md`
(`## Formalization Notes`) and `AsymptoticErrata.lean` for formal counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open Asymptotics Filter
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius NNReal Topology

/-! ### Low-noise (`λ → 0⁺`) ARZF asymptotics -/

section LowNoise

private lemma arzfRegMatrix_eq_smul {ιL : Type*} [DecidableEq ιL]
    (s : ιL → ℝ) (lam : ℝ) :
    arzfRegMatrix s lam = (lam : ℂ) • arzfRegMatrix s 1 := by
  rw [arzfRegMatrix_def, arzfRegMatrix_def, ← Matrix.diagonal_smul]
  congr 1
  ext l
  simp [Complex.ofReal_mul]

private lemma arzfRegMatrix_one_eq_inv_sq {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) :
    arzfRegMatrix s 1 = (Matrix.diagonal fun l ↦ (s l : ℂ))⁻¹ ^ 2 := by
  rw [arzfRegMatrix_def, inv_diagonal_of_ne_zero _ (fun l ↦ Complex.ofReal_ne_zero.mpr (hs l)),
    sq, Matrix.diagonal_mul_diagonal]
  congr 1
  ext l
  simp [Complex.ofReal_inv, sq]

/-- Explicit neighborhood Frobenius-norm bound for `arzfMatrix V s lam - zfMatrix V` when
`V * Vᴴ` is invertible, `∀ l, s l ≠ 0`, and `|lam| ‖arzfRegMatrix s 1‖ ‖(V * Vᴴ)⁻¹‖ < 1`. -/
theorem arzfMatrix_sub_zfMatrix_norm_le {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (hV : IsUnit (V * Vᴴ)) {lam : ℝ}
    (hlam : |lam| * ‖arzfRegMatrix s 1‖ * ‖(V * Vᴴ)⁻¹‖ < 1) :
    ‖arzfMatrix V s lam - zfMatrix V‖ ≤
      |lam| * ‖zfMatrix V‖ * ‖arzfRegMatrix s 1‖ * ‖(V * Vᴴ)⁻¹‖ /
        (1 - |lam| * ‖arzfRegMatrix s 1‖ * ‖(V * Vᴴ)⁻¹‖) := by
  set A : Matrix ιL ιL ℂ := V * Vᴴ
  set B : Matrix ιL ιL ℂ := (Matrix.diagonal fun l ↦ (s l : ℂ))⁻¹ ^ 2
  have hB : arzfRegMatrix s 1 = B := arzfRegMatrix_one_eq_inv_sq hs
  have hlamB : |lam| * ‖B‖ * ‖A⁻¹‖ < 1 := by simpa only [hB] using hlam
  have hInv : (A + (lam : ℂ) • B)⁻¹ =
      A⁻¹ * (1 - (lam : ℂ) • (B * A⁻¹) + resolventLeftRem A B lam) :=
    (resolvent_add_smul_eq hV B hlamB).1
  have hDiff : arzfMatrix V s lam - zfMatrix V =
      zfMatrix V * (-((lam : ℂ) • (B * A⁻¹)) + resolventLeftRem A B lam) := by
    rw [arzfMatrix_def, arzfRegMatrix_eq_smul s lam, hB]
    change Vᴴ * (A + (lam : ℂ) • B)⁻¹ - zfMatrix V = _
    rw [hInv, ← Matrix.mul_assoc, ← zfMatrix_def]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_neg]
    abel
  have hRem := norm_resolventLeftRem_le A B hlamB
  set r : ℝ := |lam| * ‖B‖ * ‖A⁻¹‖
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := hlamB
  have hOneSub : 0 < 1 - r := sub_pos.mpr hr_lt
  have hTerm1 : ‖-((lam : ℂ) • (B * A⁻¹))‖ ≤ r := by
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (frobenius_norm_mul_le B A⁻¹) (abs_nonneg lam)).trans_eq
      (mul_assoc _ _ _).symm
  have hTerm2 : ‖resolventLeftRem A B lam‖ ≤ r ^ 2 / (1 - r) := by
    have hr2 : r ^ 2 = lam ^ 2 * ‖B‖ ^ 2 * ‖A⁻¹‖ ^ 2 := by
      dsimp [r]
      rw [mul_pow, mul_pow, sq_abs]
    simpa only [hr2] using hRem
  have hSum : ‖-((lam : ℂ) • (B * A⁻¹)) + resolventLeftRem A B lam‖ ≤ r / (1 - r) := by
    calc ‖-((lam : ℂ) • (B * A⁻¹)) + resolventLeftRem A B lam‖
        ≤ ‖-((lam : ℂ) • (B * A⁻¹))‖ + ‖resolventLeftRem A B lam‖ := norm_add_le _ _
      _ ≤ r + r ^ 2 / (1 - r) := add_le_add hTerm1 hTerm2
      _ = r / (1 - r) := by field_simp; ring
  have hFinal : ‖zfMatrix V‖ * (r / (1 - r)) =
      |lam| * ‖zfMatrix V‖ * ‖B‖ * ‖A⁻¹‖ / (1 - r) := by
    dsimp [r]
    ring
  rw [hDiff, hB, ← hFinal]
  exact (frobenius_norm_mul_le (zfMatrix V) _).trans
    (mul_le_mul_of_nonneg_left hSum (norm_nonneg _))

/-- Low-noise convergence (`\label{theorem_as}`, part 1): as `λ → 0⁺`, `arzfMatrix V s lam`
converges to `zfMatrix V` when `V * Vᴴ` is invertible and `∀ l, s l ≠ 0`. -/
theorem arzfMatrix_tendsto_zfMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (hV : IsUnit (V * Vᴴ)) :
    Tendsto (fun lam : ℝ ↦ arzfMatrix V s lam) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (zfMatrix V)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  set D : ℝ := ‖arzfRegMatrix s 1‖ * ‖(V * Vᴴ)⁻¹‖
  set C : ℝ := ‖zfMatrix V‖ * D
  have hD : 0 ≤ D := by positivity
  have hC : 0 ≤ C := by positivity
  have hBound : Tendsto (fun lam : ℝ ↦ |lam| * C / (1 - |lam| * D))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hCont : ContinuousAt (fun lam : ℝ ↦ |lam| * C / (1 - |lam| * D)) 0 := by
      refine ContinuousAt.div
        ((continuous_abs.tendsto 0).mul tendsto_const_nhds)
        (tendsto_const_nhds.sub ((continuous_abs.tendsto 0).mul tendsto_const_nhds))
        (by simp)
    have h1 : Tendsto (fun lam : ℝ ↦ |lam| * C / (1 - |lam| * D)) (nhds 0) (nhds 0) := by
      simpa only [abs_zero, zero_mul, sub_zero, div_one] using hCont.tendsto
    exact h1.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hBound
  have hBall : Metric.ball (0 : ℝ) (D + 1)⁻¹ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by positivity))
  filter_upwards [hBall] with lam hlam
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hlam
  have hlt : |lam| * D < 1 := by
    calc |lam| * D
        ≤ |lam| * (D + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg lam)
      _ < (D + 1)⁻¹ * (D + 1) := mul_lt_mul_of_pos_right hlam (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  simpa only [C, D, mul_assoc] using
    arzfMatrix_sub_zfMatrix_norm_le V hs hV (by simpa only [D, mul_assoc] using hlt)

/-- Low-noise convergence rate (`\label{theorem_as}`, part 1):
`arzfMatrix V s lam - zfMatrix V = O(lam)` as `lam → 0⁺` when `V * Vᴴ` is invertible and
`∀ l, s l ≠ 0`. -/
theorem arzfMatrix_sub_zfMatrix_isBigO {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (hV : IsUnit (V * Vᴴ)) :
    (fun lam : ℝ ↦ arzfMatrix V s lam - zfMatrix V) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun lam : ℝ ↦ lam := by
  set D : ℝ := ‖arzfRegMatrix s 1‖ * ‖(V * Vᴴ)⁻¹‖
  set C : ℝ := ‖zfMatrix V‖ * D
  have hD : 0 ≤ D := by positivity
  have hC : 0 ≤ C := by positivity
  rw [isBigO_iff]
  refine ⟨2 * C, ?_⟩
  have hBall : Metric.ball (0 : ℝ) (2 * (D + 1))⁻¹ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by positivity))
  filter_upwards [hBall] with lam hlam
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hlam
  have hlt12 : |lam| * D < 1 / 2 := by
    calc |lam| * D
        ≤ |lam| * (D + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg lam)
      _ < (2 * (D + 1))⁻¹ * (D + 1) := mul_lt_mul_of_pos_right hlam (by positivity)
      _ = 1 / 2 := by field_simp
  have hlt : |lam| * D < 1 := hlt12.trans (by norm_num)
  have hInv : (1 - |lam| * D)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hNorm := arzfMatrix_sub_zfMatrix_norm_le V hs hV (by simpa only [D, mul_assoc] using hlt)
  calc ‖arzfMatrix V s lam - zfMatrix V‖
      ≤ |lam| * C / (1 - |lam| * D) := by simpa only [C, D, mul_assoc] using hNorm
    _ = |lam| * C * (1 - |lam| * D)⁻¹ := div_eq_mul_inv _ _
    _ ≤ |lam| * C * 2 := mul_le_mul_of_nonneg_left hInv (mul_nonneg (abs_nonneg lam) hC)
    _ = (2 * C) * ‖lam‖ := by
      rw [Real.norm_eq_abs]
      ring

private lemma zfMatrix_ne_zero_of_isUnit {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [Nonempty ιL] {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ)) :
    zfMatrix V ≠ 0 := by
  intro hzero
  have h1 := mul_zfMatrix_eq_one hV
  rw [hzero, Matrix.mul_zero] at h1
  obtain ⟨l₀⟩ := ‹Nonempty ιL›
  have h00 := congr_fun (congr_fun h1 l₀) l₀
  simp at h00

/-- Low-noise convergence rate for total-power normalized ARZF (`\label{theorem_as}`, part 1):
`arzfPrecoder V s lam P - zfPrecoder V P = O(lam)` as `lam → 0⁺`. -/
theorem arzfPrecoder_sub_zfPrecoder_isBigO {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (hV : IsUnit (V * Vᴴ)) {P : ℝ} (hP : 0 ≤ P) :
    (fun lam : ℝ ↦ arzfPrecoder V s lam P - zfPrecoder V P) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun lam : ℝ ↦ lam := by
  by_cases hEmpty : Nonempty ιL
  · simp_rw [arzfPrecoder_def, zfPrecoder_def]
    exact totalPowerNormalize_comp_sub_isBigO (zfMatrix_ne_zero_of_isUnit hV) hP
      (arzfMatrix_sub_zfMatrix_isBigO V hs hV)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  · have hIsEmpty : IsEmpty ιL := not_nonempty_iff.mp hEmpty
    have hZero : (fun lam : ℝ ↦ arzfPrecoder V s lam P - zfPrecoder V P) = 0 := by
      ext lam t l
      exact IsEmpty.elim hIsEmpty l
    rw [hZero]
    exact isBigO_zero _ _

/-- Low-noise convergence rate for per-antenna normalized ARZF (`\label{theorem_as}`, part 1):
`arzfPerAntennaPrecoder V s lam P - zfPerAntennaPrecoder V P = O(lam)` as `lam → 0⁺`. -/
theorem arzfPerAntennaPrecoder_sub_zfPerAntennaPrecoder_isBigO
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ} [NeZero T]
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0)
    (hV : IsUnit (V * Vᴴ)) {P : ℝ} (hP : 0 ≤ P) :
    (fun lam : ℝ ↦ arzfPerAntennaPrecoder V s lam P - zfPerAntennaPrecoder V P)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun lam : ℝ ↦ lam := by
  by_cases hEmpty : Nonempty ιL
  · simp_rw [arzfPerAntennaPrecoder_def, zfPerAntennaPrecoder_def]
    exact perAntennaNormalize_comp_sub_isBigO (zfMatrix_ne_zero_of_isUnit hV) hP
      (arzfMatrix_sub_zfMatrix_isBigO V hs hV)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  · have hIsEmpty : IsEmpty ιL := not_nonempty_iff.mp hEmpty
    have hZero :
        (fun lam : ℝ ↦ arzfPerAntennaPrecoder V s lam P - zfPerAntennaPrecoder V P) = 0 := by
      ext lam t l
      exact IsEmpty.elim hIsEmpty l
    rw [hZero]
    exact isBigO_zero _ _

end LowNoise

/-! ### High-noise (`λ → +∞`) ARZF asymptotics -/

section HighNoise

private lemma inv_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℂ) (A : Matrix ι ι ℂ) :
    (k • A)⁻¹ = k⁻¹ • A⁻¹ := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hFactor : k • A = Matrix.diagonal (fun _ : ι ↦ k) * A := by
      ext i j
      simp
    rw [hFactor, Matrix.mul_inv_rev, inv_diagonal_of_ne_zero _ (fun _ ↦ hk)]
    ext i j
    simp [Matrix.mul_diagonal, mul_comm]

/-- High-noise factorization of unnormalized ARZF for `0 < lam`:
`arzfMatrix V s lam = (lam⁻¹ : ℂ) • (Vᴴ * (arzfRegMatrix s 1 + (lam⁻¹ : ℂ) • (V * Vᴴ))⁻¹)`. -/
theorem arzfMatrix_eq_inv_smul_inv {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    arzfMatrix V s lam =
      (lam⁻¹ : ℂ) • (Vᴴ * (arzfRegMatrix s 1 + (lam⁻¹ : ℂ) • (V * Vᴴ))⁻¹) := by
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hInner : V * Vᴴ + arzfRegMatrix s lam =
      (lam : ℂ) • (arzfRegMatrix s 1 + (lam⁻¹ : ℂ) • (V * Vᴴ)) := by
    rw [arzfRegMatrix_eq_smul s lam, smul_add, smul_smul, mul_inv_cancel₀ hlam_c, one_smul,
      add_comm]
  rw [arzfMatrix_def, hInner, inv_smul_matrix, Matrix.mul_smul]

/-- Rescaled high-noise identity for unnormalized ARZF for `0 < lam`:
`(lam : ℂ) • arzfMatrix V s lam = Vᴴ * (arzfRegMatrix s 1 + (lam⁻¹ : ℂ) • (V * Vᴴ))⁻¹`. -/
theorem smul_arzfMatrix_eq {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (lam : ℂ) • arzfMatrix V s lam =
      Vᴴ * (arzfRegMatrix s 1 + (lam⁻¹ : ℂ) • (V * Vᴴ))⁻¹ := by
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rw [arzfMatrix_eq_inv_smul_inv V s hlam, smul_smul, mul_inv_cancel₀ hlam_c, one_smul]

private lemma isUnit_arzfRegMatrix_one {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) :
    IsUnit (arzfRegMatrix s 1) := by
  rw [arzfRegMatrix_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro l
  have hsl : s l ≠ 0 := hs l
  exact Ne.isUnit (Complex.ofReal_ne_zero.mpr (by positivity))

private lemma arzfRegMatrix_one_inv {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) :
    (arzfRegMatrix s 1)⁻¹ = Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ) := by
  rw [arzfRegMatrix_def, inv_diagonal_of_ne_zero]
  · congr 1
    ext l
    simp [← Complex.ofReal_inv]
  · intro l
    have hsl : s l ≠ 0 := hs l
    exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Rescaled high-noise asymptotic rate (`\label{theorem_as}`, part 2):
`(lam : ℂ) • arzfMatrix V s lam - mrtMatrix V * diag(s_l²) = O(lam⁻¹)` as `lam → +∞`. -/
theorem smul_arzfMatrix_sub_mrt_mul_sq_isBigO
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) :
    (fun lam : ℝ ↦ (lam : ℂ) • arzfMatrix V s lam -
        mrtMatrix V * Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ))
      =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹ := by
  set A : Matrix ιL ιL ℂ := arzfRegMatrix s 1
  set B : Matrix ιL ιL ℂ := V * Vᴴ
  set S2 : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)
  have hA : IsUnit A := isUnit_arzfRegMatrix_one hs
  have hAInv : A⁻¹ = S2 := arzfRegMatrix_one_inv hs
  have hRemAtTop : (fun lam : ℝ ↦ resolventLeftRem A B lam⁻¹) =O[Filter.atTop]
      fun lam : ℝ ↦ lam⁻¹ ^ 2 :=
    (resolventLeftRem_isBigO A B).comp_tendsto tendsto_inv_atTop_zero
  have hRemO : (fun lam : ℝ ↦ resolventLeftRem A B lam⁻¹) =O[Filter.atTop]
      fun lam : ℝ ↦ lam⁻¹ := by
    refine hRemAtTop.trans (isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hInv_nn : 0 ≤ lam⁻¹ := inv_nonneg.mpr (zero_le_one.trans hlam)
    have hInv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, abs_of_nonneg hInv_nn, sq]
    exact mul_le_of_le_one_right hInv_nn hInv_le
  have hLinO : (fun lam : ℝ ↦ -((lam⁻¹ : ℂ) • (B * A⁻¹))) =O[Filter.atTop]
      fun lam : ℝ ↦ lam⁻¹ := by
    rw [isBigO_iff]
    refine ⟨‖B * A⁻¹‖, Eventually.of_forall fun lam ↦ ?_⟩
    rw [norm_neg, norm_smul, norm_inv, Complex.norm_real, ← norm_inv, mul_comm]
  have hSumO : (fun lam : ℝ ↦ -((lam⁻¹ : ℂ) • (B * A⁻¹)) + resolventLeftRem A B lam⁻¹)
      =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹ :=
    hLinO.add hRemO
  have hProdO : (fun lam : ℝ ↦
      (mrtMatrix V * S2) * (-((lam⁻¹ : ℂ) • (B * A⁻¹)) + resolventLeftRem A B lam⁻¹))
      =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹ := by
    rw [isBigO_iff] at hSumO ⊢
    obtain ⟨c, hc⟩ := hSumO
    refine ⟨‖mrtMatrix V * S2‖ * c, ?_⟩
    filter_upwards [hc] with lam hlam
    calc ‖(mrtMatrix V * S2) * (-((lam⁻¹ : ℂ) • (B * A⁻¹)) + resolventLeftRem A B lam⁻¹)‖
        ≤ ‖mrtMatrix V * S2‖ * ‖-((lam⁻¹ : ℂ) • (B * A⁻¹)) + resolventLeftRem A B lam⁻¹‖ :=
          frobenius_norm_mul_le _ _
      _ ≤ ‖mrtMatrix V * S2‖ * (c * ‖lam⁻¹‖) :=
          mul_le_mul_of_nonneg_left hlam (norm_nonneg _)
      _ = (‖mrtMatrix V * S2‖ * c) * ‖lam⁻¹‖ := (mul_assoc _ _ _).symm
  refine hProdO.congr' ?_ EventuallyEq.rfl
  set D : ℝ := ‖B‖ * ‖A⁻¹‖
  have hLarge : ∀ᶠ lam : ℝ in Filter.atTop, max 1 (2 * (D + 1)) ≤ lam :=
    eventually_ge_atTop _
  filter_upwards [hLarge] with lam hlam
  have hlamPos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
  have hlam2D : 2 * (D + 1) ≤ lam := (le_max_right _ _).trans hlam
  have hD1 : D + 1 ≠ 0 := by positivity
  have hSmall : |lam⁻¹| * ‖B‖ * ‖A⁻¹‖ < 1 := by
    rw [abs_of_pos (inv_pos.mpr hlamPos), mul_assoc]
    calc lam⁻¹ * D
        ≤ lam⁻¹ * (D + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (inv_nonneg.mpr hlamPos.le)
      _ ≤ (2 * (D + 1))⁻¹ * (D + 1) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hlam2D) (by positivity)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hRes := (resolvent_add_smul_eq hA B hSmall).1
  have hCast : ((lam⁻¹ : ℝ) : ℂ) = (lam : ℂ)⁻¹ := Complex.ofReal_inv lam
  rw [smul_arzfMatrix_eq V s hlamPos, ← hCast]
  change (mrtMatrix V * S2) * (-(((lam⁻¹ : ℝ) : ℂ) • (B * A⁻¹)) +
      resolventLeftRem A B lam⁻¹) =
    Vᴴ * (A + ((lam⁻¹ : ℝ) : ℂ) • B)⁻¹ - mrtMatrix V * S2
  rw [hRes, hAInv, ← mrtMatrix_def, ← Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_neg]
  abel

/-- High-noise asymptotic rate (`\label{theorem_as}`, part 2, repaired with `λ⁻¹` factor):
`arzfMatrix V s lam - (lam⁻¹ : ℂ) • (mrtMatrix V * diag(s_l²)) = O(lam⁻²)` as `lam → +∞`. -/
theorem arzfMatrix_atTop_isBigO {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) :
    (fun lam : ℝ ↦ arzfMatrix V s lam -
        (lam⁻¹ : ℂ) • (mrtMatrix V * Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)))
      =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹ ^ 2 := by
  have hInv : (fun lam : ℝ ↦ (lam⁻¹ : ℂ)) =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹ := by
    rw [isBigO_iff]
    refine ⟨1, Eventually.of_forall fun lam ↦ ?_⟩
    rw [one_mul, norm_inv, Complex.norm_real, norm_inv]
  have hSmul := hInv.smul (smul_arzfMatrix_sub_mrt_mul_sq_isBigO V hs)
  refine hSmul.congr' ?_ (Eventually.of_forall fun lam ↦ (sq lam⁻¹).symm)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam_c, one_smul]

/-- Unnormalized ARZF decays to `0` as `lam → +∞` when `∀ l, s l ≠ 0`. -/
theorem arzfMatrix_tendsto_zero {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) :
    Tendsto (fun lam : ℝ ↦ arzfMatrix V s lam) Filter.atTop (nhds 0) := by
  set W₀ : Matrix (Fin T) ιL ℂ :=
    mrtMatrix V * Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)
  have hPow : Tendsto (fun lam : ℝ ↦ lam⁻¹ ^ 2) Filter.atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hDiff : Tendsto (fun lam : ℝ ↦ arzfMatrix V s lam - (lam⁻¹ : ℂ) • W₀)
      Filter.atTop (nhds 0) :=
    (arzfMatrix_atTop_isBigO V hs).trans_tendsto hPow
  have hC : Tendsto (fun lam : ℝ ↦ (lam⁻¹ : ℂ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hLead : Tendsto (fun lam : ℝ ↦ (lam⁻¹ : ℂ) • W₀) Filter.atTop (nhds 0) := by
    simpa only [zero_smul] using hC.smul (tendsto_const_nhds (x := W₀))
  simpa only [sub_add_cancel, add_zero] using hDiff.add hLead

/-- Total-power normalization is positively homogeneous of degree `0` for `0 < c`. -/
theorem totalPowerNormalize_pos_smul {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) {c : ℝ} (hc : 0 < c) :
    totalPowerNormalize ((c : ℂ) • W₀) P = totalPowerNormalize W₀ P := by
  rw [totalPowerNormalize_def, totalPowerNormalize_def,
    totalPowerScale_eq_div_frobenius, totalPowerScale_eq_div_frobenius,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp

/-- Per-antenna normalization is positively homogeneous of degree `0` for `0 < c`. -/
theorem perAntennaNormalize_pos_smul {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) {c : ℝ} (hc : 0 < c) :
    perAntennaNormalize ((c : ℂ) • W₀) P = perAntennaNormalize W₀ P := by
  have hRow : ∀ t : Fin T, antennaPowerSq ((c : ℂ) • W₀) t = c ^ 2 * antennaPowerSq W₀ t := by
    intro t
    simp only [antennaPowerSq_apply, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← Finset.mul_sum, ← sq]
  have hMax : maxAntennaPowerSq ((c : ℂ) • W₀) = c ^ 2 * maxAntennaPowerSq W₀ := by
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (antennaPowerSq ((c : ℂ) • W₀))
    obtain ⟨t₁, _, ht₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (antennaPowerSq W₀)
    have h1 : maxAntennaPowerSq ((c : ℂ) • W₀) ≤ c ^ 2 * maxAntennaPowerSq W₀ := by
      rw [maxAntennaPowerSq_def, ht₀, hRow t₀]
      exact mul_le_mul_of_nonneg_left (antennaPowerSq_le_maxAntennaPowerSq W₀ t₀) (sq_nonneg c)
    have h2 : c ^ 2 * maxAntennaPowerSq W₀ ≤ maxAntennaPowerSq ((c : ℂ) • W₀) := by
      rw [maxAntennaPowerSq_def W₀, ht₁, ← hRow t₁]
      exact antennaPowerSq_le_maxAntennaPowerSq ((c : ℂ) • W₀) t₁
    exact le_antisymm h1 h2
  rw [perAntennaNormalize_def, perAntennaNormalize_def,
    perAntennaScale_def, perAntennaScale_def, hMax,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp

private lemma mrtMatrix_mul_diag_eq {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) :
    mrtMatrix V * (Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) =
      mrtMatrix ((Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) * V) := by
  rw [mrtMatrix_def, mrtMatrix_def, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  congr 2
  ext l
  simp

private lemma mrtMatrix_mul_diag_ne_zero {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) (hV : V ≠ 0) :
    mrtMatrix V * (Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) ≠ 0 := by
  intro hzero
  apply hV
  set S2 : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)
  have hS2_unit : IsUnit S2 := Matrix.isUnit_diagonal.mpr <| Pi.isUnit_iff.mpr fun l ↦
    Ne.isUnit (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hs l)))
  have hS2_det : IsUnit S2.det := (Matrix.isUnit_iff_isUnit_det S2).mp hS2_unit
  have hMRT : mrtMatrix V = 0 := by
    calc mrtMatrix V
        = (mrtMatrix V * S2) * S2⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S2 hS2_det, Matrix.mul_one]
      _ = (0 : Matrix (Fin T) ιL ℂ) * S2⁻¹ := by rw [hzero]
      _ = 0 := Matrix.zero_mul _
  rw [← Matrix.conjTranspose_conjTranspose V, ← mrtMatrix_def, hMRT, Matrix.conjTranspose_zero]

/-- High-noise convergence rate for total-power normalized ARZF (`\label{theorem_as}`, part 2,
repaired): `arzfPrecoder V s lam P - totalPowerNormalize (mrtMatrix V * S²) P = O(lam⁻¹)` as
`lam → +∞`, and `totalPowerNormalize (mrtMatrix V * S²) P = mrtPrecoder (S² * V) P`. -/
theorem arzfPrecoder_atTop_isBigO {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) (hV : V ≠ 0)
    {P : ℝ} (hP : 0 ≤ P) :
    ((fun lam : ℝ ↦ arzfPrecoder V s lam P -
        totalPowerNormalize (mrtMatrix V * Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) P)
        =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹) ∧
      totalPowerNormalize (mrtMatrix V * Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) P =
        mrtPrecoder ((Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) * V) P := by
  set S2 : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)
  have hW₀ : mrtMatrix V * S2 ≠ 0 := mrtMatrix_mul_diag_ne_zero V hs hV
  have hO := totalPowerNormalize_comp_sub_isBigO hW₀ hP
    (smul_arzfMatrix_sub_mrt_mul_sq_isBigO V hs) tendsto_inv_atTop_zero
  refine ⟨hO.congr' ?_ EventuallyEq.rfl, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [arzfPrecoder_def V s lam P,
      ← totalPowerNormalize_pos_smul (arzfMatrix V s lam) P hlam]
  · rw [mrtPrecoder_def, mrtMatrix_mul_diag_eq]

/-- High-noise convergence rate for per-antenna normalized ARZF (`\label{theorem_as}`, part 2,
repaired): `arzfPerAntennaPrecoder V s lam P - perAntennaNormalize (mrtMatrix V * S²) P = O(lam⁻¹)`
as `lam → +∞`, and
`perAntennaNormalize (mrtMatrix V * S²) P = mrtPerAntennaPrecoder (S² * V) P`. -/
theorem arzfPerAntennaPrecoder_atTop_isBigO
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ} [NeZero T]
    (V : Matrix ιL (Fin T) ℂ) {s : ιL → ℝ} (hs : ∀ l, s l ≠ 0) (hV : V ≠ 0)
    {P : ℝ} (hP : 0 ≤ P) :
    ((fun lam : ℝ ↦ arzfPerAntennaPrecoder V s lam P -
        perAntennaNormalize (mrtMatrix V * Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) P)
        =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹) ∧
      perAntennaNormalize (mrtMatrix V * Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) P =
        mrtPerAntennaPrecoder ((Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) * V) P := by
  set S2 : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ)
  have hW₀ : mrtMatrix V * S2 ≠ 0 := mrtMatrix_mul_diag_ne_zero V hs hV
  have hO := perAntennaNormalize_comp_sub_isBigO hW₀ hP
    (smul_arzfMatrix_sub_mrt_mul_sq_isBigO V hs) tendsto_inv_atTop_zero
  refine ⟨hO.congr' ?_ EventuallyEq.rfl, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [arzfPerAntennaPrecoder_def V s lam P,
      ← perAntennaNormalize_pos_smul (arzfMatrix V s lam) P hlam]
  · rw [mrtPerAntennaPrecoder_def, mrtMatrix_mul_diag_eq]

end HighNoise

/-! ### Concrete 2-user witness verification -/

section Witness

private lemma witness_truncSing_ne_zero :
    ∀ kl : Σ k : Fin 2, Fin (witnessL k),
      truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ≠ 0 := by
  rintro ⟨k, l⟩
  fin_cases k <;> fin_cases l <;> simp

private lemma witness_truncRightSing_ne_zero :
    truncRightSing witnessV witnessL_le_witnessR ≠ 0 :=
  truncRightSing_ne_zero witnessL_le_witnessR witness_isUserReducedSVD ⟨⟨0, 0⟩⟩

/-- Low-noise limit of unnormalized ARZF instantiated on the concrete 2-user witness. -/
theorem witness_arzfMatrix_tendsto_zfMatrix :
    Tendsto
      (fun lam : ℝ ↦
        arzfMatrix (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (zfMatrix (truncRightSing witnessV witnessL_le_witnessR))) :=
  arzfMatrix_tendsto_zfMatrix (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero witness_isUnit_truncRightSing_mul_conjTranspose

/-- Low-noise `O(λ)` rate of unnormalized ARZF instantiated on the concrete 2-user witness. -/
theorem witness_arzfMatrix_sub_zfMatrix_isBigO :
    (fun lam : ℝ ↦
        arzfMatrix (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam -
          zfMatrix (truncRightSing witnessV witnessL_le_witnessR))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun lam : ℝ ↦ lam :=
  arzfMatrix_sub_zfMatrix_isBigO (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero witness_isUnit_truncRightSing_mul_conjTranspose

/-- Low-noise `O(λ)` rate of total-power normalized ARZF instantiated on the concrete 2-user
witness. -/
theorem witness_arzfPrecoder_sub_zfPrecoder_isBigO {P : ℝ} (hP : 0 ≤ P) :
    (fun lam : ℝ ↦
        arzfPrecoder (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam P -
          zfPrecoder (truncRightSing witnessV witnessL_le_witnessR) P)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun lam : ℝ ↦ lam :=
  arzfPrecoder_sub_zfPrecoder_isBigO (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero witness_isUnit_truncRightSing_mul_conjTranspose hP

/-- Low-noise `O(λ)` rate of per-antenna normalized ARZF instantiated on the concrete 2-user
witness. -/
theorem witness_arzfPerAntennaPrecoder_sub_zfPerAntennaPrecoder_isBigO
    {P : ℝ} (hP : 0 ≤ P) :
    (fun lam : ℝ ↦
        arzfPerAntennaPrecoder (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam P -
          zfPerAntennaPrecoder (truncRightSing witnessV witnessL_le_witnessR) P)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun lam : ℝ ↦ lam :=
  arzfPerAntennaPrecoder_sub_zfPerAntennaPrecoder_isBigO
    (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero witness_isUnit_truncRightSing_mul_conjTranspose hP

/-- High-noise `O(λ⁻¹)` rate of rescaled unnormalized ARZF instantiated on the concrete 2-user
witness. -/
theorem witness_smul_arzfMatrix_sub_mrt_mul_sq_isBigO :
    (fun lam : ℝ ↦
        (lam : ℂ) •
          arzfMatrix (truncRightSing witnessV witnessL_le_witnessR)
            (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam -
          mrtMatrix (truncRightSing witnessV witnessL_le_witnessR) *
            Matrix.diagonal fun kl : Σ k, Fin (witnessL k) ↦
              ((truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ^ 2 : ℝ) : ℂ))
      =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹ :=
  smul_arzfMatrix_sub_mrt_mul_sq_isBigO (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero

/-- High-noise `O(λ⁻²)` rate of unnormalized ARZF instantiated on the concrete 2-user witness. -/
theorem witness_arzfMatrix_atTop_isBigO :
    (fun lam : ℝ ↦
        arzfMatrix (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam -
          (lam⁻¹ : ℂ) • (mrtMatrix (truncRightSing witnessV witnessL_le_witnessR) *
            Matrix.diagonal fun kl : Σ k, Fin (witnessL k) ↦
              ((truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ^ 2 : ℝ) : ℂ)))
      =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹ ^ 2 :=
  arzfMatrix_atTop_isBigO (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero

/-- High-noise decay to zero of unnormalized ARZF instantiated on the concrete 2-user witness. -/
theorem witness_arzfMatrix_tendsto_zero :
    Tendsto
      (fun lam : ℝ ↦
        arzfMatrix (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam)
      Filter.atTop (nhds 0) :=
  arzfMatrix_tendsto_zero (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero

/-- High-noise `O(λ⁻¹)` rate of total-power normalized ARZF instantiated on the concrete 2-user
witness. -/
theorem witness_arzfPrecoder_atTop_isBigO {P : ℝ} (hP : 0 ≤ P) :
    ((fun lam : ℝ ↦
        arzfPrecoder (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam P -
          totalPowerNormalize (mrtMatrix (truncRightSing witnessV witnessL_le_witnessR) *
            Matrix.diagonal fun kl : Σ k, Fin (witnessL k) ↦
              ((truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ^ 2 : ℝ) : ℂ)) P)
        =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹) ∧
      totalPowerNormalize (mrtMatrix (truncRightSing witnessV witnessL_le_witnessR) *
        Matrix.diagonal fun kl : Σ k, Fin (witnessL k) ↦
          ((truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ^ 2 : ℝ) : ℂ)) P =
        mrtPrecoder ((Matrix.diagonal fun kl : Σ k, Fin (witnessL k) ↦
          ((truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ^ 2 : ℝ) : ℂ)) *
          truncRightSing witnessV witnessL_le_witnessR) P :=
  arzfPrecoder_atTop_isBigO (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero witness_truncRightSing_ne_zero hP

/-- High-noise `O(λ⁻¹)` rate of per-antenna normalized ARZF instantiated on the concrete 2-user
witness. -/
theorem witness_arzfPerAntennaPrecoder_atTop_isBigO {P : ℝ} (hP : 0 ≤ P) :
    ((fun lam : ℝ ↦
        arzfPerAntennaPrecoder (truncRightSing witnessV witnessL_le_witnessR)
          (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) lam P -
          perAntennaNormalize (mrtMatrix (truncRightSing witnessV witnessL_le_witnessR) *
            Matrix.diagonal fun kl : Σ k, Fin (witnessL k) ↦
              ((truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ^ 2 : ℝ) : ℂ)) P)
        =O[Filter.atTop] fun lam : ℝ ↦ lam⁻¹) ∧
      perAntennaNormalize (mrtMatrix (truncRightSing witnessV witnessL_le_witnessR) *
        Matrix.diagonal fun kl : Σ k, Fin (witnessL k) ↦
          ((truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ^ 2 : ℝ) : ℂ)) P =
        mrtPerAntennaPrecoder ((Matrix.diagonal fun kl : Σ k, Fin (witnessL k) ↦
          ((truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ^ 2 : ℝ) : ℂ)) *
          truncRightSing witnessV witnessL_le_witnessR) P :=
  arzfPerAntennaPrecoder_atTop_isBigO (truncRightSing witnessV witnessL_le_witnessR)
    witness_truncSing_ne_zero witness_truncRightSing_ne_zero hP

end Witness

end Papers.arxiv_2107_00853
