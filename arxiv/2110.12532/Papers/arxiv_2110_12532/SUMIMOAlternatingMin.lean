module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathylakshmi P, Radha Krishna Ganti,
   "Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition", arXiv:2110.12532
   (v1), https://arxiv.org/abs/2110.12532, DOI: https://doi.org/10.1109/WCNC51071.2022.9771783.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12532.DFTSystemModel

/-!
# SU-MIMO Alternating Minimization Fronthaul Compression and BBU MRC Recovery

Formalizes Section III.A (SU-MIMO System, Eqs. (4a)–(4b), Algorithm 1, and BBU maximal ratio
combining recovery Eq. (9)) of Aswathylakshmi P and Radha Krishna Ganti, *Fronthaul Compression
for Uplink Massive MIMO using Matrix Decomposition* (`arXiv:2110.12532v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_12532.suObjective` & `suStoppingCond`: the Frobenius-norm squared
  reconstruction objective `‖Y_f - diag(x) F_L H‖_F^2` and stopping criterion
  `‖Y_f - diag(x) F_L H‖_F < ε ‖Y_f‖_F` (Algorithm 1, line 11).
- `Papers.arxiv_2110_12532.suInitX`, `suUpdateH`, `suUpdateXVec`, `suUpdateX`, `suAltMinStep`,
  and `suAltMinIter`: initialization from the first column of `Y_f` and the closed-form
  alternating minimization updates (Eqs. (4a)–(4b), Algorithm 1).
- `Papers.arxiv_2110_12532.suUpdateH_optimal`, `suUpdateX_row_sq_eq`, `suUpdateX_optimal`,
  `suAltMinStep_monotone`, and `suAltMinIter_monotone`: exact per-block global optimality of
  both alternating steps and monotonic non-increase of the Frobenius objective along Algorithm 1.
- `Papers.arxiv_2110_12532.suReconstruction_smul_invariant`: scalar scaling invariance
  `diag(λ⁻¹ x) F_L (λ H) = diag(x) F_L H` for `λ ≠ 0` (Section III.A, Recovery at BBU, Eq. (9)).
- `Papers.arxiv_2110_12532.suMRCRecover` & `suMRCRecover_noiseless`: BBU maximal ratio
  combining (MRC) equalization and exact symbol recovery in the noiseless SU-MIMO regime.

## Source correspondence

- Section III.A, Eqs. (4a)–(4b) & Algorithm 1: `suObjective`, `suStoppingCond`, `suInitX`,
  `suUpdateH`, `suUpdateXVec`, `suUpdateX`, `suAltMinStep`, `suAltMinIter`,
  `suUpdateH_optimal`, `suUpdateX_row_sq_eq`, `suUpdateX_optimal`, `suAltMinStep_monotone`,
  `suAltMinIter_monotone`.
- Section III.A, Recovery at BBU, Eq. (9): `suReconstruct`, `suReconstruction_smul_invariant`,
  `suMRCRecover`, `suMRCRecover_noiseless`.

## Formalization Notes

None for the SU-MIMO alternating minimization and BBU MRC recovery results in this module.
-/

public section

namespace Papers.arxiv_2110_12532

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

private lemma diagonal_mul_apply {m n : Type*} [Fintype m] [DecidableEq m]
    (x : m → ℂ) (B : Matrix m n ℂ) (i : m) (j : n) :
    (Matrix.diagonal x * B) i j = x i * B i j := by
  simp [Matrix.mul_apply, Matrix.diagonal]

/-! ### SU-MIMO Objective, Stopping Criterion, and Algorithm 1 Updates -/

/-- Frobenius-norm squared reconstruction objective `‖Y_f - diag(x) F_L H‖_F^2` for SU-MIMO
fronthaul compression (Section III.A, Eqs. (4a)–(4b)). -/
noncomputable def suObjective {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) : ℝ :=
  ‖Yf - Matrix.diagonal x * truncatedDFT N L * H‖ ^ 2

/-- Definitional unfolding of `suObjective`. -/
theorem suObjective_def {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suObjective Yf x H = ‖Yf - Matrix.diagonal x * truncatedDFT N L * H‖ ^ 2 := by
  unfold suObjective; rfl

/-- Nonnegativity of `suObjective`. -/
theorem suObjective_nonneg {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) :
    0 ≤ suObjective Yf x H :=
  sq_nonneg _

/-- `suObjective Yf x H = 0` if and only if `Yf = diag(x) F_L H`. -/
theorem suObjective_eq_zero_iff {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suObjective Yf x H = 0 ↔ Yf = Matrix.diagonal x * truncatedDFT N L * H := by
  rw [suObjective_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Relative Frobenius error stopping condition `‖Y_f - diag(x) F_L H‖_F < ε ‖Y_f‖_F`
(Algorithm 1, line 11). -/
def suStoppingCond {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) (ε : ℝ) : Prop :=
  ‖Yf - Matrix.diagonal x * truncatedDFT N L * H‖ < ε * ‖Yf‖

/-- Definitional equivalence for `suStoppingCond`. -/
@[simp]
theorem suStoppingCond_iff {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) (ε : ℝ) :
    suStoppingCond Yf x H ε ↔
      ‖Yf - Matrix.diagonal x * truncatedDFT N L * H‖ < ε * ‖Yf‖ := by
  unfold suStoppingCond; rfl

/-- An exact factorization satisfies `suStoppingCond` for every positive tolerance `ε > 0`
whenever `Y_f ≠ 0`. -/
theorem suStoppingCond_of_eq {N L Nr : ℕ} {Yf : Matrix (Fin N) (Fin Nr) ℂ}
    {x : Fin N → ℂ} {H : Matrix (Fin L) (Fin Nr) ℂ} {ε : ℝ}
    (hYf : Yf ≠ 0) (hε : 0 < ε) (heq : Yf = Matrix.diagonal x * truncatedDFT N L * H) :
    suStoppingCond Yf x H ε := by
  have hzero : ‖Yf - Matrix.diagonal x * truncatedDFT N L * H‖ = 0 := by
    rw [heq, sub_self, norm_zero]
  rw [suStoppingCond_iff, hzero]
  exact mul_pos hε (norm_pos_iff.mpr hYf)

/-- Initial symbol vector `x_0` whose diagonal forms `X̂_0`, initialized to the first column of
`Y_f` (Algorithm 1, line 3). -/
def suInitX {N Nr : ℕ} (hNr : 0 < Nr) (Yf : Matrix (Fin N) (Fin Nr) ℂ) : Fin N → ℂ :=
  fun m ↦ Yf m ⟨0, hNr⟩

/-- Definitional unfolding of `suInitX`. -/
theorem suInitX_def {N Nr : ℕ} (hNr : 0 < Nr) (Yf : Matrix (Fin N) (Fin Nr) ℂ) :
    suInitX hNr Yf = fun m ↦ Yf m ⟨0, hNr⟩ := by
  unfold suInitX; rfl

/-- Entrywise evaluation of `suInitX`. -/
@[simp]
theorem suInitX_apply {N Nr : ℕ} (hNr : 0 < Nr) (Yf : Matrix (Fin N) (Fin Nr) ℂ) (m : Fin N) :
    suInitX hNr Yf m = Yf m ⟨0, hNr⟩ := by
  unfold suInitX; rfl

/-- Closed-form channel update `Ĥ_{k+1} = (diag(x_k) F_L)† Y_f` (Algorithm 1, line 5,
Eq. (4a)). -/
noncomputable def suUpdateH {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) : Matrix (Fin L) (Fin Nr) ℂ :=
  (Matrix.diagonal x * truncatedDFT N L).pinv * Yf

/-- Definitional unfolding of `suUpdateH`. -/
theorem suUpdateH_def {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ) (x : Fin N → ℂ) :
    suUpdateH Yf x = (Matrix.diagonal x * truncatedDFT N L).pinv * Yf := by
  unfold suUpdateH; rfl

/-- Closed-form diagonal symbol vector update for `B = F_L H`:
`x_{k+1}(m) = (∑_r Y_{m,r} B_{m,r}^*) / (∑_r |B_{m,r}|^2)` (Algorithm 1, lines 6–9, Eq. (4b)). -/
noncomputable def suUpdateXVec {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (H : Matrix (Fin L) (Fin Nr) ℂ) : Fin N → ℂ :=
  let B := truncatedDFT N L * H
  fun m ↦ (∑ r : Fin Nr, Yf m r * star (B m r)) /
    ((∑ r : Fin Nr, Complex.normSq (B m r) : ℝ) : ℂ)

/-- Definitional unfolding of `suUpdateXVec`. -/
theorem suUpdateXVec_def {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suUpdateXVec Yf H =
      let B := truncatedDFT N L * H
      fun m ↦ (∑ r : Fin Nr, Yf m r * star (B m r)) /
        ((∑ r : Fin Nr, Complex.normSq (B m r) : ℝ) : ℂ) := by
  unfold suUpdateXVec; rfl

/-- Entrywise evaluation of `suUpdateXVec`. -/
@[simp]
theorem suUpdateXVec_apply {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (H : Matrix (Fin L) (Fin Nr) ℂ) (m : Fin N) :
    suUpdateXVec Yf H m =
      (∑ r : Fin Nr, Yf m r * star ((truncatedDFT N L * H) m r)) /
        ((∑ r : Fin Nr, Complex.normSq ((truncatedDFT N L * H) m r) : ℝ) : ℂ) := by
  unfold suUpdateXVec; rfl

/-- Closed-form diagonal matrix update `X̂_{k+1} = diag(suUpdateXVec Yf H_{k+1})` (Algorithm 1,
lines 6–9, Eq. (4b)). -/
noncomputable def suUpdateX {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (H : Matrix (Fin L) (Fin Nr) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (suUpdateXVec Yf H)

/-- Definitional unfolding of `suUpdateX`. -/
theorem suUpdateX_def {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suUpdateX Yf H = Matrix.diagonal (suUpdateXVec Yf H) := by
  unfold suUpdateX; rfl

/-- One alternating minimization iteration `(x_k, H_k) ↦ (x_{k+1}, H_{k+1})` of Algorithm 1:
first `H_{k+1} = suUpdateH Yf x_k`, then `x_{k+1} = suUpdateXVec Yf H_{k+1}`. -/
noncomputable def suAltMinStep {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (state : (Fin N → ℂ) × Matrix (Fin L) (Fin Nr) ℂ) :
    (Fin N → ℂ) × Matrix (Fin L) (Fin Nr) ℂ :=
  let H_next := suUpdateH Yf state.1
  let x_next := suUpdateXVec Yf H_next
  (x_next, H_next)

/-- Definitional unfolding of `suAltMinStep`. -/
theorem suAltMinStep_def {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (state : (Fin N → ℂ) × Matrix (Fin L) (Fin Nr) ℂ) :
    suAltMinStep Yf state =
      let H_next := suUpdateH Yf state.1
      (suUpdateXVec Yf H_next, H_next) := by
  unfold suAltMinStep; rfl

/-- `k`-th iterate `(x_k, H_k)` of Algorithm 1 starting from `x_0 = suInitX hNr Yf`. -/
noncomputable def suAltMinIter {N L Nr : ℕ} (hNr : 0 < Nr)
    (Yf : Matrix (Fin N) (Fin Nr) ℂ) :
    ℕ → (Fin N → ℂ) × Matrix (Fin L) (Fin Nr) ℂ
  | 0 => (suInitX hNr Yf, 0)
  | k + 1 => suAltMinStep Yf (suAltMinIter hNr Yf k)

/-- Base case `k = 0` of `suAltMinIter`. -/
@[simp]
theorem suAltMinIter_zero {N L Nr : ℕ} (hNr : 0 < Nr) (Yf : Matrix (Fin N) (Fin Nr) ℂ) :
    suAltMinIter (L := L) hNr Yf 0 = (suInitX hNr Yf, 0) := by
  unfold suAltMinIter; rfl

/-- Successor step of `suAltMinIter`. -/
@[simp]
theorem suAltMinIter_succ {N L Nr : ℕ} (hNr : 0 < Nr)
    (Yf : Matrix (Fin N) (Fin Nr) ℂ) (k : ℕ) :
    suAltMinIter (L := L) hNr Yf (k + 1) = suAltMinStep Yf (suAltMinIter (L := L) hNr Yf k) := by
  conv_lhs => unfold suAltMinIter

/-! ### Per-Step Optimality and Monotonicity of Algorithm 1 -/

/-- **Global Optimality of the Channel Update (Eq. (4a))**: for fixed `x`, `suUpdateH Yf x`
globally minimizes `suObjective Yf x H` over all `H : Matrix (Fin L) (Fin Nr) ℂ`. -/
theorem suUpdateH_optimal {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suObjective Yf x (suUpdateH (L := L) Yf x) ≤ suObjective Yf x H := by
  simpa [suObjective_def, suUpdateH_def] using
    frobenius_norm_sq_sub_pinv_mul_le (Matrix.diagonal x * truncatedDFT N L) Yf H

/-- **Row-Wise Quadratic Identity for the Diagonal Symbol Update (Eq. (4b))**: for any row
vectors `y b : Fin Nr → ℂ` and `z : ℂ`, setting
`zOpt = (∑ r, y r * star (b r)) / (∑ r, Complex.normSq (b r))` yields
`∑ r, |y r - z * b r|^2 = ∑ r, |y r - zOpt * b r|^2 + |zOpt - z|^2 * ∑ r, |b r|^2`,
holding unconditionally both when `∑ r, |b r|^2 = 0` and when `∑ r, |b r|^2 > 0`. -/
theorem suUpdateX_row_sq_eq {Nr : ℕ} (y b : Fin Nr → ℂ) (z : ℂ) :
    let zOpt := (∑ r : Fin Nr, y r * star (b r)) /
      ((∑ r : Fin Nr, Complex.normSq (b r) : ℝ) : ℂ)
    ∑ r : Fin Nr, Complex.normSq (y r - z * b r) =
      ∑ r : Fin Nr, Complex.normSq (y r - zOpt * b r) +
        Complex.normSq (zOpt - z) * ∑ r : Fin Nr, Complex.normSq (b r) := by
  intro zOpt
  set S : ℝ := ∑ r : Fin Nr, Complex.normSq (b r)
  by_cases hS : S = 0
  · have hb : ∀ r : Fin Nr, b r = 0 := by
      have h0 : ∀ r ∈ (Finset.univ : Finset (Fin Nr)), Complex.normSq (b r) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ Complex.normSq_nonneg (b r))).mp hS
      intro r
      exact Complex.normSq_eq_zero.mp (h0 r (Finset.mem_univ r))
    simp [hb, hS]
  · have hSC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
    set num : ℂ := ∑ r : Fin Nr, y r * star (b r)
    have hzOpt : zOpt * (S : ℂ) = num := div_mul_cancel₀ num hSC
    have hsplit : ∀ r : Fin Nr,
        Complex.normSq (y r - z * b r) =
          Complex.normSq (y r - zOpt * b r) +
            Complex.normSq (zOpt - z) * Complex.normSq (b r) +
            2 * ((y r - zOpt * b r) * starRingEnd ℂ ((zOpt - z) * b r)).re := by
      intro r
      have heq : y r - z * b r = (y r - zOpt * b r) + (zOpt - z) * b r := by ring
      rw [heq, Complex.normSq_add, Complex.normSq_mul]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
    have horth : ∑ r : Fin Nr, (y r - zOpt * b r) * starRingEnd ℂ ((zOpt - z) * b r) = 0 := by
      have hterm : ∀ r : Fin Nr,
          (y r - zOpt * b r) * starRingEnd ℂ ((zOpt - z) * b r) =
            starRingEnd ℂ (zOpt - z) *
              (y r * star (b r) - zOpt * (Complex.normSq (b r) : ℂ)) := by
        intro r
        have hconj : b r * starRingEnd ℂ (b r) = (Complex.normSq (b r) : ℂ) :=
          Complex.mul_conj (b r)
        rw [map_mul, ← hconj]
        change (y r - zOpt * b r) * (starRingEnd ℂ (zOpt - z) * starRingEnd ℂ (b r)) =
          starRingEnd ℂ (zOpt - z) *
            (y r * starRingEnd ℂ (b r) - zOpt * (b r * starRingEnd ℂ (b r)))
        ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Complex.ofReal_sum]
      change starRingEnd ℂ (zOpt - z) * (num - zOpt * (S : ℂ)) = 0
      rw [hzOpt, sub_self, mul_zero]
    rw [horth, Complex.zero_re, mul_zero, add_zero]

private lemma suObjective_eq_sum_rows {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suObjective Yf x H =
      ∑ m : Fin N, ∑ r : Fin Nr,
        Complex.normSq (Yf m r - x m * (truncatedDFT N L * H) m r) := by
  rw [suObjective_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [Matrix.sub_apply, Matrix.mul_assoc, diagonal_mul_apply]

/-- **Global Optimality of the Diagonal Symbol Update (Eq. (4b))**: for fixed `H`,
`suUpdateXVec Yf H` globally minimizes `suObjective Yf x H` over all `x : Fin N → ℂ`. -/
theorem suUpdateX_optimal {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suObjective Yf (suUpdateXVec Yf H) H ≤ suObjective Yf x H := by
  rw [suObjective_eq_sum_rows, suObjective_eq_sum_rows]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hrow := suUpdateX_row_sq_eq
    (fun r : Fin Nr ↦ Yf m r) (fun r : Fin Nr ↦ (truncatedDFT N L * H) m r) (x m)
  dsimp only at hrow
  rw [← suUpdateXVec_apply] at hrow
  rw [hrow]
  exact le_add_of_nonneg_right
    (mul_nonneg (Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _))

/-- **Single-Step Monotonicity of Algorithm 1**: each alternating minimization step
`(x_k, H_k) ↦ (x_{k+1}, H_{k+1})` does not increase `suObjective`. -/
theorem suAltMinStep_monotone {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (state : (Fin N → ℂ) × Matrix (Fin L) (Fin Nr) ℂ) :
    suObjective Yf (suAltMinStep Yf state).1 (suAltMinStep Yf state).2 ≤
      suObjective Yf state.1 state.2 := by
  calc suObjective Yf (suAltMinStep Yf state).1 (suAltMinStep Yf state).2
      ≤ suObjective Yf state.1 (suAltMinStep Yf state).2 :=
        suUpdateX_optimal Yf state.1 (suAltMinStep Yf state).2
    _ ≤ suObjective Yf state.1 state.2 :=
        suUpdateH_optimal Yf state.1 state.2

/-- **Monotonic Non-Increase Along Algorithm 1 Iterations**: for `k₁ ≤ k₂`, the Frobenius
objective at iteration `k₂` is at most that at iteration `k₁`. -/
theorem suAltMinIter_monotone {N L Nr : ℕ} (hNr : 0 < Nr)
    (Yf : Matrix (Fin N) (Fin Nr) ℂ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    suObjective Yf (suAltMinIter (L := L) hNr Yf k₂).1
        (suAltMinIter (L := L) hNr Yf k₂).2 ≤
      suObjective Yf (suAltMinIter (L := L) hNr Yf k₁).1
        (suAltMinIter (L := L) hNr Yf k₁).2 := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact (suAltMinStep_monotone Yf (suAltMinIter (L := L) hNr Yf m)).trans ih

/-- `Antitone` formulation of `suAltMinIter_monotone`. -/
theorem antitone_suAltMinIter {N L Nr : ℕ} (hNr : 0 < Nr)
    (Yf : Matrix (Fin N) (Fin Nr) ℂ) :
    Antitone
      (fun k ↦ suObjective Yf (suAltMinIter (L := L) hNr Yf k).1
        (suAltMinIter (L := L) hNr Yf k).2) :=
  fun _ _ hk ↦ suAltMinIter_monotone hNr Yf hk

/-! ### BBU Reconstruction, Scalar Scaling Invariance, and MRC Recovery -/

/-- BBU frequency-domain signal reconstruction `Ŷ_f = diag(x) F_L H` (Section III.A,
Recovery at BBU, Eq. (9)). -/
noncomputable def suReconstruct {N L Nr : ℕ} (x : Fin N → ℂ)
    (H : Matrix (Fin L) (Fin Nr) ℂ) : Matrix (Fin N) (Fin Nr) ℂ :=
  Matrix.diagonal x * truncatedDFT N L * H

/-- Definitional unfolding of `suReconstruct`. -/
theorem suReconstruct_def {N L Nr : ℕ} (x : Fin N → ℂ)
    (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suReconstruct x H = Matrix.diagonal x * truncatedDFT N L * H := by
  unfold suReconstruct; rfl

/-- **Scalar Scaling Invariance of SU-MIMO Reconstruction (Section III.A, Eq. (9))**:
for any nonzero scalar `λ ∈ ℂ`, rescaling `x ↦ λ⁻¹ • x` and `H ↦ λ • H` leaves the
reconstructed matrix `diag(x) F_L H` unchanged. -/
theorem suReconstruction_smul_invariant {N L Nr : ℕ} (lam : ℂ) (hlam : lam ≠ 0)
    (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) :
    Matrix.diagonal (lam⁻¹ • x) * truncatedDFT N L * (lam • H) =
      Matrix.diagonal x * truncatedDFT N L * H := by
  have hdiag : Matrix.diagonal (lam⁻¹ • x) = lam⁻¹ • Matrix.diagonal x := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hlam, one_smul]

/-- Invariance of `suObjective` under nonzero reciprocal scalar rescaling `(λ⁻¹ • x, λ • H)`. -/
theorem suObjective_smul_invariant {N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (lam : ℂ) (hlam : lam ≠ 0) (x : Fin N → ℂ) (H : Matrix (Fin L) (Fin Nr) ℂ) :
    suObjective Yf (lam⁻¹ • x) (lam • H) = suObjective Yf x H := by
  rw [suObjective_def, suObjective_def, suReconstruction_smul_invariant lam hlam]

/-- BBU maximal ratio combining (MRC) equalizer on subcarrier `m` for SU-MIMO data recovery
(Section III.A, Recovery at BBU):
`x̂_m = (∑_r h_{m,r}^* y_{m,r}) / (∑_r |h_{m,r}|^2)`. -/
noncomputable def suMRCRecover {N Nr : ℕ} (y h : Matrix (Fin N) (Fin Nr) ℂ) (m : Fin N) : ℂ :=
  (∑ r : Fin Nr, star (h m r) * y m r) /
    ((∑ r : Fin Nr, Complex.normSq (h m r) : ℝ) : ℂ)

/-- Definitional unfolding of `suMRCRecover`. -/
theorem suMRCRecover_def {N Nr : ℕ} (y h : Matrix (Fin N) (Fin Nr) ℂ) (m : Fin N) :
    suMRCRecover y h m =
      (∑ r : Fin Nr, star (h m r) * y m r) /
        ((∑ r : Fin Nr, Complex.normSq (h m r) : ℝ) : ℂ) := by
  unfold suMRCRecover; rfl

/-- **Exact Noiseless BBU MRC Symbol Recovery (Section III.A, Recovery at BBU)**:
whenever the received frequency-domain row satisfies `y_{m,r} = x_m h_{m,r}` for all receive
antennas `r` and the channel on subcarrier `m` is nonzero (`∃ r, h_{m,r} ≠ 0`), maximal ratio
combining recovers `x_m` exactly. -/
theorem suMRCRecover_noiseless {N Nr : ℕ} (y h : Matrix (Fin N) (Fin Nr) ℂ)
    (x : Fin N → ℂ) (m : Fin N) (hy : ∀ r : Fin Nr, y m r = x m * h m r)
    (hh : ∃ r : Fin Nr, h m r ≠ 0) :
    suMRCRecover y h m = x m := by
  rw [suMRCRecover_def]
  obtain ⟨r₀, hr₀⟩ := hh
  have hS_pos : 0 < ∑ r : Fin Nr, Complex.normSq (h m r) :=
    Finset.sum_pos' (fun r _ ↦ Complex.normSq_nonneg (h m r))
      ⟨r₀, Finset.mem_univ r₀, Complex.normSq_pos.mpr hr₀⟩
  have hS_ne : ((∑ r : Fin Nr, Complex.normSq (h m r) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hS_pos)
  have hnum : (∑ r : Fin Nr, star (h m r) * y m r) =
      x m * ((∑ r : Fin Nr, Complex.normSq (h m r) : ℝ) : ℂ) := by
    have hterm : ∀ r : Fin Nr, star (h m r) * y m r = x m * (Complex.normSq (h m r) : ℂ) := by
      intro r
      have hconj : h m r * starRingEnd ℂ (h m r) = (Complex.normSq (h m r) : ℂ) :=
        Complex.mul_conj (h m r)
      rw [hy r, ← hconj]
      change starRingEnd ℂ (h m r) * (x m * h m r) = x m * (h m r * starRingEnd ℂ (h m r))
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [hnum, mul_div_cancel_right₀ _ hS_ne]

/-- **End-to-End Noiseless BBU MRC Recovery from Reconstructed `Ŷ_f = diag(x) F_L H_t`**:
if `Y_f = diag(x) F_L H_t` and `H_f = F_L H_t`, then applying BBU MRC equalization to `(Y_f, H_f)`
recovers `x_m` on every subcarrier `m` where `H_f` has a nonzero antenna entry. -/
theorem suMRCRecover_of_reconstruct {N L Nr : ℕ}
    {Yf : Matrix (Fin N) (Fin Nr) ℂ} {x : Fin N → ℂ} {Ht : Matrix (Fin L) (Fin Nr) ℂ}
    (hYf : Yf = suReconstruct x Ht) (m : Fin N)
    (hh : ∃ r : Fin Nr, (truncatedDFT N L * Ht) m r ≠ 0) :
    suMRCRecover Yf (truncatedDFT N L * Ht) m = x m := by
  refine suMRCRecover_noiseless Yf (truncatedDFT N L * Ht) x m (fun r ↦ ?_) hh
  rw [hYf, suReconstruct_def, Matrix.mul_assoc, diagonal_mul_apply]

end Papers.arxiv_2110_12532
