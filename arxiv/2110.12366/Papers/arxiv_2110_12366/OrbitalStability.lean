module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.Thresholds

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Relative-Position Trace Series and Orbital Contraction Estimates

Formalizes the noncommutative Cauchy-product trace series `(D-12-1-3)` and `(D-17-1)` for squared
Frobenius distances between pairwise relative positions, left-unitary invariance of relative
positions, the first-order relative-position trace lower bound `(D-13-1)` and its coupling
perturbation bound `(D-17-3)`, the higher-order trace estimate Lemma 6.3 and its
Strang splitting counterpart `(D-17-2)`, and the one-step relative-position contraction `(D-14-1)`
for Discrete Lohe Matrix Model B from Sections 6.1.2 and 6.2 of `arXiv:2110.12366v3`, proved under
standard Lean axioms.

## Main declarations

- Relative-position trace functionals and invariance: `couplingTermM`, `couplingTermT`,
  `relTermT`, `couplingTermM_symm`, `frobNorm_relPos_unitary_mul`, `relPosDist_unitary_mul`,
  `frobNorm_relPos_dlmBStep_eq_homogDlmStep`, `relPosDist_dlmBStep_eq_homogDlmStep`.
- Exponential relative-position series: `summable_couplingTermT_series`,
  `frobNorm_relPos_exp_skew_sq`, `summable_relTermT_series`, `frobNorm_relPos_homogDlmStep_sq`,
  `frobNorm_relPos_dlmBStep_sq`.
- First-order trace identities and bounds: `couplingTermT_one_eq`, `relTermT_one_eq`,
  `relTermT_one_ge_two_two`, `relTermT_one_ge`, `abs_couplingTermT_one_sub_le`.
- Higher-order trace bounds: `abs_couplingTermT_le`, `abs_relTermT_le`.
- One-step Model B relative-position contraction: `frobNorm_relPos_homogDlmStep_sq_le`,
  `frobNorm_relPos_dlmBStep_sq_le`, `relPosDist_dlmBStep_sq_le`, `relPosDist_dlmBStep_le`,
  `dlmB_contraction_factor_mem_Ioo`.

## Source correspondence

Corresponds to Sections 6.1.2 and 6.2 of `main.tex`
(`arXiv:2110.12366v3`):
- Relative-position power series `(D-12-1-3)`, `(D-14)`, and `(D-17-1)` (lines 1238–1262,
  1570–1574).
- First-order estimate `(D-13-1)` and perturbation bound `(D-17-3)`–`(D-17-4)` (lines 1284–1289,
  1581–1620).
- Higher-order estimate Lemma 6.3 and `(D-17-2)` (lines 1291–1330, 1577–1579).
- One-step relative-position contraction `(D-14-1)` (lines 1349–1358).

## Formalization notes

None in the statements formalized in this module (see `Papers/arxiv_2110_12366/README.md` under
`## Formalization Notes` for Theorem 6.4(ii) and Theorem 6.9(ii)).
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Topology
open scoped Matrix

/-! ### General Relative-Position Trace Terms and Left-Unitary Invariance -/

section RelativePositionTraceDefs

variable {N d : ℕ}

private theorem conjTranspose_mem_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hU.1)

/-- Summand `\mathcal{M}_{k,l}` of the relative-position Cauchy product `(D-14)` and `(D-17-1)`
for general generator ensembles `A, B` and state ensembles `V, W`. -/
noncomputable def couplingTermM (A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (k l : ℕ) : ℝ :=
  ((binomMatrixDiff (B i) (A i) k * (V i * (V j)ᴴ) *
      binomMatrixDiff (A j) (B j) l * (W j * (W i)ᴴ)).trace +
    (binomMatrixDiff (B j) (A j) l * (V j * (V i)ᴴ) *
      binomMatrixDiff (A i) (B i) k * (W i * (W j)ᴴ)).trace).re

theorem couplingTermM_def (A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (k l : ℕ) :
    couplingTermM A B V W i j k l =
      ((binomMatrixDiff (B i) (A i) k * (V i * (V j)ᴴ) *
          binomMatrixDiff (A j) (B j) l * (W j * (W i)ᴴ)).trace +
        (binomMatrixDiff (B j) (A j) l * (V j * (V i)ᴴ) *
          binomMatrixDiff (A i) (B i) k * (W i * (W j)ᴴ)).trace).re := by rfl

/-- Degree-`m` relative-position trace coefficient `\mathcal{T}_m` / `\widehat{\mathcal{T}}_m`
from `(D-14)` and `(D-17-1)`. -/
noncomputable def couplingTermT (A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * couplingTermM A B V W i j k (m - k)

theorem couplingTermT_def (A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) :
    couplingTermT A B V W i j m =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * couplingTermM A B V W i j k (m - k) := by rfl

/-- Relative-position trace coefficient `\mathcal{T}_m` (`(D-14)`) specialized to
`A = skewCoupling U` and `B = skewCoupling W`. -/
noncomputable def relTermT (U W : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) : ℝ :=
  couplingTermT (skewCoupling U) (skewCoupling W) U W i j m

theorem relTermT_def (U W : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) :
    relTermT U W i j m = couplingTermT (skewCoupling U) (skewCoupling W) U W i j m := by rfl

/-- Simultaneous swap symmetry `(i, k) ↔ (j, l)` of `couplingTermM`. -/
theorem couplingTermM_symm (A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (k l : ℕ) :
    couplingTermM A B V W i j k l = couplingTermM A B V W j i l k := by
  rw [couplingTermM_def, couplingTermM_def, add_comm]

/-- For skew-Hermitian generators `A, B`, the complex trace sum defining `couplingTermM` has
zero imaginary part. -/
theorem couplingTermM_complex_im_eq_zero {A B : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ r, (A r)ᴴ = -A r) (hB : ∀ r, (B r)ᴴ = -B r)
    (V W : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) (k l : ℕ) :
    ((binomMatrixDiff (B i) (A i) k * (V i * (V j)ᴴ) *
        binomMatrixDiff (A j) (B j) l * (W j * (W i)ᴴ)).trace +
      (binomMatrixDiff (B j) (A j) l * (V j * (V i)ᴴ) *
        binomMatrixDiff (A i) (B i) k * (W i * (W j)ᴴ)).trace).im = 0 := by
  set z₁ : ℂ := (binomMatrixDiff (B i) (A i) k * (V i * (V j)ᴴ) *
      binomMatrixDiff (A j) (B j) l * (W j * (W i)ᴴ)).trace
  set z₂ : ℂ := (binomMatrixDiff (B j) (A j) l * (V j * (V i)ᴴ) *
      binomMatrixDiff (A i) (B i) k * (W i * (W j)ᴴ)).trace
  have hconj : star z₁ = z₂ := by
    dsimp only [z₁, z₂]
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_binomMatrixDiff_of_skewHermitian (hB i) (hA i),
      conjTranspose_binomMatrixDiff_of_skewHermitian (hA j) (hB j)]
    rw [Matrix.trace_mul_comm (W i * (W j)ᴴ)]
    simp only [Matrix.mul_assoc]
  rw [← hconj, Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]

/-- Left multiplication by a common unitary family `E` preserves pairwise relative-position
Frobenius distances. -/
theorem frobNorm_relPos_unitary_mul {E : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hE : ∀ k, E k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (V W : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) :
    frobNorm ((E i * V i) * (E j * V j)ᴴ - (E i * W i) * (E j * W j)ᴴ) =
      frobNorm (V i * (V j)ᴴ - W i * (W j)ᴴ) := by
  have hid : (E i * V i) * (E j * V j)ᴴ - (E i * W i) * (E j * W j)ᴴ =
      E i * (V i * (V j)ᴴ - W i * (W j)ᴴ) * (E j)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hid, frobNorm_mul_unitary (conjTranspose_mem_unitary (hE j)), frobNorm_unitary_mul (hE i)]

/-- Left multiplication by a common unitary family `E` preserves `relPosDist`. -/
theorem relPosDist_unitary_mul {E : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hE : ∀ k, E k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (V W : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    relPosDist (fun k ↦ E k * V k) (fun k ↦ E k * W k) = relPosDist V W := by
  rw [relPosDist_def, relPosDist_def]
  split_ifs with h
  · exact Finset.sup'_congr h rfl fun p _ ↦ frobNorm_relPos_unitary_mul hE V W p.1 p.2
  · rfl

/-- For identical Hermitian Hamiltonians `H`, the pairwise relative-position distance after
`dlmBStep H κ h` coincides with that after `homogDlmStep (κ * h)` (`main.tex` line 1240). -/
theorem frobNorm_relPos_dlmBStep_eq_homogDlmStep {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (κ h : ℝ)
    (U W : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) :
    frobNorm (dlmBStep H κ h U i * (dlmBStep H κ h U j)ᴴ -
        dlmBStep H κ h W i * (dlmBStep H κ h W j)ᴴ) =
      frobNorm (homogDlmStep (κ * h) U i * (homogDlmStep (κ * h) U j)ᴴ -
        homogDlmStep (κ * h) W i * (homogDlmStep (κ * h) W j)ᴴ) := by
  have hstep : ∀ X : Fin N → Matrix (Fin d) (Fin d) ℂ, ∀ k : Fin N,
      dlmBStep H κ h X k =
        NormedSpace.exp (-(Complex.I * (h : ℂ)) • H k) * homogDlmStep (κ * h) X k := fun X k ↦ by
    rw [dlmBStep_def, homogDlmStep_def, Matrix.mul_assoc]
  rw [hstep U i, hstep U j, hstep W i, hstep W j]
  exact frobNorm_relPos_unitary_mul (fun k ↦ exp_neg_I_smul_mem_unitaryGroup (hH k) h) _ _ i j

/-- `relPosDist` after `dlmBStep H κ h` coincides with `relPosDist` after `homogDlmStep (κ * h)`
for Hermitian Hamiltonians `H`. -/
theorem relPosDist_dlmBStep_eq_homogDlmStep {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (κ h : ℝ) (U W : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    relPosDist (dlmBStep H κ h U) (dlmBStep H κ h W) =
      relPosDist (homogDlmStep (κ * h) U) (homogDlmStep (κ * h) W) := by
  have hstep : ∀ X : Fin N → Matrix (Fin d) (Fin d) ℂ,
      dlmBStep H κ h X = fun k ↦
        NormedSpace.exp (-(Complex.I * (h : ℂ)) • H k) * homogDlmStep (κ * h) X k := fun X ↦ by
    funext k; rw [dlmBStep_def, homogDlmStep_def, Matrix.mul_assoc]
  rw [hstep U, hstep W]
  exact relPosDist_unitary_mul (fun k ↦ exp_neg_I_smul_mem_unitaryGroup (hH k) h) _ _

end RelativePositionTraceDefs

/-! ### Exponential Relative-Position Power Series `(D-12-1-3)` and `(D-17-1)` -/

section ExponentialRelativeSeries

variable {N d : ℕ}

private theorem opNorm_pow_le_pow {Z : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hZ : opNorm Z ≤ C) (k : ℕ) : opNorm (Z ^ k) ≤ C ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, opNorm_eq_norm]
    open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (opNorm_mul_le _ _).trans (mul_le_mul ih hZ (opNorm_nonneg _) (pow_nonneg hC n))

private theorem summable_norm_binomMatrixDiff_series
    (X Y : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    Summable (fun k : ℕ ↦ ‖((β ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • binomMatrixDiff X Y k‖) := by
  open scoped Matrix.Norms.Frobenius in
  · set C : ℝ := opNorm X + opNorm Y
    have hC : 0 ≤ C := add_nonneg (opNorm_nonneg X) (opNorm_nonneg Y)
    have hX : opNorm (-X) ≤ C := by rw [opNorm_neg]; linarith [opNorm_nonneg Y]
    have hY : opNorm Y ≤ C := by linarith [opNorm_nonneg X]
    set K : ℝ := frobNorm (1 : Matrix (Fin d) (Fin d) ℂ)
    have hmaj : Summable (fun k : ℕ ↦ K * ((|β| * (2 * C)) ^ k / (k.factorial : ℝ))) :=
      (NormedSpace.expSeries_div_hasSum_exp (|β| * (2 * C))).summable.mul_left K
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
    have hfact : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    rw [← frobNorm_eq_norm, frobNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_pow, hfact]
    have hbk : frobNorm (binomMatrixDiff X Y k) ≤ (2 * C) ^ k * K := by
      rw [binomMatrixDiff_def]
      have hterm : ∀ r ∈ Finset.range (k + 1),
          frobNorm ((Nat.choose k r : ℂ) • ((-X) ^ r * Y ^ (k - r))) ≤
            (Nat.choose k r : ℝ) * (C ^ k * K) := fun r hr ↦ by
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [frobNorm_smul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hop : opNorm ((-X) ^ r * Y ^ (k - r)) ≤ C ^ k := by
          calc opNorm ((-X) ^ r * Y ^ (k - r))
              ≤ opNorm ((-X) ^ r) * opNorm (Y ^ (k - r)) := opNorm_mul_le _ _
            _ ≤ C ^ r * C ^ (k - r) := mul_le_mul (opNorm_pow_le_pow hC hX r)
                (opNorm_pow_le_pow hC hY (k - r)) (opNorm_nonneg _) (pow_nonneg hC r)
            _ = C ^ k := by rw [← pow_add, Nat.add_sub_of_le hrk]
        calc frobNorm ((-X) ^ r * Y ^ (k - r))
            = frobNorm (((-X) ^ r * Y ^ (k - r)) * 1) := by rw [Matrix.mul_one]
          _ ≤ opNorm ((-X) ^ r * Y ^ (k - r)) * K := frobNorm_mul_le_opNorm_mul_frobNorm _ 1
          _ ≤ C ^ k * K := mul_le_mul_of_nonneg_right hop (frobNorm_nonneg _)
      calc frobNorm (∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℂ) • ((-X) ^ r * Y ^ (k - r)))
          ≤ ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * (C ^ k * K) :=
            (frobNorm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (2 * C) ^ k * K := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
              Nat.cast_ofNat, mul_pow, mul_assoc]
    calc |β| ^ k / (k.factorial : ℝ) * frobNorm (binomMatrixDiff X Y k)
        ≤ |β| ^ k / (k.factorial : ℝ) * ((2 * C) ^ k * K) :=
          mul_le_mul_of_nonneg_left hbk (by positivity)
      _ = K * ((|β| * (2 * C)) ^ k / (k.factorial : ℝ)) := by
          conv_rhs => rw [mul_pow]
          ring

private theorem hasSum_re_trace {f : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ}
    (hf : open scoped Matrix.Norms.Frobenius in HasSum f S) :
    HasSum (fun m ↦ (f m).trace.re) S.trace.re := by
  have htr : HasSum (fun m ↦ (f m).trace) S.trace := hf.matrix_trace
  rw [HasSum] at htr ⊢
  simp_rw [← Complex.re_sum]
  exact (Complex.continuous_re.tendsto S.trace).comp htr

private theorem hasSum_trace_binom_prod
    (X₁ Y₁ M₁ X₂ Y₂ M₂ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    HasSum (fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) *
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) *
          (binomMatrixDiff X₁ Y₁ k * M₁ * binomMatrixDiff X₂ Y₂ (m - k) * M₂).trace.re)
      ((NormedSpace.exp (-(β : ℂ) • X₁) * NormedSpace.exp ((β : ℂ) • Y₁) * M₁ *
          (NormedSpace.exp (-(β : ℂ) • X₂) * NormedSpace.exp ((β : ℂ) • Y₂)) * M₂).trace.re) := by
  open scoped Matrix.Norms.Frobenius in
  · let f : ℕ → Matrix (Fin d) (Fin d) ℂ :=
      fun k ↦ (((β ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • binomMatrixDiff X₁ Y₁ k) * M₁
    let g : ℕ → Matrix (Fin d) (Fin d) ℂ :=
      fun l ↦ (((β ^ l / (l.factorial : ℝ) : ℝ) : ℂ) • binomMatrixDiff X₂ Y₂ l) * M₂
    have hf_has : HasSum f
        ((NormedSpace.exp (-(β : ℂ) • X₁) * NormedSpace.exp ((β : ℂ) • Y₁)) * M₁) := by
      have hs := (summable_binomMatrixDiff_series X₁ Y₁ β).hasSum
      rw [← exp_neg_smul_mul_exp_smul_eq_tsum X₁ Y₁ β] at hs
      exact hs.mul_right M₁
    have hg_has : HasSum g
        ((NormedSpace.exp (-(β : ℂ) • X₂) * NormedSpace.exp ((β : ℂ) • Y₂)) * M₂) := by
      have hs := (summable_binomMatrixDiff_series X₂ Y₂ β).hasSum
      rw [← exp_neg_smul_mul_exp_smul_eq_tsum X₂ Y₂ β] at hs
      exact hs.mul_right M₂
    have hf_norm : Summable (fun k ↦ ‖f k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_mul_le _ _)
        ((summable_norm_binomMatrixDiff_series X₁ Y₁ β).mul_right ‖M₁‖)
    have hg_norm : Summable (fun l ↦ ‖g l‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ norm_mul_le _ _)
        ((summable_norm_binomMatrixDiff_series X₂ Y₂ β).mul_right ‖M₂‖)
    have hprod := hf_has.tsum_eq ▸ hg_has.tsum_eq ▸
      hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    have htr := hasSum_re_trace hprod
    simp only [Matrix.mul_assoc] at htr ⊢
    refine htr.congr_fun fun m ↦ ?_
    rw [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [f, g]
    rw [← mul_assoc (β ^ m / (m.factorial : ℝ))]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Matrix.trace_smul,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc]
    congr 1
    have hchoose : (Nat.choose m k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hpow : β ^ k * β ^ (m - k) = β ^ m := by rw [← pow_add, Nat.add_sub_of_le hkm]
    have hck : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmkf : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hchoose, ← hpow]; field_simp

private theorem frobNorm_unitary_relPos_sq {V W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    frobNorm (V i * (V j)ᴴ - W i * (W j)ᴴ) ^ 2 =
      2 * (1 : Matrix (Fin d) (Fin d) ℂ).trace.re -
        (((V i * (V j)ᴴ) * (W j * (W i)ᴴ)).trace +
          ((V j * (V i)ᴴ) * (W i * (W j)ᴴ)).trace).re := by
  have hVj : (V j)ᴴ * V j = 1 := (hV j).1
  have hVi : V i * (V i)ᴴ = 1 := (hV i).2
  have hPV : (V i * (V j)ᴴ) * (V i * (V j)ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V j)ᴴ (V j), hVj, Matrix.one_mul, hVi]
  have hWj : (W j)ᴴ * W j = 1 := (hW j).1
  have hWi : W i * (W i)ᴴ = 1 := (hW i).2
  have hPW : (W i * (W j)ᴴ) * (W i * (W j)ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (W j)ᴴ (W j), hWj, Matrix.one_mul, hWi]
  rw [frobNorm_sq_eq_re_trace_mul_conjTranspose, Matrix.conjTranspose_sub, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, hPV, hPW]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_sub,
    Complex.sub_re, Complex.add_re]
  rw [Matrix.trace_mul_comm (W i * (W j)ᴴ) (V j * (V i)ᴴ)]
  ring

private theorem hasSum_couplingTermT_series_aux {A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ k, (A k)ᴴ = -A k) (hB : ∀ k, (B k)ᴴ = -B k)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (β : ℝ) (i j : Fin N) :
    let V' : Fin N → Matrix (Fin d) (Fin d) ℂ := fun k ↦ NormedSpace.exp ((β : ℂ) • A k) * V k
    let W' : Fin N → Matrix (Fin d) (Fin d) ℂ := fun k ↦ NormedSpace.exp ((β : ℂ) • B k) * W k
    HasSum (fun m : ℕ ↦
        (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * couplingTermT A B V W i j (m + 1))
      (frobNorm (V i * (V j)ᴴ - W i * (W j)ᴴ) ^ 2 -
        frobNorm (V' i * (V' j)ᴴ - W' i * (W' j)ᴴ) ^ 2) := by
  intro V' W'
  have hV' : ∀ k, V' k ∈ Matrix.unitaryGroup (Fin d) ℂ := fun k ↦ by
    refine Submonoid.mul_mem _ (exp_mem_unitaryGroup_of_skewHermitian ?_) (hV k)
    rw [Matrix.conjTranspose_smul, hA k, Complex.star_def, Complex.conj_ofReal, smul_neg]
  have hW' : ∀ k, W' k ∈ Matrix.unitaryGroup (Fin d) ℂ := fun k ↦ by
    refine Submonoid.mul_mem _ (exp_mem_unitaryGroup_of_skewHermitian ?_) (hW k)
    rw [Matrix.conjTranspose_smul, hB k, Complex.star_def, Complex.conj_ofReal, smul_neg]
  have hs₁ := hasSum_trace_binom_prod (B i) (A i) (V i * (V j)ᴴ) (A j) (B j) (W j * (W i)ᴴ) β
  have hs₂ := hasSum_trace_binom_prod (B j) (A j) (V j * (V i)ᴴ) (A i) (B i) (W i * (W j)ᴴ) β
  have hs_sum : HasSum (fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) * couplingTermT A B V W i j m)
      (((V' i * (V' j)ᴴ) * (W' j * (W' i)ᴴ)).trace.re +
        ((V' j * (V' i)ᴴ) * (W' i * (W' j)ᴴ)).trace.re) := by
    have hexp_trace : ∀ a b : Fin N,
        (NormedSpace.exp (-(β : ℂ) • B a) * NormedSpace.exp ((β : ℂ) • A a) * (V a * (V b)ᴴ) *
          (NormedSpace.exp (-(β : ℂ) • A b) * NormedSpace.exp ((β : ℂ) • B b)) *
            (W b * (W a)ᴴ)).trace =
          ((V' a * (V' b)ᴴ) * (W' b * (W' a)ᴴ)).trace := fun a b ↦ by
      have hcA : (NormedSpace.exp ((β : ℂ) • A b))ᴴ = NormedSpace.exp (-(β : ℂ) • A b) := by
        rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA b, Complex.star_def,
          Complex.conj_ofReal, smul_neg, neg_smul]
      have hcB : (NormedSpace.exp ((β : ℂ) • B a))ᴴ = NormedSpace.exp (-(β : ℂ) • B a) := by
        rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hB a, Complex.star_def,
          Complex.conj_ofReal, smul_neg, neg_smul]
      dsimp only [V', W']
      simp only [Matrix.conjTranspose_mul, hcA, hcB, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (NormedSpace.exp (-(β : ℂ) • B a))]
      simp only [Matrix.mul_assoc]
    rw [← hexp_trace i j, ← hexp_trace j i]
    refine (hs₁.add hs₂).congr_fun fun m ↦ ?_
    rw [← Finset.sum_range_reflect (fun k ↦ (Nat.choose m k : ℝ) *
      (binomMatrixDiff (B j) (A j) k * (V j * (V i)ᴴ) *
        binomMatrixDiff (A i) (B i) (m - k) * (W i * (W j)ᴴ)).trace.re) (m + 1)]
    rw [← mul_add, ← Finset.sum_add_distrib, couplingTermT_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hkm, Nat.choose_symm hkm,
      ← mul_add, couplingTermM_def, Complex.add_re]
  rw [← hasSum_nat_add_iff' 1] at hs_sum
  have h0 : ∑ m ∈ Finset.range 1, (β ^ m / (m.factorial : ℝ)) * couplingTermT A B V W i j m =
      (((V i * (V j)ᴴ) * (W j * (W i)ᴴ)).trace +
        ((V j * (V i)ᴴ) * (W i * (W j)ᴴ)).trace).re := by
    simp [couplingTermT_def, couplingTermM_def]
  have hdiff : (((V' i * (V' j)ᴴ) * (W' j * (W' i)ᴴ)).trace.re +
        ((V' j * (V' i)ᴴ) * (W' i * (W' j)ᴴ)).trace.re) -
      ∑ m ∈ Finset.range 1, (β ^ m / (m.factorial : ℝ)) * couplingTermT A B V W i j m =
      frobNorm (V i * (V j)ᴴ - W i * (W j)ᴴ) ^ 2 -
        frobNorm (V' i * (V' j)ᴴ - W' i * (W' j)ᴴ) ^ 2 := by
    rw [h0, frobNorm_unitary_relPos_sq hV hW i j, frobNorm_unitary_relPos_sq hV' hW' i j]
    simp only [Complex.add_re]
    ring
  rwa [← hdiff]

/-- Summability of the relative-position power series `(D-12-1-3)` / `(D-17-1)` for general
skew-Hermitian generators `A, B` and unitary ensembles `V, W`. -/
theorem summable_couplingTermT_series {A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ k, (A k)ᴴ = -A k) (hB : ∀ k, (B k)ᴴ = -B k)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (β : ℝ) (i j : Fin N) :
    Summable (fun m : ℕ ↦
      (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * couplingTermT A B V W i j (m + 1)) :=
  (hasSum_couplingTermT_series_aux hA hB hV hW β i j).summable

/-- Exact relative-position power-series expansion `(D-12-1-3)` / `(D-17-1)` for skew-Hermitian
exponential updates `V' k = e^{\beta A_k} V_k` and `W' k = e^{\beta B_k} W_k`. -/
theorem frobNorm_relPos_exp_skew_sq {A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ k, (A k)ᴴ = -A k) (hB : ∀ k, (B k)ᴴ = -B k)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (β : ℝ) (i j : Fin N) :
    frobNorm ((NormedSpace.exp ((β : ℂ) • A i) * V i) *
          (NormedSpace.exp ((β : ℂ) • A j) * V j)ᴴ -
        (NormedSpace.exp ((β : ℂ) • B i) * W i) *
          (NormedSpace.exp ((β : ℂ) • B j) * W j)ᴴ) ^ 2 =
      frobNorm (V i * (V j)ᴴ - W i * (W j)ᴴ) ^ 2 -
        ∑' m : ℕ, (β ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          couplingTermT A B V W i j (m + 1) := by
  linarith [(hasSum_couplingTermT_series_aux hA hB hV hW β i j).tsum_eq]

/-- Summability of the relative-position power series `\sum_{m=1}^\infty \frac{\beta^m}{m!}
\mathcal{T}_m` in `(D-12-1-3)` for unitary ensembles `U, W`. -/
theorem summable_relTermT_series {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (β : ℝ) (i j : Fin N) :
    Summable (fun m : ℕ ↦ (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * relTermT U W i j (m + 1)) :=
  summable_couplingTermT_series (conjTranspose_skewCoupling U) (conjTranspose_skewCoupling W)
    hU hW β i j

/-- Relative-position series `(D-12-1-3)` for `homogDlmStep β`. -/
theorem frobNorm_relPos_homogDlmStep_sq {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (β : ℝ) (i j : Fin N) :
    frobNorm (homogDlmStep β U i * (homogDlmStep β U j)ᴴ -
        homogDlmStep β W i * (homogDlmStep β W j)ᴴ) ^ 2 =
      frobNorm (U i * (U j)ᴴ - W i * (W j)ᴴ) ^ 2 -
        ∑' m : ℕ, (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * relTermT U W i j (m + 1) := by
  simp only [homogDlmStep_def, relTermT_def]
  exact frobNorm_relPos_exp_skew_sq (conjTranspose_skewCoupling U) (conjTranspose_skewCoupling W)
    hU hW β i j

/-- Relative-position series `(D-12-1-3)` for `dlmBStep H κ h` with Hermitian Hamiltonians `H`. -/
theorem frobNorm_relPos_dlmBStep_sq {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (κ h : ℝ) (i j : Fin N) :
    frobNorm (dlmBStep H κ h U i * (dlmBStep H κ h U j)ᴴ -
        dlmBStep H κ h W i * (dlmBStep H κ h W j)ᴴ) ^ 2 =
      frobNorm (U i * (U j)ᴴ - W i * (W j)ᴴ) ^ 2 -
        ∑' m : ℕ, ((κ * h) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          relTermT U W i j (m + 1) := by
  rw [frobNorm_relPos_dlmBStep_eq_homogDlmStep hH κ h U W i j]
  exact frobNorm_relPos_homogDlmStep_sq hU hW (κ * h) i j

end ExponentialRelativeSeries

/-! ### First-Order Estimate `(D-13-1)` and Coupling Perturbation Bound `(D-17-3)` -/

section FirstOrderEstimate

variable {N d : ℕ}

/-- Degree-`1` trace formula for `couplingTermT A B V W i j 1` (`(D-13-1)` and
`main.tex:1584–1586`). -/
theorem couplingTermT_one_eq (A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) :
    couplingTermT A B V W i j 1 =
      (((A i - B i) *
          (V i * (V j)ᴴ * (W j * (W i)ᴴ) - W i * (W j)ᴴ * (V j * (V i)ᴴ))).trace +
        ((A j - B j) *
          (V j * (V i)ᴴ * (W i * (W j)ᴴ) - W j * (W i)ᴴ * (V i * (V j)ᴴ))).trace).re := by
  rw [couplingTermT_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.sub_self, couplingTermM_def, binomMatrixDiff_zero, binomMatrixDiff_one,
    Matrix.mul_one, ← Complex.add_re]
  congr 1
  have hcyc : ∀ D P Q : Matrix (Fin d) (Fin d) ℂ,
      (P * (B j - A j) * Q).trace = -((A j - B j) * (Q * P)).trace ∧
        (P * (B i - A i) * Q).trace = -((A i - B i) * (Q * P)).trace := fun D P Q ↦ by
    constructor
    · rw [Matrix.trace_mul_comm (P * (B j - A j)) Q, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (Q * P) (B j - A j), show B j - A j = -(A j - B j) by abel,
        Matrix.neg_mul, Matrix.trace_neg]
    · rw [Matrix.trace_mul_comm (P * (B i - A i)) Q, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (Q * P) (B i - A i), show B i - A i = -(A i - B i) by abel,
        Matrix.neg_mul, Matrix.trace_neg]
  rw [(hcyc 0 (V i * (V j)ᴴ) (W j * (W i)ᴴ)).1, (hcyc 0 (V j * (V i)ᴴ) (W i * (W j)ᴴ)).2]
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  ring

/-- Degree-`1` trace formula `(D-13-1)_1` for `relTermT U W i j 1`. -/
theorem relTermT_one_eq (U W : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) :
    relTermT U W i j 1 =
      (((skewCoupling U i - skewCoupling W i) *
          (U i * (U j)ᴴ * (W j * (W i)ᴴ) - W i * (W j)ᴴ * (U j * (U i)ᴴ))).trace +
        ((skewCoupling U j - skewCoupling W j) *
          (U j * (U i)ᴴ * (W i * (W j)ᴴ) - W j * (W i)ᴴ * (U i * (U j)ᴴ))).trace).re :=
  couplingTermT_one_eq (skewCoupling U) (skewCoupling W) U W i j

private theorem re_trace_skew_mul_sub_conjTranspose {S M : Matrix (Fin d) (Fin d) ℂ}
    (hS : Sᴴ = -S) : (S * (M - Mᴴ)).trace.re = 2 * (S * M).trace.re := by
  have hconj : (S * Mᴴ).trace.re = -(S * M).trace.re := by
    have hst : star (S * Mᴴ).trace = -(S * M).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hS, Matrix.mul_neg, Matrix.trace_neg,
        Matrix.trace_mul_comm M S]
    have hre := congrArg Complex.re hst
    simpa only [Complex.star_def, Complex.conj_re, Complex.neg_re] using hre
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hconj]
  ring

/-- Symmetric first-order relative-position lower bound refining `(D-13-1)`:
`2 ‖U_i U_jᴴ - W_i W_jᴴ‖_F^2 - (2 \mathcal{D}(U) + 2 \mathcal{D}(W)) d(U, W)^2 ≤ \mathcal{T}_1`. -/
theorem relTermT_one_ge_two_two {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    2 * frobNorm (U i * (U j)ᴴ - W i * (W j)ᴴ) ^ 2 -
        (2 * ensembleDiam U + 2 * ensembleDiam W) * relPosDist U W ^ 2 ≤
      relTermT U W i j 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  let P : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ := fun a b ↦ U a * (U b)ᴴ
  let Q : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ := fun a b ↦ W a * (W b)ᴴ
  let X : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ := fun a b ↦ P a b - Q a b
  have hP_conj : ∀ a b, (P a b)ᴴ = P b a := fun a b ↦ by
    simp [P, Matrix.conjTranspose_mul]
  have hQ_conj : ∀ a b, (Q a b)ᴴ = Q b a := fun a b ↦ by
    simp [Q, Matrix.conjTranspose_mul]
  have hX_conj : ∀ a b, (X a b)ᴴ = X b a := fun a b ↦ by
    simp only [X, Matrix.conjTranspose_sub, hP_conj, hQ_conj]
  have hP_mul : ∀ a b c, P a b * P b c = P a c := fun a b c ↦ by
    have hUb : (U b)ᴴ * U b = 1 := (hU b).1
    dsimp only [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U b)ᴴ (U b), hUb, Matrix.one_mul]
  have hQ_mul : ∀ a b c, Q a b * Q b c = Q a c := fun a b c ↦ by
    have hWb : (W b)ᴴ * W b = 1 := (hW b).1
    dsimp only [Q]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W b)ᴴ (W b), hWb, Matrix.one_mul]
  have hP_self : ∀ a, P a a = 1 := fun a ↦ (hU a).2
  have hQ_self : ∀ a, Q a a = 1 := fun a ↦ (hW a).2
  have hX_le : ∀ a b, frobNorm (X a b) ≤ relPosDist U W :=
    fun a b ↦ frobNorm_relPos_le_relPosDist U W a b
  have hsum_eq : relTermT U W i j 1 =
      (N : ℝ)⁻¹ * ∑ k : Fin N, (((X k i - X i k) * X i j * Q j i).trace.re +
        ((X k j - X j k) * X j i * Q i j).trace.re) := by
    have hskew_diff : ∀ a, skewCoupling U a - skewCoupling W a =
        ((2 * (N : ℂ))⁻¹) • ∑ k : Fin N, (X k a - X a k) := fun a ↦ by
      rw [skewCoupling_eq_sum, skewCoupling_eq_sum, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [X, P, Q]; abel
    have hcomm_id : ∀ a b, P a b * Q b a - Q a b * P b a =
        X a b * Q b a - (X a b * Q b a)ᴴ := fun a b ↦ by
      rw [Matrix.conjTranspose_mul, hQ_conj, hX_conj]
      dsimp only [X]; rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [relTermT_one_eq]
    change (((skewCoupling U i - skewCoupling W i) * (P i j * Q j i - Q i j * P j i)).trace +
      ((skewCoupling U j - skewCoupling W j) * (P j i * Q i j - Q j i * P i j)).trace).re = _
    rw [hskew_diff i, hskew_diff j, hcomm_id i j, hcomm_id j i]
    simp only [Algebra.smul_mul_assoc, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      ← smul_add, ← Finset.sum_add_distrib]
    have hsc : ((2 * (N : ℂ))⁻¹ : ℂ) = (((2 * (N : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hsc, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_sum]
    have hterm : ∀ k : Fin N,
        (((X k i - X i k) * (X i j * Q j i - (X i j * Q j i)ᴴ)).trace +
          ((X k j - X j k) * (X j i * Q i j - (X j i * Q i j)ᴴ)).trace).re =
        2 * (((X k i - X i k) * X i j * Q j i).trace.re +
          ((X k j - X j k) * X j i * Q i j).trace.re) := fun k ↦ by
      have hSi : (X k i - X i k)ᴴ = -(X k i - X i k) := by
        rw [Matrix.conjTranspose_sub, hX_conj, hX_conj, neg_sub]
      have hSj : (X k j - X j k)ᴴ = -(X k j - X j k) := by
        rw [Matrix.conjTranspose_sub, hX_conj, hX_conj, neg_sub]
      rw [Complex.add_re, re_trace_skew_mul_sub_conjTranspose hSi,
        re_trace_skew_mul_sub_conjTranspose hSj, Matrix.mul_assoc, Matrix.mul_assoc]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hsum_eq]
  have hk_bound : ∀ k : Fin N,
      2 * frobNorm (X i j) ^ 2 -
          (2 * ensembleDiam U + 2 * ensembleDiam W) * relPosDist U W ^ 2 ≤
        ((X k i - X i k) * X i j * Q j i).trace.re +
          ((X k j - X j k) * X j i * Q i j).trace.re := fun k ↦ by
    -- Positive part: `X k i * X i j * Q j i + X k j * X j i * Q i j`
    have hpos_main : (X k i * X i j * Q j k).trace.re + (X k j * X j i * Q i k).trace.re =
        frobNorm (X i j) ^ 2 - (X j k * X k i * X i j).trace.re := by
      have ht1 : (X k i * X i j * Q j k).trace = (Q j k * X k i * X i j).trace := by
        rw [Matrix.trace_mul_comm (X k i * X i j) (Q j k), ← Matrix.mul_assoc (Q j k)]
      have ht2 : (X k j * X j i * Q i k).trace.re = (X j k * Q k i * X i j).trace.re := by
        have hst : star (X k j * X j i * Q i k).trace = (X j k * Q k i * X i j).trace := by
          rw [← Matrix.trace_conjTranspose]
          simp only [Matrix.conjTranspose_mul, hQ_conj, hX_conj]
          rw [← Matrix.mul_assoc (Q k i) (X i j) (X j k),
            Matrix.trace_mul_comm (Q k i * X i j) (X j k), ← Matrix.mul_assoc (X j k)]
        simpa only [Complex.star_def, Complex.conj_re] using congrArg Complex.re hst
      have halg : Q j k * X k i + X j k * Q k i = X j i - X j k * X k i := by
        have hsum3 : Q j k * X k i + X j k * (Q k i + X k i) = X j i := by
          have hQX : Q k i + X k i = P k i := add_sub_cancel _ _
          rw [hQX]; dsimp only [X]
          rw [Matrix.mul_sub, Matrix.sub_mul, hQ_mul j k i, hP_mul j k i]; abel
        rw [Matrix.mul_add] at hsum3
        exact eq_sub_of_add_eq (by rw [← hsum3]; abel)
      rw [ht1, ht2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, halg,
        Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, ← hX_conj i j,
        frobNorm_sq_eq_re_trace_conjTranspose_mul]
    have hQ_diff : ∀ a b, frobNorm (Q a b - Q a k) ≤ ensembleDiam W := fun a b ↦ by
      have hid : Q a b - Q a k = W a * (W b - W k)ᴴ := by
        dsimp only [Q]; rw [Matrix.conjTranspose_sub, Matrix.mul_sub]
      rw [hid, frobNorm_unitary_mul (hW a), frobNorm_conjTranspose]
      exact frobNorm_sub_le_ensembleDiam W b k
    have herr_Q1 : -((ensembleDiam W) * relPosDist U W ^ 2) ≤
        (X k i * X i j * (Q j i - Q j k)).trace.re := by
      have habs : |(X k i * X i j * (Q j i - Q j k)).trace.re| ≤
          ensembleDiam W * relPosDist U W ^ 2 := by
        calc |(X k i * X i j * (Q j i - Q j k)).trace.re|
            ≤ ‖(X k i * X i j * (Q j i - Q j k)).trace‖ := Complex.abs_re_le_norm _
          _ ≤ frobNorm (X k i * X i j) * frobNorm (Q j i - Q j k) :=
              norm_trace_mul_le_frobNorm _ _
          _ ≤ (frobNorm (X k i) * frobNorm (X i j)) * frobNorm (Q j i - Q j k) :=
              mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
          _ ≤ (relPosDist U W * relPosDist U W) * ensembleDiam W :=
              mul_le_mul (mul_le_mul (hX_le k i) (hX_le i j) (frobNorm_nonneg _)
                (relPosDist_nonneg U W)) (hQ_diff j i) (frobNorm_nonneg _)
                (mul_nonneg (relPosDist_nonneg U W) (relPosDist_nonneg U W))
          _ = ensembleDiam W * relPosDist U W ^ 2 := by ring
      linarith [(abs_le.mp habs).1]
    have herr_Q2 : -((ensembleDiam W) * relPosDist U W ^ 2) ≤
        (X k j * X j i * (Q i j - Q i k)).trace.re := by
      have habs : |(X k j * X j i * (Q i j - Q i k)).trace.re| ≤
          ensembleDiam W * relPosDist U W ^ 2 := by
        calc |(X k j * X j i * (Q i j - Q i k)).trace.re|
            ≤ ‖(X k j * X j i * (Q i j - Q i k)).trace‖ := Complex.abs_re_le_norm _
          _ ≤ frobNorm (X k j * X j i) * frobNorm (Q i j - Q i k) :=
              norm_trace_mul_le_frobNorm _ _
          _ ≤ (frobNorm (X k j) * frobNorm (X j i)) * frobNorm (Q i j - Q i k) :=
              mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
          _ ≤ (relPosDist U W * relPosDist U W) * ensembleDiam W :=
              mul_le_mul (mul_le_mul (hX_le k j) (hX_le j i) (frobNorm_nonneg _)
                (relPosDist_nonneg U W)) (hQ_diff i j) (frobNorm_nonneg _)
                (mul_nonneg (relPosDist_nonneg U W) (relPosDist_nonneg U W))
          _ = ensembleDiam W * relPosDist U W ^ 2 := by ring
      linarith [(abs_le.mp habs).1]
    -- Negative part: `-X i k * X i j * Q j i - X j k * X j i * Q i j`
    have hXQ_swap : ∀ a b, X a b * Q b a = -(P a b * X b a) := fun a b ↦ by
      have hzero : X a b * Q b a + P a b * X b a = 0 := by
        dsimp only [X]
        rw [Matrix.sub_mul, Matrix.mul_sub, hQ_mul a b a, hP_mul a b a, hQ_self a, hP_self a]
        abel
      exact eq_neg_of_add_eq_zero_left hzero
    have hneg_main : (X i k * P k j * X j i).trace.re + (X j k * P k i * X i j).trace.re =
        frobNorm (X i j) ^ 2 + (X i k * X k j * X j i).trace.re := by
      have ht2 : (X j k * P k i * X i j).trace.re = (P i k * X k j * X j i).trace.re := by
        have hst : star (X j k * P k i * X i j).trace = (P i k * X k j * X j i).trace := by
          rw [← Matrix.trace_conjTranspose]
          simp only [Matrix.conjTranspose_mul, hP_conj, hX_conj]
          rw [← Matrix.trace_mul_comm (P i k * X k j) (X j i)]
        simpa only [Complex.star_def, Complex.conj_re] using congrArg Complex.re hst
      have halg : X i k * P k j + P i k * X k j = X i j + X i k * X k j := by
        have hdiff3 : X i k * (P k j - X k j) + P i k * X k j = X i j := by
          have hPX : P k j - X k j = Q k j := sub_sub_cancel _ _
          rw [hPX]; dsimp only [X]
          rw [Matrix.sub_mul, Matrix.mul_sub, hQ_mul i k j, hP_mul i k j]; abel
        rw [Matrix.mul_sub] at hdiff3
        exact eq_add_of_sub_eq (by rw [← hdiff3]; abel)
      rw [ht2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, halg,
        Matrix.add_mul, Matrix.trace_add, Complex.add_re, ← hX_conj i j,
        frobNorm_sq_eq_re_trace_mul_conjTranspose]
    have hP_diff : ∀ a b, frobNorm (P a b - P k b) ≤ ensembleDiam U := fun a b ↦ by
      have hid : P a b - P k b = (U a - U k) * (U b)ᴴ := by
        dsimp only [P]; rw [Matrix.sub_mul]
      rw [hid, frobNorm_mul_unitary (conjTranspose_mem_unitary (hU b))]
      exact frobNorm_sub_le_ensembleDiam U a k
    have herr_P1 : -((ensembleDiam U) * relPosDist U W ^ 2) ≤
        (X i k * (P i j - P k j) * X j i).trace.re := by
      have habs : |(X i k * (P i j - P k j) * X j i).trace.re| ≤
          ensembleDiam U * relPosDist U W ^ 2 := by
        calc |(X i k * (P i j - P k j) * X j i).trace.re|
            ≤ ‖(X i k * (P i j - P k j) * X j i).trace‖ := Complex.abs_re_le_norm _
          _ ≤ frobNorm (X i k * (P i j - P k j)) * frobNorm (X j i) :=
              norm_trace_mul_le_frobNorm _ _
          _ ≤ (frobNorm (X i k) * frobNorm (P i j - P k j)) * frobNorm (X j i) :=
              mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
          _ ≤ (relPosDist U W * ensembleDiam U) * relPosDist U W :=
              mul_le_mul (mul_le_mul (hX_le i k) (hP_diff i j) (frobNorm_nonneg _)
                (relPosDist_nonneg U W)) (hX_le j i) (frobNorm_nonneg _)
                (mul_nonneg (relPosDist_nonneg U W) (ensembleDiam_nonneg U))
          _ = ensembleDiam U * relPosDist U W ^ 2 := by ring
      linarith [(abs_le.mp habs).1]
    have herr_P2 : -((ensembleDiam U) * relPosDist U W ^ 2) ≤
        (X j k * (P j i - P k i) * X i j).trace.re := by
      have habs : |(X j k * (P j i - P k i) * X i j).trace.re| ≤
          ensembleDiam U * relPosDist U W ^ 2 := by
        calc |(X j k * (P j i - P k i) * X i j).trace.re|
            ≤ ‖(X j k * (P j i - P k i) * X i j).trace‖ := Complex.abs_re_le_norm _
          _ ≤ frobNorm (X j k * (P j i - P k i)) * frobNorm (X i j) :=
              norm_trace_mul_le_frobNorm _ _
          _ ≤ (frobNorm (X j k) * frobNorm (P j i - P k i)) * frobNorm (X i j) :=
              mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
          _ ≤ (relPosDist U W * ensembleDiam U) * relPosDist U W :=
              mul_le_mul (mul_le_mul (hX_le j k) (hP_diff j i) (frobNorm_nonneg _)
                (relPosDist_nonneg U W)) (hX_le i j) (frobNorm_nonneg _)
                (mul_nonneg (relPosDist_nonneg U W) (ensembleDiam_nonneg U))
          _ = ensembleDiam U * relPosDist U W ^ 2 := by ring
      linarith [(abs_le.mp habs).1]
    -- Cubic cancellation: `(X i k * X k j * X j i).trace.re = (X j k * X k i * X i j).trace.re`
    have hcubic : (X i k * X k j * X j i).trace.re = (X j k * X k i * X i j).trace.re := by
      have hst : star (X i k * X k j * X j i).trace = (X j k * X k i * X i j).trace := by
        rw [← Matrix.trace_conjTranspose]
        simp only [Matrix.conjTranspose_mul, hX_conj]
        rw [Matrix.trace_mul_comm (X i j) (X j k * X k i)]
      simpa only [Complex.star_def, Complex.conj_re] using congrArg Complex.re hst
    -- Combine positive and negative decompositions
    have hsplit1 : ((X k i - X i k) * X i j * Q j i).trace.re =
        (X k i * X i j * Q j k).trace.re + (X k i * X i j * (Q j i - Q j k)).trace.re +
          (X i k * P k j * X j i).trace.re + (X i k * (P i j - P k j) * X j i).trace.re := by
      have hneg1 : -(X i k * X i j * Q j i) = X i k * P i j * X j i := by
        rw [Matrix.mul_assoc (X i k) (X i j) (Q j i), hXQ_swap i j, Matrix.mul_neg, neg_neg,
          ← Matrix.mul_assoc (X i k)]
      have hQsplit : Q j i = Q j k + (Q j i - Q j k) := by abel
      have hPsplit : P i j = P k j + (P i j - P k j) := by abel
      rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_add_neg, hneg1]
      conv_lhs => rw [hQsplit, hPsplit]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      ring
    have hsplit2 : ((X k j - X j k) * X j i * Q i j).trace.re =
        (X k j * X j i * Q i k).trace.re + (X k j * X j i * (Q i j - Q i k)).trace.re +
          (X j k * P k i * X i j).trace.re + (X j k * (P j i - P k i) * X i j).trace.re := by
      have hneg2 : -(X j k * X j i * Q i j) = X j k * P j i * X i j := by
        rw [Matrix.mul_assoc (X j k) (X j i) (Q i j), hXQ_swap j i, Matrix.mul_neg, neg_neg,
          ← Matrix.mul_assoc (X j k)]
      have hQsplit : Q i j = Q i k + (Q i j - Q i k) := by abel
      have hPsplit : P j i = P k i + (P j i - P k i) := by abel
      rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_add_neg, hneg2]
      conv_lhs => rw [hQsplit, hPsplit]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      ring
    linarith [hsplit1, hsplit2, hpos_main, hneg_main, hcubic, herr_Q1, herr_Q2, herr_P1, herr_P2]
  calc 2 * frobNorm (X i j) ^ 2 - (2 * ensembleDiam U + 2 * ensembleDiam W) * relPosDist U W ^ 2
      = (N : ℝ)⁻¹ * ∑ _k : Fin N,
          (2 * frobNorm (X i j) ^ 2 -
            (2 * ensembleDiam U + 2 * ensembleDiam W) * relPosDist U W ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
    _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, (((X k i - X i k) * X i j * Q j i).trace.re +
          ((X k j - X j k) * X j i * Q i j).trace.re) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_bound k) (by positivity)

/-- Paper first-order estimate `(D-13-1)` (`main.tex:1287`):
`2 ‖U_i U_jᴴ - W_i W_jᴴ‖_F^2 - (4 \mathcal{D}(U) + 2 \mathcal{D}(W)) d(U, W)^2 ≤ \mathcal{T}_1`. -/
theorem relTermT_one_ge {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    2 * frobNorm (U i * (U j)ᴴ - W i * (W j)ᴴ) ^ 2 -
        (4 * ensembleDiam U + 2 * ensembleDiam W) * relPosDist U W ^ 2 ≤
      relTermT U W i j 1 := by
  have hbase := relTermT_one_ge_two_two hU hW i j
  have hnonneg : 0 ≤ 2 * ensembleDiam U * relPosDist U W ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two (ensembleDiam_nonneg U)) (sq_nonneg _)
  linarith

/-- Degree-`1` coupling perturbation bound `(D-17-3)` (`main.tex:1611-1615`) comparing two pairs
of generator ensembles `(A₁, B₁)` and `(A₂, B₂)` on unitary ensembles `V, W`. -/
theorem abs_couplingTermT_one_sub_le {A₁ B₁ A₂ B₂ V W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) {δ : ℝ}
    (hδ : ∀ k, frobNorm ((A₁ k - B₁ k) - (A₂ k - B₂ k)) ≤ δ) (i j : Fin N) :
    |couplingTermT A₁ B₁ V W i j 1 - couplingTermT A₂ B₂ V W i j 1| ≤
      4 * δ * relPosDist V W := by
  have hcomm_bound : ∀ a b : Fin N,
      frobNorm (V a * (V b)ᴴ * (W b * (W a)ᴴ) - W a * (W b)ᴴ * (V b * (V a)ᴴ)) ≤
        2 * relPosDist V W := fun a b ↦ by
    have hopV : opNorm (V a * (V b)ᴴ) ≤ 1 := opNorm_unitary_le_one
      (Submonoid.mul_mem _ (hV a) (conjTranspose_mem_unitary (hV b)))
    have hopW' : opNorm (W a * (W b)ᴴ) ≤ 1 := opNorm_unitary_le_one
      (Submonoid.mul_mem _ (hW a) (conjTranspose_mem_unitary (hW b)))
    have hopW : opNorm (W b * (W a)ᴴ) ≤ 1 := opNorm_unitary_le_one
      (Submonoid.mul_mem _ (hW b) (conjTranspose_mem_unitary (hW a)))
    have hopV' : opNorm (V b * (V a)ᴴ) ≤ 1 := opNorm_unitary_le_one
      (Submonoid.mul_mem _ (hV b) (conjTranspose_mem_unitary (hV a)))
    have hsubW := frobNorm_mul_sub_mul_le
      (A₁ := V a * (V b)ᴴ) (B₂ := V b * (V a)ᴴ) hopW hopW'
    have hsubV := frobNorm_mul_sub_mul_le
      (A₁ := W a * (W b)ᴴ) (B₂ := W b * (W a)ᴴ) hopV' hopV
    have hrev1 : frobNorm (W b * (W a)ᴴ - V b * (V a)ᴴ) =
        frobNorm (V b * (V a)ᴴ - W b * (W a)ᴴ) := frobNorm_sub_rev _ _
    have hrev2 : frobNorm (W a * (W b)ᴴ - V a * (V b)ᴴ) =
        frobNorm (V a * (V b)ᴴ - W a * (W b)ᴴ) := frobNorm_sub_rev _ _
    have hrev0 : frobNorm (W a * (W b)ᴴ * (V b * (V a)ᴴ) - V a * (V b)ᴴ * (W b * (W a)ᴴ)) =
        frobNorm (V a * (V b)ᴴ * (W b * (W a)ᴴ) - W a * (W b)ᴴ * (V b * (V a)ᴴ)) :=
      frobNorm_sub_rev _ _
    linarith [hsubW, hsubV, hrev1, hrev2, hrev0, frobNorm_relPos_le_relPosDist V W a b,
      frobNorm_relPos_le_relPosDist V W b a]
  have hδ₀ : 0 ≤ δ := (frobNorm_nonneg _).trans (hδ i)
  rw [couplingTermT_one_eq, couplingTermT_one_eq, ← Complex.sub_re]
  have hrew :
      (((A₁ i - B₁ i) * (V i * (V j)ᴴ * (W j * (W i)ᴴ) - W i * (W j)ᴴ * (V j * (V i)ᴴ))).trace +
        ((A₁ j - B₁ j) * (V j * (V i)ᴴ * (W i * (W j)ᴴ) - W j * (W i)ᴴ * (V i * (V j)ᴴ))).trace) -
      (((A₂ i - B₂ i) * (V i * (V j)ᴴ * (W j * (W i)ᴴ) - W i * (W j)ᴴ * (V j * (V i)ᴴ))).trace +
        ((A₂ j - B₂ j) * (V j * (V i)ᴴ * (W i * (W j)ᴴ) - W j * (W i)ᴴ * (V i * (V j)ᴴ))).trace) =
      (((A₁ i - B₁ i) - (A₂ i - B₂ i)) *
        (V i * (V j)ᴴ * (W j * (W i)ᴴ) - W i * (W j)ᴴ * (V j * (V i)ᴴ))).trace +
      (((A₁ j - B₁ j) - (A₂ j - B₂ j)) *
        (V j * (V i)ᴴ * (W i * (W j)ᴴ) - W j * (W i)ᴴ * (V i * (V j)ᴴ))).trace := by
    simp only [Matrix.sub_mul, Matrix.trace_sub]; ring
  rw [hrew]
  calc |((((A₁ i - B₁ i) - (A₂ i - B₂ i)) *
            (V i * (V j)ᴴ * (W j * (W i)ᴴ) - W i * (W j)ᴴ * (V j * (V i)ᴴ))).trace +
          (((A₁ j - B₁ j) - (A₂ j - B₂ j)) *
            (V j * (V i)ᴴ * (W i * (W j)ᴴ) - W j * (W i)ᴴ * (V i * (V j)ᴴ))).trace).re|
      ≤ ‖(((A₁ i - B₁ i) - (A₂ i - B₂ i)) *
            (V i * (V j)ᴴ * (W j * (W i)ᴴ) - W i * (W j)ᴴ * (V j * (V i)ᴴ))).trace‖ +
        ‖(((A₁ j - B₁ j) - (A₂ j - B₂ j)) *
            (V j * (V i)ᴴ * (W i * (W j)ᴴ) - W j * (W i)ᴴ * (V i * (V j)ᴴ))).trace‖ :=
        (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
    _ ≤ δ * (2 * relPosDist V W) + δ * (2 * relPosDist V W) := by
        refine add_le_add ?_ ?_
        · exact (norm_trace_mul_le_frobNorm _ _).trans
            (mul_le_mul (hδ i) (hcomm_bound i j) (frobNorm_nonneg _) hδ₀)
        · exact (norm_trace_mul_le_frobNorm _ _).trans
            (mul_le_mul (hδ j) (hcomm_bound j i) (frobNorm_nonneg _) hδ₀)
    _ = 4 * δ * relPosDist V W := by ring

end FirstOrderEstimate

/-! ### Higher-Order Trace Bounds (Lemma 6.3 and `(D-17-2)`) -/

section HigherOrderBounds

variable {N d : ℕ}

private theorem opNorm_pow_le_one_local {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : opNorm Z ≤ 1) (k : ℕ) : opNorm (Z ^ k) ≤ 1 := by
  simpa only [one_pow] using opNorm_pow_le_pow zero_le_one hZ k

private theorem frobNorm_pow_sub_pow_le {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : opNorm X ≤ 1) (hY : opNorm Y ≤ 1) (k : ℕ) :
    frobNorm (X ^ k - Y ^ k) ≤ (k : ℝ) * frobNorm (X - Y) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (frobNorm_mul_sub_mul_le hX (opNorm_pow_le_one_local hY n)).trans (add_le_add ih le_rfl)

private theorem abs_couplingTermM_succ_succ_le {A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA_op : ∀ k, opNorm (A k) ≤ 1) (hB_op : ∀ k, opNorm (B k) ≤ 1)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) {D : ℝ}
    (hD₀ : 0 ≤ D) (hAB : ∀ k, frobNorm (A k - B k) ≤ D)
    (i j : Fin N) (a b : ℕ) :
    |couplingTermM A B V W i j (a + 1) (b + 1)| ≤ (2 : ℝ) ^ (a + b + 1) * D ^ 2 := by
  have hU₁ : V i * (V j)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ (hV i) (conjTranspose_mem_unitary (hV j))
  have hW₁ : W j * (W i)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ (hW j) (conjTranspose_mem_unitary (hW i))
  have hU₂ : V j * (V i)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ (hV j) (conjTranspose_mem_unitary (hV i))
  have hW₂ : W i * (W j)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ (hW i) (conjTranspose_mem_unitary (hW j))
  have hb1 : frobNorm (binomMatrixDiff (B i) (A i) (a + 1)) ≤ (2 : ℝ) ^ a * D :=
    (frobNorm_binomMatrixDiff_succ_le (hB_op i) (hA_op i) a).trans
      (mul_le_mul_of_nonneg_left (hAB i) (by positivity))
  have hb2 : frobNorm (binomMatrixDiff (A j) (B j) (b + 1)) ≤ (2 : ℝ) ^ b * D :=
    (frobNorm_binomMatrixDiff_succ_le (hA_op j) (hB_op j) b).trans
      (mul_le_mul_of_nonneg_left (by rw [frobNorm_sub_rev]; exact hAB j) (by positivity))
  have hb3 : frobNorm (binomMatrixDiff (B j) (A j) (b + 1)) ≤ (2 : ℝ) ^ b * D :=
    (frobNorm_binomMatrixDiff_succ_le (hB_op j) (hA_op j) b).trans
      (mul_le_mul_of_nonneg_left (hAB j) (by positivity))
  have hb4 : frobNorm (binomMatrixDiff (A i) (B i) (a + 1)) ≤ (2 : ℝ) ^ a * D :=
    (frobNorm_binomMatrixDiff_succ_le (hA_op i) (hB_op i) a).trans
      (mul_le_mul_of_nonneg_left (by rw [frobNorm_sub_rev]; exact hAB i) (by positivity))
  rw [couplingTermM_def]
  have ht1 : ‖(binomMatrixDiff (B i) (A i) (a + 1) * (V i * (V j)ᴴ) *
        binomMatrixDiff (A j) (B j) (b + 1) * (W j * (W i)ᴴ)).trace‖ ≤
      (2 : ℝ) ^ (a + b) * D ^ 2 := by
    rw [Matrix.mul_assoc (_ * _)]
    calc ‖((binomMatrixDiff (B i) (A i) (a + 1) * (V i * (V j)ᴴ)) *
            (binomMatrixDiff (A j) (B j) (b + 1) * (W j * (W i)ᴴ))).trace‖
        ≤ frobNorm (binomMatrixDiff (B i) (A i) (a + 1) * (V i * (V j)ᴴ)) *
            frobNorm (binomMatrixDiff (A j) (B j) (b + 1) * (W j * (W i)ᴴ)) :=
          norm_trace_mul_le_frobNorm _ _
      _ = frobNorm (binomMatrixDiff (B i) (A i) (a + 1)) *
            frobNorm (binomMatrixDiff (A j) (B j) (b + 1)) := by
          rw [frobNorm_mul_unitary hU₁, frobNorm_mul_unitary hW₁]
      _ ≤ ((2 : ℝ) ^ a * D) * ((2 : ℝ) ^ b * D) :=
          mul_le_mul hb1 hb2 (frobNorm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (a + b) * D ^ 2 := by rw [pow_add]; ring
  have ht2 : ‖(binomMatrixDiff (B j) (A j) (b + 1) * (V j * (V i)ᴴ) *
        binomMatrixDiff (A i) (B i) (a + 1) * (W i * (W j)ᴴ)).trace‖ ≤
      (2 : ℝ) ^ (a + b) * D ^ 2 := by
    rw [Matrix.mul_assoc (_ * _)]
    calc ‖((binomMatrixDiff (B j) (A j) (b + 1) * (V j * (V i)ᴴ)) *
            (binomMatrixDiff (A i) (B i) (a + 1) * (W i * (W j)ᴴ))).trace‖
        ≤ frobNorm (binomMatrixDiff (B j) (A j) (b + 1) * (V j * (V i)ᴴ)) *
            frobNorm (binomMatrixDiff (A i) (B i) (a + 1) * (W i * (W j)ᴴ)) :=
          norm_trace_mul_le_frobNorm _ _
      _ = frobNorm (binomMatrixDiff (B j) (A j) (b + 1)) *
            frobNorm (binomMatrixDiff (A i) (B i) (a + 1)) := by
          rw [frobNorm_mul_unitary hU₂, frobNorm_mul_unitary hW₂]
      _ ≤ ((2 : ℝ) ^ b * D) * ((2 : ℝ) ^ a * D) :=
          mul_le_mul hb3 hb4 (frobNorm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (a + b) * D ^ 2 := by rw [pow_add]; ring
  calc |((binomMatrixDiff (B i) (A i) (a + 1) * (V i * (V j)ᴴ) *
            binomMatrixDiff (A j) (B j) (b + 1) * (W j * (W i)ᴴ)).trace +
          (binomMatrixDiff (B j) (A j) (b + 1) * (V j * (V i)ᴴ) *
            binomMatrixDiff (A i) (B i) (a + 1) * (W i * (W j)ᴴ)).trace).re|
      ≤ ‖(binomMatrixDiff (B i) (A i) (a + 1) * (V i * (V j)ᴴ) *
            binomMatrixDiff (A j) (B j) (b + 1) * (W j * (W i)ᴴ)).trace‖ +
          ‖(binomMatrixDiff (B j) (A j) (b + 1) * (V j * (V i)ᴴ) *
            binomMatrixDiff (A i) (B i) (a + 1) * (W i * (W j)ᴴ)).trace‖ :=
        (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
    _ ≤ (2 : ℝ) ^ (a + b) * D ^ 2 + (2 : ℝ) ^ (a + b) * D ^ 2 := add_le_add ht1 ht2
    _ = (2 : ℝ) ^ (a + b + 1) * D ^ 2 := by rw [pow_succ]; ring

private theorem trace_binomMatrixDiff_succ_zero_add_conj
    (A B X₁ X₂ P Q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (binomMatrixDiff B A (n + 1) * P * binomMatrixDiff X₁ X₂ 0 * Qᴴ).trace +
      (binomMatrixDiff X₂ X₁ 0 * Pᴴ * binomMatrixDiff A B (n + 1) * Q).trace =
      ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℂ) *
        ((A - B) *
          (A ^ (n - r) * P * Qᴴ * (-B) ^ r - B ^ (n - r) * Q * Pᴴ * (-A) ^ r)).trace := by
  rw [binomMatrixDiff_zero, binomMatrixDiff_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc (binomMatrixDiff B A (n + 1)) P Qᴴ,
    Matrix.trace_mul_comm (Pᴴ * binomMatrixDiff A B (n + 1)) Q,
    ← Matrix.mul_assoc Q Pᴴ (binomMatrixDiff A B (n + 1)),
    Matrix.trace_mul_comm (Q * Pᴴ) (binomMatrixDiff A B (n + 1)),
    binomMatrixDiff_succ, binomMatrixDiff_succ, Finset.sum_mul, Finset.sum_mul,
    Matrix.trace_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, ← mul_add]
  congr 1
  have hc1 : ((-B) ^ r * (A - B) * A ^ (n - r) * (P * Qᴴ)).trace =
      ((A - B) * (A ^ (n - r) * P * Qᴴ * (-B) ^ r)).trace := by
    rw [Matrix.mul_assoc ((-B) ^ r * (A - B)) (A ^ (n - r)) (P * Qᴴ),
      Matrix.mul_assoc ((-B) ^ r) (A - B) (A ^ (n - r) * (P * Qᴴ)),
      Matrix.trace_mul_comm ((-B) ^ r),
      Matrix.mul_assoc (A - B) (A ^ (n - r) * (P * Qᴴ)) ((-B) ^ r),
      ← Matrix.mul_assoc (A ^ (n - r)) P Qᴴ]
  have hc2 : ((-A) ^ r * (B - A) * B ^ (n - r) * (Q * Pᴴ)).trace =
      -((A - B) * (B ^ (n - r) * Q * Pᴴ * (-A) ^ r)).trace := by
    have hsub : B - A = -(A - B) := by abel
    have hpos : ((-A) ^ r * (A - B) * B ^ (n - r) * (Q * Pᴴ)).trace =
        ((A - B) * (B ^ (n - r) * Q * Pᴴ * (-A) ^ r)).trace := by
      rw [Matrix.mul_assoc ((-A) ^ r * (A - B)) (B ^ (n - r)) (Q * Pᴴ),
        Matrix.mul_assoc ((-A) ^ r) (A - B) (B ^ (n - r) * (Q * Pᴴ)),
        Matrix.trace_mul_comm ((-A) ^ r),
        Matrix.mul_assoc (A - B) (B ^ (n - r) * (Q * Pᴴ)) ((-A) ^ r),
        ← Matrix.mul_assoc (B ^ (n - r)) Q Pᴴ]
    rw [hsub, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, hpos]
  rw [hc1, hc2, ← sub_eq_add_neg, ← Matrix.trace_sub, ← Matrix.mul_sub]

private theorem abs_couplingTermM_succ_zero_le {A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA_op : ∀ k, opNorm (A k) ≤ 1) (hB_op : ∀ k, opNorm (B k) ≤ 1)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) {D : ℝ}
    (hD₀ : 0 ≤ D) (hAB : ∀ k, frobNorm (A k - B k) ≤ D) (hVW : relPosDist V W ≤ D)
    (i j : Fin N) (n : ℕ) :
    |couplingTermM A B V W i j (n + 1) 0| ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ n * D ^ 2 := by
  set P : Matrix (Fin d) (Fin d) ℂ := V i * (V j)ᴴ
  set Q : Matrix (Fin d) (Fin d) ℂ := W i * (W j)ᴴ
  have hP_op : opNorm P ≤ 1 := opNorm_unitary_le_one
    (Submonoid.mul_mem _ (hV i) (conjTranspose_mem_unitary (hV j)))
  have hQ_op : opNorm Q ≤ 1 := opNorm_unitary_le_one
    (Submonoid.mul_mem _ (hW i) (conjTranspose_mem_unitary (hW j)))
  have hPh_op : opNorm Pᴴ ≤ 1 := by rwa [opNorm_conjTranspose]
  have hQh_op : opNorm Qᴴ ≤ 1 := by rwa [opNorm_conjTranspose]
  have hPQ : frobNorm (P - Q) ≤ D := (frobNorm_relPos_le_relPosDist V W i j).trans hVW
  have hQhPh : frobNorm (Qᴴ - Pᴴ) ≤ D := by
    rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose, frobNorm_sub_rev]; exact hPQ
  have htr_id := trace_binomMatrixDiff_succ_zero_add_conj (A i) (B i) (A j) (B j) P Q n
  have hr_bound : ∀ r ∈ Finset.range (n + 1),
      ‖((A i - B i) * ((A i) ^ (n - r) * P * Qᴴ * (-B i) ^ r -
          (B i) ^ (n - r) * Q * Pᴴ * (-A i) ^ r)).trace‖ ≤ ((n : ℝ) + 2) * D ^ 2 := fun r hr ↦ by
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hAn : opNorm ((A i) ^ (n - r)) ≤ 1 := opNorm_pow_le_one_local (hA_op i) (n - r)
    have hBn : opNorm ((B i) ^ (n - r)) ≤ 1 := opNorm_pow_le_one_local (hB_op i) (n - r)
    have hnB : opNorm (-B i) ≤ 1 := by rw [opNorm_neg]; exact hB_op i
    have hnA : opNorm (-A i) ≤ 1 := by rw [opNorm_neg]; exact hA_op i
    have hBr : opNorm ((-B i) ^ r) ≤ 1 := opNorm_pow_le_one_local hnB r
    have hB12 : opNorm ((B i) ^ (n - r) * Q) ≤ 1 :=
      (opNorm_mul_le _ _).trans ((mul_le_of_le_one_right (opNorm_nonneg _) hQ_op).trans hBn)
    have hB123 : opNorm ((B i) ^ (n - r) * Q * Pᴴ) ≤ 1 :=
      (opNorm_mul_le _ _).trans ((mul_le_of_le_one_right (opNorm_nonneg _) hPh_op).trans hB12)
    have ht4 := frobNorm_mul_sub_mul_le
      (A₁ := (A i) ^ (n - r) * P * Qᴴ) (B₂ := (-A i) ^ r) hBr hB123
    have ht3 := frobNorm_mul_sub_mul_le (A₁ := (A i) ^ (n - r) * P) (B₂ := Pᴴ) hQh_op hB12
    have ht2 := frobNorm_mul_sub_mul_le (A₁ := (A i) ^ (n - r)) (B₂ := Q) hP_op hBn
    have hp1 : frobNorm ((A i) ^ (n - r) - (B i) ^ (n - r)) ≤ ((n - r : ℕ) : ℝ) * D :=
      (frobNorm_pow_sub_pow_le (hA_op i) (hB_op i) (n - r)).trans
        (mul_le_mul_of_nonneg_left (hAB i) (Nat.cast_nonneg _))
    have hp4 : frobNorm ((-B i) ^ r - (-A i) ^ r) ≤ (r : ℝ) * D :=
      (frobNorm_pow_sub_pow_le hnB hnA r).trans
        (mul_le_mul_of_nonneg_left (by rw [show -B i - -A i = A i - B i by abel]; exact hAB i)
          (Nat.cast_nonneg _))
    have hcast : ((n - r : ℕ) : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hrn
    have hprod_le : frobNorm ((A i) ^ (n - r) * P * Qᴴ * (-B i) ^ r -
        (B i) ^ (n - r) * Q * Pᴴ * (-A i) ^ r) ≤ ((n : ℝ) + 2) * D := by
      linarith [ht4, ht3, ht2, hp1, hPQ, hQhPh, hp4,
        show ((n - r : ℕ) : ℝ) * D + D + D + (r : ℝ) * D = ((n : ℝ) + 2) * D by
          rw [← hcast]; ring]
    calc ‖((A i - B i) * ((A i) ^ (n - r) * P * Qᴴ * (-B i) ^ r -
            (B i) ^ (n - r) * Q * Pᴴ * (-A i) ^ r)).trace‖
        ≤ frobNorm (A i - B i) * frobNorm ((A i) ^ (n - r) * P * Qᴴ * (-B i) ^ r -
            (B i) ^ (n - r) * Q * Pᴴ * (-A i) ^ r) := norm_trace_mul_le_frobNorm _ _
      _ ≤ D * (((n : ℝ) + 2) * D) := mul_le_mul (hAB i) hprod_le (frobNorm_nonneg _) hD₀
      _ = ((n : ℝ) + 2) * D ^ 2 := by ring
  rw [couplingTermM_def]
  have hQ_conj : W j * (W i)ᴴ = Qᴴ := by simp [Q, Matrix.conjTranspose_mul]
  have hP_conj : V j * (V i)ᴴ = Pᴴ := by simp [P, Matrix.conjTranspose_mul]
  change |((binomMatrixDiff (B i) (A i) (n + 1) * P * binomMatrixDiff (A j) (B j) 0 *
      (W j * (W i)ᴴ)).trace +
    (binomMatrixDiff (B j) (A j) 0 * (V j * (V i)ᴴ) *
      binomMatrixDiff (A i) (B i) (n + 1) * Q).trace).re| ≤ _
  rw [hQ_conj, hP_conj, htr_id]
  calc |(∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℂ) *
          ((A i - B i) * ((A i) ^ (n - r) * P * Qᴴ * (-B i) ^ r -
            (B i) ^ (n - r) * Q * Pᴴ * (-A i) ^ r)).trace).re|
      ≤ ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℝ) * (((n : ℝ) + 2) * D ^ 2) := by
        refine ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _)).trans
          (Finset.sum_le_sum fun r hr ↦ ?_)
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hr_bound r hr) (Nat.cast_nonneg _)
    _ = ((n : ℝ) + 2) * (2 : ℝ) ^ n * D ^ 2 := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- General higher-order relative-position trace estimate `(D-17-2)` / Lemma 6.3: for
operator-norm contractions `A, B` and unitary ensembles `V, W` with
generator and relative-position differences bounded by `D`, every degree `m ≥ 1` satisfies
`|couplingTermT A B V W i j m| ≤ (2^{2m-1} + m 2^m) D^2`. -/
theorem abs_couplingTermT_le {A B V W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA_op : ∀ k, opNorm (A k) ≤ 1) (hB_op : ∀ k, opNorm (B k) ≤ 1)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ) {D : ℝ}
    (hAB : ∀ k, frobNorm (A k - B k) ≤ D) (hVW : relPosDist V W ≤ D)
    (i j : Fin N) {m : ℕ} (hm : 1 ≤ m) :
    |couplingTermT A B V W i j m| ≤ ((2 : ℝ) ^ (2 * m - 1) + (m : ℝ) * (2 : ℝ) ^ m) * D ^ 2 := by
  have hD₀ : 0 ≤ D := (relPosDist_nonneg V W).trans hVW
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [couplingTermT_def, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.sub_self, Nat.succ_sub_succ_eq_sub]
  have hb_last : |couplingTermM A B V W i j (n + 1) 0| ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ n * D ^ 2 :=
    abs_couplingTermM_succ_zero_le hA_op hB_op hV hW hD₀ hAB hVW i j n
  have hb_zero : |couplingTermM A B V W i j 0 (n + 1)| ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ n * D ^ 2 := by
    rw [couplingTermM_symm]
    exact abs_couplingTermM_succ_zero_le hA_op hB_op hV hW hD₀ hAB hVW j i n
  have hmid : ∀ r ∈ Finset.range n,
      |couplingTermM A B V W i j (r + 1) (n - r)| ≤ (2 : ℝ) ^ n * D ^ 2 := fun r hr ↦ by
    have hrn : r < n := Finset.mem_range.mp hr
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - r ≠ 0)
    rw [hb]
    exact (abs_couplingTermM_succ_succ_le hA_op hB_op hV hW hD₀ hAB i j r b).trans_eq
      (by rw [show r + b + 1 = n by omega])
  have hchoose_mid : ∑ r ∈ Finset.range n, (Nat.choose (n + 1) (r + 1) : ℝ) =
      (2 : ℝ) ^ (n + 1) - 2 := by
    have htot : ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℝ) = (2 : ℝ) ^ (n + 1) := by
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at htot
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at htot
    linarith
  calc |(∑ r ∈ Finset.range n,
            (Nat.choose (n + 1) (r + 1) : ℝ) * couplingTermM A B V W i j (r + 1) (n - r)) +
          couplingTermM A B V W i j 0 (n + 1) + couplingTermM A B V W i j (n + 1) 0|
      ≤ |∑ r ∈ Finset.range n,
            (Nat.choose (n + 1) (r + 1) : ℝ) * couplingTermM A B V W i j (r + 1) (n - r)| +
          |couplingTermM A B V W i j 0 (n + 1)| + |couplingTermM A B V W i j (n + 1) 0| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (∑ r ∈ Finset.range n, (Nat.choose (n + 1) (r + 1) : ℝ) * ((2 : ℝ) ^ n * D ^ 2)) +
          ((n : ℝ) + 2) * (2 : ℝ) ^ n * D ^ 2 + ((n : ℝ) + 2) * (2 : ℝ) ^ n * D ^ 2 := by
        refine add_le_add (add_le_add ?_ hb_zero) hb_last
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hmid r hr) (Nat.cast_nonneg _)
    _ = ((2 : ℝ) ^ (2 * (n + 1) - 1) + ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n + 1)) * D ^ 2 := by
        rw [← Finset.sum_mul, hchoose_mid, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        have hp : (2 : ℝ) ^ (2 * n + 1) = 2 * ((2 : ℝ) ^ n) ^ 2 := by
          rw [pow_succ', pow_mul']
        have hp1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := pow_succ' 2 n
        push_cast; rw [hp, hp1]; ring

/-- **Lemma 6.3** (`\label{L6.2}`, `main.tex:1291-1294`): for any unitary ensembles `U, W` and
`m ≥ 1`, `|\mathcal{T}_m| ≤ (2^{2m-1} + m \cdot 2^m) d(U, W)^2`. -/
theorem abs_relTermT_le {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin N) {m : ℕ} (hm : 1 ≤ m) :
    |relTermT U W i j m| ≤
      ((2 : ℝ) ^ (2 * m - 1) + (m : ℝ) * (2 : ℝ) ^ m) * relPosDist U W ^ 2 :=
  abs_couplingTermT_le (opNorm_skewCoupling_le_one hU) (opNorm_skewCoupling_le_one hW) hU hW
    (frobNorm_skewCoupling_sub_le_relPosDist U W) le_rfl i j hm

end HigherOrderBounds

/-! ### One-Step Relative-Position Contraction `(D-14-1)` -/

section OneStepContraction

variable {N d : ℕ}

/-- Pairwise one-step relative-position contraction `(D-14-1)` for `homogDlmStep β` when
`0 ≤ β ≤ 1 / 2` and `U, W ∈ closedEnsembleBall α`. -/
theorem frobNorm_relPos_homogDlmStep_sq_le {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {β α : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2)
    (hαU : ensembleDiam U ≤ α) (hαW : ensembleDiam W ≤ α) (i j : Fin N) :
    frobNorm (homogDlmStep β U i * (homogDlmStep β U j)ᴴ -
        homogDlmStep β W i * (homogDlmStep β W j)ᴴ) ^ 2 ≤
      (1 - 6 * β * (mFn β - α)) * relPosDist U W ^ 2 := by
  rw [frobNorm_relPos_homogDlmStep_sq hU hW β i j]
  have hser : HasSum
      (fun m : ℕ ↦ (β ^ (m + 2) / ((m + 2).factorial : ℝ)) * relTermT U W i j (m + 2))
      ((∑' m : ℕ, (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * relTermT U W i j (m + 1)) -
        ∑ k ∈ Finset.range 1,
          (β ^ (k + 1) / ((k + 1).factorial : ℝ)) * relTermT U W i j (k + 1)) :=
    (hasSum_nat_add_iff' 1).mpr (summable_relTermT_series hU hW β i j).hasSum
  have htail_eq : ∑' m : ℕ, (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * relTermT U W i j (m + 1) =
      β * relTermT U W i j 1 +
        ∑' m : ℕ, (β ^ (m + 2) / ((m + 2).factorial : ℝ)) * relTermT U W i j (m + 2) := by
    have h0 : ∑ k ∈ Finset.range 1,
        (β ^ (k + 1) / ((k + 1).factorial : ℝ)) * relTermT U W i j (k + 1) =
        β * relTermT U W i j 1 := by simp
    linarith [hser.tsum_eq, h0]
  have hneg_ser : HasSum
      (fun m : ℕ ↦ -((β ^ (m + 2) / ((m + 2).factorial : ℝ)) * relTermT U W i j (m + 2)))
      (-(∑' m : ℕ, (β ^ (m + 2) / ((m + 2).factorial : ℝ)) * relTermT U W i j (m + 2))) :=
    hser.tsum_eq ▸ hser.neg
  have hm_ser : HasSum
      (fun m : ℕ ↦ (β ^ (m + 2) / ((m + 2).factorial : ℝ) *
        (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2))) * relPosDist U W ^ 2)
      ((2 * β - 6 * β * mFn β) * relPosDist U W ^ 2) := by
    have hs := ((summable_mFn_series β).hasSum.mul_right (relPosDist U W ^ 2))
    rwa [show ∑' m : ℕ, β ^ (m + 2) / ((m + 2).factorial : ℝ) *
        (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2)) = 2 * β - 6 * β * mFn β by
      linarith [two_mul_sub_tsum_eq_six_mul_mFn β]] at hs
  have htail_le : -(∑' m : ℕ, (β ^ (m + 2) / ((m + 2).factorial : ℝ)) * relTermT U W i j (m + 2)) ≤
      (2 * β - 6 * β * mFn β) * relPosDist U W ^ 2 := by
    refine hasSum_le (fun m ↦ ?_) hneg_ser hm_ser
    have hcoeff : 0 ≤ β ^ (m + 2) / ((m + 2).factorial : ℝ) := by positivity
    have habs := abs_relTermT_le hU hW i j (show 1 ≤ m + 2 by omega)
    rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, Nat.cast_add, Nat.cast_ofNat] at habs
    calc -((β ^ (m + 2) / ((m + 2).factorial : ℝ)) * relTermT U W i j (m + 2))
        ≤ (β ^ (m + 2) / ((m + 2).factorial : ℝ)) * |relTermT U W i j (m + 2)| := by
          linarith [mul_le_mul_of_nonneg_left (neg_le_abs (relTermT U W i j (m + 2))) hcoeff]
      _ ≤ (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
            ((2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2)) * relPosDist U W ^ 2) :=
          mul_le_mul_of_nonneg_left habs hcoeff
      _ = (β ^ (m + 2) / ((m + 2).factorial : ℝ) *
            (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2))) * relPosDist U W ^ 2 := by ring
  have hT1 : -β * relTermT U W i j 1 ≤
      -2 * β * frobNorm (U i * (U j)ᴴ - W i * (W j)ᴴ) ^ 2 +
        6 * α * β * relPosDist U W ^ 2 := by
    have hd : (4 * ensembleDiam U + 2 * ensembleDiam W) * relPosDist U W ^ 2 ≤
        6 * α * relPosDist U W ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (relTermT_one_ge hU hW i j) hβ₀
    have h2 := mul_le_mul_of_nonneg_left hd hβ₀
    linarith
  have hsq_le : frobNorm (U i * (U j)ᴴ - W i * (W j)ᴴ) ^ 2 ≤ relPosDist U W ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_relPos_le_relPosDist U W i j) 2
  have h12β : (1 - 2 * β) * frobNorm (U i * (U j)ᴴ - W i * (W j)ᴴ) ^ 2 ≤
      (1 - 2 * β) * relPosDist U W ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (by linarith)
  rw [htail_eq]
  linarith

/-- Pairwise one-step relative-position contraction `(D-14-1)` (`main.tex:1350-1356`) for
Discrete Lohe Matrix Model B (`dlmBStep H κ h`). -/
theorem frobNorm_relPos_dlmBStep_sq_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {κ h α : ℝ} (hβ₀ : 0 ≤ κ * h) (hβ₁ : κ * h ≤ 1 / 2)
    (hαU : ensembleDiam U ≤ α) (hαW : ensembleDiam W ≤ α) (i j : Fin N) :
    frobNorm (dlmBStep H κ h U i * (dlmBStep H κ h U j)ᴴ -
        dlmBStep H κ h W i * (dlmBStep H κ h W j)ᴴ) ^ 2 ≤
      (1 - 6 * (κ * h) * (mFn (κ * h) - α)) * relPosDist U W ^ 2 := by
  rw [frobNorm_relPos_dlmBStep_eq_homogDlmStep hH κ h U W i j]
  exact frobNorm_relPos_homogDlmStep_sq_le hU hW hβ₀ hβ₁ hαU hαW i j

/-- Ensemble-level squared one-step relative-position contraction `(D-14-1)` for
`dlmBStep H κ h`. -/
theorem relPosDist_dlmBStep_sq_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {κ h α : ℝ} (hβ₀ : 0 ≤ κ * h) (hβ₁ : κ * h ≤ 1 / 2)
    (hαU : ensembleDiam U ≤ α) (hαW : ensembleDiam W ≤ α) :
    relPosDist (dlmBStep H κ h U) (dlmBStep H κ h W) ^ 2 ≤
      (1 - 6 * (κ * h) * (mFn (κ * h) - α)) * relPosDist U W ^ 2 := by
  cases N with
  | zero => simp [relPosDist_def]
  | succ m =>
    obtain ⟨i, j, hij⟩ :=
      exists_frobNorm_relPos_eq_relPosDist (dlmBStep H κ h U) (dlmBStep H κ h W)
    rw [← hij]
    exact frobNorm_relPos_dlmBStep_sq_le hH hU hW hβ₀ hβ₁ hαU hαW i j

/-- Ensemble-level linear one-step relative-position contraction `(D-14-1)` for `dlmBStep H κ h`
with rate `\sqrt{1 - 6 \kappa h (M(\kappa h) - \alpha)}`. -/
theorem relPosDist_dlmBStep_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {U W : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {κ h α : ℝ} (hβ₀ : 0 ≤ κ * h) (hβ₁ : κ * h ≤ 1 / 2)
    (hαU : ensembleDiam U ≤ α) (hαW : ensembleDiam W ≤ α) :
    relPosDist (dlmBStep H κ h U) (dlmBStep H κ h W) ≤
      Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α)) * relPosDist U W := by
  cases N with
  | zero => simp [relPosDist_def]
  | succ m =>
    have hα₀ : 0 ≤ α := (ensembleDiam_nonneg U).trans hαU
    have hm_le : mFn (κ * h) ≤ 1 / 3 := by
      simpa only [mFn_zero] using
        strictAntiOn_mFn.antitoneOn (Set.mem_Ici.mpr le_rfl) hβ₀ hβ₀
    have hrad : 0 ≤ 1 - 6 * (κ * h) * (mFn (κ * h) - α) := by nlinarith
    have hsq := relPosDist_dlmBStep_sq_le hH hU hW hβ₀ hβ₁ hαU hαW
    rw [← Real.sq_sqrt hrad, ← mul_pow] at hsq
    exact (sq_le_sq₀ (relPosDist_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (relPosDist_nonneg U W))).mp hsq

/-- In the Theorem 6.4 parameter regime `0 < β < betaOne` and `0 ≤ α < mFn β`,
the relative-position contraction factor `C = \sqrt{1 - 6 \beta (M(\beta) - \alpha)}` satisfies
`0 < C < 1`. -/
theorem dlmB_contraction_factor_mem_Ioo {β α : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < betaOne)
    (hα₀ : 0 ≤ α) (hα : α < mFn β) :
    Real.sqrt (1 - 6 * β * (mFn β - α)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm_le : mFn β ≤ 1 / 3 := by
    simpa only [mFn_zero] using
      strictAntiOn_mFn.antitoneOn (Set.mem_Ici.mpr le_rfl) hβ₀.le hβ₀.le
  have hβ_lt : β < 1 / 4 := hβ₁.trans betaOne_lt_quarter
  have hrad_pos : 0 < 1 - 6 * β * (mFn β - α) := by nlinarith
  have hrad_lt : 1 - 6 * β * (mFn β - α) < 1 := by nlinarith
  refine ⟨Real.sqrt_pos.mpr hrad_pos, ?_⟩
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hrad_pos.le hrad_lt

end OneStepContraction

end Papers.arxiv_2110_12366
