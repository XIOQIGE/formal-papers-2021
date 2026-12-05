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

public import Papers.arxiv_2110_12366.HeterogeneousModelC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Heterogeneous Discrete Lohe Matrix Model C: Asymptotic State-Locking and Theorem 6.9

Formalizes `(D-17-1)`–`(D-17-5)`, Theorem 6.9 (`\label{T6.3}`: `(i)` relative-position
synchronization, repaired `(ii)` right-quotient limit `\lim_{n\to\infty} U_i(n)^\dag \tilde U_i(n)
= L^\infty`, `(iii)` exponential state-locking), the Proposition 6.8 + Theorem 6.9
corollary, the `d = 2, N = 2` witness, and a 0-`sorry` standard-Lean-axioms disproof of literal
Theorem 6.9(ii) (`\lim_{n\to\infty} U_i(n) \tilde U_i^\dag(n) = L^\infty` independent of `i`) from
Section 6.2 of `arXiv:2110.12366v3`.

## Main declarations

- Model C relative-position estimates `(D-17-1)`–`(D-17-5)`:
  `frobNorm_relPos_strangMid_dlmCStep_sq`, `abs_couplingTermT_strangMid_le`,
  `abs_relTermT_strangMid_sub_couplingTermT_le`, `couplingTermT_strangMid_one_ge`,
  `relPosDist_strangMid_dlmCStep_sq_le_sharp`, `relPosDist_strangMid_dlmCStep_sq_le_sharp_factor`,
  `relPosDist_strangMid_dlmCStep_sq_le_printed`.
- Theorem 6.9 and Proposition 6.8 corollary:
  `dlmCFlow_relPosDist_le`, `dlmCFlow_exists_conjTranspose_mul_limit`,
  `dlmCFlow_exists_mul_conjTranspose_limit_one`, `dlmCFlow_asymptotic_state_locking`,
  `mFn_ge_one_third_sub`, `one_div_sixteen_lt_betaOne`, `exists_betaStar_dlmCFlow_state_locking`.
- Diagonal `d = 2, N = 2` coincidence, non-vacuity witness, and literal Theorem 6.9(ii) disproof:
  `diag2Hamiltonian`, `diag2Unit`, `diag2Ensemble`, `diag2PhaseStep`, `diag2Angle`, `diag2Swap`,
  `dlmCFlow_diag2_eq_dlmBFlow`, `exists_dlmCFlow_thm63_witness`,
  `dlmCFlow_literal_leftQuotient_false`.

## Source correspondence

Corresponds to Section 6.2 of `main.tex` (`arXiv:2110.12366v3`,
lines 1570–1656):
- Relative-position power series `(D-17-1)` and higher-order bound `(D-17-2)` (lines 1570–1579).
- Coupling perturbation bound `(D-17-3)` and first-order bound `(D-17-4)` (lines 1581–1620).
- One-step relative-position contraction `(D-17-5)` (lines 1622–1631) and Theorem 6.9
  (`\label{T6.3}`, lines 1634–1656).

## Formalization notes

- `(D-17-5)` (`main.tex:1626–1629`): the printed derivation drops `\beta` from `4 \beta h D(H)` and
  writes `3/2` for `4/6 = 2/3`; the sharp bound uses `(2/3) h D(H)`, while for `0 < \kappa`,
  `0 \le h`, `\kappa h \le 1/2` the printed `3/2` coefficient also holds (`4 \beta^2 \le 9 \beta`).
- Theorem 6.9(ii) (`\label{T6.3}`, `main.tex:1644–1645`): the printed left quotient
  `U_i(n) \tilde U_i(n)^\dag` need not converge to an `i`-independent limit `L^\infty` for
  `d \ge 2` (disproved in `dlmCFlow_literal_leftQuotient_false`); the repaired right quotient
  `U_i(n)^\dag \tilde U_i(n)` converges to a unitary `L^\infty` independent of `i`
  (`dlmCFlow_exists_conjTranspose_mul_limit`), and the left quotient holds for `d = 1`
  (`dlmCFlow_exists_mul_conjTranspose_limit_one`).
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Topology
open scoped Matrix

/-! ### Section 6.2: Model C Relative-Position Estimates `(D-17-1)`–`(D-17-5)` -/

section ModelCRelPosEstimates

variable {N d : ℕ}

private theorem conjTranspose_mem_unitary_l {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hU.1)

private theorem conjTranspose_mul_self_of_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Uᴴ * U = 1 := hU.1

private theorem mul_conjTranspose_self_of_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : U * Uᴴ = 1 := hU.2

/-- Relative-position power series `(D-17-1)` (`main.tex:1570-1574`) for `strangMid` across a
`dlmCStep` update. -/
theorem frobNorm_relPos_strangMid_dlmCStep_sq {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (κ h : ℝ) {U Utilde : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde : ∀ k, Utilde k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    frobNorm (strangMid H h (dlmCStep H κ h U) i * (strangMid H h (dlmCStep H κ h U) j)ᴴ -
        strangMid H h (dlmCStep H κ h Utilde) i *
          (strangMid H h (dlmCStep H κ h Utilde) j)ᴴ) ^ 2 =
      frobNorm (strangMid H h U i * (strangMid H h U j)ᴴ -
          strangMid H h Utilde i * (strangMid H h Utilde j)ᴴ) ^ 2 -
        ∑' m : ℕ, ((κ * h) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          couplingTermT (skewCoupling U) (skewCoupling Utilde)
            (strangMid H h U) (strangMid H h Utilde) i j (m + 1) := by
  have hE : ∀ k, NormedSpace.exp (-(Complex.I * (h : ℂ)) • H k) ∈
      Matrix.unitaryGroup (Fin d) ℂ := fun k ↦ exp_neg_I_smul_mem_unitaryGroup (hH k) h
  have hstepU : ∀ k, strangMid H h (dlmCStep H κ h U) k =
      NormedSpace.exp (-(Complex.I * (h : ℂ)) • H k) *
        (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U k) * strangMid H h U k) :=
    fun k ↦ by rw [strangMid_dlmCStep_eq, Matrix.mul_assoc]
  have hstepW : ∀ k, strangMid H h (dlmCStep H κ h Utilde) k =
      NormedSpace.exp (-(Complex.I * (h : ℂ)) • H k) *
        (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Utilde k) *
          strangMid H h Utilde k) :=
    fun k ↦ by rw [strangMid_dlmCStep_eq, Matrix.mul_assoc]
  have hrel := frobNorm_relPos_unitary_mul hE
    (fun k ↦ NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U k) * strangMid H h U k)
    (fun k ↦ NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Utilde k) *
      strangMid H h Utilde k) i j
  simp only [← hstepU, ← hstepW] at hrel
  rw [hrel]
  exact frobNorm_relPos_exp_skew_sq (conjTranspose_skewCoupling U)
    (conjTranspose_skewCoupling Utilde) (strangMid_mem_unitaryGroup hH h hU)
    (strangMid_mem_unitaryGroup hH h hUtilde) (κ * h) i j

/-- Higher-order relative-position trace estimate `(D-17-2)` (`main.tex:1577-1579`) for
`couplingTermT (skewCoupling U) (skewCoupling Utilde) (strangMid H h U) (strangMid H h Utilde)`. -/
theorem abs_couplingTermT_strangMid_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (h : ℝ) {U Utilde : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde : ∀ k, Utilde k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin N) {m : ℕ} (hm : 1 ≤ m) :
    |couplingTermT (skewCoupling U) (skewCoupling Utilde)
        (strangMid H h U) (strangMid H h Utilde) i j m| ≤
      ((2 : ℝ) ^ (2 * m - 1) + (m : ℝ) * (2 : ℝ) ^ m) *
        relPosDist (strangMid H h U) (strangMid H h Utilde) ^ 2 := by
  have hAB : ∀ k, frobNorm (skewCoupling U k - skewCoupling Utilde k) ≤
      relPosDist (strangMid H h U) (strangMid H h Utilde) := fun k ↦ by
    rw [relPosDist_strangMid hH h U Utilde]
    exact frobNorm_skewCoupling_sub_le_relPosDist U Utilde k
  exact abs_couplingTermT_le (opNorm_skewCoupling_le_one hU)
    (opNorm_skewCoupling_le_one hUtilde) (strangMid_mem_unitaryGroup hH h hU)
    (strangMid_mem_unitaryGroup hH h hUtilde) hAB le_rfl i j hm

/-- First-order coupling discrepancy `(D-17-3)` (`main.tex:1611-1615`) between `relTermT` on the
Strang midpoint states and `couplingTermT` with original couplings. -/
theorem abs_relTermT_strangMid_sub_couplingTermT_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) (h : ℝ)
    {U Utilde : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde : ∀ k, Utilde k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    |relTermT (strangMid H h U) (strangMid H h Utilde) i j 1 -
        couplingTermT (skewCoupling U) (skewCoupling Utilde)
          (strangMid H h U) (strangMid H h Utilde) i j 1| ≤
      4 * |h| * ensembleDiam H * relPosDist (strangMid H h U) (strangMid H h Utilde) ^ 2 := by
  have : NeZero N := ⟨i.pos.ne'⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  let V := strangMid H h U
  let W := strangMid H h Utilde
  let E : Fin N → Matrix (Fin d) (Fin d) ℂ :=
    fun k ↦ NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H k)
  have hE : ∀ k, E k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun k ↦ exp_neg_I_smul_mem_unitaryGroup (hH k) (h / 2)
  have hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ := strangMid_mem_unitaryGroup hH h hU
  have hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin d) ℂ := strangMid_mem_unitaryGroup hH h hUtilde
  have h0 : (0 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_zero]
  have hE_diff : ∀ k, frobNorm (1 - E k) ≤ (|h| / 2) * ensembleDiam H := fun k ↦ by
    have hle := frobNorm_exp_neg_I_smul_sub_le (hH k) h0 (h / 2)
    rw [smul_zero, NormedSpace.exp_zero, sub_zero, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
    rw [frobNorm_sub_rev]
    exact hle.trans (mul_le_mul_of_nonneg_left
      (frobNorm_le_ensembleDiam_of_sum_eq_zero hsum k) (by positivity))
  have hpair : ∀ a b : Fin N,
      frobNorm ((V a * (V b)ᴴ - W a * (W b)ᴴ) - (U a * (U b)ᴴ - Utilde a * (Utilde b)ᴴ)) ≤
        |h| * ensembleDiam H * relPosDist V W := fun a b ↦ by
    let X : Matrix (Fin d) (Fin d) ℂ := V a * (V b)ᴴ - W a * (W b)ᴴ
    have hpull_gen : ∀ Z : Fin N → Matrix (Fin d) (Fin d) ℂ,
        (E a)ᴴ * (strangMid H h Z a * (strangMid H h Z b)ᴴ) * E b = Z a * (Z b)ᴴ := fun Z ↦ by
      rw [strangMid_def, strangMid_def]; dsimp only [E]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (E a)ᴴ (E a), conjTranspose_mul_self_of_unitary (hE a),
        Matrix.one_mul, conjTranspose_mul_self_of_unitary (hE b), Matrix.mul_one]
    have hpull : U a * (U b)ᴴ - Utilde a * (Utilde b)ᴴ = (E a)ᴴ * X * E b := by
      dsimp only [X, V, W]; rw [Matrix.mul_sub, Matrix.sub_mul, hpull_gen U, hpull_gen Utilde]
    have hdecomp : X - (E a)ᴴ * X * E b = (1 - (E a)ᴴ) * X + (E a)ᴴ * (X * (1 - E b)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hX_le : frobNorm X ≤ relPosDist V W := frobNorm_relPos_le_relPosDist V W a b
    have h1_conj : frobNorm (1 - (E a)ᴴ) = frobNorm (1 - E a) := by
      rw [← frobNorm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose]
    have h1 : frobNorm ((1 - (E a)ᴴ) * X) ≤ (|h| / 2) * ensembleDiam H * relPosDist V W := by
      refine (frobNorm_mul_le _ _).trans ?_
      rw [h1_conj]
      exact mul_le_mul (hE_diff a) hX_le (frobNorm_nonneg _)
        (mul_nonneg (by positivity) (ensembleDiam_nonneg H))
    have h2 : frobNorm ((E a)ᴴ * (X * (1 - E b))) ≤
        (|h| / 2) * ensembleDiam H * relPosDist V W := by
      rw [frobNorm_unitary_mul (conjTranspose_mem_unitary_l (hE a))]
      exact (frobNorm_mul_le _ _).trans ((mul_le_mul hX_le (hE_diff b) (frobNorm_nonneg _)
        (relPosDist_nonneg V W)).trans_eq (by ring))
    change frobNorm (X - (U a * (U b)ᴴ - Utilde a * (Utilde b)ᴴ)) ≤
      |h| * ensembleDiam H * relPosDist V W
    rw [hpull, hdecomp]
    linarith [frobNorm_add_le ((1 - (E a)ᴴ) * X) ((E a)ᴴ * (X * (1 - E b)))]
  have hδ : ∀ k : Fin N,
      frobNorm ((skewCoupling V k - skewCoupling W k) -
        (skewCoupling U k - skewCoupling Utilde k)) ≤ |h| * ensembleDiam H * relPosDist V W :=
    fun k ↦ by
      rw [skewCoupling_eq_sum, skewCoupling_eq_sum, skewCoupling_eq_sum, skewCoupling_eq_sum,
        ← smul_sub, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, frobNorm_smul, norm_inv, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast]
      have hterm : ∀ r : Fin N,
          frobNorm (((V r * (V k)ᴴ - V k * (V r)ᴴ) - (W r * (W k)ᴴ - W k * (W r)ᴴ)) -
            ((U r * (U k)ᴴ - U k * (U r)ᴴ) -
              (Utilde r * (Utilde k)ᴴ - Utilde k * (Utilde r)ᴴ))) ≤
            2 * (|h| * ensembleDiam H * relPosDist V W) := fun r ↦ by
        have hrew : ((V r * (V k)ᴴ - V k * (V r)ᴴ) - (W r * (W k)ᴴ - W k * (W r)ᴴ)) -
              ((U r * (U k)ᴴ - U k * (U r)ᴴ) -
                (Utilde r * (Utilde k)ᴴ - Utilde k * (Utilde r)ᴴ)) =
            ((V r * (V k)ᴴ - W r * (W k)ᴴ) - (U r * (U k)ᴴ - Utilde r * (Utilde k)ᴴ)) +
              -((V k * (V r)ᴴ - W k * (W r)ᴴ) - (U k * (U r)ᴴ - Utilde k * (Utilde r)ᴴ)) := by
          abel
        rw [hrew]
        have hadd := frobNorm_add_le
          ((V r * (V k)ᴴ - W r * (W k)ᴴ) - (U r * (U k)ᴴ - Utilde r * (Utilde k)ᴴ))
          (-((V k * (V r)ᴴ - W k * (W r)ᴴ) - (U k * (U r)ᴴ - Utilde k * (Utilde r)ᴴ)))
        rw [frobNorm_neg] at hadd
        linarith [hpair r k, hpair k r]
      calc (2 * (N : ℝ))⁻¹ * frobNorm (∑ r : Fin N, _)
          ≤ (2 * (N : ℝ))⁻¹ * ∑ _r : Fin N, (2 * (|h| * ensembleDiam H * relPosDist V W)) :=
            mul_le_mul_of_nonneg_left ((frobNorm_sum_le _ _).trans
              (Finset.sum_le_sum fun r _ ↦ hterm r)) (by positivity)
        _ = |h| * ensembleDiam H * relPosDist V W := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN.ne']
  rw [relTermT_def]
  exact (abs_couplingTermT_one_sub_le hV hW hδ i j).trans_eq (by ring)

/-- First-order lower bound `(D-17-4)` (`main.tex:1619`) on
`couplingTermT (skewCoupling U) (skewCoupling Utilde) (strangMid H h U) (strangMid H h Utilde)`. -/
theorem couplingTermT_strangMid_one_ge {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) (h : ℝ)
    {U Utilde : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde : ∀ k, Utilde k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    2 * frobNorm (strangMid H h U i * (strangMid H h U j)ᴴ -
          strangMid H h Utilde i * (strangMid H h Utilde j)ᴴ) ^ 2 -
        (4 * ensembleDiam (strangMid H h U) + 2 * ensembleDiam (strangMid H h Utilde) +
          4 * |h| * ensembleDiam H) *
          relPosDist (strangMid H h U) (strangMid H h Utilde) ^ 2 ≤
      couplingTermT (skewCoupling U) (skewCoupling Utilde)
        (strangMid H h U) (strangMid H h Utilde) i j 1 := by
  have hrel := relTermT_one_ge (strangMid_mem_unitaryGroup hH h hU)
    (strangMid_mem_unitaryGroup hH h hUtilde) i j
  have hdiff := (abs_le.mp
    (abs_relTermT_strangMid_sub_couplingTermT_le hH hsum h hU hUtilde i j)).2
  linarith

private theorem frobNorm_relPos_strangMid_dlmCStep_sq_le_sharp
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hsum : ∑ k : Fin N, H k = 0) {κ h αV : ℝ}
    (hκ : 0 ≤ κ) (hh : 0 ≤ h) (hβ : κ * h ≤ 1 / 2)
    {U Utilde : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde : ∀ k, Utilde k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hαU : ensembleDiam (strangMid H h U) ≤ αV)
    (hαW : ensembleDiam (strangMid H h Utilde) ≤ αV) (i j : Fin N) :
    frobNorm (strangMid H h (dlmCStep H κ h U) i * (strangMid H h (dlmCStep H κ h U) j)ᴴ -
        strangMid H h (dlmCStep H κ h Utilde) i *
          (strangMid H h (dlmCStep H κ h Utilde) j)ᴴ) ^ 2 ≤
      (1 - 6 * (κ * h) * (mFn (κ * h) - αV) + 4 * (κ * h) * h * ensembleDiam H) *
        relPosDist (strangMid H h U) (strangMid H h Utilde) ^ 2 := by
  let V := strangMid H h U
  let W := strangMid H h Utilde
  let β : ℝ := κ * h
  have hβ₀ : 0 ≤ β := mul_nonneg hκ hh
  rw [frobNorm_relPos_strangMid_dlmCStep_sq hH κ h hU hUtilde i j]
  have hser_all := summable_couplingTermT_series (conjTranspose_skewCoupling U)
    (conjTranspose_skewCoupling Utilde) (strangMid_mem_unitaryGroup hH h hU)
    (strangMid_mem_unitaryGroup hH h hUtilde) β i j
  have hser := (hasSum_nat_add_iff' 1).mpr hser_all.hasSum
  have htail_eq :
      ∑' m : ℕ, (β ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j (m + 1) =
        β * couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j 1 +
          ∑' m : ℕ, (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
            couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j (m + 2) := by
    have h0 : ∑ k ∈ Finset.range 1, (β ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j (k + 1) =
        β * couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j 1 := by simp
    linarith [hser.tsum_eq, h0]
  have hm_ser : HasSum
      (fun m : ℕ ↦ (β ^ (m + 2) / ((m + 2).factorial : ℝ) *
        (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2))) * relPosDist V W ^ 2)
      ((2 * β - 6 * β * mFn β) * relPosDist V W ^ 2) := by
    have hs := (summable_mFn_series β).hasSum.mul_right (relPosDist V W ^ 2)
    rwa [show ∑' m : ℕ, β ^ (m + 2) / ((m + 2).factorial : ℝ) *
        (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2)) = 2 * β - 6 * β * mFn β by
      linarith [two_mul_sub_tsum_eq_six_mul_mFn β]] at hs
  have htail_le :
      -(∑' m : ℕ, (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
          couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j (m + 2)) ≤
        (2 * β - 6 * β * mFn β) * relPosDist V W ^ 2 := by
    refine hasSum_le (fun m ↦ ?_) (hser.tsum_eq ▸ hser.neg) hm_ser
    have hcoeff : 0 ≤ β ^ (m + 2) / ((m + 2).factorial : ℝ) := by positivity
    have habs := abs_couplingTermT_strangMid_le hH h hU hUtilde i j (show 1 ≤ m + 2 by omega)
    rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, Nat.cast_add, Nat.cast_ofNat] at habs
    calc -((β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
            couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j (m + 2))
        ≤ (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
            |couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j (m + 2)| := by
          linarith [mul_le_mul_of_nonneg_left (neg_le_abs
            (couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j (m + 2))) hcoeff]
      _ ≤ (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
            ((2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2)) * relPosDist V W ^ 2) :=
          mul_le_mul_of_nonneg_left habs hcoeff
      _ = (β ^ (m + 2) / ((m + 2).factorial : ℝ) *
            (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2))) * relPosDist V W ^ 2 := by ring
  have hT1_ge := couplingTermT_strangMid_one_ge hH hsum h hU hUtilde i j
  rw [abs_of_nonneg hh] at hT1_ge
  have hT1 : -β * couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j 1 ≤
      -2 * β * frobNorm (V i * (V j)ᴴ - W i * (W j)ᴴ) ^ 2 +
        (6 * αV * β + 4 * β * h * ensembleDiam H) * relPosDist V W ^ 2 := by
    have hd : (4 * ensembleDiam V + 2 * ensembleDiam W + 4 * h * ensembleDiam H) *
          relPosDist V W ^ 2 ≤ (6 * αV + 4 * h * ensembleDiam H) * relPosDist V W ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hT1_ge hβ₀
    have h2 := mul_le_mul_of_nonneg_left hd hβ₀
    linarith
  have h12β : (1 - 2 * β) * frobNorm (V i * (V j)ᴴ - W i * (W j)ᴴ) ^ 2 ≤
      (1 - 2 * β) * relPosDist V W ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_relPos_le_relPosDist V W i j) 2) (by linarith)
  change frobNorm (V i * (V j)ᴴ - W i * (W j)ᴴ) ^ 2 -
      ∑' m : ℕ, (β ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        couplingTermT (skewCoupling U) (skewCoupling Utilde) V W i j (m + 1) ≤
    (1 - 6 * β * (mFn β - αV) + 4 * β * h * ensembleDiam H) * relPosDist V W ^ 2
  rw [htail_eq]
  linarith

/-- Sharp one-step relative-position contraction `(D-17-5)` (`main.tex:1623-1629`) in
`4 * (κ * h) * h * ensembleDiam H` form for `strangMid` across `dlmCStep`. -/
theorem relPosDist_strangMid_dlmCStep_sq_le_sharp {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) {κ h αV : ℝ}
    (hκ : 0 ≤ κ) (hh : 0 ≤ h) (hβ : κ * h ≤ 1 / 2)
    {U Utilde : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde : ∀ k, Utilde k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hαU : ensembleDiam (strangMid H h U) ≤ αV)
    (hαW : ensembleDiam (strangMid H h Utilde) ≤ αV) :
    relPosDist (strangMid H h (dlmCStep H κ h U))
        (strangMid H h (dlmCStep H κ h Utilde)) ^ 2 ≤
      (1 - 6 * (κ * h) * (mFn (κ * h) - αV) + 4 * (κ * h) * h * ensembleDiam H) *
        relPosDist (strangMid H h U) (strangMid H h Utilde) ^ 2 := by
  cases N with
  | zero => simp [relPosDist_def]
  | succ m =>
    obtain ⟨i, j, hij⟩ := exists_frobNorm_relPos_eq_relPosDist
      (strangMid H h (dlmCStep H κ h U)) (strangMid H h (dlmCStep H κ h Utilde))
    rw [← hij]
    exact frobNorm_relPos_strangMid_dlmCStep_sq_le_sharp hH hsum hκ hh hβ hU hUtilde hαU hαW i j

/-- Sharp one-step relative-position contraction `(D-17-5)` written in factored `(2/3) h D(H)`
form. -/
theorem relPosDist_strangMid_dlmCStep_sq_le_sharp_factor {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) {κ h αV : ℝ}
    (hκ : 0 ≤ κ) (hh : 0 ≤ h) (hβ : κ * h ≤ 1 / 2)
    {U Utilde : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde : ∀ k, Utilde k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hαU : ensembleDiam (strangMid H h U) ≤ αV)
    (hαW : ensembleDiam (strangMid H h Utilde) ≤ αV) :
    relPosDist (strangMid H h (dlmCStep H κ h U))
        (strangMid H h (dlmCStep H κ h Utilde)) ^ 2 ≤
      (1 - 6 * (κ * h) * (mFn (κ * h) - αV - (2 / 3) * (h * ensembleDiam H))) *
        relPosDist (strangMid H h U) (strangMid H h Utilde) ^ 2 :=
  (relPosDist_strangMid_dlmCStep_sq_le_sharp hH hsum hκ hh hβ hU hUtilde hαU hαW).trans_eq
    (by ring)

/-- Literal printed one-step relative-position contraction `(D-17-5)` (`main.tex:1629`) with
`(3/2) D(H) / κ`, valid when `0 < κ`, `0 ≤ h`, `κ * h ≤ 1/2` since `4 β^2 ≤ 9 β`. -/
theorem relPosDist_strangMid_dlmCStep_sq_le_printed {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) {κ h αV : ℝ}
    (hκ : 0 < κ) (hh : 0 ≤ h) (hβ : κ * h ≤ 1 / 2)
    {U Utilde : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde : ∀ k, Utilde k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hαU : ensembleDiam (strangMid H h U) ≤ αV)
    (hαW : ensembleDiam (strangMid H h Utilde) ≤ αV) :
    relPosDist (strangMid H h (dlmCStep H κ h U))
        (strangMid H h (dlmCStep H κ h Utilde)) ^ 2 ≤
      (1 - 6 * (κ * h) * (mFn (κ * h) - αV - (3 / 2) * (ensembleDiam H / κ))) *
        relPosDist (strangMid H h U) (strangMid H h Utilde) ^ 2 := by
  have hsharp := relPosDist_strangMid_dlmCStep_sq_le_sharp hH hsum hκ.le hh hβ hU hUtilde hαU hαW
  have hβ₀ : 0 ≤ κ * h := mul_nonneg hκ.le hh
  have hD_nonneg : 0 ≤ ensembleDiam H / κ := div_nonneg (ensembleDiam_nonneg H) hκ.le
  have h4h : 4 * (κ * h) * h * ensembleDiam H ≤ 9 * (κ * h) * (ensembleDiam H / κ) := by
    have h4eq : 4 * (κ * h) * h * ensembleDiam H =
        (4 * (κ * h)) * ((κ * h) * (ensembleDiam H / κ)) := by field_simp [hκ.ne']
    rw [h4eq]
    exact (mul_le_mul_of_nonneg_right (show 4 * (κ * h) ≤ 9 by linarith)
      (mul_nonneg hβ₀ hD_nonneg)).trans_eq (by ring)
  have hcoeff : 1 - 6 * (κ * h) * (mFn (κ * h) - αV) + 4 * (κ * h) * h * ensembleDiam H ≤
      1 - 6 * (κ * h) * (mFn (κ * h) - αV - (3 / 2) * (ensembleDiam H / κ)) := by linarith
  exact hsharp.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

end ModelCRelPosEstimates

/-! ### Section 6.2: Theorem 6.9 and Proposition 6.8 -/

section Theorem63

open scoped Matrix.Norms.Frobenius

variable {N d : ℕ}

private theorem unitary_tendsto_limit_of_geometric {f : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hfU : ∀ n, f n ∈ Matrix.unitaryGroup (Fin d) ℂ) {A r : ℝ} (hr1 : r < 1)
    (hstep : ∀ n : ℕ, frobNorm (f (n + 1) - f n) ≤ A * r ^ n) :
    ∃ L ∈ Matrix.unitaryGroup (Fin d) ℂ,
      Tendsto f atTop (𝓝 L) ∧ ∀ n : ℕ, frobNorm (f n - L) ≤ (A / (1 - r)) * r ^ n := by
  have hu : ∀ n : ℕ, dist (f n) (f (n + 1)) ≤ A * r ^ n := fun n ↦ by
    rw [dist_eq_norm, ← frobNorm_eq_norm, frobNorm_sub_rev]
    exact hstep n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r A hr1 hu)
  have hrate : ∀ n : ℕ, frobNorm (f n - L) ≤ (A / (1 - r)) * r ^ n := fun n ↦ by
    have hd := dist_le_of_le_geometric_of_tendsto r A hr1 hu hL n
    rw [dist_eq_norm, ← frobNorm_eq_norm] at hd
    exact hd.trans_eq (by ring)
  have hL_star : Tendsto (fun n ↦ (f n)ᴴ) atTop (𝓝 Lᴴ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hnorm : (fun n ↦ ‖(f n)ᴴ - Lᴴ‖) = fun n ↦ ‖f n - L‖ := funext fun n ↦ by
      rw [← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
    rw [hnorm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hL
  have hmul : Tendsto (fun n ↦ f n * (f n)ᴴ) atTop (𝓝 (L * Lᴴ)) := hL.mul hL_star
  have hconst : (fun n ↦ f n * (f n)ᴴ) = fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ) :=
    funext fun n ↦ (hfU n).2
  rw [hconst] at hmul
  have hLL : L * Lᴴ = 1 := tendsto_nhds_unique hmul tendsto_const_nhds
  exact ⟨L, Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact hLL),
    hL, hrate⟩

/-- **Theorem 6.9(i)** (`\label{T6.3}`, `main.tex:1642-1643`): exponential synchronization of
relative positions `d(\mathcal{U}(n), \tilde{\mathcal{U}}(n)) \le C^n d(\mathcal{U}^0,
\tilde{\mathcal{U}}^0)` for Model C solutions remaining in `\overline{\mathcal{B}(\alpha)}`. -/
theorem dlmCFlow_relPosDist_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) (hsum : ∑ k : Fin N, H k = 0) {κ h α : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hβ : κ * h < betaOne) (hα₀ : 0 < α)
    (hα : α < mFn (κ * h) - 2 * (ensembleDiam H / κ))
    {U₀ Utilde₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hballU : ∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α)
    (hballUtilde : ∀ n : ℕ, dlmCFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) :
    let C := Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α - 2 * (ensembleDiam H / κ)))
    C ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ, relPosDist (dlmCFlow H κ h U₀ n) (dlmCFlow H κ h Utilde₀ n) ≤
        C ^ n * relPosDist U₀ Utilde₀ := by
  let β : ℝ := κ * h
  have hβ_pos : 0 < β := mul_pos hκ hh
  have hβ_lt : β < 1 / 4 := hβ.trans betaOne_lt_quarter
  have hm_le : mFn β ≤ 1 / 3 := by
    simpa only [mFn_zero] using
      strictAntiOn_mFn.antitoneOn (Set.mem_Ici.mpr le_rfl) hβ_pos.le hβ_pos.le
  have hH_nonneg : 0 ≤ ensembleDiam H / κ := div_nonneg (ensembleDiam_nonneg H) hκ.le
  have hgap_pos : 0 < mFn β - α - 2 * (ensembleDiam H / κ) := by linarith
  have hgap_le : mFn β - α - 2 * (ensembleDiam H / κ) ≤ 1 / 3 := by linarith
  have hrad_pos : 0 < 1 - 6 * β * (mFn β - α - 2 * (ensembleDiam H / κ)) := by nlinarith
  have hrad_lt : 1 - 6 * β * (mFn β - α - 2 * (ensembleDiam H / κ)) < 1 := by
    nlinarith [mul_pos hβ_pos hgap_pos]
  let C : ℝ := Real.sqrt (1 - 6 * β * (mFn β - α - 2 * (ensembleDiam H / κ)))
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hrad_pos
  have hC_lt : C < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hrad_pos.le hrad_lt
  have hC_sq : C ^ 2 = 1 - 6 * β * (mFn β - α - 2 * (ensembleDiam H / κ)) :=
    Real.sq_sqrt hrad_pos.le
  refine ⟨⟨hC_pos, hC_lt⟩, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ k ih =>
    let Uk := dlmCFlow H κ h U₀ k
    let Wk := dlmCFlow H κ h Utilde₀ k
    have hUk : ∀ r, Uk r ∈ Matrix.unitaryGroup (Fin d) ℂ := dlmCFlow_mem_unitaryGroup hH hU₀ k
    have hWk : ∀ r, Wk r ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      dlmCFlow_mem_unitaryGroup hH hUtilde₀ k
    let αV : ℝ := α + (h / 2) * ensembleDiam H
    have hDV : ensembleDiam (strangMid H h Uk) ≤ αV := by
      have h1 := ensembleDiam_strangMid_le hH h hUk
      rw [abs_of_pos hh] at h1
      exact h1.trans (add_le_add ((mem_closedEnsembleBall_iff).mp (hballU k)) le_rfl)
    have hDW : ensembleDiam (strangMid H h Wk) ≤ αV := by
      have h1 := ensembleDiam_strangMid_le hH h hWk
      rw [abs_of_pos hh] at h1
      exact h1.trans (add_le_add ((mem_closedEnsembleBall_iff).mp (hballUtilde k)) le_rfl)
    have hsharp := relPosDist_strangMid_dlmCStep_sq_le_sharp hH hsum hκ.le hh.le
      (by linarith : β ≤ 1 / 2) hUk hWk hDV hDW
    have hstep_sq : relPosDist (dlmCFlow H κ h U₀ (k + 1)) (dlmCFlow H κ h Utilde₀ (k + 1)) ^ 2 ≤
        C ^ 2 * relPosDist Uk Wk ^ 2 := by
      rw [dlmCFlow_succ, dlmCFlow_succ, ← relPosDist_strangMid hH h (dlmCStep H κ h Uk)
        (dlmCStep H κ h Wk), ← relPosDist_strangMid hH h Uk Wk]
      have h7 : 7 * β * h * ensembleDiam H ≤ 12 * β * (ensembleDiam H / κ) := by
        have heq : 7 * β * h * ensembleDiam H =
            (7 * β) * (β * (ensembleDiam H / κ)) := by dsimp only [β]; field_simp [hκ.ne']
        rw [heq]
        exact (mul_le_mul_of_nonneg_right (show 7 * β ≤ 12 by linarith)
          (mul_nonneg hβ_pos.le hH_nonneg)).trans_eq (by ring)
      have hcoeff : 1 - 6 * β * (mFn β - αV) + 4 * β * h * ensembleDiam H ≤ C ^ 2 := by
        rw [hC_sq]; dsimp only [αV]; linarith
      exact hsharp.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
    have hstep : relPosDist (dlmCFlow H κ h U₀ (k + 1)) (dlmCFlow H κ h Utilde₀ (k + 1)) ≤
        C * relPosDist Uk Wk := by
      rw [← mul_pow] at hstep_sq
      exact (sq_le_sq₀ (relPosDist_nonneg _ _)
        (mul_nonneg hC_pos.le (relPosDist_nonneg _ _))).mp hstep_sq
    calc relPosDist (dlmCFlow H κ h U₀ (k + 1)) (dlmCFlow H κ h Utilde₀ (k + 1))
        ≤ C * relPosDist Uk Wk := hstep
      _ ≤ C * (C ^ k * relPosDist U₀ Utilde₀) := mul_le_mul_of_nonneg_left ih hC_pos.le
      _ = C ^ (k + 1) * relPosDist U₀ Utilde₀ := by rw [pow_succ']; ring

/-- Repaired **Theorem 6.9(ii)**: under the hypotheses of Theorem 6.9, the
right quotient `U_i(n)^\dag \tilde U_i(n)` converges in the Frobenius norm topology to a common
unitary matrix `L^\infty \in \mathbf{U}(d)` independent of `i`. -/
theorem dlmCFlow_exists_conjTranspose_mul_limit [NeZero N]
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hsum : ∑ k : Fin N, H k = 0) {κ h α : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hβ : κ * h < betaOne) (hα₀ : 0 < α)
    (hα : α < mFn (κ * h) - 2 * (ensembleDiam H / κ))
    {U₀ Utilde₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hballU : ∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α)
    (hballUtilde : ∀ n : ℕ, dlmCFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) :
    ∃ LInf ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ i : Fin N,
      Tendsto (fun n ↦ (dlmCFlow H κ h U₀ n i)ᴴ * dlmCFlow H κ h Utilde₀ n i)
        atTop (𝓝 LInf) := by
  obtain ⟨⟨hC_pos, hC_lt⟩, hrate⟩ := dlmCFlow_relPosDist_le hH hsum hκ hh hβ hα₀ hα
    hU₀ hUtilde₀ hballU hballUtilde
  let C : ℝ := Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α - 2 * (ensembleDiam H / κ)))
  let U := dlmCFlow H κ h U₀
  let W := dlmCFlow H κ h Utilde₀
  have hU_mem : ∀ n k, U n k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun n k ↦ dlmCFlow_mem_unitaryGroup hH hU₀ n k
  have hW_mem : ∀ n k, W n k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun n k ↦ dlmCFlow_mem_unitaryGroup hH hUtilde₀ n k
  let f : Fin N → ℕ → Matrix (Fin d) (Fin d) ℂ := fun i n ↦ (U n i)ᴴ * W n i
  have hf_unit : ∀ i n, f i n ∈ Matrix.unitaryGroup (Fin d) ℂ := fun i n ↦
    Submonoid.mul_mem _ (conjTranspose_mem_unitary_l (hU_mem n i)) (hW_mem n i)
  have hf_step : ∀ i n, frobNorm (f i (n + 1) - f i n) ≤
      (κ * h * relPosDist U₀ Utilde₀) * C ^ n := fun i n ↦ by
    let E := NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i)
    let A := NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling (U n) i)
    let B := NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling (W n) i)
    have hE : E ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      exp_neg_I_smul_mem_unitaryGroup (hH i) (h / 2)
    have hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      exp_mem_unitaryGroup_of_skewHermitian (by
        rw [Matrix.conjTranspose_smul, conjTranspose_skewCoupling, Complex.star_def,
          Complex.conj_ofReal, smul_neg])
    have hstepU : U (n + 1) i = E * A * E * U n i := by
      simp only [U, dlmCFlow_succ, dlmCStep_def, E, A]
    have hstepW : W (n + 1) i = E * B * E * W n i := by
      simp only [W, dlmCFlow_succ, dlmCStep_def, E, B]
    have hdiff_id : f i (n + 1) - f i n = (U n i)ᴴ * Eᴴ * (Aᴴ * B - 1) * E * W n i := by
      dsimp only [f]
      rw [hstepU, hstepW]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Eᴴ E, conjTranspose_mul_self_of_unitary hE, Matrix.one_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Eᴴ E, conjTranspose_mul_self_of_unitary hE, Matrix.one_mul]
    have hnorm_eq : frobNorm (f i (n + 1) - f i n) = frobNorm (B - A) := by
      rw [hdiff_id, frobNorm_mul_unitary (hW_mem n i), frobNorm_mul_unitary hE,
        Matrix.mul_assoc (U n i)ᴴ, frobNorm_unitary_mul (conjTranspose_mem_unitary_l (hU_mem n i)),
        frobNorm_unitary_mul (conjTranspose_mem_unitary_l hE),
        ← frobNorm_unitary_mul hA (Aᴴ * B - 1), Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc A Aᴴ B, mul_conjTranspose_self_of_unitary hA, Matrix.one_mul]
    rw [hnorm_eq, frobNorm_sub_rev]
    calc frobNorm (A - B)
        ≤ |κ * h| * frobNorm (skewCoupling (U n) i - skewCoupling (W n) i) :=
          frobNorm_exp_skewHermitian_sub_le (conjTranspose_skewCoupling (U n) i)
            (conjTranspose_skewCoupling (W n) i) (κ * h)
      _ = (κ * h) * frobNorm (skewCoupling (U n) i - skewCoupling (W n) i) := by
          rw [abs_of_pos (mul_pos hκ hh)]
      _ ≤ (κ * h) * relPosDist (U n) (W n) :=
          mul_le_mul_of_nonneg_left (frobNorm_skewCoupling_sub_le_relPosDist (U n) (W n) i)
            (mul_pos hκ hh).le
      _ ≤ (κ * h) * (C ^ n * relPosDist U₀ Utilde₀) :=
          mul_le_mul_of_nonneg_left (hrate n) (mul_pos hκ hh).le
      _ = (κ * h * relPosDist U₀ Utilde₀) * C ^ n := by ring
  obtain ⟨LInf, hLInf_unit, hLInf_tend, _⟩ :=
    unitary_tendsto_limit_of_geometric (hf_unit 0) hC_lt (hf_step 0)
  refine ⟨LInf, hLInf_unit, fun i ↦ ?_⟩
  obtain ⟨Li, _, hLi_tend, _⟩ :=
    unitary_tendsto_limit_of_geometric (hf_unit i) hC_lt (hf_step i)
  have hdiff_le : ∀ n : ℕ, frobNorm (f i n - f 0 n) ≤ C ^ n * relPosDist U₀ Utilde₀ := fun n ↦ by
    have hid : U n i * (f i n - f 0 n) * (W n 0)ᴴ = W n i * (W n 0)ᴴ - U n i * (U n 0)ᴴ := by
      dsimp only [f]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U n i) (U n i)ᴴ, mul_conjTranspose_self_of_unitary (hU_mem n i),
        Matrix.one_mul, mul_conjTranspose_self_of_unitary (hW_mem n 0), Matrix.mul_one]
    have hnorm : frobNorm (f i n - f 0 n) = frobNorm (U n i * (U n 0)ᴴ - W n i * (W n 0)ᴴ) := by
      rw [← frobNorm_mul_unitary (conjTranspose_mem_unitary_l (hW_mem n 0)),
        ← frobNorm_unitary_mul (hU_mem n i), ← Matrix.mul_assoc, hid, frobNorm_sub_rev]
    rw [hnorm]
    exact (frobNorm_relPos_le_relPosDist (U n) (W n) i 0).trans (hrate n)
  have hdiff_tend : Tendsto (fun n ↦ f i n - f 0 n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hC_tend : Tendsto (fun n : ℕ ↦ C ^ n * relPosDist U₀ Utilde₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hC_pos.le hC_lt).mul_const (relPosDist U₀ Utilde₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC_tend
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [← frobNorm_eq_norm]
    exact hdiff_le n
  have heq : Li = LInf := sub_eq_zero.mp (tendsto_nhds_unique (hLi_tend.sub hLInf_tend) hdiff_tend)
  rwa [← heq]

/-- Scalar `d = 1` specialization of Theorem 6.9(ii): when `d = 1`, the left
quotient `U_i(n) \tilde U_i(n)^\dag` also converges to a common unitary limit independent of `i`. -/
theorem dlmCFlow_exists_mul_conjTranspose_limit_one [NeZero N]
    {H : Fin N → Matrix (Fin 1) (Fin 1) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hsum : ∑ k : Fin N, H k = 0) {κ h α : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hβ : κ * h < betaOne) (hα₀ : 0 < α)
    (hα : α < mFn (κ * h) - 2 * (ensembleDiam H / κ))
    {U₀ Utilde₀ : Fin N → Matrix (Fin 1) (Fin 1) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin 1) ℂ)
    (hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin 1) ℂ)
    (hballU : ∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α)
    (hballUtilde : ∀ n : ℕ, dlmCFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) :
    ∃ LInf ∈ Matrix.unitaryGroup (Fin 1) ℂ, ∀ i : Fin N,
      Tendsto (fun n ↦ dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h Utilde₀ n i)ᴴ)
        atTop (𝓝 LInf) := by
  obtain ⟨LInf, hLInf, hlim⟩ := dlmCFlow_exists_conjTranspose_mul_limit hH hsum hκ hh hβ hα₀ hα
    hUtilde₀ hU₀ hballUtilde hballU
  refine ⟨LInf, hLInf, fun i ↦ ?_⟩
  have hcomm : (fun n ↦ dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h Utilde₀ n i)ᴴ) =
      fun n ↦ (dlmCFlow H κ h Utilde₀ n i)ᴴ * dlmCFlow H κ h U₀ n i := funext fun n ↦ by
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, mul_comm]
  rw [hcomm]
  exact hlim i

/-- **Theorem 6.9(iii)** (`\label{T6.3}`, `main.tex:1646-1647`): any Model C trajectory remaining
in `\overline{\mathcal{B}(\alpha)}` for all `n \ge 0` exhibits exponential asymptotic state-locking
with unitary limits `L_{ij}^\infty \in \mathbf{U}(d)`. -/
theorem dlmCFlow_asymptotic_state_locking
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hsum : ∑ k : Fin N, H k = 0) {κ h α : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hβ : κ * h < betaOne) (hα₀ : 0 < α)
    (hα : α < mFn (κ * h) - 2 * (ensembleDiam H / κ))
    {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hballU : ∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α) :
    ExhibitsDiscreteStateLocking (dlmCFlow H κ h U₀) ∧
      ∃ (LInf : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ) (A r : ℝ),
        0 ≤ A ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧
          ∀ i j : Fin N, ∀ n : ℕ,
            LInf i j ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
              frobNorm (dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h U₀ n j)ᴴ - LInf i j) ≤
                A * r ^ n := by
  let Utilde₀ : Fin N → Matrix (Fin d) (Fin d) ℂ := dlmCFlow H κ h U₀ 1
  have hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    dlmCFlow_mem_unitaryGroup hH hU₀ 1
  have hshift : ∀ n, dlmCFlow H κ h Utilde₀ n = dlmCFlow H κ h U₀ (n + 1) := fun n ↦ by
    rw [← dlmCFlow_add H κ h U₀ 1 n, Nat.add_comm]
  have hballUtilde : ∀ n : ℕ, dlmCFlow H κ h Utilde₀ n ∈ closedEnsembleBall α := fun n ↦ by
    rw [hshift n]; exact hballU (n + 1)
  obtain ⟨⟨hr_pos, hr_lt⟩, hrate⟩ := dlmCFlow_relPosDist_le hH hsum hκ hh hβ hα₀ hα
    hU₀ hUtilde₀ hballU hballUtilde
  let r : ℝ := Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α - 2 * (ensembleDiam H / κ)))
  have hpair : ∀ i j : Fin N, ∃ L ∈ Matrix.unitaryGroup (Fin d) ℂ,
      Tendsto (fun n ↦ dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h U₀ n j)ᴴ) atTop (𝓝 L) ∧
      ∀ n : ℕ, frobNorm (dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h U₀ n j)ᴴ - L) ≤
        (relPosDist U₀ Utilde₀ / (1 - r)) * r ^ n := fun i j ↦ by
    let f : ℕ → Matrix (Fin d) (Fin d) ℂ :=
      fun n ↦ dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h U₀ n j)ᴴ
    have hfU : ∀ n, f n ∈ Matrix.unitaryGroup (Fin d) ℂ := fun n ↦
      Submonoid.mul_mem _ (dlmCFlow_mem_unitaryGroup hH hU₀ n i)
        (conjTranspose_mem_unitary_l (dlmCFlow_mem_unitaryGroup hH hU₀ n j))
    have hstep : ∀ n : ℕ, frobNorm (f (n + 1) - f n) ≤ relPosDist U₀ Utilde₀ * r ^ n := fun n ↦ by
      dsimp only [f]
      rw [← hshift n, frobNorm_sub_rev]
      calc frobNorm (dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h U₀ n j)ᴴ -
              dlmCFlow H κ h Utilde₀ n i * (dlmCFlow H κ h Utilde₀ n j)ᴴ)
          ≤ relPosDist (dlmCFlow H κ h U₀ n) (dlmCFlow H κ h Utilde₀ n) :=
            frobNorm_relPos_le_relPosDist _ _ i j
        _ ≤ r ^ n * relPosDist U₀ Utilde₀ := hrate n
        _ = relPosDist U₀ Utilde₀ * r ^ n := mul_comm _ _
    exact unitary_tendsto_limit_of_geometric hfU hr_lt hstep
  choose LInf hLInf_unit hLInf_tend hLInf_rate using hpair
  refine ⟨?_, LInf, relPosDist U₀ Utilde₀ / (1 - r), r,
    div_nonneg (relPosDist_nonneg U₀ Utilde₀) (sub_nonneg.mpr hr_lt.le), ⟨hr_pos, hr_lt⟩,
    fun i j n ↦ ⟨hLInf_unit i j, hLInf_rate i j n⟩⟩
  rw [exhibitsDiscreteStateLocking_iff]
  exact fun i j ↦ ⟨LInf i j, hLInf_tend i j⟩

/-- Polynomial lower bound `1 / 3 - (11 / 6) * β ≤ mFn β` for `0 ≤ β ≤ 1 / 16`. -/
theorem mFn_ge_one_third_sub {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1 / 16) :
    1 / 3 - (11 / 6) * β ≤ mFn β := by
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ_pos
  · simp
  · have hb2 : |2 * β| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hb4 : |4 * β| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have he2 := (abs_le.mp (Real.exp_bound hb2 (n := 2) (by norm_num))).2
    have he4 := (abs_le.mp (Real.exp_bound hb4 (n := 2) (by norm_num))).2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at he2 he4
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * β)] at he2
    rw [abs_of_nonneg (by linarith : 0 ≤ 4 * β)] at he4
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at he2 he4
    have hexp2 : Real.exp (2 * β) ≤ 1 + 2 * β + 3 * β ^ 2 := by nlinarith
    have hexp4 : Real.exp (4 * β) ≤ 1 + 4 * β + 12 * β ^ 2 := by nlinarith
    have hdiv : (Real.exp (4 * β) - 1) / (2 * β) ≤ 2 + 6 * β := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hβ_sq : 6 * β ^ 2 ≤ β := by nlinarith
    rw [mFn_of_ne_zero hβ_pos.ne']
    linarith

/-- Lower bound `1 / 16 < betaOne` on the unique positive root of `mFn`. -/
theorem one_div_sixteen_lt_betaOne : (1 / 16 : ℝ) < betaOne := by
  rw [← mFn_pos_iff (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  have hm := mFn_ge_one_third_sub (by norm_num : (0 : ℝ) ≤ 1 / 16) le_rfl
  linarith

/-- Combined Proposition 6.8 + Theorem 6.9 locking corollary:
for any `C > 0, ε > 0`, there exists `βStar > 0` such that `ensembleDiam H / κ ≤ C (κ h)^{1+ε}`
and `strangMid H h U₀ ∈ ensembleBall ((κ h)^{ε/2})` yield invariant-ball persistence and
exponential asymptotic state-locking of `dlmCFlow H κ h U₀`. -/
theorem exists_betaStar_dlmCFlow_state_locking {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ βStar > 0,
      ∀ {N d : ℕ} [NeZero N] (H : Fin N → Matrix (Fin d) (Fin d) ℂ),
        (∀ k, (H k).IsHermitian) → ∑ k : Fin N, H k = 0 →
        ∀ {κ h : ℝ}, 0 < κ → 0 < h → κ * h < βStar →
          ensembleDiam H / κ ≤ C * (κ * h) ^ (1 + ε) →
          ∀ U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ,
            (∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ) →
            strangMid H h U₀ ∈ ensembleBall ((κ * h) ^ (ε / 2)) →
            (∀ n : ℕ, strangMid H h (dlmCFlow H κ h U₀ n) ∈
                ensembleBall ((κ * h) ^ (ε / 2))) ∧
              ExhibitsDiscreteStateLocking (dlmCFlow H κ h U₀) ∧
              ∃ (LInf : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ) (A r : ℝ),
                0 ≤ A ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧
                  ∀ i j : Fin N, ∀ n : ℕ,
                    LInf i j ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
                      frobNorm (dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h U₀ n j)ᴴ - LInf i j) ≤
                        A * r ^ n := by
  obtain ⟨β₁Star, hβ₁Star_pos, hinv⟩ :=
    exists_betaStar_dlmCFlow_strangMid_invariant_ball hC hε
  let βStar : ℝ :=
    min β₁Star (min (1 / 16) (min (1 / (32 * C)) ((1 / 16 : ℝ) ^ (2 / ε))))
  have hβStar_pos : 0 < βStar :=
    lt_min hβ₁Star_pos (lt_min (by norm_num)
      (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)))
  refine ⟨βStar, hβStar_pos, ?_⟩
  intro N d _ H hH hsum κ h hκ hh hβ_lt hH_bound U₀ hU₀ hV₀
  let β : ℝ := κ * h
  have hβ_pos : 0 < β := mul_pos hκ hh
  have hβ_lt₁ : β < β₁Star := hβ_lt.trans_le (min_le_left _ _)
  have hβ_lt_16 : β < 1 / 16 :=
    hβ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_lt_C : β < 1 / (32 * C) :=
    hβ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hβ_lt_pow : β < (1 / 16 : ℝ) ^ (2 / ε) :=
    hβ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hballV : ∀ n : ℕ, strangMid H h (dlmCFlow H κ h U₀ n) ∈ ensembleBall (β ^ (ε / 2)) :=
    hinv H hH hsum hκ hh hβ_lt₁ hH_bound U₀ hU₀ hV₀
  have hβ_rpow_lt : β ^ (ε / 2) < 1 / 16 := by
    have hlt := Real.rpow_lt_rpow hβ_pos.le hβ_lt_pow (half_pos hε)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16),
      show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at hlt
  have hβ_pow_le : β ^ (1 + ε) ≤ β := by
    conv_rhs => rw [← Real.rpow_one β]
    exact Real.rpow_le_rpow_of_exponent_ge hβ_pos (by linarith) (by linarith)
  have hH_div_lt : ensembleDiam H / κ < 1 / 32 := by
    have h32 : (32 * C) * β < 1 := (lt_div_iff₀' (by positivity : 0 < 32 * C)).mp hβ_lt_C
    have hCβ : C * β < 1 / 32 := by linarith
    calc ensembleDiam H / κ ≤ C * β ^ (1 + ε) := hH_bound
      _ ≤ C * β := mul_le_mul_of_nonneg_left hβ_pow_le hC.le
      _ < 1 / 32 := hCβ
  have hH_half_lt : (h / 2) * ensembleDiam H < 1 / 32 := by
    have heq : (h / 2) * ensembleDiam H = (1 / 2) * β * (ensembleDiam H / κ) := by
      dsimp only [β]; field_simp [hκ.ne']
    rw [heq]
    nlinarith [div_nonneg (ensembleDiam_nonneg H) hκ.le]
  let α : ℝ := β ^ (ε / 2) + (h / 2) * ensembleDiam H
  have hα₀ : 0 < α :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hβ_pos _)
      (mul_nonneg (by linarith) (ensembleDiam_nonneg H))
  have hm_ge : (1 / 5 : ℝ) ≤ mFn β := by
    have hm := mFn_ge_one_third_sub hβ_pos.le hβ_lt_16.le
    linarith
  have hα_lt : α < mFn β - 2 * (ensembleDiam H / κ) := by dsimp only [α]; linarith
  have hballU : ∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α := fun n ↦ by
    have h1 := ensembleDiam_le_ensembleDiam_strangMid_add hH h (U := dlmCFlow H κ h U₀ n)
      (dlmCFlow_mem_unitaryGroup hH hU₀ n)
    rw [abs_of_pos hh] at h1
    have h2 : ensembleDiam (strangMid H h (dlmCFlow H κ h U₀ n)) < β ^ (ε / 2) :=
      (mem_ensembleBall_iff).mp (hballV n)
    exact mem_closedEnsembleBall_iff.mpr (h1.trans (add_le_add h2.le le_rfl))
  exact ⟨hballV, dlmCFlow_asymptotic_state_locking hH hsum hκ hh
    (hβ_lt_16.trans one_div_sixteen_lt_betaOne) hα₀ hα_lt hU₀ hballU⟩

end Theorem63

/-! ### Diagonal `d = 2, N = 2` Exact Flow, Witness & Theorem 6.9(ii) Disproof -/

section DiagonalWitnessAndDisproof

open scoped Matrix.Norms.Frobenius

private theorem fin2_eq (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private theorem ensembleDiam_fin2 {d : ℕ} (U : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    ensembleDiam U = frobNorm (U 0 - U 1) := by
  refine le_antisymm ?_ (frobNorm_sub_le_ensembleDiam U 0 1)
  rw [ensembleDiam_le_iff]
  intro a b
  rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
  · simp
  · exact le_rfl
  · rw [frobNorm_sub_rev]
  · simp

private theorem frobNorm_diagonal_fin2_sq (a b : ℂ) :
    frobNorm (Matrix.diagonal ![a, b]) ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [frobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [← Complex.normSq_eq_norm_sq a, ← Complex.normSq_eq_norm_sq b,
    Complex.normSq_apply a, Complex.normSq_apply b]
  ring

private theorem sqrt_eight_lt_three : Real.sqrt 8 < 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem le_sin_two_mul {φ : ℝ} (h0 : 0 ≤ φ) (h1 : 2 * φ ≤ 1) :
    φ ≤ Real.sin (2 * φ) := by
  rcases eq_or_lt_of_le (by linarith : 0 ≤ 2 * φ) with heq | hpos
  · have hφ : φ = 0 := by linarith
    simp [hφ]
  · have hsub := Real.sin_gt_sub_cube hpos
    have hsq : (2 * φ) ^ 2 ≤ 1 := by nlinarith
    have hcube : (2 * φ) ^ 3 ≤ 2 * φ := by nlinarith
    linarith

private theorem exp_neg_I_sub_exp_I (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) - Complex.exp (Complex.I * (θ : ℂ)) =
      -(2 : ℂ) * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin,
    show -(Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I by ring,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

private theorem smul_diagonal_fin2 (c a b : ℂ) :
    c • Matrix.diagonal ![a, b] = Matrix.diagonal ![c * a, c * b] := by
  rw [← Matrix.diagonal_smul]
  congr 1; ext i; rcases fin2_eq i with rfl | rfl <;> simp

private theorem exp_diagonal_fin2 (a b : ℂ) :
    NormedSpace.exp (Matrix.diagonal ![a, b]) =
      Matrix.diagonal ![Complex.exp a, Complex.exp b] := by
  rw [Matrix.exp_diagonal]
  congr 1; ext i; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rcases fin2_eq i with rfl | rfl <;> simp

private theorem diag2_neg_eq (x : ℝ) :
    Matrix.diagonal ![-(x : ℂ), (x : ℂ)] =
      Matrix.diagonal ![((-x : ℝ) : ℂ), -((-x : ℝ) : ℂ)] := by simp

private theorem diag2_skew_neg_eq (x : ℝ) :
    Matrix.diagonal ![-(Complex.I * (x : ℂ)), Complex.I * (x : ℂ)] =
      Matrix.diagonal ![Complex.I * ((-x : ℝ) : ℂ), -(Complex.I * ((-x : ℝ) : ℂ))] := by simp

/-- Diagonal `2 × 2` zero-sum Hamiltonian family `H₀ = diag(ω, -ω)`, `H₁ = diag(-ω, ω)`. -/
def diag2Hamiltonian (ω : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.diagonal ![(ω : ℂ), -(ω : ℂ)], Matrix.diagonal ![-(ω : ℂ), (ω : ℂ)]]

theorem diag2Hamiltonian_def (ω : ℝ) :
    diag2Hamiltonian ω =
      ![Matrix.diagonal ![(ω : ℂ), -(ω : ℂ)], Matrix.diagonal ![-(ω : ℂ), (ω : ℂ)]] := by rfl

@[simp] theorem diag2Hamiltonian_zero (ω : ℝ) :
    diag2Hamiltonian ω 0 = Matrix.diagonal ![(ω : ℂ), -(ω : ℂ)] := by rfl

@[simp] theorem diag2Hamiltonian_one (ω : ℝ) :
    diag2Hamiltonian ω 1 = Matrix.diagonal ![-(ω : ℂ), (ω : ℂ)] := by rfl

/-- Each `diag2Hamiltonian ω k` is Hermitian. -/
theorem isHermitian_diag2Hamiltonian (ω : ℝ) (k : Fin 2) :
    (diag2Hamiltonian ω k).IsHermitian := by
  rcases fin2_eq k with rfl | rfl <;>
    · ext a b; rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;> simp

/-- `diag2Hamiltonian ω` has zero sum `H₀ + H₁ = 0`. -/
theorem sum_diag2Hamiltonian_eq_zero (ω : ℝ) : ∑ k : Fin 2, diag2Hamiltonian ω k = 0 := by
  rw [Fin.sum_univ_two]
  ext a b; rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;> simp

/-- Ensemble diameter of `diag2Hamiltonian ω` equals `\sqrt{8} |ω|`. -/
theorem ensembleDiam_diag2Hamiltonian (ω : ℝ) :
    ensembleDiam (diag2Hamiltonian ω) = Real.sqrt 8 * |ω| := by
  rw [ensembleDiam_fin2]
  have hdiff : diag2Hamiltonian ω 0 - diag2Hamiltonian ω 1 =
      Matrix.diagonal ![((2 * ω : ℝ) : ℂ), -((2 * ω : ℝ) : ℂ)] := by
    ext a b
    rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;> simp <;> ring
  have hsq : frobNorm (diag2Hamiltonian ω 0 - diag2Hamiltonian ω 1) ^ 2 =
      (Real.sqrt 8 * |ω|) ^ 2 := by
    rw [hdiff, frobNorm_diagonal_fin2_sq, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      mul_pow (Real.sqrt 8), Real.sq_sqrt (by norm_num), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  exact (sq_eq_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 8) (abs_nonneg ω))).mp hsq

/-- Diagonal `2 × 2` unitary phase matrix `\mathrm{diag}(e^{-\mathrm{i} θ}, e^{\mathrm{i} θ})`. -/
noncomputable def diag2Unit (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal
    ![Complex.exp (-(Complex.I * (θ : ℂ))), Complex.exp (Complex.I * (θ : ℂ))]

theorem diag2Unit_def (θ : ℝ) :
    diag2Unit θ = Matrix.diagonal
      ![Complex.exp (-(Complex.I * (θ : ℂ))), Complex.exp (Complex.I * (θ : ℂ))] := by rfl

@[simp] theorem diag2Unit_apply_zero_zero (θ : ℝ) :
    diag2Unit θ 0 0 = Complex.exp (-(Complex.I * (θ : ℂ))) := by rfl

@[simp] theorem diag2Unit_apply_one_one (θ : ℝ) :
    diag2Unit θ 1 1 = Complex.exp (Complex.I * (θ : ℂ)) := by rfl

@[simp] theorem diag2Unit_apply_zero_one (θ : ℝ) : diag2Unit θ 0 1 = 0 := by rfl

@[simp] theorem diag2Unit_apply_one_zero (θ : ℝ) : diag2Unit θ 1 0 = 0 := by rfl

/-- `diag2Unit θ` belongs to `\mathbf{U}(2)`. -/
theorem diag2Unit_mem_unitaryGroup (θ : ℝ) :
    diag2Unit θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, diag2Unit_def, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
  rcases fin2_eq i with rfl | rfl <;> simp [← Complex.exp_conj, ← Complex.exp_add]

private theorem diag2Unit_mul (θ ψ : ℝ) : diag2Unit θ * diag2Unit ψ = diag2Unit (θ + ψ) := by
  rw [diag2Unit_def, diag2Unit_def, diag2Unit_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; rcases fin2_eq i with rfl | rfl <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_add]
      congr 1; push_cast; ring

private theorem diag2Unit_conjTranspose (θ : ℝ) : (diag2Unit θ)ᴴ = diag2Unit (-θ) := by
  rw [diag2Unit_def, diag2Unit_def, Matrix.diagonal_conjTranspose]
  congr 1; ext i; rcases fin2_eq i with rfl | rfl <;>
    · simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
        ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring

private theorem diag2Unit_zero : diag2Unit 0 = 1 := by
  rw [diag2Unit_def]; simp [← Matrix.diagonal_one]

/-- Symmetric `2`-agent diagonal ensemble `[diag2Unit φ, diag2Unit (-φ)]`. -/
noncomputable def diag2Ensemble (φ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![diag2Unit φ, diag2Unit (-φ)]

theorem diag2Ensemble_def (φ : ℝ) :
    diag2Ensemble φ = ![diag2Unit φ, diag2Unit (-φ)] := by rfl

@[simp] theorem diag2Ensemble_zero (φ : ℝ) : diag2Ensemble φ 0 = diag2Unit φ := by rfl

@[simp] theorem diag2Ensemble_one (φ : ℝ) : diag2Ensemble φ 1 = diag2Unit (-φ) := by rfl

/-- Every agent in `diag2Ensemble φ` belongs to `\mathbf{U}(2)`. -/
theorem diag2Ensemble_mem_unitaryGroup (φ : ℝ) (k : Fin 2) :
    diag2Ensemble φ k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rcases fin2_eq k with rfl | rfl <;> simp [diag2Unit_mem_unitaryGroup]

/-- Ensemble diameter of `diag2Ensemble φ` equals `\sqrt{8} |\sin φ|`. -/
theorem ensembleDiam_diag2Ensemble (φ : ℝ) :
    ensembleDiam (diag2Ensemble φ) = Real.sqrt 8 * |Real.sin φ| := by
  rw [ensembleDiam_fin2]
  have hdiff : diag2Ensemble φ 0 - diag2Ensemble φ 1 =
      Matrix.diagonal ![-(2 : ℂ) * Complex.I * (Real.sin φ : ℂ),
        (2 : ℂ) * Complex.I * (Real.sin φ : ℂ)] := by
    ext a b
    rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
    · simp only [diag2Ensemble_zero, diag2Ensemble_one, Matrix.sub_apply, diag2Unit_apply_zero_zero,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Complex.ofReal_neg, mul_neg, neg_neg]
      exact exp_neg_I_sub_exp_I φ
    · simp
    · simp
    · simp only [diag2Ensemble_zero, diag2Ensemble_one, Matrix.sub_apply, diag2Unit_apply_one_one,
        Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_neg,
        mul_neg]
      rw [← neg_sub, exp_neg_I_sub_exp_I φ]; ring
  have hsq : frobNorm (diag2Ensemble φ 0 - diag2Ensemble φ 1) ^ 2 =
      (Real.sqrt 8 * |Real.sin φ|) ^ 2 := by
    rw [hdiff, frobNorm_diagonal_fin2_sq]
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow (Real.sqrt 8), Real.sq_sqrt (by norm_num)]
    ring
  exact (sq_eq_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 8) (abs_nonneg _))).mp hsq

/-- Phase update `φ ↦ φ + ω h - (κ h / 2) \sin(2 φ)` for the diagonal `d = 2, N = 2` flow. -/
noncomputable def diag2PhaseStep (ω κ h φ : ℝ) : ℝ :=
  φ + ω * h - (κ * h / 2) * Real.sin (2 * φ)

theorem diag2PhaseStep_def (ω κ h φ : ℝ) :
    diag2PhaseStep ω κ h φ = φ + ω * h - (κ * h / 2) * Real.sin (2 * φ) := by rfl

/-- Angle recurrence `diag2Angle ω κ h φ₀ n` starting at `φ₀`. -/
noncomputable def diag2Angle (ω κ h φ₀ : ℝ) : ℕ → ℝ
  | 0 => φ₀
  | n + 1 => diag2PhaseStep ω κ h (diag2Angle ω κ h φ₀ n)

@[simp] theorem diag2Angle_zero (ω κ h φ₀ : ℝ) : diag2Angle ω κ h φ₀ 0 = φ₀ := by rfl

@[simp] theorem diag2Angle_succ (ω κ h φ₀ : ℝ) (n : ℕ) :
    diag2Angle ω κ h φ₀ (n + 1) = diag2PhaseStep ω κ h (diag2Angle ω κ h φ₀ n) := by rfl

/-- Swap matrix `L = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathbf{U}(2)`. -/
def diag2Swap : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, (1 : ℂ)], ![1, 0]]

theorem diag2Swap_def : diag2Swap = Matrix.of ![![0, (1 : ℂ)], ![1, 0]] := by rfl

@[simp]
theorem diag2Swap_conjTranspose : diag2Swapᴴ = diag2Swap := by
  ext a b; rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
    simp [diag2Swap_def]

/-- `diag2Swap` belongs to `\mathbf{U}(2)`. -/
theorem diag2Swap_mem_unitaryGroup : diag2Swap ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b; rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
    simp [diag2Swap_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

private theorem skewCoupling_diag2Ensemble (φ : ℝ) :
    skewCoupling (diag2Ensemble φ) 0 =
        Matrix.diagonal ![Complex.I * ((Real.sin (2 * φ) / 2 : ℝ) : ℂ),
          -(Complex.I * ((Real.sin (2 * φ) / 2 : ℝ) : ℂ))] ∧
      skewCoupling (diag2Ensemble φ) 1 =
        Matrix.diagonal ![-(Complex.I * ((Real.sin (2 * φ) / 2 : ℝ) : ℂ)),
          Complex.I * ((Real.sin (2 * φ) / 2 : ℝ) : ℂ)] := by
  have hprod : diag2Unit (-φ) * (diag2Unit φ)ᴴ - diag2Unit φ * (diag2Unit (-φ))ᴴ =
      Matrix.diagonal ![(2 : ℂ) * Complex.I * (Real.sin (2 * φ) : ℂ),
        -((2 : ℂ) * Complex.I * (Real.sin (2 * φ) : ℂ))] := by
    rw [diag2Unit_conjTranspose φ, diag2Unit_conjTranspose (-φ), diag2Unit_mul, diag2Unit_mul,
      show -φ + -φ = -(2 * φ) by ring, show φ + -(-φ) = 2 * φ by ring]
    ext a b; rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
    · simp only [Matrix.sub_apply, diag2Unit_apply_zero_zero, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero, Complex.ofReal_neg, mul_neg, neg_neg]
      rw [← neg_sub, exp_neg_I_sub_exp_I (2 * φ)]; ring
    · simp
    · simp
    · simp only [Matrix.sub_apply, diag2Unit_apply_one_one, Matrix.diagonal_apply_eq,
        Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_neg, mul_neg]
      rw [exp_neg_I_sub_exp_I (2 * φ)]; ring
  constructor
  · rw [skewCoupling_eq_sum, Fin.sum_univ_two]
    simp only [diag2Ensemble_zero, diag2Ensemble_one, sub_self, zero_add, hprod]
    rw [smul_diagonal_fin2]
    congr 1; ext i; rcases fin2_eq i with rfl | rfl <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
  · rw [skewCoupling_eq_sum, Fin.sum_univ_two]
    simp only [diag2Ensemble_zero, diag2Ensemble_one, sub_self, add_zero]
    rw [show diag2Unit φ * (diag2Unit (-φ))ᴴ - diag2Unit (-φ) * (diag2Unit φ)ᴴ =
      -(diag2Unit (-φ) * (diag2Unit φ)ᴴ - diag2Unit φ * (diag2Unit (-φ))ᴴ) by abel, hprod,
      ← neg_one_smul ℂ, smul_diagonal_fin2, smul_diagonal_fin2]
    congr 1; ext i; rcases fin2_eq i with rfl | rfl <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring

private theorem exp_diag2Skew (θ : ℝ) :
    NormedSpace.exp (Matrix.diagonal ![-(Complex.I * (θ : ℂ)), Complex.I * (θ : ℂ)]) =
      diag2Unit θ := by
  rw [exp_diagonal_fin2, diag2Unit_def]

private theorem exp_neg_I_smul_diag2 (r ω : ℝ) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • Matrix.diagonal ![(ω : ℂ), -(ω : ℂ)]) =
      diag2Unit (r * ω) := by
  rw [smul_diagonal_fin2, ← exp_diag2Skew (r * ω)]
  congr 1; congr 1; ext i; rcases fin2_eq i with rfl | rfl <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring

private theorem exp_beta_smul_diag2_skew (β s : ℝ) :
    NormedSpace.exp ((β : ℂ) •
        Matrix.diagonal ![Complex.I * (s : ℂ), -(Complex.I * (s : ℂ))]) =
      diag2Unit (-(β * s)) := by
  rw [smul_diagonal_fin2, ← exp_diag2Skew (-(β * s))]
  congr 1; congr 1; ext i; rcases fin2_eq i with rfl | rfl <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring

/-- Exact one-step formula for `dlmCStep` on `diag2Ensemble`. -/
theorem dlmCStep_diag2Ensemble (ω κ h φ : ℝ) :
    dlmCStep (diag2Hamiltonian ω) κ h (diag2Ensemble φ) =
      diag2Ensemble (diag2PhaseStep ω κ h φ) := by
  have hΔ := skewCoupling_diag2Ensemble φ
  funext k; rcases fin2_eq k with rfl | rfl
  · simp only [dlmCStep_def, diag2Hamiltonian_zero, hΔ.1, diag2Ensemble_zero, diag2PhaseStep_def]
    rw [exp_neg_I_smul_diag2, exp_beta_smul_diag2_skew, diag2Unit_mul, diag2Unit_mul,
      diag2Unit_mul]
    congr 1; ring
  · simp only [dlmCStep_def, diag2Hamiltonian_one, hΔ.2, diag2Ensemble_one, diag2PhaseStep_def]
    rw [diag2_neg_eq ω, diag2_skew_neg_eq (Real.sin (2 * φ) / 2), exp_neg_I_smul_diag2,
      exp_beta_smul_diag2_skew, diag2Unit_mul, diag2Unit_mul, diag2Unit_mul]
    congr 1; ring

/-- Exact one-step formula for `dlmBStep` on `diag2Ensemble`. -/
theorem dlmBStep_diag2Ensemble (ω κ h φ : ℝ) :
    dlmBStep (diag2Hamiltonian ω) κ h (diag2Ensemble φ) =
      diag2Ensemble (diag2PhaseStep ω κ h φ) := by
  have hΔ := skewCoupling_diag2Ensemble φ
  funext k; rcases fin2_eq k with rfl | rfl
  · simp only [dlmBStep_def, diag2Hamiltonian_zero, hΔ.1, diag2Ensemble_zero, diag2PhaseStep_def]
    rw [exp_neg_I_smul_diag2, exp_beta_smul_diag2_skew, diag2Unit_mul, diag2Unit_mul]
    congr 1; ring
  · simp only [dlmBStep_def, diag2Hamiltonian_one, hΔ.2, diag2Ensemble_one, diag2PhaseStep_def]
    rw [diag2_neg_eq ω, diag2_skew_neg_eq (Real.sin (2 * φ) / 2), exp_neg_I_smul_diag2,
      exp_beta_smul_diag2_skew, diag2Unit_mul, diag2Unit_mul]
    congr 1; ring

/-- Exact trajectory formula for `dlmCFlow` starting at `diag2Ensemble φ₀`. -/
theorem dlmCFlow_diag2Ensemble (ω κ h φ₀ : ℝ) (n : ℕ) :
    dlmCFlow (diag2Hamiltonian ω) κ h (diag2Ensemble φ₀) n =
      diag2Ensemble (diag2Angle ω κ h φ₀ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [dlmCFlow_succ, ih, dlmCStep_diag2Ensemble, diag2Angle_succ]

/-- Exact trajectory formula for `dlmBFlow` starting at `diag2Ensemble φ₀`. -/
theorem dlmBFlow_diag2Ensemble (ω κ h φ₀ : ℝ) (n : ℕ) :
    dlmBFlow (diag2Hamiltonian ω) κ h (diag2Ensemble φ₀) n =
      diag2Ensemble (diag2Angle ω κ h φ₀ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [dlmBFlow_succ, ih, dlmBStep_diag2Ensemble, diag2Angle_succ]

/-- Model B and Model C coincide identically on the diagonal `d = 2, N = 2` flow starting at
`diag2Ensemble φ₀`. -/
theorem dlmCFlow_diag2_eq_dlmBFlow (ω κ h φ₀ : ℝ) (n : ℕ) :
    dlmCFlow (diag2Hamiltonian ω) κ h (diag2Ensemble φ₀) n =
      dlmBFlow (diag2Hamiltonian ω) κ h (diag2Ensemble φ₀) n := by
  rw [dlmCFlow_diag2Ensemble, dlmBFlow_diag2Ensemble]

/-- Model B and Model C coincide on any unitary right-translation of `diag2Ensemble φ₀`. -/
theorem dlmCFlow_diag2_mul_eq_dlmBFlow (ω κ h φ₀ : ℝ) {L : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : L ∈ Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ) :
    dlmCFlow (diag2Hamiltonian ω) κ h (fun k ↦ diag2Ensemble φ₀ k * L) n =
      dlmBFlow (diag2Hamiltonian ω) κ h (fun k ↦ diag2Ensemble φ₀ k * L) n := by
  funext k
  rw [dlmCFlow_mul_unitary _ κ h (diag2Ensemble φ₀) hL n k,
    dlmBFlow_mul_unitary _ κ h (diag2Ensemble φ₀) hL n k, dlmCFlow_diag2_eq_dlmBFlow]

/-- Invariant interval `[0, 2 ω / κ]` for `diag2Angle ω κ h φ₀ n`. -/
theorem diag2Angle_mem_Icc {ω κ h φ₀ : ℝ} (hκ : 0 < κ) (hh : 0 ≤ h) (hβ : κ * h ≤ 1)
    (hω : 0 ≤ ω) (hω_le : 2 * ω / κ ≤ 1 / 2) (hφ₀ : 0 ≤ φ₀) (hφ_le : φ₀ ≤ 2 * ω / κ)
    (n : ℕ) :
    0 ≤ diag2Angle ω κ h φ₀ n ∧ diag2Angle ω κ h φ₀ n ≤ 2 * ω / κ := by
  induction n with
  | zero => exact ⟨hφ₀, hφ_le⟩
  | succ k ih =>
    rcases ih with ⟨hk0, hk_le⟩
    rw [diag2Angle_succ, diag2PhaseStep_def]
    have hsin_le : Real.sin (2 * diag2Angle ω κ h φ₀ k) ≤ 2 * diag2Angle ω κ h φ₀ k :=
      Real.sin_le (by linarith)
    have hsin_ge := le_sin_two_mul hk0 (by linarith)
    have hβ_nonneg : 0 ≤ κ * h := mul_nonneg hκ.le hh
    have hsin_mul : (κ * h / 2) * Real.sin (2 * diag2Angle ω κ h φ₀ k) ≤
        (κ * h) * diag2Angle ω κ h φ₀ k := by nlinarith
    have h2 : (1 - κ * h / 2) * diag2Angle ω κ h φ₀ k + ω * h ≤
        (1 - κ * h / 2) * (2 * ω / κ) + ω * h := by nlinarith
    have h3 : (1 - κ * h / 2) * (2 * ω / κ) + ω * h = 2 * ω / κ := by
      field_simp [hκ.ne']; ring
    exact ⟨by nlinarith, by nlinarith⟩

/-- Strictly positive lower bound `ω * h ≤ diag2Angle ω κ h φ₀ n` for all `n ≥ 1`. -/
theorem diag2Angle_ge_of_pos {ω κ h φ₀ : ℝ} (hκ : 0 < κ) (hh : 0 ≤ h) (hβ : κ * h ≤ 1)
    (hω : 0 ≤ ω) (hω_le : 2 * ω / κ ≤ 1 / 2) (hφ₀ : 0 ≤ φ₀) (hφ_le : φ₀ ≤ 2 * ω / κ)
    {n : ℕ} (hn : 1 ≤ n) :
    ω * h ≤ diag2Angle ω κ h φ₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk := (diag2Angle_mem_Icc hκ hh hβ hω hω_le hφ₀ hφ_le k).1
  rw [diag2Angle_succ, diag2PhaseStep_def]
  have hsin_le : Real.sin (2 * diag2Angle ω κ h φ₀ k) ≤ 2 * diag2Angle ω κ h φ₀ k :=
    Real.sin_le (by linarith)
  have hβ_nonneg : 0 ≤ κ * h := mul_nonneg hκ.le hh
  nlinarith

private theorem ensembleDiam_mul_diag2Swap (U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    ensembleDiam (fun k ↦ U k * diag2Swap) = ensembleDiam U := by
  rw [ensembleDiam_fin2, ensembleDiam_fin2, ← Matrix.sub_mul,
    frobNorm_mul_unitary diag2Swap_mem_unitaryGroup]

private theorem dlmCFlow_diag2_mem_ball {ω κ h α φ₀ : ℝ} (hκ : 0 < κ) (hh : 0 ≤ h)
    (hβ : κ * h ≤ 1) (hω : 0 ≤ ω) (hω_le : 2 * ω / κ ≤ 1 / 2) (hφ₀ : 0 ≤ φ₀)
    (hφ_le : φ₀ ≤ 2 * ω / κ) (hα : 3 * (2 * ω / κ) ≤ α) (n : ℕ) :
    dlmCFlow (diag2Hamiltonian ω) κ h (diag2Ensemble φ₀) n ∈ closedEnsembleBall α := by
  rw [mem_closedEnsembleBall_iff, dlmCFlow_diag2Ensemble, ensembleDiam_diag2Ensemble]
  have hbd := diag2Angle_mem_Icc hκ hh hβ hω hω_le hφ₀ hφ_le n
  have habs : |Real.sin (diag2Angle ω κ h φ₀ n)| ≤ diag2Angle ω κ h φ₀ n := by
    simpa [abs_of_nonneg hbd.1] using Real.abs_sin_le_abs (x := diag2Angle ω κ h φ₀ n)
  have hdiam : Real.sqrt 8 * |Real.sin (diag2Angle ω κ h φ₀ n)| ≤ 3 * (2 * ω / κ) :=
    (mul_le_mul sqrt_eight_lt_three.le habs (abs_nonneg _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hbd.2 (by norm_num))
  linarith

private theorem diag2Ensemble_mul_diag2Swap_diff_entry (φ : ℝ) :
    (diag2Ensemble φ 0 * (diag2Ensemble φ 0 * diag2Swap)ᴴ -
        diag2Ensemble φ 1 * (diag2Ensemble φ 1 * diag2Swap)ᴴ) 0 1 =
      -(2 : ℂ) * Complex.I * (Real.sin (2 * φ) : ℂ) := by
  rw [diag2Ensemble_zero, diag2Ensemble_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    diag2Swap_conjTranspose, diag2Unit_conjTranspose, diag2Unit_conjTranspose]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, diag2Swap_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, diag2Unit_apply_zero_zero, diag2Unit_apply_one_one,
    diag2Unit_apply_zero_one]
  simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, Complex.ofReal_neg,
    mul_neg, neg_neg, ← Complex.exp_add]
  rw [show -(Complex.I * (φ : ℂ)) + -(Complex.I * (φ : ℂ)) =
      -(Complex.I * ((2 * φ : ℝ) : ℂ)) by push_cast; ring,
    show Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) =
      Complex.I * ((2 * φ : ℝ) : ℂ) by push_cast; ring]
  exact exp_neg_I_sub_exp_I (2 * φ)

private theorem dlmCFlow_diag2_swap_mem_ball {ω κ h α φ₀ : ℝ} (hκ : 0 < κ) (hh : 0 ≤ h)
    (hβ : κ * h ≤ 1) (hω : 0 ≤ ω) (hω_le : 2 * ω / κ ≤ 1 / 2) (hφ₀ : 0 ≤ φ₀)
    (hφ_le : φ₀ ≤ 2 * ω / κ) (hα : 3 * (2 * ω / κ) ≤ α) (n : ℕ) :
    dlmCFlow (diag2Hamiltonian ω) κ h (fun k ↦ diag2Ensemble φ₀ k * diag2Swap) n ∈
      closedEnsembleBall α := by
  rw [mem_closedEnsembleBall_iff]
  have hrew : dlmCFlow (diag2Hamiltonian ω) κ h (fun k ↦ diag2Ensemble φ₀ k * diag2Swap) n =
      fun k ↦ dlmCFlow (diag2Hamiltonian ω) κ h (diag2Ensemble φ₀) n k * diag2Swap :=
    funext fun k ↦ dlmCFlow_mul_unitary (diag2Hamiltonian ω) κ h (diag2Ensemble φ₀)
      diag2Swap_mem_unitaryGroup n k
  rw [hrew, ensembleDiam_mul_diag2Swap]
  exact (mem_closedEnsembleBall_iff).mp
    (dlmCFlow_diag2_mem_ball hκ hh hβ hω hω_le hφ₀ hφ_le hα n)

/-- Concrete non-degenerate, non-abelian `d = 2, N = 2` non-vacuity witness satisfying all
hypotheses and repaired conclusions of Theorem 6.9(i)–(iii). -/
theorem exists_dlmCFlow_thm63_witness :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (κ h α : ℝ)
      (U₀ Utilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, (H k).IsHermitian) ∧ ∑ k : Fin 2, H k = 0 ∧
      0 < κ ∧ 0 < h ∧ κ * h < betaOne ∧
      0 < ensembleDiam H ∧ H 0 * Utilde₀ 0 ≠ Utilde₀ 0 * H 0 ∧
      0 < α ∧ α < mFn (κ * h) - 2 * (ensembleDiam H / κ) ∧
      (∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      0 < ensembleDiam U₀ ∧ 0 < relPosDist U₀ Utilde₀ ∧
      (∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α) ∧
      (∀ n : ℕ, dlmCFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) ∧
      (∃ C ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
        relPosDist (dlmCFlow H κ h U₀ n) (dlmCFlow H κ h Utilde₀ n) ≤
          C ^ n * relPosDist U₀ Utilde₀) ∧
      (∃ LInf ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∀ i : Fin 2,
        Tendsto (fun n ↦ (dlmCFlow H κ h U₀ n i)ᴴ * dlmCFlow H κ h Utilde₀ n i)
          atTop (𝓝 LInf)) ∧
      ExhibitsDiscreteStateLocking (dlmCFlow H κ h U₀) := by
  let ω : ℝ := 1 / 128; let κ : ℝ := 1; let h : ℝ := 1 / 16; let α : ℝ := 1 / 16
  let H := diag2Hamiltonian ω; let U₀ := diag2Ensemble ω
  let Utilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ diag2Ensemble 0 k * diag2Swap
  have hH := isHermitian_diag2Hamiltonian ω
  have hsum := sum_diag2Hamiltonian_eq_zero ω
  have hκ : 0 < κ := by norm_num
  have hh : 0 < h := by norm_num
  have hβ_one : κ * h < betaOne := by simpa [κ, h] using one_div_sixteen_lt_betaOne
  have hDH_eq : ensembleDiam H = Real.sqrt 8 * ω := by
    rw [ensembleDiam_diag2Hamiltonian, abs_of_pos (by norm_num : 0 < ω)]
  have hDH_pos : 0 < ensembleDiam H := by rw [hDH_eq]; positivity
  have hnoncomm : H 0 * Utilde₀ 0 ≠ Utilde₀ 0 * H 0 := by
    intro heq
    have h01 : (ω : ℂ) = -(ω : ℂ) := by
      simpa [H, Utilde₀, diag2Swap_def, Matrix.mul_apply, Fin.sum_univ_two] using
        congrFun (congrFun heq 0) 1
    have hre := congrArg Complex.re h01
    norm_num [ω] at hre
  have hm_ge : (21 / 96 : ℝ) ≤ mFn (κ * h) := by
    linarith [mFn_ge_one_third_sub (by norm_num : (0 : ℝ) ≤ κ * h) (by norm_num : κ * h ≤ 1 / 16)]
  have hα_lt : α < mFn (κ * h) - 2 * (ensembleDiam H / κ) := by
    have hDH_le : ensembleDiam H ≤ 3 * ω := by
      rw [hDH_eq]; exact mul_le_mul_of_nonneg_right sqrt_eight_lt_three.le (by norm_num [ω])
    have hdiv : ensembleDiam H / κ = ensembleDiam H := by simp [κ]
    dsimp only [α, ω] at hDH_le ⊢; linarith
  have hU₀ := diag2Ensemble_mem_unitaryGroup ω
  have hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦
    Submonoid.mul_mem _ (diag2Ensemble_mem_unitaryGroup 0 k) diag2Swap_mem_unitaryGroup
  have hω2 : ω < 2 := by norm_num [ω]
  have hsin_pos : 0 < Real.sin ω :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num [ω]) (by linarith [Real.two_le_pi])
  have hDU₀_pos : 0 < ensembleDiam U₀ := by
    rw [ensembleDiam_diag2Ensemble, abs_of_pos hsin_pos]; positivity
  have hrel_pos : 0 < relPosDist U₀ Utilde₀ := by
    have hne : U₀ 0 * (U₀ 1)ᴴ - Utilde₀ 0 * (Utilde₀ 1)ᴴ ≠ 0 := by
      intro hzero
      have h00 := congrFun (congrFun hzero 0) 0
      have hid : U₀ 0 * (U₀ 1)ᴴ - Utilde₀ 0 * (Utilde₀ 1)ᴴ = diag2Unit (2 * ω) - 1 := by
        dsimp only [U₀, Utilde₀]
        simp only [diag2Ensemble_zero, diag2Ensemble_one, Matrix.conjTranspose_mul,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc diag2Swap,
          mul_conjTranspose_self_of_unitary diag2Swap_mem_unitaryGroup, Matrix.one_mul,
          diag2Unit_conjTranspose, diag2Unit_conjTranspose, diag2Unit_mul, diag2Unit_mul,
          show ω + -(-ω) = 2 * ω by ring, show (0 : ℝ) + -(-0) = 0 by ring, diag2Unit_zero]
      rw [hid] at h00
      simp only [Matrix.sub_apply, diag2Unit_apply_zero_zero, Matrix.one_apply_eq,
        Matrix.zero_apply] at h00
      have him := congrArg Complex.im h00
      rw [show -(Complex.I * ((2 * ω : ℝ) : ℂ)) = ((-(2 * ω) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I] at him
      have hsin2 : 0 < Real.sin (2 * ω) := Real.sin_pos_of_pos_of_lt_pi
        (by norm_num [ω]) ((by norm_num [ω] : 2 * ω < 2).trans_le Real.two_le_pi)
      simp only [Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im,
        Complex.zero_im, Real.sin_neg, mul_zero, add_zero, mul_one, sub_zero] at him
      linarith
    have hfrob : 0 < frobNorm (U₀ 0 * (U₀ 1)ᴴ - Utilde₀ 0 * (Utilde₀ 1)ᴴ) :=
      lt_of_le_of_ne (frobNorm_nonneg _) (fun h0 ↦ hne (frobNorm_eq_zero.mp h0.symm))
    exact hfrob.trans_le (frobNorm_relPos_le_relPosDist U₀ Utilde₀ 0 1)
  have hballU : ∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α :=
    dlmCFlow_diag2_mem_ball hκ hh.le (by norm_num [κ, h]) (by norm_num [ω])
      (by norm_num [ω, κ]) (by norm_num [ω]) (by norm_num [ω, κ]) (by norm_num [ω, κ, α])
  have hballUtilde : ∀ n : ℕ, dlmCFlow H κ h Utilde₀ n ∈ closedEnsembleBall α :=
    dlmCFlow_diag2_swap_mem_ball hκ hh.le (by norm_num [κ, h]) (by norm_num [ω])
      (by norm_num [ω, κ]) le_rfl (by norm_num [ω, κ]) (by norm_num [ω, κ, α])
  obtain ⟨hC_mem, hrate⟩ := dlmCFlow_relPosDist_le hH hsum hκ hh hβ_one (by norm_num [α]) hα_lt
    hU₀ hUtilde₀ hballU hballUtilde
  exact ⟨H, κ, h, α, U₀, Utilde₀, hH, hsum, hκ, hh, hβ_one, hDH_pos, hnoncomm,
    by norm_num [α], hα_lt, hU₀, hUtilde₀, hDU₀_pos, hrel_pos, hballU, hballUtilde,
    ⟨_, hC_mem, hrate⟩, dlmCFlow_exists_conjTranspose_mul_limit hH hsum hκ hh hβ_one
      (by norm_num [α]) hα_lt hU₀ hUtilde₀ hballU hballUtilde,
    (dlmCFlow_asymptotic_state_locking hH hsum hκ hh hβ_one (by norm_num [α]) hα_lt hU₀
      hballU).1⟩

/-- **Disproof of literal Theorem 6.9(ii)** (`\label{T6.3}`, `main.tex:1644-1645`): for every
asymptotic regime `C > 0`, `ε > 0`, `βStar > 0`, there exists a `d = 2, N = 2` system satisfying
ALL standing and local hypotheses of Proposition 6.8 and Theorem 6.9 (including
`0 < κ * h < βStar`, `0 < D(H)/κ ≤ C (κ h)^{1+ε}`, `\sum H_k = 0`,
`0 < α < M(κ h) - 2 D(H)/κ`, `strangMid` ball membership, and `\mathcal{U}(n),
\tilde{\mathcal{U}}(n) \in \overline{\mathcal{B}(\alpha)}` for all `n`) for which no matrix
`L^\infty` can be the common limit of `U_i(n) \tilde U_i(n)^\dag` for all `i`. -/
theorem dlmCFlow_literal_leftQuotient_false :
    ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ βStar > (0 : ℝ),
      ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (κ h α : ℝ)
        (U₀ Utilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ k, (H k).IsHermitian) ∧
        ∑ k : Fin 2, H k = 0 ∧
        0 < κ ∧ 0 < h ∧ κ * h < βStar ∧ κ * h < betaOne ∧
        0 < ensembleDiam H / κ ∧
        ensembleDiam H / κ ≤ C * (κ * h) ^ (1 + ε) ∧
        0 < α ∧ α < mFn (κ * h) - 2 * (ensembleDiam H / κ) ∧
        (∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        (∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        U₀ ∈ closedEnsembleBall α ∧
        Utilde₀ ∈ closedEnsembleBall α ∧
        strangMid H h U₀ ∈ ensembleBall ((κ * h) ^ (ε / 2)) ∧
        strangMid H h Utilde₀ ∈ ensembleBall ((κ * h) ^ (ε / 2)) ∧
        (∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α) ∧
        (∀ n : ℕ, dlmCFlow H κ h Utilde₀ n ∈ closedEnsembleBall α) ∧
        ¬ ∃ LInf : Matrix (Fin 2) (Fin 2) ℂ, ∀ i : Fin 2,
          Tendsto (fun n ↦ dlmCFlow H κ h U₀ n i * (dlmCFlow H κ h Utilde₀ n i)ᴴ)
            atTop (𝓝 LInf) := by
  intro C hC ε _ βStar hβStar
  let κ : ℝ := 1; let h : ℝ := min (1 / 16) (βStar / 2); let β : ℝ := κ * h
  have hh_pos : 0 < h := lt_min (by norm_num) (half_pos hβStar)
  have hh_le : h ≤ 1 / 16 := min_le_left _ _
  have hh_lt_βStar : h < βStar := (min_le_right _ _).trans_lt (half_lt_self hβStar)
  have hβ_eq : β = h := one_mul h
  have hβ_pos : 0 < β := by rw [hβ_eq]; exact hh_pos
  have hβ_le : β ≤ 1 / 16 := by rw [hβ_eq]; exact hh_le
  let ω : ℝ := (1 / 128) * min (min 1 (C * β ^ (1 + ε))) (β ^ (ε / 2))
  have hω_pos : 0 < ω := by
    have h1 : 0 < C * β ^ (1 + ε) := mul_pos hC (Real.rpow_pos_of_pos hβ_pos _)
    have h2 : 0 < β ^ (ε / 2) := Real.rpow_pos_of_pos hβ_pos _
    positivity
  have hω_le_one : ω ≤ 1 / 128 := by
    dsimp only [ω]
    linarith [min_le_left (min (1 : ℝ) (C * β ^ (1 + ε))) (β ^ (ε / 2)),
      min_le_left (1 : ℝ) (C * β ^ (1 + ε))]
  have hω_le_C : ω ≤ (1 / 128) * (C * β ^ (1 + ε)) := by
    dsimp only [ω]
    linarith [min_le_left (min (1 : ℝ) (C * β ^ (1 + ε))) (β ^ (ε / 2)),
      min_le_right (1 : ℝ) (C * β ^ (1 + ε))]
  have hω_le_pow : ω ≤ (1 / 128) * β ^ (ε / 2) := by
    dsimp only [ω]; linarith [min_le_right (min (1 : ℝ) (C * β ^ (1 + ε))) (β ^ (ε / 2))]
  let α : ℝ := 1 / 16; let H := diag2Hamiltonian ω; let U₀ := diag2Ensemble 0
  let Utilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ diag2Ensemble 0 k * diag2Swap
  have hH := isHermitian_diag2Hamiltonian ω; have hsum := sum_diag2Hamiltonian_eq_zero ω
  have hκ : 0 < κ := by norm_num
  have hβ_one : β < betaOne := hβ_le.trans_lt one_div_sixteen_lt_betaOne
  have hDH_eq : ensembleDiam H = Real.sqrt 8 * ω := by
    rw [ensembleDiam_diag2Hamiltonian, abs_of_pos hω_pos]
  have hDH_div_pos : 0 < ensembleDiam H / κ := by
    rw [hDH_eq]; simp only [κ, div_one]; positivity
  have hDH_div_le : ensembleDiam H / κ ≤ C * β ^ (1 + ε) := by
    rw [hDH_eq]; simp only [κ, div_one]
    have hnn : 0 ≤ C * β ^ (1 + ε) := (mul_pos hC (Real.rpow_pos_of_pos hβ_pos _)).le
    have h3 : Real.sqrt 8 * ω ≤ 3 * ((1 / 128) * (C * β ^ (1 + ε))) :=
      mul_le_mul sqrt_eight_lt_three.le hω_le_C hω_pos.le (by norm_num)
    linarith
  have hm_ge : (21 / 96 : ℝ) ≤ mFn β := by linarith [mFn_ge_one_third_sub hβ_pos.le hβ_le]
  have hDH_div_le_3 : ensembleDiam H / κ ≤ 3 / 128 := by
    rw [hDH_eq]; simp only [κ, div_one]; nlinarith [sqrt_eight_lt_three]
  have hα_lt : α < mFn β - 2 * (ensembleDiam H / κ) := by dsimp only [α]; linarith
  have hU₀ := diag2Ensemble_mem_unitaryGroup 0
  have hUtilde₀ : ∀ k, Utilde₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦
    Submonoid.mul_mem _ (diag2Ensemble_mem_unitaryGroup 0 k) diag2Swap_mem_unitaryGroup
  have hDU₀_zero : ensembleDiam U₀ = 0 := by rw [ensembleDiam_diag2Ensemble]; simp
  have hDUtilde₀_zero : ensembleDiam Utilde₀ = 0 := by
    rw [show Utilde₀ = fun k ↦ U₀ k * diag2Swap from rfl, ensembleDiam_mul_diag2Swap, hDU₀_zero]
  have hstrang_ball : ∀ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ k, X k ∈ Matrix.unitaryGroup (Fin 2) ℂ) → ensembleDiam X = 0 →
      strangMid H h X ∈ ensembleBall (β ^ (ε / 2)) := fun X hX hDX ↦ by
    rw [mem_ensembleBall_iff]
    have h1 := ensembleDiam_strangMid_le hH h hX
    rw [abs_of_pos hh_pos, hDX, zero_add] at h1
    have hpow_pos : 0 < β ^ (ε / 2) := Real.rpow_pos_of_pos hβ_pos _
    have h2 : (h / 2) * ensembleDiam H ≤ (1 / 32) * (3 * ((1 / 128) * β ^ (ε / 2))) := by
      rw [hDH_eq]
      exact mul_le_mul (by linarith)
        (mul_le_mul sqrt_eight_lt_three.le hω_le_pow hω_pos.le (by norm_num))
        (by positivity) (by norm_num)
    linarith
  have hballU : ∀ n : ℕ, dlmCFlow H κ h U₀ n ∈ closedEnsembleBall α :=
    dlmCFlow_diag2_mem_ball hκ hh_pos.le (by linarith) hω_pos.le
      (by simp only [κ, div_one]; linarith) le_rfl (by simp only [κ, div_one]; linarith)
      (by dsimp only [α]; simp only [κ, div_one]; linarith)
  have hballUtilde : ∀ n : ℕ, dlmCFlow H κ h Utilde₀ n ∈ closedEnsembleBall α :=
    dlmCFlow_diag2_swap_mem_ball hκ hh_pos.le (by linarith) hω_pos.le
      (by simp only [κ, div_one]; linarith) le_rfl (by simp only [κ, div_one]; linarith)
      (by dsimp only [α]; simp only [κ, div_one]; linarith)
  refine ⟨H, κ, h, α, U₀, Utilde₀, hH, hsum, hκ, hh_pos,
    by rw [show κ * h = β from rfl, hβ_eq]; exact hh_lt_βStar, hβ_one,
    hDH_div_pos, hDH_div_le, by norm_num [α], hα_lt, hU₀, hUtilde₀,
    by simpa using hballU 0, by simpa using hballUtilde 0,
    hstrang_ball U₀ hU₀ hDU₀_zero, hstrang_ball Utilde₀ hUtilde₀ hDUtilde₀_zero,
    hballU, hballUtilde, ?_⟩
  rintro ⟨LInf, hLInf⟩
  have hdiff_tend : Tendsto (fun n ↦
      dlmCFlow H κ h U₀ n 0 * (dlmCFlow H κ h Utilde₀ n 0)ᴴ -
        dlmCFlow H κ h U₀ n 1 * (dlmCFlow H κ h Utilde₀ n 1)ᴴ) atTop (𝓝 0) := by
    simpa only [sub_self] using (hLInf 0).sub (hLInf 1)
  have hnorm_tend : Tendsto (fun n ↦
      frobNorm (dlmCFlow H κ h U₀ n 0 * (dlmCFlow H κ h Utilde₀ n 0)ᴴ -
        dlmCFlow H κ h U₀ n 1 * (dlmCFlow H κ h Utilde₀ n 1)ᴴ)) atTop (𝓝 0) := by
    simp_rw [frobNorm_eq_norm]; simpa only [norm_zero] using hdiff_tend.norm
  have hlb : ∀ n ≥ 1, 2 * (ω * h) ≤
      frobNorm (dlmCFlow H κ h U₀ n 0 * (dlmCFlow H κ h Utilde₀ n 0)ᴴ -
        dlmCFlow H κ h U₀ n 1 * (dlmCFlow H κ h Utilde₀ n 1)ᴴ) := fun n hn ↦ by
    rw [dlmCFlow_mul_unitary H κ h U₀ diag2Swap_mem_unitaryGroup n 0,
      dlmCFlow_mul_unitary H κ h U₀ diag2Swap_mem_unitaryGroup n 1, dlmCFlow_diag2Ensemble]
    let φn := diag2Angle ω κ h 0 n
    have hφ_mem := diag2Angle_mem_Icc hκ hh_pos.le (by linarith) hω_pos.le
      (by simp only [κ, div_one]; linarith) le_rfl (by simp only [κ, div_one]; linarith) n
    have hφ_ge := diag2Angle_ge_of_pos hκ hh_pos.le (by linarith) hω_pos.le
      (by simp only [κ, div_one]; linarith) le_rfl (by simp only [κ, div_one]; linarith) hn
    have hsin_ge := le_sin_two_mul hφ_mem.1 (by simp only [κ, div_one] at hφ_mem; linarith)
    have he_le : ‖(diag2Ensemble φn 0 * (diag2Ensemble φn 0 * diag2Swap)ᴴ -
          diag2Ensemble φn 1 * (diag2Ensemble φn 1 * diag2Swap)ᴴ) 0 1‖ ≤
        frobNorm (diag2Ensemble φn 0 * (diag2Ensemble φn 0 * diag2Swap)ᴴ -
          diag2Ensemble φn 1 * (diag2Ensemble φn 1 * diag2Swap)ᴴ) :=
      frobNorm_eq_norm _ ▸ Matrix.norm_apply_le_frobenius_norm _ 0 1
    have he_norm : ‖(diag2Ensemble φn 0 * (diag2Ensemble φn 0 * diag2Swap)ᴴ -
          diag2Ensemble φn 1 * (diag2Ensemble φn 1 * diag2Swap)ᴴ) 0 1‖ =
        2 * Real.sin (2 * φn) := by
      rw [diag2Ensemble_mul_diag2Swap_diff_entry φn, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [mul_pos hω_pos hh_pos])]
    linarith
  have hge : 2 * (ω * h) ≤ 0 := ge_of_tendsto hnorm_tend (eventually_atTop.mpr ⟨1, hlb⟩)
  linarith [mul_pos hω_pos hh_pos]

end DiagonalWitnessAndDisproof

end Papers.arxiv_2110_12366
