module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_07846.Convergence
public import Papers.arxiv_2101_07846.Tableaus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Blockwise Error Recurrence and Unconditional High-Order Convergence

Blockwise error recurrence bounds (``, `\eqref{eq:epsnk}`, `\eqref{eq:epsnkmax}`),
parametric tail-sum Gronwall induction `highOrder_of_blockError_recurrence`, unconditional proof of
Proposition `` (`exists_highOrder_convergence`, `hbpcApprox_highOrder_error`),
specializations to `hbTableau4`/`hbTableau6`/`hbTableau8`, and a genuine nonlinear IMEX witness
(`sinCosSplitODE`) achieving 6th-order convergence from Schütz–Seal–Zeifang (`arXiv:2101.07846v1`).

## Main declarations

- `trajBlockError`, `exists_blockError_recurrence_bounds`: blockwise error `\eps_k^n` and Lemma
  `` (`\eqref{eq:epsnk}`, `\eqref{eq:epsnkmax}`) with a single uniform `C > 0`.
- `highOrder_of_blockError_recurrence`: general recurrence-to-order theorem proving
  `O(Δt^{\min(p_0 + k, q)})` (`k < k_max`) and `O(Δt^{\min(p_0 - 1 + k_max, q)})` (`k = k_max`).
- `exists_highOrder_convergence`, `last_sweep_order_eq_prev_sweep_order`,
  `hbpcApprox_highOrder_error`, `hbpcApprox_hbTableau4_error`, `hbpcApprox_hbTableau6_error`,
  `hbpcApprox_hbTableau8_error`: unconditional proof of Proposition `` and
  concrete 4th-, 6th-, and 8th-order collocation bounds.
- `sinCosSplitODE`, `isSmoothLipschitz_sinCosSplitODE`, `sinCosSplitODE_highOrder_convergence`,
  `sinCosSplitODE_hbTableau6_sixth_order`: nonlinear witness `w'(t) = sin(w) + cos(w)`.

## Source correspondence

- `sec_convergence_analysis.tex`: `L278-351` (`trajBlockError`,
  `exists_blockError_recurrence_bounds`), `L354-372` (`highOrder_of_blockError_recurrence`,
  `exists_highOrder_convergence`, `last_sweep_order_eq_prev_sweep_order`,
  `hbpcApprox_highOrder_error`, `hbpcApprox_hbTableau{4,6,8}_error`).

## Formalization Notes

None.
-/

public section

open scoped NNReal ContDiff Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-! ### Blockwise Error Recurrence (``, `\eqref{eq:epsnk}`) -/

section BlockErrorRecurrence

/-- Blockwise infinity-norm trajectory error `\eps_k^n := ‖(Y^n - W^n)^{[k]}‖_∞` at time step `n`
and correction sweep `k` (`sec_convergence_analysis.tex:279-280`). -/
noncomputable def trajBlockError {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (dt w₀ : ℝ) (w : ℝ → ℝ) (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ) (n : ℕ)
    (k : Fin (kmax + 1)) : ℝ :=
  blockError (solVec sol n - exactVec T kmax dt w₀ w n) k

/-- Definitional unfolding of `trajBlockError`. -/
lemma trajBlockError_def {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (dt w₀ : ℝ) (w : ℝ → ℝ) (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ) (n : ℕ)
    (k : Fin (kmax + 1)) :
    trajBlockError T kmax dt w₀ w sol n k =
      blockError (solVec sol n - exactVec T kmax dt w₀ w n) k := by rfl

@[simp, grind =] lemma trajBlockError_apply {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt w₀ : ℝ) (w : ℝ → ℝ) (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ) (n : ℕ)
    (k : Fin (kmax + 1)) :
    trajBlockError T kmax dt w₀ w sol n k =
      blockError (solVec sol n - exactVec T kmax dt w₀ w n) k := by rfl

/-- Nonnegativity of `trajBlockError`. -/
theorem trajBlockError_nonneg {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (dt w₀ : ℝ) (w : ℝ → ℝ) (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ) (n : ℕ)
    (k : Fin (kmax + 1)) :
    0 ≤ trajBlockError T kmax dt w₀ w sol n k := blockError_nonneg _ _

private lemma blockError_comp_sub_le {kmax M : ℕ} {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (u v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (k : Fin (kmax + 1)) :
    blockError (f ∘ u - f ∘ v) k ≤ (L : ℝ) * blockError (u - v) k := by
  rw [blockError_apply]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg (blockError_nonneg _ _))).2 fun l ↦ ?_
  have hl : ‖f (u (k, l)) - f (v (k, l))‖ ≤ (L : ℝ) * ‖u (k, l) - v (k, l)‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul (u (k, l)) (v (k, l))
  exact hl.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using abs_le_blockError (u - v) k l)
    L.coe_nonneg)

private lemma abs_sum_matrix_mul_le {kmax M : ℕ} (c : Fin (M + 1) → ℝ) {R : ℝ}
    (hc : ∑ j : Fin (M + 1), |c j| ≤ R) (v : Fin (kmax + 1) × Fin (M + 1) → ℝ)
    (k : Fin (kmax + 1)) :
    |∑ j : Fin (M + 1), c j * v (k, j)| ≤ R * blockError v k := by
  calc |∑ j : Fin (M + 1), c j * v (k, j)|
      ≤ ∑ j : Fin (M + 1), |c j| * blockError v k :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_blockError v k j) (abs_nonneg _))
    _ = (∑ j : Fin (M + 1), |c j|) * blockError v k := (Finset.sum_mul _ _ _).symm
    _ ≤ R * blockError v k := mul_le_mul_of_nonneg_right hc (blockError_nonneg v k)

private lemma matB_row_abs_bounds {kmax M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) {r : Fin (kmax + 1)} (hr : 1 ≤ r.1)
    (s : Fin (M + 1)) :
    let KB := 1 + T.rowSumNorm1 + 2 * T.rowSumNorm2
    let rPrev : Fin (kmax + 1) := ⟨r.1 - 1, by omega⟩
    |(matBE T kmax *ᵥ v) (r, s)| ≤ KB * (blockError v r + blockError v rPrev) ∧
      |(matBI T kmax *ᵥ v) (r, s)| ≤ KB * (blockError v r + blockError v rPrev) ∧
      |(matTildeBE T kmax *ᵥ v) (r, s)| ≤ KB * (blockError v r + blockError v rPrev) ∧
      |(matTildeBI T kmax *ᵥ v) (r, s)| ≤ KB * (blockError v r + blockError v rPrev) := by
  intro KB rPrev
  have hr1 := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (T.sum_abs_matrix1_le_rowSumNorm1 0)
  have hr2 := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (T.sum_abs_matrix2_le_rowSumNorm2 0)
  have hbr := blockError_nonneg v r
  have hbp := blockError_nonneg v rPrev
  let m : Fin kmax := ⟨r.1 - 1, by omega⟩
  have hm_succ : m.succ = r := Fin.ext (by simp [m]; omega)
  have hm_cast : m.castSucc = rPrev := rfl
  rw [← hm_succ]
  by_cases hs : s = 0
  · subst hs
    have hnn : 0 ≤ KB * (blockError v m.succ + blockError v rPrev) := by rw [hm_succ]; positivity
    simp only [matBE_mulVec_succ_zero, matBI_mulVec_succ_zero, matTildeBE_mulVec_succ_zero,
      matTildeBI_mulVec_succ_zero, abs_zero, hnn, and_self]
  · have hsum1 := abs_sum_matrix_mul_le (T.matrix1 s) (T.sum_abs_matrix1_le_rowSumNorm1 s) v rPrev
    have hsum2 := abs_sum_matrix_mul_le (T.matrix2 s) (T.sum_abs_matrix2_le_rowSumNorm2 s) v rPrev
    have hvr : |v (r, s)| ≤ blockError v r := abs_le_blockError v r s
    have hvp : |v (rPrev, s)| ≤ blockError v rPrev := abs_le_blockError v rPrev s
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [matBE_mulVec_succ_ne_zero _ _ _ _ hs, hm_cast, hm_succ]; dsimp only [KB]; nlinarith
    · rw [matBI_mulVec_succ_ne_zero _ _ _ _ hs, hm_cast]
      have htri := (abs_add_le (v (m.succ, s) - v (rPrev, s))
        (∑ j, T.matrix1 s j * v (rPrev, j))).trans (add_le_add (abs_sub _ _) le_rfl)
      rw [hm_succ] at htri ⊢; dsimp only [KB]; nlinarith
    · rw [matTildeBE_mulVec_succ_ne_zero _ _ _ _ hs, hm_cast, abs_mul,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2), hm_succ]
      dsimp only [KB]; nlinarith
    · rw [matTildeBI_mulVec_succ_ne_zero _ _ _ _ hs, hm_cast]
      have htri : |-(v (m.succ, s) - v (rPrev, s)) + 2 * ∑ j, T.matrix2 s j * v (rPrev, j)| ≤
          |v (m.succ, s)| + |v (rPrev, s)| + 2 * |∑ j, T.matrix2 s j * v (rPrev, j)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        exact add_le_add (abs_sub _ _) le_rfl
      rw [hm_succ] at htri ⊢; dsimp only [KB]; nlinarith

private lemma pair_le_filter_sum {kmax m : ℕ} {f : Fin (kmax + 1) → ℝ}
    (hf : ∀ h, 0 ≤ f h) {a b : Fin (kmax + 1)} (hne : a ≠ b) (ha : m ≤ a.1) (hb : m ≤ b.1) :
    f a + f b ≤ ∑ h ∈ Finset.univ.filter (fun h : Fin (kmax + 1) ↦ m ≤ h.1), f h := by
  rw [← Finset.sum_pair hne]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_) (fun h _ _ ↦ hf h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hh with rfl | rfl <;> assumption

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d, abs_add_le (a + b) c,
    abs_add_le a b]

/-- Lemma `` (`sec_convergence_analysis.tex:278-351`): blockwise error norms
`\eps_k^n := trajBlockError ... n k` satisfy `\eps_k^0 = 0`, `\eps_0^n ≤ C Δt^2`, the intermediate
coupled inequality `\eqref{eq:epsnk}` for `1 ≤ k < k_max`, and the terminal sweep inequality
`\eqref{eq:epsnkmax}` for `k = k_max` (`k_max ≥ 1`), with a single uniform constant `C > 0`. -/
theorem exists_blockError_recurrence_bounds (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M : ℕ} (hM : 1 ≤ M) (kmax : ℕ) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ} {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ},
        0 < N → stepSize ode.tend N ≤ dt₀ →
        IsHBPCTrajectory ode T kmax (stepSize ode.tend N) sol →
        let dt := stepSize ode.tend N
        let eps := trajBlockError T kmax dt ode.w0 w sol
        (∀ k : Fin (kmax + 1), eps 0 k = 0) ∧
          (∀ n : ℕ, n ≤ N → eps n 0 ≤ C * dt ^ 2) ∧
          (∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ k : Fin (kmax + 1), 1 ≤ k.1 → k.1 < kmax →
            eps n k ≤ C * dt * (eps n k + eps n ⟨k.1 - 1, by omega⟩) +
              C * dt * (∑ j ∈ Finset.Ico 1 n,
                ∑ h ∈ Finset.univ.filter (fun h : Fin (kmax + 1) ↦ k.1 ≤ h.1), eps (n - j) h) +
              C * dt ^ min (2 + k.1) (2 * (M + 1))) ∧
          (∀ (hkmax : 1 ≤ kmax) (n : ℕ), 1 ≤ n → n ≤ N →
            eps n (Fin.last kmax) ≤
              C * dt * (∑ j ∈ Finset.range n,
                (eps (n - j) ⟨kmax - 1, by omega⟩ + eps (n - j) (Fin.last kmax))) +
              C * dt ^ min (2 + kmax) (2 * (M + 1))) := by
  intro T
  rcases isSmoothLipschitz_iff.mp hreg with ⟨_, _, hI_lip, hE_lip, hdI_lip, hdE_lip⟩
  have hc0 : T.nodes 0 = 0 := (equidistant_hermiteBirkhoff_properties hM).2.2.2.1.1
  obtain ⟨C₂, dt₀₂, hC₂_pos, hdt₀₂_pos, hconv₂⟩ :=
    exists_global_error_second_order ode htend hreg hM kmax hw
  obtain ⟨CE, hCE_pos, hCE⟩ := exists_localError_block_bound ode htend hreg hM kmax hw
  have hr1 := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (T.sum_abs_matrix1_le_rowSumNorm1 0)
  have hr2 := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (T.sum_abs_matrix2_le_rowSumNorm2 0)
  let KB : ℝ := 1 + T.rowSumNorm1 + 2 * T.rowSumNorm2
  let Kflux : ℝ := KB * ((L_E : ℝ) + (L_I : ℝ) + (L_dE : ℝ) + (L_dI : ℝ))
  let C : ℝ := max C₂ (max Kflux (ode.tend * CE)) + 1
  let dt₀ : ℝ := min 1 dt₀₂
  have hKflux_nn : 0 ≤ Kflux := by positivity
  have hC₂_le : C₂ ≤ C := (le_max_left _ _).trans (by linarith)
  have hKflux_le : Kflux ≤ C := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (by linarith)
  have hCE_le : ode.tend * CE ≤ C :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans (by linarith)
  refine ⟨C, dt₀, by positivity, lt_min zero_lt_one hdt₀₂_pos, fun {N sol} hN hdt_le hsol ↦ ?_⟩
  intro dt eps
  have hdt_pos : 0 < dt := stepSize_pos htend hN
  have hdt_le_one : dt ≤ 1 := hdt_le.trans (min_le_left _ _)
  have hNdt : (N : ℝ) * dt = ode.tend := by
    dsimp only [dt]; rw [stepSize_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  let Y := solVec sol
  let W := exactVec T kmax dt ode.w0 w
  let Z := fun m ↦ Y m - W m
  have heps0 : ∀ k : Fin (kmax + 1), eps 0 k = 0 := fun k ↦ by
    have hZ0 : Z 0 = 0 := by
      ext ⟨k', l⟩; rw [isHBPCTrajectory_iff] at hsol; simp [Z, Y, W, solVec_apply, hsol.1]
    change blockError (Z 0) k = 0; rw [hZ0]; simp [blockError_apply]
  have heps_zero_blk : ∀ n : ℕ, n ≤ N → eps n 0 ≤ C * dt ^ 2 := fun n hn ↦
    (blockError_le_norm (Z n) 0).trans
      ((hconv₂ hN (hdt_le.trans (min_le_right _ _)) hsol n hn).trans
        (mul_le_mul_of_nonneg_right hC₂_le (sq_nonneg dt)))
  have hrow_master : ∀ {n : ℕ}, 1 ≤ n → n ≤ N → ∀ {k : Fin (kmax + 1)}, 1 ≤ k.1 →
      eps n k ≤ Kflux * dt * (∑ j ∈ Finset.range n,
          (eps (n - j) (iterSrcIdx kmax j k) +
            eps (n - j) ⟨(iterSrcIdx kmax j k).1 - 1, by
              have := (iterSrcIdx kmax j k).2; omega⟩)) +
        (ode.tend * CE) * dt ^ min (2 + k.1) (2 * (M + 1)) := by
    intro n hn1 hnN k hk1
    have hr_pos : ∀ j : ℕ, 1 ≤ (iterSrcIdx kmax j k).1 := fun j ↦ by
      rw [iterSrcIdx_val_of_ne_zero j (by omega)]; omega
    let pairSum := ∑ j ∈ Finset.range n,
      (eps (n - j) (iterSrcIdx kmax j k) +
        eps (n - j) ⟨(iterSrcIdx kmax j k).1 - 1, by
          have := hr_pos j; have := (iterSrcIdx kmax j k).2; omega⟩)
    have hpair_nn : 0 ≤ pairSum :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg (trajBlockError_nonneg _ _ _ _ _ _ _ _)
        (trajBlockError_nonneg _ _ _ _ _ _ _ _)
    change trajBlockError T kmax dt ode.w0 w sol n k ≤ _
    rw [trajBlockError_apply, blockError_apply]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
    rw [Real.norm_eq_abs]
    have heq := congr_fun (error_eq_sum hc0 hsol w n) (k, l)
    dsimp only at heq
    change (Y n - W n) (k, l) = _ at heq
    change |(Y n - W n) (k, l)| ≤ _
    rw [heq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hflux_sum (X : Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ)
        (hX : ∀ (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (r : Fin (kmax + 1)) (hr : 1 ≤ r.1)
          (s : Fin (M + 1)),
          |(X *ᵥ v) (r, s)| ≤ KB * (blockError v r + blockError v ⟨r.1 - 1, by omega⟩))
        {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
        |∑ j ∈ Finset.range n,
            ((matA kmax M ^ j * X) *ᵥ (f ∘ Y (n - j) - f ∘ W (n - j))) (k, l)| ≤
          KB * (L : ℝ) * pairSum := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans_eq
        (Finset.mul_sum _ _ _).symm
      rw [matA_pow_mul_mulVec_apply]
      let rj := iterSrcIdx kmax j k
      let sj : Fin (M + 1) := if j = 0 then l else Fin.last M
      have hite : (if j = 0 then (X *ᵥ (f ∘ Y (n - j) - f ∘ W (n - j))) (k, l)
          else (X *ᵥ (f ∘ Y (n - j) - f ∘ W (n - j))) (rj, Fin.last M)) =
          (X *ᵥ (f ∘ Y (n - j) - f ∘ W (n - j))) (rj, sj) := by
        by_cases hj : j = 0 <;> simp [rj, sj, hj]
      rw [hite]
      have hb1 := blockError_comp_sub_le hf (Y (n - j)) (W (n - j)) rj
      have hb2 := blockError_comp_sub_le hf (Y (n - j)) (W (n - j))
        ⟨rj.1 - 1, by have := (iterSrcIdx kmax j k).2; omega⟩
      exact (hX _ rj (hr_pos j) sj).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)).trans_eq
          (by dsimp only [eps, rj, Y, W]; rw [trajBlockError_apply, trajBlockError_apply]; ring))
    have hsBE := mul_le_mul_of_nonneg_left
      (hflux_sum (matBE T kmax) (fun v r hr s ↦ (matB_row_abs_bounds T v hr s).1) hE_lip)
      hdt_pos.le
    have hsBI := mul_le_mul_of_nonneg_left
      (hflux_sum (matBI T kmax) (fun v r hr s ↦ (matB_row_abs_bounds T v hr s).2.1) hI_lip)
      hdt_pos.le
    have hdt2 : dt ^ 2 / 2 ≤ dt := by nlinarith
    have hstBE := (mul_le_mul_of_nonneg_left
      (hflux_sum (matTildeBE T kmax) (fun v r hr s ↦ (matB_row_abs_bounds T v hr s).2.2.1) hdE_lip)
      (by positivity : 0 ≤ dt ^ 2 / 2)).trans (mul_le_mul_of_nonneg_right hdt2 (by positivity))
    have hstBI := (mul_le_mul_of_nonneg_left
      (hflux_sum (matTildeBI T kmax) (fun v r hr s ↦ (matB_row_abs_bounds T v hr s).2.2.2) hdI_lip)
      (by positivity : 0 ≤ dt ^ 2 / 2)).trans (mul_le_mul_of_nonneg_right hdt2 (by positivity))
    have hE_term : |∑ j ∈ Finset.range n,
          (matA kmax M ^ j *ᵥ localError ode T kmax dt W (n - j)) (k, l)| ≤
        (ode.tend * CE) * dt ^ min (2 + k.1) (2 * (M + 1)) := by
      calc |∑ j ∈ Finset.range n, (matA kmax M ^ j *ᵥ localError ode T kmax dt W (n - j)) (k, l)|
          ≤ ∑ _j ∈ Finset.range n, CE * dt ^ (min (2 + k.1) (2 * (M + 1)) + 1) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
            obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le'
              (by have := Finset.mem_range.mp hj; omega : 1 ≤ n - j)
            rw [hm_eq]
            have hentry :
                |(matA kmax M ^ j *ᵥ localError ode T kmax dt W (m + 1)) (k, l)| ≤
                  blockError (localError ode T kmax dt W (m + 1)) (iterSrcIdx kmax j k) := by
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · simpa using abs_le_blockError (localError ode T kmax dt W (m + 1)) k l
              · rw [matA_pow_mulVec_apply_of_pos kmax M hjpos]; exact abs_le_blockError _ _ _
            have hk_iter : k.1 ≤ (iterSrcIdx kmax j k).1 := by
              rw [iterSrcIdx_val_of_ne_zero j (by omega)]; omega
            exact hentry.trans ((hCE hN (by have := Finset.mem_range.mp hj; omega)
              (iterSrcIdx kmax j k)).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by omega)) hCE_pos.le))
        _ ≤ (N : ℝ) * (CE * dt ^ (min (2 + k.1) (2 * (M + 1)) + 1)) := by
            simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN)
              (by positivity : 0 ≤ CE * dt ^ (min (2 + k.1) (2 * (M + 1)) + 1))
        _ = (ode.tend * CE) * dt ^ min (2 + k.1) (2 * (M + 1)) := by rw [pow_succ, ← hNdt]; ring
    refine (abs_add5_le _ _ _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hdt_pos,
      abs_of_pos (by positivity : 0 < dt ^ 2 / 2)]
    have hsum4 : dt * (KB * (L_E : ℝ) * pairSum) + dt * (KB * (L_I : ℝ) * pairSum) +
        dt * (KB * (L_dE : ℝ) * pairSum) + dt * (KB * (L_dI : ℝ) * pairSum) =
        Kflux * dt * pairSum := by dsimp only [Kflux]; ring
    linarith
  refine ⟨heps0, heps_zero_blk, ?_, ?_⟩
  · intro n hn1 hnN k hk1 hk_lt
    have hmaster := hrow_master hn1 hnN hk1
    rw [sum_range_eq_add_Ico hn1, mul_add] at hmaster
    have hj0 : eps (n - 0) (iterSrcIdx kmax 0 k) +
        eps (n - 0) ⟨(iterSrcIdx kmax 0 k).1 - 1, by omega⟩ =
        eps n k + eps n ⟨k.1 - 1, by omega⟩ := by simp
    rw [hj0] at hmaster
    let Sk := Finset.univ.filter (fun h : Fin (kmax + 1) ↦ k.1 ≤ h.1)
    have htail : ∑ j ∈ Finset.Ico 1 n,
        (eps (n - j) (iterSrcIdx kmax j k) +
          eps (n - j) ⟨(iterSrcIdx kmax j k).1 - 1, by
            have := iterSrcIdx_val_of_ne_zero (kmax := kmax) j (by omega : k.1 ≠ 0); omega⟩) ≤
        ∑ j ∈ Finset.Ico 1 n, ∑ h ∈ Sk, eps (n - j) h :=
      Finset.sum_le_sum fun j hj ↦ by
        have := (Finset.mem_Ico.mp hj).1
        have := iterSrcIdx_val_of_ne_zero (kmax := kmax) j (by omega : k.1 ≠ 0)
        exact pair_le_filter_sum (fun h ↦ trajBlockError_nonneg _ _ _ _ _ _ _ h)
          (fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp only at hv; omega)
          (by omega) (by dsimp only; omega)
    have h0a : 0 ≤ eps n k + eps n ⟨k.1 - 1, by omega⟩ :=
      add_nonneg (trajBlockError_nonneg _ _ _ _ _ _ _ _) (trajBlockError_nonneg _ _ _ _ _ _ _ _)
    have h0b : 0 ≤ ∑ j ∈ Finset.Ico 1 n, ∑ h ∈ Sk, eps (n - j) h :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ trajBlockError_nonneg _ _ _ _ _ _ _ _
    linarith [mul_le_mul_of_nonneg_left htail (mul_nonneg hKflux_nn hdt_pos.le),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKflux_le hdt_pos.le) h0a,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKflux_le hdt_pos.le) h0b,
      mul_le_mul_of_nonneg_right hCE_le (by positivity : 0 ≤ dt ^ min (2 + k.1) (2 * (M + 1)))]
  · intro hkmax n hn1 hnN
    have hlast_val : (Fin.last kmax).1 = kmax := Fin.val_last kmax
    have hmaster := hrow_master hn1 hnN (k := Fin.last kmax) (by omega)
    have hsum_eq : ∑ j ∈ Finset.range n,
        (eps (n - j) (iterSrcIdx kmax j (Fin.last kmax)) +
          eps (n - j) ⟨(iterSrcIdx kmax j (Fin.last kmax)).1 - 1, by
            have := (iterSrcIdx kmax j (Fin.last kmax)).2; omega⟩) =
        ∑ j ∈ Finset.range n, (eps (n - j) ⟨kmax - 1, by omega⟩ + eps (n - j) (Fin.last kmax)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hiter_val : (iterSrcIdx kmax j (Fin.last kmax)).1 = kmax := by
          rw [iterSrcIdx_val_of_ne_zero j (by rw [hlast_val]; omega), hlast_val]; omega
        have hiter : iterSrcIdx kmax j (Fin.last kmax) = Fin.last kmax :=
          Fin.ext (hiter_val.trans hlast_val.symm)
        have hprev : (⟨(iterSrcIdx kmax j (Fin.last kmax)).1 - 1,
            by have := (iterSrcIdx kmax j (Fin.last kmax)).2; omega⟩ : Fin (kmax + 1)) =
            ⟨kmax - 1, by omega⟩ := Fin.ext (by simp [hiter_val])
        have h1 : eps (n - j) (iterSrcIdx kmax j (Fin.last kmax)) =
            eps (n - j) (Fin.last kmax) := congr_arg (eps (n - j)) hiter
        have h2 : eps (n - j) ⟨(iterSrcIdx kmax j (Fin.last kmax)).1 - 1,
            by have := (iterSrcIdx kmax j (Fin.last kmax)).2; omega⟩ =
            eps (n - j) ⟨kmax - 1, by omega⟩ := congr_arg (eps (n - j)) hprev
        rw [h1, h2, add_comm]
    rw [hsum_eq, hlast_val] at hmaster
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n,
        (eps (n - j) ⟨kmax - 1, by omega⟩ + eps (n - j) (Fin.last kmax)) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (trajBlockError_nonneg _ _ _ _ _ _ _ _)
        (trajBlockError_nonneg _ _ _ _ _ _ _ _)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKflux_le hdt_pos.le) hsum_nn,
      mul_le_mul_of_nonneg_right hCE_le (by positivity : 0 ≤ dt ^ min (2 + kmax) (2 * (M + 1)))]

end BlockErrorRecurrence

/-! ### Unconditional Proof of Proposition `` -/

section HighOrderConvergence

private noncomputable def highOrderBoundSeq (C tend : ℝ) (kmax : ℕ) : ℕ → ℝ
  | 0 => C
  | m + 1 =>
    (1 + 2 * C) * (highOrderBoundSeq C tend kmax m + ((kmax + 1 : ℕ) : ℝ)) *
      Real.exp (2 * ((kmax + 1 : ℕ) : ℝ) * C * tend)

private lemma highOrderBoundSeq_pos {C : ℝ} (hC : 0 < C) (tend : ℝ) (kmax m : ℕ) :
    0 < highOrderBoundSeq C tend kmax m := by
  induction m with
  | zero => exact hC
  | succ m ih => dsimp only [highOrderBoundSeq]; positivity

private lemma highOrderBoundSeq_mono {C tend : ℝ} (hC : 0 < C) (htend : 0 < tend) (kmax : ℕ) :
    Monotone (highOrderBoundSeq C tend kmax) :=
  monotone_nat_of_le_succ fun m ↦ by
    have hm := highOrderBoundSeq_pos hC tend kmax m
    have hprod : 1 ≤ (1 + 2 * C) * Real.exp (2 * ((kmax + 1 : ℕ) : ℝ) * C * tend) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
    dsimp only [highOrderBoundSeq]
    exact (one_mul _).symm.trans_le ((mul_le_mul hprod
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) hm.le (by positivity)).trans_eq (by ring))

/-- Abstract recurrence-to-order theorem (parametric in base order `p₀ ≥ 1` and stage order `q`):
any nonnegative error family `eps : ℕ → Fin (kmax + 1) → ℝ` satisfying `eps 0 k = 0`,
`eps n 0 ≤ C Δt^{p₀}`, `\eqref{eq:epsnk}` with exponent `min (p₀ + k) q`, and
`\eqref{eq:epsnkmax}` with exponent `min (p₀ + kmax) q` satisfies
`eps n k ≤ C' Δt^{\min(p₀ + k, q)}` for `k < kmax` and
`eps n kmax ≤ C' Δt^{\min(p₀ - 1 + kmax, q)}` for `kmax ≥ 1`. -/
theorem highOrder_of_blockError_recurrence {kmax p₀ q : ℕ} (hp₀ : 1 ≤ p₀)
    {tend C dt₀ : ℝ} (htend : 0 < tend) (hC : 0 < C) (hdt₀ : 0 < dt₀) :
    ∃ C' dt₁ : ℝ, 0 < C' ∧ 0 < dt₁ ∧ dt₁ ≤ dt₀ ∧
      ∀ {N : ℕ} {eps : ℕ → Fin (kmax + 1) → ℝ},
        0 < N →
        let dt := stepSize tend N
        dt ≤ dt₁ →
        (∀ n ≤ N, ∀ k : Fin (kmax + 1), 0 ≤ eps n k) →
        (∀ k : Fin (kmax + 1), eps 0 k = 0) →
        (∀ n ≤ N, eps n 0 ≤ C * dt ^ p₀) →
        (∀ n, 1 ≤ n → n ≤ N → ∀ k : Fin (kmax + 1), 1 ≤ k.1 → k.1 < kmax →
          eps n k ≤ C * dt * (eps n k + eps n ⟨k.1 - 1, by omega⟩) +
            C * dt * (∑ j ∈ Finset.Ico 1 n,
              ∑ h ∈ Finset.univ.filter (fun h : Fin (kmax + 1) ↦ k.1 ≤ h.1),
                eps (n - j) h) +
            C * dt ^ min (p₀ + k.1) q) →
        (∀ (hkmax : 1 ≤ kmax) (n : ℕ), 1 ≤ n → n ≤ N →
          eps n (Fin.last kmax) ≤
            C * dt * (∑ j ∈ Finset.range n,
              (eps (n - j) ⟨kmax - 1, by omega⟩ + eps (n - j) (Fin.last kmax))) +
            C * dt ^ min (p₀ + kmax) q) →
        (∀ n ≤ N, ∀ k : Fin (kmax + 1), k.1 < kmax →
          eps n k ≤ C' * dt ^ min (p₀ + k.1) q) ∧
        (1 ≤ kmax → ∀ n ≤ N,
          eps n (Fin.last kmax) ≤ C' * dt ^ min (p₀ - 1 + kmax) q) := by
  let Kk : ℝ := ((kmax + 1 : ℕ) : ℝ)
  have hKk_pos : 0 < Kk := by positivity
  let dt₁ : ℝ := min 1 (min dt₀ (1 / (4 * Kk * C)))
  have hdt₁_le : dt₁ ≤ dt₀ := (min_le_right _ _).trans (min_le_left _ _)
  let Bmax : ℝ := highOrderBoundSeq C tend kmax kmax
  have hBmax_pos : 0 < Bmax := highOrderBoundSeq_pos hC tend kmax kmax
  let C' : ℝ := Bmax + 2 * C * (tend * Bmax + 1) * Real.exp (2 * C * tend)
  refine ⟨C', dt₁, by positivity, lt_min zero_lt_one (lt_min hdt₀ (by positivity)), hdt₁_le,
    fun {N eps} hN hdt_le heps_nn heps0 heps_zero heps_mid heps_last ↦ ?_⟩
  let dt := stepSize tend N
  have hdt_pos : 0 < dt := stepSize_pos htend hN
  have hdt_le_one : dt ≤ 1 := hdt_le.trans (min_le_left _ _)
  have hdt_small : 2 * Kk * C * dt ≤ 1 / 2 := by
    have hle : dt ≤ 1 / (4 * Kk * C) := hdt_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp; norm_num)
  have hCdt_small : C * dt ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ Kk := by dsimp only [Kk]; norm_cast; omega
    exact (by nlinarith [mul_pos hC hdt_pos, h1] : C * dt ≤ 2 * Kk * C * dt).trans hdt_small
  have hNdt : (N : ℝ) * dt = tend := by
    dsimp only [dt]; rw [stepSize_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  let S (m n : ℕ) : ℝ :=
    ∑ h ∈ Finset.univ.filter (fun h : Fin (kmax + 1) ↦ m ≤ h.1), eps n h
  have hS0 : ∀ m : ℕ, S m 0 = 0 := fun m ↦ Finset.sum_eq_zero fun h _ ↦ heps0 h
  have hS_nn : ∀ m : ℕ, ∀ n ≤ N, 0 ≤ S m n := fun m n hn ↦
    Finset.sum_nonneg fun h _ ↦ heps_nn n hn h
  have hle_S : ∀ {m n : ℕ} (hn : n ≤ N) {h : Fin (kmax + 1)} (hm : m ≤ h.1),
      eps n h ≤ S m n := fun {m n} hn {h} hm ↦
    Finset.single_le_sum (fun j _ ↦ heps_nn n hn j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hm⟩)
  have hind : ∀ (m : ℕ) (hm : m < kmax), ∀ n ≤ N,
      eps n ⟨m, by omega⟩ ≤ highOrderBoundSeq C tend kmax m * dt ^ min (p₀ + m) q := by
    intro m
    induction m with
    | zero =>
      intro _ n hn
      exact (heps_zero n hn).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by simp)) hC.le)
    | succ m ih =>
      intro hm_lt n hn
      let m' := m + 1
      have hkmax1 : 1 ≤ kmax := by omega
      have hprev_bnd := ih (by omega)
      let F := Finset.univ.filter (fun h : Fin (kmax + 1) ↦ m' ≤ h.1)
      have hF_card : (F.card : ℝ) ≤ Kk := by
        dsimp only [Kk]
        exact_mod_cast (Finset.card_le_univ F).trans_eq (Fintype.card_fin (kmax + 1))
      let targetIdx : Fin (kmax + 1) := ⟨m', by omega⟩
      have htarget_mem : targetIdx ∈ F := by simp [F, targetIdx]
      have hterm_bnd : ∀ {r : ℕ}, 1 ≤ r → r ≤ N → ∀ h ∈ F,
          eps r h ≤ C * dt * (2 * S m' r + (if h = targetIdx then eps r ⟨m, by omega⟩ else 0)) +
            C * dt * (∑ j ∈ Finset.Ico 1 r, S m' (r - j)) +
            C * dt ^ min (p₀ + m') q := by
        intro r hr1 hrN h hh
        have hm'_le_h : m' ≤ h.1 := (Finset.mem_filter.mp hh).2
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h.2) with hh_lt | hh_eq
        · have hmid := heps_mid r hr1 hrN h (by omega) hh_lt
          have h1 : eps r h + eps r ⟨h.1 - 1, by omega⟩ ≤
              2 * S m' r + (if h = targetIdx then eps r ⟨m, by omega⟩ else 0) := by
            have heh := hle_S hrN hm'_le_h
            have hS_pos := hS_nn m' r hrN
            by_cases heq : h = targetIdx
            · subst heq
              have hidx : (⟨targetIdx.1 - 1, by omega⟩ : Fin (kmax + 1)) = ⟨m, by omega⟩ :=
                Fin.ext (by simp [targetIdx, m'])
              simp only [↓reduceIte, hidx]; linarith
            · simp only [heq, ↓reduceIte]
              have hne_val : h.1 ≠ m' := fun hv ↦ heq (Fin.ext hv)
              have hm'_lt_h : m' < h.1 := lt_of_le_of_ne hm'_le_h hne_val.symm
              linarith [hle_S hrN (h := ⟨h.1 - 1, by omega⟩) (show m' ≤ h.1 - 1 by omega)]
          have h2 : ∑ j ∈ Finset.Ico 1 r,
              ∑ h' ∈ Finset.univ.filter (fun h' : Fin (kmax + 1) ↦ h.1 ≤ h'.1), eps (r - j) h' ≤
              ∑ j ∈ Finset.Ico 1 r, S m' (r - j) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (fun h' hh' ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh' ⊢; omega)
              (fun h' _ _ ↦ heps_nn (r - j) (by have := (Finset.mem_Ico.mp hj).2; omega) h')
          have h3 : dt ^ min (p₀ + h.1) q ≤ dt ^ min (p₀ + m') q :=
            pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by omega)
          linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le hdt_pos.le),
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le hdt_pos.le),
            mul_le_mul_of_nonneg_left h3 hC.le]
        · have hh_last : h = Fin.last kmax := Fin.ext (hh_eq.trans (Fin.val_last kmax).symm)
          subst hh_last
          have hlast := heps_last hkmax1 r hr1 hrN
          have hpair_le : ∀ u ≤ N,
              eps u ⟨kmax - 1, by omega⟩ + eps u (Fin.last kmax) ≤ S m' u := fun u hu ↦
            pair_le_filter_sum (heps_nn u hu)
              (fun heq ↦ by have hv := congr_arg Fin.val heq; simp only [Fin.val_last] at hv; omega)
              (by dsimp only; omega) (by rw [Fin.val_last]; omega)
          rw [sum_range_eq_add_Ico hr1, Nat.sub_zero, mul_add] at hlast
          have htail : ∑ j ∈ Finset.Ico 1 r,
              (eps (r - j) ⟨kmax - 1, by omega⟩ + eps (r - j) (Fin.last kmax)) ≤
              ∑ j ∈ Finset.Ico 1 r, S m' (r - j) :=
            Finset.sum_le_sum fun j hj ↦
              hpair_le (r - j) (by have := (Finset.mem_Ico.mp hj).2; omega)
          have hne_tgt : Fin.last kmax ≠ targetIdx := fun heq ↦ by
            have hv := congr_arg Fin.val heq; simp only [Fin.val_last, targetIdx] at hv; omega
          simp only [hne_tgt, ↓reduceIte, add_zero]
          have h3 : dt ^ min (p₀ + kmax) q ≤ dt ^ min (p₀ + m') q :=
            pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by omega)
          linarith [mul_le_mul_of_nonneg_left (hpair_le r hrN) (mul_nonneg hC.le hdt_pos.le),
            mul_le_mul_of_nonneg_left (hS_nn m' r hrN) (mul_nonneg hC.le hdt_pos.le),
            mul_le_mul_of_nonneg_left htail (mul_nonneg hC.le hdt_pos.le),
            mul_le_mul_of_nonneg_left h3 hC.le]
      let Bm := highOrderBoundSeq C tend kmax m
      have hBm_pos : 0 < Bm := highOrderBoundSeq_pos hC tend kmax m
      have hS_rec : ∀ r : ℕ, 1 ≤ r → r ≤ N →
          S m' r ≤ (2 * Kk * C * dt) * (∑ i ∈ Finset.range r, S m' i) +
            2 * C * (Bm + Kk) * dt ^ min (p₀ + m') q := by
        intro r hr1 hrN
        have hsum_F := Finset.sum_le_sum (s := F) fun h hh ↦ hterm_bnd hr1 hrN h hh
        change S m' r ≤ _ at hsum_F
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_F
        have hpart1 : ∑ h ∈ F, C * dt *
              (2 * S m' r + (if h = targetIdx then eps r ⟨m, by omega⟩ else 0)) ≤
            2 * Kk * C * dt * S m' r + C * dt * eps r ⟨m, by omega⟩ := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            Finset.sum_ite_eq' F targetIdx]
          simp only [htarget_mem, ↓reduceIte]
          have hnn := mul_nonneg (mul_nonneg hC.le hdt_pos.le)
            (mul_nonneg zero_le_two (hS_nn m' r hrN))
          linarith [mul_le_mul_of_nonneg_right hF_card hnn]
        have hpart2 : ∑ _h ∈ F, C * dt * (∑ j ∈ Finset.Ico 1 r, S m' (r - j)) ≤
            Kk * C * dt * (∑ i ∈ Finset.range r, S m' i) := by
          rw [Finset.sum_const, nsmul_eq_mul, sum_Ico_reflect_sub r (S m'),
            sum_Ico_eq_sum_range_of_zero (hS0 m')]
          have hnn := mul_nonneg (mul_nonneg hC.le hdt_pos.le)
            (Finset.sum_nonneg fun i hi ↦ hS_nn m' i ((Finset.mem_range.mp hi).le.trans hrN))
          linarith [mul_le_mul_of_nonneg_right hF_card hnn]
        have hpart3 : ∑ _h ∈ F, C * dt ^ min (p₀ + m') q ≤ Kk * C * dt ^ min (p₀ + m') q := by
          rw [Finset.sum_const, nsmul_eq_mul]
          linarith [mul_le_mul_of_nonneg_right hF_card
            (by positivity : 0 ≤ C * dt ^ min (p₀ + m') q)]
        have hprev_term : C * dt * eps r ⟨m, by omega⟩ ≤ C * Bm * dt ^ min (p₀ + m') q :=
          ((mul_le_mul_of_nonneg_left (hprev_bnd r hrN) (by positivity)).trans_eq
            (by rw [pow_succ]; ring)).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by omega)) (by positivity))
        nlinarith [mul_le_mul_of_nonneg_right hdt_small (hS_nn m' r hrN)]
      have hgron := (gronwall_sum_bound (x := S m') (hS0 m').le (by positivity) (by positivity)
        hS_rec).2 n hn
      have hexp_eq : (N : ℝ) * (2 * Kk * C * dt) = 2 * Kk * C * tend := by rw [← hNdt]; ring
      rw [hexp_eq] at hgron
      refine (hle_S hn (le_rfl : m' ≤ targetIdx.1)).trans (hgron.trans ?_)
      dsimp only [highOrderBoundSeq, Bm, Kk]
      have hpos_rhs : 0 ≤ (Bm + ((kmax + 1 : ℕ) : ℝ)) *
          Real.exp (2 * ((kmax + 1 : ℕ) : ℝ) * C * tend) * dt ^ min (p₀ + m') q := by positivity
      linarith
  refine ⟨?_, ?_⟩
  · intro n hn k hk_lt
    refine (hind k.1 hk_lt n hn).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hle_max : highOrderBoundSeq C tend kmax k.1 ≤ Bmax :=
      highOrderBoundSeq_mono hC htend kmax (by omega)
    have hnn_term : 0 ≤ 2 * C * (tend * Bmax + 1) * Real.exp (2 * C * tend) := by positivity
    dsimp only [C']
    linarith
  · intro hkmax n hn
    have hprev_all : ∀ r ≤ N,
        eps r ⟨kmax - 1, by omega⟩ ≤ Bmax * dt ^ min (p₀ - 1 + kmax) q := fun r hr ↦ by
      have hexp_eq : min (p₀ + (kmax - 1)) q = min (p₀ - 1 + kmax) q := by congr 1; omega
      rw [← hexp_eq]
      exact (hind (kmax - 1) (by omega) r hr).trans
        (mul_le_mul_of_nonneg_right (highOrderBoundSeq_mono hC htend kmax (by omega))
          (by positivity))
    have hlast_rec : ∀ r : ℕ, 1 ≤ r → r ≤ N →
        eps r (Fin.last kmax) ≤
          (2 * C * dt) * (∑ i ∈ Finset.range r, eps i (Fin.last kmax)) +
            2 * C * (tend * Bmax + 1) * dt ^ min (p₀ - 1 + kmax) q := by
      intro r hr1 hrN
      have hlast := heps_last hkmax r hr1 hrN
      rw [Finset.sum_add_distrib, mul_add] at hlast
      have hprev_dt : C * dt * ∑ j ∈ Finset.range r, eps (r - j) ⟨kmax - 1, by omega⟩ ≤
          C * tend * Bmax * dt ^ min (p₀ - 1 + kmax) q := by
        have hsum : ∑ j ∈ Finset.range r, eps (r - j) ⟨kmax - 1, by omega⟩ ≤
            (N : ℝ) * (Bmax * dt ^ min (p₀ - 1 + kmax) q) :=
          (Finset.sum_le_sum fun j hj ↦
            hprev_all (r - j) (by have := Finset.mem_range.mp hj; omega)).trans
            (by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hrN) (by positivity))
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [← hNdt]; ring)
      have hself_split : ∑ j ∈ Finset.range r, eps (r - j) (Fin.last kmax) =
          eps r (Fin.last kmax) + ∑ i ∈ Finset.range r, eps i (Fin.last kmax) := by
        rw [sum_range_eq_add_Ico hr1, Nat.sub_zero,
          sum_Ico_reflect_sub r (fun i ↦ eps i (Fin.last kmax)),
          sum_Ico_eq_sum_range_of_zero (heps0 (Fin.last kmax))]
      rw [hself_split] at hlast
      have hdt_pow : dt ^ min (p₀ + kmax) q ≤ dt ^ min (p₀ - 1 + kmax) q :=
        pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hdt_pow hC.le,
        mul_le_mul_of_nonneg_right hCdt_small (heps_nn r hrN (Fin.last kmax))]
    have hgron := (gronwall_sum_bound (x := fun r ↦ eps r (Fin.last kmax))
      (heps0 (Fin.last kmax)).le (by positivity) (by positivity) hlast_rec).2 n hn
    have hexp_eq : (N : ℝ) * (2 * C * dt) = 2 * C * tend := by rw [← hNdt]; ring
    rw [hexp_eq] at hgron
    refine hgron.trans ?_
    have hdt_nn : 0 ≤ dt ^ min (p₀ - 1 + kmax) q := by positivity
    dsimp only [C']
    nlinarith [hBmax_pos, hdt_nn]

/-- Unconditional proof of Proposition `` (`sec_convergence_analysis.tex:354-364`):
under Assumption `` (`IsSmoothLipschitz`) and `(M + 1)`-stage equidistant
Hermite–Birkhoff collocation (`q = 2 * (M + 1)`, `M ≥ 1`), Algorithm 1 converges with sweep-wise
orders `O(Δt^{\min(2 + k, q)})` for `k < k_max` and `O(Δt^{\min(1 + k_max, q)})` at the final
correction sweep `k = k_max` (`k_max ≥ 1`). -/
theorem exists_highOrder_convergence (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M : ℕ} (hM : 1 ≤ M) (kmax : ℕ) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ} {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ},
        0 < N → stepSize ode.tend N ≤ dt₀ →
        IsHBPCTrajectory ode T kmax (stepSize ode.tend N) sol →
        let dt := stepSize ode.tend N
        let eps := trajBlockError T kmax dt ode.w0 w sol
        (∀ n ≤ N, ∀ k : Fin (kmax + 1), k.1 < kmax →
          eps n k ≤ C * dt ^ min (2 + k.1) (2 * (M + 1))) ∧
        (1 ≤ kmax → ∀ n ≤ N,
          eps n (Fin.last kmax) ≤ C * dt ^ min (1 + kmax) (2 * (M + 1))) := by
  intro T
  obtain ⟨C₀, dt₀, hC₀, hdt₀, hrec⟩ :=
    exists_blockError_recurrence_bounds ode htend hreg hM kmax hw
  obtain ⟨C', dt₁, hC', hdt₁, hdt₁_le, hhigh⟩ :=
    highOrder_of_blockError_recurrence (kmax := kmax) (p₀ := 2) (q := 2 * (M + 1))
      (by omega) htend hC₀ hdt₀
  refine ⟨C', dt₁, hC', hdt₁, fun {N sol} hN hdt_le hsol ↦ ?_⟩
  rcases hrec hN (hdt_le.trans hdt₁_le) hsol with ⟨he0, he_zero, he_mid, he_last⟩
  exact hhigh hN hdt_le (fun n _ k ↦ trajBlockError_nonneg _ _ _ _ _ _ n k)
    he0 he_zero he_mid he_last

/-- Remark (`sec_convergence_analysis.tex:366-368`): for `1 ≤ kmax`, the final correction sweep
exponent `min (1 + kmax) q` equals the `(kmax - 1)`-st sweep exponent `min (2 + (kmax - 1)) q`,
reflecting that the final sweep does not increase the order in Algorithm 1. -/
theorem last_sweep_order_eq_prev_sweep_order {kmax : ℕ} (hkmax : 1 ≤ kmax) (q : ℕ) :
    min (1 + kmax) q = min (2 + (kmax - 1)) q := by congr 1; omega

/-- Endpoint high-order global error bound for `hbpcApprox` at `t = T_end` (`k_max ≥ 1`):
`|hbpcApprox ... kmax N - w T_end| ≤ C * Δt^{\min(1 + kmax, 2(M + 1))}`. -/
theorem hbpcApprox_highOrder_error (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M kmax : ℕ} (hM : 1 ≤ M) (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ),
          |hbpcApprox ode T (stepSize ode.tend N) hI hdI hT hθ hdt kmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ min (1 + kmax) (2 * (M + 1)) := by
  intro T
  obtain ⟨C, dt₀, hC, hdt₀, hhigh⟩ := exists_highOrder_convergence ode htend hreg hM kmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI hT {θ} hθ hdt ↦ ?_⟩
  have htraj := isHBPCTrajectory_hbpcTraj ode T (stepSize ode.tend N) hI hdI hT hθ hdt kmax
  exact (abs_hbpcApprox_sub_le_blockError ode hM hI hdI hT hN hθ hdt kmax w).trans
    ((hhigh hN hle htraj).2 hkmax N le_rfl)

/-- High-order endpoint error bound specialized to `hbTableau4` (`q = 4`, `\eqref{eq:butcher4}`). -/
theorem hbpcApprox_hbTableau4_error (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {kmax : ℕ} (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          (hT : hbTableau4.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ),
          |hbpcApprox ode hbTableau4 (stepSize ode.tend N) hI hdI hT hθ hdt kmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ min (1 + kmax) 4 := by
  obtain ⟨C, dt₀, hC, hdt₀, hbnd⟩ :=
    hbpcApprox_highOrder_error ode htend hreg (le_rfl : 1 ≤ 1) hkmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI hT {θ} hθ hdt ↦ ?_⟩
  revert hT; rw [hbTableau4_eq_hermiteBirkhoff]; intro hT
  simpa using hbnd hN hle hI hdI hT hθ hdt

/-- High-order endpoint error bound specialized to `hbTableau6` (`q = 6`, `\eqref{eq:butcher6}`). -/
theorem hbpcApprox_hbTableau6_error (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {kmax : ℕ} (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          (hT : hbTableau6.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ),
          |hbpcApprox ode hbTableau6 (stepSize ode.tend N) hI hdI hT hθ hdt kmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ min (1 + kmax) 6 := by
  obtain ⟨C, dt₀, hC, hdt₀, hbnd⟩ :=
    hbpcApprox_highOrder_error ode htend hreg (by omega : 1 ≤ 2) hkmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI hT {θ} hθ hdt ↦ ?_⟩
  revert hT; rw [hbTableau6_eq_hermiteBirkhoff]; intro hT
  simpa using hbnd hN hle hI hdI hT hθ hdt

/-- High-order endpoint error bound specialized to `hbTableau8` (`q = 8`, `\eqref{eq:butcher8}`). -/
theorem hbpcApprox_hbTableau8_error (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {kmax : ℕ} (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          (hT : hbTableau8.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ),
          |hbpcApprox ode hbTableau8 (stepSize ode.tend N) hI hdI hT hθ hdt kmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ min (1 + kmax) 8 := by
  obtain ⟨C, dt₀, hC, hdt₀, hbnd⟩ :=
    hbpcApprox_highOrder_error ode htend hreg (by omega : 1 ≤ 3) hkmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI hT {θ} hθ hdt ↦ ?_⟩
  revert hT; rw [hbTableau8_eq_hermiteBirkhoff]; intro hT
  simpa using hbnd hN hle hI hdI hT hθ hdt

end HighOrderConvergence

/-! ### Genuine Nonlinear Non-Constant IMEX Witness (`sinCosSplitODE`) -/

section NonlinearWitness

/-- Genuine nonlinear, non-constant split ODE `w'(t) = sin(w(t)) + cos(w(t))`, `w(0) = 0`, on
`[0, 1]`. -/
noncomputable def sinCosSplitODE : SplitODE ℝ where
  phiI := Real.sin
  phiE := Real.cos
  w0 := 0
  tend := 1

/-- Definitional unfolding of `sinCosSplitODE`. -/
lemma sinCosSplitODE_def : sinCosSplitODE = ⟨Real.sin, Real.cos, 0, 1⟩ := by rfl

@[simp, grind =] lemma sinCosSplitODE_phiI : sinCosSplitODE.phiI = Real.sin := by rfl
@[simp, grind =] lemma sinCosSplitODE_phiE : sinCosSplitODE.phiE = Real.cos := by rfl
@[simp, grind =] lemma sinCosSplitODE_w0 : sinCosSplitODE.w0 = 0 := by rfl
@[simp, grind =] lemma sinCosSplitODE_tend : sinCosSplitODE.tend = 1 := by rfl

/-- `sinCosSplitODE` satisfies Assumption `` (`IsSmoothLipschitz`) with
explicit Lipschitz constants `L_I = 1`, `L_E = 1`, `L_dI = 2`, `L_dE = 2`. -/
theorem isSmoothLipschitz_sinCosSplitODE : IsSmoothLipschitz sinCosSplitODE 1 1 2 2 := by
  rw [isSmoothLipschitz_iff, sinCosSplitODE_phiI, sinCosSplitODE_phiE]
  refine ⟨Real.contDiff_sin, Real.contDiff_cos, Real.lipschitzWith_sin, Real.lipschitzWith_cos,
    ?_, ?_⟩
  · have hfn : sinCosSplitODE.dPhii = fun x ↦ (Real.sin x + Real.cos x) * Real.cos x :=
      funext fun x ↦ by
        rw [SplitODE.dPhii_apply, SplitODE.phi_apply, sinCosSplitODE_phiI, sinCosSplitODE_phiE,
          (Real.hasDerivAt_sin x).hasFDerivAt.fderiv]; simp [smul_eq_mul]
    rw [hfn]
    have hderiv (x : ℝ) : HasDerivAt (fun y ↦ (Real.sin y + Real.cos y) * Real.cos y)
        ((Real.cos x + -Real.sin x) * Real.cos x +
          (Real.sin x + Real.cos x) * -Real.sin x) x :=
      ((Real.hasDerivAt_sin x).add (Real.hasDerivAt_cos x)).mul (Real.hasDerivAt_cos x)
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hderiv x).deriv, NNReal.coe_two, abs_le]
    constructor <;> nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x),
      sq_nonneg (Real.sin x + Real.cos x)]
  · have hfn : sinCosSplitODE.dPhie = fun x ↦ (Real.sin x + Real.cos x) * (-Real.sin x) :=
      funext fun x ↦ by
        rw [SplitODE.dPhie_apply, SplitODE.phi_apply, sinCosSplitODE_phiI, sinCosSplitODE_phiE,
          (Real.hasDerivAt_cos x).hasFDerivAt.fderiv]; simp [smul_eq_mul]
    rw [hfn]
    have hderiv (x : ℝ) : HasDerivAt (fun y ↦ (Real.sin y + Real.cos y) * (-Real.sin y))
        ((Real.cos x + -Real.sin x) * -Real.sin x +
          (Real.sin x + Real.cos x) * -Real.cos x) x :=
      ((Real.hasDerivAt_sin x).add (Real.hasDerivAt_cos x)).mul (Real.hasDerivAt_sin x).neg
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hderiv x).deriv, NNReal.coe_two, abs_le]
    constructor <;> nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x),
      sq_nonneg (Real.sin x + Real.cos x)]

/-- Global `2`-Lipschitz continuity of the total right-hand side `sinCosSplitODE.phi`. -/
theorem lipschitzWith_sinCosSplitODE_phi : LipschitzWith (1 + 1) sinCosSplitODE.phi := by
  rcases isSmoothLipschitz_iff.mp isSmoothLipschitz_sinCosSplitODE with ⟨_, _, hI, hE, _, _⟩
  exact lipschitzWith_phi hI hE

/-- High-order sweep-wise convergence instantiated on the genuine nonlinear split ODE
`sinCosSplitODE` with `M = 2`, `kmax = 5` (`q = 6`). -/
theorem sinCosSplitODE_highOrder_convergence :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes 2)
    let w := sinCosSplitODE.exactSol lipschitzWith_sinCosSplitODE_phi
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ} {sol : ℕ → Fin 6 → Fin 3 → ℝ},
        0 < N → stepSize 1 N ≤ dt₀ →
        IsHBPCTrajectory sinCosSplitODE T 5 (stepSize 1 N) sol →
        (∀ n ≤ N, ∀ k : Fin 6, k.1 < 5 →
          trajBlockError T 5 (stepSize 1 N) 0 w sol n k ≤ C * (stepSize 1 N) ^ (2 + k.1)) ∧
        (∀ n ≤ N,
          trajBlockError T 5 (stepSize 1 N) 0 w sol n (Fin.last 5) ≤ C * (stepSize 1 N) ^ 6) := by
  intro T w
  obtain ⟨C, dt₀, hC, hdt₀, hhigh⟩ := exists_highOrder_convergence sinCosSplitODE zero_lt_one
    isSmoothLipschitz_sinCosSplitODE (M := 2) (by omega) 5
    (isSplitODESolution_exactSol sinCosSplitODE lipschitzWith_sinCosSplitODE_phi)
  refine ⟨C, dt₀, hC, hdt₀, fun {N sol} hN hle hsol ↦ ?_⟩
  rcases hhigh hN hle hsol with ⟨hmid, hlast⟩
  refine ⟨fun n hn k hk ↦ ?_, fun n hn ↦ by simpa using hlast (by omega) n hn⟩
  have hmin : min (2 + k.1) (2 * (2 + 1)) = 2 + k.1 := by omega
  simpa [hmin] using hmid n hn k hk

/-- Closed non-vacuity and 6th-order convergence witness for `HBPC(6, 5)` on `sinCosSplitODE`
using the explicit 3-stage `hbTableau6`: there exist a global exact solution `w` (`w(0) = 0`,
`w'(t) = sin(w(t)) + cos(w(t))`), `C > 0`, and `N₀ > 0` such that for all `N ≥ N₀`, the Banach
contraction condition holds at `θ = 1 / 2` and `|hbpcApprox ... 5 N - w 1| ≤ C * Δt^6`. -/
theorem sinCosSplitODE_hbTableau6_sixth_order :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < N₀ ∧
      ∃ w : ℝ → ℝ, IsSplitODESolution sinCosSplitODE w ∧
        ∀ N : ℕ, N₀ ≤ N →
          ∃ (hI : LipschitzWith 1 sinCosSplitODE.phiI)
            (hdI : LipschitzWith 2 sinCosSplitODE.dPhii)
            (hdt : |stepSize sinCosSplitODE.tend N| * ↑(1 : ℝ≥0) +
              |stepSize sinCosSplitODE.tend N| ^ 2 / 2 * ↑(2 : ℝ≥0) ≤ (1 / 2 : ℝ)),
            |hbpcApprox sinCosSplitODE hbTableau6 (stepSize sinCosSplitODE.tend N)
                hI hdI hbTableau6_isInUnitInterval
                ⟨by norm_num, by norm_num⟩ hdt 5 N - w 1| ≤
              C * (stepSize sinCosSplitODE.tend N) ^ 6 := by
  have hreg := isSmoothLipschitz_sinCosSplitODE
  have hw := isSplitODESolution_exactSol sinCosSplitODE lipschitzWith_sinCosSplitODE_phi
  obtain ⟨C, dt₀, hC, hdt₀, hbnd⟩ :=
    hbpcApprox_hbTableau6_error sinCosSplitODE zero_lt_one hreg (kmax := 5) (by omega) hw
  let δ : ℝ := min dt₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hdt₀ (by positivity)
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (1 / δ)
  have hN₀_pos : 0 < N₀ := by
    by_contra h0
    have hzero : N₀ = 0 := by omega
    subst hzero; linarith [one_div_pos.mpr hδ_pos, (by simpa using hN₀_gt : (1 / δ : ℝ) < 0)]
  refine ⟨C, N₀, hC, hN₀_pos, sinCosSplitODE.exactSol lipschitzWith_sinCosSplitODE_phi, hw,
    fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN
  have hdt_pos : 0 < stepSize sinCosSplitODE.tend N := stepSize_pos zero_lt_one hN_pos
  have hdt_le_δ : stepSize sinCosSplitODE.tend N ≤ δ := by
    rw [sinCosSplitODE_tend, stepSize_apply, div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h2 := mul_le_mul_of_nonneg_right (hN₀_gt.le.trans (Nat.cast_le.mpr hN)) hδ_pos.le
    rw [one_div_mul_cancel hδ_pos.ne'] at h2; linarith
  have hdt_le_quarter : stepSize sinCosSplitODE.tend N ≤ 1 / 4 := hdt_le_δ.trans (min_le_right _ _)
  have hdt_contr : |stepSize sinCosSplitODE.tend N| * ↑(1 : ℝ≥0) +
      |stepSize sinCosSplitODE.tend N| ^ 2 / 2 * ↑(2 : ℝ≥0) ≤ (1 / 2 : ℝ) := by
    rw [abs_of_pos hdt_pos, NNReal.coe_one, NNReal.coe_two]; nlinarith
  rcases isSmoothLipschitz_iff.mp hreg with ⟨_, _, hI, _, hdI, _⟩
  exact ⟨hI, hdI, hdt_contr, by
    simpa [sinCosSplitODE_tend] using hbnd hN_pos (hdt_le_δ.trans (min_le_left _ _)) hI hdI
      hbTableau6_isInUnitInterval ⟨by norm_num, by norm_num⟩ hdt_contr⟩

end NonlinearWitness

end Papers.arxiv_2101_07846
