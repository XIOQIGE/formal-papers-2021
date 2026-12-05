module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dai, Xiaotong Shen, Wei Pan, "Two-level
   monotonic multistage recommender systems", arXiv:2110.06116 (v1),
   https://arxiv.org/abs/2110.06116, DOI: https://doi.org/10.1214/21-EJS1924. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06116.GeneralizationRate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Asymptotic Rate Verification, Minimax Specialization, and Non-Vacuity Witness

This module verifies that the explicit asymptotic rate `\eqref{thm:rate}` from Section 4 of Ben
Dai, Xiaotong Shen, and Wei Pan, *Two-level monotonic multistage recommender systems*
(`arXiv:2110.06116v1`), satisfies `SharpRateCondition` and Lemma 4 for
sufficiently large sample size $nm$, specializes Theorem 1 to the minimax case
$\alpha = \mu_{\mathrm{var}} = 1$, and constructs an unconditional non-degenerate joint-hypothesis
witness `theorem1_nonvacuity_witness`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06116.thmRateLogArg`
* `Papers.arxiv_2110_06116.sharpRateCondition_of_thmRate`,
  `Papers.arxiv_2110_06116.lemma_entropy_of_thmRate`
* `Papers.arxiv_2110_06116.theorem1_minimax_rate_explicit`,
  `Papers.arxiv_2110_06116.theorem1_minimax_rate`,
  `Papers.arxiv_2110_06116.theorem1_of_thmRate`
* `Papers.arxiv_2110_06116.theorem1_nonvacuity_witness`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* Theorem 1 rate formula `\eqref{thm:rate}` and minimax specialization (lines 515–521).
-/

public section

namespace Papers.arxiv_2110_06116

open MeasureTheory ProbabilityTheory BigOperators Real Set
open scoped Papers.arxiv_2110_06116

/-! ### 1. Rate Formula `\eqref{thm:rate}` and Minimax Specialization ($\alpha = \mu = 1$) -/

/-- Logarithmic argument in the generalization rate formula `\eqref{thm:rate}`
(`arXiv:2110.06116v1`, line 517). -/
noncomputable def thmRateLogArg (n m p₁ p₂ d₁ d₂ T K : ℕ)
    (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ) (JBar : ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ) * weightSqSum w * B * JBar *
    (p₁ + p₂ + d₁ + d₂ : ℝ) * (6 * (T : ℝ) ^ 3 + (T : ℝ) ^ 2 * (K : ℝ)) /
    ((max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ) : ℝ)

/-- Verification that for sufficiently large $n m$, an explicit threshold $\epsilon_{nm}^2$ of the
exact asymptotic form `\eqref{thm:rate}` with $\lambda \bar{J} = \epsilon_{nm}^2 / 4$ satisfies
`SharpRateCondition` and $\epsilon_{nm}^2 \le B$. -/
theorem sharpRateCondition_of_thmRate (p₁ p₂ d₁ d₂ T K : ℕ)
    (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (hT : 1 ≤ T) (hK : 1 ≤ K) (hκ : 1 ≤ p₁ + p₂ + d₁ + d₂)
    (L_V : NNReal) {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw_pos : 0 < weightSum w)
    (hw_sq : 0 < weightSqSum w)
    {μVar c₂ JBar : ℝ} (hμ0 : 0 ≤ μVar) (hμ2 : μVar ≤ 2) (hc2 : 0 < c₂) (hJBar : 1 ≤ JBar) :
    ∃ C_rate > 0, ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n * m →
      let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
      let N : ℝ := ((n * m : ℕ) : ℝ)
      let L_arg : ℝ := thmRateLogArg n m p₁ p₂ d₁ d₂ T K nCat mCat B w JBar
      let epsSq : ℝ := C_rate * (d * Real.log L_arg / N) ^ (1 / (2 - min 1 μVar))
      let lam : ℝ := epsSq / (4 * JBar)
      0 < epsSq ∧ epsSq ≤ B ∧ lam * JBar ≤ epsSq / 4 ∧
        SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar epsSq := by
  let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
  let M_loss : ℝ := B * weightSum w
  let L₀ : ℝ := √(weightSqSum w) * (L_V : ℝ) *
    (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √JBar * √((T : ℝ) * JBar + (K : ℝ)))
  let A_num : ℝ := 8 * L₀ * √JBar + 2 * M_loss
  let q : ℝ := min 1 μVar
  have hq0 : 0 ≤ q := le_min zero_le_one hμ0
  have hq1 : q ≤ 1 := min_le_left 1 μVar
  have hqμ : q ≤ μVar := min_le_right 1 μVar
  have h2mq_pos : 0 < 2 - q := by linarith
  have hd_ge1 : 1 ≤ d := by
    dsimp only [d]; exact_mod_cast le_max_right (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1
  have hd_pos : 0 < d := zero_lt_one.trans_le hd_ge1
  have hM_pos : 0 < M_loss := mul_pos hB hw_pos
  have hA_pos : 0 < A_num := by
    have : 0 ≤ L₀ := by dsimp only [L₀]; have := weightSqSum_nonneg w; positivity
    positivity
  let C_f : ℝ := weightSqSum w * B * JBar * (p₁ + p₂ + d₁ + d₂ : ℝ) *
    (6 * (T : ℝ) ^ 3 + (T : ℝ) ^ 2 * (K : ℝ)) / d
  have hC_f_pos : 0 < C_f := by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hκ_pos : (0 : ℝ) < (p₁ + p₂ + d₁ + d₂ : ℝ) := by exact_mod_cast hκ
    dsimp only [C_f]
    positivity
  let K_r : ℝ := 2 * (83360 * √c₂ * 4 ^ (μVar / 2) * √(8 : ℝ)) ^ (2 / (2 - q))
  let K_l : ℝ := 2 * (83360 * M_loss * 8)
  let K_v : ℝ := (4 * (83360 * √c₂ * 4 ^ (μVar / 2) * 8) ^ 2) ^ (1 / (2 - q))
  let K_m1 : ℝ := (83360 * M_loss * 8) ^ 2
  let K_m2 : ℝ := 83360 * M_loss * 64
  let C_rate : ℝ := max 1 (max K_r (max K_l (max K_v (max K_m1 K_m2))))
  have hC_rate_ge1 : 1 ≤ C_rate := le_max_left _ _
  have hC_rate_pos : 0 < C_rate := zero_lt_one.trans_le hC_rate_ge1
  let c_sig_min : ℝ := min M_loss (√c₂)
  have hc_sig_pos : 0 < c_sig_min := lt_min hM_pos (Real.sqrt_pos.mpr hc2)
  let B_rat : ℝ := max 1 (A_num / (c_sig_min * C_f))
  have hB_rat_ge1 : 1 ≤ B_rat := le_max_left _ _
  let eps_tgt : ℝ := min (min 1 ((B / C_rate) ^ (2 - q))) (1 / (8 * (83360 * M_loss) ^ 2))
  have heps_tgt_pos : 0 < eps_tgt := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  let M_thr : ℝ := max 2 (max (Real.exp (max 2 (1 + Real.log B_rat)) / C_f)
    (4 * d ^ 2 * C_f / eps_tgt ^ 2))
  let N₀ : ℕ := Nat.ceil M_thr + 1
  refine ⟨C_rate, hC_rate_pos, N₀, fun n m hnm ↦ ?_⟩
  intro d' N L_arg epsSq lam
  have hd'_eq : d' = d := rfl
  have hN_ge_thr : M_thr ≤ N := by
    have h1 : (N₀ : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hnm
    have h2 : M_thr ≤ (Nat.ceil M_thr : ℝ) := Nat.le_ceil M_thr
    have h3 : (Nat.ceil M_thr : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast Nat.le_succ _
    exact h2.trans (h3.trans h1)
  have hN_ge2 : 2 ≤ N := (le_max_left _ _).trans hN_ge_thr
  have hN_pos : 0 < N := by linarith [hN_ge2]
  have hN_ge_exp : Real.exp (max 2 (1 + Real.log B_rat)) / C_f ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge_thr
  have hN_ge_tgt : 4 * d ^ 2 * C_f / eps_tgt ^ 2 ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge_thr
  have hL_arg_eq : L_arg = C_f * N := by
    dsimp only [L_arg, thmRateLogArg, C_f, N, d]
    ring
  have hL_arg_ge_exp : Real.exp (max 2 (1 + Real.log B_rat)) ≤ L_arg := by
    rw [hL_arg_eq]
    exact ((div_le_iff₀ hC_f_pos).mp hN_ge_exp).trans_eq (mul_comm _ _)
  have hL_arg_pos : 0 < L_arg := lt_of_lt_of_le (Real.exp_pos _) hL_arg_ge_exp
  have hlog_ge : max 2 (1 + Real.log B_rat) ≤ Real.log L_arg := by
    have h1 := Real.log_le_log (Real.exp_pos _) hL_arg_ge_exp
    simpa [Real.log_exp] using h1
  have hlog_ge2 : 2 ≤ Real.log L_arg := (le_max_left _ _).trans hlog_ge
  have hlog_ge_B : 1 + Real.log B_rat ≤ Real.log L_arg := (le_max_right _ _).trans hlog_ge
  let r : ℝ := d * Real.log L_arg / N
  have hr_ge_two_div : 2 / N ≤ r := by
    dsimp only [r]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    calc (2 : ℝ) = 1 * 2 := by ring
      _ ≤ d * Real.log L_arg := mul_le_mul hd_ge1 hlog_ge2 (by norm_num) hd_pos.le
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos zero_lt_two hN_pos) hr_ge_two_div
  have hlog_le_sqrt : Real.log L_arg ≤ 2 * √L_arg := by
    have h1 : Real.log √L_arg ≤ √L_arg - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_arg_pos)
    have h2 : Real.log √L_arg = Real.log L_arg / 2 := Real.log_sqrt hL_arg_pos.le
    linarith
  have hr_le_tgt : r ≤ eps_tgt := by
    have hnum_sq : (2 * d * √C_f) ^ 2 ≤ (eps_tgt * √N) ^ 2 := by
      have h1 : 4 * d ^ 2 * C_f ≤ eps_tgt ^ 2 * N :=
        ((div_le_iff₀ (sq_pos_of_pos heps_tgt_pos)).mp hN_ge_tgt).trans_eq (mul_comm _ _)
      calc (2 * d * √C_f) ^ 2 = 4 * d ^ 2 * (√C_f) ^ 2 := by ring
        _ = 4 * d ^ 2 * C_f := by rw [Real.sq_sqrt hC_f_pos.le]
        _ ≤ eps_tgt ^ 2 * N := h1
        _ = eps_tgt ^ 2 * (√N) ^ 2 := by rw [Real.sq_sqrt hN_pos.le]
        _ = (eps_tgt * √N) ^ 2 := by ring
    have hnum_le : 2 * d * √C_f ≤ eps_tgt * √N := by
      have h := Real.sqrt_le_sqrt hnum_sq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
    calc r = d * Real.log L_arg / N := rfl
      _ ≤ d * (2 * √L_arg) / N := by gcongr
      _ = d * (2 * (√C_f * √N)) / N := by rw [hL_arg_eq, Real.sqrt_mul hC_f_pos.le]
      _ = (2 * d * √C_f) * √N / (√N * √N) := by rw [Real.mul_self_sqrt hN_pos.le]; ring
      _ = (2 * d * √C_f) / √N := mul_div_mul_right _ _ (Real.sqrt_pos.mpr hN_pos).ne'
      _ ≤ (eps_tgt * √N) / √N := div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
      _ = eps_tgt := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hN_pos).ne'
  have hr_le1 : r ≤ 1 := hr_le_tgt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_le_B : r ≤ (B / C_rate) ^ (2 - q) :=
    hr_le_tgt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_le_lin : r ≤ 1 / (8 * (83360 * M_loss) ^ 2) := hr_le_tgt.trans (min_le_right _ _)
  have heps_eq : epsSq = C_rate * r ^ (1 / (2 - q)) := rfl
  have heps_pos : 0 < epsSq := by rw [heps_eq]; positivity
  have heps_le_B : epsSq ≤ B := by
    rw [heps_eq]
    have h1 : r ^ (1 / (2 - q)) ≤ ((B / C_rate) ^ (2 - q)) ^ (1 / (2 - q)) :=
      rpow_le_rpow hr_pos.le hr_le_B (by positivity)
    rw [← rpow_mul (by positivity), mul_one_div_cancel h2mq_pos.ne', rpow_one] at h1
    calc C_rate * r ^ (1 / (2 - q)) ≤ C_rate * (B / C_rate) := mul_le_mul_of_nonneg_left h1
          hC_rate_pos.le
      _ = B := mul_div_cancel₀ _ hC_rate_pos.ne'
  have hlamJ_eq : lam * JBar = epsSq / 4 := by
    dsimp only [lam]
    have hJ : JBar ≠ 0 := by linarith
    field_simp [hJ]
  have hlamJ_le : lam * JBar ≤ epsSq / 4 := hlamJ_eq.le
  have hr_le_eps : r ≤ epsSq := by
    have h1 : r ^ (1 : ℝ) ≤ r ^ (1 / (2 - q)) := by
      refine rpow_le_rpow_of_exponent_ge hr_pos hr_le1 ?_
      rw [div_le_one h2mq_pos]
      linarith
    rw [rpow_one] at h1
    calc r ≤ 1 * r ^ (1 / (2 - q)) := by linarith
      _ ≤ C_rate * r ^ (1 / (2 - q)) := mul_le_mul_of_nonneg_right hC_rate_ge1 (by positivity)
  have heps_ge_two_div : 2 / N ≤ epsSq := hr_ge_two_div.trans hr_le_eps
  refine ⟨heps_pos, heps_le_B, hlamJ_le, ?_⟩
  rw [SharpRateCondition_def]
  let Γ₀ : ℝ := 1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) /
    min M_loss (√c₂ * (2 * epsSq) ^ (μVar / 2)))
  let σ₀ : ℝ := min M_loss (√c₂ * (2 * epsSq) ^ (μVar / 2))
  have hσ₀_pos : 0 < σ₀ := lt_min hM_pos (by positivity)
  have hσ₀_ge : c_sig_min / N ≤ σ₀ := by
    have hpow_ge : min 1 (2 * epsSq) ≤ (2 * epsSq) ^ (μVar / 2) := by
      rcases le_total (2 * epsSq) 1 with h1 | h1
      · calc min 1 (2 * epsSq) = 2 * epsSq := min_eq_right h1
          _ = (2 * epsSq) ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ (2 * epsSq) ^ (μVar / 2) :=
              rpow_le_rpow_of_exponent_ge (by positivity) h1 (by linarith)
      · calc min 1 (2 * epsSq) = 1 := min_eq_left h1
          _ = (1 : ℝ) ^ (μVar / 2) := (one_rpow _).symm
          _ ≤ (2 * epsSq) ^ (μVar / 2) := rpow_le_rpow zero_le_one h1 (by positivity)
    have hmin_ge : 1 / N ≤ min 1 (2 * epsSq) := by
      refine le_min ((div_le_one hN_pos).mpr (by linarith [hN_ge2])) ?_
      calc 1 / N ≤ 4 / N := div_le_div_of_nonneg_right (by norm_num) hN_pos.le
        _ = 2 * (2 / N) := by ring
        _ ≤ 2 * epsSq := mul_le_mul_of_nonneg_left heps_ge_two_div (by norm_num)
    refine le_min ?_ ?_
    · calc c_sig_min / N ≤ M_loss / N := div_le_div_of_nonneg_right (min_le_left _ _) hN_pos.le
        _ ≤ M_loss := div_le_self hM_pos.le (by linarith [hN_ge2])
    · calc c_sig_min / N ≤ √c₂ / N := div_le_div_of_nonneg_right (min_le_right _ _) hN_pos.le
        _ = √c₂ * (1 / N) := by ring
        _ ≤ √c₂ * (2 * epsSq) ^ (μVar / 2) :=
            mul_le_mul_of_nonneg_left (hmin_ge.trans hpow_ge) (Real.sqrt_nonneg _)
  have hΓ₀_le : Γ₀ ≤ 2 * Real.log L_arg := by
    have hratio_le : A_num / σ₀ ≤ B_rat * L_arg := by
      calc A_num / σ₀ ≤ A_num / (c_sig_min / N) :=
            div_le_div_of_nonneg_left hA_pos.le (div_pos hc_sig_pos hN_pos) hσ₀_ge
        _ = (A_num / (c_sig_min * C_f)) * (C_f * N) := by
            field_simp [hc_sig_pos.ne', hC_f_pos.ne', hN_pos.ne']
        _ ≤ B_rat * L_arg := by rw [hL_arg_eq]; gcongr; exact le_max_right _ _
    calc Γ₀ = 1 + Real.log (A_num / σ₀) := rfl
      _ ≤ 1 + Real.log (B_rat * L_arg) :=
          add_le_add le_rfl (Real.log_le_log (div_pos hA_pos hσ₀_pos) hratio_le)
      _ = (1 + Real.log B_rat) + Real.log L_arg := by
          rw [Real.log_mul (by linarith) hL_arg_pos.ne']; ring
      _ ≤ Real.log L_arg + Real.log L_arg := add_le_add hlog_ge_B le_rfl
      _ = 2 * Real.log L_arg := by ring
  have hdΓ_le : d' * Γ₀ / N ≤ 2 * r := by
    rw [hd'_eq]
    calc d * Γ₀ / N ≤ d * (2 * Real.log L_arg) / N := by gcongr
      _ = 2 * r := by dsimp only [r]; ring
  have hrate_var :
      2 * (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d' * Γ₀ / N)) ^ (1 / (1 - min 1 μVar / 2)) ≤
        epsSq := by
    let A_v : ℝ := 83360 * √c₂ * 4 ^ (μVar / 2) * √(8 : ℝ)
    have hA_v_nn : 0 ≤ A_v := by positivity
    have hexp_eq : 1 / (1 - min 1 μVar / 2) = 2 / (2 - q) := by
      dsimp only [q]
      field_simp
    have hbase : 83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d' * Γ₀ / N) ≤ A_v * √r := by
      calc 83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d' * Γ₀ / N)
          ≤ 83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * r) := by
            gcongr
            calc 4 * d' * Γ₀ / N = 4 * (d' * Γ₀ / N) := by ring
              _ ≤ 4 * (2 * r) := by gcongr
              _ = 8 * r := by ring
        _ = A_v * √r := by
            rw [Real.sqrt_mul (by norm_num)]; dsimp only [A_v]; ring
    have hpow : (A_v * √r) ^ (2 / (2 - q)) = A_v ^ (2 / (2 - q)) * r ^ (1 / (2 - q)) := by
      rw [mul_rpow hA_v_nn (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← rpow_mul hr_pos.le]
      congr 2; ring
    have hK_r : K_r ≤ C_rate := (le_max_left _ _).trans (le_max_right _ _)
    calc 2 * (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d' * Γ₀ / N)) ^ (1 / (1 - min 1 μVar / 2))
        ≤ 2 * (A_v * √r) ^ (2 / (2 - q)) := by
          rw [hexp_eq]
          gcongr
      _ = K_r * r ^ (1 / (2 - q)) := by rw [hpow]; dsimp only [K_r, A_v]; ring
      _ ≤ C_rate * r ^ (1 / (2 - q)) := mul_le_mul_of_nonneg_right hK_r (by positivity)
      _ = epsSq := rfl
  have hrate_lin : 2 * (83360 * M_loss * 4 * d' * Γ₀ / N) ≤ epsSq := by
    have hK_l : K_l ≤ C_rate :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    calc 2 * (83360 * M_loss * 4 * d' * Γ₀ / N)
        = 2 * (83360 * M_loss * 4 * (d' * Γ₀ / N)) := by ring
      _ ≤ 2 * (83360 * M_loss * 4 * (2 * r)) := by gcongr
      _ = K_l * r := by dsimp only [K_l]; ring
      _ ≤ C_rate * r := mul_le_mul_of_nonneg_right hK_l hr_pos.le
      _ ≤ C_rate * r ^ (1 / (2 - q)) := by
          have hr1 : r ^ (1 : ℝ) ≤ r ^ (1 / (2 - q)) :=
            rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by rw [div_le_one h2mq_pos]; linarith)
          rw [rpow_one] at hr1
          exact mul_le_mul_of_nonneg_left hr1 hC_rate_pos.le
  have hrate_lin_sqrt : 83360 * M_loss * √(4 * d' * Γ₀ / N) ≤ 1 := by
    have hsq : (83360 * M_loss * √(8 * r)) ^ 2 ≤ 1 ^ 2 := by
      have hr8 : r * (8 * (83360 * M_loss) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr_le_lin
      calc (83360 * M_loss * √(8 * r)) ^ 2
          = (83360 * M_loss) ^ 2 * (√(8 * r)) ^ 2 := by ring
        _ = (83360 * M_loss) ^ 2 * (8 * r) := by rw [Real.sq_sqrt (by positivity)]
        _ = r * (8 * (83360 * M_loss) ^ 2) := by ring
        _ ≤ 1 ^ 2 := by linarith
    have hle1 : 83360 * M_loss * √(8 * r) ≤ 1 := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq zero_le_one] at h
    calc 83360 * M_loss * √(4 * d' * Γ₀ / N) ≤ 83360 * M_loss * √(8 * r) := by
          gcongr
          calc 4 * d' * Γ₀ / N = 4 * (d' * Γ₀ / N) := by ring
            _ ≤ 4 * (2 * r) := by gcongr
            _ = 8 * r := by ring
      _ ≤ 1 := hle1
  have hmin_eq : min (epsSq / 2) (lam * JBar) = epsSq / 4 := by
    rw [hlamJ_eq]; exact min_eq_right (by linarith)
  have hv_var :
      83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * d' * Γ₀ / (lam * JBar * N)) ≤
        (min (epsSq / 2) (lam * JBar)) ^ ((1 - min 1 μVar) / 2) := by
    rw [hmin_eq, hlamJ_eq]
    let B_v : ℝ := 83360 * √c₂ * 4 ^ (μVar / 2) * 8
    have hB_v_nn : 0 ≤ B_v := by positivity
    have hK_v : K_v ≤ C_rate :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    have hK_v_pow : 4 * B_v ^ 2 ≤ C_rate ^ (2 - q) := by
      have h1 : K_v ^ (2 - q) ≤ C_rate ^ (2 - q) :=
        rpow_le_rpow (by positivity) hK_v h2mq_pos.le
      have h2 : K_v ^ (2 - q) = 4 * B_v ^ 2 := by
        dsimp only [K_v, B_v]
        rw [← rpow_mul (by positivity), one_div_mul_cancel h2mq_pos.ne', rpow_one]
      linarith
    have hB_v_pow : B_v ^ 2 * 4 ^ (1 - q) ≤ C_rate ^ (2 - q) := by
      have h4_le : (4 : ℝ) ^ (1 - q) ≤ (4 : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [rpow_one] at h4_le
      calc B_v ^ 2 * 4 ^ (1 - q) ≤ B_v ^ 2 * 4 := mul_le_mul_of_nonneg_left h4_le (sq_nonneg _)
        _ = 4 * B_v ^ 2 := by ring
        _ ≤ C_rate ^ (2 - q) := hK_v_pow
    have hsq_le : (B_v * √(r / epsSq)) ^ 2 ≤ ((epsSq / 4) ^ ((1 - q) / 2)) ^ 2 := by
      have hr_eps : r = (epsSq / C_rate) ^ (2 - q) := by
        dsimp only [epsSq]
        rw [mul_div_cancel_left₀ _ hC_rate_pos.ne', ← rpow_mul hr_pos.le,
          one_div_mul_cancel h2mq_pos.ne', rpow_one]
      have hr_div_eps : r / epsSq = epsSq ^ (1 - q) / C_rate ^ (2 - q) := by
        rw [hr_eps, div_rpow heps_pos.le hC_rate_pos.le]
        have heps_mul : epsSq ^ (2 - q) = epsSq ^ (1 - q) * epsSq := by
          have h1 : epsSq ^ ((1 - q) + 1) = epsSq ^ (1 - q) * epsSq ^ (1 : ℝ) :=
            rpow_add heps_pos (1 - q) 1
          rw [show (1 - q) + 1 = 2 - q by ring, rpow_one] at h1
          exact h1
        rw [heps_mul]
        field_simp [heps_pos.ne']
      calc (B_v * √(r / epsSq)) ^ 2
          = B_v ^ 2 * (√(r / epsSq)) ^ 2 := by ring
        _ = B_v ^ 2 * (r / epsSq) := by rw [Real.sq_sqrt (by positivity)]
        _ = (B_v ^ 2 / C_rate ^ (2 - q)) * epsSq ^ (1 - q) := by rw [hr_div_eps]; ring
        _ ≤ (1 / 4 ^ (1 - q)) * epsSq ^ (1 - q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            simpa using hB_v_pow
        _ = (epsSq / 4) ^ (1 - q) := by
            rw [div_rpow heps_pos.le (by norm_num)]; ring
        _ = ((epsSq / 4) ^ ((1 - q) / 2)) ^ 2 := by
            rw [← rpow_natCast ((epsSq / 4) ^ ((1 - q) / 2)) 2, ← rpow_mul (by positivity)]
            congr 2; push_cast; ring
    have hmain : B_v * √(r / epsSq) ≤ (epsSq / 4) ^ ((1 - q) / 2) := by
      have h := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
    have h64 : √(64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * d' * Γ₀ / ((epsSq / 4) * N))
        ≤ 83360 * √c₂ * 4 ^ (μVar / 2) * √(64 * (r / epsSq)) := by
          gcongr
          calc 8 * d' * Γ₀ / ((epsSq / 4) * N) = 32 * (d' * Γ₀ / N) / epsSq := by ring
            _ ≤ 32 * (2 * r) / epsSq := by gcongr
            _ = 64 * (r / epsSq) := by ring
      _ = B_v * √(r / epsSq) := by
          rw [Real.sqrt_mul (by norm_num), h64]
          dsimp only [B_v]; ring
      _ ≤ (epsSq / 4) ^ ((1 - min 1 μVar) / 2) := hmain
  have hr_div_eps_le : r / epsSq ≤ 1 / C_rate := by
    rw [div_le_div_iff₀ heps_pos hC_rate_pos]
    have hr1 : r ^ (1 : ℝ) ≤ r ^ (1 / (2 - q)) :=
      rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by rw [div_le_one h2mq_pos]; linarith)
    rw [rpow_one] at hr1
    calc r * C_rate = C_rate * r := by ring
      _ ≤ C_rate * r ^ (1 / (2 - q)) := mul_le_mul_of_nonneg_left hr1 hC_rate_pos.le
      _ = 1 * epsSq := by rw [← heps_eq, one_mul]
  have hv_lin1 : 83360 * M_loss * √(8 * d' * Γ₀ / (lam * JBar * N)) ≤ 1 := by
    rw [hlamJ_eq]
    have hK_m1 : K_m1 ≤ C_rate :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    have hsq : (83360 * M_loss * 8 * √(r / epsSq)) ^ 2 ≤ 1 ^ 2 := by
      calc (83360 * M_loss * 8 * √(r / epsSq)) ^ 2
          = K_m1 * (√(r / epsSq)) ^ 2 := by dsimp only [K_m1]; ring
        _ = K_m1 * (r / epsSq) := by rw [Real.sq_sqrt (by positivity)]
        _ ≤ C_rate * (1 / C_rate) := mul_le_mul hK_m1 hr_div_eps_le (by positivity) hC_rate_pos.le
        _ = 1 ^ 2 := by rw [mul_one_div_cancel hC_rate_pos.ne']; norm_num
    have hle1 : 83360 * M_loss * 8 * √(r / epsSq) ≤ 1 := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq zero_le_one] at h
    have h64 : √(64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 83360 * M_loss * √(8 * d' * Γ₀ / ((epsSq / 4) * N))
        ≤ 83360 * M_loss * √(64 * (r / epsSq)) := by
          gcongr
          calc 8 * d' * Γ₀ / ((epsSq / 4) * N) = 32 * (d' * Γ₀ / N) / epsSq := by ring
            _ ≤ 32 * (2 * r) / epsSq := by gcongr
            _ = 64 * (r / epsSq) := by ring
      _ = 83360 * M_loss * 8 * √(r / epsSq) := by
          rw [Real.sqrt_mul (by norm_num), h64]; ring
      _ ≤ 1 := hle1
  have hv_lin2 : 83360 * M_loss * (8 * d' * Γ₀ / (lam * JBar * N)) ≤ 1 := by
    rw [hlamJ_eq]
    have hK_m2 : K_m2 ≤ C_rate :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    calc 83360 * M_loss * (8 * d' * Γ₀ / ((epsSq / 4) * N))
        ≤ 83360 * M_loss * (64 * (r / epsSq)) := by
          gcongr
          calc 8 * d' * Γ₀ / ((epsSq / 4) * N) = 32 * (d' * Γ₀ / N) / epsSq := by ring
            _ ≤ 32 * (2 * r) / epsSq := by gcongr
            _ = 64 * (r / epsSq) := by ring
      _ = K_m2 * (r / epsSq) := by dsimp only [K_m2]; ring
      _ ≤ C_rate * (1 / C_rate) := mul_le_mul hK_m2 hr_div_eps_le (by positivity) hC_rate_pos.le
      _ = 1 := mul_one_div_cancel hC_rate_pos.ne'
  exact ⟨hrate_var, hrate_lin, hrate_lin_sqrt, hv_var, hv_lin1, hv_lin2⟩

/-- Asymptotic verification of **Lemma 4** for the explicit threshold
`\eqref{thm:rate}`: for fixed model and rate parameters, there exist $C_{\mathrm{rate}} > 0$
and $N_0 \in \mathbb{N}$ such that for all $n m \ge N_0$ and all distributions $\mu$, unit-scaled
covariates $X$, and $\bar{\theta}$ satisfying Assumption B, the $4\mathbb{E}[\mathcal{R}_{uv}]$
and $4\mathbb{E}[\mathcal{R}_{u0}]$ bounds hold uniformly across all shells. -/
theorem lemma_entropy_of_thmRate (p₁ p₂ d₁ d₂ T K Kbar : ℕ)
    (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (hT : 1 ≤ T) (hK_pos : 1 ≤ K) (hKbar : Kbar ≤ K) (hκ : 1 ≤ p₁ + p₂ + d₁ + d₂)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w) (hw_sq : 0 < weightSqSum w)
    {μVar c₂ JBar : ℝ} (hμ0 : 0 ≤ μVar) (hμ2 : μVar ≤ 2) (hc2 : 0 < c₂) (hJBar : 1 ≤ JBar) :
    ∃ C_rate > 0, ∃ N₀ : ℕ,
      ∀ {n m : ℕ}, 0 < n → 0 < m → N₀ ≤ n * m →
        ∀ (μ : Fin n → Fin m → Measure (PairObservation T))
          [∀ i j, IsProbabilityMeasure (μ i j)]
          {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat},
          (∀ i j, (X i j).IsUnitScaled) →
        ∀ {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar},
          θBar.IsNonneg → max (paramSqNorm θBar) 1 ≤ JBar →
          AssumptionBVariance (K := K) V B w μ X θBar μVar c₂ →
          let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
          let N : ℝ := ((n * m : ℕ) : ℝ)
          let L_arg : ℝ := thmRateLogArg n m p₁ p₂ d₁ d₂ T K nCat mCat B w JBar
          let epsSq : ℝ := C_rate * (d * Real.log L_arg / N) ^ (1 / (2 - min 1 μVar))
          let lam : ℝ := epsSq / (4 * JBar)
          (∀ {u v : ℕ}, 1 ≤ u → 1 ≤ v →
            4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
                absEmpiricalRademacherComplexity
                  (euclidExcessContrast (K := K) V B w X θBar ''
                    excessShell (K := K) V B w μ X θBar epsSq JBar u v) x
                  ∂Measure.pi (pairSampleMeasure μ) ≤
              shellThreshold epsSq lam JBar u v) ∧
          (∀ {u : ℕ}, 1 ≤ u →
            4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
                absEmpiricalRademacherComplexity
                  (euclidExcessContrast (K := K) V B w X θBar ''
                    excessShellZero (K := K) V B w μ X θBar epsSq JBar u) x
                  ∂Measure.pi (pairSampleMeasure μ) ≤
              shellZeroThreshold epsSq u) := by
  obtain ⟨C_rate, hC_rate, N₀, hN₀⟩ := sharpRateCondition_of_thmRate p₁ p₂ d₁ d₂ T K nCat mCat
    hT hK_pos hκ L_V hB hw_pos hw_sq hμ0 hμ2 hc2 hJBar
  refine ⟨C_rate, hC_rate, N₀, fun hn hm hnm ↦ fun μ ↦ fun hX ↦ fun hθBar hJBar_ge hBvar ↦ ?_⟩
  intro d N L_arg epsSq lam
  obtain ⟨heps_pos, _, _, heps_rate⟩ := hN₀ _ _ hnm
  have hJBar_pos : 0 < JBar := lt_of_lt_of_le zero_lt_one hJBar
  have hlam : 0 < lam := div_pos heps_pos (mul_pos (by norm_num) hJBar_pos)
  exact ⟨fun hu hv ↦ lemma_entropy_shell_sharp hn hm hKbar hLip hV_nn hB hw hw_pos μ hX hθBar
      hBvar hlam hJBar_ge heps_pos heps_rate hu hv,
    fun hu ↦ lemma_entropy_zero_shell_sharp hn hm hKbar hLip hV_nn hB hw hw_pos μ hX hθBar hBvar
      hlam hJBar_ge heps_pos heps_rate hu⟩

/-- Explicit-constant minimax rate specialization of **Theorem 1** at
$\alpha = \mu_{\mathrm{var}} = 1$, with prefactor $6$ and decay rate `theorem1DecayRate`. -/
theorem theorem1_minimax_rate_explicit {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    (hB_bar : ∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
      V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B)
    {c₁ c₂ : ℝ}
    (hAconv : AssumptionAConversion (K := K) V B w μ X θBar 1 c₁)
    (hBvar : AssumptionBVariance (K := K) V B w μ X θBar 1 c₂)
    {lam JBar epsSq : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    (heps : 0 < epsSq) (heps_B : epsSq ≤ B) (hlamJ_eps : lam * JBar ≤ epsSq / 4)
    (heps_rate : SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w 1 c₂ lam JBar epsSq)
    (θHat : (Fin n → Fin m → PairObservation T) → LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (hθHat_nn : ∀ Z, (θHat Z).IsNonneg)
    (hθHat_min : ∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
      empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
        empiricalRegLoss V w lam lam lam X Z θ) :
    (Measure.pi (pairSampleMeasure μ)).real
      {x : (Fin n × Fin m) → PairSample n m T |
        c₁ * epsSq ≤
          scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
            scoreMisclassError w μ (latentScoreFamily X θBar)} ≤
      6 * Real.exp (-theorem1DecayRate B w 1 c₂ * ((n * m : ℕ) : ℝ) * (lam * JBar)) := by
  have hbound := theorem1_generalization_bound_le_explicit hn hm hK hLip hV_nn hB hw hw_pos μ hX
    hθBar hB_bar zero_lt_one hAconv hBvar hlam hJBar_ge heps heps_B hlamJ_eps heps_rate θHat
    hθHat_nn hθHat_min
  simpa only [rpow_one, min_self, show (2 : ℝ) - 1 = 1 by norm_num] using hbound

/-- Minimax rate specialization of **Theorem 1** at
$\alpha = \mu_{\mathrm{var}} = 1$, yielding the $O((\Lambda + T) K \log(\cdots) / (nm))$
exponential concentration bound with uniform constants $c_3, c_4 > 0$ depending only on
$(B, w, c_2)$. -/
theorem theorem1_minimax_rate {T : ℕ} {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w) {c₂ : ℝ} :
    ∃ c₃ > 0, ∃ c₄ > 0,
      ∀ {n m p₁ p₂ d₁ d₂ K Kbar : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ},
        0 < n → 0 < m → Kbar ≤ K →
        ∀ {V : ℝ → ℝ} {L_V : NNReal}, LipschitzWith L_V V → (∀ u, 0 ≤ V u) →
        ∀ (μ : Fin n → Fin m → Measure (PairObservation T))
          [∀ i j, IsProbabilityMeasure (μ i j)]
          {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat},
          (∀ i j, (X i j).IsUnitScaled) →
        ∀ {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar}, θBar.IsNonneg →
          (∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
            V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B) →
        ∀ {c₁ : ℝ}, AssumptionAConversion (K := K) V B w μ X θBar 1 c₁ →
          AssumptionBVariance (K := K) V B w μ X θBar 1 c₂ →
        ∀ {lam JBar epsSq : ℝ}, 0 < lam → max (paramSqNorm θBar) 1 ≤ JBar →
          0 < epsSq → epsSq ≤ B → lam * JBar ≤ epsSq / 4 →
          SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w 1 c₂ lam JBar epsSq →
        ∀ (θHat : (Fin n → Fin m → PairObservation T) →
            LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K),
          (∀ Z, (θHat Z).IsNonneg) →
          (∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
            empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
              empiricalRegLoss V w lam lam lam X Z θ) →
          (Measure.pi (pairSampleMeasure μ)).real
            {x : (Fin n × Fin m) → PairSample n m T |
              c₁ * epsSq ≤
                scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
                  scoreMisclassError w μ (latentScoreFamily X θBar)} ≤
            c₃ * Real.exp (-c₄ * ((n * m : ℕ) : ℝ) * (lam * JBar)) := by
  exact ⟨6, by norm_num, theorem1DecayRate B w 1 c₂, theorem1DecayRate_pos hB hw_pos 1 c₂,
    fun hn hm hK ↦ fun hLip hV_nn μ ↦ fun hX ↦ fun hθBar hB_bar ↦ fun hAconv hBvar ↦
      fun hlam hJBar_ge heps heps_B hlamJ_eps heps_rate θHat hθHat_nn hθHat_min ↦
      theorem1_minimax_rate_explicit hn hm hK hLip hV_nn hB hw hw_pos μ hX hθBar hB_bar hAconv
        hBvar hlam hJBar_ge heps heps_B hlamJ_eps heps_rate θHat hθHat_nn hθHat_min⟩

/-- Asymptotic **Theorem 1** (`\label{theorem1}`, `\eqref{thm:rate}`): for sufficiently large
sample size $nm \ge N_0$, the explicit rate $\epsilon_{nm}^2$ of `\eqref{thm:rate}` with
$\lambda = \epsilon_{nm}^2 / (4 \bar{J})$ directly yields the exponential tail bound on excess
misclassification regret with uniform constants $c_3, c_4 > 0$ and no separate rate-condition
hypothesis. -/
theorem theorem1_of_thmRate (p₁ p₂ d₁ d₂ T K Kbar : ℕ)
    (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (hT : 1 ≤ T) (hK_pos : 1 ≤ K) (hKbar : Kbar ≤ K) (hκ : 1 ≤ p₁ + p₂ + d₁ + d₂)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w) (hw_sq : 0 < weightSqSum w)
    {μVar c₂ JBar : ℝ} (hμ0 : 0 ≤ μVar) (hμ2 : μVar ≤ 2) (hc2 : 0 < c₂) (hJBar : 1 ≤ JBar) :
    ∃ C_rate > 0, ∃ N₀ : ℕ, ∃ c₃ > 0, ∃ c₄ > 0,
      ∀ {n m : ℕ}, 0 < n → 0 < m → N₀ ≤ n * m →
        ∀ (μ : Fin n → Fin m → Measure (PairObservation T))
          [∀ i j, IsProbabilityMeasure (μ i j)]
          {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat},
          (∀ i j, (X i j).IsUnitScaled) →
        ∀ {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar},
          θBar.IsNonneg → max (paramSqNorm θBar) 1 ≤ JBar →
          (∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
            V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B) →
        ∀ {α c₁ : ℝ}, AssumptionAConversion (K := K) V B w μ X θBar α c₁ →
          AssumptionBVariance (K := K) V B w μ X θBar μVar c₂ →
        ∀ (θHat : (Fin n → Fin m → PairObservation T) →
            LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K),
          (∀ Z, (θHat Z).IsNonneg) →
          (let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
           let N : ℝ := ((n * m : ℕ) : ℝ)
           let L_arg : ℝ := thmRateLogArg n m p₁ p₂ d₁ d₂ T K nCat mCat B w JBar
           let epsSq : ℝ := C_rate * (d * Real.log L_arg / N) ^ (1 / (2 - min 1 μVar))
           let lam : ℝ := epsSq / (4 * JBar)
           (∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
             empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
               empiricalRegLoss V w lam lam lam X Z θ) →
           (Measure.pi (pairSampleMeasure μ)).real
             {x : (Fin n × Fin m) → PairSample n m T |
               c₁ * epsSq ^ α <
                 scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
                   scoreMisclassError w μ (latentScoreFamily X θBar)} ≤
             c₃ * Real.exp (-c₄ * ((n * m : ℕ) : ℝ) * (lam * JBar) ^ (2 - min 1 μVar))) := by
  obtain ⟨C_rate, hC_rate, N₀, hN₀⟩ := sharpRateCondition_of_thmRate p₁ p₂ d₁ d₂ T K nCat mCat
    hT hK_pos hκ L_V hB hw_pos hw_sq hμ0 hμ2 hc2 hJBar
  refine ⟨C_rate, hC_rate, N₀, 6, by norm_num, theorem1DecayRate B w μVar c₂,
    theorem1DecayRate_pos hB hw_pos μVar c₂,
    fun hn hm hnm ↦ fun μ ↦ fun hX ↦ fun hθBar hJBar_ge hB_bar ↦ fun hAconv hBvar ↦
      fun θHat hθHat_nn ↦ ?_⟩
  intro d N L_arg epsSq lam hθHat_min
  obtain ⟨heps_pos, heps_B, hlamJ_eps, heps_rate⟩ := hN₀ _ _ hnm
  have hJBar_pos : 0 < JBar := lt_of_lt_of_le zero_lt_one hJBar
  have hlam : 0 < lam := div_pos heps_pos (mul_pos (by norm_num) hJBar_pos)
  exact theorem1_generalization_bound_explicit hn hm hKbar hLip hV_nn hB hw hw_pos μ hX hθBar
    hB_bar hAconv hBvar hlam hJBar_ge heps_pos heps_B hlamJ_eps heps_rate θHat hθHat_nn
    hθHat_min

/-! ### 2. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate joint witness satisfying all hypotheses of
`theorem1_minimax_rate_explicit`, `theorem1_minimax_rate`, and `theorem1_generalization_bound_le`
(with $T = 2$, $\bar{K} = 2 < K = 3$, $m = 2$, $n \ge 2$, non-constant unit-scaled covariates,
distinct pair laws $\mu_{ij}$, and the $\psi$-loss $V = \psi$). -/
theorem theorem1_nonvacuity_witness :
    ∃ (n m p₁ p₂ d₁ d₂ T K Kbar : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
      (V : ℝ → ℝ) (L_V : NNReal) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
      (μ : Fin n → Fin m → Measure (PairObservation T))
      (_ : ∀ i j, IsProbabilityMeasure (μ i j))
      (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
      (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
      (c₁ c₂ lam JBar epsSq : ℝ)
      (θHat : (Fin n → Fin m → PairObservation T) → LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K),
      2 ≤ n ∧ 2 ≤ m ∧ T = 2 ∧ Kbar = 2 ∧ K = 3 ∧
      (∃ i₁ j₁ i₂ j₂, X i₁ j₁ ≠ X i₂ j₂) ∧
      (∃ i₁ j₁ i₂ j₂, μ i₁ j₁ ≠ μ i₂ j₂) ∧
      0 < n ∧ 0 < m ∧ Kbar ≤ K ∧
      LipschitzWith L_V V ∧ (∀ u, 0 ≤ V u) ∧ 0 < B ∧
      (∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) ∧ 0 < weightSum w ∧
      (∀ i j, (X i j).IsUnitScaled) ∧ θBar.IsNonneg ∧
      (∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
        V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B) ∧
      AssumptionAConversion (K := K) V B w μ X θBar 1 c₁ ∧
      AssumptionBVariance (K := K) V B w μ X θBar 1 c₂ ∧
      0 < lam ∧ max (paramSqNorm θBar) 1 ≤ JBar ∧ 0 < epsSq ∧ epsSq ≤ B ∧
      lam * JBar ≤ epsSq / 4 ∧
      SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w 1 c₂ lam JBar epsSq ∧
      (∀ Z, (θHat Z).IsNonneg) ∧
      (∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
        empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
          empiricalRegLoss V w lam lam lam X Z θ) ∧
      0 < theorem1DecayRate B w 1 c₂ ∧
      (Measure.pi (pairSampleMeasure μ)).real
        {x : (Fin n × Fin m) → PairSample n m T |
          c₁ * epsSq ≤
            scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
              scoreMisclassError w μ (latentScoreFamily X θBar)} ≤
        6 * Real.exp (-theorem1DecayRate B w 1 c₂ * ((n * m : ℕ) : ℝ) * (lam * JBar)) := by
  let p₁ := 2
  let p₂ := 1
  let d₁ := 0
  let d₂ := 0
  let T := 2
  let Kbar := 2
  let K := 3
  let nCat : Fin 0 → ℕ := Fin.elim0
  let mCat : Fin 0 → ℕ := Fin.elim0
  let V : ℝ → ℝ := Statistics.psiLoss
  let L_V : NNReal := 1
  let B : ℝ := 1
  let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  have hw : ∀ p ∈ stagePairs 2, 0 ≤ w p.1 p.2 := fun _ _ ↦ zero_le_one
  have hcard_sp : (stagePairs 2).card = 3 := by rw [card_stagePairs]
  have hw_pos : 0 < weightSum w := by
    rw [weightSum_def]
    simp [w, hcard_sp]
  have hw_sq : 0 < weightSqSum w := by
    rw [weightSqSum_def]
    simp [w, hcard_sp]
  let θBar : LatentFactorParams 2 1 0 0 Fin.elim0 Fin.elim0 2 2 :=
    { userMat := ![![2, 0], ![0, 1]]
      itemMat := ![![1], ![1]]
      userCat := fun l ↦ Fin.elim0 l
      itemCat := fun l ↦ Fin.elim0 l
      stageVec := fun _ k ↦ if k = 0 then 0 else 2 }
  have hθBar : θBar.IsNonneg := by
    rw [LatentFactorParams.isNonneg_iff]
    refine ⟨?_, ?_, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, ?_⟩
    · intro k c; fin_cases k <;> fin_cases c <;> norm_num [θBar]
    · intro k c; fin_cases k <;> fin_cases c <;> norm_num [θBar]
    · intro r k; fin_cases k <;> norm_num [θBar]
  let JBar : ℝ := max (paramSqNorm θBar) 1
  have hJBar : 1 ≤ JBar := le_max_right _ 1
  let c₂ : ℝ := weightSum w
  have hc₂ : 0 < c₂ := hw_pos
  obtain ⟨C_rate, _hC_rate, N₀, hN₀⟩ :=
    sharpRateCondition_of_thmRate 2 1 0 0 2 3 Fin.elim0 Fin.elim0
    (by norm_num) (by norm_num) (by norm_num) 1 (B := 1) zero_lt_one hw_pos hw_sq
    zero_le_one (by norm_num) hc₂ hJBar
  let n : ℕ := N₀ + 2
  let m : ℕ := 2
  have hn : 0 < n := by omega
  have hm : 0 < m := by norm_num
  have hnm_ge : N₀ ≤ n * m := by dsimp only [n, m]; omega
  obtain ⟨heps_pos, heps_B, hlamJ_eps, heps_rate⟩ := hN₀ n m hnm_ge
  let d : ℝ := (max (paramDim 2 1 0 0 Fin.elim0 Fin.elim0 2 3) 1 : ℕ)
  let N : ℝ := ((n * m : ℕ) : ℝ)
  let L_arg : ℝ := thmRateLogArg n m 2 1 0 0 2 3 Fin.elim0 Fin.elim0 1 w JBar
  let epsSq : ℝ := C_rate * (d * Real.log L_arg / N) ^ (1 / (2 - min 1 (1 : ℝ)))
  let lam : ℝ := epsSq / (4 * JBar)
  have hlam : 0 < lam := div_pos heps_pos (by linarith)
  let zPos : PairObservation 2 := ⟨true, fun _ ↦ true⟩
  let zNeg : PairObservation 2 := ⟨true, fun _ ↦ false⟩
  have hz_ne : zPos ≠ zNeg := by
    intro h
    have := congrArg (fun z ↦ z.stagePos 0) h
    simp [zPos, zNeg] at this
  have hzPos_out : ∀ t : Fin 3, zPos.outcome t = 1 :=
    Fin.cases (PairObservation.outcome_zero zPos) fun r ↦ by
      simp [PairObservation.outcome_succ, zPos]
  have hzNeg_out0 : zNeg.outcome 0 = 1 := PairObservation.outcome_zero zNeg
  have hzNeg_out_ne : ∀ t : Fin 3, t ≠ 0 → zNeg.outcome t = -1 :=
    Fin.cases (fun h ↦ absurd rfl h) fun r _ ↦ by
      simp [PairObservation.outcome_succ, zNeg]
  have hzPos_mono : zPos.IsMonotonicChain := by
    rw [PairObservation.isMonotonicChain_iff]
    intro r hr
    exfalso
    linarith [hzPos_out r.castSucc]
  have hzNeg_mono : zNeg.IsMonotonicChain := by
    rw [PairObservation.isMonotonicChain_iff]
    intro r _
    simp [PairObservation.outcome_succ, zNeg]
  let μ : Fin n → Fin 2 → Measure (PairObservation 2) := fun _ j ↦
    if j = 0 then Measure.dirac zPos else Measure.dirac zNeg
  have hμ_prob : ∀ i j, IsProbabilityMeasure (μ i j) := fun i j ↦ by
    dsimp only [μ]
    split_ifs <;> infer_instance
  let xPos : PairCovariates 2 1 0 0 Fin.elim0 Fin.elim0 :=
    ⟨⟨![1, 0], fun l ↦ Fin.elim0 l⟩, ⟨![1], fun l ↦ Fin.elim0 l⟩⟩
  let xNeg : PairCovariates 2 1 0 0 Fin.elim0 Fin.elim0 :=
    ⟨⟨![0, 1], fun l ↦ Fin.elim0 l⟩, ⟨![1], fun l ↦ Fin.elim0 l⟩⟩
  have hx_ne : xPos ≠ xNeg := by
    intro h
    have := congrArg (fun x ↦ x.user.num 0) h
    simp [xPos, xNeg] at this
  let X : Fin n → Fin 2 → PairCovariates 2 1 0 0 Fin.elim0 Fin.elim0 := fun _ j ↦
    if j = 0 then xPos else xNeg
  have hX_scaled : ∀ i j, (X i j).IsUnitScaled := fun i j ↦ by
    dsimp only [X]
    split_ifs
    · rw [PairCovariates.isUnitScaled_iff, UserCovariates.isUnitScaled_iff,
        ItemCovariates.isUnitScaled_iff]
      refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩ <;> fin_cases c <;> simp [xPos]
    · rw [PairCovariates.isUnitScaled_iff, UserCovariates.isUnitScaled_iff,
        ItemCovariates.isUnitScaled_iff]
      refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩ <;> fin_cases c <;> simp [xNeg]
  have hbar_pos : ∀ p ∈ stagePairs 2, 1 ≤ latentPairScore θBar xPos p.1 p.2 := fun p _ ↦ by
    rw [latentPairScore_eq_sum_stageFactorVec]
    have h0 : userLatentVec θBar xPos.user 0 * itemLatentVec θBar xPos.item 0 *
        stageFactorVec θBar p.1 p.2 0 = 2 := by
      simp [userLatentVec_apply, itemLatentVec_apply, stageFactorVec_apply, θBar, xPos]
    have h1 : userLatentVec θBar xPos.user 1 * itemLatentVec θBar xPos.item 1 *
        stageFactorVec θBar p.1 p.2 1 = 0 := by
      simp [userLatentVec_apply, itemLatentVec_apply, θBar, xPos]
    rw [Fin.sum_univ_two, h0, h1]
    norm_num
  have hbar_neg : ∀ p ∈ stagePairs 2, latentPairScore θBar xNeg p.1 p.2 ≤ -1 := fun p hp ↦ by
    rw [mem_stagePairs] at hp
    rw [latentPairScore_eq_sum_stageFactorVec]
    have h0 : userLatentVec θBar xNeg.user 0 * itemLatentVec θBar xNeg.item 0 *
        stageFactorVec θBar p.1 p.2 0 = 0 := by
      simp [userLatentVec_apply, itemLatentVec_apply, θBar, xNeg]
    have h1 : userLatentVec θBar xNeg.user 1 * itemLatentVec θBar xNeg.item 1 *
        stageFactorVec θBar p.1 p.2 1 ≤ -1 := by
      have hu1 : userLatentVec θBar xNeg.user 1 = 1 := by
        simp [userLatentVec_apply, θBar, xNeg]
      have hv1 : itemLatentVec θBar xNeg.item 1 = 1 := by
        simp [itemLatentVec_apply, θBar, xNeg]
      rw [hu1, hv1, one_mul, one_mul, stageFactorVec_apply]
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        simp [θBar, Fin.sum_univ_two] at hp ⊢ <;> norm_num
    rw [Fin.sum_univ_two, h0, zero_add]
    exact h1
  have hloss_bar_pos : ∀ f, obsSurrogateLoss V w f zPos =
      ∑ p ∈ stagePairs 2, w p.1 p.2 * V (f p.1 p.2) := fun f ↦ by
    rw [obsSurrogateLoss_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hzPos_out p.1, hzPos_out p.2, PairObservation.delta_true]
    simp
  have hbar_surr_zPos : ∀ f, f = latentPairScore θBar xPos →
      truncObsSurrogateLoss V 1 w f zPos = 0 := fun f hf ↦ by
    subst hf
    rw [truncObsSurrogateLoss_eq_of_le w _ (fun p _ y _ ↦ Statistics.psiLoss_le_one _),
      hloss_bar_pos]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    dsimp only [V]
    rw [Statistics.psiLoss_of_one_le (hbar_pos p hp), mul_zero]
  have hbar_surr_zNeg : truncObsSurrogateLoss V 1 w (latentPairScore θBar xNeg) zNeg = 0 := by
    rw [truncObsSurrogateLoss_eq_of_le w _ (fun p _ y _ ↦ Statistics.psiLoss_le_one _),
      obsSurrogateLoss_def]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_lt := mem_stagePairs.mp hp
    have hb_ne : p.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hp_lt)
    by_cases ha : p.1 = 0
    · rw [ha, hzNeg_out0, hzNeg_out_ne p.2 hb_ne]
      have hneg := hbar_neg p hp
      rw [ha] at hneg
      rw [neg_one_mul, Statistics.psiLoss_of_one_le (by linarith)]
      ring
    · rw [hzNeg_out_ne p.1 ha]
      simp [show (-1 : ℝ) ≠ 1 by norm_num]
  have hbar_cost_zero :
      truncPopulationSurrogateCost V 1 w μ (latentScoreFamily X θBar) = 0 := by
    simp only [truncPopulationSurrogateCost_def, populationSurrogateCost_def,
      ← truncObsSurrogateLoss_def]
    have hsum0 : ∑ i : Fin n, ∑ j : Fin 2,
        ∫ z, truncObsSurrogateLoss V 1 w (latentScoreFamily X θBar i j) z ∂(μ i j) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [μ, X]
      split_ifs with hj
      · rw [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
        have hsc : latentScoreFamily (fun _ j ↦ if j = 0 then xPos else xNeg) θBar i j =
            latentPairScore θBar xPos := by
          ext a b; simp [latentScoreFamily_apply, hj]
        exact hbar_surr_zPos _ hsc
      · rw [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
        have hsc : latentScoreFamily (fun _ j ↦ if j = 0 then xPos else xNeg) θBar i j =
            latentPairScore θBar xNeg := by
          ext a b; simp [latentScoreFamily_apply, hj]
        rw [hsc]
        exact hbar_surr_zNeg
    rw [hsum0, mul_zero]
  have hbar_err_zero : scoreMisclassError w μ (latentScoreFamily X θBar) = 0 := by
    simp only [scoreMisclassError_def, multistageMisclassError_def, pairwiseMisclassError_def]
    have hsum0 : ∑ i : Fin n, ∑ j : Fin 2,
        ∫ z, obsMisclassLoss w (scoreToDecision (latentScoreFamily X θBar i j)) z ∂(μ i j) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [μ, X]
      split_ifs with hj
      · rw [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable, obsMisclassLoss_def]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hsc : latentScoreFamily (fun _ j ↦ if j = 0 then xPos else xNeg) θBar i j =
            latentPairScore θBar xPos := by
          ext a b; simp [latentScoreFamily_apply, hj]
        rw [hsc, hzPos_out p.1, hzPos_out p.2, scoreToDecision_one, one_mul]
        have hgt : 0 < latentPairScore θBar xPos p.1 p.2 := by linarith [hbar_pos p hp]
        simp [not_le.mpr hgt]
      · rw [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable, obsMisclassLoss_def]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hsc : latentScoreFamily (fun _ j ↦ if j = 0 then xPos else xNeg) θBar i j =
            latentPairScore θBar xNeg := by
          ext a b; simp [latentScoreFamily_apply, hj]
        rw [hsc]
        have hp_lt := mem_stagePairs.mp hp
        have hb_ne : p.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hp_lt)
        by_cases ha : p.1 = 0
        · rw [ha, hzNeg_out0, hzNeg_out_ne p.2 hb_ne, scoreToDecision_one]
          have hneg := hbar_neg p hp
          rw [ha] at hneg
          have hlt' : ¬ (0 ≤ latentPairScore θBar xNeg 0 p.2) := by linarith
          simp [hlt']
        · rw [hzNeg_out_ne p.1 ha, hzNeg_out_ne p.2 hb_ne, scoreToDecision_neg_one]
          norm_num
    rw [hsum0, mul_zero]
  have hobs_mis_le_surr : ∀ (fij : Fin 3 → Fin 3 → ℝ) (z : PairObservation 2),
      z.IsMonotonicChain →
      obsMisclassLoss w (scoreToDecision fij) z ≤ truncObsSurrogateLoss V 1 w fij z := by
    intro fij z hz_mono
    rw [obsMisclassLoss_def, truncObsSurrogateLoss_eq_of_le w _
      (fun p _ y _ ↦ Statistics.psiLoss_le_one _), obsSurrogateLoss_def]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp' := mem_stagePairs.mp hp
    rcases z.outcome_eq_one_or_neg_one p.1 with ho1 | ho1
    · rw [ho1, scoreToDecision_one]
      have hif : (if z.outcome p.2 * fij p.1 p.2 ≤ 0 then (1 : ℝ) else 0) ≤
          V (z.outcome p.2 * fij p.1 p.2) := by
        dsimp only [V]
        split_ifs with hle
        · exact (Statistics.psiLoss_of_nonpos hle).ge
        · exact Statistics.psiLoss_nonneg _
      have hfac : 0 ≤ w p.1 p.2 * z.delta := mul_nonneg (hw p hp) z.delta_nonneg
      simpa [ho1] using mul_le_mul_of_nonneg_left hif hfac
    · have ho2 : z.outcome p.2 = -1 := hz_mono.neg_of_le hp'.le ho1
      rw [ho1, ho2, scoreToDecision_neg_one]
      norm_num
  have hAconv : AssumptionAConversion (K := 3) V 1 w μ X θBar 1 1 := by
    rw [assumptionAConversion_iff]
    refine ⟨zero_le_one, zero_lt_one, fun ε _ _ θ _ hcost ↦ ?_⟩
    rw [rpow_one, one_mul]
    have herr_le : scoreMisclassError w μ (latentScoreFamily X θ) ≤
        truncPopulationSurrogateCost V 1 w μ (latentScoreFamily X θ) := by
      simp only [scoreMisclassError_def, multistageMisclassError_def, pairwiseMisclassError_def,
        truncPopulationSurrogateCost_def, populationSurrogateCost_def, ← truncObsSurrogateLoss_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      dsimp only [μ]
      split_ifs
      · rw [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable,
          integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
        exact hobs_mis_le_surr _ _ hzPos_mono
      · rw [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable,
          integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
        exact hobs_mis_le_surr _ _ hzNeg_mono
    linarith [hbar_cost_zero, hbar_err_zero]
  have hBvar : AssumptionBVariance (K := 3) V 1 w μ X θBar 1 c₂ := by
    rw [assumptionBVariance_iff]
    refine ⟨zero_le_one, by norm_num, hc₂, fun ε _ θ _ hcost ↦ ?_⟩
    rw [rpow_one]
    have hvar_le : ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin 2,
        ∫ z, (truncObsSurrogateLoss V 1 w (latentScoreFamily X θ i j) z -
          truncObsSurrogateLoss V 1 w (latentScoreFamily X θBar i j) z) ^ 2 ∂(μ i j) ≤
        c₂ * truncPopulationSurrogateCost V 1 w μ (latentScoreFamily X θ) := by
      calc ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin 2,
            ∫ z, (truncObsSurrogateLoss V 1 w (latentScoreFamily X θ i j) z -
              truncObsSurrogateLoss V 1 w (latentScoreFamily X θBar i j) z) ^ 2 ∂(μ i j)
          ≤ ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin 2,
              (c₂ * ∫ z, truncObsSurrogateLoss V 1 w (latentScoreFamily X θ i j) z ∂(μ i j)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
            have hterm : ∀ z, (z = zPos ∧ j = 0) ∨ (z = zNeg ∧ j ≠ 0) →
                (truncObsSurrogateLoss V 1 w (latentScoreFamily X θ i j) z -
                  truncObsSurrogateLoss V 1 w (latentScoreFamily X θBar i j) z) ^ 2 ≤
                c₂ * truncObsSurrogateLoss V 1 w (latentScoreFamily X θ i j) z := by
              intro z hzj
              have hbar0 : truncObsSurrogateLoss V 1 w (latentScoreFamily X θBar i j) z = 0 := by
                rcases hzj with ⟨rfl, rfl⟩ | ⟨rfl, hj⟩
                · have hsc : latentScoreFamily X θBar i 0 = latentPairScore θBar xPos := by
                    ext a b; simp [latentScoreFamily_apply, X]
                  exact hbar_surr_zPos _ hsc
                · have hsc : latentScoreFamily X θBar i j = latentPairScore θBar xNeg := by
                    ext a b; simp [latentScoreFamily_apply, X, hj]
                  rw [hsc]; exact hbar_surr_zNeg
              have h0 : 0 ≤ truncObsSurrogateLoss V 1 w (latentScoreFamily X θ i j) z :=
                truncObsSurrogateLoss_nonneg zero_le_one Statistics.psiLoss_nonneg hw _ z
              have hle : truncObsSurrogateLoss V 1 w (latentScoreFamily X θ i j) z ≤ c₂ := by
                simpa [c₂] using truncObsSurrogateLoss_le_bound zero_le_one
                  Statistics.psiLoss_nonneg hw (latentScoreFamily X θ i j) z
              rw [hbar0, sub_zero, sq]
              exact mul_le_mul_of_nonneg_right hle h0
            dsimp only [μ]
            split_ifs with hj
            · rw [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable,
                integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
              exact hterm zPos (Or.inl ⟨rfl, hj⟩)
            · rw [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable,
                integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
              exact hterm zNeg (Or.inr ⟨rfl, hj⟩)
        _ = c₂ * truncPopulationSurrogateCost V 1 w μ (latentScoreFamily X θ) := by
            simp only [truncPopulationSurrogateCost_def, populationSurrogateCost_def,
              ← truncObsSurrogateLoss_def, ← Finset.mul_sum, m]
            ring
    dsimp only [m] at hvar_le
    exact hvar_le.trans (mul_le_mul_of_nonneg_left (by linarith [hbar_cost_zero]) hc₂.le)
  let θHat : (Fin n → Fin 2 → PairObservation 2) →
      LatentFactorParams 2 1 0 0 Fin.elim0 Fin.elim0 2 3 := fun Z ↦
    Classical.choose (exists_globalMinimizer_empiricalRegLoss
      (n := n) (m := 2) (p₁ := 2) (p₂ := 1) (d₁ := 0) (d₂ := 0) (T := 2) (K := 3)
      (nCat := Fin.elim0) (mCat := Fin.elim0)
      Statistics.continuous_psiLoss Statistics.psiLoss_nonneg hw
      hlam hlam hlam X Z)
  have hθHat_spec : ∀ Z, (θHat Z).IsNonneg ∧
      ∀ θ : LatentFactorParams 2 1 0 0 Fin.elim0 Fin.elim0 2 3, θ.IsNonneg →
        empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
          empiricalRegLoss V w lam lam lam X Z θ := fun Z ↦
    Classical.choose_spec (exists_globalMinimizer_empiricalRegLoss
      (n := n) (m := 2) (p₁ := 2) (p₂ := 1) (d₁ := 0) (d₂ := 0) (T := 2) (K := 3)
      (nCat := Fin.elim0) (mCat := Fin.elim0)
      Statistics.continuous_psiLoss Statistics.psiLoss_nonneg hw
      hlam hlam hlam X Z)
  have hθHat_nn : ∀ Z, (θHat Z).IsNonneg := fun Z ↦ (hθHat_spec Z).1
  have hθHat_min : ∀ Z θ hθ, empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
      empiricalRegLoss V w lam lam lam X Z θ := fun Z θ hθ ↦ (hθHat_spec Z).2 θ hθ
  have hbar_le1 : ∀ i j, ∀ p ∈ stagePairs 2, ∀ y : ℝ, (y = 1 ∨ y = -1) →
      V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ 1 := fun _ _ _ _ _ _ ↦
    Statistics.psiLoss_le_one _
  have hdecay : 0 < theorem1DecayRate B w 1 c₂ := theorem1DecayRate_pos zero_lt_one hw_pos 1 c₂
  have hmain := theorem1_minimax_rate_explicit hn hm (by norm_num : 2 ≤ 3)
    Statistics.lipschitzWith_one_psiLoss Statistics.psiLoss_nonneg zero_lt_one hw hw_pos μ
    hX_scaled hθBar hbar_le1 hAconv hBvar hlam le_rfl heps_pos heps_B hlamJ_eps heps_rate
    θHat hθHat_nn hθHat_min
  refine ⟨n, m, p₁, p₂, d₁, d₂, T, K, Kbar, nCat, mCat, V, L_V, B, w, μ, hμ_prob, X, θBar,
    1, c₂, lam, JBar, epsSq, θHat, ?_⟩
  exact ⟨by omega, by omega, rfl, rfl, rfl,
    ⟨⟨0, hn⟩, 0, ⟨0, hn⟩, 1, by simp [X, hx_ne]⟩,
    ⟨⟨0, hn⟩, 0, ⟨0, hn⟩, 1, by
      intro h
      have h1 := congrArg (fun ν : Measure (PairObservation 2) ↦ ν {zPos}) h
      simp [μ, hz_ne.symm] at h1⟩,
    hn, hm, by norm_num, Statistics.lipschitzWith_one_psiLoss, Statistics.psiLoss_nonneg,
    zero_lt_one, hw, hw_pos, hX_scaled, hθBar, hbar_le1, hAconv, hBvar, hlam, le_rfl, heps_pos,
    heps_B, hlamJ_eps, heps_rate, hθHat_nn, hθHat_min, hdecay, hmain⟩

end Papers.arxiv_2110_06116
