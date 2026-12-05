module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.SlowDecay

/-!
# Low-Dimensional Slow-Decay Scaling Corollary

Formalization of the low-dimensional slow-decay relative sub-optimality corollary ($d = r = n^q$
with $q \in (1/(\alpha + 1), 1]$) comparing fixed-stepsize gradient descent against uniform-grid
ridge regression under slow power-law eigenvalue decay $s_i = i^{-\alpha}$ ($\alpha \in (0, 1)$).

## Main declarations

- `Papers.arxiv_2108_11872.lowDimTermB`,
  `Papers.arxiv_2108_11872.lowDimTau`,
  `Papers.arxiv_2108_11872.lowDimUpperConst`: low-dimensional spectral remainder term $B$,
  dominant asymptotic scale $\tau_n$, and $\alpha$-dependent constant prefactor.
- `Papers.arxiv_2108_11872.lowDimUpperConst_pos`,
  `Papers.arxiv_2108_11872.lowDim_rank_ge_of_n_ge`: positivity of `lowDimUpperConst` and
  rank-threshold verification in the low-dimensional regime $r = d = n^q$.
- `Papers.arxiv_2108_11872.relSuboptimality_low_dim_upper`,
  `Papers.arxiv_2108_11872.relSuboptimality_low_dim_lower`: finite-sample upper and lower
  relative sub-optimality bounds in the low-dimensional regime $r = d = n^q$.

## Source correspondence

- Low-dimensional corollary: Section 2.2 (`cor:LowDimensional`) and Appendix B.4.

## Formalization Notes

Corollary `cor:LowDimensional` omits the factor $2 / (1 - \alpha)$ inside the remainder term of
display `(lbcor)` relative to the Appendix B.4 derivation and writes $\sigma_{\min}^{2/(1-q)}$
for $q \in (1/(\alpha + 1), 1]$ without guarding the endpoint $q = 1$;
`relSuboptimality_low_dim_lower` retains the explicit $2 / (1 - \alpha)$ factor from Appendix B.4
and both bounds guard the $\sigma_{\min}^{2/(1-q)} \le n$ condition by $q < 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_11872

/-! ### Low-Dimensional Scaling Definitions and Rank Threshold -/

/-- Remainder factor $B(\sigma, \alpha, k, \sigma_{\min}, n) =
\sigma^{-2(\alpha^{-1} - 1)} + n^{2(q - 1)} (k \sigma_{\min}^2 / \sigma^4)^{1/\alpha - 3}$ in
the low-dimensional relative sub-optimality upper bound. -/
def lowDimTermB (σ α : ℝ) (k : ℕ) (σMin n q : ℝ) : ℝ :=
  σ ^ (-2 * (α⁻¹ - 1)) + n ^ (2 * (q - 1)) * (k * σMin ^ 2 / σ ^ 4) ^ (α⁻¹ - 3)

theorem lowDimTermB_def (σ α : ℝ) (k : ℕ) (σMin n q : ℝ) :
    lowDimTermB σ α k σMin n q =
      σ ^ (-2 * (α⁻¹ - 1)) + n ^ (2 * (q - 1)) * (k * σMin ^ 2 / σ ^ 4) ^ (α⁻¹ - 3) := by
  rfl

@[simp, grind =]
theorem lowDimTermB_apply (σ α : ℝ) (k : ℕ) (σMin n q : ℝ) :
    lowDimTermB σ α k σMin n q =
      σ ^ (-2 * (α⁻¹ - 1)) + n ^ (2 * (q - 1)) * (k * σMin ^ 2 / σ ^ 4) ^ (α⁻¹ - 3) := by
  rfl

private lemma lowDimTermB_nonneg {σ α : ℝ} {k : ℕ} {σMin n q : ℝ}
    (hσ : 0 ≤ σ) (hn : 0 ≤ n) :
    0 ≤ lowDimTermB σ α k σMin n q := by
  rw [lowDimTermB_apply]
  positivity

private lemma sigma_rpow_le_lowDimTermB {σ α : ℝ} {k : ℕ} {σMin n q : ℝ} (hn : 0 ≤ n) :
    σ ^ (-2 * (α⁻¹ - 1)) ≤ lowDimTermB σ α k σMin n q := by
  rw [lowDimTermB_apply]
  exact le_add_of_nonneg_right (by positivity)

/-- Dominant low-dimensional relative sub-optimality scale
$\tau_n = (\sigma^2 / \sigma_{\min})^4 / n^{2(1 - q)}$. -/
def lowDimTau (σ σMin : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  (σ ^ 2 / σMin) ^ 4 / (n : ℝ) ^ (2 * (1 - q))

theorem lowDimTau_def (σ σMin : ℝ) (n : ℕ) (q : ℝ) :
    lowDimTau σ σMin n q = (σ ^ 2 / σMin) ^ 4 / (n : ℝ) ^ (2 * (1 - q)) := by
  rfl

@[simp, grind =]
theorem lowDimTau_apply (σ σMin : ℝ) (n : ℕ) (q : ℝ) :
    lowDimTau σ σMin n q = (σ ^ 2 / σMin) ^ 4 / (n : ℝ) ^ (2 * (1 - q)) := by
  rfl

/-- Explicit `α`-dependent constant prefactor in the low-dimensional upper bound. -/
def lowDimUpperConst (α : ℝ) : ℝ :=
  4608 * (Real.log 2)⁻¹ *
    if (1 / 3 : ℝ) < α then 1 + 3 / (3 * α - 1)
    else if α = 1 / 3 then 2 + 3 * Real.log 2
    else 2 + 2 / (1 - 3 * α)

theorem lowDimUpperConst_def (α : ℝ) :
    lowDimUpperConst α =
      4608 * (Real.log 2)⁻¹ *
        if (1 / 3 : ℝ) < α then 1 + 3 / (3 * α - 1)
        else if α = 1 / 3 then 2 + 3 * Real.log 2
        else 2 + 2 / (1 - 3 * α) := by
  rfl

@[simp, grind =]
theorem lowDimUpperConst_apply (α : ℝ) :
    lowDimUpperConst α =
      4608 * (Real.log 2)⁻¹ *
        if (1 / 3 : ℝ) < α then 1 + 3 / (3 * α - 1)
        else if α = 1 / 3 then 2 + 3 * Real.log 2
        else 2 + 2 / (1 - 3 * α) := by
  rfl

/-- Positivity of `lowDimUpperConst α` for all `α : ℝ`. -/
theorem lowDimUpperConst_pos (α : ℝ) :
    0 < lowDimUpperConst α := by
  rw [lowDimUpperConst_apply]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine mul_pos (by positivity) ?_
  split_ifs with h1 h2
  · have : 0 < 3 * α - 1 := by linarith
    positivity
  · positivity
  · have : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp h1) h2]
    positivity

private lemma optLam_low_dim_eq {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {q : ℝ}
    (hd_eq : (d : ℝ) = (n : ℝ) ^ q) (hψ : M.ψ = 1) :
    M.optLam = M.σ ^ 2 * (n : ℝ) ^ (q - 1) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [LinearRegressionModel.optLam_def, hψ, one_mul, hd_eq, mul_div_assoc, div_eq_mul_inv,
    ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn, sub_eq_add_neg]

private lemma lamMin_low_dim_eq {n d : ℕ} [NeZero n]
    {lamMin σMin q : ℝ} (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hd_eq : (d : ℝ) = (n : ℝ) ^ q) :
    lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [hlamMin_def, hd_eq, mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ),
    ← Real.rpow_add hn, sub_eq_add_neg]

private lemma exp_low_dim_alg {α q : ℝ} (hα : α ≠ 0) :
    (1 - q) * (α⁻¹ - 1) - q * (1 - α) = -(q * (α⁻¹ - α) - α⁻¹ + 1) := by
  field_simp
  ring

private lemma exp_low_dim_alg_cube {α q : ℝ} (hα : α ≠ 0) :
    (1 - q) * (α⁻¹ - 3) - q * (1 - α) = -(q * (α⁻¹ - α) - α⁻¹ + 1) + 2 * (q - 1) := by
  field_simp
  ring

/-- In the low-dimensional power-law regime `r = d = n^q` with `q ∈ (1/(α + 1), 1]`, the sample
size condition ensures `2^{1/(1 - α)} (1 + λ_*^{-1/α}) ≤ r`. -/
theorem lowDim_rank_ge_of_n_ge {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq_gt : 1 / (α + 1) < q)
    (hr_eq : (M.sampleCov.rank : ℝ) = (n : ℝ) ^ q)
    (hd_eq : (d : ℝ) = (n : ℝ) ^ q) (hψ : M.ψ = 1)
    (hn_ge : max ((4 : ℝ) ^ (1 / (q * (1 - α))))
      (((4 : ℝ) ^ (1 / (1 - α)) * M.σ ^ (-2 / α)) ^ (α / (q * (1 + α) - 1))) ≤ (n : ℝ)) :
    (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hq0 : 0 < q := lt_trans (one_div_pos.mpr (by linarith)) hq_gt
  have hq_exp : 0 < q * (1 + α) - 1 := by
    have h1 : 1 < q * (α + 1) := (div_lt_iff₀ (by linarith)).mp hq_gt
    linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hσ0 : 0 < M.σ := M.hσ
  have hopt0 : 0 < M.optLam := M.optLam_pos
  have hn1 : (4 : ℝ) ^ (1 / (q * (1 - α))) ≤ (n : ℝ) := (le_max_left _ _).trans hn_ge
  have hn2 : ((4 : ℝ) ^ (1 / (1 - α)) * M.σ ^ (-2 / α)) ^ (α / (q * (1 + α) - 1)) ≤ (n : ℝ) :=
    (le_max_right _ _).trans hn_ge
  have hpow2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (1 / (1 - α)) := by
    have h1 : (1 : ℝ) ≤ 1 / (1 - α) := one_le_one_div h1m (by linarith)
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (1 / (1 - α)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have h4_eq : (4 : ℝ) ^ (1 / (1 - α)) = (2 : ℝ) ^ (1 / (1 - α)) * (2 : ℝ) ^ (1 / (1 - α)) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h2_4 : 2 * (2 : ℝ) ^ (1 / (1 - α)) ≤ (4 : ℝ) ^ (1 / (1 - α)) := by
    rw [h4_eq]
    exact mul_le_mul_of_nonneg_right hpow2_ge (by positivity)
  have hfirst_rpow : (4 : ℝ) ^ (1 / (1 - α)) ≤ (n : ℝ) ^ q := by
    have h := Real.rpow_le_rpow (by positivity) hn1 hq0.le
    rw [← Real.rpow_mul (by norm_num),
      show (1 / (q * (1 - α))) * q = 1 / (1 - α) by field_simp] at h
    exact h
  have hterm1 : (2 : ℝ) ^ (1 / (1 - α)) ≤ (n : ℝ) ^ q / 2 := by linarith
  have hopt_eq : M.optLam = M.σ ^ 2 * (n : ℝ) ^ (q - 1) := optLam_low_dim_eq M hd_eq hψ
  have hopt_rpow : M.optLam ^ (-α⁻¹) = M.σ ^ (-2 / α) * (n : ℝ) ^ ((1 - q) / α) := by
    rw [hopt_eq, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast M.σ 2, ← Real.rpow_mul hσ0.le, ← Real.rpow_mul hn0.le]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; ring
  have hsecond_rpow : (4 : ℝ) ^ (1 / (1 - α)) * M.σ ^ (-2 / α) ≤
      (n : ℝ) ^ ((q * (1 + α) - 1) / α) := by
    have h := Real.rpow_le_rpow (by positivity) hn2 (div_pos hq_exp hα0).le
    rw [← Real.rpow_mul (by positivity),
      show (α / (q * (1 + α) - 1)) * ((q * (1 + α) - 1) / α) = 1 by field_simp,
      Real.rpow_one] at h
    exact h
  have hexp_n : ((q * (1 + α) - 1) / α) + (1 - q) / α = q := by
    field_simp
    ring
  have hsecond_mul : (4 : ℝ) ^ (1 / (1 - α)) * M.optLam ^ (-α⁻¹) ≤ (n : ℝ) ^ q := by
    rw [hopt_rpow, ← mul_assoc]
    calc (4 : ℝ) ^ (1 / (1 - α)) * M.σ ^ (-2 / α) * (n : ℝ) ^ ((1 - q) / α)
        ≤ (n : ℝ) ^ ((q * (1 + α) - 1) / α) * (n : ℝ) ^ ((1 - q) / α) :=
          mul_le_mul_of_nonneg_right hsecond_rpow (by positivity)
      _ = (n : ℝ) ^ q := by rw [← Real.rpow_add hn0, hexp_n]
  have hterm2 : (2 : ℝ) ^ (1 / (1 - α)) * M.optLam ^ (-α⁻¹) ≤ (n : ℝ) ^ q / 2 := by
    have h1 : 2 * ((2 : ℝ) ^ (1 / (1 - α)) * M.optLam ^ (-α⁻¹)) ≤
        (4 : ℝ) ^ (1 / (1 - α)) * M.optLam ^ (-α⁻¹) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2_4 (by positivity)
    linarith
  rw [hr_eq, mul_add, mul_one]
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg zero_le_one 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h
  linarith

private lemma inv_log_two_gt_one : 1 < (Real.log 2)⁻¹ :=
  (one_lt_inv₀ (Real.log_pos (by norm_num))).mpr log_two_lt_one

private lemma log_ratio_nonneg_of_inv_log2_mul_le {x : ℝ}
    (hx : 1 ≤ (Real.log 2)⁻¹ * Real.log x) :
    0 ≤ Real.log x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : 0 < (Real.log 2)⁻¹ * Real.log x := lt_of_lt_of_le zero_lt_one hx
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hlog2_pos)).mp hmul |>.le

private lemma one_le_optLam_neg_rpow {α optLam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hopt0 : 0 < optLam) (hopt1 : optLam ≤ 1) :
    1 ≤ optLam ^ (-(α⁻¹ - 1)) := by
  have hexp_neg : -(α⁻¹ - 1) ≤ 0 := by
    have : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
    linarith
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hopt0 hopt1 hexp_neg

private lemma lowDim_optLam_neg_rpow_eq {α σ optLam q : ℝ} {n : ℕ}
    (hn0 : (0 : ℝ) < n) (hσ0 : 0 < σ) (hopt_eq : optLam = σ ^ 2 * (n : ℝ) ^ (q - 1)) :
    optLam ^ (-(α⁻¹ - 1)) = σ ^ (-2 * (α⁻¹ - 1)) * (n : ℝ) ^ ((1 - q) * (α⁻¹ - 1)) := by
  rw [hopt_eq, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ0.le, ← Real.rpow_mul hn0.le]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; ring

private lemma lowDim_first_term_eq {α σ optLam q : ℝ} {k r n : ℕ}
    (hα : α ≠ 0) (hn0 : (0 : ℝ) < n) (hσ0 : 0 < σ)
    (hopt_eq : optLam = σ ^ 2 * (n : ℝ) ^ (q - 1)) (hr_eq : (r : ℝ) = (n : ℝ) ^ q) :
    ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) * optLam ^ (-(α⁻¹ - 1)) =
      ((k : ℝ) ^ 2 / (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) * σ ^ (-2 * (α⁻¹ - 1)) := by
  have hopt_neg_rpow := lowDim_optLam_neg_rpow_eq (α := α) hn0 hσ0 hopt_eq
  have hr_rpow : (r : ℝ) ^ (1 - α) = (n : ℝ) ^ (q * (1 - α)) := by
    rw [hr_eq, ← Real.rpow_mul hn0.le]
  rw [hr_rpow, hopt_neg_rpow,
    show (k : ℝ) ^ 2 / (n : ℝ) ^ (q * (1 - α)) *
        (σ ^ (-2 * (α⁻¹ - 1)) * (n : ℝ) ^ ((1 - q) * (α⁻¹ - 1))) =
      (k : ℝ) ^ 2 * ((n : ℝ) ^ ((1 - q) * (α⁻¹ - 1)) / (n : ℝ) ^ (q * (1 - α))) *
        σ ^ (-2 * (α⁻¹ - 1)) by ring,
    ← Real.rpow_sub hn0, exp_low_dim_alg hα, Real.rpow_neg hn0.le]
  ring

private lemma lowDim_ratio_lamMin_optLamSq {a b σMin σ q : ℝ} {n : ℕ} (hn0 : (0 : ℝ) < n)
    {lamMin optLam : ℝ} (hlamMin_eq : lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1))
    (hopt_eq : optLam = σ ^ 2 * (n : ℝ) ^ (q - 1)) :
    (a * lamMin) / (optLam ^ 2 * b) = (a * σMin ^ 2 / (σ ^ 4 * b)) * (n : ℝ) ^ (1 - q) := by
  rw [hlamMin_eq, hopt_eq, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (q - 1)) 2,
    ← Real.rpow_mul hn0.le]
  have hnq : (n : ℝ) ^ (q - 1) / (n : ℝ) ^ ((q - 1) * (2 : ℕ)) = (n : ℝ) ^ (1 - q) := by
    rw [← Real.rpow_sub hn0]; congr 1; push_cast; ring
  calc (a * (σMin ^ 2 * (n : ℝ) ^ (q - 1))) /
        (((σ ^ 2) ^ 2 * (n : ℝ) ^ ((q - 1) * (2 : ℕ))) * b)
      = (a * σMin ^ 2 / ((σ ^ 2) ^ 2 * b)) *
          ((n : ℝ) ^ (q - 1) / (n : ℝ) ^ ((q - 1) * (2 : ℕ))) := by ring
    _ = (a * σMin ^ 2 / (σ ^ 4 * b)) * (n : ℝ) ^ (1 - q) := by rw [hnq]; ring

private lemma slowDecayRemainderA_le_lowDimTermB {α σ σMin optLam lamMin q C : ℝ} {k r n : ℕ}
    (hα0 : 0 < α) (hn0 : (0 : ℝ) < n) (hσ0 : 0 < σ)
    (hopt_eq : optLam = σ ^ 2 * (n : ℝ) ^ (q - 1)) (hr_eq : (r : ℝ) = (n : ℝ) ^ q)
    (hC_nn : 0 ≤ C) (hL_ge : 1 ≤ (Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2))
    (hsum_le : optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α optLam k lamMin ≤
      (Real.log 2)⁻¹ * C * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) * optLam ^ (-(α⁻¹ - 1))) :
    slowDecayRemainderA k r α optLam lamMin ≤
      (Real.log 2)⁻¹ * C *
        (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) /
            (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
          lowDimTermB σ α k σMin (n : ℝ) q) := by
  have hL_nn := log_ratio_nonneg_of_inv_log2_mul_le hL_ge
  have hfirst_term := lowDim_first_term_eq (k := k) (r := r) hα0.ne' hn0 hσ0 hopt_eq hr_eq
  rw [slowDecayRemainderA_apply]
  calc ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
        (optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α optLam k lamMin)
      ≤ ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
          ((Real.log 2)⁻¹ * C * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) * optLam ^ (-(α⁻¹ - 1))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (Real.log 2)⁻¹ * C * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) *
          (((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) * optLam ^ (-(α⁻¹ - 1))) := by ring
    _ = (Real.log 2)⁻¹ * C *
          (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) /
              (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) * σ ^ (-2 * (α⁻¹ - 1))) := by
        rw [hfirst_term]; ring
    _ ≤ (Real.log 2)⁻¹ * C *
          (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) /
              (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) * lowDimTermB σ α k σMin (n : ℝ) q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sigma_rpow_le_lowDimTermB hn0.le)
            (div_nonneg (mul_nonneg (sq_nonneg _) hL_nn) (by positivity)))
          (mul_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le) hC_nn)

private lemma slowDecayRemainderA_low_dim_gt {α σ σMin optLam lamMin q : ℝ} {k r n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (h1 : (1 / 3 : ℝ) < α)
    (hn0 : (0 : ℝ) < n) (hσ0 : 0 < σ) (hopt0 : 0 < optLam) (hopt1 : optLam ≤ 1)
    (hopt_eq : optLam = σ ^ 2 * (n : ℝ) ^ (q - 1)) (hr_eq : (r : ℝ) = (n : ℝ) ^ q)
    (hL_ge : 1 ≤ (Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2)) :
    slowDecayRemainderA k r α optLam lamMin ≤
      (Real.log 2)⁻¹ * (1 + 3 / (3 * α - 1)) *
        (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) /
            (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
          lowDimTermB σ α k σMin (n : ℝ) q) := by
  have h3α : 0 < 3 * α - 1 := by linarith
  have hopt_ge_one := one_le_optLam_neg_rpow hα0 hα1 hopt0 hopt1
  have hexp_pos : 0 < 3 - α⁻¹ := by
    have : α⁻¹ < 3 := by rw [← one_div, div_lt_iff₀ hα0]; linarith
    linarith
  have hrpow_le : optLam ^ (3 - α⁻¹) ≤ 1 := Real.rpow_le_one hopt0.le hopt1 hexp_pos.le
  have hdiv : optLam ^ (3 - α⁻¹) / (3 * α - 1) ≤ optLam ^ (-(α⁻¹ - 1)) / (3 * α - 1) :=
    div_le_div_of_nonneg_right (hrpow_le.trans hopt_ge_one) h3α.le
  have hJ_le :
      optLam ^ (-(α⁻¹ - 1)) + (1 + optLam ^ (3 - α⁻¹) / (3 * α - 1)) ≤
        (2 + 1 / (3 * α - 1)) * optLam ^ (-(α⁻¹ - 1)) := by
    calc optLam ^ (-(α⁻¹ - 1)) + (1 + optLam ^ (3 - α⁻¹) / (3 * α - 1))
        ≤ optLam ^ (-(α⁻¹ - 1)) + (optLam ^ (-(α⁻¹ - 1)) + optLam ^ (-(α⁻¹ - 1)) / (3 * α - 1)) :=
          by gcongr
      _ = (2 + 1 / (3 * α - 1)) * optLam ^ (-(α⁻¹ - 1)) := by ring
  have hc_le : 2 + 1 / (3 * α - 1) ≤ 1 + 3 / (3 * α - 1) := by
    have hsub : 1 ≤ 2 / (3 * α - 1) := (one_le_div h3α).mpr (by linarith)
    have hsplit : (3 : ℝ) / (3 * α - 1) = 2 / (3 * α - 1) + 1 / (3 * α - 1) := by ring
    linarith
  have hC0_pos : 0 < 1 + 3 / (3 * α - 1) := by positivity
  have hsum_le :
      optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α optLam k lamMin ≤
        (Real.log 2)⁻¹ * (1 + 3 / (3 * α - 1)) * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) *
          optLam ^ (-(α⁻¹ - 1)) := by
    rw [slowDecayTailJ_apply, ite_eq_left h1]
    calc optLam ^ (-(α⁻¹ - 1)) + (1 + optLam ^ (3 - α⁻¹) / (3 * α - 1))
        ≤ (2 + 1 / (3 * α - 1)) * optLam ^ (-(α⁻¹ - 1)) := hJ_le
      _ ≤ (1 + 3 / (3 * α - 1)) * optLam ^ (-(α⁻¹ - 1)) :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ ≤ ((Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2)) *
            ((1 + 3 / (3 * α - 1)) * optLam ^ (-(α⁻¹ - 1))) :=
          le_mul_of_one_le_left (by positivity) hL_ge
      _ = (Real.log 2)⁻¹ * (1 + 3 / (3 * α - 1)) * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) *
            optLam ^ (-(α⁻¹ - 1)) := by ring
  exact slowDecayRemainderA_le_lowDimTermB hα0 hn0 hσ0 hopt_eq hr_eq hC0_pos.le hL_ge hsum_le

private lemma slowDecayRemainderA_low_dim_eq {α σ σMin optLam lamMin q : ℝ} {k r n : ℕ}
    (h2 : α = 1 / 3) (hn0 : (0 : ℝ) < n) (hσ0 : 0 < σ) (hopt0 : 0 < optLam) (hopt1 : optLam ≤ 1)
    (hopt_eq : optLam = σ ^ 2 * (n : ℝ) ^ (q - 1))
    (hlamMin_eq : lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1)) (hr_eq : (r : ℝ) = (n : ℝ) ^ q)
    (hL_ge : 1 ≤ (Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2)) :
    slowDecayRemainderA k r α optLam lamMin ≤
      (Real.log 2)⁻¹ * (2 + 3 * Real.log 2) *
        (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) /
            (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
          lowDimTermB σ α k σMin (n : ℝ) q) := by
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have h1 : ¬ ((1 / 3 : ℝ) < α) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_nn := log_ratio_nonneg_of_inv_log2_mul_le hL_ge
  have hopt_ge_one := one_le_optLam_neg_rpow hα0 hα1 hopt0 hopt1
  have hlog_eq : Real.log ((k : ℝ) * lamMin / optLam) =
      Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) := by
    congr 1; rw [hlamMin_eq, hopt_eq]; field_simp
  have hsum_le :
      optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α optLam k lamMin ≤
        (Real.log 2)⁻¹ * (2 + 3 * Real.log 2) * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) *
          optLam ^ (-(α⁻¹ - 1)) := by
    rw [slowDecayTailJ_apply, ite_eq_right h1, ite_eq_left h2, hlog_eq]
    have h3L : 3 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) ≤
        3 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) * optLam ^ (-(α⁻¹ - 1)) :=
      le_mul_of_one_le_right (by positivity) hopt_ge_one
    have h2L : 2 * optLam ^ (-(α⁻¹ - 1)) ≤
        2 * ((Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2)) *
          optLam ^ (-(α⁻¹ - 1)) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hL_ge) (by positivity)
    have heq : (Real.log 2)⁻¹ * (2 + 3 * Real.log 2) * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) *
          optLam ^ (-(α⁻¹ - 1)) =
        2 * ((Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2)) *
            optLam ^ (-(α⁻¹ - 1)) +
          3 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) * optLam ^ (-(α⁻¹ - 1)) := by
      field_simp [hlog2_pos.ne']
    linarith
  exact slowDecayRemainderA_le_lowDimTermB hα0 hn0 hσ0 hopt_eq hr_eq (by positivity) hL_ge hsum_le

private lemma slowDecayRemainderA_low_dim_lt {α σ σMin optLam lamMin q : ℝ} {k r n : ℕ}
    (hα0 : 0 < α) (h1 : ¬ (1 / 3 : ℝ) < α) (h2 : α ≠ 1 / 3)
    (hn0 : (0 : ℝ) < n) (hσ0 : 0 < σ) (hopt0 : 0 < optLam) (hopt1 : optLam ≤ 1)
    (hopt_eq : optLam = σ ^ 2 * (n : ℝ) ^ (q - 1))
    (hlamMin_eq : lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1)) (hr_eq : (r : ℝ) = (n : ℝ) ^ q)
    (hL_ge : 1 ≤ (Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2)) :
    slowDecayRemainderA k r α optLam lamMin ≤
      (Real.log 2)⁻¹ * (2 + 2 / (1 - 3 * α)) *
        (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) /
            (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
          lowDimTermB σ α k σMin (n : ℝ) q) := by
  have h1m3 : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp h1) h2]
  have hα1 : α < 1 := by linarith
  have hfirst_term := lowDim_first_term_eq (k := k) (r := r) hα0.ne' hn0 hσ0 hopt_eq hr_eq
  have hsecond_term :
      ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) * (((k : ℝ) * lamMin / optLam ^ 2) ^ (α⁻¹ - 3)) =
        ((k : ℝ) ^ 2 / (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
          ((n : ℝ) ^ (2 * (q - 1)) * ((k : ℝ) * σMin ^ 2 / σ ^ 4) ^ (α⁻¹ - 3)) := by
    have hbase : (k : ℝ) * lamMin / optLam ^ 2 =
        ((k : ℝ) * σMin ^ 2 / σ ^ 4) * (n : ℝ) ^ (1 - q) := by
      simpa only [mul_one] using
        lowDim_ratio_lamMin_optLamSq (a := (k : ℝ)) (b := 1) hn0 hlamMin_eq hopt_eq
    have hr_rpow : (r : ℝ) ^ (1 - α) = (n : ℝ) ^ (q * (1 - α)) := by
      rw [hr_eq, ← Real.rpow_mul hn0.le]
    rw [hr_rpow, hbase, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le,
      show (k : ℝ) ^ 2 / (n : ℝ) ^ (q * (1 - α)) *
          (((k : ℝ) * σMin ^ 2 / σ ^ 4) ^ (α⁻¹ - 3) * (n : ℝ) ^ ((1 - q) * (α⁻¹ - 3))) =
        (k : ℝ) ^ 2 * ((n : ℝ) ^ ((1 - q) * (α⁻¹ - 3)) / (n : ℝ) ^ (q * (1 - α))) *
          ((k : ℝ) * σMin ^ 2 / σ ^ 4) ^ (α⁻¹ - 3) by ring,
      ← Real.rpow_sub hn0, exp_low_dim_alg_cube hα0.ne', Real.rpow_add hn0,
      Real.rpow_neg hn0.le]
    ring
  have hc1 : (2 : ℝ) ≤ 2 + 2 / (1 - 3 * α) := by linarith [show 0 ≤ 2 / (1 - 3 * α) by positivity]
  have hc2 : 1 / (1 - 3 * α) ≤ 2 + 2 / (1 - 3 * α) := by
    have : 0 ≤ 1 / (1 - 3 * α) := by positivity
    linarith [show (2 : ℝ) / (1 - 3 * α) = 1 / (1 - 3 * α) + 1 / (1 - 3 * α) by ring]
  rw [slowDecayRemainderA_apply, slowDecayTailJ_apply, ite_eq_right h1, ite_eq_right h2]
  calc ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
        (optLam ^ (-(α⁻¹ - 1)) +
          (1 + ((k : ℝ) * lamMin / optLam ^ 2) ^ (α⁻¹ - 3) / (1 - 3 * α)))
      ≤ ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
          (2 * optLam ^ (-(α⁻¹ - 1)) +
            ((k : ℝ) * lamMin / optLam ^ 2) ^ (α⁻¹ - 3) / (1 - 3 * α)) :=
        mul_le_mul_of_nonneg_left
          (by linarith [one_le_optLam_neg_rpow hα0 hα1 hopt0 hopt1]) (by positivity)
    _ = 2 * (((k : ℝ) ^ 2 / (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) * σ ^ (-2 * (α⁻¹ - 1))) +
          (1 / (1 - 3 * α)) *
            (((k : ℝ) ^ 2 / (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
              ((n : ℝ) ^ (2 * (q - 1)) * ((k : ℝ) * σMin ^ 2 / σ ^ 4) ^ (α⁻¹ - 3))) := by
        calc ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
              (2 * optLam ^ (-(α⁻¹ - 1)) +
                ((k : ℝ) * lamMin / optLam ^ 2) ^ (α⁻¹ - 3) / (1 - 3 * α))
            = 2 * (((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) * optLam ^ (-(α⁻¹ - 1))) +
                (1 / (1 - 3 * α)) *
                  (((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
                    ((k : ℝ) * lamMin / optLam ^ 2) ^ (α⁻¹ - 3)) := by ring
          _ = _ := by rw [hfirst_term, hsecond_term]
    _ ≤ (2 + 2 / (1 - 3 * α)) *
            (((k : ℝ) ^ 2 / (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) * σ ^ (-2 * (α⁻¹ - 1))) +
          (2 + 2 / (1 - 3 * α)) *
            (((k : ℝ) ^ 2 / (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
              ((n : ℝ) ^ (2 * (q - 1)) * ((k : ℝ) * σMin ^ 2 / σ ^ 4) ^ (α⁻¹ - 3))) :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 (by positivity))
          (mul_le_mul_of_nonneg_right hc2 (by positivity))
    _ = (2 + 2 / (1 - 3 * α)) *
          (((k : ℝ) ^ 2 / (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
            lowDimTermB σ α k σMin (n : ℝ) q) := by
        rw [lowDimTermB_apply]; ring
    _ ≤ ((Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2)) *
          ((2 + 2 / (1 - 3 * α)) *
            (((k : ℝ) ^ 2 / (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
              lowDimTermB σ α k σMin (n : ℝ) q)) :=
        le_mul_of_one_le_left
          (mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (lowDimTermB_nonneg hσ0.le hn0.le))) hL_ge
    _ = (Real.log 2)⁻¹ * (2 + 2 / (1 - 3 * α)) *
          (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / σ ^ 2) /
              (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
            lowDimTermB σ α k σMin (n : ℝ) q) := by ring

private lemma lowDim_lamMin_le_half_optLam {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {lamMin σMin q : ℝ} (hσMin0 : 0 ≤ σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_eq : lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1))
    (hopt_eq : M.optLam = M.σ ^ 2 * (n : ℝ) ^ (q - 1)) :
    lamMin ≤ M.optLam / 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hσMin_sq : σMin ^ 2 < M.σ ^ 2 / 2 := by
    have hsq : σMin ^ 2 < (M.σ / Real.sqrt 2) ^ 2 := by gcongr
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  rw [hlamMin_eq, hopt_eq, show M.σ ^ 2 * (n : ℝ) ^ (q - 1) / 2 =
    (M.σ ^ 2 / 2) * (n : ℝ) ^ (q - 1) by ring]
  exact mul_le_mul_of_nonneg_right hσMin_sq.le (Real.rpow_nonneg hn0.le _)

private lemma lowDim_two_div_k_lt_lamMin {n : ℕ} [NeZero n] {lamMin σMin q : ℝ} {k : ℕ}
    (hk0 : (0 : ℝ) < k) (hσMin0 : 0 < σMin)
    (hk_gt : 2 * (n : ℝ) ^ (1 - q) / σMin ^ 2 < (k : ℝ))
    (hlamMin_eq : lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1)) :
    2 / (k : ℝ) < lamMin := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 : 2 * (n : ℝ) ^ (1 - q) < (k : ℝ) * σMin ^ 2 := (div_lt_iff₀ (by positivity)).mp hk_gt
  have hnq : (n : ℝ) ^ (1 - q) = ((n : ℝ) ^ (q - 1))⁻¹ := by
    rw [← Real.rpow_neg hn0.le, neg_sub]
  rw [hlamMin_eq, div_lt_iff₀ hk0]
  calc (2 : ℝ) = (2 * (n : ℝ) ^ (1 - q)) * (n : ℝ) ^ (q - 1) := by
        rw [hnq, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ < ((k : ℝ) * σMin ^ 2) * (n : ℝ) ^ (q - 1) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
    _ = σMin ^ 2 * (n : ℝ) ^ (q - 1) * (k : ℝ) := by ring

private lemma lowDim_tau_eq {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {lamMin σMin q : ℝ} (hlamMin_eq : lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1))
    (hopt_eq : M.optLam = M.σ ^ 2 * (n : ℝ) ^ (q - 1)) :
    M.optLam ^ 4 / lamMin ^ 2 = lowDimTau M.σ σMin n q := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [hopt_eq, hlamMin_eq, lowDimTau_apply, mul_pow, mul_pow,
    ← Real.rpow_natCast ((n : ℝ) ^ (q - 1)) 4, ← Real.rpow_natCast ((n : ℝ) ^ (q - 1)) 2,
    ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le]
  have hne1 : (n : ℝ) ^ ((q - 1) * (4 : ℕ)) =
      (n : ℝ) ^ ((q - 1) * (2 : ℕ)) * ((n : ℝ) ^ (2 * (1 - q)))⁻¹ := by
    rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
    congr 1; push_cast; ring
  rw [hne1]
  field_simp

private lemma slowDecayRemainderA_nonneg {k r : ℕ} {α optLam lamMin : ℝ}
    (hopt0 : 0 < optLam) (hk0 : (0 : ℝ) < k) (hlam0 : 0 ≤ lamMin)
    (hkl : optLam ≤ (k : ℝ) * lamMin) :
    0 ≤ slowDecayRemainderA k r α optLam lamMin := by
  rw [slowDecayRemainderA_apply, slowDecayTailJ_apply]
  have htail : 0 ≤ 1 + (if (1 / 3 : ℝ) < α then optLam ^ (3 - α⁻¹) / (3 * α - 1)
      else if α = 1 / 3 then 3 * Real.log ((k : ℝ) * lamMin / optLam)
      else ((k : ℝ) * lamMin / optLam ^ 2) ^ (α⁻¹ - 3) / (1 - 3 * α)) := by
    by_cases h1 : (1 / 3 : ℝ) < α
    · rw [ite_eq_left h1]
      have : 0 < 3 * α - 1 := by linarith
      positivity
    · rw [ite_eq_right h1]
      by_cases h2 : α = 1 / 3
      · rw [ite_eq_left h2]
        linarith [Real.log_nonneg ((one_le_div hopt0).mpr hkl)]
      · rw [ite_eq_right h2]
        have : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp h1) h2]
        positivity
  exact mul_nonneg (by positivity) (add_nonneg (by positivity) htail)

/-- Low-dimensional upper bound on the relative sub-optimality of gradient descent versus
uniform-grid ridge regression under slow power-law eigenvalue decay `s_i = i^{-α}` with
`α ∈ (0, 1)` and `r = d = n^q` for `q ∈ (1/(α + 1), 1]`. -/
theorem relSuboptimality_low_dim_upper {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {lamMin σMin α eps δ η q : ℝ} {k j : ℕ} {Γ : Finset ℝ}
    (hk : 2 ≤ k) (hσMin0 : 0 < σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hk_gt : 2 * (n : ℝ) ^ (1 - q) / σMin ^ 2 < (k : ℝ))
    (hoptLam_le : M.optLam ≤ 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (hq_gt : 1 / (α + 1) < q)
    (hr_eq : (M.sampleCov.rank : ℝ) = (n : ℝ) ^ q) (hd_eq : (d : ℝ) = (n : ℝ) ^ q)
    (hn_ge : max ((4 : ℝ) ^ (1 / (q * (1 - α))))
      (((4 : ℝ) ^ (1 / (1 - α)) * M.σ ^ (-2 / α)) ^ (α / (q * (1 + α) - 1))) ≤ (n : ℝ))
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : M.optLam = lamMin + ((j : ℝ) + eps) * δ) (hψ : M.ψ = 1)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ) :
    M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
      (lowDimUpperConst α / scaledDist δ M.optLam Γ ^ 2) *
        (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / M.σ ^ 2) /
            (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
          lowDimTermB M.σ α k σMin (n : ℝ) q +
          lowDimTau M.σ σMin n q) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hk0 : (0 : ℝ) < k := by positivity
  have hσ0 : 0 < M.σ := M.hσ
  have hopt0 : 0 < M.optLam := M.optLam_pos
  have hopt_eq_q : M.optLam = M.σ ^ 2 * (n : ℝ) ^ (q - 1) := optLam_low_dim_eq M hd_eq hψ
  have hlamMin_eq_q : lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1) := lamMin_low_dim_eq hlamMin_def hd_eq
  have hlamMin_half : lamMin ≤ M.optLam / 2 :=
    lowDim_lamMin_le_half_optLam M hσMin0.le hσMin_lt hlamMin_eq_q hopt_eq_q
  have hlamMin_le : lamMin ≤ M.optLam := hlamMin_half.trans (by linarith)
  have hlamMin_lt1 : lamMin < 1 := by linarith
  have h1mlam_ge : (1 / 2 : ℝ) ≤ 1 - lamMin := by linarith
  have h1mlam_sq : (1 / 4 : ℝ) ≤ (1 - lamMin) ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]; gcongr
  have hlamMin_gt : 2 / (k : ℝ) < lamMin :=
    lowDim_two_div_k_lt_lamMin hk0 hσMin0 hk_gt hlamMin_eq_q
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hkl : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk0).mp hlamMin_gt
  have hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank :=
    lowDim_rank_ge_of_n_ge M hα0 hα1 hq_gt hr_eq hd_eq hψ hn_ge
  have hslow := relSuboptimality_slow_decay_upper M hk hlamMin_gt hlamMin_le
    hoptLam_le hδ_def hη_def hα0 hα1 hr_ge heig hj heps0 heps1 hopt_eq hψ
  have hdist : scaledDist δ M.optLam Γ = min (1 - eps) eps := by
    rw [hΓ, hδ_def]
    exact scaledDist_uniformGrid hk hlamMin_lt1 hj heps0.le heps1.le (hδ_def ▸ hopt_eq)
  have heps_pos : 0 < min (1 - eps) eps ^ 2 := sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  have hpre_le :
      1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2) ≤
        4608 / scaledDist δ M.optLam Γ ^ 2 := by
    rw [hdist, div_le_div_iff₀ (by positivity) heps_pos]
    calc 1152 * min (1 - eps) eps ^ 2
        = 4608 * min (1 - eps) eps ^ 2 * (1 / 4 : ℝ) := by ring
      _ ≤ 4608 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2 :=
          mul_le_mul_of_nonneg_left h1mlam_sq (by positivity)
      _ = 4608 * (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2) := by ring
  have hlog_gt : Real.log 2 < Real.log ((k : ℝ) * σMin ^ 2 / M.σ ^ 2) := by
    have hrat : (k : ℝ) * lamMin / M.optLam = (k : ℝ) * σMin ^ 2 / M.σ ^ 2 := by
      rw [hlamMin_eq_q, hopt_eq_q]; field_simp
    have h2_lt : 2 < (k : ℝ) * σMin ^ 2 / M.σ ^ 2 := by
      rw [← hrat]
      exact hkl.trans_le ((le_div_iff₀ hopt0).mpr
        (mul_le_of_le_one_right (by positivity) hoptLam_le))
    exact Real.log_lt_log (by norm_num) h2_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ge : 1 ≤ (Real.log 2)⁻¹ * Real.log ((k : ℝ) * σMin ^ 2 / M.σ ^ 2) := by
    rw [← inv_mul_cancel₀ hlog2_pos.ne']
    exact mul_le_mul_of_nonneg_left hlog_gt.le (by positivity)
  have htau_eq : M.optLam ^ 4 / lamMin ^ 2 = lowDimTau M.σ σMin n q :=
    lowDim_tau_eq M hlamMin_eq_q hopt_eq_q
  have hrem_nn : 0 ≤ slowDecayRemainderA k M.sampleCov.rank α M.optLam lamMin +
      M.optLam ^ 4 / lamMin ^ 2 :=
    add_nonneg (slowDecayRemainderA_nonneg hopt0 hk0 hlamMin0.le (by linarith)) (by positivity)
  let C0 : ℝ :=
    if (1 / 3 : ℝ) < α then 1 + 3 / (3 * α - 1)
    else if α = 1 / 3 then 2 + 3 * Real.log 2
    else 2 + 2 / (1 - 3 * α)
  have hC0_ge1 : 1 ≤ C0 := by
    dsimp [C0]
    split_ifs with h1 h2
    · linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (show 0 ≤ 3 * α - 1 by linarith)]
    · linarith
    · have h3m : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp h1) h2]
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h3m.le]
  have hinvlog_C0 : 1 ≤ (Real.log 2)⁻¹ * C0 := by
    have h1 := mul_le_mul inv_log_two_gt_one.le hC0_ge1 zero_le_one (by positivity)
    linarith
  have htau_bound : M.optLam ^ 4 / lamMin ^ 2 ≤ (Real.log 2)⁻¹ * C0 * lowDimTau M.σ σMin n q := by
    rw [htau_eq]
    exact le_mul_of_one_le_left (by rw [lowDimTau_apply]; positivity) hinvlog_C0
  have hrem_bound :
      slowDecayRemainderA k M.sampleCov.rank α M.optLam lamMin ≤
        (Real.log 2)⁻¹ * C0 *
          (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / M.σ ^ 2) /
              (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
            lowDimTermB M.σ α k σMin (n : ℝ) q) := by
    by_cases h1 : (1 / 3 : ℝ) < α
    · have hC0 : C0 = 1 + 3 / (3 * α - 1) := by dsimp [C0]; exact ite_eq_left h1
      rw [hC0]
      exact slowDecayRemainderA_low_dim_gt hα0 hα1 h1 hn0 hσ0 hopt0 hoptLam_le hopt_eq_q
        hr_eq hL_ge
    · by_cases h2 : α = 1 / 3
      · have hC0 : C0 = 2 + 3 * Real.log 2 := by
          dsimp [C0]; rw [ite_eq_right h1, ite_eq_left h2]
        rw [hC0]
        exact slowDecayRemainderA_low_dim_eq h2 hn0 hσ0 hopt0 hoptLam_le hopt_eq_q
          hlamMin_eq_q hr_eq hL_ge
      · have hC0 : C0 = 2 + 2 / (1 - 3 * α) := by
          dsimp [C0]; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hC0]
        exact slowDecayRemainderA_low_dim_lt hα0 h1 h2 hn0 hσ0 hopt0 hoptLam_le hopt_eq_q
          hlamMin_eq_q hr_eq hL_ge
  have hsplit_main :
      slowDecayRemainderA k M.sampleCov.rank α M.optLam lamMin + M.optLam ^ 4 / lamMin ^ 2 ≤
        ((Real.log 2)⁻¹ * C0) *
          (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / M.σ ^ 2) /
              (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
            lowDimTermB M.σ α k σMin (n : ℝ) q +
            lowDimTau M.σ σMin n q) :=
    (add_le_add hrem_bound htau_bound).trans_eq (by ring)
  have hmain :
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
        (4608 / scaledDist δ M.optLam Γ ^ 2) *
          (((Real.log 2)⁻¹ * C0) *
            (((k : ℝ) ^ 2 * Real.log ((k : ℝ) * σMin ^ 2 / M.σ ^ 2) /
                (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
              lowDimTermB M.σ α k σMin (n : ℝ) q +
              lowDimTau M.σ σMin n q)) :=
    hslow.trans (mul_le_mul hpre_le hsplit_main hrem_nn (by positivity))
  refine hmain.trans_eq ?_
  rw [lowDimUpperConst_apply]
  dsimp [C0]
  ring

private lemma relSuboptimality_nonneg {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {C₁ C₂ : Finset (ℝ → ℝ)} (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) :
    0 ≤ M.relSuboptimality C₁ C₂ :=
  div_nonneg
    ((M.le_classExcessRisk_iff C₁ hC₁ 0).mpr fun _ _ => M.excessRisk_spectralShrinker_nonneg _)
    ((M.le_classExcessRisk_iff C₂ hC₂ 0).mpr fun _ _ => M.excessRisk_spectralShrinker_nonneg _)

/-- Low-dimensional lower bound on the relative sub-optimality of gradient descent versus
uniform-grid ridge regression under slow power-law eigenvalue decay `s_i = i^{-α}` with
`α ∈ (0, 1)` and `r = d = n^q` for `q ∈ (1/(α + 1), 1]`. -/
theorem relSuboptimality_low_dim_lower {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {lamMin σMin α eps δ η κ q : ℝ} {k j : ℕ} {ℓ : ℤ} {Γ : Finset ℝ}
    (hk : 2 ≤ k) (hσMin0 : 0 < σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hk_gt : 2 * (n : ℝ) ^ (1 - q) / σMin ^ 2 < (k : ℝ))
    (hoptLam_le : M.optLam ≤ 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (hq_gt : 1 / (α + 1) < q) (_hq_le : q ≤ 1)
    (hr_eq : (M.sampleCov.rank : ℝ) = (n : ℝ) ^ q) (hd_eq : (d : ℝ) = (n : ℝ) ^ q)
    (hn_ge : max ((4 : ℝ) ^ (1 / (q * (1 - α))))
      (((4 : ℝ) ^ (1 / (1 - α)) * M.σ ^ (-2 / α)) ^ (α / (q * (1 + α) - 1))) ≤ (n : ℝ))
    (_hn_q_lt : q < 1 → σMin ^ (2 / (1 - q)) ≤ (n : ℝ))
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : M.optLam = lamMin + ((j : ℝ) + eps) * δ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hdiv : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ)
    (hψ : M.ψ = 1)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ) :
    (min (1 - κ) κ ^ 2 / (512 * scaledDist δ M.optLam Γ ^ 2)) *
        (1 - (2 / (1 - α)) * ((4 * k * σMin ^ 2 / (M.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
          (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1))) *
        lowDimTau M.σ σMin n q ≤
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hk0 : (0 : ℝ) < k := by positivity
  have hopt_eq_q : M.optLam = M.σ ^ 2 * (n : ℝ) ^ (q - 1) := optLam_low_dim_eq M hd_eq hψ
  have hlamMin_eq_q : lamMin = σMin ^ 2 * (n : ℝ) ^ (q - 1) := lamMin_low_dim_eq hlamMin_def hd_eq
  have hlamMin_half : lamMin ≤ M.optLam / 2 :=
    lowDim_lamMin_le_half_optLam M hσMin0.le hσMin_lt hlamMin_eq_q hopt_eq_q
  have hlamMin_le : lamMin ≤ M.optLam := hlamMin_half.trans (by linarith [M.optLam_pos])
  have hlamMin_lt1 : lamMin < 1 := by linarith
  have hlamMin_gt : 2 / (k : ℝ) < lamMin :=
    lowDim_two_div_k_lt_lamMin hk0 hσMin0 hk_gt hlamMin_eq_q
  have hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank :=
    lowDim_rank_ge_of_n_ge M hα0 hα1 hq_gt hr_eq hd_eq hψ hn_ge
  have hdist : scaledDist δ M.optLam Γ = min (1 - eps) eps := by
    rw [hΓ, hδ_def]
    exact scaledDist_uniformGrid hk hlamMin_lt1 hj heps0.le heps1.le (hδ_def ▸ hopt_eq)
  have htau_eq : M.optLam ^ 4 / lamMin ^ 2 = lowDimTau M.σ σMin n q :=
    lowDim_tau_eq M hlamMin_eq_q hopt_eq_q
  have htau_nn : 0 ≤ lowDimTau M.σ σMin n q := by rw [lowDimTau_apply]; positivity
  set rem : ℝ := (2 / (1 - α)) * ((4 * k * σMin ^ 2 / (M.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
    (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1))
  rcases le_or_gt 1 rem with hrem_ge | hrem_lt
  · have hrel_nn : 0 ≤ M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) :=
      relSuboptimality_nonneg M (gdGrid_nonempty η (by omega))
        (uniformRidgeGrid_nonempty lamMin (by omega))
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hrem_ge)) htau_nn).trans
      hrel_nn
  · have hslow := relSuboptimality_slow_decay_lower M hk hlamMin_gt hlamMin_le hoptLam_le hδ_def
      hη_def hα0 hα1 hr_ge heig hj heps0 heps1 hopt_eq hκ0 hκ1 hdiv hψ
    have hexp_rem :
        2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
            ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α)) = rem := by
      have hbase : 4 * (k : ℝ) * lamMin / (M.optLam ^ 2 * κ) =
          (4 * (k : ℝ) * σMin ^ 2 / (M.σ ^ 4 * κ)) * (n : ℝ) ^ (1 - q) :=
        lowDim_ratio_lamMin_optLamSq (a := 4 * (k : ℝ)) (b := κ) hn0 hlamMin_eq_q hopt_eq_q
      have hr_rpow : (M.sampleCov.rank : ℝ) ^ (1 - α) = (n : ℝ) ^ (q * (1 - α)) := by
        rw [hr_eq, ← Real.rpow_mul hn0.le]
      rw [hbase, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le, hr_rpow]
      have hnpow : (n : ℝ) ^ ((1 - q) * (α⁻¹ - 1)) / (n : ℝ) ^ (q * (1 - α)) =
          ((n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1))⁻¹ := by
        rw [← Real.rpow_sub hn0, exp_low_dim_alg hα0.ne', Real.rpow_neg hn0.le]
      have h1m : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
      dsimp [rem]
      calc 2 * ((4 * (k : ℝ) * σMin ^ 2 / (M.σ ^ 4 * κ)) ^ (α⁻¹ - 1) *
              (n : ℝ) ^ ((1 - q) * (α⁻¹ - 1))) /
            ((1 - α) * (n : ℝ) ^ (q * (1 - α)))
          = (2 / (1 - α)) * ((4 * (k : ℝ) * σMin ^ 2 / (M.σ ^ 4 * κ)) ^ (α⁻¹ - 1) *
              ((n : ℝ) ^ ((1 - q) * (α⁻¹ - 1)) / (n : ℝ) ^ (q * (1 - α)))) := by field_simp
        _ = (2 / (1 - α)) * ((4 * (k : ℝ) * σMin ^ 2 / (M.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
              (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) := by rw [hnpow, ← div_eq_mul_inv]
    rw [hexp_rem, htau_eq] at hslow
    have heps_pos : 0 < min (1 - eps) eps ^ 2 := sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
    have hlamMin0 : 0 < lamMin := by
      rw [hlamMin_eq_q]
      positivity
    have h1mlam_pos : 0 < 1 - lamMin := sub_pos.mpr hlamMin_lt1
    have h1mlam_sq : (1 - lamMin) ^ 2 ≤ 1 := by
      rw [sq]
      exact (mul_le_mul (by linarith) (by linarith) h1mlam_pos.le zero_le_one).trans_eq (one_mul 1)
    have hpre_le :
        min (1 - κ) κ ^ 2 / (512 * scaledDist δ M.optLam Γ ^ 2) ≤
          min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2) := by
      rw [hdist]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc 512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2
          ≤ 512 * min (1 - eps) eps ^ 2 * 1 := mul_le_mul_of_nonneg_left h1mlam_sq (by positivity)
        _ = 512 * min (1 - eps) eps ^ 2 := mul_one _
    have htail_nn : 0 ≤ (1 - rem) * lowDimTau M.σ σMin n q :=
      mul_nonneg (sub_nonneg.mpr hrem_lt.le) htau_nn
    calc (min (1 - κ) κ ^ 2 / (512 * scaledDist δ M.optLam Γ ^ 2)) * (1 - rem) *
          lowDimTau M.σ σMin n q
        = (min (1 - κ) κ ^ 2 / (512 * scaledDist δ M.optLam Γ ^ 2)) *
            ((1 - rem) * lowDimTau M.σ σMin n q) := by ring
      _ ≤ (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
            ((1 - rem) * lowDimTau M.σ σMin n q) :=
          mul_le_mul_of_nonneg_right hpre_le htail_nn
      _ = (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
            (1 - rem) * lowDimTau M.σ σMin n q := by ring
      _ ≤ M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := hslow

end Papers.arxiv_2108_11872
