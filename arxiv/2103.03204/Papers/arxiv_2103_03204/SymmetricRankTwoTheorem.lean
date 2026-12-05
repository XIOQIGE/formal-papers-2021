module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.SymmetricRankTwoMean

import Mathlib.Probability.Independence.Integration

/-!
# Effective-Medium Spectral Limit for Symmetric Rank-Two Ensembles

This module completes the high-strip Stieltjes convergence in mean and weak spectral convergence
in probability (`Theorem 4.1`) for symmetric rank-two random matrices
`A_n = ∑_{α=1}^{m_n} ξ_{n,α} (y_{n,α} x_{n,α}ᵀ + x_{n,α} y_{n,α}ᵀ)`
under Bernoulli edge weights `ξ_{n,α} ∈ {0, 1}` with `(m_n / (n + 1)) * p_n → c₁ ≥ 0`, joint
independence of pairs `((x_{n,α}, y_{n,α}))_α`, bounded Euclidean norms, quadratic-form
concentration for `(x, x)`, `(y, y)`, and `(x, y)`, second-moment operator-norm and trace
bounds, cross-moment trace factorization, and Hilbert–Schmidt vanishing of the averaged
entrywise cross-covariance matrix.

## Main declarations

* `Papers.«arxiv-2103.03204».tendsto_integral_resolventTransform_symmetricRankTwoSum`: pointwise
  convergence off `ℝ` of the expected empirical Stieltjes transform to
  `resolventTransform (effectiveMediumMeasure (2 * c₁)) z`.
* `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_symmetricRankTwoSum`: weak convergence in
  probability of the empirical spectral distributions to `effectiveMediumMeasure (2 * c₁)`
  whose Stieltjes transform satisfies the cubic equation `z f³ + (1 - 2 c₁) f² - z f - 1 = 0`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): `Theorem 4.1`,
  `Eq. (4.1)`, `Eq. (4.2)`, `Eq. (4.3)`, `Eq. (4.4)`, `Eq. (4.5)`, `Eq. (4.6)`, `Eq. (4.7)`.

## Formalization notes

* Clause (iii) in `Theorem 4.1` (`main.tex` lines 770–775) requires mutual independence
  of the combined pairs `((x_{n,α}, y_{n,α}))_α` rather than separate mutual independence; see
  `Papers.«arxiv-2103.03204».exists_pair_swap_symmetricRankTwo_counterexample` in
  `Papers/arxiv-2103.03204/ErrataWitnesses.lean`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

/-! ### High-strip Stieltjes convergence in mean and Theorem 4.1 -/

section SymmetricRankTwoLimit

/-- Pure complex/real high-strip contraction: if three auxiliary traces `(a_i, b_i)` (`i = 0, 1, 2`)
satisfy the approximate rank-two master equation `w * a_i + b_i + r_n m_n⁻¹ ∑_β (tx_i β * f_ny β +
ty_i β * f_nx β) / (1 - f_nx β * f_ny β) → 0` with `b_0 = 1`, `b_1 = qx_tr`, `b_2 = qy_tr` close to
`1`, and `Im w` large enough, then `Δ_n = max_α (‖f_nx α - f_n‖ + ‖f_ny α - f_n‖) → 0` and
`f_n → resolventTransform (effectiveMediumMeasure (2 * c₁)) w`. -/
private lemma tendsto_of_high_strip_master_eq
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    {r : ℕ → ℝ} (hr_tend : Tendsto r atTop (𝓝 c₁))
    (hr_ev : ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ c₁ + 1)
    {w : ℂ} (hw16 : 16 * c₁ + 4 ≤ w.im) (hw20 : 20 * (c₁ + 1) * (C_Q ^ 2 + 1) + 4 ≤ w.im)
    {f_n : ℕ → ℂ} (hfn_bdd : ∀ n, ‖f_n n‖ ≤ 1 / 2)
    {f_nx f_ny : ∀ n, Fin (m n) → ℂ}
    (qx_tr qy_tr : ∀ n, Fin (m n) → ℂ)
    (hq_tr : Tendsto (fun n ↦ Finset.univ.sup' ⟨⟨0, hm_pos n⟩, Finset.mem_univ _⟩
      fun α : Fin (m n) ↦ ‖qx_tr n α - 1‖ + ‖qy_tr n α - 1‖) atTop (𝓝 0))
    (hf_ev : ∀ᶠ n in atTop,
      (∀ α : Fin (m n), ‖f_nx n α‖ ≤ 1 / 2) ∧
      (∀ α : Fin (m n), ‖f_ny n α‖ ≤ 1 / 2) ∧
      (∀ α : Fin (m n), 1 / 2 ≤ ‖1 - f_nx n α * f_ny n α‖))
    (α_max : ∀ n, Fin (m n))
    (hα_max : ∀ n (α : Fin (m n)),
      ‖f_nx n α - f_n n‖ + ‖f_ny n α - f_n n‖ ≤
        ‖f_nx n (α_max n) - f_n n‖ + ‖f_ny n (α_max n) - f_n n‖)
    {C₀' : ℝ} (hC₀' : 0 ≤ C₀') (a₀ b₀ : ℕ → ℂ) (tx₀ ty₀ : ∀ n, Fin (m n) → ℂ)
    (htx₀ : ∀ n β, ‖tx₀ n β‖ ≤ C_Q * C₀') (hty₀ : ∀ n β, ‖ty₀ n β‖ ≤ C_Q * C₀')
    (hc5₀ : ∀ n, ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
      (tx₀ n β * f_ny n β + ty₀ n β * f_nx n β) = 2 * (a₀ n * f_n n))
    (heq₀ : Tendsto (fun n ↦ w * a₀ n + b₀ n + (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) *
      ∑ β : Fin (m n), (tx₀ n β * f_ny n β + ty₀ n β * f_nx n β) /
        (1 - f_nx n β * f_ny n β))) atTop (𝓝 0))
    {C₁' : ℝ} (hC₁' : 0 ≤ C₁') (a₁ b₁ : ℕ → ℂ) (tx₁ ty₁ : ∀ n, Fin (m n) → ℂ)
    (htx₁ : ∀ n β, ‖tx₁ n β‖ ≤ C_Q * C₁') (hty₁ : ∀ n β, ‖ty₁ n β‖ ≤ C_Q * C₁')
    (hc5₁ : ∀ n, ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
      (tx₁ n β * f_ny n β + ty₁ n β * f_nx n β) = 2 * (a₁ n * f_n n))
    (heq₁ : Tendsto (fun n ↦ w * a₁ n + b₁ n + (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) *
      ∑ β : Fin (m n), (tx₁ n β * f_ny n β + ty₁ n β * f_nx n β) /
        (1 - f_nx n β * f_ny n β))) atTop (𝓝 0))
    {C₂' : ℝ} (hC₂' : 0 ≤ C₂') (a₂ b₂ : ℕ → ℂ) (tx₂ ty₂ : ∀ n, Fin (m n) → ℂ)
    (htx₂ : ∀ n β, ‖tx₂ n β‖ ≤ C_Q * C₂') (hty₂ : ∀ n β, ‖ty₂ n β‖ ≤ C_Q * C₂')
    (hc5₂ : ∀ n, ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
      (tx₂ n β * f_ny n β + ty₂ n β * f_nx n β) = 2 * (a₂ n * f_n n))
    (heq₂ : Tendsto (fun n ↦ w * a₂ n + b₂ n + (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) *
      ∑ β : Fin (m n), (tx₂ n β * f_ny n β + ty₂ n β * f_nx n β) /
        (1 - f_nx n β * f_ny n β))) atTop (𝓝 0))
    (ha₀ : a₀ = f_n) (hb₀ : b₀ = fun _ ↦ 1) (hC₀_eq : C₀' = 1)
    (ha₁ : a₁ = fun n ↦ f_nx n (α_max n)) (hb₁ : b₁ = fun n ↦ qx_tr n (α_max n))
    (hC₁_eq : C₁' = C_Q)
    (ha₂ : a₂ = fun n ↦ f_ny n (α_max n)) (hb₂ : b₂ = fun n ↦ qy_tr n (α_max n))
    (hC₂_eq : C₂' = C_Q) :
    Tendsto f_n atTop (𝓝 (resolventTransform (effectiveMediumMeasure (2 * c₁)) w)) := by
  let Δ : ℕ → ℝ := fun n ↦ ‖f_nx n (α_max n) - f_n n‖ + ‖f_ny n (α_max n) - f_n n‖
  have hden_fn (n : ℕ) : 1 / 2 ≤ ‖1 - f_n n ^ 2‖ := norm_one_sub_sq_ge_half (hfn_bdd n)
  let E_of (a b : ℕ → ℂ) (tx ty : ∀ n, Fin (m n) → ℂ) (n : ℕ) : ℂ :=
    w * a n + b n + (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) *
      ∑ β : Fin (m n), (tx n β * f_ny n β + ty n β * f_nx n β) / (1 - f_nx n β * f_ny n β))
  let A_of (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
    w * a n + b n + 2 * (r n : ℂ) * (a n * f_n n) / (1 - f_n n ^ 2)
  have hrem_bound {n : ℕ} (hr0 : 0 ≤ r n) (hr1 : r n ≤ c₁ + 1)
      (hfnx_b : ∀ α : Fin (m n), ‖f_nx n α‖ ≤ 1 / 2)
      (hfny_b : ∀ α : Fin (m n), ‖f_ny n α‖ ≤ 1 / 2)
      (hden_ab : ∀ α : Fin (m n), 1 / 2 ≤ ‖1 - f_nx n α * f_ny n α‖)
      {C_K : ℝ} (hCK : 0 ≤ C_K) (a b : ℕ → ℂ) (tx ty : ∀ n, Fin (m n) → ℂ)
      (htx : ∀ β, ‖tx n β‖ ≤ C_Q * C_K) (hty : ∀ β, ‖ty n β‖ ≤ C_Q * C_K)
      (hc5 : ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
        (tx n β * f_ny n β + ty n β * f_nx n β) = 2 * (a n * f_n n)) :
      ‖E_of a b tx ty n - A_of a b n‖ ≤ 2 * (c₁ + 1) * (C_Q * C_K) * Δ n := by
    have hm_ne : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos n).ne'
    have hden_fn_ne : 1 - f_n n ^ 2 ≠ 0 := norm_pos_iff.mp (by linarith [hden_fn n])
    have hab_diff (β : Fin (m n)) :
        ‖1 / (1 - f_nx n β * f_ny n β) - 1 / (1 - f_n n ^ 2)‖ ≤ 2 * Δ n := by
      have hden_β_ne : 1 - f_nx n β * f_ny n β ≠ 0 := norm_pos_iff.mp (by linarith [hden_ab β])
      have hid : 1 / (1 - f_nx n β * f_ny n β) - 1 / (1 - f_n n ^ 2) =
          ((f_nx n β - f_n n) * f_ny n β + f_n n * (f_ny n β - f_n n)) /
            ((1 - f_nx n β * f_ny n β) * (1 - f_n n ^ 2)) := by
        field_simp [hden_β_ne, hden_fn_ne]; ring
      rw [hid, norm_div, norm_mul]
      have hden_p : 1 / 4 ≤ ‖1 - f_nx n β * f_ny n β‖ * ‖1 - f_n n ^ 2‖ := by
        nlinarith [hden_ab β, hden_fn n]
      have hnum_p : ‖(f_nx n β - f_n n) * f_ny n β + f_n n * (f_ny n β - f_n n)‖ ≤
          (1 / 2) * Δ n := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h1 : ‖f_nx n β - f_n n‖ * ‖f_ny n β‖ ≤ ‖f_nx n β - f_n n‖ * (1 / 2) :=
          mul_le_mul_of_nonneg_left (hfny_b β) (norm_nonneg _)
        have h2 : ‖f_n n‖ * ‖f_ny n β - f_n n‖ ≤ (1 / 2) * ‖f_ny n β - f_n n‖ :=
          mul_le_mul_of_nonneg_right (hfn_bdd n) (norm_nonneg _)
        have h3 := hα_max n β
        dsimp only [Δ]; linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [show 0 ≤ Δ n by dsimp only [Δ]; positivity]
    have hsum_id :
        ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
          (tx n β * f_ny n β + ty n β * f_nx n β) / (1 - f_n n ^ 2) =
        2 * (a n * f_n n) / (1 - f_n n ^ 2) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc _ _ (1 - f_n n ^ 2)⁻¹]
      rw [hc5]
    have hdiff_eq : E_of a b tx ty n - A_of a b n =
        (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
          (tx n β * f_ny n β + ty n β * f_nx n β) *
            (1 / (1 - f_nx n β * f_ny n β) - 1 / (1 - f_n n ^ 2))) := by
      dsimp only [E_of, A_of]
      rw [add_sub_add_left_eq_sub,
        show 2 * (r n : ℂ) * (a n * f_n n) / (1 - f_n n ^ 2) =
          (r n : ℂ) * (2 * (a n * f_n n) / (1 - f_n n ^ 2)) by ring, ← hsum_id]
      simp_rw [div_eq_mul_inv, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, one_mul]
    rw [hdiff_eq, norm_mul, norm_mul, Complex.norm_real, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0, abs_of_pos (by positivity)]
    have hterm_b (β : Fin (m n)) :
        ‖(tx n β * f_ny n β + ty n β * f_nx n β) *
          (1 / (1 - f_nx n β * f_ny n β) - 1 / (1 - f_n n ^ 2))‖ ≤
        (C_Q * C_K) * (2 * Δ n) := by
      rw [norm_mul]
      have hsum_g : ‖tx n β * f_ny n β + ty n β * f_nx n β‖ ≤ C_Q * C_K := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have a1 := mul_le_mul (htx β) (hfny_b β) (norm_nonneg _) (by positivity)
        have a2 := mul_le_mul (hty β) (hfnx_b β) (norm_nonneg _) (by positivity)
        linarith
      exact mul_le_mul hsum_g (hab_diff β) (norm_nonneg _) (by positivity)
    have havg_b : (m n : ℝ)⁻¹ * ‖∑ β : Fin (m n),
        (tx n β * f_ny n β + ty n β * f_nx n β) *
          (1 / (1 - f_nx n β * f_ny n β) - 1 / (1 - f_n n ^ 2))‖ ≤
        (C_Q * C_K) * (2 * Δ n) := by
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun β _ ↦ hterm_b β)) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hm_ne, one_mul]
    calc
      r n * ((m n : ℝ)⁻¹ * ‖∑ β : Fin (m n),
          (tx n β * f_ny n β + ty n β * f_nx n β) *
            (1 / (1 - f_nx n β * f_ny n β) - 1 / (1 - f_n n ^ 2))‖)
          ≤ (c₁ + 1) * ((C_Q * C_K) * (2 * Δ n)) :=
        mul_le_mul hr1 havg_b (by positivity) (by positivity)
      _ = 2 * (c₁ + 1) * (C_Q * C_K) * Δ n := by ring
  have hΔ_tend : Tendsto Δ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hr_ev, hf_ev,
      hq_tr.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 2)),
      (tendsto_zero_iff_norm_tendsto_zero.mp heq₀).eventually
        (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8)),
      (tendsto_zero_iff_norm_tendsto_zero.mp heq₁).eventually
        (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8)),
      (tendsto_zero_iff_norm_tendsto_zero.mp heq₂).eventually
        (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8))]
      with n ⟨hr0, hr1⟩ ⟨hfnx_b, hfny_b, hden_ab⟩ htr_n hE0_n hE1_n hE2_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hE0_n hE1_n hE2_n ⊢
    have htr_lt : Finset.univ.sup' ⟨⟨0, hm_pos n⟩, Finset.mem_univ _⟩
        (fun α : Fin (m n) ↦ ‖qx_tr n α - 1‖ + ‖qy_tr n α - 1‖) < ε / 2 :=
      (abs_lt.mp (by simpa [Real.dist_eq] using htr_n)).2
    have hb0 : ‖A_of a₀ b₀ n‖ ≤ 2 * (c₁ + 1) * (C_Q * 1) * Δ n + ‖E_of a₀ b₀ tx₀ ty₀ n‖ := by
      have hrem := hrem_bound hr0 hr1 hfnx_b hfny_b hden_ab hC₀'
        a₀ b₀ tx₀ ty₀ (htx₀ n) (hty₀ n) (hc5₀ n)
      rw [hC₀_eq] at hrem
      have htri := norm_sub_norm_le (A_of a₀ b₀ n) (E_of a₀ b₀ tx₀ ty₀ n)
      rw [norm_sub_rev] at htri; linarith
    have hcoeff_low : w.im - 2 * (c₁ + 1) ≤ ‖w + 2 * (r n : ℂ) * f_n n / (1 - f_n n ^ 2)‖ := by
      have htri := norm_sub_norm_le w (-(2 * (r n : ℂ) * f_n n / (1 - f_n n ^ 2)))
      rw [sub_neg_eq_add, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr0] at htri
      have hw_ge : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
      have hq_le : ‖(2 : ℂ)‖ * r n * ‖f_n n‖ / ‖1 - f_n n ^ 2‖ ≤ 2 * (c₁ + 1) := by
        simp only [Complex.norm_ofNat]
        rw [div_le_iff₀ (by linarith [hden_fn n])]; nlinarith [hfn_bdd n, hden_fn n]
      linarith
    have hdiff_i {C_i : ℝ} (hCi : 0 ≤ C_i) (hCi_eq : C_i = C_Q)
        (a_i b_i : ℕ → ℂ) (tx_i ty_i : ∀ n, Fin (m n) → ℂ)
        (htx_i : ∀ β, ‖tx_i n β‖ ≤ C_Q * C_i) (hty_i : ∀ β, ‖ty_i n β‖ ≤ C_Q * C_i)
        (hc5_i : ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
          (tx_i n β * f_ny n β + ty_i n β * f_nx n β) = 2 * (a_i n * f_n n)) :
        (w.im - 2 * (c₁ + 1)) * ‖a_i n - f_n n‖ ≤
          ‖b_i n - 1‖ + 2 * (c₁ + 1) * (C_Q + C_Q ^ 2) * Δ n +
            ‖E_of a₀ b₀ tx₀ ty₀ n‖ + ‖E_of a_i b_i tx_i ty_i n‖ := by
      have hrem := hrem_bound hr0 hr1 hfnx_b hfny_b hden_ab hCi a_i b_i tx_i ty_i htx_i hty_i hc5_i
      rw [hCi_eq] at hrem
      have hbi : ‖A_of a_i b_i n‖ ≤
          2 * (c₁ + 1) * (C_Q * C_Q) * Δ n + ‖E_of a_i b_i tx_i ty_i n‖ := by
        have htri := norm_sub_norm_le (A_of a_i b_i n) (E_of a_i b_i tx_i ty_i n)
        rw [norm_sub_rev] at htri; linarith
      have h1 : (w.im - 2 * (c₁ + 1)) * ‖a_i n - f_n n‖ ≤
          ‖(w + 2 * (r n : ℂ) * f_n n / (1 - f_n n ^ 2)) * (a_i n - f_n n)‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hcoeff_low (norm_nonneg _)
      rw [show (w + 2 * (r n : ℂ) * f_n n / (1 - f_n n ^ 2)) * (a_i n - f_n n) =
          A_of a_i b_i n - A_of a₀ b₀ n - (b_i n - 1) by
        dsimp only [A_of]; rw [ha₀, hb₀]; ring] at h1
      have h2 := norm_sub_le (A_of a_i b_i n - A_of a₀ b₀ n) (b_i n - 1)
      have h3 := norm_sub_le (A_of a_i b_i n) (A_of a₀ b₀ n)
      linarith [show 2 * (c₁ + 1) * (C_Q + C_Q ^ 2) * Δ n =
        2 * (c₁ + 1) * (C_Q * 1) * Δ n + 2 * (c₁ + 1) * (C_Q * C_Q) * Δ n by ring]
    have hx_diff := hdiff_i hC₁' hC₁_eq a₁ b₁ tx₁ ty₁ (htx₁ n) (hty₁ n) (hc5₁ n)
    have hy_diff := hdiff_i hC₂' hC₂_eq a₂ b₂ tx₂ ty₂ (htx₂ n) (hty₂ n) (hc5₂ n)
    have ha1n : a₁ n = f_nx n (α_max n) := congr_fun ha₁ n
    have hb1n : b₁ n = qx_tr n (α_max n) := congr_fun hb₁ n
    have ha2n : a₂ n = f_ny n (α_max n) := congr_fun ha₂ n
    have hb2n : b₂ n = qy_tr n (α_max n) := congr_fun hb₂ n
    rw [ha1n, hb1n] at hx_diff
    rw [ha2n, hb2n] at hy_diff
    have htr_max : ‖qx_tr n (α_max n) - 1‖ + ‖qy_tr n (α_max n) - 1‖ ≤ ε / 2 :=
      (Finset.le_sup' (fun α : Fin (m n) ↦ ‖qx_tr n α - 1‖ + ‖qy_tr n α - 1‖)
        (Finset.mem_univ (α_max n))).trans htr_lt.le
    have hgap : (4 * (c₁ + 1) * (C_Q + C_Q ^ 2) + 2) * Δ n ≤
        (w.im - 2 * (c₁ + 1)) * Δ n := by
      refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [Δ]; positivity)
      have hcq2 : C_Q + C_Q ^ 2 ≤ 2 * (C_Q ^ 2 + 1) := by
        have hsq : 0 ≤ (C_Q - 1) ^ 2 + C_Q ^ 2 + 1 := by positivity
        linarith only [hsq]
      have hmul_cq : 4 * (c₁ + 1) * (C_Q + C_Q ^ 2) ≤ 4 * (c₁ + 1) * (2 * (C_Q ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hcq2 (by positivity)
      have hc1_le : 2 * (c₁ + 1) ≤ 2 * (c₁ + 1) * (C_Q ^ 2 + 1) :=
        le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (sq_nonneg C_Q))
      have hprod_nn : 0 ≤ (c₁ + 1) * (C_Q ^ 2 + 1) := by positivity
      have h8_le : 4 * (c₁ + 1) * (2 * (C_Q ^ 2 + 1)) ≤ 18 * (c₁ + 1) * (C_Q ^ 2 + 1) := by
        linarith only [hprod_nn]
      linarith only [hmul_cq, h8_le, hc1_le, hw20]
    have hsum_ineq : (w.im - 2 * (c₁ + 1)) * Δ n ≤
        4 * (c₁ + 1) * (C_Q + C_Q ^ 2) * Δ n +
          (‖qx_tr n (α_max n) - 1‖ + ‖qy_tr n (α_max n) - 1‖ +
            2 * ‖E_of a₀ b₀ tx₀ ty₀ n‖ + ‖E_of a₁ b₁ tx₁ ty₁ n‖ + ‖E_of a₂ b₂ tx₂ ty₂ n‖) := by
      dsimp only [Δ]; linarith only [hx_diff, hy_diff]
    have h2Δ : 2 * Δ n ≤
        ‖qx_tr n (α_max n) - 1‖ + ‖qy_tr n (α_max n) - 1‖ +
          2 * ‖E_of a₀ b₀ tx₀ ty₀ n‖ + ‖E_of a₁ b₁ tx₁ ty₁ n‖ + ‖E_of a₂ b₂ tx₂ ty₂ n‖ := by
      linarith only [hgap, hsum_ineq]
    linarith only [h2Δ, htr_max, hE0_n, hE1_n, hE2_n, hε]
  have hrat_rem : Tendsto (fun n ↦
      w * f_n n + 1 + ((2 * c₁ : ℝ) : ℂ) * f_n n ^ 2 / (1 - f_n n ^ 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M_c : ℝ := 2 * (c₁ + 1) * C_Q + 1
    have hMc_pos : 0 < M_c := by positivity
    filter_upwards [hr_ev, hf_ev,
      hΔ_tend.eventually
        (Metric.ball_mem_nhds 0 (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) hMc_pos))),
      (tendsto_zero_iff_norm_tendsto_zero.mp heq₀).eventually
        (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3)),
      hr_tend.eventually (Metric.ball_mem_nhds c₁ (by positivity : 0 < ε / 3))]
      with n ⟨hr0, hr1⟩ ⟨hfnx_b, hfny_b, hden_ab⟩ hΔ_n hE_n hr_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hΔ_n hE_n
    rw [Real.dist_eq] at hr_n
    rw [dist_zero_right]
    have hrem := hrem_bound hr0 hr1 hfnx_b hfny_b hden_ab hC₀'
      a₀ b₀ tx₀ ty₀ (htx₀ n) (hty₀ n) (hc5₀ n)
    rw [hC₀_eq] at hrem
    have h1 : ‖A_of a₀ b₀ n‖ ≤ 2 * (c₁ + 1) * C_Q * Δ n + ‖E_of a₀ b₀ tx₀ ty₀ n‖ := by
      have htri := norm_sub_norm_le (A_of a₀ b₀ n) (E_of a₀ b₀ tx₀ ty₀ n)
      rw [norm_sub_rev] at htri; linarith
    have h2 : ‖w * f_n n + 1 + ((2 * c₁ : ℝ) : ℂ) * f_n n ^ 2 / (1 - f_n n ^ 2)‖ ≤
        ‖A_of a₀ b₀ n‖ + |r n - c₁| := by
      rw [show w * f_n n + 1 + ((2 * c₁ : ℝ) : ℂ) * f_n n ^ 2 / (1 - f_n n ^ 2) =
          A_of a₀ b₀ n - 2 * ((r n : ℂ) - (c₁ : ℂ)) * (f_n n ^ 2 / (1 - f_n n ^ 2)) by
        dsimp only [A_of]; rw [ha₀, hb₀]; push_cast; ring]
      have hq : ‖2 * ((r n : ℂ) - (c₁ : ℂ)) * (f_n n ^ 2 / (1 - f_n n ^ 2))‖ ≤ |r n - c₁| := by
        rw [norm_mul, norm_mul, norm_div, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        simp only [Complex.norm_ofNat]
        have hf2 : ‖f_n n‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (f_n n), hfn_bdd n]
        have hdiv : ‖f_n n‖ ^ 2 / ‖1 - f_n n ^ 2‖ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith [hden_fn n])]; linarith [hden_fn n]
        nlinarith [abs_nonneg (r n - c₁)]
      exact (norm_sub_le _ _).trans (by linarith)
    have hΔ_lt : 2 * (c₁ + 1) * C_Q * Δ n < ε / 3 := by
      have hm1 : 2 * (c₁ + 1) * C_Q * Δ n ≤ M_c * Δ n :=
        mul_le_mul_of_nonneg_right (by dsimp only [M_c]; linarith) (by dsimp only [Δ]; positivity)
      have hm2 : M_c * Δ n < M_c * (ε / (3 * M_c)) := mul_lt_mul_of_pos_left hΔ_n hMc_pos
      have hsimpl : M_c * (ε / (3 * M_c)) = ε / 3 := by field_simp [hMc_pos.ne']
      linarith
    linarith
  exact tendsto_of_rational_remainder_tendsto_zero hc₁ hw16 hfn_bdd hrat_rem

/-- **Expected Stieltjes transform convergence for symmetric rank-two ensembles**: under the
hypotheses of `Theorem 4.1`, for every `z : ℂ` with `z.im ≠ 0`, the expected empirical
Stieltjes transform of `symmetricRankTwoSum` converges to
`resolventTransform (effectiveMediumMeasure (2 * c₁)) z`. -/
theorem tendsto_integral_resolventTransform_symmetricRankTwoSum
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hξ_meas : ∀ n α, AEMeasurable (ξ n α) (P n))
    (hiξ : ∀ n, iIndepFun (ξ n) (P n))
    (hp_bern : ∀ n α, ∀ᵐ ω ∂(P n), ξ n α ω = 0 ∨ ξ n α ω = 1)
    {p : ℕ → ℝ} (hp_mean : ∀ n α, ∫ ω, ξ n α ω ∂(P n) = p n)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hmp : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * p n) atTop (𝓝 c₁))
    {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hixy : ∀ n, iIndepFun (fun α ω ↦ (x n α ω, y n α ω)) (P n))
    (hξxy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ (x n α ω, y n α ω)) (P n))
    {C₀ : ℝ} (hbdd : ∀ n α, ∀ᵐ ω ∂(P n),
      ‖WithLp.toLp 2 (x n α ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ≤ C₀)
    (hconc_x : HasQuadraticFormConcentration P (fun n ↦ n + 1) m x)
    (hconc_y : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hconc_xy : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (α : Fin (m n))
      (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      ‖D‖ = 1 → variance (fun ω ↦ x n α ω ⬝ᵥ (D *ᵥ y n α ω)) (P n) < ε)
    {C_Q : ℝ} (hQ_norm : ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (x n α)‖ ≤ C_Q / (n + 1 : ℝ) ∧
        ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_Q / (n + 1 : ℝ) ∧
        ‖crossMomentMatrix (P n) (x n α) (y n α)‖ ≤ C_Q / (n + 1 : ℝ))
    (hQ_trace : Tendsto (fun n ↦ Finset.univ.sup' ⟨⟨0, hm_pos n⟩, Finset.mem_univ _⟩
      fun α : Fin (m n) ↦
        |(secondMomentMatrix (P n) (x n α)).trace - 1| +
          |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0))
    (hclause5 : ∀ n (K₁ K₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      ((m n : ℝ)⁻¹) * ∑ α : Fin (m n),
        (secondMomentMatrix (P n) (x n α) * K₁).trace *
          (secondMomentMatrix (P n) (y n α) * K₂).trace =
        (((n + 1 : ℝ)⁻¹) * K₁.trace) * (((n + 1 : ℝ)⁻¹) * K₂.trace))
    (hclause6 : Tendsto (fun (n : ℕ) ↦ (n + 1 : ℝ) *
      (Matrix.of fun i j ↦ ((m n : ℝ)⁻¹) * ∑ α : Fin (m n),
        |crossMomentMatrix (P n) (x n α) (y n α) i j|).matrixFrobNorm ^ 2) atTop (𝓝 0))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ∫ ω, resolventTransform
      ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).spectralMeasure
        (isHermitian_symmetricRankTwoSum _ _ _) : Measure ℝ) z ∂(P n))
      atTop (𝓝 (resolventTransform (effectiveMediumMeasure (2 * c₁)) z)) := by
  have hx4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (x n α ω)) 4 (P n) :=
    (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m x).mp hconc_x |>.2.1
  have hy4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n) :=
    (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hconc_y |>.2.1
  have hx_meas : ∀ n α, AEMeasurable (x n α) (P n) :=
    fun n α ↦ aemeasurable_of_memLp_toLp (hx4 n α)
  have hy_meas : ∀ n α, AEMeasurable (y n α) (P n) :=
    fun n α ↦ aemeasurable_of_memLp_toLp (hy4 n α)
  have hξ2 : ∀ n α, MemLp (ξ n α) 2 (P n) := fun n α ↦
    (bernoulli_props (hξ_meas n α) (hp_bern n α) (hp_mean n α)).1
  obtain ⟨hC₀, hCQ⟩ := nonneg_bounds_of_bdd_and_Q hm_pos hbdd hQ_norm
  let η₀ : ℝ := max 1 (max (6 * C₀ + 1)
    (max (2 * C_Q + 1) (max (16 * c₁ + 4) (20 * (c₁ + 1) * (C_Q ^ 2 + 1) + 4))))
  have hη₀_pos : 0 < η₀ := by positivity
  refine tendsto_integral_resolventTransform_spectralMeasure_of_high_im
    (fun n ω ↦ isHermitian_symmetricRankTwoSum
      (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω))
    (fun n ↦ aemeasurable_symmetricRankTwoSum_entry (hξ_meas n) (hx_meas n) (hy_meas n))
    ⟨η₀, hη₀_pos, fun w hw ↦ ?_⟩ hz
  have hw1 : 1 ≤ w.im := ((le_max_left _ _).trans hw.le)
  have hw6 : 6 * C₀ + 1 ≤ w.im := ((le_max_left _ _).trans ((le_max_right _ _).trans hw.le))
  have hw2Q : 2 * C_Q + 1 ≤ w.im :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw.le)))
  have hw16 : 16 * c₁ + 4 ≤ w.im :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw.le))))
  have hw20 : 20 * (c₁ + 1) * (C_Q ^ 2 + 1) + 4 ≤ w.im :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw.le))))
  have hw_pos : 0 < w.im := by linarith
  have hw_ne : w.im ≠ 0 := hw_pos.ne'
  have hw_strip : max 1 (max (6 * C₀ + 1) (2 * C_Q + 1)) ≤ w.im :=
    max_le hw1 (max_le hw6 hw2Q)
  let G : ∀ n, Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun n ω ↦
    ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
      Complex.ofReal - w • 1)⁻¹
  let f_n : ℕ → ℂ := fun n ↦ ∫ ω, ((n + 1 : ℝ)⁻¹ : ℂ) * (G n ω).trace ∂(P n)
  let tr_x (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (β : Fin (m n)) : ℂ :=
    ∫ ω, ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * M * G n ω).trace ∂(P n)
  let tr_y (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (β : Fin (m n)) : ℂ :=
    ∫ ω, ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * M * G n ω).trace ∂(P n)
  let f_nx : ∀ n, Fin (m n) → ℂ := fun n α ↦
    ∫ ω, ((secondMomentMatrix (P n) (x n α)).map Complex.ofReal * G n ω).trace ∂(P n)
  let f_ny : ∀ n, Fin (m n) → ℂ := fun n α ↦
    ∫ ω, ((secondMomentMatrix (P n) (y n α)).map Complex.ofReal * G n ω).trace ∂(P n)
  let r : ℕ → ℝ := fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * p n
  have hfn_eq (n : ℕ) :
      ∫ ω, resolventTransform
        ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).spectralMeasure
          (isHermitian_symmetricRankTwoSum _ _ _) : Measure ℝ) w ∂(P n) = f_n n := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [f_n, G]
    rw [resolventTransform_spectralMeasure_real _ hw_ne]
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; push_cast; rfl
  simp_rw [hfn_eq]
  have hG_bdd (n : ℕ) (ω : Ω n) : ‖G n ω‖ ≤ 1 := resolvent_bdd_one _ _ _ hw1
  have hfn_bdd (n : ℕ) : ‖f_n n‖ ≤ 1 / 2 := by
    refine (norm_integral_le_of_norm_le_const (C := 1 / 2) (.of_forall fun ω ↦ ?_)).trans_eq
      (by simp)
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1]
    have htr : ‖(G n ω).trace‖ ≤ (n + 1 : ℝ) * w.im⁻¹ := by
      refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans ?_
      have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
      rw [hcard]
      exact mul_le_mul_of_nonneg_left
        (by simpa [abs_of_pos hw_pos] using (isHermitian_symmetricRankTwoSum (fun α ↦ ξ n α ω)
          (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hw_ne)
        hn1.le
    calc
      (n + 1 : ℝ)⁻¹ * ‖(G n ω).trace‖ ≤ (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * w.im⁻¹) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
      _ = w.im⁻¹ := by field_simp [hn1.ne']
      _ ≤ 1 / 2 := (inv_le_comm₀ hw_pos (by norm_num)).mpr (by linarith)
  have hden_fn (n : ℕ) : 1 / 2 ≤ ‖1 - f_n n ^ 2‖ := norm_one_sub_sq_ge_half (hfn_bdd n)
  have hf_ev : ∀ᶠ (n : ℕ) in atTop,
      (∀ α : Fin (m n), ‖f_nx n α‖ ≤ 1 / 2) ∧
      (∀ α : Fin (m n), ‖f_ny n α‖ ≤ 1 / 2) ∧
      (∀ α : Fin (m n), 1 / 2 ≤ ‖1 - f_nx n α * f_ny n α‖) := by
    refine .of_forall fun n ↦ ?_
    have hGw (ω : Ω n) : ‖G n ω‖ ≤ w.im⁻¹ := by
      simpa [G, abs_of_pos hw_pos] using
        (isHermitian_symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
          (fun α ↦ y n α ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hw_ne
    have hCw : C_Q * w.im⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hw_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hfx (α : Fin (m n)) : ‖f_nx n α‖ ≤ 1 / 2 :=
      (norm_integral_trace_map_mul_le hCQ (hQ_norm n α).1 hGw).trans hCw
    have hfy (α : Fin (m n)) : ‖f_ny n α‖ ≤ 1 / 2 :=
      (norm_integral_trace_map_mul_le hCQ (hQ_norm n α).2.1 hGw).trans hCw
    refine ⟨hfx, hfy, fun α ↦ ?_⟩
    have hp : ‖f_nx n α * f_ny n α‖ ≤ 1 / 4 := by
      rw [norm_mul]; nlinarith [norm_nonneg (f_nx n α), norm_nonneg (f_ny n α), hfx α, hfy α]
    have h1 := norm_sub_norm_le (1 : ℂ) (f_nx n α * f_ny n α)
    simp only [norm_one] at h1; linarith
  let E_err : (∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℕ → ℂ := fun K n ↦
    w * (∫ ω, (((n + 1 : ℝ)⁻¹ : ℂ) • K n * G n ω).trace ∂(P n)) +
      ((n + 1 : ℝ)⁻¹ : ℂ) * (K n).trace +
      (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
        (tr_x n (K n) β * f_ny n β + tr_y n (K n) β * f_nx n β) /
          (1 - f_nx n β * f_ny n β))
  have hmaster_eq {C_K : ℝ} (hCK : 0 ≤ C_K) (K : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      (hK_symm : ∀ n, (K n)ᵀ = K n) (hK_bdd : ∀ n, ‖K n‖ ≤ C_K) :
      Tendsto (E_err K) atTop (𝓝 0) := by
    have hq_xy := tendsto_avg_weighted_bilinear_quotient hm_pos hiξ hξ2 hp_bern hc₁ hmp
      hx4 hy4 hixy hξxy hbdd hconc_x hconc_y hconc_xy hQ_norm hclause6 hp_mean hCK K hK_bdd
      y x (fun _ _ ↦ Or.inr ⟨rfl, rfl⟩) hw_strip
    have hq_yx := tendsto_avg_weighted_bilinear_quotient hm_pos hiξ hξ2 hp_bern hc₁ hmp
      hx4 hy4 hixy hξxy hbdd hconc_x hconc_y hconc_xy hQ_norm hclause6 hp_mean hCK K hK_bdd
      x y (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩) hw_strip
    have hrew (n : ℕ) (hden_ab : ∀ β : Fin (m n), 1 / 2 ≤ ‖1 - f_nx n β * f_ny n β‖) :
        E_err K n =
          (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
            (∫ ω, woodburyRankTwoNum (K n)
                ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
                  (fun α ↦ y n α ω) β).map Complex.ofReal - w • 1)⁻¹
                (y n β ω) (x n β ω) /
              rankTwoDenom (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω)
                (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map Complex.ofReal - w • 1)⁻¹)
                1 (x n β ω) (y n β ω) ∂(P n) +
            (tr_x n (K n) β * f_ny n β) / (1 - f_nx n β * f_ny n β))) +
          (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
            (∫ ω, woodburyRankTwoNum (K n)
                ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
                  (fun α ↦ y n α ω) β).map Complex.ofReal - w • 1)⁻¹
                (x n β ω) (y n β ω) /
              rankTwoDenom (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω)
                (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map Complex.ofReal - w • 1)⁻¹)
                1 (x n β ω) (y n β ω) ∂(P n) +
            (tr_y n (K n) β * f_nx n β) / (1 - f_nx n β * f_ny n β))) := by
      dsimp only [E_err, tr_x, tr_y]
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hm_ne : (m n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos n).ne'
      have hn_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hKG_int := integrable_trace_mul_inv_symmetricRankTwoSum
        (hξ_meas n) (hx_meas n) (hy_meas n) (K n) hw_ne
      have htr_smul : ∫ ω, (((n + 1 : ℝ)⁻¹ : ℂ) • K n * G n ω).trace ∂(P n) =
          ((n + 1 : ℝ)⁻¹ : ℂ) * ∫ ω, (K n * G n ω).trace ∂(P n) := by
        simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        exact integral_const_mul _ _
      have hlhs_exp :
          w * (∫ ω, (((n + 1 : ℝ)⁻¹ : ℂ) • K n * G n ω).trace ∂(P n)) +
            ((n + 1 : ℝ)⁻¹ : ℂ) * (K n).trace =
          (r n : ℂ) * (((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
            (∫ ω, woodburyRankTwoNum (K n)
                ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
                  (fun α ↦ y n α ω) β).map Complex.ofReal - w • 1)⁻¹
                (y n β ω) (x n β ω) /
              rankTwoDenom (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω)
                (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map Complex.ofReal - w • 1)⁻¹)
                1 (x n β ω) (y n β ω) ∂(P n) +
            ∫ ω, woodburyRankTwoNum (K n)
                ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
                  (fun α ↦ y n α ω) β).map Complex.ofReal - w • 1)⁻¹
                (x n β ω) (y n β ω) /
              rankTwoDenom (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω)
                (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map Complex.ofReal - w • 1)⁻¹)
                1 (x n β ω) (y n β ω) ∂(P n))) := by
        have hpt (ω : Ω n) : w * (K n * G n ω).trace + (K n).trace =
            ∑ β : Fin (m n), (ξ n β ω : ℂ) *
              (vecOfReal (x n β ω) ⬝ᵥ ((K n * G n ω) *ᵥ vecOfReal (y n β ω)) +
                vecOfReal (y n β ω) ⬝ᵥ ((K n * G n ω) *ᵥ vecOfReal (x n β ω))) :=
          trace_mul_inv_symmetricRankTwoSum_eq _ _ _ (hK_symm n) hw_ne
        have hG_m := aemeasurable_inv_symmetricRankTwoSum (hξ_meas n) (hx_meas n) (hy_meas n) w
        have hint1 (β : Fin (m n)) := integrable_xi_mul_dotProduct_mulVec (hξ_meas n β)
          (hp_bern n β) (hx_meas n β) (hy_meas n β)
          ((hbdd n β).mono fun _ h ↦ h.1) ((hbdd n β).mono fun _ h ↦ h.2)
          hG_m (hG_bdd n) hCK (hK_bdd n)
        have hint2 (β : Fin (m n)) := integrable_xi_mul_dotProduct_mulVec (hξ_meas n β)
          (hp_bern n β) (hy_meas n β) (hx_meas n β)
          ((hbdd n β).mono fun _ h ↦ h.2) ((hbdd n β).mono fun _ h ↦ h.1)
          hG_m (hG_bdd n) hCK (hK_bdd n)
        have hint_sum : ∫ ω, (w * (K n * G n ω).trace + (K n).trace) ∂(P n) =
            ∑ β : Fin (m n), (∫ ω, (ξ n β ω : ℂ) *
                (vecOfReal (x n β ω) ⬝ᵥ ((K n * G n ω) *ᵥ vecOfReal (y n β ω))) ∂(P n) +
              ∫ ω, (ξ n β ω : ℂ) *
                (vecOfReal (y n β ω) ⬝ᵥ ((K n * G n ω) *ᵥ vecOfReal (x n β ω))) ∂(P n)) := by
          simp_rw [hpt, mul_add]
          dsimp only [G]
          have hint12 (β : Fin (m n)) : Integrable (fun ω ↦
              (ξ n β ω : ℂ) * (vecOfReal (x n β ω) ⬝ᵥ
                ((K n * ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
                  (fun α ↦ y n α ω)).map Complex.ofReal - w • 1)⁻¹) *ᵥ
                  vecOfReal (y n β ω))) +
              (ξ n β ω : ℂ) * (vecOfReal (y n β ω) ⬝ᵥ
                ((K n * ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
                  (fun α ↦ y n α ω)).map Complex.ofReal - w • 1)⁻¹) *ᵥ
                  vecOfReal (x n β ω)))) (P n) :=
            (hint1 β).add (hint2 β)
          rw [integral_finsetSum _ fun β _ ↦ hint12 β]
          exact Finset.sum_congr rfl fun β _ ↦ integral_add (hint1 β) (hint2 β)
        have hlin : w * (∫ ω, (K n * G n ω).trace ∂(P n)) + (K n).trace =
            ∫ ω, (w * (K n * G n ω).trace + (K n).trace) ∂(P n) := by
          rw [integral_add (hKG_int.const_mul w) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
        rw [htr_smul, show w * (((n + 1 : ℝ)⁻¹ : ℂ) * ∫ ω, (K n * G n ω).trace ∂(P n)) +
            ((n + 1 : ℝ)⁻¹ : ℂ) * (K n).trace =
            ((n + 1 : ℝ)⁻¹ : ℂ) * (w * (∫ ω, (K n * G n ω).trace ∂(P n)) + (K n).trace) by ring,
          hlin, hint_sum]
        dsimp only [G]
        simp_rw [hq_xy.1 n, hq_yx.1 n, ← mul_add, ← Finset.mul_sum]
        have hr_eq : ((n + 1 : ℝ)⁻¹ : ℂ) * (p n : ℂ) = (r n : ℂ) * ((m n : ℝ)⁻¹ : ℂ) := by
          dsimp only [r]; push_cast; field_simp [hm_ne, hn_ne]
        rw [← mul_assoc, hr_eq, mul_assoc]
      rw [hlhs_exp]
      rw [← mul_add, ← mul_add, ← mul_add, ← mul_add,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine congrArg ((r n : ℂ) * ·) (congrArg (((m n : ℝ)⁻¹ : ℂ) * ·)
        (Finset.sum_congr rfl fun β _ ↦ ?_))
      have hden_ne : 1 - f_ny n β * f_nx n β ≠ 0 := by
        rw [mul_comm]; exact norm_pos_iff.mp (by linarith [hden_ab β])
      field_simp [hden_ne]; ring
    have hr_tend : Tendsto (fun n ↦ (r n : ℂ)) atTop (𝓝 (c₁ : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hmp
    simpa only [mul_zero, add_zero] using
      ((hr_tend.mul hq_xy.2).add (hr_tend.mul hq_yx.2)).congr' (by
        filter_upwards [hf_ev] with n ⟨_, _, hden_ab⟩
        exact (hrew n hden_ab).symm)
  have hmax_ex (n : ℕ) : ∃ α₀ : Fin (m n), ∀ α : Fin (m n),
      ‖f_nx n α - f_n n‖ + ‖f_ny n α - f_n n‖ ≤
        ‖f_nx n α₀ - f_n n‖ + ‖f_ny n α₀ - f_n n‖ := by
    obtain ⟨α₀, _, hα₀⟩ := Finset.exists_max_image Finset.univ
      (fun α : Fin (m n) ↦ ‖f_nx n α - f_n n‖ + ‖f_ny n α - f_n n‖)
      ⟨⟨0, hm_pos n⟩, Finset.mem_univ _⟩
    exact ⟨α₀, fun α ↦ hα₀ α (Finset.mem_univ α)⟩
  let α_max (n : ℕ) : Fin (m n) := Classical.choose (hmax_ex n)
  have hα_max (n : ℕ) (α : Fin (m n)) :
      ‖f_nx n α - f_n n‖ + ‖f_ny n α - f_n n‖ ≤
        ‖f_nx n (α_max n) - f_n n‖ + ‖f_ny n (α_max n) - f_n n‖ :=
    Classical.choose_spec (hmax_ex n) α
  let Δ : ℕ → ℝ := fun n ↦ ‖f_nx n (α_max n) - f_n n‖ + ‖f_ny n (α_max n) - f_n n‖
  have heq_1 := hmaster_eq zero_le_one (fun _ ↦ 1) (fun _ ↦ Matrix.transpose_one)
    (fun _ ↦ Matrix.l2_opNorm_one_le)
  let K_u : (∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ) → ∀ n,
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun u n ↦
    ((n + 1 : ℝ) : ℂ) • (secondMomentMatrix (P n) (u n (α_max n))).map Complex.ofReal
  have hKu_bdd (u : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ)
      (hQu : ∀ n α, ‖secondMomentMatrix (P n) (u n α)‖ ≤ C_Q / (n + 1 : ℝ)) (n : ℕ) :
      ‖K_u u n‖ ≤ C_Q := by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    dsimp only [K_u]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1]
    exact (mul_le_mul_of_nonneg_left ((opNorm_map_ofReal_le _).trans (hQu n (α_max n)))
      hn1.le).trans_eq (by field_simp [hn1.ne'])
  have heq_Ku (u : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ)
      (hQu : ∀ n α, ‖secondMomentMatrix (P n) (u n α)‖ ≤ C_Q / (n + 1 : ℝ)) :=
    hmaster_eq hCQ (K_u u) (fun n ↦ by
      ext i j; simp [K_u, secondMomentMatrix_apply, mul_comm]) (hKu_bdd u hQu)
  have heq_Kx := heq_Ku x (fun n α ↦ (hQ_norm n α).1)
  have heq_Ky := heq_Ku y (fun n α ↦ (hQ_norm n α).2.1)
  have hclause5_int (n : ℕ) (M₁ M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n), tr_x n M₁ β * tr_y n M₂ β =
        (∫ ω, (((n + 1 : ℝ)⁻¹ : ℂ) • M₁ * G n ω).trace ∂(P n)) *
          (∫ ω, (((n + 1 : ℝ)⁻¹ : ℂ) • M₂ * G n ω).trace ∂(P n)) := by
    have hqx (β : Fin (m n)) : Integrable (fun ω ↦
        ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * M₁ * G n ω).trace) (P n) := by
      simpa only [G] using integrable_trace_mul_inv_symmetricRankTwoSum
        (hξ_meas n) (hx_meas n) (hy_meas n)
        ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * M₁) hw_ne
    have hqy (β : Fin (m n)) : Integrable (fun ω ↦
        ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * M₂ * G n ω).trace) (P n) := by
      simpa only [G] using integrable_trace_mul_inv_symmetricRankTwoSum
        (hξ_meas n) (hx_meas n) (hy_meas n)
        ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * M₂) hw_ne
    have hstep1 :
        ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n), tr_x n M₁ β * tr_y n M₂ β =
          ∫ ω₂, ∫ ω₁, ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
            ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * (M₁ * G n ω₁)).trace *
              ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * (M₂ * G n ω₂)).trace
            ∂(P n) ∂(P n) := by
      have hrew_y (β : Fin (m n)) :
          tr_x n M₁ β * tr_y n M₂ β =
          ∫ ω₂, tr_x n M₁ β *
            ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * M₂ * G n ω₂).trace ∂(P n) := by
        dsimp only [tr_y]; rw [integral_const_mul]
      have h_int_y (β : Fin (m n)) : Integrable (fun ω₂ ↦ ((m n : ℝ)⁻¹ : ℂ) *
          (tr_x n M₁ β *
            ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * M₂ * G n ω₂).trace)) (P n) :=
        ((hqy β).const_mul _).const_mul _
      simp_rw [hrew_y, Finset.mul_sum, ← integral_const_mul]
      rw [← integral_finsetSum _ fun β _ ↦ h_int_y β]
      refine integral_congr_ae (.of_forall fun ω₂ ↦ ?_)
      have hrew_x (β : Fin (m n)) :
          tr_x n M₁ β *
            ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * M₂ * G n ω₂).trace =
          ∫ ω₁, ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * M₁ * G n ω₁).trace *
            ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * M₂ * G n ω₂).trace ∂(P n) := by
        dsimp only [tr_x]; rw [integral_mul_const]
      have h_int_x (β : Fin (m n)) : Integrable (fun ω₁ ↦ ((m n : ℝ)⁻¹ : ℂ) *
          (((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * M₁ * G n ω₁).trace *
            ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * M₂ * G n ω₂).trace)) (P n) :=
        ((hqx β).mul_const _).const_mul _
      simp_rw [hrew_x, ← integral_const_mul]
      rw [← integral_finsetSum _ fun β _ ↦ h_int_x β]
      simp_rw [Matrix.mul_assoc]
    rw [hstep1]
    have hpt (ω₂ ω₁ : Ω n) :
        ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
          ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * (M₁ * G n ω₁)).trace *
            ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * (M₂ * G n ω₂)).trace =
          (((n + 1 : ℝ)⁻¹ : ℂ) * (M₁ * G n ω₁).trace) *
            (((n + 1 : ℝ)⁻¹ : ℂ) * (M₂ * G n ω₂).trace) :=
      clause5_complex (hclause5 n) (M₁ * G n ω₁) (M₂ * G n ω₂)
    simp_rw [hpt, integral_mul_const, integral_const_mul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    simp only [integral_const_mul]
  have h1_simpl (n : ℕ) :
      (∫ ω, (((n + 1 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        G n ω).trace ∂(P n)) = f_n n := by
    simp [f_n, Matrix.trace_smul, smul_eq_mul]
  have h1_tr (n : ℕ) :
      ((n + 1 : ℝ)⁻¹ : ℂ) * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).trace = 1 := by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    push_cast; field_simp [hn1.ne']
  have hK_lhs (u : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ) (n : ℕ) :
      (∫ ω, (((n + 1 : ℝ)⁻¹ : ℂ) • K_u u n * G n ω).trace ∂(P n)) =
      ∫ ω,
        ((secondMomentMatrix (P n) (u n (α_max n))).map Complex.ofReal * G n ω).trace ∂(P n) := by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    dsimp only [K_u]
    rw [smul_smul, show ((n + 1 : ℝ)⁻¹ : ℂ) * ((n + 1 : ℝ) : ℂ) = 1 by
      push_cast; field_simp [hn1.ne'], one_smul]
  have hK_tr (u : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ) (n : ℕ) :
      ((n + 1 : ℝ)⁻¹ : ℂ) * (K_u u n).trace =
      ((secondMomentMatrix (P n) (u n (α_max n))).trace : ℂ) := by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    simp only [K_u, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
    have h1 : ((n + 1 : ℝ)⁻¹ : ℂ) * ((n + 1 : ℝ) : ℂ) = 1 := by push_cast; field_simp [hn1.ne']
    rw [h1, one_mul]
    simp [Matrix.trace, Matrix.diag_apply]
  have hr_ev : ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ c₁ + 1 := by
    filter_upwards [hmp.eventually (Metric.ball_mem_nhds c₁ zero_lt_one)] with n hn
    rw [Real.dist_eq] at hn
    have hp_nn : 0 ≤ p n :=
      (bernoulli_props (hξ_meas n ⟨0, hm_pos n⟩) (hp_bern n ⟨0, hm_pos n⟩)
        (hp_mean n ⟨0, hm_pos n⟩)).2.1
    refine ⟨by dsimp only [r]; positivity, by linarith [(abs_lt.mp hn).2]⟩
  have htr_bdd (K : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {C_K : ℝ} (hCK : 0 ≤ C_K)
      (hK_bdd : ∀ n, ‖K n‖ ≤ C_K)
      (u : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ)
      (hQu : ∀ n α, ‖secondMomentMatrix (P n) (u n α)‖ ≤ C_Q / (n + 1 : ℝ))
      (n : ℕ) (β : Fin (m n)) :
      ‖∫ ω, ((secondMomentMatrix (P n) (u n β)).map Complex.ofReal * K n *
        G n ω).trace ∂(P n)‖ ≤ C_Q * C_K := by
    simp_rw [Matrix.mul_assoc]
    exact norm_integral_trace_map_mul_le hCQ (hQu n β) fun ω ↦
      (norm_mul_le _ _).trans ((mul_le_mul (hK_bdd n) (hG_bdd n ω)
        (norm_nonneg _) hCK).trans_eq (mul_one _))
  have hc5_K (K : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (n : ℕ) :
      ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
        (tr_x n (K n) β * f_ny n β + tr_y n (K n) β * f_nx n β) =
      2 * ((∫ ω, (((n + 1 : ℝ)⁻¹ : ℂ) • K n * G n ω).trace ∂(P n)) * f_n n) := by
    have hfy_eq (β : Fin (m n)) : f_ny n β = tr_y n 1 β := by simp [f_ny, tr_y]
    have hfx_eq (β : Fin (m n)) : f_nx n β = tr_x n 1 β := by simp [f_nx, tr_x]
    simp_rw [Finset.sum_add_distrib, mul_add, hfy_eq, hfx_eq]
    have hcomm :
        ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n), tr_y n (K n) β * tr_x n 1 β =
          ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n), tr_x n 1 β * tr_y n (K n) β := by
      simp_rw [mul_comm]
    rw [hclause5_int n (K n) 1, hcomm, hclause5_int n 1 (K n), h1_simpl]; ring
  refine tendsto_of_high_strip_master_eq hm_pos hc₁ hCQ hmp hr_ev hw16 hw20 hfn_bdd
    (fun n α ↦ ((secondMomentMatrix (P n) (x n α)).trace : ℂ))
    (fun n α ↦ ((secondMomentMatrix (P n) (y n α)).trace : ℂ))
    (by
      refine hQ_trace.congr fun n ↦ ?_
      congr 1; ext α
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
    hf_ev α_max hα_max
    zero_le_one (fun n ↦ f_n n) (fun _ ↦ 1) (fun n β ↦ tr_x n 1 β) (fun n β ↦ tr_y n 1 β)
    (htr_bdd (fun _ ↦ 1) zero_le_one (fun _ ↦ Matrix.l2_opNorm_one_le) x
      fun n α ↦ (hQ_norm n α).1)
    (htr_bdd (fun _ ↦ 1) zero_le_one (fun _ ↦ Matrix.l2_opNorm_one_le) y
      fun n α ↦ (hQ_norm n α).2.1)
    (fun n ↦ by simpa [f_n] using hc5_K (fun _ ↦ 1) n)
    (heq_1.congr fun n ↦ by dsimp only [E_err]; rw [h1_simpl, h1_tr])
    hCQ (fun n ↦ f_nx n (α_max n))
    (fun n ↦ ((secondMomentMatrix (P n) (x n (α_max n))).trace : ℂ))
    (fun n β ↦ tr_x n (K_u x n) β) (fun n β ↦ tr_y n (K_u x n) β)
    (htr_bdd (K_u x) hCQ (hKu_bdd x fun n α ↦ (hQ_norm n α).1) x fun n α ↦ (hQ_norm n α).1)
    (htr_bdd (K_u x) hCQ (hKu_bdd x fun n α ↦ (hQ_norm n α).1) y fun n α ↦ (hQ_norm n α).2.1)
    (fun n ↦ by
      have h := hc5_K (K_u x) n
      rw [hK_lhs x n] at h
      exact h)
    (heq_Kx.congr fun n ↦ by dsimp only [E_err]; rw [hK_lhs x n, hK_tr x n])
    hCQ (fun n ↦ f_ny n (α_max n))
    (fun n ↦ ((secondMomentMatrix (P n) (y n (α_max n))).trace : ℂ))
    (fun n β ↦ tr_x n (K_u y n) β) (fun n β ↦ tr_y n (K_u y n) β)
    (htr_bdd (K_u y) hCQ (hKu_bdd y fun n α ↦ (hQ_norm n α).2.1) x fun n α ↦ (hQ_norm n α).1)
    (htr_bdd (K_u y) hCQ (hKu_bdd y fun n α ↦ (hQ_norm n α).2.1) y fun n α ↦ (hQ_norm n α).2.1)
    (fun n ↦ by
      have h := hc5_K (K_u y) n
      rw [hK_lhs y n] at h
      exact h)
    (heq_Ky.congr fun n ↦ by dsimp only [E_err]; rw [hK_lhs y n, hK_tr y n])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Theorem 4.1 (Weak spectral convergence in probability for symmetric rank-two
ensembles)**: let `A_n = ∑_{α=1}^{m_n} ξ_{n,α} (y_{n,α} x_{n,α}ᵀ + x_{n,α} y_{n,α}ᵀ)` satisfy:
1. `(ξ_{n,α})_α` are independent `{0, 1}`-valued random variables with mean `p_n`;
2. `(m_n / (n + 1)) * p_n → c₁ ≥ 0`;
3. `((x_{n,α}, y_{n,α}))_α` are mutually independent with `‖x_{n,α}‖₂² ≤ C₀`, `‖y_{n,α}‖₂² ≤ C₀`,
   and quadratic-form concentration for `(x, x)`, `(y, y)`, and `(x, y)`;
4. the second-moment and cross-moment matrices satisfy
   `‖Q^{xα}‖, ‖Q^{yα}‖, ‖Q^{xyα}‖ ≤ C_Q / (n + 1)` and
   `sup_α (|Tr Q^{xα} - 1| + |Tr Q^{yα} - 1|) → 0`;
5. `m_n⁻¹ ∑_α Tr(Q^{xα} K₁) Tr(Q^{yα} K₂) = ((n + 1)⁻¹ Tr K₁) ((n + 1)⁻¹ Tr K₂)`;
6. `(n + 1) ‖(m_n⁻¹ ∑_α |Q^{xyα}_{ij}|)_{ij}‖_HS² → 0`.

Then the empirical spectral distributions of `A_n` converge weakly in probability to
`effectiveMediumMeasure (2 * c₁)`, whose Stieltjes transform `f` satisfies
`z f³ + (1 - 2 c₁) f² - z f - 1 = 0` off `ℝ`. -/
theorem tendstoWeaklyInProb_symmetricRankTwoSum
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hξ_meas : ∀ n α, AEMeasurable (ξ n α) (P n))
    (hiξ : ∀ n, iIndepFun (ξ n) (P n))
    (hp_bern : ∀ n α, ∀ᵐ ω ∂(P n), ξ n α ω = 0 ∨ ξ n α ω = 1)
    {p : ℕ → ℝ} (hp_mean : ∀ n α, ∫ ω, ξ n α ω ∂(P n) = p n)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hmp : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * p n) atTop (𝓝 c₁))
    {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hixy : ∀ n, iIndepFun (fun α ω ↦ (x n α ω, y n α ω)) (P n))
    (hξxy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ (x n α ω, y n α ω)) (P n))
    {C₀ : ℝ} (hbdd : ∀ n α, ∀ᵐ ω ∂(P n),
      ‖WithLp.toLp 2 (x n α ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ≤ C₀)
    (hconc_x : HasQuadraticFormConcentration P (fun n ↦ n + 1) m x)
    (hconc_y : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hconc_xy : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (α : Fin (m n))
      (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      ‖D‖ = 1 → variance (fun ω ↦ x n α ω ⬝ᵥ (D *ᵥ y n α ω)) (P n) < ε)
    {C_Q : ℝ} (hQ_norm : ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (x n α)‖ ≤ C_Q / (n + 1 : ℝ) ∧
        ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_Q / (n + 1 : ℝ) ∧
        ‖crossMomentMatrix (P n) (x n α) (y n α)‖ ≤ C_Q / (n + 1 : ℝ))
    (hQ_trace : Tendsto (fun n ↦ Finset.univ.sup' ⟨⟨0, hm_pos n⟩, Finset.mem_univ _⟩
      fun α : Fin (m n) ↦
        |(secondMomentMatrix (P n) (x n α)).trace - 1| +
          |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0))
    (hclause5 : ∀ n (K₁ K₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      ((m n : ℝ)⁻¹) * ∑ α : Fin (m n),
        (secondMomentMatrix (P n) (x n α) * K₁).trace *
          (secondMomentMatrix (P n) (y n α) * K₂).trace =
        (((n + 1 : ℝ)⁻¹) * K₁.trace) * (((n + 1 : ℝ)⁻¹) * K₂.trace))
    (hclause6 : Tendsto (fun (n : ℕ) ↦ (n + 1 : ℝ) *
      (Matrix.of fun i j ↦ ((m n : ℝ)⁻¹) * ∑ α : Fin (m n),
        |crossMomentMatrix (P n) (x n α) (y n α) i j|).matrixFrobNorm ^ 2) atTop (𝓝 0)) :
    TendstoWeaklyInProb P
      (fun n ω ↦ (symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
        (fun α ↦ y n α ω)).spectralMeasure (isHermitian_symmetricRankTwoSum _ _ _))
      ⟨effectiveMediumMeasure (2 * c₁), inferInstance⟩ ∧
    ∀ {z : ℂ}, z.im ≠ 0 →
      let f := resolventTransform (effectiveMediumMeasure (2 * c₁)) z
      z * f ^ 3 + ((1 - 2 * c₁ : ℝ) : ℂ) * f ^ 2 - z * f - 1 = 0 := by
  have hx4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (x n α ω)) 4 (P n) :=
    (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m x).mp hconc_x |>.2.1
  have hy4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n) :=
    (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hconc_y |>.2.1
  have hx_meas : ∀ n α, AEMeasurable (x n α) (P n) := fun n α ↦ aemeasurable_of_memLp_toLp (hx4 n α)
  have hy_meas : ∀ n α, AEMeasurable (y n α) (P n) := fun n α ↦ aemeasurable_of_memLp_toLp (hy4 n α)
  have hC₀ : 0 ≤ C₀ := by
    obtain ⟨ω, hω, _⟩ := (hbdd 0 ⟨0, hm_pos 0⟩).exists; exact (sq_nonneg _).trans hω
  have hconv := tendstoWeaklyInProb_spectralMeasure_of_high_im_and_var
    (fun n ω ↦
      isHermitian_symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω))
    (fun n ↦ aemeasurable_symmetricRankTwoSum_entry (hξ_meas n) (hx_meas n) (hy_meas n))
    ⟨1, zero_lt_one, fun z hz ↦
      tendsto_integral_resolventTransform_symmetricRankTwoSum hm_pos hξ_meas hiξ hp_bern hp_mean
        hc₁ hmp hixy hξxy hbdd hconc_x hconc_y hconc_xy hQ_norm hQ_trace hclause5 hclause6
        (by linarith)⟩
    fun z hz ↦ by
      have heq (n : ℕ) (ω : Ω n) :
          resolventTransform ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
            (fun α ↦ y n α ω)).spectralMeasure
            (isHermitian_symmetricRankTwoSum _ _ _) : Measure ℝ) z =
          ((n + 1 : ℝ)⁻¹ : ℂ) * ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
            (fun α ↦ y n α ω)).map Complex.ofReal - z • 1)⁻¹.trace := by
        rw [resolventTransform_spectralMeasure_real _ hz.ne']
        simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; push_cast; rfl
      simp_rw [heq]
      exact tendsto_integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_zero hξ_meas hiξ hp_bern
        hp_mean hc₁ hmp hx_meas hy_meas hixy hξxy hC₀ hbdd hz.ne'
  refine ⟨hconv.2.2.2, fun {z} hz ↦ ?_⟩
  simpa using resolventTransform_effectiveMediumMeasure_cubic_eq_zero
    (by positivity : 0 ≤ 2 * c₁) hz

end SymmetricRankTwoLimit

end Papers.arxiv_2103_03204
