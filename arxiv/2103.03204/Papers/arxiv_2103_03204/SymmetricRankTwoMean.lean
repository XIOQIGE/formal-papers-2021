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

public import Papers.arxiv_2103_03204.SymmetricRankTwoLimit

import Mathlib.Probability.Independence.Integration

/-!
# Leave-One-Out Bilinear Quotient Asymptotics for Symmetric Rank-Two Ensembles

This module establishes the leave-one-out Woodbury denominator concentration and averaged bilinear
quotient asymptotics (`\eqref{rnad}`, `\eqref{zfnxa}`) for symmetric rank-two random matrices
`A_n = ∑_{α=1}^{m_n} ξ_{n,α} (y_{n,α} x_{n,α}ᵀ + x_{n,α} y_{n,α}ᵀ)`
on a high imaginary-part strip `Im z ≥ max {1, 6 C₀ + 1, 2 C_Q + 1}`.

## Main declarations

* `Papers.«arxiv-2103.03204».nonneg_bounds_of_bdd_and_Q`: non-negativity of the Euclidean norm
  bound `C₀` and second-moment operator-norm bound `C_Q` when `0 < m n`.
* `Papers.«arxiv-2103.03204».tendsto_avg_weighted_bilinear_quotient`: leave-one-out Woodbury
  decoupling of `𝔼[ξ_{n,β} v_{n,β}ᵀ K_n G_n u_{n,β}]` and asymptotic factorization of the
  averaged leave-one-out resolvent quotient against
  `-Tr(Q^{vβ} K_n G_n) Tr(Q^{uβ} G_n) / (1 - Tr(Q^{xβ} G_n) Tr(Q^{yβ} G_n))`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): `\eqref{rnad}`, `\eqref{zfnxa}`,
  and intermediate estimates toward Theorem `\ref{t:Ag}`.

## Formalization notes

* Clause (iii) in Theorem `\ref{t:Ag}` (`main.tex` lines 770–775) requires mutual independence
  of the combined pairs `((x_{n,α}, y_{n,α}))_α` rather than separate mutual independence; see
  `Papers.«arxiv-2103.03204».exists_pair_swap_symmetricRankTwo_counterexample` in
  `Papers/arxiv-2103.03204/ErrataWitnesses.lean`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

/-! ### Leave-one-out Woodbury denominator and bilinear quotient asymptotics -/

section BilinearQuotientAsymptotics

/-- Non-negativity of the Euclidean norm bound `C₀` and second-moment operator-norm bound `C_Q`
under non-empty index sets `0 < m n`. -/
theorem nonneg_bounds_of_bdd_and_Q
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    {C₀ : ℝ} (hbdd : ∀ n α, ∀ᵐ ω ∂(P n),
      ‖WithLp.toLp 2 (x n α ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ≤ C₀)
    {C_Q : ℝ} (hQ_norm : ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (x n α)‖ ≤ C_Q / (n + 1 : ℝ) ∧
        ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_Q / (n + 1 : ℝ) ∧
        ‖crossMomentMatrix (P n) (x n α) (y n α)‖ ≤ C_Q / (n + 1 : ℝ)) :
    0 ≤ C₀ ∧ 0 ≤ C_Q := by
  have hC₀ : 0 ≤ C₀ := by
    obtain ⟨ω, hω, _⟩ := (hbdd 0 ⟨0, hm_pos 0⟩).exists; exact (sq_nonneg _).trans hω
  have hCQ : 0 ≤ C_Q := by
    have h0 := (hQ_norm 0 ⟨0, hm_pos 0⟩).1
    simp only [Nat.cast_zero, zero_add, div_one] at h0; exact (norm_nonneg _).trans h0
  exact ⟨hC₀, hCQ⟩

private lemma rankTwo_prep_bounds_and_meas
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hξ2 : ∀ n α, MemLp (ξ n α) 2 (P n))
    {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hx4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (x n α ω)) 4 (P n))
    (hy4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n))
    {C₀ : ℝ} (hbdd : ∀ n α, ∀ᵐ ω ∂(P n),
      ‖WithLp.toLp 2 (x n α ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ≤ C₀)
    {C_Q : ℝ} (hQ_norm : ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (x n α)‖ ≤ C_Q / (n + 1 : ℝ) ∧
        ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_Q / (n + 1 : ℝ) ∧
        ‖crossMomentMatrix (P n) (x n α) (y n α)‖ ≤ C_Q / (n + 1 : ℝ)) :
    0 ≤ C₀ ∧ 0 ≤ C_Q ∧ (∀ n α, AEMeasurable (x n α) (P n)) ∧
      (∀ n α, AEMeasurable (y n α) (P n)) ∧ (∀ n α, AEMeasurable (ξ n α) (P n)) := by
  obtain ⟨hC₀, hCQ⟩ := nonneg_bounds_of_bdd_and_Q hm_pos hbdd hQ_norm
  exact ⟨hC₀, hCQ, fun n α ↦ aemeasurable_of_memLp_toLp (hx4 n α),
    fun n α ↦ aemeasurable_of_memLp_toLp (hy4 n α), fun n α ↦ (hξ2 n α).aemeasurable⟩

private lemma norm_avg_integral_div_sub_div_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (N A : Fin m → Ω → ℂ) (a : Fin m → ℂ)
    (ha_ge : ∀ β, 1 / 2 ≤ ‖a β‖)
    (hA_ge : ∀ β, ∀ᵐ ω ∂P, 1 / 2 ≤ ‖A β ω‖)
    (hN_bdd : ∀ β, ∀ᵐ ω ∂P, ‖N β ω‖ ≤ B)
    (hN_int : ∀ β, Integrable (N β) P)
    (hquot_int : ∀ β, Integrable (fun ω ↦ N β ω / A β ω) P)
    (hi_diff : ∀ β, Integrable (fun ω ↦ ‖A β ω - a β‖) P)
    (hdiff_avg : ((m : ℝ)⁻¹) * ∑ β : Fin m, ∫ ω, ‖A β ω - a β‖ ∂P < ε / (12 * B)) :
    ‖((m : ℝ)⁻¹ : ℂ) * ∑ β : Fin m,
      ((∫ ω, N β ω / A β ω ∂P) - (∫ ω, N β ω ∂P) / a β)‖ < ε / 3 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
  calc
    (m : ℝ)⁻¹ * ‖∑ β : Fin m, ((∫ ω, N β ω / A β ω ∂P) - (∫ ω, N β ω ∂P) / a β)‖
        ≤ (m : ℝ)⁻¹ * ∑ β : Fin m, ‖(∫ ω, N β ω / A β ω ∂P) - (∫ ω, N β ω ∂P) / a β‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (m : ℝ)⁻¹ * ∑ β : Fin m, (4 * B * ∫ ω, ‖A β ω - a β‖ ∂P) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ?_) (by positivity)
      have ha_ne : a β ≠ 0 := norm_pos_iff.mp (by linarith [ha_ge β])
      rw [← integral_div, ← integral_sub (hquot_int β) ((hN_int β).div_const (a β))]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_ae ((hquot_int β).sub ((hN_int β).div_const (a β))).norm
        ((hi_diff β).const_mul (4 * B)) ?_).trans_eq (integral_const_mul _ _)
      filter_upwards [hN_bdd β, hA_ge β] with ω hNω hAω
      have hA_ne : A β ω ≠ 0 := norm_pos_iff.mp (by linarith)
      have hdiff_id : N β ω / A β ω - N β ω / a β =
          N β ω * (a β - A β ω) / (A β ω * a β) := by
        field_simp [hA_ne, ha_ne]
      dsimp only [Pi.sub_apply]
      rw [hdiff_id, norm_div, norm_mul, norm_mul, norm_sub_rev]
      have hden_prod : 1 / 4 ≤ ‖A β ω‖ * ‖a β‖ := by nlinarith [ha_ge β]
      rw [div_le_iff₀ (by linarith)]
      have hnum := mul_le_mul_of_nonneg_right hNω (norm_nonneg (A β ω - a β))
      have hden4 : B * ‖A β ω - a β‖ ≤
          4 * B * ‖A β ω - a β‖ * (‖A β ω‖ * ‖a β‖) := by
        have h1 := mul_le_mul_of_nonneg_left hden_prod
          (mul_nonneg (by positivity : 0 ≤ 4 * B) (norm_nonneg (A β ω - a β)))
        linarith only [h1]
      linarith only [hnum, hden4]
    _ < ε / 3 := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((m : ℝ)⁻¹) (4 * B), mul_assoc]
      calc
        4 * B * (((m : ℝ)⁻¹) * ∑ β : Fin m, ∫ ω, ‖A β ω - a β‖ ∂P)
            < 4 * B * (ε / (12 * B)) := by gcongr
        _ = ε / 3 := by field_simp [hB.ne']; ring

section AvgBilinear

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
  {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hiξ : ∀ n, iIndepFun (ξ n) (P n))
  (hξ2 : ∀ n α, MemLp (ξ n α) 2 (P n))
  (hp_bern : ∀ n α, ∀ᵐ ω ∂(P n), ξ n α ω = 0 ∨ ξ n α ω = 1)
  {p : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
  (hmp : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * p n) atTop (𝓝 c₁))
  {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
  (hx4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (x n α ω)) 4 (P n))
  (hy4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n))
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
  (hclause6 : Tendsto (fun (n : ℕ) ↦ (n + 1 : ℝ) *
    (Matrix.of fun i j ↦ ((m n : ℝ)⁻¹) * ∑ α : Fin (m n),
      |crossMomentMatrix (P n) (x n α) (y n α) i j|).matrixFrobNorm ^ 2) atTop (𝓝 0))

include hm_pos hiξ hξ2 hp_bern hc₁ hmp hx4 hy4 hixy hξxy hbdd hconc_x hconc_y hconc_xy
  hQ_norm hclause6

private lemma tendsto_avg_rankTwoDenom_sub_norm (hp_sq : ∀ n α, ∫ ω, ξ n α ω ^ 2 ∂(P n) = p n)
    {z : ℂ} (hz : 1 ≤ z.im) :
    Tendsto (fun n ↦ ((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
      ∫ ω, ‖rankTwoDenom
        (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map
          Complex.ofReal - z • 1)⁻¹) 1 (x n β ω) (y n β ω) -
        (1 - (∫ ω', ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal *
            ((symmetricRankTwoSum (fun α ↦ ξ n α ω') (fun α ↦ x n α ω') (fun α ↦ y n α ω')).map
              Complex.ofReal - z • 1)⁻¹).trace ∂(P n)) *
          (∫ ω', ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal *
            ((symmetricRankTwoSum (fun α ↦ ξ n α ω') (fun α ↦ x n α ω') (fun α ↦ y n α ω')).map
              Complex.ofReal - z • 1)⁻¹).trace ∂(P n)))‖ ∂(P n))
      atTop (𝓝 0) := by
  obtain ⟨hC₀, hCQ, hx_meas, hy_meas, hξ_meas⟩ :=
    rankTwo_prep_bounds_and_meas hm_pos hξ2 hx4 hy4 hbdd hQ_norm
  have hsup_xx := tendsto_sup_integral_norm_quad_sub_trace_sq hm_pos hiξ hξ2 hp_bern hp_sq hc₁ hmp
    hx4 hy4 hixy hξxy hbdd hx4 hx4 (fun _ _ ↦ ⟨fun p ↦ (p.1, p.1), by fun_prop, fun _ ↦ rfl⟩)
    ((hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m x).mp hconc_x).2.2
    (fun n β ↦ by rw [← secondMomentMatrix_eq_crossMomentMatrix]; exact (hQ_norm n β).1) hz
  have hsup_yy := tendsto_sup_integral_norm_quad_sub_trace_sq hm_pos hiξ hξ2 hp_bern hp_sq hc₁ hmp
    hx4 hy4 hixy hξxy hbdd hy4 hy4 (fun _ _ ↦ ⟨fun p ↦ (p.2, p.2), by fun_prop, fun _ ↦ rfl⟩)
    ((hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hconc_y).2.2
    (fun n β ↦ by rw [← secondMomentMatrix_eq_crossMomentMatrix]; exact (hQ_norm n β).2.1) hz
  have hsup_xy := tendsto_sup_integral_norm_quad_sub_trace_sq hm_pos hiξ hξ2 hp_bern hp_sq hc₁ hmp
    hx4 hy4 hixy hξxy hbdd hx4 hy4 (fun _ _ ↦ ⟨fun p ↦ p, measurable_id, fun _ ↦ rfl⟩)
    hconc_xy (fun n β ↦ by
      rw [← transpose_crossMomentMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.l2_opNorm_conjTranspose]
      exact (hQ_norm n β).2.2) hz
  have havg_xy := tendsto_avg_norm_trace_crossMoment_mul_inv_zero hξ_meas hx_meas hy_meas
    hclause6 hz
  let M_scale : ℝ := 2 + C₀ + C_Q + 1
  have hM_pos : 0 < M_scale := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (6 * M_scale)
  have hδ : 0 < δ := by positivity
  let r_err : ℝ := ε / (12 * M_scale)
  let η : ℝ := 2 * δ * r_err
  have hη : 0 < η := by positivity
  filter_upwards [hsup_xx.eventually (Metric.ball_mem_nhds 0 hη),
    hsup_yy.eventually (Metric.ball_mem_nhds 0 hη),
    hsup_xy.eventually (Metric.ball_mem_nhds 0 hη),
    havg_xy.eventually (Metric.ball_mem_nhds 0
      (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hM_pos)))]
    with n hxx_n hyy_n hxy_n havg_n
  have hxx_lt := (abs_lt.mp (by simpa [Real.dist_eq] using hxx_n)).2
  have hyy_lt := (abs_lt.mp (by simpa [Real.dist_eq] using hyy_n)).2
  have hxy_lt := (abs_lt.mp (by simpa [Real.dist_eq] using hxy_n)).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at havg_n ⊢
  let G : Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun ω ↦
    ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
      Complex.ofReal - z • 1)⁻¹
  let G_er : Fin (m n) → Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun β ω ↦
    ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map
      Complex.ofReal - z • 1)⁻¹
  have hG_bdd : ∀ ω, ‖G ω‖ ≤ 1 := fun ω ↦ resolvent_bdd_one _ _ _ hz
  have hGer_bdd : ∀ β ω, ‖G_er β ω‖ ≤ 1 := fun β ω ↦ resolventErase_bdd_one _ _ _ β hz
  have hβ_bound (β : Fin (m n)) :
      ∫ ω, ‖rankTwoDenom (G_er β ω) 1 (x n β ω) (y n β ω) -
        (1 - (∫ ω', ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * G ω').trace ∂(P n)) *
          (∫ ω', ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal *
            G ω').trace ∂(P n)))‖
        ∂(P n) ≤
        ε / 2 +
          M_scale * ∫ ω', ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal *
            G ω').trace‖ ∂(P n) := by
    let q_xy : Ω n → ℂ := fun ω ↦ vecOfReal (x n β ω) ⬝ᵥ (G_er β ω *ᵥ vecOfReal (y n β ω))
    let q_xx : Ω n → ℂ := fun ω ↦ vecOfReal (x n β ω) ⬝ᵥ (G_er β ω *ᵥ vecOfReal (x n β ω))
    let q_yy : Ω n → ℂ := fun ω ↦ vecOfReal (y n β ω) ⬝ᵥ (G_er β ω *ᵥ vecOfReal (y n β ω))
    let m_xy : ℂ := ∫ ω', ((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal *
      G ω').trace ∂(P n)
    let f_x : ℂ := ∫ ω', ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal *
      G ω').trace ∂(P n)
    let f_y : ℂ := ∫ ω', ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal *
      G ω').trace ∂(P n)
    have hfy_bdd : ‖f_y‖ ≤ C_Q :=
      (norm_integral_trace_map_mul_le hCQ (hQ_norm n β).2.1 hG_bdd).trans_eq (mul_one _)
    have hGer_β_meas : AEMeasurable (G_er β) (P n) := by
      simpa [G_er] using aemeasurable_mul_inv_symmetricRankTwoSumErase
        (hξ_meas n) (hx_meas n) (hy_meas n) 1 z β
    have hlp_xx := memLp_dotProduct_mulVec_sub hGer_β_meas (hGer_bdd β) (hx4 n β) (hx4 n β) f_x
    have hlp_yy := memLp_dotProduct_mulVec_sub hGer_β_meas (hGer_bdd β) (hy4 n β) (hy4 n β) f_y
    have hlp_xy := memLp_dotProduct_mulVec_sub hGer_β_meas (hGer_bdd β) (hx4 n β) (hy4 n β) m_xy
    have hsup_le (F : Fin (m n) → ℝ)
        (hF : Finset.univ.sup' ⟨⟨0, hm_pos n⟩, Finset.mem_univ _⟩ F < η) :
        F β ≤ η := (Finset.le_sup' F (Finset.mem_univ β)).trans hF.le
    have hf_x_eq : f_x = ∫ ω', ((crossMomentMatrix (P n) (x n β) (x n β)).map Complex.ofReal *
        G ω').trace ∂(P n) := by
      dsimp only [f_x]; simp_rw [secondMomentMatrix_eq_crossMomentMatrix]
    have hf_y_eq : f_y = ∫ ω', ((crossMomentMatrix (P n) (y n β) (y n β)).map Complex.ofReal *
        G ω').trace ∂(P n) := by
      dsimp only [f_y]; simp_rw [secondMomentMatrix_eq_crossMomentMatrix]
    have hl1_xx : ∫ ω, ‖q_xx ω - f_x‖ ∂(P n) ≤ ε / (6 * M_scale) :=
      (integral_norm_le_of_memLp_two hlp_xx hδ (r := r_err)
        (by rw [hf_x_eq]; exact hsup_le _ hxx_lt)
        (le_of_eq (by dsimp only [δ, r_err]; ring))).trans_eq
        (by dsimp only [r_err]; ring)
    have hl1_yy : ∫ ω, ‖q_yy ω - f_y‖ ∂(P n) ≤ ε / (6 * M_scale) :=
      (integral_norm_le_of_memLp_two hlp_yy hδ (r := r_err)
        (by rw [hf_y_eq]; exact hsup_le _ hyy_lt)
        (le_of_eq (by dsimp only [δ, r_err]; ring))).trans_eq
        (by dsimp only [r_err]; ring)
    have hl1_xy : ∫ ω, ‖q_xy ω - m_xy‖ ∂(P n) ≤ ε / (6 * M_scale) := by
      have hm_eq : m_xy = ∫ ω', ((crossMomentMatrix (P n) (y n β) (x n β)).map Complex.ofReal *
          G ω').trace ∂(P n) := by
        refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
        dsimp only
        have hGT : (G ω')ᵀ = G ω' := IsHermitian.transpose_inv_map_ofReal_sub_smul_one
          (isHermitian_symmetricRankTwoSum _ _ _) z
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, hGT, ← Matrix.transpose_map,
          transpose_crossMomentMatrix, Matrix.trace_mul_comm]
      exact (integral_norm_le_of_memLp_two hlp_xy hδ (r := r_err)
        (by simpa only [hm_eq] using hsup_le _ hxy_lt)
        (le_of_eq (by dsimp only [δ, r_err]; ring))).trans_eq
        (by dsimp only [r_err]; ring)
    have hpt_denom : ∀ᵐ ω ∂(P n),
        ‖rankTwoDenom (G_er β ω) 1 (x n β ω) (y n β ω) - (1 - f_x * f_y)‖ ≤
          M_scale * (‖q_xy ω - m_xy‖ + ‖m_xy‖ + ‖q_yy ω - f_y‖ + ‖q_xx ω - f_x‖) := by
      filter_upwards [hbdd n β] with ω ⟨hxω, hyω⟩
      have hqxy_bdd := norm_dotProduct_mulVec_vecOfReal_le_of_sq zero_le_one (hGer_bdd β ω) hxω hyω
      have hqxx_bdd := norm_dotProduct_mulVec_vecOfReal_le_of_sq zero_le_one (hGer_bdd β ω) hxω hxω
      rw [show rankTwoDenom (G_er β ω) 1 (x n β ω) (y n β ω) - (1 - f_x * f_y) =
          (2 + q_xy ω) * (q_xy ω - m_xy) + (2 + q_xy ω) * m_xy -
            (q_yy ω - f_y) * q_xx ω - f_y * (q_xx ω - f_x) by
        rw [rankTwoDenom_def]; dsimp only [q_xy, q_xx, q_yy]; push_cast; ring]
      have h2q : ‖(2 : ℂ) + q_xy ω‖ ≤ M_scale :=
        (norm_add_le _ _).trans (by dsimp only [M_scale]; norm_num; linarith)
      have hqxx_M : ‖q_xx ω‖ ≤ M_scale := hqxx_bdd.trans (by dsimp only [M_scale]; linarith)
      have hfy_M : ‖f_y‖ ≤ M_scale := hfy_bdd.trans (by dsimp only [M_scale]; linarith)
      have t1 := norm_sub_le ((2 + q_xy ω) * (q_xy ω - m_xy) + (2 + q_xy ω) * m_xy -
        (q_yy ω - f_y) * q_xx ω) (f_y * (q_xx ω - f_x))
      have t2 := norm_sub_le ((2 + q_xy ω) * (q_xy ω - m_xy) + (2 + q_xy ω) * m_xy)
        ((q_yy ω - f_y) * q_xx ω)
      have t3 := norm_add_le ((2 + q_xy ω) * (q_xy ω - m_xy)) ((2 + q_xy ω) * m_xy)
      simp only [norm_mul] at t1 t2 t3
      have hm1 : ‖2 + q_xy ω‖ * ‖q_xy ω - m_xy‖ ≤ M_scale * ‖q_xy ω - m_xy‖ := by gcongr
      have hm2 : ‖2 + q_xy ω‖ * ‖m_xy‖ ≤ M_scale * ‖m_xy‖ := by gcongr
      have hm3 : ‖q_yy ω - f_y‖ * ‖q_xx ω‖ ≤ ‖q_yy ω - f_y‖ * M_scale := by gcongr
      have hm4 : ‖f_y‖ * ‖q_xx ω - f_x‖ ≤ M_scale * ‖q_xx ω - f_x‖ := by gcongr
      linarith
    have hi1 : Integrable (fun ω ↦ ‖q_xy ω - m_xy‖) (P n) := hlp_xy.norm.integrable one_le_two
    have hi3 : Integrable (fun ω ↦ ‖q_yy ω - f_y‖) (P n) := hlp_yy.norm.integrable one_le_two
    have hi4 : Integrable (fun ω ↦ ‖q_xx ω - f_x‖) (P n) := hlp_xx.norm.integrable one_le_two
    have hdom : Integrable (fun ω ↦
        M_scale * (‖q_xy ω - m_xy‖ + ‖m_xy‖ + ‖q_yy ω - f_y‖ + ‖q_xx ω - f_x‖)) (P n) :=
      (((hi1.add (integrable_const ‖m_xy‖)).add hi3).add hi4).const_mul M_scale
    have hi_lhs : Integrable (fun ω ↦ ‖rankTwoDenom (G_er β ω) 1 (x n β ω) (y n β ω) -
        (1 - f_x * f_y)‖) (P n) :=
      hdom.mono' ((aemeasurable_rankTwoDenom hGer_β_meas (hx_meas n β) (hy_meas n β)).sub
        aemeasurable_const).norm.aestronglyMeasurable
        (hpt_denom.mono fun ω hω ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hω)
    have hint_mono := integral_mono_ae hi_lhs hdom hpt_denom
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ ‖q_xy ω - m_xy‖ + ‖m_xy‖ + ‖q_yy ω - f_y‖)
        (g := fun ω ↦ ‖q_xx ω - f_x‖) ((hi1.add (integrable_const _)).add hi3) hi4,
      integral_add (f := fun ω ↦ ‖q_xy ω - m_xy‖ + ‖m_xy‖)
        (g := fun ω ↦ ‖q_yy ω - f_y‖) (hi1.add (integrable_const _)) hi3,
      integral_add (f := fun ω ↦ ‖q_xy ω - m_xy‖)
        (g := fun _ ↦ ‖m_xy‖) hi1 (integrable_const _),
      integral_const, probReal_univ, one_smul] at hint_mono
    have hsum_le : ∫ ω, ‖q_xy ω - m_xy‖ ∂(P n) + ‖m_xy‖ + ∫ ω, ‖q_yy ω - f_y‖ ∂(P n) +
        ∫ ω, ‖q_xx ω - f_x‖ ∂(P n) ≤ ε / (2 * M_scale) +
          ∫ ω', ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal *
            G ω').trace‖ ∂(P n) := by
      have hmxy_le : ‖m_xy‖ ≤
          ∫ ω', ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal *
            G ω').trace‖ ∂(P n) := norm_integral_le_integral_norm _
      have h3 : ε / (6 * M_scale) + ε / (6 * M_scale) + ε / (6 * M_scale) =
          ε / (2 * M_scale) := by ring
      linarith
    exact hint_mono.trans ((mul_le_mul_of_nonneg_left hsum_le hM_pos.le).trans_eq (by
      field_simp [hM_pos.ne']))
  calc
    ((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
        ∫ ω, ‖rankTwoDenom (G_er β ω) 1 (x n β ω) (y n β ω) -
          (1 - (∫ ω', ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal *
              G ω').trace ∂(P n)) *
            (∫ ω', ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal *
              G ω').trace ∂(P n)))‖
          ∂(P n)
        ≤ ((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
            (ε / 2 +
              M_scale * ∫ ω', ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal *
                G ω').trace‖ ∂(P n)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ hβ_bound β) (by positivity)
    _ = ε / 2 + M_scale * (((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
          ∫ ω', ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal *
            G ω').trace‖ ∂(P n)) := by
      have hm_ne : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos n).ne'
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, mul_add]
      congr 1; · field_simp [hm_ne]
      · ring
    _ < ε / 2 + M_scale * (ε / (2 * M_scale)) := by gcongr
    _ = ε := by field_simp [hM_pos.ne']; ring

/-- Leave-one-out Woodbury decoupling and bilinear quotient asymptotics (`\eqref{rnad}`,
`\eqref{zfnxa}`): expresses `𝔼[ξ_{n,β} v_{n,β}ᵀ K_n G_n u_{n,β}]` via the leave-one-out
resolvent quotient `p_n 𝔼[N_{n,β} / A_{n,β}]` and proves that the averaged difference between
`𝔼[N_{n,β} / A_{n,β}]` and
`-Tr(Q^{vβ} K_n G_n) Tr(Q^{uβ} G_n) / (1 - Tr(Q^{xβ} G_n) Tr(Q^{yβ} G_n))` vanishes as `n → ∞`
for `Im z` sufficiently large. -/
theorem tendsto_avg_weighted_bilinear_quotient
    (hp_mean : ∀ n α, ∫ ω, ξ n α ω ∂(P n) = p n)
    {C_K : ℝ} (hCK : 0 ≤ C_K) (K : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hK_bdd : ∀ n, ‖K n‖ ≤ C_K)
    (u v : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ)
    (huv_cases : ∀ n β, (u n β = x n β ∧ v n β = y n β) ∨ (u n β = y n β ∧ v n β = x n β))
    {z : ℂ} (hz : max 1 (max (6 * C₀ + 1) (2 * C_Q + 1)) ≤ z.im) :
    (∀ n β,
      ∫ ω, (ξ n β ω : ℂ) *
        (vecOfReal (v n β ω) ⬝ᵥ
          ((K n * ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
            (fun α ↦ y n α ω)).map Complex.ofReal - z • 1)⁻¹) *ᵥ
            vecOfReal (u n β ω))) ∂(P n) =
        (p n : ℂ) * ∫ ω,
          woodburyRankTwoNum (K n)
            ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
              (fun α ↦ y n α ω) β).map Complex.ofReal - z • 1)⁻¹ (u n β ω) (v n β ω) /
          rankTwoDenom (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
            (fun α ↦ y n α ω) β).map Complex.ofReal - z • 1)⁻¹) 1 (x n β ω) (y n β ω)
          ∂(P n)) ∧
    Tendsto (fun n ↦
      ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
        (∫ ω,
          woodburyRankTwoNum (K n)
            ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
              (fun α ↦ y n α ω) β).map Complex.ofReal - z • 1)⁻¹ (u n β ω) (v n β ω) /
          rankTwoDenom (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
            (fun α ↦ y n α ω) β).map Complex.ofReal - z • 1)⁻¹) 1 (x n β ω) (y n β ω)
          ∂(P n) +
        ((∫ ω, ((secondMomentMatrix (P n) (v n β)).map Complex.ofReal * K n *
            ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
              (fun α ↦ y n α ω)).map Complex.ofReal - z • 1)⁻¹).trace ∂(P n)) *
          (∫ ω, ((secondMomentMatrix (P n) (u n β)).map Complex.ofReal *
            ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
              (fun α ↦ y n α ω)).map Complex.ofReal - z • 1)⁻¹).trace ∂(P n))) /
        (1 - (∫ ω, ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal *
              ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
                (fun α ↦ y n α ω)).map Complex.ofReal - z • 1)⁻¹).trace ∂(P n)) *
            (∫ ω, ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal *
              ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
                (fun α ↦ y n α ω)).map Complex.ofReal - z • 1)⁻¹).trace ∂(P n)))))
      atTop (𝓝 0) := by
  have hz1 : 1 ≤ z.im := (le_max_left _ _).trans hz
  have hz6 : 6 * C₀ + 1 ≤ z.im := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
  have hz2Q : 2 * C_Q + 1 ≤ z.im := (le_max_right _ _).trans ((le_max_right _ _).trans hz)
  have hz_ne : z.im ≠ 0 := by linarith
  obtain ⟨hC₀, hCQ, hx_meas, hy_meas, hξ_meas⟩ :=
    rankTwo_prep_bounds_and_meas hm_pos hξ2 hx4 hy4 hbdd hQ_norm
  have hp_sq : ∀ n α, ∫ ω, ξ n α ω ^ 2 ∂(P n) = p n := fun n α ↦
    (bernoulli_props (hξ_meas n α) (hp_bern n α) (hp_mean n α)).2.2.2
  have hu4 : ∀ n β, MemLp (fun ω ↦ WithLp.toLp 2 (u n β ω)) 4 (P n) := fun n β ↦ by
    rcases huv_cases n β with ⟨hu, _⟩ | ⟨hu, _⟩ <;> simp [hu, hx4, hy4]
  have hv4 : ∀ n β, MemLp (fun ω ↦ WithLp.toLp 2 (v n β ω)) 4 (P n) := fun n β ↦ by
    rcases huv_cases n β with ⟨_, hv⟩ | ⟨_, hv⟩ <;> simp [hv, hx4, hy4]
  have huv_sq (n : ℕ) (β : Fin (m n)) (ω : Ω n) (hxω : ‖WithLp.toLp 2 (x n β ω)‖ ^ 2 ≤ C₀)
      (hyω : ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 ≤ C₀) :
      ‖WithLp.toLp 2 (u n β ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (v n β ω)‖ ^ 2 ≤ C₀ :=
    huv_toLp_norm_sq_le hxω hyω ((huv_cases n β).imp
      (fun h ↦ ⟨congrFun h.1 ω, congrFun h.2 ω⟩)
      (fun h ↦ ⟨congrFun h.1 ω, congrFun h.2 ω⟩))
  have huv_pair : ∀ n β, ∃ φ : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) →
      ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)), Measurable φ ∧
        ∀ ω, (u n β ω, v n β ω) = φ (x n β ω, y n β ω) := fun n β ↦ by
    rcases huv_cases n β with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨fun p ↦ p, measurable_id, fun ω ↦ by simp [hu, hv]⟩
    · exact ⟨fun p ↦ (p.2, p.1), measurable_swap, fun ω ↦ by simp [hu, hv]⟩
  have hconc_uv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (α : Fin (m n))
      (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      ‖D‖ = 1 → variance (fun ω ↦ u n α ω ⬝ᵥ (D *ᵥ v n α ω)) (P n) < ε := by
    intro ε hε
    filter_upwards [hconc_xy ε hε] with n hn α D hD
    rcases huv_cases n α with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp only [hu, hv]; exact hn α D hD
    · have hDT : ‖Dᵀ‖ = 1 := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.l2_opNorm_conjTranspose D).trans hD
      rw [show (fun ω ↦ u n α ω ⬝ᵥ (D *ᵥ v n α ω)) = fun ω ↦ x n α ω ⬝ᵥ (Dᵀ *ᵥ y n α ω) from
        funext fun ω ↦ by
          simp only [hu, hv, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]]
      exact hn α Dᵀ hDT
  have hQ_uv : ∀ n (β : Fin (m n)),
      ‖crossMomentMatrix (P n) (v n β) (u n β)‖ ≤ C_Q / (n + 1 : ℝ) := fun n β ↦ by
    rcases huv_cases n β with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv, ← transpose_crossMomentMatrix,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact (hQ_norm n β).2.2
    · rw [hu, hv]; exact (hQ_norm n β).2.2
  have hQ_uu : ∀ n (β : Fin (m n)),
      ‖crossMomentMatrix (P n) (u n β) (u n β)‖ ≤ C_Q / (n + 1 : ℝ) := fun n β ↦ by
    rcases huv_cases n β with ⟨hu, _⟩ | ⟨hu, _⟩ <;>
      simp [hu, ← secondMomentMatrix_eq_crossMomentMatrix, (hQ_norm n β).1, (hQ_norm n β).2.1]
  have hconc_uu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (α : Fin (m n))
      (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      ‖D‖ = 1 → variance (fun ω ↦ u n α ω ⬝ᵥ (D *ᵥ u n α ω)) (P n) < ε := by
    intro ε hε
    filter_upwards [((hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m x).mp hconc_x).2.2 ε hε,
      ((hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hconc_y).2.2 ε hε]
      with n hnx hny α D hD
    rcases huv_cases n α with ⟨hu, _⟩ | ⟨hu, _⟩
    · simp only [hu]; exact hnx α D hD
    · simp only [hu]; exact hny α D hD
  let B_num : ℝ := C_K * C₀ * (1 + C₀) + C_K * C₀ ^ 2 + 1
  have hB_pos : 0 < B_num := by positivity
  let G : ∀ n, Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun n ω ↦
    ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
      Complex.ofReal - z • 1)⁻¹
  let G_er : ∀ n, Fin (m n) → Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun n β ω ↦
    ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map
      Complex.ofReal - z • 1)⁻¹
  let A_den : ∀ n, Fin (m n) → Ω n → ℂ := fun n β ω ↦
    rankTwoDenom (G_er n β ω) 1 (x n β ω) (y n β ω)
  let N_num : ∀ n, Fin (m n) → Ω n → ℂ := fun n β ω ↦
    woodburyRankTwoNum (K n) (G_er n β ω) (u n β ω) (v n β ω)
  have hprep (n : ℕ) (β : Fin (m n)) :
      (∀ ω, ‖G n ω‖ ≤ 1) ∧ (∀ ω, ‖G_er n β ω‖ ≤ 1) ∧
      AEMeasurable (G_er n β) (P n) ∧ (∀ᵐ ω ∂(P n), 1 / 2 ≤ ‖A_den n β ω‖) ∧
      (∀ᵐ ω ∂(P n), ‖N_num n β ω‖ ≤ B_num) ∧
      Integrable (N_num n β) (P n) ∧ Integrable (fun ω ↦ N_num n β ω / A_den n β ω) (P n) ∧
      (∫ ω, (ξ n β ω : ℂ) *
        (vecOfReal (v n β ω) ⬝ᵥ ((K n * G n ω) *ᵥ vecOfReal (u n β ω))) ∂(P n) =
        (p n : ℂ) * ∫ ω, N_num n β ω / A_den n β ω ∂(P n)) := by
    have hG_bdd : ∀ ω, ‖G n ω‖ ≤ 1 := fun ω ↦ resolvent_bdd_one _ _ _ hz1
    have hGer_bdd : ∀ ω, ‖G_er n β ω‖ ≤ 1 := fun ω ↦ resolventErase_bdd_one _ _ _ β hz1
    have hGer_meas : AEMeasurable (G_er n β) (P n) := by
      simpa [G_er] using aemeasurable_mul_inv_symmetricRankTwoSumErase
        (hξ_meas n) (hx_meas n) (hy_meas n) 1 z β
    have hKM_meas := aemeasurable_matrix_mul_const (K n) hGer_meas
    have hA_ge : ∀ᵐ ω ∂(P n), 1 / 2 ≤ ‖A_den n β ω‖ := by
      filter_upwards [hbdd n β] with ω ⟨hxω, hyω⟩
      exact IsHermitian.norm_rankTwoDenom_ge_half
        (isHermitian_symmetricRankTwoSumErase _ _ _ β) hxω hyω hz_ne
        (by rw [abs_one, mul_one, abs_of_pos (by linarith : 0 < z.im)]; linarith)
    have hN_bdd : ∀ᵐ ω ∂(P n), ‖N_num n β ω‖ ≤ B_num := by
      filter_upwards [hbdd n β] with ω ⟨hxω, hyω⟩
      obtain ⟨huω, hvω⟩ := huv_sq n β ω hxω hyω
      have hKGer : ‖K n * G_er n β ω‖ ≤ C_K :=
        (norm_mul_le _ _).trans ((mul_le_mul (hK_bdd n) (hGer_bdd ω)
          (norm_nonneg _) hCK).trans_eq (mul_one _))
      have hq1 := norm_dotProduct_mulVec_vecOfReal_le_of_sq hCK hKGer hvω huω
      have hq2 : ‖1 + vecOfReal (u n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (v n β ω))‖ ≤ 1 + C₀ :=
        (norm_add_le _ _).trans (by
          simpa using norm_dotProduct_mulVec_vecOfReal_le_of_sq zero_le_one (hGer_bdd ω) huω hvω)
      have hq3 := norm_dotProduct_mulVec_vecOfReal_le_of_sq hCK hKGer hvω hvω
      have hq4 := norm_dotProduct_mulVec_vecOfReal_le_of_sq zero_le_one (hGer_bdd ω) huω huω
      dsimp only [N_num, B_num]; rw [woodburyRankTwoNum_def]
      refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
      have hm1 := mul_le_mul hq1 hq2 (norm_nonneg _) (by positivity)
      have hm2 := mul_le_mul hq3 hq4 (norm_nonneg _) (by positivity)
      linarith
    have hN_eq : N_num n β = fun ω ↦
        (vecOfReal (v n β ω) ⬝ᵥ ((K n * G_er n β ω) *ᵥ vecOfReal (u n β ω))) *
          (1 + vecOfReal (u n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (v n β ω))) -
        (vecOfReal (v n β ω) ⬝ᵥ ((K n * G_er n β ω) *ᵥ vecOfReal (v n β ω))) *
          (vecOfReal (u n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (u n β ω))) := by
      ext ω; dsimp only [N_num]; rw [woodburyRankTwoNum_def]
    have hN_meas : AEMeasurable (N_num n β) (P n) := by
      rw [hN_eq]
      exact ((aemeasurable_dotProduct_mulVec_vecOfReal (aemeasurable_of_memLp_toLp (hv4 n β))
        (aemeasurable_of_memLp_toLp (hu4 n β)) hKM_meas).mul
        ((aemeasurable_const (b := (1 : ℂ))).add (aemeasurable_dotProduct_mulVec_vecOfReal
          (aemeasurable_of_memLp_toLp (hu4 n β)) (aemeasurable_of_memLp_toLp (hv4 n β))
          hGer_meas))).sub
        ((aemeasurable_dotProduct_mulVec_vecOfReal (aemeasurable_of_memLp_toLp (hv4 n β))
          (aemeasurable_of_memLp_toLp (hv4 n β)) hKM_meas).mul
          (aemeasurable_dotProduct_mulVec_vecOfReal (aemeasurable_of_memLp_toLp (hu4 n β))
            (aemeasurable_of_memLp_toLp (hu4 n β)) hGer_meas))
    have hA_meas := aemeasurable_rankTwoDenom hGer_meas (hx_meas n β) (hy_meas n β)
    have hquot_bdd : ∀ᵐ ω ∂(P n), ‖N_num n β ω / A_den n β ω‖ ≤ 2 * B_num := by
      filter_upwards [hN_bdd, hA_ge] with ω hNω hAω
      rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith
    have hquot_int := Integrable.of_bound (hN_meas.div hA_meas).aestronglyMeasurable
      (2 * B_num) hquot_bdd
    have hN_int := Integrable.of_bound hN_meas.aestronglyMeasurable B_num hN_bdd
    have hae_w : ∀ᵐ ω ∂(P n),
        (ξ n β ω : ℂ) * (vecOfReal (v n β ω) ⬝ᵥ ((K n * G n ω) *ᵥ vecOfReal (u n β ω))) =
          (ξ n β ω : ℂ) * (N_num n β ω / A_den n β ω) := by
      filter_upwards [hp_bern n β, hbdd n β] with ω hξω ⟨hxω, hyω⟩
      rcases hξω with h0 | h1
      · simp [h0]
      · simp only [h1, Complex.ofReal_one, one_mul]
        obtain ⟨huω, hvω⟩ := huv_sq n β ω hxω hyω
        have hden_uv := IsHermitian.rankTwoDenom_ne_zero
          (isHermitian_symmetricRankTwoSumErase
            (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β)
          huω hvω hz_ne
          (by rw [abs_one, mul_one, abs_of_pos (by linarith : 0 < z.im)]; linarith)
        have hden_eq : rankTwoDenom (G_er n β ω) 1 (u n β ω) (v n β ω) = A_den n β ω := by
          rcases huv_cases n β with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · simp [A_den, hu, hv]
          · simp only [A_den, hu, hv]
            exact rankTwoDenom_comm (IsHermitian.transpose_inv_map_ofReal_sub_smul_one
              (isHermitian_symmetricRankTwoSumErase _ _ _ β) z) 1 (y n β ω) (x n β ω)
        have hw := IsHermitian.mul_dotProduct_mul_inv_map_ofReal_add_smul_symmVecMulVec
          (isHermitian_symmetricRankTwoSumErase
            (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β)
          (K n) 1 (u n β ω) (v n β ω) hz_ne hden_uv
        simp only [Complex.ofReal_one, one_mul, one_pow] at hw
        have hG_eq : ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
            (fun α ↦ y n α ω) β + (1 : ℝ) • (Matrix.vecMulVec (v n β ω) (u n β ω) +
              Matrix.vecMulVec (u n β ω) (v n β ω))).map Complex.ofReal - z • 1)⁻¹ = G n ω := by
          dsimp only [G]
          rw [symmetricRankTwoSum_eq_erase_add
            (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β, h1]
          rcases huv_cases n β with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · simp [hu, hv]
          · simp [hu, hv, add_comm]
        rw [hG_eq, hden_eq] at hw
        dsimp only [N_num]
        rw [woodburyRankTwoNum_def]
        exact hw
    have hind_quot :
        IndepFun (fun ω ↦ (ξ n β ω : ℂ)) (fun ω ↦ N_num n β ω / A_den n β ω) (P n) := by
      obtain ⟨φ, hφ_meas, hφ_eq⟩ := huv_pair n β
      have hbase := indepFun_xi_pair_erase (hξ_meas n) (hiξ n) (hx_meas n) (hy_meas n)
        (hixy n) (hξxy n) z β
      let Ψ : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℂ := fun p ↦
        let uv := φ p.1
        woodburyRankTwoNum (K n) p.2 uv.1 uv.2 / rankTwoDenom p.2 1 p.1.1 p.1.2
      have hΨ_meas : Measurable Ψ := by
        have hKM : Measurable (fun p : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ K n * p.2) :=
          Measurable.of_eval_matrix _ fun _ _ ↦ by
            simp only [Matrix.mul_apply]
            exact Finset.measurable_sum _ fun _ _ ↦
              measurable_const.mul (Matrix.measurable_apply.comp measurable_snd)
        have hu_m : Measurable (fun p : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ (φ p.1).1) :=
          measurable_fst.comp (hφ_meas.comp measurable_fst)
        have hv_m : Measurable (fun p : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ (φ p.1).2) :=
          measurable_snd.comp (hφ_meas.comp measurable_fst)
        have hx_m : Measurable (fun p : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ p.1.1) :=
          measurable_fst.comp measurable_fst
        have hy_m : Measurable (fun p : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ p.1.2) :=
          measurable_snd.comp measurable_fst
        have hxy_m := (measurable_const (a := (1 : ℂ))).add
          (measurable_dotProduct_mulVec_vecOfReal hx_m hy_m measurable_snd)
        have hΨ_eq : Ψ = fun p ↦
            ((vecOfReal (φ p.1).2 ⬝ᵥ ((K n * p.2) *ᵥ vecOfReal (φ p.1).1)) *
              (1 + vecOfReal (φ p.1).1 ⬝ᵥ (p.2 *ᵥ vecOfReal (φ p.1).2)) -
            (vecOfReal (φ p.1).2 ⬝ᵥ ((K n * p.2) *ᵥ vecOfReal (φ p.1).2)) *
              (vecOfReal (φ p.1).1 ⬝ᵥ (p.2 *ᵥ vecOfReal (φ p.1).1))) /
            ((1 + vecOfReal p.1.1 ⬝ᵥ (p.2 *ᵥ vecOfReal p.1.2)) ^ 2 -
              (vecOfReal p.1.2 ⬝ᵥ (p.2 *ᵥ vecOfReal p.1.2)) *
                (vecOfReal p.1.1 ⬝ᵥ (p.2 *ᵥ vecOfReal p.1.1))) :=
          funext fun p ↦ by
            dsimp only [Ψ]; rw [woodburyRankTwoNum_def, rankTwoDenom_def]; simp
        rw [hΨ_eq]
        exact (((measurable_dotProduct_mulVec_vecOfReal hv_m hu_m hKM).mul
          ((measurable_const (a := (1 : ℂ))).add
            (measurable_dotProduct_mulVec_vecOfReal hu_m hv_m measurable_snd))).sub
          ((measurable_dotProduct_mulVec_vecOfReal hv_m hv_m hKM).mul
            (measurable_dotProduct_mulVec_vecOfReal hu_m hu_m measurable_snd))).div
          ((hxy_m.pow_const 2).sub
            ((measurable_dotProduct_mulVec_vecOfReal hy_m hy_m measurable_snd).mul
              (measurable_dotProduct_mulVec_vecOfReal hx_m hx_m measurable_snd)))
      exact (hbase.comp Complex.continuous_ofReal.measurable hΨ_meas).congr EventuallyEq.rfl
        (.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, Ψ, N_num, A_den]
          have h1' : (φ (x n β ω, y n β ω)).1 = u n β ω := by rw [← hφ_eq ω]
          have h2' : (φ (x n β ω, y n β ω)).2 = v n β ω := by rw [← hφ_eq ω]
          rw [h1', h2'])
    refine ⟨hG_bdd, hGer_bdd, hGer_meas, hA_ge, hN_bdd, hN_int, hquot_int, ?_⟩
    rw [integral_congr_ae hae_w,
      hind_quot.integral_fun_mul_eq_mul_integral
        (((hξ2 n β).integrable one_le_two).ofReal).aestronglyMeasurable
        hquot_int.aestronglyMeasurable,
      integral_complex_ofReal, hp_mean n β]
  refine ⟨fun n β ↦ (hprep n β).2.2.2.2.2.2.2, ?_⟩
  have hsup_uv := tendsto_sup_integral_norm_quad_sub_trace_sq hm_pos hiξ hξ2 hp_bern hp_sq hc₁ hmp
    hx4 hy4 hixy hξxy hbdd hu4 hv4 huv_pair hconc_uv hQ_uv hz1
  have hsup_uu := tendsto_sup_integral_norm_quad_sub_trace_sq hm_pos hiξ hξ2 hp_bern hp_sq hc₁ hmp
    hx4 hy4 hixy hξxy hbdd hu4 hu4
    (fun n β ↦ by
      rcases huv_cases n β with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact ⟨fun p ↦ (p.1, p.1), by fun_prop, fun _ ↦ by simp [hu]⟩
      · exact ⟨fun p ↦ (p.2, p.2), by fun_prop, fun _ ↦ by simp [hu]⟩)
    hconc_uu hQ_uu hz1
  have hden_diff := tendsto_avg_rankTwoDenom_sub_norm hm_pos hiξ hξ2 hp_bern hc₁ hmp
    hx4 hy4 hixy hξxy hbdd hconc_x hconc_y hconc_xy hQ_norm hclause6 hp_sq hz1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ_q : ℝ := ε / (18 * (C_K * C₀ + 1))
  have hδq : 0 < δ_q := by positivity
  let r_q : ℝ := ε / (36 * (C_K * C₀ + 1))
  let η_q : ℝ := 2 * δ_q * r_q
  have hηq : 0 < η_q := by positivity
  let δ_c : ℝ := ε / (12 * (2 * (1 + C_Q) * C_K + 1))
  have hδc : 0 < δ_c := by positivity
  let K_tail2 : ℝ := 2 * C_Q * C_K * C₀ + 1
  have htail2 : ∀ᶠ (n : ℕ) in atTop, K_tail2 / (n + 1 : ℝ) < ε / (18 * (C_Q + 1)) := by
    have hinv : Tendsto (fun n : ℕ ↦ K_tail2 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [hinv.eventually
      (Metric.ball_mem_nhds 0 (div_pos hε (by positivity : (0 : ℝ) < 18 * (C_Q + 1))))]
      with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn; exact hn
  filter_upwards [hden_diff.eventually
      (Metric.ball_mem_nhds 0 (div_pos hε (by positivity : (0 : ℝ) < 12 * B_num))),
    hsup_uv.eventually (Metric.ball_mem_nhds 0 hηq),
    hsup_uu.eventually (Metric.ball_mem_nhds 0 hηq),
    hclause6.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ_c ^ 2)),
    htail2] with n hden_n huv_n huu_n hc6_n htail_n
  have huv_lt := (abs_lt.mp (by simpa [Real.dist_eq] using huv_n)).2
  have huu_lt := (abs_lt.mp (by simpa [Real.dist_eq] using huu_n)).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hden_n hc6_n
  rw [dist_zero_right]
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hm_ne : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos n).ne'
  let a_den : Fin (m n) → ℂ := fun β ↦
    1 - (∫ ω, ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * G n ω).trace ∂(P n)) *
      (∫ ω, ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * G n ω).trace ∂(P n))
  let quot_er (β : Fin (m n)) : ℂ := ∫ ω, N_num n β ω / A_den n β ω ∂(P n)
  let num_er (β : Fin (m n)) : ℂ := ∫ ω, N_num n β ω ∂(P n)
  let tr_vK (β : Fin (m n)) : ℂ :=
    ∫ ω, ((secondMomentMatrix (P n) (v n β)).map Complex.ofReal * K n * G n ω).trace ∂(P n)
  let tr_u (β : Fin (m n)) : ℂ :=
    ∫ ω, ((secondMomentMatrix (P n) (u n β)).map Complex.ofReal * G n ω).trace ∂(P n)
  have ha_ge (β : Fin (m n)) : 1 / 2 ≤ ‖a_den β‖ := by
    have hGz (ω : Ω n) : ‖G n ω‖ ≤ z.im⁻¹ := by
      simpa [G, abs_of_pos (by linarith : 0 < z.im)] using
        (isHermitian_symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
          (fun α ↦ y n α ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_ne
    have hCz : C_Q * z.im⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith : 0 < z.im) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hfx : ‖∫ ω,
        ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * G n ω).trace ∂(P n)‖ ≤ 1 / 2 :=
      (norm_integral_trace_map_mul_le hCQ (hQ_norm n β).1 hGz).trans hCz
    have hfy : ‖∫ ω,
        ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * G n ω).trace ∂(P n)‖ ≤ 1 / 2 :=
      (norm_integral_trace_map_mul_le hCQ (hQ_norm n β).2.1 hGz).trans hCz
    have hprod : ‖(∫ ω,
        ((secondMomentMatrix (P n) (x n β)).map Complex.ofReal * G n ω).trace ∂(P n)) *
        (∫ ω,
          ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * G n ω).trace ∂(P n))‖ ≤
        1 / 4 := by
      rw [norm_mul]
      nlinarith [norm_nonneg (∫ ω, ((secondMomentMatrix (P n) (x n β)).map
        Complex.ofReal * G n ω).trace ∂(P n)),
        norm_nonneg (∫ ω, ((secondMomentMatrix (P n) (y n β)).map
          Complex.ofReal * G n ω).trace ∂(P n))]
    have h1 := norm_sub_norm_le (1 : ℂ) ((∫ ω, ((secondMomentMatrix (P n) (x n β)).map
      Complex.ofReal * G n ω).trace ∂(P n)) *
      (∫ ω, ((secondMomentMatrix (P n) (y n β)).map Complex.ofReal * G n ω).trace ∂(P n)))
    simp only [norm_one] at h1; dsimp only [a_den]; linarith
  have hstepA :
      ‖((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n), (quot_er β - num_er β / a_den β)‖ < ε / 3 := by
    refine norm_avg_integral_div_sub_div_lt (hm_pos n) hB_pos hε
      (N_num n) (A_den n) a_den ha_ge
      (fun β ↦ (hprep n β).2.2.2.1)
      (fun β ↦ (hprep n β).2.2.2.2.1)
      (fun β ↦ (hprep n β).2.2.2.2.2.1)
      (fun β ↦ (hprep n β).2.2.2.2.2.2.1)
      (fun β ↦ ?_) hden_n
    obtain ⟨_, hGer_b, hGer_m, _, _, _, _, _⟩ := hprep n β
    refine Integrable.of_bound
      ((aemeasurable_rankTwoDenom hGer_m (hx_meas n β) (hy_meas n β)).sub
        aemeasurable_const).norm.aestronglyMeasurable
      ((1 + C₀) ^ 2 + C₀ ^ 2 + 2 + ‖a_den β‖) ?_
    filter_upwards [hbdd n β] with ω ⟨hxω, hyω⟩
    have hqxy := norm_dotProduct_mulVec_vecOfReal_le_of_sq zero_le_one (hGer_b ω) hxω hyω
    have hqxx := norm_dotProduct_mulVec_vecOfReal_le_of_sq zero_le_one (hGer_b ω) hxω hxω
    have hqyy := norm_dotProduct_mulVec_vecOfReal_le_of_sq zero_le_one (hGer_b ω) hyω hyω
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      show A_den n β ω - a_den β =
        (rankTwoDenom (G_er n β ω) 1 (x n β ω) (y n β ω) - 1) + (1 - a_den β) by
          dsimp only [A_den, a_den]; ring]
    have hadd := norm_add_le
      (rankTwoDenom (G_er n β ω) 1 (x n β ω) (y n β ω) - 1) (1 - a_den β)
    have h1a : ‖(1 : ℂ) - a_den β‖ ≤ 1 + ‖a_den β‖ := by
      simpa only [norm_one] using norm_sub_le (1 : ℂ) (a_den β)
    have hden_b : ‖rankTwoDenom (G_er n β ω) 1 (x n β ω) (y n β ω) - 1‖ ≤
        (1 + C₀) ^ 2 + C₀ ^ 2 + 1 := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_one]
      rw [rankTwoDenom_def]
      simp only [Complex.ofReal_one, one_mul, one_pow]
      have hsub := norm_sub_le
        ((1 + vecOfReal (x n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (y n β ω))) ^ 2)
        ((vecOfReal (y n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (y n β ω))) *
          (vecOfReal (x n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (x n β ω))))
      rw [norm_pow, norm_mul] at hsub
      have h1 : ‖1 + vecOfReal (x n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (y n β ω))‖ ^ 2 ≤
          (1 + C₀) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by simpa using hqxy)) 2
      have h2 : ‖vecOfReal (y n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (y n β ω))‖ *
          ‖vecOfReal (x n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (x n β ω))‖ ≤ C₀ ^ 2 :=
        (mul_le_mul (by simpa using hqyy) (by simpa using hqxx) (norm_nonneg _) hC₀).trans_eq
          (sq C₀).symm
      linarith only [hsub, h1, h2]
    linarith only [hadd, h1a, hden_b]
  have hstepB :
      ‖((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
        (num_er β + tr_vK β * tr_u β) / a_den β‖ < 2 * ε / 3 := by
    have hβ_num_le (β : Fin (m n)) :
        ‖num_er β + tr_vK β * tr_u β‖ ≤
          (1 + C_Q) * ∫ ω, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ‖(K n * G n ω) i j‖ *
            (|crossMomentMatrix (P n) (x n β) (y n β) i j| +
              |crossMomentMatrix (P n) (x n β) (y n β) j i|) ∂(P n) +
          4 * (ε / 18) := by
      let T₁ : Ω n → ℂ := fun ω ↦ vecOfReal (v n β ω) ⬝ᵥ ((K n * G_er n β ω) *ᵥ vecOfReal (u n β ω))
      let T₂ : Ω n → ℂ := fun ω ↦ vecOfReal (u n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (v n β ω))
      let T₃ : Ω n → ℂ := fun ω ↦ vecOfReal (v n β ω) ⬝ᵥ ((K n * G_er n β ω) *ᵥ vecOfReal (v n β ω))
      let T₄ : Ω n → ℂ := fun ω ↦ vecOfReal (u n β ω) ⬝ᵥ (G_er n β ω *ᵥ vecOfReal (u n β ω))
      let m_uv : ℂ := ∫ ω', ((crossMomentMatrix (P n) (v n β) (u n β)).map Complex.ofReal *
        G n ω').trace ∂(P n)
      let f_u : ℂ := tr_u β
      let g_vK : ℂ := tr_vK β
      have hG_b := (hprep n β).1
      have hGer_b := (hprep n β).2.1
      have hGer_m := (hprep n β).2.2.1
      have hKM_m := aemeasurable_matrix_mul_const (K n) hGer_m
      have hT₁_b : ∀ᵐ ω ∂(P n), ‖T₁ ω‖ ≤ C_K * C₀ := by
        filter_upwards [hbdd n β] with ω ⟨hxω, hyω⟩
        obtain ⟨huω, hvω⟩ := huv_sq n β ω hxω hyω
        exact norm_dotProduct_mulVec_vecOfReal_le_of_sq hCK
          ((norm_mul_le _ _).trans ((mul_le_mul (hK_bdd n) (hGer_b ω)
            (norm_nonneg _) hCK).trans_eq (mul_one _))) hvω huω
      have hT₃_b : ∀ᵐ ω ∂(P n), ‖T₃ ω‖ ≤ C_K * C₀ := by
        filter_upwards [hbdd n β] with ω ⟨hxω, hyω⟩
        obtain ⟨_, hvω⟩ := huv_sq n β ω hxω hyω
        exact norm_dotProduct_mulVec_vecOfReal_le_of_sq hCK
          ((norm_mul_le _ _).trans ((mul_le_mul (hK_bdd n) (hGer_b ω)
            (norm_nonneg _) hCK).trans_eq (mul_one _))) hvω hvω
      have hT₁_int : Integrable T₁ (P n) := Integrable.of_bound
        (aemeasurable_dotProduct_mulVec_vecOfReal (aemeasurable_of_memLp_toLp (hv4 n β))
          (aemeasurable_of_memLp_toLp (hu4 n β)) hKM_m).aestronglyMeasurable (C_K * C₀) hT₁_b
      have hT₃_int : Integrable T₃ (P n) := Integrable.of_bound
        (aemeasurable_dotProduct_mulVec_vecOfReal (aemeasurable_of_memLp_toLp (hv4 n β))
          (aemeasurable_of_memLp_toLp (hv4 n β)) hKM_m).aestronglyMeasurable (C_K * C₀) hT₃_b
      have hlp_T₂ := memLp_dotProduct_mulVec_sub hGer_m hGer_b (hu4 n β) (hv4 n β) m_uv
      have hlp_T₄ := memLp_dotProduct_mulVec_sub hGer_m hGer_b (hu4 n β) (hu4 n β) f_u
      have hT₂_int : Integrable T₂ (P n) :=
        ((hlp_T₂.add (memLp_const m_uv)).integrable one_le_two).congr
          (.of_forall fun ω ↦ by simp [T₂])
      have hT₄_int : Integrable T₄ (P n) :=
        ((hlp_T₄.add (memLp_const f_u)).integrable one_le_two).congr
          (.of_forall fun ω ↦ by simp [T₄])
      have hT₂_l1 : ∫ ω, ‖T₂ ω - m_uv‖ ∂(P n) ≤ ε / (18 * (C_K * C₀ + 1)) :=
        (integral_norm_le_of_memLp_two hlp_T₂ hδq (r := r_q)
          ((Finset.le_sup' _ (Finset.mem_univ β)).trans huv_lt.le)
          (le_of_eq (by dsimp only [δ_q, r_q]; field_simp; ring))).trans_eq
          (by dsimp only [r_q]; field_simp; ring)
      have hfu_eq : f_u = ∫ ω', ((crossMomentMatrix (P n) (u n β) (u n β)).map Complex.ofReal *
          G n ω').trace ∂(P n) := by
        dsimp only [f_u, tr_u]; simp_rw [secondMomentMatrix_eq_crossMomentMatrix]
      have hT₄_l1 : ∫ ω, ‖T₄ ω - f_u‖ ∂(P n) ≤ ε / (18 * (C_K * C₀ + 1)) :=
        (integral_norm_le_of_memLp_two hlp_T₄ hδq (r := r_q)
          (by rw [hfu_eq]; exact (Finset.le_sup' _ (Finset.mem_univ β)).trans huu_lt.le)
          (le_of_eq (by dsimp only [δ_q, r_q]; field_simp; ring))).trans_eq
          (by dsimp only [r_q]; field_simp; ring)
      have herr_er (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (hM : ‖M‖ ≤ (C_Q * C_K) / (n + 1 : ℝ)) :
          ‖∫ ω, (M * G_er n β ω).trace ∂(P n) - ∫ ω, (M * G n ω).trace ∂(P n)‖ ≤
            ε / (18 * (C_Q + 1)) := by
        have hint_G := integrable_trace_mul_inv_symmetricRankTwoSum
          (hξ_meas n) (hx_meas n) (hy_meas n) M hz_ne
        have hint_er := integrable_trace_mul_erase hGer_m hGer_b M
        rw [← integral_sub hint_er hint_G]
        refine (norm_integral_le_integral_norm _).trans ?_
        have h1 := integral_mono_ae (hint_er.sub hint_G).norm
          (integrable_const (2 * (C_Q * C_K) * C₀ / (n + 1 : ℝ))) (by
            filter_upwards [hbdd n β, hp_bern n β] with ω ⟨hxω, hyω⟩ hξω
            dsimp only [Pi.sub_apply]
            exact norm_trace_mul_erase_sub_le (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
              (fun α ↦ y n α ω) β (mul_nonneg hCQ hCK) hM hξω hxω hyω hz1)
        simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at h1
        have h2 : 2 * (C_Q * C_K) * C₀ / (n + 1 : ℝ) ≤ K_tail2 / (n + 1 : ℝ) := by
          dsimp only [K_tail2]; exact div_le_div_of_nonneg_right (by linarith) hn1.le
        linarith
      have hT₁_mean :
          ‖∫ ω, T₁ ω ∂(P n)‖ ≤
            ∫ ω, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              ‖(K n * G n ω) i j‖ *
              (|crossMomentMatrix (P n) (x n β) (y n β) i j| +
                |crossMomentMatrix (P n) (x n β) (y n β) j i|) ∂(P n) +
              ε / (18 * (C_Q + 1)) := by
        have hind_KM : IndepFun (fun ω ↦ K n * G_er n β ω) (fun ω ↦ (v n β ω, u n β ω)) (P n) := by
          obtain ⟨φ, hφ_meas, hφ_eq⟩ := huv_pair n β
          have h1' : IndepFun (fun ω ↦ K n * G_er n β ω) (fun ω ↦ (x n β ω, y n β ω)) (P n) :=
            (indepFun_mul_inv_symmetricRankTwoSumErase (hξ_meas n) (hiξ n) (hx_meas n)
              (hy_meas n) (hixy n) (hξxy n) (K n) z β).comp measurable_id measurable_snd
          exact (h1'.comp measurable_id (measurable_swap.comp hφ_meas)).congr EventuallyEq.rfl
            (.of_forall fun ω ↦ by simp only [Function.comp_apply, Prod.swap]; rw [← hφ_eq ω])
        let Q_uvK : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
          (crossMomentMatrix (P n) (u n β) (v n β)).map Complex.ofReal * K n
        have hQuv_le : ‖crossMomentMatrix (P n) (u n β) (v n β)‖ ≤ C_Q / (n + 1 : ℝ) := by
          rw [← transpose_crossMomentMatrix,
            ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
          exact hQ_uv n β
        have hQuvK_op : ‖Q_uvK‖ ≤ (C_Q * C_K) / (n + 1 : ℝ) :=
          (norm_mul_le _ _).trans ((mul_le_mul ((opNorm_map_ofReal_le _).trans hQuv_le)
            (hK_bdd n) (norm_nonneg _) (by positivity)).trans_eq (by ring))
        have hT₁_tr : ∫ ω, T₁ ω ∂(P n) = ∫ ω, (Q_uvK * G_er n β ω).trace ∂(P n) := by
          rw [indepFun_integral_dotProduct_mulVec_eq hKM_m (B := C_K)
            (.of_forall fun ω ↦ (norm_mul_le _ _).trans
              ((mul_le_mul (hK_bdd n) (hGer_b ω) (norm_nonneg _) hCK).trans_eq (mul_one _)))
            (hv4 n β) (hu4 n β) hind_KM]
          exact integral_congr_ae (.of_forall fun ω ↦ by
            dsimp only [Q_uvK]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc])
        have hint_G := integrable_trace_mul_inv_symmetricRankTwoSum
          (hξ_meas n) (hx_meas n) (hy_meas n) Q_uvK hz_ne
        have hKG_m := aemeasurable_matrix_mul_const (K n)
          (aemeasurable_inv_symmetricRankTwoSum (hξ_meas n) (hx_meas n) (hy_meas n) z)
        have hi_rhs : Integrable (fun ω ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ‖(K n * G n ω) i j‖ *
            (|crossMomentMatrix (P n) (x n β) (y n β) i j| +
              |crossMomentMatrix (P n) (x n β) (y n β) j i|)) (P n) :=
          integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            ((Integrable.of_bound
              ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hKG_m
                |>.norm.aestronglyMeasurable) C_K (.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                exact (Matrix.norm_apply_le_l2_opNorm (K n * G n ω) i j).trans
                  ((norm_mul_le _ _).trans ((mul_le_mul (hK_bdd n) (hG_b ω)
                    (norm_nonneg _) hCK).trans_eq (mul_one _))))).mul_const _)
        have hG_bound : ‖∫ ω, (Q_uvK * G n ω).trace ∂(P n)‖ ≤
            ∫ ω, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              ‖(K n * G n ω) i j‖ *
              (|crossMomentMatrix (P n) (x n β) (y n β) i j| +
                |crossMomentMatrix (P n) (x n β) (y n β) j i|) ∂(P n) := by
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono hint_G.norm hi_rhs fun ω ↦ ?_)
          rw [show (Q_uvK * G n ω).trace =
              ((K n * G n ω) *
                (crossMomentMatrix (P n) (u n β) (v n β)).map Complex.ofReal).trace by
            dsimp only [Q_uvK]; rw [Matrix.mul_assoc, Matrix.trace_mul_comm]]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hq_le : |crossMomentMatrix (P n) (u n β) (v n β) j i| ≤
              |crossMomentMatrix (P n) (x n β) (y n β) i j| +
                |crossMomentMatrix (P n) (x n β) (y n β) j i| := by
            rcases huv_cases n β with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rw [hu, hv]; exact le_add_of_nonneg_left (abs_nonneg _)
            · rw [hu, hv, ← transpose_crossMomentMatrix, Matrix.transpose_apply]
              exact le_add_of_nonneg_right (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hq_le (norm_nonneg _)
        rw [hT₁_tr]
        have hdiff_uv := herr_er Q_uvK hQuvK_op
        have htri := norm_sub_norm_le (∫ ω, (Q_uvK * G_er n β ω).trace ∂(P n))
          (∫ ω, (Q_uvK * G n ω).trace ∂(P n))
        linarith
      have hT₃_mean : ‖∫ ω, T₃ ω ∂(P n) - g_vK‖ ≤ ε / (18 * (C_Q + 1)) := by
        have hind_KM : IndepFun (fun ω ↦ K n * G_er n β ω) (fun ω ↦ (v n β ω, v n β ω)) (P n) := by
          obtain ⟨φ, hφ_meas, hφ_eq⟩ := huv_pair n β
          have h1' : IndepFun (fun ω ↦ K n * G_er n β ω) (fun ω ↦ (x n β ω, y n β ω)) (P n) :=
            (indepFun_mul_inv_symmetricRankTwoSumErase (hξ_meas n) (hiξ n) (hx_meas n)
              (hy_meas n) (hixy n) (hξxy n) (K n) z β).comp measurable_id measurable_snd
          exact (h1'.comp measurable_id ((measurable_snd.comp hφ_meas).prodMk
            (measurable_snd.comp hφ_meas))).congr EventuallyEq.rfl
            (.of_forall fun ω ↦ by simp only [Function.comp_apply]; rw [← hφ_eq ω])
        have hT₃_eq : ∫ ω, T₃ ω ∂(P n) =
            ∫ ω, ((secondMomentMatrix (P n) (v n β)).map Complex.ofReal * K n * G_er n β ω).trace
              ∂(P n) := by
          rw [indepFun_integral_dotProduct_mulVec_eq hKM_m (B := C_K)
            (.of_forall fun ω ↦ (norm_mul_le _ _).trans
              ((mul_le_mul (hK_bdd n) (hGer_b ω) (norm_nonneg _) hCK).trans_eq (mul_one _)))
            (hv4 n β) (hv4 n β) hind_KM]
          exact integral_congr_ae (.of_forall fun ω ↦ by
            dsimp only
            rw [secondMomentMatrix_eq_crossMomentMatrix, Matrix.trace_mul_comm, Matrix.mul_assoc])
        have hQv_op : ‖(secondMomentMatrix (P n) (v n β)).map Complex.ofReal * K n‖ ≤
            (C_Q * C_K) / (n + 1 : ℝ) := by
          have hQv : ‖secondMomentMatrix (P n) (v n β)‖ ≤ C_Q / (n + 1 : ℝ) := by
            rcases huv_cases n β with ⟨_, hv⟩ | ⟨_, hv⟩
            · rw [hv]; exact (hQ_norm n β).2.1
            · rw [hv]; exact (hQ_norm n β).1
          exact (norm_mul_le _ _).trans ((mul_le_mul ((opNorm_map_ofReal_le _).trans hQv)
            (hK_bdd n) (norm_nonneg _) (by positivity)).trans_eq (by ring))
        rw [hT₃_eq]; exact herr_er _ hQv_op
      have hfu_bdd : ‖f_u‖ ≤ C_Q := by
        dsimp only [f_u, tr_u]
        rw [secondMomentMatrix_eq_crossMomentMatrix]
        exact (norm_integral_trace_map_mul_le hCQ (hQ_uu n β) hG_b).trans_eq (mul_one _)
      have hmuv_bdd : ‖m_uv‖ ≤ C_Q :=
        (norm_integral_trace_map_mul_le hCQ (hQ_uv n β) hG_b).trans_eq (mul_one _)
      obtain ⟨ha, hb2_raw⟩ := norm_integral_mul_sub_const_le hT₁_int hT₁_b hT₂_int m_uv
      obtain ⟨hb, hb3_raw⟩ := norm_integral_mul_sub_const_le hT₃_int hT₃_b hT₄_int f_u
      have hsplit : num_er β + g_vK * f_u =
          (∫ ω, T₁ ω ∂(P n)) * (1 + m_uv) + ∫ ω, T₁ ω * (T₂ ω - m_uv) ∂(P n) -
            ∫ ω, T₃ ω * (T₄ ω - f_u) ∂(P n) - (∫ ω, T₃ ω ∂(P n) - g_vK) * f_u := by
        have h12 : Integrable (fun ω ↦ T₁ ω * (1 + T₂ ω)) (P n) :=
          ((hT₁_int.mul_const (1 + m_uv)).add ha).congr
            (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
        have h34 : Integrable (fun ω ↦ T₃ ω * T₄ ω) (P n) :=
          (hb.add (hT₃_int.mul_const f_u)).congr
            (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
        have hnum_eq : num_er β = ∫ ω, (T₁ ω * (1 + T₂ ω) - T₃ ω * T₄ ω) ∂(P n) := by
          dsimp only [num_er, N_num, T₁, T₂, T₃, T₄]
          exact integral_congr_ae (.of_forall fun ω ↦ woodburyRankTwoNum_def _ _ _ _)
        rw [hnum_eq, integral_sub h12 h34]
        have heq1 : ∫ ω, T₁ ω * (1 + T₂ ω) ∂(P n) =
            (∫ ω, T₁ ω ∂(P n)) * (1 + m_uv) + ∫ ω, T₁ ω * (T₂ ω - m_uv) ∂(P n) := by
          rw [← integral_mul_const, ← integral_add (hT₁_int.mul_const _) ha]
          exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
        have heq2 : ∫ ω, T₃ ω * T₄ ω ∂(P n) =
            ∫ ω, T₃ ω * (T₄ ω - f_u) ∂(P n) + (∫ ω, T₃ ω ∂(P n)) * f_u := by
          rw [← integral_mul_const, ← integral_add hb (hT₃_int.mul_const _)]
          exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
        rw [heq1, heq2]; ring
      rw [hsplit]
      have hb1 : ‖(∫ ω, T₁ ω ∂(P n)) * (1 + m_uv)‖ ≤
          (1 + C_Q) * ∫ ω, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ‖(K n * G n ω) i j‖ *
            (|crossMomentMatrix (P n) (x n β) (y n β) i j| +
              |crossMomentMatrix (P n) (x n β) (y n β) j i|) ∂(P n) + ε / 18 := by
        rw [norm_mul]
        have h1m : ‖1 + m_uv‖ ≤ 1 + C_Q := (norm_add_le _ _).trans (by simpa using hmuv_bdd)
        have hm := mul_le_mul hT₁_mean h1m (norm_nonneg _) (by positivity)
        have hrem : (ε / (18 * (C_Q + 1))) * (1 + C_Q) = ε / 18 := by
          have hne : (18 * (C_Q + 1) : ℝ) ≠ 0 := by positivity
          field_simp [hne]; ring
        linarith only [hm, hrem]
      have hb_l1 {I : ℝ} (hI : I ≤ ε / (18 * (C_K * C₀ + 1))) : (C_K * C₀) * I ≤ ε / 18 := by
        have h2 := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ C_K * C₀)
        have h3 : (C_K * C₀) * (ε / (18 * (C_K * C₀ + 1))) ≤ ε / 18 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hε, hCK, hC₀]
        linarith only [h2, h3]
      have hb2 : ‖∫ ω, T₁ ω * (T₂ ω - m_uv) ∂(P n)‖ ≤ ε / 18 := hb2_raw.trans (hb_l1 hT₂_l1)
      have hb3 : ‖∫ ω, T₃ ω * (T₄ ω - f_u) ∂(P n)‖ ≤ ε / 18 := hb3_raw.trans (hb_l1 hT₄_l1)
      have hb4 : ‖(∫ ω, T₃ ω ∂(P n) - g_vK) * f_u‖ ≤ ε / 18 := by
        rw [norm_mul]
        have h1 := mul_le_mul hT₃_mean hfu_bdd (norm_nonneg _) (by positivity)
        have h2 : (ε / (18 * (C_Q + 1))) * C_Q ≤ ε / 18 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith only [hε, hCQ]
        linarith only [h1, h2]
      have t1 := norm_sub_le ((∫ ω, T₁ ω ∂(P n)) * (1 + m_uv) +
        ∫ ω, T₁ ω * (T₂ ω - m_uv) ∂(P n) - ∫ ω, T₃ ω * (T₄ ω - f_u) ∂(P n))
        ((∫ ω, T₃ ω ∂(P n) - g_vK) * f_u)
      have t2 := norm_sub_le ((∫ ω, T₁ ω ∂(P n)) * (1 + m_uv) +
        ∫ ω, T₁ ω * (T₂ ω - m_uv) ∂(P n)) (∫ ω, T₃ ω * (T₄ ω - f_u) ∂(P n))
      have t3 := norm_add_le ((∫ ω, T₁ ω ∂(P n)) * (1 + m_uv))
        (∫ ω, T₁ ω * (T₂ ω - m_uv) ∂(P n))
      linarith only [hb1, hb2, hb3, hb4, t1, t2, t3]
    have hKG_m := aemeasurable_matrix_mul_const (K n)
      (aemeasurable_inv_symmetricRankTwoSum (hξ_meas n) (hx_meas n) (hy_meas n) z)
    have hKG_bdd : ∀ ω, ‖K n * G n ω‖ ≤ C_K := fun ω ↦
      (norm_mul_le _ _).trans ((mul_le_mul (hK_bdd n) ((hprep n ⟨0, hm_pos n⟩).1 ω)
        (norm_nonneg _) hCK).trans_eq (mul_one _))
    have hint_KG (i j : Fin (n + 1)) : Integrable (fun ω ↦ ‖(K n * G n ω) i j‖) (P n) :=
      Integrable.of_bound
        ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hKG_m
          |>.norm.aestronglyMeasurable) C_K (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (Matrix.norm_apply_le_l2_opNorm (K n * G n ω) i j).trans (hKG_bdd ω))
    have havg_frob := avg_crossMoment_entry_norm_le hCK hKG_bdd hint_KG
      (fun α ↦ crossMomentMatrix (P n) (x n α) (y n α)) hδc hc6_n.le
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      (m n : ℝ)⁻¹ * ‖∑ β : Fin (m n), (num_er β + tr_vK β * tr_u β) / a_den β‖
          ≤ (m n : ℝ)⁻¹ * ∑ β : Fin (m n), ‖(num_er β + tr_vK β * tr_u β) / a_den β‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (m n : ℝ)⁻¹ * ∑ β : Fin (m n),
            (2 * ((1 + C_Q) * ∫ ω, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                ‖(K n * G n ω) i j‖ *
                (|crossMomentMatrix (P n) (x n β) (y n β) i j| +
                  |crossMomentMatrix (P n) (x n β) (y n β) j i|) ∂(P n) +
              4 * (ε / 18))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ?_) (by positivity)
        rw [norm_div]
        have ha_inv : ‖a_den β‖⁻¹ ≤ 2 := by
          have ha_b := ha_ge β
          exact (inv_le_comm₀ (by linarith only [ha_b]) zero_lt_two).mpr (by linarith only [ha_b])
        rw [div_eq_mul_inv, mul_comm]
        exact (mul_le_mul_of_nonneg_right ha_inv (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hβ_num_le β) zero_le_two)
      _ < 2 * ε / 3 := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((m n : ℝ)⁻¹) (2 : ℝ), mul_assoc]
        have hsum_bound : ((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
            ((1 + C_Q) * ∫ ω, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                ‖(K n * G n ω) i j‖ *
                (|crossMomentMatrix (P n) (x n β) (y n β) i j| +
                  |crossMomentMatrix (P n) (x n β) (y n β) j i|) ∂(P n) +
              4 * (ε / 18)) ≤
            (1 + C_Q) * (2 * C_K * δ_c) + 4 * (ε / 18) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, mul_add, ← mul_assoc, mul_comm ((m n : ℝ)⁻¹) (1 + C_Q),
            mul_assoc, inv_mul_cancel_left₀ hm_ne]
          gcongr
        have hterm1_lt : (1 + C_Q) * (2 * C_K * δ_c) < ε / 9 := by
          dsimp only [δ_c]
          have hden_pos : 0 < 12 * (2 * (1 + C_Q) * C_K + 1) := by positivity
          have hnum_nn : 0 ≤ (1 + C_Q) * C_K * ε := by positivity
          rw [show (1 + C_Q) * (2 * C_K * (ε / (12 * (2 * (1 + C_Q) * C_K + 1)))) =
            (2 * (1 + C_Q) * C_K) * ε / (12 * (2 * (1 + C_Q) * C_K + 1)) by ring,
            div_lt_div_iff₀ hden_pos (by norm_num)]
          linarith only [hε, hnum_nn]
        calc
          2 * (((m n : ℝ)⁻¹) * ∑ β : Fin (m n), _)
              ≤ 2 * ((1 + C_Q) * (2 * C_K * δ_c) + 4 * (ε / 18)) := by gcongr
          _ < 2 * (ε / 9 + 4 * (ε / 18)) := by linarith only [hterm1_lt]
          _ = 2 * ε / 3 := by ring
  let termA : ℂ := ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n), (quot_er β - num_er β / a_den β)
  let termB : ℂ := ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n), (num_er β + tr_vK β * tr_u β) / a_den β
  have htri : ‖termA + termB‖ ≤ ‖termA‖ + ‖termB‖ := norm_add_le termA termB
  have hcomb : ((m n : ℝ)⁻¹ : ℂ) * ∑ β : Fin (m n),
      (quot_er β + (tr_vK β * tr_u β) / a_den β) = termA + termB := by
    dsimp only [termA, termB]
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun β _ ↦ ?_)
    have ha_ne : a_den β ≠ 0 := norm_pos_iff.mp (by linarith [ha_ge β])
    apply mul_right_cancel₀ ha_ne
    rw [add_mul, add_mul, div_mul_cancel₀ _ ha_ne, sub_mul, div_mul_cancel₀ _ ha_ne,
      div_mul_cancel₀ _ ha_ne]
    ring
  rw [hcomb]; linarith

end AvgBilinear

end BilinearQuotientAsymptotics

end Papers.arxiv_2103_03204
