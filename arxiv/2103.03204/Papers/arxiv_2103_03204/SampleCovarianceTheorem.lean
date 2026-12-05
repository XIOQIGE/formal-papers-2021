module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.SampleCovarianceMean

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Sample Covariance Spectral Limit and Renormalization (`arXiv:2103.03204v1`)

This module formalizes `Lemma 2.3` (convergence in mean of the empirical Stieltjes
transform), `Theorem 1.2` (`Eq. (1.11)`, weak convergence in probability of the empirical
spectral distribution), and `Remark 1.3` (positive-trace renormalization) for the
sample-covariance-type ensemble `L_n = ∑_{α=1}^{m_n} ξ_{n,α} y_{n,α} y_{n,α}ᵀ`:

1. `tendsto_integral_resolventTransform_weightedRankOneSum` (`Lemma 2.3`): convergence in
   mean of the empirical Stieltjes transform to the Pastur–Stieltjes limit off `ℝ` via
   high-strip contraction and Vitali analytic continuation.
2. `tendstoWeaklyInProb_weightedRankOneSum` (`Theorem 1.2`, `Eq. (1.11)`): weak convergence
   in probability of the empirical spectral distribution of `L_n` to the deterministic
   Pastur–Stieltjes probability law.
3. `tendstoWeaklyInProb_weightedRankOneSum_renorm` (`Remark 1.3`): renormalization when
   `tr Q_{n,α} → a > 0` and `Q_{(n)} = (a / (n + 1)) I_{n+1} + B_n`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `Lemma 2.3`, `Theorem 1.2`, `Eq. (1.11)`, and `Remark 1.3`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

private lemma memLp_two_of_norm_le_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {g : α → ℝ} (hf : AEMeasurable f μ) (hg : Integrable (fun x ↦ g x ^ 4) μ)
    (hfg : ∀ x, ‖f x‖ ≤ g x ^ 2) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    (hg.mono' (hf.aestronglyMeasurable.norm.pow 2) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hfg x) 2).trans_eq (by rw [← pow_mul])))

private lemma memLp_two_sq_of_integrable_pow_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_meas : AEStronglyMeasurable g μ) (hg : Integrable (fun x ↦ g x ^ 4) μ) :
    MemLp (fun x ↦ g x ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (hg_meas.pow 2)).2
    (hg.congr (.of_forall fun x ↦ by simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs, ← pow_mul]))

private lemma integral_norm_sub_mean_mul_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {Y : Ω → ℝ}
    {C₄ v : ℝ} (hC₄_nn : 0 ≤ C₄) (hv_nn : 0 ≤ v)
    (hX : MemLp X 2 P) (hY : MemLp (fun ω ↦ Y ω ^ 2) 2 P)
    (hA : ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P ≤ v)
    (hB : ∫ ω, (Y ω ^ 2) ^ 2 ∂P ≤ C₄) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ * Y ω ^ 2 ∂P ≤ Real.sqrt C₄ * Real.sqrt v := by
  have hcs := integral_mul_sq_le (hX.sub (memLp_const (∫ ω', X ω' ∂P))).norm hY
  have hsq_le : (∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ * Y ω ^ 2 ∂P) ^ 2 ≤
      (Real.sqrt C₄ * Real.sqrt v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC₄_nn, Real.sq_sqrt hv_nn, mul_comm]
    exact hcs.trans (mul_le_mul hA hB (integral_nonneg fun _ ↦ sq_nonneg _) hv_nn)
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma norm_sub_mean_sq_le_of_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P) + 8 * (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := by
  have hmean_sub : ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2 ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
    rw [← integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (integral_sq_ge_sq_integral_prob (hX.sub hY).norm)
  have hpt (ω : Ω) : ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ≤
      2 * ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 +
        4 * (‖X ω - Y ω‖ ^ 2 + ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2) := by
    have htri : ‖Y ω - ∫ ω', Y ω' ∂P‖ ≤ ‖X ω - ∫ ω', X ω' ∂P‖ +
        (‖X ω - Y ω‖ + ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖) := by
      rw [show Y ω - ∫ ω', Y ω' ∂P = ((X ω - ∫ ω', X ω' ∂P) - (X ω - Y ω)) +
        (∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P) by ring]
      have h1 := norm_add_le ((X ω - ∫ ω', X ω' ∂P) - (X ω - Y ω))
        (∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P)
      have h2 := norm_sub_le (X ω - ∫ ω', X ω' ∂P) (X ω - Y ω)
      linarith
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖X ω - ∫ ω', X ω' ∂P‖ - (‖X ω - Y ω‖ + ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖)),
      sq_nonneg (‖X ω - Y ω‖ - ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖)]
  have hYc := hY.sub (memLp_const (∫ ω', Y ω' ∂P))
  have hXc := hX.sub (memLp_const (∫ ω', X ω' ∂P))
  have hi_lhs := (memLp_two_iff_integrable_sq_norm hYc.aestronglyMeasurable).1 hYc
  have hi_r1 := (memLp_two_iff_integrable_sq_norm hXc.aestronglyMeasurable).1 hXc
  have hi_r2 := (memLp_two_iff_integrable_sq_norm (hX.sub hY).aestronglyMeasurable).1 (hX.sub hY)
  have h1 := integral_add (hi_r1.const_mul 2)
    ((hi_r2.add (integrable_const (‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2))).const_mul 4)
  rw [integral_const_mul, integral_const_mul] at h1
  simp only [Pi.add_apply] at h1
  rw [integral_add hi_r2 (integrable_const (‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2)),
    integral_const, probReal_univ, one_smul] at h1
  have hint := integral_mono hi_lhs
    ((hi_r1.const_mul 2).add
      ((hi_r2.add (integrable_const (‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2))).const_mul 4)) hpt
  simp only [Pi.add_apply] at hint
  rw [h1] at hint
  simp only [Pi.sub_apply] at hint
  linarith [hmean_sub]

private lemma secondMoment_avg_trace_integral_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (_hm_ne : (m : ℂ) ≠ 0) (hn_ne : (n + 1 : ℂ) ≠ 0)
    (G : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (y : Fin m → Ω → Fin (n + 1) → ℝ)
    (Q_c : Fin m → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hQ_def : ∀ α, Q_c α = (secondMomentMatrix P (y α)).map Complex.ofReal)
    (hG_tr_int : ∀ K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Integrable (fun ω ↦ (K * G ω).trace) P) :
    let B_n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      ((m : ℝ)⁻¹ • ∑ β : Fin m, secondMomentMatrix P (y β)) -
        ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    ∀ α : Fin m,
      ((m : ℂ)⁻¹) * ∑ β : Fin m,
          ∫ ω, (Q_c α * G ω * ((n + 1 : ℂ) • Q_c β)).trace ∂P =
        (∫ ω, (Q_c α * G ω).trace ∂P) +
          ∫ ω, (Q_c α * G ω * (((n + 1 : ℝ) • B_n).map Complex.ofReal)).trace ∂P := by
  intro B_n α
  have hB_int : Integrable (fun ω ↦
      (Q_c α * G ω * (((n + 1 : ℝ) • B_n).map Complex.ofReal)).trace) P :=
    (hG_tr_int ((((n + 1 : ℝ) • B_n).map Complex.ofReal) * Q_c α)).congr
      (.of_forall fun ω ↦ by dsimp only; rw [Matrix.mul_assoc, Matrix.trace_mul_comm])
  have hint_β (β : Fin m) :
      Integrable (fun ω ↦ (Q_c α * G ω * ((n + 1 : ℂ) • Q_c β)).trace) P :=
    (hG_tr_int ((n + 1 : ℂ) • (Q_c β * Q_c α))).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc,
        Matrix.trace_mul_comm (Q_c β), ← Matrix.trace_smul, ← Matrix.mul_smul,
        Matrix.mul_assoc])
  rw [← integral_finsetSum _ fun β _ ↦ hint_β β, ← integral_const_mul,
    ← integral_add (hG_tr_int (Q_c α)) hB_int]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hmat_id :
      ((m : ℂ)⁻¹) • ∑ β : Fin m, ((n + 1 : ℂ) • Q_c β) =
        1 + (((n + 1 : ℝ) • B_n).map Complex.ofReal) := by
    have hB_map : (((n + 1 : ℝ) • B_n).map Complex.ofReal) =
        ((n + 1 : ℂ) * (m : ℂ)⁻¹) • ∑ β : Fin m, Q_c β - 1 := by
      ext i j
      simp only [B_n, hQ_def, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.sum_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
        Complex.ofReal_inv, Complex.ofReal_sum]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Finset.mul_sum, Complex.ofReal_one, mul_one, mul_assoc]
        rw [mul_sub, mul_inv_cancel₀ hn_ne, Finset.mul_sum]
      · simp [hij, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [hB_map, add_sub_cancel, ← Finset.smul_sum, smul_smul, mul_comm]
  dsimp only; conv_rhs => lhs; rw [← Matrix.mul_one (Q_c α * G ω)]
  rw [← Matrix.trace_add, ← Matrix.mul_add, ← hmat_id, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]

section MainTheorem

private theorem tendsto_integral_resolventTransform_weightedRankOneSum_of_high_im
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hy : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws)
    (hξy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ y n α ω) (P n))
    (hop : ∃ C_op : ℝ, ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_op / (n + 1 : ℝ))
    (htr : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0))
    (havg : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) *
      (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) -
        ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm)
      atTop (𝓝 0)) :
    let μ := weightedSampleStieltjesMeasure (ws Set.univ)
      (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|))
    ∃ η₁ > 0, ∀ w : ℂ, η₁ < w.im → Tendsto
      (fun n ↦ ∫ ω, resolventTransform
        ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).spectralMeasure
          (isHermitian_weightedRankOneSum _ _) : Measure ℝ) w ∂(P n))
      atTop (𝓝 (resolventTransform μ w)) := by
  intro μ
  have hws : IsSignedWeightLimitMeasure ws := hξ.isSignedWeightLimitMeasure
  have hμ_prob : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  obtain ⟨M₁, hM₁_nn, htv_mom⟩ := signedWeight_totalVariation_moment_le hξ
  obtain ⟨C₄, hC₄_nn, hC₄⟩ := hy.exists_fourth_moment_bound 1 htr
  obtain ⟨M₀, hM₀_nn, hξ2, hξ_sq_eq, hξ_sum⟩ := sum_integral_xi_sq_le hξ
  obtain ⟨C_op_raw, hCop_raw⟩ := hop
  let C_op : ℝ := max C_op_raw 0
  have hCop_nn : 0 ≤ C_op := le_max_right C_op_raw 0
  have hCop (n : ℕ) (α : Fin (m n)) :
      ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_op / (n + 1 : ℝ) :=
    (hCop_raw n α).trans (div_le_div_of_nonneg_right (le_max_left C_op_raw 0) (by positivity))
  obtain ⟨hiξ, hident, hLp4, hw_lim, _, _⟩ := (hasSignedWeightLimit_def P m ξ ξ₀ ws).mp hξ
  obtain ⟨hiy, hy4, _⟩ := (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hy
  have hξ_meas (n : ℕ) (α : Fin (m n)) : AEMeasurable (ξ n α) (P n) := (hξ2 n α).aemeasurable
  have hy_meas (n : ℕ) (α : Fin (m n)) : AEMeasurable (y n α) (P n) :=
    aemeasurable_of_memLp_toLp (hy4 n α)
  let c_lim : ℝ := ws Set.univ
  let C_1 : ℝ := |c_lim| + 1 + 42 * M₁
  let C_3 : ℝ := |c_lim| + 1 + 6 * M₁
  let C_Δ : ℝ := C_3 + 24 * M₁ + 24 * C_op * M₁
  let η₀ : ℝ := max 1 (max (C_1 + 1) (C_3 + C_Δ + 1))
  refine ⟨η₀, zero_lt_one.trans_le (le_max_left 1 _), fun w hw ↦ by
    have hw_ge1 : 1 ≤ w.im := (le_max_left 1 _).trans hw.le
    have hw_pos : 0 < w.im := zero_lt_one.trans_le hw_ge1
    have hw_ne : w.im ≠ 0 := hw_pos.ne'
    let r (n : ℕ) : ℝ := (m n : ℝ) / (n + 1 : ℝ)
    have hr (n : ℕ) : 0 ≤ r n := by positivity
    have hnorm_n1 (n : ℕ) : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    let ws_n (n : ℕ) : SignedMeasure ℝ := tiltedWeightSignedMeasure (r n) (P n) (ξ₀ n)
    let G (n : ℕ) (ω : Ω n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).map Complex.ofReal - w • 1)⁻¹
    let G_er (n : ℕ) (α : Fin (m n)) (ω : Ω n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      ((weightedRankOneSumErase (fun β ↦ ξ n β ω) (fun β ↦ y n β ω) α).map Complex.ofReal -
        w • 1)⁻¹
    let f_n (n : ℕ) : ℂ :=
      ∫ ω, resolventTransform
        ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).spectralMeasure
          (isHermitian_weightedRankOneSum _ _) : Measure ℝ) w ∂(P n)
    let Q_c (n : ℕ) (α : Fin (m n)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      (secondMomentMatrix (P n) (y n α)).map Complex.ofReal
    let f_na (n : ℕ) (α : Fin (m n)) : ℂ := ∫ ω, (Q_c n α * G n ω).trace ∂(P n)
    let q (n : ℕ) (α : Fin (m n)) (ω : Ω n) : ℂ :=
      vecOfReal (y n α ω) ⬝ᵥ (G_er n α ω *ᵥ vecOfReal (y n α ω))
    let p (n : ℕ) (α β : Fin (m n)) (ω : Ω n) : ℂ :=
      vecOfReal (y n β ω) ⬝ᵥ ((Q_c n α * G_er n β ω) *ᵥ vecOfReal (y n β ω))
    have hws_univ_tend : Tendsto (fun n ↦ ws_n n Set.univ) atTop (𝓝 c_lim) := by
      have hreal (s : SignedMeasure ℝ) :
          SignedMeasure.realIntegral s (BoundedContinuousFunction.const ℝ (1 : ℝ)) =
            s Set.univ := by
        rw [SignedMeasure.realIntegral_def,
          s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]; simp [measureReal_def]
      simpa only [hreal] using (tendstoSignedMeasureWeakly_def _ ws).mp hw_lim
        (BoundedContinuousFunction.const ℝ (1 : ℝ))
    have hGer_bdd (n : ℕ) (α : Fin (m n)) (ω : Ω n) : ‖G_er n α ω‖ ≤ 1 := by
      have h0 := norm_mul_inv_weightedRankOneSumErase_le
        (fun β ↦ ξ n β ω) (fun β ↦ y n β ω) 1 α hw_ne
      rw [Matrix.one_mul, abs_of_pos hw_pos] at h0
      exact h0.trans ((div_le_one hw_pos).mpr (Matrix.l2_opNorm_one_le.trans hw_ge1))
    have hGer_meas (n : ℕ) (α : Fin (m n)) : AEMeasurable (G_er n α) (P n) := by
      simpa [G_er] using aemeasurable_mul_inv_weightedRankOneSumErase
        (hξ_meas n) (hy_meas n) 1 w α
    have hG_tr_int (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
        Integrable (fun ω ↦ (K * G n ω).trace) (P n) :=
      (memLp_trace_mul_inv_weightedRankOneSum (hξ_meas n) (hy_meas n) K hw_ne).integrable
        one_le_two |>.congr (.of_forall fun ω ↦ by simp [G])
    have hGer_tr_memLp (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (α : Fin (m n)) : MemLp (fun ω ↦ (K * G_er n α ω).trace) 2 (P n) :=
      MemLp.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          (aemeasurable_mul_inv_weightedRankOneSumErase
            (hξ_meas n) (hy_meas n) K w α)).aestronglyMeasurable
        ((n + 1 : ℝ) * ‖K‖) (.of_forall fun ω ↦
          (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans (by
            have h2 := norm_mul_inv_weightedRankOneSumErase_le
              (fun b ↦ ξ n b ω) (fun b ↦ y n b ω) K α hw_ne
            rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; rw [abs_of_pos hw_pos] at h2
            exact mul_le_mul_of_nonneg_left
              (h2.trans (div_le_self (norm_nonneg K) hw_ge1)) (by positivity)))
    have hGer_ind (n : ℕ) (α : Fin (m n)) :
        IndepFun (G_er n α) (fun ω ↦ (ξ n α ω, y n α ω)) (P n) := by
      simpa [G_er] using indepFun_mul_inv_weightedRankOneSumErase
        (hξ_meas n) (hiξ n) (hy_meas n) (hiy n) (hξy n) 1 w α
    have hξ_ind_pair (n : ℕ) (α : Fin (m n)) :
        IndepFun (ξ n α) (fun ω ↦ (G_er n α ω, y n α ω)) (P n) := by
      have hbase := indepFun_fst_snd_erase (hξ_meas n) (hiξ n) (hy_meas n) (hiy n) (hξy n) α
      have hsum : Measurable (fun q : ∀ b : {b : Fin (m n) // b ≠ α}, ℝ × (Fin (n + 1) → ℝ) ↦
          ∑ b : {b : Fin (m n) // b ≠ α}, (q b).1 • Matrix.vecMulVec (q b).2 (q b).2) :=
        Measurable.of_eval_matrix _ fun i j ↦ by
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
          exact Finset.measurable_sum _ fun b _ ↦ by fun_prop
      have hshift : Measurable (fun S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
          S.map Complex.ofReal - w • 1) :=
        Measurable.of_eval_matrix _ fun _ _ ↦ by
          simp only [Matrix.sub_apply, Matrix.map_apply]
          exact (Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply).sub
            measurable_const
      refine (hbase.comp measurable_id (((TauCeti.measurable_matrix_inv.comp
        (hshift.comp hsum)).comp measurable_snd).prodMk measurable_fst)).congr
        EventuallyEq.rfl (.of_forall fun ω ↦ ?_)
      have hmat : (∑ b : {b : Fin (m n) // b ≠ α},
          ξ n b.1 ω • Matrix.vecMulVec (y n b.1 ω) (y n b.1 ω)) =
          weightedRankOneSumErase (fun b ↦ ξ n b ω) (fun b ↦ y n b ω) α := by
        ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, weightedRankOneSumErase_apply]
        exact (Finset.sum_subtype (Finset.univ.erase α)
          (fun b ↦ Finset.mem_erase.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_univ b⟩⟩)
          (fun b ↦ ξ n b ω * (y n b ω i * y n b ω j))).symm
      dsimp only [Function.comp_apply, G_er]; rw [hmat]
    have hq_norm (n : ℕ) (α : Fin (m n)) (ω : Ω n) :
        ‖q n α ω‖ ≤ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 := by
      have h1 := norm_dotProduct_mulVec_vecOfReal_le (G_er n α ω) (y n α ω) (y n α ω)
      have h2 := hGer_bdd n α ω
      nlinarith [norm_nonneg (WithLp.toLp 2 (y n α ω)), sq_nonneg ‖WithLp.toLp 2 (y n α ω)‖]
    have hp_norm (n : ℕ) (α β : Fin (m n)) (ω : Ω n) :
        ‖(n + 1 : ℂ) * p n α β ω‖ ≤ C_op * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 := by
      rw [norm_mul, hnorm_n1 n]
      have hQ : ‖Q_c n α‖ ≤ C_op / (n + 1 : ℝ) := (opNorm_map_ofReal_le _).trans (hCop n α)
      have hp1 : ‖p n α β ω‖ ≤ ‖Q_c n α * G_er n β ω‖ * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 := by
        simpa [sq, mul_assoc] using norm_dotProduct_mulVec_vecOfReal_le (Q_c n α * G_er n β ω)
          (y n β ω) (y n β ω)
      have hQG : ‖Q_c n α * G_er n β ω‖ ≤ C_op / (n + 1 : ℝ) :=
        (norm_mul_le _ _).trans ((mul_le_mul hQ (hGer_bdd n β ω) (norm_nonneg _)
          (by positivity)).trans_eq (mul_one _))
      have hpos : (0 : ℝ) < n + 1 := by positivity
      exact (mul_le_mul_of_nonneg_left
        (hp1.trans (mul_le_mul_of_nonneg_right hQG (sq_nonneg _))) hpos.le).trans_eq
        (by field_simp [hpos.ne'])
    have hy2_int (n : ℕ) (α : Fin (m n)) :
        Integrable (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2) (P n) :=
      (memLp_two_iff_integrable_sq_norm
        ((hy4 n α).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).aestronglyMeasurable).1
        ((hy4 n α).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    have hy4_int (n : ℕ) (α : Fin (m n)) :
        Integrable (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ ^ 4) (P n) :=
      (show MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) ((4 : ℕ) : ℝ≥0∞) (P n) by
        simpa using hy4 n α).integrable_norm_pow'
    have hm_y2 (n : ℕ) : Measurable (fun u : Fin (n + 1) → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 2) := by
      rw [show (fun u : Fin (n + 1) → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 2) = fun u ↦ ∑ i, u i ^ 2 from
        funext fun u ↦ norm_toLp_two_sq u]
      exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
    have hquad_meas (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (β : Fin (m n)) :
        AEMeasurable (fun ω ↦
          vecOfReal (y n β ω) ⬝ᵥ ((K * G_er n β ω) *ᵥ vecOfReal (y n β ω))) (P n) := by
      have hfn : Measurable (fun u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × (Fin (n + 1) → ℝ) ↦
          vecOfReal u.2 ⬝ᵥ ((K * u.1) *ᵥ vecOfReal u.2)) := by
        rw [show (fun u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × (Fin (n + 1) → ℝ) ↦
            vecOfReal u.2 ⬝ᵥ ((K * u.1) *ᵥ vecOfReal u.2)) =
            fun u ↦ ∑ i, ∑ j, ∑ k, (u.2 i : ℂ) * (K i k * u.1 k j * (u.2 j : ℂ)) from
          funext fun u ↦ by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, vecOfReal_apply,
              Finset.mul_sum, Finset.sum_mul]]
        refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
          Finset.measurable_sum _ fun k _ ↦ ?_
        exact (Complex.continuous_ofReal.measurable.comp
            ((measurable_pi_apply i).comp measurable_snd)).mul
          ((measurable_const.mul
            ((Matrix.measurable_apply (i := k) (j := j)).comp measurable_fst)).mul
            (Complex.continuous_ofReal.measurable.comp
              ((measurable_pi_apply j).comp measurable_snd)))
      exact hfn.comp_aemeasurable ((hGer_meas n β).prodMk (hy_meas n β))
    have hq_meas_pt (n : ℕ) (α : Fin (m n)) : AEMeasurable (q n α) (P n) := by
      simpa [q] using hquad_meas n 1 α
    have hp_meas_pt (n : ℕ) (α β : Fin (m n)) : AEMeasurable (p n α β) (P n) :=
      hquad_meas n (Q_c n α) β
    have hq_mean (n : ℕ) (α : Fin (m n)) :
        ∫ ω, q n α ω ∂(P n) = ∫ ω, (Q_c n α * G_er n α ω).trace ∂(P n) := by
      refine (indepFun_integral_dotProduct_mulVec_eq (hGer_meas n α)
        (.of_forall (hGer_bdd n α)) (hy4 n α) (hy4 n α)
        ((hGer_ind n α).comp measurable_id (measurable_snd.prodMk measurable_snd))).trans
        (integral_congr_ae (.of_forall fun ω ↦ ?_))
      dsimp only [Q_c]; rw [secondMomentMatrix_eq_crossMomentMatrix, Matrix.trace_mul_comm]
    have hp_mean (n : ℕ) (α β : Fin (m n)) :
        ∫ ω, p n α β ω ∂(P n) = ∫ ω, (Q_c n α * G_er n β ω * Q_c n β).trace ∂(P n) := by
      have hM_meas : AEMeasurable (fun ω ↦ Q_c n α * G_er n β ω) (P n) := by
        simpa [G_er] using aemeasurable_mul_inv_weightedRankOneSumErase
          (hξ_meas n) (hy_meas n) (Q_c n α) w β
      have hM_bdd : ∀ ω, ‖Q_c n α * G_er n β ω‖ ≤ ‖Q_c n α‖ := fun ω ↦
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hGer_bdd n β ω)
          (norm_nonneg _)).trans_eq (mul_one _))
      have hM_ind := (indepFun_mul_inv_weightedRankOneSumErase
        (hξ_meas n) (hiξ n) (hy_meas n) (hiy n) (hξy n) (Q_c n α) w β).comp measurable_id
        (measurable_snd.prodMk measurable_snd :
          Measurable (fun u : ℝ × (Fin (n + 1) → ℝ) ↦ (u.2, u.2)))
      refine (indepFun_integral_dotProduct_mulVec_eq hM_meas (.of_forall hM_bdd)
        (hy4 n β) (hy4 n β) hM_ind).trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
      dsimp only [Q_c]; simp_rw [secondMomentMatrix_eq_crossMomentMatrix]
    have hdiff_trace_le (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (β : Fin (m n)) (ω : Ω n) :
        ‖(K * (G n ω - G_er n β ω)).trace‖ ≤
          |ξ n β ω| * ‖K‖ * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 := by
      have h1 : ‖(K * (G n ω - G_er n β ω)).trace‖ ≤
          |ξ n β ω| * ‖K‖ * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 / w.im ^ 2 := by
        dsimp only [G, G_er]
        rw [weightedRankOneSum_eq_erase_add (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω) β]
        exact IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le
          (isHermitian_weightedRankOneSumErase _ _ β) K (ξ n β ω) (y n β ω) hw_ne
      exact h1.trans (div_le_self (by positivity) (by nlinarith))
    have hdiff_trace_mean_le (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (β : Fin (m n)) :
        ‖∫ ω, (K * (G n ω - G_er n β ω)).trace ∂(P n)‖ ≤
          (∫ ω, |ξ n β ω| ∂(P n)) * ‖K‖ * (∫ ω, ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 ∂(P n)) := by
      have hind_abs : IndepFun (fun ω ↦ |ξ n β ω|)
          (fun ω ↦ ‖WithLp.toLp 2 (y n β ω)‖ ^ 2) (P n) :=
        ((iIndepFun_pair_of_indepFun (hξ_meas n) (hiξ n) (hy_meas n) (hiy n)
          (hξy n)).2 β).comp measurable_norm (hm_y2 n)
      have hdom : Integrable (fun ω ↦ ‖K‖ * (|ξ n β ω| * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2)) (P n) :=
        (hind_abs.integrable_mul ((hξ2 n β).integrable one_le_two).norm (hy2_int n β)).const_mul _
      have hl1_int : Integrable (fun ω ↦ ‖(K * (G n ω - G_er n β ω)).trace‖) (P n) :=
        (((memLp_trace_mul_inv_weightedRankOneSum (hξ_meas n) (hy_meas n) K hw_ne).sub
          (hGer_tr_memLp n K β)).integrable one_le_two).norm.congr
          (.of_forall fun ω ↦ by simp [G, G_er, Matrix.mul_sub, Matrix.trace_sub])
      have h1 := (norm_integral_le_integral_norm _).trans (integral_mono hl1_int hdom
        fun ω ↦ (hdiff_trace_le n K β ω).trans_eq (by ring))
      rw [integral_const_mul, hind_abs.integral_fun_mul_eq_mul_integral
        ((hξ2 n β).integrable one_le_two).norm.aestronglyMeasurable
        (hy2_int n β).aestronglyMeasurable] at h1
      exact h1.trans_eq (by ring)
    have hxi_sq_le (n : ℕ) (β : Fin (m n)) (hm_pos : 0 < m n) :
        ∫ ω, ξ n β ω ^ 2 ∂(P n) ≤ (n + 1 : ℝ) * M₀ / (m n : ℝ) := by
      have hsum := hξ_sum n
      simp_rw [hξ_sq_eq n, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      rw [hξ_sq_eq n β]
      exact (le_div_iff₀' (Nat.cast_pos.mpr hm_pos : (0 : ℝ) < m n)).mpr hsum
    have hxi_l1_le (n : ℕ) (β : Fin (m n)) (hm_pos : 0 < m n) :
        ∫ ω, |ξ n β ω| ∂(P n) ≤ Real.sqrt ((n + 1 : ℝ) * M₀ / (m n : ℝ)) := by
      have h1 : (∫ ω, |ξ n β ω| ∂(P n)) ^ 2 ≤ ∫ ω, ξ n β ω ^ 2 ∂(P n) := by
        simpa [sq_abs] using integral_sq_ge_sq_integral_prob (hξ2 n β).norm
      exact Real.le_sqrt_of_sq_le (h1.trans (hxi_sq_le n β hm_pos))
    have hvar_Q := tendsto_integral_norm_trace_mul_inv_weightedRankOneSum_sub_mean_sq_zero
      hy hξ hξy ⟨C_op, hCop⟩ htr hw_ne
    have hq_var_sup : Tendsto (fun n ↦ ⨆ α : Fin (m n),
        ∫ ω, ‖q n α ω - ∫ ω', q n α ω' ∂(P n)‖ ^ 2 ∂(P n)) atTop (𝓝 0) := by
      have hdiff_var_sup : Tendsto (fun n ↦ ⨆ α : Fin (m n),
          ∫ ω, ‖(Q_c n α * (G n ω - G_er n α ω)).trace‖ ^ 2 ∂(P n)) atTop (𝓝 0) := by
        have hlim0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * (C_op ^ 2 * M₀ * C₄)) atTop (𝓝 0) :=
          by simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ))))).mul_const (C_op ^ 2 * M₀ * C₄)
        refine squeeze_zero' (.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _) ?_ hlim0
        filter_upwards [eventually_pos_m_of_avg_tendsto havg] with n hm_pos
        refine Real.iSup_le (fun α ↦ ?_) (by positivity)
        have hm_y4 : Measurable (fun u : Fin (n + 1) → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 4) := by
          rw [show (fun u : Fin (n + 1) → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 4) =
            fun u ↦ (‖WithLp.toLp 2 u‖ ^ 2) ^ 2 from funext fun _ ↦ by ring]
          exact (hm_y2 n).pow_const 2
        have hind_sq : IndepFun (fun ω ↦ ξ n α ω ^ 2)
            (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ ^ 4) (P n) :=
          ((iIndepFun_pair_of_indepFun (hξ_meas n) (hiξ n) (hy_meas n) (hiy n)
            (hξy n)).2 α).comp (measurable_id.pow_const 2) hm_y4
        have hξ2_int := (memLp_two_iff_integrable_sq (hξ2 n α).aestronglyMeasurable).1 (hξ2 n α)
        have hQ_op : ‖Q_c n α‖ ≤ C_op / (n + 1 : ℝ) := (opNorm_map_ofReal_le _).trans (hCop n α)
        have hlhs_int : Integrable (fun ω ↦
            ‖(Q_c n α * (G n ω - G_er n α ω)).trace‖ ^ 2) (P n) := by
          have hl1 :=
            memLp_trace_mul_inv_weightedRankOneSum (hξ_meas n) (hy_meas n) (Q_c n α) hw_ne
          have hsub : MemLp (fun ω ↦ (Q_c n α * (G n ω - G_er n α ω)).trace) 2 (P n) :=
            (hl1.sub (hGer_tr_memLp n (Q_c n α) α)).ae_eq (.of_forall fun ω ↦ by
              simp only [Pi.sub_apply, G, ← Matrix.trace_sub, ← Matrix.mul_sub])
          exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
        have hpt (ω : Ω n) : ‖(Q_c n α * (G n ω - G_er n α ω)).trace‖ ^ 2 ≤
            (C_op / (n + 1 : ℝ)) ^ 2 * (ξ n α ω ^ 2 * ‖WithLp.toLp 2 (y n α ω)‖ ^ 4) := by
          have h1 := (pow_le_pow_left₀ (norm_nonneg _) (hdiff_trace_le n (Q_c n α) α ω) 2).trans
            (pow_le_pow_left₀ (by positivity) (by gcongr :
              |ξ n α ω| * ‖Q_c n α‖ * ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ≤
                |ξ n α ω| * (C_op / (n + 1 : ℝ)) * ‖WithLp.toLp 2 (y n α ω)‖ ^ 2) 2)
          exact h1.trans_eq (by rw [mul_pow, mul_pow, sq_abs]; ring)
        have hm_ge1 : (1 : ℝ) ≤ m n := Nat.one_le_cast.mpr hm_pos
        have hn_pos' : (0 : ℝ) < n + 1 := by positivity
        have h1 := integral_mono hlhs_int
          ((hind_sq.integrable_mul hξ2_int (hy4_int n α)).const_mul ((C_op / (n + 1 : ℝ)) ^ 2)) hpt
        dsimp only [Pi.mul_apply] at h1
        rw [integral_const_mul, hind_sq.integral_fun_mul_eq_mul_integral
          hξ2_int.aestronglyMeasurable (hy4_int n α).aestronglyMeasurable] at h1
        have h2 : (C_op / (n + 1 : ℝ)) ^ 2 * ((∫ ω, ξ n α ω ^ 2 ∂(P n)) *
            ∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 4 ∂(P n)) ≤
            (C_op / (n + 1 : ℝ)) ^ 2 * (((n + 1 : ℝ) * M₀ / 1) * C₄) := by
          have h3 : (n + 1 : ℝ) * M₀ / (m n : ℝ) ≤ (n + 1 : ℝ) * M₀ / 1 := by gcongr
          gcongr
          · exact (hxi_sq_le n α hm_pos).trans h3
          · exact hC₄ n α
        exact (h1.trans h2).trans_eq (by field_simp [hn_pos'.ne'])
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ :=
        eventually_atTop.mp (hy.eventually_variance_le (by positivity : 0 < ε / 13))
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hvar_Q) (ε / 13) (by positivity)
      obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hdiff_var_sup) (ε / 13) (by positivity)
      refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      have h1 := hN₁ n ((le_max_left N₁ _).trans hn)
      have h2 := hN₂ n ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hn))
      have h3 := hN₃ n ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hn))
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at h2 h3
      refine (Real.iSup_le (fun α ↦ ?_) (by positivity)).trans_lt
        (by linarith : 2 * (ε / 13) + (2 * (ε / 13) + 8 * (ε / 13)) < ε)
      have hdecomp := indepFun_integral_norm_dotProduct_mulVec_sub_mean_sq_le
        (hGer_meas n α) (.of_forall (hGer_bdd n α)) (hy4 n α) (hy4 n α)
        ((hGer_ind n α).comp measurable_id (measurable_snd.prodMk measurable_snd))
        (by positivity : (0 : ℝ) ≤ ε / 13) fun D hD ↦ by simpa [hD] using h1 α D
      have htr_id (ω : Ω n) :
          (G_er n α ω *
              (crossMomentMatrix (P n) (y n α) (y n α)).map Complex.ofReal).trace =
            (Q_c n α * G_er n α ω).trace := by
        dsimp only [Q_c]; rw [secondMomentMatrix_eq_crossMomentMatrix, Matrix.trace_mul_comm]
      simp_rw [htr_id] at hdecomp
      have hsplit2 := norm_sub_mean_sq_le_of_approx
        (memLp_trace_mul_inv_weightedRankOneSum (hξ_meas n) (hy_meas n) (Q_c n α) hw_ne)
        (hGer_tr_memLp n (Q_c n α) α)
      have hdiff_eq : (fun ω ↦ ‖(Q_c n α * G n ω).trace - (Q_c n α * G_er n α ω).trace‖ ^ 2) =
          fun ω ↦ ‖(Q_c n α * (G n ω - G_er n α ω)).trace‖ ^ 2 := funext fun ω ↦ by
        simp [Matrix.mul_sub, Matrix.trace_sub]
      rw [hdiff_eq] at hsplit2
      have hle2 : ∫ ω, ‖(Q_c n α * G n ω).trace -
            ∫ ω', (Q_c n α * G n ω').trace ∂(P n)‖ ^ 2 ∂(P n) ≤
          ⨆ β : Fin (m n), ∫ ω, ‖(Q_c n β * G n ω).trace -
            ∫ ω', (Q_c n β * G n ω').trace ∂(P n)‖ ^ 2 ∂(P n) :=
        le_ciSup (Finite.bddAbove_range fun β : Fin (m n) ↦
          ∫ ω, ‖(Q_c n β * G n ω).trace - ∫ ω', (Q_c n β * G n ω').trace ∂(P n)‖ ^ 2 ∂(P n)) α
      have hle3 : ∫ ω, ‖(Q_c n α * (G n ω - G_er n α ω)).trace‖ ^ 2 ∂(P n) ≤
          ⨆ β : Fin (m n), ∫ ω, ‖(Q_c n β * (G n ω - G_er n β ω)).trace‖ ^ 2 ∂(P n) :=
        le_ciSup (Finite.bddAbove_range fun β : Fin (m n) ↦
          ∫ ω, ‖(Q_c n β * (G n ω - G_er n β ω)).trace‖ ^ 2 ∂(P n)) α
      have hq_sub : ∫ ω, ‖q n α ω - ∫ ω', q n α ω' ∂(P n)‖ ^ 2 ∂(P n) ≤
          2 * (ε / 13) + 2 * (∫ ω, ‖(Q_c n α * G n ω).trace -
            ∫ ω', (Q_c n α * G n ω').trace ∂(P n)‖ ^ 2 ∂(P n)) +
          8 * (∫ ω, ‖(Q_c n α * (G n ω - G_er n α ω)).trace‖ ^ 2 ∂(P n)) := by
        have h1' : ∫ ω, ‖q n α ω - ∫ ω', q n α ω' ∂(P n)‖ ^ 2 ∂(P n) ≤
            2 * (ε / 13) + ∫ ω, ‖(Q_c n α * G_er n α ω).trace -
              ∫ ω', (Q_c n α * G_er n α ω').trace ∂(P n)‖ ^ 2 ∂(P n) := by
          simpa only [q, mul_one, one_pow] using hdecomp
        exact h1'.trans (by linarith [hsplit2])
      linarith
    have hterm_div_int (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (β : Fin (m n)) :
        Integrable (fun ω ↦ (ξ n β ω : ℂ) *
          ((vecOfReal (y n β ω) ⬝ᵥ ((K * G_er n β ω) *ᵥ vecOfReal (y n β ω))) /
            (1 + (ξ n β ω : ℂ) * q n β ω))) (P n) := by
      have hind_abs : IndepFun (fun ω ↦ |ξ n β ω|)
          (fun ω ↦ ‖WithLp.toLp 2 (y n β ω)‖ ^ 2) (P n) :=
        ((iIndepFun_pair_of_indepFun (hξ_meas n) (hiξ n) (hy_meas n) (hiy n)
          (hξy n)).2 β).comp measurable_norm (hm_y2 n)
      have haesm : AEStronglyMeasurable (fun ω ↦ (ξ n β ω : ℂ) *
          ((vecOfReal (y n β ω) ⬝ᵥ ((K * G_er n β ω) *ᵥ vecOfReal (y n β ω))) /
            (1 + (ξ n β ω : ℂ) * q n β ω))) (P n) :=
        ((Complex.continuous_ofReal.measurable.comp_aemeasurable (hξ_meas n β)).mul
          ((hquad_meas n K β).div (aemeasurable_const.add
            ((Complex.continuous_ofReal.measurable.comp_aemeasurable (hξ_meas n β)).mul
              (hq_meas_pt n β))))).aestronglyMeasurable
      refine ((hind_abs.integrable_mul ((hξ2 n β).integrable one_le_two).norm
        (hy2_int n β)).const_mul ‖K‖).mono' haesm (.of_forall fun ω ↦ ?_)
      rw [norm_mul, Complex.norm_real]
      have h1 := IsHermitian.norm_dotProduct_mul_resolvent_div_one_add_le
        (isHermitian_weightedRankOneSumErase (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω) β)
        K (ξ n β ω) (y n β ω) hw_ne
      rw [abs_of_pos hw_pos] at h1
      have h2 := h1.trans (div_le_self (mul_nonneg (norm_nonneg _) (sq_nonneg _)) hw_ge1)
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq
        (by dsimp only [Pi.mul_apply]; ring)
    have hK_id : ∀ᶠ n in atTop, ∀ (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        w * (∫ ω, (K * G n ω).trace ∂(P n)) + K.trace =
          ((m n : ℂ)⁻¹) * ∑ β : Fin (m n), ((n + 1 : ℂ) * SignedMeasure.complexIntegral (ws_n n)
            (fun x : ℝ ↦ ∫ ω, (vecOfReal (y n β ω) ⬝ᵥ
              ((K * G_er n β ω) *ᵥ vecOfReal (y n β ω))) / (1 + (x : ℂ) * q n β ω) ∂(P n))) := by
      filter_upwards [eventually_pos_m_of_avg_tendsto havg] with n hm_pos K
      have hpt (ω : Ω n) : w * (K * G n ω).trace + K.trace =
          ∑ β : Fin (m n), (ξ n β ω : ℂ) *
            ((vecOfReal (y n β ω) ⬝ᵥ ((K * G_er n β ω) *ᵥ vecOfReal (y n β ω))) /
              (1 + (ξ n β ω : ℂ) * q n β ω)) := by
        have htr_id := trace_resolvent_identity
          (isHermitian_weightedRankOneSum (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω)) K hw_ne
        have hmap_w : (weightedRankOneSum (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω)).map
            Complex.ofReal = ∑ β : Fin (m n), (ξ n β ω : ℂ) •
              Matrix.vecMulVec (vecOfReal (y n β ω)) (vecOfReal (y n β ω)) := by
          ext i j; simp [weightedRankOneSum_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
        have hsum_tr : (K * G n ω *
            (weightedRankOneSum (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω)).map
              Complex.ofReal).trace =
            ∑ β : Fin (m n), (ξ n β ω : ℂ) *
              ((vecOfReal (y n β ω) ⬝ᵥ ((K * G_er n β ω) *ᵥ vecOfReal (y n β ω))) /
                (1 + (ξ n β ω : ℂ) * q n β ω)) := by
          rw [hmap_w, Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          refine congrArg ((ξ n β ω : ℂ) * ·) ?_
          have hsm : (vecOfReal (y n β ω) ⬝ᵥ ((K * G_er n β ω) *ᵥ vecOfReal (y n β ω))) /
              (1 + (ξ n β ω : ℂ) * q n β ω) =
              vecOfReal (y n β ω) ⬝ᵥ ((K * G n ω) *ᵥ vecOfReal (y n β ω)) := by
            dsimp only [q, G]
            rw [weightedRankOneSum_eq_erase_add (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω) β]
            exact (IsHermitian.dotProduct_mul_inv_map_ofReal_add_smul_vecMulVec
              (isHermitian_weightedRankOneSumErase (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω) β)
              K (ξ n β ω) (y n β ω) hw_ne).symm
          rw [hsm]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
            dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        dsimp only at htr_id; rw [hsum_tr] at htr_id; exact htr_id
      have hlhs_int : ∫ ω, (w * (K * G n ω).trace + K.trace) ∂(P n) =
          w * (∫ ω, (K * G n ω).trace ∂(P n)) + K.trace := by
        rw [integral_add ((hG_tr_int n K).const_mul w) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      rw [← hlhs_int]; simp_rw [hpt]; rw [integral_finsetSum _ fun β _ ↦ hterm_div_int n K β]
      have hm_ne : (m n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hn_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hscale : ((m n : ℂ)⁻¹) * ((n + 1 : ℂ) * (r n : ℂ)) = 1 := by
        dsimp only [r]; rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_add,
          Complex.ofReal_natCast, Complex.ofReal_one]; field_simp [hm_ne, hn_ne]
      symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hev := eval_tiltedWeightSignedMeasure_div_one_add (hr n) (hLp4 n) (hident n β) hw_ne
        (hGer_meas n β) (fun ω ↦ ⟨weightedRankOneSumErase (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω) β,
          isHermitian_weightedRankOneSumErase _ _ β, rfl⟩)
        (hy4 n β) (hξ_ind_pair n β) K
      dsimp only [q, ws_n]
      rw [← hev, ← mul_assoc ((n + 1 : ℂ)), ← mul_assoc, hscale, one_mul]
    have hf_n_id : ∀ᶠ n in atTop,
        w * f_n n + 1 = ((m n : ℂ)⁻¹) * ∑ α : Fin (m n),
          SignedMeasure.complexIntegral (ws_n n)
            (fun x : ℝ ↦ ∫ ω, q n α ω / (1 + (x : ℂ) * q n α ω) ∂(P n)) := by
      filter_upwards [hK_id] with n hK
      have h1 := hK 1
      have hf_n_eq : f_n n = ∫ ω, ((n + 1 : ℂ)⁻¹) * (G n ω).trace ∂(P n) :=
        integral_congr_ae (.of_forall fun ω ↦ by
          simpa [f_n, G] using resolventTransform_spectralMeasure_real
            (isHermitian_weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)) hw_ne)
      simp_rw [Matrix.one_mul] at h1
      rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h1
      rw [hf_n_eq, integral_const_mul]
      have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hlhs : w * (((n + 1 : ℂ)⁻¹) * ∫ ω, (G n ω).trace ∂(P n)) + 1 =
          ((n + 1 : ℂ)⁻¹) * (w * (∫ ω, (G n ω).trace ∂(P n)) + (n + 1 : ℂ)) := by field_simp [hn1]
      rw [hlhs, h1, ← mul_assoc, mul_comm ((n + 1 : ℂ)⁻¹) ((m n : ℂ)⁻¹), mul_assoc,
        Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun α _ ↦ ?_)
      simp only [q]; field_simp [hn1]
    have hf_na_id : ∀ᶠ n in atTop, ∀ α : Fin (m n),
        w * f_na n α + (Q_c n α).trace = ((m n : ℂ)⁻¹) * ∑ β : Fin (m n),
          ((n + 1 : ℂ) * SignedMeasure.complexIntegral (ws_n n)
            (fun x : ℝ ↦ ∫ ω, p n α β ω / (1 + (x : ℂ) * q n β ω) ∂(P n))) := by
      filter_upwards [hK_id] with n hK α; exact hK (Q_c n α)
    have hf_n_norm (n : ℕ) : ‖f_n n‖ ≤ 1 := by
      let s : Ω n → ℂ := fun ω ↦ resolventTransform
        ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).spectralMeasure
          (isHermitian_weightedRankOneSum _ _) : Measure ℝ) w
      have hs_bdd (ω : Ω n) : ‖s ω‖ ≤ 1 := by
        have hb := norm_resolventTransform_le
          (μ := ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).spectralMeasure
            (isHermitian_weightedRankOneSum _ _) : Measure ℝ)) hw_ne
        rw [probReal_univ, mul_one, abs_of_pos hw_pos] at hb
        exact hb.trans (inv_le_one_of_one_le₀ hw_ge1)
      have hs_meas : AEStronglyMeasurable s (P n) :=
        ((hG_tr_int n 1).const_mul ((n + 1 : ℂ)⁻¹)).aestronglyMeasurable.congr
          (.of_forall fun ω ↦ by
            simpa [s, G] using (resolventTransform_spectralMeasure_real
              (isHermitian_weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)) hw_ne).symm)
      exact (norm_integral_le_integral_norm s).trans
        ((integral_mono (Integrable.of_bound hs_meas 1 (.of_forall hs_bdd)).norm
          (integrable_const 1) hs_bdd).trans_eq (by simp))
    have hf_n_den (n : ℕ) (x : ℝ) :
        1 + (x : ℂ) * f_n n ≠ 0 ∧ ‖(1 + (x : ℂ) * f_n n)⁻¹‖ ≤ 2 + 4 * |x| := by
      simpa [f_n] using norm_inv_one_add_mul_mean_resolvent_le
        (fun ω ↦ isHermitian_weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω))
        (fun i j ↦ by
          simp_rw [weightedRankOneSum_apply]
          exact Finset.aemeasurable_fun_sum _ fun α _ ↦
            (hξ_meas n α).mul (((hy_meas n α).eval i).mul ((hy_meas n α).eval j)))
        hw_ge1 x
    have hq_den (n : ℕ) (α : Fin (m n)) (ω : Ω n) (x : ℝ) : 1 + (x : ℂ) * q n α ω ≠ 0 :=
      IsHermitian.one_add_mul_dotProduct_resolvent_ne_zero
        (isHermitian_weightedRankOneSumErase _ _ α) x (y n α ω) hw_ne
    have hq_div_bdd (n : ℕ) (α : Fin (m n)) (ω : Ω n) (x : ℝ) :
        ‖q n α ω / (1 + (x : ℂ) * q n α ω)‖ ≤ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 := by
      have h1 := IsHermitian.norm_dotProduct_mul_resolvent_div_one_add_le
        (isHermitian_weightedRankOneSumErase (fun β ↦ ξ n β ω) (fun β ↦ y n β ω) α)
        1 x (y n α ω) hw_ne
      rw [Matrix.one_mul, norm_one, one_mul, abs_of_pos hw_pos] at h1
      exact h1.trans (div_le_self (sq_nonneg _) hw_ge1)
    have hp_div_bdd (n : ℕ) (α β : Fin (m n)) (ω : Ω n) (x : ℝ) :
        ‖(n + 1 : ℂ) * (p n α β ω / (1 + (x : ℂ) * q n β ω))‖ ≤
          C_op * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 := by
      have h1 := IsHermitian.norm_dotProduct_mul_resolvent_div_one_add_le
        (isHermitian_weightedRankOneSumErase (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω) β)
        (Q_c n α) x (y n β ω) hw_ne
      rw [abs_of_pos hw_pos] at h1; rw [norm_mul, hnorm_n1 n]
      have hQ : ‖Q_c n α‖ ≤ C_op / (n + 1 : ℝ) := (opNorm_map_ofReal_le _).trans (hCop n α)
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have h2 := mul_le_mul_of_nonneg_left
        (h1.trans (div_le_self (by positivity) hw_ge1)) hpos.le
      have h3 : (n + 1 : ℝ) * (‖Q_c n α‖ * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2) ≤
          (n + 1 : ℝ) * ((C_op / (n + 1 : ℝ)) * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2) := by gcongr
      exact (h2.trans h3).trans_eq (by field_simp [hpos.ne'])
    have hsqrt_rescale {n : ℕ} (hm_pos : 0 < m n) :
        Real.sqrt ((n + 1 : ℝ) * M₀ / (m n : ℝ)) =
          (n + 1 : ℝ) * Real.sqrt (M₀ / ((n + 1 : ℝ) * (m n : ℝ))) := by
      have hm_pos' : (0 : ℝ) < m n := Nat.cast_pos.mpr hm_pos
      have hn_pos' : (0 : ℝ) < n + 1 := by positivity
      have hid : (n + 1 : ℝ) * M₀ / (m n : ℝ) =
          (n + 1 : ℝ) ^ 2 * (M₀ / ((n + 1 : ℝ) * (m n : ℝ))) := by
        field_simp [hm_pos'.ne', hn_pos'.ne']
      rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos'.le]
    let ε_tr (n : ℕ) : ℝ := ⨆ α : Fin (m n), |(secondMomentMatrix (P n) (y n α)).trace - 1|
    let v_q (n : ℕ) : ℝ := ⨆ α : Fin (m n), ∫ ω, ‖q n α ω - ∫ ω', q n α ω' ∂(P n)‖ ^ 2 ∂(P n)
    let ε_q (n : ℕ) : ℝ :=
      if 0 < m n then 2 * C_op * Real.sqrt (M₀ / ((n + 1 : ℝ) * (m n : ℝ))) else 0
    let ε_p (n : ℕ) : ℝ :=
      (if 0 < m n then 2 * C_op ^ 2 * Real.sqrt (M₀ / ((n + 1 : ℝ) * (m n : ℝ))) else 0) +
        C_op * (Real.sqrt (n + 1 : ℝ) *
          (((m n : ℝ)⁻¹ • ∑ β : Fin (m n), secondMomentMatrix (P n) (y n β)) -
            ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm)
    have hε_q_tend : Tendsto ε_q atTop (𝓝 0) := by
      have hrad : Tendsto (fun n : ℕ ↦ M₀ / ((n + 1 : ℝ) * (m n : ℝ))) atTop (𝓝 0) := by
        refine squeeze_zero' (.of_forall fun _ ↦ by positivity)
          (g := fun n : ℕ ↦ M₀ * ((n + 1 : ℝ))⁻¹) ?_
          (by simpa using (tendsto_const_nhds (x := M₀)).mul (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
        filter_upwards [eventually_pos_m_of_avg_tendsto havg] with n hm_pos
        have hm1 : (1 : ℝ) ≤ m n := Nat.one_le_cast.mpr hm_pos
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ hn_pos (le_mul_of_one_le_right hn_pos.le hm1)) hM₀_nn
      have hlim := (tendsto_const_nhds (x := 2 * C_op)).mul hrad.sqrt
      rw [Real.sqrt_zero, mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_pos_m_of_avg_tendsto havg] with n hm_pos; simp [ε_q, hm_pos]
    have hε_p_tend : Tendsto ε_p atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ if 0 < m n then
          2 * C_op ^ 2 * Real.sqrt (M₀ / ((n + 1 : ℝ) * (m n : ℝ))) else 0) atTop (𝓝 0) := by
        have hmul := (tendsto_const_nhds (x := C_op)).mul hε_q_tend
        rw [mul_zero] at hmul
        refine hmul.congr fun n ↦ ?_
        dsimp only [ε_q]; split_ifs <;> ring
      simpa using h1.add ((tendsto_const_nhds (x := C_op)).mul havg)
    have htr_err (n : ℕ) (α : Fin (m n)) : ‖1 - (Q_c n α).trace‖ ≤ ε_tr n := by
      have hq_tr : (Q_c n α).trace = ((secondMomentMatrix (P n) (y n α)).trace : ℂ) := by
        simp [Q_c, Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
      rw [hq_tr, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      exact le_ciSup (Finite.bddAbove_range fun γ : Fin (m n) ↦
        |(secondMomentMatrix (P n) (y n γ)).trace - 1|) α
    have hy2_ev_le : ∀ᶠ n in atTop, ∀ β : Fin (m n),
        ∫ ω, ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 ∂(P n) ≤ 2 := by
      filter_upwards [htr.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n htr1 β
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at htr1
      have htr_le : |(secondMomentMatrix (P n) (y n β)).trace - 1| ≤ ε_tr n :=
        le_ciSup (Finite.bddAbove_range fun γ : Fin (m n) ↦
          |(secondMomentMatrix (P n) (y n γ)).trace - 1|) β
      rw [← trace_secondMomentMatrix_eq ((hy4 n β).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))]
      have hdiff : |(secondMomentMatrix (P n) (y n β)).trace - 1| < 1 := htr_le.trans_lt htr1
      have htr_lt : (secondMomentMatrix (P n) (y n β)).trace < 2 := by
        linarith [(abs_lt.mp hdiff).2]
      exact htr_lt.le
    have hq_mean_err : ∀ᶠ n in atTop, ∀ α : Fin (m n),
        ‖(∫ ω, q n α ω ∂(P n)) - f_na n α‖ ≤ ε_q n := by
      filter_upwards [eventually_pos_m_of_avg_tendsto havg, hy2_ev_le] with n hm_pos hy2_le α
      rw [hq_mean n α]
      have hsub : (∫ ω, (Q_c n α * G_er n α ω).trace ∂(P n)) - f_na n α =
          -∫ ω, (Q_c n α * (G n ω - G_er n α ω)).trace ∂(P n) := by
        dsimp only [f_na]
        rw [← integral_sub ((hGer_tr_memLp n (Q_c n α) α).integrable one_le_two)
          (hG_tr_int n (Q_c n α)), ← integral_neg]
        exact integral_congr_ae (.of_forall fun ω ↦ by simp [Matrix.mul_sub, Matrix.trace_sub])
      rw [hsub, norm_neg]
      have hQ_op : ‖Q_c n α‖ ≤ C_op / (n + 1 : ℝ) := (opNorm_map_ofReal_le _).trans (hCop n α)
      have hy2_a := hy2_le α; have hn_pos' : (0 : ℝ) < n + 1 := by positivity
      calc
        ‖∫ ω, (Q_c n α * (G n ω - G_er n α ω)).trace ∂(P n)‖
            ≤ (∫ ω, |ξ n α ω| ∂(P n)) * ‖Q_c n α‖ *
                (∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ∂(P n)) :=
          hdiff_trace_mean_le n (Q_c n α) α
        _ ≤ Real.sqrt ((n + 1 : ℝ) * M₀ / (m n : ℝ)) * (C_op / (n + 1 : ℝ)) * 2 := by
          gcongr; exact hxi_l1_le n α hm_pos
        _ = ε_q n := by
          simp only [ε_q, hm_pos, ↓reduceIte, hsqrt_rescale hm_pos]; field_simp [hn_pos'.ne']
    have hp_avg_err : ∀ᶠ n in atTop, ∀ α : Fin (m n),
        ‖((m n : ℂ)⁻¹) * ∑ β : Fin (m n), (n + 1 : ℂ) * (∫ ω, p n α β ω ∂(P n)) -
          f_na n α‖ ≤ ε_p n := by
      filter_upwards [eventually_pos_m_of_avg_tendsto havg, hy2_ev_le] with n hm_pos hy2_le α
      have hm_pos' : (0 : ℝ) < m n := Nat.cast_pos.mpr hm_pos
      have hn_pos' : (0 : ℝ) < n + 1 := by positivity
      have hm_ne : (m n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hn_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hterm_diff (β : Fin (m n)) :
          ‖(n + 1 : ℂ) * (∫ ω, p n α β ω ∂(P n)) -
            ∫ ω, (Q_c n α * G n ω * ((n + 1 : ℂ) • Q_c n β)).trace ∂(P n)‖ ≤
            2 * C_op ^ 2 * Real.sqrt (M₀ / ((n + 1 : ℝ) * (m n : ℝ))) := by
        rw [hp_mean n α β]; have hy2_b := hy2_le β
        have hl1 : Integrable (fun ω ↦ (Q_c n α * G_er n β ω * Q_c n β).trace) (P n) :=
          ((hGer_tr_memLp n (Q_c n β * Q_c n α) β).integrable one_le_two).congr (.of_forall
            fun ω ↦ by dsimp only; rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Q_c n β)])
        have hl2 : Integrable
            (fun ω ↦ (Q_c n α * G n ω * ((n + 1 : ℂ) • Q_c n β)).trace) (P n) :=
          (hG_tr_int n ((n + 1 : ℂ) • (Q_c n β * Q_c n α))).congr (.of_forall fun ω ↦ by
            dsimp only; rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc,
              Matrix.trace_mul_comm (Q_c n β), ← Matrix.trace_smul, ← Matrix.mul_smul,
              Matrix.mul_assoc])
        have hsub :
            (n + 1 : ℂ) * (∫ ω, (Q_c n α * G_er n β ω * Q_c n β).trace ∂(P n)) -
              ∫ ω, (Q_c n α * G n ω * ((n + 1 : ℂ) • Q_c n β)).trace ∂(P n) =
            -((n + 1 : ℂ) *
              ∫ ω, ((Q_c n β * Q_c n α) * (G n ω - G_er n β ω)).trace ∂(P n)) := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hl1.const_mul _) hl2,
            ← integral_neg]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp only
          rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            Matrix.trace_mul_comm (Q_c n α * G_er n β ω),
            Matrix.trace_mul_comm (Q_c n α * G n ω), ← Matrix.mul_assoc, ← Matrix.mul_assoc]; ring
        rw [hsub, norm_neg, norm_mul, hnorm_n1 n]
        have hQQ : ‖Q_c n β * Q_c n α‖ ≤ (C_op / (n + 1 : ℝ)) ^ 2 :=
          (norm_mul_le _ _).trans ((mul_le_mul ((opNorm_map_ofReal_le _).trans (hCop n β))
            ((opNorm_map_ofReal_le _).trans (hCop n α)) (norm_nonneg _)
            (by positivity)).trans_eq (sq _).symm)
        have h1 := mul_le_mul_of_nonneg_left
          (hdiff_trace_mean_le n (Q_c n β * Q_c n α) β) hn_pos'.le
        have h2 : (∫ ω, |ξ n β ω| ∂(P n)) * ‖Q_c n β * Q_c n α‖ *
            (∫ ω, ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 ∂(P n)) ≤
            Real.sqrt ((n + 1 : ℝ) * M₀ / (m n : ℝ)) * (C_op / (n + 1 : ℝ)) ^ 2 * 2 := by
          gcongr; exact hxi_l1_le n β hm_pos
        refine (h1.trans (mul_le_mul_of_nonneg_left h2 hn_pos'.le)).trans_eq ?_
        rw [hsqrt_rescale hm_pos]; field_simp [hn_pos'.ne']
      let B_n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        ((m n : ℝ)⁻¹ • ∑ β : Fin (m n), secondMomentMatrix (P n) (y n β)) -
          ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      have hB_int : Integrable (fun ω ↦
          (Q_c n α * G n ω * (((n + 1 : ℝ) • B_n).map Complex.ofReal)).trace) (P n) :=
        (hG_tr_int n ((((n + 1 : ℝ) • B_n).map Complex.ofReal) * Q_c n α)).congr
          (.of_forall fun ω ↦ by dsimp only; rw [Matrix.mul_assoc, Matrix.trace_mul_comm])
      have havg_eq :
          ((m n : ℂ)⁻¹) * ∑ β : Fin (m n),
              ∫ ω, (Q_c n α * G n ω * ((n + 1 : ℂ) • Q_c n β)).trace ∂(P n) =
            f_na n α +
              ∫ ω, (Q_c n α * G n ω * (((n + 1 : ℝ) • B_n).map Complex.ofReal)).trace ∂(P n) :=
        secondMoment_avg_trace_integral_eq hm_ne hn_ne (G n) (y n) (Q_c n) (fun _ ↦ rfl)
          (hG_tr_int n) α
      have hB_le :
          ‖∫ ω, (Q_c n α * G n ω * (((n + 1 : ℝ) • B_n).map Complex.ofReal)).trace ∂(P n)‖ ≤
            C_op * (Real.sqrt (n + 1 : ℝ) * B_n.matrixFrobNorm) := by
        refine (norm_integral_le_integral_norm _).trans ((integral_mono hB_int.norm
          (integrable_const (C_op * (Real.sqrt (n + 1 : ℝ) * B_n.matrixFrobNorm)))
          fun ω ↦ ?_).trans_eq (by simp))
        have h1 := norm_trace_mul_mul_map_ofReal_le (secondMomentMatrix (P n) (y n α))
          (G n ω) ((n + 1 : ℝ) • B_n)
        have h0 : ‖G n ω‖ ≤ |w.im|⁻¹ := (isHermitian_weightedRankOneSum
          (fun γ ↦ ξ n γ ω) (fun γ ↦ y n γ ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hw_ne
        rw [abs_of_pos hw_pos] at h0
        have hG_bdd : ‖G n ω‖ ≤ 1 := h0.trans (inv_le_one_of_one_le₀ hw_ge1)
        have h2 : ‖secondMomentMatrix (P n) (y n α)‖ * Real.sqrt (n + 1 : ℝ) * ‖G n ω‖ *
            ((n + 1 : ℝ) • B_n).matrixFrobNorm ≤
            (C_op / (n + 1 : ℝ)) * Real.sqrt (n + 1 : ℝ) * 1 *
              ((n + 1 : ℝ) * B_n.matrixFrobNorm) := by
          rw [Matrix.matrixFrobNorm_smul, Real.norm_eq_abs, abs_of_pos hn_pos']
          refine mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (hCop n α) (Real.sqrt_nonneg _))
            hG_bdd (norm_nonneg _) (by positivity))
            (mul_nonneg hn_pos'.le (Matrix.matrixFrobNorm_nonneg _))
        rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h1
        exact (h1.trans h2).trans_eq (by field_simp [hn_pos'.ne'])
      have hsplit :
          ((m n : ℂ)⁻¹) * ∑ β : Fin (m n), (n + 1 : ℂ) * (∫ ω, p n α β ω ∂(P n)) - f_na n α =
            ((m n : ℂ)⁻¹) * ∑ β : Fin (m n), ((n + 1 : ℂ) * (∫ ω, p n α β ω ∂(P n)) -
              ∫ ω, (Q_c n α * G n ω * ((n + 1 : ℂ) • Q_c n β)).trace ∂(P n)) +
            ∫ ω, (Q_c n α * G n ω * (((n + 1 : ℝ) • B_n).map Complex.ofReal)).trace ∂(P n) := by
        rw [Finset.sum_sub_distrib, mul_sub, havg_eq]; ring
      rw [hsplit]; refine (norm_add_le _ _).trans ?_
      have hsum_le : ‖∑ β : Fin (m n), ((n + 1 : ℂ) * (∫ ω, p n α β ω ∂(P n)) -
            ∫ ω, (Q_c n α * G n ω * ((n + 1 : ℂ) • Q_c n β)).trace ∂(P n))‖ ≤
          (m n : ℝ) * (2 * C_op ^ 2 * Real.sqrt (M₀ / ((n + 1 : ℝ) * (m n : ℝ)))) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ ↦ hterm_diff β).trans_eq
          (by simp [nsmul_eq_mul]))
      have hfirst :
          ‖((m n : ℂ)⁻¹) * ∑ β : Fin (m n), ((n + 1 : ℂ) * (∫ ω, p n α β ω ∂(P n)) -
              ∫ ω, (Q_c n α * G n ω * ((n + 1 : ℂ) • Q_c n β)).trace ∂(P n))‖ ≤
            2 * C_op ^ 2 * Real.sqrt (M₀ / ((n + 1 : ℝ) * (m n : ℝ))) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
          (inv_mul_cancel_left₀ hm_pos'.ne' _)
      simp only [ε_p, hm_pos, ↓reduceIte]
      exact add_le_add hfirst hB_le
    have hy2_lp2 (n : ℕ) (β : Fin (m n)) :
        MemLp (fun ω ↦ ‖WithLp.toLp 2 (y n β ω)‖ ^ 2) 2 (P n) :=
      memLp_two_sq_of_integrable_pow_four (hy4 n β).aestronglyMeasurable.norm (hy4_int n β)
    have hvq_nn (n : ℕ) : 0 ≤ v_q n :=
      Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hq_circ_y2 (n : ℕ) (β : Fin (m n)) :
        ∫ ω, ‖q n β ω - ∫ ω', q n β ω' ∂(P n)‖ * ‖WithLp.toLp 2 (y n β ω)‖ ^ 2 ∂(P n) ≤
          Real.sqrt C₄ * Real.sqrt (v_q n) :=
      integral_norm_sub_mean_mul_sq_le hC₄_nn (hvq_nn n)
        (memLp_two_of_norm_le_sq (hq_meas_pt n β) (hy4_int n β) (hq_norm n β))
        (hy2_lp2 n β)
        (le_ciSup
          (f := fun γ ↦ ∫ ω, ‖q n γ ω - ∫ ω', q n γ ω' ∂(P n)‖ ^ 2 ∂(P n))
          (Finite.bddAbove_range _) β)
        (by
          rw [show (fun ω ↦ (‖WithLp.toLp 2 (y n β ω)‖ ^ 2) ^ 2) =
            fun ω ↦ ‖WithLp.toLp 2 (y n β ω)‖ ^ 4 from funext fun _ ↦ by rw [← pow_mul]]
          exact hC₄ n β)
    have hεq_nn (n : ℕ) : 0 ≤ ε_q n := by
      dsimp only [ε_q]; split_ifs
      · exact mul_nonneg (mul_nonneg zero_le_two hCop_nn) (Real.sqrt_nonneg _)
      · exact le_rfl
    have hεp_nn (n : ℕ) : 0 ≤ ε_p n := by
      dsimp only [ε_p]
      refine add_nonneg ?_ (mul_nonneg hCop_nn (mul_nonneg (Real.sqrt_nonneg _)
        (Matrix.matrixFrobNorm_nonneg _)))
      split_ifs
      · exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg C_op)) (Real.sqrt_nonneg _)
      · exact le_rfl
    refine contraction_limit_of_approx_stieltjes (C₄ := C₄)
      (fun u hu ↦ pasturStieltjes_eq_of_isSignedWeightLimitMeasure hws hu)
      hM₁_nn hCop_nn htv_mom hws_univ_tend (fun u hu_im hu_bnd ↦ ?_)
      hw_ge1 hw_pos hw_ne hw (eventually_pos_m_of_avg_tendsto havg) hf_n_norm hf_n_den
      (fun n ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) hεq_nn hεp_nn
      htr hε_q_tend hε_p_tend hq_var_sup
      hf_n_id hf_na_id htr_err hq_mean_err hp_avg_err ?_ ?_
    · have hcont : Continuous (fun x : ℝ ↦ (1 + (x : ℂ) * u)⁻¹) :=
        Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          fun x ↦ (hu_bnd x).1
      let g_re : BoundedContinuousFunction ℝ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : ℝ ↦ ((1 + (x : ℂ) * u)⁻¹).re) (Complex.continuous_re.comp hcont)
          (‖u‖ / u.im) fun x ↦ by
            rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hu_bnd x).2
      let g_im : BoundedContinuousFunction ℝ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : ℝ ↦ ((1 + (x : ℂ) * u)⁻¹).im) (Complex.continuous_im.comp hcont)
          (‖u‖ / u.im) fun x ↦ by
            rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (hu_bnd x).2
      have heq_f : (fun x : ℝ ↦ (1 + (x : ℂ) * u)⁻¹) =
          fun x : ℝ ↦ (g_re x : ℂ) + Complex.I * (g_im x : ℂ) := by
        ext x; dsimp only [g_re, g_im, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        rw [mul_comm Complex.I, Complex.re_add_im]
      simpa only [ws_n, heq_f] using
        tendsto_complexIntegral_tiltedWeightSignedMeasure P r ξ₀ ws hw_lim g_re g_im
    · filter_upwards [hq_mean_err, hy2_ev_le] with n hq_err hy2_le β
      have h1 := stieltjes_diff_bound hM₁_nn hC₄_nn zero_le_one (hvq_nn n) (hεq_nn n)
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
        (htv_mom n) (hq_meas_pt n β) (hq_meas_pt n β) (hy2_lp2 n β)
        (fun _ ↦ sq_nonneg _) (hy2_le β) (hq_norm n β)
        (fun ω ↦ (hq_norm n β ω).trans_eq (one_mul _).symm) (hq_den n β)
        (fun ω x ↦ (hq_div_bdd n β ω x).trans_eq (one_mul _).symm)
        (hf_n_den n) (hq_err β)
        (le_ciSup (Finite.bddAbove_range fun γ : Fin (m n) ↦ ‖f_na n γ - f_n n‖) β)
        (hq_circ_y2 n β)
      dsimp only [ws_n, f_n, r] at h1; linarith
    · filter_upwards [hq_mean_err, hy2_ev_le] with n hq_err hy2_le α β
      have h1 := stieltjes_diff_bound hM₁_nn hC₄_nn hCop_nn (hvq_nn n) (hεq_nn n)
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
        (htv_mom n) (hq_meas_pt n β) (aemeasurable_const.mul (hp_meas_pt n α β))
        (hy2_lp2 n β) (fun _ ↦ sq_nonneg _) (hy2_le β) (hq_norm n β) (hp_norm n α β)
        (hq_den n β)
        (fun ω x ↦ by dsimp only [Pi.mul_apply]; rw [mul_div_assoc]; exact hp_div_bdd n α β ω x)
        (hf_n_den n) (hq_err β)
        (le_ciSup (Finite.bddAbove_range fun γ : Fin (m n) ↦ ‖f_na n γ - f_n n‖) β)
        (hq_circ_y2 n β)
      dsimp only [Pi.mul_apply, ws_n, f_n, r] at h1
      simp_rw [mul_div_assoc, integral_const_mul] at h1
      rw [SignedMeasure.complexIntegral_const_mul] at h1; exact h1⟩

/-- **Lemma 2.3**: under the hypotheses of Theorem 1.2, the expected empirical Stieltjes
transform of `weightedRankOneSum (ξ n) (y n)` converges at every `z : ℂ` with `z.im ≠ 0` to
`resolventTransform μ z`, where `μ = weightedSampleStieltjesMeasure (ws Set.univ) |ws|`. -/
theorem tendsto_integral_resolventTransform_weightedRankOneSum
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hy : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws)
    (hξy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ y n α ω) (P n))
    (hop : ∃ C_op : ℝ, ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_op / (n + 1 : ℝ))
    (htr : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0))
    (havg : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) *
      (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) -
        ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm)
      atTop (𝓝 0))
    {z : ℂ} (hz : z.im ≠ 0) :
    let μ := weightedSampleStieltjesMeasure (ws Set.univ)
      (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|))
    Tendsto (fun n ↦ ∫ ω, resolventTransform
      ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).spectralMeasure
        (isHermitian_weightedRankOneSum _ _) : Measure ℝ) z ∂(P n))
      atTop (𝓝 (resolventTransform μ z)) := by
  obtain ⟨_, _, hξ2, _, _⟩ := sum_integral_xi_sq_le hξ
  obtain ⟨_, hy4, _⟩ := (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hy
  exact tendsto_integral_resolventTransform_spectralMeasure_of_high_im
    (fun n ω ↦ isHermitian_weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω))
    (fun n i j ↦ by
      simp_rw [weightedRankOneSum_apply]
      exact Finset.aemeasurable_fun_sum _ fun α _ ↦
        (hξ2 n α).aemeasurable.mul
          (((aemeasurable_of_memLp_toLp (hy4 n α)).eval i).mul
            ((aemeasurable_of_memLp_toLp (hy4 n α)).eval j)))
    (tendsto_integral_resolventTransform_weightedRankOneSum_of_high_im hy hξ hξy hop htr havg) hz

/-- **Theorem 1.2 (`Eq. (1.11)`)**: under Assumptions 1 and 2, the empirical
spectral measures of `L_n = ∑_{α=1}^{m_n} ξ_{n,α} y_{n,α} y_{n,α}ᵀ` converge weakly in
probability to the deterministic Pastur–Stieltjes probability law `μ`, whose Stieltjes transform
solves `z f(z) = -1 + f(z) ∫ (1 + ξ f(z))⁻¹ dws(ξ)` off `ℝ`. -/
theorem tendstoWeaklyInProb_weightedRankOneSum
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hy : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws)
    (hξy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ y n α ω) (P n))
    (hop : ∃ C_op : ℝ, ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_op / (n + 1 : ℝ))
    (htr : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0))
    (havg : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) *
      (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) -
        ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm)
      atTop (𝓝 0)) :
    let μ := weightedSampleStieltjesMeasure (ws Set.univ)
      (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|))
    TendstoWeaklyInProb P
      (fun n ω ↦ (weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).spectralMeasure
        (isHermitian_weightedRankOneSum _ _))
      ⟨μ, inferInstance⟩ ∧
    (∀ z : ℂ, z.im ≠ 0 →
      z * resolventTransform μ z = -1 + resolventTransform μ z *
        SignedMeasure.complexIntegral ws
          (fun x ↦ (1 + (x : ℂ) * resolventTransform μ z)⁻¹)) := by
  intro μ
  have hws : IsSignedWeightLimitMeasure ws := hξ.isSignedWeightLimitMeasure
  have hμ_prob : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  obtain ⟨_, hident, hLp4, _, _, _⟩ := (hasSignedWeightLimit_def P m ξ ξ₀ ws).mp hξ
  obtain ⟨_, hy4, _⟩ := (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hy
  have hξ_meas (n : ℕ) (α : Fin (m n)) : AEMeasurable (ξ n α) (P n) :=
    ((hident n α).memLp_iff.mpr (hLp4 n)).aemeasurable
  have hy_meas (n : ℕ) (α : Fin (m n)) : AEMeasurable (y n α) (P n) :=
    aemeasurable_of_memLp_toLp (hy4 n α)
  have hmeas_M (n : ℕ) (i j : Fin (n + 1)) :
      AEMeasurable
        (fun ω ↦ weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω) i j) (P n) := by
    simp_rw [weightedRankOneSum_apply]
    exact Finset.aemeasurable_fun_sum _ fun α _ ↦
      (hξ_meas n α).mul (((hy_meas n α).eval i).mul ((hy_meas n α).eval j))
  refine ⟨?_, fun z hz ↦ pasturStieltjes_eq_of_isSignedWeightLimitMeasure hws hz⟩
  have hmaster := tendstoWeaklyInProb_spectralMeasure_of_high_im_and_var
    (fun n ω ↦ isHermitian_weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω))
    hmeas_M ⟨1, zero_lt_one, fun z hz ↦
      tendsto_integral_resolventTransform_weightedRankOneSum hy hξ hξy hop htr havg
        (zero_lt_one.trans hz).ne'⟩
    fun z hz ↦ by
      refine ((tendsto_integral_norm_trace_weightedRankOneSum_sub_mean_sq_zero hy hξ hξy htr
        hz.ne').congr fun n ↦ integral_congr_ae (.of_forall fun ω ↦ ?_))
      dsimp only
      simp_rw [resolventTransform_spectralMeasure_real
        (isHermitian_weightedRankOneSum _ _) hz.ne',
        Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  exact hmaster.2.2.2

end MainTheorem

end Papers.arxiv_2103_03204
