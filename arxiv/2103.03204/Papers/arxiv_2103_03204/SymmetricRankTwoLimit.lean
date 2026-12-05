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

public import Papers.arxiv_2103_03204.StieltjesAsymptotics

import Mathlib.Probability.Independence.Integration

/-!
# Self-Averaging Variance and Leave-One-Out Concentration for Symmetric Rank-Two Ensembles

This module formalizes the deterministic matrix/Stieltjes estimates, self-averaging resolvent
trace variance bounds, and leave-one-out quadratic-form concentration for symmetric rank-two
random matrices
`A_n = ∑_{α=1}^{m_n} ξ_{n,α} (y_{n,α} x_{n,α}ᵀ + x_{n,α} y_{n,α}ᵀ)`.

## Main declarations

* `Papers.«arxiv-2103.03204».tendsto_integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_zero`:
  vanishing variance of the normalized empirical Stieltjes transform `(n + 1)⁻¹ Tr G_n(z)` off `ℝ`.
* `tendsto_integral_norm_trace_mul_inv_symmetricRankTwoSum_sub_mean_sq_zero`:
  vanishing variance of weighted traces `Tr(Q_n G_n(z))` when `‖Q_n‖_{op} = O(n⁻¹)`.
* `Papers.«arxiv-2103.03204».tendsto_sup_integral_norm_quad_sub_trace_sq`: uniform leave-one-out
  `L²` concentration of `(u_β, G_n^{(β)} v_β)` around `E[Tr(Q^{vuβ} G_n)]`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): Theorem `\ref{t:Ag}`,
  `\eqref{eq:A}`, `\eqref{ranktwo}`, `\eqref{fn_1}`, `\eqref{xy}`, `\eqref{zfn_1}`, `\eqref{rnad}`,
  `\eqref{zfnxa}`.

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

/-! ### 1. Deterministic matrix, trace, and rational Stieltjes helpers -/

section DeterministicHelpers

/-- Trace bound `‖Tr(Q_ℂ M)‖ ≤ C_Q * ‖M‖` when `‖Q‖ ≤ C_Q / (n + 1)`. -/
theorem norm_trace_map_ofReal_mul_le {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {C_Q : ℝ} (hQ : ‖Q‖ ≤ C_Q / (n + 1 : ℝ)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ‖(Q.map Complex.ofReal * M).trace‖ ≤ C_Q * ‖M‖ := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h1 := (Matrix.norm_trace_le_card_mul_l2_opNorm (Q.map Complex.ofReal * M)).trans
    (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ M).trans (mul_le_mul_of_nonneg_right
        ((opNorm_map_ofReal_le Q).trans hQ) (norm_nonneg M)))
      (Nat.cast_nonneg _))
  have hcard : ((Fintype.card (Fin (n + 1)) : ℕ) : ℝ) = (n + 1 : ℝ) := by simp
  rw [hcard] at h1
  refine h1.trans_eq ?_
  field_simp [hn1.ne']

/-- Frobenius norm squared of a complex matrix is at most `card ι * ‖M‖²`. -/
theorem sum_sq_norm_entry_le_card_mul_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖M‖ ^ 2 := by
  rw [Finset.sum_comm]
  have hcol (j : ι) : ∑ i : ι, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    let ej : EuclideanSpace ℂ ι := PiLp.single 2 j 1
    have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
    have hmul : ∑ i : ι, ‖M i j‖ ^ 2 = ‖WithLp.toLp 2 (M *ᵥ ej.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ej, Matrix.mulVec_single]
    rw [hmul]
    have hb := M.l2_opNorm_mulVec ej
    rw [hej, mul_one] at hb
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb
  exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp)

/-- Rank-one trace identity `Tr(M (u vᵀ)) = v ⬝ᵥ (M u)`. -/
theorem trace_mul_vecMulVec_real {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (u v : ι → ℝ) :
    (M * Matrix.vecMulVec (vecOfReal u) (vecOfReal v)).trace =
      vecOfReal v ⬝ᵥ (M *ᵥ vecOfReal u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Resolvent expansion `z * Tr(K G) + Tr K = ∑ α ξ_α ((x_α, K G y_α) + (y_α, K G x_α))` for
symmetric `K` and `G = (symmetricRankTwoSum ξ x y - z I)⁻¹`. -/
theorem trace_mul_inv_symmetricRankTwoSum_eq {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] (ξ : α → ℝ) (x y : α → ι → ℝ) {K : Matrix ι ι ℂ} (hK : Kᵀ = K)
    {z : ℂ} (hz : z.im ≠ 0) :
    let S := symmetricRankTwoSum ξ x y
    let G := (S.map Complex.ofReal - z • 1)⁻¹
    z * (K * G).trace + K.trace =
      ∑ a : α, (ξ a : ℂ) *
        (vecOfReal (x a) ⬝ᵥ ((K * G) *ᵥ vecOfReal (y a)) +
          vecOfReal (y a) ⬝ᵥ ((K * G) *ᵥ vecOfReal (x a))) := by
  intro S G
  have hS : S.IsHermitian := isHermitian_symmetricRankTwoSum ξ x y
  have hG : Gᵀ = G := IsHermitian.transpose_inv_map_ofReal_sub_smul_one hS z
  have hU : IsUnit (S.map Complex.ofReal - z • 1).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (hS.map_ofReal.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hres : S.map Complex.ofReal * G = z • G + 1 := by
    have hmul : (S.map Complex.ofReal - z • 1) * G = 1 := Matrix.mul_nonsing_inv _ hU
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hmul
    exact (sub_eq_iff_eq_add.mp hmul).trans (add_comm 1 (z • G))
  have hS_map : S.map Complex.ofReal =
      ∑ a : α, (ξ a : ℂ) •
        (Matrix.vecMulVec (vecOfReal (y a)) (vecOfReal (x a)) +
          Matrix.vecMulVec (vecOfReal (x a)) (vecOfReal (y a))) := by
    ext i j
    simp [S, symmetricRankTwoSum_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_add]
  have hKG_T : (K * G)ᵀ = G * K := by rw [Matrix.transpose_mul, hG, hK]
  have hsymm_form (u v : ι → ℝ) :
      vecOfReal u ⬝ᵥ ((G * K) *ᵥ vecOfReal v) = vecOfReal v ⬝ᵥ ((K * G) *ᵥ vecOfReal u) := by
    rw [← hKG_T, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  have hlhs : z * (K * G).trace + K.trace = (K * (S.map Complex.ofReal * G)).trace := by
    rw [hres, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  rw [hlhs, hS_map, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    ← Matrix.mul_assoc K _ G, Matrix.trace_mul_comm (K * _) G, ← Matrix.mul_assoc G K _,
    ← Matrix.mul_assoc K _ G, Matrix.trace_mul_comm (K * _) G, ← Matrix.mul_assoc G K _,
    trace_mul_vecMulVec_real, trace_mul_vecMulVec_real,
    hsymm_form (x a) (y a), hsymm_form (y a) (x a), add_comm]

/-- Complex bilinear extension of the averaged second-moment factorization hypothesis
(Clause (v)). -/
theorem clause5_complex {n m : ℕ}
    {Qx Qy : Fin m → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hclause5 : ∀ (K₁ K₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      ((m : ℝ)⁻¹) * ∑ α : Fin m, (Qx α * K₁).trace * (Qy α * K₂).trace =
        (((n + 1 : ℝ)⁻¹) * K₁.trace) * (((n + 1 : ℝ)⁻¹) * K₂.trace))
    (K₁ K₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ((m : ℝ)⁻¹ : ℂ) * ∑ α : Fin m,
        ((Qx α).map Complex.ofReal * K₁).trace * ((Qy α).map Complex.ofReal * K₂).trace =
      (((n + 1 : ℝ)⁻¹ : ℂ) * K₁.trace) * (((n + 1 : ℝ)⁻¹ : ℂ) * K₂.trace) := by
  let A₁ := K₁.map Complex.reLm
  let B₁ := K₁.map Complex.imLm
  let A₂ := K₂.map Complex.reLm
  let B₂ := K₂.map Complex.imLm
  have hsplit (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      (Q.map Complex.ofReal * K).trace =
        (((Q * K.map Complex.reLm).trace : ℝ) : ℂ) +
          Complex.I * (((Q * K.map Complex.imLm).trace : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum]
    · simp [Matrix.trace, Matrix.mul_apply, Complex.im_sum]
  have htrK (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      K.trace = (((K.map Complex.reLm).trace : ℝ) : ℂ) +
        Complex.I * (((K.map Complex.imLm).trace : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Matrix.trace, Complex.re_sum, Complex.im_sum]
  have hterm (α : Fin m) :
      ((Qx α).map Complex.ofReal * K₁).trace * ((Qy α).map Complex.ofReal * K₂).trace =
        ((((Qx α * A₁).trace * (Qy α * A₂).trace -
            (Qx α * B₁).trace * (Qy α * B₂).trace : ℝ) : ℂ)) +
          Complex.I * ((((Qx α * A₁).trace * (Qy α * B₂).trace +
            (Qx α * B₁).trace * (Qy α * A₂).trace : ℝ) : ℂ)) := by
    rw [hsplit (Qx α) K₁, hsplit (Qy α) K₂]
    dsimp only [A₁, B₁, A₂, B₂]
    push_cast
    linear_combination (((Qx α * B₁).trace : ℂ) * ((Qy α * B₂).trace : ℂ)) * Complex.I_sq
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, mul_add]
  have h1 := hclause5 A₁ A₂
  have h2 := hclause5 B₁ B₂
  have h3 := hclause5 A₁ B₂
  have h4 := hclause5 B₁ A₂
  have hre_sum : ((m : ℝ)⁻¹) * ∑ α : Fin m,
      ((Qx α * A₁).trace * (Qy α * A₂).trace - (Qx α * B₁).trace * (Qy α * B₂).trace) =
      (((n + 1 : ℝ)⁻¹) * A₁.trace) * (((n + 1 : ℝ)⁻¹) * A₂.trace) -
        (((n + 1 : ℝ)⁻¹) * B₁.trace) * (((n + 1 : ℝ)⁻¹) * B₂.trace) := by
    simp only [Finset.sum_sub_distrib, mul_sub, h1, h2]
  have him_sum : ((m : ℝ)⁻¹) * ∑ α : Fin m,
      ((Qx α * A₁).trace * (Qy α * B₂).trace + (Qx α * B₁).trace * (Qy α * A₂).trace) =
      (((n + 1 : ℝ)⁻¹) * A₁.trace) * (((n + 1 : ℝ)⁻¹) * B₂.trace) +
        (((n + 1 : ℝ)⁻¹) * B₁.trace) * (((n + 1 : ℝ)⁻¹) * A₂.trace) := by
    simp only [Finset.sum_add_distrib, mul_add, h3, h4]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hre_sum,
    mul_left_comm (((m : ℝ)⁻¹ : ℝ) : ℂ) Complex.I, ← Complex.ofReal_mul,
    ← Finset.sum_add_distrib, him_sum, htrK K₁, htrK K₂]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Lower bound `1 / 2 ≤ ‖1 - w ^ 2‖` when `‖w‖ ≤ 1 / 2`. -/
theorem norm_one_sub_sq_ge_half {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖1 - w ^ 2‖ := by
  have hw2 : ‖w ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg w]
  have h1 := norm_sub_norm_le (1 : ℂ) (w ^ 2)
  simp only [norm_one] at h1
  linarith

/-- Upper bound `‖resolventTransform μ z‖ ≤ z.im⁻¹` for a probability measure `μ`
when `0 < z.im`. -/
theorem norm_resolventTransform_prob_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform μ z‖ ≤ z.im⁻¹ := by
  rw [resolventTransform_apply]
  refine (norm_integral_le_of_norm_le_const (C := z.im⁻¹) (.of_forall fun x ↦ ?_)).trans_eq
    (by simp)
  have him_le : z.im ≤ ‖(x : ℂ) - z‖ := by
    simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((x : ℂ) - z)
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv]
  exact inv_anti₀ hz him_le

/-- High-strip contraction: if `‖fn n‖ ≤ 1 / 2`, `16 * c₁ + 4 ≤ z.im`, and
`z * fn n + 1 + 2 * c₁ * fn n ^ 2 / (1 - fn n ^ 2) → 0`, then `fn n` converges to
`resolventTransform (effectiveMediumMeasure (2 * c₁)) z`. -/
theorem tendsto_of_rational_remainder_tendsto_zero {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    {z : ℂ} (hz : 16 * c₁ + 4 ≤ z.im) {fn : ℕ → ℂ} (hfn_bdd : ∀ n, ‖fn n‖ ≤ 1 / 2)
    (hrem : Tendsto (fun n ↦ z * fn n + 1 + ((2 * c₁ : ℝ) : ℂ) * fn n ^ 2 / (1 - fn n ^ 2))
      atTop (𝓝 0)) :
    Tendsto fn atTop (𝓝 (resolventTransform (effectiveMediumMeasure (2 * c₁)) z)) := by
  have hz_pos : 0 < z.im := by linarith
  let f := resolventTransform (effectiveMediumMeasure (2 * c₁)) z
  have hf_eq := resolventTransform_effectiveMediumMeasure_rational_eq
    (by positivity : 0 ≤ 2 * c₁) hz_pos.ne'
  have hf_bdd : ‖f‖ ≤ 1 / 2 :=
    (norm_resolventTransform_prob_le hz_pos).trans
      ((inv_le_comm₀ hz_pos (by norm_num)).mpr (by linarith))
  have hden_f : 1 - f ^ 2 ≠ 0 := norm_pos_iff.mp (by linarith [norm_one_sub_sq_ge_half hf_bdd])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hrem).div_const (z.im - 8 * c₁))
  have hden_fn : 1 - fn n ^ 2 ≠ 0 :=
    norm_pos_iff.mp (by linarith [norm_one_sub_sq_ge_half (hfn_bdd n)])
  have hdiff : z * fn n + 1 + ((2 * c₁ : ℝ) : ℂ) * fn n ^ 2 / (1 - fn n ^ 2) =
      z * (fn n - f) +
        ((2 * c₁ : ℝ) : ℂ) * ((fn n + f) * (fn n - f) / ((1 - fn n ^ 2) * (1 - f ^ 2))) := by
    have hfrac : fn n ^ 2 / (1 - fn n ^ 2) - f ^ 2 / (1 - f ^ 2) =
        (fn n + f) * (fn n - f) / ((1 - fn n ^ 2) * (1 - f ^ 2)) := by
      apply mul_right_cancel₀ (mul_ne_zero hden_fn hden_f)
      rw [div_mul_cancel₀ _ (mul_ne_zero hden_fn hden_f), sub_mul,
        ← mul_assoc (fn n ^ 2 / _), div_mul_cancel₀ _ hden_fn,
        mul_comm (1 - fn n ^ 2) (1 - f ^ 2), ← mul_assoc (f ^ 2 / _), div_mul_cancel₀ _ hden_f]
      ring
    have hf0 : z * f + 1 + ((2 * c₁ : ℝ) : ℂ) * f ^ 2 / (1 - f ^ 2) = 0 := by
      linear_combination hf_eq
    calc
      z * fn n + 1 + ((2 * c₁ : ℝ) : ℂ) * fn n ^ 2 / (1 - fn n ^ 2)
          = (z * fn n + 1 + ((2 * c₁ : ℝ) : ℂ) * fn n ^ 2 / (1 - fn n ^ 2)) -
              (z * f + 1 + ((2 * c₁ : ℝ) : ℂ) * f ^ 2 / (1 - f ^ 2)) := by rw [hf0, sub_zero]
      _ = z * (fn n - f) +
            ((2 * c₁ : ℝ) : ℂ) * (fn n ^ 2 / (1 - fn n ^ 2) - f ^ 2 / (1 - f ^ 2)) := by ring
      _ = z * (fn n - f) +
            ((2 * c₁ : ℝ) : ℂ) * ((fn n + f) * (fn n - f) / ((1 - fn n ^ 2) * (1 - f ^ 2))) := by
        rw [hfrac]
  have hquad_le :
      ‖((2 * c₁ : ℝ) : ℂ) * ((fn n + f) * (fn n - f) / ((1 - fn n ^ 2) * (1 - f ^ 2)))‖ ≤
        8 * c₁ * ‖fn n - f‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      norm_div, norm_mul, norm_mul]
    have hsum : ‖fn n + f‖ ≤ 1 := (norm_add_le _ _).trans (by linarith [hfn_bdd n, hf_bdd])
    have hden_prod : 1 / 4 ≤ ‖1 - fn n ^ 2‖ * ‖1 - f ^ 2‖ := by
      nlinarith [norm_one_sub_sq_ge_half (hfn_bdd n), norm_one_sub_sq_ge_half hf_bdd]
    have hdiv : ‖fn n + f‖ * ‖fn n - f‖ / (‖1 - fn n ^ 2‖ * ‖1 - f ^ 2‖) ≤
        4 * ‖fn n - f‖ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (fn n - f)]
    calc
      2 * c₁ * (‖fn n + f‖ * ‖fn n - f‖ / (‖1 - fn n ^ 2‖ * ‖1 - f ^ 2‖))
          ≤ 2 * c₁ * (4 * ‖fn n - f‖) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 8 * c₁ * ‖fn n - f‖ := by ring
  have hlow : (z.im - 8 * c₁) * ‖fn n - f‖ ≤
      ‖z * fn n + 1 + ((2 * c₁ : ℝ) : ℂ) * fn n ^ 2 / (1 - fn n ^ 2)‖ := by
    rw [hdiff]
    have htri := norm_sub_norm_le (z * (fn n - f))
      (-(((2 * c₁ : ℝ) : ℂ) * ((fn n + f) * (fn n - f) / ((1 - fn n ^ 2) * (1 - f ^ 2)))))
    rw [sub_neg_eq_add, norm_neg, norm_mul] at htri
    have hz_ge : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
    nlinarith [norm_nonneg (fn n - f)]
  exact (le_div_iff₀ (by linarith)).mpr (by
    push_cast at hlow ⊢
    linarith [mul_comm (z.im - 8 * c₁) ‖fn n - f‖])

/-- Elementary `L²` triangle bound `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
theorem norm_add_sq_le_two {a b : ℂ} :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Elementary three-term `L²` triangle bound `‖a + b + c‖² ≤ 3‖a‖² + 3‖b‖² + 3‖c‖²`. -/
theorem norm_add_three_sq_le {a b c : ℂ} :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  calc
    ‖a + b + c‖ ^ 2 ≤ (‖a + b‖ + ‖c‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a + b) c) 2
    _ ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
      gcongr
      exact norm_add_le a b
    _ ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

end DeterministicHelpers

/-! ### 2. Bernoulli properties and self-averaging variance bounds -/

section SelfAveragingVariance

/-- Second-moment and range properties of a `{0, 1}`-valued random variable with mean `p`. -/
theorem bernoulli_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P)
    (hbern : ∀ᵐ ω ∂P, ξ ω = 0 ∨ ξ ω = 1) {p : ℝ} (hmean : ∫ ω, ξ ω ∂P = p) :
    MemLp ξ 2 P ∧ 0 ≤ p ∧ p ≤ 1 ∧ ∫ ω, ξ ω ^ 2 ∂P = p := by
  have hbnd : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ 1 := hbern.mono fun ω hω ↦ by
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hlp : MemLp ξ 2 P := MemLp.of_bound hξ.aestronglyMeasurable 1 hbnd
  have hnonneg : 0 ≤ p := by
    rw [← hmean]
    exact integral_nonneg_of_ae (hbern.mono fun ω hω ↦ by
      rcases hω with h0 | h1
      · simp [h0]
      · simp [h1])
  have hle1 : p ≤ 1 := by
    rw [← hmean]
    simpa using integral_mono_ae (hlp.integrable one_le_two) (integrable_const (1 : ℝ))
      (hbern.mono fun ω hω ↦ by
        rcases hω with h0 | h1
        · simp [h0]
        · simp [h1])
  have hsq : ∫ ω, ξ ω ^ 2 ∂P = p := by
    rw [← hmean]
    exact integral_congr_ae (hbern.mono fun ω hω ↦ by
      rcases hω with h0 | h1
      · simp [h0]
      · simp [h1])
  exact ⟨hlp, hnonneg, hle1, hsq⟩

/-- Self-averaging variance bound for weighted resolvent traces `Tr(Q_n G_n(z))` when
`‖Q_n‖ ≤ C_Q / (n + 1)`: `E[|Tr(Q_n G_n(z)) - E[Tr(Q_n G_n(z))]|²] → 0` off `ℝ`. -/
theorem tendsto_integral_norm_trace_mul_inv_symmetricRankTwoSum_sub_mean_sq_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hξ_meas : ∀ n α, AEMeasurable (ξ n α) (P n))
    (hiξ : ∀ n, iIndepFun (ξ n) (P n))
    (hp_bern : ∀ n α, ∀ᵐ ω ∂(P n), ξ n α ω = 0 ∨ ξ n α ω = 1)
    {p : ℕ → ℝ} (hp_mean : ∀ n α, ∫ ω, ξ n α ω ∂(P n) = p n)
    {c₁ : ℝ}
    (hmp : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * p n) atTop (𝓝 c₁))
    {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hx_meas : ∀ n α, AEMeasurable (x n α) (P n))
    (hy_meas : ∀ n α, AEMeasurable (y n α) (P n))
    (hixy : ∀ n, iIndepFun (fun α ω ↦ (x n α ω, y n α ω)) (P n))
    (hξxy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ (x n α ω, y n α ω)) (P n))
    {C₀ : ℝ} (hbdd : ∀ n α, ∀ᵐ ω ∂(P n),
      ‖WithLp.toLp 2 (x n α ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ≤ C₀)
    {C_Q : ℝ} (Q : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hQ_norm : ∀ n, ‖Q n‖ ≤ C_Q / (n + 1 : ℝ))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ∫ ω,
      ‖((Q n).map Complex.ofReal *
          ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
            Complex.ofReal - z • 1)⁻¹).trace -
        ∫ ω', ((Q n).map Complex.ofReal *
          ((symmetricRankTwoSum (fun α ↦ ξ n α ω') (fun α ↦ x n α ω') (fun α ↦ y n α ω')).map
            Complex.ofReal - z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦
      (4 * C₀ ^ 2 * C_Q ^ 2 / z.im ^ 4) * (((m n : ℝ) / (n + 1 : ℝ)) * p n) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦
        (4 * C₀ ^ 2 * C_Q ^ 2 / z.im ^ 4) * (((m n : ℝ) / (n + 1 : ℝ)) * p n))
        atTop (𝓝 ((4 * C₀ ^ 2 * C_Q ^ 2 / z.im ^ 4) * c₁)) := hmp.const_mul _
    simpa using hnum.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hlim
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hvar := integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_le_bdd
    (hiξ n) (fun α ↦ (bernoulli_props (hξ_meas n α) (hp_bern n α) (hp_mean n α)).1)
    (hx_meas n) (hy_meas n) (hixy n) (hξxy n) ((Q n).map Complex.ofReal) hz (hbdd n)
  have hsum_xi : ∑ α : Fin (m n), ∫ ω, ξ n α ω ^ 2 ∂(P n) = (m n : ℝ) * p n := by
    simp [fun α ↦ (bernoulli_props (hξ_meas n α) (hp_bern n α) (hp_mean n α)).2.2.2]
  have hp_nn : 0 ≤ (m n : ℝ) * p n := by
    rw [← hsum_xi]; exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [hsum_xi] at hvar
  have hQ_sq : ‖(Q n).map Complex.ofReal‖ ^ 2 ≤ (C_Q / (n + 1 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((opNorm_map_ofReal_le (Q n)).trans (hQ_norm n)) 2
  have hz4 : 0 < z.im ^ 4 := by positivity
  have h1 : 4 * C₀ ^ 2 * ‖(Q n).map Complex.ofReal‖ ^ 2 / z.im ^ 4 ≤
      4 * C₀ ^ 2 * (C_Q / (n + 1 : ℝ)) ^ 2 / z.im ^ 4 := by
    refine div_le_div_of_nonneg_right ?_ hz4.le; gcongr
  calc
    ∫ ω, ‖((Q n).map Complex.ofReal *
          ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
            Complex.ofReal - z • 1)⁻¹).trace -
        ∫ ω', ((Q n).map Complex.ofReal *
          ((symmetricRankTwoSum (fun α ↦ ξ n α ω') (fun α ↦ x n α ω') (fun α ↦ y n α ω')).map
            Complex.ofReal - z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n)
        ≤ (4 * C₀ ^ 2 * (C_Q / (n + 1 : ℝ)) ^ 2 / z.im ^ 4) * ((m n : ℝ) * p n) :=
      hvar.trans (mul_le_mul_of_nonneg_right h1 hp_nn)
    _ = (4 * C₀ ^ 2 * C_Q ^ 2 / z.im ^ 4) * (((m n : ℝ) / (n + 1 : ℝ)) * p n) / (n + 1 : ℝ) := by
      field_simp [hn1.ne']

/-- Self-averaging variance bound for the normalized resolvent trace of `symmetricRankTwoSum`:
`E[|(n + 1)⁻¹ Tr G_n(z) - E[(n + 1)⁻¹ Tr G_n(z)]|²] → 0` off `ℝ`. -/
theorem tendsto_integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hξ_meas : ∀ n α, AEMeasurable (ξ n α) (P n))
    (hiξ : ∀ n, iIndepFun (ξ n) (P n))
    (hp_bern : ∀ n α, ∀ᵐ ω ∂(P n), ξ n α ω = 0 ∨ ξ n α ω = 1)
    {p : ℕ → ℝ} (hp_mean : ∀ n α, ∫ ω, ξ n α ω ∂(P n) = p n)
    {c₁ : ℝ} (_hc₁ : 0 ≤ c₁)
    (hmp : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * p n) atTop (𝓝 c₁))
    {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hx_meas : ∀ n α, AEMeasurable (x n α) (P n))
    (hy_meas : ∀ n α, AEMeasurable (y n α) (P n))
    (hixy : ∀ n, iIndepFun (fun α ω ↦ (x n α ω, y n α ω)) (P n))
    (hξxy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ (x n α ω, y n α ω)) (P n))
    {C₀ : ℝ} (_hC₀ : 0 ≤ C₀) (hbdd : ∀ n α, ∀ᵐ ω ∂(P n),
      ‖WithLp.toLp 2 (x n α ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ≤ C₀)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ∫ ω,
      ‖((n + 1 : ℝ)⁻¹ : ℂ) *
          (((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
            Complex.ofReal - z • 1)⁻¹).trace -
        ∫ ω', ((n + 1 : ℝ)⁻¹ : ℂ) *
          (((symmetricRankTwoSum (fun α ↦ ξ n α ω') (fun α ↦ x n α ω') (fun α ↦ y n α ω')).map
            Complex.ofReal - z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  let Q : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun n ↦ (n + 1 : ℝ)⁻¹ • 1
  have hQ_norm (n : ℕ) : ‖Q n‖ ≤ 1 / (n + 1 : ℝ) := by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn1), one_div]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hn1.le) Matrix.l2_opNorm_one_le
  have hQ_eq (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      ((Q n).map Complex.ofReal * M).trace = ((n + 1 : ℝ)⁻¹ : ℂ) * M.trace := by
    have hmap : (Q n).map Complex.ofReal = ((n + 1 : ℝ)⁻¹ : ℂ) • 1 := by
      ext i j
      simp only [Q, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hmap, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  simpa only [hQ_eq] using
    tendsto_integral_norm_trace_mul_inv_symmetricRankTwoSum_sub_mean_sq_zero
      hξ_meas hiξ hp_bern hp_mean hmp hx_meas hy_meas hixy hξxy hbdd Q hQ_norm hz

end SelfAveragingVariance

/-! ### 3. Leave-one-out concentration and cross-covariance bounds -/

section LeaveOneOutConcentration

/-- Complex bilinear bound `‖vecOfReal u ⬝ᵥ (M *ᵥ vecOfReal v)‖ ≤ B * C₀` under squared Euclidean
norm bounds `‖u‖₂² ≤ C₀`, `‖v‖₂² ≤ C₀`, and `‖M‖ ≤ B`. -/
theorem norm_dotProduct_mulVec_vecOfReal_le_of_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {B C₀ : ℝ} (hB : 0 ≤ B) (hM : ‖M‖ ≤ B) {u v : ι → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ ^ 2 ≤ C₀) (hv : ‖WithLp.toLp 2 v‖ ^ 2 ≤ C₀) :
    ‖vecOfReal u ⬝ᵥ (M *ᵥ vecOfReal v)‖ ≤ B * C₀ := by
  have huv : ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ ≤ C₀ := by
    nlinarith [sq_nonneg (‖WithLp.toLp 2 u‖ - ‖WithLp.toLp 2 v‖)]
  refine (norm_dotProduct_mulVec_vecOfReal_le M u v).trans ?_
  rw [mul_assoc]
  exact mul_le_mul hM huv (by positivity) hB

/-- Measurability of `p ↦ vecOfReal (u p) ⬝ᵥ (M p *ᵥ vecOfReal (v p))`. -/
theorem measurable_dotProduct_mulVec_vecOfReal {γ ι : Type*} [MeasurableSpace γ] [Fintype ι]
    {u v : γ → ι → ℝ} (hu : Measurable u) (hv : Measurable v)
    {M : γ → Matrix ι ι ℂ} (hM : Measurable M) :
    Measurable (fun p ↦ vecOfReal (u p) ⬝ᵥ (M p *ᵥ vecOfReal (v p))) := by
  rw [show (fun p ↦ vecOfReal (u p) ⬝ᵥ (M p *ᵥ vecOfReal (v p))) =
      fun p ↦ ∑ i : ι, ∑ j : ι, M p i j * ((u p i : ℂ) * (v p j : ℂ)) from
    funext fun p ↦ by
      simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul
    ((Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp hu)).mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply j).comp hv)))

/-- Almost-everywhere measurability of `ω ↦ vecOfReal (u ω) ⬝ᵥ (M ω *ᵥ vecOfReal (v ω))`. -/
theorem aemeasurable_dotProduct_mulVec_vecOfReal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {u v : Ω → ι → ℝ} (hu : AEMeasurable u P) (hv : AEMeasurable v P)
    {M : Ω → Matrix ι ι ℂ} (hM : AEMeasurable M P) :
    AEMeasurable (fun ω ↦ vecOfReal (u ω) ⬝ᵥ (M ω *ᵥ vecOfReal (v ω))) P :=
  (measurable_dotProduct_mulVec_vecOfReal measurable_fst measurable_snd.fst
    measurable_snd.snd).comp_aemeasurable (hu.prodMk (hv.prodMk hM))

/-- Young-inequality `L¹` bound from a `MemLp g 2 P` `L²` bound on a probability space. -/
theorem integral_norm_le_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℂ}
    (hg : MemLp g 2 P) {δ r : ℝ} (hδ : 0 < δ)
    (hsq : ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ 2 * δ * r) (hr : δ / 2 + r ≤ 2 * r) :
    ∫ ω, ‖g ω‖ ∂P ≤ 2 * r := by
  have hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hpt (ω : Ω) : ‖g ω‖ ≤ δ / 2 + (2 * δ)⁻¹ * ‖g ω‖ ^ 2 := by
    have h1 := sq_nonneg (‖g ω‖ - δ)
    have hmul : ‖g ω‖ * (2 * δ) ≤ (δ / 2 + (2 * δ)⁻¹ * ‖g ω‖ ^ 2) * (2 * δ) := by
      have hrhs : (δ / 2 + (2 * δ)⁻¹ * ‖g ω‖ ^ 2) * (2 * δ) = δ ^ 2 + ‖g ω‖ ^ 2 := by
        field_simp [hδ.ne']
      rw [hrhs]; nlinarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hmono := integral_mono (hg.norm.integrable one_le_two)
    ((integrable_const (δ / 2)).add (hg_sq.const_mul (2 * δ)⁻¹)) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const (δ / 2)) (hg_sq.const_mul (2 * δ)⁻¹),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  have hbound : δ / 2 + (2 * δ)⁻¹ * ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ δ / 2 + (2 * δ)⁻¹ * (2 * δ * r) := by
    gcongr
  have hsimpl : (2 * δ)⁻¹ * (2 * δ * r) = r := by field_simp [hδ.ne']
  rw [hsimpl] at hbound
  linarith

/-- Almost-everywhere measurability of the resolvent of `symmetricRankTwoSum`. -/
theorem aemeasurable_inv_symmetricRankTwoSum
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ξ : α → Ω → ℝ} (hξ : ∀ a, AEMeasurable (ξ a) P)
    {x y : α → Ω → ι → ℝ} (hx : ∀ a, AEMeasurable (x a) P) (hy : ∀ a, AEMeasurable (y a) P)
    (z : ℂ) :
    AEMeasurable (fun ω ↦ ((symmetricRankTwoSum (fun a ↦ ξ a ω) (fun a ↦ x a ω)
      (fun a ↦ y a ω)).map Complex.ofReal - z • 1)⁻¹) P := by
  have hZ : AEMeasurable (fun ω a ↦ (ξ a ω, (x a ω, y a ω))) P :=
    aemeasurable_pi_iff.2 fun a ↦ (hξ a).prodMk ((hx a).prodMk (hy a))
  have hsum : Measurable (fun w : α → ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
      symmetricRankTwoSum (fun a ↦ (w a).1) (fun a ↦ (w a).2.1) (fun a ↦ (w a).2.2)) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp_rw [symmetricRankTwoSum_apply]
    exact Finset.measurable_sum _ fun a _ ↦ by fun_prop
  have hshift : Measurable (fun S : Matrix ι ι ℝ ↦ S.map Complex.ofReal - z • 1) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ by
      simp only [Matrix.sub_apply, Matrix.map_apply]
      exact (Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply).sub measurable_const
  exact TauCeti.measurable_matrix_inv.comp_aemeasurable
    (hshift.comp_aemeasurable (hsum.comp_aemeasurable hZ))

/-- Integrability of `ω ↦ Tr(K * G ω)` off `ℝ` for `symmetricRankTwoSum`. -/
theorem integrable_trace_mul_inv_symmetricRankTwoSum
    {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : α → Ω → ℝ} (hξ : ∀ a, AEMeasurable (ξ a) P)
    {x y : α → Ω → Fin (n + 1) → ℝ} (hx : ∀ a, AEMeasurable (x a) P)
    (hy : ∀ a, AEMeasurable (y a) P)
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun ω ↦ (K * ((symmetricRankTwoSum (fun a ↦ ξ a ω) (fun a ↦ x a ω)
      (fun a ↦ y a ω)).map Complex.ofReal - z • 1)⁻¹).trace) P := by
  have hG := aemeasurable_inv_symmetricRankTwoSum hξ hx hy z
  have htr_meas : Measurable (fun G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ (K * G).trace) :=
    (Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply).comp
      (Measurable.of_eval_matrix _ fun _ _ ↦ by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply)
  refine Integrable.of_bound (htr_meas.comp_aemeasurable hG).aestronglyMeasurable
    ((n + 1 : ℝ) * (‖K‖ / |z.im|)) (.of_forall fun ω ↦ ?_)
  have h1 := (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_le K _).trans
      (mul_le_mul_of_nonneg_left ((isHermitian_symmetricRankTwoSum (fun a ↦ ξ a ω)
        (fun a ↦ x a ω) (fun a ↦ y a ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz)
        (norm_nonneg K))) (Nat.cast_nonneg _))
  simpa [div_eq_mul_inv] using h1

/-- Independence of `ξ β` from `((x β, y β), G_n^{(β)}(z))`. -/
theorem indepFun_xi_pair_erase {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Fin m → Ω → ℝ} (hξ : ∀ α, AEMeasurable (ξ α) P) (hiξ : iIndepFun ξ P)
    {x y : Fin m → Ω → Fin (n + 1) → ℝ}
    (hx : ∀ α, AEMeasurable (x α) P) (hy : ∀ α, AEMeasurable (y α) P)
    (hixy : iIndepFun (fun α ω ↦ (x α ω, y α ω)) P)
    (hξxy : IndepFun (fun ω α ↦ ξ α ω) (fun ω α ↦ (x α ω, y α ω)) P)
    (z : ℂ) (β : Fin m) :
    IndepFun (ξ β)
      (fun ω ↦ ((x β ω, y β ω),
        ((symmetricRankTwoSumErase (fun α ↦ ξ α ω) (fun α ↦ x α ω) (fun α ↦ y α ω) β).map
          Complex.ofReal - z • 1)⁻¹)) P := by
  have hind0 := indepFun_fst_snd_erase hξ hiξ (fun α ↦ (hx α).prodMk (hy α)) hixy hξxy β
  let Φ : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
      (∀ b : {b : Fin m // b ≠ β}, ℝ × ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))) →
      ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun p ↦ (p.1,
      ((∑ b : {b : Fin m // b ≠ β}, (p.2 b).1 •
        (Matrix.vecMulVec (p.2 b).2.2 (p.2 b).2.1 +
          Matrix.vecMulVec (p.2 b).2.1 (p.2 b).2.2)).map Complex.ofReal - z • 1)⁻¹)
  have hΦ_meas : Measurable Φ := by
    refine measurable_fst.prodMk ?_
    have hsum : Measurable (fun q : ∀ b : {b : Fin m // b ≠ β},
        ℝ × ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ↦
        ∑ b : {b : Fin m // b ≠ β}, (q b).1 •
          (Matrix.vecMulVec (q b).2.2 (q b).2.1 + Matrix.vecMulVec (q b).2.1 (q b).2.2)) := by
      refine Measurable.of_eval_matrix _ fun i j ↦ ?_
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
        smul_eq_mul]
      exact Finset.measurable_sum _ fun b _ ↦ by fun_prop
    have hshift : Measurable (fun S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
        S.map Complex.ofReal - z • 1) :=
      Measurable.of_eval_matrix _ fun _ _ ↦ by
        simp only [Matrix.sub_apply, Matrix.map_apply]
        exact (Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply).sub
          measurable_const
    exact TauCeti.measurable_matrix_inv.comp (hshift.comp (hsum.comp measurable_snd))
  have heq : (Φ ∘ fun ω ↦ ((x β ω, y β ω),
      fun b : {b : Fin m // b ≠ β} ↦ (ξ b.1 ω, (x b.1 ω, y b.1 ω)))) =
      fun ω ↦ ((x β ω, y β ω),
        ((symmetricRankTwoSumErase (fun α ↦ ξ α ω) (fun α ↦ x α ω) (fun α ↦ y α ω) β).map
          Complex.ofReal - z • 1)⁻¹) := by
    refine funext fun ω ↦ Prod.ext rfl (Matrix.ext fun i j ↦ ?_)
    dsimp only [Function.comp_apply, Φ]
    have hmat :
        (∑ b : {b : Fin m // b ≠ β}, ξ b.1 ω •
          (Matrix.vecMulVec (y b.1 ω) (x b.1 ω) + Matrix.vecMulVec (x b.1 ω) (y b.1 ω))) =
        symmetricRankTwoSumErase (fun α ↦ ξ α ω) (fun α ↦ x α ω) (fun α ↦ y α ω) β := by
      rw [symmetricRankTwoSumErase_def,
        ← Finset.sum_subtype (Finset.univ.erase β)
          (fun b ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ b)))
          (fun b ↦ ξ b ω • (Matrix.vecMulVec (y b ω) (x b ω) + Matrix.vecMulVec (x b ω) (y b ω)))]
    rw [hmat]
  rw [← heq]
  exact hind0.comp measurable_id hΦ_meas

/-- Uniform leave-one-out `L²` concentration of `(u_β, G_n^{(β)} v_β)` around
`E[Tr(Q^{vuβ} G_n)]` across `β : Fin (m n)`. -/
theorem tendsto_sup_integral_norm_quad_sub_trace_sq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hiξ : ∀ n, iIndepFun (ξ n) (P n))
    (hξ2 : ∀ n α, MemLp (ξ n α) 2 (P n))
    (hp_bern : ∀ n α, ∀ᵐ ω ∂(P n), ξ n α ω = 0 ∨ ξ n α ω = 1)
    {p : ℕ → ℝ} (hp_sq : ∀ n α, ∫ ω, ξ n α ω ^ 2 ∂(P n) = p n)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hmp : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * p n) atTop (𝓝 c₁))
    {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hx4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (x n α ω)) 4 (P n))
    (hy4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n))
    (hixy : ∀ n, iIndepFun (fun α ω ↦ (x n α ω, y n α ω)) (P n))
    (hξxy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ (x n α ω, y n α ω)) (P n))
    {C₀ : ℝ} (hbdd : ∀ n α, ∀ᵐ ω ∂(P n),
      ‖WithLp.toLp 2 (x n α ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ≤ C₀)
    {u v : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hu4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (u n α ω)) 4 (P n))
    (hv4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (v n α ω)) 4 (P n))
    (huv_pair : ∀ n β, ∃ φ : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) →
      ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)), Measurable φ ∧
        ∀ ω, (u n β ω, v n β ω) = φ (x n β ω, y n β ω))
    (hconc_uv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (α : Fin (m n))
      (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      ‖D‖ = 1 → variance (fun ω ↦ u n α ω ⬝ᵥ (D *ᵥ v n α ω)) (P n) < ε)
    {C_Q : ℝ} (hQ_uv : ∀ n (β : Fin (m n)),
      ‖crossMomentMatrix (P n) (v n β) (u n β)‖ ≤ C_Q / (n + 1 : ℝ))
    {z : ℂ} (hz : 1 ≤ z.im) :
    Tendsto (fun n ↦ Finset.univ.sup' ⟨⟨0, hm_pos n⟩, Finset.mem_univ _⟩ fun β : Fin (m n) ↦
      ∫ ω, ‖vecOfReal (u n β ω) ⬝ᵥ
          (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map
            Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal (v n β ω)) -
        ∫ ω', (((crossMomentMatrix (P n) (v n β) (u n β)).map Complex.ofReal) *
          ((symmetricRankTwoSum (fun α ↦ ξ n α ω') (fun α ↦ x n α ω') (fun α ↦ y n α ω')).map
            Complex.ofReal - z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  have hz_ne : z.im ≠ 0 := by linarith
  have hC₀ : 0 ≤ C₀ := by
    obtain ⟨ω, hω, _⟩ := (hbdd 0 ⟨0, hm_pos 0⟩).exists; exact (sq_nonneg _).trans hω
  have hCQ : 0 ≤ C_Q := by
    have h0 := hQ_uv 0 ⟨0, hm_pos 0⟩
    simp only [Nat.cast_zero, zero_add, div_one] at h0; exact (norm_nonneg _).trans h0
  have hx_meas : ∀ n α, AEMeasurable (x n α) (P n) := fun n α ↦ aemeasurable_of_memLp_toLp (hx4 n α)
  have hy_meas : ∀ n α, AEMeasurable (y n α) (P n) := fun n α ↦ aemeasurable_of_memLp_toLp (hy4 n α)
  have hξ_meas : ∀ n α, AEMeasurable (ξ n α) (P n) := fun n α ↦ (hξ2 n α).aemeasurable
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε6 : 0 < ε / 6 := by linarith
  have hmp_ev : ∀ᶠ n : ℕ in atTop, ((m n : ℝ) / (n + 1 : ℝ)) * p n ≤ c₁ + 1 := by
    filter_upwards [hmp.eventually (Metric.ball_mem_nhds c₁ zero_lt_one)] with n hn
    rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).2]
  let K_tail : ℝ := 24 * C₀ ^ 2 * C_Q ^ 2 * (c₁ + 1) + 200 * C_Q ^ 2 * C₀ ^ 2 + 1
  have hK_pos : 0 < K_tail := by positivity
  have htail_ev : ∀ᶠ n : ℕ in atTop, K_tail / (n + 1 : ℝ) < ε / 3 := by
    have hinv : Tendsto (fun n : ℕ ↦ K_tail / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [hinv.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 3))] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn; exact hn
  filter_upwards [hconc_uv (ε / 6) hε6, hmp_ev, htail_ev] with n hconc_n hmp_n htail_n
  let β₀ : Fin (m n) := ⟨0, hm_pos n⟩
  let f_sup : Fin (m n) → ℝ := fun β ↦
    ∫ ω, ‖vecOfReal (u n β ω) ⬝ᵥ
        (((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map
          Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal (v n β ω)) -
      ∫ ω', (((crossMomentMatrix (P n) (v n β) (u n β)).map Complex.ofReal) *
        ((symmetricRankTwoSum (fun α ↦ ξ n α ω') (fun α ↦ x n α ω') (fun α ↦ y n α ω')).map
          Complex.ofReal - z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n)
  have hsup_nn : 0 ≤ Finset.univ.sup' ⟨β₀, Finset.mem_univ _⟩ f_sup :=
    Finset.le_sup'_of_le f_sup (Finset.mem_univ β₀) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  refine (Finset.sup'_lt_iff ⟨β₀, Finset.mem_univ _⟩).mpr fun β _ ↦ ?_
  dsimp only [f_sup]
  let G : Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun ω ↦
    ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
      Complex.ofReal - z • 1)⁻¹
  let G_er : Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun ω ↦
    ((symmetricRankTwoSumErase (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β).map
      Complex.ofReal - z • 1)⁻¹
  let Qℂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (crossMomentMatrix (P n) (v n β) (u n β)).map Complex.ofReal
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hGer_meas : AEMeasurable G_er (P n) := by
    simpa [G_er] using aemeasurable_mul_inv_symmetricRankTwoSumErase
      (hξ_meas n) (hx_meas n) (hy_meas n) 1 z β
  have hG_bdd : ∀ ω, ‖G ω‖ ≤ 1 := fun ω ↦ by
    have h1 : ‖G ω‖ ≤ z.im⁻¹ := by
      simpa [G, abs_of_pos (by linarith : 0 < z.im)] using
        (isHermitian_symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
          (fun α ↦ y n α ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_ne
    exact h1.trans (inv_le_one_of_one_le₀ hz)
  have hGer_bdd : ∀ ω, ‖G_er ω‖ ≤ 1 := fun ω ↦ by
    have h1 : ‖G_er ω‖ ≤ z.im⁻¹ := by
      simpa [G_er, Matrix.one_mul, abs_of_pos (by linarith : 0 < z.im)] using
        norm_mul_inv_symmetricRankTwoSumErase_le
          (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) 1 β hz_ne
    exact h1.trans (inv_le_one_of_one_le₀ hz)
  have hind_Ger : IndepFun G_er (fun ω ↦ (u n β ω, v n β ω)) (P n) := by
    obtain ⟨φ, hφ_meas, hφ_eq⟩ := huv_pair n β
    have h1 : IndepFun G_er (fun ω ↦ (x n β ω, y n β ω)) (P n) := by
      simpa [G_er, Matrix.one_mul, Function.comp_def] using
        (indepFun_mul_inv_symmetricRankTwoSumErase
          (hξ_meas n) (hiξ n) (hx_meas n) (hy_meas n) (hixy n) (hξxy n) 1 z β).comp
          measurable_id measurable_snd
    exact (h1.comp measurable_id hφ_meas).congr EventuallyEq.rfl
      (.of_forall fun ω ↦ (hφ_eq ω).symm)
  have hmean_Ger :
      ∫ ω', vecOfReal (u n β ω') ⬝ᵥ (G_er ω' *ᵥ vecOfReal (v n β ω')) ∂(P n) =
        ∫ ω', (Qℂ * G_er ω').trace ∂(P n) := by
    rw [indepFun_integral_dotProduct_mulVec_eq hGer_meas (B := 1) (.of_forall hGer_bdd)
      (hu4 n β) (hv4 n β) hind_Ger]
    exact integral_congr_ae (.of_forall fun ω' ↦ Matrix.trace_mul_comm (G_er ω') Qℂ)
  have hcond_var := indepFun_integral_norm_dotProduct_mulVec_sub_mean_sq_le
    hGer_meas (B := 1) (.of_forall hGer_bdd) (hu4 n β) (hv4 n β) hind_Ger hε6.le
    fun D hD ↦ (hconc_n β D hD).le
  have htrG_bdd : ∀ ω, ‖(Qℂ * G ω).trace‖ ≤ C_Q := fun ω ↦
    (norm_trace_map_ofReal_mul_le (hQ_uv n β) (G ω)).trans
      ((mul_le_mul_of_nonneg_left (hG_bdd ω) hCQ).trans_eq (mul_one _))
  have htrGer_bdd : ∀ ω, ‖(Qℂ * G_er ω).trace‖ ≤ C_Q := fun ω ↦
    (norm_trace_map_ofReal_mul_le (hQ_uv n β) (G_er ω)).trans
      ((mul_le_mul_of_nonneg_left (hGer_bdd ω) hCQ).trans_eq (mul_one _))
  have hdiff_pert : ∀ᵐ ω ∂(P n),
      ‖(Qℂ * G ω).trace - (Qℂ * G_er ω).trace‖ ≤ 2 * C_Q * C₀ / (n + 1 : ℝ) := by
    filter_upwards [hbdd n β, hp_bern n β] with ω ⟨hxω, hyω⟩ hξω
    have hxy_prod : ‖WithLp.toLp 2 (x n β ω)‖ * ‖WithLp.toLp 2 (y n β ω)‖ ≤ C₀ := by
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (x n β ω)‖ - ‖WithLp.toLp 2 (y n β ω)‖)]
    have hξ_le1 : |ξ n β ω| ≤ 1 := by rcases hξω with h | h <;> rw [h] <;> norm_num
    rw [show (Qℂ * G ω).trace - (Qℂ * G_er ω).trace = (Qℂ * (G ω - G_er ω)).trace by
      rw [Matrix.mul_sub, Matrix.trace_sub]]
    have h1 : ‖(Qℂ * (G ω - G_er ω)).trace‖ ≤
        2 * |ξ n β ω| * ‖Qℂ‖ * ‖WithLp.toLp 2 (x n β ω)‖ * ‖WithLp.toLp 2 (y n β ω)‖ /
          z.im ^ 2 := by
      dsimp only [G, G_er]
      rw [symmetricRankTwoSum_eq_erase_add
        (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω) β]
      exact IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_symmVecMulVec_sub_le
        (isHermitian_symmetricRankTwoSumErase _ _ _ β) Qℂ (ξ n β ω) (x n β ω) (y n β ω) hz_ne
    have hz2 : 1 ≤ z.im ^ 2 := by nlinarith
    have hQ_op : ‖Qℂ‖ ≤ C_Q / (n + 1 : ℝ) := (opNorm_map_ofReal_le _).trans (hQ_uv n β)
    have hnum : 2 * |ξ n β ω| * ‖Qℂ‖ * ‖WithLp.toLp 2 (x n β ω)‖ * ‖WithLp.toLp 2 (y n β ω)‖ ≤
        2 * C_Q * C₀ / (n + 1 : ℝ) := by
      calc
        2 * |ξ n β ω| * ‖Qℂ‖ * ‖WithLp.toLp 2 (x n β ω)‖ * ‖WithLp.toLp 2 (y n β ω)‖
            = (2 * |ξ n β ω|) * ‖Qℂ‖ *
                (‖WithLp.toLp 2 (x n β ω)‖ * ‖WithLp.toLp 2 (y n β ω)‖) := by ring
        _ ≤ (2 * 1) * (C_Q / (n + 1 : ℝ)) * C₀ := by
            have hprod0 : 0 ≤ ‖WithLp.toLp 2 (x n β ω)‖ * ‖WithLp.toLp 2 (y n β ω)‖ := by
              positivity
            gcongr
        _ = 2 * C_Q * C₀ / (n + 1 : ℝ) := by ring
    exact h1.trans ((div_le_self (by positivity) hz2).trans hnum)
  have htrG_int : Integrable (fun ω ↦ (Qℂ * G ω).trace) (P n) :=
    integrable_trace_mul_inv_symmetricRankTwoSum (hξ_meas n) (hx_meas n) (hy_meas n) Qℂ hz_ne
  have htrGer_int : Integrable (fun ω ↦ (Qℂ * G_er ω).trace) (P n) := by
    have htr_meas : Measurable (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ (Qℂ * M).trace) :=
      (Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply).comp
        (Measurable.of_eval_matrix _ fun _ _ ↦ by
          simp only [Matrix.mul_apply]
          exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply)
    exact Integrable.of_bound (htr_meas.comp_aemeasurable hGer_meas).aestronglyMeasurable
      C_Q (.of_forall htrGer_bdd)
  have hmean_diff_le :
      ‖∫ ω', (Qℂ * G ω').trace ∂(P n) - ∫ ω', (Qℂ * G_er ω').trace ∂(P n)‖ ≤
        2 * C_Q * C₀ / (n + 1 : ℝ) := by
    rw [← integral_sub htrG_int htrGer_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono_ae (htrG_int.sub htrGer_int).norm
      (integrable_const (2 * C_Q * C₀ / (n + 1 : ℝ))) hdiff_pert
  have hvar_G := integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_le_bdd
    (hiξ n) (hξ2 n) (hx_meas n) (hy_meas n) (hixy n) (hξxy n) Qℂ hz_ne (hbdd n)
  have hvar_G_le :
      ∫ ω, ‖(Qℂ * G ω).trace - ∫ ω', (Qℂ * G ω').trace ∂(P n)‖ ^ 2 ∂(P n) ≤
        4 * C₀ ^ 2 * C_Q ^ 2 * (c₁ + 1) / (n + 1 : ℝ) := by
    have hsum_xi : ∑ γ : Fin (m n), ∫ ω, ξ n γ ω ^ 2 ∂(P n) = (m n : ℝ) * p n := by simp [hp_sq]
    rw [hsum_xi] at hvar_G
    have hz4 : 1 ≤ z.im ^ 4 := one_le_pow₀ hz
    have hQ_sq : ‖Qℂ‖ ^ 2 ≤ (C_Q / (n + 1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((opNorm_map_ofReal_le _).trans (hQ_uv n β)) 2
    have hp_nn : 0 ≤ p n := by rw [← hp_sq n β]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : 4 * C₀ ^ 2 * ‖Qℂ‖ ^ 2 / z.im ^ 4 ≤ 4 * C₀ ^ 2 * (C_Q / (n + 1 : ℝ)) ^ 2 :=
      (div_le_self (by positivity) hz4).trans (by gcongr)
    calc
      ∫ ω, ‖(Qℂ * G ω).trace - ∫ ω', (Qℂ * G ω').trace ∂(P n)‖ ^ 2 ∂(P n)
          ≤ (4 * C₀ ^ 2 * (C_Q / (n + 1 : ℝ)) ^ 2) * ((m n : ℝ) * p n) :=
        hvar_G.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      _ = 4 * C₀ ^ 2 * C_Q ^ 2 * (((m n : ℝ) / (n + 1 : ℝ)) * p n) / (n + 1 : ℝ) := by
        field_simp [hn1.ne']
      _ ≤ 4 * C₀ ^ 2 * C_Q ^ 2 * (c₁ + 1) / (n + 1 : ℝ) := by gcongr
  have hvar_Ger_le :
      ∫ ω, ‖(G_er ω * Qℂ).trace - ∫ ω', (G_er ω' * Qℂ).trace ∂(P n)‖ ^ 2 ∂(P n) ≤
        12 * C₀ ^ 2 * C_Q ^ 2 * (c₁ + 1) / (n + 1 : ℝ) +
          24 * (2 * C_Q * C₀ / (n + 1 : ℝ)) ^ 2 := by
    have hlp2 : MemLp (fun ω ↦ (Qℂ * G ω).trace - ∫ ω', (Qℂ * G ω').trace ∂(P n)) 2 (P n) :=
      (MemLp.of_bound htrG_int.aestronglyMeasurable C_Q (.of_forall htrG_bdd)).sub (memLp_const _)
    have hlp2_er : MemLp (fun ω ↦ (G_er ω * Qℂ).trace -
        ∫ ω', (G_er ω' * Qℂ).trace ∂(P n)) 2 (P n) :=
      ((MemLp.of_bound htrGer_int.aestronglyMeasurable C_Q (.of_forall htrGer_bdd)).sub
        (memLp_const (∫ ω', (Qℂ * G_er ω').trace ∂(P n)))).ae_eq (.of_forall fun ω ↦ by
          simp only [Pi.sub_apply, Matrix.trace_mul_comm (G_er ω) Qℂ,
            show ∫ ω', (G_er ω' * Qℂ).trace ∂(P n) = ∫ ω', (Qℂ * G_er ω').trace ∂(P n) from
              integral_congr_ae (.of_forall fun ω' ↦ Matrix.trace_mul_comm (G_er ω') Qℂ)])
    have hint2 := (memLp_two_iff_integrable_sq_norm hlp2.aestronglyMeasurable).mp hlp2
    have htot := integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm hlp2_er.aestronglyMeasurable).mp hlp2_er)
      ((hint2.const_mul 3).add (integrable_const (24 * (2 * C_Q * C₀ / (n + 1 : ℝ)) ^ 2)))
      (hdiff_pert.mono fun ω hω ↦ by
        dsimp only [Pi.add_apply]
        have hrew : (G_er ω * Qℂ).trace - ∫ ω', (G_er ω' * Qℂ).trace ∂(P n) =
            ((Qℂ * G_er ω).trace - (Qℂ * G ω).trace) +
              ((Qℂ * G ω).trace - ∫ ω', (Qℂ * G ω').trace ∂(P n)) +
              (∫ ω', (Qℂ * G ω').trace ∂(P n) - ∫ ω', (Qℂ * G_er ω').trace ∂(P n)) := by
          rw [Matrix.trace_mul_comm (G_er ω) Qℂ,
            show ∫ ω', (G_er ω' * Qℂ).trace ∂(P n) = ∫ ω', (Qℂ * G_er ω').trace ∂(P n) from
              integral_congr_ae (.of_forall fun ω' ↦ Matrix.trace_mul_comm (G_er ω') Qℂ)]
          ring
        rw [hrew]; refine norm_add_three_sq_le.trans ?_
        rw [norm_sub_rev (Qℂ * G_er ω).trace]
        have h1 : 3 * ‖(Qℂ * G ω).trace - (Qℂ * G_er ω).trace‖ ^ 2 ≤
            3 * (2 * C_Q * C₀ / (n + 1 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) zero_le_three
        have h3 : 3 * ‖∫ ω', (Qℂ * G ω').trace ∂(P n) - ∫ ω', (Qℂ * G_er ω').trace ∂(P n)‖ ^ 2 ≤
            3 * (2 * C_Q * C₀ / (n + 1 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmean_diff_le 2) zero_le_three
        linarith [h1, h3, sq_nonneg (2 * C_Q * C₀ / (n + 1 : ℝ))])
    dsimp only [Pi.add_apply] at htot
    rw [integral_add (hint2.const_mul 3) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at htot
    have hvar_G_le' :
        ∫ a, ‖(Qℂ * G a).trace - ∫ ω', (Qℂ * G ω').trace ∂(P n)‖ ^ 2 ∂(P n) ≤
          4 * C₀ ^ 2 * C_Q ^ 2 * (c₁ + 1) / (n + 1 : ℝ) := hvar_G_le
    refine htot.trans ?_
    linarith [hvar_G_le', show 3 * (4 * C₀ ^ 2 * C_Q ^ 2 * (c₁ + 1) / (n + 1 : ℝ)) =
      12 * C₀ ^ 2 * C_Q ^ 2 * (c₁ + 1) / (n + 1 : ℝ) by ring]
  have hquad_lp2 : MemLp (fun ω ↦ vecOfReal (u n β ω) ⬝ᵥ (G_er ω *ᵥ vecOfReal (v n β ω)))
      2 (P n) := by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
      rw [h4, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
    refine ((hu4 n β).norm.fun_mul (hv4 n β).norm).mono'
      (aemeasurable_dotProduct_mulVec_vecOfReal (aemeasurable_of_memLp_toLp (hu4 n β))
        (aemeasurable_of_memLp_toLp (hv4 n β)) hGer_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ (norm_dotProduct_mulVec_vecOfReal_le (G_er ω) _ _).trans ?_)
    have h1 : ‖G_er ω‖ * ‖WithLp.toLp 2 (u n β ω)‖ * ‖WithLp.toLp 2 (v n β ω)‖ ≤
        1 * ‖WithLp.toLp 2 (u n β ω)‖ * ‖WithLp.toLp 2 (v n β ω)‖ := by gcongr; exact hGer_bdd ω
    simpa using h1
  have hint_sub (c : ℂ) : Integrable (fun ω ↦ ‖vecOfReal (u n β ω) ⬝ᵥ
      (G_er ω *ᵥ vecOfReal (v n β ω)) - c‖ ^ 2) (P n) :=
    (memLp_two_iff_integrable_sq_norm
      (hquad_lp2.sub (memLp_const c)).aestronglyMeasurable).mp (hquad_lp2.sub (memLp_const c))
  have htot := integral_mono (hint_sub _) (((hint_sub _).const_mul 2).add (integrable_const _))
    fun ω ↦ by
      rw [show vecOfReal (u n β ω) ⬝ᵥ (G_er ω *ᵥ vecOfReal (v n β ω)) -
          ∫ ω', (Qℂ * G ω').trace ∂(P n) =
          (vecOfReal (u n β ω) ⬝ᵥ (G_er ω *ᵥ vecOfReal (v n β ω)) -
            ∫ ω', vecOfReal (u n β ω') ⬝ᵥ (G_er ω' *ᵥ vecOfReal (v n β ω')) ∂(P n)) +
            (∫ ω', (Qℂ * G_er ω').trace ∂(P n) - ∫ ω', (Qℂ * G ω').trace ∂(P n)) by
        rw [hmean_Ger]; ring]
      exact norm_add_sq_le_two
  dsimp only [Pi.add_apply] at htot
  rw [integral_add ((hint_sub _).const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at htot
  have hsq_step : (2 * C_Q * C₀ / (n + 1 : ℝ)) ^ 2 ≤ 4 * C_Q ^ 2 * C₀ ^ 2 / (n + 1 : ℝ) := by
    rw [show (2 * C_Q * C₀ / (n + 1 : ℝ)) ^ 2 =
      (4 * C_Q ^ 2 * C₀ ^ 2 / (n + 1 : ℝ)) / (n + 1 : ℝ) by ring]
    exact div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ n + 1)
  have hmean_rev : ‖∫ ω', (Qℂ * G_er ω').trace ∂(P n) - ∫ ω', (Qℂ * G ω').trace ∂(P n)‖ ^ 2 ≤
      (2 * C_Q * C₀ / (n + 1 : ℝ)) ^ 2 := by
    rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) hmean_diff_le 2
  have h1 : 2 * (2 * (ε / 6) * 1 ^ 2) = 2 * (ε / 3) := by ring
  have h2 : 2 * (12 * C₀ ^ 2 * C_Q ^ 2 * (c₁ + 1) / (n + 1 : ℝ) +
      24 * (4 * C_Q ^ 2 * C₀ ^ 2 / (n + 1 : ℝ))) +
      2 * (4 * C_Q ^ 2 * C₀ ^ 2 / (n + 1 : ℝ)) ≤ K_tail / (n + 1 : ℝ) := by
    dsimp only [K_tail]; rw [le_div_iff₀ hn1]; field_simp [hn1.ne']; linarith
  refine htot.trans_lt ?_
  linarith

/-- Hilbert–Schmidt cross-covariance vanishing bound `m⁻¹ ∑ β E[|Tr(Q^{xyβ} G_n)|] → 0` under
Clause (vi). -/
theorem tendsto_avg_norm_trace_crossMoment_mul_inv_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hξ_meas : ∀ n α, AEMeasurable (ξ n α) (P n))
    {x y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hx_meas : ∀ n α, AEMeasurable (x n α) (P n))
    (hy_meas : ∀ n α, AEMeasurable (y n α) (P n))
    (hclause6 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) *
      (Matrix.of fun i j ↦ ((m n : ℝ)⁻¹) * ∑ α : Fin (m n),
        |crossMomentMatrix (P n) (x n α) (y n α) i j|).matrixFrobNorm ^ 2) atTop (𝓝 0))
    {z : ℂ} (hz : 1 ≤ z.im) :
    Tendsto (fun n ↦ ((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
      ∫ ω, ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal *
        ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
          Complex.ofReal - z • 1)⁻¹).trace‖ ∂(P n)) atTop (𝓝 0) := by
  have hz_ne : z.im ≠ 0 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  filter_upwards [hclause6.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ ^ 2))]
    with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn ⊢
  let G : Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun ω ↦
    ((symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω) (fun α ↦ y n α ω)).map
      Complex.ofReal - z • 1)⁻¹
  let Qxy_avg : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ ((m n : ℝ)⁻¹) * ∑ α : Fin (m n),
      |crossMomentMatrix (P n) (x n α) (y n α) i j|
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hG_bdd : ∀ ω, ‖G ω‖ ≤ 1 := fun ω ↦ by
    have h1 : ‖G ω‖ ≤ z.im⁻¹ := by
      simpa [G, abs_of_pos (by linarith : 0 < z.im)] using
        (isHermitian_symmetricRankTwoSum (fun α ↦ ξ n α ω) (fun α ↦ x n α ω)
          (fun α ↦ y n α ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_ne
    exact h1.trans (inv_le_one_of_one_le₀ hz)
  have hint_β (β : Fin (m n)) :
      Integrable (fun ω ↦ ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal *
        G ω).trace‖) (P n) :=
    (integrable_trace_mul_inv_symmetricRankTwoSum (hξ_meas n) (hx_meas n) (hy_meas n)
      ((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal) hz_ne).norm
  have hpt (ω : Ω n) :
      ((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
        ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal * G ω).trace‖ ≤
        δ := by
    have h1 : ((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
        ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal * G ω).trace‖ ≤
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Qxy_avg i j * ‖G ω j i‖ := by
      have hterm_le (β : Fin (m n)) :
          ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal * G ω).trace‖ ≤
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              |crossMomentMatrix (P n) (x n β) (y n β) i j| * ‖G ω j i‖ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ((m n : ℝ)⁻¹) * ∑ β : Fin (m n),
            ‖((crossMomentMatrix (P n) (x n β) (y n β)).map Complex.ofReal * G ω).trace‖
            ≤ ((m n : ℝ)⁻¹) * ∑ β : Fin (m n), ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                |crossMomentMatrix (P n) (x n β) (y n β) i j| * ‖G ω j i‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ hterm_le β) (by positivity)
        _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Qxy_avg i j * ‖G ω j i‖ := by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [Qxy_avg, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    have hij (i j : Fin (n + 1)) :
        Qxy_avg i j * ‖G ω j i‖ ≤
          (2 * δ)⁻¹ * ((n + 1 : ℝ) * Qxy_avg i j ^ 2) +
            (δ / (2 * (n + 1 : ℝ))) * ‖G ω j i‖ ^ 2 := by
      have hsq := sq_nonneg ((n + 1 : ℝ) * Qxy_avg i j - δ * ‖G ω j i‖)
      have hrhs : ((2 * δ)⁻¹ * ((n + 1 : ℝ) * Qxy_avg i j ^ 2) +
          (δ / (2 * (n + 1 : ℝ))) * ‖G ω j i‖ ^ 2) * (2 * δ * (n + 1 : ℝ)) =
          (n + 1 : ℝ) ^ 2 * Qxy_avg i j ^ 2 + δ ^ 2 * ‖G ω j i‖ ^ 2 := by
        field_simp [hδ.ne', hn1.ne']
      exact le_of_mul_le_mul_right (by rw [hrhs]; nlinarith) (by positivity)
    have h2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Qxy_avg i j * ‖G ω j i‖ ≤
        (2 * δ)⁻¹ * ((n + 1 : ℝ) * Qxy_avg.matrixFrobNorm ^ 2) +
          (δ / (2 * (n + 1 : ℝ))) * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖G ω j i‖ ^ 2 := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j).trans_eq ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [Matrix.matrixFrobNorm_sq_real]
    have hG_frob : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖G ω j i‖ ^ 2 ≤ n + 1 := by
      rw [Finset.sum_comm]
      have hb := sum_sq_norm_entry_le_card_mul_opNorm_sq (G ω)
      have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
      rw [hcard] at hb
      have h1 : ‖G ω‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (G ω), hG_bdd ω]
      nlinarith
    have ha : (2 * δ)⁻¹ * ((n + 1 : ℝ) * Qxy_avg.matrixFrobNorm ^ 2) ≤ (2 * δ)⁻¹ * δ ^ 2 :=
      mul_le_mul_of_nonneg_left hn.le (by positivity)
    have hb : (δ / (2 * (n + 1 : ℝ))) * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖G ω j i‖ ^ 2 ≤
        (δ / (2 * (n + 1 : ℝ))) * (n + 1 : ℝ) :=
      mul_le_mul_of_nonneg_left hG_frob (by positivity)
    have hsimpl : (2 * δ)⁻¹ * δ ^ 2 + (δ / (2 * (n + 1 : ℝ))) * (n + 1 : ℝ) = δ := by
      field_simp [hδ.ne', hn1.ne']; ring
    linarith [h1.trans h2]
  rw [← integral_finsetSum Finset.univ fun β _ ↦ hint_β β, ← integral_const_mul]
  have hint_tot := integral_mono
    ((integrable_finsetSum Finset.univ fun β _ ↦ hint_β β).const_mul ((m n : ℝ)⁻¹))
    (integrable_const δ) hpt
  rw [integral_const, probReal_univ, one_smul] at hint_tot
  dsimp only [δ] at hint_tot
  exact hint_tot.trans_lt (by linarith)

end LeaveOneOutConcentration

/-! ### 4. Woodbury numerator and measurability/integrability helpers -/

section WoodburyHelpers

/-- Bilinear numerator arising in the rank-two Woodbury identity for `Tr(K G)`. -/
def woodburyRankTwoNum {ι : Type*} [Fintype ι] (K G : Matrix ι ι ℂ) (u v : ι → ℝ) : ℂ :=
  (vecOfReal v ⬝ᵥ ((K * G) *ᵥ vecOfReal u)) * (1 + vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal v)) -
    (vecOfReal v ⬝ᵥ ((K * G) *ᵥ vecOfReal v)) * (vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal u))

/-- Definitional expansion of `woodburyRankTwoNum`. -/
theorem woodburyRankTwoNum_def {ι : Type*} [Fintype ι] (K G : Matrix ι ι ℂ) (u v : ι → ℝ) :
    woodburyRankTwoNum K G u v =
      (vecOfReal v ⬝ᵥ ((K * G) *ᵥ vecOfReal u)) * (1 + vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal v)) -
        (vecOfReal v ⬝ᵥ ((K * G) *ᵥ vecOfReal v)) * (vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal u)) := by
  rfl

/-- Left multiplication by a deterministic complex matrix preserves `AEMeasurable`. -/
lemma aemeasurable_matrix_mul_const {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {G : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hG : AEMeasurable G P) :
    AEMeasurable (fun ω ↦ K * G ω) P :=
  (Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul Matrix.measurable_apply).comp_aemeasurable hG

/-- Uniform bound on `‖𝔼[Tr(Q M)]‖` when `‖Q‖ ≤ B / (n + 1)` and `‖M ω‖ ≤ C_M`. -/
lemma norm_integral_trace_map_mul_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hQ : ‖Q‖ ≤ B / (n + 1 : ℝ)) {M : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {C_M : ℝ} (hM : ∀ ω, ‖M ω‖ ≤ C_M) :
    ‖∫ ω, (Q.map Complex.ofReal * M ω).trace ∂P‖ ≤ B * C_M :=
  (norm_integral_le_of_norm_le_const (C := B * C_M) (.of_forall fun ω ↦
    (norm_trace_map_ofReal_mul_le hQ (M ω)).trans
      (mul_le_mul_of_nonneg_left (hM ω) hB))).trans_eq (by simp)

/-- Euclidean norm-squared bound transfers across `(u, v) ∈ {(x, y), (y, x)}`. -/
lemma huv_toLp_norm_sq_le {n : ℕ} {x y u v : Fin (n + 1) → ℝ} {C₀ : ℝ}
    (hx : ‖WithLp.toLp 2 x‖ ^ 2 ≤ C₀) (hy : ‖WithLp.toLp 2 y‖ ^ 2 ≤ C₀)
    (huv : (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    ‖WithLp.toLp 2 u‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 v‖ ^ 2 ≤ C₀ := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx, hy⟩
  · exact ⟨hy, hx⟩

/-- Operator-norm bound `‖(A - z I)⁻¹‖ ≤ 1` when `1 ≤ z.im`. -/
lemma resolvent_bdd_one {m n : ℕ} (ξ : Fin m → ℝ)
    (x y : Fin m → Fin (n + 1) → ℝ) {z : ℂ} (hz : 1 ≤ z.im) :
    ‖((symmetricRankTwoSum ξ x y).map Complex.ofReal - z • 1)⁻¹‖ ≤ 1 := by
  have hz_pos : 0 < z.im := by linarith
  have h1 : ‖((symmetricRankTwoSum ξ x y).map Complex.ofReal - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
    simpa [abs_of_pos hz_pos] using
      (isHermitian_symmetricRankTwoSum ξ x y).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_pos.ne'
  exact h1.trans (inv_le_one_of_one_le₀ hz)

/-- Operator-norm bound `‖(A^{(β)} - z I)⁻¹‖ ≤ 1` when `1 ≤ z.im`. -/
lemma resolventErase_bdd_one {m n : ℕ} (ξ : Fin m → ℝ)
    (x y : Fin m → Fin (n + 1) → ℝ) (β : Fin m) {z : ℂ} (hz : 1 ≤ z.im) :
    ‖((symmetricRankTwoSumErase ξ x y β).map Complex.ofReal - z • 1)⁻¹‖ ≤ 1 := by
  have hz_pos : 0 < z.im := by linarith
  have h1 : ‖((symmetricRankTwoSumErase ξ x y β).map Complex.ofReal - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
    simpa [Matrix.one_mul, abs_of_pos hz_pos] using
      norm_mul_inv_symmetricRankTwoSumErase_le ξ x y 1 β hz_pos.ne'
  exact h1.trans (inv_le_one_of_one_le₀ hz)

/-- Entrywise `AEMeasurable` property of `symmetricRankTwoSum`. -/
lemma aemeasurable_symmetricRankTwoSum_entry {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {ξ : Fin m → Ω → ℝ} (hξ : ∀ α, AEMeasurable (ξ α) P)
    {x y : Fin m → Ω → Fin (n + 1) → ℝ}
    (hx : ∀ α, AEMeasurable (x α) P) (hy : ∀ α, AEMeasurable (y α) P)
    (i j : Fin (n + 1)) :
    AEMeasurable (fun ω ↦
      symmetricRankTwoSum (fun α ↦ ξ α ω) (fun α ↦ x α ω) (fun α ↦ y α ω) i j) P := by
  simp_rw [symmetricRankTwoSum_apply]
  exact Finset.aemeasurable_fun_sum _ fun α _ ↦ (hξ α).mul
    ((((measurable_pi_apply i).comp_aemeasurable (hy α)).mul
      ((measurable_pi_apply j).comp_aemeasurable (hx α))).add
      (((measurable_pi_apply i).comp_aemeasurable (hx α)).mul
        ((measurable_pi_apply j).comp_aemeasurable (hy α))))

/-- Centered quadratic form `a ⬝ᵥ G b - c` belongs to `Lp 2` when `a, b ∈ Lp 4` and `‖G‖ ≤ 1`. -/
lemma memLp_dotProduct_mulVec_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hG_m : AEMeasurable G P) (hG_b : ∀ ω, ‖G ω‖ ≤ 1)
    {a b : Ω → Fin (n + 1) → ℝ}
    (ha4 : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P)
    (hb4 : MemLp (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P) (c : ℂ) :
    MemLp (fun ω ↦ vecOfReal (a ω) ⬝ᵥ (G ω *ᵥ vecOfReal (b ω)) - c) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hlp : MemLp (fun ω ↦ vecOfReal (a ω) ⬝ᵥ (G ω *ᵥ vecOfReal (b ω))) 2 P := by
    refine ((ha4.norm.fun_mul hb4.norm)).mono'
      (aemeasurable_dotProduct_mulVec_vecOfReal (aemeasurable_of_memLp_toLp ha4)
        (aemeasurable_of_memLp_toLp hb4) hG_m).aestronglyMeasurable
      (.of_forall fun ω ↦ (norm_dotProduct_mulVec_vecOfReal_le (G ω) _ _).trans ?_)
    have h1 : ‖G ω‖ * ‖WithLp.toLp 2 (a ω)‖ * ‖WithLp.toLp 2 (b ω)‖ ≤
        1 * ‖WithLp.toLp 2 (a ω)‖ * ‖WithLp.toLp 2 (b ω)‖ := by gcongr; exact hG_b ω
    simpa using h1
  exact hlp.sub (memLp_const c)

/-- `AEMeasurable` property of the rank-two Woodbury denominator `rankTwoDenom (G ω) 1 x y`. -/
lemma aemeasurable_rankTwoDenom {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {G : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hG_m : AEMeasurable G P)
    {x y : Ω → Fin (n + 1) → ℝ} (hx_m : AEMeasurable x P) (hy_m : AEMeasurable y P) :
    AEMeasurable (fun ω ↦ rankTwoDenom (G ω) 1 (x ω) (y ω)) P := by
  simp_rw [rankTwoDenom_def, Complex.ofReal_one, one_mul, one_pow, one_mul, sq]
  have hxy := (aemeasurable_const (b := (1 : ℂ))).add
    (aemeasurable_dotProduct_mulVec_vecOfReal hx_m hy_m hG_m)
  exact (hxy.mul hxy).sub ((aemeasurable_dotProduct_mulVec_vecOfReal hy_m hy_m hG_m).mul
    (aemeasurable_dotProduct_mulVec_vecOfReal hx_m hx_m hG_m))

/-- Integrability of `Tr(M G_er ω)` when `‖G_er ω‖ ≤ 1`. -/
lemma integrable_trace_mul_erase {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {G_er : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hGer_m : AEMeasurable G_er P) (hGer_b : ∀ ω, ‖G_er ω‖ ≤ 1)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Integrable (fun ω ↦ (M * G_er ω).trace) P := by
  have hmeas : AEMeasurable (fun ω ↦ (M * G_er ω).trace) P := by
    simp_rw [Matrix.trace, Matrix.diag_apply]
    exact Finset.aemeasurable_fun_sum _ fun i _ ↦
      Matrix.measurable_apply.comp_aemeasurable (aemeasurable_matrix_mul_const M hGer_m)
  exact Integrable.of_bound hmeas.aestronglyMeasurable ((n + 1 : ℝ) * ‖M‖) (.of_forall fun ω ↦
    (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans (by
      have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
      rw [hcard]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hGer_b ω)
        (norm_nonneg _)).trans_eq (mul_one _))))

/-- Rank-two resolvent perturbation bound `‖Tr(M G^{(β)}) - Tr(M G)‖ ≤ 2 B C₀ / (n + 1)`. -/
lemma norm_trace_mul_erase_sub_le {m n : ℕ} (ξ : Fin m → ℝ)
    (x y : Fin m → Fin (n + 1) → ℝ) (β : Fin m)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {B C₀ : ℝ} (hB : 0 ≤ B)
    (hM : ‖M‖ ≤ B / (n + 1 : ℝ)) (hξ : ξ β = 0 ∨ ξ β = 1)
    (hx : ‖WithLp.toLp 2 (x β)‖ ^ 2 ≤ C₀) (hy : ‖WithLp.toLp 2 (y β)‖ ^ 2 ≤ C₀)
    {z : ℂ} (hz : 1 ≤ z.im) :
    ‖(M * ((symmetricRankTwoSumErase ξ x y β).map Complex.ofReal - z • 1)⁻¹).trace -
      (M * ((symmetricRankTwoSum ξ x y).map Complex.ofReal - z • 1)⁻¹).trace‖ ≤
      2 * B * C₀ / (n + 1 : ℝ) := by
  have hz_ne : z.im ≠ 0 := by linarith
  have hxy_prod : ‖WithLp.toLp 2 (x β)‖ * ‖WithLp.toLp 2 (y β)‖ ≤ C₀ := by
    nlinarith [sq_nonneg (‖WithLp.toLp 2 (x β)‖ - ‖WithLp.toLp 2 (y β)‖)]
  have hξ_le1 : |ξ β| ≤ 1 := by rcases hξ with h | h <;> rw [h] <;> norm_num
  rw [show (M * ((symmetricRankTwoSumErase ξ x y β).map Complex.ofReal - z • 1)⁻¹).trace -
      (M * ((symmetricRankTwoSum ξ x y).map Complex.ofReal - z • 1)⁻¹).trace =
      -((M * (((symmetricRankTwoSum ξ x y).map Complex.ofReal - z • 1)⁻¹ -
        ((symmetricRankTwoSumErase ξ x y β).map Complex.ofReal - z • 1)⁻¹)).trace) by
    rw [Matrix.mul_sub, Matrix.trace_sub]; ring, norm_neg]
  have h1 : ‖(M * (((symmetricRankTwoSum ξ x y).map Complex.ofReal - z • 1)⁻¹ -
      ((symmetricRankTwoSumErase ξ x y β).map Complex.ofReal - z • 1)⁻¹)).trace‖ ≤
      2 * |ξ β| * ‖M‖ * ‖WithLp.toLp 2 (x β)‖ * ‖WithLp.toLp 2 (y β)‖ / z.im ^ 2 := by
    rw [symmetricRankTwoSum_eq_erase_add ξ x y β]
    exact IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_symmVecMulVec_sub_le
      (isHermitian_symmetricRankTwoSumErase ξ x y β) M (ξ β) (x β) (y β) hz_ne
  have hz2 : 1 ≤ z.im ^ 2 := by nlinarith
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hnum : 2 * |ξ β| * ‖M‖ * ‖WithLp.toLp 2 (x β)‖ * ‖WithLp.toLp 2 (y β)‖ ≤
      2 * B * C₀ / (n + 1 : ℝ) := by
    calc
      2 * |ξ β| * ‖M‖ * ‖WithLp.toLp 2 (x β)‖ * ‖WithLp.toLp 2 (y β)‖
          = (2 * |ξ β|) * ‖M‖ * (‖WithLp.toLp 2 (x β)‖ * ‖WithLp.toLp 2 (y β)‖) := by ring
      _ ≤ (2 * 1) * (B / (n + 1 : ℝ)) * C₀ := by
          have hprod0 : 0 ≤ ‖WithLp.toLp 2 (x β)‖ * ‖WithLp.toLp 2 (y β)‖ := by positivity
          gcongr
      _ = 2 * B * C₀ / (n + 1 : ℝ) := by ring
  exact h1.trans ((div_le_self (by positivity) hz2).trans hnum)

/-- Integrability and `L¹` bound for `f ω * (g ω - c)` when `‖f ω‖ ≤ B` a.e. -/
lemma norm_integral_mul_sub_const_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℂ} {B : ℝ} (hf_int : Integrable f P)
    (hf_bdd : ∀ᵐ ω ∂P, ‖f ω‖ ≤ B) (hg_int : Integrable g P) (c : ℂ) :
    Integrable (fun ω ↦ f ω * (g ω - c)) P ∧
      ‖∫ ω, f ω * (g ω - c) ∂P‖ ≤ B * ∫ ω, ‖g ω - c‖ ∂P := by
  have hg_sub := hg_int.sub (integrable_const c)
  have hdom : Integrable (fun ω ↦ B * ‖g ω - c‖) P := hg_sub.norm.const_mul B
  have hae : ∀ᵐ ω ∂P, ‖f ω * (g ω - c)‖ ≤ B * ‖g ω - c‖ :=
    hf_bdd.mono fun ω hω ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have hint : Integrable (fun ω ↦ f ω * (g ω - c)) P :=
    hdom.mono' (hf_int.aestronglyMeasurable.mul hg_sub.aestronglyMeasurable) hae
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
  exact (integral_mono_ae hint.norm hdom hae).trans_eq (integral_const_mul B _)

/-- Integrability of `ξ * (a ⬝ᵥ (K * G) *ᵥ b)` under bounded Euclidean norms and `‖G‖ ≤ 1`. -/
lemma integrable_xi_mul_dotProduct_mulVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ_m : AEMeasurable ξ P)
    (hξ_b : ∀ᵐ ω ∂P, ξ ω = 0 ∨ ξ ω = 1)
    {a b : Ω → Fin (n + 1) → ℝ} (ha_m : AEMeasurable a P) (hb_m : AEMeasurable b P)
    {C₀ : ℝ} (ha_b : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (a ω)‖ ^ 2 ≤ C₀)
    (hb_b : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (b ω)‖ ^ 2 ≤ C₀)
    {G : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hG_m : AEMeasurable G P)
    (hG_b : ∀ ω, ‖G ω‖ ≤ 1) {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {C_K : ℝ} (hCK : 0 ≤ C_K) (hK_b : ‖K‖ ≤ C_K) :
    Integrable (fun ω ↦ (ξ ω : ℂ) *
      (vecOfReal (a ω) ⬝ᵥ ((K * G ω) *ᵥ vecOfReal (b ω)))) P := by
  have hKM_m := aemeasurable_matrix_mul_const K hG_m
  refine Integrable.of_bound
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable hξ_m).mul
      (aemeasurable_dotProduct_mulVec_vecOfReal ha_m hb_m hKM_m)).aestronglyMeasurable
    (C_K * C₀) ?_
  filter_upwards [hξ_b, ha_b, hb_b] with ω hξω haω hbω
  have hξ_le : |ξ ω| ≤ 1 := by rcases hξω with h | h <;> rw [h] <;> norm_num
  have hKM_b : ‖K * G ω‖ ≤ C_K :=
    (norm_mul_le _ _).trans ((mul_le_mul hK_b (hG_b ω) (norm_nonneg _) hCK).trans_eq (mul_one _))
  have hq := norm_dotProduct_mulVec_vecOfReal_le_of_sq hCK hKM_b haω hbω
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg (vecOfReal (a ω) ⬝ᵥ ((K * G ω) *ᵥ vecOfReal (b ω)))]

/-- Hilbert–Schmidt entrywise bound for averaged cross-moment matrices against `M ω`. -/
lemma avg_crossMoment_entry_norm_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {C_K : ℝ} (hCK : 0 ≤ C_K) (hM_b : ∀ ω, ‖M ω‖ ≤ C_K)
    (hint_M : ∀ i j : Fin (n + 1), Integrable (fun ω ↦ ‖M ω i j‖) P)
    (Q : Fin m → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) {δ_c : ℝ} (hδc : 0 < δ_c)
    (hQ_frob : (n + 1 : ℝ) *
      (Matrix.of fun i j ↦ ((m : ℝ)⁻¹) * ∑ α : Fin m, |Q α i j|).matrixFrobNorm ^ 2 ≤ δ_c ^ 2) :
    ((m : ℝ)⁻¹) * ∑ β : Fin m, ∫ ω, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ‖M ω i j‖ * (|Q β i j| + |Q β j i|) ∂P ≤ 2 * C_K * δ_c := by
  let Qavg : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ ((m : ℝ)⁻¹) * ∑ α : Fin m, |Q α i j|
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hcomm (β : Fin m) :
      ∫ ω, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M ω i j‖ * (|Q β i j| + |Q β j i|) ∂P =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (∫ ω, ‖M ω i j‖ ∂P) * (|Q β i j| + |Q β j i|) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint_M i j).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_M i j).mul_const _,
      Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _]
  simp_rw [hcomm]
  have hsum_eq :
      ((m : ℝ)⁻¹) * ∑ β : Fin m, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (∫ ω, ‖M ω i j‖ ∂P) * (|Q β i j| + |Q β j i|) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∫ ω, (Qavg i j + Qavg j i) * ‖M ω i j‖ ∂P := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    simp only [Qavg, Matrix.of_apply, add_mul, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsum_eq]
  simp_rw [← integral_finsetSum _ fun j _ ↦ (hint_M _ j).const_mul _]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hint_M i j).const_mul _]
  refine (integral_mono (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hint_M i j).const_mul _) (integrable_const (2 * C_K * δ_c)) fun ω ↦ ?_).trans_eq (by simp)
  have hM_frob : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M ω i j‖ ^ 2 ≤
      (n + 1 : ℝ) * C_K ^ 2 := by
    have hb := sum_sq_norm_entry_le_card_mul_opNorm_sq (M ω)
    have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
    rw [hcard] at hb
    have h1 : ‖M ω‖ ^ 2 ≤ C_K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM_b ω) 2
    nlinarith
  have hQ_frob_eq : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (Qavg i j ^ 2 + Qavg j i ^ 2) = 2 * Qavg.matrixFrobNorm ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ Qavg j i ^ 2), ← two_mul, Matrix.matrixFrobNorm_sq_real]
  have hQ_sum_sq : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (Qavg i j + Qavg j i) ^ 2 ≤
      4 * Qavg.matrixFrobNorm ^ 2 := by
    calc
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (Qavg i j + Qavg j i) ^ 2
          ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 2 * (Qavg i j ^ 2 + Qavg j i ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        nlinarith [sq_nonneg (Qavg i j - Qavg j i)]
      _ = 2 * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (Qavg i j ^ 2 + Qavg j i ^ 2) := by
        simp_rw [← Finset.mul_sum]
      _ = 4 * Qavg.matrixFrobNorm ^ 2 := by rw [hQ_frob_eq]; ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
    (fun p ↦ Qavg p.1 p.2 + Qavg p.2 p.1) (fun p ↦ ‖M ω p.1 p.2‖)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
  have hleft_sq : Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (Qavg i j + Qavg j i) ^ 2) ≤
      2 * δ_c / Real.sqrt (n + 1 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hn1.le]
    refine hQ_sum_sq.trans ?_
    rw [le_div_iff₀ hn1]
    nlinarith [hQ_frob]
  have hright_sq : Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M ω i j‖ ^ 2) ≤
      Real.sqrt (n + 1 : ℝ) * C_K := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn1.le]
    exact hM_frob
  calc
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (Qavg i j + Qavg j i) * ‖M ω i j‖
        ≤ Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (Qavg i j + Qavg j i) ^ 2) *
            Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M ω i j‖ ^ 2) := hcs
    _ ≤ (2 * δ_c / Real.sqrt (n + 1 : ℝ)) * (Real.sqrt (n + 1 : ℝ) * C_K) := by gcongr
    _ = 2 * C_K * δ_c := by
      have hsq_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
      field_simp [hsq_ne]

end WoodburyHelpers

end Papers.arxiv_2103_03204
