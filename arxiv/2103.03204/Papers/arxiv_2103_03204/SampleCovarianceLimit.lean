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
# Sample Covariance Spectral Limit with Different Correlations (`arXiv:2103.03204v1`)

This module formalizes the self-averaging variance estimates (`Lemma \ref{l:var}`), tilted-weight
total-variation moment bounds, resolvent trace identities, and Fubini conditional expectation
bridge for the sample-covariance-type ensemble
`L_n = ∑_{α=1}^{m_n} ξ_{n,α} y_{n,α} y_{n,α}ᵀ`:

1. Variance (`Lemma \ref{l:var}`):
   `Papers.«arxiv-2103.03204».tendsto_integral_norm_trace_weightedRankOneSum_sub_mean_sq_zero`,
   `Papers.«arxiv-2103.03204».integral_norm_trace_weightedRankOneSum_sub_mean_sq_le_inv`,
   and the normalized `O((n + 1)⁻¹)` uniform bound and limit for `(n + 1)⁻¹ Tr(K G_n(z))`.
2. `Papers.«arxiv-2103.03204».signedWeight_totalVariation_moment_le` and
   `Papers.«arxiv-2103.03204».norm_complexIntegral_tilted_le_of_poly`: total-variation moment
   bounds for `p ∈ {1, 2, 3}` under `HasSignedWeightLimit`.
3. `Papers.«arxiv-2103.03204».eval_tiltedWeightSignedMeasure_div_one_add`: Fubini evaluation of
   `(m / (n + 1)) E[ξ_α (u, K G_0 u) / (1 + ξ_α (u, G_0 u))]` against `tiltedWeightSignedMeasure`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `\label{l:var}`, `\eqref{TrG}`, `\eqref{TrQG}`, `\eqref{fn1}`, `\eqref{fn3}`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204


/-! ### 1. Matrix norm helpers and Lemma `l:var` (self-averaging variance bounds) -/

section SelfAveragingVariance

private lemma norm_trace_mul_map_ofReal_le {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (B : Matrix ι ι ℝ) :
    ‖(M * B.map Complex.ofReal).trace‖ ≤
      Real.sqrt (∑ p : ι × ι, ‖M p.1 p.2‖ ^ 2) * B.matrixFrobNorm := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
  calc
    ‖∑ i : ι, ∑ j : ι, M i j * (B j i : ℂ)‖
        ≤ ∑ i : ι, ‖∑ j : ι, M i j * (B j i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ‖M i j‖ * |B j i| :=
      Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    _ = ∑ p : ι × ι, ‖M p.1 p.2‖ * |B p.2 p.1| :=
      (Fintype.sum_prod_type (fun p : ι × ι ↦ ‖M p.1 p.2‖ * |B p.2 p.1|)).symm
    _ ≤ Real.sqrt (∑ p : ι × ι, ‖M p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : ι × ι, |B p.2 p.1| ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (∑ p : ι × ι, ‖M p.1 p.2‖ ^ 2) * B.matrixFrobNorm := by
      congr 1
      rw [Matrix.matrixFrobNorm_def, Fintype.sum_prod_type, Finset.sum_comm]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
      simp

lemma norm_trace_mul_mul_map_ofReal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (G : Matrix ι ι ℂ) (B : Matrix ι ι ℝ) :
    ‖(Q.map Complex.ofReal * G * B.map Complex.ofReal).trace‖ ≤
      ‖Q‖ * Real.sqrt (Fintype.card ι) * ‖G‖ * B.matrixFrobNorm := by
  refine (norm_trace_mul_map_ofReal_le (Q.map Complex.ofReal * G) B).trans
    (mul_le_mul_of_nonneg_right ?_ (Matrix.matrixFrobNorm_nonneg B))
  have hcol : ∑ p : ι × ι, ‖(Q.map Complex.ofReal * G) p.1 p.2‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * (‖Q‖ * ‖G‖) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
    let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ G i j)
    have hv_norm : ‖v‖ ≤ ‖G‖ := by
      let ej : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single j (1 : ℂ))
      have hej_norm : ‖ej‖ ≤ 1 := by
        refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [EuclideanSpace.norm_sq_eq, one_pow,
          Finset.sum_eq_single j (fun i _ hi ↦ by simp [ej, hi])
            (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp [ej]
      have hMv : (EuclideanSpace.equiv ι ℂ).symm (G *ᵥ ej.ofLp) = v := by
        ext i; simp [ej, v]
      have h1 := (G.l2_opNorm_mulVec ej).trans
        (mul_le_mul_of_nonneg_left hej_norm (norm_nonneg G))
      rwa [hMv, mul_one] at h1
    have hMv_col :
        ∑ i : ι, ‖(Q.map Complex.ofReal * G) i j‖ ^ 2 =
          ‖WithLp.toLp 2 ((Q.map Complex.ofReal) *ᵥ v.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hMv_col]
    have hQ_le : ‖Q.map Complex.ofReal‖ ≤ ‖Q‖ := opNorm_map_ofReal_le Q
    calc
      ‖WithLp.toLp 2 ((Q.map Complex.ofReal) *ᵥ v.ofLp)‖ ^ 2
          ≤ (‖Q.map Complex.ofReal‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((Q.map Complex.ofReal).l2_opNorm_mulVec v) 2
      _ ≤ (‖Q‖ * ‖G‖) ^ 2 := by gcongr
  calc
    Real.sqrt (∑ p : ι × ι, ‖(Q.map Complex.ofReal * G) p.1 p.2‖ ^ 2)
        ≤ Real.sqrt ((Fintype.card ι : ℝ) * (‖Q‖ * ‖G‖) ^ 2) := Real.sqrt_le_sqrt hcol
    _ = Real.sqrt (Fintype.card ι) * (‖Q‖ * ‖G‖) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    _ = ‖Q‖ * Real.sqrt (Fintype.card ι) * ‖G‖ := by ring

lemma sum_integral_xi_sq_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      (∀ n (α : Fin (m n)), MemLp (ξ n α) 2 (P n)) ∧
      (∀ n (α : Fin (m n)), ∫ ω, ξ n α ω ^ 2 ∂(P n) = ∫ ω, ξ₀ n ω ^ 2 ∂(P n)) ∧
      (∀ n, ∑ α : Fin (m n), ∫ ω, ξ n α ω ^ 2 ∂(P n) ≤ (n + 1 : ℝ) * M₀) := by
  obtain ⟨_, hident, hLp4, _, M, hmom⟩ := (hasSignedWeightLimit_def P m ξ ξ₀ ws).mp hξ
  have hLp2 (n : ℕ) (α : Fin (m n)) : MemLp (ξ n α) 2 (P n) :=
    (hident n α).memLp_iff.mpr ((hLp4 n).mono_exponent (by norm_num))
  have heq_sq (n : ℕ) (α : Fin (m n)) :
      ∫ ω, ξ n α ω ^ 2 ∂(P n) = ∫ ω, ξ₀ n ω ^ 2 ∂(P n) :=
    (hident n α).comp (measurable_id.pow_const 2) |>.integral_eq
  refine ⟨max M 0, le_max_right M 0, hLp2, heq_sq, fun n ↦ ?_⟩
  simp_rw [heq_sq n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm1 : ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ₀ n ω ^ 2 ∂(P n) ≤ max M 0 := by
    have h1 := (hmom n 1 (by simp)).trans (le_max_left M 0)
    simpa [sq_abs] using h1
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at hm1
  linarith

private lemma integral_norm_trace_mul_inv_le_of_assumptions
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hy : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws)
    (hξy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ y n α ω) (P n))
    (htr : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      {z : ℂ}, z.im ≠ 0 →
      let G : Ω n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun ω ↦
        ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).map Complex.ofReal - z • 1)⁻¹
      ∫ ω, ‖(K * G ω).trace - ∫ ω', (K * G ω').trace ∂(P n)‖ ^ 2 ∂(P n) ≤
        (n + 1 : ℝ) * ‖K‖ ^ 2 * C / z.im ^ 4 := by
  obtain ⟨C₄, hC₄_nn, hC₄⟩ := hy.exists_fourth_moment_bound 1 htr
  obtain ⟨M₀, hM₀_nn, hξ2, _, hξ_sum⟩ := sum_integral_xi_sq_le hξ
  have hiξ : ∀ n, iIndepFun (ξ n) (P n) := (hasSignedWeightLimit_def P m ξ ξ₀ ws).mp hξ |>.1
  have hiy : ∀ n, iIndepFun (y n) (P n) :=
    (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hy |>.1
  have hy4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n) :=
    (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hy |>.2.1
  refine ⟨M₀ * C₄, mul_nonneg hM₀_nn hC₄_nn, fun n K {z} hz ↦ ?_⟩
  have hmom := integral_norm_trace_weightedRankOneSum_sub_mean_sq_le_moments
    (hiξ n) (hξ2 n) (hiy n) (hy4 n) (hξy n) K hz
  have hsum_le :
      (∑ α : Fin (m n),
        (∫ ω, ξ n α ω ^ 2 ∂(P n)) * (∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 4 ∂(P n))) ≤
        (n + 1 : ℝ) * (M₀ * C₄) := by
    calc
      ∑ α : Fin (m n),
          (∫ ω, ξ n α ω ^ 2 ∂(P n)) * (∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 4 ∂(P n))
          ≤ ∑ α : Fin (m n), (∫ ω, ξ n α ω ^ 2 ∂(P n)) * C₄ :=
        Finset.sum_le_sum fun α _ ↦
          mul_le_mul_of_nonneg_left (hC₄ n α) (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = (∑ α : Fin (m n), ∫ ω, ξ n α ω ^ 2 ∂(P n)) * C₄ := (Finset.sum_mul _ _ _).symm
      _ ≤ ((n + 1 : ℝ) * M₀) * C₄ := mul_le_mul_of_nonneg_right (hξ_sum n) hC₄_nn
      _ = (n + 1 : ℝ) * (M₀ * C₄) := by ring
  refine hmom.trans ?_
  calc
    (‖K‖ ^ 2 / z.im ^ 4) *
        ∑ α : Fin (m n), (∫ ω, ξ n α ω ^ 2 ∂(P n)) * (∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 4 ∂(P n))
        ≤ (‖K‖ ^ 2 / z.im ^ 4) * ((n + 1 : ℝ) * (M₀ * C₄)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (n + 1 : ℝ) * ‖K‖ ^ 2 * (M₀ * C₄) / z.im ^ 4 := by ring

/-- **Lemma `l:var` (i)** (`\eqref{TrG}`): self-averaging variance convergence
`E[‖(n + 1)⁻¹ Tr G_n(z) - E[(n + 1)⁻¹ Tr G_n(z)]‖²] → 0` off `ℝ`. -/
theorem tendsto_integral_norm_trace_weightedRankOneSum_sub_mean_sq_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hy : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws)
    (hξy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ y n α ω) (P n))
    (htr : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ∫ ω,
      ‖((n + 1 : ℂ)⁻¹) *
          (((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).map Complex.ofReal -
            z • 1)⁻¹).trace -
        ∫ ω', ((n + 1 : ℂ)⁻¹) *
          (((weightedRankOneSum (fun α ↦ ξ n α ω') (fun α ↦ y n α ω')).map Complex.ofReal -
            z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n)) atTop (𝓝 0) := by
  obtain ⟨C, hC_nn, hbound⟩ := integral_norm_trace_mul_inv_le_of_assumptions hy hξ hξy htr
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * (C / z.im ^ 4)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (C / z.im ^ 4)
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hlim_rhs
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ((n + 1 : ℂ)⁻¹) • 1
  have hK_norm : ‖K‖ ≤ (n + 1 : ℝ)⁻¹ := by
    dsimp only [K]
    rw [norm_smul, norm_inv, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    have h1 : ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    exact mul_le_of_le_one_right (by positivity) h1
  have hK_sq : ‖K‖ ^ 2 ≤ ((n + 1 : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg K) hK_norm 2
  have hb := hbound n K hz
  have htr_eq (ω : Ω n) :
      (K * ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).map Complex.ofReal -
        z • 1)⁻¹).trace =
      ((n + 1 : ℂ)⁻¹) *
        (((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).map Complex.ofReal -
          z • 1)⁻¹).trace := by
    simp [K, Matrix.trace_smul, smul_eq_mul]
  simp_rw [← htr_eq]
  refine hb.trans ?_
  have hpos : (0 : ℝ) < n + 1 := by positivity
  calc
    (n + 1 : ℝ) * ‖K‖ ^ 2 * C / z.im ^ 4
        ≤ (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹) ^ 2 * C / z.im ^ 4 := by gcongr
    _ = ((n + 1 : ℝ))⁻¹ * (C / z.im ^ 4) := by field_simp [hpos.ne']

/-- **Lemma `l:var` (ii)** (`\eqref{TrQG}`): uniform self-averaging variance convergence
`⨆ α, E[‖Tr(Q_{n,α} G_n(z)) - E[Tr(Q_{n,α} G_n(z))]‖²] → 0` off `ℝ`. -/
theorem tendsto_integral_norm_trace_mul_inv_weightedRankOneSum_sub_mean_sq_zero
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
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ⨆ α : Fin (m n), ∫ ω,
      ‖((secondMomentMatrix (P n) (y n α)).map Complex.ofReal *
          ((weightedRankOneSum (fun β ↦ ξ n β ω) (fun β ↦ y n β ω)).map Complex.ofReal -
            z • 1)⁻¹).trace -
        ∫ ω', ((secondMomentMatrix (P n) (y n α)).map Complex.ofReal *
          ((weightedRankOneSum (fun β ↦ ξ n β ω') (fun β ↦ y n β ω')).map Complex.ofReal -
            z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n)) atTop (𝓝 0) := by
  obtain ⟨C, hC_nn, hbound⟩ := integral_norm_trace_mul_inv_le_of_assumptions hy hξ hξy htr
  obtain ⟨C_op, hCop⟩ := hop
  let C₁ : ℝ := max C_op 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C_op 0
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * (C₁ ^ 2 * C / z.im ^ 4)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
      (C₁ ^ 2 * C / z.im ^ 4)
  refine squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ ?_) hlim_rhs
  by_cases hm : Nonempty (Fin (m n))
  · refine ciSup_le fun α ↦ ?_
    have hQ_norm : ‖(secondMomentMatrix (P n) (y n α)).map Complex.ofReal‖ ≤ C₁ / (n + 1 : ℝ) :=
      (opNorm_map_ofReal_le _).trans ((hCop n α).trans
        (div_le_div_of_nonneg_right (le_max_left C_op 0) (by positivity)))
    have hQ_sq : ‖(secondMomentMatrix (P n) (y n α)).map Complex.ofReal‖ ^ 2 ≤
        (C₁ / (n + 1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hQ_norm 2
    refine (hbound n ((secondMomentMatrix (P n) (y n α)).map Complex.ofReal) hz).trans ?_
    have hpos : (0 : ℝ) < n + 1 := by positivity
    calc
      (n + 1 : ℝ) * ‖(secondMomentMatrix (P n) (y n α)).map Complex.ofReal‖ ^ 2 * C / z.im ^ 4
          ≤ (n + 1 : ℝ) * (C₁ / (n + 1 : ℝ)) ^ 2 * C / z.im ^ 4 := by gcongr
      _ = ((n + 1 : ℝ))⁻¹ * (C₁ ^ 2 * C / z.im ^ 4) := by field_simp [hpos.ne']
  · have : IsEmpty (Fin (m n)) := not_nonempty_iff.mp hm
    rw [Real.iSup_of_isEmpty]
    positivity

/-- **Lemma `l:var` (i)** explicit `O((n + 1)⁻¹)` bound (`\eqref{TrG}`): there exists `C ≥ 0`
uniform across `n` and `z` with `z.im ≠ 0` such that
`E[‖(n + 1)⁻¹ Tr G_n(z) - E[(n + 1)⁻¹ Tr G_n(z)]‖²] ≤ C / (z.im ^ 4 * (n + 1))`. -/
theorem integral_norm_trace_weightedRankOneSum_sub_mean_sq_le_inv
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (hy : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws)
    (hξy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ y n α ω) (P n))
    (htr : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {z : ℂ}, z.im ≠ 0 →
      ∫ ω,
        ‖((n + 1 : ℂ)⁻¹) *
            (((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).map Complex.ofReal -
              z • 1)⁻¹).trace -
          ∫ ω', ((n + 1 : ℂ)⁻¹) *
            (((weightedRankOneSum (fun α ↦ ξ n α ω') (fun α ↦ y n α ω')).map Complex.ofReal -
              z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n) ≤
        C / (z.im ^ 4 * (n + 1 : ℝ)) := by
  obtain ⟨C, hC_nn, hbound⟩ := integral_norm_trace_mul_inv_le_of_assumptions hy hξ hξy htr
  refine ⟨C, hC_nn, fun n {z} hz ↦ ?_⟩
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ((n + 1 : ℂ)⁻¹) • 1
  have hK_norm : ‖K‖ ≤ (n + 1 : ℝ)⁻¹ := by
    dsimp only [K]
    rw [norm_smul, norm_inv, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    exact mul_le_of_le_one_right (by positivity) Matrix.l2_opNorm_one_le
  have hK_sq : ‖K‖ ^ 2 ≤ ((n + 1 : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg K) hK_norm 2
  have htr_eq (ω : Ω n) :
      (K * ((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).map Complex.ofReal -
        z • 1)⁻¹).trace =
      ((n + 1 : ℂ)⁻¹) *
        (((weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).map Complex.ofReal -
          z • 1)⁻¹).trace := by
    simp [K, Matrix.trace_smul, smul_eq_mul]
  simp_rw [← htr_eq]
  refine (hbound n K hz).trans ?_
  have hpos : (0 : ℝ) < n + 1 := by positivity
  calc
    (n + 1 : ℝ) * ‖K‖ ^ 2 * C / z.im ^ 4
        ≤ (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹) ^ 2 * C / z.im ^ 4 := by gcongr
    _ = C / (z.im ^ 4 * (n + 1 : ℝ)) := by field_simp [hpos.ne']

/-- **Lemma `l:var` (ii)** explicit `O((n + 1)⁻¹)` bound (`\eqref{TrQG}`): there exists `C ≥ 0`
uniform across `n`, `β`, and `z` with `z.im ≠ 0` such that
`⨆ β, E[‖Tr(Q_{n,β} G_n(z)) - E[Tr(Q_{n,β} G_n(z))]‖²] ≤ C / (z.im ^ 4 * (n + 1))`. -/
theorem iSup_integral_norm_trace_mul_inv_weightedRankOneSum_sub_mean_sq_le_inv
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
      |(secondMomentMatrix (P n) (y n α)).trace - 1|) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {z : ℂ}, z.im ≠ 0 →
      (⨆ α : Fin (m n), ∫ ω,
        ‖((secondMomentMatrix (P n) (y n α)).map Complex.ofReal *
            ((weightedRankOneSum (fun β ↦ ξ n β ω) (fun β ↦ y n β ω)).map Complex.ofReal -
              z • 1)⁻¹).trace -
          ∫ ω', ((secondMomentMatrix (P n) (y n α)).map Complex.ofReal *
            ((weightedRankOneSum (fun β ↦ ξ n β ω') (fun β ↦ y n β ω')).map Complex.ofReal -
              z • 1)⁻¹).trace ∂(P n)‖ ^ 2 ∂(P n)) ≤
        C / (z.im ^ 4 * (n + 1 : ℝ)) := by
  obtain ⟨C, hC_nn, hbound⟩ := integral_norm_trace_mul_inv_le_of_assumptions hy hξ hξy htr
  obtain ⟨C_op, hCop⟩ := hop
  let C₁ : ℝ := max C_op 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C_op 0
  refine ⟨C₁ ^ 2 * C, by positivity, fun n {z} hz ↦ ?_⟩
  by_cases hm : Nonempty (Fin (m n))
  · refine ciSup_le fun α ↦ ?_
    have hQ_norm : ‖(secondMomentMatrix (P n) (y n α)).map Complex.ofReal‖ ≤ C₁ / (n + 1 : ℝ) :=
      (opNorm_map_ofReal_le _).trans ((hCop n α).trans
        (div_le_div_of_nonneg_right (le_max_left C_op 0) (by positivity)))
    have hQ_sq : ‖(secondMomentMatrix (P n) (y n α)).map Complex.ofReal‖ ^ 2 ≤
        (C₁ / (n + 1 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQ_norm 2
    refine (hbound n ((secondMomentMatrix (P n) (y n α)).map Complex.ofReal) hz).trans ?_
    have hpos : (0 : ℝ) < n + 1 := by positivity
    calc
      (n + 1 : ℝ) * ‖(secondMomentMatrix (P n) (y n α)).map Complex.ofReal‖ ^ 2 * C / z.im ^ 4
          ≤ (n + 1 : ℝ) * (C₁ / (n + 1 : ℝ)) ^ 2 * C / z.im ^ 4 := by gcongr
      _ = C₁ ^ 2 * C / (z.im ^ 4 * (n + 1 : ℝ)) := by field_simp [hpos.ne']
  · have : IsEmpty (Fin (m n)) := not_nonempty_iff.mp hm
    rw [Real.iSup_of_isEmpty]; positivity

end SelfAveragingVariance

/-! ### 2. Tilted-weight moments and resolvent algebra helpers -/

section TiltedWeightAndResolventHelpers

private def oddClampPowBCF (K : ℕ) {p : ℕ} (hp : 1 ≤ p) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max (-(K : ℝ)) (min (K : ℝ) x) * |max (-(K : ℝ)) (min (K : ℝ) x)| ^ (p - 1))
    (by fun_prop) ((K : ℝ) ^ p) fun x ↦ by
      have hclamp : |max (-(K : ℝ)) (min (K : ℝ) x)| ≤ (K : ℝ) :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) K])
          (min_le_left _ _)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, ← pow_succ', Nat.sub_add_cancel hp]
      exact pow_le_pow_left₀ (abs_nonneg _) hclamp p

private lemma oddClampPowBCF_props {K p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    (0 ≤ oddClampPowBCF K hp x * x ∧ oddClampPowBCF K hp x * x ≤ |x| ^ (p + 1)) ∧
    (0 ≤ x → oddClampPowBCF K hp x = (min (K : ℝ) |x|) ^ p) ∧
    (x ≤ 0 → oddClampPowBCF K hp x = -(min (K : ℝ) |x|) ^ p) := by
  have hclamp_abs : |max (-(K : ℝ)) (min (K : ℝ) x)| = min (K : ℝ) |x| := by
    rcases le_total 0 x with hx | hx
    · have hmin_nn : 0 ≤ min (K : ℝ) x := le_min (Nat.cast_nonneg K) hx
      rw [max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg K)) hmin_nn),
        abs_of_nonneg hmin_nn, abs_of_nonneg hx]
    · rw [min_eq_right (hx.trans (Nat.cast_nonneg K)),
        abs_of_nonpos (max_le (neg_nonpos.mpr (Nat.cast_nonneg K)) hx), abs_of_nonpos hx]
      rcases le_total (-(K : ℝ)) x with hKx | hKx
      · rw [max_eq_right hKx, min_eq_right (neg_le.mp hKx)]
      · rw [max_eq_left hKx, neg_neg, min_eq_left (le_neg.mp hKx)]
  have hpos_form (hx : 0 ≤ x) : oddClampPowBCF K hp x = (min (K : ℝ) |x|) ^ p := by
    dsimp only [oddClampPowBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hmin_nn : 0 ≤ min (K : ℝ) x := le_min (Nat.cast_nonneg K) hx
    rw [hclamp_abs, max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg K)) hmin_nn),
      abs_of_nonneg hx, ← pow_succ', Nat.sub_add_cancel hp]
  have hneg_form (hx : x ≤ 0) : oddClampPowBCF K hp x = -(min (K : ℝ) |x|) ^ p := by
    dsimp only [oddClampPowBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hmax_np : max (-(K : ℝ)) (min (K : ℝ) x) ≤ 0 := by
      rw [min_eq_right (hx.trans (Nat.cast_nonneg K))]
      exact max_le (neg_nonpos.mpr (Nat.cast_nonneg K)) hx
    have hm : max (-(K : ℝ)) (min (K : ℝ) x) = -min (K : ℝ) |x| := by
      have habs := hclamp_abs; rw [abs_of_nonpos hmax_np] at habs; linarith
    rw [hclamp_abs, hm, neg_mul, ← pow_succ', Nat.sub_add_cancel hp]
  refine ⟨?_, hpos_form, hneg_form⟩
  have hmin_nn : 0 ≤ min (K : ℝ) |x| := le_min (Nat.cast_nonneg K) (abs_nonneg x)
  have hpow_le : (min (K : ℝ) |x|) ^ p ≤ |x| ^ p := pow_le_pow_left₀ hmin_nn (min_le_right _ _) p
  have hprod : oddClampPowBCF K hp x * x = (min (K : ℝ) |x|) ^ p * |x| := by
    rcases le_total 0 x with hx | hx
    · rw [hpos_form hx, abs_of_nonneg hx]
    · rw [hneg_form hx, abs_of_nonpos hx]; ring
  rw [hprod]
  exact ⟨mul_nonneg (pow_nonneg hmin_nn p) (abs_nonneg x),
    (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg x)).trans_eq (pow_succ |x| p).symm⟩

lemma signedWeight_totalVariation_moment_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ n (p : ℕ), p ∈ ({1, 2, 3} : Finset ℕ) →
      Integrable (fun x : ℝ ↦ |x| ^ p)
        (tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n)).totalVariation ∧
      ∫ x, |x| ^ p ∂(tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ))
        (P n) (ξ₀ n)).totalVariation ≤ M₁ := by
  obtain ⟨_, _, hLp4, _, M, hmom⟩ := (hasSignedWeightLimit_def P m ξ ξ₀ ws).mp hξ
  refine ⟨max M 0, le_max_right M 0, fun n p hp ↦ ?_⟩
  let r : ℝ := (m n : ℝ) / (n + 1 : ℝ)
  have hr : 0 ≤ r := by positivity
  have hLp2 : MemLp (ξ₀ n) 2 (P n) := (hLp4 n).mono_exponent (by norm_num)
  let s_n : SignedMeasure ℝ := tiltedWeightSignedMeasure r (P n) (ξ₀ n)
  have hIoi : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioi 0 → 0 ≤ s_n E :=
    fun _ hE hsub ↦ tiltedWeightSignedMeasure_nonneg_of_subset_Ioi hr hLp2 hE hsub
  have hIio : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Iio 0 → s_n E ≤ 0 :=
    fun _ hE hsub ↦ tiltedWeightSignedMeasure_nonpos_of_subset_Iio hr hLp2 hE hsub
  obtain ⟨S, hS, _, _, hP_S, hM_Sc⟩ := s_n.toJordanDecomposition.exists_compl_positive_negative
  have hN_Ioi : s_n.toJordanDecomposition.negPart (Ioi 0) = 0 := by
    have hm : MeasurableSet (S ∩ Ioi 0) := hS.inter measurableSet_Ioi
    have hnn := hIoi (S ∩ Ioi 0) hm inter_subset_right
    rw [s_n.apply_eq_posPart_real_sub_negPart_real hm, measureReal_def,
      measure_mono_null (inter_subset_left (t := Ioi 0)) hP_S, ENNReal.toReal_zero,
      zero_sub] at hnn
    have hM_S : s_n.toJordanDecomposition.negPart (S ∩ Ioi 0) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
        (le_antisymm (by linarith) measureReal_nonneg)
    rw [← inter_union_compl (Ioi 0) S, inter_comm (Ioi 0) S, inter_comm (Ioi 0) Sᶜ]
    exact measure_union_null hM_S (measure_mono_null inter_subset_left hM_Sc)
  have hP_Iio : s_n.toJordanDecomposition.posPart (Iio 0) = 0 := by
    have hm : MeasurableSet (Sᶜ ∩ Iio 0) := hS.compl.inter measurableSet_Iio
    have hnp := hIio (Sᶜ ∩ Iio 0) hm inter_subset_right
    rw [s_n.apply_eq_posPart_real_sub_negPart_real hm,
      measureReal_def (μ := s_n.toJordanDecomposition.negPart),
      measure_mono_null (inter_subset_left (t := Iio 0)) hM_Sc, ENNReal.toReal_zero,
      sub_zero] at hnp
    have hP_Sc : s_n.toJordanDecomposition.posPart (Sᶜ ∩ Iio 0) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hnp measureReal_nonneg)
    rw [← inter_union_compl (Iio 0) S, inter_comm (Iio 0) S, inter_comm (Iio 0) Sᶜ]
    exact measure_union_null (measure_mono_null inter_subset_left hP_S) hP_Sc
  have hae_P : ∀ᵐ x ∂s_n.toJordanDecomposition.posPart, 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp]; exact hP_Iio
  have hae_N : ∀ᵐ x ∂s_n.toJordanDecomposition.negPart, x ≤ 0 := by
    rw [ae_iff, show {x : ℝ | ¬ x ≤ 0} = Ioi 0 by ext x; simp]; exact hN_Ioi
  have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by simpa using hp
  have hp1 : 1 ≤ p := by rcases hp_cases with rfl | rfl | rfl <;> norm_num
  have hp_le4 : ((p + 1 : ℕ) : ℝ≥0∞) ≤ 4 := by
    rcases hp_cases with rfl | rfl | rfl <;> norm_num
  have hint_pow : Integrable (fun ω ↦ |ξ₀ n ω| ^ (p + 1)) (P n) := by
    simpa [Real.norm_eq_abs] using
      ((hLp4 n).mono_exponent hp_le4).integrable_norm_pow (Nat.succ_ne_zero p)
  have hint_K_var (K : ℕ) : Integrable (fun x : ℝ ↦ (min (K : ℝ) |x|) ^ p)
      (s_n.toJordanDecomposition.posPart + s_n.toJordanDecomposition.negPart) :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable ((K : ℝ) ^ p)
      (ae_of_all _ fun x ↦ by
        have hnn : 0 ≤ min (K : ℝ) |x| := le_min (Nat.cast_nonneg K) (abs_nonneg x)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn p)]
        exact pow_le_pow_left₀ hnn (min_le_left _ _) p)
  have hK_le (K : ℕ) : ∫ x, (min (K : ℝ) |x|) ^ p ∂s_n.totalVariation ≤ max M 0 := by
    have hIP : ∫ x, oddClampPowBCF K hp1 x ∂s_n.toJordanDecomposition.posPart =
        ∫ x, (min (K : ℝ) |x|) ^ p ∂s_n.toJordanDecomposition.posPart :=
      integral_congr_ae <| hae_P.mono fun x hx ↦ (oddClampPowBCF_props (K := K) hp1 x).2.1 hx
    have hIN : ∫ x, oddClampPowBCF K hp1 x ∂s_n.toJordanDecomposition.negPart =
        -∫ x, (min (K : ℝ) |x|) ^ p ∂s_n.toJordanDecomposition.negPart := by
      rw [← integral_neg]; exact integral_congr_ae <| hae_N.mono fun x hx ↦
        (oddClampPowBCF_props (K := K) hp1 x).2.2 hx
    have htot_eq : ∫ x, (min (K : ℝ) |x|) ^ p ∂s_n.totalVariation =
        r * ∫ ω, oddClampPowBCF K hp1 (ξ₀ n ω) * ξ₀ n ω ∂(P n) := by
      rw [← realIntegral_tiltedWeightSignedMeasure hr hLp2 (oddClampPowBCF K hp1),
        SignedMeasure.realIntegral_def, hIP, hIN, sub_neg_eq_add,
        ← integral_add_measure (hint_K_var K).left_of_add_measure
          (hint_K_var K).right_of_add_measure, ← SignedMeasure.totalVariation]
    rw [htot_eq]
    have hint_lhs : Integrable (fun ω ↦ oddClampPowBCF K hp1 (ξ₀ n ω) * ξ₀ n ω) (P n) :=
      hint_pow.mono'
        (((oddClampPowBCF K hp1).continuous.mul continuous_id).measurable.comp_aemeasurable
          (hLp4 n).aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          have hb := (oddClampPowBCF_props (K := K) hp1 (ξ₀ n ω)).1
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    exact ((mul_le_mul_of_nonneg_left (integral_mono hint_lhs hint_pow fun ω ↦
      (oddClampPowBCF_props (K := K) hp1 (ξ₀ n ω)).1.2) hr).trans (hmom n p hp)).trans
      (le_max_left M 0)
  have hlint_le : ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂s_n.totalVariation ≤
      ENNReal.ofReal (max M 0) := by
    have hsup_pt (x : ℝ) :
        (⨆ K : ℕ, ENNReal.ofReal ((min (K : ℝ) |x|) ^ p)) = ENNReal.ofReal (|x| ^ p) :=
      le_antisymm (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal <|
        pow_le_pow_left₀ (le_min (Nat.cast_nonneg K) (abs_nonneg x)) (min_le_right _ _) p)
        (le_iSup_of_le ⌈|x|⌉₊ (by rw [min_eq_right (Nat.le_ceil |x|)]))
    simp_rw [← hsup_pt]
    rw [lintegral_iSup (fun K ↦ by fun_prop) fun K₁ K₂ hle x ↦ ENNReal.ofReal_le_ofReal <|
      pow_le_pow_left₀ (le_min (Nat.cast_nonneg K₁) (abs_nonneg x))
        (min_le_min_right |x| (Nat.cast_le.mpr hle)) p]
    refine iSup_le fun K ↦ ?_
    have hint_K : Integrable (fun x : ℝ ↦ (min (K : ℝ) |x|) ^ p) s_n.totalVariation := by
      rw [SignedMeasure.totalVariation]; exact hint_K_var K
    rw [← ofReal_integral_eq_lintegral_ofReal hint_K
      (ae_of_all _ fun x ↦ pow_nonneg (le_min (Nat.cast_nonneg K) (abs_nonneg x)) p)]
    exact ENNReal.ofReal_le_ofReal (hK_le K)
  have hint_tot : Integrable (fun x : ℝ ↦ |x| ^ p) s_n.totalVariation := by
    refine ⟨(by fun_prop : Continuous fun x : ℝ ↦ |x| ^ p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_lt
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) p)]
  change Integrable (fun x : ℝ ↦ |x| ^ p) s_n.totalVariation ∧
    ∫ x, |x| ^ p ∂s_n.totalVariation ≤ max M 0
  have hnn_int : 0 ≤ ∫ x, |x| ^ p ∂s_n.totalVariation :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) p
  refine ⟨hint_tot, ?_⟩
  rw [← ENNReal.toReal_ofReal hnn_int]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right M 0) <|
    (ofReal_integral_eq_lintegral_ofReal hint_tot
      (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) p)).trans_le hlint_le

lemma norm_complexIntegral_tilted_le_of_poly
    {s : SignedMeasure ℝ} {M₁ : ℝ} (_hM₁ : 0 ≤ M₁)
    (hmom : ∀ p : ℕ, p ∈ ({1, 2, 3} : Finset ℕ) →
      Integrable (fun x : ℝ ↦ |x| ^ p) s.totalVariation ∧
        ∫ x, |x| ^ p ∂s.totalVariation ≤ M₁)
    {g : ℝ → ℂ} (hg_cont : Continuous g) {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hg_le : ∀ x : ℝ, ‖g x‖ ≤ a₁ * |x| + a₂ * |x| ^ 2 + a₃ * |x| ^ 3) :
    ‖SignedMeasure.complexIntegral s g‖ ≤ (a₁ + a₂ + a₃) * M₁ := by
  have h1 := hmom 1 (by simp)
  have h2 := hmom 2 (by simp)
  have h3 := hmom 3 (by simp)
  have h1_int : Integrable (fun x : ℝ ↦ |x|) s.totalVariation := by simpa using h1.1
  have h1' : ∫ x, |x| ∂s.totalVariation ≤ M₁ := by simpa using h1.2
  have hdom : Integrable (fun x : ℝ ↦ a₁ * |x| + a₂ * |x| ^ 2 + a₃ * |x| ^ 3) s.totalVariation :=
    ((h1_int.const_mul a₁).add (h2.1.const_mul a₂)).add (h3.1.const_mul a₃)
  have hg_int : Integrable g s.totalVariation :=
    hdom.mono' hg_cont.aestronglyMeasurable (.of_forall hg_le)
  refine (SignedMeasure.norm_complexIntegral_le s hg_int).trans ?_
  refine (integral_mono hg_int.norm hdom hg_le).trans ?_
  rw [integral_add (f := fun x ↦ a₁ * |x| + a₂ * |x| ^ 2) (g := fun x ↦ a₃ * |x| ^ 3)
      ((h1_int.const_mul a₁).add (h2.1.const_mul a₂)) (h3.1.const_mul a₃),
    integral_add (f := fun x ↦ a₁ * |x|) (g := fun x ↦ a₂ * |x| ^ 2)
      (h1_int.const_mul a₁) (h2.1.const_mul a₂),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have h2' := h2.2
  have h3' := h3.2
  calc
    a₁ * ∫ x, |x| ∂s.totalVariation + a₂ * ∫ x, |x| ^ 2 ∂s.totalVariation +
        a₃ * ∫ x, |x| ^ 3 ∂s.totalVariation
        ≤ a₁ * M₁ + a₂ * M₁ + a₃ * M₁ := by gcongr
    _ = (a₁ + a₂ + a₃) * M₁ := by ring

lemma eventually_pos_m_of_avg_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m : ℕ → ℕ} {y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    (havg : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) *
      (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) -
        ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm)
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < m n := by
  filter_upwards [havg.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
  by_contra h0
  have hm0 : m n = 0 := Nat.eq_zero_of_not_pos h0
  have hsum0 : (∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) = 0 := by
    have : IsEmpty (Fin (m n)) := by rw [hm0]; infer_instance
    exact Finset.sum_of_isEmpty _
  have hfro :
      (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) -
        ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm =
        (Real.sqrt (n + 1 : ℝ))⁻¹ := by
    rw [hsum0, smul_zero, zero_sub, Matrix.matrixFrobNorm_neg]
    have hsq_eq :
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i j ^ 2 =
          ((Real.sqrt (n + 1 : ℝ))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      simp [Matrix.smul_apply, Matrix.one_apply]
      have hpos : (0 : ℝ) < n + 1 := by positivity
      field_simp [hpos.ne']
    refine le_antisymm ?_ ?_
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [Matrix.matrixFrobNorm_sq_real]; exact hsq_eq.le
    · refine le_of_sq_le_sq ?_ (Matrix.matrixFrobNorm_nonneg _)
      rw [Matrix.matrixFrobNorm_sq_real]; exact hsq_eq.ge
  rw [hfro, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Real.dist_eq, sub_zero,
    abs_one] at hn
  exact lt_irrefl 1 hn

lemma trace_resolvent_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    let G : Matrix ι ι ℂ := (H.map Complex.ofReal - z • 1)⁻¹
    z * (K * G).trace + K.trace = (K * G * H.map Complex.ofReal).trace := by
  intro G
  have hU : IsUnit (H.map Complex.ofReal - z • 1) :=
    hH.map_ofReal.isUnit_sub_smul_one_of_im_ne_zero hz
  have hGH : G * (H.map Complex.ofReal - z • 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hrel : z • (K * G) + K = K * G * H.map Complex.ofReal := by
    have h1 : K * (G * (H.map Complex.ofReal - z • 1)) = K * 1 := congrArg (K * ·) hGH
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc] at h1
    rw [Matrix.mul_one] at h1
    conv_lhs => rhs; rw [← h1]
    simp
  have htr := congrArg Matrix.trace hrel
  simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] using htr

lemma eval_tiltedWeightSignedMeasure_div_one_add
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0 ≤ r) {ξ₀ ξₐ : Ω → ℝ} (hξ₀ : MemLp ξ₀ 4 P)
    (hident : IdentDistrib ξₐ ξ₀ P P) {z : ℂ} (hz : z.im ≠ 0)
    {G₀ : Ω → Matrix ι ι ℂ} (hG₀_meas : AEMeasurable G₀ P)
    (hG₀_herm : ∀ ω, ∃ S : Matrix ι ι ℝ, S.IsHermitian ∧ G₀ ω = (S.map Complex.ofReal - z • 1)⁻¹)
    {u : Ω → ι → ℝ} (hu4 : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 4 P)
    (hind : IndepFun ξₐ (fun ω ↦ (G₀ ω, u ω)) P)
    (K : Matrix ι ι ℂ) :
    ((r : ℂ) * ∫ ω, (ξₐ ω : ℂ) *
        ((vecOfReal (u ω) ⬝ᵥ ((K * G₀ ω) *ᵥ vecOfReal (u ω))) /
          (1 + (ξₐ ω : ℂ) * (vecOfReal (u ω) ⬝ᵥ (G₀ ω *ᵥ vecOfReal (u ω))))) ∂P) =
      SignedMeasure.complexIntegral (tiltedWeightSignedMeasure r P ξ₀)
        (fun x : ℝ ↦ ∫ ω,
          (vecOfReal (u ω) ⬝ᵥ ((K * G₀ ω) *ᵥ vecOfReal (u ω))) /
            (1 + (x : ℂ) * (vecOfReal (u ω) ⬝ᵥ (G₀ ω *ᵥ vecOfReal (u ω)))) ∂P) := by
  let W : Ω → Matrix ι ι ℂ × (ι → ℝ) := fun ω ↦ (G₀ ω, u ω)
  have hu_meas : AEMeasurable u P := aemeasurable_of_memLp_toLp hu4
  have hW_meas : AEMeasurable W P := hG₀_meas.prodMk hu_meas
  let B : Matrix ι ι ℂ × (ι → ℝ) → ℝ := fun w ↦ ‖K‖ * ‖WithLp.toLp 2 w.2‖ ^ 2 / |z.im|
  let Φ₀ : ℝ → Matrix ι ι ℂ × (ι → ℝ) → ℂ := fun x w ↦
    (vecOfReal w.2 ⬝ᵥ ((K * w.1) *ᵥ vecOfReal w.2)) /
      (1 + (x : ℂ) * (vecOfReal w.2 ⬝ᵥ (w.1 *ᵥ vecOfReal w.2)))
  let Φ : ℝ → Matrix ι ι ℂ × (ι → ℝ) → ℂ := fun x w ↦
    if ‖Φ₀ x w‖ ≤ B w then Φ₀ x w else 0
  have hΦ₀_meas : Measurable (Function.uncurry Φ₀) := by
    have hnum : Measurable (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦
        vecOfReal p.2.2 ⬝ᵥ ((K * p.2.1) *ᵥ vecOfReal p.2.2)) := by
      rw [show (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦
          vecOfReal p.2.2 ⬝ᵥ ((K * p.2.1) *ᵥ vecOfReal p.2.2)) =
          fun p ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι,
            (p.2.2 i : ℂ) * (K i k * p.2.1 k j * (p.2.2 j : ℂ)) from funext fun p ↦ by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, vecOfReal_apply, Finset.mul_sum,
          Finset.sum_mul]]
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        Finset.measurable_sum _ fun k _ ↦ ?_
      have hm1 : Measurable (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦ (p.2.2 i : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      have hm2 : Measurable (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦ p.2.1 k j) :=
        (Matrix.measurable_apply (i := k) (j := j)).comp (measurable_fst.comp measurable_snd)
      have hm3 : Measurable (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦ (p.2.2 j : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
      exact hm1.mul ((measurable_const.mul hm2).mul hm3)
    have hden_q : Measurable (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦
        vecOfReal p.2.2 ⬝ᵥ (p.2.1 *ᵥ vecOfReal p.2.2)) := by
      rw [show (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦
          vecOfReal p.2.2 ⬝ᵥ (p.2.1 *ᵥ vecOfReal p.2.2)) =
          fun p ↦ ∑ i : ι, ∑ j : ι, (p.2.2 i : ℂ) * (p.2.1 i j * (p.2.2 j : ℂ)) from
        funext fun p ↦ by simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]]
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
      have hm1 : Measurable (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦ (p.2.2 i : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      have hm2 : Measurable (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦ p.2.1 i j) :=
        (Matrix.measurable_apply (i := i) (j := j)).comp (measurable_fst.comp measurable_snd)
      have hm3 : Measurable (fun p : ℝ × (Matrix ι ι ℂ × (ι → ℝ)) ↦ (p.2.2 j : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
      exact hm1.mul (hm2.mul hm3)
    exact hnum.div (measurable_const.add
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul hden_q))
  have hB_meas : Measurable B := by
    rw [show B = fun w : Matrix ι ι ℂ × (ι → ℝ) ↦ ‖K‖ * (∑ i : ι, w.2 i ^ 2) / |z.im| from
      funext fun w ↦ by dsimp only [B]; rw [norm_toLp_two_sq]]
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)).div_const _
    exact ((measurable_pi_apply i).comp measurable_snd).pow_const 2
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    Measurable.ite (measurableSet_le hΦ₀_meas.norm (hB_meas.comp measurable_snd))
      hΦ₀_meas measurable_const
  have hB_int : Integrable (fun ω ↦ B (W ω)) P := by
    have hu2 : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 2 P := hu4.mono_exponent (by norm_num)
    have hsq_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (u ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hu2.aestronglyMeasurable).1 hu2
    exact (hsq_int.const_mul ‖K‖).div_const |z.im|
  have hΦ_bdd (x : ℝ) (w : Matrix ι ι ℂ × (ι → ℝ)) : ‖Φ x w‖ ≤ B w := by
    dsimp only [Φ]
    split_ifs with h
    · exact h
    · rw [norm_zero]; dsimp only [B]; positivity
  have hΦ_eq_W (x : ℝ) (ω : Ω) : Φ x (W ω) = Φ₀ x (W ω) := by
    dsimp only [Φ]; refine ite_eq_left_iff.mpr fun hnot ↦ ?_
    exfalso; apply hnot
    obtain ⟨S, hS, hG_eq⟩ := hG₀_herm ω
    dsimp only [Φ₀, B, W]; rw [hG_eq]
    exact IsHermitian.norm_dotProduct_mul_resolvent_div_one_add_le hS K x (u ω) hz
  have hslice_cont : Continuous (fun x : ℝ ↦ ∫ ω, Φ x (W ω) ∂P) := by
    refine continuous_of_dominated (F := fun x ω ↦ Φ x (W ω))
      (bound := fun ω ↦ B (W ω)) ?_ (fun x ↦ .of_forall fun ω ↦ hΦ_bdd x (W ω)) hB_int ?_
    · intro x
      exact (hΦ_meas.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable
        hW_meas |>.aestronglyMeasurable
    · refine .of_forall fun ω ↦ ?_
      have hfun : (fun x : ℝ ↦ Φ x (W ω)) = fun x : ℝ ↦ Φ₀ x (W ω) :=
        funext fun x ↦ hΦ_eq_W x ω
      rw [hfun]
      obtain ⟨S, hS, hG_eq⟩ := hG₀_herm ω
      have hne : ∀ x : ℝ, 1 + (x : ℂ) * (vecOfReal (u ω) ⬝ᵥ
          (G₀ ω *ᵥ vecOfReal (u ω))) ≠ 0 := fun x ↦ by
        rw [hG_eq]; exact IsHermitian.one_add_mul_dotProduct_resolvent_ne_zero hS x (u ω) hz
      dsimp only [Φ₀, W]
      exact Continuous.div continuous_const
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hne
  let M_b : ℝ := ∫ ω, B (W ω) ∂P
  let Ψ_re : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (∫ ω, Φ x (W ω) ∂P).re)
      (Complex.continuous_re.comp hslice_cont) M_b fun x ↦ by
        rw [Real.norm_eq_abs]
        refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
        have hnorm_int : Integrable (fun ω ↦ ‖Φ x (W ω)‖) P :=
          hB_int.mono' ((hΦ_meas.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable
            hW_meas).aestronglyMeasurable.norm (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hΦ_bdd x (W ω))
        exact integral_mono hnorm_int hB_int fun ω ↦ hΦ_bdd x (W ω)
  let Ψ_im : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (∫ ω, Φ x (W ω) ∂P).im)
      (Complex.continuous_im.comp hslice_cont) M_b fun x ↦ by
        rw [Real.norm_eq_abs]
        refine (Complex.abs_im_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
        have hnorm_int : Integrable (fun ω ↦ ‖Φ x (W ω)‖) P :=
          hB_int.mono' ((hΦ_meas.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable
            hW_meas).aestronglyMeasurable.norm (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hΦ_bdd x (W ω))
        exact integral_mono hnorm_int hB_int fun ω ↦ hΦ_bdd x (W ω)
  have hξₐ_lp2 : MemLp ξₐ 2 P :=
    (hident.memLp_iff.mpr (hξ₀.mono_exponent (by norm_num)))
  have htw_eq : tiltedWeightSignedMeasure r P ξₐ = tiltedWeightSignedMeasure r P ξ₀ := by
    have hξ₀_lp2 : MemLp ξ₀ 2 P := hξ₀.mono_exponent (by norm_num)
    ext E hE
    rw [tiltedWeightSignedMeasure_apply hr hξₐ_lp2 hE,
      tiltedWeightSignedMeasure_apply hr hξ₀_lp2 hE, hident.map_eq]
  have hfub := complexIntegral_tiltedWeightSignedMeasure_eq_integral hr hξₐ_lp2 hW_meas hind
    hΦ_meas hB_meas hB_int hΦ_bdd Ψ_re Ψ_im (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [htw_eq] at hfub
  have hlhs_eq :
      (∫ ω, (ξₐ ω : ℂ) * Φ (ξₐ ω) (W ω) ∂P) =
        ∫ ω, (ξₐ ω : ℂ) * Φ₀ (ξₐ ω) (W ω) ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hΦ_eq_W (ξₐ ω) ω])
  rw [hlhs_eq] at hfub
  refine hfub.trans ?_
  congr 1; ext x
  simp only [Ψ_re, Ψ_im, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [mul_comm Complex.I, Complex.re_add_im]
  exact integral_congr_ae (.of_forall fun ω ↦ hΦ_eq_W x ω)

end TiltedWeightAndResolventHelpers


end Papers.arxiv_2103_03204
