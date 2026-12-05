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

public import Papers.arxiv_2103_03204.BlockLaplacianHelpers

/-!
# Contraction Bounds for the Sparse Block Laplacian Resolvent (`arXiv:2103.03204v1`)

This module proves the fixed-point contraction estimates (`Section \ref{s:t2}`, `main.tex`
lines 675–716) bounding the residual in the self-consistent Stieltjes equation for the averaged
resolvent trace `f_bar` and the pair-covariance resolvent traces `f_q q₀` in terms of
`Δ_r = sup_q ‖f_q q - 2 * f_bar‖`.

## Main declarations

* `Papers.«arxiv-2103.03204».norm_blockLaplacian_resolvent_diag_err_le`:
  bound on `‖w * f_bar + 1 - c * f_bar / (1 + 2 * f_bar)‖` via `K₁ = (R * D)⁻¹ • 1`.
* `Papers.«arxiv-2103.03204».norm_blockLaplacian_resolvent_pair_err_le`:
  bound on `‖w * f_q q₀ + 2 - c * f_q q₀ / (1 + 2 * f_bar)‖` via `K₂ q₀ = Q^{q₀}` and
  disjoint-pair cancellation.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `\label{s:t2}`, `\eqref{QXY}`, lines 675–716.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

section BlockLaplacianContraction

private lemma norm_trace_blockDiffCovRem_mul_le {R D : ℕ} (hR : 2 ≤ R) (hD : 1 ≤ D)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) :
    ‖((blockDiffCovRem R D).map Complex.ofReal * M).trace‖ ≤
      2 * Real.sqrt R * ‖M‖ / ((R : ℝ) - 1) := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := Nat.ofNat_le_cast.mpr hR
    linarith
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let cB : ℝ := 2 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ))
  have hcB_nn : 0 ≤ cB := by dsimp only [cB]; positivity
  have hrem_apply (q₁ q₂ : Fin R × Fin D) :
      (blockDiffCovRem R D).map Complex.ofReal q₁ q₂ =
        if q₁.1 ≠ q₂.1 ∧ q₁.2 = q₂.2 then -(cB : ℂ) else 0 := by
    simp only [Matrix.map_apply, blockDiffCovRem_def, Matrix.of_apply, cB]
    split_ifs
    · simp [neg_div]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hrem_apply, Fintype.sum_prod_type]
  have hrewrite :
      (∑ p : Fin R, ∑ α : Fin D, ∑ q : Fin R, ∑ β : Fin D,
        (if p ≠ q ∧ α = β then -(cB : ℂ) else 0) * M (q, β) (p, α)) =
      -(cB : ℂ) * ∑ p : Fin R, ∑ α : Fin D,
        ∑ q ∈ Finset.univ.erase p, M (q, α) (p, α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hq_in (q : Fin R) :
        (∑ β : Fin D, (if p ≠ q ∧ α = β then -(cB : ℂ) else 0) * M (q, β) (p, α)) =
          if q ≠ p then -(cB : ℂ) * M (q, α) (p, α) else 0 := by
      rw [Finset.sum_eq_single α]
      · by_cases hqp : q = p
        · simp [hqp]
        · simp [hqp, Ne.symm hqp]
      · intro β _ hβ; simp [Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ α) h
    simp_rw [hq_in, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun q : Fin R ↦ q ≠ p) = Finset.univ.erase p := by
      ext q; simp
    rw [hfilt, Finset.mul_sum]
  rw [hrewrite, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcB_nn]
  have hcol_le (p : Fin R) (α : Fin D) :
      ‖∑ q ∈ Finset.univ.erase p, M (q, α) (p, α)‖ ≤ ‖M‖ * Real.sqrt R := by
    let u : EuclideanSpace ℂ (Fin R × Fin D) :=
      WithLp.toLp 2 fun x : Fin R × Fin D ↦ if x.1 ≠ p ∧ x.2 = α then (1 : ℂ) else 0
    let e : EuclideanSpace ℂ (Fin R × Fin D) := PiLp.single 2 (p, α) 1
    have hu_norm : ‖u‖ ≤ Real.sqrt R := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hrow (q : Fin R) : ∑ β : Fin D, ‖u (q, β)‖ ^ 2 ≤ 1 := by
        rw [Finset.sum_eq_single α]
        · dsimp only [u]; split_ifs <;> simp
        · intro β _ hβ; dsimp only [u]; simp [hβ]
        · intro h; exact absurd (Finset.mem_univ α) h
      exact (Finset.sum_le_sum fun q _ ↦ hrow q).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hinner : inner ℂ u (WithLp.toLp 2 (M *ᵥ e.ofLp)) =
        ∑ q ∈ Finset.univ.erase p, M (q, α) (p, α) := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      have hrow (q : Fin R) :
          ∑ β : Fin D, inner ℂ (u (q, β)) ((WithLp.toLp 2 (M *ᵥ e.ofLp)) (q, β)) =
            if q ≠ p then M (q, α) (p, α) else 0 := by
        rw [Finset.sum_eq_single α]
        · dsimp only [u, e]
          by_cases hqp : q = p <;> simp [hqp, mulVec_single]
        · intro β _ hβ; dsimp only [u]; simp [hβ]
        · intro h; exact absurd (Finset.mem_univ α) h
      simp_rw [hrow, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun q : Fin R ↦ q ≠ p) = Finset.univ.erase p := by
        ext q; simp
      rw [hfilt]
    rw [← hinner]
    calc
      ‖inner ℂ u (WithLp.toLp 2 (M *ᵥ e.ofLp))‖
          ≤ ‖u‖ * ‖WithLp.toLp 2 (M *ᵥ e.ofLp)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖M‖ * ‖e‖) := by gcongr; exact M.l2_opNorm_mulVec e
      _ = ‖u‖ * ‖M‖ := by rw [he_norm, mul_one]
      _ ≤ Real.sqrt R * ‖M‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg M)
      _ = ‖M‖ * Real.sqrt R := mul_comm _ _
  have hsum_le :
      ‖∑ p : Fin R, ∑ α : Fin D, ∑ q ∈ Finset.univ.erase p, M (q, α) (p, α)‖ ≤
        (R : ℝ) * ((D : ℝ) * (‖M‖ * Real.sqrt R)) := by
    refine (norm_sum_le _ _).trans ?_
    have hp_le (p : Fin R) :
        ‖∑ α : Fin D, ∑ q ∈ Finset.univ.erase p, M (q, α) (p, α)‖ ≤
          (D : ℝ) * (‖M‖ * Real.sqrt R) := by
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum fun α _ ↦ hcol_le p α).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    exact (Finset.sum_le_sum fun p _ ↦ hp_le p).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  calc
    cB * ‖∑ p : Fin R, ∑ α : Fin D, _‖
        ≤ cB * ((R : ℝ) * ((D : ℝ) * (‖M‖ * Real.sqrt R))) := by gcongr
    _ = 2 * Real.sqrt R * ‖M‖ / ((R : ℝ) - 1) := by
          dsimp only [cB]; field_simp [hR_pos.ne', hR1_pos.ne', hD_pos.ne']

private lemma sum_map_ofReal_blockDiffCov_eq {R D : ℕ} (hr2 : 2 ≤ R) (hD : 1 ≤ D) :
    (∑ q : UpperPair R, (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal) =
      ((Fintype.card (UpperPair R) : ℂ)) •
        ((2 / ((R : ℂ) * (D : ℂ))) • 1 + (blockDiffCovRem R D).map Complex.ofReal) := by
  have hm_pos : 0 < Fintype.card (UpperPair R) := by
    rw [card_upperPair]
    exact (Nat.le_div_iff_mul_le zero_lt_two).mpr
      (by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ R)])
  have hm_r_ne : (Fintype.card (UpperPair R) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  ext i j
  have hij := congrFun (congrFun (blockDiffCovAvg_eq hr2 hD) i) j
  simp only [blockDiffCovAvg_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul] at hij
  have hij' : (∑ q : UpperPair R, blockDiffCov D q.1.1 q.1.2 i j) =
      (Fintype.card (UpperPair R) : ℝ) *
        ((2 / ((R : ℝ) * (D : ℝ))) * (if i = j then 1 else 0) +
          blockDiffCovRem R D i j) := by
    have := congrArg ((Fintype.card (UpperPair R) : ℝ) * ·) hij
    rwa [← mul_assoc, mul_inv_cancel₀ hm_r_ne, one_mul] at this
  have hijc := congrArg Complex.ofReal hij'
  push_cast at hijc
  by_cases hij_eq : i = j <;>
    simpa [hij_eq, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply] using hijc

/-- Diagonal self-consistent Stieltjes error bound via `K₁ = (R * D)⁻¹ • 1`
(`Section \ref{s:t2}`). -/
theorem norm_blockLaplacian_resolvent_diag_err_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R D : ℕ} (hr2 : 2 ≤ R) (hD : 1 ≤ D)
    {p c : ℝ} (hp0 : 0 ≤ p) (hrp : (R : ℝ) * p / (D : ℝ) ≤ c + 1)
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ q, AEMeasurable (ξ q) P)
    (hiξ : iIndepFun ξ P)
    (hξ_bern : ∀ q, P (ξ q ⁻¹' {1}) = ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ξ q ω ∈ ({0, 1} : Set ℝ))
    {v : UpperPair R → Ω → Fin D → ℝ} (hv_meas : ∀ q, AEMeasurable (v q) P)
    (hiv : iIndepFun v P) (hξv : IndepFun (fun ω q ↦ ξ q ω) (fun ω q ↦ v q ω) P)
    (hv_iso : ∀ q, secondMomentMatrix P (v q) = (D : ℝ)⁻¹ • 1)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁) (hv_bdd : ∀ q, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v q ω)‖ ^ 2 ≤ C₁)
    {w : ℂ} (hw_pos : 0 < w.im)
    {f_bar : ℂ} (hdbar_lb : (3 / 4 : ℝ) ≤ ‖1 + (2 : ℂ) * f_bar‖)
    (hf_bdd : ‖f_bar‖ ≤ w.im⁻¹)
    (hf_eq : f_bar =
      ∫ ω, (((blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal -
        w • 1)⁻¹).trace / ((R * D : ℕ) : ℂ) ∂P)
    {ε_q Δ_r : ℝ} (hε_nn : 0 ≤ ε_q) (hΔ_nn : 0 ≤ Δ_r)
    (hquad_le : ∀ q : UpperPair R, ∫ ω, ‖vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
        (((weightedRankOneSumErase (fun b ↦ ξ b ω)
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map Complex.ofReal - w • 1)⁻¹ *ᵥ
          vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω))) -
      ∫ ω', vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω')) ⬝ᵥ
        (((weightedRankOneSumErase (fun b ↦ ξ b ω')
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) q).map Complex.ofReal - w • 1)⁻¹ *ᵥ
          vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω'))) ∂P‖ ^ 2 ∂P ≤ ε_q)
    (hΔ_le : ∀ q : UpperPair R, ‖(∫ ω, ((blockDiffCov D q.1.1 q.1.2).map Complex.ofReal *
        ((blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal -
          w • 1)⁻¹).trace ∂P) - (2 : ℂ) * f_bar‖ ≤ Δ_r) :
    ‖w * f_bar + 1 - (c : ℂ) * f_bar / (1 + (2 : ℂ) * f_bar)‖ ≤
      (|((R - 1 : ℝ) * p / (D : ℝ)) - c| * (w.im⁻¹ * (4 / 3)) +
        (c + 1) * (4 / 3) *
          (Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1) +
            4 * C₁ / ((D : ℝ) * w.im ^ 2) +
            (2 * C₁ / w.im) * (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2)))) +
        ((c + 1) * (8 * C₁ / (3 * w.im))) * Δ_r := by
  have hw_ne : w.im ≠ 0 := hw_pos.ne'
  have hξ01 (q : UpperPair R) : ∀ᵐ ω ∂P, ξ q ω = 0 ∨ ξ q ω = 1 :=
    (hξ_bern q).2.mono fun _ h ↦ by simpa using h
  have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hR1_pos' : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := Nat.ofNat_le_cast.mpr hr2; linarith
  have hD_pos' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let m_r : ℕ := Fintype.card (UpperPair R)
  have hm_eq : (m_r : ℝ) = (R : ℝ) * ((R : ℝ) - 1) / 2 := by
    have h2 : 2 * m_r = R * (R - 1) := by
      dsimp only [m_r]; rw [card_upperPair]
      exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self R)
    have h2' : (2 : ℝ) * (m_r : ℝ) = (R : ℝ) * ((R : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h2
      push_cast at this
      rwa [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at this
    linarith
  have hm_pos : 0 < m_r := by
    have : 0 < (m_r : ℝ) := by rw [hm_eq]; positivity
    exact Nat.cast_pos.mp this
  let N_r : ℕ := R * D
  have hN_pos' : (0 : ℝ) < N_r := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hD)
  have hN_ne : (N_r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) hD).ne'
  let K₁ : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := ((N_r : ℂ)⁻¹) • 1
  have hK1_norm : ‖K₁‖ ≤ (N_r : ℝ)⁻¹ := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) Matrix.l2_opNorm_one_le
  have hK1_tr : K₁.trace = 1 := by
    simp only [K₁, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, N_r]
    push_cast
    field_simp [hR_pos'.ne', hD_pos'.ne']
    exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega : D ≠ 0)))
  have hK1_lhs :
      ∫ ω, (K₁ * ((blockLaplacianMatrix (fun b ↦ ξ b ω)
        (fun b ↦ v b ω)).map Complex.ofReal - w • 1)⁻¹).trace ∂P = f_bar := by
    rw [hf_eq]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [K₁, N_r]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv,
      mul_comm]
  have hm1 := resolvent_trace_blockLaplacian_eq hp0 hξ_meas hiξ hξ_bern hv_meas hiv hξv hv_bdd K₁
    hw_pos
  simp only [hK1_tr, hK1_lhs] at hm1
  have hpair_approx (q : UpperPair R) :=
    single_pair_denom_approx hξ_meas hiξ hξ01 hv_meas hiv hξv hv_iso hC₁_nn hv_bdd K₁ hw_pos
      hdbar_lb hε_nn q (hquad_le q) (hΔ_le q)
  have hpm_eq : p * (m_r : ℝ) / (N_r : ℝ) = (((R : ℝ) - 1) * p / (D : ℝ)) / 2 := by
    rw [hm_eq]; dsimp only [N_r]; push_cast; field_simp [hR_pos'.ne', hD_pos'.ne']
  have hpm_le : p * (m_r : ℝ) / (N_r : ℝ) ≤ (c + 1) / 2 := by
    have hsub : ((R : ℝ) - 1) * p / (D : ℝ) ≤ (R : ℝ) * p / (D : ℝ) := by
      gcongr; linarith
    linarith
  have havg_tr (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) :
      ∑ q : UpperPair R, (M * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace =
        (m_r : ℂ) * ((2 / ((N_r : ℝ) : ℂ)) * M.trace +
          (M * (blockDiffCovRem R D).map Complex.ofReal).trace) := by
    have hsum_cov :
        (∑ q : UpperPair R, (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal) =
          (m_r : ℂ) • ((2 / ((N_r : ℝ) : ℂ)) • 1 +
            (blockDiffCovRem R D).map Complex.ofReal) := by
      dsimp only [m_r, N_r]; simpa using sum_map_ofReal_blockDiffCov_eq hr2 hD
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum_cov, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
      mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have hdbar_inv : ‖1 + (2 : ℂ) * f_bar‖⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  let Gfull (ω : Ω) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
    ((blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - w • 1)⁻¹
  let Geq (q : UpperPair R) (ω : Ω) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
    ((weightedRankOneSumErase (fun b ↦ ξ b ω)
      (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map Complex.ofReal - w • 1)⁻¹
  let f_q (q : UpperPair R) : ℂ :=
    ∫ ω, ((blockDiffCov D q.1.1 q.1.2).map Complex.ofReal * Gfull ω).trace ∂P
  have hGf_aem : AEMeasurable Gfull P := by
    refine TauCeti.measurable_matrix_inv.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_)
    simp only [Matrix.sub_apply, Matrix.map_apply, blockLaplacianMatrix_eq_weightedRankOneSum,
      weightedRankOneSum_apply, blockDiffVec_apply, Complex.ofReal_sum]
    refine (Finset.aemeasurable_fun_sum (Finset.univ : Finset (UpperPair R)) fun b _ ↦ ?_).sub
      measurable_const.aemeasurable
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable (hξ_meas b)).mul
      ((aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((hv_meas b).eval i.2))).mul
        (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
          ((hv_meas b).eval j.2))))
  have hG_norm (ω : Ω) : ‖Gfull ω‖ ≤ w.im⁻¹ := by
    have h1 := (isHermitian_blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map_ofReal
      |>.l2_opNorm_inv_sub_smul_one_le hw_ne
    simpa [abs_of_pos hw_pos] using h1
  have hGf_int : Integrable Gfull P :=
    Integrable.of_bound hGf_aem.aestronglyMeasurable w.im⁻¹ (.of_forall hG_norm)
  have hsum_Gf :
      (∑ q : UpperPair R, f_q q) =
        (m_r : ℂ) * ((2 : ℂ) * f_bar +
          ∫ ω, ((blockDiffCovRem R D).map Complex.ofReal * Gfull ω).trace ∂P) := by
    have hcomm_q (q : UpperPair R) :
        f_q q = ∫ ω, (Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ Matrix.trace_mul_comm _ _)
    have hint_q (q : UpperPair R) :
        Integrable (fun ω ↦ (Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          (hGf_int.aemeasurable.mul_const _)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) *
          (w.im⁻¹ * ‖(blockDiffCov D q.1.1 q.1.2).map Complex.ofReal‖))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (hG_norm ω) (norm_nonneg _))) (Nat.cast_nonneg _)))
    have hint_rem :
        Integrable (fun ω ↦ (Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          (hGf_int.aemeasurable.mul_const _)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) *
          (w.im⁻¹ * ‖(blockDiffCovRem R D).map Complex.ofReal‖))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (hG_norm ω) (norm_nonneg _))) (Nat.cast_nonneg _)))
    have hGf_tr : Integrable (fun ω ↦ (Gfull ω).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          hGf_aem).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) * w.im⁻¹)
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hG_norm ω) (Nat.cast_nonneg _)))
    simp_rw [hcomm_q]
    rw [← integral_finsetSum Finset.univ fun q _ ↦ hint_q q]
    simp_rw [havg_tr]
    rw [integral_const_mul, integral_add (hGf_tr.const_mul _) hint_rem,
      integral_const_mul]
    congr 2
    · have htr_eq : (∫ ω, (Gfull ω).trace ∂P) = (N_r : ℂ) * f_bar := by
        rw [hf_eq, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [Gfull, N_r]; push_cast
        exact (mul_div_cancel₀ _ (by exact_mod_cast mul_ne_zero hR_pos'.ne' hD_pos'.ne')).symm
      rw [htr_eq]; push_cast; field_simp [hR_pos'.ne', hD_pos'.ne']
    · exact integral_congr_ae (.of_forall fun ω ↦ Matrix.trace_mul_comm _ _)
  have hrem_int_bdd :
      ‖∫ ω, ((blockDiffCovRem R D).map Complex.ofReal * Gfull ω).trace ∂P‖ ≤
        2 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1) := by
    have hint : Integrable (fun ω ↦
        ((blockDiffCovRem R D).map Complex.ofReal * Gfull ω).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          (hGf_int.aemeasurable.const_mul _)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) *
          (‖(blockDiffCovRem R D).map Complex.ofReal‖ * w.im⁻¹))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (hG_norm ω) (norm_nonneg _))) (Nat.cast_nonneg _)))
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint.norm
        (integrable_const (2 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)))
        (.of_forall fun ω ↦ ?_)).trans_eq (by simp))
    dsimp only
    have h1 := norm_trace_blockDiffCovRem_mul_le hr2 hD (Gfull ω)
    have hG1 : ‖Gfull ω‖ ≤ w.im⁻¹ := hG_norm ω
    exact h1.trans (by gcongr)
  have hq_pert (q : UpperPair R) :
      ‖(∫ ω, (Geq q ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) -
        f_q q‖ ≤ 8 * C₁ / ((D : ℝ) * w.im ^ 2) := by
    let Qq := (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal
    have hcomm1 : (∫ ω, (Geq q ω * Qq).trace ∂P) = ∫ ω, (Qq * Geq q ω).trace ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ Matrix.trace_mul_comm _ _)
    have hGe_int : Integrable (fun ω ↦ (Qq * Geq q ω).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          (aemeasurable_mul_inv_weightedRankOneSumErase hξ_meas
            (fun b ↦ by
              have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec b.1.1 b.1.2 u) :=
                measurable_pi_iff.2 fun x ↦ by
                  simp only [blockDiffVec_apply]
                  exact measurable_const.mul (measurable_pi_apply x.2)
              exact hm.comp_aemeasurable (hv_meas b)) Qq w q)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) * (‖Qq‖ * w.im⁻¹))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left (by
            have h1 := norm_mul_inv_weightedRankOneSumErase_le
              (fun b ↦ ξ b ω) (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) Qq q hw_ne
            rwa [abs_of_pos hw_pos, div_eq_mul_inv] at h1) (Nat.cast_nonneg _)))
    have hGf_q : Integrable (fun ω ↦ (Qq * Gfull ω).trace) P := by
      have hrew : (fun ω ↦ (Qq * Gfull ω).trace) = fun ω ↦
          (Qq * ((weightedRankOneSum (fun b ↦ ξ b ω)
            (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω))).map Complex.ofReal - w • 1)⁻¹).trace :=
        funext fun ω ↦ by dsimp only [Gfull]; rw [blockLaplacianMatrix_eq_weightedRankOneSum]
      rw [hrew]
      exact (memLp_trace_mul_inv_weightedRankOneSum hξ_meas
        (fun b ↦ by
          have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec b.1.1 b.1.2 u) :=
            measurable_pi_iff.2 fun x ↦ by
              simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
          exact hm.comp_aemeasurable (hv_meas b)) Qq hw_ne).integrable one_le_two
    rw [hcomm1]
    change ‖(∫ ω, (Qq * Geq q ω).trace ∂P) - ∫ ω, (Qq * Gfull ω).trace ∂P‖ ≤ _
    rw [← integral_sub hGe_int hGf_q]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hGe_int.sub hGf_q).norm
        (integrable_const (8 * C₁ / ((D : ℝ) * w.im ^ 2)))
        ((hv_bdd q).and (hξ01 q) |>.mono fun ω ⟨hω, hξq⟩ ↦ ?_)).trans_eq (by simp))
    dsimp only [Pi.sub_apply]
    rw [← Matrix.trace_sub, ← Matrix.mul_sub,
      show Geq q ω - Gfull ω = -(Gfull ω - Geq q ω) by abel,
      Matrix.mul_neg, Matrix.trace_neg, norm_neg]
    have hGf_eq : Gfull ω =
        (((weightedRankOneSumErase (fun b ↦ ξ b ω)
            (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q) +
          ξ q ω • vecMulVec (blockDiffVec q.1.1 q.1.2 (v q ω))
            (blockDiffVec q.1.1 q.1.2 (v q ω))).map Complex.ofReal - w • 1)⁻¹ := by
      dsimp only [Gfull]
      rw [blockLaplacianMatrix_eq_weightedRankOneSum, weightedRankOneSum_eq_erase_add]
    rw [hGf_eq]
    have h0 := IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le
      (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q) Qq (ξ q ω)
      (blockDiffVec q.1.1 q.1.2 (v q ω)) hw_ne
    have hξ1 : |ξ q ω| ≤ 1 := by
      rcases hξq with h0' | h1'
      · simp [h0']
      · simp [h1']
    have hQ1 : ‖Qq‖ ≤ 4 * (D : ℝ)⁻¹ := l2_opNorm_map_ofReal_blockDiffCov_le q.1.1 q.1.2
    have hY1 : ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v q ω))‖ ^ 2 ≤ 2 * C₁ := by
      rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
    calc
      _ ≤ |ξ q ω| * ‖Qq‖ *
            ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v q ω))‖ ^ 2 / w.im ^ 2 := h0
      _ ≤ 1 * (4 * (D : ℝ)⁻¹) * (2 * C₁) / w.im ^ 2 := by gcongr
      _ = 8 * C₁ / ((D : ℝ) * w.im ^ 2) := by ring
  let A_q (q : UpperPair R) : ℂ :=
    ∫ ω, (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
      ((K₁ * Geq q ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) /
    (1 + vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
      (Geq q ω *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) ∂P
  let B_q (q : UpperPair R) : ℂ :=
    (∫ ω, (K₁ * Geq q ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) /
      (1 + (2 : ℂ) * f_bar)
  have hB_q_eq (q : UpperPair R) :
      B_q q = (N_r : ℂ)⁻¹ *
        (∫ ω, (Geq q ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) /
        (1 + (2 : ℂ) * f_bar) := by
    dsimp only [B_q, K₁]
    simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, integral_const_mul, one_mul]
  have hstep1 :
      ‖(p : ℂ) * ∑ q : UpperPair R, (A_q q - B_q q)‖ ≤
        (c + 1) * (4 / 3) *
          ((2 * C₁ / w.im) * (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2))) +
        ((c + 1) * (8 * C₁ / (3 * w.im))) * Δ_r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
    have hnonneg : 0 ≤ Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r := by positivity
    have hK1_sc :
        ‖K₁‖ * (2 * C₁) / w.im * (4 / 3) ≤ (N_r : ℝ)⁻¹ * (2 * C₁) / w.im * (4 / 3) := by
      gcongr
    have hsum_le :
        ‖∑ q : UpperPair R, (A_q q - B_q q)‖ ≤
          (m_r : ℝ) * (((N_r : ℝ)⁻¹ * (2 * C₁) / w.im) * (4 / 3) *
            (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦
        (hpair_approx q).trans (mul_le_mul_of_nonneg_right hK1_sc hnonneg)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul, m_r]))
    have hc1_nn : 0 ≤ (c + 1) / 2 := div_nonneg (le_trans (by positivity) hrp) zero_le_two
    calc
      p * ‖∑ q : UpperPair R, (A_q q - B_q q)‖
          ≤ p * ((m_r : ℝ) * (((N_r : ℝ)⁻¹ * (2 * C₁) / w.im) * (4 / 3) *
              (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r))) := by gcongr
      _ = (p * (m_r : ℝ) / (N_r : ℝ)) * (4 / 3) * (2 * C₁ / w.im) *
            (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r) := by ring
      _ ≤ ((c + 1) / 2) * (4 / 3) * (2 * C₁ / w.im) *
            (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r) := by gcongr
      _ ≤ (c + 1) * (4 / 3) * (2 * C₁ / w.im) *
            (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r) := by
          have hhalf : (c + 1) / 2 ≤ c + 1 := half_le_self (le_trans (by positivity) hrp)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hhalf (by norm_num)) (by positivity))
            hnonneg
      _ = (c + 1) * (4 / 3) *
            ((2 * C₁ / w.im) * (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2))) +
          ((c + 1) * (8 * C₁ / (3 * w.im))) * Δ_r := by ring
  have hstep2 :
      ‖(p : ℂ) * ∑ q : UpperPair R, B_q q -
        (p : ℂ) * (N_r : ℂ)⁻¹ * (∑ q : UpperPair R, f_q q) / (1 + (2 : ℂ) * f_bar)‖ ≤
        (c + 1) * (4 / 3) * (4 * C₁ / ((D : ℝ) * w.im ^ 2)) := by
    have heq :
        (p : ℂ) * ∑ q : UpperPair R, B_q q -
          (p : ℂ) * (N_r : ℂ)⁻¹ * (∑ q : UpperPair R, f_q q) / (1 + (2 : ℂ) * f_bar) =
        ((p : ℂ) * (N_r : ℂ)⁻¹ / (1 + (2 : ℂ) * f_bar)) *
          ∑ q : UpperPair R,
            ((∫ ω, (Geq q ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) -
              f_q q) := by
      simp_rw [hB_q_eq, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [heq, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hp0, norm_inv, Complex.norm_natCast]
    have hsum_le :
        ‖∑ q : UpperPair R,
            ((∫ ω, (Geq q ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) -
              f_q q)‖ ≤
          (m_r : ℝ) * (8 * C₁ / ((D : ℝ) * w.im ^ 2)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ hq_pert q).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul, m_r]))
    calc
      p * (N_r : ℝ)⁻¹ / ‖1 + (2 : ℂ) * f_bar‖ * ‖∑ q : UpperPair R, _‖
          ≤ p * (N_r : ℝ)⁻¹ * (4 / 3) * ((m_r : ℝ) * (8 * C₁ / ((D : ℝ) * w.im ^ 2))) := by
            rw [div_eq_mul_inv]; gcongr
      _ = (p * (m_r : ℝ) / (N_r : ℝ)) * (4 / 3) * (8 * C₁ / ((D : ℝ) * w.im ^ 2)) := by ring
      _ ≤ ((c + 1) / 2) * (4 / 3) * (8 * C₁ / ((D : ℝ) * w.im ^ 2)) := by gcongr
      _ = (c + 1) * (4 / 3) * (4 * C₁ / ((D : ℝ) * w.im ^ 2)) := by ring
  have hstep3 :
      ‖(p : ℂ) * (N_r : ℂ)⁻¹ * (∑ q : UpperPair R, f_q q) / (1 + (2 : ℂ) * f_bar) -
        (c : ℂ) * f_bar / (1 + (2 : ℂ) * f_bar)‖ ≤
        |(((R : ℝ) - 1) * p / (D : ℝ)) - c| * (w.im⁻¹ * (4 / 3)) +
        (c + 1) * (4 / 3) * (Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)) := by
    rw [hsum_Gf]
    have hc1_nn : 0 ≤ (c + 1) / 2 := div_nonneg (le_trans (by positivity) hrp) zero_le_two
    have hcoef_eq :
        (p : ℂ) * (N_r : ℂ)⁻¹ * ((m_r : ℂ) * ((2 : ℂ) * f_bar)) =
          (((R : ℂ) - 1) * (p : ℂ) / (D : ℂ)) * f_bar := by
      have hcast :
          (p : ℂ) * (N_r : ℂ)⁻¹ * (m_r : ℂ) =
            (((R : ℂ) - 1) * (p : ℂ) / (D : ℂ)) / 2 := by
        have hpm_mul : p * (N_r : ℝ)⁻¹ * (m_r : ℝ) = ((R : ℝ) - 1) * p / (D : ℝ) / 2 := by
          linarith [show p * (m_r : ℝ) / (N_r : ℝ) = p * (N_r : ℝ)⁻¹ * (m_r : ℝ) by ring, hpm_eq]
        simpa using congrArg Complex.ofReal hpm_mul
      calc
        (p : ℂ) * (N_r : ℂ)⁻¹ * ((m_r : ℂ) * ((2 : ℂ) * f_bar))
            = ((p : ℂ) * (N_r : ℂ)⁻¹ * (m_r : ℂ)) * ((2 : ℂ) * f_bar) := by ring
        _ = ((((R : ℂ) - 1) * (p : ℂ) / (D : ℂ)) / 2) * ((2 : ℂ) * f_bar) := by rw [hcast]
        _ = (((R : ℂ) - 1) * (p : ℂ) / (D : ℂ)) * f_bar := by ring
    have hsplit :
        (p : ℂ) * (N_r : ℂ)⁻¹ * ((m_r : ℂ) * ((2 : ℂ) * f_bar +
          ∫ ω, ((blockDiffCovRem R D).map Complex.ofReal * Gfull ω).trace ∂P)) /
          (1 + (2 : ℂ) * f_bar) - (c : ℂ) * f_bar / (1 + (2 : ℂ) * f_bar) =
        (((((R : ℝ) - 1) * p / (D : ℝ) - c : ℝ) : ℂ) * f_bar / (1 + (2 : ℂ) * f_bar)) +
        ((p : ℂ) * (N_r : ℂ)⁻¹ * (m_r : ℂ) *
          (∫ ω, ((blockDiffCovRem R D).map Complex.ofReal * Gfull ω).trace ∂P) /
          (1 + (2 : ℂ) * f_bar)) := by
      rw [mul_add, mul_add, add_div, hcoef_eq]; push_cast; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hf_bdd hdbar_inv (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr hw_pos.le))
        (abs_nonneg _)
    · rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp0, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
        div_eq_mul_inv]
      calc
        p * (N_r : ℝ)⁻¹ * (m_r : ℝ) *
            ‖∫ ω, ((blockDiffCovRem R D).map Complex.ofReal * Gfull ω).trace ∂P‖ *
            ‖1 + (2 : ℂ) * f_bar‖⁻¹
            = (p * (m_r : ℝ) / (N_r : ℝ)) * ‖1 + (2 : ℂ) * f_bar‖⁻¹ *
                ‖∫ ω, ((blockDiffCovRem R D).map Complex.ofReal * Gfull ω).trace ∂P‖ := by ring
        _ ≤ ((c + 1) / 2) * (4 / 3) * (2 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)) := by
            have h1 : (p * (m_r : ℝ) / (N_r : ℝ)) * ‖1 + (2 : ℂ) * f_bar‖⁻¹ ≤
                ((c + 1) / 2) * (4 / 3) :=
              mul_le_mul hpm_le hdbar_inv (inv_nonneg.mpr (norm_nonneg _)) hc1_nn
            exact mul_le_mul h1 hrem_int_bdd (norm_nonneg _)
              (mul_nonneg hc1_nn (by norm_num))
        _ = (c + 1) * (4 / 3) * (Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)) := by ring
  have htotal :
      w * f_bar + 1 - (c : ℂ) * f_bar / (1 + (2 : ℂ) * f_bar) =
        ((p : ℂ) * ∑ q : UpperPair R, (A_q q - B_q q)) +
        ((p : ℂ) * ∑ q : UpperPair R, B_q q -
          (p : ℂ) * (N_r : ℂ)⁻¹ * (∑ q : UpperPair R, f_q q) / (1 + (2 : ℂ) * f_bar)) +
        ((p : ℂ) * (N_r : ℂ)⁻¹ * (∑ q : UpperPair R, f_q q) / (1 + (2 : ℂ) * f_bar) -
          (c : ℂ) * f_bar / (1 + (2 : ℂ) * f_bar)) := by
    rw [hm1]; simp only [A_q, Finset.sum_sub_distrib, mul_sub]; abel
  rw [htotal]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  exact (add_le_add (add_le_add hstep1 hstep2) hstep3).trans_eq (by ring)

/-- Pair-covariance self-consistent Stieltjes error bound via `K₂ = Q^{q₀}` and disjoint-pair
cancellation (`Section \ref{s:t2}`). -/
theorem norm_blockLaplacian_resolvent_pair_err_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R D : ℕ} (hr2 : 2 ≤ R) (hD : 1 ≤ D)
    {p c : ℝ} (hp0 : 0 ≤ p) (hrp : (R : ℝ) * p / (D : ℝ) ≤ c + 1)
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ q, AEMeasurable (ξ q) P)
    (hiξ : iIndepFun ξ P)
    (hξ_bern : ∀ q, P (ξ q ⁻¹' {1}) = ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ξ q ω ∈ ({0, 1} : Set ℝ))
    {v : UpperPair R → Ω → Fin D → ℝ} (hv_meas : ∀ q, AEMeasurable (v q) P)
    (hiv : iIndepFun v P) (hξv : IndepFun (fun ω q ↦ ξ q ω) (fun ω q ↦ v q ω) P)
    (hv_iso : ∀ q, secondMomentMatrix P (v q) = (D : ℝ)⁻¹ • 1)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁) (hv_bdd : ∀ q, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v q ω)‖ ^ 2 ≤ C₁)
    {w : ℂ} (hw_pos : 0 < w.im)
    {f_bar : ℂ} (hdbar_lb : (3 / 4 : ℝ) ≤ ‖1 + (2 : ℂ) * f_bar‖)
    {ε_q Δ_r : ℝ} (hε_nn : 0 ≤ ε_q) (hΔ_nn : 0 ≤ Δ_r)
    (hquad_le : ∀ q : UpperPair R, ∫ ω, ‖vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
        (((weightedRankOneSumErase (fun b ↦ ξ b ω)
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map Complex.ofReal - w • 1)⁻¹ *ᵥ
          vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω))) -
      ∫ ω', vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω')) ⬝ᵥ
        (((weightedRankOneSumErase (fun b ↦ ξ b ω')
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) q).map Complex.ofReal - w • 1)⁻¹ *ᵥ
          vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω'))) ∂P‖ ^ 2 ∂P ≤ ε_q)
    (hΔ_le : ∀ q : UpperPair R, ‖(∫ ω, ((blockDiffCov D q.1.1 q.1.2).map Complex.ofReal *
        ((blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal -
          w • 1)⁻¹).trace ∂P) - (2 : ℂ) * f_bar‖ ≤ Δ_r)
    (q₀ : UpperPair R) :
    let f_q₀ : ℂ :=
      ∫ ω, ((blockDiffCov D q₀.1.1 q₀.1.2).map Complex.ofReal *
        ((blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal -
          w • 1)⁻¹).trace ∂P
    ‖w * f_q₀ + 2 - (c : ℂ) * f_q₀ / (1 + (2 : ℂ) * f_bar)‖ ≤
      (|((R - 1 : ℝ) * p / (D : ℝ)) - c| * (2 * w.im⁻¹ * (4 / 3)) +
        (c + 1) * (4 / 3) *
          (4 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1) +
            128 * C₁ / ((D : ℝ) * w.im ^ 2) +
            (32 * C₁ / w.im) * (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2)))) +
        ((c + 1) * (128 * C₁ / (3 * w.im))) * Δ_r := by
  intro f_q₀
  have hw_ne : w.im ≠ 0 := hw_pos.ne'
  have hξ01 (q : UpperPair R) : ∀ᵐ ω ∂P, ξ q ω = 0 ∨ ξ q ω = 1 :=
    (hξ_bern q).2.mono fun _ h ↦ by simpa using h
  have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hR1_pos' : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := Nat.ofNat_le_cast.mpr hr2; linarith
  have hD_pos' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let m_r : ℕ := Fintype.card (UpperPair R)
  have hm_eq : (m_r : ℝ) = (R : ℝ) * ((R : ℝ) - 1) / 2 := by
    have h2 : 2 * m_r = R * (R - 1) := by
      dsimp only [m_r]; rw [card_upperPair]
      exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self R)
    have h2' : (2 : ℝ) * (m_r : ℝ) = (R : ℝ) * ((R : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h2
      push_cast at this
      rwa [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at this
    linarith
  have hm_pos : 0 < m_r := by
    have : 0 < (m_r : ℝ) := by rw [hm_eq]; positivity
    exact Nat.cast_pos.mp this
  let N_r : ℕ := R * D
  have hN_ne : (N_r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) hD).ne'
  let K₂ : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
    (blockDiffCov D q₀.1.1 q₀.1.2).map Complex.ofReal
  have hK2_norm : ‖K₂‖ ≤ 4 * (D : ℝ)⁻¹ :=
    l2_opNorm_map_ofReal_blockDiffCov_le q₀.1.1 q₀.1.2
  have hK2_tr : K₂.trace = 2 := by
    simp only [K₂, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, ← Complex.ofReal_sum]
    rw [show ∑ i, blockDiffCov D q₀.1.1 q₀.1.2 i i = (blockDiffCov D q₀.1.1 q₀.1.2).trace from rfl,
      trace_blockDiffCov (ne_of_lt q₀.2) (by omega : D ≠ 0)]
    norm_num
  have hK2_symm : K₂ᵀ = K₂ := by
    ext i j
    have h := congrFun (congrFun (isHermitian_blockDiffCov D q₀.1.1 q₀.1.2).eq i) j
    simp only [K₂, Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_trivial] at h ⊢
    exact congrArg Complex.ofReal h
  have hK2_lhs :
      ∫ ω, (K₂ * ((blockLaplacianMatrix (fun b ↦ ξ b ω)
        (fun b ↦ v b ω)).map Complex.ofReal - w • 1)⁻¹).trace ∂P = f_q₀ := rfl
  have hm2 := resolvent_trace_blockLaplacian_eq hp0 hξ_meas hiξ hξ_bern hv_meas hiv hξv hv_bdd K₂
    hw_pos
  simp only [hK2_tr, hK2_lhs] at hm2
  have hpair_approx (q : UpperPair R) :=
    single_pair_denom_approx hξ_meas hiξ hξ01 hv_meas hiv hξv hv_iso hC₁_nn hv_bdd K₂ hw_pos
      hdbar_lb hε_nn q (hquad_le q) (hΔ_le q)
  have hdbar_inv : ‖1 + (2 : ℂ) * f_bar‖⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  let Gfull (ω : Ω) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
    ((blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - w • 1)⁻¹
  let Geq (q : UpperPair R) (ω : Ω) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
    ((weightedRankOneSumErase (fun b ↦ ξ b ω)
      (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map Complex.ofReal - w • 1)⁻¹
  have hGf_aem : AEMeasurable Gfull P := by
    refine TauCeti.measurable_matrix_inv.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_)
    simp only [Matrix.sub_apply, Matrix.map_apply, blockLaplacianMatrix_eq_weightedRankOneSum,
      weightedRankOneSum_apply, blockDiffVec_apply, Complex.ofReal_sum]
    refine (Finset.aemeasurable_fun_sum (Finset.univ : Finset (UpperPair R)) fun b _ ↦ ?_).sub
      measurable_const.aemeasurable
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable (hξ_meas b)).mul
      ((aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((hv_meas b).eval i.2))).mul
        (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
          ((hv_meas b).eval j.2))))
  have hG_norm (ω : Ω) : ‖Gfull ω‖ ≤ w.im⁻¹ := by
    have h1 := (isHermitian_blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map_ofReal
      |>.l2_opNorm_inv_sub_smul_one_le hw_ne
    simpa [abs_of_pos hw_pos] using h1
  have hGf_int : Integrable Gfull P :=
    Integrable.of_bound hGf_aem.aestronglyMeasurable w.im⁻¹ (.of_forall hG_norm)
  have hfrq_bdd : ‖f_q₀‖ ≤ 2 * w.im⁻¹ := by
    have hint : Integrable (fun ω ↦ (K₂ * Gfull ω).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          (hGf_int.aemeasurable.const_mul _)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) * (‖K₂‖ * w.im⁻¹))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (hG_norm ω) (norm_nonneg _))) (Nat.cast_nonneg _)))
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint.norm (integrable_const _) (.of_forall fun ω ↦ ?_)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
    dsimp only
    let u : Fin D → Fin R × Fin D → ℝ :=
      fun γ ↦ blockDiffVec q₀.1.1 q₀.1.2 (Pi.single (M := fun _ : Fin D ↦ ℝ) γ 1)
    have hcov_eq :
        K₂ = (↑((D : ℝ)⁻¹) : ℂ) •
          ∑ γ : Fin D, vecMulVec (vecOfReal (u γ)) (vecOfReal (u γ)) := by
      ext ⟨i, α⟩ ⟨j, β⟩
      simp only [K₂, Matrix.map_apply, blockDiffCov_apply, Matrix.smul_apply, Matrix.sum_apply,
        vecMulVec_apply, vecOfReal_apply, smul_eq_mul, u, blockDiffVec_apply,
        Complex.ofReal_mul, Complex.ofReal_sub, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero]
      have hsum :
          (∑ γ : Fin D,
            ((((if i = q₀.1.1 then (1 : ℂ) else 0) - (if i = q₀.1.2 then 1 else 0)) *
                ((Pi.single (M := fun _ : Fin D ↦ ℝ) γ 1 α : ℝ) : ℂ)) *
              (((if j = q₀.1.1 then (1 : ℂ) else 0) - (if j = q₀.1.2 then 1 else 0)) *
                ((Pi.single (M := fun _ : Fin D ↦ ℝ) γ 1 β : ℝ) : ℂ)))) =
            ((if i = q₀.1.1 then (1 : ℂ) else 0) - (if i = q₀.1.2 then 1 else 0)) *
              ((if j = q₀.1.1 then (1 : ℂ) else 0) - (if j = q₀.1.2 then 1 else 0)) *
              (if α = β then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single α]
        · by_cases hαβ : α = β
          · subst hαβ; simp
          · simp [hαβ]
        · intro γ _ hγ; simp [Pi.single_eq_of_ne hγ.symm]
        · intro h; exact absurd (Finset.mem_univ α) h
      rw [hsum]
    have htr :
        (K₂ * Gfull ω).trace =
          (↑((D : ℝ)⁻¹) : ℂ) *
            ∑ γ : Fin D, vecOfReal (u γ) ⬝ᵥ (Gfull ω *ᵥ vecOfReal (u γ)) := by
      rw [hcov_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.sum_mul, Matrix.trace_sum]
      congr 1
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hu_norm (γ : Fin D) : ‖WithLp.toLp 2 (u γ)‖ ^ 2 = 2 := by
      dsimp only [u]
      rw [norm_toLp_blockDiffVec_sq (ne_of_lt q₀.2), norm_toLp_two_sq]
      rw [Finset.sum_eq_single γ]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ γ) h
    have hterm (γ : Fin D) :
        ‖vecOfReal (u γ) ⬝ᵥ (Gfull ω *ᵥ vecOfReal (u γ))‖ ≤ 2 * w.im⁻¹ := by
      calc
        ‖vecOfReal (u γ) ⬝ᵥ (Gfull ω *ᵥ vecOfReal (u γ))‖
            ≤ ‖Gfull ω‖ * ‖WithLp.toLp 2 (u γ)‖ * ‖WithLp.toLp 2 (u γ)‖ :=
          norm_dotProduct_mulVec_vecOfReal_le (Gfull ω) (u γ) (u γ)
        _ = ‖Gfull ω‖ * ‖WithLp.toLp 2 (u γ)‖ ^ 2 := by ring
        _ ≤ w.im⁻¹ * 2 := mul_le_mul (hG_norm ω) (hu_norm γ).le (sq_nonneg _) (by positivity)
        _ = 2 * w.im⁻¹ := by ring
    rw [htr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      (D : ℝ)⁻¹ * ‖∑ γ : Fin D, vecOfReal (u γ) ⬝ᵥ (Gfull ω *ᵥ vecOfReal (u γ))‖
          ≤ (D : ℝ)⁻¹ * ∑ γ : Fin D, ‖vecOfReal (u γ) ⬝ᵥ (Gfull ω *ᵥ vecOfReal (u γ))‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ (D : ℝ)⁻¹ * ((D : ℝ) * (2 * w.im⁻¹)) := by
            gcongr
            exact (Finset.sum_le_sum fun γ _ ↦ hterm γ).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul])
      _ = 2 * w.im⁻¹ := by field_simp [hD_pos'.ne']
  have hpm_eq : p * (m_r : ℝ) / (N_r : ℝ) = (((R : ℝ) - 1) * p / (D : ℝ)) / 2 := by
    rw [hm_eq]; dsimp only [N_r]; push_cast; field_simp [hR_pos'.ne', hD_pos'.ne']
  have hpm_le : p * (m_r : ℝ) / (N_r : ℝ) ≤ (c + 1) / 2 := by
    have hsub : ((R : ℝ) - 1) * p / (D : ℝ) ≤ (R : ℝ) * p / (D : ℝ) := by
      gcongr; linarith
    linarith
  let Disj : Finset (UpperPair R) := Finset.univ.filter fun q : UpperPair R ↦
    (q₀.1.1 ≠ q.1.1 ∧ q₀.1.1 ≠ q.1.2) ∧ (q₀.1.2 ≠ q.1.1 ∧ q₀.1.2 ≠ q.1.2)
  let Overlap : Finset (UpperPair R) := Finset.univ.filter fun q : UpperPair R ↦
    ¬((q₀.1.1 ≠ q.1.1 ∧ q₀.1.1 ≠ q.1.2) ∧ (q₀.1.2 ≠ q.1.1 ∧ q₀.1.2 ≠ q.1.2))
  have hoverlap_card : (Overlap.card : ℝ) ≤ 4 * (R : ℝ) :=
    card_overlapping_upperPair_le q₀.1.1 q₀.1.2
  have hdisj_num (q : UpperPair R) (hq : q ∈ Disj) (ω : Ω) :
      vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
        ((K₂ * Geq q ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω))) = 0 := by
    simp only [Disj, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hK2_symm, dotProduct_comm]
    exact dotProduct_map_ofReal_blockDiffCov_mulVec_blockDiffVec_eq_zero_of_disjoint
      q₀.1.1 q₀.1.2 q.1.1 q.1.2 hq.1 hq.2 _ _
  have hdisj_tr (q : UpperPair R) (hq : q ∈ Disj) (ω : Ω) :
      (K₂ * Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace = 0 := by
    simp only [Disj, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact trace_blockDiffCov_mul_mul_blockDiffCov_eq_zero_of_disjoint
      q₀.1.1 q₀.1.2 q.1.1 q.1.2 hq.1 hq.2 _
  have hq_pert2 (q : UpperPair R) :
      ‖(∫ ω, (K₂ * Geq q ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) -
        ∫ ω, (K₂ * Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P‖ ≤
        32 * C₁ / ((D : ℝ) ^ 2 * w.im ^ 2) := by
    let Qq := (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal
    change ‖(∫ ω, (K₂ * Geq q ω * Qq).trace ∂P) - ∫ ω, (K₂ * Gfull ω * Qq).trace ∂P‖ ≤
      32 * C₁ / ((D : ℝ) ^ 2 * w.im ^ 2)
    have hrew1 (ω : Ω) : (K₂ * Geq q ω * Qq).trace = ((Qq * K₂) * Geq q ω).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hrew2 (ω : Ω) : (K₂ * Gfull ω * Qq).trace = ((Qq * K₂) * Gfull ω).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [hrew1, hrew2]
    have hGe_int : Integrable (fun ω ↦ ((Qq * K₂) * Geq q ω).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          (aemeasurable_mul_inv_weightedRankOneSumErase hξ_meas
            (fun b ↦ by
              have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec b.1.1 b.1.2 u) :=
                measurable_pi_iff.2 fun x ↦ by
                  simp only [blockDiffVec_apply]
                  exact measurable_const.mul (measurable_pi_apply x.2)
              exact hm.comp_aemeasurable (hv_meas b)) (Qq * K₂) w q)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) * (‖Qq * K₂‖ * w.im⁻¹))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left (by
            have h1 := norm_mul_inv_weightedRankOneSumErase_le
              (fun b ↦ ξ b ω) (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) (Qq * K₂) q hw_ne
            rwa [abs_of_pos hw_pos, div_eq_mul_inv] at h1) (Nat.cast_nonneg _)))
    have hGf_q : Integrable (fun ω ↦ ((Qq * K₂) * Gfull ω).trace) P := by
      have hrew : (fun ω ↦ ((Qq * K₂) * Gfull ω).trace) = fun ω ↦
          ((Qq * K₂) * ((weightedRankOneSum (fun b ↦ ξ b ω)
            (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω))).map Complex.ofReal - w • 1)⁻¹).trace :=
        funext fun ω ↦ by dsimp only [Gfull]; rw [blockLaplacianMatrix_eq_weightedRankOneSum]
      rw [hrew]
      exact (memLp_trace_mul_inv_weightedRankOneSum hξ_meas
        (fun b ↦ by
          have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec b.1.1 b.1.2 u) :=
            measurable_pi_iff.2 fun x ↦ by
              simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
          exact hm.comp_aemeasurable (hv_meas b)) (Qq * K₂) hw_ne).integrable one_le_two
    rw [← integral_sub hGe_int hGf_q]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hGe_int.sub hGf_q).norm (integrable_const _)
        ((hv_bdd q).and (hξ01 q) |>.mono fun ω ⟨hω, hξq⟩ ↦ ?_)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
    dsimp only [Pi.sub_apply]
    rw [← Matrix.trace_sub, ← Matrix.mul_sub,
      show Geq q ω - Gfull ω = -(Gfull ω - Geq q ω) by abel,
      Matrix.mul_neg, Matrix.trace_neg, norm_neg]
    have hGf_eq : Gfull ω =
        (((weightedRankOneSumErase (fun b ↦ ξ b ω)
            (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q) +
          ξ q ω • vecMulVec (blockDiffVec q.1.1 q.1.2 (v q ω))
            (blockDiffVec q.1.1 q.1.2 (v q ω))).map Complex.ofReal - w • 1)⁻¹ := by
      dsimp only [Gfull]
      rw [blockLaplacianMatrix_eq_weightedRankOneSum, weightedRankOneSum_eq_erase_add]
    rw [hGf_eq]
    have h0 := IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le
      (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q) (Qq * K₂) (ξ q ω)
      (blockDiffVec q.1.1 q.1.2 (v q ω)) hw_ne
    have hξ1 : |ξ q ω| ≤ 1 := by
      rcases hξq with h0' | h1'
      · simp [h0']
      · simp [h1']
    have hQK : ‖Qq * K₂‖ ≤ (4 * (D : ℝ)⁻¹) * (4 * (D : ℝ)⁻¹) :=
      (norm_mul_le _ _).trans (mul_le_mul (l2_opNorm_map_ofReal_blockDiffCov_le q.1.1 q.1.2)
        hK2_norm (norm_nonneg _) (by positivity))
    have hY1 : ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v q ω))‖ ^ 2 ≤ 2 * C₁ := by
      rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
    calc
      _ ≤ |ξ q ω| * ‖Qq * K₂‖ *
            ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v q ω))‖ ^ 2 / w.im ^ 2 := h0
      _ ≤ 1 * ((4 * (D : ℝ)⁻¹) * (4 * (D : ℝ)⁻¹)) * (2 * C₁) / w.im ^ 2 := by gcongr
      _ = 32 * C₁ / ((D : ℝ) ^ 2 * w.im ^ 2) := by ring
  have havg_tr2 :
      (∑ q : UpperPair R,
        ∫ ω, (K₂ * Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) =
        (m_r : ℂ) * ((2 / ((N_r : ℝ) : ℂ)) * f_q₀ +
          ∫ ω, (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace ∂P) := by
    have hsum_cov :
        (∑ q : UpperPair R, (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal) =
          (m_r : ℂ) • ((2 / ((N_r : ℝ) : ℂ)) • 1 +
            (blockDiffCovRem R D).map Complex.ofReal) := by
      dsimp only [m_r, N_r]; push_cast; exact sum_map_ofReal_blockDiffCov_eq hr2 hD
    have hmat (ω : Ω) :
        (∑ q : UpperPair R,
          (K₂ * Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace) =
        (m_r : ℂ) * ((2 / ((N_r : ℝ) : ℂ)) * (K₂ * Gfull ω).trace +
          (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace) := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum_cov, mul_smul_comm,
        Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
        mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hint_q (q : UpperPair R) :
        Integrable (fun ω ↦
          (K₂ * Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          ((hGf_int.aemeasurable.const_mul _).mul_const _)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) *
          (‖K₂‖ * w.im⁻¹ * ‖(blockDiffCov D q.1.1 q.1.2).map Complex.ofReal‖))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (hG_norm ω) (norm_nonneg _))) (norm_nonneg _)))
            (Nat.cast_nonneg _)))
    have hint_KG : Integrable (fun ω ↦ (K₂ * Gfull ω).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          (hGf_int.aemeasurable.const_mul _)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) * (‖K₂‖ * w.im⁻¹))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (hG_norm ω) (norm_nonneg _))) (Nat.cast_nonneg _)))
    have hint_rem :
        Integrable (fun ω ↦
          (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          ((hGf_int.aemeasurable.const_mul _).mul_const _)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) *
          (‖K₂‖ * w.im⁻¹ * ‖(blockDiffCovRem R D).map Complex.ofReal‖))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (hG_norm ω) (norm_nonneg _))) (norm_nonneg _)))
            (Nat.cast_nonneg _)))
    rw [← integral_finsetSum Finset.univ fun q _ ↦ hint_q q]
    simp_rw [hmat]
    rw [integral_const_mul, integral_add (hint_KG.const_mul _) hint_rem, integral_const_mul]
  have hrem2_bdd :
      ‖∫ ω, (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace ∂P‖ ≤
        8 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ)) := by
    have hint_rem :
        Integrable (fun ω ↦
          (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace) P :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
          ((hGf_int.aemeasurable.const_mul _).mul_const _)).aestronglyMeasurable
        ((Fintype.card (Fin R × Fin D) : ℝ) *
          (‖K₂‖ * w.im⁻¹ * ‖(blockDiffCovRem R D).map Complex.ofReal‖))
        (.of_forall fun ω ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (hG_norm ω) (norm_nonneg _))) (norm_nonneg _)))
            (Nat.cast_nonneg _)))
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint_rem.norm (integrable_const _) (.of_forall fun ω ↦ ?_)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
    have h1 := norm_trace_blockDiffCov_mul_mul_blockDiffCovRem_le
      hr2 hD q₀.1.1 q₀.1.2 (Gfull ω)
    dsimp only
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hG_norm ω) (by positivity)) (by positivity))
  let A2_q (q : UpperPair R) : ℂ :=
    ∫ ω, (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
      ((K₂ * Geq q ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) /
    (1 + vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
      (Geq q ω *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) ∂P
  let B2_q (q : UpperPair R) : ℂ :=
    (∫ ω, (K₂ * Geq q ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) /
      (1 + (2 : ℂ) * f_bar)
  let C2_q (q : UpperPair R) : ℂ :=
    (∫ ω, (K₂ * Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) /
      (1 + (2 : ℂ) * f_bar)
  have hsum_A2 : ∑ q : UpperPair R, A2_q q = ∑ q ∈ Overlap, A2_q q := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : UpperPair R ↦
        ¬((q₀.1.1 ≠ q.1.1 ∧ q₀.1.1 ≠ q.1.2) ∧ (q₀.1.2 ≠ q.1.1 ∧ q₀.1.2 ≠ q.1.2)))]
    have hzero :
        ∑ q ∈ Finset.univ.filter (fun q : UpperPair R ↦
          ¬¬((q₀.1.1 ≠ q.1.1 ∧ q₀.1.1 ≠ q.1.2) ∧ (q₀.1.2 ≠ q.1.1 ∧ q₀.1.2 ≠ q.1.2))),
          A2_q q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        have hq' : q ∈ Disj := by
          simp only [Disj, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq ⊢
          exact hq
        simp [A2_q, hdisj_num q hq']
    rw [hzero, add_zero]
  have hsum_C2 : ∑ q : UpperPair R, C2_q q = ∑ q ∈ Overlap, C2_q q := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : UpperPair R ↦
        ¬((q₀.1.1 ≠ q.1.1 ∧ q₀.1.1 ≠ q.1.2) ∧ (q₀.1.2 ≠ q.1.1 ∧ q₀.1.2 ≠ q.1.2)))]
    have hzero :
        ∑ q ∈ Finset.univ.filter (fun q : UpperPair R ↦
          ¬¬((q₀.1.1 ≠ q.1.1 ∧ q₀.1.1 ≠ q.1.2) ∧ (q₀.1.2 ≠ q.1.1 ∧ q₀.1.2 ≠ q.1.2))),
          C2_q q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        have hq' : q ∈ Disj := by
          simp only [Disj, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq ⊢
          exact hq
        simp [C2_q, hdisj_tr q hq']
    rw [hzero, add_zero]
  have hstep1' :
      ‖(p : ℂ) * ∑ q ∈ Overlap, (A2_q q - B2_q q)‖ ≤
        (c + 1) * (4 / 3) *
          ((32 * C₁ / w.im) * (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2))) +
        ((c + 1) * (128 * C₁ / (3 * w.im))) * Δ_r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
    have hnonneg : 0 ≤ Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r := by positivity
    have hsum_le :
        ‖∑ q ∈ Overlap, (A2_q q - B2_q q)‖ ≤
          (Overlap.card : ℝ) * (((4 * (D : ℝ)⁻¹) * (2 * C₁) / w.im) * (4 / 3) *
            (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦
        (hpair_approx q).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK2_norm (by positivity)) hw_pos.le) (by norm_num))
          hnonneg)).trans_eq
        (by simp only [Finset.sum_const, nsmul_eq_mul]))
    calc
      p * ‖∑ q ∈ Overlap, (A2_q q - B2_q q)‖
          ≤ p * ((4 * (R : ℝ)) * (((4 * (D : ℝ)⁻¹) * (2 * C₁) / w.im) * (4 / 3) *
              (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r))) :=
            mul_le_mul_of_nonneg_left
              (hsum_le.trans (mul_le_mul_of_nonneg_right hoverlap_card (by positivity))) hp0
      _ = ((R : ℝ) * p / (D : ℝ)) * (4 / 3) * (32 * C₁ / w.im) *
            (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r) := by ring
      _ ≤ (c + 1) * (4 / 3) * (32 * C₁ / w.im) *
            (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r) := by gcongr
      _ = (c + 1) * (4 / 3) *
            ((32 * C₁ / w.im) * (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2))) +
          ((c + 1) * (128 * C₁ / (3 * w.im))) * Δ_r := by ring
  have hstep2' :
      ‖(p : ℂ) * ∑ q ∈ Overlap, (B2_q q - C2_q q)‖ ≤
        (c + 1) * (4 / 3) * (128 * C₁ / ((D : ℝ) * w.im ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
    have hterm (q : UpperPair R) :
        ‖B2_q q - C2_q q‖ ≤ (4 / 3) * (32 * C₁ / ((D : ℝ) ^ 2 * w.im ^ 2)) := by
      have heq :
          B2_q q - C2_q q =
            ((∫ ω, (K₂ * Geq q ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) -
              ∫ ω, (K₂ * Gfull ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) /
              (1 + (2 : ℂ) * f_bar) := by
        dsimp only [B2_q, C2_q]; rw [sub_div]
      rw [heq, norm_div, div_eq_mul_inv, mul_comm]
      have h1 := hq_pert2 q
      gcongr
    have hsum_le :
        ‖∑ q ∈ Overlap, (B2_q q - C2_q q)‖ ≤
          (Overlap.card : ℝ) * ((4 / 3) * (32 * C₁ / ((D : ℝ) ^ 2 * w.im ^ 2))) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ hterm q).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    calc
      p * ‖∑ q ∈ Overlap, (B2_q q - C2_q q)‖
          ≤ p * ((4 * (R : ℝ)) * ((4 / 3) * (32 * C₁ / ((D : ℝ) ^ 2 * w.im ^ 2)))) :=
            mul_le_mul_of_nonneg_left
              (hsum_le.trans (mul_le_mul_of_nonneg_right hoverlap_card (by positivity))) hp0
      _ = ((R : ℝ) * p / (D : ℝ)) * (4 / 3) * (128 * C₁ / ((D : ℝ) * w.im ^ 2)) := by ring
      _ ≤ (c + 1) * (4 / 3) * (128 * C₁ / ((D : ℝ) * w.im ^ 2)) := by gcongr
  have hstep3' :
      ‖(p : ℂ) * ∑ q : UpperPair R, C2_q q -
        (c : ℂ) * f_q₀ / (1 + (2 : ℂ) * f_bar)‖ ≤
        |((R - 1 : ℝ) * p / (D : ℝ)) - c| * (2 * w.im⁻¹ * (4 / 3)) +
        (c + 1) * (4 / 3) * (4 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)) := by
    have hsumC :
        ∑ q : UpperPair R, C2_q q =
          (m_r : ℂ) * ((2 / ((N_r : ℝ) : ℂ)) * f_q₀ +
            ∫ ω, (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace ∂P) /
            (1 + (2 : ℂ) * f_bar) := by
      dsimp only [C2_q]; rw [← Finset.sum_div, havg_tr2]
    rw [hsumC]
    have hcoef_eq :
        (p : ℂ) * ((m_r : ℂ) * ((2 / ((N_r : ℝ) : ℂ)) * f_q₀)) =
          ((((R : ℝ) - 1) * p / (D : ℝ) : ℝ) : ℂ) * f_q₀ := by
      have h1 : p * (m_r : ℝ) * (2 / (N_r : ℝ)) = ((R : ℝ) - 1) * p / (D : ℝ) := by
        have h2 : p * (m_r : ℝ) * (N_r : ℝ)⁻¹ = ((R : ℝ) - 1) * p / (D : ℝ) / 2 := by
          rw [← div_eq_mul_inv]; exact hpm_eq
        rw [div_eq_mul_inv]; linarith
      calc
        (p : ℂ) * ((m_r : ℂ) * ((2 / ((N_r : ℝ) : ℂ)) * f_q₀))
            = (((p * (m_r : ℝ) * (2 / (N_r : ℝ)) : ℝ) : ℂ)) * f_q₀ := by
              simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
                Complex.ofReal_natCast]; ring
        _ = ((((R : ℝ) - 1) * p / (D : ℝ) : ℝ) : ℂ) * f_q₀ := by rw [h1]
    have hsplit :
        (p : ℂ) * ((m_r : ℂ) * ((2 / ((N_r : ℝ) : ℂ)) * f_q₀ +
          ∫ ω, (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace ∂P)) /
          (1 + (2 : ℂ) * f_bar) - (c : ℂ) * f_q₀ / (1 + (2 : ℂ) * f_bar) =
        (((((R : ℝ) - 1) * p / (D : ℝ) : ℝ) : ℂ) - (c : ℂ)) * f_q₀ / (1 + (2 : ℂ) * f_bar) +
        ((p : ℂ) * (m_r : ℂ) *
          (∫ ω, (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace ∂P) /
          (1 + (2 : ℂ) * f_bar)) := by
      rw [mul_add, mul_add, add_div, hcoef_eq]; ring
    rw [← mul_div_assoc]
    refine (congrArg norm hsplit).trans_le ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_div, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        div_eq_mul_inv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hfrq_bdd (abs_nonneg _)) hdbar_inv
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).trans_eq (by ring)
    · rw [norm_div, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hp0, Complex.norm_natCast, div_eq_mul_inv]
      have hpm_mul :
          p * (m_r : ℝ) * (8 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ))) =
          (p * (m_r : ℝ) / (N_r : ℝ)) * (8 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)) := by
        dsimp only [N_r]; push_cast
        field_simp [hR_pos'.ne', hR1_pos'.ne', hD_pos'.ne']
      calc
        p * (m_r : ℝ) *
            ‖∫ ω, (K₂ * Gfull ω * (blockDiffCovRem R D).map Complex.ofReal).trace ∂P‖ *
            ‖1 + (2 : ℂ) * f_bar‖⁻¹
            ≤ p * (m_r : ℝ) *
                (8 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ))) *
                (4 / 3) := by gcongr
        _ = (p * (m_r : ℝ) / (N_r : ℝ)) * (4 / 3) *
              (8 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)) := by rw [hpm_mul]; ring
        _ ≤ ((c + 1) / 2) * (4 / 3) * (8 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)) := by gcongr
        _ = (c + 1) * (4 / 3) * (4 * Real.sqrt R * w.im⁻¹ / ((R : ℝ) - 1)) := by ring
  have htotal2 :
      w * f_q₀ + 2 - (c : ℂ) * f_q₀ / (1 + (2 : ℂ) * f_bar) =
        ((p : ℂ) * ∑ q ∈ Overlap, (A2_q q - B2_q q)) +
        ((p : ℂ) * ∑ q ∈ Overlap, (B2_q q - C2_q q)) +
        ((p : ℂ) * ∑ q : UpperPair R, C2_q q -
          (c : ℂ) * f_q₀ / (1 + (2 : ℂ) * f_bar)) := by
    rw [hm2]
    change (p : ℂ) * ∑ q : UpperPair R, A2_q q - _ = _
    rw [hsum_A2, hsum_C2]
    simp only [Finset.sum_sub_distrib, mul_sub]; abel
  rw [htotal2]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  exact (add_le_add (add_le_add hstep1' hstep2') hstep3').trans_eq (by ring)

end BlockLaplacianContraction

end Papers.arxiv_2103_03204
