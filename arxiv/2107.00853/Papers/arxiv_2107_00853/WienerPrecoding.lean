module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_00853.LinearPrecoding

/-!
# Transmit Wiener Filter Optimality and WRZF Precoding

Formalization of receiver-scaled Transmit Wiener Filter MSE optimality for RZF
(`\eqref{prob_constr_opt}`) and Wiener Filter Zero-Forcing (WRZF, `\eqref{WRZF}`), following
Sections 2.2.3–2.2.4 (lines 589–613) of Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov, Troshin,
Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Transmit Wiener Filter optimality for RZF (`\eqref{prob_constr_opt}`)**:
  `Papers.arxiv_2107_00853.mseObjective_receiverScaled_eq`,
  `Papers.arxiv_2107_00853.truncRightSing_ne_zero`,
  `Papers.arxiv_2107_00853.rzfPrecoder_wiener_optimal`,
  `Papers.arxiv_2107_00853.rzfPrecoder_reduced_wiener_optimal`,
  `Papers.arxiv_2107_00853.rzfPrecoder_reduced_channel_wiener_optimal`.
- **Wiener Filter Zero-Forcing (§2.2.4)**: `Papers.arxiv_2107_00853.wrzfRegParam` (`_def`,
  `_apply`), `Papers.arxiv_2107_00853.wrzfMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.wrzfPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.wrzfPerAntennaPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.hasTotalPower_wrzfPrecoder`,
  `Papers.arxiv_2107_00853.hasPerAntennaPower_wrzfPerAntennaPrecoder`,
  `Papers.arxiv_2107_00853.wrzfPrecoder_wiener_optimal`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex` (`arXiv:2107.00853v6`):
- Section 2.2.3 (Remark 4 and `\eqref{prob_constr_opt}`, lines 589–596, where `v6` changed
  `\eqref{prob_constr_opt}` from `W_{RZF}(F)` to `W_{RZF}(V)`): `mseObjective_receiverScaled_eq`,
  `rzfPrecoder_wiener_optimal` (reduced channel `F = Ũ * H`),
  `rzfPrecoder_reduced_wiener_optimal` (general receiver filter `G * H = Ṽ`), and
  `rzfPrecoder_reduced_channel_wiener_optimal` (direct `v6` reduced-channel `Ṽ` formulation with
  `G = I`).
- Section 2.2.4 (`\eqref{WRZF}`, lines 599–613): `wrzfRegParam`, `wrzfMatrix`, `wrzfPrecoder`,
  `wrzfPerAntennaPrecoder`, and `wrzfPrecoder_wiener_optimal` under Conjugate Detection
  (Theorem 2.2) and effective noise covariance `σ² S̃⁻²` (Corollary 2.3).

## Formalization notes

In `v6`, Remark 4 `\eqref{prob_constr_opt}` (lines 589–596) was updated from `W_{RZF}(F)` to
`W_{RZF}(V)` under the assumption `G H = V` (Remark 4 line 594 still writes `G = U`, whereas
`U H = S V`). In both `\eqref{prob_constr_opt}` (lines 591–593) and the unnumbered WRZF optimization
problem (lines 607–613), the Transmit Wiener Filter formulation omits the explicit scalar receiver
equalization factor `μ⁻¹` inside `𝔼[‖μ⁻¹ G (H W x + n) - x‖^2]` (and omits `σ²` in the stated
noise covariance `R_n = S⁻²` on line 601 and `𝔼[n nᴴ] = S⁻²` on line 612, whereas `σ²` appears
in `\eqref{WRZF}` on line 604 and Corollary 2.3). See `Papers/arxiv_2107_00853/README.md`
`## Formalization Notes` and `NormalizationErrata.lean` for the formal counterexample
`errata_prob_constr_opt_literal`.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Transmit Wiener Filter optimality and WRZF -/

section WienerPrecoding

/-- Receiver-scaled MSE objective `mseObjective ((μ⁻¹ : ℂ) • G) H W σ` decomposed into
signal error `‖(G H) (μ⁻¹ W) - I‖^2` and scaled receiver noise variance `σ² μ⁻² ‖G‖^2`. -/
theorem mseObjective_receiverScaled_eq {ιR ιL : Type*} [Fintype ιR] [Fintype ιL]
    [DecidableEq ιL] {T : ℕ} (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ)
    (W : Matrix (Fin T) ιL ℂ) (μ σ : ℝ) :
    mseObjective ((μ⁻¹ : ℂ) • G) H W σ =
      ‖(G * H) * ((μ⁻¹ : ℂ) • W) - (1 : Matrix ιL ιL ℂ)‖ ^ 2 +
        σ ^ 2 * (μ ^ 2)⁻¹ * ‖G‖ ^ 2 := by
  rw [mseObjective_eq_frobenius]
  have hProd : ((μ⁻¹ : ℂ) • G) * H * W = (G * H) * ((μ⁻¹ : ℂ) • W) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hNorm : ‖(μ⁻¹ : ℂ) • G‖ ^ 2 = (μ ^ 2)⁻¹ * ‖G‖ ^ 2 := by
    rw [norm_smul, mul_pow, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow]
  rw [hProd, hNorm, mul_assoc]

private lemma rzfMatrix_ne_zero {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    {F : Matrix ιL (Fin T) ℂ} (hF : F ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    rzfMatrix F lam ≠ 0 := by
  intro hzero
  set A : Matrix ιL ιL ℂ := F * Fᴴ + (lam : ℂ) • (1 : Matrix ιL ιL ℂ)
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_mul_conjTranspose_add_smul F hlam)
  have hFH : Fᴴ = 0 := by
    calc Fᴴ = Fᴴ * (A⁻¹ * A) := by rw [Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
      _ = (Fᴴ * A⁻¹) * A := by rw [Matrix.mul_assoc]
      _ = (0 : Matrix (Fin T) ιL ℂ) * A := by rw [← rzfMatrix_def, hzero]
      _ = 0 := Matrix.zero_mul A
  exact hF (by rw [← Matrix.conjTranspose_conjTranspose F, hFH, Matrix.conjTranspose_zero])

private lemma wiener_filter_optimal {ιR ιL : Type*} [Fintype ιR] [Fintype ιL]
    [DecidableEq ιL] {T : ℕ} (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ)
    (hG : G ≠ 0) (hGH : G * H ≠ 0) {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    let lam : ℝ := σ ^ 2 * ‖G‖ ^ 2 / P
    let WOpt : Matrix (Fin T) ιL ℂ := rzfPrecoder (G * H) lam P
    let μOpt : ℝ := totalPowerScale (rzfMatrix (G * H) lam) P
    HasTotalPower WOpt P ∧ 0 < μOpt ∧
      ∀ (W : Matrix (Fin T) ιL ℂ) (μ : ℝ), HasTotalPower W P → 0 < μ →
        mseObjective ((μOpt⁻¹ : ℂ) • G) H WOpt σ ≤
          mseObjective ((μ⁻¹ : ℂ) • G) H W σ := by
  intro lam WOpt μOpt
  have hG_norm : 0 < ‖G‖ := norm_pos_iff.mpr hG
  have hlam : 0 < lam := by positivity
  set W₀ : Matrix (Fin T) ιL ℂ := rzfMatrix (G * H) lam
  have hW₀_ne : W₀ ≠ 0 := rzfMatrix_ne_zero hGH hlam
  have hW₀_norm : 0 < ‖W₀‖ := norm_pos_iff.mpr hW₀_ne
  have hμOpt_eq : μOpt = Real.sqrt P / ‖W₀‖ := totalPowerScale_eq_div_frobenius W₀ P
  have hμOpt_pos : 0 < μOpt := by rw [hμOpt_eq]; positivity
  refine ⟨hasTotalPower_rzfPrecoder (G * H) lam hP.le, hμOpt_pos, ?_⟩
  intro W μ hW hμ
  have hOpt_scale : (μOpt⁻¹ : ℂ) • WOpt = W₀ := by
    change (μOpt⁻¹ : ℂ) • ((μOpt : ℂ) • W₀) = W₀
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμOpt_pos.ne'), one_smul]
  have hOpt_sq : σ ^ 2 * (μOpt ^ 2)⁻¹ * ‖G‖ ^ 2 = lam * ‖W₀‖ ^ 2 := by
    rw [hμOpt_eq, div_pow, Real.sq_sqrt hP.le, inv_div]
    dsimp [lam]
    ring
  have hLHS : mseObjective ((μOpt⁻¹ : ℂ) • G) H WOpt σ = rzfObjective (G * H) W₀ lam := by
    rw [mseObjective_receiverScaled_eq, hOpt_scale, hOpt_sq, rzfObjective_def]
  have hW_tilde_sq : ‖(μ⁻¹ : ℂ) • W‖ ^ 2 ≤ (μ ^ 2)⁻¹ * P := by
    rw [norm_smul, mul_pow, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow]
    exact mul_le_mul_of_nonneg_left ((hasTotalPower_iff_frobenius_sq_le W P).mp hW)
      (inv_nonneg.mpr (sq_nonneg μ))
  have hLam_le : lam * ‖(μ⁻¹ : ℂ) • W‖ ^ 2 ≤ σ ^ 2 * (μ ^ 2)⁻¹ * ‖G‖ ^ 2 := by
    have hdiv : ‖(μ⁻¹ : ℂ) • W‖ ^ 2 / P ≤ (μ ^ 2)⁻¹ :=
      (div_le_iff₀ hP).mpr hW_tilde_sq
    calc lam * ‖(μ⁻¹ : ℂ) • W‖ ^ 2
        = σ ^ 2 * (‖(μ⁻¹ : ℂ) • W‖ ^ 2 / P) * ‖G‖ ^ 2 := by
          dsimp [lam]
          ring
      _ ≤ σ ^ 2 * (μ ^ 2)⁻¹ * ‖G‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv (sq_nonneg σ)) (sq_nonneg ‖G‖)
  have hRHS : rzfObjective (G * H) ((μ⁻¹ : ℂ) • W) lam ≤
      mseObjective ((μ⁻¹ : ℂ) • G) H W σ := by
    rw [rzfObjective_def, mseObjective_receiverScaled_eq]
    exact add_le_add_right hLam_le _
  exact hLHS.trans_le ((rzfObjective_rzfMatrix_le (G * H) ((μ⁻¹ : ℂ) • W) hlam).trans hRHS)

private lemma frobenius_sq_truncLeftUnitary {K : ℕ} {R L : Fin K → ℕ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ} (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ) :
    ‖truncLeftUnitary U hLR‖ ^ 2 = (totalAntennas L : ℝ) := by
  apply Complex.ofReal_injective
  have h1 : ((‖truncLeftUnitary U hLR‖ ^ 2 : ℝ) : ℂ) =
      ((truncLeftUnitary U hLR)ᴴ * truncLeftUnitary U hLR).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h1, Matrix.trace_mul_comm, truncLeftUnitary_mul_conjTranspose hLR hU, Matrix.trace_one,
    card_sigma_fin]
  rfl

/-- The truncated right singular matrix `Ṽ` is nonzero whenever at least one active stream exists
(`Nonempty (Σ k, Fin (L k))`). -/
theorem truncRightSing_ne_zero {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ} {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k) (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hL : Nonempty (Σ k, Fin (L k))) :
    truncRightSing V hLR ≠ 0 := by
  obtain ⟨kl⟩ := hL
  intro hzero
  have hnorm := truncRightSing_row_normSq_eq_one hLR hSVD kl
  simp only [truncRightSing_apply] at hnorm
  have hzero_sum :
      ∑ t : Fin T, Complex.normSq (V kl.1 (Fin.castLE (hLR kl.1) kl.2) t) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht : truncRightSing V hLR kl t = 0 := by rw [hzero, Matrix.zero_apply]
    rw [truncRightSing_apply] at ht
    simp [ht]
  rw [hzero_sum] at hnorm
  exact one_ne_zero hnorm.symm

private lemma truncSingMatrix_mul_truncRightSing_ne_zero {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ} {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k) (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hL : Nonempty (Σ k, Fin (L k))) (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) :
    truncSingMatrix s hLR * truncRightSing V hLR ≠ 0 := by
  intro hzero
  apply truncRightSing_ne_zero hLR hSVD hL
  ext kl t
  have hrow : (truncSingMatrix s hLR * truncRightSing V hLR) kl t = 0 := by
    rw [hzero, Matrix.zero_apply]
  have hmul : (truncSingMatrix s hLR * truncRightSing V hLR) kl t =
      (truncSingVals s hLR kl.1 kl.2 : ℂ) * truncRightSing V hLR kl t := by
    rw [truncSingMatrix_def, Matrix.mul_apply, Finset.sum_eq_single kl]
    · simp
    · intro kl' _ hne
      rw [Matrix.diagonal_apply_ne _ hne.symm, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ kl) hmem
  rw [hmul] at hrow
  exact (mul_eq_zero.mp hrow).resolve_left (Complex.ofReal_ne_zero.mpr (hs kl.1 kl.2))

/-- Transmit Wiener Filter optimality of RZF (`\eqref{prob_constr_opt}`): under reduced channel
`F = Ũ * H = S̃ * Ṽ`, `rzfPrecoder F (L σ² / P) P` with scalar receiver scaling `μOpt⁻¹`
minimizes the receiver-scaled MSE objective over all `(W, μ)` satisfying `HasTotalPower W P`
and `0 < μ`. -/
theorem rzfPrecoder_wiener_optimal {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hL : Nonempty (Σ k, Fin (L k)))
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0)
    {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    let F : Matrix (Σ k, Fin (L k)) (Fin T) ℂ := truncSingMatrix s hLR * truncRightSing V hLR
    let lam : ℝ := (totalAntennas L : ℝ) * σ ^ 2 / P
    let WOpt : Matrix (Fin T) (Σ k, Fin (L k)) ℂ := rzfPrecoder F lam P
    let μOpt : ℝ := totalPowerScale (rzfMatrix F lam) P
    HasTotalPower WOpt P ∧ 0 < μOpt ∧
      ∀ (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (μ : ℝ), HasTotalPower W P → 0 < μ →
        mseObjective ((μOpt⁻¹ : ℂ) • truncLeftUnitary U hLR) (rowStackChannel H) WOpt σ ≤
          mseObjective ((μ⁻¹ : ℂ) • truncLeftUnitary U hLR) (rowStackChannel H) W σ := by
  have hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ :=
    fun k ↦ (isUserReducedSVD_iff _ _ _ _).mp (hSVD k) |>.1
  have hNormSq : ‖truncLeftUnitary U hLR‖ ^ 2 = (totalAntennas L : ℝ) :=
    frobenius_sq_truncLeftUnitary hLR hU
  have hCardPos : 0 < totalAntennas L := by
    rw [← card_sigma_fin L]
    exact Fintype.card_pos_iff.mpr hL
  have hG_ne : truncLeftUnitary U hLR ≠ 0 := by
    intro h0
    rw [h0, norm_zero, sq, mul_zero] at hNormSq
    exact (Nat.cast_pos.mpr hCardPos).ne' hNormSq.symm
  have hGH : truncLeftUnitary U hLR * rowStackChannel H =
      truncSingMatrix s hLR * truncRightSing V hLR :=
    truncLeftUnitary_mul_channel hLR hSVD
  have hGH_ne : truncLeftUnitary U hLR * rowStackChannel H ≠ 0 := by
    rw [hGH]
    exact truncSingMatrix_mul_truncRightSing_ne_zero hLR hSVD hL hs
  have hOpt := wiener_filter_optimal (truncLeftUnitary U hLR) (rowStackChannel H)
    hG_ne hGH_ne hσ hP
  have hLam : σ ^ 2 * ‖truncLeftUnitary U hLR‖ ^ 2 / P =
      (totalAntennas L : ℝ) * σ ^ 2 / P := by
    rw [hNormSq, mul_comm (σ ^ 2)]
  simpa only [hGH, hLam] using hOpt

/-- Transmit Wiener Filter optimality of RZF for `W_RZF(Ṽ)` (`v6` `\eqref{prob_constr_opt}`):
given any receiver filter `G` satisfying `G * H = Ṽ` and `‖G‖ ^ 2 = totalAntennas L`,
`rzfPrecoder Ṽ (L σ² / P) P` with scalar receiver scaling `μOpt⁻¹` minimizes the receiver-scaled
MSE objective over all `(W, μ)` satisfying `HasTotalPower W P` and `0 < μ`. -/
theorem rzfPrecoder_reduced_wiener_optimal {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hL : Nonempty (Σ k, Fin (L k)))
    (G : Matrix (Σ k, Fin (L k)) (Σ k, Fin (R k)) ℂ)
    (hGH : G * rowStackChannel H = truncRightSing V hLR)
    (hG_norm : ‖G‖ ^ 2 = (totalAntennas L : ℝ))
    {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    let V₀ : Matrix (Σ k, Fin (L k)) (Fin T) ℂ := truncRightSing V hLR
    let lam : ℝ := (totalAntennas L : ℝ) * σ ^ 2 / P
    let WOpt : Matrix (Fin T) (Σ k, Fin (L k)) ℂ := rzfPrecoder V₀ lam P
    let μOpt : ℝ := totalPowerScale (rzfMatrix V₀ lam) P
    HasTotalPower WOpt P ∧ 0 < μOpt ∧
      ∀ (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (μ : ℝ), HasTotalPower W P → 0 < μ →
        mseObjective ((μOpt⁻¹ : ℂ) • G) (rowStackChannel H) WOpt σ ≤
          mseObjective ((μ⁻¹ : ℂ) • G) (rowStackChannel H) W σ := by
  have hCardPos : 0 < totalAntennas L := by
    rw [← card_sigma_fin L]
    exact Fintype.card_pos_iff.mpr hL
  have hG_ne : G ≠ 0 := by
    intro h0
    rw [h0, norm_zero, sq, mul_zero] at hG_norm
    exact (Nat.cast_pos.mpr hCardPos).ne' hG_norm.symm
  have hGH_ne : G * rowStackChannel H ≠ 0 := by
    rw [hGH]
    exact truncRightSing_ne_zero hLR hSVD hL
  have hOpt := wiener_filter_optimal G (rowStackChannel H) hG_ne hGH_ne hσ hP
  have hLam : σ ^ 2 * ‖G‖ ^ 2 / P = (totalAntennas L : ℝ) * σ ^ 2 / P := by
    rw [hG_norm, mul_comm (σ ^ 2)]
  simpa only [hGH, hLam] using hOpt

/-- Direct `v6` `\eqref{prob_constr_opt}` Transmit Wiener Filter optimality of `W_RZF(Ṽ)` on the
reduced channel `Ṽ = truncRightSing V hLR` with identity receiver filter `G = 1`:
`rzfPrecoder Ṽ (L σ² / P) P` with scalar receiver scaling `μOpt⁻¹` minimizes the receiver-scaled
MSE objective `mseObjective ((μ⁻¹ : ℂ) • 1) Ṽ W σ` over all `(W, μ)` satisfying
`HasTotalPower W P` and `0 < μ`. -/
theorem rzfPrecoder_reduced_channel_wiener_optimal {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hL : Nonempty (Σ k, Fin (L k)))
    {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    let V₀ : Matrix (Σ k, Fin (L k)) (Fin T) ℂ := truncRightSing V hLR
    let lam : ℝ := (totalAntennas L : ℝ) * σ ^ 2 / P
    let WOpt : Matrix (Fin T) (Σ k, Fin (L k)) ℂ := rzfPrecoder V₀ lam P
    let μOpt : ℝ := totalPowerScale (rzfMatrix V₀ lam) P
    HasTotalPower WOpt P ∧ 0 < μOpt ∧
      ∀ (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (μ : ℝ), HasTotalPower W P → 0 < μ →
        mseObjective ((μOpt⁻¹ : ℂ) • (1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ))
            V₀ WOpt σ ≤
          mseObjective ((μ⁻¹ : ℂ) • (1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ))
            V₀ W σ := by
  have hOne_norm :
      ‖(1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ)‖ ^ 2 = (totalAntennas L : ℝ) := by
    apply Complex.ofReal_injective
    have h1 :
        ((‖(1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ)‖ ^ 2 : ℝ) : ℂ) =
          ((1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ)ᴴ *
            (1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ)).trace := by
      rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [h1, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, card_sigma_fin]
    rfl
  have hCardPos : 0 < totalAntennas L := by
    rw [← card_sigma_fin L]
    exact Fintype.card_pos_iff.mpr hL
  have hOne_ne : (1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, sq, mul_zero] at hOne_norm
    exact (Nat.cast_pos.mpr hCardPos).ne' hOne_norm.symm
  have hV_ne : truncRightSing V hLR ≠ 0 := truncRightSing_ne_zero hLR hSVD hL
  have hOneV_ne : (1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ) * truncRightSing V hLR ≠ 0 := by
    rwa [Matrix.one_mul]
  have hOpt := wiener_filter_optimal (1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ)
    (truncRightSing V hLR) hOne_ne hOneV_ne hσ hP
  have hLam : σ ^ 2 * ‖(1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ)‖ ^ 2 / P =
      (totalAntennas L : ℝ) * σ ^ 2 / P := by
    rw [hOne_norm, mul_comm (σ ^ 2)]
  simpa only [Matrix.one_mul, hLam] using hOpt

/-- Scalar regularization parameter `λ = (σ² / P) tr(S̃⁻²)` for Wiener Filter Zero-Forcing
(`\eqref{WRZF}`). -/
noncomputable def wrzfRegParam {ιL : Type*} [Fintype ιL] (s : ιL → ℝ) (σ P : ℝ) : ℝ :=
  (σ ^ 2 / P) * ∑ l : ιL, (s l ^ 2)⁻¹

/-- Definitional equality for `wrzfRegParam`. -/
theorem wrzfRegParam_def {ιL : Type*} [Fintype ιL] (s : ιL → ℝ) (σ P : ℝ) :
    wrzfRegParam s σ P = (σ ^ 2 / P) * ∑ l : ιL, (s l ^ 2)⁻¹ := rfl

/-- Evaluation of `wrzfRegParam`. -/
@[simp, grind =]
theorem wrzfRegParam_apply {ιL : Type*} [Fintype ιL] (s : ιL → ℝ) (σ P : ℝ) :
    wrzfRegParam s σ P = (σ ^ 2 / P) * ∑ l : ιL, (s l ^ 2)⁻¹ := rfl

/-- Unnormalized Wiener Filter Zero-Forcing (WRZF) precoding matrix
`W_WRZF^0(V, S) = rzfMatrix V ((σ² / P) tr(S⁻²))`. -/
noncomputable def wrzfMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) : Matrix (Fin T) ιL ℂ :=
  rzfMatrix V (wrzfRegParam s σ P)

/-- Definitional equality for `wrzfMatrix`. -/
theorem wrzfMatrix_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) :
    wrzfMatrix V s σ P = rzfMatrix V (wrzfRegParam s σ P) := rfl

/-- Entrywise evaluation of `wrzfMatrix`. -/
@[simp, grind =]
theorem wrzfMatrix_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) (t : Fin T) (l : ιL) :
    wrzfMatrix V s σ P t l = rzfMatrix V (wrzfRegParam s σ P) t l := rfl

/-- Total-power normalized WRZF precoding matrix (`\eqref{WRZF}`). -/
noncomputable def wrzfPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) : Matrix (Fin T) ιL ℂ :=
  totalPowerNormalize (wrzfMatrix V s σ P) P

/-- Definitional equality for `wrzfPrecoder`. -/
theorem wrzfPrecoder_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) :
    wrzfPrecoder V s σ P = totalPowerNormalize (wrzfMatrix V s σ P) P := rfl

/-- Entrywise evaluation of `wrzfPrecoder`. -/
@[simp, grind =]
theorem wrzfPrecoder_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) (t : Fin T) (l : ιL) :
    wrzfPrecoder V s σ P t l =
      (totalPowerScale (wrzfMatrix V s σ P) P : ℂ) * wrzfMatrix V s σ P t l := rfl

/-- Per-antenna normalized WRZF precoding matrix. -/
noncomputable def wrzfPerAntennaPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) : Matrix (Fin T) ιL ℂ :=
  perAntennaNormalize (wrzfMatrix V s σ P) P

/-- Definitional equality for `wrzfPerAntennaPrecoder`. -/
theorem wrzfPerAntennaPrecoder_def {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) :
    wrzfPerAntennaPrecoder V s σ P = perAntennaNormalize (wrzfMatrix V s σ P) P := rfl

/-- Entrywise evaluation of `wrzfPerAntennaPrecoder`. -/
@[simp, grind =]
theorem wrzfPerAntennaPrecoder_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    [NeZero T] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ P : ℝ) (t : Fin T) (l : ιL) :
    wrzfPerAntennaPrecoder V s σ P t l =
      (perAntennaScale (wrzfMatrix V s σ P) P : ℂ) * wrzfMatrix V s σ P t l := rfl

/-- Total-power normalized WRZF satisfies `HasTotalPower` whenever `0 ≤ P`. -/
theorem hasTotalPower_wrzfPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (wrzfPrecoder V s σ P) P :=
  hasTotalPower_totalPowerNormalize (wrzfMatrix V s σ P) hP

/-- Per-antenna normalized WRZF satisfies `HasPerAntennaPower` whenever `0 ≤ P`. -/
theorem hasPerAntennaPower_wrzfPerAntennaPrecoder {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} [NeZero T] (V : Matrix ιL (Fin T) ℂ) (s : ιL → ℝ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (wrzfPerAntennaPrecoder V s σ P) P :=
  hasPerAntennaPower_perAntennaNormalize (wrzfMatrix V s σ P) hP

private lemma frobenius_sq_conjDetector {K : ℕ} {R L : Fin K → ℕ}
    {s : ∀ k, Fin (R k) → ℝ} {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) :
    ‖conjDetector s U hLR‖ ^ 2 =
      ∑ kl : Σ k, Fin (L k), (truncSingVals s hLR kl.1 kl.2 ^ 2)⁻¹ := by
  have hPush := conjDetector_cov_pushforward hLR hU hs 1
  simp only [one_pow, Complex.ofReal_one, one_smul, Matrix.mul_one] at hPush
  apply Complex.ofReal_injective
  have h1 : ((‖conjDetector s U hLR‖ ^ 2 : ℝ) : ℂ) =
      ((conjDetector s U hLR)ᴴ * conjDetector s U hLR).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h1, Matrix.trace_mul_comm, hPush, Matrix.trace]
  simp only [Matrix.diag_apply, effectiveNoiseCov_apply s hLR hs 1, truncSingVals_apply]
  push_cast
  simp

/-- Transmit Wiener Filter optimality of WRZF under Conjugate Detection: using `G^C * H = Ṽ`
(Theorem 2.2) and effective noise covariance `σ² S̃⁻²` (Corollary 2.3), `wrzfPrecoder` with
scalar receiver scaling `μOpt⁻¹` minimizes the receiver-scaled MSE objective over all `(W, μ)`
satisfying `HasTotalPower W P` and `0 < μ`. -/
theorem wrzfPrecoder_wiener_optimal {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hL : Nonempty (Σ k, Fin (L k)))
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0)
    {σ P : ℝ} (hσ : 0 < σ) (hP : 0 < P) :
    let sTrunc : (Σ k, Fin (L k)) → ℝ := fun kl ↦ truncSingVals s hLR kl.1 kl.2
    let WOpt : Matrix (Fin T) (Σ k, Fin (L k)) ℂ :=
      wrzfPrecoder (truncRightSing V hLR) sTrunc σ P
    let μOpt : ℝ :=
      totalPowerScale (wrzfMatrix (truncRightSing V hLR) sTrunc σ P) P
    HasTotalPower WOpt P ∧ 0 < μOpt ∧
      ∀ (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ) (μ : ℝ), HasTotalPower W P → 0 < μ →
        mseObjective ((μOpt⁻¹ : ℂ) • conjDetector s U hLR) (rowStackChannel H) WOpt σ ≤
          mseObjective ((μ⁻¹ : ℂ) • conjDetector s U hLR) (rowStackChannel H) W σ := by
  have hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ :=
    fun k ↦ (isUserReducedSVD_iff _ _ _ _).mp (hSVD k) |>.1
  have hNormSq : ‖conjDetector s U hLR‖ ^ 2 =
      ∑ kl : Σ k, Fin (L k), (truncSingVals s hLR kl.1 kl.2 ^ 2)⁻¹ :=
    frobenius_sq_conjDetector hLR hU hs
  have hGH : conjDetector s U hLR * rowStackChannel H = truncRightSing V hLR :=
    conjDetector_mul_channel hLR hSVD hs
  have hV_ne : truncRightSing V hLR ≠ 0 := truncRightSing_ne_zero hLR hSVD hL
  have hGH_ne : conjDetector s U hLR * rowStackChannel H ≠ 0 := by rwa [hGH]
  have hG_ne : conjDetector s U hLR ≠ 0 := by
    intro hzero
    rw [hzero, Matrix.zero_mul] at hGH_ne
    exact hGH_ne rfl
  have hOpt := wiener_filter_optimal (conjDetector s U hLR) (rowStackChannel H)
    hG_ne hGH_ne hσ hP
  have hLam : σ ^ 2 * ‖conjDetector s U hLR‖ ^ 2 / P =
      wrzfRegParam (fun kl : Σ k, Fin (L k) ↦ truncSingVals s hLR kl.1 kl.2) σ P := by
    rw [hNormSq, wrzfRegParam_def, div_mul_eq_mul_div]
  dsimp only
  dsimp only at hOpt
  rw [wrzfPrecoder_def, wrzfMatrix_def]
  rw [rzfPrecoder_def] at hOpt
  simpa only [hGH, hLam] using hOpt

end WienerPrecoding

end Papers.arxiv_2107_00853
