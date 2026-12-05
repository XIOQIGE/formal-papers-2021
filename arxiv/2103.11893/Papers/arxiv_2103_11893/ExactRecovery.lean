module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Le, Alexei Novikov, "Thresholding
   Greedy Pursuit for Sparse Recovery Problems", arXiv:2103.11893 (v1),
   https://arxiv.org/abs/2103.11893. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11893.ExactRecoveryBounds

/-!
# Exact Support Recovery for Thresholding Greedy Pursuit (TGP)

This module formalizes the deterministic step-by-step exact support recovery analysis from
Section 3.3 of
Hai Le and Alexei Novikov, "Thresholding Greedy Pursuit for Sparse Recovery Problems"
(`arXiv:2103.11893v1`).

## Main Results

* `Papers.arxiv_2103_11893.exists_mem_support_diff_tgpSupp_of_ssubset`: at any step with
  `Ω ⊂ supp(x)`, the largest undetected signal coordinate enters `tgpSupp`.
* `Papers.arxiv_2103_11893.tgpOutput_eq_support_of_subset_and_noiseThresholdFactor`: when
  `tgpOutput ⊆ supp(x)` and `‖e‖₂ ≤ f(M, τ) min_{i ∈ supp(x)} |x_i|`, TGP recovers
  `tgpOutput = supp(x)`.
* `Papers.arxiv_2103_11893.tgpOutput_eq_support_of_subset_and_noise_bound`: when
  `tgpOutput ⊆ supp(x)` and `‖e‖₂ ≤ 0.03 √M min_{i ∈ supp(x)} |x_i|`, TGP recovers
  `tgpOutput = supp(x)`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_11893

open scoped InnerProductSpace NNReal Matrix Matrix.Norms.L2Operator

noncomputable section

/-! ### Step-by-Step Support Detection and Exact Recovery (Theorem 1.3) -/

private lemma orthCompProj_residual_decomp {N K : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} {b e : EuclideanSpace ℂ (Fin N)} (hb : b = WithLp.toLp 2 (A *ᵥ x) + e)
    {Ω : Finset (Fin K)} (hΩ : Ω ⊆ support x) {i₁ : Fin K} (hi₁ : i₁ ∈ support x \ Ω) :
    orthCompProj A Ω b =
      x i₁ • col A i₁ +
        ((∑ i ∈ (support x \ Ω).erase i₁, x i • col A i) -
          (colSpan A Ω).starProjection (∑ i ∈ support x \ Ω, x i • col A i) +
          orthCompProj A Ω e) := by
  have hAx : WithLp.toLp 2 (A *ᵥ x) =
      (∑ i ∈ Ω, x i • col A i) + ∑ i ∈ support x \ Ω, x i • col A i := by
    have hall : WithLp.toLp 2 (A *ᵥ x) = ∑ i ∈ support x, x i • col A i := by
      have huniv : WithLp.toLp 2 (A *ᵥ x) = ∑ i : Fin K, x i • col A i := by
        ext r
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [huniv]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [mem_support_iff, not_not] at hi
      simp [hi]
    rw [hall]
    conv_lhs => rw [← Finset.union_sdiff_of_subset hΩ]
    exact Finset.sum_union Finset.disjoint_sdiff
  have hΩ_zero : orthCompProj A Ω (∑ i ∈ Ω, x i • col A i) = 0 := by
    have hmem : (∑ i ∈ Ω, x i • col A i) ∈ colSpan A Ω :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (col_mem_colSpan A hi)
    rw [orthCompProj_apply, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hsdiff_split : (∑ i ∈ support x \ Ω, x i • col A i) =
      x i₁ • col A i₁ + ∑ i ∈ (support x \ Ω).erase i₁, x i • col A i :=
    (Finset.add_sum_erase (support x \ Ω) (fun i ↦ x i • col A i) hi₁).symm
  rw [hb, hAx, map_add, map_add, hΩ_zero, zero_add, orthCompProj_apply, hsdiff_split]
  abel

private lemma inner_sq_sub_tau_sq_norm_sq_ge {N : ℕ} {a v : EuclideanSpace ℂ (Fin N)}
    (ha : ‖a‖ = 1) (c : ℂ) {τ : ℝ} (hτ_sq : τ ^ 2 ≤ 1) :
    (1 - τ ^ 2) * (‖c‖ - ‖⟪a, v⟫_ℂ‖) ^ 2 - τ ^ 2 * ‖v‖ ^ 2 ≤
      ‖⟪a, c • a + v⟫_ℂ‖ ^ 2 - τ ^ 2 * ‖c • a + v‖ ^ 2 := by
  have ha1 : ⟪a, a⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ha]
    norm_num
  have hinner_eq : ⟪a, c • a + v⟫_ℂ = c + ⟪a, v⟫_ℂ := by
    rw [inner_add_right, inner_smul_right, ha1, mul_one]
  have hnorm_sum : ‖c • a + v‖ ^ 2 = ‖c‖ ^ 2 + 2 * RCLike.re ⟪c • a, v⟫_ℂ + ‖v‖ ^ 2 := by
    have h := @norm_add_sq ℂ (EuclideanSpace ℂ (Fin N)) _ _ _ (c • a) v
    rw [norm_smul, ha, mul_one] at h
    exact h
  have hnorm_c : ‖c + ⟪a, v⟫_ℂ‖ ^ 2 = ‖c‖ ^ 2 + 2 * RCLike.re ⟪c • a, v⟫_ℂ + ‖⟪a, v⟫_ℂ‖ ^ 2 := by
    have h := @norm_add_sq ℂ ℂ _ _ _ c ⟪a, v⟫_ℂ
    have hre : RCLike.re ⟪c, ⟪a, v⟫_ℂ⟫_ℂ = RCLike.re ⟪c • a, v⟫_ℂ := by
      simp [inner_smul_left]
      ring
    rw [hre] at h
    exact h
  have hid : ‖⟪a, c • a + v⟫_ℂ‖ ^ 2 - τ ^ 2 * ‖c • a + v‖ ^ 2 =
      (1 - τ ^ 2) * ‖c + ⟪a, v⟫_ℂ‖ ^ 2 + τ ^ 2 * ‖⟪a, v⟫_ℂ‖ ^ 2 - τ ^ 2 * ‖v‖ ^ 2 := by
    rw [hinner_eq, hnorm_c, hnorm_sum]
    ring
  have htri : |‖c‖ - ‖⟪a, v⟫_ℂ‖| ≤ ‖c + ⟪a, v⟫_ℂ‖ := by
    have := abs_norm_sub_norm_le c (-⟪a, v⟫_ℂ)
    simpa [sub_eq_add_neg, norm_neg] using this
  have hsq : (‖c‖ - ‖⟪a, v⟫_ℂ‖) ^ 2 ≤ ‖c + ⟪a, v⟫_ℂ‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) htri 2
    simpa [sq_abs] using this
  rw [hid]
  have hmul := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hτ_sq)
  have hτ_nonneg : 0 ≤ τ ^ 2 * ‖⟪a, v⟫_ℂ‖ ^ 2 := by positivity
  linarith

/-- At any TGP iteration whose current support `Ω` is strictly contained in `support x`, the
largest undetected entry `i₁ ∈ support x \ Ω` enters
`tgpSupp τ (tgpProxy A (orthCompProj A Ω b))`. -/
theorem exists_mem_support_diff_tgpSupp_of_ssubset {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} {b e : EuclideanSpace ℂ (Fin N)} {τ : ℝ}
    (hA : HasUnitColumns A) (hM : 1 ≤ M) (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hx : (support x).card ≤ M) (hb : b = WithLp.toLp 2 (A *ᵥ x) + e)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / Real.sqrt (6 * M))
    (hnoise : ∀ i : Fin K, ‖⟪col A i, e⟫_ℂ‖ ≤ τ * ‖e‖)
    {Ω : Finset (Fin K)} (hΩ_ssub : Ω ⊂ support x)
    (he_bound : ∀ i ∈ support x, ‖e‖ ≤ noiseThresholdFactor M τ * ‖x i‖) :
    ∃ i₁ ∈ support x \ Ω, i₁ ∈ tgpSupp τ (tgpProxy A (orthCompProj A Ω b)) := by
  have hΩ_sub : Ω ⊆ support x := hΩ_ssub.subset
  have hΩ_card : Ω.card ≤ M := (Finset.card_le_card hΩ_sub).trans hx
  have hΩc_nonempty : (support x \ Ω).Nonempty := by
    obtain ⟨i, hi_supp, hi_not⟩ := Finset.exists_of_ssubset hΩ_ssub
    exact ⟨i, Finset.mem_sdiff.mpr ⟨hi_supp, hi_not⟩⟩
  obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image (support x \ Ω) (fun i ↦ ‖x i‖) hΩc_nonempty
  refine ⟨i₁, hi₁, ?_⟩
  rw [mem_tgpSupp_iff, tgpProxy_apply]
  have hi₁_supp : i₁ ∈ support x := (Finset.mem_sdiff.mp hi₁).1
  have hi₁_not_Ω : i₁ ∉ Ω := (Finset.mem_sdiff.mp hi₁).2
  have hxi₁_pos : 0 < ‖x i₁‖ := norm_pos_iff.mpr ((mem_support_iff x i₁).mp hi₁_supp)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hτ_sq_le : τ ^ 2 ≤ 1 / (6 * (M : ℝ)) := by
    calc
      τ ^ 2 ≤ (1 / Real.sqrt (6 * (M : ℝ))) ^ 2 := pow_le_pow_left₀ hτ_pos.le hτ_le 2
      _ = 1 / (6 * (M : ℝ)) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have h16 : 1 / (6 * (M : ℝ)) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hτ_sq_lt_one : τ ^ 2 < 1 := by linarith
  set v : EuclideanSpace ℂ (Fin N) :=
    (∑ i ∈ (support x \ Ω).erase i₁, x i • col A i) -
      (colSpan A Ω).starProjection (∑ i ∈ support x \ Ω, x i • col A i) +
      orthCompProj A Ω e
  have hres_eq : orthCompProj A Ω b = x i₁ • col A i₁ + v :=
    orthCompProj_residual_decomp hb hΩ_sub hi₁
  have hb1 := norm_inner_col_sum_sdiff_erase_le hM hM_coh hx hi₁ hmax
  have hb2 := norm_inner_col_starProjection_sum_sdiff_le hA hM hM_coh hx hΩ_card hi₁_not_Ω hmax
  have hb3 := norm_inner_col_orthCompProj_noise_le hA hM hM_coh hΩ_card hi₁_not_Ω hnoise
  have hb4 := norm_sum_sdiff_erase_le hA hM hM_coh hx hi₁ hmax
  have hb5 := norm_starProjection_sum_sdiff_le hA hM hM_coh hx hΩ_card hmax
  have hb6 := norm_orthCompProj_le A Ω e
  have hv_inner_lt : ‖⟪col A i₁, v⟫_ℂ‖ < (1 / 3 : ℝ) * ‖x i₁‖ + (4 / 3 : ℝ) * τ * ‖e‖ := by
    have htri : ‖⟪col A i₁, v⟫_ℂ‖ ≤
        ‖⟪col A i₁, ∑ i ∈ (support x \ Ω).erase i₁, x i • col A i⟫_ℂ‖ +
          ‖⟪col A i₁, (colSpan A Ω).starProjection (∑ i ∈ support x \ Ω, x i • col A i)⟫_ℂ‖ +
          ‖⟪col A i₁, orthCompProj A Ω e⟫_ℂ‖ := by
      simp only [v, inner_add_right, inner_sub_right]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hstrict_coeff : ((M - 1 : ℝ) / (4 * M)) * ‖x i₁‖ < (1 / 4 : ℝ) * ‖x i₁‖ := by
      have hlt : (M - 1 : ℝ) / (4 * M) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact mul_lt_mul_of_pos_right hlt hxi₁_pos
    linarith
  set α : ℝ := Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) +
    (1 / Real.sqrt 12) * Real.sqrt M
  have hv_norm_le : ‖v‖ ≤ α * ‖x i₁‖ + ‖e‖ := by
    have htri : ‖v‖ ≤ ‖∑ i ∈ (support x \ Ω).erase i₁, x i • col A i‖ +
        ‖(colSpan A Ω).starProjection (∑ i ∈ support x \ Ω, x i • col A i)‖ +
        ‖orthCompProj A Ω e‖ := by
      simp only [v]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hsum : α * ‖x i₁‖ =
        Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) * ‖x i₁‖ +
          (1 / Real.sqrt 12) * Real.sqrt M * ‖x i₁‖ := by
      dsimp only [α]
      ring
    linarith
  set A₁ : ℝ := (2 / 3 : ℝ) * ‖x i₁‖ - (4 / 3 : ℝ) * τ * ‖e‖
  set B₁ : ℝ := α * ‖x i₁‖ + ‖e‖
  have hG_pos : 0 < (4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1 := by
    have := Real.sqrt_nonneg (1 - τ ^ 2)
    linarith
  have he_i₁ : ‖e‖ ≤ noiseThresholdFactor M τ * ‖x i₁‖ := he_bound i₁ hi₁_supp
  rw [noiseThresholdFactor_def] at he_i₁
  have hFG : ((4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1) * ‖e‖ ≤
      ((2 / 3 : ℝ) * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) - α) * ‖x i₁‖ := by
    have h1 : ‖e‖ / ‖x i₁‖ ≤
        ((2 / 3 : ℝ) * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) - α) /
          ((4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1) :=
      (div_le_iff₀ hxi₁_pos).mpr he_i₁
    have h2 := (le_div_iff₀ hG_pos).mp h1
    have h3 := mul_le_mul_of_nonneg_right h2 hxi₁_pos.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hxi₁_pos.ne'] at h3
    linarith
  have hτ_sqrt : τ * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) = Real.sqrt (1 - τ ^ 2) := by
    rw [Real.sqrt_div (sub_nonneg.mpr hτ_sq_lt_one.le), Real.sqrt_sq hτ_pos.le]
    field_simp [hτ_pos.ne']
  have hτB_le : τ * B₁ ≤ Real.sqrt (1 - τ ^ 2) * A₁ := by
    have hmul := mul_le_mul_of_nonneg_left hFG hτ_pos.le
    calc
      τ * B₁ = τ * (α * ‖x i₁‖ + ‖e‖) := rfl
      _ ≤ Real.sqrt (1 - τ ^ 2) * ((2 / 3 : ℝ) * ‖x i₁‖ - (4 / 3 : ℝ) * τ * ‖e‖) := by
            have hid : τ * (α * ‖x i₁‖ + ‖e‖) -
                Real.sqrt (1 - τ ^ 2) * ((2 / 3 : ℝ) * ‖x i₁‖ - (4 / 3 : ℝ) * τ * ‖e‖) =
                τ * (((4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1) * ‖e‖ -
                  ((2 / 3 : ℝ) * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) - α) * ‖x i₁‖) := by
              rw [← hτ_sqrt]
              ring
            linarith
      _ = Real.sqrt (1 - τ ^ 2) * A₁ := rfl
  have hsqrt_pos : 0 < Real.sqrt (1 - τ ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hτ_sq_lt_one)
  have hA₁_lt : A₁ < ‖x i₁‖ - ‖⟪col A i₁, v⟫_ℂ‖ := by
    dsimp only [A₁]
    linarith
  have hstrict_lin : τ * ‖v‖ < Real.sqrt (1 - τ ^ 2) * (‖x i₁‖ - ‖⟪col A i₁, v⟫_ℂ‖) := by
    calc
      τ * ‖v‖ ≤ τ * B₁ := mul_le_mul_of_nonneg_left hv_norm_le hτ_pos.le
      _ ≤ Real.sqrt (1 - τ ^ 2) * A₁ := hτB_le
      _ < Real.sqrt (1 - τ ^ 2) * (‖x i₁‖ - ‖⟪col A i₁, v⟫_ℂ‖) :=
            mul_lt_mul_of_pos_left hA₁_lt hsqrt_pos
  have hstrict_sq : τ ^ 2 * ‖v‖ ^ 2 < (1 - τ ^ 2) * (‖x i₁‖ - ‖⟪col A i₁, v⟫_ℂ‖) ^ 2 := by
    have hpow := pow_lt_pow_left₀ hstrict_lin (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hτ_sq_lt_one.le)] at hpow
    exact hpow
  have hquad := inner_sq_sub_tau_sq_norm_sq_ge (hA i₁) (x i₁) hτ_sq_lt_one.le (v := v)
  rw [← hres_eq] at hquad
  have hbn_sq : τ ^ 2 * ‖orthCompProj A Ω b‖ ^ 2 < ‖⟪col A i₁, orthCompProj A Ω b⟫_ℂ‖ ^ 2 := by
    linarith
  have hbn_ne : orthCompProj A Ω b ≠ 0 := by
    intro h0
    simp [h0] at hbn_sq
  have hbn_pos : 0 < ‖orthCompProj A Ω b‖ := norm_pos_iff.mpr hbn_ne
  rw [lt_div_iff₀ hbn_pos]
  by_contra hnot
  push Not at hnot
  have := pow_le_pow_left₀ (norm_nonneg _) hnot 2
  rw [mul_pow] at this
  linarith

/-- **Exact Support Recovery** (`\label{theorem:exact}`, Section 3.3, eqs. (20)–(21)): when
`tgpOutput A b τ ⊆ supp(x)`, `M μ(A) ≤ 1/4`, `|supp(x)| ≤ M`, `0 < τ ≤ 1 / √(6 M)`,
`|⟪a_i, e⟫| ≤ τ ‖e‖`, and `‖e‖₂ ≤ f(M, τ) min_{i ∈ supp(x)} |x_i|`, TGP recovers
`tgpOutput A b τ = supp(x)`. -/
theorem tgpOutput_eq_support_of_subset_and_noiseThresholdFactor {N K M : ℕ}
    {A : Matrix (Fin N) (Fin K) ℂ} {x : Fin K → ℂ} {b e : EuclideanSpace ℂ (Fin N)} {τ : ℝ}
    (hsub : tgpOutput A b τ ⊆ support x) (hA : HasUnitColumns A) (hM : 1 ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) (hx : (support x).card ≤ M)
    (hb : b = WithLp.toLp 2 (A *ᵥ x) + e) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / Real.sqrt (6 * M))
    (hnoise : ∀ i : Fin K, ‖⟪col A i, e⟫_ℂ‖ ≤ τ * ‖e‖)
    (he_bound : ∀ i ∈ support x, ‖e‖ ≤ noiseThresholdFactor M τ * ‖x i‖) :
    tgpOutput A b τ = support x := by
  by_contra hne
  have hssub_out : tgpOutput A b τ ⊂ support x := ssubset_of_subset_of_ne hsub hne
  have hssub_iter : ∀ n : ℕ, (tgpIter A b τ n).1 ⊂ support x := fun n ↦
    lt_of_le_of_lt (tgpIter_fst_subset_tgpOutput A b hτ_pos n) hssub_out
  have hcard_iter : ∀ n : ℕ, n ≤ (tgpIter A b τ n).1.card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨i₁, hi₁_diff, hi₁_new⟩ :=
        exists_mem_support_diff_tgpSupp_of_ssubset hA hM hM_coh hx
          hb hτ_pos hτ_le hnoise (hssub_iter n) he_bound
      rw [← tgpIter_snd_eq_orthCompProj] at hi₁_new
      have hnew_ne : tgpSupp τ (tgpProxy A (tgpIter A b τ n).2) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨i₁, hi₁_new⟩
      have hsnd_ne : (tgpIter A b τ n).2 ≠ 0 := by
        intro h0
        rw [h0, tgpProxy_zero, mem_tgpSupp_iff, Pi.zero_apply] at hi₁_new
        linarith
      have hstep : (tgpIter A b τ (n + 1)).1 =
          (tgpIter A b τ n).1 ∪ tgpSupp τ (tgpProxy A (tgpIter A b τ n).2) := by
        rw [tgpIter_succ]
        set newSupp := tgpSupp τ (tgpProxy A (tgpIter A b τ n).2)
        change (if newSupp = ∅ ∨ (tgpIter A b τ n).2 = 0 then
            tgpIter A b τ n
          else
            ((tgpIter A b τ n).1 ∪ newSupp,
              orthCompProj A ((tgpIter A b τ n).1 ∪ newSupp) b)).1 =
          (tgpIter A b τ n).1 ∪ newSupp
        split_ifs with hstop
        · exfalso
          rcases hstop with h0 | h0 <;> contradiction
        · rfl
      have hlt : (tgpIter A b τ n).1 ⊂ (tgpIter A b τ (n + 1)).1 := by
        rw [hstep, Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
        have hmem : i₁ ∈ (tgpIter A b τ n).1 := heq ▸ Finset.mem_union_right _ hi₁_new
        exact (Finset.mem_sdiff.mp hi₁_diff).2 hmem
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Finset.card_lt_card hlt))
  have hK1 : K + 1 ≤ (tgpIter A b τ (K + 1)).1.card := hcard_iter (K + 1)
  have hle : (tgpIter A b τ (K + 1)).1.card ≤ K := by
    simpa using Finset.card_le_univ (tgpIter A b τ (K + 1)).1
  omega

/-- **Exact Support Recovery** (`\label{theorem:exact}`, Section 3.3): when
`tgpOutput A b τ ⊆ supp(x)`, `M μ(A) ≤ 1/4`, `|supp(x)| ≤ M`, `0 < τ ≤ 1 / √(6 M)`,
`|⟪a_i, e⟫| ≤ τ ‖e‖`, and `‖e‖₂ ≤ 0.03 √M min_{i ∈ supp(x)} |x_i|`, TGP recovers
`tgpOutput A b τ = supp(x)`. -/
theorem tgpOutput_eq_support_of_subset_and_noise_bound {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} {b e : EuclideanSpace ℂ (Fin N)} {τ : ℝ}
    (hsub : tgpOutput A b τ ⊆ support x) (hA : HasUnitColumns A) (hM : 1 ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) (hx : (support x).card ≤ M)
    (hb : b = WithLp.toLp 2 (A *ᵥ x) + e) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / Real.sqrt (6 * M))
    (hnoise : ∀ i : Fin K, ‖⟪col A i, e⟫_ℂ‖ ≤ τ * ‖e‖)
    (he_bound : ∀ i ∈ support x, ‖e‖ ≤ (3 / 100 : ℝ) * Real.sqrt M * ‖x i‖) :
    tgpOutput A b τ = support x := by
  refine tgpOutput_eq_support_of_subset_and_noiseThresholdFactor hsub hA hM hM_coh hx hb
    hτ_pos hτ_le hnoise fun i hi ↦ ?_
  have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr ((mem_support_iff x i).mp hi)
  have hlt := three_hundredths_sqrt_lt_noiseThresholdFactor hM hτ_pos hτ_le
  exact (he_bound i hi).trans (mul_le_mul_of_nonneg_right hlt.le hxi_pos.le)

end

end Papers.arxiv_2103_11893
