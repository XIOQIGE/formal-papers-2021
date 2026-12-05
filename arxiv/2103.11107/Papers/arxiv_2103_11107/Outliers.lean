module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Deshpande, Rameshwar Pratap, "On
   Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling",
   arXiv:2103.11107 (v1), https://arxiv.org/abs/2103.11107. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11107.ExchangeWalk
public import Papers.arxiv_2103_11107.TwoPassGuarantees

/-!
# Two-Pass $\ell_2$ Subspace Approximation with Outliers and Exchange-Walk Guarantees

This module formalizes the two-pass $(1 + \varepsilon)$ $\ell_2$ subspace approximation guarantees
with outliers, end-to-end two-pass guarantees initialized via the volume-sampling exchange walk,
and a genuine three-dimensional joint non-vacuity witness from *On Subspace Approximation and
Subset Selection in Fewer Passes by MCMC Sampling* by Amit Deshpande and Rameshwar Pratap
(`arXiv:2103.11107v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.thm_multi_line_inlier` and
  `Papers.arxiv_2103_11107.thm_multi_line`: two-pass $(1 + \varepsilon)$ $\ell_2$ subspace
  approximation guarantees with outliers from $\alpha$-approximate volume sampling initialization,
  for both fixed-inlier subset error and nearest-inlier trimmed subset error.
* `Papers.arxiv_2103_11107.thm_l2_algo_exchangeWalk` and
  `Papers.arxiv_2103_11107.thm_multi_line_exchangeWalk`: end-to-end two-pass $(1 + \varepsilon)$
  $\ell_2$ subset selection guarantees combining Pass-1 exchange-walk volume sampling with Pass-2
  Metropolis-Hastings MCMC sampling, both without and with outliers.
* `Papers.arxiv_2103_11107.exists_twoPassMcmc_and_outliers_nonvacuous_witness`: explicit
  non-degenerate four-point configuration in $\mathbb{R}^3$ ($k = 2$) jointly instantiating all
  hypotheses and conclusions of the two-pass $\ell_2$ and outlier approximation theorems.

## Source correspondence

* Section 3.2 (`l_p_subspace.tex`, lines 315–336): `thm_l2_algo_exchangeWalk`.
* Section 4 (`l_p_subspace_outliers.tex`, lines 1–27): `thm_multi_line_inlier`,
  `thm_multi_line`, `thm_multi_line_exchangeWalk`,
  `exists_twoPassMcmc_and_outliers_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators RealInnerProductSpace

/-! ### Quantitative Parameter and Contraction Helpers for Outlier Subspace Approximation -/

private lemma pos_of_isKSubsetProbDist {n k : ℕ} {μ : Finset (Fin n) → ℝ}
    (hk : 0 < k) (hμ : IsKSubsetProbDist n k μ) : 0 < n := by
  have hne : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty :=
    Finset.nonempty_of_ne_empty fun he ↦ by
      have h1 := hμ.sum_powersetCard
      rw [he, Finset.sum_empty] at h1
      norm_num at h1
  obtain ⟨S₁, hS₁⟩ := hne
  have hcard : k ≤ n := (Finset.mem_powersetCard.mp hS₁).2.symm.trans_le
    ((Finset.card_le_univ S₁).trans_eq (Fintype.card_fin n))
  exact lt_of_lt_of_le hk hcard

private lemma exp_half_le_two_outlier : Real.exp (1 / 2) ≤ 2 ∧ Real.exp 1 ≤ 4 := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2 : ℝ)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by linarith
  have hexp1_eq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  exact ⟨hexp_half, by rw [hexp1_eq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]⟩

private lemma outlier_batch_and_geom_bounds {k t : ℕ} {ε lam : ℝ} (r : ℕ)
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (ht : 8 * (k : ℝ) / (ε * lam) ≤ (t : ℝ)) :
    k ≤ t ∧ 0 < t ∧ (k : ℝ) / (t : ℝ) ≤ (ε * lam) / 8 ∧
      (k : ℝ) / (t : ℝ) ≤ ε / 8 ∧
      ∑ j ∈ Finset.range r, ((k : ℝ) / (t : ℝ)) ^ j ≤ 8 / 7 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hel_pos : 0 < ε * lam := mul_pos hε0 hlam0
  have hel_lt1 : ε * lam < 1 := by nlinarith
  have ht_gt : 8 * (k : ℝ) < (t : ℝ) := ((lt_div_iff₀ hel_pos).mpr (by nlinarith)).trans_le ht
  have hk_lt_t : k < t := Nat.cast_lt.mp (by linarith : (k : ℝ) < (t : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hkt_el : (k : ℝ) / (t : ℝ) ≤ (ε * lam) / 8 := by
    rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [(div_le_iff₀ hel_pos).mp ht]
  have hkt_eps : (k : ℝ) / (t : ℝ) ≤ ε / 8 := hkt_el.trans (by nlinarith)
  have hkt_one8 : (k : ℝ) / (t : ℝ) ≤ 1 / 8 := hkt_eps.trans (by linarith)
  have hgeom_eq :
      ∀ s : ℕ, (7 / 8 : ℝ) * ∑ j ∈ Finset.range s, (1 / 8 : ℝ) ^ j = 1 - (1 / 8 : ℝ) ^ s := by
    intro s; induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum_le : ∑ j ∈ Finset.range r, ((k : ℝ) / (t : ℝ)) ^ j ≤
      ∑ j ∈ Finset.range r, (1 / 8 : ℝ) ^ j :=
    Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hkt_one8 j
  have hsum_87 : ∑ j ∈ Finset.range r, (1 / 8 : ℝ) ^ j ≤ 8 / 7 := by
    have hpow0 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ r := pow_nonneg (by norm_num) r
    exact le_of_mul_le_mul_left (by rw [hgeom_eq r]; linarith) (by norm_num : (0 : ℝ) < 7 / 8)
  exact ⟨hk_lt_t.le, Nat.pos_of_ne_zero (by omega), hkt_el, hkt_eps, hsum_le.trans hsum_87⟩

private lemma outlier_round_and_pow_bounds {k t l : ℕ} {ε lam B : ℝ}
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hB1 : 1 ≤ B) (ht : 8 * (k : ℝ) / (ε * lam) ≤ (t : ℝ))
    (hl : Real.log (2 * B / (ε * lam)) / Real.log (8 / ε) ≤ (l : ℝ)) :
    1 ≤ l ∧ ((k : ℝ) / (t : ℝ)) ^ l * B ≤ (1 / 2) * (ε * lam) := by
  obtain ⟨-, -, -, hkt_eps, -⟩ := outlier_batch_and_geom_bounds l hk hε0 hε1 hlam0 hlam1 ht
  have hel_pos : 0 < ε * lam := mul_pos hε0 hlam0
  have hel_lt1 : ε * lam < 1 := by nlinarith
  let M : ℝ := 2 * B / (ε * lam)
  have hM_gt2 : 2 < M := by dsimp [M]; rw [lt_div_iff₀ hel_pos]; nlinarith
  have hM_pos : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hl_pos : 0 < l := Nat.cast_pos.mp ((div_pos hlogM_pos hlog8_pos).trans_le hl)
  have hlogM_le : Real.log M ≤ (l : ℝ) * Real.log (8 / ε) := (div_le_iff₀ hlog8_pos).mp hl
  have hpow_eq : (ε / 8) ^ l = Real.exp (-(l : ℝ) * Real.log (8 / ε)) := by
    rw [← Real.exp_log (pow_pos (by positivity : 0 < ε / 8) l), Real.log_pow,
      show ε / 8 = (8 / ε)⁻¹ by field_simp, Real.log_inv]
    ring_nf
  have hpow_le : ((k : ℝ) / (t : ℝ)) ^ l ≤ 1 / M :=
    (pow_le_pow_left₀ (by positivity) hkt_eps l).trans <| hpow_eq.trans_le <|
      (Real.exp_le_exp.mpr (by linarith : -(l : ℝ) * Real.log (8 / ε) ≤ -Real.log M)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log hM_pos, one_div])
  have hmul : ((k : ℝ) / (t : ℝ)) ^ l * B ≤ (1 / 2) * (ε * lam) := by
    refine (mul_le_mul_of_nonneg_right hpow_le (by linarith)).trans_eq ?_
    dsimp [M]
    have : B ≠ 0 := by linarith
    have : ε ≠ 0 := hε0.ne'
    have : lam ≠ 0 := hlam0.ne'
    field_simp
  exact ⟨hl_pos, hmul⟩

private lemma outlier_doeblin_coeff_bound {k t l m : ℕ} {ε lam γ B u : ℝ}
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hγ : 0 < γ) (hB1 : 1 ≤ B) (hu : 1 < u)
    (ht : 8 * (k : ℝ) / (ε * lam) ≤ (t : ℝ))
    (hl : Real.log (2 * B / (ε * lam)) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * γ * Real.log u ^ 2 /
            (lam * ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ))
    (hbound : B * (ε * Real.log (8 / ε)) ≤ 12 * ((k : ℝ) * γ * Real.log u ^ 2)) :
    k ≤ t ∧ 0 < t ∧ 1 ≤ l ∧ (1 : ℝ) < (m : ℝ) ∧
      ((k : ℝ) / (t : ℝ)) * (∑ j ∈ Finset.range (l - 1), ((k : ℝ) / (t : ℝ)) ^ j) +
        ((∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
            (4 / (Real.exp 1 * ((m : ℝ) - 1))) +
          ((k : ℝ) / (t : ℝ)) ^ l) * B ≤ ε * lam := by
  obtain ⟨hkt, ht_pos, hkt_el, -, hGl_87⟩ :=
    outlier_batch_and_geom_bounds l hk hε0 hε1 hlam0 hlam1 ht
  obtain ⟨-, -, -, -, hGl1_87⟩ :=
    outlier_batch_and_geom_bounds (l - 1) hk hε0 hε1 hlam0 hlam1 ht
  obtain ⟨hl1, hql_mul⟩ :=
    outlier_round_and_pow_bounds hk hε0 hε1 hlam0 hlam1 hB1 ht hl
  have h2_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hel_pos : 0 < ε * lam := mul_pos hε0 hlam0
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  let D : ℝ := (k : ℝ) * γ * Real.log u ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let M_walk : ℝ := 128 * D / (lam * ε ^ 2 * Real.log (8 / ε))
  have hM_pos : 0 < M_walk := by dsimp [M_walk]; positivity
  have hm_sub : M_walk ≤ (m : ℝ) - 1 := by
    have : 1 + M_walk ≤ (m : ℝ) := by simpa [M_walk, D, mul_assoc] using hm
    linarith
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by linarith
  have hterm2 :
      ((k : ℝ) / (t : ℝ)) * (∑ j ∈ Finset.range (l - 1), ((k : ℝ) / (t : ℝ)) ^ j) ≤
        (1 / 7) * (ε * lam) := by
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range (l - 1), ((k : ℝ) / (t : ℝ)) ^ j :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact (mul_le_mul hkt_el hGl1_87 hnonneg (by positivity)).trans_eq (by ring)
  have hterm3 :
      (∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
          (4 / (Real.exp 1 * ((m : ℝ) - 1))) * B ≤ (3 / 14) * (ε * lam) := by
    have hdiv_m : 4 / (Real.exp 1 * ((m : ℝ) - 1)) ≤ 4 / (2 * M_walk) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul h2_exp1 hm_sub hM_pos.le (Real.exp_pos 1).le)
    have hsimp_m : 4 / (2 * M_walk) = (lam * ε ^ 2 * Real.log (8 / ε)) / (64 * D) := by
      dsimp [M_walk]
      have : D ≠ 0 := hD_pos.ne'
      have : lam ≠ 0 := hlam0.ne'
      have : ε ≠ 0 := hε0.ne'
      have : Real.log (8 / ε) ≠ 0 := hlog8_pos.ne'
      field_simp; ring
    have h1 := mul_le_mul (mul_le_mul hGl_87 (hdiv_m.trans_eq hsimp_m) (by positivity)
      (by norm_num)) le_rfl (by linarith : 0 ≤ B) (by positivity)
    have h2 : (8 / 7) * ((lam * ε ^ 2 * Real.log (8 / ε)) / (64 * D)) * B =
        ((ε * lam) / 56) * ((B * (ε * Real.log (8 / ε))) / D) := by
      have : D ≠ 0 := hD_pos.ne'; field_simp; ring
    have h3 : (B * (ε * Real.log (8 / ε))) / D ≤ 12 := (div_le_iff₀ hD_pos).mpr hbound
    exact h1.trans <| h2.trans_le <|
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  exact ⟨hkt, ht_pos, hl1, hm_gt1, by linarith⟩

private lemma twoPassMcmcExpect_inlier_le_of_init_bound {n d k t l m : ℕ} {ε lam B : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : k ≤ t) (ht : 0 < t) (hl : 1 ≤ l) (hm : (1 : ℝ) < (m : ℝ))
    (hε0 : 0 < ε) {μ : Finset (Fin n) → ℝ} (hμ : IsKSubsetProbDist n k μ)
    (I : Finset (Fin n))
    (V_opt : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV_opt : Module.finrank ℝ V_opt ≤ k)
    (hEq1 : lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt)
    (hinit : ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP 2 X S₀ ≤
      B * errP 2 X V_opt)
    (hcoeff : ((k : ℝ) / (t : ℝ)) * (∑ j ∈ Finset.range (l - 1), ((k : ℝ) / (t : ℝ)) ^ j) +
      ((∑ j ∈ Finset.range l, ((k : ℝ) / (t : ℝ)) ^ j) *
          (4 / (Real.exp 1 * ((m : ℝ) - 1))) +
        ((k : ℝ) / (t : ℝ)) ^ l) * B ≤ ε * lam) :
    twoPassMcmcExpect 2 X μ t m l (inlierSubsetErrP 2 X I) ≤
      (1 + ε) * inlierErrP 2 X I V_opt := by
  let q : ℝ := (k : ℝ) / (t : ℝ)
  let G₁ : ℝ := ∑ j ∈ Finset.range (l - 1), q ^ j
  let G₂ : ℝ := ∑ j ∈ Finset.range l, q ^ j
  let δ_m : ℝ := 4 / (Real.exp 1 * ((m : ℝ) - 1))
  have hm1_pos : 0 < (m : ℝ) - 1 := sub_pos.mpr hm
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hG₂_nonneg : 0 ≤ G₂ := Finset.sum_nonneg fun _ _ ↦ by dsimp [q]; positivity
  have hwt_nonneg : 0 ≤ G₂ * δ_m + q ^ l := by dsimp [δ_m, q]; positivity
  rw [twoPassMcmcExpect_eq_sum_powersetCard 2 X (fun _ ↦ hμ.eq_zero_of_notMem)]
  have hstep :
      ∑ S₀ ∈ Finset.univ.powersetCard k,
          μ S₀ * mcmcMultiRoundExpect 2 X S₀ t m l S₀ (inlierSubsetErrP 2 X I) ≤
        inlierErrP 2 X I V_opt + q * G₁ * errP 2 X V_opt +
          (G₂ * δ_m + q ^ l) * ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * subsetErrP 2 X S₀ := by
    refine (Finset.sum_le_sum fun S₀ _ ↦ mul_le_mul_of_nonneg_left
      (mcmcMultiRoundExpect_inlierSubsetErrP_two_doeblin_le X hk ht hl hm I S₀ V_opt hV_opt)
      (hμ.nonneg S₀)).trans_eq ?_
    have hpt : ∀ S₀ : Finset (Fin n),
        μ S₀ * (inlierErrP 2 X I V_opt + q * G₁ * errP 2 X V_opt +
            (G₂ * δ_m + q ^ l) * subsetErrP 2 X S₀) =
          μ S₀ * (inlierErrP 2 X I V_opt + q * G₁ * errP 2 X V_opt) +
            (G₂ * δ_m + q ^ l) * (μ S₀ * subsetErrP 2 X S₀) := fun _ ↦ by ring
    simp_rw [show (k : ℝ) / (t : ℝ) = q from rfl,
      show ∑ j ∈ Finset.range (l - 1), q ^ j = G₁ from rfl,
      show ∑ j ∈ Finset.range l, q ^ j = G₂ from rfl,
      show 4 / (Real.exp 1 * ((m : ℝ) - 1)) = δ_m from rfl,
      hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hμ.sum_powersetCard, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hinit hwt_nonneg
  have h2 : (q * G₁ + (G₂ * δ_m + q ^ l) * B) * errP 2 X V_opt ≤ (ε * lam) * errP 2 X V_opt :=
    mul_le_mul_of_nonneg_right (by simpa [q, G₁, G₂, δ_m] using hcoeff) (errP_nonneg 2 X V_opt)
  have h3 := mul_le_mul_of_nonneg_left hEq1 hε0.le
  linarith

/-! ### Two-Pass $\ell_2$ Subspace Approximation with Outliers -/

/-- Two-pass $(1 + \varepsilon)$ $\ell_2$ subspace approximation guarantee over an inlier subset
$I \subseteq [n]$ from $\alpha$-approximate volume sampling initialization: if a subspace
$V_{\mathrm{opt}}$ of dimension at most $k$ satisfies
$\lambda \cdot \mathrm{err}_2(\mathcal{X}, V_{\mathrm{opt}}) \le
\mathrm{inlierErrP}(2, \mathcal{X}, I, V_{\mathrm{opt}})$ with $\lambda \in (0, 1)$, then setting
$t \ge 8k / (\varepsilon \lambda)$,
$l \ge \log(2\alpha(k + 1) / (\varepsilon \lambda)) / \log(8 / \varepsilon)$, and
$m \ge 1 + 128 k \alpha \log^2(2\alpha / (\varepsilon \lambda)) /
(\lambda \varepsilon^2 \log(8 / \varepsilon))$ yields expected inlier subset error at most
$(1 + \varepsilon) \mathrm{inlierErrP}(2, \mathcal{X}, I, V_{\mathrm{opt}})$. -/
theorem thm_multi_line_inlier {n d k t l m : ℕ} {ε α lam : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling 2 X k α μ)
    (I : Finset (Fin n))
    (V_opt : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV_opt : Module.finrank ℝ V_opt ≤ k)
    (hEq1 : lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt)
    (ht : 8 * (k : ℝ) / (ε * lam) ≤ (t : ℝ))
    (hl : Real.log (2 * α * ((k : ℝ) + 1) / (ε * lam)) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * α * Real.log (2 * α / (ε * lam)) ^ 2 /
            (lam * ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    twoPassMcmcExpect 2 X μ t m l (inlierSubsetErrP 2 X I) ≤
      (1 + ε) * inlierErrP 2 X I V_opt := by
  have hα1 : 1 ≤ α := hμ.one_le_alpha
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hel_pos : 0 < ε * lam := mul_pos hε0 hlam0
  have hel_le_eps : ε * lam ≤ ε := by nlinarith
  obtain ⟨hexp_half, -⟩ := exp_half_le_two_outlier
  let u : ℝ := 2 * α / (ε * lam)
  have hu_gt2 : 2 < u := by dsimp [u]; rw [lt_div_iff₀ hel_pos]; nlinarith
  have hlog_u_ge : 1 / 2 ≤ Real.log u := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (hexp_half.trans hu_gt2.le)
  have h8_le_u3 : 8 / ε ≤ u ^ 3 := by
    have h8_le_el : 8 / ε ≤ (8 * α) / (ε * lam) := by
      have h1 : 8 / ε ≤ (8 * α) / ε := div_le_div_of_nonneg_right (by linarith) hε0.le
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hel_pos hel_le_eps)
    have h4u : (8 * α) / (ε * lam) = 4 * u := by dsimp [u]; ring
    exact (h8_le_el.trans_eq h4u).trans (by rw [show u ^ 3 = u ^ 2 * u by ring]; nlinarith)
  have hlog8_le : Real.log (8 / ε) ≤ 3 * Real.log u :=
    (Real.log_le_log (by positivity) h8_le_u3).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have heps_log : ε * Real.log (8 / ε) ≤ 6 * Real.log u ^ 2 := by
    have h1 : ε * Real.log (8 / ε) ≤ 1 * (3 * Real.log u) :=
      mul_le_mul hε1.le hlog8_le hlog8_pos.le zero_le_one
    nlinarith
  let B : ℝ := α * ((k : ℝ) + 1)
  have hB_le : B ≤ 2 * (k : ℝ) * α := by dsimp [B]; nlinarith
  have hbound : B * (ε * Real.log (8 / ε)) ≤ 12 * ((k : ℝ) * α * Real.log u ^ 2) :=
    (mul_le_mul hB_le heps_log (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨hkt, ht_pos, hl1, hm_gt1, hcoeff⟩ := outlier_doeblin_coeff_bound hk hε0 hε1 hlam0 hlam1
    (by linarith : 0 < α) (by dsimp [B]; nlinarith) (by linarith : 1 < u) ht
    (by simpa [B, mul_assoc] using hl) hm hbound
  exact twoPassMcmcExpect_inlier_le_of_init_bound X hkt ht_pos hl1 hm_gt1 hε0
    hμ.isKSubsetProbDist I V_opt hV_opt hEq1 (by simpa [B] using prop_l2_vol X hμ V_opt hV_opt)
    hcoeff

/-- Two-pass $(1 + \varepsilon)$ $\ell_2$ subspace approximation guarantee with outliers for the
nearest-$|I|$ trimmed subset objective: under $\alpha$-approximate volume sampling initialization
and $\lambda \cdot \mathrm{err}_2(\mathcal{X}, V_{\mathrm{opt}}) \le
\mathrm{inlierErrP}(2, \mathcal{X}, I, V_{\mathrm{opt}})$ with $\lambda \in (0, 1)$, setting
$t \ge 8k / (\varepsilon \lambda)$,
$l \ge \log(2\alpha(k + 1) / (\varepsilon \lambda)) / \log(8 / \varepsilon)$, and
$m \ge 1 + 128 k \alpha \log^2(2\alpha / (\varepsilon \lambda)) /
(\lambda \varepsilon^2 \log(8 / \varepsilon))$ yields expected trimmed subset error at most
$(1 + \varepsilon) \mathrm{inlierErrP}(2, \mathcal{X}, I, V_{\mathrm{opt}})$. -/
theorem thm_multi_line {n d k t l m : ℕ} {ε α lam : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling 2 X k α μ)
    (I : Finset (Fin n))
    (V_opt : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV_opt : Module.finrank ℝ V_opt ≤ k)
    (hEq1 : lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt)
    (ht : 8 * (k : ℝ) / (ε * lam) ≤ (t : ℝ))
    (hl : Real.log (2 * α * ((k : ℝ) + 1) / (ε * lam)) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * α * Real.log (2 * α / (ε * lam)) ^ 2 /
            (lam * ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    twoPassMcmcExpect 2 X μ t m l (outlierTrimmedSubsetErrP 2 X I.card) ≤
      (1 + ε) * inlierErrP 2 X I V_opt := by
  have hn : 0 < n := pos_of_isKSubsetProbDist hk hμ.isKSubsetProbDist
  exact (twoPassMcmcExpect_mono 2 X t m l hn hμ.nonneg
    (fun T ↦ outlierTrimmedSubsetErrP_le_inlierSubsetErrP 2 X T rfl)).trans
    (thm_multi_line_inlier X hk hε0 hε1 hlam0 hlam1 hμ I V_opt hV_opt hEq1 ht hl hm)

/-! ### End-to-End Two-Pass Exchange-Walk + Metropolis-Hastings Guarantees -/

/-- End-to-end two-pass $(1 + \varepsilon)$ $\ell_2$ subset selection guarantee combining Pass-1
volume-sampling exchange-walk initialization from any $k$-subset $S_0$ of positive simplex volume
with Pass-2 $m$-step MCMC sampling. -/
theorem thm_l2_algo_exchangeWalk {n d k t l m : ℕ} {ε : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1)
    {S₀ : Finset (Fin n)} (hS₀ : S₀ ∈ Finset.univ.powersetCard k) (hvol : 0 < simplexVol X S₀)
    (ht : 8 * (k : ℝ) / ε ≤ (t : ℝ))
    (hl : Real.log (2 * ((k : ℝ) + 2) / ε) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * Real.log (2 * ((k : ℝ) + 2) / ε) ^ 2 /
            (ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      twoPassMcmcExpect 2 X (volExchangeProb X k S₀ N) t m l (subsetErrP 2 X) ≤
        (1 + ε) * optSubspaceErrP 2 X k := by
  obtain ⟨N₀, hN₀⟩ := thm_l2_algo_pass1 X k hS₀ hvol
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hprob, hexpect, -⟩ := hN₀ N hN
  exact thm_l2_algo X hk hε0 hε1 hprob hexpect ht hl hm

private lemma multi_line_k_add_two_inlier_le {n d k t l m : ℕ} {ε lam : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {μ : Finset (Fin n) → ℝ} (hμ : IsKSubsetProbDist n k μ)
    (I : Finset (Fin n))
    (V_opt : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV_opt : Module.finrank ℝ V_opt ≤ k)
    (hinit : ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      ((k : ℝ) + 2) * errP 2 X V_opt)
    (hEq1 : lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt)
    (ht : 8 * (k : ℝ) / (ε * lam) ≤ (t : ℝ))
    (hl : Real.log (2 * ((k : ℝ) + 2) / (ε * lam)) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * Real.log (2 * ((k : ℝ) + 2) / (ε * lam)) ^ 2 /
            (lam * ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    twoPassMcmcExpect 2 X μ t m l (inlierSubsetErrP 2 X I) ≤
      (1 + ε) * inlierErrP 2 X I V_opt := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hel_pos : 0 < ε * lam := mul_pos hε0 hlam0
  have hel_le_eps : ε * lam ≤ ε := by nlinarith
  obtain ⟨-, hexp1_le4⟩ := exp_half_le_two_outlier
  let w : ℝ := 2 * ((k : ℝ) + 2) / (ε * lam)
  have hw_gt6 : 6 < w := by dsimp [w]; rw [lt_div_iff₀ hel_pos]; nlinarith
  have hlog_w_ge1 : 1 ≤ Real.log w := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have h8_le_w2 : 8 / ε ≤ w ^ 2 := by
    have h6_le_w : 6 / ε ≤ w :=
      (div_le_div_of_nonneg_left (by norm_num) hel_pos hel_le_eps).trans
        (div_le_div_of_nonneg_right (by linarith) hel_pos.le)
    have h8_le_36 : 8 / ε ≤ (6 / ε) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hε0 (pow_pos hε0 2)]; nlinarith
    exact h8_le_36.trans (pow_le_pow_left₀ (by positivity) h6_le_w 2)
  have hlog8_le : Real.log (8 / ε) ≤ 2 * Real.log w :=
    (Real.log_le_log (by positivity) h8_le_w2).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  have hlog8_pos : 0 < Real.log (8 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have heps_log : ε * Real.log (8 / ε) ≤ 2 * Real.log w ^ 2 := by
    have h1 := mul_le_mul hε1.le hlog8_le hlog8_pos.le zero_le_one; nlinarith
  have hbound : ((k : ℝ) + 2) * (ε * Real.log (8 / ε)) ≤ 12 * ((k : ℝ) * 1 * Real.log w ^ 2) := by
    have hmul := mul_le_mul (by linarith : (k : ℝ) + 2 ≤ 3 * (k : ℝ)) heps_log (by positivity)
      (by positivity)
    nlinarith
  obtain ⟨hkt, ht_pos, hl1, hm_gt1, hcoeff⟩ := outlier_doeblin_coeff_bound hk hε0 hε1 hlam0 hlam1
    zero_lt_one (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2) (by linarith : 1 < w) ht hl
    (by simpa [w] using hm) hbound
  exact twoPassMcmcExpect_inlier_le_of_init_bound X hkt ht_pos hl1 hm_gt1 hε0 hμ I V_opt hV_opt
    hEq1 hinit hcoeff

/-- End-to-end two-pass $(1 + \varepsilon)$ $\ell_2$ subspace approximation guarantee with
outliers combining Pass-1 volume-sampling exchange-walk initialization from any $k$-subset $S_0$
of positive simplex volume with Pass-2 $m$-step MCMC sampling. -/
theorem thm_multi_line_exchangeWalk {n d k t l m : ℕ} {ε lam : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {S₀ : Finset (Fin n)} (hS₀ : S₀ ∈ Finset.univ.powersetCard k) (hvol : 0 < simplexVol X S₀)
    (I : Finset (Fin n))
    (V_opt : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV_opt : Module.finrank ℝ V_opt ≤ k)
    (hEq1 : lam * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt)
    (ht : 8 * (k : ℝ) / (ε * lam) ≤ (t : ℝ))
    (hl : Real.log (2 * ((k : ℝ) + 2) / (ε * lam)) / Real.log (8 / ε) ≤ (l : ℝ))
    (hm : 1 + 128 * (k : ℝ) * Real.log (2 * ((k : ℝ) + 2) / (ε * lam)) ^ 2 /
            (lam * ε ^ 2 * Real.log (8 / ε)) ≤ (m : ℝ)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      twoPassMcmcExpect 2 X (volExchangeProb X k S₀ N) t m l
          (outlierTrimmedSubsetErrP 2 X I.card) ≤
        (1 + ε) * inlierErrP 2 X I V_opt := by
  obtain ⟨N₀, hN₀⟩ := exists_volExchangeProb_expect_le X k hS₀ hvol
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hprob := isKSubsetProbDist_volExchangeProb X hS₀ N
  have hn : 0 < n := pos_of_isKSubsetProbDist hk hprob
  have hinit : ∑ S ∈ Finset.univ.powersetCard k,
      volExchangeProb X k S₀ N S * subsetErrP 2 X S ≤ ((k : ℝ) + 2) * errP 2 X V_opt :=
    (hN₀ N hN).trans (mul_le_mul_of_nonneg_left (optSubspaceErrP_le_of_finrank_le 2 X hV_opt)
      (by positivity))
  exact (twoPassMcmcExpect_mono 2 X t m l hn hprob.nonneg
    (fun T ↦ outlierTrimmedSubsetErrP_le_inlierSubsetErrP 2 X T rfl)).trans
    (multi_line_k_add_two_inlier_le X hk hε0 hε1 hlam0 hlam1 hprob I V_opt hV_opt hinit hEq1 ht
      hl hm)

/-! ### Genuine Three-Dimensional Joint Non-Vacuity Witness -/

private noncomputable def witnessE (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun r : Fin 3 ↦ if r = j then (1 : ℝ) else 0)

private noncomputable def witnessCloud : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => witnessE 0
  | 1 => witnessE 1
  | 2 => (1 / 2 : ℝ) • witnessE 2
  | 3 => witnessE 0 + witnessE 1 + witnessE 2

private noncomputable def witnessSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {witnessE 0, witnessE 1}

private lemma witnessE_apply (j r : Fin 3) :
    (witnessE j).ofLp r = if r = j then 1 else 0 := rfl

private lemma norm_sq_fin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_witnessE (j : Fin 3) (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪witnessE j, u⟫ = u.ofLp j := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [witnessE_apply]

private lemma norm_witnessE (j : Fin 3) : ‖witnessE j‖ = 1 := by
  have hsq : ‖witnessE j‖ ^ 2 = 1 := by
    rw [norm_sq_fin3]
    fin_cases j <;> simp [witnessE_apply]
  have hn := norm_nonneg (witnessE j)
  nlinarith

private lemma coord2_zero_of_mem_witnessSubspace {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ witnessSubspace) : w.ofLp 2 = 0 := by
  dsimp [witnessSubspace] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · simp [witnessE_apply]
    · rw [Set.mem_singleton_iff.mp hx1]; simp [witnessE_apply]
  | zero => simp
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | smul a x _ ihx => simp [ihx]

private lemma pointSubspaceDist_witnessSubspace (x : EuclideanSpace ℝ (Fin 3)) :
    pointSubspaceDist x witnessSubspace = |x.ofLp 2| := by
  let v : EuclideanSpace ℝ (Fin 3) := x.ofLp 0 • witnessE 0 + x.ofLp 1 • witnessE 1
  have hv_mem : v ∈ witnessSubspace := by
    dsimp [v, witnessSubspace]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hsub_eq : x - v = x.ofLp 2 • witnessE 2 := by
    ext r
    fin_cases r <;> simp [v, witnessE_apply]
  have hle : pointSubspaceDist x witnessSubspace ≤ |x.ofLp 2| := by
    refine (pointSubspaceDist_le_norm_sub x hv_mem).trans_eq ?_
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, norm_witnessE, mul_one]
  have hge : |x.ofLp 2| ≤ pointSubspaceDist x witnessSubspace := by
    rw [pointSubspaceDist_def]
    refine (Metric.le_infDist ⟨0, witnessSubspace.zero_mem⟩).mpr fun w hw ↦ ?_
    rw [dist_eq_norm]
    have hcoord : |(x - w).ofLp 2| = |x.ofLp 2| := by
      simp [coord2_zero_of_mem_witnessSubspace hw]
    rw [← hcoord, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - w) 2
  exact le_antisymm hle hge

private lemma witness_simplexVol_and_finrank :
    ({0, 1} : Finset (Fin 4)) ∈ Finset.univ.powersetCard 2 ∧
      simplexVol witnessCloud ({0, 1} : Finset (Fin 4)) = 1 / 2 ∧
      Module.finrank ℝ witnessSubspace = 2 := by
  have hmem : ({0, 1} : Finset (Fin 4)) ∈ Finset.univ.powersetCard 2 := by decide
  let U₁ := subsetSpan witnessCloud {1}
  have hdist_e0_e1 : pointSubspaceDist (witnessCloud 0) U₁ = 1 := by
    have hle : pointSubspaceDist (witnessCloud 0) U₁ ≤ 1 :=
      (pointSubspaceDist_le_norm_sub (witnessCloud 0) U₁.zero_mem).trans_eq
        (by simp [witnessCloud, norm_witnessE])
    have hge : 1 ≤ pointSubspaceDist (witnessCloud 0) U₁ := by
      rw [pointSubspaceDist_def]
      refine (Metric.le_infDist ⟨0, U₁.zero_mem⟩).mpr fun w hw ↦ ?_
      dsimp [U₁] at hw; rw [subsetSpan_def] at hw
      have hw0 : w.ofLp 0 = 0 := by
        induction hw using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨j, hj, rfl⟩
          rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hj)]
          simp [witnessCloud, witnessE_apply]
        | zero => simp
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
        | smul _ _ _ ih1 => simp [ih1]
      rw [dist_eq_norm, ← show ‖(witnessCloud 0 - w).ofLp 0‖ = 1 by
        simp [witnessCloud, witnessE_apply, hw0]]
      exact PiLp.norm_apply_le (witnessCloud 0 - w) 0
    exact le_antisymm hle hge
  have hp1 : parallelotopeVol witnessCloud {1} = 1 := by
    rw [show ({1} : Finset (Fin 4)) = insert 1 ∅ from rfl,
      parallelotopeVol_insert witnessCloud ∅ (Finset.notMem_empty 1),
      parallelotopeVol_empty, one_mul, subsetSpan_empty, pointSubspaceDist_bot]
    simp [witnessCloud, norm_witnessE]
  have hp01 : parallelotopeVol witnessCloud {0, 1} = 1 := by
    rw [show ({0, 1} : Finset (Fin 4)) = insert 0 {1} from rfl,
      parallelotopeVol_insert witnessCloud {1} (by decide), hp1, hdist_e0_e1, mul_one]
  have hvol : simplexVol witnessCloud ({0, 1} : Finset (Fin 4)) = 1 / 2 := by
    rw [simplexVol_def, hp01, (Finset.mem_powersetCard.mp hmem).2]; norm_num
  have hspan_eq : subsetSpan witnessCloud ({0, 1} : Finset (Fin 4)) = witnessSubspace := by
    rw [subsetSpan_def, show witnessCloud '' (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) =
      {witnessE 0, witnessE 1} by ext y; simp [witnessCloud]]; rfl
  have hfinrank : Module.finrank ℝ witnessSubspace = 2 := by
    rw [← hspan_eq, finrank_subsetSpan_eq_card_of_simplexVol_pos witnessCloud (by linarith)]
    exact (Finset.mem_powersetCard.mp hmem).2
  exact ⟨hmem, hvol, hfinrank⟩

private lemma sum_fin4_012 (f : Fin 4 → ℝ) :
    ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), f i = f 0 + f 1 + f 2 := by
  have h0 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
  rw [show ({0, 1, 2} : Finset (Fin 4)) = insert 0 (insert 1 {2}) from rfl,
    Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton, add_assoc]

private lemma witness_errors_and_optimality :
    inlierErrP 2 witnessCloud ({0, 1, 2} : Finset (Fin 4)) witnessSubspace = 1 / 4 ∧
      errP 2 witnessCloud witnessSubspace = 5 / 4 ∧
      nearestInlierSet 2 witnessCloud 3 witnessSubspace = ({0, 1, 2} : Finset (Fin 4)) ∧
      (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ W ≤ 2 →
          (1 / 4 : ℝ) ≤ inlierErrP 2 witnessCloud ({0, 1, 2} : Finset (Fin 4)) W) ∧
      (1 / 4 : ℝ) ≤ optSubspaceErrP 2 witnessCloud 2 := by
  have hd0 : pointSubspaceDist (witnessCloud 0) witnessSubspace = 0 := by
    rw [pointSubspaceDist_witnessSubspace]; simp [witnessCloud, witnessE_apply]
  have hd1 : pointSubspaceDist (witnessCloud 1) witnessSubspace = 0 := by
    rw [pointSubspaceDist_witnessSubspace]; simp [witnessCloud, witnessE_apply]
  have hd2 : pointSubspaceDist (witnessCloud 2) witnessSubspace = 1 / 2 := by
    rw [pointSubspaceDist_witnessSubspace]; simp [witnessCloud, witnessE_apply]
  have hd3 : pointSubspaceDist (witnessCloud 3) witnessSubspace = 1 := by
    rw [pointSubspaceDist_witnessSubspace]; simp [witnessCloud, witnessE_apply]
  have hinlier :
      inlierErrP 2 witnessCloud ({0, 1, 2} : Finset (Fin 4)) witnessSubspace = 1 / 4 := by
    rw [inlierErrP_def, sum_fin4_012, hd0, hd1, hd2]
    norm_num
  have herr : errP 2 witnessCloud witnessSubspace = 5 / 4 := by
    rw [errP_def, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
    norm_num
  have hnearest :
      nearestInlierSet 2 witnessCloud 3 witnessSubspace = ({0, 1, 2} : Finset (Fin 4)) := by
    let N := nearestInlierSet 2 witnessCloud 3 witnessSubspace
    have hN_card : N.card = 3 :=
      card_nearestInlierSet 2 witnessCloud (by decide : 3 ≤ 4) witnessSubspace
    have hN_le : inlierErrP 2 witnessCloud N witnessSubspace ≤ 1 / 4 :=
      (inlierErrP_nearestInlierSet_le 2 witnessCloud witnessSubspace
        (by decide : ({0, 1, 2} : Finset (Fin 4)).card = 3)).trans_eq hinlier
    by_contra hne
    have h3_mem : (3 : Fin 4) ∈ N := by
      by_contra h3
      have hsub : N ⊆ ({0, 1, 2} : Finset (Fin 4)) := fun x hx ↦ by
        fin_cases x <;> simp_all
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hN_card]; decide))
    have h3_le : (1 : ℝ) ≤ inlierErrP 2 witnessCloud N witnessSubspace := by
      rw [inlierErrP_def]
      refine (show (1 : ℝ) = pointSubspaceDist (witnessCloud 3) witnessSubspace ^ (2 : ℝ) by
        rw [hd3]; norm_num).trans_le ?_
      exact Finset.single_le_sum
        (fun i _ ↦ Real.rpow_nonneg (pointSubspaceDist_nonneg (witnessCloud i) witnessSubspace) 2)
        h3_mem
    linarith
  have hW_lb : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ W ≤ 2 →
        (1 / 4 : ℝ) ≤ inlierErrP 2 witnessCloud ({0, 1, 2} : Finset (Fin 4)) W := by
    intro W hW
    have hsum_rank := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hsum_rank
    have horth_pos : 0 < Module.finrank ℝ ↥Wᗮ := by omega
    have horth_ne : Wᗮ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at horth_pos
      omega
    obtain ⟨z, hzW, hz0⟩ := (Submodule.ne_bot_iff Wᗮ).mp horth_ne
    let u : EuclideanSpace ℝ (Fin 3) := ‖z‖⁻¹ • z
    have huW : u ∈ Wᗮ := Wᗮ.smul_mem ‖z‖⁻¹ hzW
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 = 1 := by
      rw [← norm_sq_fin3, hu_norm]
      norm_num
    have hproj_lb : ∀ x : EuclideanSpace ℝ (Fin 3),
        ⟪x, u⟫ ^ 2 ≤ pointSubspaceDist x W ^ 2 := fun x ↦ by
      have horth_proj : ⟪(W.starProjection x : EuclideanSpace ℝ (Fin 3)), u⟫ = 0 :=
        W.inner_right_of_mem_orthogonal (W.starProjection_apply_mem x) huW
      have hinner_eq : ⟪x - (W.starProjection x : EuclideanSpace ℝ (Fin 3)), u⟫ = ⟪x, u⟫ := by
        rw [inner_sub_left, horth_proj, sub_zero]
      have habs : |⟪x, u⟫| ≤ pointSubspaceDist x W := by
        rw [← hinner_eq, pointSubspaceDist_eq_norm_sub_starProjection]
        exact (abs_real_inner_le_norm _ u).trans_eq (by rw [hu_norm, mul_one])
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (pointSubspaceDist_nonneg x W)])
    have h0_lb : u.ofLp 0 ^ 2 ≤ pointSubspaceDist (witnessCloud 0) W ^ 2 := by
      have h := hproj_lb (witnessCloud 0)
      rwa [show ⟪witnessCloud 0, u⟫ = u.ofLp 0 by simp [witnessCloud, inner_witnessE]] at h
    have h1_lb : u.ofLp 1 ^ 2 ≤ pointSubspaceDist (witnessCloud 1) W ^ 2 := by
      have h := hproj_lb (witnessCloud 1)
      rwa [show ⟪witnessCloud 1, u⟫ = u.ofLp 1 by simp [witnessCloud, inner_witnessE]] at h
    have h2_lb : (1 / 4 : ℝ) * u.ofLp 2 ^ 2 ≤ pointSubspaceDist (witnessCloud 2) W ^ 2 := by
      have h := hproj_lb (witnessCloud 2)
      rw [show ⟪witnessCloud 2, u⟫ = (1 / 2) * u.ofLp 2 by
        simp [witnessCloud, real_inner_smul_left, inner_witnessE]] at h
      linarith [show ((1 / 2 : ℝ) * u.ofLp 2) ^ 2 = (1 / 4) * u.ofLp 2 ^ 2 by ring]
    rw [inlierErrP_def, sum_fin4_012]
    simp only [Real.rpow_two]
    linarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  have hopt_lb : (1 / 4 : ℝ) ≤ optSubspaceErrP 2 witnessCloud 2 := by
    rw [optSubspaceErrP_def]
    refine le_csInf ⟨errP 2 witnessCloud ⊥, ⊥, by simp, rfl⟩ ?_
    rintro _ ⟨W, hW, rfl⟩
    exact (hW_lb W hW).trans (inlierErrP_le_errP 2 witnessCloud {0, 1, 2} W)
  exact ⟨hinlier, herr, hnearest, hW_lb, hopt_lb⟩

private lemma witness_log_param_bounds :
    (∀ M : ℝ, 0 < M → M ≤ 256 → Real.log M / Real.log 16 ≤ (2 : ℝ)) ∧
      (∀ C u : ℝ, 0 ≤ C → C ≤ 5120 → 1 ≤ u → u ≤ 256 →
        1 + C * Real.log u ^ 2 / Real.log 16 ≤ (100000 : ℝ)) := by
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have h2_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h16_exp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hp : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2_exp1 4
    have hexp4 : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hlog16_le4 : Real.log 16 ≤ 4 :=
    (Real.log_le_log (by norm_num) h16_exp4).trans_eq (Real.log_exp 4)
  have hlog256 : Real.log 256 = 2 * Real.log 16 := by
    rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
  refine ⟨fun M hM0 hM256 ↦ ?_, fun C u hC0 hC hu1 hu256 ↦ ?_⟩
  · rw [div_le_iff₀ hlog16_pos]
    exact (Real.log_le_log hM0 hM256).trans_eq hlog256
  · have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hlogu_le : Real.log u ≤ 2 * Real.log 16 :=
      (Real.log_le_log (by linarith) hu256).trans_eq hlog256
    have hdiv : Real.log u ^ 2 / Real.log 16 ≤ 16 := by
      rw [div_le_iff₀ hlog16_pos]; nlinarith
    rw [mul_div_assoc]
    nlinarith [div_nonneg (sq_nonneg (Real.log u)) hlog16_pos.le]

/-- Explicit three-dimensional four-point joint non-vacuity witness ($n = 4$, $d = 3$, $k = 2$)
simultaneously instantiating all hypotheses and conclusions of `thm_alpha_iterations`,
`thm_l2_algo_exchangeWalk`, `thm_multi_line`, and `thm_multi_line_exchangeWalk` on a single
non-degenerate point cloud with strictly positive optimal global and inlier $\ell_2$ errors. -/
theorem exists_twoPassMcmc_and_outliers_nonvacuous_witness :
    ∃ (X : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (I S₀ : Finset (Fin 4))
      (V_opt : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (t l m N₀ : ℕ),
      I.card = 3 ∧
      S₀ ∈ Finset.univ.powersetCard 2 ∧
      0 < simplexVol X S₀ ∧
      0 < volumeSamplingDenom 2 X 2 ∧
      IsAlphaApproxVolumeSampling 2 X 2 1 (exactVolumeSamplingProb 2 X 2) ∧
      Module.finrank ℝ V_opt = 2 ∧
      0 < inlierErrP 2 X I V_opt ∧
      0 < optSubspaceErrP 2 X 2 ∧
      nearestInlierSet 2 X I.card V_opt = I ∧
      (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ W ≤ 2 → inlierErrP 2 X I V_opt ≤ inlierErrP 2 X I W) ∧
      (1 / 5 : ℝ) * errP 2 X V_opt ≤ inlierErrP 2 X I V_opt ∧
      twoPassMcmcExpect 2 X (exactVolumeSamplingProb 2 X 2) t m l (subsetErrP 2 X) ≤
        (1 + (1 / 2 : ℝ)) * optSubspaceErrP 2 X 2 ∧
      twoPassMcmcExpect 2 X (exactVolumeSamplingProb 2 X 2) t m l
          (outlierTrimmedSubsetErrP 2 X I.card) ≤
        (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt ∧
      ∀ N ≥ N₀,
        twoPassMcmcExpect 2 X (volExchangeProb X 2 S₀ N) t m l (subsetErrP 2 X) ≤
          (1 + (1 / 2 : ℝ)) * optSubspaceErrP 2 X 2 ∧
        twoPassMcmcExpect 2 X (volExchangeProb X 2 S₀ N) t m l
            (outlierTrimmedSubsetErrP 2 X I.card) ≤
          (1 + (1 / 2 : ℝ)) * inlierErrP 2 X I V_opt := by
  obtain ⟨hS₀_mem, hS₀_vol_eq, hV_rank⟩ := witness_simplexVol_and_finrank
  obtain ⟨hinlier_eq, herr_eq, hnearest, hW_opt, hopt_lb⟩ := witness_errors_and_optimality
  obtain ⟨hlog_l, hlog_m⟩ := witness_log_param_bounds
  have hS₀_vol : 0 < simplexVol witnessCloud ({0, 1} : Finset (Fin 4)) := by linarith
  have hdenom : 0 < volumeSamplingDenom 2 witnessCloud 2 :=
    volumeSamplingDenom_pos_of_simplexVol_pos 2 witnessCloud hS₀_mem hS₀_vol
  have hμ : IsAlphaApproxVolumeSampling 2 witnessCloud 2 1
      (exactVolumeSamplingProb 2 witnessCloud 2) :=
    isAlphaApproxVolumeSampling_exactVolumeSamplingProb 2 witnessCloud 2 hdenom
  have hEq1 : (1 / 5 : ℝ) * errP 2 witnessCloud witnessSubspace ≤
      inlierErrP 2 witnessCloud ({0, 1, 2} : Finset (Fin 4)) witnessSubspace := by
    rw [herr_eq, hinlier_eq]; norm_num
  have hl_alpha : Real.log (2 * 1 * (((2 : ℕ) : ℝ) + 1) / (1 / 2 : ℝ)) /
      Real.log (8 / (1 / 2 : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) * 1 * (((2 : ℕ) : ℝ) + 1) / (1 / 2 : ℝ) = 12 by norm_num,
      show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]; push_cast
    exact hlog_l 12 (by norm_num) (by norm_num)
  have hm_alpha : 1 + 128 * (2 : ℕ) * 1 * Real.log (2 * 1 / (1 / 2 : ℝ)) ^ 2 /
      ((1 / 2 : ℝ) ^ 2 * Real.log (8 / (1 / 2 : ℝ))) ≤ (100000 : ℕ) := by
    rw [show (2 : ℝ) * 1 / (1 / 2 : ℝ) = 4 by norm_num,
      show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]; push_cast
    exact (show 1 + 128 * (2 : ℝ) * 1 * Real.log 4 ^ 2 / ((1 / 2 : ℝ) ^ 2 * Real.log 16) =
        1 + 1024 * Real.log 4 ^ 2 / Real.log 16 by ring).trans_le
      (hlog_m 1024 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl_ex : Real.log (2 * (((2 : ℕ) : ℝ) + 2) / (1 / 2 : ℝ)) /
      Real.log (8 / (1 / 2 : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) * (((2 : ℕ) : ℝ) + 2) / (1 / 2 : ℝ) = 16 by norm_num,
      show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]; push_cast
    exact hlog_l 16 (by norm_num) (by norm_num)
  have hm_ex : 1 + 128 * (2 : ℕ) * Real.log (2 * ((2 : ℕ) + 2) / (1 / 2 : ℝ)) ^ 2 /
      ((1 / 2 : ℝ) ^ 2 * Real.log (8 / (1 / 2 : ℝ))) ≤ (100000 : ℕ) := by
    rw [show (2 : ℝ) * (((2 : ℕ) : ℝ) + 2) / (1 / 2 : ℝ) = 16 by norm_num,
      show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]; push_cast
    exact (show 1 + 128 * (2 : ℝ) * Real.log 16 ^ 2 / ((1 / 2 : ℝ) ^ 2 * Real.log 16) =
        1 + 1024 * Real.log 16 ^ 2 / Real.log 16 by ring).trans_le
      (hlog_m 1024 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl_out : Real.log (2 * 1 * (((2 : ℕ) : ℝ) + 1) / ((1 / 2 : ℝ) * (1 / 5))) /
      Real.log (8 / (1 / 2 : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) * 1 * (((2 : ℕ) : ℝ) + 1) / ((1 / 2 : ℝ) * (1 / 5)) = 60 by norm_num,
      show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]; push_cast
    exact hlog_l 60 (by norm_num) (by norm_num)
  have hm_out : 1 + 128 * (2 : ℕ) * 1 * Real.log (2 * 1 / ((1 / 2 : ℝ) * (1 / 5))) ^ 2 /
      ((1 / 5 : ℝ) * (1 / 2 : ℝ) ^ 2 * Real.log (8 / (1 / 2 : ℝ))) ≤ (100000 : ℕ) := by
    rw [show (2 : ℝ) * 1 / ((1 / 2 : ℝ) * (1 / 5)) = 20 by norm_num,
      show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]; push_cast
    exact (show 1 + 128 * (2 : ℝ) * 1 * Real.log 20 ^ 2 /
        ((1 / 5 : ℝ) * (1 / 2 : ℝ) ^ 2 * Real.log 16) =
        1 + 5120 * Real.log 20 ^ 2 / Real.log 16 by ring).trans_le
      (hlog_m 5120 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl_out_ex : Real.log (2 * (((2 : ℕ) : ℝ) + 2) / ((1 / 2 : ℝ) * (1 / 5))) /
      Real.log (8 / (1 / 2 : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) * (((2 : ℕ) : ℝ) + 2) / ((1 / 2 : ℝ) * (1 / 5)) = 80 by norm_num,
      show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]; push_cast
    exact hlog_l 80 (by norm_num) (by norm_num)
  have hm_out_ex : 1 + 128 * (2 : ℕ) *
      Real.log (2 * ((2 : ℕ) + 2) / ((1 / 2 : ℝ) * (1 / 5))) ^ 2 /
      ((1 / 5 : ℝ) * (1 / 2 : ℝ) ^ 2 * Real.log (8 / (1 / 2 : ℝ))) ≤ (100000 : ℕ) := by
    rw [show (2 : ℝ) * (((2 : ℕ) : ℝ) + 2) / ((1 / 2 : ℝ) * (1 / 5)) = 80 by norm_num,
      show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]; push_cast
    exact (show 1 + 128 * (2 : ℝ) * Real.log 80 ^ 2 /
        ((1 / 5 : ℝ) * (1 / 2 : ℝ) ^ 2 * Real.log 16) =
        1 + 5120 * Real.log 80 ^ 2 / Real.log 16 by ring).trans_le
      (hlog_m 5120 80 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨N₁, hN₁⟩ := thm_l2_algo_exchangeWalk witnessCloud (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hS₀_mem hS₀_vol
    (by norm_num : 8 * ((2 : ℕ) : ℝ) / (1 / 2) ≤ (160 : ℕ)) hl_ex hm_ex
  obtain ⟨N₂, hN₂⟩ := thm_multi_line_exchangeWalk witnessCloud (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1) hS₀_mem hS₀_vol
    ({0, 1, 2} : Finset (Fin 4)) witnessSubspace hV_rank.le hEq1
    (by norm_num : 8 * ((2 : ℕ) : ℝ) / ((1 / 2) * (1 / 5)) ≤ (160 : ℕ)) hl_out_ex hm_out_ex
  refine ⟨witnessCloud, {0, 1, 2}, {0, 1}, witnessSubspace, 160, 2, 100000, max N₁ N₂,
    by decide, hS₀_mem, hS₀_vol, hdenom, hμ, hV_rank, by linarith, by linarith,
    by simpa [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide] using hnearest,
    fun W hW ↦ hinlier_eq.trans_le (hW_opt W hW), hEq1,
    thm_alpha_iterations witnessCloud (by decide : 0 < 2) (by norm_num) (by norm_num) hμ
      (by norm_num) hl_alpha hm_alpha,
    thm_multi_line witnessCloud (by decide : 0 < 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hμ {0, 1, 2} witnessSubspace hV_rank.le hEq1
      (by norm_num) hl_out hm_out,
    fun N hN ↦ ⟨hN₁ N (le_of_max_le_left hN), hN₂ N (le_of_max_le_right hN)⟩⟩

end Papers.arxiv_2103_11107
