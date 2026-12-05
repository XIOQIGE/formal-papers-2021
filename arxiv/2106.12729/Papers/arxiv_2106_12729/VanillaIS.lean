module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12729.MainBounds

/-!
# Vanilla IS Telescoping, Weighted-$\ell_p$ Lipschitz Bound, and Modulus Identities

Section 3.1 and Appendix C.1 of `arXiv:2106.12729v1`
(*Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman Operators*), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* Telescoping identity `saUpdateOp_vanillaIS_telescoping` (`appendix.tex:378-387`) and improved
  weighted-$\ell_p$ Lipschitz bound `saUpdateOp_vanillaIS_weightedLp_lipschitz`
  (`appendix.tex:391-398`), replacing $2 f(\gamma r_{\max})(\gamma r_{\max} + 1)$ with
  $(\gamma r_{\max})^n + 1$.
* Vanilla IS diagonal matrix, expected ratio, extremism, and contraction modulus identities
  (`main.tex:206`, `vanillaIS_omegaModulus_eq`).
* Shared weighted-$\ell_p$ norm comparison, Bochner integrability, mixing-rate stepsize, and
  $\ell_\infty$ $p$-tuning helpers used by `VanillaISResidual` and `VanillaISBounds`.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Shared norm, integrability, stepsize, and $p$-tuning helpers -/

section SharedHelpers

/-- For a probability distribution $\mu$ and $p \ge 1$, the weighted $\ell_p$-norm is bounded by
the $\ell_\infty$-norm. -/
lemma vanillaIS_weightedLpNorm_le_pi_norm {d : Type*} [Fintype d] {μ : d → ℝ}
    (hμ : IsProbDist μ) {p : ℝ} (hp : 1 ≤ p) (x : d → ℝ) :
    weightedLpNorm μ x (ENNReal.ofReal p) ≤ ‖x‖ :=
  (weightedLpNorm_mono_exponent hμ x (ENNReal.one_le_ofReal.mpr hp) le_top).trans
    ((weightedLpNorm_top_le_iff (norm_nonneg x)).mpr fun i _ ↦
      (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x i))

/-- Inverse weighted-$\ell_p$ to $\ell_\infty$ comparison using the minimal weight `μmin > 0`. -/
lemma vanillaIS_pi_norm_le_inv_mu_mul_weightedLpNorm {d : Type*} [Fintype d] {μ : d → ℝ}
    (hμ_nn : ∀ i : d, 0 ≤ μ i) {μmin : ℝ} (hμmin_pos : 0 < μmin) (hμmin_le : ∀ i, μmin ≤ μ i)
    {p : ℝ} (hp : 1 ≤ p) (x : d → ℝ) :
    ‖x‖ ≤ (1 / μmin ^ (1 / p)) * weightedLpNorm μ x (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := by linarith
  have hμp : 0 < μmin ^ (1 / p) := Real.rpow_pos_of_pos hμmin_pos (1 / p)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg zero_le_one hμp.le)
    (weightedLpNorm_nonneg hμ_nn x _))]
  intro i
  rw [Real.norm_eq_abs, weightedLpNorm_of_ne_zero_ne_top μ x
    (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  have h1 : μmin * |x i| ^ p ≤ ∑ j : d, μ j * |x j| ^ p :=
    (mul_le_mul_of_nonneg_right (hμmin_le i) (by positivity)).trans
      (Finset.single_le_sum (f := fun j ↦ μ j * |x j| ^ p)
        (fun j _ ↦ mul_nonneg (hμ_nn j) (by positivity)) (mem_univ i))
  have hr := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow hμmin_pos.le (by positivity), ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
  exact (show |x i| = (1 / μmin ^ (1 / p)) * (μmin ^ (1 / p) * |x i|) by
    field_simp [hμp.ne']).trans_le (mul_le_mul_of_nonneg_left hr (by positivity))

/-- Weighted $\ell_p$-norm bound for a vector supported on a single coordinate `i₀`. -/
lemma vanillaIS_weightedLpNorm_indicator_single_le {d : Type*} [Fintype d] {μ : d → ℝ}
    (hμ : IsProbDist μ) {p : ℝ} (hp : 1 ≤ p) (i₀ : d) {g : d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg0 : |g i₀| ≤ B) (hg_ne : ∀ i : d, i ≠ i₀ → g i = 0) :
    weightedLpNorm μ g (ENNReal.ofReal p) ≤ B := by
  classical
  have hp_pos : 0 < p := by linarith
  rw [weightedLpNorm_of_ne_zero_ne_top μ g (ENNReal.ofReal_ne_zero_iff.mpr hp_pos)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  have hsum_eq : ∑ i : d, μ i * |g i| ^ p = μ i₀ * |g i₀| ^ p := Finset.sum_eq_single i₀
    (fun i _ hi ↦ by simp [hg_ne i hi, Real.zero_rpow hp_pos.ne'])
    (fun h ↦ absurd (mem_univ i₀) h)
  have hsum_le : ∑ i : d, μ i * |g i| ^ p ≤ B ^ p := hsum_eq ▸ (mul_le_mul_of_nonneg_right
    (hμ.le_one i₀) (by positivity)).trans ((one_mul _).trans_le (Real.rpow_le_rpow (abs_nonneg _)
    hg0 hp_pos.le))
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ.nonneg i) (by positivity))
    hsum_le (by positivity)).trans_eq (by rw [← Real.rpow_mul hB, mul_one_div_cancel hp_pos.ne',
    Real.rpow_one])

/-- Triangle inequality for finite sums in `weightedLpNorm`. -/
lemma vanillaIS_weightedLpNorm_sum_le {ι d : Type*} [Fintype d] (s : Finset ι) {μ : d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (f : ι → d → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedLpNorm μ (∑ i ∈ s, f i) p ≤ ∑ i ∈ s, weightedLpNorm μ (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedLpNorm_zero]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (weightedLpNorm_add_le hμ _ _ hp).trans (add_le_add_right ih _)

/-- Minimum of a probability distribution on a nonempty finite type is at most `card d ⁻¹`. -/
lemma vanillaIS_mu_inf_le_inv_card {d : Type*} [Fintype d] [Nonempty d] {μ : d → ℝ}
    (hμ : IsProbDist μ) :
    Finset.univ.inf' Finset.univ_nonempty μ ≤ (Fintype.card d : ℝ)⁻¹ := by
  have hsum : (Fintype.card d : ℝ) * Finset.univ.inf' Finset.univ_nonempty μ ≤ 1 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.inf'_le μ (mem_univ i)).trans_eq hμ.sum_eq_one
  rw [← one_div]; exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)

/-- Lower bound `1 ≤ fSum n x` for `n ≥ 1` and `x ≥ 0`. -/
lemma vanillaIS_one_le_fSum {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ fSum n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [fSum_def, Finset.sum_range_succ', pow_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ pow_nonneg hx (i + 1))

/-- Identification of constant-stepsize `offPolicyTDAlg` iterates with `saIter` along
`windowProcess`. -/
lemma vanillaIS_offPolicyTDAlg_const_eq_saIter_window {S A Ω : Type*}
    (R c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℝ) (Q₀ : S × A → ℝ) (SA : ℕ → Ω → S × A)
    (k : ℕ) (ξ : Ω) :
    offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k =
      saIter (saUpdateOp R c ρ γ n) α Q₀ (fun j ↦ windowProcess SA n j ξ) k := by
  rw [offPolicyTDAlg_const_eq_saIter]
  exact congrArg (saIter _ α Q₀ · k) (funext fun j ↦ funext fun i ↦ (windowProcess_apply ..).symm)

/-- Integrability of `‖Q_k - xStar‖` and `‖Q_k - xStar‖^2` along a Markov chain trajectory. -/
lemma vanillaIS_integrable_norm_offPolicyTDAlg_sub {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℝ) (Q₀ xStar : S × A → ℝ) (k : ℕ) :
    Integrable (fun ξ ↦ ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k -
        xStar‖) Prob ∧ Integrable (fun ξ ↦
        ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k - xStar‖ ^ 2) Prob := by
  have hMC := isMarkovChain_windowProcess hP hπb hSA n
  simp_rw [vanillaIS_offPolicyTDAlg_const_eq_saIter_window R c ρ γ n α Q₀ SA k]
  have hsm : StronglyMeasurable (fun ξ ↦ ‖saIter (saUpdateOp R c ρ γ n) α Q₀
      (fun j ↦ windowProcess SA n j ξ) k - xStar‖) :=
    (((stronglyMeasurable_saIter hMC.adapted (saUpdateOp R c ρ γ n) α Q₀ k).mono
      ((windowFiltration ℱ n).le k)).sub stronglyMeasurable_const).norm
  have h2 : Integrable (fun ξ ↦ ‖saIter (saUpdateOp R c ρ γ n) α Q₀
      (fun j ↦ windowProcess SA n j ξ) k - xStar‖ ^ 2) Prob :=
    Integrable.mono' (integrable_sq_weightedLpNorm_saIter_sub (Prob := Prob) hMC.adapted
      (saUpdateOp R c ρ γ n) α Q₀ xStar (fun _ : S × A ↦ (1 : ℝ)) 2 k)
      (hsm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := vanillaIS_pi_norm_le_inv_mu_mul_weightedLpNorm
          (fun _ : S × A ↦ zero_le_one) zero_lt_one (fun _ ↦ le_rfl)
          (by norm_num : (1 : ℝ) ≤ 2)
          (saIter (saUpdateOp R c ρ γ n) α Q₀ (fun j ↦ windowProcess SA n j ω) k - xStar)
        rw [Real.one_rpow, div_one, one_mul] at h1; exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  exact ⟨Integrable.mono' (h2.add (integrable_const 1)) hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Pi.add_apply]; nlinarith [sq_nonneg
        (‖saIter (saUpdateOp R c ρ γ n) α Q₀ (fun j ↦ windowProcess SA n j ξ) k - xStar‖ - 1)]),
    h2⟩

/-- Pointwise integral bound converting $\mathbb{E}[\|Q_k - x^*\|_\infty^2]$ to
$\mu_{\min}^{-2/p} \mathbb{E}[\|Q_k - x^*\|_{\mu,p}^2]$. -/
lemma vanillaIS_integral_sq_norm_le_div_weightedLpNorm {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℝ) {μ : S × A → ℝ} (hμ : IsProbDist μ) {μmin : ℝ}
    (hμmin_pos : 0 < μmin) (hμmin_le : ∀ sa, μmin ≤ μ sa) {p : ℝ} (hp : 2 ≤ p)
    (Q₀ xStar : S × A → ℝ) (k : ℕ) :
    ∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k - xStar‖ ^ 2 ∂Prob ≤
      (1 / μmin ^ (2 / p)) * ∫ ξ, (weightedLpNorm μ (saIter (saUpdateOp R c ρ γ n) α Q₀
        (fun j ↦ windowProcess SA n j ξ) k - xStar) (ENNReal.ofReal p)) ^ 2 ∂Prob := by
  have hMC := isMarkovChain_windowProcess hP hπb hSA n
  have hint2 := (vanillaIS_integrable_norm_offPolicyTDAlg_sub hP R hπb hSA c ρ γ n α Q₀ xStar k).2
  simp_rw [vanillaIS_offPolicyTDAlg_const_eq_saIter_window R c ρ γ n α Q₀ SA k] at hint2 ⊢
  refine (integral_mono hint2 ((integrable_sq_weightedLpNorm_saIter_sub (Prob := Prob) hMC.adapted
    (saUpdateOp R c ρ γ n) α Q₀ xStar μ p k).const_mul _) fun ξ ↦ ?_).trans_eq
    (integral_const_mul _ _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (vanillaIS_pi_norm_le_inv_mu_mul_weightedLpNorm
    hμ.nonneg hμmin_pos hμmin_le (by linarith) _) 2).trans_eq ?_
  rw [mul_pow, div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hμmin_pos.le,
    show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring]

private lemma log_two_ge_half_v : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]

private lemma two_lt_exp_one_v : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp one_ne_zero]

private lemma exp_half_le_two_v : Real.exp (1 / 2 : ℝ) ≤ 2 :=
  (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mp
    (by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])

/-- Explicit constant stepsize choice satisfying `α * tauMix P πb α n ≤ B` from a logarithmic
state mixing-time rate `L > 0`. -/
lemma vanillaIS_stepsize_of_L_tauMix_le {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {πb : Matrix S A ℝ} {L : ℝ} (hL_pos : 0 < L)
    (hmix : ∀ δ > 0, (stateMixingTime P πb δ : ℝ) ≤ L * (max 0 (Real.log (1 / δ)) + 1))
    {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B) :
    let B₀ := min (1 / 2) B / ((L + 2) * (n : ℝ))
    let α := B₀ / (2 * Real.log (1 / B₀) + 2)
    0 < α ∧ α ≤ 1 ∧ α * (tauMix P πb α n : ℝ) ≤ B ∧
      (tauMix P πb α n : ℝ) ≤ (L + 2) * (n : ℝ) * (2 * Real.log (1 / B₀) + 2) := by
  intro B₀ α; set B' := min (1 / 2) B; let M := (L + 2) * (n : ℝ)
  have hB'_pos : 0 < B' := lt_min (by norm_num) hB; have hB'_le : B' ≤ 1 / 2 := min_le_left _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM_gt2 : 2 < M := by dsimp only [M]; nlinarith
  have hB₀_pos : 0 < B₀ := div_pos hB'_pos (by linarith)
  have hB₀_lt1 : B₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hy_pos : 0 < Real.log (1 / B₀) := Real.log_pos ((one_lt_div hB₀_pos).mpr hB₀_lt1)
  have hα_pos : 0 < α := div_pos hB₀_pos (by linarith)
  have hα_le1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hlog_inv_α : Real.log (1 / α) + 1 ≤ 2 * Real.log (1 / B₀) + 2 := by
    have hinv : 1 / α = (1 / B₀) * (2 * Real.log (1 / B₀) + 2) := by
      dsimp only [α]; field_simp [hB₀_pos.ne', show 2 * Real.log (1 / B₀) + 2 ≠ 0 by linarith]
    have hlog_b : Real.log (2 * Real.log (1 / B₀) + 2) ≤ Real.log (1 / B₀) + 1 :=
      (Real.log_le_log (by linarith) ((by ring : 2 * Real.log (1 / B₀) + 2 =
        2 * (Real.log (1 / B₀) + 1)).symm ▸ ((mul_le_mul two_lt_exp_one_v.le
        (Real.add_one_le_exp _) (by linarith) (by positivity)).trans_eq
        (by rw [Real.exp_add]; ring)))).trans_eq (Real.log_exp _)
    rw [hinv, Real.log_mul (one_div_ne_zero hB₀_pos.ne') (by linarith)]; linarith
  have hτ_le : (tauMix P πb α n : ℝ) ≤ M * (Real.log (1 / α) + 1) := by
    rw [tauMix_def]; push_cast
    have hlogα := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
    have hm := hmix α hα_pos; rw [max_eq_right hlogα] at hm
    have hLn := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL_pos.le hn1)
      (by linarith only [hlogα] : 0 ≤ Real.log (1 / α) + 1)
    nlinarith only [hm, hLn, hlogα, hn1, show M * (Real.log (1 / α) + 1) =
      L * (n : ℝ) * (Real.log (1 / α) + 1) + 2 * (n : ℝ) * (Real.log (1 / α) + 1) by
      dsimp only [M]; ring]
  have hτ_bound := hτ_le.trans (mul_le_mul_of_nonneg_left hlog_inv_α (by linarith))
  have hmul : α * (M * (2 * Real.log (1 / B₀) + 2)) = B' := by
    dsimp only [α]; field_simp [show 2 * Real.log (1 / B₀) + 2 ≠ 0 by linarith]
    dsimp only [B₀, M]; exact div_mul_cancel₀ _ (by linarith [hM_gt2])
  exact ⟨hα_pos, hα_le1, (mul_le_mul_of_nonneg_left hτ_bound hα_pos.le).trans
    (hmul.trans_le (min_le_right _ _)), hτ_bound⟩

/-- Tuning choice of $p \ge 2$ ($p = 2$ when `μmin = 1`, else $p = 4 \log(1/\mu_{\min})$) for
converting weighted-$\ell_p$ bounds into $\ell_\infty$ bounds. -/
lemma vanillaIS_linfty_tune_p {d ω μmin F : ℝ} (hω_pos : 0 < ω) (hω_le : ω ≤ 1) (hd1 : 1 ≤ d)
    (hμmin_pos : 0 < μmin) (hμmin_ub : μmin ≤ d⁻¹) (hμmin_lb : ω / (2 * d) ≤ μmin)
    (hF1 : 1 ≤ F) (hcase : μmin = 1 ∨ 2 ≤ d) :
    ∃ p : ℝ, 2 ≤ p ∧ 1 / μmin ^ (2 / p) ≤ 2 ∧
      (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2) ≤
        (1 / 2 : ℝ) * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2) ∧
      228 * p / μmin ^ (4 / p) ≤ 912 * Real.exp 1 * Real.log (2 * d / ω) := by
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) := log_two_ge_half_v.trans
    (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  rcases hcase with hμ1 | hd2
  · refine ⟨2, le_rfl, by rw [hμ1, Real.one_rpow]; norm_num, ?_, ?_⟩
    · rw [hμ1, Real.one_rpow, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith [hlog_ge] :
        (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (2 * d / ω)) (mul_nonneg hω_pos.le (sq_nonneg F))]
    · rw [hμ1, Real.one_rpow, div_one]; nlinarith only [two_lt_exp_one_v, hlog_ge]
  · have hhalf : μmin ≤ 1 / 2 :=
      hμmin_ub.trans ((inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith))
    have hlog_ge_μ : (1 / 2 : ℝ) ≤ Real.log (1 / μmin) := log_two_ge_half_v.trans
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hμmin_pos).mpr (by linarith) : 2 ≤ 1 / μmin))
    have hlog_neg : Real.log μmin = -Real.log (1 / μmin) := by rw [one_div, Real.log_inv, neg_neg]
    have hμ2 : μmin ^ (2 / (4 * Real.log (1 / μmin))) = Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hμmin_pos, hlog_neg]; congr 1
      field_simp [show Real.log (1 / μmin) ≠ 0 by linarith]; norm_num
    have hμ4 : μmin ^ (4 / (4 * Real.log (1 / μmin))) = Real.exp (-1) := by
      rw [Real.rpow_def_of_pos hμmin_pos, hlog_neg]; congr 1
      field_simp [show Real.log (1 / μmin) ≠ 0 by linarith]
    have hinv_2p : 1 / μmin ^ (2 / (4 * Real.log (1 / μmin))) ≤ 2 := by
      rw [hμ2, one_div, Real.exp_neg, inv_inv]; exact exp_half_le_two_v
    have hinv_μ : 1 / μmin ≤ 2 * d / ω := by
      rw [div_le_div_iff₀ hμmin_pos hω_pos]
      have := (div_le_iff₀ (by positivity : 0 < 2 * d)).mp hμmin_lb; nlinarith
    have hlog_le : Real.log (1 / μmin) ≤ Real.log (2 * d / ω) :=
      Real.log_le_log (by positivity) hinv_μ
    refine ⟨4 * Real.log (1 / μmin), by linarith, hinv_2p, ?_, ?_⟩
    · have hF_pos : 0 < F ^ 2 := by positivity
      have hden_pos : 0 < 2052 * (4 * Real.log (1 / μmin)) * F ^ 2 := by positivity
      have hlog_pos : 0 < Real.log (2 * d / ω) * F ^ 2 := by positivity
      have h1 : (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2) ≤
          (1 / 4 : ℝ) * ω / (2052 * (4 * Real.log (1 / μmin)) * F ^ 2) := by
        rw [div_le_div_iff₀ hlog_pos hden_pos]; nlinarith [mul_le_mul_of_nonneg_right
          (by linarith : 4 * Real.log (1 / μmin) ≤ 4 * Real.log (2 * d / ω))
          (mul_nonneg hω_pos.le hF_pos.le)]
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [(div_le_iff₀ (Real.rpow_pos_of_pos hμmin_pos _)).mp hinv_2p] :
          (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * μmin ^ (2 / (4 * Real.log (1 / μmin))))
        hω_pos.le) hden_pos.le)
    · rw [hμ4, Real.exp_neg, div_inv_eq_mul]
      exact (by ring : 228 * (4 * Real.log (1 / μmin)) * Real.exp 1 =
        912 * Real.exp 1 * Real.log (1 / μmin)) ▸ mul_le_mul_of_nonneg_left hlog_le (by positivity)

end SharedHelpers

/-! ### 2. Vanilla IS Telescoping and Weighted-$\ell_p$ Lipschitz Bound -/

section VanillaISTelescoping

/-- Telescoping identity for `saUpdateOp` when `c = ρ`: the $Q$-terms in the temporal-difference
sum telescope to the terminal discounted ratio product minus the initial iterate
(`appendix.tex:378-387`). -/
theorem saUpdateOp_vanillaIS_telescoping {S A : Type*} (R ρ : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (Q : S × A → ℝ) (y : Fin (n + 1) → S × A) (sa : S × A) :
    saUpdateOp R ρ ρ γ n Q y sa =
      (by classical exact if y 0 = sa then (1 : ℝ) else 0) *
        (∑ i : Fin n, γ ^ i.1 *
          (∏ j : Fin i.1, ρ (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
          R (y i.castSucc).1 (y i.castSucc).2) +
      (by classical exact if y 0 = sa then (1 : ℝ) else 0) * γ ^ n *
        (∏ j : Fin n, ρ (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
        Q (y (Fin.last n)) +
      (1 - by classical exact if y 0 = sa then (1 : ℝ) else 0) * Q sa := by
  classical
  let ind : ℝ := if y 0 = sa then 1 else 0
  let pfun : ℕ → ℝ := fun k ↦ if hk : k ≤ n then γ ^ k *
    (∏ j : Fin k, ρ (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) * Q (y ⟨k, by omega⟩)
    else 0
  have hp_val (k : ℕ) (hk : k ≤ n) : pfun k = γ ^ k * (∏ j : Fin k,
      ρ (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) * Q (y ⟨k, by omega⟩) := by
    dsimp only [pfun]; split_ifs; rfl
  have hsplit : (∑ i : Fin n, γ ^ i.1 *
      (∏ j : Fin i.1, ρ (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
      tdError R ρ γ (y i.castSucc) (y i.succ) Q) =
      (∑ i : Fin n, γ ^ i.1 *
        (∏ j : Fin i.1, ρ (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
        R (y i.castSucc).1 (y i.castSucc).2) + ∑ i ∈ Finset.range n, (pfun (i + 1) - pfun i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ pfun (i + 1) - pfun i), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_val i.1 (by omega), hp_val (i.1 + 1) (by omega), Fin.prod_univ_castSucc, pow_succ',
      show (⟨(Fin.last i.1).1 + 1, by omega⟩ : Fin (n + 1)) = i.succ from Fin.ext (by simp),
      show (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc from rfl,
      show (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = i.succ from rfl]
    simp_rw [show ∀ j : Fin i.1, (⟨j.castSucc.1 + 1, by omega⟩ : Fin (n + 1)) =
      ⟨j.1 + 1, by omega⟩ from fun _ ↦ rfl, tdError_def]; ring
  have htel : ∑ i ∈ Finset.range n, (pfun (i + 1) - pfun i) = pfun n - pfun 0 :=
    Finset.sum_range_sub pfun n
  have hp0 : pfun 0 = Q (y 0) := by rw [hp_val 0 (Nat.zero_le n)]; simp
  have hpn : pfun n = γ ^ n * (∏ j : Fin n,
      ρ (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) * Q (y (Fin.last n)) :=
    (hp_val n le_rfl).trans rfl
  rw [saUpdateOp_apply]
  change ind * (∑ i : Fin n, _) + Q sa = ind * (∑ i : Fin n, _) + ind * γ ^ n *
    (∏ j : Fin n, _) * Q (y (Fin.last n)) + (1 - ind) * Q sa
  rw [hsplit, htel, hp0, hpn]; dsimp only [ind]; split_ifs with hy <;> [rw [hy]; skip] <;> ring

/-- Specialization of `saUpdateOp_vanillaIS_telescoping` to `vanillaISC π πb`. -/
theorem saUpdateOp_vanillaIS_telescoping_apply {S A : Type*} (R : S → A → ℝ)
    (π πb : Matrix S A ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) (y : Fin (n + 1) → S × A)
    (sa : S × A) :
    saUpdateOp R (vanillaISC π πb) (vanillaISC π πb) γ n Q y sa =
      (by classical exact if y 0 = sa then (1 : ℝ) else 0) *
        (∑ i : Fin n, γ ^ i.1 *
          (∏ j : Fin i.1, vanillaISC π πb
            (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
          R (y i.castSucc).1 (y i.castSucc).2) +
      (by classical exact if y 0 = sa then (1 : ℝ) else 0) * γ ^ n *
        (∏ j : Fin n, vanillaISC π πb
          (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) * Q (y (Fin.last n)) +
      (1 - by classical exact if y 0 = sa then (1 : ℝ) else 0) * Q sa :=
  saUpdateOp_vanillaIS_telescoping R (vanillaISC π πb) γ n Q y sa

/-- Improved weighted-$\ell_p$ Lipschitz bound for Vanilla IS (and any `c = ρ`) obtained by
telescoping (`appendix.tex:391-398`), replacing `2 * f(γ rmax) * (γ rmax + 1)` with
`(γ rmax)^n + 1`. -/
theorem saUpdateOp_vanillaIS_weightedLp_lipschitz {S A : Type*} [Fintype S] [Fintype A]
    (R : S → A → ℝ) {ρ : S → A → ℝ} (hρ_nn : ∀ s a, 0 ≤ ρ s a) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (n : ℕ) {μ : S × A → ℝ} (hμ : IsProbDist μ) {μmin : ℝ} (hμmin_pos : 0 < μmin)
    (hμmin_le : ∀ sa : S × A, μmin ≤ μ sa) {p : ℝ} (hp : 1 ≤ p)
    {rhomax : ℝ} (hrhomax : ∀ s a, ρ s a ≤ rhomax) (Q₁ Q₂ : S × A → ℝ)
    (y : Fin (n + 1) → S × A) :
    weightedLpNorm μ (saUpdateOp R ρ ρ γ n Q₁ y - saUpdateOp R ρ ρ γ n Q₂ y)
      (ENNReal.ofReal p) ≤ (((γ * rhomax) ^ n + 1) / μmin ^ (1 / p)) *
        weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p) := by
  classical
  have hrm_nn : 0 ≤ rhomax := (hρ_nn (y 0).1 (y 0).2).trans (hrhomax (y 0).1 (y 0).2)
  let c₀ := γ ^ n * ∏ j : Fin n, ρ (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2
  let D := Q₁ - Q₂
  let g : S × A → ℝ := fun sa ↦ (if y 0 = sa then (1 : ℝ) else 0) * c₀ * D (y (Fin.last n))
  let h : S × A → ℝ := fun sa ↦ (1 - if y 0 = sa then (1 : ℝ) else 0) * D sa
  have hdiff : saUpdateOp R ρ ρ γ n Q₁ y - saUpdateOp R ρ ρ γ n Q₂ y = g + h := by
    ext sa; rw [Pi.sub_apply, saUpdateOp_vanillaIS_telescoping,
      saUpdateOp_vanillaIS_telescoping, Pi.add_apply]
    by_cases hy : y 0 = sa
    · simp [g, h, D, c₀, hy]; ring
    · simp [g, h, D, c₀, hy]
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg (pow_nonneg hγ₀ n) (Finset.prod_nonneg fun _ _ ↦ hρ_nn _ _)
  have hc₀_le : c₀ ≤ (γ * rhomax) ^ n := (mul_pow γ rhomax n).symm ▸ mul_le_mul_of_nonneg_left
    ((Finset.prod_le_prod₀ (fun _ _ ↦ hρ_nn _ _) (fun _ _ ↦ hrhomax _ _)).trans_eq
      (by simp [Finset.prod_const])) (pow_nonneg hγ₀ n)
  have hg_le : weightedLpNorm μ g (ENNReal.ofReal p) ≤
      ((γ * rhomax) ^ n / μmin ^ (1 / p)) * weightedLpNorm μ D (ENNReal.ofReal p) :=
    ((vanillaIS_weightedLpNorm_indicator_single_le hμ hp (y 0) (B := (γ * rhomax) ^ n * ‖D‖)
      (by positivity) (by
        dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, abs_mul,
          abs_of_nonneg hc₀_nn]
        exact mul_le_mul hc₀_le ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm D _))
          (abs_nonneg _) (by positivity))
      (fun sa hsa ↦ by
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsa.symm, zero_mul, zero_mul])).trans
      (mul_le_mul_of_nonneg_left (vanillaIS_pi_norm_le_inv_mu_mul_weightedLpNorm hμ.nonneg
        hμmin_pos hμmin_le hp D) (by positivity))).trans_eq (by ring)
  have hh_le : weightedLpNorm μ h (ENNReal.ofReal p) ≤
      (1 / μmin ^ (1 / p)) * weightedLpNorm μ D (ENNReal.ofReal p) := by
    have hp_pos : 0 < p := by linarith
    have hp0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
    have hh_D : weightedLpNorm μ h (ENNReal.ofReal p) ≤ weightedLpNorm μ D (ENNReal.ofReal p) := by
      rw [weightedLpNorm_of_ne_zero_ne_top _ _ hp0 ENNReal.ofReal_ne_top,
        weightedLpNorm_of_ne_zero_ne_top _ _ hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
        hp_pos.le]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hμ.nonneg sa)
        (by positivity)) (Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (by dsimp only [h]; split_ifs <;> simp) hp_pos.le)
        (hμ.nonneg sa)) (by positivity)
    exact hh_D.trans (le_mul_of_one_le_left (weightedLpNorm_nonneg hμ.nonneg _ _)
      ((one_le_div (Real.rpow_pos_of_pos hμmin_pos _)).mpr ((Real.rpow_le_rpow hμmin_pos.le
        ((hμmin_le (y 0)).trans (hμ.le_one (y 0))) (by positivity)).trans_eq (Real.one_rpow _))))
  have htri := weightedLpNorm_add_le hμ.nonneg g h (p := ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.mpr hp)
  rw [hdiff]; linarith [show (((γ * rhomax) ^ n + 1) / μmin ^ (1 / p)) *
    weightedLpNorm μ D (ENNReal.ofReal p) = ((γ * rhomax) ^ n / μmin ^ (1 / p)) *
    weightedLpNorm μ D (ENNReal.ofReal p) + (1 / μmin ^ (1 / p)) *
    weightedLpNorm μ D (ENNReal.ofReal p) by ring]

/-- Specialization of `saUpdateOp_vanillaIS_weightedLp_lipschitz` to `vanillaISC π πb` and
`ratioMax (vanillaISC π πb)`. -/
theorem saUpdateOp_vanillaIS_weightedLp_lipschitz_ratioMax {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (R : S → A → ℝ) {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hπb : ∀ s a, 0 ≤ πb s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (n : ℕ) {μ : S × A → ℝ} (hμ : IsProbDist μ)
    {μmin : ℝ} (hμmin_pos : 0 < μmin) (hμmin_le : ∀ sa : S × A, μmin ≤ μ sa) {p : ℝ}
    (hp : 1 ≤ p) (Q₁ Q₂ : S × A → ℝ) (y : Fin (n + 1) → S × A) :
    weightedLpNorm μ (saUpdateOp R (vanillaISC π πb) (vanillaISC π πb) γ n Q₁ y -
        saUpdateOp R (vanillaISC π πb) (vanillaISC π πb) γ n Q₂ y) (ENNReal.ofReal p) ≤
      (((γ * ratioMax (vanillaISC π πb)) ^ n + 1) / μmin ^ (1 / p)) *
        weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p) :=
  saUpdateOp_vanillaIS_weightedLp_lipschitz R
    (fun s a ↦ by rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb s a))
    hγ₀ n hμ hμmin_pos hμmin_le hp (le_ratioMax (vanillaISC π πb)) Q₁ Q₂ y

end VanillaISTelescoping

/-! ### 3. Vanilla IS Ratio, Modulus, and Fixed-Point Identities -/

section VanillaISModulus

/-- Entrywise importance-ratio identity `D_{vanillaISC π πb}(s) = 1`. -/
lemma dVec_vanillaISC {S A : Type*} [Fintype A] {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hπb_pos : ∀ s a, 0 < πb s a) (s : S) : dVec πb (vanillaISC π πb) s = 1 := by
  rw [dVec_apply]; simp_rw [vanillaISC_apply, mul_div_cancel₀ _ (hπb_pos s _).ne']
  exact hπ.row_sum s

/-- Diagonal matrix `dMat πb (vanillaISC π πb) = 1`. -/
lemma dMat_vanillaISC {S A : Type*} [Fintype A] [DecidableEq S] [DecidableEq A]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb_pos : ∀ s a, 0 < πb s a) :
    dMat πb (vanillaISC π πb) = 1 := by
  ext u v; rw [dMat_apply, Matrix.one_apply]
  split_ifs with huv <;> [rw [dVec_vanillaISC hπ hπb_pos]; rfl]

/-- Maximal statewise expected ratio `dMax πb (vanillaISC π πb) = 1`. -/
lemma dMax_vanillaISC {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb_pos : ∀ s a, 0 < πb s a) :
    dMax πb (vanillaISC π πb) = 1 :=
  le_antisymm (dMax_le_iff.mpr fun s ↦ (dVec_vanillaISC hπ hπb_pos s).le)
    ((dVec_vanillaISC hπ hπb_pos (Classical.arbitrary S)).symm.trans_le (dVec_le_dMax _ _ _))

/-- Minimal statewise expected ratio `dMin πb (vanillaISC π πb) = 1`. -/
lemma dMin_vanillaISC {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb_pos : ∀ s a, 0 < πb s a) :
    dMin πb (vanillaISC π πb) = 1 :=
  le_antisymm ((dMin_le_dVec _ _ (Classical.arbitrary S)).trans (dVec_vanillaISC hπ hπb_pos _).le)
    (le_dMin_iff.mpr fun s ↦ (dVec_vanillaISC hπ hπb_pos s).ge)

/-- Nonnegativity predicate `IsImportanceRatios (vanillaISC π πb) (vanillaISC π πb)`. -/
lemma isImportanceRatios_vanillaISC {S A : Type*} {π πb : Matrix S A ℝ}
    (hπ : ∀ s a, 0 ≤ π s a) (hπb : ∀ s a, 0 ≤ πb s a) :
    IsImportanceRatios (vanillaISC π πb) (vanillaISC π πb) :=
  isImportanceRatios_iff.mpr
    ⟨fun s a ↦ by rw [vanillaISC_apply]; exact div_nonneg (hπ s a) (hπb s a),
     fun s a ↦ by rw [vanillaISC_apply]; exact div_nonneg (hπ s a) (hπb s a)⟩

/-- Lower bound `1 ≤ ratioMax (vanillaISC π πb)` (`r_max ≥ 1`). -/
lemma one_le_ratioMax_vanillaISC {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) : 1 ≤ ratioMax (vanillaISC π πb) :=
  (dMax_vanillaISC hπ hπb_pos).symm.trans_le (dMax_le_ratioMax hπb _)

/-- Upper bound `ratioMin (vanillaISC π πb) ≤ 1` (`r_min ≤ 1`). -/
lemma ratioMin_vanillaISC_le_one {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) : ratioMin (vanillaISC π πb) ≤ 1 := by
  let s₀ := Classical.arbitrary S
  calc ratioMin (vanillaISC π πb) = ∑ a : A, πb s₀ a * ratioMin (vanillaISC π πb) := by
        rw [← Finset.sum_mul, hπb.row_sum s₀, one_mul]
    _ ≤ ∑ a : A, πb s₀ a * vanillaISC π πb s₀ a := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (ratioMin_le _ s₀ a) (hπb.nonneg s₀ a)
    _ = 1 := (dVec_apply _ _ _).symm.trans (dVec_vanillaISC hπ hπb_pos s₀)

/-- Exact Vanilla IS scaling, modulus, and fixed-point identities (`co:VanillaIS` setup,
`main.tex:206`). -/
theorem vanillaIS_omegaModulus_eq {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb_pos : ∀ s a, 0 < πb s a)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    dMat πb (vanillaISC π πb) = 1 ∧ dMax πb (vanillaISC π πb) = 1 ∧
      dMin πb (vanillaISC π πb) = 1 ∧
      omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n = kSAMin P πb * (1 - γ ^ n) ∧
      bellmanTargetFixedPoint P R πb (vanillaISC π πb) γ = valueFunction P R π γ := by
  have hdMax := dMax_vanillaISC hπ hπb_pos; have hdMin := dMin_vanillaISC hπ hπb_pos
  exact ⟨dMat_vanillaISC hπ hπb_pos, hdMax, hdMin, by rw [omegaModulus_def, hdMin, hdMax, mul_one,
      fSum_eq_div n hγ.2.ne, mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hγ.2).ne'],
    bellmanTargetFixedPoint_eq_valueFunction_of_vanillaISC P R π πb γ fun s a ↦ (hπb_pos s a).ne'⟩

end VanillaISModulus

end Papers.arxiv_2106_12729

end
