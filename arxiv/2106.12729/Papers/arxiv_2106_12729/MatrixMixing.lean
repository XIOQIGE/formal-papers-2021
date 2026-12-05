module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2106_12729.Defs

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit

/-!
# Geometric Mixing and Weighted $\ell_p$ Substochastic Matrix Contraction

Quantitative geometric total-variation mixing of the ergodic behavior Markov chain and weighted
$\ell_p$-norm contraction results for substochastic matrices with positive modulus from
`arXiv:2106.12729v1` (*Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman
Operators*).

## Main declarations

* `Papers.arxiv_2106_12729.exists_geometric_tv_mixing_of_isBehaviorErgodic`: geometric total
  variation mixing $\max_s \|P_{\pi_b}^k(s, \cdot) - \kappa_S\|_{\mathrm{TV}} \le C \sigma^k$
  for all $k \ge 0$ under `IsBehaviorErgodic`.
* `Papers.arxiv_2106_12729.maxTvDist_stateMixingTime_le`: mixing-time threshold attainment
  $d_{\mathrm{TV}}(t_\delta(\mathcal{MC}_S)) \le \delta$ for $\delta > 0$.
* `Papers.arxiv_2106_12729.stateMixingTime_le_log`,
  `Papers.arxiv_2106_12729.stateMixingTime_le_log_of_pos`: logarithmic mixing-time upper
  bounds $t_\delta(\mathcal{MC}_S) \le L (\log(1 / \delta) + 1)$ for $\delta \in (0, 1]$ and
  $t_\delta(\mathcal{MC}_S) \le L (\max(0, \log(1 / \delta)) + 1)$ for all $\delta > 0$ with
  uniform $L > 0$.
* `Papers.arxiv_2106_12729.linfty_opNorm_eq_sup'_of_nonneg`,
  `Papers.arxiv_2106_12729.linfty_opNorm_le_of_isSubstochasticWithModulus`,
  `Papers.arxiv_2106_12729.linfty_norm_mulVec_le_of_isSubstochasticWithModulus`:
  $\ell_\infty$ operator-norm bound $\|M\|_\infty \le 1 - \beta$ for substochastic matrices with
  modulus $\beta$.
* `Papers.arxiv_2106_12729.weightedLpNorm_mulVec_le_weightedLpOpNorm_mul`: vector action bound
  $\|M x\|_{\mu, p} \le \|M\|_{\mu, p} \|x\|_{\mu, p}$ for strictly positive weights $\mu$.
* `Papers.arxiv_2106_12729.matrix_contraction_general`,
  `Papers.arxiv_2106_12729.matrix_contraction_general_mulVec`,
  `Papers.arxiv_2106_12729.matrix_contraction_general_uniform`,
  `Papers.arxiv_2106_12729.matrix_contraction_irreducible`,
  `Papers.arxiv_2106_12729.matrix_contraction_irreducible_mulVec`: Proposition 3 weighted
  $\ell_p$-norm contraction bounds for substochastic matrices with modulus $\beta \in (0, 1)$
  (both general $\theta \in (0, 1)$ and irreducible $\theta = 1$).

## Source correspondence

Corresponds to `main.tex` and `appendix.tex`
(`arXiv:2106.12729v1`):
* Section 2.1 (`\label{as:MC}`, `main.tex:89`):
  `exists_geometric_tv_mixing_of_isBehaviorErgodic`.
* Section 2.5 (`\label{subsec:sa_bound}`, `main.tex:180`):
  `maxTvDist_stateMixingTime_le`, `stateMixingTime_le_log`, `stateMixingTime_le_log_of_pos`.
* Section 2.4 (`main.tex:162-164` Remark):
  `linfty_opNorm_eq_sup'_of_nonneg`, `linfty_opNorm_le_of_isSubstochasticWithModulus`,
  `linfty_norm_mulVec_le_of_isSubstochasticWithModulus`.
* Section 2.4 (`\label{prop:matrix_contraction}`, `main.tex:170-172`, `appendix.tex:120-148`):
  `matrix_contraction_general`, `matrix_contraction_general_mulVec`,
  `matrix_contraction_general_uniform`, `matrix_contraction_irreducible`,
  `matrix_contraction_irreducible_mulVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix NNReal ENNReal Matrix.Norms.Operator
open Filter Finset Matrix ProbabilityTheory

/-! ### 1. Geometric TV mixing of the behavior Markov chain -/

section BehaviorMixing

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]

private lemma maxTvDist_zero_le_one (Amat : Matrix S S ℝ) {κ : S → ℝ} (hκ : IsProbDist κ) :
    Amat.maxTvDist κ 0 ≤ 1 := by
  rw [Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun s _ ↦ ?_
  have hrow : IsProbDist ((Amat ^ 0) s) := by
    rw [pow_zero]
    have h1 : ((1 : Matrix S S ℝ) s) = Pi.single s (1 : ℝ) := by
      ext s'
      rw [Matrix.one_apply, Pi.single_apply]
      by_cases h : s = s' <;> simp [h, eq_comm]
    rw [h1]
    exact isProbDist_pi_single s
  exact tvDistVec_le_one hrow hκ

/-- Geometric total-variation mixing of the state Markov chain induced by an ergodic behavior
policy: there exist $C > 0$ and $\sigma \in (0, 1)$ such that
$\max_{\nu \in \Delta^{|\mathcal{S}|}} \|\nu P_{\pi_b}^k - \kappa_S\|_{\mathrm{TV}} \le
C \sigma^k$ for all $k \ge 0$. -/
theorem exists_geometric_tv_mixing_of_isBehaviorErgodic {P : S → A → S → ℝ}
    {πb : Matrix S A ℝ} (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) :
    ∃ C > 0, ∃ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      (mdpPolicyTransitionMatrix P πb).maxTvDist (behaviorStateStationary P πb) k ≤
        C * σ ^ k := by
  set M := mdpPolicyTransitionMatrix P πb
  set κ := behaviorStateStationary P πb
  have hM_stoch : IsStochasticMatrix M := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπb
  have hM_mem : M ∈ Matrix.rowStochastic ℝ S := mdpPolicyTransitionMatrix_mem_rowStochastic hP hπb
  have hκ_prob : IsProbDist κ := isProbDist_behaviorStateStationary hP hπb hErg
  have hκ_stat : IsStationaryMeasure M κ :=
    isStationaryMeasure_behaviorStateStationary hP hπb hErg
  have hκ_pos : ∀ s : S, 0 < κ s := behaviorStateStationary_pos hP hπb hErg
  have hr_one : M.perronRoot = 1 := Matrix.perronRoot_eq_one_of_mem_rowStochastic hM_mem
  obtain ⟨r, _, hr_eq, v, w, hv, hw, hwv, σ, hσ, C₀, hC₀, hAv, hAw, _, _, _, _, hexp, _⟩ :=
    hErg.isPrimitive.exists_perronProjection_exp_bound
  have hr1 : r = 1 := hr_eq.trans hr_one
  have hM1 : M *ᵥ (fun _ : S ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
    ext s; simp [Matrix.mulVec, dotProduct, hM_stoch.row_sum s]
  have hMκ : Mᵀ *ᵥ κ = (1 : ℝ) • κ := by
    rw [Matrix.mulVec_transpose, one_smul]
    exact (isStationaryMeasure_iff M κ).mp hκ_stat
  have hκ1 : κ ⬝ᵥ (fun _ : S ↦ (1 : ℝ)) = 1 := by simp [dotProduct, hκ_prob.sum_eq_one]
  have hproj : Matrix.vecMulVec v w = Matrix.vecMulVec (fun _ : S ↦ (1 : ℝ)) κ :=
    (hErg.isIrreducible.vecMulVec_eq_perronProjection hv hw hAv hAw hwv).trans
      (hErg.isIrreducible.vecMulVec_eq_perronProjection
        (fun _ ↦ zero_lt_one) hκ_pos hM1 hMκ hκ1).symm
  let C : ℝ := max 1 ((Fintype.card S : ℝ) * C₀ / 2)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), σ, hσ, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, mul_one]
    exact (maxTvDist_zero_le_one M hκ_prob).trans (le_max_left _ _)
  · rw [Matrix.maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun s _ ↦ ?_
    have hentry := (hexp k hk).2
    have hsum : ∑ s' : S, |(M ^ k) s s' - κ s'| ≤ (Fintype.card S : ℝ) * (C₀ * σ ^ k) := by
      calc ∑ s' : S, |(M ^ k) s s' - κ s'|
          ≤ ∑ _s' : S, C₀ * σ ^ k := Finset.sum_le_sum fun s' _ ↦ by
            have hs' := hentry s s'
            rw [hr1, inv_one, one_smul, hproj, Matrix.vecMulVec_apply, one_mul] at hs'
            exact hs'
        _ = (Fintype.card S : ℝ) * (C₀ * σ ^ k) := by simp [Finset.sum_const, nsmul_eq_mul]
    have htv : tvDistVec ((M ^ k) s) κ ≤ ((Fintype.card S : ℝ) * C₀ / 2) * σ ^ k := by
      rw [tvDistVec_apply]
      calc (1 / 2 : ℝ) * ∑ s' : S, |(M ^ k) s s' - κ s'|
          ≤ (1 / 2 : ℝ) * ((Fintype.card S : ℝ) * (C₀ * σ ^ k)) :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = ((Fintype.card S : ℝ) * C₀ / 2) * σ ^ k := by ring
    exact htv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hσ.1.le k))

/-- Mixing-time attainment for the ergodic behavior state chain: for any $\delta > 0$,
$\max_{\nu} \|\nu P_{\pi_b}^{t_\delta(\mathcal{MC}_S)} - \kappa_S\|_{\mathrm{TV}} \le \delta$. -/
theorem maxTvDist_stateMixingTime_le {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {δ : ℝ} (hδ : 0 < δ) :
    (mdpPolicyTransitionMatrix P πb).maxTvDist (behaviorStateStationary P πb)
      (stateMixingTime P πb δ) ≤ δ := by
  rw [stateMixingTime_def]
  exact hErg.isPrimitive.maxTvDist_mixingTime_le
    (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπb)
    (isStationaryMeasure_behaviorStateStationary hP hπb hErg)
    (isProbDist_behaviorStateStationary hP hπb hErg) hδ

/-- Logarithmic upper bound on the behavior-chain mixing time for $\delta \in (0, 1]$: there
exists $L > 0$ (depending only on the geometric mixing parameters $C, \sigma$) such that
$t_\delta(\mathcal{MC}_S) \le L (\log(1 / \delta) + 1)$ for all $\delta \in (0, 1]$. -/
theorem stateMixingTime_le_log {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) :
    ∃ L > 0, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      (stateMixingTime P πb δ : ℝ) ≤ L * (Real.log (1 / δ) + 1) := by
  obtain ⟨C, hC, σ, ⟨hσ0, hσ1⟩, hmix⟩ :=
    exists_geometric_tv_mixing_of_isBehaviorErgodic hP hπb hErg
  have hrate_pos : 0 < -Real.log σ := neg_pos.mpr (Real.log_neg hσ0 hσ1)
  let L : ℝ := max 1 (max 0 (Real.log C) / (-Real.log σ) + 1 + 1 / (-Real.log σ))
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun δ ⟨hδ0, hδ1⟩ ↦ ?_⟩
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  by_cases hCδ : C ≤ δ
  · have hmix0 : (mdpPolicyTransitionMatrix P πb).maxTvDist
        (behaviorStateStationary P πb) 0 ≤ δ := by
      have h0 := hmix 0
      rw [pow_zero, mul_one] at h0
      exact h0.trans hCδ
    have htm : stateMixingTime P πb δ = 0 := Nat.eq_zero_of_le_zero
      (by rw [stateMixingTime_def]; exact Matrix.mixingTime_le_of_le hmix0)
    rw [htm, Nat.cast_zero]
    positivity
  · push Not at hCδ
    have hx_pos : 0 < Real.log (C / δ) / (-Real.log σ) :=
      div_pos (Real.log_pos ((one_lt_div hδ0).mpr hCδ)) hrate_pos
    let k : ℕ := Nat.ceil (Real.log (C / δ) / (-Real.log σ))
    have hk_lt : (k : ℝ) < Real.log (C / δ) / (-Real.log σ) + 1 :=
      Nat.ceil_lt_add_one hx_pos.le
    have hk_mul : Real.log (C / δ) ≤ (k : ℝ) * (-Real.log σ) :=
      (div_le_iff₀ hrate_pos).mp (Nat.le_ceil _)
    have hσ_pow : σ ^ k ≤ δ / C := by
      have hexp_le : Real.exp ((k : ℝ) * Real.log σ) ≤ Real.exp (Real.log (δ / C)) := by
        rw [Real.exp_le_exp]
        have hinv : Real.log (δ / C) = -Real.log (C / δ) := by
          rw [Real.log_div hδ0.ne' hC.ne', Real.log_div hC.ne' hδ0.ne']; ring
        linarith
      rwa [Real.exp_nat_mul, Real.exp_log hσ0, Real.exp_log (div_pos hδ0 hC)] at hexp_le
    have hmixk : (mdpPolicyTransitionMatrix P πb).maxTvDist
        (behaviorStateStationary P πb) k ≤ δ :=
      (hmix k).trans
        ((mul_le_mul_of_nonneg_left hσ_pow hC.le).trans_eq (mul_div_cancel₀ δ hC.ne'))
    have htm_le : (stateMixingTime P πb δ : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by rw [stateMixingTime_def]; exact Matrix.mixingTime_le_of_le hmixk)
    have hlog_split : Real.log (C / δ) = Real.log C + Real.log (1 / δ) := by
      rw [Real.log_div hC.ne' hδ0.ne', one_div, Real.log_inv]; ring
    have hL1 : 1 / (-Real.log σ) ≤ L :=
      (le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)
    have hL2 : max 0 (Real.log C) / (-Real.log σ) + 1 ≤ L :=
      (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
    have hx_le_bound : Real.log (C / δ) / (-Real.log σ) + 1 ≤ L * (Real.log (1 / δ) + 1) := calc
      Real.log (C / δ) / (-Real.log σ) + 1
          = Real.log C / (-Real.log σ) + 1 + (1 / (-Real.log σ)) * Real.log (1 / δ) := by
            rw [hlog_split]; ring
      _ ≤ max 0 (Real.log C) / (-Real.log σ) + 1 + L * Real.log (1 / δ) := by
          gcongr; exact le_max_right _ _
      _ ≤ L + L * Real.log (1 / δ) := by gcongr
      _ = L * (Real.log (1 / δ) + 1) := by ring
    exact htm_le.trans (hk_lt.le.trans hx_le_bound)

/-- Global logarithmic mixing-time bound for all $\delta > 0$: there exists a constant $L > 0$
(depending only on the geometric mixing rate $(C, \sigma)$, not on $\delta$) such that
$t_\delta(\mathcal{MC}_S) \le L (\max(0, \log(1 / \delta)) + 1)$ for all $\delta > 0$. -/
theorem stateMixingTime_le_log_of_pos {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) :
    ∃ L > 0, ∀ δ > 0,
      (stateMixingTime P πb δ : ℝ) ≤ L * (max 0 (Real.log (1 / δ)) + 1) := by
  obtain ⟨L, hL, hbound⟩ := stateMixingTime_le_log hP hπb hErg
  refine ⟨L, hL, fun δ hδ ↦ ?_⟩
  by_cases hδ1 : δ ≤ 1
  · rw [max_eq_right (Real.log_nonneg ((one_le_div hδ).mpr hδ1))]
    exact hbound δ ⟨hδ, hδ1⟩
  · push Not at hδ1
    have hmix0 : (mdpPolicyTransitionMatrix P πb).maxTvDist
        (behaviorStateStationary P πb) 0 ≤ δ :=
      (maxTvDist_zero_le_one (mdpPolicyTransitionMatrix P πb)
        (isProbDist_behaviorStateStationary hP hπb hErg)).trans hδ1.le
    have htm : stateMixingTime P πb δ = 0 := Nat.eq_zero_of_le_zero
      (by rw [stateMixingTime_def]; exact Matrix.mixingTime_le_of_le hmix0)
    rw [htm, Nat.cast_zero]
    have hmax : 0 ≤ max (0 : ℝ) (Real.log (1 / δ)) := le_max_left _ _
    positivity

end BehaviorMixing

/-! ### 2. $\ell_\infty$ operator norm of a substochastic matrix -/

section LinftyNorm

/-- For a matrix $M$ with nonnegative entries on a nonempty finite index type, its $\ell_\infty$
operator norm equals the maximum row sum $\max_i \sum_j M_{ij}$. -/
theorem linfty_opNorm_eq_sup'_of_nonneg {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} (hM : ∀ i j : d, 0 ≤ M i j) :
    ‖M‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : d ↦ ∑ j : d, M i j) := by
  rw [Matrix.linfty_opNorm_def]
  have hrow (i : d) : ((∑ j : d, ‖M i j‖₊ : ℝ≥0) : ℝ) = ∑ j : d, M i j := by
    simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
    exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hM i j)
  have hsup_nn :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : d ↦ ∑ j : d, M i j) :=
    let i₀ := Classical.arbitrary d
    (Finset.sum_nonneg fun j _ ↦ hM i₀ j).trans
      (Finset.le_sup' (fun i : d ↦ ∑ j : d, M i j) (Finset.mem_univ i₀))
  refine le_antisymm ?_ ?_
  · conv_rhs => rw [← NNReal.coe_mk _ hsup_nn]
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mk, hrow i]
    exact Finset.le_sup' (fun k : d ↦ ∑ j : d, M k j) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [← hrow i]
    exact_mod_cast Finset.le_sup (f := fun k : d ↦ ∑ j : d, ‖M k j‖₊) (Finset.mem_univ i)

/-- A substochastic matrix $M$ with modulus $\beta$ has $\ell_\infty$ operator norm at most
$1 - \beta$. -/
theorem linfty_opNorm_le_of_isSubstochasticWithModulus {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} {β : ℝ} (hM : IsSubstochasticWithModulus M β) :
    ‖M‖ ≤ 1 - β := by
  cases isEmpty_or_nonempty d with
  | inl _ =>
    rw [Matrix.linfty_opNorm_def]
    simp only [Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero, NNReal.coe_zero, sub_nonneg]
    exact hM.beta_le_one
  | inr _ =>
    rw [linfty_opNorm_eq_sup'_of_nonneg hM.nonneg]
    exact Finset.sup'_le _ _ fun i _ ↦ hM.row_sum_le i

/-- A substochastic matrix $M$ with modulus $\beta$ scales the $\ell_\infty$ norm of vectors by
at most $1 - \beta$: $\|M x\|_\infty \le (1 - \beta) \|x\|_\infty$. -/
theorem linfty_norm_mulVec_le_of_isSubstochasticWithModulus {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} {β : ℝ} (hM : IsSubstochasticWithModulus M β) (x : d → ℝ) :
    ‖M *ᵥ x‖ ≤ (1 - β) * ‖x‖ :=
  (Matrix.linfty_opNorm_mulVec M x).trans
    (mul_le_mul_of_nonneg_right
      (linfty_opNorm_le_of_isSubstochasticWithModulus hM) (norm_nonneg x))

end LinftyNorm

/-! ### 3. Weighted $\ell_p$ contraction (Proposition 3) -/

section MatrixContraction

private lemma bddAbove_weightedLpOpNorm_of_pos {d : Type*} [Fintype d] [Nonempty d]
    {μ : d → ℝ} (hμ : ∀ i : d, 0 < μ i) (M : Matrix d d ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ f : d → ℝ,
      weightedLpNorm μ f p ≤ 1 ∧ r = weightedLpNorm μ (M *ᵥ f) p}) := by
  have hμ_nn : ∀ i : d, 0 ≤ μ i := fun i ↦ (hμ i).le
  by_cases htop : p = ⊤
  · subst htop
    refine ⟨‖M‖, ?_⟩
    rintro r (rfl | ⟨f, hf, rfl⟩)
    · exact norm_nonneg M
    · have hf1 : ‖f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦
        (Real.norm_eq_abs _).trans_le ((abs_apply_le_weightedLpNorm_top (hμ j) f).trans hf)
      rw [weightedLpNorm_top_le_iff (norm_nonneg M)]
      intro i _
      exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (M *ᵥ f) i).trans
        ((Matrix.linfty_opNorm_mulVec M f).trans
          ((mul_le_mul_of_nonneg_left hf1 (norm_nonneg M)).trans_eq (mul_one _))))
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
    have hμmin : 0 < μmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hμ j
    let B : ℝ := μmin ^ (-(1 / p.toReal))
    have hB_nn : 0 ≤ B := Real.rpow_nonneg hμmin.le _
    have hμsum_nn : 0 ≤ ∑ i : d, μ i := Finset.sum_nonneg fun i _ ↦ hμ_nn i
    let C : ℝ := (∑ i : d, μ i) ^ (1 / p.toReal) * (‖M‖ * B)
    have hC_nn : 0 ≤ C :=
      mul_nonneg (Real.rpow_nonneg hμsum_nn _) (mul_nonneg (norm_nonneg M) hB_nn)
    refine ⟨C, ?_⟩
    rintro r (rfl | ⟨f, hf, rfl⟩)
    · exact hC_nn
    · have hf_snn : 0 ≤ ∑ j : d, μ j * |f j| ^ p.toReal :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ_nn j) (Real.rpow_nonneg (abs_nonneg _) _)
      have hpow_le : ∑ j : d, μ j * |f j| ^ p.toReal ≤ 1 := by
        have h1 := Real.rpow_le_rpow (weightedLpNorm_nonneg hμ_nn f p) hf hpt.le
        rw [weightedLpNorm_of_ne_zero_ne_top _ _ hp0 htop, ← Real.rpow_mul hf_snn,
          one_div_mul_cancel hpt.ne', Real.rpow_one, Real.one_rpow] at h1
        exact h1
      have hf_bound : ‖f‖ ≤ B := (pi_norm_le_iff_of_nonneg hB_nn).mpr fun j ↦ by
        rw [Real.norm_eq_abs]
        have hsingle : μmin * |f j| ^ p.toReal ≤ 1 :=
          (mul_le_mul_of_nonneg_right (Finset.inf'_le μ (Finset.mem_univ j))
            (Real.rpow_nonneg (abs_nonneg _) _)).trans
            ((Finset.single_le_sum (fun k _ ↦ mul_nonneg (hμ_nn k)
              (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ j)).trans hpow_le)
        have hfj : |f j| ^ p.toReal ≤ μmin⁻¹ := by
          rwa [mul_comm, ← le_div_iff₀ hμmin, one_div] at hsingle
        calc |f j| = (|f j| ^ p.toReal) ^ (1 / p.toReal) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hpt.ne', Real.rpow_one]
          _ ≤ μmin⁻¹ ^ (1 / p.toReal) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hfj (by positivity)
          _ = B := by rw [Real.inv_rpow hμmin.le, ← Real.rpow_neg hμmin.le]
      have hM_bound (i : d) : |(M *ᵥ f) i| ≤ ‖M‖ * B :=
        (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (M *ᵥ f) i).trans
          ((Matrix.linfty_opNorm_mulVec M f).trans
            (mul_le_mul_of_nonneg_left hf_bound (norm_nonneg M))))
      rw [weightedLpNorm_of_ne_zero_ne_top _ _ hp0 htop]
      have hsum_Mf : ∑ i : d, μ i * |(M *ᵥ f) i| ^ p.toReal ≤
          (∑ i : d, μ i) * (‖M‖ * B) ^ p.toReal :=
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (hM_bound i) hpt.le) (hμ_nn i)).trans_eq
          (Finset.sum_mul _ _ _).symm
      have hMf_snn : 0 ≤ ∑ i : d, μ i * |(M *ᵥ f) i| ^ p.toReal :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (Real.rpow_nonneg (abs_nonneg _) _)
      calc (∑ i : d, μ i * |(M *ᵥ f) i| ^ p.toReal) ^ (1 / p.toReal)
          ≤ ((∑ i : d, μ i) * (‖M‖ * B) ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow hMf_snn hsum_Mf (by positivity)
        _ = C := by
            rw [Real.mul_rpow hμsum_nn (Real.rpow_nonneg (mul_nonneg (norm_nonneg M) hB_nn) _),
              ← Real.rpow_mul (mul_nonneg (norm_nonneg M) hB_nn),
              mul_one_div_cancel hpt.ne', Real.rpow_one]

private lemma eq_zero_of_weightedLpNorm_eq_zero_of_pos {d : Type*} [Fintype d]
    {μ : d → ℝ} (hμ : ∀ i : d, 0 < μ i) {x : d → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hx : weightedLpNorm μ x p = 0) : x = 0 := by
  ext i
  by_cases htop : p = ⊤
  · subst htop
    exact abs_eq_zero.mp (le_antisymm
      ((abs_apply_le_weightedLpNorm_top (hμ i) x).trans_eq hx) (abs_nonneg _))
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    rw [weightedLpNorm_of_ne_zero_ne_top μ x hp0 htop] at hx
    have hnn : 0 ≤ ∑ j : d, μ j * |x j| ^ p.toReal :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ j).le (Real.rpow_nonneg (abs_nonneg _) _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hμ j).le (Real.rpow_nonneg (abs_nonneg _) _)).mp
      ((Real.rpow_eq_zero hnn (one_div_ne_zero hpt.ne')).mp hx)
    have hxi := (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left (hμ i).ne'
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hpt.ne').mp hxi)

/-- Vector-action inequality for the weighted $\ell_p(\mu)$ operator norm when $\mu > 0$
everywhere and $1 \le p \le \infty$: $\|M x\|_{\mu, p} \le \|M\|_{\mu, p} \|x\|_{\mu, p}$. -/
theorem weightedLpNorm_mulVec_le_weightedLpOpNorm_mul {d : Type*} [Fintype d] [Nonempty d]
    {μ : d → ℝ} (hμ : ∀ i : d, 0 < μ i) (M : Matrix d d ℝ) (x : d → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedLpNorm μ (M *ᵥ x) p ≤ weightedLpOpNorm μ M p * weightedLpNorm μ x p := by
  have hμ_nn : ∀ i : d, 0 ≤ μ i := fun i ↦ (hμ i).le
  rcases eq_or_lt_of_le (weightedLpNorm_nonneg hμ_nn x p) with hx0 | hx_pos
  · simp [eq_zero_of_weightedLpNorm_eq_zero_of_pos hμ hp hx0.symm]
  · have hbdd := bddAbove_weightedLpOpNorm_of_pos hμ M hp
    set r : ℝ := weightedLpNorm μ x p
    let f : d → ℝ := r⁻¹ • x
    have hf_norm : weightedLpNorm μ f p = 1 := by
      rw [weightedLpNorm_smul hμ_nn r⁻¹ x p, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne']
    have hop_le : weightedLpNorm μ (M *ᵥ f) p ≤ weightedLpOpNorm μ M p := by
      rw [weightedLpOpNorm_def]
      exact le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨f, hf_norm.le, rfl⟩)
    have hsmul : M *ᵥ f = r⁻¹ • (M *ᵥ x) := by simp only [f, Matrix.mulVec_smul]
    rw [hsmul, weightedLpNorm_smul hμ_nn r⁻¹ (M *ᵥ x) p,
      abs_of_pos (inv_pos.mpr hx_pos)] at hop_le
    calc weightedLpNorm μ (M *ᵥ x) p
        = r * (r⁻¹ * weightedLpNorm μ (M *ᵥ x) p) := by
          rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
      _ ≤ r * weightedLpOpNorm μ M p := mul_le_mul_of_nonneg_left hop_le hx_pos.le
      _ = weightedLpOpNorm μ M p * r := mul_comm _ _

private lemma jensen_weightedLpNorm_mulVec_le {d : Type*} [Fintype d]
    {M P'' : Matrix d d ℝ} {β c : ℝ} (hM : IsSubstochasticWithModulus M β)
    (hc : 0 ≤ c) (hdom : ∀ i j : d, M i j ≤ c * P'' i j)
    {μ : d → ℝ} (hμ_nn : ∀ i : d, 0 ≤ μ i) (hμ_stat : μ ᵥ* P'' = μ)
    {p : ℝ} (hp : 1 ≤ p) (x : d → ℝ) :
    weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
      (1 - β) ^ (1 - 1 / p) * c ^ (1 / p) * weightedLpNorm μ x (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1β_nn : 0 ≤ 1 - β := sub_nonneg.mpr hM.beta_le_one
  have hpt (i : d) : |(M *ᵥ x) i| ^ p ≤ (1 - β) ^ (p - 1) * ∑ j : d, M i j * |x j| ^ p := by
    let s : ℝ := ∑ l : d, M i l
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun l _ ↦ hM.nonneg i l
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hrow0 : ∀ j : d, M i j = 0 :=
        fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hM.nonneg i l).mp hs0.symm
          j (Finset.mem_univ j)
      have hMx0 : (M *ᵥ x) i = 0 := by simp [Matrix.mulVec, dotProduct, hrow0]
      simp [hMx0, hrow0, Real.zero_rpow hp_pos.ne']
    · let w : d → ℝ := fun j ↦ M i j / s
      have hw_nn : ∀ j : d, 0 ≤ w j := fun j ↦ div_nonneg (hM.nonneg i j) hs_pos.le
      have hw_sum : ∑ j : d, w j = 1 := by
        simp only [w, ← Finset.sum_div]; exact div_self hs_pos.ne'
      have hmul_w (g : d → ℝ) : s * ∑ j : d, w j * g j = ∑ j : d, M i j * g j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [w]; rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne']
      have habs : |(M *ᵥ x) i| ≤ s * ∑ j : d, w j * |x j| := by
        calc |(M *ᵥ x) i| = |∑ j : d, M i j * x j| := rfl
          _ ≤ ∑ j : d, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : d, M i j * |x j| :=
              Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hM.nonneg i j)]
          _ = s * ∑ j : d, w j * |x j| := (hmul_w _).symm
      have hrpow_le : |(M *ᵥ x) i| ^ p ≤ s ^ p * (∑ j : d, w j * |x j|) ^ p :=
        (Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le).trans_eq (Real.mul_rpow hs_pos.le
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (abs_nonneg _)))
      have hjensen : (∑ j : d, w j * |x j|) ^ p ≤ ∑ j : d, w j * |x j| ^ p :=
        Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun j ↦ |x j|)
          (fun j _ ↦ hw_nn j) hw_sum (fun _ _ ↦ abs_nonneg _) hp
      have hmul_jensen : s ^ p * (∑ j : d, w j * |x j|) ^ p ≤
          s ^ (p - 1) * ∑ j : d, M i j * |x j| ^ p := by
        have hsp : s ^ p = s ^ (p - 1) * s := by
          rw [show s ^ (p - 1) * s = s ^ (p - 1) * s ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hs_pos, sub_add_cancel]
        calc s ^ p * (∑ j : d, w j * |x j|) ^ p
            ≤ s ^ p * ∑ j : d, w j * |x j| ^ p :=
              mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hs_pos.le p)
          _ = s ^ (p - 1) * ∑ j : d, M i j * |x j| ^ p := by
              rw [hsp, mul_assoc, hmul_w]
      have hs_pow_le : s ^ (p - 1) ≤ (1 - β) ^ (p - 1) :=
        Real.rpow_le_rpow hs_pos.le (hM.row_sum_le i) (sub_nonneg.mpr hp)
      have hsum_nn : 0 ≤ ∑ j : d, M i j * |x j| ^ p :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM.nonneg i j) (Real.rpow_nonneg (abs_nonneg _) _)
      exact hrpow_le.trans (hmul_jensen.trans (mul_le_mul_of_nonneg_right hs_pow_le hsum_nn))
  have hsum_total : ∑ i : d, μ i * |(M *ᵥ x) i| ^ p ≤
      ((1 - β) ^ (p - 1) * c) * ∑ j : d, μ j * |x j| ^ p := by
    calc ∑ i : d, μ i * |(M *ᵥ x) i| ^ p
        ≤ ∑ i : d, μ i * ((1 - β) ^ (p - 1) * ∑ j : d, M i j * |x j| ^ p) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hμ_nn i)
      _ = (1 - β) ^ (p - 1) * ∑ i : d, μ i * ∑ j : d, M i j * |x j| ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (1 - β) ^ (p - 1) * ∑ i : d, μ i * ∑ j : d, (c * P'' i j) * |x j| ^ p := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hdom i j) (Real.rpow_nonneg (abs_nonneg _) _))
              (hμ_nn i)) (Real.rpow_nonneg h1β_nn _)
      _ = ((1 - β) ^ (p - 1) * c) * ∑ j : d, (∑ i : d, μ i * P'' i j) * |x j| ^ p := by
          rw [show (1 - β) ^ (p - 1) * ∑ i : d, μ i * ∑ j : d, (c * P'' i j) * |x j| ^ p =
              ∑ i : d, ∑ j : d, (1 - β) ^ (p - 1) * c * (μ i * P'' i j * |x j| ^ p) from
            (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring)]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ((1 - β) ^ (p - 1) * c) * ∑ j : d, μ j * |x j| ^ p := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := congrFun hμ_stat j; simp only [Matrix.vecMul, dotProduct] at hj; rw [hj]
  simp_rw [weightedLpNorm_of_ne_zero_ne_top _ _ (ENNReal.ofReal_ne_zero_iff.mpr hp_pos)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  have hL_nn : 0 ≤ ∑ i : d, μ i * |(M *ᵥ x) i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (Real.rpow_nonneg (abs_nonneg _) _)
  have hR_nn : 0 ≤ ∑ j : d, μ j * |x j| ^ p :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ_nn j) (Real.rpow_nonneg (abs_nonneg _) _)
  calc (∑ i : d, μ i * |(M *ᵥ x) i| ^ p) ^ (1 / p)
      ≤ (((1 - β) ^ (p - 1) * c) * ∑ j : d, μ j * |x j| ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hL_nn hsum_total (by positivity)
    _ = (1 - β) ^ (1 - 1 / p) * c ^ (1 / p) * (∑ j : d, μ j * |x j| ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg h1β_nn _) hc) hR_nn,
          Real.mul_rpow (Real.rpow_nonneg h1β_nn _) hc, ← Real.rpow_mul h1β_nn,
          show (p - 1) * (1 / p) = 1 - 1 / p from by field_simp [hp_pos.ne']]

private noncomputable def rowCompletion {d : Type*} [Fintype d] (M' : Matrix d d ℝ) :
    Matrix d d ℝ :=
  Matrix.of fun i j ↦ M' i j + (1 - ∑ k : d, M' i k) / (Fintype.card d : ℝ)

private lemma rowCompletion_ge {d : Type*} [Fintype d] {M' : Matrix d d ℝ}
    (hrow : ∀ i : d, ∑ j : d, M' i j ≤ 1) (i j : d) : M' i j ≤ rowCompletion M' i j :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hrow i)) (Nat.cast_nonneg (Fintype.card d)))

private lemma rowCompletion_mem_rowStochastic {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {M' : Matrix d d ℝ} (hnn : ∀ i j : d, 0 ≤ M' i j) (hrow : ∀ i : d, ∑ j : d, M' i j ≤ 1) :
    rowCompletion M' ∈ Matrix.rowStochastic ℝ d := by
  have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ (hnn i j).trans (rowCompletion_ge hrow i j), fun i ↦ ?_⟩
  simp only [rowCompletion, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hcard, add_sub_cancel]

private lemma exists_general_contraction_weight {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β θ : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : IsSubstochasticWithModulus M β) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : d → ℝ, IsProbDist μ ∧
      (∀ i : d, β * (1 - θ) / ((1 - θ * β) * (Fintype.card d : ℝ)) ≤ μ i) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ x : d → ℝ,
        weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
          (1 - β) ^ (1 - 1 / p) * (1 - θ * β) ^ (1 / p) *
            weightedLpNorm μ x (ENNReal.ofReal p)) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < 1 - θ * β := by nlinarith [hβ.1, hβ.2, hθ.1, hθ.2]
  let eps : ℝ := β * (1 - θ) / ((1 - θ * β) * (Fintype.card d : ℝ))
  have heps_pos : 0 < eps :=
    div_pos (mul_pos hβ.1 (sub_pos.mpr hθ.2)) (mul_pos hc_pos hcard_pos)
  let M' : Matrix d d ℝ := Matrix.of fun i j ↦ M i j / (1 - θ * β) + eps
  have hM'_ge : ∀ i j : d, eps ≤ M' i j := fun i j ↦
    le_add_of_nonneg_left (div_nonneg (hM.nonneg i j) hc_pos.le)
  have hM'_row : ∀ i : d, ∑ j : d, M' i j ≤ 1 := fun i ↦ by
    calc ∑ j : d, M' i j
        = (∑ j : d, M i j) / (1 - θ * β) + (Fintype.card d : ℝ) * eps := by
          simp only [M', Matrix.of_apply, Finset.sum_add_distrib, ← Finset.sum_div,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ j : d, M i j) / (1 - θ * β) + β * (1 - θ) / (1 - θ * β) := by
          congr 1; dsimp only [eps]; field_simp [hc_pos.ne', hcard_pos.ne']
      _ ≤ (1 - β) / (1 - θ * β) + β * (1 - θ) / (1 - θ * β) := by
          gcongr; exact hM.row_sum_le i
      _ = ((1 - β) + β * (1 - θ)) / (1 - θ * β) := by ring
      _ = (1 - θ * β) / (1 - θ * β) := by ring
      _ = 1 := div_self hc_pos.ne'
  let M'' : Matrix d d ℝ := rowCompletion M'
  have hM''_ge : ∀ i j : d, M' i j ≤ M'' i j := rowCompletion_ge hM'_row
  have hM''_pos : ∀ i j : d, 0 < M'' i j := fun i j ↦
    heps_pos.trans_le ((hM'_ge i j).trans (hM''_ge i j))
  have hM''_mem : M'' ∈ Matrix.rowStochastic ℝ d :=
    rowCompletion_mem_rowStochastic (fun i j ↦ heps_pos.le.trans (hM'_ge i j)) hM'_row
  have hM''_irr : M''.IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ (hM''_pos i j).le).mpr fun i j ↦
      ⟨1, le_rfl, by simpa using hM''_pos i j⟩
  obtain ⟨μ, ⟨hμ_pos, hμ_sum, hμ_stat⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hM''_mem hM''_irr
  have hμ_prob : IsProbDist μ := ⟨fun i ↦ (hμ_pos i).le, hμ_sum⟩
  have hμ_lb : ∀ j : d, eps ≤ μ j := fun j ↦ by
    have hj := congrFun hμ_stat j
    simp only [Matrix.vecMul, dotProduct] at hj
    calc eps = (∑ i : d, μ i) * eps := by rw [hμ_sum, one_mul]
      _ = ∑ i : d, μ i * eps := Finset.sum_mul _ _ _
      _ ≤ ∑ i : d, μ i * M'' i j := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((hM'_ge i j).trans (hM''_ge i j)) (hμ_pos i).le
      _ = μ j := hj
  have hdom : ∀ i j : d, M i j ≤ (1 - θ * β) * M'' i j := fun i j ↦ calc
    M i j = (1 - θ * β) * (M i j / (1 - θ * β)) := (mul_div_cancel₀ _ hc_pos.ne').symm
    _ ≤ (1 - θ * β) * M'' i j := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right heps_pos.le).trans (hM''_ge i j)) hc_pos.le
  exact ⟨μ, hμ_prob, hμ_lb, fun p hp x ↦
    jensen_weightedLpNorm_mulVec_le hM hc_pos.le hdom hμ_prob.nonneg hμ_stat hp x⟩

/-- **Proposition 3 (general case)**: for any substochastic matrix $M \in \mathbb{R}^{d \times d}$
with modulus $\beta \in (0, 1)$ and any $\theta \in (0, 1)$, there exists a probability weight
vector $\mu \in \Delta^d$ satisfying $\mu_i \ge \frac{\beta(1 - \theta)}{(1 - \theta\beta) d}$
for all $i$ such that for all $p \in [1, \infty)$,
$\|M\|_{\mu, p} \le (1 - \beta)^{1 - 1/p} (1 - \theta\beta)^{1/p}$. -/
theorem matrix_contraction_general {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : IsSubstochasticWithModulus M β) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : d → ℝ, IsProbDist μ ∧
      (∀ i : d, β * (1 - θ) / ((1 - θ * β) * (Fintype.card d : ℝ)) ≤ μ i) ∧
      (∀ p : ℝ, 1 ≤ p →
        weightedLpOpNorm μ M (ENNReal.ofReal p) ≤
          (1 - β) ^ (1 - 1 / p) * (1 - θ * β) ^ (1 / p)) := by
  obtain ⟨μ, hμ_prob, hμ_lb, hmul⟩ := exists_general_contraction_weight hβ hM hθ
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2.le
  have hc : 0 ≤ 1 - θ * β := by nlinarith [hβ.1, hβ.2, hθ.1, hθ.2]
  exact ⟨μ, hμ_prob, hμ_lb, fun p hp ↦ weightedLpOpNorm_le_of_mulVec_le
    (mul_nonneg (Real.rpow_nonneg h1β _) (Real.rpow_nonneg hc _)) (hmul p hp)⟩

/-- Vector-action form of Proposition 3 (general case): there exists $\mu \in \Delta^d$ with the
same entrywise lower bound such that
$\|M x\|_{\mu, p} \le (1 - \beta)^{1 - 1/p} (1 - \theta\beta)^{1/p} \|x\|_{\mu, p}$
for all $p \ge 1$ and $x \in \mathbb{R}^d$. -/
theorem matrix_contraction_general_mulVec {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : IsSubstochasticWithModulus M β) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : d → ℝ, IsProbDist μ ∧
      (∀ i : d, β * (1 - θ) / ((1 - θ * β) * (Fintype.card d : ℝ)) ≤ μ i) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ x : d → ℝ,
        weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
          (1 - β) ^ (1 - 1 / p) * (1 - θ * β) ^ (1 / p) *
            weightedLpNorm μ x (ENNReal.ofReal p)) :=
  exists_general_contraction_weight hβ hM hθ

/-- Uniform contraction corollary of Proposition 3: for $\beta, \theta \in (0, 1)$, the bound
$(1 - \beta)^{1 - 1/p} (1 - \theta\beta)^{1/p} \le 1 - \theta\beta$ yields the uniform
contraction factor $1 - \theta\beta$ independent of $p \ge 1$. -/
theorem matrix_contraction_general_uniform {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : IsSubstochasticWithModulus M β) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : d → ℝ, IsProbDist μ ∧
      (∀ i : d, β * (1 - θ) / ((1 - θ * β) * (Fintype.card d : ℝ)) ≤ μ i) ∧
      (∀ p : ℝ, 1 ≤ p →
        weightedLpOpNorm μ M (ENNReal.ofReal p) ≤ 1 - θ * β ∧
          ∀ x : d → ℝ, weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
            (1 - θ * β) * weightedLpNorm μ x (ENNReal.ofReal p)) := by
  obtain ⟨μ, hμ_prob, hμ_lb, hmul⟩ := exists_general_contraction_weight hβ hM hθ
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2.le
  have hc_pos : 0 < 1 - θ * β := by nlinarith [hβ.1, hβ.2, hθ.1, hθ.2]
  have hle_c : 1 - β ≤ 1 - θ * β := by nlinarith [hβ.1, hθ.2]
  refine ⟨μ, hμ_prob, hμ_lb, fun p hp ↦ ?_⟩
  have hfactor : (1 - β) ^ (1 - 1 / p) * (1 - θ * β) ^ (1 / p) ≤ 1 - θ * β := by
    have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_self zero_le_one hp)
    calc (1 - β) ^ (1 - 1 / p) * (1 - θ * β) ^ (1 / p)
        ≤ (1 - θ * β) ^ (1 - 1 / p) * (1 - θ * β) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1β hle_c hexp_nn)
            (Real.rpow_nonneg hc_pos.le _)
      _ = (1 - θ * β) ^ (1 - 1 / p + 1 / p) := (Real.rpow_add hc_pos _ _).symm
      _ = 1 - θ * β := by rw [sub_add_cancel, Real.rpow_one]
  have hmul_unif : ∀ x : d → ℝ,
      weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
        (1 - θ * β) * weightedLpNorm μ x (ENNReal.ofReal p) := fun x ↦
    (hmul p hp x).trans
      (mul_le_mul_of_nonneg_right hfactor (weightedLpNorm_nonneg hμ_prob.nonneg x _))
  exact ⟨weightedLpOpNorm_le_of_mulVec_le hc_pos.le hmul_unif, hmul_unif⟩

private lemma pow_le_pow_of_nonneg_of_le {d : Type*} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℝ} (hA : ∀ i j : d, 0 ≤ A i j) (hAB : ∀ i j : d, A i j ≤ B i j)
    (k : ℕ) (i j : d) : (A ^ k) i j ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hAm : 0 ≤ (A ^ k) i m := Matrix.pow_apply_nonneg hA k i m
    exact mul_le_mul (ih i m) (hAB m j) (hA m j) (hAm.trans (ih i m))

private lemma exists_irreducible_contraction_weight {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : IsSubstochasticWithModulus M β) (hIrr : M.IsIrreducible) :
    ∃ μ : d → ℝ, IsProbDist μ ∧ (∀ i : d, 0 < μ i) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ x : d → ℝ,
        weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
          (1 - β) * weightedLpNorm μ x (ENNReal.ofReal p)) := by
  classical
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  let M' : Matrix d d ℝ := (1 - β)⁻¹ • M
  have hM'_nn : ∀ i j : d, 0 ≤ M' i j := fun i j ↦
    mul_nonneg (inv_nonneg.mpr h1β_pos.le) (hM.nonneg i j)
  have hM'_row : ∀ i : d, ∑ j : d, M' i j ≤ 1 := fun i ↦ by
    calc ∑ j : d, M' i j
        = (1 - β)⁻¹ * ∑ j : d, M i j := by
          simp only [M', Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      _ ≤ (1 - β)⁻¹ * (1 - β) :=
          mul_le_mul_of_nonneg_left (hM.row_sum_le i) (inv_nonneg.mpr h1β_pos.le)
      _ = 1 := inv_mul_cancel₀ h1β_pos.ne'
  let M'' : Matrix d d ℝ := rowCompletion M'
  have hM''_ge : ∀ i j : d, M' i j ≤ M'' i j := rowCompletion_ge hM'_row
  have hM''_mem : M'' ∈ Matrix.rowStochastic ℝ d := rowCompletion_mem_rowStochastic hM'_nn hM'_row
  have hM''_irr : M''.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ (hM'_nn i j).trans (hM''_ge i j)]
    intro i j
    obtain ⟨k, hk1, hk_pos⟩ := hIrr.hasAccess i j
    refine ⟨k, hk1, ?_⟩
    have hM'k : 0 < (M' ^ k) i j := by
      rw [show M' ^ k = ((1 - β)⁻¹ ^ k) • M ^ k from smul_pow _ _ _,
        Matrix.smul_apply, smul_eq_mul]
      exact mul_pos (pow_pos (inv_pos.mpr h1β_pos) k) hk_pos
    exact hM'k.trans_le (pow_le_pow_of_nonneg_of_le hM'_nn hM''_ge k i j)
  obtain ⟨μ, ⟨hμ_pos, hμ_sum, hμ_stat⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hM''_mem hM''_irr
  have hμ_prob : IsProbDist μ := ⟨fun i ↦ (hμ_pos i).le, hμ_sum⟩
  have hdom : ∀ i j : d, M i j ≤ (1 - β) * M'' i j := fun i j ↦ calc
    M i j = (1 - β) * M' i j := by
          simp only [M', Matrix.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ h1β_pos.ne', one_mul]
    _ ≤ (1 - β) * M'' i j := mul_le_mul_of_nonneg_left (hM''_ge i j) h1β_pos.le
  refine ⟨μ, hμ_prob, hμ_pos, fun p hp x ↦ ?_⟩
  have hjensen := jensen_weightedLpNorm_mulVec_le hM h1β_pos.le hdom hμ_prob.nonneg hμ_stat hp x
  have hcoeff : (1 - β) ^ (1 - 1 / p) * (1 - β) ^ (1 / p) = 1 - β := by
    rw [← Real.rpow_add h1β_pos, sub_add_cancel, Real.rpow_one]
  rwa [hcoeff] at hjensen

/-- **Proposition 3 (irreducible case, $\theta = 1$)**: if $M \in \mathbb{R}^{d \times d}$ is
irreducible and substochastic with modulus $\beta \in (0, 1)$, then there exists a strictly
positive probability weight vector $\mu \in \Delta^d$ such that $\|M\|_{\mu, p} \le 1 - \beta$
for all $p \in [1, \infty)$. -/
theorem matrix_contraction_irreducible {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : IsSubstochasticWithModulus M β) (hIrr : M.IsIrreducible) :
    ∃ μ : d → ℝ, IsProbDist μ ∧ (∀ i : d, 0 < μ i) ∧
      (∀ p : ℝ, 1 ≤ p → weightedLpOpNorm μ M (ENNReal.ofReal p) ≤ 1 - β) := by
  obtain ⟨μ, hμ_prob, hμ_pos, hmul⟩ := exists_irreducible_contraction_weight hβ hM hIrr
  exact ⟨μ, hμ_prob, hμ_pos, fun p hp ↦
    weightedLpOpNorm_le_of_mulVec_le (sub_nonneg.mpr hβ.2.le) (hmul p hp)⟩

/-- Vector-action form of Proposition 3 (irreducible case, $\theta = 1$): there exists a
strictly positive $\mu \in \Delta^d$ such that $\|M x\|_{\mu, p} \le (1 - \beta) \|x\|_{\mu, p}$
for all $p \ge 1$ and $x \in \mathbb{R}^d$. -/
theorem matrix_contraction_irreducible_mulVec {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hM : IsSubstochasticWithModulus M β) (hIrr : M.IsIrreducible) :
    ∃ μ : d → ℝ, IsProbDist μ ∧ (∀ i : d, 0 < μ i) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ x : d → ℝ,
        weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
          (1 - β) * weightedLpNorm μ x (ENNReal.ofReal p)) :=
  exists_irreducible_contraction_weight hβ hM hIrr

end MatrixContraction

end Papers.arxiv_2106_12729
