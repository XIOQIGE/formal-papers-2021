module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11692.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Hierarchical Softmax Policy Class and Spatial Correlation Decay

Formalizes Appendix A and the Appendix G policy-class tail bound remark of
Alfano and Rebeschini (2021), *Dimension-Free Rates for Natural Policy Gradient in Multi-Agent
Reinforcement Learning* (`arXiv:2109.11692v1`):

- **Softmax total-variation Lipschitz continuity** (`softmax_probTvDist_le_sum`,
  `softmax_probTvDist_le`): total-variation distance between two Boltzmann–Gibbs softmax policies
  with score functions $u, v : \mathcal{A}_k \to \mathbb{R}$ is bounded by
  $\sum_{a \in \mathcal{A}_k} \pi_v(a) |u(a) - v(a)| e^{|u(a) - v(a)|}$ and by $e^M M$ when
  $\|u - v\|_\infty \le M$.
- **Hierarchical softmax policy class** (`hierarchicalScore`, `hierarchicalScoreGrad`,
  `hierarchicalGradLog`, `hierarchicalSoftmax_probTvDist_le_of_alpha_le_one`,
  `hierarchicalSoftmax_dobrushinPolicyAssm`, `hierarchicalSoftmax_localPolicyAssm`,
  `hierarchicalGradLogVec`, `hierarchicalSoftmax_outside_gradLog_norm_le`): multiscale
  neighborhood-restricted softmax policies
  $f_{\theta_k}(s, a_k) = \sum_{r'=0}^{r_{\max}} \alpha_{r'} f_{k, r'}(\theta_k, s, a_k)$
  satisfy the Appendix A total-variation bound $2 C e^{2C(r_{\max}-r)} \sum_{r' > r} \alpha_{r'}$
  when $\alpha_{r'} \le 1$, satisfy `DobrushinPolicyAssm` under exponential tail decay of
  $\sum_{r' > r} \alpha_{r'}$, satisfy `LocalPolicyAssm` when $\alpha_{r'} = 0$ for $r' > r$,
  and satisfy the Appendix G tail log-gradient bound $\omega_r = 2 G_{\max} \sum_{r' > r}
  \alpha_{r'}$.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Appendix A: `softmax_probTvDist_le_sum`,
  `hierarchicalSoftmax_probTvDist_le_of_alpha_le_one`, `hierarchicalSoftmax_dobrushinPolicyAssm`,
  `hierarchicalSoftmax_localPolicyAssm`.
- Appendix G (`\label{app:bias}`, remark following `\label{prop:bias}`):
  `hierarchicalSoftmax_outside_gradLog_norm_le`.

## Formalization Notes

None in this module; note that in the general case without $\alpha_{r'} \le 1$, the exponential
factor in Appendix A is $\exp(2C \sum_{r'=r+1}^{r_{\max}} \alpha_{r'})$, which specializes to
$e^{2C(r_{\max} - r)}$ when $\alpha_{r'} \le 1$
(`hierarchicalSoftmax_probTvDist_le_of_alpha_le_one`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Softmax Total-Variation Sensitivity -/

section SoftmaxSensitivity

private lemma abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_total 0 t with ht | ht
  · have h1 : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
    have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h3 : Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    rw [abs_of_nonneg h1, abs_of_nonneg ht]
    linarith
  · have h1 : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
    have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have h3 : 1 ≤ Real.exp (-t) := Real.one_le_exp (neg_nonneg.mpr ht)
    have h4 : -t ≤ -t * Real.exp (-t) := le_mul_of_one_le_right (neg_nonneg.mpr ht) h3
    rw [abs_of_nonpos h1, abs_of_nonpos ht]
    linarith

private lemma abs_exp_sub_exp_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ Real.exp y * |x - y| * Real.exp |x - y| := by
  have h : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
  rw [h, abs_mul, abs_of_pos (Real.exp_pos y), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_le (x - y)) (Real.exp_pos y).le

/-- Normalized total-variation distance between two PMFs on a finite type is bounded by half the
$\ell^1$ difference of their probability mass functions. -/
lemma probTvDist_pmf_toMeasure_le {A : Type*} [Fintype A] [MeasurableSpace A] (p q : PMF A) :
    ProbabilityTheory.probTvDist p.toMeasure q.toMeasure ≤
      (1 / 2 : ℝ) * ∑ a : A, |(p a).toReal - (q a).toReal| := by
  classical
  rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    let F : Finset A := Finset.univ.filter (· ∈ B)
    have hmeas : ∀ μ : PMF A, μ.toMeasure.real B = ∑ a ∈ F, (μ a).toReal := fun μ ↦ by
      rw [Measure.real, PMF.toMeasure_apply μ hB, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦
          ne_top_of_le_ne_top (μ.apply_ne_top a) (Set.indicator_le_self _ _ _),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ B <;> simp [ha]
    rw [hmeas p, hmeas q, ← Finset.sum_sub_distrib]
    set d : A → ℝ := fun a ↦ (p a).toReal - (q a).toReal
    have htot : ∑ a : A, d a = 0 := by
      simp [d, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one]
    have hsplit : ∑ a ∈ F, d a + ∑ a ∈ Finset.univ \ F, d a = ∑ a : A, d a := by
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ F)
    have hneg : ∑ a ∈ F, d a = -∑ a ∈ Finset.univ \ F, d a := by linarith
    have habs_split : ∑ a ∈ F, |d a| + ∑ a ∈ Finset.univ \ F, |d a| = ∑ a : A, |d a| := by
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ F)
    have h1 : |∑ a ∈ F, d a| ≤ ∑ a ∈ F, |d a| := Finset.abs_sum_le_sum_abs d F
    have h2 : |∑ a ∈ F, d a| ≤ ∑ a ∈ Finset.univ \ F, |d a| := by
      rw [hneg, abs_neg]
      exact Finset.abs_sum_le_sum_abs d (Finset.univ \ F)
    linarith
  · simp [hB, Finset.sum_nonneg]

/-- Total-variation bound between two Boltzmann–Gibbs softmax policies in terms of the
$\pi_v$-expected score difference (Appendix A, equations preceding `\eqref{ass:pol}`). -/
theorem softmax_probTvDist_le_sum {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (u v : A → ℝ) :
    ProbabilityTheory.probTvDist
        (ProbabilityTheory.gibbsPMF 1 u).toMeasure
        (ProbabilityTheory.gibbsPMF 1 v).toMeasure ≤
      ∑ a : A, (ProbabilityTheory.gibbsPMF 1 v a).toReal * |u a - v a| * Real.exp |u a - v a| := by
  refine (probTvDist_pmf_toMeasure_le _ _).trans ?_
  set Zu : ℝ := ∑ a : A, Real.exp (u a)
  set Zv : ℝ := ∑ a : A, Real.exp (v a)
  have hZu : 0 < Zu := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZv : 0 < Zv := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ a : A,
      |(ProbabilityTheory.gibbsPMF 1 u a).toReal - (ProbabilityTheory.gibbsPMF 1 v a).toReal| ≤
        (∑ b : A, |Real.exp (u a) * Real.exp (v b) - Real.exp (v a) * Real.exp (u b)|) /
          (Zu * Zv) := fun a ↦ by
    rw [toReal_gibbsPMF_apply, toReal_gibbsPMF_apply, gibbsWeight_def, gibbsWeight_def]
    simp only [div_one]
    have hdiff : Real.exp (u a) / Zu - Real.exp (v a) / Zv =
        (∑ b : A, (Real.exp (u a) * Real.exp (v b) - Real.exp (v a) * Real.exp (u b))) /
          (Zu * Zv) := by
      rw [div_sub_div _ _ hZu.ne' hZv.ne', Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      congr 1
      dsimp only [Zu, Zv]
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hZu hZv)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (mul_pos hZu hZv).le
  have hdouble :
      ∑ a : A, ∑ b : A, |Real.exp (u a) * Real.exp (v b) - Real.exp (v a) * Real.exp (u b)| ≤
        2 * Zu * ∑ a : A, |Real.exp (u a) - Real.exp (v a)| := by
    have hpair : ∀ a b : A,
        |Real.exp (u a) * Real.exp (v b) - Real.exp (v a) * Real.exp (u b)| ≤
          |Real.exp (u a) - Real.exp (v a)| * Real.exp (u b) +
            Real.exp (u a) * |Real.exp (u b) - Real.exp (v b)| := fun a b ↦ by
      have hid : Real.exp (u a) * Real.exp (v b) - Real.exp (v a) * Real.exp (u b) =
          (Real.exp (u a) - Real.exp (v a)) * Real.exp (u b) +
            Real.exp (u a) * (Real.exp (v b) - Real.exp (u b)) := by ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (u b)), abs_of_pos (Real.exp_pos (u a)),
        abs_sub_comm (Real.exp (v b)) (Real.exp (u b))]
    calc
      ∑ a : A, ∑ b : A, |Real.exp (u a) * Real.exp (v b) - Real.exp (v a) * Real.exp (u b)|
        ≤ ∑ a : A, ∑ b : A,
            (|Real.exp (u a) - Real.exp (v a)| * Real.exp (u b) +
              Real.exp (u a) * |Real.exp (u b) - Real.exp (v b)|) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpair a b
      _ = (∑ a : A, |Real.exp (u a) - Real.exp (v a)|) * Zu +
            Zu * ∑ b : A, |Real.exp (u b) - Real.exp (v b)| := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          rfl
      _ = 2 * Zu * ∑ a : A, |Real.exp (u a) - Real.exp (v a)| := by ring
  calc
    (1 / 2 : ℝ) * ∑ a : A,
        |(ProbabilityTheory.gibbsPMF 1 u a).toReal - (ProbabilityTheory.gibbsPMF 1 v a).toReal|
      ≤ (1 / 2 : ℝ) * ∑ a : A,
          ((∑ b : A, |Real.exp (u a) * Real.exp (v b) - Real.exp (v a) * Real.exp (u b)|) /
            (Zu * Zv)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hterm a) (by norm_num)
    _ = (∑ a : A, ∑ b : A, |Real.exp (u a) * Real.exp (v b) - Real.exp (v a) * Real.exp (u b)|) /
          (2 * (Zu * Zv)) := by
        rw [← Finset.sum_div]; ring
    _ ≤ (2 * Zu * ∑ a : A, |Real.exp (u a) - Real.exp (v a)|) / (2 * (Zu * Zv)) :=
        div_le_div_of_nonneg_right hdouble (by positivity)
    _ = (∑ a : A, |Real.exp (u a) - Real.exp (v a)|) / Zv := by
        have h2Zu : 2 * Zu ≠ 0 := by positivity
        calc
          (2 * Zu * ∑ a : A, |Real.exp (u a) - Real.exp (v a)|) / (2 * (Zu * Zv))
            = ((2 * Zu) * ∑ a : A, |Real.exp (u a) - Real.exp (v a)|) / ((2 * Zu) * Zv) := by
              ring
          _ = (∑ a : A, |Real.exp (u a) - Real.exp (v a)|) / Zv :=
              mul_div_mul_left _ _ h2Zu
    _ ≤ (∑ a : A, Real.exp (v a) * |u a - v a| * Real.exp |u a - v a|) / Zv :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun a _ ↦ abs_exp_sub_exp_le (u a) (v a)) hZv.le
    _ = ∑ a : A,
          (ProbabilityTheory.gibbsPMF 1 v a).toReal * |u a - v a| * Real.exp |u a - v a| := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [toReal_gibbsPMF_apply, gibbsWeight_def]
        simp only [div_one]
        ring

/-- Uniform $\ell^\infty$ total-variation Lipschitz bound for Boltzmann–Gibbs softmax policies:
if $|u(a) - v(a)| \le M$ for all $a \in \mathcal{A}_k$, then
$d_{\mathrm{TV}}(\pi_u, \pi_v) \le e^M M$. -/
theorem softmax_probTvDist_le {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (u v : A → ℝ) {M : ℝ} (hM : ∀ a : A, |u a - v a| ≤ M) :
    ProbabilityTheory.probTvDist
        (ProbabilityTheory.gibbsPMF 1 u).toMeasure
        (ProbabilityTheory.gibbsPMF 1 v).toMeasure ≤
      Real.exp M * M := by
  refine (softmax_probTvDist_le_sum u v).trans ?_
  calc
    ∑ a : A, (ProbabilityTheory.gibbsPMF 1 v a).toReal * |u a - v a| * Real.exp |u a - v a|
      ≤ ∑ a : A, (ProbabilityTheory.gibbsPMF 1 v a).toReal * M * Real.exp M := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hpa : 0 ≤ (ProbabilityTheory.gibbsPMF 1 v a).toReal := ENNReal.toReal_nonneg
        have hmul : |u a - v a| * Real.exp |u a - v a| ≤ M * Real.exp M :=
          mul_le_mul (hM a) (Real.exp_le_exp.mpr (hM a)) (Real.exp_pos _).le
            ((abs_nonneg _).trans (hM a))
        nlinarith
    _ = (∑ a : A, (ProbabilityTheory.gibbsPMF 1 v a).toReal) * (M * Real.exp M) := by
        simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = Real.exp M * M := by rw [PMF.sum_toReal_eq_one, one_mul, mul_comm]

end SoftmaxSensitivity

/-! ### Multiscale Hierarchical Softmax Policy Class (Appendix A & Appendix G) -/

section HierarchicalSoftmax

/-- Hierarchical softmax score function $f_{\theta_k}(s, a_k) = \sum_{r'=0}^{r_{\max}}
\alpha_{r'} f_{k, r'}(\theta_k, s, a_k)$ from Appendix A. -/
def hierarchicalScore {K : Type*} {S : K → Type*} {A : K → Type*}
    {Θ : K → Type*} (r_max : ℕ) (α : ℕ → ℝ)
    (f_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) : ℝ :=
  ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s a_k

/-- Definitional unfolding of `hierarchicalScore`. -/
lemma hierarchicalScore_def {K : Type*} {S : K → Type*} {A : K → Type*}
    {Θ : K → Type*} (r_max : ℕ) (α : ℕ → ℝ)
    (f_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) :
    hierarchicalScore r_max α f_comp k θ_k s a_k =
      ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s a_k := by rfl

/-- Score-function gradient $\sum_{r'=0}^{r_{\max}} \alpha_{r'} g_{k, r'}(\theta_k, s, a_k)$
along active parameter directions of the hierarchical softmax policy. -/
def hierarchicalScoreGrad {K : Type*} {S : K → Type*} {A : K → Type*} {Θ : K → Type*}
    (r_max : ℕ) (α : ℕ → ℝ)
    (g_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) : ℝ :=
  ∑ r' ∈ Finset.range (r_max + 1), α r' * g_comp k r' θ_k s a_k

/-- Definitional unfolding of `hierarchicalScoreGrad`. -/
lemma hierarchicalScoreGrad_def {K : Type*} {S : K → Type*} {A : K → Type*} {Θ : K → Type*}
    (r_max : ℕ) (α : ℕ → ℝ)
    (g_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) :
    hierarchicalScoreGrad r_max α g_comp k θ_k s a_k =
      ∑ r' ∈ Finset.range (r_max + 1), α r' * g_comp k r' θ_k s a_k := by rfl

/-- Log-policy gradient $\nabla \log \pi_{\theta_k}(a_k \mid s) = \nabla f_{\theta_k}(s, a_k) -
\mathbb{E}_{a' \sim \pi_{\theta_k}(\cdot \mid s)}[\nabla f_{\theta_k}(s, a')]$ of the
hierarchical softmax policy. -/
def hierarchicalGradLog {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} (r_max : ℕ) (α : ℕ → ℝ)
    (f_comp g_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) : ℝ :=
  hierarchicalScoreGrad r_max α g_comp k θ_k s a_k -
    ∑ a' : A k,
      (ProbabilityTheory.gibbsPMF 1
        (fun b ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s b) a').toReal *
      hierarchicalScoreGrad r_max α g_comp k θ_k s a'

/-- Definitional unfolding of `hierarchicalGradLog`. -/
lemma hierarchicalGradLog_def {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} (r_max : ℕ) (α : ℕ → ℝ)
    (f_comp g_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) :
    hierarchicalGradLog r_max α f_comp g_comp k θ_k s a_k =
      hierarchicalScoreGrad r_max α g_comp k θ_k s a_k -
        ∑ a' : A k,
          (ProbabilityTheory.gibbsPMF 1
            (fun b ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s b) a').toReal *
          hierarchicalScoreGrad r_max α g_comp k θ_k s a' := by rfl

private lemma hierarchicalScore_sub_abs_le {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} {Θ : K → Type*}
    (r_max : ℕ) (α : ℕ → ℝ) (hα : ∀ r', 0 ≤ α r')
    (f_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (hlocal : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s s' : GlobalState S) (a_k : A k),
      (∀ j ∈ ball G k r', s j = s' j) → f_comp k r' θ_k s a_k = f_comp k r' θ_k s' a_k)
    {C : ℝ} (hbound : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s : GlobalState S) (a_k : A k),
      |f_comp k r' θ_k s a_k| ≤ C)
    (θ : ∀ k, Θ k) (k : K) (r : ℕ) (s s' : GlobalState S)
    (hs : ∀ j ∈ ball G k r, s j = s' j) (a_k : A k) :
    |hierarchicalScore r_max α f_comp k (θ k) s a_k -
        hierarchicalScore r_max α f_comp k (θ k) s' a_k| ≤
      2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r' := by
  rw [hierarchicalScore_def, hierarchicalScore_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ r' ∈ Finset.range (r_max + 1),
      |α r' * f_comp k r' (θ k) s a_k - α r' * f_comp k r' (θ k) s' a_k| ≤
        if r' ∈ Finset.Ioc r r_max then 2 * C * α r' else 0 := fun r' hr' ↦ by
    rw [Finset.mem_range] at hr'
    by_cases hgt : r < r'
    · have hmem : r' ∈ Finset.Ioc r r_max := Finset.mem_Ioc.mpr ⟨hgt, Nat.lt_succ_iff.mp hr'⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ← mul_sub, abs_mul, abs_of_nonneg (hα r')]
      have hdiff : |f_comp k r' (θ k) s a_k - f_comp k r' (θ k) s' a_k| ≤ 2 * C := by
        calc
          |f_comp k r' (θ k) s a_k - f_comp k r' (θ k) s' a_k|
            ≤ |f_comp k r' (θ k) s a_k| + |f_comp k r' (θ k) s' a_k| := abs_sub _ _
          _ ≤ C + C := add_le_add (hbound k r' (θ k) s a_k) (hbound k r' (θ k) s' a_k)
          _ = 2 * C := by ring
      nlinarith [hα r']
    · have hnot : r' ∉ Finset.Ioc r r_max := fun hm ↦ hgt (Finset.mem_Ioc.mp hm).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have heq : f_comp k r' (θ k) s a_k = f_comp k r' (θ k) s' a_k :=
        hlocal k r' (θ k) s s' a_k fun j hj ↦ hs j (ball_subset_ball G k (by omega) hj)
      simp [heq]
  calc
    |∑ r' ∈ Finset.range (r_max + 1),
        (α r' * f_comp k r' (θ k) s a_k - α r' * f_comp k r' (θ k) s' a_k)|
      ≤ ∑ r' ∈ Finset.range (r_max + 1),
          |α r' * f_comp k r' (θ k) s a_k - α r' * f_comp k r' (θ k) s' a_k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r' ∈ Finset.range (r_max + 1),
          if r' ∈ Finset.Ioc r r_max then 2 * C * α r' else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ r' ∈ (Finset.range (r_max + 1)).filter (· ∈ Finset.Ioc r r_max), 2 * C * α r' := by
        rw [Finset.sum_filter]
    _ = ∑ r' ∈ Finset.Ioc r r_max, 2 * C * α r' := by
        congr 1
        ext r'
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        omega
    _ = 2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r' := (Finset.mul_sum _ _ _).symm

/-- **Appendix A, pointwise total-variation display**: when
$0 \le \alpha_{r'} \le 1$ for $r < r' \le r_{\max}$ and $r \le r_{\max}$, global states $s, s'$
agreeing on $N^r_k$ satisfy
$d_{\mathrm{TV}}(\pi_{\theta_k}(\cdot \mid s), \pi_{\theta_k}(\cdot \mid s')) \le
2 C e^{2 C (r_{\max} - r)} \sum_{r'=r+1}^{r_{\max}} \alpha_{r'}$. -/
theorem hierarchicalSoftmax_probTvDist_le_of_alpha_le_one {K : Type*} [Fintype K]
    (G : SimpleGraph K) {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [∀ k, MeasurableSpace (A k)]
    {Θ : K → Type*} (r_max : ℕ) {r : ℕ} (hr : r ≤ r_max)
    (α : ℕ → ℝ) (hα : ∀ r', 0 ≤ α r')
    (hα_le_one : ∀ r' ∈ Finset.Ioc r r_max, α r' ≤ 1)
    (f_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (hlocal : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s s' : GlobalState S) (a_k : A k),
      (∀ j ∈ ball G k r', s j = s' j) → f_comp k r' θ_k s a_k = f_comp k r' θ_k s' a_k)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s : GlobalState S) (a_k : A k),
      |f_comp k r' θ_k s a_k| ≤ C)
    (θ : ∀ k, Θ k) (k : K) {s s' : GlobalState S}
    (hs : ∀ j ∈ ball G k r, s j = s' j) :
    ProbabilityTheory.probTvDist
      (softmaxLocalPolicy (hierarchicalScore r_max α f_comp) θ k s).toMeasure
      (softmaxLocalPolicy (hierarchicalScore r_max α f_comp) θ k s').toMeasure ≤
      2 * C * Real.exp (2 * C * ((r_max : ℝ) - (r : ℝ))) *
        ∑ r' ∈ Finset.Ioc r r_max, α r' := by
  rw [softmaxLocalPolicy_def, softmaxLocalPolicy_def]
  have hdiff : ∀ a_k : A k,
      |hierarchicalScore r_max α f_comp k (θ k) s a_k -
        hierarchicalScore r_max α f_comp k (θ k) s' a_k| ≤
        2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r' :=
    hierarchicalScore_sub_abs_le G r_max α hα f_comp hlocal hbound θ k r s s' hs
  have hsum_le_diff : ∑ r' ∈ Finset.Ioc r r_max, α r' ≤ (r_max : ℝ) - (r : ℝ) := by
    calc
      ∑ r' ∈ Finset.Ioc r r_max, α r' ≤ ∑ _r' ∈ Finset.Ioc r r_max, (1 : ℝ) :=
        Finset.sum_le_sum hα_le_one
      _ = ((r_max - r : ℕ) : ℝ) := by simp [Nat.card_Ioc]
      _ = (r_max : ℝ) - (r : ℝ) := Nat.cast_sub hr
  refine (softmax_probTvDist_le _ _ hdiff).trans ?_
  have hexp :
      Real.exp (2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r') ≤
        Real.exp (2 * C * ((r_max : ℝ) - (r : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le_diff (by positivity))
  have hD : 0 ≤ 2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r' :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun r' _ ↦ hα r')
  calc
    Real.exp (2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r') *
        (2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r')
      ≤ Real.exp (2 * C * ((r_max : ℝ) - (r : ℝ))) *
          (2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r') :=
        mul_le_mul_of_nonneg_right hexp hD
    _ = 2 * C * Real.exp (2 * C * ((r_max : ℝ) - (r : ℝ))) *
          ∑ r' ∈ Finset.Ioc r r_max, α r' := by ring

/-- **Appendix A, part 1**: if each scale-$r'$ component $f_{k, r'}$
depends only on $s_{N^{r'}_k}$ and satisfies $|f_{k, r'}| \le C$, and the tail weights
$\sum_{r' > r} \alpha_{r'}$ decay exponentially, then `softmaxLocalPolicy` satisfies
`DobrushinPolicyAssm G _ β ξ`. -/
theorem hierarchicalSoftmax_dobrushinPolicyAssm {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    [∀ k, MeasurableSpace (A k)] {Θ : K → Type*}
    (r_max : ℕ) (α : ℕ → ℝ) (hα : ∀ r', 0 ≤ α r')
    (f_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (hlocal : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s s' : GlobalState S) (a_k : A k),
      (∀ j ∈ ball G k r', s j = s' j) → f_comp k r' θ_k s a_k = f_comp k r' θ_k s' a_k)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s : GlobalState S) (a_k : A k),
      |f_comp k r' θ_k s a_k| ≤ C)
    {β ξ : ℝ} (hβ : 0 ≤ β) (hξ : 0 ≤ ξ)
    (htail : ∀ r ≤ r_max,
      2 * C * Real.exp (2 * C * ∑ r' ∈ Finset.range (r_max + 1), α r') *
        ∑ r' ∈ Finset.Ioc r r_max, α r' ≤ ξ * Real.exp (-β * (r : ℝ)))
    (θ : ∀ k, Θ k) :
    DobrushinPolicyAssm G
      (softmaxLocalPolicy (hierarchicalScore r_max α f_comp) θ)
      β ξ := by
  rw [dobrushinPolicyAssm_def]
  refine ⟨hξ, hβ, fun k r s s' hs ↦ ?_⟩
  have hdiff : ∀ a_k : A k,
      |hierarchicalScore r_max α f_comp k (θ k) s a_k -
        hierarchicalScore r_max α f_comp k (θ k) s' a_k| ≤
        2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r' :=
    hierarchicalScore_sub_abs_le G r_max α hα f_comp hlocal hbound θ k r s s' hs
  have htail_le :
      ∑ r' ∈ Finset.Ioc r r_max, α r' ≤ ∑ r' ∈ Finset.range (r_max + 1), α r' := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r' hr' ↦ ?_) (fun r' _ _ ↦ hα r')
    rw [Finset.mem_Ioc] at hr'
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr'.2)
  have hexp_le : ∀ a_k : A k,
      Real.exp |hierarchicalScore r_max α f_comp k (θ k) s a_k -
        hierarchicalScore r_max α f_comp k (θ k) s' a_k| ≤
      Real.exp (2 * C * ∑ r' ∈ Finset.range (r_max + 1), α r') := fun a_k ↦
    Real.exp_le_exp.mpr ((hdiff a_k).trans (mul_le_mul_of_nonneg_left htail_le (by positivity)))
  have htv :
      ProbabilityTheory.probTvDist
          (softmaxLocalPolicy (hierarchicalScore r_max α f_comp) θ k s).toMeasure
          (softmaxLocalPolicy (hierarchicalScore r_max α f_comp) θ k s').toMeasure ≤
        2 * C * Real.exp (2 * C * ∑ r' ∈ Finset.range (r_max + 1), α r') *
          ∑ r' ∈ Finset.Ioc r r_max, α r' := by
    rw [softmaxLocalPolicy_def, softmaxLocalPolicy_def]
    refine (softmax_probTvDist_le_sum _ _).trans ?_
    set E := Real.exp (2 * C * ∑ r' ∈ Finset.range (r_max + 1), α r')
    set D := 2 * C * ∑ r' ∈ Finset.Ioc r r_max, α r'
    have hD : 0 ≤ D := mul_nonneg (by positivity) (Finset.sum_nonneg fun r' _ ↦ hα r')
    calc
      ∑ a_k : A k,
          (ProbabilityTheory.gibbsPMF 1 (hierarchicalScore r_max α f_comp k (θ k) s') a_k).toReal *
            |hierarchicalScore r_max α f_comp k (θ k) s a_k -
              hierarchicalScore r_max α f_comp k (θ k) s' a_k| *
            Real.exp |hierarchicalScore r_max α f_comp k (θ k) s a_k -
              hierarchicalScore r_max α f_comp k (θ k) s' a_k|
        ≤ ∑ a_k : A k,
            (ProbabilityTheory.gibbsPMF 1
              (hierarchicalScore r_max α f_comp k (θ k) s') a_k).toReal *
              D * E := by
          refine Finset.sum_le_sum fun a_k _ ↦ ?_
          have hpa :
              0 ≤ (ProbabilityTheory.gibbsPMF 1
                (hierarchicalScore r_max α f_comp k (θ k) s') a_k).toReal :=
            ENNReal.toReal_nonneg
          have hmul :
              |hierarchicalScore r_max α f_comp k (θ k) s a_k -
                hierarchicalScore r_max α f_comp k (θ k) s' a_k| *
              Real.exp |hierarchicalScore r_max α f_comp k (θ k) s a_k -
                hierarchicalScore r_max α f_comp k (θ k) s' a_k| ≤ D * E :=
            mul_le_mul (hdiff a_k) (hexp_le a_k) (Real.exp_pos _).le
              ((abs_nonneg _).trans (hdiff a_k))
          nlinarith
      _ = (∑ a_k : A k,
            (ProbabilityTheory.gibbsPMF 1
              (hierarchicalScore r_max α f_comp k (θ k) s') a_k).toReal) *
            (D * E) := by simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = 2 * C * E * ∑ r' ∈ Finset.Ioc r r_max, α r' := by
          rw [PMF.sum_toReal_eq_one, one_mul]
          dsimp only [D]
          ring
  refine htv.trans ?_
  rcases le_total r r_max with hr | hr
  · exact htail r hr
  · have hemp : Finset.Ioc r r_max = ∅ := Finset.Ioc_eq_empty_of_le hr
    rw [hemp, Finset.sum_empty, mul_zero]
    exact mul_nonneg hξ (Real.exp_pos _).le

/-- **Appendix A, part 2**: when $\alpha_{r'} = 0$ for all $r' > r$, the
hierarchical softmax policy and its score gradient depend only on $s_{N^r_k}$, satisfying
`LocalPolicyAssm` at radius $r$. -/
theorem hierarchicalSoftmax_localPolicyAssm {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} (r_max : ℕ) (α : ℕ → ℝ)
    (f_comp g_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (hlocal_f : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s s' : GlobalState S) (a_k : A k),
      (∀ j ∈ ball G k r', s j = s' j) → f_comp k r' θ_k s a_k = f_comp k r' θ_k s' a_k)
    (hlocal_g : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s s' : GlobalState S) (a_k : A k),
      (∀ j ∈ ball G k r', s j = s' j) → g_comp k r' θ_k s a_k = g_comp k r' θ_k s' a_k)
    (isZeroOutside : ∀ k, Θ k → Prop) (r : ℕ)
    (hα_trunc : ∀ r' ∈ Finset.Ioc r r_max, α r' = 0) :
    LocalPolicyAssm G
      (fun k θ_k s ↦
        ProbabilityTheory.gibbsPMF 1
          (fun a_k ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s a_k))
      (hierarchicalGradLog r_max α f_comp g_comp) isZeroOutside r := by
  have hsum_eq : ∀ (h : ∀ j, ℕ → Θ j → GlobalState S → A j → ℝ),
      (∀ (j : K) (r' : ℕ) (θ_j : Θ j) (s s' : GlobalState S) (a_j : A j),
        (∀ i ∈ ball G j r', s i = s' i) → h j r' θ_j s a_j = h j r' θ_j s' a_j) →
      ∀ (j : K) (θ_j : Θ j) (s s' : GlobalState S) (a_j : A j),
        (∀ i ∈ ball G j r, s i = s' i) →
        (∑ r' ∈ Finset.range (r_max + 1), α r' * h j r' θ_j s a_j) =
          ∑ r' ∈ Finset.range (r_max + 1), α r' * h j r' θ_j s' a_j :=
    fun h hh j θ_j s s' a_j hs ↦ by
      refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      rw [Finset.mem_range] at hr'
      by_cases hgt : r < r'
      · have hmem : r' ∈ Finset.Ioc r r_max := Finset.mem_Ioc.mpr ⟨hgt, Nat.lt_succ_iff.mp hr'⟩
        simp [hα_trunc r' hmem]
      · congr 1
        exact hh j r' θ_j s s' a_j fun i hi ↦ hs i (ball_subset_ball G j (by omega) hi)
  rw [localPolicyAssm_def]
  refine ⟨fun k θ _ s s' hs ↦ ?_, fun k θ _ s s' a_k hs ↦ ?_⟩
  · exact congrArg (ProbabilityTheory.gibbsPMF 1)
      (funext fun b ↦ hsum_eq f_comp hlocal_f k (θ k) s s' b hs)
  · have hfun :
        (fun c ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' (θ k) s c) =
          (fun c ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' (θ k) s' c) :=
      funext fun b ↦ hsum_eq f_comp hlocal_f k (θ k) s s' b hs
    have hgrad_eq : ∀ b : A k,
        hierarchicalScoreGrad r_max α g_comp k (θ k) s b =
          hierarchicalScoreGrad r_max α g_comp k (θ k) s' b := fun b ↦
      hsum_eq g_comp hlocal_g k (θ k) s s' b hs
    simp only [hierarchicalGradLog_def, hfun, hgrad_eq]

/-- Euclidean-vector log-policy gradient of a hierarchical softmax policy. -/
def hierarchicalGradLogVec {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} {d : ℕ} (r_max : ℕ) (α : ℕ → ℝ)
    (f_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (g_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) : EuclideanSpace ℝ (Fin d) :=
  let gSum : A k → EuclideanSpace ℝ (Fin d) := fun b ↦
    ∑ r' ∈ Finset.range (r_max + 1), α r' • g_comp k r' θ_k s b
  let p_s : PMF (A k) := ProbabilityTheory.gibbsPMF 1
    (fun b ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s b)
  gSum a_k - ∑ a' : A k, (p_s a').toReal • gSum a'

/-- Definitional unfolding of `hierarchicalGradLogVec`. -/
lemma hierarchicalGradLogVec_def {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} {d : ℕ} (r_max : ℕ) (α : ℕ → ℝ)
    (f_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (g_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) :
    hierarchicalGradLogVec r_max α f_comp g_comp k θ_k s a_k =
      (∑ r' ∈ Finset.range (r_max + 1), α r' • g_comp k r' θ_k s a_k) -
        ∑ a' : A k,
          (ProbabilityTheory.gibbsPMF 1
            (fun b ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s b) a').toReal •
          (∑ r' ∈ Finset.range (r_max + 1), α r' • g_comp k r' θ_k s a') := by rfl

/-- **Appendix G, tail score-gradient bound**: if parameter coordinates
outside `activeCoords k` vanish on scales $r' \le r$ and each scale-$r'$ gradient component has
norm bounded by $G_{\max}$, then the outside log-policy gradient norm is bounded by
$\omega_r = 2 G_{\max} \sum_{r'=r+1}^{r_{\max}} \alpha_{r'}$. -/
theorem hierarchicalSoftmax_outside_gradLog_norm_le {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} {d : ℕ} (r_max r : ℕ) (α : ℕ → ℝ) (hα : ∀ r', 0 ≤ α r')
    (activeCoords : K → Finset (Fin d))
    (f_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → ℝ)
    (g_comp : ∀ k, ℕ → Θ k → GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (hzero_in : ∀ (k : K) (r' : ℕ), r' ≤ r → ∀ (θ_k : Θ k) (s : GlobalState S) (a_k : A k),
      restrictCoords (activeCoords k)ᶜ (g_comp k r' θ_k s a_k) = 0)
    {G_max : ℝ}
    (hnorm : ∀ (k : K) (r' : ℕ) (θ_k : Θ k) (s : GlobalState S) (a_k : A k),
      ‖g_comp k r' θ_k s a_k‖ ≤ G_max)
    (k : K) (θ_k : Θ k) (s : GlobalState S) (a_k : A k) :
    ‖restrictCoords (activeCoords k)ᶜ
        (hierarchicalGradLogVec r_max α f_comp g_comp k θ_k s a_k)‖ ≤
      2 * G_max * ∑ r' ∈ Finset.Ioc r r_max, α r' := by
  have hcomp_out : ∀ b : A k,
      ‖restrictCoords (activeCoords k)ᶜ
        (∑ r' ∈ Finset.range (r_max + 1), α r' • g_comp k r' θ_k s b)‖ ≤
      G_max * ∑ r' ∈ Finset.Ioc r r_max, α r' := fun b ↦ by
    have hmap : restrictCoords (activeCoords k)ᶜ
        (∑ r' ∈ Finset.range (r_max + 1), α r' • g_comp k r' θ_k s b) =
        ∑ r' ∈ Finset.Ioc r r_max,
          α r' • restrictCoords (activeCoords k)ᶜ (g_comp k r' θ_k s b) := by
      have hlin : ∀ S_r : Finset ℕ,
          restrictCoords (activeCoords k)ᶜ
            (∑ r' ∈ S_r, α r' • g_comp k r' θ_k s b) =
          ∑ r' ∈ S_r, α r' • restrictCoords (activeCoords k)ᶜ (g_comp k r' θ_k s b) := by
        intro S_r
        induction S_r using Finset.cons_induction with
        | empty => simp
        | cons x S_r hx ih => rw [Finset.sum_cons, Finset.sum_cons, restrictCoords_add,
            restrictCoords_smul, ih]
      rw [hlin]
      have hsub : Finset.Ioc r r_max ⊆ Finset.range (r_max + 1) := fun r' hr' ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hr').2)
      refine (Finset.sum_subset hsub fun r' hr' hnot ↦ ?_).symm
      have hle : r' ≤ r := by
        rw [Finset.mem_range] at hr'
        by_contra hgt
        exact hnot (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      rw [hzero_in k r' hle θ_k s b, smul_zero]
    rw [hmap]
    calc
      ‖∑ r' ∈ Finset.Ioc r r_max,
          α r' • restrictCoords (activeCoords k)ᶜ (g_comp k r' θ_k s b)‖
        ≤ ∑ r' ∈ Finset.Ioc r r_max,
            ‖α r' • restrictCoords (activeCoords k)ᶜ (g_comp k r' θ_k s b)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r' ∈ Finset.Ioc r r_max, α r' * G_max := by
          refine Finset.sum_le_sum fun r' _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hα r')]
          exact mul_le_mul_of_nonneg_left
            ((norm_restrictCoords_le _ _).trans (hnorm k r' θ_k s b)) (hα r')
      _ = G_max * ∑ r' ∈ Finset.Ioc r r_max, α r' := by
          rw [← Finset.sum_mul, mul_comm]
  set p_s : PMF (A k) := ProbabilityTheory.gibbsPMF 1
    (fun b ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s b)
  set gSum : A k → EuclideanSpace ℝ (Fin d) := fun b ↦
    ∑ r' ∈ Finset.range (r_max + 1), α r' • g_comp k r' θ_k s b
  have hsub : restrictCoords (activeCoords k)ᶜ
      (hierarchicalGradLogVec r_max α f_comp g_comp k θ_k s a_k) =
      restrictCoords (activeCoords k)ᶜ (gSum a_k) -
        ∑ a' : A k, (p_s a').toReal • restrictCoords (activeCoords k)ᶜ (gSum a') := by
    change restrictCoords (activeCoords k)ᶜ (gSum a_k - ∑ a' : A k, (p_s a').toReal • gSum a') = _
    have hneg : ∀ u v : EuclideanSpace ℝ (Fin d),
        restrictCoords (activeCoords k)ᶜ (u - v) =
          restrictCoords (activeCoords k)ᶜ u - restrictCoords (activeCoords k)ᶜ v := fun u v ↦ by
      rw [sub_eq_add_neg, restrictCoords_add, ← neg_one_smul ℝ v, restrictCoords_smul,
        neg_one_smul, ← sub_eq_add_neg]
    rw [hneg]
    congr 1
    induction (Finset.univ : Finset (A k)) using Finset.cons_induction with
    | empty => simp
    | cons b S_a hb ih =>
      rw [Finset.sum_cons, Finset.sum_cons, restrictCoords_add, restrictCoords_smul, ih]
  rw [hsub]
  calc
    ‖restrictCoords (activeCoords k)ᶜ (gSum a_k) -
        ∑ a' : A k, (p_s a').toReal • restrictCoords (activeCoords k)ᶜ (gSum a')‖
      ≤ ‖restrictCoords (activeCoords k)ᶜ (gSum a_k)‖ +
          ‖∑ a' : A k, (p_s a').toReal • restrictCoords (activeCoords k)ᶜ (gSum a')‖ :=
        norm_sub_le _ _
    _ ≤ G_max * ∑ r' ∈ Finset.Ioc r r_max, α r' +
          ∑ a' : A k, (p_s a').toReal * (G_max * ∑ r' ∈ Finset.Ioc r r_max, α r') := by
        refine add_le_add (hcomp_out a_k)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ ↦ ?_))
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hcomp_out a') ENNReal.toReal_nonneg
    _ = 2 * G_max * ∑ r' ∈ Finset.Ioc r r_max, α r' := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        ring

end HierarchicalSoftmax

end Papers.arxiv_2109_11692
