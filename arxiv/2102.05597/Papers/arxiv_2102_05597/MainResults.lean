module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved Markov chains", arXiv:2102.05597, https://arxiv.org/abs/2102.05597. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05597.Curvature
public import Papers.arxiv_2102_05597.EntropicCutoff
public import Papers.arxiv_2102_05597.VarentropyEstimate

import PaperLib.Probability.MarkovChain.RelaxationTime

/-!
# Varentropy Estimate, Main Cutoff Criterion, Product Condition, and Volume-Growth Corollaries

Formalization of the main general-chain cutoff results of Justin Salez, *Cutoff for non-negatively
curved Markov chains* (`arXiv:2102.05597v2`):

1. **Varentropy estimate under non-negative curvature**: eventual bound
   $\mathscr{V}_{\mathrm{KL}}^\star(t_{\mathrm{mix}}(\varepsilon)) \le
   18\,t_{\mathrm{mix}}(\varepsilon)(1 + \log \Delta)^2 \lesssim
   t_{\mathrm{mix}}(\varepsilon)(\log \Delta)^2$ whenever $\sqrt{t_{\mathrm{rel}}} \ll
   t_{\mathrm{mix}}(\varepsilon)$.
2. **Main cutoff criterion**: ratio cutoff, continuous-time cutoff, the
   quantitative window bound $t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon)
   \lesssim \sqrt{t_{\mathrm{mix}}(1/4)}\,t_{\mathrm{rel}}\log \Delta$, and unconditional entropic
   cutoff-time characterization under $t_{\mathrm{mix}}(\varepsilon) \gg (t_{\mathrm{rel}}\log
   \Delta)^2$.
3. **Product condition**: derivation of $t_{\mathrm{rel}} \ll
   t_{\mathrm{mix}}(\varepsilon)$ from entropic concentration, from the
   refined sparsity-product condition, and from ratio cutoff for reversible irreducible chains.
4. **Volume-growth Moore bound, diameter criterion, and expansion cutoff**:
   $|X| \le \Delta^{\mathrm{diam}(X) + 1}$, diameter cutoff criterion
   $\mathrm{diam}(X) \gg (t_{\mathrm{rel}}\log \Delta)^2$, and expansion cutoff criterion
   $t_{\mathrm{rel}} \ll (\log |X|)^{1/2} / (\log \Delta)^{3/2}$.

## Main declarations

* **Varentropy estimate**:
  `tendsto_ctmcMixingTime_div_sqrt_relaxTime_atTop_iff`,
  `eventually_diam_div_four_le_ctmcMixingTime`,
  `eventually_maxRelVarentropy_ctmcMixingTime_le_eighteen`,
  `exists_eventually_maxRelVarentropy_ctmcMixingTime_le`.
* **Main cutoff criterion**:
  `tendsto_ctmcMixingTime_div_sq_relaxTime_mul_log_sparsity_atTop_iff`,
  `hasRatioCutoff_of_nonneg_curvature`,
  `hasContCutoff_of_nonneg_curvature`,
  `exists_eventually_ctmcMixingTime_sub_le_of_nonneg_curvature`,
  `tendsto_div_ctmcMixingTime_one_of_nonneg_curvature`.
* **Product condition**:
  `tendsto_ctmcMixingTime_div_relaxTime_atTop_of_entropic_concentration`,
  `tendsto_ctmcMixingTime_div_relaxTime_atTop_of_sparse`,
  `tendsto_ctmcMixingTime_div_relaxTime_atTop_of_hasRatioCutoff_of_isReversibleMeasure`.
* **Moore bound, diameter criterion & expansion cutoff**:
  `card_le_sparsity_pow_supportDiam_add_one`,
  `log_card_div_log_sparsity_sub_one_le_supportDiam`,
  `hasRatioCutoff_of_supportDiam_div_sq_tendsto_atTop`,
  `hasRatioCutoff_of_relaxTime_ll_sqrt_log_card_div_log_sparsity`,
  `hasContCutoff_of_relaxTime_ll_sqrt_log_card_div_log_sparsity`.

## Source correspondence

Compiled source: `draft.tex` (`arXiv:2102.05597v2`), Sections 1.1,
1.3, 2.1, and 2.3:
* `\label{th:varentropy}`: `eventually_maxRelVarentropy_ctmcMixingTime_le_eighteen`,
  `exists_eventually_maxRelVarentropy_ctmcMixingTime_le`.
* `\label{th:main}`, `\label{assume:sparse}` & `\label{rk:location}`:
  `hasRatioCutoff_of_nonneg_curvature`, `hasContCutoff_of_nonneg_curvature`,
  `exists_eventually_ctmcMixingTime_sub_le_of_nonneg_curvature`,
  `tendsto_div_ctmcMixingTime_one_of_nonneg_curvature`.
* `\label{def:product}`:
  `tendsto_ctmcMixingTime_div_relaxTime_atTop_of_entropic_concentration`,
  `tendsto_ctmcMixingTime_div_relaxTime_atTop_of_sparse`,
  `tendsto_ctmcMixingTime_div_relaxTime_atTop_of_hasRatioCutoff_of_isReversibleMeasure`.
* `\label{co:main}` & `\label{assume:expand}`:
  `card_le_sparsity_pow_supportDiam_add_one`,
  `log_card_div_log_sparsity_sub_one_le_supportDiam`,
  `hasRatioCutoff_of_supportDiam_div_sq_tendsto_atTop`,
  `hasRatioCutoff_of_relaxTime_ll_sqrt_log_card_div_log_sparsity`,
  `hasContCutoff_of_relaxTime_ll_sqrt_log_card_div_log_sparsity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05597

open Matrix
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology ProbabilityTheory
open Filter Finset ProbabilityTheory



/-! ### 1. Varentropy estimate under non-negative curvature -/

section VarentropyEstimateMain

/-- Equivalence between the division-by-zero-immune divergence form
$t_{\mathrm{mix}}(\varepsilon) / \sqrt{t_{\mathrm{rel}}} \to \infty$ and
$\sqrt{t_{\mathrm{rel}}} / t_{\mathrm{mix}}(\varepsilon) \to 0$ paired with eventual strict
positivity of $t_{\mathrm{mix}}(\varepsilon)$. -/
theorem tendsto_ctmcMixingTime_div_sqrt_relaxTime_atTop_iff {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n)) (ε : ℝ) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)))
        atTop atTop ↔
      (∀ᶠ n in atTop, 0 < (P n - 1).ctmcMixingTime (π n) ε) ∧
        Tendsto (fun n ↦ Real.sqrt ((relaxTime (P n)) (π n)) / (P n - 1).ctmcMixingTime (π n) ε)
          atTop (𝓝 0) := by
  have hsq_pos : ∀ n, 0 < Real.sqrt ((relaxTime (P n)) (π n)) := fun n ↦
    Real.sqrt_pos.mpr (relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n))
  refine ⟨fun h ↦ ?_, fun ⟨hpos, hzero⟩ ↦ ?_⟩
  · have hpos : ∀ᶠ n in atTop, 0 < (P n - 1).ctmcMixingTime (π n) ε := by
      filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
      exact (div_pos_iff_of_pos_right (hsq_pos n)).mp hn
    exact ⟨hpos, (tendsto_inv_atTop_zero.comp h).congr fun n ↦ inv_div _ _⟩
  · have hwithin : Tendsto
        (fun n ↦ Real.sqrt ((relaxTime (P n)) (π n)) / (P n - 1).ctmcMixingTime (π n) ε)
        atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
        (hpos.mono fun n hn ↦ div_pos (hsq_pos n) hn)
    exact (tendsto_inv_nhdsGT_zero.comp hwithin).congr fun n ↦ inv_div _ _

/-- Under $\sqrt{t_{\mathrm{rel}}} \ll t_{\mathrm{mix}}(\varepsilon)$ (with $|X_n| \ge 3$),
the mixing time diverges and eventually satisfies $\mathrm{diam}(X_n) / 4 \le
t_{\mathrm{mix}}^{(n)}(\varepsilon)$. -/
theorem eventually_diam_div_four_le_ctmcMixingTime {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hdiv : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)))
      atTop atTop) :
    ∀ᶠ n in atTop, ((supportDiam (P n)) (hSymm n) : ℝ) / 4 ≤ (P n - 1).ctmcMixingTime (π n) ε := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have htmix_top : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)) hdiv)
    have hhalf := half_le_relaxTime_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
    have hsq_pos : 0 < Real.sqrt ((relaxTime (P n)) (π n)) := Real.sqrt_pos.mpr (by linarith)
    calc Real.sqrt (1 / 2) *
            ((P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)))
        ≤ Real.sqrt ((relaxTime (P n)) (π n)) *
            ((P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n))) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhalf)
            (div_nonneg (ctmcMixingTime_nonneg _ _ _) hsq_pos.le)
      _ = (P n - 1).ctmcMixingTime (π n) ε := mul_div_cancel₀ _ hsq_pos.ne'
  have hsqrt_t : ∀ᶠ n in atTop,
      Real.sqrt (8 * (P n - 1).ctmcMixingTime (π n) ε / (1 - ε)) ≤
        (P n - 1).ctmcMixingTime (π n) ε := by
    filter_upwards [htmix_top.eventually (eventually_ge_atTop (8 / (1 - ε)))] with n hn
    have ht_pos : 0 < (P n - 1).ctmcMixingTime (π n) ε := (div_pos (by norm_num) h1ε).trans_le hn
    refine Real.sqrt_le_iff.mpr ⟨ht_pos.le, ?_⟩
    rw [div_le_iff₀ h1ε] at hn ⊢; nlinarith
  have hsqrt_rel : ∀ᶠ n in atTop,
      Real.sqrt (8 * (relaxTime (P n)) (π n) / (1 - ε)) ≤ (P n - 1).ctmcMixingTime (π n) ε := by
    filter_upwards [hdiv.eventually (eventually_ge_atTop (Real.sqrt (8 / (1 - ε))))] with n hn
    have hsq_pos : 0 < Real.sqrt ((relaxTime (P n)) (π n)) :=
      Real.sqrt_pos.mpr (relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n))
    rw [show 8 * (relaxTime (P n)) (π n) / (1 - ε) =
        (8 / (1 - ε)) * (relaxTime (P n)) (π n) by ring, Real.sqrt_mul (by positivity)]
    exact (le_div_iff₀ hsq_pos).mp hn
  filter_upwards [hsqrt_t, hsqrt_rel] with n hst hsr
  have : Nonempty (X n) := Fintype.card_pos_iff.mp (by have := hcard n; omega)
  linarith [supportDiam_le_two_mul_ctmcMixingTime_add_sqrt (hSymm n) (hP n) (hIrr n)
    (hπ n) (hstat n) hε0 hε1]

/-- **Varentropy estimate under non-negative curvature (explicit constant form)**: for a sequence
of non-negatively curved irreducible Markov chains with symmetric support on $|X_n| \ge 3$ states,
if $\sqrt{t_{\mathrm{rel}}} \ll t_{\mathrm{mix}}(\varepsilon)$ for fixed $\varepsilon \in (0, 1)$,
then eventually
$\mathscr{V}_{\mathrm{KL}}^\star(t_{\mathrm{mix}}(\varepsilon)) \le
18\,t_{\mathrm{mix}}(\varepsilon)(1 + \log \Delta)^2$. -/
theorem eventually_maxRelVarentropy_ctmcMixingTime_le_eighteen {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hdiv : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)))
      atTop atTop) :
    ∀ᶠ n in atTop,
      (maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε) ≤
        18 * (P n - 1).ctmcMixingTime (π n) ε * (1 + Real.log ((sparsity (P n)) (hSymm n))) ^ 2
            := by
  filter_upwards [eventually_diam_div_four_le_ctmcMixingTime hcard hSymm hP hIrr hπ hstat
    hε0 hε1 hdiv] with n hdiam_le
  have : Nonempty (X n) := Fintype.card_pos_iff.mp (by have := hcard n; omega)
  have hvar := maxRelVarentropy_le_two_mul_mul_lipNorm_sq (hP n) (hIrr n) (hCurv n) (π n)
    (ctmcMixingTime_nonneg _ _ _) fun o ↦
      lipNorm_log_heatKernel_div_le (hSymm n) (hP n) (hIrr n) (by have := hcard n; omega)
        (hπ n) (hstat n) o hdiam_le
  linarith [show 2 * (P n - 1).ctmcMixingTime (π n) ε *
      (3 * (1 + Real.log ((sparsity (P n)) (hSymm n)))) ^ 2 =
      18 * (P n - 1).ctmcMixingTime (π n) ε *
        (1 + Real.log ((sparsity (P n)) (hSymm n))) ^ 2 by ring]

/-- **Varentropy estimate under non-negative curvature (asymptotic form)**: under non-negative
curvature, symmetric support, $|X_n| \ge 3$, and $\sqrt{t_{\mathrm{rel}}} \ll
t_{\mathrm{mix}}(\varepsilon)$, there exists $C > 0$ such that eventually
$\mathscr{V}_{\mathrm{KL}}^\star(t_{\mathrm{mix}}(\varepsilon)) \le
C\,t_{\mathrm{mix}}(\varepsilon)(\log \Delta)^2$. -/
theorem exists_eventually_maxRelVarentropy_ctmcMixingTime_le {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hdiv : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)))
      atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε) ≤
        C * (P n - 1).ctmcMixingTime (π n) ε * (Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨18 * (1 + 1 / Real.log 2) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_maxRelVarentropy_ctmcMixingTime_le_eighteen hcard hSymm hP hIrr
    hCurv hπ hstat hε0 hε1 hdiv] with n hle
  have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
    Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
  have h1_le : 1 ≤ (1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)) := by
    rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
  have hsq : (1 + Real.log ((sparsity (P n)) (hSymm n))) ^ 2 ≤
      (1 + 1 / Real.log 2) ^ 2 * (Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have ht_nn : 0 ≤ (P n - 1).ctmcMixingTime (π n) ε := ctmcMixingTime_nonneg _ _ _
  calc (maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)
      ≤ 18 * (P n - 1).ctmcMixingTime (π n) ε *
          (1 + Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := hle
    _ ≤ 18 * (P n - 1).ctmcMixingTime (π n) ε *
          ((1 + 1 / Real.log 2) ^ 2 * (Real.log ((sparsity (P n)) (hSymm n))) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 18 * (1 + 1 / Real.log 2) ^ 2 * (P n - 1).ctmcMixingTime (π n) ε *
          (Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by ring

end VarentropyEstimateMain

/-! ### 2. Main cutoff criterion and window bound -/

section MainCutoffResult

/-- Equivalence between the division-by-zero-immune divergence form of the sparsity-product
condition $t_{\mathrm{mix}}(\varepsilon) / (t_{\mathrm{rel}} \log \Delta)^2 \to \infty$ and
$(t_{\mathrm{rel}} \log \Delta)^2 / t_{\mathrm{mix}}(\varepsilon) \to 0$ paired with eventual
strict positivity of $t_{\mathrm{mix}}(\varepsilon)$. -/
theorem tendsto_ctmcMixingTime_div_sq_relaxTime_mul_log_sparsity_atTop_iff {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n))
    (hSymm : ∀ n, (HasSymmSupport (P n))) (hP : ∀ n, IsStochasticMatrix (P n))
    (hIrr : ∀ n, (P n).IsIrreducible) (hπ : ∀ n, IsProbDist (π n))
    (hstat : ∀ n, IsStationaryMeasure (P n) (π n)) (ε : ℝ) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop ↔
      (∀ᶠ n in atTop, 0 < (P n - 1).ctmcMixingTime (π n) ε) ∧
        Tendsto (fun n ↦ ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 /
          (P n - 1).ctmcMixingTime (π n) ε) atTop (𝓝 0) := by
  have hden_pos : ∀ n, 0 < ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
    fun n ↦ sq_pos_of_pos <| mul_pos
      (relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n))
      (Real.log_pos (lt_of_lt_of_le one_lt_two
        (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))))
  refine ⟨fun h ↦ ?_, fun ⟨hpos, hzero⟩ ↦ ?_⟩
  · have hpos : ∀ᶠ n in atTop, 0 < (P n - 1).ctmcMixingTime (π n) ε := by
      filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
      exact (div_pos_iff_of_pos_right (hden_pos n)).mp hn
    exact ⟨hpos, (tendsto_inv_atTop_zero.comp h).congr fun n ↦ inv_div _ _⟩
  · have hwithin : Tendsto (fun n ↦
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 /
          (P n - 1).ctmcMixingTime (π n) ε) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
        (hpos.mono fun n hn ↦ div_pos (hden_pos n) hn)
    exact (tendsto_inv_nhdsGT_zero.comp hwithin).congr fun n ↦ inv_div _ _

private lemma tendsto_div_sqrt_relaxTime_of_div_sq_relaxTime_mul_log {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n))
    (hSymm : ∀ n, (HasSymmSupport (P n))) (hP : ∀ n, IsStochasticMatrix (P n))
    (hIrr : ∀ n, (P n).IsIrreducible) (hπ : ∀ n, IsProbDist (π n))
    (hstat : ∀ n, IsStationaryMeasure (P n) (π n)) {ε : ℝ}
    (hsparse : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)))
      atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := (Real.sqrt (1 / 2) ^ 3) * (Real.log 2) ^ 2
  refine tendsto_atTop_mono (fun n ↦ ?_) (Tendsto.const_mul_atTop (by positivity : 0 < c) hsparse)
  have hhalf := half_le_relaxTime_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have htrel_pos : 0 < (relaxTime (P n)) (π n) := by linarith
  have hsq_pos : 0 < Real.sqrt ((relaxTime (P n)) (π n)) := Real.sqrt_pos.mpr htrel_pos
  have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
    Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
  have hden_pos : 0 < ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
    sq_pos_of_pos (mul_pos htrel_pos (hlog2.trans_le hlog_ge))
  have hle_den : c * Real.sqrt ((relaxTime (P n)) (π n)) ≤
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by
    have hsq3 : Real.sqrt (1 / 2) ^ 3 ≤ Real.sqrt ((relaxTime (P n)) (π n)) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hhalf) 3
    have hsq4 : Real.sqrt ((relaxTime (P n)) (π n)) ^ 3 * Real.sqrt ((relaxTime (P n)) (π n)) =
        ((relaxTime (P n)) (π n)) ^ 2 := by
      rw [show Real.sqrt ((relaxTime (P n)) (π n)) ^ 3 * Real.sqrt ((relaxTime (P n)) (π n)) =
        (Real.sqrt ((relaxTime (P n)) (π n)) ^ 2) ^ 2 by ring, Real.sq_sqrt htrel_pos.le]
    calc c * Real.sqrt ((relaxTime (P n)) (π n))
        = (Real.sqrt (1 / 2) ^ 3 * Real.sqrt ((relaxTime (P n)) (π n))) * (Real.log 2) ^ 2 := by
          dsimp only [c]; ring
      _ ≤ (Real.sqrt ((relaxTime (P n)) (π n)) ^ 3 * Real.sqrt ((relaxTime (P n)) (π n))) *
            (Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsq3 hsq_pos.le)
            (pow_le_pow_left₀ hlog2.le hlog_ge 2) (sq_nonneg _) (by positivity)
      _ = ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by
          rw [hsq4, mul_pow]
  calc c * ((P n - 1).ctmcMixingTime (π n) ε /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2)
      = (P n - 1).ctmcMixingTime (π n) ε *
          (c / ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) := by ring
    _ ≤ (P n - 1).ctmcMixingTime (π n) ε * (1 / Real.sqrt ((relaxTime (P n)) (π n))) := by
        refine mul_le_mul_of_nonneg_left ?_ (ctmcMixingTime_nonneg _ _ _)
        rw [div_le_div_iff₀ hden_pos hsq_pos, one_mul]; exact hle_den
    _ = (P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)) := by ring

private lemma entropic_concentration_of_nonneg_curvature {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsparse : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
      ((relaxTime (P n)) (π n) *
        (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))))
      atTop atTop := by
  have hsqrt := tendsto_div_sqrt_relaxTime_of_div_sq_relaxTime_mul_log hcard hSymm hP hIrr hπ
    hstat hsparse
  obtain ⟨C, hC, hvar⟩ := exists_eventually_maxRelVarentropy_ctmcMixingTime_le hcard hSymm hP hIrr
    hCurv hπ hstat hε0 hε1 hsqrt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htmix_top : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (Tendsto.const_mul_atTop (by positivity : 0 < ((1 / 2 : ℝ) * Real.log 2) ^ 2) hsparse)
    have hhalf := half_le_relaxTime_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
    have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
      Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
    have hle : ((1 / 2 : ℝ) * Real.log 2) ^ 2 ≤
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul hhalf hlog_ge hlog2.le (by linarith)) 2
    have hden_pos : 0 < ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
      lt_of_lt_of_le (by positivity) hle
    calc ((1 / 2 : ℝ) * Real.log 2) ^ 2 * ((P n - 1).ctmcMixingTime (π n) ε /
            ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2)
        ≤ ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 *
            ((P n - 1).ctmcMixingTime (π n) ε /
              ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg (ctmcMixingTime_nonneg _ _ _) hden_pos.le)
      _ = (P n - 1).ctmcMixingTime (π n) ε := mul_div_cancel₀ _ hden_pos.ne'
  have hsqrt_div : Tendsto (fun n ↦ Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε /
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hsparse
  let K : ℝ := 1 / Real.log 2 + Real.sqrt C
  have hK : 0 < K := by positivity
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (inv_pos.mpr hK) hsqrt_div)
  filter_upwards [hvar, htmix_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hvn ht1
  have ht_pos : 0 < (P n - 1).ctmcMixingTime (π n) ε := by linarith
  have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
    Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
  have hlog_pos : 0 < Real.log ((sparsity (P n)) (hSymm n)) := hlog2.trans_le hlog_ge
  have h1_le : 1 ≤ (1 / Real.log 2) * Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
      Real.log ((sparsity (P n)) (hSymm n)) := by
    have hsq1 : 1 ≤ Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) := by
      simpa using Real.sqrt_le_sqrt ht1
    have hlog1 : 1 ≤ (1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)) := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
    nlinarith
  have hsqrt_v : Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)) ≤
      Real.sqrt C * Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
        Real.log ((sparsity (P n)) (hSymm n)) := by
    calc Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε))
        ≤ Real.sqrt (C * (P n - 1).ctmcMixingTime (π n) ε *
            (Real.log ((sparsity (P n)) (hSymm n))) ^ 2) := Real.sqrt_le_sqrt hvn
      _ = Real.sqrt (C * (P n - 1).ctmcMixingTime (π n) ε) *
            Real.sqrt ((Real.log ((sparsity (P n)) (hSymm n))) ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt C * Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
            Real.log ((sparsity (P n)) (hSymm n)) := by
          rw [Real.sqrt_mul hC.le, Real.sqrt_sq hlog_pos.le]
  have hden_le : (relaxTime (P n)) (π n) *
      (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε))) ≤
      K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)))) := by
    have hsum : 1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)) ≤
        K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
          Real.log ((sparsity (P n)) (hSymm n))) := by dsimp only [K]; linarith
    calc (relaxTime (P n)) (π n) *
            (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))
        ≤ (relaxTime (P n)) (π n) * (K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
            Real.log ((sparsity (P n)) (hSymm n)))) :=
          mul_le_mul_of_nonneg_left hsum htrel_pos.le
      _ = K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
            ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)))) := by ring
  have hden1_pos : 0 < (relaxTime (P n)) (π n) *
      (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε))) :=
    mul_pos htrel_pos (by
      linarith [Real.sqrt_nonneg
        ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε))])
  have hrew : K⁻¹ * Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε /
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) =
      (P n - 1).ctmcMixingTime (π n) ε /
        (K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))))) := by
    rw [Real.sqrt_div ht_pos.le, Real.sqrt_sq (mul_pos htrel_pos hlog_pos).le]
    have hsq_ne : Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    rw [show K⁻¹ * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)))) =
        (Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
          Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε)) /
          (K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) ε) *
            ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))))) by
      field_simp [hK.ne', hsq_ne, (mul_pos htrel_pos hlog_pos).ne']]
    rw [← sq, Real.sq_sqrt ht_pos.le]
  rw [hrew]
  exact div_le_div_of_nonneg_left ht_pos.le hden1_pos hden_le

/-- **Main cutoff criterion (ratio cutoff)**: a sequence of irreducible, non-negatively curved
Markov chains with symmetric support on $|X_n| \ge 3$ states satisfying
$t_{\mathrm{mix}}(\varepsilon) \gg (t_{\mathrm{rel}} \log \Delta)^2$ for every
$\varepsilon \in (0, 1)$ exhibits ratio cutoff (`HasRatioCutoff`). -/
theorem hasRatioCutoff_of_nonneg_curvature {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hsparse : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop) :
    HasRatioCutoff P π :=
  hasRatioCutoff_of_entropic_concentration hP hIrr hπ hstat fun ε hεhalf hε1 ↦
    entropic_concentration_of_nonneg_curvature hcard hSymm hP hIrr hCurv hπ hstat
      (by linarith) hε1 (hsparse ε (by linarith) hε1)

/-- **Main cutoff criterion (continuous-time cutoff)**: for a sequence of irreducible,
non-negatively curved Markov chains with symmetric support on $|X_n| \ge 3$ states satisfying
$t_{\mathrm{mix}}(\varepsilon) \gg (t_{\mathrm{rel}} \log \Delta)^2$ for every
$\varepsilon \in (0, 1)$, the worst-case total-variation profiles exhibit continuous-time cutoff
(`ProbabilityTheory.HasContCutoff`) at scale $t_{\mathrm{mix}}^{(n)}(1/4)$. -/
theorem hasContCutoff_of_nonneg_curvature {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hsparse : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop) :
    HasContCutoff (fun n t ↦ (P n - 1).ctmcMaxTvDist (π n) t)
      (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)) :=
  hasContCutoff_of_hasRatioCutoff hP hIrr hπ hstat
    (hasRatioCutoff_of_nonneg_curvature hcard hSymm hP hIrr hCurv hπ hstat hsparse)

/-- **Main cutoff criterion (quantitative window bound)**: for a sequence of irreducible,
non-negatively curved Markov chains with symmetric support on $|X_n| \ge 3$ states satisfying
$t_{\mathrm{mix}}(\eta) \gg (t_{\mathrm{rel}} \log \Delta)^2$ for every $\eta \in (0, 1)$, for
every $\varepsilon \in (0, 1/2)$ there exists $C > 0$ such that eventually
$t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon) \le
C \sqrt{t_{\mathrm{mix}}(1/4)}\,t_{\mathrm{rel}} \log \Delta$. -/
theorem exists_eventually_ctmcMixingTime_sub_le_of_nonneg_curvature {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n))
    (hSymm : ∀ n, (HasSymmSupport (P n))) (hP : ∀ n, IsStochasticMatrix (P n))
    (hIrr : ∀ n, (P n).IsIrreducible) (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hsparse : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (P n - 1).ctmcMixingTime (π n) ε - (P n - 1).ctmcMixingTime (π n) (1 - ε) ≤
        C * Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
          (relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) := by
  have hε1 : ε < 1 := by linarith
  have h1ε0 : 0 < 1 - ε := by linarith
  have h1ε1 : 1 - ε < 1 := by linarith
  obtain ⟨CV, hCV, hvar⟩ := exists_eventually_maxRelVarentropy_ctmcMixingTime_le hcard hSymm hP hIrr
    hCurv hπ hstat h1ε0 h1ε1
    (tendsto_div_sqrt_relaxTime_of_div_sq_relaxTime_mul_log hcard hSymm hP hIrr hπ
      hstat (hsparse (1 - ε) h1ε0 h1ε1))
  have ht14_top : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)) atTop atTop :=
    (hasContCutoff_of_nonneg_curvature hcard hSymm hP hIrr hCurv hπ hstat hsparse).1
  have hle_two_14 : ∀ᶠ n in atTop,
      (P n - 1).ctmcMixingTime (π n) (1 - ε) ≤ 2 * (P n - 1).ctmcMixingTime (π n) (1 / 4) := by
    filter_upwards [ht14_top.eventually (eventually_gt_atTop 0)] with n hpos14
    linarith [ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
      (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : (1 / 4 : ℝ) ≤ 1 - ε)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(2 / ε ^ 2) * (1 / Real.log 2 + Real.sqrt (2 * CV)), by positivity, ?_⟩
  filter_upwards [hvar, hle_two_14, ht14_top.eventually (eventually_ge_atTop (1 : ℝ))]
    with n hvn hle14 ht1
  have hwin := ctmcMixingTime_sub_le_of_maxRelVarentropy (hP n) (hIrr n) (hπ n) (hstat n) hε0 hε1
  have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
    Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
  have hlog_pos : 0 < Real.log ((sparsity (P n)) (hSymm n)) := hlog2.trans_le hlog_ge
  have h1_le : 1 ≤ (1 / Real.log 2) * Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
      Real.log ((sparsity (P n)) (hSymm n)) := by
    have hsq1 : 1 ≤ Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) := by
      simpa using Real.sqrt_le_sqrt ht1
    have hlog1 : 1 ≤ (1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)) := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
    nlinarith
  have hsqrt_v :
      Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) (1 - ε))) ≤
      Real.sqrt (2 * CV) * Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
        Real.log ((sparsity (P n)) (hSymm n)) := by
    have hv2 : (maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) (1 - ε)) ≤
        (2 * CV) * (P n - 1).ctmcMixingTime (π n) (1 / 4) *
          (Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
      hvn.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle14 hCV.le)
        (sq_nonneg _)).trans_eq (by ring)
    calc Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) (1 - ε)))
        ≤ Real.sqrt ((2 * CV) * (P n - 1).ctmcMixingTime (π n) (1 / 4) *
            (Real.log ((sparsity (P n)) (hSymm n))) ^ 2) := Real.sqrt_le_sqrt hv2
      _ = Real.sqrt (2 * CV) * Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
            Real.log ((sparsity (P n)) (hSymm n)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq hlog_pos.le]
  have hsum :
      1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) (1 - ε))) ≤
        (1 / Real.log 2 + Real.sqrt (2 * CV)) *
          Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
          Real.log ((sparsity (P n)) (hSymm n)) := by linarith
  exact hwin.trans <| (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-- **Unconditional entropic cutoff-time characterization under non-negative curvature**:
under non-negative curvature, symmetric support, $|X_n| \ge 3$, and
$t_{\mathrm{mix}}(\eta) \gg (t_{\mathrm{rel}} \log \Delta)^2$ for all $\eta \in (0, 1)$, any
sequence $t_n \ge \mathrm{diam}(X_n) / 4$ solving
$\mathrm{d}_{\mathrm{KL}}^\star(t_n) \asymp 1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_n)}$
automatically satisfies $t_n / t_{\mathrm{mix}}^{(n)}(\varepsilon) \to 1$ for every
$\varepsilon \in (0, 1)$, without any separate varentropy-concentration assumption at $t_n$. -/
theorem tendsto_div_ctmcMixingTime_one_of_nonneg_curvature {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hsparse : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop)
    {t : ℕ → ℝ} (ht_diam : ∀ᶠ n in atTop, ((supportDiam (P n)) (hSymm n) : ℝ) / 4 ≤ t n)
    (hasymp : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᶠ n in atTop,
        c * (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))) ≤
          (maxRelEntropy (P n)) (π n) (t n) ∧
        (maxRelEntropy (P n)) (π n) (t n) ≤
          C * (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ t n / (P n - 1).ctmcMixingTime (π n) ε) atTop (𝓝 1) := by
  have hconc : ∀ η : ℝ, 1 / 2 < η → η < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) η /
        ((relaxTime (P n)) (π n) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) η)))))
        atTop atTop := fun η hηhalf hη1 ↦
    entropic_concentration_of_nonneg_curvature hcard hSymm hP hIrr hCurv hπ hstat
      (by linarith) hη1 (hsparse η (by linarith) hη1)
  obtain ⟨c, C, hc, _, hbound⟩ := hasymp
  have hup := limsup_div_ctmcMixingTime_le_one_of_maxRelEntropy_ge hP hIrr hπ hstat hconc hc
    (hbound.mono fun _ h ↦ h.1) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    zero_lt_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := 1 / Real.log 2 + 3 * Real.sqrt 4 * (1 + 1 / Real.log 2)
  have hK : 0 < K := by positivity
  have hsqrt_14 : Tendsto (fun n ↦ Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4) /
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hsparse (1 / 4) (by norm_num) (by norm_num))
  have ht14_top : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)) atTop atTop :=
    (hasContCutoff_of_nonneg_curvature hcard hSymm hP hIrr hCurv hπ hstat hsparse).1
  have hvar_t : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4) /
      ((relaxTime (P n)) (π n) *
        (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (inv_pos.mpr hK) hsqrt_14)
    filter_upwards [ht_diam, hup, ht14_top.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hdiam htn_le ht1
    have : Nonempty (X n) := Fintype.card_pos_iff.mp (by have := hcard n; omega)
    have ht_nn : 0 ≤ t n := le_trans (by positivity) hdiam
    have ht14_pos : 0 < (P n - 1).ctmcMixingTime (π n) (1 / 4) := by linarith
    have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
    have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
      Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
    have hlog_pos : 0 < Real.log ((sparsity (P n)) (hSymm n)) := hlog2.trans_le hlog_ge
    have hvt : (maxRelVarentropy (P n)) (π n) (t n) ≤
        2 * t n * (3 * (1 + Real.log ((sparsity (P n)) (hSymm n)))) ^ 2 :=
      maxRelVarentropy_le_two_mul_mul_lipNorm_sq (hP n) (hIrr n) (hCurv n) (π n) ht_nn fun o ↦
        lipNorm_log_heatKernel_div_le (hSymm n) (hP n) (hIrr n) (by have := hcard n; omega)
          (hπ n) (hstat n) o hdiam
    have h1log : 1 + Real.log ((sparsity (P n)) (hSymm n)) ≤
        (1 + 1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)) := by
      have h1 : 1 ≤ (1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)) := by
        rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
      linarith
    have hsqrt_v : Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n)) ≤
        3 * Real.sqrt 4 * (1 + 1 / Real.log 2) *
          Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
          Real.log ((sparsity (P n)) (hSymm n)) := by
      have hvt2 : (maxRelVarentropy (P n)) (π n) (t n) ≤
          4 * (P n - 1).ctmcMixingTime (π n) (1 / 4) *
            (3 * ((1 + 1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)))) ^ 2 := by
        have hsq : (3 * (1 + Real.log ((sparsity (P n)) (hSymm n)))) ^ 2 ≤
            (3 * ((1 + 1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h2t : 2 * t n ≤ 4 * (P n - 1).ctmcMixingTime (π n) (1 / 4) := by linarith
        exact hvt.trans (mul_le_mul h2t hsq (sq_nonneg _) (by positivity))
      calc Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))
          ≤ Real.sqrt (4 * (P n - 1).ctmcMixingTime (π n) (1 / 4) *
              (3 * ((1 + 1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)))) ^ 2) :=
            Real.sqrt_le_sqrt hvt2
        _ = 3 * Real.sqrt 4 * (1 + 1 / Real.log 2) *
              Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
              Real.log ((sparsity (P n)) (hSymm n)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by positivity)]; ring
    have h1_le : 1 ≤ (1 / Real.log 2) * Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
        Real.log ((sparsity (P n)) (hSymm n)) := by
      have hsq1 : 1 ≤ Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) := by
        simpa using Real.sqrt_le_sqrt ht1
      have hlog1 : 1 ≤ (1 / Real.log 2) * Real.log ((sparsity (P n)) (hSymm n)) := by
        rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
      nlinarith
    have hden_le : (relaxTime (P n)) (π n) *
        (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))) ≤
        K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)))) := by
      have hsum : 1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n)) ≤
          K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
            Real.log ((sparsity (P n)) (hSymm n))) := by dsimp only [K]; linarith
      exact (mul_le_mul_of_nonneg_left hsum htrel_pos.le).trans_eq (by ring)
    have hden1_pos : 0 < (relaxTime (P n)) (π n) *
        (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))) :=
      mul_pos htrel_pos (by linarith [Real.sqrt_nonneg ((maxRelVarentropy (P n)) (π n) (t n))])
    have hrew : K⁻¹ * Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4) /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) =
        (P n - 1).ctmcMixingTime (π n) (1 / 4) /
          (K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
            ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))))) := by
      rw [Real.sqrt_div ht14_pos.le, Real.sqrt_sq (mul_pos htrel_pos hlog_pos).le]
      have hsq_ne : Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) ≠ 0 :=
        (Real.sqrt_pos.mpr ht14_pos).ne'
      rw [show K⁻¹ * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)))) =
          (Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
            Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4))) /
            (K * (Real.sqrt ((P n - 1).ctmcMixingTime (π n) (1 / 4)) *
              ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))))) by
        field_simp [hK.ne', hsq_ne, (mul_pos htrel_pos hlog_pos).ne']]
      rw [← sq, Real.sq_sqrt ht14_pos.le]
    rw [hrew]
    exact div_le_div_of_nonneg_left ht14_pos.le hden1_pos hden_le
  let t' : ℕ → ℝ := fun n ↦ max 0 (t n)
  have ht_eq : ∀ᶠ n in atTop, t' n = t n :=
    ht_diam.mono fun _ hn ↦ max_eq_right (le_trans (by positivity) hn)
  have hmain := tendsto_div_ctmcMixingTime_one_of_maxRelEntropy_asymp hP hIrr hπ hstat hconc
    (t := t') (fun _ ↦ le_max_left 0 _)
    ⟨c, C, hc, by linarith, by filter_upwards [ht_eq, hbound] with n heq hb; rwa [heq]⟩
    (hvar_t.congr' (by filter_upwards [ht_eq] with n heq; rw [heq])) hε0 hε1
  exact hmain.congr' (by filter_upwards [ht_eq] with n heq; rw [heq])

end MainCutoffResult

/-! ### 3. The product condition -/

section ProductCondition

private lemma tendsto_ctmcMixingTime_div_of_hasRatioCutoff' {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hcut : HasRatioCutoff P π) {ε₁ ε₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1) (hε₂0 : 0 < ε₂)
    (hε₂1 : ε₂ < 1) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε₁ / (P n - 1).ctmcMixingTime (π n) ε₂)
      atTop (𝓝 1) := by
  let δ : ℝ := min (min ε₁ ε₂) (min (1 - ε₁) (1 - ε₂))
  have hδ0 : 0 < δ := lt_min (lt_min hε₁0 hε₂0) (lt_min (sub_pos.mpr hε₁1) (sub_pos.mpr hε₂1))
  have hδ_le_ε₁ : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_ε₂ : δ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_le : ε₁ ≤ 1 - δ := by
    have : δ ≤ 1 - ε₁ := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hε₂_le : ε₂ ≤ 1 - δ := by
    have : δ ≤ 1 - ε₂ := (min_le_right _ _).trans (min_le_right _ _); linarith
  have hlow : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 - δ) /
      (P n - 1).ctmcMixingTime (π n) δ) atTop (𝓝 1) := hcut δ hδ0 (hδ_le_ε₁.trans_lt hε₁1)
  have hhigh : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) δ /
      (P n - 1).ctmcMixingTime (π n) (1 - δ)) atTop (𝓝 1) := by
    have hinv := hlow.inv₀ one_ne_zero; rw [inv_one] at hinv
    exact hinv.congr fun n ↦ inv_div _ _
  have hpos_low : ∀ᶠ n in atTop, 0 < (P n - 1).ctmcMixingTime (π n) (1 - δ) := by
    filter_upwards [hlow.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (ctmcMixingTime_nonneg _ _ _), zero_div] at hn
    exact lt_irrefl 0 hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hpos_low] with n hn
    have h1 := ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
      hε₁0 hε₁_le
    have h2 := ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
      hδ0 hδ_le_ε₂
    have hpos_ε₂ : 0 < (P n - 1).ctmcMixingTime (π n) ε₂ :=
      hn.trans_le (ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
        hε₂0 hε₂_le)
    exact (div_le_div_of_nonneg_left hn.le hpos_ε₂ h2).trans
      (div_le_div_of_nonneg_right h1 hpos_ε₂.le)
  · filter_upwards [hpos_low] with n hn
    have h1 := ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
      hδ0 hδ_le_ε₁
    have h2 := ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
      hε₂0 hε₂_le
    have hpos_ε₂ : 0 < (P n - 1).ctmcMixingTime (π n) ε₂ := hn.trans_le h2
    exact (div_le_div_of_nonneg_right h1 hpos_ε₂.le).trans
      (div_le_div_of_nonneg_left (hn.le.trans (h2.trans (ctmcMixingTime_antitone_of_isIrreducible
        (hP n) (hIrr n) (hπ n) (hstat n) hδ0 hδ_le_ε₂))) hn h2)

/-- **Entropic concentration implies the product condition**: for any sequence of irreducible
stochastic matrices, if the entropic concentration condition holds for all
$\eta \in (1/2, 1)$, then $t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_{\mathrm{rel}}^{(n)} \to \infty$
for every $\varepsilon \in (0, 1)$. -/
theorem tendsto_ctmcMixingTime_div_relaxTime_atTop_of_entropic_concentration {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hconc : ∀ η : ℝ, 1 / 2 < η → η < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) η /
        ((relaxTime (P n)) (π n) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) η)))))
        atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / (relaxTime (P n)) (π n)) atTop atTop := by
  have hcut := hasRatioCutoff_of_entropic_concentration hP hIrr hπ hstat hconc
  have h34_top :
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (3 / 4) / (relaxTime (P n)) (π n))
        atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (hconc (3 / 4) (by norm_num) (by norm_num))
    have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
    have hsq_nn :=
      Real.sqrt_nonneg ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) (3 / 4)))
    exact div_le_div_of_nonneg_left (ctmcMixingTime_nonneg _ _ _) htrel_pos
      (le_mul_of_one_le_right htrel_pos.le (by linarith))
  have hrat := tendsto_ctmcMixingTime_div_of_hasRatioCutoff' hP hIrr hπ hstat hcut
    hε0 hε1 (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hpos34 : ∀ᶠ n in atTop, 0 < (P n - 1).ctmcMixingTime (π n) (3 / 4) := by
    filter_upwards [h34_top.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_pos_iff_of_pos_right
      (relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n))).mp hn
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) h34_top)
  filter_upwards [hpos34, hrat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with n hpos hgt
  have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (((lt_div_iff₀ hpos).mp hgt).le) htrel_pos.le

/-- **The sparsity-product condition implies the product condition**: on $|X_n| \ge 3$ states,
$t_{\mathrm{mix}}^{(n)}(\varepsilon) / (t_{\mathrm{rel}}^{(n)} \log \Delta_n)^2 \to \infty$
implies $t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_{\mathrm{rel}}^{(n)} \to \infty$. -/
theorem tendsto_ctmcMixingTime_div_relaxTime_atTop_of_sparse {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n)) {ε : ℝ}
    (hsparse : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / (relaxTime (P n)) (π n)) atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := (1 / 2 : ℝ) * (Real.log 2) ^ 2
  refine tendsto_atTop_mono (fun n ↦ ?_) (Tendsto.const_mul_atTop (by positivity : 0 < c) hsparse)
  have hhalf := half_le_relaxTime_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have htrel_pos : 0 < (relaxTime (P n)) (π n) := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
    Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
  have hden_pos : 0 < ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
    sq_pos_of_pos (mul_pos htrel_pos (hlog2.trans_le hlog_ge))
  have hle_den : c * (relaxTime (P n)) (π n) ≤
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by
    have hlog_sq : (Real.log 2) ^ 2 ≤ (Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
      pow_le_pow_left₀ hlog2.le hlog_ge 2
    have htrel_sq : (1 / 2 : ℝ) * (relaxTime (P n)) (π n) ≤ ((relaxTime (P n)) (π n)) ^ 2 := by
      nlinarith
    calc c * (relaxTime (P n)) (π n)
        = ((1 / 2 : ℝ) * (relaxTime (P n)) (π n)) * (Real.log 2) ^ 2 := by dsimp only [c]; ring
      _ ≤ ((relaxTime (P n)) (π n)) ^ 2 * (Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
          mul_le_mul htrel_sq hlog_sq (sq_nonneg _) (sq_nonneg _)
      _ = ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2
          := (mul_pow _ _ _).symm
  calc c * ((P n - 1).ctmcMixingTime (π n) ε /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2)
      = (P n - 1).ctmcMixingTime (π n) ε *
          (c / ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) := by ring
    _ ≤ (P n - 1).ctmcMixingTime (π n) ε * (1 / (relaxTime (P n)) (π n)) := by
        refine mul_le_mul_of_nonneg_left ?_ (ctmcMixingTime_nonneg _ _ _)
        rw [div_le_div_iff₀ hden_pos htrel_pos, one_mul]; exact hle_den
    _ = (P n - 1).ctmcMixingTime (π n) ε / (relaxTime (P n)) (π n) := by ring

private lemma spectralGap_eq_one_sub_secondEigenvalue_of_isReversible {X : Type*} [Fintype X]
    [DecidableEq X] [Nontrivial X] {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ}
    (hπ_prob : IsProbDist π) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    (spectralGap P) π = 1 - P.secondEigenvalue := by
  let _ : MeasurableSpace X := ⊤
  have hstat : IsStationaryMeasure P π := hrev.isStationaryMeasure hP
  have hinv := invariant_toMarkovKernel_probDistMeasure hP hπ_prob hstat
  obtain ⟨x₀, x₁, hxne⟩ := exists_pair_ne X
  have hex : ∃ f : X → ℝ, 0 < expectedVar π f := by
    refine ⟨fun x ↦ if x = x₀ then 1 else 0, ?_⟩
    rw [expectedVar_eq_sub_sq hπ_prob]
    have hmean : ∑ x : X, π x * (if x = x₀ then (1 : ℝ) else 0) = π x₀ := by simp
    have hsq : ∑ x : X, π x * (if x = x₀ then (1 : ℝ) else 0) ^ 2 = π x₀ := by simp
    rw [hmean, hsq]
    have hsum : π x₀ + π x₁ ≤ 1 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := ({x₀, x₁} : Finset X))
        (Finset.subset_univ _) fun z _ _ ↦ hπ_prob.nonneg z
      rwa [Finset.sum_pair hxne, hπ_prob.sum_eq_one] at hsub
    have hlt1 : π x₀ < 1 := by linarith [hπ x₁]
    nlinarith [hπ x₀]
  have hdir_id (f : X → ℝ) : (dirichletForm P) π f = l2Inner π f (f - P *ᵥ f) := by
    rw [dirichletForm_def]
    simp only [carreDuChamp_apply, l2Inner_def, Pi.sub_apply, mulVec, dotProduct]
    have h1 : ∑ x : X, ∑ y : X, π x * P x y * (f y) ^ 2 = ∑ x : X, π x * (f x) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, show ∑ x : X, π x * P x y = π y from congrFun hstat y]
    have h2 : ∑ x : X, ∑ y : X, π x * P x y * (f x) ^ 2 = ∑ x : X, π x * (f x) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by
        calc ∑ y : X, π x * P x y * (f x) ^ 2
            = π x * (f x) ^ 2 * ∑ y : X, P x y := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = π x * (f x) ^ 2 := by rw [hP.row_sum x, mul_one]
    have hlhs : ∑ x : X, π x * ((1 / 2 : ℝ) * ∑ y : X, P x y * (f y - f x) * (f y - f x)) =
        (1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
          (π x * P x y * (f y) ^ 2 + π x * P x y * (f x) ^ 2 -
            2 * (π x * (f x * (P x y * f y)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, mul_comm (π x) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hlhs]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    have hrhs : ∑ x : X, π x * (f x * (f x - ∑ y : X, P x y * f y)) =
        (∑ x : X, π x * (f x) ^ 2) - ∑ x : X, π x * (f x * ∑ y : X, P x y * f y) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hrhs]; ring
  refine le_antisymm ?_ ?_
  · rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ_prob)
      (meanZeroEigenvalues hP hrev hπ)
    rw [hj]
    set u : EuclideanSpace ℝ X := (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ X)
    let f : X → ℝ := fun x ↦ u x / √(π x)
    have hmul (x : X) : √(π x) * f x = u x :=
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
    have hmean : ∑ x : X, π x * f x = 0 := by
      have hm : l2Inner π f (fun _ ↦ 1) = 0 := by
        refine (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mp ?_
        rw [show (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ X) = u by
          ext x; exact hmul x]
        exact (meanZeroEigenvectorBasis hP hrev hπ j).2
      simpa [l2Inner_def] using hm
    have hvar1 : expectedVar π f = 1 := by
      rw [expectedVar_eq_sub_sq hπ_prob, hmean]
      have hsq : ∑ x : X, π x * f x ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [star_trivial]
        rw [← hmul x, show √(π x) * f x * (√(π x) * f x) = (√(π x) * √(π x)) * f x ^ 2 by ring,
          Real.mul_self_sqrt (hπ x).le]
      have hnorm : ‖u‖ = 1 := (meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j
      rw [hsq, hnorm]; norm_num
    have heig : P *ᵥ f = meanZeroEigenvalues hP hrev hπ j • f := by
      rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
      exact mulVec_meanZeroEigenvectorBasis hP hrev hπ j
    have hdir_f : (dirichletForm P) π f = 1 - meanZeroEigenvalues hP hrev hπ j := by
      rw [hdir_id f, heig, show f - meanZeroEigenvalues hP hrev hπ j • f =
          (1 - meanZeroEigenvalues hP hrev hπ j) • f by ext x; simp [sub_mul],
        l2Inner_comm, l2Inner_smul_left]
      have hff : l2Inner π f f = 1 := by
        rw [expectedVar_eq_sub_sq hπ_prob, hmean] at hvar1; simpa [l2Inner_def, sq] using hvar1
      rw [hff, mul_one]
    have hpoinc := spectralGap_mul_expectedVar_le_dirichletForm hP hπ_prob hstat f
    rwa [hvar1, mul_one, hdir_f] at hpoinc
  · rw [spectralGap_eq_kernel_spectralGap hP hπ_prob hstat,
      hinv.le_spectralGap_iff_isPoincareConstant (by
        simpa only [expectedVar_eq_kernel_stationaryVar hπ_prob] using hex),
      Kernel.isPoincareConstant_iff]
    intro f
    rw [← expectedVar_eq_kernel_stationaryVar hπ_prob,
      ← dirichletForm_eq_kernel_dirichletEnergy hP hπ_prob hstat]
    set m : ℝ := ∑ y : X, π y * f y
    let g : X → ℝ := fun x ↦ f x - m
    have hg_var : expectedVar π f = l2Inner π g g := by
      rw [expectedVar_def, l2Inner_def]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp [g, m]; ring
    have hg_dir : (dirichletForm P) π f = (dirichletForm P) π g := by
      rw [dirichletForm_def, dirichletForm_def]
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (π x * ·) ?_
      simp only [carreDuChamp_apply, g, sub_sub_sub_cancel_right]
    have hg_mean : l2Inner π g (fun _ ↦ 1) = 0 := by
      simp only [l2Inner_def, g, mul_one, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul, m, sub_self]
    rw [hg_var, hg_dir, hdir_id g]
    let v : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x ↦ √(π x) * g x)
    let b := meanZeroEigenvectorBasis hP hrev hπ
    let T := symmetrizedMarkovRestrict hP hrev hπ
    let w : meanZeroSubmodule π := ⟨v, (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg g).mpr
      hg_mean⟩
    have hgg : l2Inner π g g = ‖w‖ ^ 2 := by
      rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g g, real_inner_self_eq_norm_sq]; rfl
    have hgPg : l2Inner π g (P *ᵥ g) = ⟪w, T w⟫ := by
      rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g (P *ᵥ g)]
      have hPv : (WithLp.toLp 2 (fun x ↦ √(π x) * (P *ᵥ g) x) : EuclideanSpace ℝ X) =
          (symmetrizedMarkov P π).toEuclideanLin v := by
        ext x
        simp only [toLpLin_apply, mulVec, dotProduct, symmetrizedMarkov_apply, PiLp.toLp_apply,
          mul_sum, v]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'; field_simp [hsy]
      rw [hPv]; rfl
    have hsplit : l2Inner π g (g - P *ᵥ g) = ‖w‖ ^ 2 - ⟪w, T w⟫ := by
      rw [show g - P *ᵥ g = g + (-1 : ℝ) • (P *ᵥ g) by ext x; simp [sub_eq_add_neg],
        l2Inner_comm, l2Inner_add_left, l2Inner_smul_left, l2Inner_comm π (P *ᵥ g) g, hgg, hgPg]
      ring
    rw [hgg, hsplit, ← b.sum_sq_norm_inner_right w]
    have hinner_T : ⟪w, T w⟫ =
        ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
          meanZeroEigenvalues hP hrev hπ j * ‖⟪b j, w⟫‖ ^ 2 := by
      rw [← b.sum_inner_mul_inner w (T w)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ) (b j) w,
        apply_meanZeroEigenvectorBasis hP hrev hπ j,
        real_inner_smul_left (meanZeroEigenvectorBasis hP hrev hπ j) w
          (meanZeroEigenvalues hP hrev hπ j),
        real_inner_comm w (b j), Real.norm_eq_abs, sq_abs]
      ring
    rw [hinner_T, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle_j : meanZeroEigenvalues hP hrev hπ j ≤ P.secondEigenvalue := by
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
      exact Finset.le_sup' (meanZeroEigenvalues hP hrev hπ) (Finset.mem_univ j)
    nlinarith [sq_nonneg ‖⟪b j, w⟫‖]

private lemma exp_neg_div_relaxTime_le_two_mul_ctmcMaxTvDist {X : Type*} [Fintype X]
    [DecidableEq X] [Nontrivial X] {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ_prob : IsProbDist π)
    (hrev : IsReversibleMeasure P π) (t : ℝ) :
    Real.exp (-t / (relaxTime P) π) ≤ 2 * (P - 1).ctmcMaxTvDist π t := by
  have hstat : IsStationaryMeasure P π := hrev.isStationaryMeasure hP
  have hπ : ∀ x, 0 < π x := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  have hgap_eq := spectralGap_eq_one_sub_secondEigenvalue_of_isReversible hP hπ_prob hrev hπ
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ_prob)
    (meanZeroEigenvalues hP hrev hπ)
  have hr_eq : meanZeroEigenvalues hP hrev hπ j = 1 - (spectralGap P) π := by
    rw [hgap_eq, secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ, hj]; ring
  set r : ℝ := meanZeroEigenvalues hP hrev hπ j
  set u : EuclideanSpace ℝ X := (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ X)
  let f : X → ℝ := fun x ↦ u x / √(π x)
  have hmul (x : X) : √(π x) * f x = u x :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  have hfne : f ≠ 0 := fun hf ↦ by
    have hu0 : u = 0 := by ext x; rw [← hmul x, congrFun hf x, Pi.zero_apply, mul_zero]; rfl
    have : ‖u‖ = 1 := (meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j
    simp [hu0] at this
  have hmean : ∑ y : X, π y * f y = 0 := by
    have hm : l2Inner π f (fun _ ↦ 1) = 0 := by
      refine (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mp ?_
      rw [show (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ X) = u by
        ext x; exact hmul x]
      exact (meanZeroEigenvectorBasis hP hrev hπ j).2
    simpa [l2Inner_def] using hm
  have heig : P *ᵥ f = r • f := by
    rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
    exact mulVec_meanZeroEigenvectorBasis hP hrev hπ j
  have hpow : ∀ k : ℕ, (P ^ k *ᵥ f) = (r ^ k) • f := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, ← pow_succ]
  have hhk : ∀ x : X, ((heatKernel P) t *ᵥ f) x = Real.exp (-t / (relaxTime P) π) * f x
      := fun x ↦ by
    have hlhs : HasSum
        (fun k : ℕ ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (P ^ k *ᵥ f) x)
        (((heatKernel P) t *ᵥ f) x) := by
      simp only [mulVec, dotProduct]
      exact (hasSum_sum fun y _ ↦ (hasSum_heatKernel_poisson P t x y).mul_right (f y)).congr_fun
        fun k ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hrhs : HasSum
        (fun k : ℕ ↦ (Real.exp (-t) * f x) * ((t * r) ^ k / (k.factorial : ℝ)))
        ((Real.exp (-t) * f x) * Real.exp (t * r)) := by
      have hexp := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * r)).mul_left
        (Real.exp (-t) * f x)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      exact hexp.congr_fun fun k ↦ by simp only [smul_eq_mul]; ring
    have heq_sum := hlhs.unique (hrhs.congr_fun fun k ↦ by
      rw [hpow k, Pi.smul_apply, smul_eq_mul, mul_pow]; ring)
    rw [heq_sum, mul_comm (Real.exp (-t)) (f x), mul_assoc, ← Real.exp_add, mul_comm (f x)]
    congr 2
    rw [show r = 1 - (spectralGap P) π from hr_eq, relaxTime_def, div_inv_eq_mul]; ring
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : X ↦ |f x|)
  set M : ℝ := |f x₀|
  have hM_ge (y : X) : |f y| ≤ M :=
    hx₀.symm ▸ Finset.le_sup' (fun x : X ↦ |f x|) (Finset.mem_univ y)
  have hM_pos : 0 < M := by
    by_contra hM0; push Not at hM0; apply hfne; ext y
    exact abs_eq_zero.mp (le_antisymm ((hM_ge y).trans hM0) (abs_nonneg _))
  have hdiff : |((heatKernel P) t *ᵥ f) x₀| ≤ M * (2 * tvDistVec ((heatKernel P) t x₀) π) := calc
    |((heatKernel P) t *ᵥ f) x₀| = |∑ y : X, ((heatKernel P) t x₀ y - π y) * f y| := by
      simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, hmean, sub_zero]
    _ ≤ ∑ y : X, |(heatKernel P) t x₀ y - π y| * |f y| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ y : X, |(heatKernel P) t x₀ y - π y| * M :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hM_ge y) (abs_nonneg _)
    _ = M * (2 * tvDistVec ((heatKernel P) t x₀) π) := by
      rw [← Finset.sum_mul, tvDistVec_apply]; ring
  have hlhs_abs : |((heatKernel P) t *ᵥ f) x₀| = M * Real.exp (-t / (relaxTime P) π) := by
    rw [hhk x₀, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  have htv_le : tvDistVec ((heatKernel P) t x₀) π ≤ (P - 1).ctmcMaxTvDist π t := by
    rw [show (heatKernel P) t x₀ = Pi.single x₀ (1 : ℝ) ᵥ* NormedSpace.exp (t • (P - 1)) by
      ext y; simp [heatKernel_def, vecMul, dotProduct, Pi.single_apply]]
    exact tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (P - 1) π t (isProbDist_pi_single x₀)
  exact le_of_mul_le_mul_left (hlhs_abs ▸ hdiff.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htv_le (by norm_num)) hM_pos.le)) hM_pos

/-- **Ratio cutoff implies the product condition for reversible chains**: for any sequence of
reversible irreducible Markov chains, `HasRatioCutoff P π` implies
$t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_{\mathrm{rel}}^{(n)} \to \infty$ for every
$\varepsilon \in (0, 1)$. -/
theorem tendsto_ctmcMixingTime_div_relaxTime_atTop_of_hasRatioCutoff_of_isReversibleMeasure
    {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hrev : ∀ n, IsReversibleMeasure (P n) (π n))
    (hcut : HasRatioCutoff P π) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / (relaxTime (P n)) (π n)) atTop atTop := by
  have hstat : ∀ n, IsStationaryMeasure (P n) (π n) := fun n ↦
    (hrev n).isStationaryMeasure (hP n)
  have ht14_top : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)) atTop atTop :=
    (hasContCutoff_of_hasRatioCutoff hP hIrr hπ hstat hcut).1
  have hnontriv : ∀ᶠ n in atTop, Nontrivial (X n) := by
    filter_upwards [ht14_top.eventually (eventually_gt_atTop 0)] with n hpos
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : (P n - 1).ctmcMaxTvDist (π n) 0 ≤ 1 / 4 := by
      refine ctmcMaxTvDist_le_of_forall (by norm_num) fun μ hμ ↦ ?_
      obtain ⟨x₀⟩ := (hπ n).nonempty
      have h1 := hμ.sum_eq_one; have h2 := (hπ n).sum_eq_one
      rw [Fintype.sum_subsingleton _ x₀] at h1 h2
      have hμ_eq : μ = π n := by ext x; rw [Subsingleton.elim x x₀, h1, h2]
      simp [hμ_eq]
    linarith [ctmcMixingTime_le_of_ctmcMaxTvDist_le le_rfl h0]
  rw [tendsto_atTop]; intro M
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let η : ℝ := Real.exp (-2 * B) / 2
  have hη0 : 0 < η := half_pos (Real.exp_pos _)
  have hη1 : η < 1 := by
    have hexp_lt : Real.exp (-2 * B) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [η]; linarith
  have hrat := tendsto_ctmcMixingTime_div_of_hasRatioCutoff' hP hIrr hπ hstat hcut
    hε0 hε1 hη0 hη1
  filter_upwards [hnontriv,
    hrat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hnt hrat_n
  have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  set tη : ℝ := (P n - 1).ctmcMixingTime (π n) η
  have hspec := exp_neg_div_relaxTime_le_two_mul_ctmcMaxTvDist (hP n) (hIrr n) (hπ n) (hrev n) tη
  have htv_η := ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible (hP n) (hIrr n) (hπ n)
    (hstat n) hη0
  have hexp_le : Real.exp (-tη / (relaxTime (P n)) (π n)) ≤ Real.exp (-2 * B) :=
    hspec.trans (by dsimp only [η] at htv_η; linarith)
  have hdiv_ge : 2 * B ≤ tη / (relaxTime (P n)) (π n) := by
    have hlog := Real.exp_le_exp.mp hexp_le
    linarith [show -tη / (relaxTime (P n)) (π n) = -(tη / (relaxTime (P n)) (π n)) by ring]
  have htη_pos : 0 < tη :=
    (div_pos_iff_of_pos_right htrel_pos).mp (lt_of_lt_of_le (by positivity) hdiv_ge)
  have hmix_ge : (1 / 2 : ℝ) * tη ≤ (P n - 1).ctmcMixingTime (π n) ε :=
    ((lt_div_iff₀ htη_pos).mp hrat_n).le
  refine (le_max_left M 1).trans ?_
  calc B = (1 / 2 : ℝ) * (2 * B) := by ring
    _ ≤ (1 / 2 : ℝ) * (tη / (relaxTime (P n)) (π n)) :=
        mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
    _ = ((1 / 2 : ℝ) * tη) / (relaxTime (P n)) (π n) := (mul_div_assoc _ _ _).symm
    _ ≤ (P n - 1).ctmcMixingTime (π n) ε / (relaxTime (P n)) (π n) :=
        div_le_div_of_nonneg_right hmix_ge htrel_pos.le

end ProductCondition

/-! ### 4. Moore bound, diameter criterion, and expansion cutoff -/

section MooreBoundAndExpansionCutoff

/-- **Volume-growth Moore bound**: for an irreducible stochastic matrix $P$ with symmetric support
on $|X| \ge 3$ states, $|X| \le \Delta^{\mathrm{diam}(X) + 1}$. -/
theorem card_le_sparsity_pow_supportDiam_add_one {X : Type*} [Fintype X]
    {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hcard : 3 ≤ Fintype.card X) :
    (Fintype.card X : ℝ) ≤ ((sparsity P) hSymm) ^ ((supportDiam P) hSymm + 1) := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨o⟩ := ‹Nonempty X›
  have hΔ2 : 2 ≤ (sparsity P) hSymm := two_le_sparsity hSymm hP hIrr hcard
  have hΔ_pos : 0 < (sparsity P) hSymm := by linarith
  have hdeg : ∀ u : X,
      ((Finset.univ.filter fun v : X ↦ ((supportGraph P) hSymm).Adj u v).card : ℝ) ≤
        (sparsity P) hSymm := fun u ↦ by
    let N : Finset X := Finset.univ.filter fun v : X ↦ ((supportGraph P) hSymm).Adj u v
    have hsum : (N.card : ℝ) * ((sparsity P) hSymm)⁻¹ ≤ 1 := calc
      (N.card : ℝ) * ((sparsity P) hSymm)⁻¹ = ∑ _v ∈ N, ((sparsity P) hSymm)⁻¹ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ N, P u v := Finset.sum_le_sum fun v hv ↦
            inv_sparsity_le_of_adj (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : X, P u v := Finset.sum_le_univ_sum_of_nonneg (hP.nonneg u)
      _ = 1 := hP.row_sum u
    have hmul := mul_le_mul_of_nonneg_right hsum hΔ_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hΔ_pos.ne', mul_one, one_mul] at hmul
  let S : ℕ → Finset X := fun r ↦ Finset.univ.filter fun x : X ↦ (supportDist P) hSymm o x = r
  have hS_card : ∀ r : ℕ, ((S r).card : ℝ) ≤ ((sparsity P) hSymm) ^ r := by
    intro r
    induction r with
    | zero =>
      have hS0 : S 0 ⊆ {o} := fun x hx ↦ by
        have hd0 : ((supportGraph P) hSymm).dist o x = 0 := (Finset.mem_filter.mp hx).2
        have hreach := (supportGraph_connected_of_isIrreducible hSymm hIrr) o x
        rw [Finset.mem_singleton]
        exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
          (not_not.mpr hreach)).symm
      have h1 : (S 0).card ≤ 1 := (Finset.card_le_card hS0).trans (by simp)
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    | succ r ih =>
      have hsub : S (r + 1) ⊆ (S r).biUnion fun u ↦
          Finset.univ.filter fun v : X ↦ ((supportGraph P) hSymm).Adj u v := by
        intro v hv
        have hdv : ((supportGraph P) hSymm).dist o v = r + 1 := (Finset.mem_filter.mp hv).2
        obtain ⟨w, hw⟩ :=
          (supportGraph_connected_of_isIrreducible hSymm hIrr).exists_walk_length_eq_dist o v
        rw [hdv] at hw
        cases hrev : w.reverse with
        | nil =>
          have : w.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hrev
            simpa using this
          omega
        | @cons _ u _ hvu w' =>
          have hlen_w' : w'.length = r := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          have hdu_le : ((supportGraph P) hSymm).dist o u ≤ r := by
            simpa [hlen_w'] using SimpleGraph.dist_le w'.reverse
          have hdu_ge : r ≤ ((supportGraph P) hSymm).dist o u := by
            have htri := supportDist_triangle_of_isIrreducible hSymm hIrr o u v
            have h1 : (supportDist P) hSymm u v = 1 :=
              (supportDist_eq_one_iff_adj P hSymm).mpr hvu.symm
            have htri' : ((supportGraph P) hSymm).dist o v ≤
                ((supportGraph P) hSymm).dist o u + ((supportGraph P) hSymm).dist u v := htri
            have h1' : ((supportGraph P) hSymm).dist u v = 1 := h1
            omega
          have hdu : (supportDist P) hSymm o u = r := by
            rw [supportDist_def]; omega
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvu.symm⟩⟩
      have hcard_nat : (S (r + 1)).card ≤
          ∑ u ∈ S r, (Finset.univ.filter fun v : X ↦ ((supportGraph P) hSymm).Adj u v).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc ((S (r + 1)).card : ℝ)
          ≤ ∑ u ∈ S r, ((Finset.univ.filter fun v : X ↦
              ((supportGraph P) hSymm).Adj u v).card : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ ∑ _u ∈ S r, (sparsity P) hSymm := Finset.sum_le_sum fun u _ ↦ hdeg u
        _ = ((S r).card : ℝ) * (sparsity P) hSymm := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((sparsity P) hSymm) ^ r * (sparsity P) hSymm :=
            mul_le_mul_of_nonneg_right ih hΔ_pos.le
        _ = ((sparsity P) hSymm) ^ (r + 1) := (pow_succ _ _).symm
  have huniv : (Finset.univ : Finset X) ⊆ (Finset.range ((supportDiam P) hSymm + 1)).biUnion S := by
    intro x _
    exact Finset.mem_biUnion.mpr ⟨(supportDist P) hSymm o x,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (supportDist_le_supportDiam P hSymm o x)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have htot_nat : Fintype.card X ≤ ∑ r ∈ Finset.range ((supportDiam P) hSymm + 1), (S r).card := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card huniv).trans Finset.card_biUnion_le
  have hgeom : ∑ r ∈ Finset.range ((supportDiam P) hSymm + 1), ((sparsity P) hSymm) ^ r ≤
      ((sparsity P) hSymm) ^ ((supportDiam P) hSymm + 1) := by
    have hmul : ((sparsity P) hSymm - 1) *
        ∑ r ∈ Finset.range ((supportDiam P) hSymm + 1), ((sparsity P) hSymm) ^ r =
        ((sparsity P) hSymm) ^ ((supportDiam P) hSymm + 1) - 1 := by
      rw [mul_comm]; exact geom_sum_mul ((sparsity P) hSymm) ((supportDiam P) hSymm + 1)
    have hge1 : 1 ≤ (sparsity P) hSymm - 1 := by linarith
    have hnn : 0 ≤ ∑ r ∈ Finset.range ((supportDiam P) hSymm + 1), ((sparsity P) hSymm) ^ r :=
      Finset.sum_nonneg fun r _ ↦ pow_nonneg hΔ_pos.le r
    nlinarith
  calc (Fintype.card X : ℝ)
      ≤ ∑ r ∈ Finset.range ((supportDiam P) hSymm + 1), ((S r).card : ℝ) := by
        exact_mod_cast htot_nat
    _ ≤ ∑ r ∈ Finset.range ((supportDiam P) hSymm + 1), ((sparsity P) hSymm) ^ r :=
        Finset.sum_le_sum fun r _ ↦ hS_card r
    _ ≤ ((sparsity P) hSymm) ^ ((supportDiam P) hSymm + 1) := hgeom

/-- Logarithmic Moore lower bound on the diameter:
$\log |X| / \log \Delta - 1 \le \mathrm{diam}(X)$. -/
theorem log_card_div_log_sparsity_sub_one_le_supportDiam {X : Type*} [Fintype X]
    {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hcard : 3 ≤ Fintype.card X) :
    Real.log (Fintype.card X : ℝ) / Real.log ((sparsity P) hSymm) - 1 ≤
      ((supportDiam P) hSymm : ℝ) := by
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ2 : 2 ≤ (sparsity P) hSymm := two_le_sparsity hSymm hP hIrr hcard
  have hlog_pos : 0 < Real.log ((sparsity P) hSymm) := Real.log_pos (by linarith)
  have hlog := Real.log_le_log hX_pos (card_le_sparsity_pow_supportDiam_add_one hSymm hP hIrr hcard)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hdiv := (div_le_iff₀ hlog_pos).mpr hlog
  linarith

/-- **Diameter criterion for cutoff**: if a sequence of irreducible, non-negatively curved Markov
chains with symmetric support on $|X_n| \ge 3$ states satisfies
$\mathrm{diam}(X_n) \gg (t_{\mathrm{rel}} \log \Delta)^2$, then it satisfies
$t_{\mathrm{mix}}(\varepsilon) \gg (t_{\mathrm{rel}} \log \Delta)^2$ for every
$\varepsilon \in (0, 1)$ and exhibits ratio cutoff. -/
theorem hasRatioCutoff_of_supportDiam_div_sq_tendsto_atTop {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hdiam : Tendsto (fun n ↦ ((supportDiam (P n)) (hSymm n) : ℝ) /
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop) :
    HasRatioCutoff P π := by
  refine hasRatioCutoff_of_nonneg_curvature hcard hSymm hP hIrr hCurv hπ hstat fun ε hε0 hε1 ↦ ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hdiam_top : Tendsto (fun n ↦ ((supportDiam (P n)) (hSymm n) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (Tendsto.const_mul_atTop (by positivity : 0 < ((1 / 2 : ℝ) * Real.log 2) ^ 2) hdiam)
    have hhalf := half_le_relaxTime_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
    have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
      Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
    have hle : ((1 / 2 : ℝ) * Real.log 2) ^ 2 ≤
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul hhalf hlog_ge hlog2.le (by linarith)) 2
    have hden_pos : 0 < ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
      lt_of_lt_of_le (by positivity) hle
    calc ((1 / 2 : ℝ) * Real.log 2) ^ 2 * (((supportDiam (P n)) (hSymm n) : ℝ) /
            ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2)
        ≤ ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 *
            (((supportDiam (P n)) (hSymm n) : ℝ) /
              ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
      _ = ((supportDiam (P n)) (hSymm n) : ℝ) := mul_div_cancel₀ _ hden_pos.ne'
  have hsqrt_rel_le : ∀ᶠ n in atTop,
      Real.sqrt (8 * (relaxTime (P n)) (π n) / (1 - ε)) ≤ ((supportDiam (P n)) (hSymm n) : ℝ)
          / 2 := by
    let M : ℝ := 64 / ((1 - ε) * (Real.log 2) ^ 2)
    filter_upwards [hdiam.eventually (eventually_ge_atTop M),
      hdiam_top.eventually (eventually_ge_atTop (4 : ℝ))] with n hdn hD4
    have hhalf := half_le_relaxTime_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
    have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
      Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
    have hden_pos : 0 < ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
      sq_pos_of_pos (mul_pos (by linarith) (hlog2.trans_le hlog_ge))
    have hD_ge : M * ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 ≤
        ((supportDiam (P n)) (hSymm n) : ℝ) := (le_div_iff₀ hden_pos).mp hdn
    have hrel_le_den : (relaxTime (P n)) (π n) * ((Real.log 2) ^ 2 / 2) ≤
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by
      have hsq : (Real.log 2) ^ 2 ≤ (Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
        pow_le_pow_left₀ hlog2.le hlog_ge 2
      have htr2 : (relaxTime (P n)) (π n) / 2 ≤ ((relaxTime (P n)) (π n)) ^ 2 := by nlinarith
      rw [mul_pow]
      nlinarith
    have hrad_le_D : 8 * (relaxTime (P n)) (π n) / (1 - ε) ≤
        (((supportDiam (P n)) (hSymm n) : ℝ) / 2) ^ 2 := by
      have hsimp : M * ((relaxTime (P n)) (π n) * ((Real.log 2) ^ 2 / 2)) =
          32 * (relaxTime (P n)) (π n) / (1 - ε) := by
        dsimp only [M]; field_simp [h1ε.ne', hlog2.ne']; ring
      have h1 : 32 * (relaxTime (P n)) (π n) / (1 - ε) ≤ ((supportDiam (P n)) (hSymm n) : ℝ) := by
        calc 32 * (relaxTime (P n)) (π n) / (1 - ε)
            = M * ((relaxTime (P n)) (π n) * ((Real.log 2) ^ 2 / 2)) := hsimp.symm
          _ ≤ M * ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
              mul_le_mul_of_nonneg_left hrel_le_den (by positivity)
          _ ≤ ((supportDiam (P n)) (hSymm n) : ℝ) := hD_ge
      have hD_sq : ((supportDiam (P n)) (hSymm n) : ℝ) ≤
          (((supportDiam (P n)) (hSymm n) : ℝ) / 2) ^ 2 := by
        have h4 : 4 * ((supportDiam (P n)) (hSymm n) : ℝ) ≤
            ((supportDiam (P n)) (hSymm n) : ℝ) * ((supportDiam (P n)) (hSymm n) : ℝ) :=
          mul_le_mul_of_nonneg_right hD4 (Nat.cast_nonneg _)
        linarith [show (((supportDiam (P n)) (hSymm n) : ℝ) / 2) ^ 2 =
          ((supportDiam (P n)) (hSymm n) : ℝ) * ((supportDiam (P n)) (hSymm n) : ℝ) / 4 by ring]
      have htre_nn : 0 ≤ (relaxTime (P n)) (π n) :=
        (relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)).le
      have h8_le_32 : 8 * (relaxTime (P n)) (π n) / (1 - ε) ≤
          32 * (relaxTime (P n)) (π n) / (1 - ε) :=
        div_le_div_of_nonneg_right (by linarith) h1ε.le
      exact h8_le_32.trans (h1.trans hD_sq)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hrad_le_D⟩
  have hmix_ge_diam : ∀ᶠ n in atTop,
      ((supportDiam (P n)) (hSymm n) : ℝ) / 8 ≤ (P n - 1).ctmcMixingTime (π n) ε := by
    filter_upwards [hsqrt_rel_le,
      hdiam_top.eventually (eventually_ge_atTop (16 / (1 - ε)))] with n hsr hDbig
    have : Nonempty (X n) := Fintype.card_pos_iff.mp (by have := hcard n; omega)
    have hlem := supportDiam_le_two_mul_ctmcMixingTime_add_sqrt (hSymm n) (hP n) (hIrr n)
      (hπ n) (hstat n) hε0 hε1
    have hD2 : ((supportDiam (P n)) (hSymm n) : ℝ) / 2 ≤
        2 * (P n - 1).ctmcMixingTime (π n) ε +
          Real.sqrt (8 * (P n - 1).ctmcMixingTime (π n) ε / (1 - ε)) := by linarith
    by_contra hlt
    push Not at hlt
    have hsqrt_lt : Real.sqrt (8 * (P n - 1).ctmcMixingTime (π n) ε / (1 - ε)) ≤
        ((supportDiam (P n)) (hSymm n) : ℝ) / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : 8 * (P n - 1).ctmcMixingTime (π n) ε / (1 - ε) ≤
          ((supportDiam (P n)) (hSymm n) : ℝ) / (1 - ε) := by
        rw [div_le_div_iff_of_pos_right h1ε]; linarith
      have h2 : ((supportDiam (P n)) (hSymm n) : ℝ) / (1 - ε) ≤
          (((supportDiam (P n)) (hSymm n) : ℝ) / 4) ^ 2 := by
        rw [div_le_iff₀ h1ε]
        have hD_pos : 0 < ((supportDiam (P n)) (hSymm n) : ℝ) :=
          (div_pos (by norm_num) h1ε).trans_le hDbig
        have hmul := (div_le_iff₀ h1ε).mp hDbig
        nlinarith
      exact h1.trans h2
    linarith
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8) hdiam)
  filter_upwards [hmix_ge_diam] with n hn
  have hden_nn : 0 ≤ ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
    sq_nonneg _
  calc (1 / 8 : ℝ) * (((supportDiam (P n)) (hSymm n) : ℝ) /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2)
      = (((supportDiam (P n)) (hSymm n) : ℝ) / 8) /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by ring
    _ ≤ (P n - 1).ctmcMixingTime (π n) ε /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
        div_le_div_of_nonneg_right hn hden_nn

/-- **Non-negative curvature and expansion imply ratio cutoff**: a sequence of irreducible,
non-negatively curved Markov chains with symmetric support on $|X_n| \ge 3$ states exhibits ratio
cutoff whenever $t_{\mathrm{rel}} \ll (\log |X_n|)^{1/2} / (\log \Delta)^{3/2}$. -/
theorem hasRatioCutoff_of_relaxTime_ll_sqrt_log_card_div_log_sparsity {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n))
    (hSymm : ∀ n, (HasSymmSupport (P n))) (hP : ∀ n, IsStochasticMatrix (P n))
    (hIrr : ∀ n, (P n).IsIrreducible) (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hexp : Tendsto (fun n ↦ (Real.sqrt (Real.log (Fintype.card (X n) : ℝ)) /
        (Real.log ((sparsity (P n)) (hSymm n))) ^ ((3 : ℝ) / 2)) / (relaxTime (P n)) (π n))
      atTop atTop) :
    HasRatioCutoff P π := by
  refine hasRatioCutoff_of_supportDiam_div_sq_tendsto_atTop hcard hSymm hP hIrr hCurv hπ hstat ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : Tendsto (fun n ↦ ((Real.sqrt (Real.log (Fintype.card (X n) : ℝ)) /
      (Real.log ((sparsity (P n)) (hSymm n))) ^ ((3 : ℝ) / 2)) / (relaxTime (P n)) (π n)) ^ 2)
      atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hexp
  have hratio_eq : ∀ n, ((Real.sqrt (Real.log (Fintype.card (X n) : ℝ)) /
      (Real.log ((sparsity (P n)) (hSymm n))) ^ ((3 : ℝ) / 2)) / (relaxTime (P n)) (π n)) ^ 2 =
      (Real.log (Fintype.card (X n) : ℝ) / Real.log ((sparsity (P n)) (hSymm n))) /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := fun n ↦ by
    have hlogN_nn : 0 ≤ Real.log (Fintype.card (X n) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card (X n) by have := hcard n; omega))
    have hlogΔ_pos : 0 < Real.log ((sparsity (P n)) (hSymm n)) :=
      hlog2.trans_le (Real.log_le_log (by norm_num)
        (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n)))
    have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
    have hrpow : ((Real.log ((sparsity (P n)) (hSymm n))) ^ ((3 : ℝ) / 2)) ^ 2 =
        (Real.log ((sparsity (P n)) (hSymm n))) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogΔ_pos.le]
      norm_num
    rw [div_pow, div_pow, Real.sq_sqrt hlogN_nn, hrpow, mul_pow]
    field_simp [hlogΔ_pos.ne', htrel_pos.ne']
  have hratio_top : Tendsto (fun n ↦
      (Real.log (Fintype.card (X n) : ℝ) / Real.log ((sparsity (P n)) (hSymm n))) /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2) atTop atTop :=
    hsq.congr hratio_eq
  have hshift : Tendsto (fun n ↦
      (Real.log (Fintype.card (X n) : ℝ) / Real.log ((sparsity (P n)) (hSymm n))) /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 -
        1 / ((1 / 2 : ℝ) * Real.log 2) ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ hratio_top
  refine tendsto_atTop_mono (fun n ↦ ?_) hshift
  have hhalf := half_le_relaxTime_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
    Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
  have hden_ge : ((1 / 2 : ℝ) * Real.log 2) ^ 2 ≤
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul hhalf hlog_ge hlog2.le (by linarith)) 2
  have hden_pos : 0 < ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
    lt_of_lt_of_le (by positivity) hden_ge
  have hinv_le : 1 / ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 ≤
      1 / ((1 / 2 : ℝ) * Real.log 2) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hden_ge
  have hmoore :=
    log_card_div_log_sparsity_sub_one_le_supportDiam (hSymm n) (hP n) (hIrr n) (hcard n)
  calc (Real.log (Fintype.card (X n) : ℝ) / Real.log ((sparsity (P n)) (hSymm n))) /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 -
          1 / ((1 / 2 : ℝ) * Real.log 2) ^ 2
      ≤ (Real.log (Fintype.card (X n) : ℝ) / Real.log ((sparsity (P n)) (hSymm n))) /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 -
          1 / ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 := by linarith
    _ = (Real.log (Fintype.card (X n) : ℝ) / Real.log ((sparsity (P n)) (hSymm n)) - 1) /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2
              := (sub_div _ _ _).symm
    _ ≤ ((supportDiam (P n)) (hSymm n) : ℝ) /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n))) ^ 2 :=
        div_le_div_of_nonneg_right hmoore hden_pos.le

/-- **Non-negative curvature and expansion imply continuous-time cutoff**: for a sequence of
irreducible, non-negatively curved Markov chains with symmetric support on $|X_n| \ge 3$ states
satisfying $t_{\mathrm{rel}} \ll (\log |X_n|)^{1/2} / (\log \Delta)^{3/2}$, the worst-case
total-variation profiles exhibit continuous-time cutoff at scale $t_{\mathrm{mix}}^{(n)}(1/4)$. -/
theorem hasContCutoff_of_relaxTime_ll_sqrt_log_card_div_log_sparsity {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n))
    (hSymm : ∀ n, (HasSymmSupport (P n))) (hP : ∀ n, IsStochasticMatrix (P n))
    (hIrr : ∀ n, (P n).IsIrreducible) (hCurv : ∀ n, (HasNonnegCurvature (P n)) (hSymm n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hexp : Tendsto (fun n ↦ (Real.sqrt (Real.log (Fintype.card (X n) : ℝ)) /
        (Real.log ((sparsity (P n)) (hSymm n))) ^ ((3 : ℝ) / 2)) / (relaxTime (P n)) (π n))
      atTop atTop) :
    HasContCutoff (fun n t ↦ (P n - 1).ctmcMaxTvDist (π n) t)
      (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)) :=
  hasContCutoff_of_hasRatioCutoff hP hIrr hπ hstat
    (hasRatioCutoff_of_relaxTime_ll_sqrt_log_card_div_log_sparsity hcard hSymm hP hIrr hCurv
      hπ hstat hexp)

end MooreBoundAndExpansionCutoff


end Papers.arxiv_2102_05597
