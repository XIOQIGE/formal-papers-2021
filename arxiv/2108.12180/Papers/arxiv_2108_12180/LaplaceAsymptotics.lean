module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180, https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12180.PakesAndLemmaOne
public import Papers.arxiv_2108_12180.RemainderAndLemmas
public import Papers.arxiv_2108_12180.ExamplesAndErrata

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laplace Transform Asymptotics (Theorem 4)

This module formalizes Theorem 4 (`\label{MyTh:4}`, `(3.13)` and `(1.23)`) of Imomov and Meyliyev
(`arXiv:2108.12180`), establishing the pointwise second-order Laplace transform expansion and the
uniform supremum asymptotic on $(0, \infty)$ using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_12180.scaledMQPLaplace`, `Papers.arxiv_2108_12180.laplaceAbsDiff`: the
  normalized Markov $Q$-process Laplace transform $\Psi(t; \theta) = G(t; e^{-\theta q(t)})$ and
  its deviation $\Delta(t; \theta) = |\Psi(t; \theta) - \Psi(\theta)|$.
- `Papers.arxiv_2108_12180.HasRemainderRepresentation.scaledMQPLaplace_asymptotic_of_delta_eq`:
  pointwise second-order expansion `(3.13)` for every $\theta > 0$ under Basic assumptions and
  `(1.12)`.
- `Papers.arxiv_2108_12180.HasRemainderRepresentation.sSup_laplaceAbsDiff_asymptotic_of_delta_eq`
  is the uniform supremum asymptotic `(1.23)` with both the sharp supremum constant
  $(1 + \nu)^{2 + 1/\nu} / (\nu^2 (1 + 2\nu)^{2 + 1/\nu})$ and the upper bound $(1 + \nu)/\nu^3$.

## Source correspondence

- `main.tex`: Theorem 4 (`\label{MyTh:4}`, `(1.23)`,
  `(3.6)`–`(3.13)`).

## Formalization notes

- For `(1.23)` in Theorem 4, the sharp limit of
  $\sup_{\theta > 0} \Delta(t; \theta) / ((\ln t)/t)$ is
  $(1 + \nu)^{2 + 1/\nu} / (\nu^2 (1 + 2\nu)^{2 + 1/\nu})$, which is strictly smaller than
  $(1 + \nu)/\nu^3$; see `Papers/arxiv_2108_12180/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_12180

/-! ### 1. Normalized Markov Q-process Laplace transform and basic monotonicity bounds -/

section LaplaceDefinitions

/-- Normalized Markov $Q$-process Laplace transform
$\Psi(t; \theta) = \mathbb{E}[e^{-\theta q(t) W(t)}] = G(t; e^{-\theta q(t)})$
(`\label{MyTh:4}`, `(3.6)`). -/
@[expose] def scaledMQPLaplace (P : ℝ → ℕ → Measure ℕ) (t θ : ℝ) : ℝ :=
  mbpQProcessPGF P t (Real.exp (-θ * mbpSurvivalProb P t))

/-- Definitional unfolding of `scaledMQPLaplace`. -/
theorem scaledMQPLaplace_def (P : ℝ → ℕ → Measure ℕ) (t θ : ℝ) :
    scaledMQPLaplace P t θ = mbpQProcessPGF P t (Real.exp (-θ * mbpSurvivalProb P t)) := rfl

/-- Pointwise evaluation of `scaledMQPLaplace`. -/
@[simp, grind =]
theorem scaledMQPLaplace_apply (P : ℝ → ℕ → Measure ℕ) (t θ : ℝ) :
    scaledMQPLaplace P t θ = mbpQProcessPGF P t (Real.exp (-θ * mbpSurvivalProb P t)) := rfl

/-- Absolute deviation $\Delta(t; \theta) = |\Psi(t; \theta) - \Psi(\theta)|$ between the
normalized Markov $Q$-process Laplace transform and the limiting Mittag-Leffler–stable Laplace
transform. -/
@[expose] def laplaceAbsDiff (P : ℝ → ℕ → Measure ℕ) (ν t θ : ℝ) : ℝ :=
  |scaledMQPLaplace P t θ - limitLaplace ν θ|

/-- Definitional unfolding of `laplaceAbsDiff`. -/
theorem laplaceAbsDiff_def (P : ℝ → ℕ → Measure ℕ) (ν t θ : ℝ) :
    laplaceAbsDiff P ν t θ = |scaledMQPLaplace P t θ - limitLaplace ν θ| := rfl

/-- Pointwise evaluation of `laplaceAbsDiff`. -/
@[simp, grind =]
theorem laplaceAbsDiff_apply (P : ℝ → ℕ → Measure ℕ) (ν t θ : ℝ) :
    laplaceAbsDiff P ν t θ = |scaledMQPLaplace P t θ - limitLaplace ν θ| := rfl

private lemma limitLaplace_pos {ν θ : ℝ} (hθ : 0 ≤ θ) : 0 < limitLaplace ν θ := by
  rw [limitLaplace_def]; exact Real.rpow_pos_of_pos (by linarith [Real.rpow_nonneg hθ ν]) _

private lemma limitLaplace_le_one {ν : ℝ} (hν : 0 < ν) {θ : ℝ} (hθ : 0 ≤ θ) :
    limitLaplace ν θ ≤ 1 := by
  rw [limitLaplace_def]; exact Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Real.rpow_nonneg hθ ν]) (neg_nonpos.mpr (by positivity))

private lemma antitoneOn_limitLaplace {ν : ℝ} (hν : 0 < ν) :
    AntitoneOn (limitLaplace ν) (Ici (0 : ℝ)) := fun θ₁ hθ₁ θ₂ _ hle ↦ by
  rw [limitLaplace_def, limitLaplace_def]
  exact Real.rpow_le_rpow_of_nonpos (by linarith [Real.rpow_nonneg (mem_Ici.mp hθ₁) ν])
    (by linarith [Real.rpow_le_rpow (mem_Ici.mp hθ₁) hle hν.le]) (neg_nonpos.mpr (by positivity))

private lemma one_sub_limitLaplace_le {ν : ℝ} (hν : 0 < ν) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - limitLaplace ν θ ≤ (1 + 1 / ν) * θ ^ ν := by
  rw [limitLaplace_def]
  rcases eq_or_lt_of_le (Real.rpow_nonneg hθ ν) with hu0 | hu_pos
  · rw [← hu0]; norm_num
  · have hd : ∀ z ∈ Ici (0 : ℝ), HasDerivAt (fun w : ℝ ↦ (1 + w) ^ (-(1 + 1 / ν)))
        (-(1 + 1 / ν) * (1 + z) ^ (-(1 + 1 / ν) - 1)) z := fun z hz ↦ by
      simpa only [Function.comp_def, id_eq, mul_one] using (Real.hasDerivAt_rpow_const
        (p := -(1 + 1 / ν)) (Or.inl (by simp only [id_eq]; linarith [mem_Ici.mp hz]))).comp
        z ((hasDerivAt_id z).const_add 1)
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ (1 + w) ^ (-(1 + 1 / ν))) _
      hu_pos (fun z hz ↦ (hd z hz.1).continuousAt.continuousWithinAt) (fun z hz ↦ hd z hz.1.le)
    rw [add_zero, Real.one_rpow, sub_zero] at hsl
    have hpow : (1 + c) ^ (-(1 + 1 / ν) - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [hc.1]) (by linarith [one_div_pos.mpr hν])
    nlinarith [(div_eq_iff hu_pos.ne').mp hsl.symm,
      mul_pos (by positivity : 0 < 1 + 1 / ν) hu_pos]

private lemma limitLaplace_le_rpow_neg {ν : ℝ} (hν : 0 < ν) {θ : ℝ} (hθ : 0 < θ) :
    limitLaplace ν θ ≤ θ ^ (-(1 + ν)) := by
  rw [limitLaplace_def]
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hθ ν) (by linarith)
    (neg_nonpos.mpr (by positivity))).trans_eq ?_
  rw [← Real.rpow_mul hθ.le]; congr 1; field_simp [hν.ne']; ring

private lemma abs_exp_neg_mul_q_le_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t θ : ℝ} (ht : 0 ≤ t) (hθ : 0 ≤ θ) :
    |Real.exp (-θ * mbpSurvivalProb P t)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [Real.exp_pos (-θ * mbpSurvivalProb P t)],
    Real.exp_le_one_iff.mpr (by nlinarith [(hP.mbpSurvivalProb_pos ht).le])⟩

private lemma scaledMQPLaplace_nonneg {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t θ : ℝ} (ht : 0 ≤ t) (hθ : 0 ≤ θ) : 0 ≤ scaledMQPLaplace P t θ := by
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht le_rfl
  rw [scaledMQPLaplace_def, mbpQProcessPGF_def, TauCeti.Probability.pgf_eq_tsum
    (mbpQProcessMeasure P t 1) (abs_exp_neg_mul_q_le_one hP ht hθ)]
  exact tsum_nonneg fun j ↦ mul_nonneg measureReal_nonneg (pow_nonneg (Real.exp_pos _).le j)

private lemma scaledMQPLaplace_le_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t θ : ℝ} (ht : 0 ≤ t) (hθ : 0 ≤ θ) : scaledMQPLaplace P t θ ≤ 1 := by
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht le_rfl
  rw [scaledMQPLaplace_def, mbpQProcessPGF_def]; exact (le_abs_self _).trans
    (abs_pgf_le_one (mbpQProcessMeasure P t 1) (abs_exp_neg_mul_q_le_one hP ht hθ))

private lemma antitoneOn_scaledMQPLaplace {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) : AntitoneOn (scaledMQPLaplace P t) (Ici (0 : ℝ)) := by
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht le_rfl
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  have hs₁ := abs_exp_neg_mul_q_le_one hP ht (mem_Ici.mp hθ₁)
  have hs₂ := abs_exp_neg_mul_q_le_one hP ht (mem_Ici.mp hθ₂)
  rw [scaledMQPLaplace_def, scaledMQPLaplace_def, mbpQProcessPGF_def, mbpQProcessPGF_def,
    TauCeti.Probability.pgf_eq_tsum _ hs₂, TauCeti.Probability.pgf_eq_tsum _ hs₁]
  exact Summable.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [(hP.mbpSurvivalProb_pos ht).le])) j)
    measureReal_nonneg) (TauCeti.Probability.hasSum_pgf _ hs₂).summable
    (TauCeti.Probability.hasSum_pgf _ hs₁).summable

end LaplaceDefinitions

/-! ### 2. Uniform asymptotic expansion `(3.6)`–`(3.13)` and Theorem 4 `(1.23)` -/

section TheoremFour

private def laplaceCutoffLo (ν t : ℝ) : ℝ := (Real.log t / t) ^ (2 / ν)
private def laplaceCutoffHi (ν t : ℝ) : ℝ := (t / Real.log t) ^ (2 / (1 + ν))
private def expSubLinearRelErr (x : ℝ) : ℝ := if 0 < x then 1 - (1 - Real.exp (-x)) / x else 0

private lemma one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-x)]⟩
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2)
  have hd : ∀ u : ℝ, HasDerivAt g (-Real.exp (-u) + 1 - u) u := fun u ↦
    (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).sub
      (((hasDerivAt_id u).const_sub (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv
      (by simp; ring)
  have hgx : g x ≤ g 0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) (fun u _ ↦ (hd u).hasDerivWithinAt)
    (fun u _ ↦ by linarith [Real.add_one_le_exp (-u)]) le_rfl hx hx
  dsimp only [g] at hgx; norm_num at hgx; linarith

private lemma expSubLinearRelErr_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ expSubLinearRelErr x ∧ expSubLinearRelErr x ≤ x / 2 := by
  simp only [expSubLinearRelErr, hx, ↓reduceIte]
  obtain ⟨hlo, hhi⟩ := one_sub_exp_neg_bounds hx.le
  refine ⟨sub_nonneg.mpr ((div_le_one hx).mpr hhi), ?_⟩
  rw [show 1 - (1 - Real.exp (-x)) / x = (x - (1 - Real.exp (-x))) / x by field_simp [hx.ne'],
    div_le_div_iff₀ hx zero_lt_two]; nlinarith

private lemma rpow_le_max_endpoints {q x : ℝ} (hx0 : 0 < x) (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) :
    x ^ q ≤ max ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q) := by
  rcases le_or_gt 0 q with hq | hq
  · exact (Real.rpow_le_rpow hx0.le hx2 hq).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hx1 hq.le).trans (le_max_left _ _)

private lemma abs_sub_zero_le_of_deriv {f f' : ℝ → ℝ} {M u : ℝ}
    (hd : ∀ z ∈ uIcc 0 u, HasDerivAt f (f' z) z) (hb : ∀ z ∈ uIcc 0 u, |f' z| ≤ M) :
    |f u - f 0| ≤ M * |u| := by
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f _ hu
      (fun z hz ↦ (hd z (uIcc_of_le hu.le ▸ hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z (uIcc_of_le hu.le ▸ Ioo_subset_Icc_self hz))
    rw [show f u - f 0 = f' c * u by rw [sub_zero] at hsl; exact (div_eq_iff hu.ne').mp hsl.symm,
      abs_mul]
    exact mul_le_mul_of_nonneg_right (hb c (uIcc_of_le hu.le ▸ Ioo_subset_Icc_self hc))
      (abs_nonneg u)
  · simp
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f _ hu
      (fun z hz ↦ (hd z (uIcc_of_ge hu.le ▸ hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z (uIcc_of_ge hu.le ▸ Ioo_subset_Icc_self hz))
    rw [show f u - f 0 = f' c * u by
      rw [zero_sub] at hsl; linarith [(div_eq_iff (neg_ne_zero.mpr hu.ne)).mp hsl.symm], abs_mul]
    exact mul_le_mul_of_nonneg_right (hb c (uIcc_of_ge hu.le ▸ Ioo_subset_Icc_self hc))
      (abs_nonneg u)

private lemma exists_rpow_one_add_bound (p : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(1 + u) ^ p - 1| ≤ C₁ * |u| ∧ |(1 + u) ^ p - 1 - p * u| ≤ C₂ * u ^ 2 := by
  let M : ℝ → ℝ := fun q ↦ max ((1 / 2 : ℝ) ^ (q - 1)) ((3 / 2 : ℝ) ^ (q - 1))
  have hM0 : ∀ q : ℝ, 0 ≤ M q := fun q ↦ le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)
  refine ⟨|p| * M p, |p| * (|p - 1| * M (p - 1)), mul_nonneg (abs_nonneg p) (hM0 p),
    mul_nonneg (abs_nonneg p) (mul_nonneg (abs_nonneg _) (hM0 (p - 1))), fun u hu ↦ ?_⟩
  have hu_mem : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp hu
  have hd_pow : ∀ q z, z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) →
      HasDerivAt (fun w : ℝ ↦ (1 + w) ^ q) (q * (1 + z) ^ (q - 1)) z := fun q z hz ↦ by
    simpa only [Function.comp_def, id_eq, mul_one] using (Real.hasDerivAt_rpow_const (p := q)
      (Or.inl (by simp only [id_eq]; linarith [hz.1]))).comp z ((hasDerivAt_id z).const_add 1)
  have hsub : ∀ w ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), uIcc 0 w ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    fun w hw z hz ↦ ⟨(le_min (by norm_num) hw.1).trans hz.1,
      hz.2.trans (max_le (by norm_num) hw.2)⟩
  have hmvt : ∀ q : ℝ, ∀ z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |(1 + z) ^ q - 1| ≤ (|q| * M q) * |z| :=
    fun q z hz ↦ by
      simpa only [add_zero, Real.one_rpow] using
        abs_sub_zero_le_of_deriv (fun w hw ↦ hd_pow q w (hsub z hz hw)) fun w hw ↦ by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [(hsub z hz hw).1]) _)]
          exact mul_le_mul_of_nonneg_left (rpow_le_max_endpoints (by linarith [(hsub z hz hw).1])
            (by linarith [(hsub z hz hw).1]) (by linarith [(hsub z hz hw).2])) (abs_nonneg q)
  refine ⟨hmvt p u hu_mem, ?_⟩
  have hmain := abs_sub_zero_le_of_deriv (f := fun w : ℝ ↦ (1 + w) ^ p - p * w)
    (f' := fun z ↦ p * ((1 + z) ^ (p - 1) - 1)) (M := (|p| * (|p - 1| * M (p - 1))) * |u|)
    (u := u) (fun z hz ↦ ((hd_pow p z (hsub u hu_mem hz)).sub
      ((hasDerivAt_id z).const_mul p)).congr_deriv (by ring)) fun z hz ↦ by
      have hz_abs : |z| ≤ |u| := abs_le.mpr
        ⟨(le_min (neg_nonpos.mpr (abs_nonneg u)) (neg_abs_le u)).trans hz.1,
         hz.2.trans (max_le (abs_nonneg u) (le_abs_self u))⟩
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hmvt (p - 1) z (hsub u hu_mem hz)) (abs_nonneg p)).trans
        (by rw [← mul_assoc]; gcongr)
  rw [add_zero, Real.one_rpow, mul_zero, sub_zero, mul_assoc, ← sq, sq_abs] at hmain
  rwa [show (1 + u) ^ p - 1 - p * u = (1 + u) ^ p - p * u - 1 by ring]

private lemma HasSlowlyVaryingPGF.scaledMQPLaplace_eq_rpow_mul_div
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {t θ : ℝ} (ht : 0 ≤ t) (hθ : 0 < θ) :
    let s : ℝ := Real.exp (-θ * mbpSurvivalProb P t)
    scaledMQPLaplace P t θ = s * (mbpSurvivalPGF P t s / (1 - s)) ^ (1 + ν) *
      (L (1 / mbpSurvivalPGF P t s) / L (1 / (1 - s))) := by
  intro s; have hq_pos : 0 < mbpSurvivalProb P t := hP.mbpSurvivalProb_pos ht
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_lt1 : s < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hR_pos : 0 < mbpSurvivalPGF P t s := hP.mbpSurvivalPGF_pos ht ⟨hs_pos.le, hs_lt1⟩
  have hR_le1 : mbpSurvivalPGF P t s ≤ 1 :=
    (hP.mbpSurvivalPGF_le_one_sub hcrit ht ⟨hs_pos.le, hs_lt1.le⟩).trans (by linarith)
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1; have h1s_le1 : 1 - s ≤ 1 := by linarith
  rw [scaledMQPLaplace_def]; change mbpQProcessPGF P t s = _
  rw [hP.mbpQProcessPGF_eq_mul_div hcrit ht (abs_lt.mpr ⟨by linarith, hs_lt1⟩),
    show TauCeti.Probability.pgf id (P t 1) s = 1 - mbpSurvivalPGF P t s by
      rw [mbpSurvivalPGF_def]; ring,
    h.infinitesimalPGF_one_sub hR_pos hR_le1,
    show infinitesimalPGF a s = infinitesimalPGF a (1 - (1 - s)) from
      congrArg _ (sub_sub_cancel 1 s).symm,
    h.infinitesimalPGF_one_sub h1s_pos h1s_le1, lambdaFn_def, lambdaFn_def,
    Real.div_rpow hR_pos.le h1s_pos.le, Real.rpow_add hR_pos, Real.rpow_one,
    Real.rpow_add h1s_pos, Real.rpow_one]
  field_simp [hR_pos.ne', h1s_pos.ne', (h.L_pos _ (one_le_one_div hR_pos hR_le1)).ne',
    (h.L_pos _ (one_le_one_div h1s_pos h1s_le1)).ne']

private lemma HasRemainderRepresentation.exists_secondOrderDrift_sub_log_le
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ s ∈ Ico (0 : ℝ) 1, lambdaFn ν L (1 - s) * ν * t ≤ t ^ 2 →
      |secondOrderDrift P δ t s - (1 / ν) * Real.log (lambdaFn ν L (1 - s) * ν * t + 1)| ≤
        ε * Real.log t := by
  have hν0 : 0 < ν := h.nu_pos; have ha0 : 0 < a 0 := h.a_zero_pos
  let C_lam : ℝ := max 1 (a 0)
  have hC_lam : ∀ y ∈ Ioc (0 : ℝ) 1, lambdaFn ν L y ≤ C_lam := fun y hy ↦ by
    rw [h.lambdaFn_eq_of_delta_eq hδ hy.1 hy.2]
    have hy1 : y ^ ν ≤ 1 := Real.rpow_le_one hy.1.le hy.2 hν0.le
    refine (div_le_iff₀ (by nlinarith [Real.rpow_nonneg hy.1.le ν])).mpr ?_
    nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right 1 (a 0)) hν0.le) hy1
      (Real.rpow_nonneg hy.1.le ν) (by positivity),
      mul_nonneg (mul_nonneg (zero_lt_one.trans_le (le_max_left 1 (a 0))).le ha0.le)
        (sub_nonneg.mpr hy1)]
  have hlog_small : ∀ᶠ t : ℝ in atTop,
      (1 / ν) * Real.log ((Real.log t) ^ (2 : ℕ) + 1) ≤ (ε / 2) * Real.log t := by
    have hlim : Tendsto (fun x : ℝ ↦ Real.log 2 / x + 2 * (Real.log x / x)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
        ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul 2)
    filter_upwards [eventually_gt_atTop (Real.exp 1), (hlim.comp
      Real.tendsto_log_atTop).eventually (Iic_mem_nhds (by positivity : 0 < ε * ν / 2))] with
      t ht_exp hbd
    have hlog1 : 1 ≤ Real.log t :=
      (Real.le_log_iff_exp_le (lt_trans (Real.exp_pos 1) ht_exp)).mpr ht_exp.le
    have hle := (Real.log_le_log (by positivity) (by nlinarith :
      (Real.log t) ^ (2 : ℕ) + 1 ≤ 2 * (Real.log t) ^ (2 : ℕ))).trans_eq
      (by rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow])
    have hbd' := (div_le_iff₀ (by linarith)).mp (by simpa [add_div, mul_div_assoc] using hbd :
      (Real.log 2 + 2 * Real.log (Real.log t)) / Real.log t ≤ ε * ν / 2)
    exact (mul_le_mul_of_nonneg_left (hle.trans hbd') (one_div_pos.mpr hν0).le).trans_eq
      (by field_simp [hν0.ne'])
  let η_target : ℝ := min (1 / 2 : ℝ) (ε * ν / 6)
  have hη0 : 0 < η_target := lt_min (by norm_num) (by positivity)
  have hB : ∀ᶠ t : ℝ in atTop, (3 * C_lam ^ 2 / ν) / Real.log t ≤ η_target := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((3 * C_lam ^ 2 / ν) / η_target),
      eventually_gt_atTop (1 : ℝ)] with t hge ht1
    exact (div_le_iff₀ (Real.log_pos ht1)).mpr (by nlinarith [(div_le_iff₀ hη0).mp hge])
  filter_upwards [eventually_gt_atTop (2 : ℝ), hlog_small, hB] with t ht2 hsmall hη_bd
  have ⟨ht0, hlog_pos⟩ : 0 < t ∧ 0 < Real.log t := ⟨by linarith, Real.log_pos (by linarith)⟩
  intro s hs hc_t2
  have h1s_mem : 1 - s ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
  let c : ℝ := lambdaFn ν L (1 - s); have hc0 : 0 < c := h.lambdaFn_pos h1s_mem.1 h1s_mem.2
  have hc_le_max : c ≤ C_lam := hC_lam (1 - s) h1s_mem
  have hR_mem : ∀ u ≥ 0, mbpSurvivalPGF P u s ∈ Ioc (0 : ℝ) 1 := fun u hu ↦
    ⟨hP.mbpSurvivalPGF_pos hu hs,
      (hP.mbpSurvivalPGF_le_one_sub hcrit hu ⟨hs.1, hs.2.le⟩).trans (by linarith [hs.1])⟩
  have hdrift_eq : ∀ u ≥ 0, secondOrderDrift P δ u s =
      ∫ z in (0 : ℝ)..u, lambdaFn ν L (mbpSurvivalPGF P z s) := fun u hu ↦ by
    rw [secondOrderDrift_def]
    exact intervalIntegral.integral_congr fun z hz ↦ hδ _ (hR_mem z (uIcc_of_le hu ▸ hz).1)
  have hdrift_nonneg : ∀ u ≥ 0, 0 ≤ secondOrderDrift P δ u s := fun u hu ↦
    hdrift_eq u hu ▸ intervalIntegral.integral_nonneg hu fun z hz ↦
      (h.lambdaFn_pos (hR_mem z hz.1).1 (hR_mem z hz.1).2).le
  have hlam_le_lin : ∀ u ≥ 0, lambdaFn ν L (mbpSurvivalPGF P u s) ≤ c / (c * ν * u + 1) :=
    fun u hu ↦ by
      have hge : (c * ν * u + 1) / c ≤ 1 / lambdaFn ν L (mbpSurvivalPGF P u s) := by
        rw [show (c * ν * u + 1) / c = ν * u + 1 / c by field_simp [hc0.ne']]
        linarith [h.one_div_lambdaFn_sub hP hcrit hu hs, hdrift_nonneg u hu]
      simpa only [one_div, inv_inv, inv_div] using inv_anti₀ (div_pos (by positivity) hc0) hge
  have hcont_lin : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ContinuousOn (fun z : ℝ ↦ c / (c * ν * z + 1)) (uIcc a b) := fun {a b} ha hb ↦
    continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      fun z hz ↦ by have := (le_min ha hb).trans (mem_Icc.mp hz).1; positivity
  have hlog_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∫ z in a..b, c / (c * ν * z + 1) =
      (1 / ν) * (Real.log (c * ν * b + 1) - Real.log (c * ν * a + 1)) := fun a b ha hb ↦ by
    have hderiv : ∀ z ∈ uIcc a b, HasDerivAt (fun w : ℝ ↦ (1 / ν) * Real.log (c * ν * w + 1))
        (c / (c * ν * z + 1)) z := fun z hz ↦ by
      have := (le_min ha hb).trans (mem_Icc.mp hz).1
      have hpos : 0 < c * ν * z + 1 := by positivity
      exact ((((hasDerivAt_id z).const_mul (c * ν)).add_const (1 : ℝ)).log hpos.ne' |>.const_mul
        (1 / ν)).congr_deriv (by dsimp only [id_eq]; field_simp [hν0.ne', hpos.ne'])
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_lin ha hb).intervalIntegrable]
  have hcont_lam : ContinuousOn (fun z : ℝ ↦ lambdaFn ν L (mbpSurvivalPGF P z s)) (Ici (0 : ℝ)) :=
    h.continuousOn_lambdaFn.comp (fun z hz ↦ (hP.hasDerivWithinAt_mbpSurvivalPGF_Ici hz
      (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)).continuousWithinAt) fun z hz ↦ hR_mem z hz
  have hdrift_upper : ∀ u ≥ 0, secondOrderDrift P δ u s ≤ (1 / ν) * Real.log (c * ν * u + 1) :=
    fun u hu ↦ by
      rw [hdrift_eq u hu]
      simpa [hlog_int 0 u le_rfl hu] using intervalIntegral.integral_mono_on (μ := volume) hu
        (hcont_lam.mono (uIcc_of_le hu ▸ Icc_subset_Ici_self)).intervalIntegrable
        (hcont_lin le_rfl hu).intervalIntegrable fun z hz ↦ hlam_le_lin z hz.1
  have hlog_ct0 : 0 ≤ Real.log (c * ν * t + 1) :=
    Real.log_nonneg (by linarith [show 0 ≤ c * ν * t by positivity])
  rcases le_or_gt (c * ν * t) ((Real.log t) ^ (2 : ℕ)) with hsmall_c | hlarge_c
  · have h4 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by linarith : c * ν * t + 1 ≤ (Real.log t) ^ (2 : ℕ) + 1)) (one_div_pos.mpr hν0).le
    rw [abs_le]; constructor <;>
      linarith [hdrift_nonneg t ht0.le, hdrift_upper t ht0.le,
        mul_nonneg (one_div_pos.mpr hν0).le hlog_ct0]
  · let u₀ : ℝ := (Real.log t) ^ (2 : ℕ) / (c * ν)
    have hu₀_pos : 0 < u₀ := div_pos (sq_pos_of_pos hlog_pos) (mul_pos hc0 hν0)
    have hu₀_lt_t : u₀ < t := (div_lt_iff₀ (mul_pos hc0 hν0)).mpr (by linarith)
    have hcu₀ : c * ν * u₀ = (Real.log t) ^ (2 : ℕ) := by
      dsimp [u₀]; field_simp [hc0.ne', hν0.ne']
    have hlog_ct_le : Real.log (c * ν * t + 1) ≤ 3 * Real.log t :=
      (Real.log_le_log (by positivity) (by linarith [hc_t2])).trans
        ((Real.log_le_log (by positivity) (by nlinarith : t ^ (2 : ℕ) + 1 ≤ t ^ (3 : ℕ))).trans_eq
          (by rw [Real.log_pow]; push_cast; ring))
    have hlam_ge_lin : ∀ u ∈ Icc u₀ t,
        (1 - η_target) * (c / (c * ν * u + 1)) ≤ lambdaFn ν L (mbpSurvivalPGF P u s) := by
      intro u hu; have hu_pos : 0 < u := hu₀_pos.trans_le hu.1
      have hden_pos : 0 < c * ν * u + 1 := by positivity
      have hratio_le : c / (c * ν * u + 1) ≤ C_lam ^ 2 / (Real.log t) ^ (2 : ℕ) :=
        (div_le_div_of_nonneg_left hc0.le (sq_pos_of_pos hlog_pos) (by
          linarith [mul_le_mul_of_nonneg_left hu.1 (mul_nonneg hc0.le hν0.le)] :
          (Real.log t) ^ (2 : ℕ) ≤ c * ν * u + 1)).trans (div_le_div_of_nonneg_right
            (by nlinarith [le_max_left 1 (a 0)] : c ≤ C_lam ^ 2) (sq_nonneg _))
      have hpert_le :
          (c / (c * ν * u + 1)) * ((1 / ν) * Real.log (c * ν * u + 1)) ≤ η_target := by
        have h1' := mul_le_mul hratio_le (mul_le_mul_of_nonneg_left ((Real.log_le_log hden_pos
            (by gcongr; exact hu.2)).trans hlog_ct_le) (one_div_pos.mpr hν0).le)
          (mul_nonneg (one_div_pos.mpr hν0).le
            (Real.log_nonneg (by linarith [show 0 ≤ c * ν * u by positivity]))) (by positivity)
        rw [show (C_lam ^ 2 / (Real.log t) ^ (2 : ℕ)) * ((1 / ν) * (3 * Real.log t)) =
            (3 * C_lam ^ 2 / ν) / Real.log t by field_simp [hlog_pos.ne', hν0.ne']] at h1'
        linarith
      have hinv_le : 1 / lambdaFn ν L (mbpSurvivalPGF P u s) ≤
          ((c * ν * u + 1) / c) * (1 + η_target) := by
        have h4 : (1 / ν) * Real.log (c * ν * u + 1) ≤ ((c * ν * u + 1) / c) * η_target :=
          (mul_le_mul_of_nonneg_left hpert_le (div_pos hden_pos hc0).le).trans_eq'
            (by field_simp [hden_pos.ne', hc0.ne'])
        linarith [h.one_div_lambdaFn_sub hP hcrit hu_pos.le hs, hdrift_upper u hu_pos.le,
          show 1 / c + ν * u = (c * ν * u + 1) / c by field_simp [hc0.ne']; ring,
          show ((c * ν * u + 1) / c) * (1 + η_target) =
            (c * ν * u + 1) / c + ((c * ν * u + 1) / c) * η_target by ring]
      have hrecip := inv_anti₀ (one_div_pos.mpr
        (h.lambdaFn_pos (hR_mem u hu_pos.le).1 (hR_mem u hu_pos.le).2)) hinv_le
      rw [one_div, inv_inv, inv_mul', inv_div] at hrecip
      have h1_sub_le : 1 - η_target ≤ (1 + η_target)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
        nlinarith [min_le_left (1 / 2 : ℝ) (ε * ν / 6), sq_nonneg η_target]
      exact ((mul_le_mul_of_nonneg_right h1_sub_le (div_pos hc0 hden_pos).le).trans_eq
        (by rw [div_eq_mul_inv (c / _), mul_comm])).trans hrecip
    have hcont_u₀t : IntervalIntegrable
        (fun z : ℝ ↦ lambdaFn ν L (mbpSurvivalPGF P z s)) volume u₀ t :=
      (hcont_lam.mono
        (uIcc_of_le hu₀_lt_t.le ▸ fun z hz ↦ hu₀_pos.le.trans hz.1)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hu₀_lt_t.le
      (continuousOn_const.mul (hcont_lin hu₀_pos.le ht0.le)).intervalIntegrable hcont_u₀t
      hlam_ge_lin
    dsimp only [Pi.mul_apply] at hmono
    rw [intervalIntegral.integral_const_mul, hlog_int u₀ t hu₀_pos.le ht0.le, hcu₀] at hmono
    have hsplit_int := (hdrift_eq t ht0.le).trans
      (intervalIntegral.integral_add_adjacent_intervals
        ((hcont_lam.mono (uIcc_of_le hu₀_pos.le ▸ Icc_subset_Ici_self)).intervalIntegrable)
        hcont_u₀t).symm
    have hhead_nn : 0 ≤ ∫ z in (0 : ℝ)..u₀, lambdaFn ν L (mbpSurvivalPGF P z s) :=
      intervalIntegral.integral_nonneg hu₀_pos.le fun z hz ↦
        (h.lambdaFn_pos (hR_mem z hz.1).1 (hR_mem z hz.1).2).le
    have herr1 : η_target * ((1 / ν) * Real.log (c * ν * t + 1)) ≤ (ε / 2) * Real.log t :=
      (mul_le_mul (min_le_right (1 / 2 : ℝ) (ε * ν / 6)) (mul_le_mul_of_nonneg_left hlog_ct_le
        (one_div_pos.mpr hν0).le) (mul_nonneg (one_div_pos.mpr hν0).le hlog_ct0)
        (by positivity)).trans_eq (by field_simp [hν0.ne']; ring)
    have herr2 : (1 - η_target) * ((1 / ν) * Real.log ((Real.log t) ^ (2 : ℕ) + 1)) ≤
        (ε / 2) * Real.log t :=
      (mul_le_mul_of_nonneg_right (by linarith : 1 - η_target ≤ 1)
        (mul_nonneg (one_div_pos.mpr hν0).le
          (Real.log_nonneg (by nlinarith [sq_nonneg (Real.log t)])))).trans (by linarith)
    rw [abs_le]; constructor <;> nlinarith [hdrift_upper t ht0.le]

private lemma HasRemainderRepresentation.one_div_lambdaFn_eq_of_delta_eq
    {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ} (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    1 / lambdaFn ν L y = (1 / a 0 + 1 / ν) * y ^ (-ν) - 1 / ν := by
  rw [h.lambdaFn_eq_of_delta_eq hδ hy0 hy1, one_div_div, Real.rpow_neg hy0.le]
  have hpow : (y ^ ν)⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos hy0 ν).ne'
  field_simp [h.nu_pos.ne', h.a_zero_pos.ne', hpow]; ring

private lemma HasRemainderRepresentation.L_div_L_sub_one_bounds_of_delta_eq
    {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ} (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {y₁ y₂ : ℝ} (hy₂0 : 0 < y₂) (hy₂₁ : y₂ ≤ y₁) (hy₁1 : y₁ ≤ 1) :
    0 ≤ 1 - L (1 / y₂) / L (1 / y₁) ∧ 1 - L (1 / y₂) / L (1 / y₁) ≤ (a 0 / ν) * y₁ ^ ν := by
  have hν0 : 0 < ν := h.nu_pos; have ha0 : 0 < a 0 := h.a_zero_pos
  have hy₁0 : 0 < y₁ := hy₂0.trans_le hy₂₁
  have hL_eq : ∀ z : ℝ, 0 < z → z ≤ 1 → L (1 / z) = ν * a 0 / (ν + a 0 * (1 - z ^ ν)) :=
    fun z hz0 hz1 ↦ by
      have hlam := h.lambdaFn_eq_of_delta_eq hδ hz0 hz1
      rw [lambdaFn_def] at hlam; have hzν := (Real.rpow_pos_of_pos hz0 ν).ne'
      exact (mul_div_cancel_left₀ _ hzν).symm.trans (by rw [hlam]; field_simp [hzν])
  rw [hL_eq y₂ hy₂0 (hy₂₁.trans hy₁1), hL_eq y₁ hy₁0 hy₁1]
  have hy₂_le1 : y₂ ^ ν ≤ 1 := Real.rpow_le_one hy₂0.le (hy₂₁.trans hy₁1) hν0.le
  have hy₁_le1 : y₁ ^ ν ≤ 1 := Real.rpow_le_one hy₁0.le hy₁1 hν0.le
  have hpow_le : y₂ ^ ν ≤ y₁ ^ ν := Real.rpow_le_rpow hy₂0.le hy₂₁ hν0.le
  have hden₁ : 0 < ν + a 0 * (1 - y₁ ^ ν) := by nlinarith
  have hden₂ : 0 < ν + a 0 * (1 - y₂ ^ ν) := by nlinarith
  rw [show 1 - (ν * a 0 / (ν + a 0 * (1 - y₂ ^ ν))) / (ν * a 0 / (ν + a 0 * (1 - y₁ ^ ν))) =
      a 0 * (y₁ ^ ν - y₂ ^ ν) / (ν + a 0 * (1 - y₂ ^ ν)) by
    field_simp [hν0.ne', ha0.ne', hden₁.ne', hden₂.ne']; ring]
  exact ⟨div_nonneg (mul_nonneg ha0.le (sub_nonneg.mpr hpow_le)) hden₂.le,
    (div_le_div₀ (by positivity) (by nlinarith [Real.rpow_nonneg hy₂0.le ν] :
      a 0 * (y₁ ^ ν - y₂ ^ ν) ≤ a 0 * y₁ ^ ν) hν0 (by nlinarith)).trans_eq (by ring)⟩

private lemma HasRemainderRepresentation.mbpSurvivalProb_rpow_le_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {t : ℝ} (ht : 0 < t) :
    mbpSurvivalProb P t ^ ν ≤ (ν + a 0) / (ν ^ 2 * a 0 * t) := by
  have hν0 : 0 < ν := h.nu_pos; have ha0 : 0 < a 0 := h.a_zero_pos
  have hq0 : 0 < mbpSurvivalProb P t := hP.mbpSurvivalProb_pos ht.le
  have hq1 : mbpSurvivalProb P t ≤ 1 := hP.mbpSurvivalProb_le_one t
  have hdrift_nn : 0 ≤ secondOrderSurvivalDrift P δ t := by
    rw [secondOrderSurvivalDrift_def, secondOrderDrift_def]
    refine intervalIntegral.integral_nonneg ht.le fun u hu ↦ ?_
    have hqu0 := hP.mbpSurvivalPGF_pos hu.1 ⟨le_rfl, zero_lt_one⟩
    have hqu1 : mbpSurvivalPGF P u 0 ≤ 1 := by
      simpa using hP.mbpSurvivalPGF_le_one_sub hcrit hu.1 ⟨le_rfl, zero_le_one⟩
    rw [hδ _ ⟨hqu0, hqu1⟩]; exact (h.lambdaFn_pos hqu0 hqu1).le
  have h1 := h.one_div_lambdaFn_mbpSurvivalProb hP hcrit ht.le
  rw [h.one_div_lambdaFn_eq_of_delta_eq hδ hq0 hq1] at h1
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith [show 0 < 1 / a 0 + 1 / ν by positivity] :
      ν * t ≤ (1 / a 0 + 1 / ν) * mbpSurvivalProb P t ^ (-ν)) (Real.rpow_nonneg hq0.le ν)
  rw [mul_assoc (1 / a 0 + 1 / ν), ← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero,
    mul_one] at hmul
  rw [le_div_iff₀ (by positivity)]
  exact ((mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ ν * a 0)).trans_eq'
    (by ring)).trans_eq (by field_simp [hν0.ne', ha0.ne'])

private lemma HasRemainderRepresentation.exists_mbpSurvivalProb_rpow_ge_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    ∀ᶠ t : ℝ in atTop, (2 * a 0 * ν * t)⁻¹ ≤ mbpSurvivalProb P t ^ ν := by
  have hν0 : 0 < ν := h.nu_pos; have ha0 : 0 < a 0 := h.a_zero_pos
  have hlog_lin : ∀ᶠ t : ℝ in atTop,
      1 / a 0 + (1 / ν) * Real.log (a 0 * ν * t + 1) + Real.log t ≤ ν * t := by
    let C : ℝ := 1 / a 0 + (1 / ν) * Real.log (a 0 * ν + 1)
    have hlim : Tendsto (fun t : ℝ ↦ C / t + (1 / ν + 1) * (Real.log t / t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
        ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (1 / ν + 1))
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hlim.eventually (Iic_mem_nhds hν0)] with t ht1 hbd
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hlog_le : Real.log (a 0 * ν * t + 1) ≤ Real.log (a 0 * ν + 1) + Real.log t :=
      (Real.log_le_log (by positivity) (by nlinarith : _ ≤ (a 0 * ν + 1) * t)).trans_eq
        (Real.log_mul (by positivity) ht0.ne')
    have hle1 : (1 / a 0 + (1 / ν) * Real.log (a 0 * ν * t + 1) + Real.log t) / t ≤
        C / t + (1 / ν + 1) * (Real.log t / t) := by
      rw [show C / t + (1 / ν + 1) * (Real.log t / t) =
          (C + (1 / ν + 1) * Real.log t) / t by ring]
      exact div_le_div_of_nonneg_right (by dsimp only [C]; nlinarith [one_div_pos.mpr hν0]) ht0.le
    linarith [(div_le_iff₀ ht0).mp (hle1.trans hbd), mul_comm ν t]
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (a 0 * ν),
    h.exists_secondOrderDrift_sub_log_le hP hcrit hδ zero_lt_one, hlog_lin] with
    t ht ht_sq hdrift hlin
  have hq0 : 0 < mbpSurvivalProb P t := hP.mbpSurvivalProb_pos ht.le
  have hq1 : mbpSurvivalProb P t ≤ 1 := hP.mbpSurvivalProb_le_one t
  have hd0 := hdrift 0 ⟨le_rfl, zero_lt_one⟩ (by rw [sub_zero, h.lambdaFn_one]; nlinarith)
  rw [sub_zero, h.lambdaFn_one, ← secondOrderSurvivalDrift_def, one_mul, abs_le] at hd0
  have h1 := h.one_div_lambdaFn_mbpSurvivalProb hP hcrit ht.le
  rw [h.one_div_lambdaFn_eq_of_delta_eq hδ hq0 hq1] at h1
  have hnonneg : 0 ≤ (1 / ν) * (mbpSurvivalProb P t ^ (-ν) - 1) := mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 hq1 (neg_nonpos.mpr hν0.le)))
  have hinv_le : (1 / a 0) * mbpSurvivalProb P t ^ (-ν) ≤ 2 * ν * t := by
    linarith [show (1 / a 0 + 1 / ν) * mbpSurvivalProb P t ^ (-ν) - 1 / ν =
      (1 / a 0) * mbpSurvivalProb P t ^ (-ν) + (1 / ν) * (mbpSurvivalProb P t ^ (-ν) - 1) by ring]
  have hmul := mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hq0.le ν)
  rw [mul_assoc (1 / a 0), ← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact ((mul_le_mul_of_nonneg_left hmul ha0.le).trans_eq' (by field_simp [ha0.ne'])).trans_eq
    (by ring)

private lemma tendsto_log_div_self_atTop : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private lemma tendsto_laplaceCutoffLo_atTop {ν : ℝ} (hν0 : 0 < ν) :
    Tendsto (laplaceCutoffLo ν) atTop (𝓝 0) := by
  have hlim := (Real.continuous_rpow_const (by positivity : 0 ≤ 2 / ν)).continuousAt.tendsto.comp
    tendsto_log_div_self_atTop
  rwa [Real.zero_rpow (by positivity)] at hlim

private lemma tendsto_laplaceCutoffHi_atTop {ν : ℝ} (hν0 : 0 < ν) :
    Tendsto (laplaceCutoffHi ν) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < 2 / (1 + ν))).comp (by
    simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_log_div_self_atTop, by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        exact div_pos (Real.log_pos ht) (zero_lt_one.trans ht)⟩))

private lemma limitLaplace_mul_le_one {ν θ : ℝ} (hν0 : 0 < ν) (hθ0 : 0 ≤ θ) :
    limitLaplace ν θ * θ ≤ 1 := by
  rcases le_or_gt θ 1 with hle | hgt
  · nlinarith [limitLaplace_le_one hν0 hθ0, limitLaplace_pos (ν := ν) hθ0]
  · have hθp := zero_lt_one.trans hgt
    have h2 : θ ^ (-(1 + ν)) * θ ≤ 1 := by
      conv_lhs => rhs; rw [← Real.rpow_one θ]
      rw [← Real.rpow_add hθp, show -(1 + ν) + 1 = -ν by ring]
      exact Real.rpow_le_one_of_one_le_of_nonpos hgt.le (neg_nonpos.mpr hν0.le)
    nlinarith [limitLaplace_le_rpow_neg hν0 hθp]

private lemma limitLaplace_mul_rpow_le_one {ν θ : ℝ} (hν0 : 0 < ν) (hθ0 : 0 ≤ θ) :
    limitLaplace ν θ * θ ^ ν ≤ 1 := by
  rw [limitLaplace_def]; have hθν : 0 ≤ θ ^ ν := Real.rpow_nonneg hθ0 ν
  have h4 : (1 + θ ^ ν) * (1 + θ ^ ν) ^ (-(1 + 1 / ν)) ≤ 1 := by
    conv_lhs => lhs; rw [← Real.rpow_one (1 + θ ^ ν)]
    rw [← Real.rpow_add (by linarith), show (1 : ℝ) + -(1 + 1 / ν) = -(1 / ν) by ring]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (by positivity))
  nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 + θ ^ ν) (-(1 + 1 / ν))]

private lemma HasRemainderRepresentation.scaledMQPLaplace_algebraic_factor
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {t θ : ℝ} (ht0 : 0 < t) (hθ0 : 0 < θ) :
    let q : ℝ := mbpSurvivalProb P t; let x : ℝ := θ * q; let s : ℝ := Real.exp (-x)
    let r : ℝ := expSubLinearRelErr x; let R : ℝ := mbpSurvivalPGF P t s
    let E₀ : ℝ := ((1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t) / (ν * t)
    let E₁ : ℝ := (1 / (1 + θ ^ ν)) * ((1 + E₀) * (1 + (-r)) ^ (-ν) - 1) +
      (θ ^ ν / (1 + θ ^ ν)) * (secondOrderDrift P δ t s / (ν * t))
    0 < 1 + E₀ → 0 < 1 + E₁ →
    scaledMQPLaplace P t θ =
      limitLaplace ν θ * (s * (1 + (-r)) ^ (-(1 + ν)) * (L (1 / R) / L (1 / (1 - s)))) *
        ((1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν))) := by
  intro q x s r R E₀ E₁ h1E₀ h1E₁
  have hν0 : 0 < ν := h.nu_pos; have ha0 : 0 < a 0 := h.a_zero_pos
  have hCa0 : 0 < 1 / a 0 + 1 / ν := by positivity
  have hq0 : 0 < q := hP.mbpSurvivalProb_pos ht0.le
  have hq1 : q ≤ 1 := hP.mbpSurvivalProb_le_one t
  have hx0 : 0 < x := mul_pos hθ0 hq0; have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1s0 : 0 < 1 - s := sub_pos.mpr hs1; have h1s1 : 1 - s ≤ 1 := by linarith
  have hR0 : 0 < R := hP.mbpSurvivalPGF_pos ht0.le ⟨hs0.le, hs1⟩
  have hR1 : R ≤ 1 :=
    (hP.mbpSurvivalPGF_le_one_sub hcrit ht0.le ⟨hs0.le, hs1.le⟩).trans (by linarith)
  have h1r_eq : 1 + (-r) = (1 - s) / x := by
    dsimp only [r, expSubLinearRelErr]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]; ring
  have h1r0 : 0 < 1 + (-r) := by rw [h1r_eq]; exact div_pos h1s0 hx0
  have h1s_eq : 1 - s = θ * q * (1 + (-r)) := by rw [h1r_eq, mul_div_cancel₀ _ hx0.ne']
  have hq_id : (1 / a 0 + 1 / ν) * q ^ (-ν) = (ν * t) * (1 + E₀) := by
    have h1 := h.one_div_lambdaFn_mbpSurvivalProb hP hcrit ht0.le
    rw [h.one_div_lambdaFn_eq_of_delta_eq hδ hq0 hq1] at h1; dsimp only [E₀]
    rw [show (1 / a 0 + 1 / ν) * q ^ (-ν) =
      ν * t + (1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t by linarith]
    field_simp [hν0.ne', ht0.ne']; ring
  have hR_id : (1 / a 0 + 1 / ν) * R ^ (-ν) = (ν * t) * ((1 + θ ^ ν) / θ ^ ν) * (1 + E₁) := by
    have h1 := h.one_div_lambdaFn_sub hP hcrit ht0.le ⟨hs0.le, hs1⟩
    rw [h.one_div_lambdaFn_eq_of_delta_eq hδ hR0 hR1,
      h.one_div_lambdaFn_eq_of_delta_eq hδ h1s0 h1s1] at h1
    have h1s_pow : (1 / a 0 + 1 / ν) * (1 - s) ^ (-ν) =
        (ν * t) * (θ ^ (-ν) * (1 + E₀) * (1 + (-r)) ^ (-ν)) := by
      rw [h1s_eq, Real.mul_rpow (mul_nonneg hθ0.le hq0.le) h1r0.le, Real.mul_rpow hθ0.le hq0.le,
        ← mul_assoc (1 / a 0 + 1 / ν), mul_left_comm (1 / a 0 + 1 / ν) (θ ^ (-ν)), hq_id]; ring
    rw [show (1 / a 0 + 1 / ν) * R ^ (-ν) =
        (1 / a 0 + 1 / ν) * (1 - s) ^ (-ν) + ν * t + secondOrderDrift P δ t s by linarith,
      h1s_pow, Real.rpow_neg hθ0.le]; dsimp only [E₁]
    field_simp [hν0.ne', ht0.ne', (Real.rpow_pos_of_pos hθ0 ν).ne',
      (by positivity : 1 + θ ^ ν ≠ 0)]; ring
  have hRq_ν : (R / q) ^ ν = (θ ^ ν / (1 + θ ^ ν)) * ((1 + E₀) * (1 + E₁)⁻¹) := by
    have hdiv := congrArg₂ (· / ·) hq_id hR_id
    rw [Real.rpow_neg hq0.le, Real.rpow_neg hR0.le] at hdiv; rw [Real.div_rpow hR0.le hq0.le]
    refine (Eq.symm ?_).trans (hdiv.trans ?_)
    · field_simp [hCa0.ne', (Real.rpow_pos_of_pos hq0 ν).ne', (Real.rpow_pos_of_pos hR0 ν).ne']
    · field_simp [hν0.ne', ht0.ne', (Real.rpow_pos_of_pos hθ0 ν).ne',
        (by positivity : 1 + θ ^ ν ≠ 0), h1E₁.ne']
  have hRq_1ν : (R / q) ^ (1 + ν) =
      θ ^ (1 + ν) * limitLaplace ν θ * (1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν)) := by
    have hpow := congrArg (fun z : ℝ ↦ z ^ (1 + 1 / ν)) hRq_ν
    have hexp : ν * (1 + 1 / ν) = 1 + ν := by field_simp [hν0.ne']; ring
    rw [← Real.rpow_mul (div_nonneg hR0.le hq0.le), hexp,
      Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (Real.rpow_nonneg hθ0.le ν) (by positivity), ← Real.rpow_mul hθ0.le, hexp,
      Real.mul_rpow h1E₀.le (inv_nonneg.mpr h1E₁.le), Real.inv_rpow h1E₁.le,
      ← Real.rpow_neg h1E₁.le, div_eq_mul_inv (θ ^ (1 + ν)),
      ← Real.rpow_neg (by positivity : 0 ≤ 1 + θ ^ ν), ← limitLaplace_def] at hpow
    linarith [hpow]
  rw [h.toHasSlowlyVaryingPGF.scaledMQPLaplace_eq_rpow_mul_div hP hcrit ht0.le hθ0,
    show Real.exp (-θ * mbpSurvivalProb P t) = s by dsimp only [s, x, q]; ring_nf]
  change s * (R / (1 - s)) ^ (1 + ν) * (L (1 / R) / L (1 / (1 - s))) = _
  rw [show (R / (1 - s)) ^ (1 + ν) = limitLaplace ν θ * (1 + (-r)) ^ (-(1 + ν)) *
      (1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν)) by
    rw [show R / (1 - s) = (R / q) / (θ * (1 + (-r))) by
        rw [h1s_eq]; field_simp [hq0.ne', hθ0.ne', h1r0.ne'],
      Real.div_rpow (div_nonneg hR0.le hq0.le) (mul_nonneg hθ0.le h1r0.le),
      Real.mul_rpow hθ0.le h1r0.le, hRq_1ν, div_eq_mul_inv, mul_inv, ← Real.rpow_neg h1r0.le]
    field_simp [(Real.rpow_pos_of_pos hθ0 (1 + ν)).ne']]
  ring

private lemma laplaceCutoffHi_rpow_le_self {ν t : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ht_exp : Real.exp 1 < t) : laplaceCutoffHi ν t ^ ν ≤ t := by
  have ht1 : 1 < t := lt_trans (by norm_num) ht_exp; have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht_exp.le
  dsimp only [laplaceCutoffHi]; rw [← Real.rpow_mul (by positivity)]
  have hexp : (2 / (1 + ν)) * ν ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  exact (Real.rpow_le_rpow (by positivity) (div_le_self ht0.le hlog1) (by positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le ht1.le hexp).trans_eq (Real.rpow_one t))

private lemma eventually_mul_rpow_neg_le_log_div_self {α : ℝ} (hα : 1 < α)
    {C M : ℝ} (hM : 0 < M) : ∀ᶠ t : ℝ in atTop, C * t ^ (-α) ≤ M * (Real.log t / t) := by
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).const_mul C :
      Tendsto (fun t : ℝ ↦ C * t ^ (-(α - 1))) atTop (𝓝 0)).eventually
      (Iic_mem_nhds hM)] with t ht hle
  have ht0 : 0 < t := lt_trans (Real.exp_pos 1) ht
  have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht.le
  rw [show C * t ^ (-α) = (C * t ^ (-(α - 1))) / t by
    rw [show -α = -(α - 1) + (-1 : ℝ) by ring, Real.rpow_add ht0, Real.rpow_neg_one]; ring]
  exact (div_le_div_of_nonneg_right hle ht0.le).trans
    ((div_le_div_of_nonneg_right (le_mul_of_one_le_right hM.le hlog1) ht0.le).trans_eq
      (mul_div_assoc M (Real.log t) t))

private lemma scaledMQPLaplace_tail_product_bound
    {ν θ s r L_rat E₀ A₀ E₁ A₁ B₁ B₂ C_head c_L x q_rpow_ub ε' lt_val : ℝ}
    (hν0 : 0 < ν) (hθ0 : 0 ≤ θ) (hs1 : s < 1)
    (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂) (hChead_pos : 0 < C_head)
    (hlt_pos : 0 < lt_val) (hε'_pos : 0 < ε')
    (hChead_ge : 4 * (1 + B₁) ≤ C_head) (h1s_le_x : 1 - s ≤ x) (hx0 : 0 < x)
    (hB1r : B₁ * r ≤ 1) (hr_le_x : r ≤ x)
    (hL0 : 0 < L_rat) (hL_sub : 1 - L_rat ≤ c_L * x ^ ν) (hL_le1 : L_rat ≤ 1)
    (hr_pow : |(1 + (-r)) ^ (-(1 + ν)) - 1| ≤ B₁ * r)
    (hD₀ : |(1 + E₀) ^ (1 + 1 / ν) - 1| ≤ B₁ * |E₀|)
    (hD₁ : |(1 + E₁) ^ (-(1 + 1 / ν)) - 1| ≤ B₁ * |E₁|)
    (hU₀ : |(1 + E₀) ^ (1 + 1 / ν) - 1 - (1 + 1 / ν) * E₀| ≤ B₂ * E₀ ^ 2)
    (hU₁ : |(1 + E₁) ^ (-(1 + 1 / ν)) - 1 + (1 + 1 / ν) * E₁| ≤ B₂ * E₁ ^ 2)
    (hB1E0 : B₁ * |E₀| ≤ 1 / 8) (hB1E1 : B₁ * |E₁| ≤ 1 / 8)
    (hE0_bd : |E₀| ≤ (5 / ν ^ 2) * lt_val) (hE1_bd : |E₁| ≤ (5 / ν ^ 2) * lt_val)
    (hlim_x : limitLaplace ν θ * x ≤ q_rpow_ub)
    (hlim_xν : c_L * (limitLaplace ν θ * x ^ ν) ≤ (ε' / 4) * lt_val)
    (hq_bd : 2 * C_head * q_rpow_ub ≤ (ε' / 4) * lt_val)
    (hquad : (2 * B₂ + B₁ ^ 2) * ((5 / ν ^ 2) * lt_val) ^ 2 ≤ (ε' / 16) * lt_val)
    (hEA0 : (1 + 1 / ν) * |E₀ - A₀| ≤ (ε' / 32) * lt_val)
    (hEA1 : (1 + 1 / ν) * |E₁ - A₁| ≤ (ε' / 8) * lt_val) :
    |limitLaplace ν θ * ((s * (1 + (-r)) ^ (-(1 + ν)) * L_rat) - 1) *
        ((1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν))) +
      limitLaplace ν θ * (((1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν))) -
        (1 + (1 + 1 / ν) * (A₀ - A₁)))| ≤ ε' * lt_val := by
  let P_head : ℝ := s * (1 + (-r)) ^ (-(1 + ν)) * L_rat
  let P_tail : ℝ := (1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν))
  let M_lin : ℝ := 1 + (1 + 1 / ν) * (A₀ - A₁)
  change |limitLaplace ν θ * (P_head - 1) * P_tail + limitLaplace ν θ * (P_tail - M_lin)| ≤ _
  have habs_le : ∀ {a b : ℝ}, |a - 1| ≤ b → |a| ≤ 1 + b := fun {a b} h1 ↦ by
    have := abs_sub_abs_le_abs_sub a 1; rw [abs_one] at this; linarith
  have hPtail_abs : |P_tail| ≤ 2 := by
    dsimp only [P_tail]; rw [abs_mul]
    exact (mul_le_mul ((habs_le hD₀).trans (by linarith : _ ≤ (5 / 4 : ℝ)))
      ((habs_le hD₁).trans (by linarith : _ ≤ (5 / 4 : ℝ)))
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hL_abs : |L_rat| ≤ 1 := by rwa [abs_of_pos hL0]
  have hs_sub : |s - 1| ≤ x := by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hs1)]
  have hPhead_sub : |P_head - 1| ≤ C_head * x + c_L * x ^ ν := by
    rw [show P_head - 1 = (s - 1) * (1 + (-r)) ^ (-(1 + ν)) * L_rat +
        ((1 + (-r)) ^ (-(1 + ν)) - 1) * L_rat + (L_rat - 1) by dsimp [P_head]; ring]
    have hr_abs : |(1 + (-r)) ^ (-(1 + ν))| ≤ 2 := (habs_le hr_pow).trans (by linarith)
    have ht1 : |(s - 1) * (1 + (-r)) ^ (-(1 + ν)) * L_rat| ≤ 2 * x := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hs_sub hr_abs (abs_nonneg _) hx0.le) hL_abs
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |((1 + (-r)) ^ (-(1 + ν)) - 1) * L_rat| ≤ B₁ * x := by
      rw [abs_mul]
      exact (mul_le_mul (hr_pow.trans (mul_le_mul_of_nonneg_left hr_le_x hB₁_pos.le))
        hL_abs (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_sub_comm L_rat 1, abs_of_nonneg (sub_nonneg.mpr hL_le1)]
    linarith [show (2 + B₁) * x ≤ C_head * x by gcongr; linarith]
  have hLpos := limitLaplace_pos (ν := ν) hθ0
  have hhead_term : |limitLaplace ν θ * (P_head - 1) * P_tail| ≤ (3 * ε' / 4) * lt_val := by
    rw [abs_mul, abs_mul, abs_of_pos hLpos]
    have hmul := (mul_le_mul (mul_le_mul_of_nonneg_left hPhead_sub hLpos.le) hPtail_abs
      (abs_nonneg _) (mul_nonneg hLpos.le (by nlinarith [hL_sub, hL_le1]))).trans_eq (by ring :
      limitLaplace ν θ * (C_head * x + c_L * x ^ ν) * 2 =
        2 * C_head * (limitLaplace ν θ * x) + 2 * (c_L * (limitLaplace ν θ * x ^ ν)))
    linarith [hmul, mul_le_mul_of_nonneg_left hlim_x (by positivity : 0 ≤ 2 * C_head),
      mul_le_mul_of_nonneg_left hlim_xν zero_le_two, hq_bd]
  have htail_term : |limitLaplace ν θ * (P_tail - M_lin)| ≤ (ε' / 4) * lt_val := by
    have hPtail_sub : |P_tail - M_lin| ≤ (ε' / 4) * lt_val := by
      rw [show P_tail - M_lin = ((1 + E₀) ^ (1 + 1 / ν) - 1 - (1 + 1 / ν) * E₀) +
          ((1 + E₁) ^ (-(1 + 1 / ν)) - 1 + (1 + 1 / ν) * E₁) +
          ((1 + E₀) ^ (1 + 1 / ν) - 1) * ((1 + E₁) ^ (-(1 + 1 / ν)) - 1) +
          (1 + 1 / ν) * (E₀ - A₀) - (1 + 1 / ν) * (E₁ - A₁) by dsimp [P_tail, M_lin]; ring]
      have hpos : 0 < 1 + 1 / ν := by positivity
      have hD_prod := (mul_le_mul (hD₀.trans (mul_le_mul_of_nonneg_left hE0_bd hB₁_pos.le))
        (hD₁.trans (mul_le_mul_of_nonneg_left hE1_bd hB₁_pos.le)) (abs_nonneg _)
        (by positivity)).trans_eq (by ring :
          B₁ * ((5 / ν ^ 2) * lt_val) * (B₁ * ((5 / ν ^ 2) * lt_val)) =
            B₁ ^ 2 * ((5 / ν ^ 2) * lt_val) ^ 2)
      have hsq : ∀ z : ℝ, |z| ≤ (5 / ν ^ 2) * lt_val →
          B₂ * z ^ 2 ≤ B₂ * ((5 / ν ^ 2) * lt_val) ^ 2 := fun z hz ↦
        mul_le_mul_of_nonneg_left (sq_abs z ▸ pow_le_pow_left₀ (abs_nonneg _) hz 2) hB₂_pos.le
      refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (by rw [abs_mul])))
        (by rw [abs_mul, abs_of_pos hpos]))) (by rw [abs_mul, abs_of_pos hpos]))).trans ?_
      linarith [hU₀, hU₁, hD_prod, hEA0, hEA1, hsq E₀ hE0_bd, hsq E₁ hE1_bd,
        mul_pos hε'_pos hlt_pos, (by ring : 2 * (B₂ * ((5 / ν ^ 2) * lt_val) ^ 2) +
          B₁ ^ 2 * ((5 / ν ^ 2) * lt_val) ^ 2 =
            (2 * B₂ + B₁ ^ 2) * ((5 / ν ^ 2) * lt_val) ^ 2).trans_le hquad]
    rw [abs_mul, abs_of_pos hLpos]
    exact (mul_le_mul (limitLaplace_le_one hν0 hθ0) hPtail_sub (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  exact (abs_add_le _ _).trans ((add_le_add hhead_term htail_term).trans_eq (by ring))

private lemma eventually_div_self_le_log_div_self {C M : ℝ} (hM : 0 < M) :
    ∀ᶠ t : ℝ in atTop, C / t ≤ M * (Real.log t / t) := by
  have hlim : Tendsto (fun t : ℝ ↦ C * (Real.log t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlim.eventually (Iic_mem_nhds hM)] with t ht1 hle
  have ht0 : 0 < t := zero_lt_one.trans ht1; have hlog0 : 0 < Real.log t := Real.log_pos ht1
  calc C / t = (C * (Real.log t)⁻¹) * (Real.log t / t) := by field_simp [ht0.ne', hlog0.ne']
    _ ≤ M * (Real.log t / t) := mul_le_mul_of_nonneg_right hle (div_nonneg hlog0.le ht0.le)

private lemma exists_interior_asymp_constants {ν a0 C_q B_neg B₁ B₂ C_log C_head δ_u ε₁ ε' : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hCq : 0 < C_q) (hBneg : 0 ≤ B_neg)
    (hδu : 0 < δ_u) (hε₁ : 0 < ε₁) (hε' : 0 < ε') :
    ∀ᶠ t : ℝ in atTop,
      laplaceCutoffHi ν t * (C_q * t ^ (-(1 / ν))) ≤ 2 * δ_u ∧
      B_neg * ((1 / 2) * (C_q * t ^ (-(1 / ν)))) ≤ ε₁ * (Real.log t / t) ∧
      B_neg * ((1 / 2) * (laplaceCutoffHi ν t ^ (1 - ν) * (C_q * t ^ (-(1 / ν))))) ≤
        ε₁ * (Real.log t / t) ∧
      4 * (C_log / (ν ^ 2 * t)) ≤ ε₁ * (Real.log t / t) ∧
      2 * C_head * (C_q * t ^ (-(1 / ν))) ≤ (ε' / 4) * (Real.log t / t) ∧
      (5 / ν ^ 2) * (Real.log t / t) ≤ δ_u ∧
      (2 * B₂ + B₁ ^ 2) * ((5 / ν ^ 2) * (Real.log t / t)) ^ 2 ≤ (ε' / 16) * (Real.log t / t) ∧
      (a0 / ν) * ((ν + a0) / (ν ^ 2 * a0 * t)) ≤ (ε' / 4) * (Real.log t / t) := by
  have he1 : 0 < 1 / ν - 2 / (1 + ν) := by
    rw [div_sub_div _ _ hν0.ne' (by positivity)]; exact div_pos (by linarith) (by positivity)
  have he2 : 1 < 1 + (1 - ν) ^ 2 / (ν * (1 + ν)) :=
    lt_add_of_pos_right 1 (div_pos (sq_pos_of_pos (by linarith)) (by positivity))
  have he3 : 1 < 1 / ν := one_lt_one_div hν0 hν1
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    ((tendsto_rpow_neg_atTop he1).const_mul C_q).eventually
      (by rw [mul_zero]; exact Iic_mem_nhds (mul_pos zero_lt_two hδu)),
    eventually_mul_rpow_neg_le_log_div_self he3 (C := B_neg * (1 / 2) * C_q) (M := ε₁) hε₁,
    eventually_mul_rpow_neg_le_log_div_self he2 (C := B_neg * (1 / 2) * C_q) (M := ε₁) hε₁,
    eventually_div_self_le_log_div_self (C := 4 * C_log / ν ^ 2) (M := ε₁) hε₁,
    eventually_mul_rpow_neg_le_log_div_self he3 (C := 2 * C_head * C_q) (M := ε' / 4)
      (by positivity),
    (tendsto_log_div_self_atTop.const_mul (5 / ν ^ 2)).eventually
      (by rw [mul_zero]; exact Iic_mem_nhds hδu),
    (tendsto_log_div_self_atTop.const_mul ((2 * B₂ + B₁ ^ 2) * (5 / ν ^ 2) ^ 2)).eventually
      (by rw [mul_zero]; exact Iic_mem_nhds (by positivity : 0 < ε' / 16)),
    eventually_div_self_le_log_div_self (C := (a0 / ν) * ((ν + a0) / (ν ^ 2 * a0)))
      (M := ε' / 4) (by positivity)] with t ht_exp h1 h2 h3 h5 h6 h7 h8 h9
  have ht0 : 0 < t := lt_trans (Real.exp_pos 1) ht_exp
  have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht_exp.le
  refine ⟨?_, by simpa only [mul_assoc] using h2, ?_, by convert h5 using 1; ring,
    by simpa only [mul_assoc] using h6, h7, ?_, by convert h9 using 1; ring⟩
  · have hhi : laplaceCutoffHi ν t ≤ t ^ (2 / (1 + ν)) :=
      Real.rpow_le_rpow (by positivity) (div_le_self ht0.le hlog1) (by positivity)
    refine ((mul_le_mul_of_nonneg_right hhi (by positivity)).trans_eq ?_).trans h1
    rw [mul_left_comm, ← Real.rpow_add ht0,
      show 2 / (1 + ν) + -(1 / ν) = -(1 / ν - 2 / (1 + ν)) by ring]
  · have hhi : laplaceCutoffHi ν t ^ (1 - ν) ≤ t ^ ((2 / (1 + ν)) * (1 - ν)) := by
      dsimp only [laplaceCutoffHi]; rw [← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (div_le_self ht0.le hlog1) (by positivity)
    have hpow_le : laplaceCutoffHi ν t ^ (1 - ν) * t ^ (-(1 / ν)) ≤
        t ^ (-(1 + (1 - ν) ^ 2 / (ν * (1 + ν)))) := by
      refine (mul_le_mul_of_nonneg_right hhi (by positivity)).trans_eq ?_
      rw [← Real.rpow_add ht0]; congr 1
      field_simp [hν0.ne', (by positivity : 1 + ν ≠ 0)]; ring
    rw [show B_neg * ((1 / 2) * (laplaceCutoffHi ν t ^ (1 - ν) * (C_q * t ^ (-(1 / ν))))) =
        (B_neg * (1 / 2) * C_q) * (laplaceCutoffHi ν t ^ (1 - ν) * t ^ (-(1 / ν))) by ring]
    exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans h3
  · exact (mul_le_mul_of_nonneg_right h8 (div_nonneg (by linarith) ht0.le)).trans_eq' (by ring)

private lemma scaledMQPLaplace_interior_algebraic_error
    {P : ℝ → ℕ → Measure ℕ} {L : ℝ → ℝ}
    {ν t θ s r R E₀ E₁ A₁ : ℝ} (hν0 : 0 < ν) (hθ0 : 0 < θ) (ht0 : 0 < t)
    (hlog0 : 0 < Real.log t)
    (hA₁ : A₁ = (1 / (1 + θ ^ ν)) * ((1 / ν ^ 2) * (Real.log t / t)) +
      (θ ^ ν / (1 + θ ^ ν)) * ((1 / ν ^ 2) * (Real.log (1 + θ ^ ν) / t)))
    (hfactor : scaledMQPLaplace P t θ =
      limitLaplace ν θ *
        (s * (1 + (-r)) ^ (-(1 + ν)) * (L (1 / R) / L (1 / (1 - s)))) *
        ((1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν)))) :
    (scaledMQPLaplace P t θ - limitLaplace ν θ) / (Real.log t / t) -
      laplaceErrorPrefactor ν θ * (1 - Real.log (1 + θ ^ ν) / Real.log t) =
    (limitLaplace ν θ * ((s * (1 + (-r)) ^ (-(1 + ν)) * (L (1 / R) / L (1 / (1 - s)))) - 1) *
        ((1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν))) +
      limitLaplace ν θ * (((1 + E₀) ^ (1 + 1 / ν) * (1 + E₁) ^ (-(1 + 1 / ν))) -
        (1 + (1 + 1 / ν) * ((1 / ν ^ 2) * (Real.log t / t) - A₁)))) / (Real.log t / t) := by
  have h1θν0 : 0 < 1 + θ ^ ν := by linarith [Real.rpow_nonneg hθ0.le ν]
  have hmain_id : limitLaplace ν θ * (1 + (1 + 1 / ν) * ((1 / ν ^ 2) * (Real.log t / t) - A₁)) -
      limitLaplace ν θ =
      (laplaceErrorPrefactor ν θ * (1 - Real.log (1 + θ ^ ν) / Real.log t)) *
        (Real.log t / t) := by
    rw [hA₁, limitLaplace_def, laplaceErrorPrefactor_apply]
    have hpow_rel : (1 + θ ^ ν) ^ (-(1 + 1 / ν)) * (1 + θ ^ ν)⁻¹ =
        (1 + θ ^ ν) ^ (-(2 + 1 / ν)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1θν0]; congr 1; ring
    rw [show θ ^ ν / (1 + θ ^ ν) ^ (2 + 1 / ν) * ((1 + ν) / ν ^ 3) *
        (1 - Real.log (1 + θ ^ ν) / Real.log t) * (Real.log t / t) =
        ((1 + θ ^ ν) ^ (-(1 + 1 / ν)) * (1 + θ ^ ν)⁻¹) * θ ^ ν *
          ((1 + 1 / ν) * (1 / ν ^ 2)) * (Real.log t / t - Real.log (1 + θ ^ ν) / t) by
      rw [hpow_rel, div_eq_mul_inv (θ ^ ν), ← Real.rpow_neg h1θν0.le]
      field_simp [hν0.ne', ht0.ne', hlog0.ne', h1θν0.ne']; ring]
    field_simp [hν0.ne', ht0.ne', h1θν0.ne']; ring
  rw [show (scaledMQPLaplace P t θ - limitLaplace ν θ) / (Real.log t / t) -
      laplaceErrorPrefactor ν θ * (1 - Real.log (1 + θ ^ ν) / Real.log t) =
      ((scaledMQPLaplace P t θ - limitLaplace ν θ) -
        (laplaceErrorPrefactor ν θ * (1 - Real.log (1 + θ ^ ν) / Real.log t)) *
          (Real.log t / t)) / (Real.log t / t) by field_simp [(div_pos hlog0 ht0).ne'],
    ← hmain_id, hfactor]
  congr 1; ring

private lemma HasRemainderRepresentation.exists_E0_interior_bounds
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_half : ε₁ ≤ 1 / 2) :
    ∀ᶠ t : ℝ in atTop,
      let E₀ : ℝ := ((1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t) / (ν * t)
      |E₀ - (1 / ν ^ 2) * (Real.log t / t)| ≤ ε₁ * (Real.log t / t) ∧
        |E₀| ≤ (5 / ν ^ 2) * (Real.log t / t) := by
  have hν0 : 0 < ν := h.nu_pos; have hν1 : ν < 1 := h.nu_lt_one
  have ha0 : 0 < a 0 := h.a_zero_pos
  let C_a : ℝ := 1 / a 0 + 1 / ν
  let C_log0 : ℝ := max (|Real.log (a 0 * ν)|) (|Real.log (a 0 * ν + 1)|)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (a 0 * ν),
    h.exists_secondOrderDrift_sub_log_le hP hcrit hδ (by positivity : 0 < ε₁ * ν / 2),
    eventually_div_self_le_log_div_self (C := C_a / ν) (M := ε₁ / 4) (by positivity),
    eventually_div_self_le_log_div_self (C := C_log0 / ν ^ 2) (M := ε₁ / 4) (by positivity)] with
    t ht1 ht_sq hdrift hCa_bd hClog_bd
  have ht0 : 0 < t := zero_lt_one.trans ht1; have hlog0 : 0 < Real.log t := Real.log_pos ht1
  have hlt0 : 0 < Real.log t / t := div_pos hlog0 ht0
  have hdrift0 : |secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)| ≤
      (ε₁ * ν / 2) * Real.log t := by
    simpa only [sub_zero, h.lambdaFn_one, one_mul, secondOrderSurvivalDrift_def] using
      hdrift 0 ⟨le_rfl, zero_lt_one⟩ (by rw [sub_zero, h.lambdaFn_one]; nlinarith)
  have hlog0_diff : |Real.log (a 0 * ν * t + 1) - Real.log t| ≤ C_log0 := by
    rw [show a 0 * ν * t + 1 = t * (a 0 * ν + t⁻¹) by field_simp [ht0.ne'],
      Real.log_mul ht0.ne' (by positivity), add_sub_cancel_left, abs_le]
    have hlo := Real.log_le_log (mul_pos ha0 hν0) (le_add_of_nonneg_right (inv_pos.mpr ht0).le)
    have hhi := Real.log_le_log (by positivity : 0 < a 0 * ν + t⁻¹)
      (add_le_add le_rfl (inv_le_one_of_one_le₀ ht1.le))
    exact ⟨by linarith [neg_abs_le (Real.log (a 0 * ν)),
        (le_max_left _ _ : |Real.log (a 0 * ν)| ≤ C_log0)],
      by linarith [le_abs_self (Real.log (a 0 * ν + 1)),
        (le_max_right _ _ : |Real.log (a 0 * ν + 1)| ≤ C_log0)]⟩
  let E₀ : ℝ := (C_a + secondOrderSurvivalDrift P δ t) / (ν * t)
  have hE₀_sub : |E₀ - (1 / ν ^ 2) * (Real.log t / t)| ≤ ε₁ * (Real.log t / t) := by
    have ht1' : |C_a / (ν * t)| ≤ (1 / 4) * (ε₁ * (Real.log t / t)) := by
      rw [abs_of_pos (div_pos (by positivity) (mul_pos hν0 ht0))]; convert hCa_bd using 1 <;> ring
    have ht2' : |(secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) /
        (ν * t)| ≤ (1 / 2) * (ε₁ * (Real.log t / t)) := by
      rw [abs_div, abs_of_pos (mul_pos hν0 ht0), div_le_iff₀ (mul_pos hν0 ht0)]
      exact hdrift0.trans_eq (by field_simp [ht0.ne'])
    have ht3' : |(Real.log (a 0 * ν * t + 1) - Real.log t) / (ν ^ 2 * t)| ≤
        (1 / 4) * (ε₁ * (Real.log t / t)) := by
      rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hν0) ht0)]
      exact (div_le_div_of_nonneg_right hlog0_diff (by positivity)).trans
        (by convert hClog_bd using 1 <;> ring)
    rw [show E₀ - (1 / ν ^ 2) * (Real.log t / t) = C_a / (ν * t) +
        (secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) / (ν * t) +
        (Real.log (a 0 * ν * t + 1) - Real.log t) / (ν ^ 2 * t) by
      dsimp only [E₀, C_a]; field_simp [hν0.ne', ht0.ne']; ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  refine ⟨hE₀_sub, ?_⟩; change |E₀| ≤ (5 / ν ^ 2) * (Real.log t / t)
  have h1 := abs_add_le (E₀ - (1 / ν ^ 2) * (Real.log t / t)) ((1 / ν ^ 2) * (Real.log t / t))
  rw [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ (1 / ν ^ 2) * (Real.log t / t))] at h1
  have h1_le : 1 ≤ 1 / ν ^ 2 := one_le_one_div (sq_pos_of_pos hν0) (pow_le_one₀ hν0.le hν1.le)
  rw [show (5 / ν ^ 2 : ℝ) * (Real.log t / t) = 5 * ((1 / ν ^ 2) * (Real.log t / t)) by ring]
  nlinarith [h1, hE₀_sub, hε₁_half, h1_le, hlt0]

private lemma HasRemainderRepresentation.interior_log_drift_diff
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {t θ c_q C_q c_lo_log c_hi_log : ℝ}
    (ht_exp : Real.exp 1 < t) (ht_va : (ν + a 0) / ν ≤ t)
    (hθ0 : 0 < θ) (hθ_le : θ ≤ laplaceCutoffHi ν t)
    (hcq0 : 0 < c_q) (hCq0 : 0 < C_q)
    (hq_ge : c_q * t ^ (-(1 / ν)) ≤ mbpSurvivalProb P t)
    (hq_le : mbpSurvivalProb P t ≤ C_q * t ^ (-(1 / ν)))
    (hx_le : θ * mbpSurvivalProb P t ≤ 1 / 2)
    (hclo0 : 0 < c_lo_log) (hclo1 : c_lo_log ≤ 1)
    (hclo2 : c_lo_log ≤ (ν * a 0 / (ν + a 0)) * ν * ((1 / 2) * c_q) ^ ν)
    (hchi1 : 1 ≤ c_hi_log) (hchi2 : a 0 * ν * C_q ^ ν ≤ c_hi_log) :
    let s : ℝ := Real.exp (-(θ * mbpSurvivalProb P t))
    lambdaFn ν L (1 - s) * ν * t ≤ t ^ 2 ∧
      |Real.log (lambdaFn ν L (1 - s) * ν * t + 1) - Real.log (1 + θ ^ ν)| ≤
        max (|Real.log c_lo_log|) (|Real.log c_hi_log|) := by
  have hν0 : 0 < ν := h.nu_pos; have hν1 : ν < 1 := h.nu_lt_one
  have ha0 : 0 < a 0 := h.a_zero_pos; have ht0 : 0 < t := lt_trans (Real.exp_pos 1) ht_exp
  let q : ℝ := mbpSurvivalProb P t; let x : ℝ := θ * q; let s : ℝ := Real.exp (-x)
  have hq0 : 0 < q := hP.mbpSurvivalProb_pos ht0.le; have hx0 : 0 < x := mul_pos hθ0 hq0
  have hs0 : 0 < s := Real.exp_pos _; have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1s0 : 0 < 1 - s := sub_pos.mpr hs1; have h1s1 : 1 - s ≤ 1 := by linarith
  have hlam_bd : (ν * a 0 / (ν + a 0)) * (1 - s) ^ ν ≤ lambdaFn ν L (1 - s) ∧
      lambdaFn ν L (1 - s) ≤ a 0 * (1 - s) ^ ν := by
    rw [h.lambdaFn_eq_of_delta_eq hδ h1s0 h1s1, div_mul_eq_mul_div]
    have hp0 : 0 ≤ (1 - s) ^ ν := Real.rpow_nonneg h1s0.le ν
    have hp1 : (1 - s) ^ ν ≤ 1 := Real.rpow_le_one h1s0.le h1s1 hν0.le
    refine ⟨div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith),
      (div_le_iff₀ (by nlinarith)).mpr ?_⟩
    linarith [mul_nonneg (mul_nonneg (mul_nonneg ha0.le ha0.le) hp0) (sub_nonneg.mpr hp1)]
  have hθν_le_t : θ ^ ν ≤ t :=
    (Real.rpow_le_rpow hθ0.le hθ_le hν0.le).trans (laplaceCutoffHi_rpow_le_self hν0 hν1 ht_exp)
  have h1s_rpow_le : (1 - s) ^ ν ≤ θ ^ ν * q ^ ν := by
    rw [← Real.mul_rpow hθ0.le hq0.le]
    exact Real.rpow_le_rpow h1s0.le (one_sub_exp_neg_bounds hx0.le).2 hν0.le
  refine ⟨?_, ?_⟩
  · have hq_rpow := h.mbpSurvivalProb_rpow_le_of_delta_eq hP hcrit hδ ht0
    calc lambdaFn ν L (1 - s) * ν * t
        ≤ (a 0 * (θ ^ ν * q ^ ν)) * ν * t := by gcongr; exact hlam_bd.2.trans (by gcongr)
      _ ≤ (a 0 * (t * ((ν + a 0) / (ν ^ 2 * a 0 * t)))) * ν * t := by gcongr
      _ = ((ν + a 0) / ν) * t := by field_simp [ha0.ne', hν0.ne', ht0.ne']
      _ ≤ t ^ 2 := (mul_le_mul_of_nonneg_right ht_va ht0.le).trans_eq (sq t).symm
  have hq_exp : ∀ {y : ℝ}, 0 < y → (y * t ^ (-(1 / ν))) ^ ν = y ^ ν * t⁻¹ := fun {y} hy0 ↦ by
    rw [Real.mul_rpow hy0.le (by positivity), ← Real.rpow_mul ht0.le,
      show -(1 / ν) * ν = -1 by field_simp [hν0.ne'], Real.rpow_neg_one]
  have h1s_ge : (((1 / 2 : ℝ) * c_q) ^ ν * t⁻¹) * θ ^ ν ≤ (1 - s) ^ ν := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (by nlinarith [(one_sub_exp_neg_bounds hx0.le).1, hx_le] : (1 / 2) * x ≤ 1 - s) hν0.le
    rw [Real.mul_rpow (by positivity) hx0.le, Real.mul_rpow hθ0.le hq0.le,
      Real.mul_rpow (by positivity) hcq0.le] at *
    calc (1 / 2 : ℝ) ^ ν * c_q ^ ν * t⁻¹ * θ ^ ν
        = (1 / 2 : ℝ) ^ ν * (θ ^ ν * (c_q * t ^ (-(1 / ν))) ^ ν) := by rw [hq_exp hcq0]; ring
      _ ≤ (1 / 2 : ℝ) ^ ν * (θ ^ ν * q ^ ν) := by gcongr
      _ ≤ (1 - s) ^ ν := h1
  have hprod_lo : c_lo_log * θ ^ ν ≤ lambdaFn ν L (1 - s) * ν * t :=
    calc c_lo_log * θ ^ ν ≤ ((ν * a 0 / (ν + a 0)) * ν * ((1 / 2) * c_q) ^ ν) * θ ^ ν := by gcongr
      _ = (ν * a 0 / (ν + a 0)) * ((((1 / 2) * c_q) ^ ν * t⁻¹) * θ ^ ν) * ν * t := by
          field_simp [ht0.ne']
      _ ≤ lambdaFn ν L (1 - s) * ν * t := by
          gcongr; exact (mul_le_mul_of_nonneg_left h1s_ge (by positivity)).trans hlam_bd.1
  have hprod_hi : lambdaFn ν L (1 - s) * ν * t ≤ c_hi_log * θ ^ ν :=
    calc lambdaFn ν L (1 - s) * ν * t
        ≤ (a 0 * (θ ^ ν * q ^ ν)) * ν * t := by
          gcongr; exact hlam_bd.2.trans (mul_le_mul_of_nonneg_left h1s_rpow_le ha0.le)
      _ ≤ (a 0 * (θ ^ ν * (C_q * t ^ (-(1 / ν))) ^ ν)) * ν * t := by gcongr
      _ = (a 0 * ν * C_q ^ ν) * θ ^ ν := by rw [hq_exp hCq0]; field_simp [ht0.ne']
      _ ≤ c_hi_log * θ ^ ν := by gcongr
  have h1θν0 : 0 < 1 + θ ^ ν := by linarith [Real.rpow_pos_of_pos hθ0 ν]
  have hlam0 : 0 ≤ lambdaFn ν L (1 - s) :=
    le_trans (by positivity : 0 ≤ (ν * a 0 / (ν + a 0)) * (1 - s) ^ ν) hlam_bd.1
  have hlog_lo := Real.log_le_log (mul_pos hclo0 h1θν0)
    (by linarith [hprod_lo, hclo1] : c_lo_log * (1 + θ ^ ν) ≤ lambdaFn ν L (1 - s) * ν * t + 1)
  have hlog_hi := Real.log_le_log (by positivity : 0 < lambdaFn ν L (1 - s) * ν * t + 1)
    (by linarith [hprod_hi, hchi1] : lambdaFn ν L (1 - s) * ν * t + 1 ≤ c_hi_log * (1 + θ ^ ν))
  rw [Real.log_mul hclo0.ne' h1θν0.ne'] at hlog_lo
  rw [Real.log_mul (zero_lt_one.trans_le hchi1).ne' h1θν0.ne'] at hlog_hi
  have hM1 : |Real.log c_lo_log| ≤ max |Real.log c_lo_log| |Real.log c_hi_log| := le_max_left _ _
  have hM2 : |Real.log c_hi_log| ≤ max |Real.log c_lo_log| |Real.log c_hi_log| := le_max_right _ _
  rw [abs_le]; exact ⟨by linarith [neg_abs_le (Real.log c_lo_log)],
    by linarith [le_abs_self (Real.log c_hi_log)]⟩

private lemma interior_E1_asymptotic_bound
    {ν t θ x r E₀ lam_s drift_s C_q B_neg C_log ε₁ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ht_exp : Real.exp 1 < t)
    (hθ0 : 0 < θ) (hθ_hi : θ ≤ laplaceCutoffHi ν t)
    (hBneg : 0 ≤ B_neg) (hCq : 0 < C_q) (hε₁ : 0 < ε₁) (hε₁_half : ε₁ ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr_le : r ≤ x / 2) (hx_le : x ≤ θ * (C_q * t ^ (-(1 / ν))))
    (hpow_neg : |(1 + (-r)) ^ (-ν) - 1| ≤ B_neg * |-r|)
    (hE₀_sub : |E₀ - (1 / ν ^ 2) * (Real.log t / t)| ≤ ε₁ * (Real.log t / t))
    (hE₀_half : |E₀| ≤ 1 / 2)
    (hdrift_s : |drift_s - (1 / ν) * Real.log (lam_s * ν * t + 1)| ≤ (ε₁ * ν / 2) * Real.log t)
    (hlog_diff : |Real.log (lam_s * ν * t + 1) - Real.log (1 + θ ^ ν)| ≤ C_log)
    (hBneg_1 : B_neg * ((1 / 2) * (C_q * t ^ (-(1 / ν)))) ≤ ε₁ * (Real.log t / t))
    (hBneg_2 : B_neg * ((1 / 2) * (laplaceCutoffHi ν t ^ (1 - ν) * (C_q * t ^ (-(1 / ν))))) ≤
      ε₁ * (Real.log t / t))
    (hClog_le : 4 * (C_log / (ν ^ 2 * t)) ≤ ε₁ * (Real.log t / t)) :
    let w₀ : ℝ := 1 / (1 + θ ^ ν); let w₁ : ℝ := θ ^ ν / (1 + θ ^ ν)
    let E₁ : ℝ := w₀ * ((1 + E₀) * (1 + (-r)) ^ (-ν) - 1) + w₁ * (drift_s / (ν * t))
    let A₁ : ℝ := w₀ * ((1 / ν ^ 2) * (Real.log t / t)) +
      w₁ * ((1 / ν ^ 2) * (Real.log (1 + θ ^ ν) / t))
    |E₁ - A₁| ≤ 4 * ε₁ * (Real.log t / t) ∧ |E₁| ≤ (5 / ν ^ 2) * (Real.log t / t) := by
  intro w₀ w₁ E₁ A₁
  have ht1 : 1 < t := lt_trans (by norm_num) ht_exp; have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog0 : 0 < Real.log t := Real.log_pos ht1; have hlt0 : 0 < Real.log t / t := by positivity
  have ⟨hw₀0, hw₁0⟩ : 0 < w₀ ∧ 0 < w₁ := ⟨by positivity, by positivity⟩
  have hw₀1 : w₀ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.rpow_nonneg hθ0.le ν])
  have hw₁1 : w₁ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.rpow_nonneg hθ0.le ν])
  have hE₁_sub : |E₁ - A₁| ≤ 4 * ε₁ * (Real.log t / t) := by
    have hp1 : |w₀ * (E₀ - (1 / ν ^ 2) * (Real.log t / t))| ≤ ε₁ * (Real.log t / t) := by
      rw [abs_mul, abs_of_pos hw₀0]
      exact (mul_le_mul hw₀1 hE₀_sub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hp2 : |w₀ * ((1 + E₀) * ((1 + (-r)) ^ (-ν) - 1))| ≤ 2 * ε₁ * (Real.log t / t) := by
      have h1E₀ : |1 + E₀| ≤ 2 := (abs_add_le 1 E₀).trans (by rw [abs_one]; linarith)
      have hw₀_r : w₀ * (B_neg * r) ≤ ε₁ * (Real.log t / t) := by
        rcases le_or_gt θ 1 with hθ1 | hθ1
        · exact ((mul_le_mul hw₀1 (mul_le_mul_of_nonneg_left (by
            linarith [hr_le, hx_le.trans (mul_le_of_le_one_left (by positivity) hθ1)] :
            r ≤ (1 / 2) * (C_q * t ^ (-(1 / ν)))) hBneg) (by positivity) zero_le_one).trans_eq
            (one_mul _)).trans hBneg_1
        · have hw₀_le : w₀ ≤ θ ^ (-ν) := by
            dsimp only [w₀]; rw [one_div, Real.rpow_neg hθ0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hθ0 ν)
              (by linarith [Real.rpow_pos_of_pos hθ0 ν])
          have hθp : θ ^ (-ν) * θ = θ ^ (1 - ν) := by
            conv_lhs => rhs; rw [← Real.rpow_one θ]
            rw [← Real.rpow_add hθ0, show -ν + 1 = 1 - ν by ring]
          calc w₀ * (B_neg * r) ≤ θ ^ (-ν) * (B_neg * (θ * (C_q * t ^ (-(1 / ν))) / 2)) := by
                gcongr; linarith
            _ = B_neg * ((1 / 2) * ((θ ^ (-ν) * θ) * (C_q * t ^ (-(1 / ν))))) := by ring
            _ = B_neg * ((1 / 2) * (θ ^ (1 - ν) * (C_q * t ^ (-(1 / ν))))) := by rw [hθp]
            _ ≤ B_neg * ((1 / 2) *
                (laplaceCutoffHi ν t ^ (1 - ν) * (C_q * t ^ (-(1 / ν))))) := by gcongr
            _ ≤ ε₁ * (Real.log t / t) := hBneg_2
      rw [abs_mul, abs_of_pos hw₀0, abs_mul]
      have hpow' : |(1 + (-r)) ^ (-ν) - 1| ≤ B_neg * r := by
        simpa [abs_neg, abs_of_nonneg hr0] using hpow_neg
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h1E₀ hpow' (abs_nonneg _) zero_le_two)
        hw₀0.le).trans (by linarith)
    have hp3 : |w₁ * ((drift_s - (1 / ν) * Real.log (lam_s * ν * t + 1)) / (ν * t))| ≤
        (1 / 2) * ε₁ * (Real.log t / t) := by
      rw [abs_mul, abs_of_pos hw₁0, abs_div, abs_of_pos (mul_pos hν0 ht0)]
      exact (mul_le_of_le_one_left (by positivity) hw₁1).trans
        ((div_le_iff₀ (mul_pos hν0 ht0)).mpr
          (hdrift_s.trans_eq (by field_simp [hν0.ne', ht0.ne'])))
    have hp4 : |w₁ * ((Real.log (lam_s * ν * t + 1) - Real.log (1 + θ ^ ν)) / (ν ^ 2 * t))| ≤
        (1 / 2) * ε₁ * (Real.log t / t) := by
      rw [abs_mul, abs_of_pos hw₁0, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hν0) ht0)]
      exact (mul_le_mul hw₁1 ((div_le_div_of_nonneg_right hlog_diff (by positivity)).trans
        (by linarith : _ ≤ (1 / 4) * (ε₁ * (Real.log t / t)))) (by positivity) zero_le_one).trans
        (by rw [one_mul]; linarith [mul_pos hε₁ hlt0])
    rw [show E₁ - A₁ = w₀ * (E₀ - (1 / ν ^ 2) * (Real.log t / t)) +
        w₀ * ((1 + E₀) * ((1 + (-r)) ^ (-ν) - 1)) +
        w₁ * ((drift_s - (1 / ν) * Real.log (lam_s * ν * t + 1)) / (ν * t)) +
        w₁ * ((Real.log (lam_s * ν * t + 1) - Real.log (1 + θ ^ ν)) / (ν ^ 2 * t)) by
      dsimp only [E₁, A₁]; field_simp [hν0.ne', ht0.ne']; ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans (by linarith)
  have hlog_1θν_le : Real.log (1 + θ ^ ν) ≤ 2 * Real.log t := by
    have hθν_le : θ ^ ν ≤ t :=
      (Real.rpow_le_rpow hθ0.le hθ_hi hν0.le).trans (laplaceCutoffHi_rpow_le_self hν0 hν1 ht_exp)
    have ht2 : (2 : ℝ) < t := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by nlinarith : 1 + θ ^ ν ≤ t ^ (2 : ℕ))
  have hlog1θν_nn : 0 ≤ Real.log (1 + θ ^ ν) :=
    Real.log_nonneg (by linarith [Real.rpow_nonneg hθ0.le ν])
  have hA₁_le : A₁ ≤ (3 / ν ^ 2) * (Real.log t / t) := by
    have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ (1 / ν ^ 2) * (Real.log t / t)) hw₀1
    have h2 := (mul_le_of_le_one_left (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ν ^ 2)
        (div_nonneg hlog1θν_nn ht0.le)) hw₁1).trans
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_1θν_le ht0.le)
        (by positivity : (0 : ℝ) ≤ 1 / ν ^ 2)).trans_eq
        (by ring : _ = (2 / ν ^ 2) * (Real.log t / t)))
    dsimp only [A₁]; linarith [show (3 / ν ^ 2) * (Real.log t / t) =
      (1 / ν ^ 2) * (Real.log t / t) + (2 / ν ^ 2) * (Real.log t / t) by ring]
  refine ⟨hE₁_sub, ?_⟩
  have hA₁_nn : 0 ≤ A₁ := add_nonneg (by positivity)
    (mul_nonneg hw₁0.le (mul_nonneg (by positivity) (div_nonneg hlog1θν_nn ht0.le)))
  have htri := abs_add_le A₁ (E₁ - A₁)
  rw [add_sub_cancel, abs_of_nonneg hA₁_nn] at htri
  have h4ε := mul_le_mul_of_nonneg_right
    (by linarith [hε₁_half, one_le_one_div (sq_pos_of_pos hν0) (pow_le_one₀ hν0.le hν1.le),
      show 2 * (1 / ν ^ 2) = 2 / ν ^ 2 by ring] : 4 * ε₁ ≤ 2 / ν ^ 2) hlt0.le
  linarith [show (3 / ν ^ 2) * (Real.log t / t) + (2 / ν ^ 2) * (Real.log t / t) =
    (5 / ν ^ 2) * (Real.log t / t) by ring]

private lemma HasRemainderRepresentation.exists_scaledMQPLaplace_interior_bound
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ θ ∈ Icc (laplaceCutoffLo ν t) (laplaceCutoffHi ν t),
      |(scaledMQPLaplace P t θ - limitLaplace ν θ) / (Real.log t / t) -
        laplaceErrorPrefactor ν θ * (1 - Real.log (1 + θ ^ ν) / Real.log t)| ≤ ε := by
  have hν0 : 0 < ν := h.nu_pos; have hν1 : ν < 1 := h.nu_lt_one
  have ha0 : 0 < a 0 := h.a_zero_pos
  let ε' : ℝ := min ε 1; have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  let C_q : ℝ := ((ν + a 0) / (ν ^ 2 * a 0)) ^ (1 / ν); let c_q : ℝ := (2 * a 0 * ν)⁻¹ ^ (1 / ν)
  have ⟨hCq_pos, hcq_pos⟩ : 0 < C_q ∧ 0 < c_q := ⟨by positivity, by positivity⟩
  obtain ⟨B₁_1, B₂_1, _, _, hpow1⟩ := exists_rpow_one_add_bound (-(1 + ν))
  obtain ⟨B₁_2, B₂_2, _, _, hpow2⟩ := exists_rpow_one_add_bound (-(1 + 1 / ν))
  obtain ⟨B₁_3, B₂_3, _, _, hpow3⟩ := exists_rpow_one_add_bound (1 + 1 / ν)
  obtain ⟨B_neg, _, hBneg_nn, _, hpow_neg⟩ := exists_rpow_one_add_bound (-ν)
  let B₁ : ℝ := max 1 (max B₁_1 (max B₁_2 B₁_3)); let B₂ : ℝ := max 1 (max B₂_1 (max B₂_2 B₂_3))
  have ⟨hB₁_pos, hB₂_pos⟩ : 0 < B₁ ∧ 0 < B₂ := ⟨by positivity, by positivity⟩
  have hB_le : B₁_1 ≤ B₁ ∧ B₁_2 ≤ B₁ ∧ B₁_3 ≤ B₁ ∧ B₂_2 ≤ B₂ ∧ B₂_3 ≤ B₂ := by simp [B₁, B₂]
  let ε₁ : ℝ := ε' / (32 * (1 + 1 / ν)); have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_le_half : ε₁ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr
    ((min_le_right ε 1).trans (by linarith only [one_div_pos.mpr hν0]))
  let c_lo_log : ℝ := min 1 ((ν * a 0 / (ν + a 0)) * ν * ((1 / 2) * c_q) ^ ν)
  let c_hi_log : ℝ := max 1 (a 0 * ν * C_q ^ ν)
  let δ_u : ℝ := min (1 / 4 : ℝ) (1 / (8 * B₁)); let C_head : ℝ := 4 * (1 + a 0 / ν) * (1 + B₁)
  have hq_rpow_bounds : ∀ᶠ t : ℝ in atTop, c_q * t ^ (-(1 / ν)) ≤ mbpSurvivalProb P t ∧
      mbpSurvivalProb P t ≤ C_q * t ^ (-(1 / ν)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      h.exists_mbpSurvivalProb_rpow_ge_of_delta_eq hP hcrit hδ] with t ht hge
    have hq0 : 0 < mbpSurvivalProb P t := hP.mbpSurvivalProb_pos ht.le
    have hconv : ∀ {y : ℝ}, 0 < y → (y / t) ^ (1 / ν) = y ^ (1 / ν) * t ^ (-(1 / ν)) :=
      fun hy ↦ by rw [div_eq_mul_inv, Real.mul_rpow hy.le (by positivity), Real.inv_rpow ht.le,
        ← Real.rpow_neg ht.le]
    have hexp : (mbpSurvivalProb P t ^ ν) ^ (1 / ν) = mbpSurvivalProb P t := by
      rw [← Real.rpow_mul hq0.le, mul_one_div_cancel hν0.ne', Real.rpow_one]
    refine ⟨((Real.rpow_le_rpow (by positivity) hge (by positivity : 0 ≤ 1 / ν)).trans_eq
        hexp).trans_eq' (by rw [show (2 * a 0 * ν * t)⁻¹ = (2 * a 0 * ν)⁻¹ / t by ring,
          hconv (by positivity)]),
      ((Real.rpow_le_rpow (by positivity) (h.mbpSurvivalProb_rpow_le_of_delta_eq hP hcrit hδ ht)
        (by positivity : 0 ≤ 1 / ν)).trans_eq' hexp).trans_eq (by
        rw [show (ν + a 0) / (ν ^ 2 * a 0 * t) = ((ν + a 0) / (ν ^ 2 * a 0)) / t by ring,
          hconv (by positivity)])⟩
  have h_asymp := exists_interior_asymp_constants (a0 := a 0) (B₁ := B₁) (B₂ := B₂)
    (C_log := max (|Real.log c_lo_log|) (|Real.log c_hi_log|)) (C_head := C_head) hν0 hν1
    hCq_pos hBneg_nn (by positivity : 0 < δ_u) hε₁_pos hε'_pos
  filter_upwards [eventually_gt_atTop (Real.exp 1), eventually_ge_atTop ((ν + a 0) / ν),
    hq_rpow_bounds, h.exists_E0_interior_bounds hP hcrit hδ hε₁_pos hε₁_le_half,
    h.exists_secondOrderDrift_sub_log_le hP hcrit hδ (by positivity : 0 < ε₁ * ν / 2),
    h_asymp] with t ht_exp ht_va ⟨hq_ge_cq, hq_le_Cq⟩ ⟨hE₀_sub, hE₀_bound⟩ hdrift_all
    ⟨hhi_q_le, hBneg_1, hBneg_2, hClog_le, hq_bd, hE_le_δu, hquad_bd, hxν_bd⟩
  have ht1 : 1 < t := lt_trans (by norm_num) ht_exp; have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog0 : 0 < Real.log t := Real.log_pos ht1
  have hlt_pos : 0 < Real.log t / t := by positivity
  have hδ_14 : δ_u ≤ 1 / 4 := min_le_left _ _
  have hB1_δu : B₁ * δ_u ≤ 1 / 8 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    hB₁_pos.le).trans_eq (by field_simp [hB₁_pos.ne'])
  have hE₀_half : |((1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t) / (ν * t)| ≤ 1 / 2 :=
    (hE₀_bound.trans hE_le_δu).trans (hδ_14.trans (by norm_num))
  intro θ hθ_mem
  have hθ0 : 0 < θ := (Real.rpow_pos_of_pos hlt_pos _).trans_le hθ_mem.1
  let q : ℝ := mbpSurvivalProb P t; let x : ℝ := θ * q; let s : ℝ := Real.exp (-x)
  let r : ℝ := expSubLinearRelErr x; let R : ℝ := mbpSurvivalPGF P t s
  let E₀ : ℝ := ((1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t) / (ν * t)
  have hq0 : 0 < q := hP.mbpSurvivalProb_pos ht0.le; have hx0 : 0 < x := mul_pos hθ0 hq0
  have hx_le_δu : x ≤ 2 * δ_u :=
    (mul_le_mul hθ_mem.2 hq_le_Cq hq0.le (hθ0.trans_le hθ_mem.2).le).trans hhi_q_le
  have hx_le_half : x ≤ 1 / 2 := by linarith only [hx_le_δu, hδ_14]
  have hs0 : 0 < s := Real.exp_pos _; have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1s0 : 0 < 1 - s := sub_pos.mpr hs1; have h1s1 : 1 - s ≤ 1 := by linarith only [hs0]
  obtain ⟨hr0, hr_le⟩ := expSubLinearRelErr_bounds hx0
  have hr_le_δu : r ≤ δ_u := by linarith only [hr_le, hx_le_δu, hδ_14]
  have hr_half : |-r| ≤ 1 / 2 := by
    rw [abs_neg, abs_of_nonneg hr0]; linarith only [hr_le_δu, hδ_14]
  obtain ⟨hlam_t2, hlog_s_diff⟩ := h.interior_log_drift_diff hP hcrit hδ ht_exp ht_va hθ0 hθ_mem.2
    hcq_pos hCq_pos hq_ge_cq hq_le_Cq hx_le_half (by positivity) (min_le_left _ _)
    (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨hE₁_sub, hE₁_bound⟩ := interior_E1_asymptotic_bound hν0 hν1 ht_exp hθ0 hθ_mem.2 hBneg_nn
    hCq_pos hε₁_pos hε₁_le_half hr0 hr_le (mul_le_mul_of_nonneg_left hq_le_Cq hθ0.le)
    (hpow_neg (-r) hr_half).1 hE₀_sub hE₀_half (hdrift_all s ⟨hs0.le, hs1⟩ hlam_t2) hlog_s_diff
    hBneg_1 hBneg_2 hClog_le
  let E₁ : ℝ := (1 / (1 + θ ^ ν)) * ((1 + E₀) * (1 + (-r)) ^ (-ν) - 1) +
    (θ ^ ν / (1 + θ ^ ν)) * (secondOrderDrift P δ t s / (ν * t))
  let A₀ : ℝ := (1 / ν ^ 2) * (Real.log t / t)
  let A₁ : ℝ := (1 / (1 + θ ^ ν)) * A₀ +
    (θ ^ ν / (1 + θ ^ ν)) * ((1 / ν ^ 2) * (Real.log (1 + θ ^ ν) / t))
  have hE₁_half : |E₁| ≤ 1 / 2 := (hE₁_bound.trans hE_le_δu).trans (hδ_14.trans (by norm_num))
  have hfactor := h.scaledMQPLaplace_algebraic_factor hP hcrit hδ ht0 hθ0
    (by linarith only [(abs_le.mp hE₀_half).1]) (by linarith only [(abs_le.mp hE₁_half).1])
  have hR0 : 0 < R := hP.mbpSurvivalPGF_pos ht0.le ⟨hs0.le, hs1⟩
  have hR1s : R ≤ 1 - s := hP.mbpSurvivalPGF_le_one_sub hcrit ht0.le ⟨hs0.le, hs1.le⟩
  have hL_bd := h.L_div_L_sub_one_bounds_of_delta_eq hδ hR0 hR1s h1s1
  have hL_pos : 0 < L (1 / R) / L (1 / (1 - s)) := div_pos
    (h.L_pos _ (one_le_one_div hR0 (hR1s.trans h1s1))) (h.L_pos _ (one_le_one_div h1s0 h1s1))
  have hq_lim_bd : limitLaplace ν θ * x ≤ C_q * t ^ (-(1 / ν)) := by
    rw [show limitLaplace ν θ * x = (limitLaplace ν θ * θ) * q by dsimp only [x]; ring]
    exact (mul_le_of_le_one_left hq0.le (limitLaplace_mul_le_one hν0 hθ0.le)).trans hq_le_Cq
  have hxν_lim_bd : (a 0 / ν) * (limitLaplace ν θ * x ^ ν) ≤ (ε' / 4) * (Real.log t / t) := by
    rw [show x ^ ν = θ ^ ν * q ^ ν from Real.mul_rpow hθ0.le hq0.le,
      ← mul_assoc (limitLaplace ν θ)]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul (limitLaplace_mul_rpow_le_one hν0 hθ0.le)
      (h.mbpSurvivalProb_rpow_le_of_delta_eq hP hcrit hδ ht0) (by positivity)
      zero_le_one).trans_eq (one_mul _)) (by positivity)).trans hxν_bd
  have hprod_tot := scaledMQPLaplace_tail_product_bound (s := s) (r := r)
    (L_rat := L (1 / R) / L (1 / (1 - s))) (E₀ := E₀) (A₀ := A₀) (E₁ := E₁) (A₁ := A₁)
    (C_head := C_head) (c_L := a 0 / ν) (x := x) (q_rpow_ub := C_q * t ^ (-(1 / ν)))
    (lt_val := Real.log t / t) hν0 hθ0.le hs1 hB₁_pos hB₂_pos (by positivity) hlt_pos hε'_pos
    (by change 4 * (1 + B₁) ≤ 4 * (1 + a 0 / ν) * (1 + B₁)
        nlinarith only [div_nonneg ha0.le hν0.le, hB₁_pos])
    (one_sub_exp_neg_bounds hx0.le).2 hx0
    ((mul_le_mul_of_nonneg_left hr_le_δu hB₁_pos.le).trans (hB1_δu.trans (by norm_num)))
    (hr_le.trans (half_le_self hx0.le)) hL_pos
    (hL_bd.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h1s0.le (one_sub_exp_neg_bounds hx0.le).2 hν0.le) (by positivity)))
    (by linarith only [hL_bd.1])
    (by have h1 := (hpow1 (-r) hr_half).1; rw [abs_neg, abs_of_nonneg hr0] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hB_le.1 hr0))
    ((hpow3 E₀ hE₀_half).1.trans (mul_le_mul_of_nonneg_right hB_le.2.2.1 (abs_nonneg _)))
    ((hpow2 E₁ hE₁_half).1.trans (mul_le_mul_of_nonneg_right hB_le.2.1 (abs_nonneg _)))
    ((hpow3 E₀ hE₀_half).2.trans (mul_le_mul_of_nonneg_right hB_le.2.2.2.2 (sq_nonneg _)))
    (by simpa only [neg_mul, sub_neg_eq_add] using (hpow2 E₁ hE₁_half).2.trans
          (mul_le_mul_of_nonneg_right hB_le.2.2.2.1 (sq_nonneg _)))
    ((mul_le_mul_of_nonneg_left (hE₀_bound.trans hE_le_δu) hB₁_pos.le).trans hB1_δu)
    ((mul_le_mul_of_nonneg_left (hE₁_bound.trans hE_le_δu) hB₁_pos.le).trans hB1_δu)
    hE₀_bound hE₁_bound hq_lim_bd hxν_lim_bd hq_bd hquad_bd
    ((mul_le_mul_of_nonneg_left hE₀_sub (by positivity)).trans_eq
      (by dsimp only [ε₁]; field_simp [(by positivity : 1 + 1 / ν ≠ 0)]))
    ((mul_le_mul_of_nonneg_left hE₁_sub (by positivity)).trans_eq
      (by dsimp only [ε₁]; field_simp [(by positivity : 1 + 1 / ν ≠ 0)]; ring))
  rw [scaledMQPLaplace_interior_algebraic_error (s := s) (r := r) (R := R) (E₀ := E₀) (E₁ := E₁)
    (A₁ := A₁) hν0 hθ0 ht0 hlog0 rfl hfactor, abs_div, abs_of_pos hlt_pos, div_le_iff₀ hlt_pos]
  exact hprod_tot.trans (mul_le_mul_of_nonneg_right (min_le_left ε 1) hlt_pos.le)

private lemma laplaceErrorPrefactor_eq {ν θ : ℝ} (hθ : 0 < θ) :
    laplaceErrorPrefactor ν θ = limitLaplace ν θ * (θ ^ ν / (1 + θ ^ ν)) * ((1 + ν) / ν ^ 3) := by
  have h1θν0 : 0 < 1 + θ ^ ν := by linarith [Real.rpow_nonneg hθ.le ν]
  rw [laplaceErrorPrefactor_apply, limitLaplace_def, div_eq_mul_inv (θ ^ ν),
    ← Real.rpow_neg h1θν0.le, show -(2 + 1 / ν) = -(1 + 1 / ν) + (-1 : ℝ) by ring,
    Real.rpow_add h1θν0, Real.rpow_neg_one, div_eq_mul_inv (θ ^ ν)]; ring

/-- **Theorem 4 (`\label{MyTh:4}`, `(3.13)`), pointwise Laplace transform expansion**:
under Basic assumptions and the canonical remainder specification `(1.12)`, for all $\theta > 0$,
$$
  \frac{\Psi(t; \theta) - \Psi(\theta)}{(\ln t)/t}
  \longrightarrow \Psi(\theta) \frac{\theta^\nu}{1 + \theta^\nu} \frac{1 + \nu}{\nu^3}
  \qquad (t \to \infty).
$$ -/
theorem HasRemainderRepresentation.scaledMQPLaplace_asymptotic_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t : ℝ ↦ (scaledMQPLaplace P t θ - limitLaplace ν θ) / (Real.log t / t))
      atTop (𝓝 (limitLaplace ν θ * (θ ^ ν / (1 + θ ^ ν)) * ((1 + ν) / ν ^ 3))) := by
  have hν0 : 0 < ν := h.nu_pos
  have hlim_factor := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := Real.log (1 + θ ^ ν))).div_atTop
      Real.tendsto_log_atTop)).const_mul (laplaceErrorPrefactor ν θ)
  simp only [sub_zero, mul_one] at hlim_factor
  rw [← laplaceErrorPrefactor_eq hθ, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [h.exists_scaledMQPLaplace_interior_bound hP hcrit hδ (half_pos hε),
    (tendsto_laplaceCutoffLo_atTop hν0).eventually (Iic_mem_nhds hθ),
    (tendsto_laplaceCutoffHi_atTop hν0).eventually (eventually_ge_atTop θ),
    hlim_factor.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with t hint hlo hhi hlim
  rw [Real.dist_eq] at hlim ⊢
  exact (abs_sub_le _ (laplaceErrorPrefactor ν θ *
    (1 - Real.log (1 + θ ^ ν) / Real.log t)) _).trans_lt (by linarith [hint θ ⟨hlo, hhi⟩])

/-- **Theorem 4 (`\label{MyTh:4}`, `(1.23)`), uniform supremum asymptotic on $(0, \infty)$**:
under Basic assumptions and `(1.12)`, the rescaled uniform distance
$\sup_{\theta > 0} |\Psi(t; \theta) - \Psi(\theta)| / ((\ln t)/t)$ converges as $t \to \infty$ to
the sharp constant $(1 + \nu)^{2 + 1/\nu} / (\nu^2 (1 + 2\nu)^{2 + 1/\nu})$, which is strictly
smaller than $(1 + \nu)/\nu^3$. -/
theorem HasRemainderRepresentation.sSup_laplaceAbsDiff_asymptotic_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    Tendsto (fun t : ℝ ↦ sSup (laplaceAbsDiff P ν t '' Ioi (0 : ℝ)) / (Real.log t / t))
      atTop (𝓝 ((1 + ν) ^ (2 + 1 / ν) / (ν ^ 2 * (1 + 2 * ν) ^ (2 + 1 / ν)))) ∧
    (1 + ν) ^ (2 + 1 / ν) / (ν ^ 2 * (1 + 2 * ν) ^ (2 + 1 / ν)) < (1 + ν) / ν ^ 3 := by
  have hν0 : 0 < ν := h.nu_pos; have hν1 : ν < 1 := h.nu_lt_one
  let M : ℝ := (1 + ν) ^ (2 + 1 / ν) / (ν ^ 2 * (1 + 2 * ν) ^ (2 + 1 / ν))
  have hM_eq : sSup (laplaceErrorPrefactor ν '' Ioi (0 : ℝ)) = M :=
    sSup_laplaceErrorPrefactor_eq hν0
  refine ⟨?_, ?_⟩
  · have hpref_bdd : BddAbove (laplaceErrorPrefactor ν '' Ioi (0 : ℝ)) := ⟨(1 + ν) / ν ^ 3, by
      rintro _ ⟨θ, hθ : 0 < θ, rfl⟩; rw [laplaceErrorPrefactor_apply]
      have hθν0 : 0 < θ ^ ν := Real.rpow_pos_of_pos hθ ν
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr
        (le_trans (by linarith) ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [one_div_pos.mpr hν0])))))⟩
    have hpref_le : ∀ θ : ℝ, 0 < θ → laplaceErrorPrefactor ν θ ≤ M := fun θ hθ ↦ by
      rw [← hM_eq]; exact le_csSup hpref_bdd (mem_image_of_mem _ hθ)
    rw [Metric.tendsto_nhds]; intro ε hε
    let ε' : ℝ := ε / 2; have hε'_pos : 0 < ε' := half_pos hε
    let θ₀ : ℝ := (ν / (1 + ν)) ^ (1 / ν)
    have hθ₀_pos : 0 < θ₀ := Real.rpow_pos_of_pos (by positivity) _
    have hpref_θ₀ : laplaceErrorPrefactor ν θ₀ = M := by
      rw [laplaceErrorPrefactor_apply]; dsimp only [θ₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν0.ne', Real.rpow_one]
      have ⟨h1ν, h12ν⟩ : 0 < 1 + ν ∧ 0 < 1 + 2 * ν := ⟨by positivity, by positivity⟩
      rw [show 1 + ν / (1 + ν) = (1 + 2 * ν) / (1 + ν) by field_simp [h1ν.ne']; ring,
        Real.div_rpow h12ν.le h1ν.le]
      dsimp only [M]; field_simp [hν0.ne', h1ν.ne', (Real.rpow_pos_of_pos h1ν _).ne',
        (Real.rpow_pos_of_pos h12ν _).ne']
    have hlim_θ₀ := h.scaledMQPLaplace_asymptotic_of_delta_eq hP hcrit hδ hθ₀_pos
    rw [← laplaceErrorPrefactor_eq hθ₀_pos, hpref_θ₀] at hlim_θ₀
    have hlow_ev := hlim_θ₀.eventually (Ici_mem_nhds (by linarith : M - ε' < M))
    filter_upwards [eventually_gt_atTop (Real.exp 1), hlow_ev,
      (tendsto_log_div_self_atTop.const_mul (1 + 1 / ν)).eventually
        (by rw [mul_zero]; exact Iic_mem_nhds (by positivity : 0 < ε' / 4)),
      (tendsto_laplaceCutoffLo_atTop hν0).eventually (Iio_mem_nhds zero_lt_one),
      (tendsto_laplaceCutoffHi_atTop hν0).eventually (eventually_gt_atTop (1 : ℝ)),
      h.exists_scaledMQPLaplace_interior_bound hP hcrit hδ (by positivity : 0 < ε' / 4)] with
      t ht_exp hlow hlog_small hlo1 hhi1 hint
    have ht1 : 1 < t := lt_trans (by norm_num) ht_exp; have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog0 : 0 < Real.log t := by linarith [(Real.le_log_iff_exp_le ht0).mpr ht_exp.le]
    have hlt_pos : 0 < Real.log t / t := div_pos hlog0 ht0
    have hlo_lt_hi : laplaceCutoffLo ν t < laplaceCutoffHi ν t := hlo1.trans hhi1
    have hdiff_bdd : BddAbove (laplaceAbsDiff P ν t '' Ioi (0 : ℝ)) := ⟨2, by
      rintro _ ⟨θ, hθ : 0 < θ, rfl⟩; rw [laplaceAbsDiff_apply, abs_le]
      constructor <;> linarith [scaledMQPLaplace_nonneg hP hcrit ht0.le hθ.le,
        scaledMQPLaplace_le_one hP hcrit ht0.le hθ.le,
        limitLaplace_pos (ν := ν) hθ.le, limitLaplace_le_one hν0 hθ.le]⟩
    have hsSup_ge : M - ε' ≤ sSup (laplaceAbsDiff P ν t '' Ioi (0 : ℝ)) / (Real.log t / t) :=
      ((hlow.trans (le_abs_self _)).trans_eq (by
        rw [abs_div, abs_of_pos hlt_pos, ← laplaceAbsDiff_apply])).trans
        (div_le_div_of_nonneg_right (le_csSup hdiff_bdd (mem_image_of_mem _ hθ₀_pos)) hlt_pos.le)
    have hint_diff : ∀ θ ∈ Icc (laplaceCutoffLo ν t) (laplaceCutoffHi ν t),
        laplaceAbsDiff P ν t θ / (Real.log t / t) ≤ M + ε' / 4 := fun θ hθ_mem ↦ by
      have hθ0 : 0 < θ := (Real.rpow_pos_of_pos hlt_pos _).trans_le hθ_mem.1
      have hpref_nn : 0 ≤ laplaceErrorPrefactor ν θ := by
        rw [laplaceErrorPrefactor_apply]; positivity
      have htri := abs_sub_abs_le_abs_sub
        ((scaledMQPLaplace P t θ - limitLaplace ν θ) / (Real.log t / t))
        (laplaceErrorPrefactor ν θ * (1 - Real.log (1 + θ ^ ν) / Real.log t))
      rw [abs_mul, abs_of_nonneg hpref_nn] at htri
      have hlog_le : Real.log (1 + θ ^ ν) ≤ 2 * Real.log t := by
        have ht2 : (2 : ℝ) < t := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        have hθν_le := (Real.rpow_le_rpow hθ0.le hθ_mem.2 hν0.le).trans
          (laplaceCutoffHi_rpow_le_self hν0 hν1 ht_exp)
        simpa [Real.log_pow] using Real.log_le_log (by positivity)
          (by nlinarith : 1 + θ ^ ν ≤ t ^ (2 : ℕ))
      have hfac_abs : |1 - Real.log (1 + θ ^ ν) / Real.log t| ≤ 1 := abs_le.mpr
        ⟨by linarith [(div_le_iff₀ hlog0).mpr hlog_le], sub_le_self 1
          (div_nonneg (Real.log_nonneg (by linarith [Real.rpow_nonneg hθ0.le ν])) hlog0.le)⟩
      have hprod_le_M := (mul_le_mul_of_nonneg_left hfac_abs hpref_nn).trans
        ((mul_one _).trans_le (hpref_le θ hθ0))
      rw [laplaceAbsDiff_apply, ← abs_of_pos hlt_pos, ← abs_div]; linarith [hint θ hθ_mem]
    have hsSup_le : sSup (laplaceAbsDiff P ν t '' Ioi (0 : ℝ)) / (Real.log t / t) ≤ M + ε' := by
      rw [div_le_iff₀ hlt_pos]; refine csSup_le ⟨laplaceAbsDiff P ν t 1, 1, zero_lt_one, rfl⟩ ?_
      rintro _ ⟨θ, hθ : 0 < θ, rfl⟩; rw [← div_le_iff₀ hlt_pos]
      let θ_lo : ℝ := laplaceCutoffLo ν t; let θ_hi : ℝ := laplaceCutoffHi ν t
      have hlo0 : 0 < θ_lo := Real.rpow_pos_of_pos hlt_pos _
      have hhi0 : 0 < θ_hi := hlo0.trans hlo_lt_hi
      have hanti_S := antitoneOn_scaledMQPLaplace hP hcrit ht0.le
      have hanti_L := antitoneOn_limitLaplace hν0
      rcases lt_or_ge θ θ_lo with hlt_lo | hge_lo
      · have habs_le : laplaceAbsDiff P ν t θ ≤
            (1 - limitLaplace ν θ_lo) + laplaceAbsDiff P ν t θ_lo := by
          rw [laplaceAbsDiff_apply, laplaceAbsDiff_apply, abs_le]; constructor <;>
            linarith [hanti_S (mem_Ici.mpr hθ.le) (mem_Ici.mpr hlo0.le) hlt_lo.le,
              hanti_L (mem_Ici.mpr hθ.le) (mem_Ici.mpr hlo0.le) hlt_lo.le,
              scaledMQPLaplace_le_one hP hcrit ht0.le hθ.le, limitLaplace_le_one hν0 hθ.le,
              neg_abs_le (scaledMQPLaplace P t θ_lo - limitLaplace ν θ_lo),
              le_abs_self (scaledMQPLaplace P t θ_lo - limitLaplace ν θ_lo)]
        have hdiv1 : (1 - limitLaplace ν θ_lo) / (Real.log t / t) ≤ ε' / 4 :=
          ((div_le_div_of_nonneg_right (one_sub_limitLaplace_le hν0 hlo0.le) hlt_pos.le).trans_eq
            (by dsimp only [θ_lo, laplaceCutoffLo]
                rw [← Real.rpow_mul hlt_pos.le, div_mul_cancel₀ _ hν0.ne', Real.rpow_two]
                field_simp [hlt_pos.ne'])).trans hlog_small
        linarith [(div_le_div_of_nonneg_right habs_le hlt_pos.le).trans_eq (add_div _ _ _),
          hint_diff θ_lo ⟨le_rfl, hlo_lt_hi.le⟩]
      · rcases le_or_gt θ θ_hi with hle_hi | hgt_hi
        · exact (hint_diff θ ⟨hge_lo, hle_hi⟩).trans (by linarith)
        · have habs_le : laplaceAbsDiff P ν t θ ≤
              limitLaplace ν θ_hi + laplaceAbsDiff P ν t θ_hi := by
            rw [laplaceAbsDiff_apply, laplaceAbsDiff_apply, abs_le]; constructor <;>
              linarith [hanti_S (mem_Ici.mpr hhi0.le) (mem_Ici.mpr hθ.le) hgt_hi.le,
                hanti_L (mem_Ici.mpr hhi0.le) (mem_Ici.mpr hθ.le) hgt_hi.le,
                scaledMQPLaplace_nonneg hP hcrit ht0.le hθ.le,
                (limitLaplace_pos (ν := ν) hθ.le).le,
                neg_abs_le (scaledMQPLaplace P t θ_hi - limitLaplace ν θ_hi),
                le_abs_self (scaledMQPLaplace P t θ_hi - limitLaplace ν θ_hi)]
          have hdiv1 : limitLaplace ν θ_hi / (Real.log t / t) ≤ ε' / 4 :=
            ((div_le_div_of_nonneg_right (limitLaplace_le_rpow_neg hν0 hhi0) hlt_pos.le).trans_eq
              (by dsimp only [θ_hi, laplaceCutoffHi]
                  rw [← Real.rpow_mul (by positivity), show (2 / (1 + ν)) * -(1 + ν) =
                      (-2 : ℝ) by field_simp [(by positivity : 1 + ν ≠ 0)],
                    Real.rpow_neg (by positivity), Real.rpow_two, ← inv_pow, inv_div]
                  field_simp [hlt_pos.ne'])).trans
              ((le_mul_of_one_le_left hlt_pos.le
                (by linarith [one_div_pos.mpr hν0] : 1 ≤ 1 + 1 / ν)).trans hlog_small)
          linarith [(div_le_div_of_nonneg_right habs_le hlt_pos.le).trans_eq (add_div _ _ _),
            hint_diff θ_hi ⟨hlo_lt_hi.le, le_rfl⟩]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [show ε' = ε / 2 from rfl]
  · change M < (1 + ν) / ν ^ 3; rw [← hM_eq]
    exact (erratum_theorem4_prefactor_strict_ineq hν0 hν1).2

end TheoremFour
end Papers.arxiv_2108_12180
end
end
