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

public import Papers.arxiv_2102_05597.Setup

import PaperLib.Probability.MarkovChain.RelaxationTime

/-!
# Entropic Concentration Implies Cutoff

Two-sided quantitative relations between relative entropy, relative varentropy, total-variation
distance, and continuous-time mixing times for general (not necessarily reversible, without
support-symmetry assumptions) irreducible finite-state Markov chains, together with the entropic
concentration criterion for cutoff and the sharpened entropic characterization of the cutoff time.

## Main declarations

* `Papers.arxiv_2102_05597`: `relEntropyVec_eq_zero_iff`,
  `relEntropyVec_le_one_add_sqrt_relVarentropy_div`,
  `tvDistVec_ge_of_relEntropy_ge_mul_one_add_sqrt_relVarentropy`,
  `tvDistVec_vecMul_heatKernel_le_of_relEntropy`,
  `ctmcMixingTime_le_add_relaxTime_div_mul_one_add_maxRelEntropy`,
  `ctmcMixingTime_sub_le_of_maxRelVarentropy`,
  `tendsto_ctmcMixingTime_div_relaxTime_mul_one_add_sqrt_atTop_iff`,
  `hasRatioCutoff_of_entropic_concentration`, `hasContCutoff_of_entropic_concentration`,
  `limsup_div_ctmcMixingTime_le_one_of_maxRelEntropy_ge`,
  `tendsto_div_ctmcMixingTime_one_of_maxRelEntropy_asymp`.

## Source correspondence

Compiled source: `draft.tex` (`arXiv:2102.05597v2`),
Sections 2.1–2.2:
* `\label{lm:upper}`: `tvDistVec_vecMul_heatKernel_le_of_relEntropy`,
  `ctmcMixingTime_le_add_relaxTime_div_mul_one_add_maxRelEntropy`.
* `\label{lm:lower}`: `relEntropyVec_le_one_add_sqrt_relVarentropy_div`,
  `tvDistVec_ge_of_relEntropy_ge_mul_one_add_sqrt_relVarentropy`.
* `\label{th:cutoff}` & `\label{def:entropic}`:
  `ctmcMixingTime_sub_le_of_maxRelVarentropy`,
  `tendsto_ctmcMixingTime_div_relaxTime_mul_one_add_sqrt_atTop_iff`,
  `hasRatioCutoff_of_entropic_concentration`,
  `hasContCutoff_of_entropic_concentration`,
  `limsup_div_ctmcMixingTime_le_one_of_maxRelEntropy_ge`,
  `tendsto_div_ctmcMixingTime_one_of_maxRelEntropy_asymp`.

## Formalization Notes

In the concluding sentence of `\label{th:cutoff}` (`draft.tex`,
`arXiv:2102.05597v2`), the asymptotic equivalence $t \sim t_{\mathrm{mix}}(\varepsilon)$ for a
solution of $\mathrm{d}_{\mathrm{KL}}^\star(t) \asymp 1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t)}$
holds unconditionally as an upper bound (`limsup_div_ctmcMixingTime_le_one_of_maxRelEntropy_ge`),
while the matching lower bound also requires varentropy concentration at the candidate time $t$
itself, i.e. $t_{\mathrm{rel}}(1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t)}) \ll
t_{\mathrm{mix}}(1/4)$ (`tendsto_div_ctmcMixingTime_one_of_maxRelEntropy_asymp`).
-/

@[expose] public section

namespace Papers.arxiv_2102_05597

open Matrix
open scoped BigOperators Matrix Topology ProbabilityTheory
open Filter Finset ProbabilityTheory


/-! ### 1. Gibbs equality and entropic lower bounds -/


section EntropicLowerBounds
variable {X : Type*} [Fintype X]

private lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp [hb.le]
  · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hpos)) hpos.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at hmul
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' hpos.ne', Real.log_div hpos.ne' hb.ne']; ring
    rw [hinv] at hmul; linarith

/-- Gibbs' equality criterion: for probability distributions $\mu, \pi$ with $\pi > 0$ everywhere,
$\mathrm{d}_{\mathrm{KL}}(\mu \| \pi) = 0$ if and only if $\mu = \pi$. -/
theorem relEntropyVec_eq_zero_iff {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x : X, 0 < π x) : relEntropyVec μ π = 0 ↔ μ = π := by
  constructor
  · intro h0
    let g : X → ℝ := fun x ↦ μ x * Real.log (μ x / π x) - (μ x - π x)
    have hg_nn : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ g x := fun x _ ↦
      sub_nonneg.mpr (sub_le_mul_log_div (hμ.nonneg x) (hπ_pos x))
    have hg_sum : ∑ x ∈ (Finset.univ : Finset X), g x = 0 := by
      simp only [g, Finset.sum_sub_distrib, ← relEntropyVec_def, h0, hμ.sum_eq_one, hπ.sum_eq_one,
        sub_self]
    have hg_zero := (Finset.sum_eq_zero_iff_of_nonneg hg_nn).mp hg_sum
    ext x
    have hgx : μ x * Real.log (μ x / π x) = μ x - π x :=
      sub_eq_zero.mp (hg_zero x (Finset.mem_univ x))
    rcases (hμ.nonneg x).eq_or_lt with hμ0 | hμpos
    · rw [← hμ0] at hgx; simp only [zero_mul, zero_sub] at hgx; linarith [hπ_pos x]
    · by_contra hne
      have hdiv_ne : π x / μ x ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hμpos.ne').mp h1).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos (hπ_pos x) hμpos) hdiv_ne
      have hmul := mul_lt_mul_of_pos_left hlt hμpos
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hμpos.ne'] at hmul
      have hinv : Real.log (π x / μ x) = -Real.log (μ x / π x) := by
        rw [Real.log_div (hπ_pos x).ne' hμpos.ne', Real.log_div hμpos.ne' (hπ_pos x).ne']; ring
      rw [hinv] at hmul; linarith
  · rintro rfl
    rw [relEntropyVec_def]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [div_self (hπ_pos x).ne', Real.log_one, mul_zero]

/-- **Entropic lower-bound** (`lm:lower`): if $d_{\mathrm{TV}}(\mu, \pi) \le 1 - \varepsilon$ with
$\varepsilon \in (0, 1)$ and $\pi > 0$ everywhere, then
$\mathrm{d}_{\mathrm{KL}}(\mu \| \pi) \le (1 + \sqrt{\mathscr{V}_{\mathrm{KL}}(\mu \| \pi)}) /
\varepsilon$. -/
theorem relEntropyVec_le_one_add_sqrt_relVarentropy_div {μ π : X → ℝ} (hμ : IsProbDist μ)
    (hπ : IsProbDist π) (hπ_pos : ∀ x : X, 0 < π x) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (htv : tvDistVec μ π ≤ 1 - ε) :
    relEntropyVec μ π ≤ (1 + Real.sqrt (relVarentropyVec μ π)) / ε := by
  classical
  set d : ℝ := relEntropyVec μ π
  set v : ℝ := relVarentropyVec μ π
  set θ : ℝ := d - Real.sqrt v / ε
  suffices hθ : θ ≤ 1 / ε by
    have : d = θ + Real.sqrt v / ε := by dsimp only [θ]; ring
    rw [this, add_div]; linarith
  rcases le_or_gt θ 0 with hθ_le | hθ_pos
  · exact hθ_le.trans (div_nonneg zero_le_one hε0.le)
  · let A : Finset X := Finset.univ.filter fun x ↦ π x * Real.exp θ ≤ μ x
    have hAc : ∑ x ∈ Aᶜ, μ x ≤ ε ^ 2 := by
      rcases (relVarentropyVec_nonneg hμ π).eq_or_lt with hv0 | hv_pos
      · have hv_eq : v = 0 := hv0.symm
        have hzero : ∀ x ∈ (Finset.univ : Finset X),
            μ x * (Real.log (μ x / π x) - d) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
            mul_nonneg (hμ.nonneg x) (sq_nonneg _)).mp (by rw [← relVarentropyVec_def]; exact hv_eq)
        have hAc0 : ∑ x ∈ Aᶜ, μ x = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rcases (hμ.nonneg x).eq_or_lt with h0 | hμpos
          · exact h0.symm
          · exfalso
            have hx_lt : μ x < π x * Real.exp θ := by
              simpa [A] using Finset.mem_compl.mp hx
            have hterm := hzero x (Finset.mem_univ x)
            have hlog_eq : Real.log (μ x / π x) = d :=
              sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hμpos.ne'))
            have hθ_eq : θ = d := by simp [θ, hv_eq]
            have hdiv : μ x / π x = Real.exp θ := by
              rw [← Real.exp_log (div_pos hμpos (hπ_pos x)), hlog_eq, hθ_eq]
            have hμ_eq : μ x = π x * Real.exp θ := by
              rw [← hdiv, mul_div_cancel₀ _ (hπ_pos x).ne']
            linarith
        rw [hAc0]; positivity
      · have hpt : ∀ x ∈ Aᶜ,
            (Real.sqrt v / ε) ^ 2 * μ x ≤ μ x * (Real.log (μ x / π x) - d) ^ 2 := fun x hx ↦ by
          rcases (hμ.nonneg x).eq_or_lt with h0 | hμpos
          · simp [← h0]
          · have hx_lt : μ x < π x * Real.exp θ := by
              simpa [A] using Finset.mem_compl.mp hx
            have hdiv_lt : μ x / π x < Real.exp θ := (div_lt_iff₀' (hπ_pos x)).mpr hx_lt
            have hlog_lt : Real.log (μ x / π x) < θ := by
              simpa [Real.log_exp] using Real.log_lt_log (div_pos hμpos (hπ_pos x)) hdiv_lt
            have hgap : Real.sqrt v / ε < d - Real.log (μ x / π x) := by
              dsimp only [θ] at hlog_lt; linarith
            have hsq : (Real.sqrt v / ε) ^ 2 ≤ (Real.log (μ x / π x) - d) ^ 2 := by
              rw [show (Real.log (μ x / π x) - d) ^ 2 = (d - Real.log (μ x / π x)) ^ 2 by ring]
              exact pow_le_pow_left₀ (by positivity) hgap.le 2
            nlinarith
        have hcheb : (v / ε ^ 2) * ∑ x ∈ Aᶜ, μ x ≤ v := by
          have hsq : (Real.sqrt v / ε) ^ 2 = v / ε ^ 2 := by
            rw [div_pow, Real.sq_sqrt hv_pos.le]
          calc (v / ε ^ 2) * ∑ x ∈ Aᶜ, μ x
              = ∑ x ∈ Aᶜ, (Real.sqrt v / ε) ^ 2 * μ x := by rw [← hsq, Finset.mul_sum]
            _ ≤ ∑ x ∈ Aᶜ, μ x * (Real.log (μ x / π x) - d) ^ 2 := Finset.sum_le_sum hpt
            _ ≤ ∑ x : X, μ x * (Real.log (μ x / π x) - d) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
                  mul_nonneg (hμ.nonneg x) (sq_nonneg _)
            _ = v := by rw [← relVarentropyVec_def]
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
        have hmul : v * ∑ x ∈ Aᶜ, μ x ≤ v * ε ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hcheb hε2.le
          have h2 : v / ε ^ 2 * (∑ x ∈ Aᶜ, μ x) * ε ^ 2 = v * ∑ x ∈ Aᶜ, μ x := by
            field_simp [hε2.ne']
          linarith
        exact le_of_mul_le_mul_left hmul hv_pos
    have hμA : 1 - ε ^ 2 ≤ ∑ x ∈ A, μ x := by
      have htot := (Finset.sum_add_sum_compl A μ).trans hμ.sum_eq_one; linarith
    have hπA : ∑ x ∈ A, π x ≤ Real.exp (-θ) * ∑ x ∈ A, μ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hmem : π x * Real.exp θ ≤ μ x := (Finset.mem_filter.mp hx).2
      have h1 := mul_le_mul_of_nonneg_left hmem (Real.exp_pos (-θ)).le
      have h2 : Real.exp (-θ) * (π x * Real.exp θ) = π x := by
        rw [← mul_assoc, mul_comm (Real.exp (-θ)) (π x), mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have h1exp : 0 < 1 - Real.exp (-θ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ_pos))
    have hdiff_le : (1 - ε ^ 2) * (1 - Real.exp (-θ)) ≤ 1 - ε := calc
      (1 - ε ^ 2) * (1 - Real.exp (-θ))
          ≤ (∑ x ∈ A, μ x) * (1 - Real.exp (-θ)) :=
            mul_le_mul_of_nonneg_right hμA h1exp.le
      _ ≤ ∑ x ∈ A, (μ x - π x) := by rw [Finset.sum_sub_distrib]; linarith
      _ ≤ |∑ x ∈ A, (μ x - π x)| := le_abs_self _
      _ ≤ tvDistVec μ π := abs_sum_sub_le_tvDistVec (hμ.sum_eq_one.trans hπ.sum_eq_one.symm) A
      _ ≤ 1 - ε := htv
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hstep : (1 + ε) * (1 - Real.exp (-θ)) ≤ 1 := by
      have hfac : (1 - ε) * ((1 + ε) * (1 - Real.exp (-θ))) ≤ (1 - ε) * 1 := by
        linarith [show (1 - ε ^ 2) * (1 - Real.exp (-θ)) =
          (1 - ε) * ((1 + ε) * (1 - Real.exp (-θ))) by ring]
      exact le_of_mul_le_mul_left hfac h1ε_pos
    have hexp_le : Real.exp θ ≤ 1 + 1 / ε := by
      have hneg : ε ≤ (1 + ε) * Real.exp (-θ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos θ).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      have hdiv := (le_div_iff₀' hε0).mpr hmul
      rwa [show (1 + ε) / ε = 1 + 1 / ε by field_simp [hε0.ne']; ring] at hdiv
    linarith [Real.add_one_le_exp θ]

/-- One-sided Cantelli lower bound on total-variation distance: if $\pi > 0$ everywhere and
$c\,(1 + \sqrt{\mathscr{V}_{\mathrm{KL}}(\mu \| \pi)}) \le \mathrm{d}_{\mathrm{KL}}(\mu \| \pi)$
for some $c > 0$, then
$\frac{c^2}{4 + c^2}(1 - e^{-c/2}) \le d_{\mathrm{TV}}(\mu, \pi)$. -/
theorem tvDistVec_ge_of_relEntropy_ge_mul_one_add_sqrt_relVarentropy {μ π : X → ℝ}
    (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ x : X, 0 < π x) {c : ℝ} (hc : 0 < c)
    (h : c * (1 + Real.sqrt (relVarentropyVec μ π)) ≤ relEntropyVec μ π) :
    (c ^ 2 / (4 + c ^ 2)) * (1 - Real.exp (-c / 2)) ≤ tvDistVec μ π := by
  classical
  set d : ℝ := relEntropyVec μ π
  set v : ℝ := relVarentropyVec μ π
  have hv_nn : 0 ≤ v := relVarentropyVec_nonneg hμ π
  have hc_le_d : c ≤ d := by nlinarith [Real.sqrt_nonneg v]
  have hd_pos : 0 < d := hc.trans_le hc_le_d
  have hcv_le_d : c * Real.sqrt v ≤ d := by nlinarith [Real.sqrt_nonneg v]
  have hc2v_le_d2 : c ^ 2 * v ≤ d ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (Real.sqrt_nonneg v)) hcv_le_d 2
    rwa [mul_pow, Real.sq_sqrt hv_nn] at hsq
  let B : Finset X := Finset.univ.filter fun x ↦ π x * Real.exp (d / 2) ≤ μ x
  let u : ℝ := 2 * v / d
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg zero_le_two hv_nn) hd_pos.le
  have hshift : ∑ x : X, μ x * (d - Real.log (μ x / π x) + u) ^ 2 = v + u ^ 2 := by
    calc ∑ x : X, μ x * (d - Real.log (μ x / π x) + u) ^ 2
        = ∑ x : X, (μ x * (Real.log (μ x / π x) - d) ^ 2 +
            2 * u * (d * μ x - μ x * Real.log (μ x / π x)) + u ^ 2 * μ x) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ x : X, μ x * (Real.log (μ x / π x) - d) ^ 2) +
            2 * u * (d * ∑ x : X, μ x - ∑ x : X, μ x * Real.log (μ x / π x)) +
            u ^ 2 * ∑ x : X, μ x := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = v + 2 * u * (d * 1 - d) + u ^ 2 * 1 := by
          rw [← relVarentropyVec_def, ← relEntropyVec_def, hμ.sum_eq_one]
      _ = v + u ^ 2 := by ring
  have hBc_le : (d / 2 + u) ^ 2 * ∑ x ∈ Bᶜ, μ x ≤ v + u ^ 2 := by
    rw [Finset.mul_sum, ← hshift]
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
        mul_nonneg (hμ.nonneg x) (sq_nonneg _))
    rcases (hμ.nonneg x).eq_or_lt with h0 | hμpos
    · rw [← h0, mul_zero, zero_mul]
    · have hx_lt : μ x < π x * Real.exp (d / 2) := by
        simpa [B] using Finset.mem_compl.mp hx
      have hlog_lt : Real.log (μ x / π x) < d / 2 := by
        simpa [Real.log_exp] using
          Real.log_lt_log (div_pos hμpos (hπ_pos x)) ((div_lt_iff₀' (hπ_pos x)).mpr hx_lt)
      have hsq : (d / 2 + u) ^ 2 ≤ (d - Real.log (μ x / π x) + u) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
  have hdenom_pos : 0 < v + (d / 2) ^ 2 := by positivity
  have hdu_pos : 0 < d / 2 + u := by linarith
  have hBc_cantelli : ∑ x ∈ Bᶜ, μ x ≤ v / (v + (d / 2) ^ 2) := by
    have hdiv : ∑ x ∈ Bᶜ, μ x ≤ (v + u ^ 2) / (d / 2 + u) ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hdu_pos)).mpr hBc_le
    have hid : (v + u ^ 2) / (d / 2 + u) ^ 2 = v / (v + (d / 2) ^ 2) := by
      dsimp only [u]
      have h4 : 0 < d ^ 2 + 4 * v := by positivity
      field_simp [hd_pos.ne', hdenom_pos.ne', h4.ne']; ring
    rwa [hid] at hdiv
  have hμB : c ^ 2 / (4 + c ^ 2) ≤ ∑ x ∈ B, μ x := by
    have htot := (Finset.sum_add_sum_compl B μ).trans hμ.sum_eq_one
    have hsub : (d / 2) ^ 2 / (v + (d / 2) ^ 2) ≤ ∑ x ∈ B, μ x := by
      have hid : 1 - v / (v + (d / 2) ^ 2) = (d / 2) ^ 2 / (v + (d / 2) ^ 2) := by
        field_simp [hdenom_pos.ne']; ring
      linarith
    have hcomp : c ^ 2 / (4 + c ^ 2) ≤ (d / 2) ^ 2 / (v + (d / 2) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hdenom_pos]; linarith
    exact hcomp.trans hsub
  have hπB : ∑ x ∈ B, π x ≤ Real.exp (-c / 2) * ∑ x ∈ B, μ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hmem : π x * Real.exp (d / 2) ≤ μ x := (Finset.mem_filter.mp hx).2
    have h1 := mul_le_mul_of_nonneg_left hmem (Real.exp_pos (-(d / 2))).le
    have h2 : Real.exp (-(d / 2)) * (π x * Real.exp (d / 2)) = π x := by
      rw [← mul_assoc, mul_comm (Real.exp (-(d / 2))) (π x), mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, mul_one]
    have hexp_le : Real.exp (-(d / 2)) ≤ Real.exp (-c / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(d / 2)) * μ x ≤ Real.exp (-c / 2) * μ x :=
      mul_le_mul_of_nonneg_right hexp_le (hμ.nonneg x)
    linarith
  have h1exp : 0 < 1 - Real.exp (-c / 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  calc (c ^ 2 / (4 + c ^ 2)) * (1 - Real.exp (-c / 2))
      ≤ (∑ x ∈ B, μ x) * (1 - Real.exp (-c / 2)) :=
        mul_le_mul_of_nonneg_right hμB h1exp.le
    _ ≤ ∑ x ∈ B, (μ x - π x) := by rw [Finset.sum_sub_distrib]; linarith
    _ ≤ |∑ x ∈ B, (μ x - π x)| := le_abs_self _
    _ ≤ tvDistVec μ π := abs_sum_sub_le_tvDistVec (hμ.sum_eq_one.trans hπ.sum_eq_one.symm) B

end EntropicLowerBounds


/-! ### 2. Entropic upper bound (Lemma `lm:upper`) -/


section EntropicUpperBound
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_compl_entropic_trunc_le {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x : X, 0 < π x) {ε : ℝ} (hε0 : 0 < ε) :
    let d : ℝ := relEntropyVec μ π
    let A : Finset X := Finset.univ.filter fun x ↦ μ x < π x * Real.exp (1 + 2 * d / ε)
    ∑ x ∈ Aᶜ, μ x ≤ ε / 2 := by
  intro d A
  rcases (relEntropyVec_nonneg hμ hπ hπ_pos).eq_or_lt with hd0 | hd_pos
  · have hμ_eq : μ = π := (relEntropyVec_eq_zero_iff hμ hπ hπ_pos).mp hd0.symm
    have hAc0 : ∑ x ∈ Aᶜ, μ x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      exfalso
      have hge : π x * Real.exp (1 + 2 * d / ε) ≤ μ x := by simpa [A] using Finset.mem_compl.mp hx
      have h1lt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      have hlt : π x < π x * Real.exp (1 + 2 * d / ε) := by
        rw [show 1 + 2 * d / ε = 1 by dsimp only [d]; rw [← hd0]; ring]
        nlinarith [hπ_pos x]
      rw [hμ_eq] at hge; linarith
    rw [hAc0]; positivity
  · have hlower : (1 + 2 * d / ε) * ∑ x ∈ Aᶜ, μ x ≤ ∑ x ∈ Aᶜ, μ x * Real.log (μ x / π x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hge : π x * Real.exp (1 + 2 * d / ε) ≤ μ x := by simpa [A] using Finset.mem_compl.mp hx
      have hμpos : 0 < μ x := (mul_pos (hπ_pos x) (Real.exp_pos _)).trans_le hge
      have hlog : 1 + 2 * d / ε ≤ Real.log (μ x / π x) := by
        simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos _) ((le_div_iff₀' (hπ_pos x)).mpr hge)
      nlinarith
    have hA_gibbs : ∑ x ∈ A, (μ x - π x) ≤ ∑ x ∈ A, μ x * Real.log (μ x / π x) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rcases (hμ.nonneg x).eq_or_lt with h0 | hμpos
      · rw [← h0]; simp [(hπ_pos x).le]
      · have hmul := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hπ_pos x) hμpos)) hμpos.le
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hμpos.ne',
          Real.log_div (hπ_pos x).ne' hμpos.ne', ← neg_sub,
          ← Real.log_div hμpos.ne' (hπ_pos x).ne'] at hmul
        linarith
    have hsplit_d : ∑ x ∈ A, μ x * Real.log (μ x / π x) +
        ∑ x ∈ Aᶜ, μ x * Real.log (μ x / π x) = d := by
      rw [Finset.sum_add_sum_compl, ← relEntropyVec_def]
    have hπA_le : ∑ x ∈ A, π x ≤ 1 := by
      rw [← hπ.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ ↦ hπ.nonneg x
    have hμ_split : ∑ x ∈ A, μ x + ∑ x ∈ Aᶜ, μ x = 1 :=
      (Finset.sum_add_sum_compl A μ).trans hμ.sum_eq_one
    have hkey : (2 * d / ε) * ∑ x ∈ Aᶜ, μ x ≤ d := by
      rw [Finset.sum_sub_distrib] at hA_gibbs; linarith
    have hmul : (2 * d) * ∑ x ∈ Aᶜ, μ x ≤ d * ε := by
      have h1 := mul_le_mul_of_nonneg_right hkey hε0.le
      have h2 : 2 * d / ε * (∑ x ∈ Aᶜ, μ x) * ε = 2 * d * ∑ x ∈ Aᶜ, μ x := by
        field_simp [hε0.ne']
      linarith
    nlinarith

/-- Distribution-level entropic upper bound (`lm:upper`): for any irreducible row-stochastic
matrix $P$, stationary law $\pi$, initial distribution $\mu$, and $\varepsilon \in (0, 1)$,
setting $s = (t_{\mathrm{rel}} / \varepsilon)(1 + \mathrm{d}_{\mathrm{KL}}(\mu \| \pi))$ yields
$d_{\mathrm{TV}}(\mu P_s, \pi) \le \varepsilon$. -/
theorem tvDistVec_vecMul_heatKernel_le_of_relEntropy {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) {μ : X → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    tvDistVec (μ ᵥ* (heatKernel P) (((relaxTime P) π / ε) * (1 + relEntropyVec μ π))) π ≤ ε := by
  have : Nonempty X := hπ.nonempty
  have hπ_pos : ∀ x : X, 0 < π x := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  set d : ℝ := relEntropyVec μ π
  have hd_nn : 0 ≤ d := relEntropyVec_nonneg hμ hπ hπ_pos
  have htrel_pos : 0 < (relaxTime P) π := relaxTime_pos_of_isIrreducible hP hIrr hπ hstat
  set s : ℝ := ((relaxTime P) π / ε) * (1 + d)
  have hs_nn : 0 ≤ s := by positivity
  let A : Finset X := Finset.univ.filter fun x ↦ μ x < π x * Real.exp (1 + 2 * d / ε)
  have hAc : ∑ x ∈ Aᶜ, μ x ≤ ε / 2 := sum_compl_entropic_trunc_le hμ hπ hπ_pos hε0
  set pA : ℝ := ∑ x ∈ A, μ x
  have hpA_compl : pA + ∑ x ∈ Aᶜ, μ x = 1 := (Finset.sum_add_sum_compl A μ).trans hμ.sum_eq_one
  have hpA_gt_half : 1 / 2 < pA := by linarith
  have hpA_pos : 0 < pA := by linarith
  have hpA_le_one : pA ≤ 1 := by
    linarith [Finset.sum_nonneg (s := Aᶜ) fun x _ ↦ hμ.nonneg x]
  have hexp_neg_one_le : Real.exp (-1) ≤ pA := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    linarith
  let μHat : X → ℝ := fun x ↦ if x ∈ A then μ x / pA else 0
  have hμHat : IsProbDist μHat := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp only [μHat]; split_ifs
      · exact div_nonneg (hμ.nonneg x) hpA_pos.le
      · exact le_rfl
    · rw [← Finset.sum_add_sum_compl A μHat]
      have h1 : ∑ x ∈ A, μHat x = 1 := by
        calc ∑ x ∈ A, μHat x = ∑ x ∈ A, μ x / pA :=
              Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
          _ = pA / pA := (Finset.sum_div A μ pA).symm
          _ = 1 := div_self hpA_pos.ne'
      have h2 : ∑ x ∈ Aᶜ, μHat x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ ite_eq_right (Finset.mem_compl.mp hx)
      rw [h1, h2, add_zero]
  have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun x ↦ μHat x / π x) ≤
      Real.exp (2 + 2 * d / ε) := by
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    dsimp only [μHat]; split_ifs with hx
    · have hμx : μ x ≤ π x * Real.exp (1 + 2 * d / ε) := (Finset.mem_filter.mp hx).2.le
      have hdiv : μ x / π x ≤ Real.exp (1 + 2 * d / ε) := (div_le_iff₀' (hπ_pos x)).mpr hμx
      have hpA_inv : pA⁻¹ ≤ Real.exp 1 := by
        have h := inv_anti₀ (Real.exp_pos (-1)) hexp_neg_one_le
        rwa [Real.exp_neg, inv_inv] at h
      calc μ x / pA / π x = (μ x / π x) * pA⁻¹ := by ring
        _ ≤ Real.exp (1 + 2 * d / ε) * Real.exp 1 :=
            mul_le_mul hdiv hpA_inv (inv_nonneg.mpr hpA_pos.le) (Real.exp_pos _).le
        _ = Real.exp (2 + 2 * d / ε) := by rw [← Real.exp_add]; congr 1; ring
    · rw [zero_div]; exact (Real.exp_pos _).le
  have htv_hat : tvDistVec (μHat ᵥ* (heatKernel P) s) π ≤ ε / 2 := by
    have hcontr := tvDistVec_vecMul_heatKernel_le_of_relaxTime hP hIrr hπ hstat hμHat hs_nn
    have hsqrt : Real.sqrt (Real.exp (2 + 2 * d / ε)) = Real.exp (1 + d / ε) := by
      rw [show (2 + 2 * d / ε : ℝ) = (1 + d / ε) + (1 + d / ε) by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]
    have hexp_prod : Real.exp (-s / (relaxTime P) π) * Real.exp (1 + d / ε) =
        Real.exp (1 - 1 / ε) := by
      rw [← Real.exp_add]; congr 1; dsimp only [s]; field_simp [htrel_pos.ne', hε0.ne']; ring
    have hexp_le_ε : Real.exp (1 - 1 / ε) ≤ ε := by
      have h1 : 1 / ε ≤ Real.exp (1 / ε - 1) := by linarith [Real.add_one_le_exp (1 / ε - 1)]
      have hinv := inv_anti₀ (div_pos zero_lt_one hε0) h1
      rw [← Real.exp_neg, neg_sub, inv_div, div_one] at hinv
      exact hinv
    calc tvDistVec (μHat ᵥ* (heatKernel P) s) π
        ≤ (Real.exp (-s / (relaxTime P) π) / 2) * Real.sqrt (Real.exp (2 + 2 * d / ε)) :=
          hcontr.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsup_le) (by positivity))
      _ = (Real.exp (-s / (relaxTime P) π) * Real.exp (1 + d / ε)) / 2 := by rw [hsqrt]; ring
      _ = Real.exp (1 - 1 / ε) / 2 := by rw [hexp_prod]
      _ ≤ ε / 2 := by linarith
  have htv_trunc : tvDistVec μ μHat ≤ ε / 2 := by
    rw [tvDistVec_apply, ← Finset.sum_add_sum_compl A fun x ↦ |μ x - μHat x|]
    have hA_sum : ∑ x ∈ A, |μ x - μHat x| = ∑ x ∈ Aᶜ, μ x := by
      have hpt : ∀ x ∈ A, |μ x - μHat x| = μ x / pA - μ x := fun x hx ↦ by
        rw [show μHat x = μ x / pA from ite_eq_left hx, abs_sub_comm, abs_of_nonneg]
        have h1 : μ x ≤ μ x / pA := (le_div_iff₀ hpA_pos).mpr (by nlinarith [hμ.nonneg x])
        linarith
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_div,
        div_self hpA_pos.ne']
      linarith
    have hAc_sum : ∑ x ∈ Aᶜ, |μ x - μHat x| = ∑ x ∈ Aᶜ, μ x :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [show μHat x = 0 from ite_eq_right (Finset.mem_compl.mp hx), sub_zero,
          abs_of_nonneg (hμ.nonneg x)]
    rw [hA_sum, hAc_sum]; linarith
  have htv_step : tvDistVec (μ ᵥ* (heatKernel P) s) (μHat ᵥ* (heatKernel P) s)
      ≤ tvDistVec μ μHat := by
    rw [heatKernel_def]
    exact tvDistVec_vecMul_exp_smul_le (isMarkovGenerator_sub_one hP) hs_nn μ μHat
  linarith [tvDistVec_triangle (μ ᵥ* (heatKernel P) s) (μHat ᵥ* (heatKernel P) s) π]

private lemma heatKernel_row_eq_single_vecMul (P : Matrix X X ℝ) (r : ℝ) (o : X) :
    (heatKernel P) r o = Pi.single o (1 : ℝ) ᵥ* (heatKernel P) r := by
  ext y; simp [vecMul, dotProduct, Pi.single_apply]

/-- **Entropic upper-bound** (`lm:upper`): for any irreducible row-stochastic matrix $P$,
stationary distribution $\pi$, $t \ge 0$, and $\varepsilon \in (0, 1)$,
$t_{\mathrm{mix}}(\varepsilon) \le t + (t_{\mathrm{rel}} / \varepsilon)
(1 + \mathrm{d}_{\mathrm{KL}}^\star(t))$. -/
theorem ctmcMixingTime_le_add_relaxTime_div_mul_one_add_maxRelEntropy {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) {t ε : ℝ} (ht : 0 ≤ t) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (P - 1).ctmcMixingTime π ε ≤ t + ((relaxTime P) π / ε) * (1 + (maxRelEntropy P) π t) := by
  have : Nonempty X := hπ.nonempty
  have hπ_pos : ∀ x : X, 0 < π x := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  have htrel_pos : 0 < (relaxTime P) π := relaxTime_pos_of_isIrreducible hP hIrr hπ hstat
  set sMax : ℝ := ((relaxTime P) π / ε) * (1 + (maxRelEntropy P) π t)
  have hsMax_nn : 0 ≤ sMax :=
    mul_nonneg (div_nonneg htrel_pos.le hε0.le)
      (by linarith [maxRelEntropy_nonneg hP hπ hπ_pos ht])
  refine ctmcMixingTime_le_of_ctmcMaxTvDist_le (add_nonneg ht hsMax_nn) ?_
  rw [ctmcMaxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun o _ ↦ ?_
  let μ : X → ℝ := (heatKernel P) t o
  have hμ : IsProbDist μ := isProbDist_heatKernel_row hP ht o
  set sO : ℝ := ((relaxTime P) π / ε) * (1 + relEntropyVec μ π)
  have hs_le : sO ≤ sMax :=
    mul_le_mul_of_nonneg_left
      (add_le_add_right (relEntropyVec_le_maxRelEntropy P π t o) 1)
      (div_nonneg htrel_pos.le hε0.le)
  have hrow : NormedSpace.exp ((t + sMax) • (P - 1)) o = μ ᵥ* (heatKernel P) sMax := by
    rw [← heatKernel_def, heatKernel_row_eq_single_vecMul P (t + sMax) o, heatKernel_add,
      ← vecMul_vecMul, ← heatKernel_row_eq_single_vecMul P t o]
  rw [hrow]
  have hanti : tvDistVec (μ ᵥ* (heatKernel P) sMax) π ≤ tvDistVec (μ ᵥ* (heatKernel P) sO) π :=
    tvDistVec_vecMul_exp_smul_antitone (isMarkovGenerator_sub_one hP)
      (vecMul_sub_one_eq_zero hstat) μ hs_le
  exact hanti.trans (tvDistVec_vecMul_heatKernel_le_of_relEntropy hP hIrr hπ hstat hμ hε0 hε1)

end EntropicUpperBound

/-! ### 3. Entropic concentration implies cutoff (`th:cutoff`) -/

section EntropicCutoff

/-- **Varentropy mixing-window bound** (`th:cutoff`, first part): for any irreducible
row-stochastic matrix $P$, stationary distribution $\pi$, and $\varepsilon \in (0, 1)$,
$t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon) \le
\frac{2 t_{\mathrm{rel}}}{\varepsilon^2}
(1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_{\mathrm{mix}}(1 - \varepsilon))})$. -/
theorem ctmcMixingTime_sub_le_of_maxRelVarentropy {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (P - 1).ctmcMixingTime π ε - (P - 1).ctmcMixingTime π (1 - ε) ≤
      (2 * (relaxTime P) π / ε ^ 2) *
        (1 + Real.sqrt ((maxRelVarentropy P) π ((P - 1).ctmcMixingTime π (1 - ε)))) := by
  have : Nonempty X := hπ.nonempty
  have hπ_pos : ∀ x : X, 0 < π x := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  have htrel_pos : 0 < (relaxTime P) π := relaxTime_pos_of_isIrreducible hP hIrr hπ hstat
  set t : ℝ := (P - 1).ctmcMixingTime π (1 - ε)
  have ht_nn : 0 ≤ t := ctmcMixingTime_nonneg _ _ _
  have hupper := ctmcMixingTime_le_add_relaxTime_div_mul_one_add_maxRelEntropy hP hIrr hπ hstat
    ht_nn hε0 hε1
  have hkl_le : (maxRelEntropy P) π t ≤ (1 + Real.sqrt ((maxRelVarentropy P) π t)) / ε := by
    rw [maxRelEntropy_le_iff]
    intro o
    have htv : tvDistVec ((heatKernel P) t o) π ≤ 1 - ε := by
      rw [heatKernel_row_eq_single_vecMul P t o, heatKernel_def]
      exact (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (P - 1) π t
        (isProbDist_pi_single o)).trans
        (ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible hP hIrr hπ hstat (sub_pos.mpr hε1))
    have hlow := relEntropyVec_le_one_add_sqrt_relVarentropy_div
      (isProbDist_heatKernel_row hP ht_nn o) hπ hπ_pos hε0 hε1 htv
    refine hlow.trans (div_le_div_of_nonneg_right ?_ hε0.le)
    exact add_le_add_right (Real.sqrt_le_sqrt (relVarentropyVec_le_maxRelVarentropy P π t o)) 1
  have h1_le : 1 + (maxRelEntropy P) π t ≤ 2 * (1 + Real.sqrt ((maxRelVarentropy P) π t)) / ε := by
    have hstep : 1 + (1 + Real.sqrt ((maxRelVarentropy P) π t)) / ε ≤
        2 * (1 + Real.sqrt ((maxRelVarentropy P) π t)) / ε := by
      rw [show (1 : ℝ) + (1 + Real.sqrt ((maxRelVarentropy P) π t)) / ε =
          (ε + 1 + Real.sqrt ((maxRelVarentropy P) π t)) / ε by field_simp [hε0.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg ((maxRelVarentropy P) π t)])
        hε0.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1_le (div_nonneg htrel_pos.le hε0.le)
  have hrew : ((relaxTime P) π / ε) * (2 * (1 + Real.sqrt ((maxRelVarentropy P) π t)) / ε) =
      (2 * (relaxTime P) π / ε ^ 2) * (1 + Real.sqrt ((maxRelVarentropy P) π t)) := by
    field_simp [hε0.ne']
  linarith

/-- Equivalence between the division-by-zero-immune divergence formulation of entropic concentration
(`t_mix / (t_rel * (1 + √V*)) → ∞`) and the ratio-to-zero formulation
(`(1 + √V*) / (t_mix / t_rel) → 0`) paired with eventual strict positivity of `t_mix`. -/
theorem tendsto_ctmcMixingTime_div_relaxTime_mul_one_add_sqrt_atTop_iff {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n)) (ε : ℝ) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))))
        atTop atTop ↔
      (∀ᶠ n in atTop, 0 < (P n - 1).ctmcMixingTime (π n) ε) ∧
        Tendsto (fun n ↦
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε))) /
            ((P n - 1).ctmcMixingTime (π n) ε / (relaxTime (P n)) (π n)))
          atTop (𝓝 0) := by
  let tmix : ℕ → ℝ := fun n ↦ (P n - 1).ctmcMixingTime (π n) ε
  let trel : ℕ → ℝ := fun n ↦ (relaxTime (P n)) (π n)
  let a : ℕ → ℝ := fun n ↦ 1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (tmix n))
  have htrel_pos : ∀ n, 0 < trel n := fun n ↦
    relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by
    dsimp only [a]
    linarith [Real.sqrt_nonneg ((maxRelVarentropy (P n)) (π n) (tmix n))]
  constructor
  · intro h
    have hpos : ∀ᶠ n in atTop, 0 < tmix n := by
      filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
      exact (div_pos_iff_of_pos_right (mul_pos (htrel_pos n) (ha_pos n))).mp hn
    refine ⟨hpos, ?_⟩
    refine (tendsto_inv_atTop_zero.comp h).congr' ?_
    filter_upwards [hpos] with n hn
    dsimp only [Function.comp_apply]
    field_simp [(htrel_pos n).ne', (ha_pos n).ne', hn.ne']
  · rintro ⟨hpos, hzero⟩
    have hwithin : Tendsto (fun n ↦ a n / (tmix n / trel n)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero ?_
      filter_upwards [hpos] with n hn
      exact div_pos (ha_pos n) (div_pos hn (htrel_pos n))
    refine (tendsto_inv_nhdsGT_zero.comp hwithin).congr' ?_
    filter_upwards [hpos] with n hn
    dsimp only [Function.comp_apply, tmix, trel, a]
    field_simp [(htrel_pos n).ne', (ha_pos n).ne', hn.ne']

/-- **Entropic concentration implies ratio cutoff** (`th:cutoff`, second part): if
$t_{\mathrm{mix}}^{(n)}(\varepsilon) / (t_{\mathrm{rel}}^{(n)}(1 +
\sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_{\mathrm{mix}}^{(n)}(\varepsilon))})) \to \infty$
for every $\varepsilon \in (1/2, 1)$, then the sequence exhibits ratio cutoff
(`HasRatioCutoff`). -/
theorem hasRatioCutoff_of_entropic_concentration {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hconc : ∀ ε : ℝ, 1 / 2 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))))
        atTop atTop) :
    HasRatioCutoff P π := by
  refine hasRatioCutoff_of_forall_lt_half hP hIrr hπ hstat fun ε hε0 hεhalf ↦ ?_
  have hε1 : ε < 1 := by linarith
  let t₁ : ℕ → ℝ := fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 - ε)
  let t₂ : ℕ → ℝ := fun n ↦ (P n - 1).ctmcMixingTime (π n) ε
  let w : ℕ → ℝ := fun n ↦ (relaxTime (P n)) (π n) *
    (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t₁ n)))
  have hw_pos : ∀ n, 0 < w n := fun n ↦
    mul_pos (relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n))
      (by linarith [Real.sqrt_nonneg ((maxRelVarentropy (P n)) (π n) (t₁ n))])
  have hdiv : Tendsto (fun n ↦ t₁ n / w n) atTop atTop := hconc (1 - ε) (by linarith) (by linarith)
  have hpos : ∀ᶠ n in atTop, 0 < t₁ n := by
    filter_upwards [hdiv.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_pos_iff_of_pos_right (hw_pos n)).mp hn
  have hrem : Tendsto (fun n ↦ 1 + (2 / ε ^ 2) * (w n / t₁ n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ w n / t₁ n) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hdiv).congr fun n ↦ inv_div (t₁ n) (w n)
    simpa [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 / ε ^ 2 : ℝ))).mul h0)
  have hrat_inv : Tendsto (fun n ↦ t₂ n / t₁ n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem ?_ ?_
    · filter_upwards [hpos] with n hn
      exact (one_le_div hn).mpr
        (ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n) hε0
          (by linarith))
    · filter_upwards [hpos] with n hn
      have hwin := ctmcMixingTime_sub_le_of_maxRelVarentropy (hP n) (hIrr n) (hπ n) (hstat n)
        hε0 hε1
      have hle : t₂ n ≤ t₁ n + (2 / ε ^ 2) * w n := by
        dsimp only [t₁, t₂, w] at hwin ⊢; linarith [show (2 * (relaxTime (P n)) (π n) / ε ^ 2) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n)
            ((P n - 1).ctmcMixingTime (π n) (1 - ε)))) =
          (2 / ε ^ 2) * ((relaxTime (P n)) (π n) *
            (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n)
              ((P n - 1).ctmcMixingTime (π n) (1 - ε))))) by ring]
      calc t₂ n / t₁ n ≤ (t₁ n + (2 / ε ^ 2) * w n) / t₁ n :=
            div_le_div_of_nonneg_right hle hn.le
        _ = 1 + (2 / ε ^ 2) * (w n / t₁ n) := by field_simp [hn.ne']
  have hinv := hrat_inv.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun n ↦ inv_div (t₂ n) (t₁ n)

/-- **Entropic concentration implies continuous-time cutoff** (`th:cutoff`, second part): under
entropic concentration, the worst-case total-variation profiles exhibit continuous-time cutoff
(`ProbabilityTheory.HasContCutoff`) at scale $t_{\mathrm{mix}}^{(n)}(1/4)$. -/
theorem hasContCutoff_of_entropic_concentration {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hconc : ∀ ε : ℝ, 1 / 2 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))))
        atTop atTop) :
    HasContCutoff (fun n t ↦ (P n - 1).ctmcMaxTvDist (π n) t)
      (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)) :=
  hasContCutoff_of_hasRatioCutoff hP hIrr hπ hstat
    (hasRatioCutoff_of_entropic_concentration hP hIrr hπ hstat hconc)

private lemma tendsto_ctmcMixingTime_div_of_hasRatioCutoff {X : ℕ → Type*} [∀ n, Fintype (X n)]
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
  have hδ1 : δ < 1 := hδ_le_ε₁.trans_lt hε₁1
  have hlow : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 - δ) /
      (P n - 1).ctmcMixingTime (π n) δ) atTop (𝓝 1) := hcut δ hδ0 hδ1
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

private lemma eventually_pos_ctmcMixingTime_of_hasRatioCutoff {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hcut : HasRatioCutoff P π) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n in atTop, 0 < (P n - 1).ctmcMixingTime (π n) ε := by
  filter_upwards [(hcut ε hε0 hε1).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hn
  by_contra hle
  have h0 : (P n - 1).ctmcMixingTime (π n) ε = 0 :=
    le_antisymm (not_lt.mp hle) (ctmcMixingTime_nonneg _ _ _)
  rw [h0, div_zero] at hn
  exact lt_irrefl 0 hn

/-- Unconditional asymptotic upper bound for the entropic cutoff-time characterization
(`th:cutoff`, "Moreover" clause): under entropic concentration, if
$c\,(1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_n)}) \le \mathrm{d}_{\mathrm{KL}}^\star(t_n)$
eventually for some $c > 0$, then $t_n \le (1 + \delta)\,t_{\mathrm{mix}}^{(n)}(\varepsilon)$
eventually for every $\varepsilon \in (0, 1)$ and $\delta > 0$. -/
theorem limsup_div_ctmcMixingTime_le_one_of_maxRelEntropy_ge {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hconc : ∀ ε : ℝ, 1 / 2 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))))
        atTop atTop)
    {t : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hge : ∀ᶠ n in atTop,
      c * (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n)))
          ≤ (maxRelEntropy (P n)) (π n) (t n))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, t n ≤ (1 + δ) * (P n - 1).ctmcMixingTime (π n) ε := by
  have hcut := hasRatioCutoff_of_entropic_concentration hP hIrr hπ hstat hconc
  let η : ℝ := (c ^ 2 / (4 + c ^ 2)) * (1 - Real.exp (-c / 2))
  have hη_pos : 0 < η :=
    mul_pos (div_pos (sq_pos_of_pos hc) (by positivity))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hη_lt_one : η < 1 := by
    have h1 : c ^ 2 / (4 + c ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h2 : 1 - Real.exp (-c / 2) < 1 := by linarith [Real.exp_pos (-c / 2)]
    have h1nn : 0 ≤ c ^ 2 / (4 + c ^ 2) := div_nonneg (sq_nonneg c) (by positivity)
    nlinarith
  let η' : ℝ := η / 2
  have hη'0 : 0 < η' := by dsimp only [η']; linarith
  have hη'1 : η' < 1 := by dsimp only [η']; linarith
  have hrat := tendsto_ctmcMixingTime_div_of_hasRatioCutoff hP hIrr hπ hstat hcut hη'0 hη'1 hε0 hε1
  have hpos_ε := eventually_pos_ctmcMixingTime_of_hasRatioCutoff hcut hε0 hε1
  filter_upwards [hge, hpos_ε, hrat.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))]
    with n hge_n hpos_n hrat_n
  by_cases htn : 0 ≤ t n
  · have : Nonempty (X n) := (hπ n).nonempty
    have hπ_pos := (hπ n).pos_of_isIrreducible_of_isStationaryMeasure (hIrr n) (hstat n)
    obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (X n)))
      Finset.univ_nonempty (fun x : X n ↦ relEntropyVec ((heatKernel (P n)) (t n) x) (π n))
    have ho_eq : relEntropyVec ((heatKernel (P n)) (t n) o) (π n) =
        (maxRelEntropy (P n)) (π n) (t n) := by
      rw [maxRelEntropy_eq_sup', ho]
    have hcond_o : c * (1 + Real.sqrt (relVarentropyVec ((heatKernel (P n)) (t n) o) (π n))) ≤
        relEntropyVec ((heatKernel (P n)) (t n) o) (π n) := by
      rw [ho_eq]
      refine (mul_le_mul_of_nonneg_left (add_le_add_right
        (Real.sqrt_le_sqrt (relVarentropyVec_le_maxRelVarentropy (P n) (π n) (t n) o)) 1)
        hc.le).trans hge_n
    have htv_o : η ≤ tvDistVec ((heatKernel (P n)) (t n) o) (π n) :=
      tvDistVec_ge_of_relEntropy_ge_mul_one_add_sqrt_relVarentropy
        (isProbDist_heatKernel_row (hP n) htn o) (hπ n) hπ_pos hc hcond_o
    have hmax_ge : η ≤ (P n - 1).ctmcMaxTvDist (π n) (t n) := by
      rw [heatKernel_row_eq_single_vecMul (P n) (t n) o, heatKernel_def] at htv_o
      exact htv_o.trans (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (P n - 1) (π n) (t n)
        (isProbDist_pi_single o))
    have hlt_mix : t n < (P n - 1).ctmcMixingTime (π n) η' := by
      by_contra hle
      have hd_le := (ctmcMixingTime_le_iff_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
        hη'0 htn).mp (not_lt.mp hle)
      dsimp only [η'] at hd_le; linarith
    have hmix_lt : (P n - 1).ctmcMixingTime (π n) η' <
        (1 + δ) * (P n - 1).ctmcMixingTime (π n) ε := (div_lt_iff₀ hpos_n).mp hrat_n
    exact (hlt_mix.trans hmix_lt).le
  · linarith [mul_pos (by linarith : (0 : ℝ) < 1 + δ) hpos_n]

/-- Sharp repaired entropic characterization of the cutoff time (`th:cutoff`, "Moreover" clause):
under entropic concentration, if a nonnegative sequence $t_n$ satisfies
$\mathrm{d}_{\mathrm{KL}}^\star(t_n) \asymp 1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_n)}$
together with varentropy concentration at $t_n$ itself
($t_{\mathrm{mix}}^{(n)}(1/4) /
(t_{\mathrm{rel}}^{(n)}(1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_n)})) \to \infty$), then
$t_n / t_{\mathrm{mix}}^{(n)}(\varepsilon) \to 1$ for every $\varepsilon \in (0, 1)$. -/
theorem tendsto_div_ctmcMixingTime_one_of_maxRelEntropy_asymp {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hconc : ∀ ε : ℝ, 1 / 2 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))))
        atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hasymp : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᶠ n in atTop,
        c * (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))) ≤
          (maxRelEntropy (P n)) (π n) (t n) ∧
        (maxRelEntropy (P n)) (π n) (t n) ≤
          C * (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))))
    (hvar : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4) /
      ((relaxTime (P n)) (π n) *
        (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n)))))
      atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ t n / (P n - 1).ctmcMixingTime (π n) ε) atTop (𝓝 1) := by
  obtain ⟨c, C, hc, _, hbound⟩ := hasymp
  have hcut := hasRatioCutoff_of_entropic_concentration hP hIrr hπ hstat hconc
  let tmix : ℕ → ℝ := fun n ↦ (P n - 1).ctmcMixingTime (π n) ε
  let tmix14 : ℕ → ℝ := fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)
  let w : ℕ → ℝ := fun n ↦ (relaxTime (P n)) (π n) *
    (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n)))
  have hw_pos : ∀ n, 0 < w n := fun n ↦
    mul_pos (relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n))
      (by linarith [Real.sqrt_nonneg ((maxRelVarentropy (P n)) (π n) (t n))])
  have hpos_ε : ∀ᶠ n in atTop, 0 < tmix n :=
    eventually_pos_ctmcMixingTime_of_hasRatioCutoff hcut hε0 hε1
  have hpos_14 : ∀ᶠ n in atTop, 0 < tmix14 n := by
    filter_upwards [hvar.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_pos_iff_of_pos_right (hw_pos n)).mp hn
  have hrat_14_ε : Tendsto (fun n ↦ tmix14 n / tmix n) atTop (𝓝 1) :=
    tendsto_ctmcMixingTime_div_of_hasRatioCutoff hP hIrr hπ hstat hcut
      (by norm_num) (by norm_num) hε0 hε1
  have herr_zero : Tendsto (fun n ↦ ((1 + C) / ε) * (w n / tmix n)) atTop (𝓝 0) := by
    have hw_14 : Tendsto (fun n ↦ w n / tmix14 n) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hvar).congr fun n ↦ inv_div (tmix14 n) (w n)
    have hw_ε : Tendsto (fun n ↦ w n / tmix n) atTop (𝓝 0) := by
      have hprod := hw_14.mul hrat_14_ε
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hpos_14] with n hn
      exact div_mul_div_cancel₀ hn.ne'
    simpa [mul_zero] using (tendsto_const_nhds (x := (1 + C) / ε)).mul hw_ε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hup := limsup_div_ctmcMixingTime_le_one_of_maxRelEntropy_ge hP hIrr hπ hstat hconc hc
    (hbound.mono fun _ h ↦ h.1) hε0 hε1 (half_pos hδ)
  have hev : ∀ᶠ n in atTop, |t n / tmix n - 1| < δ := by
    filter_upwards [hup, hpos_ε, hbound, herr_zero.eventually (Iio_mem_nhds hδ)]
      with n hup_n hpos_n hbd_n herr_n
    have hupper_n : t n / tmix n ≤ 1 + δ / 2 := (div_le_iff₀ hpos_n).mpr hup_n
    have hmix_le := ctmcMixingTime_le_add_relaxTime_div_mul_one_add_maxRelEntropy (hP n) (hIrr n)
      (hπ n) (hstat n) (ht n) hε0 hε1
    have h1_le : 1 + (maxRelEntropy (P n)) (π n) (t n) ≤
        (1 + C) * (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n))) := by
      nlinarith [hbd_n.2, Real.sqrt_nonneg ((maxRelVarentropy (P n)) (π n) (t n))]
    have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
    have hsub_le : tmix n - t n ≤ ((1 + C) / ε) * w n := by
      have hmul := mul_le_mul_of_nonneg_left h1_le (div_nonneg htrel_pos.le hε0.le)
      have hrew : ((relaxTime (P n)) (π n) / ε) *
          ((1 + C) * (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) (t n)))) =
          ((1 + C) / ε) * w n := by
        dsimp only [w]; field_simp [hε0.ne']
      linarith
    have hlower_n : 1 - t n / tmix n < δ := by
      calc 1 - t n / tmix n = (tmix n - t n) / tmix n := by field_simp [hpos_n.ne']
        _ ≤ (((1 + C) / ε) * w n) / tmix n := div_le_div_of_nonneg_right hsub_le hpos_n.le
        _ = ((1 + C) / ε) * (w n / tmix n) := mul_div_assoc _ _ _
        _ < δ := herr_n
    rw [abs_lt]; constructor <;> linarith
  exact Filter.eventually_atTop.mp hev

end EntropicCutoff


end Papers.arxiv_2102_05597
