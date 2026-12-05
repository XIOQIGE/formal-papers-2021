module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.Defs

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Local Modulus of Continuity of Chi-Square Processes (Theorem 1.1)

This module formalizes Section 1 (`theo-1.3m`, `(rev.1wq)`–`(rev.2ff)`) and Section 2's proof of
Theorem 1.1 (`(16.40)`, `(5.8mm)`, `(5.4mmt)`, `(16.41)`/`(2.5mm)`, `(2.30mm)`, `(5.4mm)`,
`(2.32mm)`/`(2.10mm)`, `(2.20mm)`, `(c2.12)`/`(res)`) of Marcus and Rosen (*Local and uniform
moduli of continuity of chi--square processes*, `arXiv:2106.00542`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Papers.arxiv_2106_00542.tendsto_sqrt_gaussianIncrementVar_div`: comparison `(c2.12)` showing
  `√(E[(η₀ t - η₀ 0)^2]) / φ t → 0` as `t → 0⁺`.
- `Papers.arxiv_2106_00542.tendsto_covKernel_sub_div`: covariance decay `(2.30mm)` showing
  `|U(0, 0) - U(0, t)| / (U(0, 0) * φ t) → 0` as `t → 0⁺`.
- `Papers.arxiv_2106_00542.liminf_localModulus_eq_neg_one`: symmetry `(rev.1wqb)`.
- `Papers.arxiv_2106_00542.tendsto_sum_sq_sub_div`: quadratic remainder bound `(5.8mm)`.
- `Papers.arxiv_2106_00542.localModulus_chiSquare_one`: direct `k = 1` proof `(rev.2ff)`.
- `Papers.arxiv_2106_00542.projectedProcess_continuousMap_hasSameLaw`: path-space rotational
  invariance `(2.10mm)` for the conditional residual process.
- `Papers.arxiv_2106_00542.localModulus_chiSquare`: Theorem 1.1 (`theo-1.3m`, `(rev.2qq)`).
-/

public section

namespace Papers.arxiv_2106_00542

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. EReal Limsup / Liminf and L² Cauchy–Schwarz Helpers -/

private lemma ereal_le_of_forall_add_pos {x : EReal} {L : ℝ}
    (h : ∀ ε > 0, x ≤ ((L + ε : ℝ) : EReal)) : x ≤ (L : EReal) := by
  cases x with
  | bot => exact bot_le
  | top => exact absurd (top_le_iff.mp (h 1 zero_lt_one)) (EReal.coe_ne_top _)
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε)

private lemma ereal_ge_of_forall_sub_pos {x : EReal} {L : ℝ}
    (h : ∀ ε > 0, ((L - ε : ℝ) : EReal) ≤ x) : (L : EReal) ≤ x := by
  cases x with
  | bot => exact absurd (le_bot_iff.mp (h 1 zero_lt_one)) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.mp (h ε hε)]

private lemma eventually_le_of_limsup_coe_lt {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}
    (h : Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l < (a : EReal)) :
    ∀ᶠ t in l, f t ≤ a :=
  (Filter.eventually_lt_of_limsup_lt h (by isBoundedDefault)).mono fun _ ht ↦
    (EReal.coe_lt_coe_iff.mp ht).le

private lemma frequently_gt_of_coe_lt_limsup {α : Type*} {l : Filter α} {f : α → ℝ}
    {a : ℝ} (h : (a : EReal) < Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l) :
    ∃ᶠ t in l, a < f t := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  exact not_le_of_gt h (Filter.limsup_le_of_le (by isBoundedDefault)
    (hnot.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr (not_lt.mp ht)))

private lemma ereal_limsup_add_le_of_tendsto_zero {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hg : Tendsto g l (𝓝 0)) :
    Filter.limsup (fun t ↦ (((f t + g t : ℝ) : EReal))) l ≤
      Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l := by
  have hle_of : ∀ M ε : ℝ, 0 < ε → Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l < (M : EReal) →
      Filter.limsup (fun t ↦ (((f t + g t : ℝ) : EReal))) l ≤ ((M + ε : ℝ) : EReal) := by
    intro M ε hε hlt
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_le_of_limsup_coe_lt hlt, hg.eventually (Iic_mem_nhds hε)] with
      t hft hgt
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  cases hL : Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l with
  | top => exact le_top
  | bot =>
    have hbot : ∀ r : ℝ,
        Filter.limsup (fun t ↦ (((f t + g t : ℝ) : EReal))) l ≤ (r : EReal) := fun r ↦ by
      simpa [sub_add_cancel] using
        hle_of (r - 1) 1 zero_lt_one (by rw [hL]; exact EReal.bot_lt_coe _)
    cases hS : Filter.limsup (fun t ↦ (((f t + g t : ℝ) : EReal))) l with
    | bot => exact le_rfl
    | top => exact absurd (top_le_iff.mp (hS ▸ hbot 0)) (EReal.coe_ne_top _)
    | coe m => have hm := hbot (m - 1); rw [hS, EReal.coe_le_coe_iff] at hm; linarith
  | coe r =>
    refine ereal_le_of_forall_add_pos fun ε hε ↦ ?_
    simpa [add_assoc, add_halves] using
      hle_of (r + ε / 2) (ε / 2) (half_pos hε) (by rw [hL, EReal.coe_lt_coe_iff]; linarith)

private lemma ereal_limsup_add_zero {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hg : Tendsto g l (𝓝 0)) :
    Filter.limsup (fun t ↦ (((f t + g t : ℝ) : EReal))) l =
      Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l :=
  le_antisymm (ereal_limsup_add_le_of_tendsto_zero hg) (by
    simpa [add_assoc] using ereal_limsup_add_le_of_tendsto_zero
      (f := fun t ↦ f t + g t) (by simpa using hg.neg : Tendsto (fun t ↦ -g t) l (𝓝 0)))

private lemma ereal_limsup_mul_pos_eq {α : Type*} {l : Filter α} {f : α → ℝ}
    {c L : ℝ} (hc : 0 < c) (hf : Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l = (L : EReal)) :
    Filter.limsup (fun t ↦ (((c * f t : ℝ) : EReal))) l = (((c * L : ℝ) : EReal)) := by
  refine le_antisymm (ereal_le_of_forall_add_pos fun ε hε ↦ ?_)
      (ereal_ge_of_forall_sub_pos fun ε hε ↦ ?_)
  · have hlt : Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l < ((L + ε / c : ℝ) : EReal) := by
      rw [hf, EReal.coe_lt_coe_iff]; exact lt_add_of_pos_right _ (div_pos hε hc)
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_le_of_limsup_coe_lt hlt] with t ht
    rw [EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left ht hc.le
    rwa [mul_add, mul_div_cancel₀ _ hc.ne'] at hmul
  · have hlt : ((L - ε / c : ℝ) : EReal) < Filter.limsup (fun t ↦ ((f t : ℝ) : EReal)) l := by
      rw [hf, EReal.coe_lt_coe_iff]; exact sub_lt_self _ (div_pos hε hc)
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine (frequently_gt_of_coe_lt_limsup hlt).mono fun t ht ↦ ?_
    rw [EReal.coe_le_coe_iff]
    have hmul := mul_lt_mul_of_pos_left ht hc
    rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at hmul
    exact hmul.le

private lemma ereal_liminf_eq_neg_limsup_neg {α : Type*} {l : Filter α} {f : α → ℝ} :
    Filter.liminf (fun t ↦ ((f t : ℝ) : EReal)) l =
      -Filter.limsup (fun t ↦ (((-f t : ℝ) : EReal))) l := by
  refine le_antisymm ?_ ?_
  · rw [Filter.liminf_eq]
    refine sSup_le fun a ha ↦ EReal.le_neg_of_le_neg (Filter.limsup_le_of_le (by isBoundedDefault)
      (ha.mono fun _ ht ↦ by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.mpr ht))
  · refine EReal.neg_le_of_neg_le ?_
    rw [Filter.limsup_eq]
    refine le_sInf fun b hb ↦ EReal.neg_le_of_neg_le (Filter.le_liminf_of_le (by isBoundedDefault)
      (hb.mono fun _ ht ↦ by rw [EReal.coe_neg] at ht; exact EReal.neg_le_of_neg_le ht))

private lemma abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |∫ ω, X ω * Y ω ∂P| ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := by
  let A := ∫ ω, X ω ^ 2 ∂P; let B := ∫ ω, X ω * Y ω ∂P; let C := ∫ ω, Y ω ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hpos : 0 ≤ ∫ ω, (t * X ω + Y ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (t * X ω + Y ω) ^ 2 =
        t ^ 2 * X ω ^ 2 + 2 * t * (X ω * Y ω) + Y ω ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hpos
    have h1 : Integrable (fun ω ↦ t ^ 2 * X ω ^ 2) P := by
      simpa [mul_assoc] using hX.integrable_sq.const_mul (t ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * t * (X ω * Y ω)) P := by
      simpa [mul_assoc] using (hX.integrable_mul hY).const_mul (2 * t)
    have h12 : Integrable (fun ω ↦ t ^ 2 * X ω ^ 2 + 2 * t * (X ω * Y ω)) P := h1.add h2
    rw [integral_add (f := fun ω ↦ t ^ 2 * X ω ^ 2 + 2 * t * (X ω * Y ω))
        (g := fun ω ↦ Y ω ^ 2) h12 hY.integrable_sq,
      integral_add (f := fun ω ↦ t ^ 2 * X ω ^ 2) (g := fun ω ↦ 2 * t * (X ω * Y ω)) h1 h2,
      integral_const_mul, integral_const_mul] at hpos
    exact hpos
  have hB2 : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · rw [← hA0, zero_mul]; by_contra hne; push Not at hne
      have hB_ne : B ≠ 0 := fun hz ↦ by rw [hz] at hne; norm_num at hne
      have hq := hquad ((-C - 1) / (2 * B))
      rw [← hA0, mul_zero, zero_add] at hq
      have hcancel : 2 * ((-C - 1) / (2 * B)) * B = -C - 1 := by field_simp
      linarith
    · have hq := hquad (-B / A); have hA_ne := hA_pos.ne'
      have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by field_simp; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos, mul_comm] at hq; exact hq
  exact abs_le.mpr (abs_le_of_sq_le_sq'
    (hB2.trans (by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]))
    (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C)))

private lemma tendsto_zero_of_abs_le {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hg : Tendsto g l (𝓝 0)) (hle : ∀ᶠ t in l, |f t| ≤ g t) : Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hg.neg) hg
    (hle.mono fun t ht ↦ by linarith [neg_abs_le (f t)])
    (hle.mono fun t ht ↦ by linarith [le_abs_self (f t)])

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 0) := by
  simpa using tendsto_finsetSum s hf

/-! ### 2. Copy-Law Helpers and Normal-Tail Impossibility -/

/-- Under equality of `[0, 1]`-path laws, `η₁` has zero mean, identical covariance kernel, and
identical increment variances on `[0, 1]` as `η₀`. -/
theorem copy_stats_of_map_eval_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ η₁ : ℝ → Ω → ℝ}
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₁_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₁ t))
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (h_law : P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₁ t.1 ω) =
      P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₁ t ω ∂P = 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        covKernel η₁ P s t = covKernel η₀ P s t) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        gaussianIncrementVar η₁ P s t = gaussianIncrementVar η₀ P s t) := by
  have hm₀ : Measurable (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω) :=
    measurable_pi_iff.mpr fun t ↦ hη₀_meas t.1 t.2
  have hm₁ : Measurable (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₁ t.1 ω) :=
    measurable_pi_iff.mpr fun t ↦ hη₁_meas t.1 t.2
  let ev (r : Set.Icc (0 : ℝ) 1) : (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ := fun f ↦ f r
  have hev : ∀ r, Measurable (ev r) := fun r ↦ measurable_pi_apply r
  refine ⟨fun t ht ↦ ?_, fun s hs t ht ↦ ?_, fun s hs t ht ↦ ?_⟩
  · calc ∫ ω, η₁ t ω ∂P
        = ∫ f, ev ⟨t, ht⟩ f ∂(P.map fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₁ r.1 ω) :=
          (integral_map hm₁.aemeasurable (hev ⟨t, ht⟩).aestronglyMeasurable).symm
      _ = ∫ f, ev ⟨t, ht⟩ f ∂(P.map fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀ r.1 ω) := by rw [h_law]
      _ = ∫ ω, η₀ t ω ∂P := integral_map hm₀.aemeasurable (hev ⟨t, ht⟩).aestronglyMeasurable
      _ = 0 := hη₀_mean t ht
  · rw [covKernel_apply, covKernel_apply]
    calc cov[η₁ s, η₁ t; P]
        = cov[ev ⟨s, hs⟩, ev ⟨t, ht⟩; P.map fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₁ r.1 ω] :=
          (covariance_map (hev ⟨s, hs⟩).aestronglyMeasurable
            (hev ⟨t, ht⟩).aestronglyMeasurable hm₁.aemeasurable).symm
      _ = cov[ev ⟨s, hs⟩, ev ⟨t, ht⟩; P.map fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀ r.1 ω] := by
          rw [h_law]
      _ = cov[η₀ s, η₀ t; P] :=
          covariance_map (hev ⟨s, hs⟩).aestronglyMeasurable
            (hev ⟨t, ht⟩).aestronglyMeasurable hm₀.aemeasurable
  · rw [gaussianIncrementVar_apply, gaussianIncrementVar_apply]
    have hm_sq : Measurable (fun f : Set.Icc (0 : ℝ) 1 → ℝ ↦ (f ⟨s, hs⟩ - f ⟨t, ht⟩) ^ 2) :=
      ((hev ⟨s, hs⟩).sub (hev ⟨t, ht⟩)).pow_const 2
    calc ∫ ω, (η₁ s ω - η₁ t ω) ^ 2 ∂P
        = ∫ f, (f ⟨s, hs⟩ - f ⟨t, ht⟩) ^ 2 ∂(P.map fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₁ r.1 ω) :=
          (integral_map hm₁.aemeasurable hm_sq.aestronglyMeasurable).symm
      _ = ∫ f, (f ⟨s, hs⟩ - f ⟨t, ht⟩) ^ 2 ∂(P.map fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀ r.1 ω) := by
          rw [h_law]
      _ = ∫ ω, (η₀ s ω - η₀ t ω) ^ 2 ∂P :=
          integral_map hm₀.aemeasurable hm_sq.aestronglyMeasurable

/-- Normal-tail impossibility lemma: a sequence of standard normal random variables cannot be
almost surely eventually bounded above by a fixed constant `M`. -/
theorem not_ae_eventually_le_const_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, HasLaw (Z n) (gaussianReal 0 1) P) (M : ℝ) :
    ¬ (∀ᵐ ω ∂P, ∀ᶠ n in atTop, Z n ω ≤ M) := by
  intro hae
  let Z' : ℕ → Ω → ℝ := fun n ↦ (hZ n).aemeasurable.mk (Z n)
  have hZ'_meas : ∀ n, Measurable (Z' n) := fun n ↦ (hZ n).aemeasurable.measurable_mk
  have hZ'_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, Z n ω = Z' n ω :=
    ae_all_iff.mpr fun n ↦ (hZ n).aemeasurable.ae_eq_mk
  have hZ'_law : ∀ n, P.map (Z' n) = gaussianReal 0 1 := fun n ↦ by
    rw [← Measure.map_congr (hZ n).aemeasurable.ae_eq_mk, (hZ n).map_eq]
  let A : ℕ → Set Ω := fun N ↦ ⋂ n ≥ N, {ω | Z' n ω ≤ M}
  have hA_mono : Monotone A := fun _ _ hN _ hω ↦ by
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    exact fun n hn ↦ hω n (hN.trans hn)
  have hae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ N : ℕ, A N := by
    filter_upwards [hae, hZ'_ae] with ω hω heq
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hω
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun n hn ↦ by
      simp only [Set.mem_ofPred_eq, ← heq n]; exact hN n hn⟩
  have hP_union : P (⋃ N : ℕ, A N) = 1 := by
    have hmeas : MeasurableSet (⋃ N : ℕ, A N) := MeasurableSet.iUnion fun N ↦
      MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ (hZ'_meas n) measurableSet_Iic
    have hsum := measure_add_measure_compl (μ := P) hmeas
    rwa [show (⋃ N : ℕ, A N)ᶜ = {a | a ∉ ⋃ N : ℕ, A N} from rfl,
      ae_iff.mp hae_union, add_zero, measure_univ] at hsum
  have htend : Tendsto (fun N ↦ P (A N)) atTop (𝓝 1) :=
    hP_union ▸ tendsto_measure_iUnion_atTop (μ := P) hA_mono
  have hle_cdf : ∀ N : ℕ, P (A N) ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) M) := fun N ↦ calc
    P (A N) ≤ P (Z' N ⁻¹' Set.Iic M) :=
      measure_mono fun _ hω ↦ Set.mem_iInter₂.mp hω N le_rfl
    _ = (P.map (Z' N)) (Set.Iic M) := (Measure.map_apply (hZ'_meas N) measurableSet_Iic).symm
    _ = ENNReal.ofReal (cdf (gaussianReal 0 1) M) := by
        rw [hZ'_law N, ofReal_cdf (gaussianReal 0 1) M]
  have hlt : ENNReal.ofReal (cdf (gaussianReal 0 1) M) < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero M)
  exact absurd (le_of_tendsto htend (Filter.Eventually.of_forall hle_cdf)) (not_le_of_gt hlt)

/-- For `k ≥ 1` independent copies of `η₀` with `0 < covKernel η₀ P 0 0`, the zero-vector event
`{ω | ∀ i : Fin k, η i 0 ω = 0}` has probability `0`. -/
theorem measure_all_zero_eq_zero_of_areIndependentCopiesOnIcc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (hk : 1 ≤ k) {η₀ : ℝ → Ω → ℝ} {η : Fin k → ℝ → Ω → ℝ}
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hU0 : 0 < covKernel η₀ P 0 0)
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η) :
    P {ω | ∀ i : Fin k, η i 0 ω = 0} = 0 := by
  obtain ⟨hη_gauss, -, hη_meas, -, hη_law⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  let i₀ : Fin k := ⟨0, hk⟩
  have hstats := copy_stats_of_map_eval_eq hη₀_meas (hη_meas i₀) hη₀_mean (hη_law i₀)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hgauss0 := (hη_gauss i₀).hasGaussianLaw_eval ⟨0, h0_mem⟩
  have hvar0 : Var[η i₀ 0; P] = covKernel η₀ P 0 0 := by
    rw [← covariance_self hgauss0.aemeasurable, ← covKernel_apply]
    exact hstats.2.1 0 h0_mem 0 h0_mem
  have hmap0 : P.map (η i₀ 0) = gaussianReal 0 (covKernel η₀ P 0 0).toNNReal := by
    have hmap := hgauss0.map_eq_gaussianReal
    change P.map (η i₀ 0) = gaussianReal (∫ ω, η i₀ 0 ω ∂P) Var[η i₀ 0; P].toNNReal at hmap
    rwa [hstats.1 0 h0_mem, hvar0] at hmap
  have : NullSingletonClass (gaussianReal 0 (covKernel η₀ P 0 0).toNNReal) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt hU0))
  have hnull0 : P {ω | η i₀ 0 ω = 0} = 0 := by
    change P (η i₀ 0 ⁻¹' {(0 : ℝ)}) = 0
    rw [← Measure.map_apply (hη_meas i₀ 0 h0_mem) (measurableSet_singleton 0), hmap0,
      measure_singleton]
  exact measure_mono_null (fun _ hω ↦ hω i₀) hnull0

/-! ### 3. Intermediate Estimates: `(c2.12)`, `(2.30mm)`, `(rev.1wqb)`, `(5.8mm)`, `(rev.2ff)` -/

/-- `(c2.12)` / `(res)`: under `(rev.1wq)`, `√(E[(η₀ t - η₀ 0)^2]) / φ t → 0` as `t → 0⁺`. -/
theorem tendsto_sqrt_gaussianIncrementVar_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {δ : ℝ} {φ : ℝ → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hδ : 0 < δ) (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    (h_loc : ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1) :
    Tendsto (fun t ↦ Real.sqrt (gaussianIncrementVar η₀ P t 0) / φ t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨c, hc_pos, hfreq⟩ := hnot
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
  have hex : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t < min δ₀ (1 / ((n : ℝ) + 1)) ∧
      c ≤ Real.sqrt (gaussianIncrementVar η₀ P t 0) / φ t := fun n ↦ by
    obtain ⟨t, ht_pos, ht_lt, hdist⟩ := hfreq (min δ₀ (1 / ((n : ℝ) + 1))) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_lt
    have ht_mem : t ∈ Set.Ioc (0 : ℝ) δ :=
      ⟨ht_pos, ht_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hφ t ht_mem).le)] at hdist
    exact ⟨t, ht_pos, ht_lt, hdist⟩
  choose t ht_pos ht_lt hc_le using hex
  have ht_mem1 : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨(ht_pos n).le, (ht_lt n).le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have ht_memδ : ∀ n, t n ∈ Set.Ioc (0 : ℝ) δ := fun n ↦
    ⟨ht_pos n, (ht_lt n).le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have ht_tend : Tendsto t atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall fun n ↦ (ht_pos n).le)
        (Filter.Eventually.of_forall fun n ↦ (ht_lt n).le.trans (min_le_right _ _)))
      (Filter.Eventually.of_forall ht_pos)
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (gaussianIncrementVar η₀ P (t n) 0)
  have hσ_pos : ∀ n, 0 < σ n := fun n ↦ by
    have hφn := hφ (t n) (ht_memδ n)
    have hm := mul_le_mul_of_nonneg_right (hc_le n) hφn.le
    rw [div_mul_cancel₀ _ hφn.ne'] at hm
    exact lt_of_lt_of_le (mul_pos hc_pos hφn) hm
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (η₀ (t n) ω - η₀ 0 ω) / σ n
  have hZ_law : ∀ n, HasLaw (Z n) (gaussianReal 0 1) P := fun n ↦ by
    let tn : Set.Icc (0 : ℝ) 1 := ⟨t n, ht_mem1 n⟩
    let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    have hZ_eq : Z n = fun ω ↦ (σ n)⁻¹ * (η₀ (t n) ω - η₀ 0 ω) := by
      ext ω; simp [Z, div_eq_inv_mul]
    have hZ_gauss : HasGaussianLaw (Z n) P :=
      hZ_eq ▸ (hη₀_gauss.hasGaussianLaw_fun_sub (s := tn) (t := t0)).fun_smul (σ n)⁻¹
    have hZ_mean : ∫ ω, Z n ω ∂P = 0 := by
      change ∫ ω, (η₀ (t n) ω - η₀ 0 ω) / σ n ∂P = 0
      rw [integral_div, integral_sub (hη₀_gauss.hasGaussianLaw_eval tn).integrable
          (hη₀_gauss.hasGaussianLaw_eval t0).integrable,
        hη₀_mean _ tn.2, hη₀_mean _ t0.2, sub_zero, zero_div]
    have hZ_var : Var[Z n; P] = 1 := by
      have hvar_eq := hη₀_gauss.variance_sub_eq_gaussianIncrementVar (u := tn) (v := t0)
        (hη₀_mean _ tn.2) (hη₀_mean _ t0.2)
      have hvar : Var[fun ω ↦ η₀ (t n) ω - η₀ 0 ω; P] = gaussianIncrementVar η₀ P (t n) 0 := by
        change Var[(fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t.1) tn -
          (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t.1) t0; P] = _
        rw [hvar_eq, gaussianIncrementVar_apply, gaussianIncrementVar_apply]
      rw [hZ_eq, variance_const_mul, hvar, ← Real.sq_sqrt (gaussianIncrementVar_nonneg η₀ P _ 0),
        inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hσ_pos n).ne')]
    refine ⟨hZ_gauss.aemeasurable, ?_⟩
    have hmap := hZ_gauss.map_eq_gaussianReal
    change P.map (Z n) = gaussianReal (∫ ω, Z n ω ∂P) Var[Z n; P].toNNReal at hmap
    rwa [hZ_mean, hZ_var, Real.toNNReal_one] at hmap
  have hZ_ev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Z n ω ≤ 2 / c := by
    filter_upwards [h_loc] with ω hω
    have hlt2 : Filter.limsup (fun s ↦ (((η₀ s ω - η₀ 0 ω) / φ s : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) < (2 : EReal) := by rw [hω]; norm_num
    filter_upwards [ht_tend.eventually (eventually_le_of_limsup_coe_lt hlt2)] with n hn
    have hφn := hφ (t n) (ht_memδ n)
    have hc1 := mul_le_mul_of_nonneg_right (hc_le n) hφn.le
    rw [div_mul_cancel₀ _ hφn.ne'] at hc1
    have hφ_le : φ (t n) ≤ σ n / c := (le_div_iff₀ hc_pos).mpr (by linarith)
    refine (div_le_iff₀ (hσ_pos n)).mpr ?_
    calc η₀ (t n) ω - η₀ 0 ω
        ≤ 2 * φ (t n) := (div_le_iff₀ hφn).mp hn
      _ ≤ 2 * (σ n / c) := by linarith
      _ = (2 / c) * σ n := by ring
  exact absurd hZ_ev (not_ae_eventually_le_const_of_gaussianReal hZ_law (2 / c))

private lemma abs_covKernel_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |covKernel η₀ P 0 s - covKernel η₀ P 0 t| ≤
      Real.sqrt (covKernel η₀ P 0 0) * Real.sqrt (gaussianIncrementVar η₀ P s t) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hmem0 : MemLp (η₀ 0) 2 P := (hη₀_gauss.hasGaussianLaw_eval ⟨0, h0_mem⟩).memLp_two
  have hmems : MemLp (η₀ s) 2 P := (hη₀_gauss.hasGaussianLaw_eval ⟨s, hs⟩).memLp_two
  have hmemt : MemLp (η₀ t) 2 P := (hη₀_gauss.hasGaussianLaw_eval ⟨t, ht⟩).memLp_two
  have hcov_eq : covKernel η₀ P 0 s - covKernel η₀ P 0 t = ∫ ω, η₀ 0 ω * (η₀ s ω - η₀ t ω) ∂P := by
    rw [covKernel_apply, covKernel_apply, ← covariance_sub_right hmem0 hmems hmemt, covariance]
    have hmd : ∫ ω, (η₀ s ω - η₀ t ω) ∂P = 0 := by
      rw [integral_sub (hmems.integrable (by simp)) (hmemt.integrable (by simp)),
        hη₀_mean s hs, hη₀_mean t ht, sub_zero]
    change ∫ ω, (η₀ 0 ω - ∫ ω', η₀ 0 ω' ∂P) *
        ((η₀ s ω - η₀ t ω) - ∫ ω', (η₀ s ω' - η₀ t ω') ∂P) ∂P = _
    simp only [hη₀_mean 0 h0_mem, hmd, sub_zero]
  rw [hcov_eq]
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt hmem0 (hmems.sub hmemt)
  rwa [← covKernel_self_eq_integral_sq hmem0 (hη₀_mean 0 h0_mem),
    show ∫ ω, (η₀ s - η₀ t) ω ^ 2 ∂P = gaussianIncrementVar η₀ P s t from
      (gaussianIncrementVar_apply η₀ P s t).symm] at hcs

private lemma ae_localModulusMap_eq_one_of_map_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {δ : ℝ} {φ : ℝ → ℝ} (hδ : 0 < δ) (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    {X : Ω₁ → C(Set.Icc (0 : ℝ) 1, ℝ)} {Y : Ω₂ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hmap : P₁.map X = P₂.map Y) (hY : ∀ᵐ ω ∂P₂, localModulusMap φ (Y ω) = 1) :
    ∀ᵐ ω ∂P₁, localModulusMap φ (X ω) = 1 := by
  have hF := measurable_localModulusMap hδ hφ
  refine ae_iff.mpr ?_
  rw [show {a | localModulusMap φ (X a) ≠ 1} = (localModulusMap φ ∘ X) ⁻¹' {(1 : EReal)}ᶜ from rfl,
    ← Measure.map_apply (hF.comp hX_meas) (measurableSet_singleton (1 : EReal)).compl,
    ← Measure.map_map hF hX_meas, hmap, Measure.map_map hF hY_meas,
    Measure.map_apply (hF.comp hY_meas) (measurableSet_singleton (1 : EReal)).compl]
  exact ae_iff.mp hY

/-- Transfer of almost sure local modulus `1` under equality of `[0, 1]`-path laws. -/
theorem ae_localModulus_eq_one_of_path_map_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {δ : ℝ} {φ : ℝ → ℝ} (hδ : 0 < δ) (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    {f : ℝ → Ω₁ → ℝ} {g : ℝ → Ω₂ → ℝ}
    (hf_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (f t))
    (hg_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (g t))
    (hf_cont : ∀ ω, ContinuousOn (fun t ↦ f t ω) (Set.Icc (0 : ℝ) 1))
    (hg_cont : ∀ ω, ContinuousOn (fun t ↦ g t ω) (Set.Icc (0 : ℝ) 1))
    (hmap : P₁.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ f t.1 ω) =
      P₂.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ g t.1 ω))
    (hg_loc : ∀ᵐ ω ∂P₂,
      Filter.limsup (fun t ↦ (((g t ω - g 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1) :
    ∀ᵐ ω ∂P₁,
      Filter.limsup (fun t ↦ (((f t ω - f 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1 := by
  let X : Ω₁ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ f t ω) (hf_cont ω)
  let Y : Ω₂ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ g t ω) (hg_cont ω)
  have hX_meas : Measurable X := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simp only [X, pathToCMap_apply]; exact hf_meas t.1 t.2
  have hY_meas : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simp only [Y, pathToCMap_apply]; exact hg_meas t.1 t.2
  let Q := P₁.prod P₂
  have hev_eq : Q.map (fun p (t : Set.Icc (0 : ℝ) 1) ↦ X p.1 t) =
      Q.map (fun p (t : Set.Icc (0 : ℝ) 1) ↦ Y p.2 t) := by
    have hm_f : Measurable (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ f t.1 ω) :=
      measurable_pi_iff.mpr fun t ↦ hf_meas t.1 t.2
    have hm_g : Measurable (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ g t.1 ω) :=
      measurable_pi_iff.mpr fun t ↦ hg_meas t.1 t.2
    rw [show (fun p (t : Set.Icc (0 : ℝ) 1) ↦ X p.1 t) =
        (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ f t.1 ω) ∘ Prod.fst from
          funext₂ fun p t ↦ by simp only [Function.comp_apply, X, pathToCMap_apply],
      show (fun p (t : Set.Icc (0 : ℝ) 1) ↦ Y p.2 t) =
        (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ g t.1 ω) ∘ Prod.snd from
          funext₂ fun p t ↦ by simp only [Function.comp_apply, Y, pathToCMap_apply],
      ← Measure.map_map hm_f measurable_fst, ← Measure.map_map hm_g measurable_snd]
    simpa only [Q, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul] using hmap
  have hQ_map : Q.map (X ∘ Prod.fst) = Q.map (Y ∘ Prod.snd) :=
    map_continuousMap_eq_of_map_eval_eq
      (fun t ↦ by
        have heq : (fun p : Ω₁ × Ω₂ ↦ (X ∘ Prod.fst) p t) = fun p ↦ f t.1 p.1 := by
          ext p; simp only [Function.comp_apply, X, pathToCMap_apply]
        rw [heq]; exact (hf_meas t.1 t.2).comp measurable_fst)
      (fun t ↦ by
        have heq : (fun p : Ω₁ × Ω₂ ↦ (Y ∘ Prod.snd) p t) = fun p ↦ g t.1 p.2 := by
          ext p; simp only [Function.comp_apply, Y, pathToCMap_apply]
        rw [heq]; exact (hg_meas t.1 t.2).comp measurable_snd)
      hev_eq
  have hC_map : P₁.map X = P₂.map Y := by
    rw [← Measure.map_map hX_meas measurable_fst,
      ← Measure.map_map hY_meas measurable_snd] at hQ_map
    simpa only [Q, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul] using hQ_map
  have hY_ae : ∀ᵐ ω ∂P₂, localModulusMap φ (Y ω) = 1 :=
    hg_loc.mono fun ω hω ↦ (localModulusMap_pathToCMap φ _ _).trans hω
  exact (ae_localModulusMap_eq_one_of_map_eq hδ hφ hX_meas hY_meas hC_map hY_ae).mono fun ω hω ↦
    (localModulusMap_pathToCMap φ _ _).symm.trans hω

/-- `(2.30mm)`: under `(rev.1wq)` and `0 < covKernel η₀ P 0 0`,
`|U(0, 0) - U(0, t)| / (U(0, 0) * φ t) → 0` as `t → 0⁺`. -/
theorem tendsto_covKernel_sub_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {δ : ℝ} {φ : ℝ → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hU0 : 0 < covKernel η₀ P 0 0)
    (hδ : 0 < δ) (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    (h_loc : ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1) :
    Tendsto
      (fun t ↦ |covKernel η₀ P 0 0 - covKernel η₀ P 0 t| / (covKernel η₀ P 0 0 * φ t))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  have hc212 := tendsto_sqrt_gaussianIncrementVar_div hη₀_gauss hη₀_mean hδ hφ h_loc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_div] using hc212.div_const (Real.sqrt (covKernel η₀ P 0 0))) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
    exact div_nonneg (abs_nonneg _) (mul_pos hU0 (hφ t ht)).le
  · filter_upwards [Ioc_mem_nhdsGT (lt_min hδ zero_lt_one)] with t ht
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans (min_le_right _ _)⟩
    have htδ : t ∈ Set.Ioc (0 : ℝ) δ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have hcs := abs_covKernel_sub_le hη₀_gauss hη₀_mean (Set.left_mem_Icc.mpr zero_le_one) ht1
    rw [gaussianIncrementVar_symm, mul_comm] at hcs
    have hdiv_eq : (Real.sqrt (gaussianIncrementVar η₀ P t 0) * Real.sqrt (covKernel η₀ P 0 0)) /
        (covKernel η₀ P 0 0 * φ t) =
        (Real.sqrt (gaussianIncrementVar η₀ P t 0) / φ t) / Real.sqrt (covKernel η₀ P 0 0) := by
      conv_lhs => enter [2, 1]; rw [← Real.mul_self_sqrt hU0.le]
      field_simp [(Real.sqrt_pos.mpr hU0).ne', (hφ t htδ).ne']
    calc |covKernel η₀ P 0 0 - covKernel η₀ P 0 t| / (covKernel η₀ P 0 0 * φ t)
        ≤ (Real.sqrt (gaussianIncrementVar η₀ P t 0) * Real.sqrt (covKernel η₀ P 0 0)) /
            (covKernel η₀ P 0 0 * φ t) :=
          div_le_div_of_nonneg_right hcs (mul_pos hU0 (hφ t htδ)).le
      _ = (Real.sqrt (gaussianIncrementVar η₀ P t 0) / φ t) /
            Real.sqrt (covKernel η₀ P 0 0) := hdiv_eq

private lemma neg_process_continuousMap_hasSameLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℝ → Ω → ℝ}
    (hη_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P)
    (hη_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0)
    (hη_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η t))
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1)) :
    P.map (fun ω ↦ pathToCMap (fun t ↦ -η t ω) (hη_cont ω).neg) =
      P.map (fun ω ↦ pathToCMap (fun t ↦ η t ω) (hη_cont ω)) := by
  let neg_η : Set.Icc (0 : ℝ) 1 → Ω → ℝ := fun t ω ↦ -η t.1 ω
  have hneg_gauss : IsGaussianProcess neg_η P :=
    hη_gauss.of_isGaussianProcess fun t ↦ ⟨{t},
      { toFun := fun x ↦ -x ⟨t, by simp⟩
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp }, fun _ ↦ rfl⟩
  have hneg_meas : ∀ t : Set.Icc (0 : ℝ) 1, Measurable (neg_η t) := fun t ↦ (hη_meas t.1 t.2).neg
  have hpos_meas : ∀ t : Set.Icc (0 : ℝ) 1, Measurable (fun ω ↦ η t.1 ω) := fun t ↦ hη_meas t.1 t.2
  have hneg_mean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, neg_η t ω ∂P = 0 := fun t ↦ by
    dsimp [neg_η]; rw [integral_neg, hη_mean t.1 t.2, neg_zero]
  have hneg_cov : ∀ s t : Set.Icc (0 : ℝ) 1,
      cov[neg_η s, neg_η t; P] = cov[fun ω ↦ η s.1 ω, fun ω ↦ η t.1 ω; P] := fun s t ↦ by
    change cov[-(fun ω ↦ η s.1 ω), -(fun ω ↦ η t.1 ω); P] = _
    rw [covariance_neg_left, covariance_neg_right, neg_neg]
  obtain ⟨_, hlaw_neg⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    hneg_meas hneg_gauss hneg_mean hneg_cov
  obtain ⟨_, hlaw_pos⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    hpos_meas hη_gauss (fun t ↦ hη_mean t.1 t.2) (fun _ _ ↦ rfl)
  refine map_continuousMap_eq_of_map_eval_eq (fun t ↦ ?_) (fun t ↦ ?_) ?_
  · simp only [pathToCMap_apply]; exact hneg_meas t
  · simp only [pathToCMap_apply]; exact hpos_meas t
  · simp only [pathToCMap_apply]; rw [hlaw_neg, hlaw_pos]

/-- `(rev.1wqb)` and modulus-absolute symmetry: for a centered continuous Gaussian process `η₀`
satisfying `(rev.1wq)`, we have `liminf_{t → 0⁺} (η₀ t - η₀ 0) / φ t = -1` a.s. and
`limsup_{t → 0⁺} |η₀ t - η₀ 0| / φ t = 1` a.s. -/
theorem liminf_localModulus_eq_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {δ : ℝ} {φ : ℝ → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hδ : 0 < δ) (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    (h_loc : ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1) :
    (∀ᵐ ω ∂P,
      Filter.liminf (fun t ↦ (((η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = -1) ∧
    (∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((|η₀ t ω - η₀ 0 ω| / φ t : ℝ) : EReal)))
        (nhdsWithin 0 (Set.Ioi 0)) = 1) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  let Xpos : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ η₀ t ω) (hη₀_cont ω)
  let Xneg : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun ω ↦ pathToCMap (fun t ↦ -η₀ t ω) (hη₀_cont ω).neg
  have hXpos_meas : Measurable Xpos := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simp only [Xpos, pathToCMap_apply]; exact hη₀_meas t.1 t.2
  have hXneg_meas : Measurable Xneg := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simp only [Xneg, pathToCMap_apply]; exact (hη₀_meas t.1 t.2).neg
  have hpos_ae : ∀ᵐ ω ∂P, localModulusMap φ (Xpos ω) = 1 :=
    h_loc.mono fun _ hω ↦ (localModulusMap_pathToCMap φ _ _).trans hω
  have hneg_ae : ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((-(η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal)))
        (nhdsWithin 0 (Set.Ioi 0)) = 1 := by
    have hneg_map := neg_process_continuousMap_hasSameLaw hη₀_gauss hη₀_mean hη₀_meas hη₀_cont
    filter_upwards [ae_localModulusMap_eq_one_of_map_eq hδ hφ hXneg_meas hXpos_meas
      hneg_map hpos_ae] with ω hω
    rw [localModulusMap_pathToCMap] at hω
    rwa [show (fun t ↦ ((((-η₀ t ω - -η₀ 0 ω) / φ t : ℝ) : EReal))) =
        fun t ↦ (((-(η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal)) from
      funext fun t ↦ congrArg ((↑) : ℝ → EReal) (by ring)] at hω
  refine ⟨?_, ?_⟩
  · filter_upwards [hneg_ae] with ω hω
    rw [ereal_liminf_eq_neg_limsup_neg,
      show (fun t ↦ (((-((η₀ t ω - η₀ 0 ω) / φ t) : ℝ) : EReal))) =
        fun t ↦ (((-(η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal)) from
        funext fun t ↦ congrArg ((↑) : ℝ → EReal) (by ring), hω]
  · filter_upwards [h_loc, hneg_ae] with ω hω_pos hω_neg
    refine le_antisymm (ereal_le_of_forall_add_pos fun ε hε ↦ ?_) ?_
    · have hlt1 : Filter.limsup (fun t ↦ (((η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal))
          (nhdsWithin 0 (Set.Ioi 0)) < ((1 + ε : ℝ) : EReal) := by
        rw [hω_pos, ← EReal.coe_one, EReal.coe_lt_coe_iff]; linarith
      have hlt2 : Filter.limsup (fun t ↦ (((-(η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal)))
          (nhdsWithin 0 (Set.Ioi 0)) < ((1 + ε : ℝ) : EReal) := by
        rw [hω_neg, ← EReal.coe_one, EReal.coe_lt_coe_iff]; linarith
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_le_of_limsup_coe_lt hlt1,
        eventually_le_of_limsup_coe_lt hlt2, Ioc_mem_nhdsGT hδ] with t ht1 ht2 htδ
      rw [div_le_iff₀ (hφ t htδ)] at ht1 ht2
      rw [EReal.coe_le_coe_iff, div_le_iff₀ (hφ t htδ)]
      exact abs_le.mpr ⟨by linarith, ht1⟩
    · rw [← hω_pos]
      refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [Ioc_mem_nhdsGT hδ] with t htδ
      exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (le_abs_self _) (hφ t htδ).le)

private lemma tendsto_sq_sub_div_zero {δ : ℝ} {φ f : ℝ → ℝ}
    (hδ : 0 < δ) (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (habs : Filter.limsup (fun t ↦ (((|f t - f 0| / φ t : ℝ) : EReal)))
      (nhdsWithin 0 (Set.Ioi 0)) = 1) :
    Tendsto (fun t ↦ (f t - f 0) ^ 2 / φ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hev_le := eventually_le_of_limsup_coe_lt
    (by rw [habs]; norm_num : Filter.limsup (fun t ↦ (((|f t - f 0| / φ t : ℝ) : EReal)))
      (nhdsWithin 0 (Set.Ioi 0)) < (2 : EReal))
  have hcont0 : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (f 0)) :=
    (hf_cont.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht; exact ⟨ht.1.le, ht.2⟩))
  have habs0 : Tendsto (fun t ↦ 2 * |f t - f 0|) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_abs.tendsto (0 : ℝ)).comp (by simpa using hcont0.sub_const (f 0))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds habs0 ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT hδ] with t ht; exact div_nonneg (sq_nonneg _) (hφ t ht).le
  · filter_upwards [hev_le, Ioc_mem_nhdsGT hδ] with t ht_bd _
    calc (f t - f 0) ^ 2 / φ t
        = (|f t - f 0| / φ t) * |f t - f 0| := by rw [← sq_abs (f t - f 0)]; ring
      _ ≤ 2 * |f t - f 0| := mul_le_mul_of_nonneg_right ht_bd (abs_nonneg _)

/-- `(5.8mm)`: for independent continuous Gaussian copies `η` of `η₀`,
`(∑ i : Fin k, (η i t - η i 0)^2) / φ t → 0` as `t → 0⁺` almost surely. -/
theorem tendsto_sum_sq_sub_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {η₀ : ℝ → Ω → ℝ} {η : Fin k → ℝ → Ω → ℝ} {δ : ℝ} {φ : ℝ → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hδ : 0 < δ) (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    (h_loc : ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t ↦ (∑ i : Fin k, (η i t ω - η i 0 ω) ^ 2) / φ t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  obtain ⟨hη_gauss, -, hη_meas, hη_cont, hη_law⟩ :=
    (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have hi_abs : ∀ i : Fin k, ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((|η i t ω - η i 0 ω| / φ t : ℝ) : EReal)))
        (nhdsWithin 0 (Set.Ioi 0)) = 1 := fun i ↦
    (liminf_localModulus_eq_neg_one (hη_gauss i)
      (copy_stats_of_map_eval_eq hη₀_meas (hη_meas i) hη₀_mean (hη_law i)).1
      (hη_meas i) (hη_cont i) hδ hφ
      (ae_localModulus_eq_one_of_path_map_eq hδ hφ (hη_meas i) hη₀_meas
        (hη_cont i) hη₀_cont (hη_law i) h_loc)).2
  filter_upwards [ae_all_iff.mpr hi_abs] with ω hω
  refine (tendsto_finset_sum_zero Finset.univ fun i _ ↦
    tendsto_sq_sub_div_zero hδ hφ (hη_cont i ω) (hω i)).congr fun t ↦ ?_
  rw [Finset.sum_div]

/-- `(rev.2ff)`: direct proof of Theorem 1.1 in the `k = 1` case via the factorization
`η(t)^2 - η(0)^2 = (η(t) - η(0))(η(t) + η(0))` and symmetry `(rev.1wqb)`. -/
theorem localModulus_chiSquare_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ → Ω → ℝ} {δ : ℝ} {φ : ℝ → ℝ}
    (hη_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P)
    (hη_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0)
    (hη_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η t))
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1))
    (hδ : 0 < δ) (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    (h_loc : ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((η t ω - η 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ ((((η t ω) ^ 2 - (η 0 ω) ^ 2) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) =
        (((2 * max (η 0 ω) (-(η 0 ω)) : ℝ) : EReal)) := by
  have : IsProbabilityMeasure P := hη_gauss.isProbabilityMeasure
  have hsymm := liminf_localModulus_eq_neg_one hη_gauss hη_mean hη_meas hη_cont hδ hφ h_loc
  filter_upwards [h_loc, hsymm.1, hsymm.2] with ω hpos hneg habs
  have hdecomp : ∀ t, ((η t ω) ^ 2 - (η 0 ω) ^ 2) / φ t =
      (2 * η 0 ω) * ((η t ω - η 0 ω) / φ t) + (η t ω - η 0 ω) ^ 2 / φ t := fun t ↦ by ring
  have heq_lim : Filter.limsup (fun t ↦ ((((η t ω) ^ 2 - (η 0 ω) ^ 2) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) =
      Filter.limsup (fun t ↦ ((((2 * η 0 ω) * ((η t ω - η 0 ω) / φ t) : ℝ) : EReal)))
        (nhdsWithin 0 (Set.Ioi 0)) := by
    simp_rw [hdecomp]
    exact ereal_limsup_add_zero (tendsto_sq_sub_div_zero hδ hφ (hη_cont ω) habs)
  rw [heq_lim]
  rcases lt_trichotomy (η 0 ω) 0 with hneg0 | hzero0 | hpos0
  · have hneg_lim : Filter.limsup (fun t ↦ (((-((η t ω - η 0 ω) / φ t) : ℝ) : EReal)))
        (nhdsWithin 0 (Set.Ioi 0)) = 1 := by
      have h1 := hneg
      rw [ereal_liminf_eq_neg_limsup_neg] at h1
      exact neg_inj.mp (by simpa using h1)
    simp_rw [show ∀ t, (2 * η 0 ω) * ((η t ω - η 0 ω) / φ t) =
        (-(2 * η 0 ω)) * (-((η t ω - η 0 ω) / φ t)) from fun _ ↦ by ring]
    rw [ereal_limsup_mul_pos_eq (by linarith) hneg_lim, mul_one, max_eq_right (by linarith)]
    congr 1; ring
  · simp [hzero0]
  · rw [ereal_limsup_mul_pos_eq (by linarith) hpos, mul_one, max_eq_left (by linarith)]

/-! ### 4. Conditional Residual Decomposition `(2.10mm)` and Theorem 1.1 (`(rev.2qq)`) -/

/-- Continuity of `t ↦ covKernel η₀ P 0 t` on `[0, 1]` from sample-path continuity of `η₀`. -/
theorem continuousOn_covKernel_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t ↦ covKernel η₀ P 0 t) (Set.Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  have hinc := hη₀_gauss.continuous_gaussianIncrementVar_of_continuousOn hη₀_mean hη₀_cont
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let U0 := covKernel η₀ P 0 0
  let C : ℝ := Real.sqrt U0 + 1
  have hC_pos : 0 < C := by positivity
  have hcomp_t0 : Tendsto (fun t ↦ gaussianIncrementVar η₀ P t t₀)
      (nhdsWithin t₀ (Set.Icc (0 : ℝ) 1)) (𝓝 0) := by
    conv_rhs => rw [← gaussianIncrementVar_self η₀ P t₀]
    exact (hinc (t₀, t₀) ⟨ht₀, ht₀⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (continuous_id.prodMk continuous_const) t₀).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ ht ↦ ⟨ht, ht₀⟩)))
  obtain ⟨U, hU_open, ht₀U, hU_sub⟩ := mem_nhdsWithin.mp
    (hcomp_t0.eventually (Iio_mem_nhds (sq_pos_of_pos (div_pos hε hC_pos))))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀U
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have hsqrt_lt : Real.sqrt (gaussianIncrementVar η₀ P t t₀) < ε / C :=
    (Real.sqrt_lt' (div_pos hε hC_pos)).mpr (hU_sub ⟨hball hdist, ht⟩)
  calc dist (covKernel η₀ P 0 t) (covKernel η₀ P 0 t₀)
      = |covKernel η₀ P 0 t - covKernel η₀ P 0 t₀| := Real.dist_eq _ _
    _ ≤ Real.sqrt U0 * Real.sqrt (gaussianIncrementVar η₀ P t t₀) :=
        abs_covKernel_sub_le hη₀_gauss hη₀_mean ht ht₀
    _ ≤ C * Real.sqrt (gaussianIncrementVar η₀ P t t₀) := by
        gcongr; exact le_add_of_nonneg_right zero_le_one
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hsqrt_lt hC_pos
    _ = ε := mul_div_cancel₀ _ hC_pos.ne'

/-- Sample-path continuity of the conditional residual `η₁ t - (U(0, t) / U(0, 0)) * η₁ 0`
on `[0, 1]`. -/
theorem residual_continuousOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ η₁ : ℝ → Ω → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hη₁_cont : ∀ ω, ContinuousOn (fun t ↦ η₁ t ω) (Set.Icc (0 : ℝ) 1)) :
    ∀ ω, ContinuousOn (fun t ↦ η₁ t ω - (covKernel η₀ P 0 t / covKernel η₀ P 0 0) * η₁ 0 ω)
      (Set.Icc (0 : ℝ) 1) := fun ω ↦
  (hη₁_cont ω).sub
    (((continuousOn_covKernel_zero hη₀_gauss hη₀_mean hη₀_cont).div_const _).mul continuousOn_const)

private lemma indepFun_residual_coord_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {η₀ : ℝ → Ω → ℝ} {η : Fin k → ℝ → Ω → ℝ}
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hU0 : 0 < covKernel η₀ P 0 0)
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η) :
    let T := Set.Icc (0 : ℝ) 1
    let ξ : Fin k → ℝ → Ω → ℝ :=
      fun i t ω ↦ η i t ω - (covKernel η₀ P 0 t / covKernel η₀ P 0 0) * η i 0 ω
    IndepFun (fun ω (i : Fin k) (t : T) ↦ ξ i t.1 ω) (fun ω (i : Fin k) ↦ η i 0 ω) P := by
  intro T ξ
  obtain ⟨hη_gauss, hη_indep, hη_meas, -, hη_law⟩ :=
    (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have : IsProbabilityMeasure P := hη_indep.isProbabilityMeasure
  have h0_mem : (0 : ℝ) ∈ T := Set.left_mem_Icc.mpr zero_le_one
  let t₀ : T := ⟨0, h0_mem⟩
  let X' : Ω → Fin k → T → ℝ := fun ω i t ↦ ξ i t.1 ω
  have hξ_meas : ∀ (i : Fin k) (t : T), Measurable (ξ i t.1) := fun i t ↦
    (hη_meas i t.1 t.2).sub (measurable_const.mul (hη_meas i 0 h0_mem))
  have hZ'_meas : Measurable (fun ω (i : Fin k) ↦ η i 0 ω) :=
    measurable_pi_iff.mpr fun i ↦ hη_meas i 0 h0_mem
  rw [IndepFun_iff_Indep]
  let m : Finset (Fin k × T) → MeasurableSpace Ω := fun I ↦
    MeasurableSpace.comap (fun ω (p : I) ↦ X' ω p.1.1 p.1.2) inferInstance
  have hm_mono : ∀ {J₁ J₂ : Finset (Fin k × T)}, J₁ ⊆ J₂ → m J₁ ≤ m J₂ := fun {J₁ J₂} hsub ↦ by
    change MeasurableSpace.comap
        ((fun (x : J₂ → ℝ) (p : J₁) ↦ x ⟨p.1, hsub p.2⟩) ∘ fun ω p ↦ X' ω p.1.1 p.1.2)
        inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comap_le
  have hm_eq : MeasurableSpace.comap X' inferInstance = ⨆ I : Finset (Fin k × T), m I := by
    refine le_antisymm ?_ (iSup_le fun I ↦ ?_)
    · change MeasurableSpace.comap X' MeasurableSpace.pi ≤ _
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun i ↦ ?_
      rw [MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun t ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have hcomp : ((fun b : T → ℝ ↦ b t) ∘ (fun b : Fin k → T → ℝ ↦ b i) ∘ X') =
          (fun x : ({(i, t)} : Finset (Fin k × T)) → ℝ ↦ x ⟨(i, t), by simp⟩) ∘
            (fun ω p ↦ X' ω p.1.1 p.1.2) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le).trans (le_iSup m {(i, t)})
    · change MeasurableSpace.comap
          ((fun (f : Fin k → T → ℝ) (p : I) ↦ f p.1.1 p.1.2) ∘ X') inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)).comap_le
  rw [hm_eq]
  refine indep_iSup_of_directed_le (fun I ↦ ?_)
    (fun I ↦ (measurable_pi_iff.mpr fun (p : I) ↦ hξ_meas p.1.1 p.1.2).comap_le)
    hZ'_meas.comap_le (fun I₁ I₂ ↦ by classical exact ⟨I₁ ∪ I₂,
      hm_mono Finset.subset_union_left, hm_mono Finset.subset_union_right⟩)
  rw [← IndepFun_iff_Indep]
  refine HasGaussianLaw.indepFun_of_covariance_eval (X := fun (p : I) ω ↦ ξ p.1.1 p.1.2.1 ω)
    (Y := fun (j : Fin k) ω ↦ η j 0 ω) ?_ ?_
  · have hη_joint : IsGaussianProcess (fun (p : Fin k × T) ω ↦ η p.1 p.2.1 ω) P :=
      IsGaussianProcess.iIndepFun_of_indepFun hη_gauss hη_indep
    let J : Finset (Fin k × T) := I ∪ Finset.univ.image (fun j : Fin k ↦ (j, t₀))
    let L : (J → ℝ) →L[ℝ] ((I → ℝ) × (Fin k → ℝ)) :=
      { toFun := fun x ↦
          (fun p : I ↦ x ⟨p.1, Finset.mem_union_left _ p.2⟩ -
              (covKernel η₀ P 0 p.1.2.1 / covKernel η₀ P 0 0) *
                x ⟨(p.1.1, t₀), Finset.mem_union_right _ (by simp)⟩,
            fun j : Fin k ↦ x ⟨(j, t₀), Finset.mem_union_right _ (by simp)⟩)
        map_add' := fun _ _ ↦ by ext p <;> simp; ring
        map_smul' := fun _ _ ↦ by ext p <;> simp; ring
        cont := by fun_prop }
    exact (hη_joint.hasGaussianLaw J).map L
  · intro p j
    let i := p.1.1; let t := p.1.2
    by_cases hij : i = j
    · subst hij
      have hstats := copy_stats_of_map_eval_eq hη₀_meas (hη_meas i) hη₀_mean (hη_law i)
      have hcov_t0 : cov[η i t.1, η i 0; P] = covKernel η₀ P 0 t.1 := by
        rw [← covKernel_apply, covKernel_symm]; exact hstats.2.1 0 h0_mem t.1 t.2
      have hcov_00 : cov[η i 0, η i 0; P] = covKernel η₀ P 0 0 := by
        rw [← covKernel_apply]; exact hstats.2.1 0 h0_mem 0 h0_mem
      change cov[fun ω ↦ η i t.1 ω - (covKernel η₀ P 0 t.1 / covKernel η₀ P 0 0) * η i 0 ω,
          η i 0; P] = 0
      rw [covariance_fun_sub_left ((hη_gauss i).hasGaussianLaw_eval t).memLp_two
          (((hη_gauss i).hasGaussianLaw_eval t₀).memLp_two.const_mul _)
          ((hη_gauss i).hasGaussianLaw_eval t₀).memLp_two,
        covariance_const_mul_left, hcov_t0, hcov_00, div_mul_cancel₀ _ hU0.ne', sub_self]
    · have hind_rv : IndepFun (ξ i t.1) (η j 0) P := (hη_indep.indepFun hij).comp
        ((measurable_pi_apply t).sub (measurable_const.mul (measurable_pi_apply t₀)))
        (measurable_pi_apply t₀)
      exact hind_rv.covariance_eq_zero
        ((((hη_gauss i).hasGaussianLaw_eval t).memLp_two).sub
          (((hη_gauss i).hasGaussianLaw_eval t₀).memLp_two.const_mul _))
        ((hη_gauss j).hasGaussianLaw_eval t₀).memLp_two

/-- `(2.10mm)`: path-space rotational invariance of the conditional residual process
`ξ i t = η i t - (U(0, t) / U(0, 0)) * η i 0` projected along `η(0) / ‖η(0)‖₂`. -/
theorem projectedProcess_continuousMap_hasSameLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (hk : 1 ≤ k) {η₀ : ℝ → Ω → ℝ} {η : Fin k → ℝ → Ω → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hU0 : 0 < covKernel η₀ P 0 0)
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η) :
    let ξ₀ : ℝ → Ω → ℝ :=
      fun t ω ↦ η₀ t ω - (covKernel η₀ P 0 t / covKernel η₀ P 0 0) * η₀ 0 ω
    let ξ : Fin k → ℝ → Ω → ℝ :=
      fun i t ω ↦ η i t ω - (covKernel η₀ P 0 t / covKernel η₀ P 0 0) * η i 0 ω
    let hξ₀_cont : ∀ ω, ContinuousOn (fun t ↦ ξ₀ t ω) (Set.Icc (0 : ℝ) 1) :=
      residual_continuousOn hη₀_gauss hη₀_mean hη₀_cont hη₀_cont
    let hξ_cont : ∀ i ω, ContinuousOn (fun t ↦ ξ i t ω) (Set.Icc (0 : ℝ) 1) :=
      fun i ↦ residual_continuousOn hη₀_gauss hη₀_mean hη₀_cont
        (((areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies).2.2.2.1 i)
    P.map (fun ω ↦ ∑ i : Fin k,
        (η i 0 ω / Real.sqrt (∑ j : Fin k, (η j 0 ω) ^ 2)) •
          pathToCMap (fun t ↦ ξ i t ω) (hξ_cont i ω)) =
      P.map (fun ω ↦ pathToCMap (fun t ↦ ξ₀ t ω) (hξ₀_cont ω)) := by
  intro ξ₀ ξ hξ₀_cont hξ_cont
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  obtain ⟨hη_gauss, hη_indep, hη_meas, -, hη_law⟩ :=
    (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, h0_mem⟩
  let Φ : (Set.Icc (0 : ℝ) 1 → ℝ) → (Set.Icc (0 : ℝ) 1 → ℝ) :=
    fun f t ↦ f t - (covKernel η₀ P 0 t.1 / covKernel η₀ P 0 0) * f t₀
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun t ↦
    (measurable_pi_apply t).sub (measurable_const.mul (measurable_pi_apply t₀))
  have hξ_gp : ∀ (f : ℝ → Ω → ℝ), IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ f t) P →
      IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) 1) (ω : Ω) ↦
        f t.1 ω - (covKernel η₀ P 0 t.1 / covKernel η₀ P 0 0) * f 0 ω) P := fun f hf ↦
    hf.of_isGaussianProcess fun t ↦ ⟨{t, t₀},
      { toFun := fun x ↦ x ⟨t, by simp⟩ -
            (covKernel η₀ P 0 t.1 / covKernel η₀ P 0 0) * x ⟨t₀, by simp⟩
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp; ring }, fun _ ↦ rfl⟩
  have hξ₀_mean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, ξ₀ t.1 ω ∂P = 0 := fun t ↦ by
    dsimp [ξ₀]
    rw [integral_sub (hη₀_gauss.hasGaussianLaw_eval t).integrable
        ((hη₀_gauss.hasGaussianLaw_eval t₀).integrable.const_mul _),
      integral_const_mul, hη₀_mean t.1 t.2, hη₀_mean 0 h0_mem, mul_zero, sub_zero]
  have hξ₀_meas : ∀ t : Set.Icc (0 : ℝ) 1, Measurable (fun ω ↦ ξ₀ t.1 ω) := fun t ↦
    (hη₀_meas t.1 t.2).sub (measurable_const.mul (hη₀_meas 0 h0_mem))
  have hξ_meas : ∀ (i : Fin k) (t : Set.Icc (0 : ℝ) 1), Measurable (fun ω ↦ ξ i t.1 ω) :=
    fun i t ↦ (hη_meas i t.1 t.2).sub (measurable_const.mul (hη_meas i 0 h0_mem))
  have hξ_law : ∀ i : Fin k,
      P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ ξ i t.1 ω) =
        P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ ξ₀ t.1 ω) := fun i ↦ by
    have hm_i : Measurable (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η i t.1 ω) :=
      measurable_pi_iff.mpr fun t ↦ hη_meas i t.1 t.2
    have hm_0 : Measurable (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω) :=
      measurable_pi_iff.mpr fun t ↦ hη₀_meas t.1 t.2
    rw [show (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ ξ i t.1 ω) = Φ ∘ (fun ω t ↦ η i t.1 ω) from rfl,
      show (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ ξ₀ t.1 ω) = Φ ∘ (fun ω t ↦ η₀ t.1 ω) from rfl,
      ← Measure.map_map hΦ_meas hm_i, ← Measure.map_map hΦ_meas hm_0, hη_law i]
  let X : Fin k → Ω → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun i ω ↦ pathToCMap (fun t ↦ ξ i t ω) (hξ_cont i ω)
  have hX_eval_indep : IndepFun (fun ω (i : Fin k) (t : Set.Icc (0 : ℝ) 1) ↦ X i ω t)
      (fun ω (i : Fin k) ↦ η i 0 ω) P := by
    rw [show (fun ω (i : Fin k) (t : Set.Icc (0 : ℝ) 1) ↦ X i ω t) = fun ω i t ↦ ξ i t.1 ω
      from by ext ω i t; exact pathToCMap_apply _ _ t]
    exact indepFun_residual_coord_zero hη₀_meas hη₀_mean hU0 h_copies
  have h_unit : ∀ v : Fin k → ℝ, ∑ i : Fin k, v i ^ 2 = 1 →
      P.map (fun ω ↦ id (∑ i : Fin k, v i • X i ω)) =
        P.map (fun ω ↦ pathToCMap (fun t ↦ ξ₀ t ω) (hξ₀_cont ω)) := fun v hv ↦ by
    have hX_mk : ∀ i ω,
        X i ω = ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ ξ i t.1 ω, (hξ_cont i ω).domRestrict⟩ :=
      fun i ω ↦ by ext t; exact pathToCMap_apply _ _ t
    have hX0_mk : ∀ ω, pathToCMap (fun t ↦ ξ₀ t ω) (hξ₀_cont ω) =
        ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ ξ₀ t.1 ω, (hξ₀_cont ω).domRestrict⟩ :=
      fun ω ↦ by ext t; exact pathToCMap_apply _ _ t
    simp_rw [id_eq, hX_mk, hX0_mk]
    exact IsGaussianProcess.orth_linearComb_continuousMap_hasSameLaw
      (fun i ↦ hξ_gp (η i) (hη_gauss i)) (hη_indep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ_meas))
      hξ_meas (fun i ω ↦ (hξ_cont i ω).domRestrict) (hξ_gp η₀ hη₀_gauss) hξ₀_meas
      (fun ω ↦ (hξ₀_cont ω).domRestrict) hξ_law hξ₀_mean hv
  simpa only [id_eq] using IndepFun.unitVector_inner_continuousMap_hasSameLaw
    (fun i (t : Set.Icc (0 : ℝ) 1) ↦ by
      rw [show (fun ω ↦ X i ω t) = fun ω ↦ ξ i t.1 ω from funext fun ω ↦ pathToCMap_apply _ _ t]
      exact hξ_meas i t)
    (fun i ↦ hη_meas i 0 h0_mem) (IndepFun.of_continuousMap_eval hX_eval_indep)
    (measure_all_zero_eq_zero_of_areIndependentCopiesOnIcc hk hη₀_meas hη₀_mean hU0 h_copies)
    measurable_id h_unit

/-- **Theorem 1.1 (`theo-1.3m`, `(rev.2qq)`)**: Local modulus of continuity of chi-square
processes of arbitrary order `k ≥ 1`. -/
theorem localModulus_chiSquare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {η₀ : ℝ → Ω → ℝ} {η : Fin k → ℝ → Ω → ℝ} {δ : ℝ} {φ : ℝ → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hU0 : 0 < covKernel η₀ P 0 0)
    (hδ : 0 < δ)
    (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t)
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    (h_loc : ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1) :
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun t ↦ (((chiSquareProcess k η t ω - chiSquareProcess k η 0 ω) / φ t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) =
        (((2 * Real.sqrt (chiSquareProcess k η 0 ω) : ℝ) : EReal)) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  obtain ⟨-, -, hη_meas, hη_cont, -⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have h58 := tendsto_sum_sq_sub_div hη₀_gauss hη₀_mean hη₀_meas hη₀_cont hδ hφ h_copies h_loc
  have h230 := tendsto_covKernel_sub_div hη₀_gauss hη₀_mean hU0 hδ hφ h_loc
  let ξ₀ : ℝ → Ω → ℝ :=
    fun t ω ↦ η₀ t ω - (covKernel η₀ P 0 t / covKernel η₀ P 0 0) * η₀ 0 ω
  let ξ : Fin k → ℝ → Ω → ℝ :=
    fun i t ω ↦ η i t ω - (covKernel η₀ P 0 t / covKernel η₀ P 0 0) * η i 0 ω
  have hξ₀_cont : ∀ ω, ContinuousOn (fun t ↦ ξ₀ t ω) (Set.Icc (0 : ℝ) 1) :=
    residual_continuousOn hη₀_gauss hη₀_mean hη₀_cont hη₀_cont
  have hξ_cont : ∀ i ω, ContinuousOn (fun t ↦ ξ i t ω) (Set.Icc (0 : ℝ) 1) := fun i ↦
    residual_continuousOn hη₀_gauss hη₀_mean hη₀_cont (hη_cont i)
  let R : Ω → ℝ := fun ω ↦ Real.sqrt (∑ j : Fin k, (η j 0 ω) ^ 2)
  let Xproj : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦
    ∑ i : Fin k, (η i 0 ω / R ω) • pathToCMap (fun t ↦ ξ i t ω) (hξ_cont i ω)
  let X0 : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ ξ₀ t ω) (hξ₀_cont ω)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hξ₀_0 : ∀ ω, ξ₀ 0 ω = 0 := fun _ ↦ by
    dsimp only [ξ₀]; rw [div_self hU0.ne', one_mul, sub_self]
  have hξ_0 : ∀ i ω, ξ i 0 ω = 0 := fun _ _ ↦ by
    dsimp only [ξ]; rw [div_self hU0.ne', one_mul, sub_self]
  have hcov_tend : Tendsto
      (fun t ↦ (covKernel η₀ P 0 0 - covKernel η₀ P 0 t) / (covKernel η₀ P 0 0 * φ t))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_zero_of_abs_le h230 (by
      filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
      rw [abs_div, abs_of_pos (mul_pos hU0 (hφ t ht))])
  have hξ₀_loc : ∀ᵐ ω ∂P, localModulusMap φ (X0 ω) = 1 := by
    filter_upwards [h_loc] with ω hω
    rw [localModulusMap_pathToCMap]
    simp_rw [show ∀ t, (ξ₀ t ω - ξ₀ 0 ω) / φ t = (η₀ t ω - η₀ 0 ω) / φ t +
        ((covKernel η₀ P 0 0 - covKernel η₀ P 0 t) / (covKernel η₀ P 0 0 * φ t)) * η₀ 0 ω
      from fun t ↦ by rw [hξ₀_0]; dsimp only [ξ₀]; field_simp [hU0.ne']; ring]
    rwa [ereal_limsup_add_zero (by simpa using hcov_tend.mul_const (η₀ 0 ω))]
  have hX0_meas : Measurable X0 := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simp only [X0, pathToCMap_apply]
    exact (hη₀_meas t.1 t.2).sub (measurable_const.mul (hη₀_meas 0 h0_mem))
  have hXproj_meas : Measurable Xproj := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simp only [Xproj, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, pathToCMap_apply]
    have hR_meas : Measurable R := Measurable.sqrt
      (Finset.measurable_sum Finset.univ fun j _ ↦ (hη_meas j 0 h0_mem).pow_const 2)
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((hη_meas i 0 h0_mem).div hR_meas).mul
        ((hη_meas i t.1 t.2).sub (measurable_const.mul (hη_meas i 0 h0_mem)))
  have hproj_loc : ∀ᵐ ω ∂P, localModulusMap φ (Xproj ω) = 1 :=
    ae_localModulusMap_eq_one_of_map_eq hδ hφ hXproj_meas hX0_meas
      (projectedProcess_continuousMap_hasSameLaw hk hη₀_gauss hη₀_mean hη₀_meas hη₀_cont
        hU0 h_copies) hξ₀_loc
  have hR_pos_ae : ∀ᵐ ω ∂P, 0 < R ω := by
    have hne_ae : ∀ᵐ ω ∂P, ∃ i : Fin k, η i 0 ω ≠ 0 := by
      rw [ae_iff, show {a | ¬∃ i : Fin k, η i 0 a ≠ 0} = {ω | ∀ i : Fin k, η i 0 ω = 0} by
        ext; simp]
      exact measure_all_zero_eq_zero_of_areIndependentCopiesOnIcc hk hη₀_meas hη₀_mean hU0 h_copies
    exact hne_ae.mono fun _ ⟨i₀, hi₀⟩ ↦ Real.sqrt_pos.mpr
      (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_iff.mpr hi₀⟩)
  filter_upwards [h58, hproj_loc, hR_pos_ae] with ω hω58 hω_proj hωR
  let Xproj_fn : ℝ → ℝ := fun t ↦ Xproj ω (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hproj_lim : Filter.limsup (fun t ↦ (((Xproj_fn t - Xproj_fn 0) / φ t : ℝ) : EReal))
      (nhdsWithin 0 (Set.Ioi 0)) = 1 := by
    rw [localModulusMap_def] at hω_proj
    refine (Filter.limsup_congr ?_).trans hω_proj
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [localRatio_of_mem ht]
    dsimp only [Xproj_fn]
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioc_subset_Icc_self ht),
      Set.projIcc_of_mem zero_le_one h0_mem]
  let err : ℝ → ℝ := fun t ↦ (-2 * R ω ^ 2) *
      ((covKernel η₀ P 0 0 - covKernel η₀ P 0 t) / (covKernel η₀ P 0 0 * φ t)) +
    (∑ i : Fin k, (η i t ω - η i 0 ω) ^ 2) / φ t
  have herr_tend : Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hcov_tend.const_mul (-2 * R ω ^ 2)).add hω58
  have hmain_ev :
      (fun t ↦ (((chiSquareProcess k η t ω - chiSquareProcess k η 0 ω) / φ t : ℝ) : EReal)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      fun t ↦ (((2 * R ω * ((Xproj_fn t - Xproj_fn 0) / φ t) + err t : ℝ) : EReal)) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    congr 1
    have hXproj_t : Xproj_fn t = (∑ i : Fin k, ξ i t ω * η i 0 ω) / R ω := by
      dsimp only [Xproj_fn]
      rw [Set.projIcc_of_mem zero_le_one (Set.Ioc_subset_Icc_self ht)]
      simp only [Xproj, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, pathToCMap_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hXproj_0 : Xproj_fn 0 = 0 := by
      dsimp only [Xproj_fn]
      rw [Set.projIcc_of_mem zero_le_one h0_mem]
      simp only [Xproj, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, pathToCMap_apply, hξ_0, mul_zero, Finset.sum_const_zero]
    rw [hXproj_t, hXproj_0, sub_zero, chiSquareProcess_sub_eq k η t 0 0 ω]
    have hR_ne := hωR.ne'; have hU0_ne := hU0.ne'
    have hR_sq : R ω ^ 2 = ∑ i : Fin k, (η i 0 ω) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_1640 : ∑ i : Fin k, (η i t ω - η i 0 ω) *
          (2 * η i 0 ω + (η i t ω - η i 0 ω) + (η i 0 ω - η i 0 ω)) =
        2 * (∑ i : Fin k, (η i t ω - η i 0 ω) * η i 0 ω) +
          ∑ i : Fin k, (η i t ω - η i 0 ω) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_1641 : ∑ i : Fin k, (η i t ω - η i 0 ω) * η i 0 ω =
        (∑ i : Fin k, ξ i t ω * η i 0 ω) -
          ((covKernel η₀ P 0 0 - covKernel η₀ P 0 t) / covKernel η₀ P 0 0) * R ω ^ 2 := by
      rw [hR_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [ξ]; field_simp [hU0_ne]; ring
    rw [hsum_1640, hsum_1641]
    dsimp only [err]; field_simp [hR_ne, hU0_ne]; ring
  rw [Filter.limsup_congr hmain_ev, ereal_limsup_add_zero herr_tend,
    ereal_limsup_mul_pos_eq (by linarith : 0 < 2 * R ω) hproj_lim, mul_one]
  simp only [chiSquareProcess_apply, R]

end Papers.arxiv_2106_00542
