module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.BellIdentities
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Analytic Properties of Time-Scale Function Classes and Shifted Transformations

This module establishes the analytic properties of class $\mathcal{K}(\tau)$ and class
$\mathcal{M}(\tau)$ time-scale functions (Lemma 1), the $t_0$-shifted forward and inverse
time-scale transformations $\tilde{\mu}$ and $\tilde{\kappa}$, and the derivative-sequence
congruence identities for $\mathfrak{B}_n$ and $\mathfrak{b}_n$.

## Main declarations

- `Papers.arxiv_2112_08496.lemma1_classK_deriv` and
  `Papers.arxiv_2112_08496.lemma1_classM_deriv`: positivity and monotonicity/concavity of first
  and second derivatives and boundary asymptotics for convex class $\mathcal{K}(\tau)$ and
  concave class $\mathcal{M}(\tau)$ functions.
- `Papers.arxiv_2112_08496.isClassK_add` and `Papers.arxiv_2112_08496.isClassM_midpoint`:
  closure of $\mathcal{K}(\tau)$ under addition and of $\mathcal{M}(\tau)$ under arithmetic
  averaging.
- `Papers.arxiv_2112_08496.isClassM_integral_pow_deriv` and
  `Papers.arxiv_2112_08496.isClassM_integral_pow_deriv_of_concave`: generation of class
  $\mathcal{M}(\tau')$ functions via integration of $\dot{\mu}(s)^\alpha$ for $\alpha \ge 1$.
- `Papers.arxiv_2112_08496.isClassM_exp_iff`: characterization of exponential derivatives
  $\beta e^{-\alpha t}$ for class $\mathcal{M}(\tau)$ functions ($\beta = \alpha \tau$).
- `Papers.arxiv_2112_08496.shiftedForward_mapsTo`,
  `Papers.arxiv_2112_08496.shiftedInverse_mapsTo`,
  `Papers.arxiv_2112_08496.shiftedInverse_comp_shiftedForward`,
  `Papers.arxiv_2112_08496.shiftedForward_comp_shiftedInverse`,
  `Papers.arxiv_2112_08496.iteratedDerivWithin_shiftedForward`, and
  `Papers.arxiv_2112_08496.iteratedDerivWithin_shiftedInverse`: domain mapping, mutual inverse,
  and higher-derivative shift identities for $\tilde{\mu}(t) = \mu(t - t_0) + t_0$ and
  $\tilde{\kappa}(s) = \kappa(s - t_0) + t_0$.
- `Papers.arxiv_2112_08496.bellTransformMatrix_shiftedForward`,
  `Papers.arxiv_2112_08496.bellTransformMatrix_shiftedInverse`,
  `Papers.arxiv_2112_08496.bellTransformVec_shiftedForward`, and
  `Papers.arxiv_2112_08496.bellTransformVec_shiftedInverse`: invariance of $\mathfrak{B}_n$ and
  $\mathfrak{b}_n$ under $t_0$-shifting.

## Source correspondence

Formalizes Section II.C and Section IV (`\label{lemma:1}`,
`\eqref{eq:IV-1}`–`\eqref{eq:IV-2}`, `\eqref{eq:IV-9}`) of `root.tex`
(`arXiv:2112.08496v1`).

## Formalization Notes

1. In Lemma 1, items 1–2 assert $\ddot{\kappa}(t) \ge 0$,
   $\lim_{t \to \tau^-} \ddot{\kappa}(t) = \infty$, $\ddot{\mu}(t) \le 0$, and
   $\lim_{t \to \infty} \ddot{\mu}(t) = 0$ for arbitrary $\kappa \in \mathcal{K}(\tau)$ and
   $\mu \in \mathcal{M}(\tau)$. Sign-definiteness requires convexity of $\kappa$ on $[0, \tau)$
   and concavity of $\mu$ on $[0, \infty)$ (`Counterexamples.lean`), and the second-derivative
   boundary limits can still fail even under convexity/concavity
   (`Lemma1LimitCounterexamples.lean`).
2. In Lemma 1 item 4, $\int_0^t \dot{\mu}(s)^\alpha\,\mathrm{d}s$ requires integrability of
   $\dot{\mu}^\alpha$ on $(0, \infty)$ (automatic when $\mu$ is concave and $n \ge 2$, but false
   in general; `Lemma1Counterexamples.lean`) and belongs to $\mathcal{M}(\tau')$ with target
   $\tau' = \int_0^\infty \dot{\mu}(s)^\alpha\,\mathrm{d}s$ (`Counterexamples.lean`).

See `README.md#formalization-notes` for explicit counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Positive-index congruence for Bell inverse-derivative functionals -/

section Congruence

/-- `bellShift` depends only on indices $m \ge 1$ (in fact $m \ge 2$). -/
theorem bellShift_congr {R : Type*} [Zero R] {s₁ s₂ : ℕ → R}
    (h : ∀ m, 1 ≤ m → s₁ m = s₂ m) : bellShift s₁ = bellShift s₂ := by
  ext i
  rcases lt_trichotomy i 1 with hi0 | rfl | hi2
  · obtain rfl : i = 0 := by omega
    simp
  · simp
  · rw [bellShift_of_two_le _ hi2, bellShift_of_two_le _ hi2, h i (by omega)]

/-- `invDerivBlockPoly` depends only on positive-index entries $s_j$ ($j \ge 1$). -/
theorem invDerivBlockPoly_congr {R : Type*} [Field R] [CharZero R] (k m : ℕ)
    {s₁ s₂ : ℕ → R} (h : ∀ j, 1 ≤ j → s₁ j = s₂ j) :
    invDerivBlockPoly k m s₁ = invDerivBlockPoly k m s₂ := by
  rw [invDerivBlockPoly_eq_incompleteBellPoly, invDerivBlockPoly_eq_incompleteBellPoly,
    bellShift_congr h]

/-- `invDerivCoeff` depends only on positive-index entries $s_m$ ($m \ge 1$). -/
theorem invDerivCoeff_congr {R : Type*} [Field R] [CharZero R] (j : ℕ)
    {s₁ s₂ : ℕ → R} (h : ∀ m, 1 ≤ m → s₁ m = s₂ m) :
    invDerivCoeff j s₁ = invDerivCoeff j s₂ := by
  cases j with
  | zero => simp
  | succ k =>
    rw [invDerivCoeff_def, invDerivCoeff_def, h 1 le_rfl]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [invDerivBlockPoly_congr k m h]

/-- `bellTransformMatrix` depends only on positive-index entries $s_m$ ($m \ge 1$). -/
theorem bellTransformMatrix_congr {R : Type*} [Field R] [CharZero R] (n : ℕ)
    {s₁ s₂ : ℕ → R} (h : ∀ m, 1 ≤ m → s₁ m = s₂ m) :
    bellTransformMatrix n s₁ = bellTransformMatrix n s₂ := by
  ext i j
  rw [bellTransformMatrix_apply, bellTransformMatrix_apply]
  split_ifs with hij
  · exact Combinatorics.incompleteBellPoly_congr fun m hm1 _ ↦ invDerivCoeff_congr m h
  · rfl

/-- `bellTransformVec` depends only on positive-index entries $s_m$ ($m \ge 1$). -/
theorem bellTransformVec_congr (n : ℕ) {s₁ s₂ : ℕ → ℝ}
    (h : ∀ m, 1 ≤ m → s₁ m = s₂ m) :
    bellTransformVec n s₁ = bellTransformVec n s₂ := by
  ext j
  rw [bellTransformVec_apply, bellTransformVec_apply]
  exact Combinatorics.incompleteBellPoly_congr fun m hm1 _ ↦ invDerivCoeff_congr m h

end Congruence

/-! ### Basic monotonicity and nonnegativity of class $\mathcal{K}$ and $\mathcal{M}$ -/

section ClassKMProperties

private lemma differentiableWithinAt_of_derivWithin_pos {f : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (h : 0 < derivWithin f s t) : DifferentiableWithinAt ℝ f s t := by
  by_contra hnot
  rw [derivWithin_zero_of_not_differentiableWithinAt hnot] at h
  exact lt_irrefl 0 h

/-- Any class $\mathcal{K}(\tau)$ function ($n \ge 1$) is strictly increasing on $[0, \tau)$. -/
theorem isClassK_strictMonoOn {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} {κ : ℝ → ℝ}
    (hK : IsClassK n τ κ) : StrictMonoOn κ (Set.Ico 0 τ) := by
  rw [isClassK_def] at hK
  have hcd1 : ContDiffOn ℝ 1 κ (Set.Ico 0 τ) := hK.2.1.of_le (by exact_mod_cast hn)
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 τ) hcd1.continuousOn fun t ht ↦ ?_
  rw [← derivWithin_of_mem_nhds (mem_nhds_iff.mpr ⟨interior (Set.Ico 0 τ), interior_subset,
    isOpen_interior, ht⟩)]
  exact hK.2.2.1 t (interior_subset ht)

/-- Any class $\mathcal{K}(\tau)$ function ($n \ge 1$) is nonnegative on $[0, \tau)$. -/
theorem isClassK_nonneg {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} {κ : ℝ → ℝ}
    (hK : IsClassK n τ κ) : ∀ t ∈ Set.Ico 0 τ, 0 ≤ κ t := by
  have hmono := isClassK_strictMonoOn hn hK
  rw [isClassK_def] at hK
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hK.2.2.2.1]
  · rw [← hK.2.2.2.1]
    exact (hmono ⟨le_rfl, hK.1⟩ ht ht0).le

/-- Any class $\mathcal{M}(\tau)$ function ($n \ge 1$) is strictly increasing on $[0, \infty)$. -/
theorem isClassM_strictMonoOn {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} {μ : ℝ → ℝ}
    (hM : IsClassM n τ μ) : StrictMonoOn μ (Set.Ici 0) := by
  rw [isClassM_def] at hM
  have hcd1 : ContDiffOn ℝ 1 μ (Set.Ici 0) := hM.2.1.of_le (by exact_mod_cast hn)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcd1.continuousOn fun t ht ↦ ?_
  rw [← derivWithin_of_mem_nhds (mem_nhds_iff.mpr ⟨interior (Set.Ici 0), interior_subset,
    isOpen_interior, ht⟩)]
  exact hM.2.2.1 t (interior_subset ht)

private lemma derivWithin_nonneg_of_monotoneOn {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : MonotoneOn f s) {x : ℝ} (hx : x ∈ s) : 0 ≤ derivWithin f s x := by
  by_cases hs : UniqueDiffWithinAt ℝ s x
  · by_cases hdiff : DifferentiableWithinAt ℝ f s x
    · have hne : (𝓝[s \ {x}] x).NeBot := by
        rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
        exact hs
      rw [← hdiff.hasDerivWithinAt.derivWithin hs]
      have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Set.mem_sdiff, mem_singleton_iff] at hy
      rw [slope_def_field]
      rcases lt_or_gt_of_ne hy.2 with hyx | hxy
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmono hy.1 hx hyx.le))
          (sub_neg.mpr hyx).le
      · exact div_nonneg (sub_nonneg.mpr (hmono hx hy.1 hxy.le)) (sub_pos.mpr hxy).le
    · rw [derivWithin_zero_of_not_differentiableWithinAt hdiff]
  · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hs]

private lemma derivWithin_nonpos_of_antitoneOn {f : ℝ → ℝ} {s : Set ℝ}
    (hanti : AntitoneOn f s) {x : ℝ} (hx : x ∈ s) : derivWithin f s x ≤ 0 := by
  have hmono : MonotoneOn (-f) s := fun a ha b hb hab ↦ neg_le_neg (hanti ha hb hab)
  have hneg := derivWithin_nonneg_of_monotoneOn hmono hx
  change 0 ≤ derivWithin (-f) s x at hneg
  rw [derivWithin.neg] at hneg
  linarith

end ClassKMProperties

/-! ### Lemma 1: analytic properties of $\mathcal{K}$ and $\mathcal{M}$ -/

section Lemma1

/-- Lemma 1, item 1: for a convex class $\mathcal{K}(\tau)$ function $\kappa$
with $n \ge 2$, $\dot{\kappa}(t) > 0$ and $\ddot{\kappa}(t) \ge 0$ on $[0, \tau)$, and
$\lim_{t \to \tau^-} \dot{\kappa}(t) = \infty$. -/
theorem lemma1_classK_deriv {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} {κ : ℝ → ℝ}
    (hK : IsClassK n τ κ) (hconv : ConvexOn ℝ (Set.Ico 0 τ) κ) :
    (∀ t ∈ Set.Ico 0 τ, 0 < derivWithin κ (Set.Ico 0 τ) t) ∧
    (∀ t ∈ Set.Ico 0 τ, 0 ≤ iteratedDerivWithin 2 κ (Set.Ico 0 τ) t) ∧
    Tendsto (derivWithin κ (Set.Ico 0 τ)) (nhdsWithin τ (Set.Iio τ)) atTop := by
  have hK' := (isClassK_def n τ κ).mp hK
  have hτ : 0 < τ := hK'.1
  have hcd2 : ContDiffOn ℝ 2 κ (Set.Ico 0 τ) := hK'.2.1.of_le (by exact_mod_cast hn)
  have hdiff : DifferentiableOn ℝ κ (Set.Ico 0 τ) := hcd2.differentiableOn (by decide)
  have hmono : MonotoneOn (derivWithin κ (Set.Ico 0 τ)) (Set.Ico 0 τ) :=
    hconv.monotoneOn_derivWithin hdiff
  refine ⟨hK'.2.2.1, fun t ht ↦ ?_, ?_⟩
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact derivWithin_nonneg_of_monotoneOn hmono ht
  · rw [tendsto_atTop]
    intro M
    by_contra hnot
    have hle : ∀ t ∈ Set.Ico 0 τ, derivWithin κ (Set.Ico 0 τ) t ≤ max M 0 := by
      intro t ht
      by_contra hgt
      push Not at hgt
      apply hnot
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      have hs_ico : s ∈ Set.Ico 0 τ := ⟨ht.1.trans hs.1.le, hs.2⟩
      exact (le_max_left M 0).trans (hgt.le.trans (hmono ht hs_ico hs.1.le))
    have hbound : ∀ t ∈ Set.Ioo 0 τ, κ t ≤ max M 0 * τ := by
      intro t ht
      have ht_ico : t ∈ Set.Ico 0 τ := ⟨ht.1.le, ht.2⟩
      have h0_ico : (0 : ℝ) ∈ Set.Ico 0 τ := ⟨le_rfl, hτ⟩
      have hsl := hconv.slope_le_derivWithin h0_ico ht_ico ht.1 (hdiff t ht_ico)
      rw [slope_def_field, hK'.2.2.2.1, sub_zero, sub_zero, div_le_iff₀ ht.1] at hsl
      have h2 : derivWithin κ (Set.Ico 0 τ) t * t ≤ max M 0 * t :=
        mul_le_mul_of_nonneg_right (hle t ht_ico) ht.1.le
      have h3 : max M 0 * t ≤ max M 0 * τ :=
        mul_le_mul_of_nonneg_left ht.2.le (le_max_right M 0)
      exact hsl.trans (h2.trans h3)
    have hev : ∀ᶠ t in nhdsWithin τ (Set.Iio τ), κ t ≤ max M 0 * τ := by
      filter_upwards [Ioo_mem_nhdsLT hτ] with t ht
      exact hbound t ht
    have htop := (tendsto_atTop.mp hK'.2.2.2.2) (max M 0 * τ + 1)
    rcases (htop.and hev).exists with ⟨t, ht1, ht2⟩
    linarith

/-- Lemma 1, item 2: for a concave class $\mathcal{M}(\tau)$ function $\mu$
with $n \ge 2$, $\dot{\mu}(t) > 0$ and $\ddot{\mu}(t) \le 0$ on $[0, \infty)$, and
$\lim_{t \to \infty} \dot{\mu}(t) = 0$. -/
theorem lemma1_classM_deriv {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} {μ : ℝ → ℝ}
    (hM : IsClassM n τ μ) (hconc : ConcaveOn ℝ (Set.Ici 0) μ) :
    (∀ t ∈ Set.Ici 0, 0 < derivWithin μ (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici 0, iteratedDerivWithin 2 μ (Set.Ici 0) t ≤ 0) ∧
    Tendsto (derivWithin μ (Set.Ici 0)) atTop (nhds 0) := by
  have hM' := (isClassM_def n τ μ).mp hM
  have hτ : 0 < τ := hM'.1
  have hcd2 : ContDiffOn ℝ 2 μ (Set.Ici 0) := hM'.2.1.of_le (by exact_mod_cast hn)
  have hdiff : DifferentiableOn ℝ μ (Set.Ici 0) := hcd2.differentiableOn (by decide)
  have hanti : AntitoneOn (derivWithin μ (Set.Ici 0)) (Set.Ici 0) :=
    hconc.antitoneOn_derivWithin hdiff
  refine ⟨hM'.2.2.1, fun t ht ↦ ?_, ?_⟩
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact derivWithin_nonpos_of_antitoneOn hanti ht
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hex : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ derivWithin μ (Set.Ici 0) t₀ < ε := by
      by_contra hnot
      push Not at hnot
      let t₀ : ℝ := τ / ε + 1
      have ht₀ : 0 < t₀ := by positivity
      have hsl := hconc.le_slope_of_hasDerivWithinAt self_mem_Ici ht₀.le ht₀
        ((hdiff t₀ ht₀.le).hasDerivWithinAt)
      rw [slope_def_field, hM'.2.2.2.1, sub_zero, sub_zero, le_div_iff₀ ht₀] at hsl
      have hμlt : μ t₀ < τ := (hM'.2.2.2.2.1 t₀ ht₀.le).2
      have hge : derivWithin μ (Set.Ici 0) t₀ * t₀ ≥ ε * t₀ :=
        mul_le_mul_of_nonneg_right (hnot t₀ ht₀.le) ht₀.le
      have hεt : ε * t₀ = τ + ε := by dsimp [t₀]; field_simp
      linarith
    rcases hex with ⟨t₀, ht₀, hlt⟩
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hpos : 0 < derivWithin μ (Set.Ici 0) t := hM'.2.2.1 t (ht₀.trans ht)
    have hle : derivWithin μ (Set.Ici 0) t ≤ derivWithin μ (Set.Ici 0) t₀ :=
      hanti ht₀ (ht₀.trans ht) ht
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hle.trans_lt hlt

/-- Lemma 1, item 3a: the sum of two class $\mathcal{K}(\tau)$ functions
belongs to $\mathcal{K}(\tau)$. -/
theorem isClassK_add {n : ℕ} {τ : ℝ} {κ₁ κ₂ : ℝ → ℝ}
    (h₁ : IsClassK n τ κ₁) (h₂ : IsClassK n τ κ₂) :
    IsClassK n τ (fun t ↦ κ₁ t + κ₂ t) := by
  rw [isClassK_def] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₁.2.1.add h₂.2.1, fun t ht ↦ ?_, by simp [h₁.2.2.2.1, h₂.2.2.2.1],
    h₁.2.2.2.2.atTop_add_atTop h₂.2.2.2.2⟩
  have hd₁ := (differentiableWithinAt_of_derivWithin_pos (h₁.2.2.1 t ht)).hasDerivWithinAt
  have hd₂ := (differentiableWithinAt_of_derivWithin_pos (h₂.2.2.1 t ht)).hasDerivWithinAt
  have hadd := (hd₁.add hd₂).derivWithin ((uniqueDiffOn_Ico 0 τ) t ht)
  change derivWithin (fun t ↦ κ₁ t + κ₂ t) (Set.Ico 0 τ) t =
    derivWithin κ₁ (Set.Ico 0 τ) t + derivWithin κ₂ (Set.Ico 0 τ) t at hadd
  rw [hadd]
  exact add_pos (h₁.2.2.1 t ht) (h₂.2.2.1 t ht)

/-- Lemma 1, item 3b: the arithmetic average $(\mu_1 + \mu_2) / 2$ of two
class $\mathcal{M}(\tau)$ functions belongs to $\mathcal{M}(\tau)$. -/
theorem isClassM_midpoint {n : ℕ} {τ : ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsClassM n τ μ₁) (h₂ : IsClassM n τ μ₂) :
    IsClassM n τ (fun t ↦ (μ₁ t + μ₂ t) / 2) := by
  rw [isClassM_def] at h₁ h₂ ⊢
  refine ⟨h₁.1, (h₁.2.1.add h₂.2.1).div_const 2, fun t ht ↦ ?_,
    by simp [h₁.2.2.2.1, h₂.2.2.2.1], fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · have hd₁ := (differentiableWithinAt_of_derivWithin_pos (h₁.2.2.1 t ht)).hasDerivWithinAt
    have hd₂ := (differentiableWithinAt_of_derivWithin_pos (h₂.2.2.1 t ht)).hasDerivWithinAt
    have hadd := ((hd₁.add hd₂).div_const 2).derivWithin ((uniqueDiffOn_Ici 0) t ht)
    change derivWithin (fun t ↦ (μ₁ t + μ₂ t) / 2) (Set.Ici 0) t =
      (derivWithin μ₁ (Set.Ici 0) t + derivWithin μ₂ (Set.Ici 0) t) / 2 at hadd
    rw [hadd]
    exact div_pos (add_pos (h₁.2.2.1 t ht) (h₂.2.2.1 t ht)) two_pos
  · linarith [(h₁.2.2.2.2.1 t ht).1, (h₂.2.2.2.2.1 t ht).1]
  · linarith [(h₁.2.2.2.2.1 t ht).2, (h₂.2.2.2.2.1 t ht).2]
  · simpa using (h₁.2.2.2.2.2.add h₂.2.2.2.2.2).div_const 2

private lemma integral_hasDerivWithinAt_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Set.Ici 0) t := by
  have hint : IntervalIntegrable g volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact (hg.mono Icc_subset_Ici_self).integrableOn_Icc
  rcases eq_or_lt_of_le ht with rfl | ht0
  · have hmeas : StronglyMeasurableAtFilter g (𝓝[Set.Ioi 0] 0) :=
      ⟨Set.Ioi 0, self_mem_nhdsWithin,
        (hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
      ((hg 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  · have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht0
    have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
      ⟨Set.Ici 0, hnhds, hg.aestronglyMeasurable measurableSet_Ici⟩
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hg t ht).continuousAt hnhds)).hasDerivWithinAt

private lemma contDiffOn_integral_Ici {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ m g (Set.Ici 0)) :
    ContDiffOn ℝ (m + 1 : ℕ) (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Set.Ici 0) := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (integral_hasDerivWithinAt_Ici hg.continuousOn ht).differentiableWithinAt,
    by simp, hg.congr fun t ht ↦ ?_⟩
  exact (integral_hasDerivWithinAt_Ici hg.continuousOn ht).derivWithin
    ((uniqueDiffOn_Ici 0) t ht)

/-- Lemma 1, item 4: for $\mu \in \mathcal{M}(n, \tau)$ ($n \ge 1$) and
$\alpha \ge 1$, whenever $\dot{\mu}^\alpha$ is integrable on $(0, \infty)$, the function
$\nu(t) = \int_0^t \dot{\mu}(s)^\alpha\,\mathrm{d}s$ belongs to $\mathcal{M}(n, \tau')$ with
$\tau' = \int_0^\infty \dot{\mu}(s)^\alpha\,\mathrm{d}s > 0$ and
$\dot{\nu}(t) = \dot{\mu}(t)^\alpha$ on $[0, \infty)$. -/
theorem isClassM_integral_pow_deriv {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} {μ : ℝ → ℝ}
    (hM : IsClassM n τ μ) {α : ℝ}
    (hint : IntegrableOn (fun s ↦ (derivWithin μ (Set.Ici 0) s) ^ α) (Set.Ioi 0)) :
    let g : ℝ → ℝ := fun s ↦ (derivWithin μ (Set.Ici 0) s) ^ α
    let τ' : ℝ := ∫ s in Set.Ioi 0, g s
    let ν : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    0 < τ' ∧ IsClassM n τ' ν ∧
      (∀ t ∈ Set.Ici 0, derivWithin ν (Set.Ici 0) t = g t) := by
  intro g τ' ν
  have hM' := (isClassM_def n τ μ).mp hM
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcd_succ : ContDiffOn ℝ ((m : ℕ) + 1 : ℕ) μ (Set.Ici 0) := hM'.2.1
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)] at hcd_succ
  have hg_cd : ContDiffOn ℝ m g (Set.Ici 0) :=
    hcd_succ.2.2.rpow contDiffOn_const fun s hs ↦ (hM'.2.2.1 s hs).ne'
  have hg_cont : ContinuousOn g (Set.Ici 0) := hg_cd.continuousOn
  have hg_pos : ∀ s ∈ Set.Ici 0, 0 < g s := fun s hs ↦ Real.rpow_pos_of_pos (hM'.2.2.1 s hs) α
  have hν_cd : ContDiffOn ℝ (m + 1) ν (Set.Ici 0) := contDiffOn_integral_Ici hg_cd
  have hν_deriv : ∀ t ∈ Set.Ici 0, derivWithin ν (Set.Ici 0) t = g t := fun t ht ↦
    (integral_hasDerivWithinAt_Ici hg_cont ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)
  have hν_tendsto : Tendsto ν atTop (nhds τ') :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hν_mono : StrictMonoOn ν (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hν_cd.continuousOn fun t ht ↦ ?_
    rw [← derivWithin_of_mem_nhds (mem_nhds_iff.mpr ⟨interior (Set.Ici 0), interior_subset,
      isOpen_interior, ht⟩), hν_deriv t (interior_subset ht)]
    exact hg_pos t (interior_subset ht)
  have hν_lt : ∀ t ∈ Set.Ici 0, ν t < τ' := by
    intro t ht
    have ht1_mem : t + 1 ∈ Set.Ici (0 : ℝ) := by simp only [mem_Ici]; linarith [ht.out]
    have hlt1 : ν t < ν (t + 1) := hν_mono ht ht1_mem (by linarith)
    have hge : ∀ s ∈ Set.Ici (t + 1), ν (t + 1) ≤ ν s := fun s hs ↦
      hν_mono.monotoneOn ht1_mem (show 0 ≤ s by linarith [ht.out, hs.out]) hs.out
    have hle_lim : ν (t + 1) ≤ τ' :=
      ge_of_tendsto hν_tendsto (eventually_atTop.mpr ⟨t + 1, hge⟩)
    exact hlt1.trans_le hle_lim
  have hτ'_pos : 0 < τ' := by
    have h0 := hν_lt 0 self_mem_Ici
    simpa [ν] using h0
  refine ⟨hτ'_pos, ?_, hν_deriv⟩
  rw [isClassM_def]
  refine ⟨hτ'_pos, hν_cd, fun t ht ↦ ?_, by simp [ν], fun t ht ↦ ⟨?_, hν_lt t ht⟩, hν_tendsto⟩
  · rw [hν_deriv t ht]
    exact hg_pos t ht
  · rcases eq_or_lt_of_le ht with rfl | ht0
    · simp [ν]
    · simpa [ν] using (hν_mono self_mem_Ici ht ht0).le

/-- Lemma 1, item 4 for concave class $\mathcal{M}(n, \tau)$ functions
($n \ge 2$): integrability of $\dot{\mu}^\alpha$ on $(0, \infty)$ for $\alpha \ge 1$ holds
automatically since $0 < \dot{\mu}(s) \le \dot{\mu}(0)$ and
$\int_0^\infty \dot{\mu}(s)\,\mathrm{d}s = \tau$. -/
theorem isClassM_integral_pow_deriv_of_concave {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} {μ : ℝ → ℝ}
    (hM : IsClassM n τ μ) (hconc : ConcaveOn ℝ (Set.Ici 0) μ) {α : ℝ} (hα : 1 ≤ α) :
    let g : ℝ → ℝ := fun s ↦ (derivWithin μ (Set.Ici 0) s) ^ α
    let τ' : ℝ := ∫ s in Set.Ioi 0, g s
    let ν : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    0 < τ' ∧ IsClassM n τ' ν ∧
      (∀ t ∈ Set.Ici 0, derivWithin ν (Set.Ici 0) t = g t) := by
  have hM' := (isClassM_def n τ μ).mp hM
  have hcd2 : ContDiffOn ℝ 2 μ (Set.Ici 0) := hM'.2.1.of_le (by exact_mod_cast hn)
  have hdiff : DifferentiableOn ℝ μ (Set.Ici 0) := hcd2.differentiableOn (by decide)
  have hanti : AntitoneOn (derivWithin μ (Set.Ici 0)) (Set.Ici 0) :=
    hconc.antitoneOn_derivWithin hdiff
  have hμ'_int : IntegrableOn (derivWithin μ (Set.Ici 0)) (Set.Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg (hM'.2.1.continuousOn 0 self_mem_Ici)
      (fun s hs ↦ ?_) (fun s hs ↦ (hM'.2.2.1 s hs.out.le).le) hM'.2.2.2.2.2
    exact (hdiff s hs.out.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs)
  set M0 : ℝ := derivWithin μ (Set.Ici 0) 0
  have hM0_pos : 0 < M0 := hM'.2.2.1 0 self_mem_Ici
  have hg_meas : AEStronglyMeasurable (fun s ↦ (derivWithin μ (Set.Ici 0) s) ^ α)
      (volume.restrict (Set.Ioi 0)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hcd_succ : ContDiffOn ℝ ((m : ℕ) + 1 : ℕ) μ (Set.Ici 0) := hM'.2.1
    rw [Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)] at hcd_succ
    have hg_cd : ContDiffOn ℝ m (fun s ↦ (derivWithin μ (Set.Ici 0) s) ^ α) (Set.Ici 0) :=
      hcd_succ.2.2.rpow contDiffOn_const fun s hs ↦ (hM'.2.2.1 s hs).ne'
    exact (hg_cd.continuousOn.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun s ↦ (derivWithin μ (Set.Ici 0) s) ^ α) (Set.Ioi 0) := by
    refine (hμ'_int.const_mul (M0 ^ (α - 1))).mono' hg_meas ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    have hs_ici : s ∈ Set.Ici (0 : ℝ) := hs.out.le
    have hpos : 0 < derivWithin μ (Set.Ici 0) s := hM'.2.2.1 s hs_ici
    have hle : derivWithin μ (Set.Ici 0) s ≤ M0 := hanti self_mem_Ici hs_ici hs.out.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le α)]
    have hpow : (derivWithin μ (Set.Ici 0) s) ^ (α - 1) ≤ M0 ^ (α - 1) :=
      Real.rpow_le_rpow hpos.le hle (sub_nonneg.mpr hα)
    calc
      (derivWithin μ (Set.Ici 0) s) ^ α
        = (derivWithin μ (Set.Ici 0) s) ^ ((α - 1) + 1) := by ring_nf
      _ = (derivWithin μ (Set.Ici 0) s) ^ (α - 1) * derivWithin μ (Set.Ici 0) s := by
          rw [Real.rpow_add hpos, Real.rpow_one]
      _ ≤ M0 ^ (α - 1) * derivWithin μ (Set.Ici 0) s :=
          mul_le_mul_of_nonneg_right hpow hpos.le
  exact isClassM_integral_pow_deriv (by omega) hM hint

/-- Lemma 1, item 5: an exponential function $t \mapsto \beta e^{-\alpha t}$
with $\alpha > 0$ and $\tau > 0$ is the derivative on $[0, \infty)$ of some
$\mu \in \mathcal{M}(n, \tau)$ ($n \ge 1$) if and only if $\beta = \alpha \tau$. -/
theorem isClassM_exp_iff {n : ℕ} (hn : 1 ≤ n) {τ α β : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    (∃ μ : ℝ → ℝ, IsClassM n τ μ ∧
      ∀ t ∈ Set.Ici 0, derivWithin μ (Set.Ici 0) t = β * Real.exp (-α * t)) ↔
    β = α * τ := by
  constructor
  · rintro ⟨μ, hM, hderiv⟩
    have hM' := (isClassM_def n τ μ).mp hM
    have hcd : ContDiffOn ℝ 1 μ (Set.Ici 0) := hM'.2.1.of_le (by exact_mod_cast hn)
    have hdiff : DifferentiableOn ℝ μ (Set.Ici 0) := hcd.differentiableOn one_ne_zero
    have hanti : ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun s ↦ -(β / α) * Real.exp (-α * s))
          (β * Real.exp (-α * t)) (Set.Ici 0) t := by
      intro t _
      have hd := ((hasDerivAt_id' t).const_mul (-α)).exp.const_mul (-(β / α))
      have hd' : HasDerivAt (fun s ↦ -(β / α) * Real.exp (-α * s))
          (β * Real.exp (-α * t)) t := by
        convert hd using 1
        field_simp
      exact hd'.hasDerivWithinAt
    have hdiff_sub : DifferentiableOn ℝ (fun s ↦ μ s - -(β / α) * Real.exp (-α * s))
        (Set.Ici 0) :=
      fun t ht ↦ ((hdiff t ht).hasDerivWithinAt.sub (hanti t ht)).differentiableWithinAt
    have hderiv_zero : ∀ t ∈ Set.Ici (0 : ℝ),
        fderivWithin ℝ (fun s ↦ μ s - -(β / α) * Real.exp (-α * s)) (Set.Ici 0) t = 0 := by
      intro t ht
      have hzd : derivWithin (fun s ↦ μ s - -(β / α) * Real.exp (-α * s)) (Set.Ici 0) t = 0 := by
        have hm := (hdiff t ht).hasDerivWithinAt
        rw [hderiv t ht] at hm
        have hsub := hm.sub (hanti t ht)
        rw [sub_self] at hsub
        exact hsub.derivWithin ((uniqueDiffOn_Ici 0) t ht)
      rw [← toSpanSingleton_derivWithin, hzd]
      simp
    have hconst : ∀ t ∈ Set.Ici (0 : ℝ),
        μ t - -(β / α) * Real.exp (-α * t) = μ 0 - -(β / α) * Real.exp (-α * 0) :=
      fun t ht ↦ (convex_Ici 0).is_const_of_fderivWithin_eq_zero hdiff_sub hderiv_zero
        ht self_mem_Ici
    have hformula : ∀ t : ℝ, 0 ≤ t → μ t = (β / α) * (1 - Real.exp (-α * t)) := by
      intro t ht
      have hc := hconst t ht
      rw [hM'.2.2.2.1] at hc
      simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add] at hc
      linarith
    have hlim : Tendsto μ atTop (nhds (β / α)) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))
      have hlim' : Tendsto (fun t : ℝ ↦ (β / α) * (1 - Real.exp (-α * t)))
          atTop (nhds (β / α)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (β / α)
      refine hlim'.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hformula t ht).symm
    have heq : β / α = τ := tendsto_nhds_unique hlim hM'.2.2.2.2.2
    rw [mul_comm, ← div_eq_iff hα.ne']
    exact heq
  · rintro rfl
    have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ τ * (1 - Real.exp (-α * s)))
        (α * τ * Real.exp (-α * t)) t := by
      intro t
      convert (((hasDerivAt_id' t).const_mul (-α)).exp.const_sub 1).const_mul τ using 1
      ring
    refine ⟨fun t ↦ τ * (1 - Real.exp (-α * t)), ?_, fun t ht ↦ ?_⟩
    · have hcd : ContDiff ℝ n (fun t ↦ τ * (1 - Real.exp (-α * t))) := by fun_prop
      rw [isClassM_def]
      refine ⟨hτ, hcd.contDiffOn, fun t ht ↦ ?_, by simp, fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
      · rw [(hexp_deriv t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)]
        positivity
      · have hexp : Real.exp (-α * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht.out)
        nlinarith
      · have hexp : 0 < Real.exp (-α * t) := Real.exp_pos (-α * t)
        nlinarith
      · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul τ
    · exact (hexp_deriv t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)

end Lemma1

/-! ### Shifted time-scale maps (`\eqref{eq:IV-1}`–`\eqref{eq:IV-2}`, `\eqref{eq:IV-9}`) -/

section ShiftedMaps

/-- Shifted forward time-scale map $\tilde{\mu}(t) = \mu(t - t_0) + t_0$ maps $[t_0, \infty)$ into
$[t_0, t_0 + \tau)$. -/
theorem shiftedForward_mapsTo {n : ℕ} {τ : ℝ} {μ : ℝ → ℝ} (hM : IsClassM n τ μ) (t₀ : ℝ) :
    MapsTo (shiftedForward μ t₀) (Set.Ici t₀) (Set.Ico t₀ (t₀ + τ)) := by
  rw [isClassM_def] at hM
  intro t ht
  have hmem := hM.2.2.2.2.1 (t - t₀) (sub_nonneg.mpr ht)
  rw [shiftedForward_def]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Shifted inverse time-scale map $\tilde{\kappa}(s) = \kappa(s - t_0) + t_0$ maps
$[t_0, t_0 + \tau)$ into $[t_0, \infty)$ when $n \ge 1$. -/
theorem shiftedInverse_mapsTo {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} {κ : ℝ → ℝ}
    (hK : IsClassK n τ κ) (t₀ : ℝ) :
    MapsTo (shiftedInverse κ t₀) (Set.Ico t₀ (t₀ + τ)) (Set.Ici t₀) := by
  intro s hs
  have hs0 : s - t₀ ∈ Set.Ico 0 τ := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  have hnn := isClassK_nonneg hn hK (s - t₀) hs0
  rw [shiftedInverse_def]
  exact le_add_of_nonneg_left hnn

/-- Left inverse identity for shifted maps (`\eqref{eq:IV-9}`):
$\tilde{\kappa}(\tilde{\mu}(t)) = t$ for all $t \in [t_0, \infty)$. -/
theorem shiftedInverse_comp_shiftedForward {n : ℕ} {τ : ℝ} (pair : TimeScalePair n τ) (t₀ : ℝ) :
    ∀ t ∈ Set.Ici t₀, shiftedInverse pair.κ t₀ (shiftedForward pair.μ t₀ t) = t := by
  intro t ht
  rw [shiftedInverse_def, shiftedForward_def, add_sub_cancel_right,
    pair.κ_comp_μ (t - t₀) (sub_nonneg.mpr ht), sub_add_cancel]

/-- Right inverse identity for shifted maps:
$\tilde{\mu}(\tilde{\kappa}(s)) = s$ for all $s \in [t_0, t_0 + \tau)$. -/
theorem shiftedForward_comp_shiftedInverse {n : ℕ} {τ : ℝ} (pair : TimeScalePair n τ) (t₀ : ℝ) :
    ∀ s ∈ Set.Ico t₀ (t₀ + τ), shiftedForward pair.μ t₀ (shiftedInverse pair.κ t₀ s) = s := by
  intro s hs
  have hs0 : s - t₀ ∈ Set.Ico 0 τ := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  rw [shiftedForward_def, shiftedInverse_def, add_sub_cancel_right,
    pair.μ_comp_κ (s - t₀) hs0, sub_add_cancel]

/-- Regularity transfer for $\tilde{\mu}$: if $\mu \in \mathcal{M}(n, \tau)$, then
$\tilde{\mu} \in C^n([t_0, \infty))$. -/
theorem contDiffOn_shiftedForward {n : ℕ} {τ : ℝ} {μ : ℝ → ℝ} (hM : IsClassM n τ μ) (t₀ : ℝ) :
    ContDiffOn ℝ n (shiftedForward μ t₀) (Set.Ici t₀) := by
  rw [isClassM_def] at hM
  have hsub : ContDiffOn ℝ n (fun t : ℝ ↦ t - t₀) (Set.Ici t₀) := by fun_prop
  have hcomp : ContDiffOn ℝ n (fun t : ℝ ↦ μ (t - t₀)) (Set.Ici t₀) :=
    hM.2.1.comp hsub fun t ht ↦ sub_nonneg.mpr ht
  rw [show shiftedForward μ t₀ = fun t ↦ μ (t - t₀) + t₀ from rfl]
  exact hcomp.add contDiffOn_const

/-- Regularity transfer for $\tilde{\kappa}$: if $\kappa \in \mathcal{K}(n, \tau)$, then
$\tilde{\kappa} \in C^n([t_0, t_0 + \tau))$. -/
theorem contDiffOn_shiftedInverse {n : ℕ} {τ : ℝ} {κ : ℝ → ℝ} (hK : IsClassK n τ κ) (t₀ : ℝ) :
    ContDiffOn ℝ n (shiftedInverse κ t₀) (Set.Ico t₀ (t₀ + τ)) := by
  rw [isClassK_def] at hK
  have hsub : ContDiffOn ℝ n (fun s : ℝ ↦ s - t₀) (Set.Ico t₀ (t₀ + τ)) := by fun_prop
  have hcomp : ContDiffOn ℝ n (fun s : ℝ ↦ κ (s - t₀)) (Set.Ico t₀ (t₀ + τ)) :=
    hK.2.1.comp hsub fun s hs ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  rw [show shiftedInverse κ t₀ = fun s ↦ κ (s - t₀) + t₀ from rfl]
  exact hcomp.add contDiffOn_const

private lemma derivWithin_comp_sub_const_of_maps {h : ℝ → ℝ} {s s' : Set ℝ} {t₀ t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hmap : MapsTo (fun u ↦ u - t₀) s s')
    (hmap' : MapsTo (fun y ↦ y + t₀) s' s) :
    derivWithin (fun u ↦ h (u - t₀)) s t = derivWithin h s' (t - t₀) := by
  by_cases hd : DifferentiableWithinAt ℝ h s' (t - t₀)
  · have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - t₀) 1 s t :=
      ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun u ↦ h (u - t₀)) (derivWithin h s' (t - t₀)) s t := by
      simpa [Function.comp_def] using (hd.hasDerivWithinAt.comp t hsub hmap)
    exact hcomp.derivWithin hs
  · have hd' : ¬ DifferentiableWithinAt ℝ (fun u ↦ h (u - t₀)) s t := by
      intro hcomp
      have hadd : HasDerivWithinAt (fun y : ℝ ↦ y + t₀) 1 s' (t - t₀) :=
        ((hasDerivAt_id' (t - t₀)).add_const t₀).hasDerivWithinAt
      have hcomp' :
          HasDerivWithinAt (fun u ↦ h (u - t₀)) (derivWithin (fun u ↦ h (u - t₀)) s t) s
            (t - t₀ + t₀) := by
        rw [sub_add_cancel]
        exact hcomp.hasDerivWithinAt
      have hback := hcomp'.comp (t - t₀) hadd hmap'
      have heq : (fun u ↦ h (u - t₀)) ∘ (fun y ↦ y + t₀) = h := by
        ext y; simp
      rw [heq] at hback
      exact hd hback.differentiableWithinAt
    rw [derivWithin_zero_of_not_differentiableWithinAt hd',
      derivWithin_zero_of_not_differentiableWithinAt hd]

private lemma iteratedDerivWithin_comp_sub_const_of_maps {k : ℕ} {g : ℝ → ℝ}
    {s s' : Set ℝ} (t₀ : ℝ) (hs : UniqueDiffOn ℝ s)
    (hmap : MapsTo (fun u ↦ u - t₀) s s') (hmap' : MapsTo (fun y ↦ y + t₀) s' s) :
    ∀ t ∈ s, iteratedDerivWithin k (fun u ↦ g (u - t₀)) s t =
      iteratedDerivWithin k g s' (t - t₀) := by
  induction k generalizing g with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hcongr :
        derivWithin (iteratedDerivWithin k (fun u ↦ g (u - t₀)) s) s t =
          derivWithin (fun u ↦ iteratedDerivWithin k g s' (u - t₀)) s t :=
      derivWithin_congr (fun u hu ↦ ih u hu) (ih t ht)
    rw [hcongr]
    exact derivWithin_comp_sub_const_of_maps (hs t ht) hmap hmap'

private lemma iteratedDerivWithin_add_const_succ (k : ℕ) (g : ℝ → ℝ)
    (c : ℝ) (s : Set ℝ) (t : ℝ) :
    iteratedDerivWithin (k + 1) (fun u ↦ g u + c) s t = iteratedDerivWithin (k + 1) g s t := by
  induction k generalizing g t with
  | zero =>
    simp only [zero_add, iteratedDerivWithin_one]
    by_cases hs : UniqueDiffWithinAt ℝ s t
    · by_cases hd : DifferentiableWithinAt ℝ g s t
      · exact (hd.hasDerivWithinAt.add_const c).derivWithin hs |>.trans
          (hd.hasDerivWithinAt.derivWithin hs).symm
      · have hd' : ¬ DifferentiableWithinAt ℝ (fun u ↦ g u + c) s t := fun h ↦ by
          have hsub := h.hasDerivWithinAt.sub_const c
          simp only [add_sub_cancel_right] at hsub
          exact hd hsub.differentiableWithinAt
        rw [derivWithin_zero_of_not_differentiableWithinAt hd',
          derivWithin_zero_of_not_differentiableWithinAt hd]
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hs,
        derivWithin_zero_of_not_uniqueDiffWithinAt hs]
  | succ k ih =>
    rw [iteratedDerivWithin_succ (n := k + 1), iteratedDerivWithin_succ (n := k + 1)]
    exact derivWithin_congr (fun u _ ↦ ih g u) (ih g t)

/-- Higher-order derivative shift identity for $\tilde{\mu}(t) = \mu(t - t_0) + t_0$: for all
$k \ge 1$ and $t \in [t_0, \infty)$,
$$\tilde{\mu}^{(k)}(t) = \mu^{(k)}(t - t_0).$$ -/
theorem iteratedDerivWithin_shiftedForward {k : ℕ} (hk : 1 ≤ k) (μ : ℝ → ℝ) (t₀ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    iteratedDerivWithin k (shiftedForward μ t₀) (Set.Ici t₀) t =
      iteratedDerivWithin k μ (Set.Ici 0) (t - t₀) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show shiftedForward μ t₀ = fun u ↦ μ (u - t₀) + t₀ from rfl,
    iteratedDerivWithin_add_const_succ]
  exact iteratedDerivWithin_comp_sub_const_of_maps t₀ (uniqueDiffOn_Ici t₀)
    (fun u hu ↦ sub_nonneg.mpr hu) (fun y hy ↦ by simp only [mem_Ici]; linarith [hy.out]) t ht

/-- Higher-order derivative shift identity for $\tilde{\kappa}(s) = \kappa(s - t_0) + t_0$: for all
$k \ge 1$ and $s \in [t_0, t_0 + \tau)$,
$$\tilde{\kappa}^{(k)}(s) = \kappa^{(k)}(s - t_0).$$ -/
theorem iteratedDerivWithin_shiftedInverse {k : ℕ} (hk : 1 ≤ k) (κ : ℝ → ℝ) (t₀ τ : ℝ)
    {s : ℝ} (hs : s ∈ Set.Ico t₀ (t₀ + τ)) :
    iteratedDerivWithin k (shiftedInverse κ t₀) (Set.Ico t₀ (t₀ + τ)) s =
      iteratedDerivWithin k κ (Set.Ico 0 τ) (s - t₀) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show shiftedInverse κ t₀ = fun u ↦ κ (u - t₀) + t₀ from rfl,
    iteratedDerivWithin_add_const_succ]
  exact iteratedDerivWithin_comp_sub_const_of_maps (s' := Set.Ico 0 τ) t₀
    (uniqueDiffOn_Ico t₀ (t₀ + τ)) (fun u hu ↦ ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
    (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) s hs

/-- First-derivative shift identity $\dot{\tilde{\mu}}(t) = \dot{\mu}(t - t_0)$ for
$t \in [t_0, \infty)$. -/
theorem derivWithin_shiftedForward (μ : ℝ → ℝ) (t₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    derivWithin (shiftedForward μ t₀) (Set.Ici t₀) t =
      derivWithin μ (Set.Ici 0) (t - t₀) := by
  simpa only [iteratedDerivWithin_one] using
    iteratedDerivWithin_shiftedForward le_rfl μ t₀ ht

/-- First-derivative shift identity $\dot{\tilde{\kappa}}(s) = \dot{\kappa}(s - t_0)$ for
$s \in [t_0, t_0 + \tau)$. -/
theorem derivWithin_shiftedInverse (κ : ℝ → ℝ) (t₀ τ : ℝ)
    {s : ℝ} (hs : s ∈ Set.Ico t₀ (t₀ + τ)) :
    derivWithin (shiftedInverse κ t₀) (Set.Ico t₀ (t₀ + τ)) s =
      derivWithin κ (Set.Ico 0 τ) (s - t₀) := by
  simpa only [iteratedDerivWithin_one] using
    iteratedDerivWithin_shiftedInverse le_rfl κ t₀ τ hs

/-- Matrix invariance $\mathfrak{B}_n[\tilde{\mu}(t)] = \mathfrak{B}_n[\mu(t - t_0)]$ for
$t \in [t_0, \infty)$. -/
theorem bellTransformMatrix_shiftedForward (n : ℕ) (μ : ℝ → ℝ) (t₀ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    bellTransformMatrix n (derivWithinSeq (shiftedForward μ t₀) (Set.Ici t₀) t) =
      bellTransformMatrix n (derivWithinSeq μ (Set.Ici 0) (t - t₀)) :=
  bellTransformMatrix_congr n fun m hm ↦ by
    simp only [derivWithinSeq_def]
    exact iteratedDerivWithin_shiftedForward hm μ t₀ ht

/-- Matrix invariance $\mathfrak{B}_n[\tilde{\kappa}(s)] = \mathfrak{B}_n[\kappa(s - t_0)]$ for
$s \in [t_0, t_0 + \tau)$. -/
theorem bellTransformMatrix_shiftedInverse (n : ℕ) (κ : ℝ → ℝ) (t₀ τ : ℝ)
    {s : ℝ} (hs : s ∈ Set.Ico t₀ (t₀ + τ)) :
    bellTransformMatrix n (derivWithinSeq (shiftedInverse κ t₀) (Set.Ico t₀ (t₀ + τ)) s) =
      bellTransformMatrix n (derivWithinSeq κ (Set.Ico 0 τ) (s - t₀)) :=
  bellTransformMatrix_congr n fun m hm ↦ by
    simp only [derivWithinSeq_def]
    exact iteratedDerivWithin_shiftedInverse hm κ t₀ τ hs

/-- Vector invariance $\mathfrak{b}_n[\tilde{\mu}(t)] = \mathfrak{b}_n[\mu(t - t_0)]$ for
$t \in [t_0, \infty)$. -/
theorem bellTransformVec_shiftedForward (n : ℕ) (μ : ℝ → ℝ) (t₀ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    bellTransformVec n (derivWithinSeq (shiftedForward μ t₀) (Set.Ici t₀) t) =
      bellTransformVec n (derivWithinSeq μ (Set.Ici 0) (t - t₀)) :=
  bellTransformVec_congr n fun m hm ↦ by
    simp only [derivWithinSeq_def]
    exact iteratedDerivWithin_shiftedForward hm μ t₀ ht

/-- Vector invariance $\mathfrak{b}_n[\tilde{\kappa}(s)] = \mathfrak{b}_n[\kappa(s - t_0)]$ for
$s \in [t_0, t_0 + \tau)$. -/
theorem bellTransformVec_shiftedInverse (n : ℕ) (κ : ℝ → ℝ) (t₀ τ : ℝ)
    {s : ℝ} (hs : s ∈ Set.Ico t₀ (t₀ + τ)) :
    bellTransformVec n (derivWithinSeq (shiftedInverse κ t₀) (Set.Ico t₀ (t₀ + τ)) s) =
      bellTransformVec n (derivWithinSeq κ (Set.Ico 0 τ) (s - t₀)) :=
  bellTransformVec_congr n fun m hm ↦ by
    simp only [derivWithinSeq_def]
    exact iteratedDerivWithin_shiftedInverse hm κ t₀ τ hs

end ShiftedMaps

end Papers.arxiv_2112_08496

end
