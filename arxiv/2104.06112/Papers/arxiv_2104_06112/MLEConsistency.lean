module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2104_06112.Defs
public import Papers.arxiv_2104_06112.Likelihood
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2104_06112.CauchyKL
import Papers.arxiv_2104_06112.EmpiricalProcess

/-!
# Exponential Tightness and Exponential Consistency of the Cauchy MLE

This module establishes the large-deviation exponential tightness and exponential consistency
of the maximum likelihood estimator `cauchyMLE` (`θ̂_n`) for the two-parameter Cauchy family
`cauchyUHP θ` in `arXiv:2104.06112v2` under standard Lean axioms:

* **Lemma 6.1 (`\label{LDP-cpt}`)**: Compactness of the hyperbolic Cayley balls
  `mleCompactSet θ m = {t ∈ ℍ | ‖h(t, θ)‖² ≤ m / (m + 1)}` and exponential decay
  `P(θ̂_n ∉ K) = O(α^n)` (`α ∈ (0, 1)`) outside a compact neighborhood `K ⊆ ℍ` of `θ`.
* **Proposition 6.4 (`\label{LD-consistent}`)**: Exponential consistency
  `P(‖θ̂_n - θ‖ ≥ ε) = O(β^n)` (`β ∈ (0, 1)`) for every `ε > 0`, deduced via the uniform
  empirical-process large deviation upper bound on `K →ᵇ ℝ` (`EmpiricalProcess.lean`), together
  with weak consistency of `cauchyMLETuple` under product measures `Measure.pi`.

## Main declarations

* `Papers.«arxiv-2104.06112».mleCompactSet`
* `Papers.«arxiv-2104.06112».isCompact_mleCompactSet`
* `Papers.«arxiv-2104.06112».exists_compact_cauchyMLE_compl_bound`
* `Papers.«arxiv-2104.06112».exists_compact_cauchyMLE_compl_isBigO`
* `Papers.«arxiv-2104.06112».cauchyMLE_dist_ge_bound`
* `Papers.«arxiv-2104.06112».cauchyMLE_dist_ge_isBigO`
* `Papers.«arxiv-2104.06112».tendsto_cauchyMLETuple_dist_gt_zero`

## Source correspondence

* Section 6.1 (`2-LDP-GM-revision.tex`, lines 487–695): Lemma 6.1 (`\label{LDP-cpt}`) and
  Proposition 6.4 (`\label{LD-consistent}`).
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set Asymptotics
open scoped ENNReal NNReal Real

/-! ### 0. Canonical coordinate transfer for `cauchyMLE` -/

private noncomputable def canonicalMeasure (θ : ℍ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ cauchyUHP θ

private def canonicalSeq (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω k

private theorem iIndepFun_canonicalSeq (θ : ℍ) :
    iIndepFun canonicalSeq (canonicalMeasure θ) :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ cauchyUHP θ)
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

private theorem hasLaw_canonicalSeq (θ : ℍ) (k : ℕ) :
    HasLaw (canonicalSeq k) (cauchyUHP θ) (canonicalMeasure θ) :=
  ⟨(measurable_pi_apply k).aemeasurable,
    MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ cauchyUHP θ) k⟩

private instance instIsProbabilityMeasureCanonicalMeasure (θ : ℍ) :
    IsProbabilityMeasure (canonicalMeasure θ) :=
  (hasLaw_canonicalSeq θ 0).isProbabilityMeasure

private theorem cauchyMLE_measure_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) (n : ℕ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {S : Set ℍ} (hS : MeasurableSet S) :
    P {ω | cauchyMLE X n ω ∈ S} =
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) {x | cauchyMLETuple n x ∈ S} := by
  have hpi : HasLaw (fun ω (j : Fin n) ↦ X j ω) (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi fun j ↦ hlaw j
  have hmeas : MeasurableSet {x : Fin n → ℝ | cauchyMLETuple n x ∈ S} :=
    measurable_cauchyMLETuple n hS
  have hpre : {ω | cauchyMLE X n ω ∈ S} =
      (fun ω (j : Fin n) ↦ X j ω) ⁻¹' {x | cauchyMLETuple n x ∈ S} := by
    ext ω; simp [cauchyMLE_apply]
  rw [hpre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hmeas, hpi.map_eq]

private theorem cauchyMLE_measureReal_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) (n : ℕ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {S : Set ℍ} (hS : MeasurableSet S) :
    P.real {ω | cauchyMLE X n ω ∈ S} =
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real {x | cauchyMLETuple n x ∈ S} := by
  simp only [Measure.real, cauchyMLE_measure_eq_pi θ n hind hlaw hS]

private theorem cauchyMLE_measureReal_eq_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) (n : ℕ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {S : Set ℍ} (hS : MeasurableSet S) :
    P.real {ω | cauchyMLE X n ω ∈ S} =
      (canonicalMeasure θ).real {ω | cauchyMLE canonicalSeq n ω ∈ S} := by
  rw [cauchyMLE_measureReal_eq_pi θ n hind hlaw hS,
    cauchyMLE_measureReal_eq_pi θ n (iIndepFun_canonicalSeq θ) (hasLaw_canonicalSeq θ) hS]

/-! ### 1. Lemma 6.1 (`\label{LDP-cpt}`): Compactness and exponential tightness of the MLE -/

/-- Closed hyperbolic Cayley ball `K_m = {t ∈ ℍ | ‖h(t, θ)‖² ≤ m / (m + 1)}`. -/
noncomputable def mleCompactSet (θ : ℍ) (m : ℕ) : Set ℍ :=
  {t : ℍ | ‖cayleyKernel (t : ℂ) θ‖ ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1)}

theorem mleCompactSet_def (θ : ℍ) (m : ℕ) :
    mleCompactSet θ m =
      {t : ℍ | ‖cayleyKernel (t : ℂ) θ‖ ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1)} := by rfl

@[simp]
theorem mem_mleCompactSet_iff {θ : ℍ} {m : ℕ} {t : ℍ} :
    t ∈ mleCompactSet θ m ↔ ‖cayleyKernel (t : ℂ) θ‖ ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1) := by rfl

/-- The true parameter `θ` belongs to `mleCompactSet θ m` for every `m : ℕ`. -/
theorem mem_mleCompactSet_self (θ : ℍ) (m : ℕ) : θ ∈ mleCompactSet θ m := by
  rw [mem_mleCompactSet_iff, cayleyKernel_self, norm_zero, sq, mul_zero]
  positivity

private theorem one_sub_norm_cayleyKernel_sq (z t : ℍ) :
    1 - ‖cayleyKernel (z : ℂ) t‖ ^ 2 =
      4 * z.im * t.im / ‖(z : ℂ) - starRingEnd ℂ (t : ℂ)‖ ^ 2 := by
  have hden_ne : (z : ℂ) - starRingEnd ℂ (t : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg z.im_pos.le t
  have hden_sq : ‖(z : ℂ) - starRingEnd ℂ (t : ℂ)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_ne)
  rw [cayleyKernel_apply, norm_div, div_pow, one_sub_div hden_sq]
  congr 1
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sub_neg_eq_add]
  ring

private theorem norm_cayleyKernel_uhp_lt_one (z t : ℍ) :
    ‖cayleyKernel (z : ℂ) t‖ < 1 := by
  have hpos : 0 < 1 - ‖cayleyKernel (z : ℂ) t‖ ^ 2 := by
    rw [one_sub_norm_cayleyKernel_sq]
    have hden : 0 < ‖(z : ℂ) - starRingEnd ℂ (t : ℂ)‖ :=
      norm_pos_iff.mpr (sub_conj_ne_zero_of_im_nonneg z.im_pos.le t)
    have hz : 0 < z.im := z.im_pos
    have ht : 0 < t.im := t.im_pos
    positivity
  nlinarith [norm_nonneg (cayleyKernel (z : ℂ) t)]

private theorem norm_cayleyKernel_comm (z t : ℍ) :
    ‖cayleyKernel (z : ℂ) t‖ = ‖cayleyKernel (t : ℂ) z‖ := by
  rw [cayleyKernel_apply, cayleyKernel_apply, norm_div, norm_div, norm_sub_rev (z : ℂ) (t : ℂ)]
  congr 1
  have hconj : starRingEnd ℂ ((z : ℂ) - starRingEnd ℂ (t : ℂ)) =
      starRingEnd ℂ (z : ℂ) - (t : ℂ) := by
    rw [map_sub, Complex.conj_conj]
  rw [← Complex.norm_conj ((z : ℂ) - starRingEnd ℂ (t : ℂ)), hconj, norm_sub_rev]

private theorem mobiusFromDisc_cayleyKernel (θ t : ℍ) :
    mobiusFromDisc θ (cayleyKernel (t : ℂ) θ) = (t : ℂ) := by
  have hden : (t : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg t.im_pos.le θ
  have hθ_conj : (θ : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg θ.im_pos.le θ
  have h1w : 1 - cayleyKernel (t : ℂ) θ =
      ((θ : ℂ) - starRingEnd ℂ (θ : ℂ)) / ((t : ℂ) - starRingEnd ℂ (θ : ℂ)) := by
    rw [cayleyKernel_apply, one_sub_div hden]; congr 1; ring
  have h1w_ne : 1 - cayleyKernel (t : ℂ) θ ≠ 0 := by
    rw [h1w]; exact div_ne_zero hθ_conj hden
  rw [mobiusFromDisc_apply, div_eq_iff h1w_ne, h1w, cayleyKernel_apply]
  field_simp [hden]
  ring

private theorem cayleyKernel_mobiusFromDisc (θ : ℍ) {w : ℂ} (hw : w ≠ 1) :
    cayleyKernel (mobiusFromDisc θ w) θ = w := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hθ_conj : (θ : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg θ.im_pos.le θ
  have hden : mobiusFromDisc θ w - starRingEnd ℂ (θ : ℂ) =
      ((θ : ℂ) - starRingEnd ℂ (θ : ℂ)) / (1 - w) := by
    rw [mobiusFromDisc_apply, div_sub' h1w]; congr 1; ring
  have hnum : mobiusFromDisc θ w - (θ : ℂ) =
      (((θ : ℂ) - starRingEnd ℂ (θ : ℂ)) * w) / (1 - w) := by
    rw [mobiusFromDisc_apply, div_sub' h1w]; congr 1; ring
  rw [cayleyKernel_apply, hnum, hden]
  field_simp [h1w, hθ_conj]

/-- Every closed Cayley ball `mleCompactSet θ m` is compact in `ℍ`. -/
theorem isCompact_mleCompactSet (θ : ℍ) (m : ℕ) : IsCompact (mleCompactSet θ m) := by
  let q : ℝ := (m : ℝ) / ((m : ℝ) + 1)
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  let r : ℝ := Real.sqrt q
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq_nn hq_lt1
  let B : Set ℂ := Metric.closedBall (0 : ℂ) r
  have hw_disc : ∀ w : B, w.1 ∈ openUnitDisc := fun w ↦ by
    rw [mem_openUnitDisc_iff]
    exact (mem_closedBall_zero_iff.mp w.2).trans_lt hr_lt1
  let Φ : B → ℍ := fun w ↦ mobiusFromDiscUHP θ (hw_disc w)
  have hΦ_cont : Continuous Φ := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff]
    have h1w : ∀ w : B, 1 - w.1 ≠ 0 := fun w h0 ↦ by
      have hw1 : w.1 = 1 := (sub_eq_zero.mp h0).symm
      have hlt := mem_openUnitDisc_iff.mp (hw_disc w)
      rw [hw1, norm_one] at hlt
      exact lt_irrefl _ hlt
    have hcoe : ((↑) : ℍ → ℂ) ∘ Φ =
        fun w : B ↦ ((θ : ℂ) - starRingEnd ℂ (θ : ℂ) * w.1) / (1 - w.1) := by
      ext w; simp [Φ, mobiusFromDisc_apply]
    rw [hcoe]
    exact (continuous_const.sub (continuous_const.mul continuous_subtype_val)).div
      (continuous_const.sub continuous_subtype_val) h1w
  have hrange : Set.range Φ = mleCompactSet θ m := by
    ext t
    constructor
    · rintro ⟨w, rfl⟩
      rw [mem_mleCompactSet_iff]
      have hw1 : w.1 ≠ 1 := by
        intro h1
        have hlt := mem_openUnitDisc_iff.mp (hw_disc w)
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
      dsimp only [Φ]
      rw [coe_mobiusFromDiscUHP, cayleyKernel_mobiusFromDisc θ hw1]
      have hle : ‖w.1‖ ≤ r := mem_closedBall_zero_iff.mp w.2
      calc ‖w.1‖ ^ 2
        _ ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg w.1]) hle
        _ = q := Real.sq_sqrt hq_nn
    · intro ht
      rw [mem_mleCompactSet_iff] at ht
      let w : ℂ := cayleyKernel (t : ℂ) θ
      have hw_r : ‖w‖ ≤ r := by
        dsimp [r]; exact Real.le_sqrt_of_sq_le ht
      refine ⟨⟨w, mem_closedBall_zero_iff.mpr hw_r⟩, ?_⟩
      ext
      dsimp only [Φ]
      rw [coe_mobiusFromDiscUHP]
      exact mobiusFromDisc_cayleyKernel θ t
  rw [← hrange]
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) r)
  exact isCompact_range hΦ_cont

private theorem nonempty_compl_mleCompactSet (θ : ℍ) (m : ℕ) :
    ((mleCompactSet θ m)ᶜ : Set ℍ).Nonempty := by
  have him : 0 < θ.im := θ.im_pos
  let c : ℝ := (4 * (m : ℝ) + 4) * θ.im
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let t : ℍ := ⟨(θ.re : ℂ) + (c : ℂ) * Complex.I, by simp [hc_pos]⟩
  refine ⟨t, ?_⟩
  rw [mem_compl_iff, mem_mleCompactSet_iff]
  push Not
  have hnum : (t : ℂ) - (θ : ℂ) = (((4 * (m : ℝ) + 3) * θ.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [t]
    · simp [t, c]; ring
  have hden : (t : ℂ) - starRingEnd ℂ (θ : ℂ) =
      (((4 * (m : ℝ) + 5) * θ.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [t]
    · simp [t, c]; ring
  have hnorm_num : ‖(t : ℂ) - (θ : ℂ)‖ = (4 * (m : ℝ) + 3) * θ.im := by
    rw [hnum, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnorm_den : ‖(t : ℂ) - starRingEnd ℂ (θ : ℂ)‖ = (4 * (m : ℝ) + 5) * θ.im := by
    rw [hden, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [cayleyKernel_apply, norm_div, hnorm_num, hnorm_den,
    mul_div_mul_right _ _ him.ne', div_pow,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private noncomputable def blockKernelTerm (θ : ℍ) (x : Fin 4 → ℝ) (t : ℍ) : ℝ :=
  (4 : ℝ)⁻¹ * ‖∑ j : Fin 4, (cayleyKernel (x j : ℂ) t / cayleyKernel (θ : ℂ) t - 1)‖

private noncomputable def blockSup (θ : ℍ) (m : ℕ) (x : Fin 4 → ℝ) : ℝ :=
  ⨆ t : ((mleCompactSet θ m)ᶜ : Set ℍ), blockKernelTerm θ x t.1

private theorem inv_norm_cayleyKernel_le_sqrt_two {θ t : ℍ} {m : ℕ} (hm : 1 ≤ m)
    (ht : t ∈ (mleCompactSet θ m)ᶜ) :
    1 / ‖cayleyKernel (θ : ℂ) t‖ ≤ Real.sqrt 2 ∧ cayleyKernel (θ : ℂ) t ≠ 0 := by
  rw [mem_compl_iff, mem_mleCompactSet_iff] at ht
  push Not at ht
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hhalf : (1 : ℝ) / 2 ≤ (m : ℝ) / ((m : ℝ) + 1) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
  have hgt : (1 : ℝ) / 2 < ‖cayleyKernel (θ : ℂ) t‖ ^ 2 := by
    rw [norm_cayleyKernel_comm θ t]; exact hhalf.trans_lt ht
  have hpos : 0 < ‖cayleyKernel (θ : ℂ) t‖ := by
    by_contra hle
    have h0 : ‖cayleyKernel (θ : ℂ) t‖ = 0 :=
      le_antisymm (le_of_not_gt hle) (norm_nonneg _)
    rw [h0] at hgt; norm_num at hgt
  refine ⟨?_, norm_ne_zero_iff.mp hpos.ne'⟩
  rw [div_le_iff₀ hpos]
  have hsq : 1 ≤ (Real.sqrt 2 * ‖cayleyKernel (θ : ℂ) t‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt two_pos.le]; linarith
  have hnn : 0 ≤ Real.sqrt 2 * ‖cayleyKernel (θ : ℂ) t‖ :=
    mul_nonneg (Real.sqrt_nonneg 2) hpos.le
  nlinarith

private theorem norm_cayleyKernel_div_sub_one_le {θ t : ℍ} {m : ℕ} (hm : 1 ≤ m)
    (ht : t ∈ (mleCompactSet θ m)ᶜ) (y : ℝ) :
    ‖cayleyKernel (y : ℂ) t / cayleyKernel (θ : ℂ) t - 1‖ ≤ 1 + Real.sqrt 2 := by
  have hinv := (inv_norm_cayleyKernel_le_sqrt_two hm ht).1
  calc ‖cayleyKernel (y : ℂ) t / cayleyKernel (θ : ℂ) t - 1‖
    _ ≤ ‖cayleyKernel (y : ℂ) t / cayleyKernel (θ : ℂ) t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 / ‖cayleyKernel (θ : ℂ) t‖ + 1 := by
      rw [norm_div, norm_cayleyKernel_ofReal, norm_one]
    _ ≤ 1 + Real.sqrt 2 := by linarith

private theorem blockKernelTerm_bounds {θ t : ℍ} {m : ℕ} (hm : 1 ≤ m)
    (ht : t ∈ (mleCompactSet θ m)ᶜ) (x : Fin 4 → ℝ) :
    0 ≤ blockKernelTerm θ x t ∧ blockKernelTerm θ x t ≤ 1 + Real.sqrt 2 := by
  refine ⟨by dsimp [blockKernelTerm]; positivity, ?_⟩
  dsimp [blockKernelTerm]
  calc (4 : ℝ)⁻¹ * ‖∑ j : Fin 4, (cayleyKernel (x j : ℂ) t / cayleyKernel (θ : ℂ) t - 1)‖
    _ ≤ (4 : ℝ)⁻¹ * ∑ j : Fin 4,
        ‖cayleyKernel (x j : ℂ) t / cayleyKernel (θ : ℂ) t - 1‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (4 : ℝ)⁻¹ * ∑ _ : Fin 4, (1 + Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ norm_cayleyKernel_div_sub_one_le hm ht (x j))
        (by positivity)
    _ = 1 + Real.sqrt 2 := by simp; ring

private theorem bddAbove_blockKernelTerm {θ : ℍ} {m : ℕ} (hm : 1 ≤ m) (x : Fin 4 → ℝ) :
    BddAbove (Set.range fun t : ((mleCompactSet θ m)ᶜ : Set ℍ) ↦ blockKernelTerm θ x t.1) :=
  ⟨1 + Real.sqrt 2, by rintro _ ⟨t, rfl⟩; exact (blockKernelTerm_bounds hm t.2 x).2⟩

private theorem blockSup_bounds {θ : ℍ} {m : ℕ} (hm : 1 ≤ m) (x : Fin 4 → ℝ) :
    0 ≤ blockSup θ m x ∧ blockSup θ m x ≤ 1 + Real.sqrt 2 := by
  have : Nonempty ((mleCompactSet θ m)ᶜ : Set ℍ) := (nonempty_compl_mleCompactSet θ m).to_subtype
  obtain ⟨t₀⟩ := ‹Nonempty ((mleCompactSet θ m)ᶜ : Set ℍ)›
  refine ⟨le_ciSup_of_le (bddAbove_blockKernelTerm hm x) t₀
    (blockKernelTerm_bounds hm t₀.2 x).1,
    ciSup_le fun t ↦ (blockKernelTerm_bounds hm t.2 x).2⟩

private theorem blockSup_antitone {θ : ℍ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    (x : Fin 4 → ℝ) :
    blockSup θ m₂ x ≤ blockSup θ m₁ x := by
  have : Nonempty ((mleCompactSet θ m₂)ᶜ : Set ℍ) :=
    (nonempty_compl_mleCompactSet θ m₂).to_subtype
  refine ciSup_le fun t ↦ ?_
  have hsub : t.1 ∈ (mleCompactSet θ m₁)ᶜ := by
    intro hmem
    apply t.2
    rw [mem_mleCompactSet_iff] at hmem ⊢
    refine hmem.trans ?_
    have hm : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hle
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact le_ciSup (bddAbove_blockKernelTerm hm₁ x) ⟨t.1, hsub⟩

private theorem measurable_blockSup {θ : ℍ} {m : ℕ} (hm : 1 ≤ m) :
    Measurable (blockSup θ m) := by
  have : Nonempty ((mleCompactSet θ m)ᶜ : Set ℍ) :=
    (nonempty_compl_mleCompactSet θ m).to_subtype
  refine LowerSemicontinuous.measurable ?_
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have heq : blockSup θ m ⁻¹' Set.Ioi c =
      ⋃ t : ((mleCompactSet θ m)ᶜ : Set ℍ), {x : Fin 4 → ℝ | c < blockKernelTerm θ x t.1} := by
    ext x
    simp only [mem_preimage, mem_Ioi, blockSup, lt_ciSup_iff (bddAbove_blockKernelTerm hm x),
      mem_iUnion, mem_ofPred_eq]
  rw [heq]
  refine isOpen_iUnion fun t ↦ isOpen_lt continuous_const ?_
  dsimp [blockKernelTerm]
  have hsum : Continuous (fun x : Fin 4 → ℝ ↦
      ∑ j : Fin 4, (cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1)) := by
    have hcont_j : ∀ j : Fin 4, Continuous (fun x : Fin 4 → ℝ ↦
        cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1) := fun j ↦
      (((continuous_cayleyKernel_ofReal t.1).comp (continuous_apply j)).div_const _).sub
        continuous_const
    exact Finset.induction_on (Finset.univ : Finset (Fin 4)) continuous_const
      fun a s ha ih ↦ by
        simp only [Finset.sum_insert ha]
        exact (hcont_j a).add ih
  exact continuous_const.mul hsum.norm

private theorem norm_cayleyKernel_div_sub_one_eq (θ t : ℍ) (ht : t ≠ θ) (y : ℝ) :
    ‖cayleyKernel (y : ℂ) t / cayleyKernel (θ : ℂ) t - 1‖ =
      2 * t.im * ‖(y : ℂ) - (θ : ℂ)‖ /
        (‖(y : ℂ) - starRingEnd ℂ (t : ℂ)‖ * ‖(θ : ℂ) - (t : ℂ)‖) := by
  have hyt : (y : ℂ) - starRingEnd ℂ (t : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero y t
  have hθt_conj : (θ : ℂ) - starRingEnd ℂ (t : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg θ.im_pos.le t
  have hθt : (θ : ℂ) - (t : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ ht (UpperHalfPlane.ext h.symm)
  have hker_ne : cayleyKernel (θ : ℂ) t ≠ 0 := by
    rw [cayleyKernel_apply]; exact div_ne_zero hθt hθt_conj
  have hid : cayleyKernel (y : ℂ) t / cayleyKernel (θ : ℂ) t - 1 =
      (((t : ℂ) - starRingEnd ℂ (t : ℂ)) * ((y : ℂ) - (θ : ℂ))) /
        (((y : ℂ) - starRingEnd ℂ (t : ℂ)) * ((θ : ℂ) - (t : ℂ))) := by
    rw [div_sub_one hker_ne, cayleyKernel_apply, cayleyKernel_apply]
    field_simp [hyt, hθt_conj, hθt]
    ring
  have htsub : (t : ℂ) - starRingEnd ℂ (t : ℂ) = 2 * Complex.I * (t.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hid, htsub, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg t.im_pos.le, norm_mul]

private theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  have hsq : (2 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq two_pos.le)

private theorem ciInf_blockSup_le_of_injective (θ : ℍ) {x : Fin 4 → ℝ}
    (hx : Function.Injective x) :
    (⨅ k : ℕ, blockSup θ (k + 1) x) ≤ (1 + Real.sqrt 2) / 4 := by
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ blockSup θ (k + 1) x) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (blockSup_bounds (Nat.succ_le_succ (Nat.zero_le k)) x).1⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have him : 0 < θ.im := θ.im_pos
  let Mx : ℝ := 1 + ∑ j : Fin 4, ‖(x j : ℂ) - (θ : ℂ)‖
  have hMx_pos : 0 < Mx := by
    dsimp [Mx]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hMx_ge : ∀ j : Fin 4, ‖(x j : ℂ) - (θ : ℂ)‖ ≤ Mx := fun j ↦ by
    dsimp [Mx]
    linarith [Finset.single_le_sum (fun i _ ↦ norm_nonneg ((x i : ℂ) - (θ : ℂ)))
      (Finset.mem_univ j)]
  let R : ℝ := 2 * Mx / δ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := ⟨(0, 1), by decide⟩
  let dmin : ℝ := (pairs.inf' hpairs_ne fun p ↦ |x p.1 - x p.2|) / 2
  have hdmin_pos : 0 < dmin := by
    dsimp [dmin]
    refine half_pos ((Finset.lt_inf'_iff hpairs_ne).mpr fun p hp ↦ ?_)
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact abs_pos.mpr (sub_ne_zero.mpr (hx.ne hne))
  let K_num : ℝ := Mx * (R + 2 * θ.im) ^ 2 / (dmin * θ.im ^ 2 * δ)
  let k₀ : ℕ := Nat.ceil K_num
  refine ciInf_le_of_le hbdd k₀ ?_
  have : Nonempty ((mleCompactSet θ (k₀ + 1))ᶜ : Set ℍ) :=
    (nonempty_compl_mleCompactSet θ (k₀ + 1)).to_subtype
  refine ciSup_le fun t ↦ ?_
  have ht_ne : t.1 ≠ θ := fun heq ↦ by
    apply t.2; rw [heq]; exact mem_mleCompactSet_self θ (k₀ + 1)
  by_cases hfar : R ≤ ‖(t.1 : ℂ) - (θ : ℂ)‖
  · have hterm_le : ∀ j : Fin 4,
        ‖cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1‖ ≤ δ := fun j ↦ by
      rw [norm_cayleyKernel_div_sub_one_eq θ t.1 ht_ne (x j)]
      have him_le : t.1.im ≤ ‖(x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)‖ := by
        have him_eq : ((x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)).im = t.1.im := by simp
        calc t.1.im
          _ ≤ |t.1.im| := le_abs_self _
          _ = |((x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)).im| := by rw [him_eq]
          _ ≤ ‖(x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)‖ := Complex.abs_im_le_norm _
      have hxt_pos : 0 < ‖(x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)‖ := t.1.im_pos.trans_le him_le
      have hfar' : R ≤ ‖(θ : ℂ) - (t.1 : ℂ)‖ := by rwa [norm_sub_rev]
      calc 2 * t.1.im * ‖(x j : ℂ) - (θ : ℂ)‖ /
            (‖(x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)‖ * ‖(θ : ℂ) - (t.1 : ℂ)‖)
        _ ≤ 2 * ‖(x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)‖ * Mx /
            (‖(x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)‖ * R) := by
          refine div_le_div₀ (by positivity) ?_ (mul_pos hxt_pos hR_pos)
            (mul_le_mul_of_nonneg_left hfar' hxt_pos.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_left him_le two_pos.le) (hMx_ge j)
            (norm_nonneg _) (by positivity)
        _ = 2 * Mx / R := by field_simp [hxt_pos.ne', hR_pos.ne']
        _ ≤ δ := by
          rw [div_le_iff₀ hR_pos]; dsimp [R]
          have hmul : (2 * Mx / δ + 1) * δ = 2 * Mx + δ := by field_simp [hδ.ne']
          linarith
    have hsum : blockKernelTerm θ x t.1 ≤ δ := by
      dsimp [blockKernelTerm]
      calc (4 : ℝ)⁻¹ *
            ‖∑ j : Fin 4, (cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1)‖
        _ ≤ (4 : ℝ)⁻¹ * ∑ j : Fin 4,
            ‖cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (4 : ℝ)⁻¹ * ∑ _ : Fin 4, δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_le j) (by positivity)
        _ = δ := by simp
    have hpos_c : 0 ≤ (1 + Real.sqrt 2) / 4 := by positivity
    linarith
  · have hnear : ‖(t.1 : ℂ) - (θ : ℂ)‖ < R := lt_of_not_ge hfar
    have hdist_lb : θ.im / 2 ≤ ‖(θ : ℂ) - (t.1 : ℂ)‖ := by
      have hinv := (inv_norm_cayleyKernel_le_sqrt_two (Nat.succ_le_succ (Nat.zero_le k₀)) t.2).1
      have hker_ge : (1 : ℝ) / 2 ≤ ‖cayleyKernel (t.1 : ℂ) θ‖ := by
        rw [norm_cayleyKernel_comm t.1 θ]
        have hpos : 0 < ‖cayleyKernel (θ : ℂ) t.1‖ :=
          norm_pos_iff.mpr
            (inv_norm_cayleyKernel_le_sqrt_two (Nat.succ_le_succ (Nat.zero_le k₀)) t.2).2
        have hle2 : 1 / ‖cayleyKernel (θ : ℂ) t.1‖ ≤ 2 := hinv.trans sqrt_two_le_two
        rw [div_le_iff₀ hpos] at hle2
        linarith
      have hden_ge : θ.im ≤ ‖(t.1 : ℂ) - starRingEnd ℂ (θ : ℂ)‖ :=
        im_le_norm_sub_conj_of_im_nonneg t.1.im_pos.le θ
      rw [cayleyKernel_apply, norm_div, le_div_iff₀ (him.trans_le hden_ge)] at hker_ge
      rw [norm_sub_rev]
      linarith
    have htim_lt : t.1.im < (R + 2 * θ.im) ^ 2 / (4 * θ.im * ((k₀ : ℝ) + 2)) := by
      have hmem := t.2
      rw [mem_compl_iff, mem_mleCompactSet_iff] at hmem
      push Not at hmem
      have h1sub : 1 - ‖cayleyKernel (t.1 : ℂ) θ‖ ^ 2 < 1 / ((k₀ : ℝ) + 2) := by
        have hcast : ((k₀ + 1 : ℕ) : ℝ) / (((k₀ + 1 : ℕ) : ℝ) + 1) =
            ((k₀ : ℝ) + 1) / ((k₀ : ℝ) + 2) := by push_cast; ring
        rw [hcast] at hmem
        have h1 : 1 - ((k₀ : ℝ) + 1) / ((k₀ : ℝ) + 2) = 1 / ((k₀ : ℝ) + 2) := by
          field_simp [show (k₀ : ℝ) + 2 ≠ 0 by positivity]; ring
        linarith
      rw [one_sub_norm_cayleyKernel_sq t.1 θ] at h1sub
      have hden_ub : ‖(t.1 : ℂ) - starRingEnd ℂ (θ : ℂ)‖ ≤ R + 2 * θ.im := by
        have hθ_conj : ‖(θ : ℂ) - starRingEnd ℂ (θ : ℂ)‖ = 2 * θ.im := by
          have heq : (θ : ℂ) - starRingEnd ℂ (θ : ℂ) = 2 * Complex.I * (θ.im : ℂ) := by
            apply Complex.ext <;> simp; ring
          rw [heq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg him.le]
        calc ‖(t.1 : ℂ) - starRingEnd ℂ (θ : ℂ)‖
          _ = ‖((t.1 : ℂ) - (θ : ℂ)) + ((θ : ℂ) - starRingEnd ℂ (θ : ℂ))‖ := by ring_nf
          _ ≤ ‖(t.1 : ℂ) - (θ : ℂ)‖ + ‖(θ : ℂ) - starRingEnd ℂ (θ : ℂ)‖ := norm_add_le _ _
          _ ≤ R + 2 * θ.im := by rw [hθ_conj]; linarith
      have hden_pos : 0 < ‖(t.1 : ℂ) - starRingEnd ℂ (θ : ℂ)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_conj_ne_zero_of_im_nonneg t.1.im_pos.le θ))
      rw [div_lt_iff₀ hden_pos] at h1sub
      have hsq_le : ‖(t.1 : ℂ) - starRingEnd ℂ (θ : ℂ)‖ ^ 2 ≤ (R + 2 * θ.im) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ((t.1 : ℂ) - starRingEnd ℂ (θ : ℂ))]) hden_ub
      have hmul_lt : 4 * t.1.im * θ.im < (R + 2 * θ.im) ^ 2 / ((k₀ : ℝ) + 2) := by
        calc 4 * t.1.im * θ.im
          _ < 1 / ((k₀ : ℝ) + 2) * ‖(t.1 : ℂ) - starRingEnd ℂ (θ : ℂ)‖ ^ 2 := h1sub
          _ ≤ 1 / ((k₀ : ℝ) + 2) * (R + 2 * θ.im) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = (R + 2 * θ.im) ^ 2 / ((k₀ : ℝ) + 2) := one_div_mul_eq_div _ _
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hmul_lt
      linarith
    let S_close : Finset (Fin 4) := Finset.univ.filter fun j ↦ |x j - t.1.re| < dmin
    have hcard_close : S_close.card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro j₁ j₂ hj₁ hj₂
      by_contra hne
      have h1 : |x j₁ - t.1.re| < dmin := (Finset.mem_filter.mp hj₁).2
      have h2 : |x j₂ - t.1.re| < dmin := (Finset.mem_filter.mp hj₂).2
      have hp : (j₁, j₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hinf : 2 * dmin ≤ |x j₁ - x j₂| := by
        have hle := Finset.inf'_le (f := fun p : Fin 4 × Fin 4 ↦ |x p.1 - x p.2|) hp
        dsimp [dmin]; linarith
      have htri : |x j₁ - x j₂| ≤ |x j₁ - t.1.re| + |x j₂ - t.1.re| := by
        calc |x j₁ - x j₂|
          _ = |(x j₁ - t.1.re) - (x j₂ - t.1.re)| := by ring_nf
          _ ≤ |x j₁ - t.1.re| + |x j₂ - t.1.re| := abs_sub _ _
      linarith
    have hfar_j : ∀ j ∈ S_closeᶜ,
        ‖cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1‖ ≤ δ := by
      intro j hj
      have hj_ge : dmin ≤ |x j - t.1.re| := by
        simp only [S_close, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact le_of_not_gt hj
      have hre_le : dmin ≤ ‖(x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)‖ := by
        have hre_eq : ((x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)).re = x j - t.1.re := by simp
        exact hj_ge.trans (by rw [← hre_eq]; exact Complex.abs_re_le_norm _)
      rw [norm_cayleyKernel_div_sub_one_eq θ t.1 ht_ne (x j)]
      calc 2 * t.1.im * ‖(x j : ℂ) - (θ : ℂ)‖ /
            (‖(x j : ℂ) - starRingEnd ℂ (t.1 : ℂ)‖ * ‖(θ : ℂ) - (t.1 : ℂ)‖)
        _ ≤ 2 * t.1.im * Mx / (dmin * (θ.im / 2)) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hMx_ge j) (by positivity))
            (by positivity)
            (mul_le_mul hre_le hdist_lb (by positivity) (hdmin_pos.le.trans hre_le))
        _ = 4 * Mx * t.1.im / (dmin * θ.im) := by
          field_simp [him.ne', hdmin_pos.ne']; ring
        _ ≤ 4 * Mx * ((R + 2 * θ.im) ^ 2 / (4 * θ.im * ((k₀ : ℝ) + 2))) / (dmin * θ.im) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htim_lt.le (by positivity)) (by positivity)
        _ = Mx * (R + 2 * θ.im) ^ 2 / (dmin * θ.im ^ 2 * ((k₀ : ℝ) + 2)) := by
          have hk2 : (k₀ : ℝ) + 2 ≠ 0 := by positivity
          field_simp [him.ne', hdmin_pos.ne', hk2]
        _ ≤ δ := by
          have hk_ge : K_num ≤ (k₀ : ℝ) + 2 := by
            have hceil : K_num ≤ k₀ := Nat.le_ceil K_num
            linarith
          have hpos_k : 0 < dmin * θ.im ^ 2 * ((k₀ : ℝ) + 2) := by positivity
          rw [div_le_iff₀ hpos_k]
          have hK_eq : K_num * (dmin * θ.im ^ 2 * δ) = Mx * (R + 2 * θ.im) ^ 2 := by
            dsimp [K_num]
            have hne : dmin * θ.im ^ 2 * δ ≠ 0 := by positivity
            field_simp [hne]
          calc Mx * (R + 2 * θ.im) ^ 2
            _ = K_num * (dmin * θ.im ^ 2 * δ) := hK_eq.symm
            _ ≤ ((k₀ : ℝ) + 2) * (dmin * θ.im ^ 2 * δ) :=
              mul_le_mul_of_nonneg_right hk_ge (by positivity)
            _ = δ * (dmin * θ.im ^ 2 * ((k₀ : ℝ) + 2)) := by ring
    dsimp [blockKernelTerm]
    calc (4 : ℝ)⁻¹ *
          ‖∑ j : Fin 4, (cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1)‖
      _ ≤ (4 : ℝ)⁻¹ * ∑ j : Fin 4,
          ‖cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (4 : ℝ)⁻¹ * ((∑ j ∈ S_close,
            ‖cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1‖) +
          ∑ j ∈ S_closeᶜ,
            ‖cayleyKernel (x j : ℂ) t.1 / cayleyKernel (θ : ℂ) t.1 - 1‖) := by
        rw [Finset.sum_add_sum_compl]
      _ ≤ (4 : ℝ)⁻¹ * ((∑ _ ∈ S_close, (1 + Real.sqrt 2)) + ∑ _ ∈ S_closeᶜ, δ) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact Finset.sum_le_sum fun j _ ↦
            norm_cayleyKernel_div_sub_one_le (Nat.succ_le_succ (Nat.zero_le k₀)) t.2 (x j)
        · exact Finset.sum_le_sum hfar_j
      _ ≤ (4 : ℝ)⁻¹ * (1 * (1 + Real.sqrt 2) + 4 * δ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hc1 : (S_close.card : ℝ) ≤ 1 := by exact_mod_cast hcard_close
        have hc2 : ((S_closeᶜ : Finset (Fin 4)).card : ℝ) ≤ 4 := by
          exact_mod_cast (Finset.card_le_univ S_closeᶜ).trans_eq (Fintype.card_fin 4)
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_right hc1 (by positivity)
        · exact mul_le_mul_of_nonneg_right hc2 hδ.le
      _ = (1 + Real.sqrt 2) / 4 + δ := by ring

private theorem exists_mleCompactSet_exp_integral_le (θ : ℍ) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∫ x : Fin 4 → ℝ, Real.exp (blockSup θ m x) ∂(Measure.pi fun _ : Fin 4 ↦ cauchyUHP θ)) ≤
        Real.exp (4 / 5) := by
  let μ₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ cauchyUHP θ
  let F : ℕ → (Fin 4 → ℝ) → ℝ := fun k x ↦ Real.exp (blockSup θ (k + 1) x)
  let Flim : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.exp (⨅ k : ℕ, blockSup θ (k + 1) x)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ₄ := fun k ↦
    (Real.continuous_exp.measurable.comp
      (measurable_blockSup (Nat.succ_le_succ (Nat.zero_le k)))).aestronglyMeasurable
  have hF_bound : ∀ k, ∀ᵐ x ∂μ₄, ‖F k x‖ ≤ Real.exp (1 + Real.sqrt 2) := fun k ↦
    Filter.Eventually.of_forall fun x ↦ by
      change ‖Real.exp (blockSup θ (k + 1) x)‖ ≤ Real.exp (1 + Real.sqrt 2)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (blockSup_bounds (Nat.succ_le_succ (Nat.zero_le k)) x).2
  have hF_tend : ∀ᵐ x ∂μ₄, Tendsto (fun k ↦ F k x) atTop (𝓝 (Flim x)) :=
    Filter.Eventually.of_forall fun x ↦ by
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      have hanti : Antitone (fun k : ℕ ↦ blockSup θ (k + 1) x) := fun k₁ k₂ hle ↦
        blockSup_antitone (Nat.succ_le_succ (Nat.zero_le k₁)) (Nat.succ_le_succ hle) x
      have hbdd : BddBelow (Set.range fun k : ℕ ↦ blockSup θ (k + 1) x) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact (blockSup_bounds (Nat.succ_le_succ (Nat.zero_le k)) x).1⟩
      exact tendsto_atTop_ciInf hanti hbdd
  have hint_tend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ Real.exp (1 + Real.sqrt 2)) hF_meas (integrable_const _) hF_bound hF_tend
  have hae_inj : ∀ᵐ x ∂μ₄, Function.Injective x := by
    have hae0 := ae_injective_and_hasSubhalfMultiplicity (n := 4) (by norm_num)
      (iIndepFun_canonicalSeq θ) (hasLaw_canonicalSeq θ)
    have hpi : HasLaw (fun ω (j : Fin 4) ↦ canonicalSeq j ω) μ₄ (canonicalMeasure θ) :=
      ((iIndepFun_canonicalSeq θ).precomp Fin.val_injective).hasLaw_pi
        fun j ↦ hasLaw_canonicalSeq θ j
    have hmeas_inj : MeasurableSet {x : Fin 4 → ℝ | Function.Injective x} := by
      have heq : {x : Fin 4 → ℝ | Function.Injective x} =
          ⋂ i : Fin 4, ⋂ j : {j : Fin 4 // i ≠ j}, {x : Fin 4 → ℝ | x i ≠ x j.1} := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
        exact ⟨fun hx i j hij h ↦ hij (hx h), fun h i j hxij ↦ by
          by_contra hij; exact h i j hij hxij⟩
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j.1)).measurableSet
    rw [ae_iff, ← hpi.map_eq]
    change (Measure.map (fun ω (j : Fin 4) ↦ canonicalSeq j ω) (canonicalMeasure θ))
      ({x : Fin 4 → ℝ | Function.Injective x}ᶜ) = 0
    rw [Measure.map_apply_of_aemeasurable hpi.aemeasurable hmeas_inj.compl]
    have hsub0 : (fun ω (j : Fin 4) ↦ canonicalSeq j ω) ⁻¹'
          ({x : Fin 4 → ℝ | Function.Injective x}ᶜ) ⊆
        {ω | ¬ (Function.Injective (fun j : Fin 4 ↦ canonicalSeq j ω) ∧
          HasSubhalfMultiplicity (fun j : Fin 4 ↦ canonicalSeq j ω))} :=
      fun _ hω h ↦ hω h.1
    exact measure_mono_null hsub0 (ae_iff.mp hae0)
  have hsqrt : (1 + Real.sqrt 2) / 4 ≤ 3 / 4 := by linarith [sqrt_two_le_two]
  have hlim_int : ∫ x, Flim x ∂μ₄ < Real.exp (4 / 5) := by
    have hae_le : Flim ≤ᵐ[μ₄] fun _ ↦ Real.exp (3 / 4) := by
      filter_upwards [hae_inj] with x hx
      dsimp [Flim]
      exact Real.exp_le_exp.mpr ((ciInf_blockSup_le_of_injective θ hx).trans hsqrt)
    have hint_lim : Integrable Flim μ₄ := by
      refine (integrable_const (Real.exp (1 + Real.sqrt 2))).mono'
        (aestronglyMeasurable_of_tendsto_ae atTop hF_meas hF_tend) ?_
      filter_upwards with x
      change ‖Real.exp (⨅ k : ℕ, blockSup θ (k + 1) x)‖ ≤ Real.exp (1 + Real.sqrt 2)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hbdd : BddBelow (Set.range fun k : ℕ ↦ blockSup θ (k + 1) x) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact (blockSup_bounds (Nat.succ_le_succ (Nat.zero_le k)) x).1⟩
      exact (ciInf_le hbdd 0).trans (blockSup_bounds le_rfl x).2
    calc ∫ x, Flim x ∂μ₄
      _ ≤ ∫ _, Real.exp (3 / 4) ∂μ₄ :=
        integral_mono_ae hint_lim (integrable_const _) hae_le
      _ = Real.exp (3 / 4) := by simp [μ₄]
      _ < Real.exp (4 / 5) := Real.exp_lt_exp.mpr (by norm_num)
  rcases (hint_tend.eventually (gt_mem_nhds hlim_int)).exists with ⟨k, hk⟩
  exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hk.le⟩

private theorem integral_prod_exp_blockSup_le (θ : ℍ) {m : ℕ} (hm : 1 ≤ m)
    (hint4 : (∫ x : Fin 4 → ℝ, Real.exp (blockSup θ m x)
        ∂(Measure.pi fun _ : Fin 4 ↦ cauchyUHP θ)) ≤ Real.exp (4 / 5))
    (q : ℕ) :
    (∫ ω : ℕ → ℝ,
        (∏ b ∈ Finset.range q, Real.exp (blockSup θ m (fun i : Fin 4 ↦ ω (4 * b + i.1))))
        ∂canonicalMeasure θ) ≤ (Real.exp (4 / 5)) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    let P₀ := canonicalMeasure θ
    let A : (ℕ → ℝ) → ℝ := fun ω ↦
      ∏ b ∈ Finset.range q, Real.exp (blockSup θ m (fun i : Fin 4 ↦ ω (4 * b + i.1)))
    let B : (ℕ → ℝ) → ℝ := fun ω ↦
      Real.exp (blockSup θ m (fun i : Fin 4 ↦ ω (4 * q + i.1)))
    have hprod_eq : (fun ω : ℕ → ℝ ↦
          ∏ b ∈ Finset.range (q + 1),
            Real.exp (blockSup θ m (fun i : Fin 4 ↦ ω (4 * b + i.1)))) =
        fun ω ↦ A ω * B ω := by
      ext ω; exact Finset.prod_range_succ _ q
    let S : Finset ℕ := Finset.range (4 * q)
    let T : Finset ℕ := Finset.Ico (4 * q) (4 * q + 4)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro k hkS hkT
      simp only [S, T, Finset.mem_range, Finset.mem_Ico] at hkS hkT
      omega
    let gA : (S → ℝ) → ℝ := fun u ↦
      ∏ b : Fin q,
        Real.exp (blockSup θ m (fun i : Fin 4 ↦
          u ⟨4 * b.1 + i.1, Finset.mem_range.mpr (by omega)⟩))
    let gB : (T → ℝ) → ℝ := fun v ↦
      Real.exp (blockSup θ m (fun i : Fin 4 ↦
        v ⟨4 * q + i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩))
    have hgA_meas : Measurable gA :=
      Finset.measurable_prod Finset.univ fun b _ ↦
        Real.continuous_exp.measurable.comp ((measurable_blockSup hm).comp
          (Measurable.of_eval fun i ↦ measurable_pi_apply _))
    have hgB_meas : Measurable gB :=
      Real.continuous_exp.measurable.comp ((measurable_blockSup hm).comp
        (Measurable.of_eval fun i ↦ measurable_pi_apply _))
    have hA_comp : A = gA ∘ fun ω (k : S) ↦ canonicalSeq k.1 ω := by
      ext ω
      simp only [A, gA, Function.comp_apply, canonicalSeq]
      exact (Fin.prod_univ_eq_prod_range
        (fun b ↦ Real.exp (blockSup θ m (fun i : Fin 4 ↦ ω (4 * b + i.1)))) q).symm
    have hB_comp : B = gB ∘ fun ω (k : T) ↦ canonicalSeq k.1 ω := by
      ext ω; rfl
    have hind_ST : IndepFun (fun ω (k : S) ↦ canonicalSeq k.1 ω)
        (fun ω (k : T) ↦ canonicalSeq k.1 ω) P₀ :=
      ProbabilityTheory.iIndepFun.indepFun_finset S T hdisj (iIndepFun_canonicalSeq θ)
        (fun k ↦ measurable_pi_apply k)
    have hind_AB : IndepFun A B P₀ := by
      rw [hA_comp, hB_comp]; exact hind_ST.comp hgA_meas hgB_meas
    have hA_meas : Measurable A := by
      rw [hA_comp]
      exact hgA_meas.comp (Measurable.of_eval fun k : S ↦ measurable_pi_apply k.1)
    have hB_meas : Measurable B := by
      rw [hB_comp]
      exact hgB_meas.comp (Measurable.of_eval fun k : T ↦ measurable_pi_apply k.1)
    have hint_mul : (∫ ω, A ω * B ω ∂P₀) = (∫ ω, A ω ∂P₀) * (∫ ω, B ω ∂P₀) :=
      hind_AB.integral_mul_eq_mul_integral hA_meas.aestronglyMeasurable
        hB_meas.aestronglyMeasurable
    have hinj : Function.Injective (fun i : Fin 4 ↦ 4 * q + i.1) := fun i j hij ↦
      Fin.ext (by dsimp at hij; omega)
    have hpi4 : HasLaw (fun ω (i : Fin 4) ↦ canonicalSeq (4 * q + i.1) ω)
        (Measure.pi fun _ : Fin 4 ↦ cauchyUHP θ) P₀ :=
      ((iIndepFun_canonicalSeq θ).precomp hinj).hasLaw_pi fun i ↦
        hasLaw_canonicalSeq θ (4 * q + i.1)
    have hint_B : (∫ ω, B ω ∂P₀) ≤ Real.exp (4 / 5) := by
      have hmeas_exp : Measurable (fun x : Fin 4 → ℝ ↦ Real.exp (blockSup θ m x)) :=
        Real.continuous_exp.measurable.comp (measurable_blockSup hm)
      have heq : (∫ ω, B ω ∂P₀) =
          ∫ x : Fin 4 → ℝ, Real.exp (blockSup θ m x)
            ∂(Measure.pi fun _ : Fin 4 ↦ cauchyUHP θ) := by
        rw [← hpi4.map_eq, integral_map hpi4.aemeasurable hmeas_exp.aestronglyMeasurable]
        rfl
      exact heq.trans_le hint4
    rw [hprod_eq, hint_mul, pow_succ]
    exact mul_le_mul ih hint_B (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (pow_nonneg (Real.exp_pos _).le q)

private theorem sum_range_four_mul {E : Type*} [AddCommMonoid E] (f : ℕ → E) (q : ℕ) :
    (∑ k ∈ Finset.range (4 * q), f k) =
      ∑ b ∈ Finset.range q, ∑ i : Fin 4, f (4 * b + i.1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : 4 * (q + 1) = 4 * q + 4 := by ring
    rw [hmul, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun b ↦ ∑ i : Fin 4, f (4 * b + i.1)) q,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ f (4 * q + i)) 4]

/-- **Lemma 6.1 (`\label{LDP-cpt}`, explicit bound)**: for every `θ ∈ ℍ` and i.i.d. sequence
`X_k ~ cauchyUHP θ`, there exist a compact set `K ⊆ ℍ` with `θ ∈ K`, `α ∈ (0, 1)`, and `C > 0`
such that `P.real {ω | cauchyMLE X n ω ∉ K} ≤ C * α ^ n` for all `n : ℕ`. -/
theorem exists_compact_cauchyMLE_compl_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ K : Set ℍ, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      IsCompact K ∧ θ ∈ K ∧
        ∀ n : ℕ, P.real {ω | cauchyMLE X n ω ∉ K} ≤ C * α ^ n := by
  rcases exists_mleCompactSet_exp_integral_le θ with ⟨m, hm, hint4⟩
  let K : Set ℍ := mleCompactSet θ m
  have hK_cpt : IsCompact K := isCompact_mleCompactSet θ m
  have hK_meas : MeasurableSet Kᶜ := hK_cpt.isClosed.measurableSet.compl
  let α : ℝ := Real.exp (-1 / 20)
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  let C : ℝ := Real.exp (11 / 5)
  refine ⟨K, α, hα_mem, C, Real.exp_pos _, hK_cpt, mem_mleCompactSet_self θ m, fun n ↦ ?_⟩
  change P.real {ω | cauchyMLE X n ω ∈ Kᶜ} ≤ C * α ^ n
  rw [cauchyMLE_measureReal_eq_canonical θ n hind hlaw hK_meas]
  let P₀ := canonicalMeasure θ
  by_cases hn12 : n < 12
  · have hprob : P₀.real {ω | cauchyMLE canonicalSeq n ω ∈ Kᶜ} ≤ 1 := by simp [P₀]
    have h1_le : 1 ≤ C * α ^ n := by
      dsimp [C, α]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have hn_real : (n : ℝ) ≤ 12 := Nat.cast_le.mpr hn12.le
      linarith
    exact hprob.trans h1_le
  · have hn_ge12 : 12 ≤ n := le_of_not_gt hn12
    have hn_ge3 : 3 ≤ n := by omega
    let q : ℕ := n / 4
    let r : ℕ := n % 4
    have hdiv_eq : 4 * q + r = n := Nat.div_add_mod n 4
    have hr_lt4 : r < 4 := Nat.mod_lt n (by norm_num)
    let sumBlocks : (ℕ → ℝ) → ℝ := fun ω ↦
      ∑ b ∈ Finset.range q, blockSup θ m (fun i : Fin 4 ↦ ω (4 * b + i.1))
    let Ev : Set (ℕ → ℝ) := {ω | (q : ℝ) - 2 ≤ sumBlocks ω}
    have hsub : {ω | HasSubhalfMultiplicity (fun j : Fin n ↦ canonicalSeq j ω)} ∩
          {ω | cauchyMLE canonicalSeq n ω ∈ Kᶜ} ⊆ Ev := by
      rintro ω ⟨hmult, ht_compl⟩
      let t : ℍ := cauchyMLE canonicalSeq n ω
      have hsum0 : ∑ j : Fin n, cayleyKernel (ω j.1 : ℂ) t = 0 := by
        simpa [t, cauchyMLE_apply, canonicalSeq] using sum_cayleyKernel_cauchyMLETuple hmult
      have hker_ne := (inv_norm_cayleyKernel_le_sqrt_two hm ht_compl).2
      have hdiv0 : ∑ j : Fin n, cayleyKernel (ω j.1 : ℂ) t / cayleyKernel (θ : ℂ) t = 0 := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum0, zero_mul]
      let term : ℕ → ℂ := fun k ↦ cayleyKernel (ω k : ℂ) t / cayleyKernel (θ : ℂ) t - 1
      have hsum_term : ∑ j : Fin n, term j.1 = -(n : ℂ) := by
        simp only [term, Finset.sum_sub_distrib, hdiv0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, zero_sub]
      have hn_eq_norm : (n : ℝ) = ‖∑ k ∈ Finset.range n, term k‖ := by
        rw [← Fin.sum_univ_eq_sum_range term n, hsum_term, norm_neg, Complex.norm_natCast]
      have hsplit : ∑ k ∈ Finset.range n, term k =
          (∑ b ∈ Finset.range q, ∑ i : Fin 4, term (4 * b + i.1)) +
            ∑ i ∈ Finset.range r, term (4 * q + i) := by
        rw [← hdiv_eq, Finset.sum_range_add, sum_range_four_mul]
      have hblk_le : ‖∑ b ∈ Finset.range q, ∑ i : Fin 4, term (4 * b + i.1)‖ ≤
          4 * sumBlocks ω := by
        calc ‖∑ b ∈ Finset.range q, ∑ i : Fin 4, term (4 * b + i.1)‖
          _ ≤ ∑ b ∈ Finset.range q, ‖∑ i : Fin 4, term (4 * b + i.1)‖ := norm_sum_le _ _
          _ = 4 * ∑ b ∈ Finset.range q,
              blockKernelTerm θ (fun i : Fin 4 ↦ ω (4 * b + i.1)) t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            dsimp [blockKernelTerm, term]; ring
          _ ≤ 4 * sumBlocks ω := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)
            exact le_ciSup (bddAbove_blockKernelTerm hm (fun i : Fin 4 ↦ ω (4 * b + i.1)))
              ⟨t, ht_compl⟩
      have hrem_le : ‖∑ i ∈ Finset.range r, term (4 * q + i)‖ ≤ 8 := by
        have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
          have hsq : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
        have hr_le3 : (r : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hr_lt4
        calc ‖∑ i ∈ Finset.range r, term (4 * q + i)‖
          _ ≤ ∑ i ∈ Finset.range r, ‖term (4 * q + i)‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.range r, (1 + Real.sqrt 2) :=
            Finset.sum_le_sum fun i _ ↦ norm_cayleyKernel_div_sub_one_le hm ht_compl _
          _ = (r : ℝ) * (1 + Real.sqrt 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 3 * (1 + 3 / 2) :=
            mul_le_mul hr_le3 (by linarith) (by positivity) (by norm_num)
          _ ≤ 8 := by norm_num
      have hn_le : 4 * (q : ℝ) ≤ 4 * sumBlocks ω + 8 := by
        have h4q : 4 * (q : ℝ) ≤ n := by
          exact_mod_cast (Nat.le_add_right (4 * q) r).trans_eq hdiv_eq
        calc 4 * (q : ℝ)
          _ ≤ n := h4q
          _ = ‖∑ k ∈ Finset.range n, term k‖ := hn_eq_norm
          _ ≤ ‖∑ b ∈ Finset.range q, ∑ i : Fin 4, term (4 * b + i.1)‖ +
              ‖∑ i ∈ Finset.range r, term (4 * q + i)‖ := by rw [hsplit]; exact norm_add_le _ _
          _ ≤ 4 * sumBlocks ω + 8 := add_le_add hblk_le hrem_le
      change (q : ℝ) - 2 ≤ sumBlocks ω
      linarith
    have hae_mult : P₀ {ω | ¬ HasSubhalfMultiplicity (fun j : Fin n ↦ canonicalSeq j ω)} = 0 := by
      have hae0 := ae_injective_and_hasSubhalfMultiplicity hn_ge3
        (iIndepFun_canonicalSeq θ) (hasLaw_canonicalSeq θ)
      have hsub0 : {ω | ¬ HasSubhalfMultiplicity (fun j : Fin n ↦ canonicalSeq j ω)} ⊆
          {ω | ¬ (Function.Injective (fun j : Fin n ↦ canonicalSeq j ω) ∧
            HasSubhalfMultiplicity (fun j : Fin n ↦ canonicalSeq j ω))} :=
        fun _ hω h ↦ hω h.2
      exact measure_mono_null hsub0 (ae_iff.mp hae0)
    have hmeas_le_Ev : P₀.real {ω | cauchyMLE canonicalSeq n ω ∈ Kᶜ} ≤ P₀.real Ev := by
      simp only [Measure.real]
      refine ENNReal.toReal_mono (measure_ne_top P₀ _) ?_
      calc P₀ {ω | cauchyMLE canonicalSeq n ω ∈ Kᶜ}
        _ ≤ P₀ ({ω | HasSubhalfMultiplicity (fun j : Fin n ↦ canonicalSeq j ω)} ∩
              {ω | cauchyMLE canonicalSeq n ω ∈ Kᶜ}) +
            P₀ {ω | ¬ HasSubhalfMultiplicity (fun j : Fin n ↦ canonicalSeq j ω)} := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          intro ω hω
          by_cases hm_ω : HasSubhalfMultiplicity (fun j : Fin n ↦ canonicalSeq j ω)
          · exact Or.inl ⟨hm_ω, hω⟩
          · exact Or.inr hm_ω
        _ = P₀ ({ω | HasSubhalfMultiplicity (fun j : Fin n ↦ canonicalSeq j ω)} ∩
              {ω | cauchyMLE canonicalSeq n ω ∈ Kᶜ}) := by rw [hae_mult, add_zero]
        _ ≤ P₀ Ev := measure_mono hsub
    let prodExp : (ℕ → ℝ) → ℝ := fun ω ↦
      ∏ b ∈ Finset.range q, Real.exp (blockSup θ m (fun i : Fin 4 ↦ ω (4 * b + i.1)))
    have hprod_eq : ∀ ω, prodExp ω = Real.exp (sumBlocks ω) := fun ω ↦
      (Real.exp_sum (Finset.range q)
        (fun b ↦ blockSup θ m (fun i : Fin 4 ↦ ω (4 * b + i.1)))).symm
    have hsum_meas : Measurable sumBlocks :=
      Finset.measurable_sum (Finset.range q) fun b _ ↦
        (measurable_blockSup hm).comp (Measurable.of_eval fun i : Fin 4 ↦ measurable_pi_apply _)
    have hprod_meas : Measurable prodExp := by
      have heq : prodExp = fun ω ↦ Real.exp (sumBlocks ω) := funext hprod_eq
      rw [heq]; exact Real.continuous_exp.measurable.comp hsum_meas
    have hint_prod : Integrable prodExp P₀ := by
      refine (integrable_const ((Real.exp (1 + Real.sqrt 2)) ^ q)).mono'
        hprod_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [hprod_eq, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, Real.exp_le_exp]
      calc sumBlocks ω
        _ ≤ ∑ _ ∈ Finset.range q, (1 + Real.sqrt 2) :=
          Finset.sum_le_sum fun b _ ↦ (blockSup_bounds hm _).2
        _ = (q : ℝ) * (1 + Real.sqrt 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hEv_sub : Ev ⊆ {ω | Real.exp ((q : ℝ) - 2) ≤ prodExp ω} := fun ω hω ↦ by
      change Real.exp ((q : ℝ) - 2) ≤ prodExp ω
      rw [hprod_eq]; exact Real.exp_le_exp.mpr hω
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ by rw [hprod_eq]; exact (Real.exp_pos _).le)
      hint_prod (Real.exp ((q : ℝ) - 2))
    have hEv_bound : P₀.real Ev ≤ C * α ^ n := by
      have hle1 : P₀.real Ev ≤ P₀.real {ω | Real.exp ((q : ℝ) - 2) ≤ prodExp ω} := by
        simp only [Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono hEv_sub)
      have hint_ub := integral_prod_exp_blockSup_le θ hm hint4 q
      rw [← Real.exp_nat_mul] at hint_ub
      have hmul_le : Real.exp ((q : ℝ) - 2) * P₀.real Ev ≤ Real.exp ((q : ℝ) * (4 / 5)) :=
        (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le).trans (hmarkov.trans hint_ub)
      rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at hmul_le
      refine hmul_le.trans ?_
      dsimp [C, α]
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hnq : (n : ℝ) < 4 * (q : ℝ) + 4 := by
        have hlt : n < 4 * q + 4 := by omega
        exact_mod_cast hlt
      linarith
    exact hmeas_le_Ev.trans hEv_bound

/-- **Lemma 6.1 (`\label{LDP-cpt}`)**: for every `θ ∈ ℍ` and i.i.d. sequence `X_k ~ cauchyUHP θ`,
there exist a compact set `K ⊆ ℍ` with `θ ∈ K` and `α ∈ (0, 1)` such that
`P.real {ω | cauchyMLE X n ω ∉ K} = O(α ^ n)` as `n → ∞`. -/
theorem exists_compact_cauchyMLE_compl_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ K : Set ℍ, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      IsCompact K ∧ θ ∈ K ∧
        (fun n : ℕ ↦ P.real {ω | cauchyMLE X n ω ∉ K}) =O[atTop] (fun n : ℕ ↦ α ^ n) := by
  rcases exists_compact_cauchyMLE_compl_bound θ hind hlaw with
    ⟨K, α, hα, C, _, hK, hθK, hbound⟩
  refine ⟨K, α, hα, hK, hθK, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards with n
  rw [Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (pow_nonneg hα.1.le n)]
  exact hbound n

/-! ### 2. Proposition 6.4 (`\label{LD-consistent}`): Exponential consistency of the MLE -/

private theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Complex.exp_bound (x := (u : ℂ)) (by simpa using hu) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Complex.norm_real, Real.norm_eq_abs] at h
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  have h1 := (le_abs_self (Real.exp u - (1 + u))).trans h
  norm_num at h1
  nlinarith [sq_abs u]

private theorem compact_coord_part_bound (θ : ℍ) (part : ℝ → ℍ → ℝ)
    (L : ℂ →L[ℝ] ℝ) (hpart_eq : ∀ x t, part x t = L (cayleyKernel (x : ℂ) t))
    (hpart_abs : ∀ x t, |part x t| ≤ 1) (hL_norm : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (K' : Set ℍ)
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt1 : ε₀ < 1)
    (hK'_lb : ∀ t ∈ K', ε₀ / 2 ≤ |L (cayleyKernel (θ : ℂ) t)|)
    (hproc : (m : ℕ) → (ℕ → ℝ) → BoundedContinuousFunction K' ℝ)
    (hproc_meas : ∀ m, Measurable (hproc m))
    (hproc_zero : K'.Nonempty → ∀ m ω, hproc m ω ∈ zeroInfSet K' ↔
      ∃ t ∈ K', ∑ j : Fin (m + 1), part (canonicalSeq j ω) t = 0)
    (hproc_ls : K'.Nonempty →
      limsup (fun m : ℕ ↦ (((((m + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (((canonicalMeasure θ).map (hproc m)) (zeroInfSet K'))) atTop ≤
        -((⨅ t : K', ⨆ lam : ℝ, ENNReal.ofReal
          (-Real.log (∫ x : ℝ, Real.exp (lam * part x t.1) ∂cauchyUHP θ)) : ℝ≥0∞) : EReal)) :
    ∃ β' ∈ Set.Ioo (0 : ℝ) 1, ∃ C' > 0,
      ∀ n : ℕ, (canonicalMeasure θ).real {ω | cauchyMLE canonicalSeq n ω ∈ K'} ≤
        C' * β' ^ n := by
  let P₀ := canonicalMeasure θ
  by_cases hne : K'.Nonempty
  · let c : ℝ := -Real.log (1 - ε₀ ^ 2 / 16)
    have h1sub_pos : 0 < 1 - ε₀ ^ 2 / 16 := by nlinarith
    have h1sub_lt1 : 1 - ε₀ ^ 2 / 16 < 1 := by nlinarith
    have hc_pos : 0 < c := by
      dsimp [c]; linarith [Real.log_neg h1sub_pos h1sub_lt1]
    have hrate_lb : ENNReal.ofReal c ≤
        ⨅ t : K', ⨆ lam : ℝ, ENNReal.ofReal
          (-Real.log (∫ x : ℝ, Real.exp (lam * part x t.1) ∂cauchyUHP θ)) := by
      refine le_iInf fun t ↦ ?_
      let H : ℝ := L (cayleyKernel (θ : ℂ) t.1)
      have hH_ge : ε₀ / 2 ≤ |H| := hK'_lb t.1 t.2
      have hH_le1 : |H| ≤ 1 := (hL_norm _).trans (norm_cayleyKernel_uhp_lt_one θ t.1).le
      let lam : ℝ := -H / 2
      refine le_iSup_of_le lam (ENNReal.ofReal_le_ofReal ?_)
      have hint_ker : Integrable (fun x : ℝ ↦ cayleyKernel (x : ℂ) t.1) (cauchyUHP θ) :=
        Integrable.of_bound (continuous_cayleyKernel_ofReal t.1).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ (norm_cayleyKernel_ofReal x t.1).le)
      have hpt_fn : (fun x : ℝ ↦ part x t.1) = fun x : ℝ ↦ L (cayleyKernel (x : ℂ) t.1) :=
        funext fun x ↦ hpart_eq x t.1
      have hint_part : Integrable (fun x : ℝ ↦ part x t.1) (cauchyUHP θ) := by
        rw [hpt_fn]; exact L.integrable_comp hint_ker
      have hexp_part : ∫ x : ℝ, part x t.1 ∂cauchyUHP θ = H := by
        rw [hpt_fn, L.integral_comp_comm hint_ker, integral_cayleyKernel_cauchyUHP]
      have hlam_abs : ∀ x : ℝ, |lam * part x t.1| ≤ 1 := fun x ↦ by
        rw [abs_mul, show |lam| = |H| / 2 by dsimp [lam]; rw [abs_div, abs_neg, abs_two]]
        calc (|H| / 2) * |part x t.1|
          _ ≤ (1 / 2) * 1 :=
            mul_le_mul (by linarith) (hpart_abs x t.1) (abs_nonneg _) (by norm_num)
          _ ≤ 1 := by norm_num
      have hcont_part : Continuous (fun x : ℝ ↦ part x t.1) := by
        rw [hpt_fn]; exact L.continuous.comp (continuous_cayleyKernel_ofReal t.1)
      have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (lam * part x t.1)) (cauchyUHP θ) :=
        Integrable.of_bound
          (Real.continuous_exp.comp (continuous_const.mul hcont_part)).aestronglyMeasurable
          (Real.exp 1)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
            exact (le_abs_self _).trans (hlam_abs x))
      have hint_pos : 0 < ∫ x : ℝ, Real.exp (lam * part x t.1) ∂cauchyUHP θ := by
        calc (0 : ℝ)
          _ < Real.exp (-1) := Real.exp_pos _
          _ = ∫ _ : ℝ, Real.exp (-1) ∂cauchyUHP θ := by simp
          _ ≤ ∫ x : ℝ, Real.exp (lam * part x t.1) ∂cauchyUHP θ := by
            refine integral_mono (integrable_const _) hint_exp fun x ↦ Real.exp_le_exp.mpr ?_
            linarith [neg_abs_le (lam * part x t.1), hlam_abs x]
      have hint_ub : (∫ x : ℝ, Real.exp (lam * part x t.1) ∂cauchyUHP θ) ≤ 1 - ε₀ ^ 2 / 16 := by
        have hlin_int : Integrable (fun x : ℝ ↦ (1 + lam * part x t.1) + lam ^ 2) (cauchyUHP θ) :=
          ((integrable_const 1).add (hint_part.const_mul lam)).add (integrable_const (lam ^ 2))
        calc (∫ x : ℝ, Real.exp (lam * part x t.1) ∂cauchyUHP θ)
          _ ≤ ∫ x : ℝ, (1 + lam * part x t.1 + lam ^ 2) ∂cauchyUHP θ := by
            refine integral_mono hint_exp hlin_int fun x ↦ ?_
            have h1 := exp_le_one_add_add_sq (hlam_abs x)
            have hsq1 : (part x t.1) ^ 2 ≤ 1 := by
              rw [← sq_abs (part x t.1)]; nlinarith [hpart_abs x t.1, abs_nonneg (part x t.1)]
            have hsq : (lam * part x t.1) ^ 2 ≤ lam ^ 2 := by
              rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg lam) hsq1
            linarith
          _ = (∫ x : ℝ, (1 + lam * part x t.1) ∂cauchyUHP θ) +
              ∫ _ : ℝ, lam ^ 2 ∂cauchyUHP θ :=
            integral_add ((integrable_const 1).add (hint_part.const_mul lam))
              (integrable_const (lam ^ 2))
          _ = ((∫ _ : ℝ, (1 : ℝ) ∂cauchyUHP θ) +
              ∫ x : ℝ, lam * part x t.1 ∂cauchyUHP θ) + lam ^ 2 := by
            rw [integral_add (integrable_const 1) (hint_part.const_mul lam)]; simp
          _ = 1 + lam * H + lam ^ 2 := by rw [integral_const_mul, hexp_part]; simp
          _ = 1 - H ^ 2 / 4 := by dsimp [lam]; ring
          _ ≤ 1 - ε₀ ^ 2 / 16 := by
            have hsq_ge : (ε₀ / 2) ^ 2 ≤ H ^ 2 := by
              rw [← sq_abs H]; exact sq_le_sq' (by linarith) hH_ge
            linarith
      dsimp [c]
      exact neg_le_neg (Real.log_le_log hint_pos hint_ub)
    have hls_lt : limsup (fun m : ℕ ↦ (((((m + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log ((P₀.map (hproc m)) (zeroInfSet K'))) atTop < ((-c / 2 : ℝ) : EReal) := by
      have hneg_c : -((⨅ t : K', ⨆ lam : ℝ, ENNReal.ofReal
            (-Real.log (∫ x : ℝ, Real.exp (lam * part x t.1) ∂cauchyUHP θ)) : ℝ≥0∞) : EReal) ≤
          ((-c : ℝ) : EReal) := by
        rw [EReal.coe_neg, EReal.neg_le_neg_iff]
        have hcoe : ((c : ℝ) : EReal) = (ENNReal.ofReal c : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le]
        rw [hcoe]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate_lb
      exact ((hproc_ls hne).trans hneg_c).trans_lt
        (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hev := Filter.eventually_lt_of_limsup_lt hls_lt
    rcases (hev.and (eventually_ge_atTop 2)).exists_forall_of_atTop with ⟨M, hM⟩
    let β' : ℝ := Real.exp (-c / 2)
    have hβ' : β' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    let C' : ℝ := Real.exp ((c / 2) * ((M : ℝ) + 1))
    refine ⟨β', hβ', C', Real.exp_pos _, fun n ↦ ?_⟩
    by_cases hn_le : n ≤ M
    · have hprob : P₀.real {ω | cauchyMLE canonicalSeq n ω ∈ K'} ≤ 1 := by simp [P₀]
      refine hprob.trans ?_
      dsimp [C', β']
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have hn_r : (n : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hn_le.trans (Nat.le_succ M)
      nlinarith
    · have hn_gt : M < n := lt_of_not_ge hn_le
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm_ge_M : M ≤ m := by omega
      rcases hM m hm_ge_M with ⟨hlt_m, hm_ge2⟩
      have hn_ge3 : 3 ≤ m + 1 := by omega
      have hmap_eq : (P₀.map (hproc m)) (zeroInfSet K') =
          P₀ {ω | hproc m ω ∈ zeroInfSet K'} :=
        Measure.map_apply (hproc_meas m) (isClosed_zeroInfSet K').measurableSet
      rw [hmap_eq] at hlt_m
      have hzero_bound : P₀.real {ω | hproc m ω ∈ zeroInfSet K'} ≤ β' ^ (m + 1) := by
        let q_m : ℝ := P₀.real {ω | hproc m ω ∈ zeroInfSet K'}
        have hq_nn : 0 ≤ q_m := measureReal_nonneg
        rcases hq_nn.eq_or_lt with hq0 | hq_pos
        · change q_m ≤ β' ^ (m + 1); rw [← hq0]; exact pow_nonneg hβ'.1.le _
        · have hlog_eq : ENNReal.log (P₀ {ω | hproc m ω ∈ zeroInfSet K'}) =
              (Real.log q_m : EReal) := ENNReal.log_pos_real' hq_pos
          have hcoe_inv : (((((m + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) =
              (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) := by
            push_cast; rfl
          rw [hlog_eq, hcoe_inv, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt_m
          have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
          have hlog_lt : Real.log q_m < -(c / 2) * (m + 1 : ℝ) := by
            have hmul := mul_lt_mul_of_pos_left hlt_m hm1_pos
            rwa [← mul_assoc, mul_inv_cancel₀ hm1_pos.ne', one_mul,
              show (m + 1 : ℝ) * (-c / 2) = -(c / 2) * (m + 1 : ℝ) by ring] at hmul
          change q_m ≤ β' ^ (m + 1)
          rw [← Real.exp_log hq_pos]
          dsimp [β']
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr (hlog_lt.le.trans_eq ?_)
          push_cast; ring
      have hae_mult :
          P₀ {ω | ¬ HasSubhalfMultiplicity (fun j : Fin (m + 1) ↦ canonicalSeq j ω)} = 0 := by
        have hae0 := ae_injective_and_hasSubhalfMultiplicity hn_ge3
          (iIndepFun_canonicalSeq θ) (hasLaw_canonicalSeq θ)
        have hsub0 : {ω | ¬ HasSubhalfMultiplicity (fun j : Fin (m + 1) ↦ canonicalSeq j ω)} ⊆
            {ω | ¬ (Function.Injective (fun j : Fin (m + 1) ↦ canonicalSeq j ω) ∧
              HasSubhalfMultiplicity (fun j : Fin (m + 1) ↦ canonicalSeq j ω))} :=
          fun _ hω h ↦ hω h.2
        exact measure_mono_null hsub0 (ae_iff.mp hae0)
      have hsub : {ω | HasSubhalfMultiplicity (fun j : Fin (m + 1) ↦ canonicalSeq j ω)} ∩
            {ω | cauchyMLE canonicalSeq (m + 1) ω ∈ K'} ⊆
          {ω | hproc m ω ∈ zeroInfSet K'} := by
        rintro ω ⟨hmult, ht_K'⟩
        change hproc m ω ∈ zeroInfSet K'
        rw [hproc_zero hne m ω]
        refine ⟨cauchyMLE canonicalSeq (m + 1) ω, ht_K', ?_⟩
        have hsum0 : ∑ j : Fin (m + 1),
            cayleyKernel (canonicalSeq j ω : ℂ) (cauchyMLE canonicalSeq (m + 1) ω) = 0 := by
          simpa [cauchyMLE_apply] using sum_cayleyKernel_cauchyMLETuple hmult
        simp_rw [hpart_eq, ← map_sum, hsum0, map_zero]
      have hle_zero : P₀.real {ω | cauchyMLE canonicalSeq (m + 1) ω ∈ K'} ≤
          P₀.real {ω | hproc m ω ∈ zeroInfSet K'} := by
        simp only [Measure.real]
        refine ENNReal.toReal_mono (measure_ne_top P₀ _) ?_
        calc P₀ {ω | cauchyMLE canonicalSeq (m + 1) ω ∈ K'}
          _ ≤ P₀ ({ω | HasSubhalfMultiplicity (fun j : Fin (m + 1) ↦ canonicalSeq j ω)} ∩
                {ω | cauchyMLE canonicalSeq (m + 1) ω ∈ K'}) +
              P₀ {ω | ¬ HasSubhalfMultiplicity (fun j : Fin (m + 1) ↦ canonicalSeq j ω)} := by
            refine (measure_mono ?_).trans (measure_union_le _ _)
            intro ω hω
            by_cases hm_ω : HasSubhalfMultiplicity (fun j : Fin (m + 1) ↦ canonicalSeq j ω)
            · exact Or.inl ⟨hm_ω, hω⟩
            · exact Or.inr hm_ω
          _ = P₀ ({ω | HasSubhalfMultiplicity (fun j : Fin (m + 1) ↦ canonicalSeq j ω)} ∩
                {ω | cauchyMLE canonicalSeq (m + 1) ω ∈ K'}) := by rw [hae_mult, add_zero]
          _ ≤ P₀ {ω | hproc m ω ∈ zeroInfSet K'} := measure_mono hsub
      have hC'_ge1 : 1 ≤ C' := by dsimp [C']; exact Real.one_le_exp (by positivity)
      calc P₀.real {ω | cauchyMLE canonicalSeq (m + 1) ω ∈ K'}
        _ ≤ β' ^ (m + 1) := hle_zero.trans hzero_bound
        _ = 1 * β' ^ (m + 1) := (one_mul _).symm
        _ ≤ C' * β' ^ (m + 1) := mul_le_mul_of_nonneg_right hC'_ge1 (pow_nonneg hβ'.1.le _)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, fun n ↦ ?_⟩
    have hempty : K' = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    simp only [mem_empty_iff_false, ofPred_false, measureReal_empty]
    positivity

/-- **Proposition 6.4 (`\label{LD-consistent}`, explicit bound)**: for every `θ ∈ ℍ`, `ε > 0`,
and i.i.d. sequence `X_k ~ cauchyUHP θ`, there exist `β ∈ (0, 1)` and `C > 0` such that
`P.real {ω | ε ≤ ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤ C * β ^ n` for all `n : ℕ`. -/
theorem cauchyMLE_dist_ge_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) {ε : ℝ} (hε : 0 < ε) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ n : ℕ, P.real {ω | ε ≤ ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤ C * β ^ n := by
  let F : Set ℍ := {t : ℍ | ε ≤ ‖(t : ℂ) - (θ : ℂ)‖}
  have hF_closed : IsClosed F :=
    isClosed_le continuous_const ((UpperHalfPlane.continuous_coe.sub continuous_const).norm)
  let P₀ := canonicalMeasure θ
  rcases exists_compact_cauchyMLE_compl_bound θ (iIndepFun_canonicalSeq θ)
      (hasLaw_canonicalSeq θ) with ⟨K, α, hα, C_K, hC_K, hK_cpt, _, hK_bound⟩
  let L : Set ℍ := K ∩ F
  have hL_cpt : IsCompact L := hK_cpt.inter_right hF_closed
  by_cases hL_ne : L.Nonempty
  · have hH_cont : Continuous (fun t : ℍ ↦ cayleyKernel (θ : ℂ) t) := by
      simp only [cayleyKernel_apply]
      exact (continuous_const.sub UpperHalfPlane.continuous_coe).div
        (continuous_const.sub (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe))
        (fun t ↦ sub_conj_ne_zero_of_im_nonneg θ.im_pos.le t)
    rcases hL_cpt.exists_isMinOn hL_ne hH_cont.norm.continuousOn with ⟨t₀, ht₀_mem, ht₀_min⟩
    let ε₀ : ℝ := ‖cayleyKernel (θ : ℂ) t₀‖
    have hε₀_pos : 0 < ε₀ := by
      dsimp [ε₀]
      rw [cayleyKernel_apply, norm_pos_iff]
      refine div_ne_zero (sub_ne_zero.mpr fun h ↦ ?_)
        (sub_conj_ne_zero_of_im_nonneg θ.im_pos.le t₀)
      have hdist : ε ≤ ‖(t₀ : ℂ) - (θ : ℂ)‖ := ht₀_mem.2
      rw [h.symm, sub_self, norm_zero] at hdist
      linarith
    have hε₀_lt1 : ε₀ < 1 := norm_cayleyKernel_uhp_lt_one θ t₀
    let K₁ : Set ℍ := {t ∈ L | ε₀ / 2 ≤ |(cayleyKernel (θ : ℂ) t).re|}
    let K₂ : Set ℍ := {t ∈ L | ε₀ / 2 ≤ |(cayleyKernel (θ : ℂ) t).im|}
    have hK₁_cpt : IsCompact K₁ :=
      hL_cpt.inter_right (isClosed_le continuous_const (Complex.continuous_re.comp hH_cont).abs)
    have hK₂_cpt : IsCompact K₂ :=
      hL_cpt.inter_right (isClosed_le continuous_const (Complex.continuous_im.comp hH_cont).abs)
    rcases compact_coord_part_bound θ cayleyKernelRe Complex.reCLM
        (fun x t ↦ cayleyKernelRe_apply x t) abs_cayleyKernelRe_le_one Complex.abs_re_le_norm
        K₁ hε₀_pos hε₀_lt1 (fun _ ht ↦ ht.2) (cayleyReEmpiricalProcess K₁ canonicalSeq)
        (fun m ↦ measurable_cayleyReEmpiricalProcess hK₁_cpt m fun i _ ↦ measurable_pi_apply i)
        (fun hne m ω ↦ cayleyReEmpiricalProcess_mem_zeroInfSet_iff hK₁_cpt hne canonicalSeq m ω)
        (fun hne ↦ limsup_cayleyReEmpiricalProcess_zeroInfSet_le θ hK₁_cpt hne
          (iIndepFun_canonicalSeq θ) (hasLaw_canonicalSeq θ)) with
      ⟨β₁, hβ₁, C₁, hC₁, hK₁_bound⟩
    rcases compact_coord_part_bound θ cayleyKernelIm Complex.imCLM
        (fun x t ↦ cayleyKernelIm_apply x t) abs_cayleyKernelIm_le_one Complex.abs_im_le_norm
        K₂ hε₀_pos hε₀_lt1 (fun _ ht ↦ ht.2) (cayleyImEmpiricalProcess K₂ canonicalSeq)
        (fun m ↦ measurable_cayleyImEmpiricalProcess hK₂_cpt m fun i _ ↦ measurable_pi_apply i)
        (fun hne m ω ↦ cayleyImEmpiricalProcess_mem_zeroInfSet_iff hK₂_cpt hne canonicalSeq m ω)
        (fun hne ↦ limsup_cayleyImEmpiricalProcess_zeroInfSet_le θ hK₂_cpt hne
          (iIndepFun_canonicalSeq θ) (hasLaw_canonicalSeq θ)) with
      ⟨β₂, hβ₂, C₂, hC₂, hK₂_bound⟩
    let β : ℝ := max α (max β₁ β₂)
    have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [β]
      exact ⟨hα.1.trans_le (le_max_left _ _), max_lt hα.2 (max_lt hβ₁.2 hβ₂.2)⟩
    refine ⟨β, hβ_mem, C_K + C₁ + C₂, by positivity, fun n ↦ ?_⟩
    change P.real {ω | cauchyMLE X n ω ∈ F} ≤ (C_K + C₁ + C₂) * β ^ n
    rw [cauchyMLE_measureReal_eq_canonical θ n hind hlaw hF_closed.measurableSet]
    have hF_sub : F ⊆ Kᶜ ∪ (K₁ ∪ K₂) := by
      intro t htF
      by_cases htK : t ∈ K
      · right
        have htL : t ∈ L := ⟨htK, htF⟩
        have hmin : ε₀ ≤ ‖cayleyKernel (θ : ℂ) t‖ := ht₀_min htL
        have hsum : ‖cayleyKernel (θ : ℂ) t‖ ≤
            |(cayleyKernel (θ : ℂ) t).re| + |(cayleyKernel (θ : ℂ) t).im| :=
          Complex.norm_le_abs_re_add_abs_im _
        by_cases hre : ε₀ / 2 ≤ |(cayleyKernel (θ : ℂ) t).re|
        · exact Or.inl ⟨htL, hre⟩
        · exact Or.inr ⟨htL, by linarith⟩
      · exact Or.inl htK
    have hreal_union : ∀ A B : Set (ℕ → ℝ), P₀.real (A ∪ B) ≤ P₀.real A + P₀.real B := by
      intro A B
      simp only [Measure.real]
      have hne_top : P₀ A + P₀ B ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top P₀ A, measure_ne_top P₀ B⟩
      exact (ENNReal.toReal_mono hne_top (measure_union_le A B)).trans_eq
        (ENNReal.toReal_add (measure_ne_top P₀ A) (measure_ne_top P₀ B))
    have hmono : P₀.real {ω | cauchyMLE canonicalSeq n ω ∈ F} ≤
        P₀.real ({ω | cauchyMLE canonicalSeq n ω ∉ K} ∪
          ({ω | cauchyMLE canonicalSeq n ω ∈ K₁} ∪ {ω | cauchyMLE canonicalSeq n ω ∈ K₂})) := by
      simp only [Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono fun ω hω ↦ hF_sub hω)
    have hpow_α : α ^ n ≤ β ^ n := pow_le_pow_left₀ hα.1.le (le_max_left _ _) n
    have hpow_1 : β₁ ^ n ≤ β ^ n :=
      pow_le_pow_left₀ hβ₁.1.le ((le_max_left β₁ β₂).trans (le_max_right _ _)) n
    have hpow_2 : β₂ ^ n ≤ β ^ n :=
      pow_le_pow_left₀ hβ₂.1.le ((le_max_right β₁ β₂).trans (le_max_right _ _)) n
    calc P₀.real {ω | cauchyMLE canonicalSeq n ω ∈ F}
      _ ≤ P₀.real {ω | cauchyMLE canonicalSeq n ω ∉ K} +
          P₀.real ({ω | cauchyMLE canonicalSeq n ω ∈ K₁} ∪
            {ω | cauchyMLE canonicalSeq n ω ∈ K₂}) := hmono.trans (hreal_union _ _)
      _ ≤ P₀.real {ω | cauchyMLE canonicalSeq n ω ∉ K} +
          (P₀.real {ω | cauchyMLE canonicalSeq n ω ∈ K₁} +
            P₀.real {ω | cauchyMLE canonicalSeq n ω ∈ K₂}) :=
        add_le_add_right (hreal_union _ _) _
      _ ≤ C_K * α ^ n + (C₁ * β₁ ^ n + C₂ * β₂ ^ n) :=
        add_le_add (hK_bound n) (add_le_add (hK₁_bound n) (hK₂_bound n))
      _ ≤ C_K * β ^ n + (C₁ * β ^ n + C₂ * β ^ n) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_α hC_K.le)
          (add_le_add (mul_le_mul_of_nonneg_left hpow_1 hC₁.le)
            (mul_le_mul_of_nonneg_left hpow_2 hC₂.le))
      _ = (C_K + C₁ + C₂) * β ^ n := by ring
  · refine ⟨α, hα, C_K, hC_K, fun n ↦ ?_⟩
    change P.real {ω | cauchyMLE X n ω ∈ F} ≤ C_K * α ^ n
    rw [cauchyMLE_measureReal_eq_canonical θ n hind hlaw hF_closed.measurableSet]
    have hsub : {ω | cauchyMLE canonicalSeq n ω ∈ F} ⊆
        {ω | cauchyMLE canonicalSeq n ω ∉ K} := fun ω hω hK ↦ hL_ne ⟨_, hK, hω⟩
    have hmono : P₀.real {ω | cauchyMLE canonicalSeq n ω ∈ F} ≤
        P₀.real {ω | cauchyMLE canonicalSeq n ω ∉ K} := by
      simp only [Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono hsub)
    exact hmono.trans (hK_bound n)

/-- **Proposition 6.4 (`\label{LD-consistent}`)**: for every `θ ∈ ℍ`, `ε > 0`, and i.i.d. sequence
`X_k ~ cauchyUHP θ`, there exists `β ∈ (0, 1)` such that
`P.real {ω | ε ≤ ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} = O(β ^ n)` as `n → ∞`. -/
theorem cauchyMLE_dist_ge_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) {ε : ℝ} (hε : 0 < ε) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      (fun n : ℕ ↦ P.real {ω | ε ≤ ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) =O[atTop]
        (fun n : ℕ ↦ β ^ n) := by
  rcases cauchyMLE_dist_ge_bound θ hε hind hlaw with ⟨β, hβ, C, _, hbound⟩
  refine ⟨β, hβ, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards with n
  rw [Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (pow_nonneg hβ.1.le n)]
  exact hbound n

/-- Weak consistency of `cauchyMLETuple` under product measures `Measure.pi`, matching the
consistency hypothesis of `bahadur_gupta_zabell_lower_bound`. -/
theorem tendsto_cauchyMLETuple_dist_gt_zero (θ : ℍ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real
        {x | δ < ‖(cauchyMLETuple n x : ℂ) - (θ : ℂ)‖})
      atTop (𝓝 0) := by
  rcases cauchyMLE_dist_ge_bound θ hδ (iIndepFun_canonicalSeq θ) (hasLaw_canonicalSeq θ) with
    ⟨β, hβ, C, _, hbound⟩
  have hclosed : IsClosed {t : ℍ | δ ≤ ‖(t : ℂ) - (θ : ℂ)‖} :=
    isClosed_le continuous_const ((UpperHalfPlane.continuous_coe.sub continuous_const).norm)
  have hupper : Tendsto (fun n : ℕ ↦ C * β ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub : {x : Fin n → ℝ | δ < ‖(cauchyMLETuple n x : ℂ) - (θ : ℂ)‖} ⊆
      {x : Fin n → ℝ | δ ≤ ‖(cauchyMLETuple n x : ℂ) - (θ : ℂ)‖} :=
    fun _ (h : δ < _) ↦ h.le
  have hmono : (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real
        {x | δ < ‖(cauchyMLETuple n x : ℂ) - (θ : ℂ)‖} ≤
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real
        {x | δ ≤ ‖(cauchyMLETuple n x : ℂ) - (θ : ℂ)‖} := by
    simp only [Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  refine hmono.trans ?_
  have heq := cauchyMLE_measureReal_eq_pi θ n (iIndepFun_canonicalSeq θ) (hasLaw_canonicalSeq θ)
    hclosed.measurableSet
  exact heq.symm.trans_le (hbound n)

end Papers.arxiv_2104_06112
