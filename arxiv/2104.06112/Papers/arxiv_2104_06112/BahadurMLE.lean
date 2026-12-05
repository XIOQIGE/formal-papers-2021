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

public import Papers.arxiv_2104_06112.BahadurSlope
public import Papers.arxiv_2104_06112.Defs
public import Papers.arxiv_2104_06112.Likelihood
public import Papers.arxiv_2104_06112.MLEConsistency
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2104_06112.CauchyKL

/-!
# Exact Bahadur Efficiency of the Cauchy Maximum Likelihood Estimator

This module establishes Theorem 3.2 (`\label{Bahadur-MLE}`) of `arXiv:2104.06112v2` under
standard Lean axioms, proving that the Cauchy maximum likelihood estimator `cauchyMLE` (`θ̂_n`)
achieves exact Bahadur efficiency against the optimal Bahadur slope `bahadurSlope ε θ`:

* Strict positivity `0 < P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}` for every
  `n ≥ 3` and `ε > 0`, ensuring the real logarithm is genuinely finite.
* Local second-order Cayley kernel expansion around `θ` combined with exponential consistency
  (`MLEConsistency.lean`), directional unit-circle MGF concentration, and the
  Bahadur–Gupta–Zabell lower bound (`BahadurSlope.lean`), yielding both the `Real.log` and
  `EReal` exact Bahadur limits (`-1`).

## Main declarations

* `Papers.«arxiv-2104.06112».cauchyMLE_tail_prob_pos`
* `Papers.«arxiv-2104.06112».eventually_cauchyMLE_bahadur_ratio_mem_Ioo`
* `Papers.«arxiv-2104.06112».tendsto_liminf_and_limsup_cauchyMLE_bahadur`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_cauchyMLE`
* `Papers.«arxiv-2104.06112».tendsto_liminf_and_limsup_cauchyMLE_bahadur_ereal`
* `Papers.«arxiv-2104.06112».limsup_limsup_cauchyMLE_bahadur_ereal`

## Source correspondence

* Section 3 (`2-LDP-GM-revision.tex`, lines 258–280) and Section 6.1 (lines 698–730):
  Theorem 3.2 (`\label{Bahadur-MLE}`).
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

private noncomputable def mleCanonMeasure (θ : ℍ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ cauchyUHP θ

private def mleCanonSeq (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω k

private theorem iIndepFun_mleCanonSeq (θ : ℍ) :
    iIndepFun mleCanonSeq (mleCanonMeasure θ) :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ cauchyUHP θ)
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

private theorem hasLaw_mleCanonSeq (θ : ℍ) (k : ℕ) :
    HasLaw (mleCanonSeq k) (cauchyUHP θ) (mleCanonMeasure θ) :=
  ⟨(measurable_pi_apply k).aemeasurable,
    MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ cauchyUHP θ) k⟩

private instance instIsProbabilityMeasureMleCanonMeasure (θ : ℍ) :
    IsProbabilityMeasure (mleCanonMeasure θ) :=
  (hasLaw_mleCanonSeq θ 0).isProbabilityMeasure

private theorem mle_measure_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

private theorem mle_measureReal_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) (n : ℕ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {S : Set ℍ} (hS : MeasurableSet S) :
    P.real {ω | cauchyMLE X n ω ∈ S} =
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real {x | cauchyMLETuple n x ∈ S} := by
  simp only [Measure.real, mle_measure_eq_pi θ n hind hlaw hS]

private theorem mle_measureReal_eq_canon {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) (n : ℕ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {S : Set ℍ} (hS : MeasurableSet S) :
    P.real {ω | cauchyMLE X n ω ∈ S} =
      (mleCanonMeasure θ).real {ω | cauchyMLE mleCanonSeq n ω ∈ S} := by
  rw [mle_measureReal_eq_pi θ n hind hlaw hS,
    mle_measureReal_eq_pi θ n (iIndepFun_mleCanonSeq θ) (hasLaw_mleCanonSeq θ) hS]

private theorem exp_le_quadratic_add_abs_cube {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + |u| ^ 3 := by
  have h := Complex.exp_bound (x := (u : ℂ)) (by simpa using hu) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, Complex.norm_real, Real.norm_eq_abs] at h
  have hcast : ((1 : ℂ) + (u : ℂ) + (u : ℂ) ^ 2 / 2) =
      ((1 + u + u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  have h1 := (le_abs_self (Real.exp u - (1 + u + u ^ 2 / 2))).trans h
  norm_num at h1
  have hcube : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
  linarith

/-- Strict positivity of the MLE tail probability `P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - θ‖}`
for all `n ≥ 3` and `ε > 0`. -/
theorem cauchyMLE_tail_prob_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    0 < P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} := by
  have hopen : IsOpen {t : ℍ | ε < ‖(t : ℂ) - (θ : ℂ)‖} :=
    isOpen_lt continuous_const ((UpperHalfPlane.continuous_coe.sub continuous_const).norm)
  change 0 < P.real {ω | cauchyMLE X n ω ∈ {t : ℍ | ε < ‖(t : ℂ) - (θ : ℂ)‖}}
  rw [mle_measureReal_eq_pi θ n hind hlaw hopen.measurableSet]
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ cauchyUHP θ
  let I : Set ℝ := Set.Ioo (θ.re + ε + 1) (θ.re + ε + 2)
  have hI_pos : 0 < cauchyUHP θ I := by
    have him : 0 < θ.im := θ.im_pos
    let c₀ : ℝ := θ.im / (Real.pi * ((ε + 2) ^ 2 + θ.im ^ 2))
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hwd : cauchyUHP θ = volume.withDensity (cauchyUHPPDF θ) := cauchyUHP_eq_withDensity θ
    rw [hwd, withDensity_apply _ measurableSet_Ioo]
    calc (0 : ℝ≥0∞)
      _ < ENNReal.ofReal c₀ * 1 := by
        rw [mul_one, ENNReal.ofReal_pos]; exact hc₀_pos
      _ = ∫⁻ _ in I, ENNReal.ofReal c₀ ∂volume := by
        rw [setLIntegral_const, Real.volume_Ioo,
          show θ.re + ε + 2 - (θ.re + ε + 1) = 1 by ring, ENNReal.ofReal_one]
      _ ≤ ∫⁻ x in I, cauchyUHPPDF θ x ∂volume := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun x hx ↦ ?_)
        rw [cauchyUHPPDF_apply]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [cauchyUHPPDFReal_apply]
        dsimp [c₀]
        have hrhs : Real.pi⁻¹ * θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹ =
            θ.im / (Real.pi * ((x - θ.re) ^ 2 + θ.im ^ 2)) := by
          field_simp
        rw [hrhs]
        have hsub1 : 0 < x - θ.re := by linarith [hx.1]
        have hsub2 : x - θ.re < ε + 2 := by linarith [hx.2]
        refine div_le_div_of_nonneg_left him.le (by positivity)
          (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
        nlinarith
  let Box : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ I
  have hBox_pos : 0 < μn Box := by
    dsimp [μn, Box]
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n hI_pos.ne')
  have hae_mult : μn {x | ¬ HasSubhalfMultiplicity x} = 0 := by
    have hae0 := ae_injective_and_hasSubhalfMultiplicity hn
      (iIndepFun_mleCanonSeq θ) (hasLaw_mleCanonSeq θ)
    have hpi : HasLaw (fun ω (j : Fin n) ↦ mleCanonSeq j ω) μn (mleCanonMeasure θ) :=
      ((iIndepFun_mleCanonSeq θ).precomp Fin.val_injective).hasLaw_pi
        fun j ↦ hasLaw_mleCanonSeq θ j
    have hmeas_inj : MeasurableSet {x : Fin n → ℝ | Function.Injective x} := by
      have heq : {x : Fin n → ℝ | Function.Injective x} =
          ⋂ i : Fin n, ⋂ j : {j : Fin n // i ≠ j}, {x : Fin n → ℝ | x i ≠ x j.1} := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
        exact ⟨fun hx i j hij h ↦ hij (hx h), fun h i j hxij ↦ by
          by_contra hij; exact h i j hij hxij⟩
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j.1)).measurableSet
    have hinj0 : μn {x : Fin n → ℝ | ¬ Function.Injective x} = 0 := by
      change μn ({x : Fin n → ℝ | Function.Injective x}ᶜ) = 0
      rw [← hpi.map_eq, Measure.map_apply_of_aemeasurable hpi.aemeasurable hmeas_inj.compl]
      have hsub0 : ((fun ω (j : Fin n) ↦ mleCanonSeq j ω) ⁻¹'
            {x : Fin n → ℝ | Function.Injective x}ᶜ) ⊆
          {ω | ¬ (Function.Injective (fun j : Fin n ↦ mleCanonSeq j ω) ∧
            HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω))} :=
        fun _ hω h ↦ hω h.1
      exact measure_mono_null hsub0 (ae_iff.mp hae0)
    have hsub1 : {x : Fin n → ℝ | ¬ HasSubhalfMultiplicity x} ⊆
        {x : Fin n → ℝ | ¬ Function.Injective x} :=
      fun _ hx hinj ↦ hx (hasSubhalfMultiplicity_of_injective hn hinj)
    exact measure_mono_null hsub1 hinj0
  have hsub : Box ∩ {x | HasSubhalfMultiplicity x} ⊆
      {x | cauchyMLETuple n x ∈ {t : ℍ | ε < ‖(t : ℂ) - (θ : ℂ)‖}} := by
    rintro x ⟨hxBox, hmult⟩
    let α : ℍ := cauchyMLETuple n x
    have hsum0 : ∑ j : Fin n, cayleyKernel (x j : ℂ) α = 0 :=
      sum_cayleyKernel_cauchyMLETuple hmult
    have him0 : ∑ j : Fin n, cayleyKernelIm (x j) α = 0 := by
      simp_rw [cayleyKernelIm_apply, ← Complex.im_sum, hsum0, Complex.zero_im]
    have hα_re : θ.re + ε < α.re := by
      by_contra hle
      have hα_le : α.re ≤ θ.re + ε := le_of_not_gt hle
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hneg : ∑ j : Fin n, cayleyKernelIm (x j) α < 0 := by
        refine Finset.sum_neg (fun j _ ↦ ?_) hne_fin
        have hxj : x j ∈ I := hxBox j (mem_univ j)
        have hdiff_pos : 0 < x j - α.re := by linarith [hxj.1]
        have hα_im : 0 < α.im := α.im_pos
        rw [cayleyKernelIm_eq]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      exact hneg.ne him0
    change ε < ‖(α : ℂ) - (θ : ℂ)‖
    calc ε
      _ < α.re - θ.re := by linarith
      _ ≤ |α.re - θ.re| := le_abs_self _
      _ = |((α : ℂ) - (θ : ℂ)).re| := by simp
      _ ≤ ‖(α : ℂ) - (θ : ℂ)‖ := Complex.abs_re_le_norm _
  have hpos_meas : 0 < μn {x | cauchyMLETuple n x ∈ {t : ℍ | ε < ‖(t : ℂ) - (θ : ℂ)‖}} := by
    calc (0 : ℝ≥0∞)
      _ < μn Box := hBox_pos
      _ ≤ μn (Box ∩ {x | HasSubhalfMultiplicity x}) + μn {x | ¬ HasSubhalfMultiplicity x} := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro x hx
        by_cases hm : HasSubhalfMultiplicity x
        · exact Or.inl ⟨hx, hm⟩
        · exact Or.inr hm
      _ = μn (Box ∩ {x | HasSubhalfMultiplicity x}) := by rw [hae_mult, add_zero]
      _ ≤ μn {x | cauchyMLETuple n x ∈ {t : ℍ | ε < ‖(t : ℂ) - (θ : ℂ)‖}} := measure_mono hsub
  exact ENNReal.toReal_pos hpos_meas.ne' (measure_ne_top _ _)

private noncomputable def cayleyLocalRem (θ t : ℍ) (x : ℝ) : ℂ :=
  let d : ℂ := (t : ℂ) - (θ : ℂ)
  let U : ℂ := cayleyKernel (x : ℂ) θ
  cayleyKernel (x : ℂ) t -
    (-d / (2 * Complex.I * (θ.im : ℂ)) +
      (1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * U -
      (starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * U ^ 2)

private theorem cayleyLocalRem_eq (θ t : ℍ) (x : ℝ) :
    cayleyLocalRem θ t x =
      ((starRingEnd ℂ ((t : ℂ) - (θ : ℂ)) * cayleyKernel (x : ℂ) θ - ((t : ℂ) - (θ : ℂ))) *
          starRingEnd ℂ ((t : ℂ) - (θ : ℂ))) /
        (((x : ℂ) - starRingEnd ℂ (θ : ℂ)) * ((x : ℂ) - starRingEnd ℂ (t : ℂ))) := by
  have hxθ : (x : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x θ
  have hxt : (x : ℂ) - starRingEnd ℂ (t : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x t
  have hθ_conj : 2 * Complex.I * (θ.im : ℂ) = (θ : ℂ) - starRingEnd ℂ (θ : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hθ_ne : (θ : ℂ) - starRingEnd ℂ (θ : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg θ.im_pos.le θ
  dsimp [cayleyLocalRem]
  rw [hθ_conj, cayleyKernel_apply, cayleyKernel_apply, map_sub]
  field_simp [hxθ, hxt, hθ_ne]
  ring

private theorem norm_cayleyLocalRem_le (θ t : ℍ)
    (hd : ‖(t : ℂ) - (θ : ℂ)‖ ≤ θ.im / 2) (x : ℝ) :
    ‖cayleyLocalRem θ t x‖ ≤ 4 * ‖(t : ℂ) - (θ : ℂ)‖ ^ 2 / θ.im ^ 2 := by
  have him : 0 < θ.im := θ.im_pos
  let d : ℂ := (t : ℂ) - (θ : ℂ)
  have htim : θ.im / 2 ≤ t.im := by
    have him_d : |d.im| ≤ ‖d‖ := Complex.abs_im_le_norm d
    have hd_im : d.im = t.im - θ.im := by simp [d]
    linarith [neg_abs_le d.im]
  have hxθ_ge : θ.im ≤ ‖(x : ℂ) - starRingEnd ℂ (θ : ℂ)‖ := by
    have heq : ((x : ℂ) - starRingEnd ℂ (θ : ℂ)).im = θ.im := by simp
    exact (le_abs_self θ.im).trans (by rw [← heq]; exact Complex.abs_im_le_norm _)
  have hxt_ge : θ.im / 2 ≤ ‖(x : ℂ) - starRingEnd ℂ (t : ℂ)‖ := by
    have heq : ((x : ℂ) - starRingEnd ℂ (t : ℂ)).im = t.im := by simp
    exact htim.trans ((le_abs_self t.im).trans (by rw [← heq]; exact Complex.abs_im_le_norm _))
  have hnum_le :
      ‖(starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d) * starRingEnd ℂ d‖ ≤ 2 * ‖d‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj]
    have h1 : ‖starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d‖ ≤ 2 * ‖d‖ := by
      calc ‖starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d‖
        _ ≤ ‖starRingEnd ℂ d * cayleyKernel (x : ℂ) θ‖ + ‖d‖ := norm_sub_le _ _
        _ = 2 * ‖d‖ := by rw [norm_mul, Complex.norm_conj, norm_cayleyKernel_ofReal]; ring
    nlinarith [norm_nonneg d]
  rw [cayleyLocalRem_eq, norm_div,
    norm_mul ((x : ℂ) - starRingEnd ℂ (θ : ℂ)) ((x : ℂ) - starRingEnd ℂ (t : ℂ))]
  calc ‖(starRingEnd ℂ d * cayleyKernel (x : ℂ) θ - d) * starRingEnd ℂ d‖ /
        (‖(x : ℂ) - starRingEnd ℂ (θ : ℂ)‖ * ‖(x : ℂ) - starRingEnd ℂ (t : ℂ)‖)
    _ ≤ (2 * ‖d‖ ^ 2) / (θ.im * (θ.im / 2)) := by
      refine div_le_div₀ (by positivity) hnum_le (by positivity)
        (mul_le_mul hxθ_ge hxt_ge (by positivity) (him.le.trans hxθ_ge))
    _ = 4 * ‖d‖ ^ 2 / θ.im ^ 2 := by field_simp [him.ne']; ring

private theorem local_cayley_meanU_lower_bound (θ t : ℍ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) {ξ ε δ₀ : ℝ} (hξ_pos : 0 < ξ) (hξ_lt1 : ξ < 1)
    (hδ₀_le_im4 : δ₀ ≤ θ.im / 4) (hδ₀_le_ξ : 8 * δ₀ / θ.im ≤ ξ / 3)
    (hd_gt : ε < ‖(t : ℂ) - (θ : ℂ)‖) (hd_le : ‖(t : ℂ) - (θ : ℂ)‖ ≤ δ₀)
    (hsq_le : ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ ^ 2‖ ≤ ξ / 3)
    (hsum0 : ∑ j : Fin n, cayleyKernel (x j : ℂ) t = 0) :
    (1 - ξ) * ε / (2 * θ.im) < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ‖ := by
  have him : 0 < θ.im := θ.im_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let d : ℂ := (t : ℂ) - (θ : ℂ)
  have hd_le_im2 : ‖d‖ ≤ θ.im / 2 := hd_le.trans (by linarith)
  let meanU : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ
  let meanU2 : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ ^ 2
  let meanRem : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyLocalRem θ t (x j)
  have hlin_id : d / (2 * Complex.I * (θ.im : ℂ)) =
      (1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * meanU -
        (starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * meanU2 + meanRem := by
    have hpt : ∀ j : Fin n, cayleyKernel (x j : ℂ) t =
        -d / (2 * Complex.I * (θ.im : ℂ)) +
          (1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) *
            cayleyKernel (x j : ℂ) θ -
          (starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) *
            cayleyKernel (x j : ℂ) θ ^ 2 +
          cayleyLocalRem θ t (x j) := fun j ↦ by
      dsimp [cayleyLocalRem, d]; ring
    have hsum_exp : (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) t =
        -d / (2 * Complex.I * (θ.im : ℂ)) +
          (1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * meanU -
          (starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * meanU2 + meanRem := by
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp [meanU, meanU2, meanRem]
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_c]
    rw [hsum0, mul_zero, neg_div] at hsum_exp
    have hadd0 : -((d / (2 * Complex.I * (θ.im : ℂ)))) +
        ((1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * meanU -
          (starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * meanU2 + meanRem) = 0 := by
      simpa [add_assoc, sub_eq_add_neg] using hsum_exp.symm
    exact (neg_add_eq_zero.mp hadd0)
  have hnorm_2im : ‖2 * Complex.I * (θ.im : ℂ)‖ = 2 * θ.im := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg him.le]
  have hrem_norm : ‖meanRem‖ ≤ 4 * ‖d‖ ^ 2 / θ.im ^ 2 := by
    dsimp [meanRem]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hn_inv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, cayleyLocalRem θ t (x j)‖
      _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖cayleyLocalRem θ t (x j)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn_inv_nn
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (4 * ‖d‖ ^ 2 / θ.im ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ norm_cayleyLocalRem_le θ t hd_le_im2 _) hn_inv_nn
      _ = 4 * ‖d‖ ^ 2 / θ.im ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
  have hδ₀_div_le : δ₀ / θ.im ≤ ξ / 24 := by
    have h8 : 8 * (δ₀ / θ.im) ≤ ξ / 3 := by rwa [mul_div_assoc']
    linarith
  have hcoeff_norm :
      ‖1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))‖ ≤ 1 + ξ / 24 := by
    calc ‖1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))‖
      _ ≤ 1 + (‖d‖ + ‖d‖) / (2 * θ.im) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_div, hnorm_2im]
        refine add_le_add_right (div_le_div_of_nonneg_right ?_ (by positivity)) 1
        exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])
      _ = 1 + ‖d‖ / θ.im := by field_simp [him.ne']; ring
      _ ≤ 1 + δ₀ / θ.im := add_le_add_right (div_le_div_of_nonneg_right hd_le him.le) 1
      _ ≤ 1 + ξ / 24 := by linarith
  have hd_ineq : ‖d‖ / (2 * θ.im) ≤
      (1 + ξ / 24) * ‖meanU‖ + (‖d‖ / (2 * θ.im)) * (2 * ξ / 3) := by
    have h1 := congrArg norm hlin_id
    rw [norm_div, hnorm_2im] at h1
    have htri1 := (norm_add_le _ meanRem).trans_eq' h1.symm
    have htri2 := norm_sub_le
      ((1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * meanU)
      ((starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * meanU2)
    have ht_u : ‖(1 + (d + starRingEnd ℂ d) / (2 * Complex.I * (θ.im : ℂ))) * meanU‖ ≤
        (1 + ξ / 24) * ‖meanU‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hcoeff_norm (norm_nonneg _)
    have ht_u2 : ‖(starRingEnd ℂ d / (2 * Complex.I * (θ.im : ℂ))) * meanU2‖ ≤
        (‖d‖ / (2 * θ.im)) * (ξ / 3) := by
      rw [norm_mul, norm_div, Complex.norm_conj, hnorm_2im]
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have ht_rem : ‖meanRem‖ ≤ (‖d‖ / (2 * θ.im)) * (ξ / 3) := by
      have h8 : 4 * ‖d‖ ^ 2 / θ.im ^ 2 = (‖d‖ / (2 * θ.im)) * (8 * ‖d‖ / θ.im) := by
        field_simp [him.ne']; ring
      have h8_le : 8 * ‖d‖ / θ.im ≤ ξ / 3 :=
        (div_le_div_of_nonneg_right (by linarith [hd_le]) him.le).trans hδ₀_le_ξ
      refine hrem_norm.trans ?_
      rw [h8]
      exact mul_le_mul_of_nonneg_left h8_le (by positivity)
    linarith
  have hsub_lhs : (1 - 2 * ξ / 3) * (‖d‖ / (2 * θ.im)) ≤ (1 + ξ / 24) * ‖meanU‖ := by
    linarith
  have hfac : (1 - ξ) * (1 + ξ / 24) ≤ 1 - 2 * ξ / 3 := by nlinarith
  have hle_u : (1 - ξ) * (‖d‖ / (2 * θ.im)) ≤ ‖meanU‖ := by
    have hpos24 : 0 < 1 + ξ / 24 := by linarith
    rw [← mul_le_mul_iff_right₀ hpos24]
    calc (1 + ξ / 24) * ((1 - ξ) * (‖d‖ / (2 * θ.im)))
      _ = ((1 - ξ) * (1 + ξ / 24)) * (‖d‖ / (2 * θ.im)) := by ring
      _ ≤ (1 - 2 * ξ / 3) * (‖d‖ / (2 * θ.im)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      _ ≤ (1 + ξ / 24) * ‖meanU‖ := hsub_lhs
  have hlt_ρ : (1 - ξ) * ε / (2 * θ.im) < (1 - ξ) * (‖d‖ / (2 * θ.im)) := by
    rw [mul_div_assoc']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hd_gt (by linarith)) (by positivity)
  exact hlt_ρ.trans_le hle_u

private theorem exists_unit_circle_cover {ξ : ℝ} (hξ_pos : 0 < ξ) (hξ_lt1 : ξ < 1) :
    ∃ F : Finset ℂ, (∀ v ∈ F, ‖v‖ = 1) ∧
      ∀ z : ℂ, 0 < ‖z‖ → ∃ v ∈ F, (1 - ξ) * ‖z‖ < (starRingEnd ℂ v * z).re := by
  let S : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hcover : S ⊆ ⋃ v : S, Metric.ball v.1 ξ := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self hξ_pos⟩
  rcases (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
      (fun v : S ↦ Metric.ball v.1 ξ) (fun _ ↦ Metric.isOpen_ball) hcover with ⟨s, hs⟩
  classical
  let F : Finset ℂ := s.image Subtype.val
  refine ⟨F, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    exact mem_sphere_zero_iff_norm.mp u.2
  · intro z hz_pos
    let w : ℂ := z / (‖z‖ : ℂ)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
    have hw_mem : w ∈ S := mem_sphere_zero_iff_norm.mpr hw_norm
    have hw_cov := hs hw_mem
    simp only [mem_iUnion] at hw_cov
    rcases hw_cov with ⟨u, hu_s, hw_ball⟩
    have hv_F : u.1 ∈ F := Finset.mem_image_of_mem Subtype.val hu_s
    have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hdist : ‖w - u.1‖ < ξ := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
    have hid : ‖w - u.1‖ ^ 2 = 2 - 2 * (starRingEnd ℂ u.1 * w).re := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm]; norm_num
      have h2 : ‖u.1‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
      rw [Complex.sq_norm]
      rw [Complex.sq_norm] at h1 h2
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im] at h1 h2 ⊢
      linarith
    have hre_w : 1 - ξ < (starRingEnd ℂ u.1 * w).re := by
      have hsq_lt : ‖w - u.1‖ ^ 2 < 2 * ξ := by
        have h1 : ‖w - u.1‖ ^ 2 < ξ ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (w - u.1)]) hdist
        nlinarith
      linarith
    refine ⟨u.1, hv_F, ?_⟩
    have hz_eq : z = (‖z‖ : ℂ) * w := by
      dsimp [w]; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
    have hre_z : (starRingEnd ℂ u.1 * z).re = ‖z‖ * (starRingEnd ℂ u.1 * w).re := by
      conv_lhs => rw [hz_eq]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ u.1) (‖z‖ : ℂ), mul_assoc, Complex.re_ofReal_mul]
    rw [hre_z, mul_comm (1 - ξ) ‖z‖]
    exact mul_lt_mul_of_pos_left hre_w hz_pos

private theorem directional_mgf_single_le (θ : ℍ) {v : ℂ} (hv : ‖v‖ = 1)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le1 : lam ≤ 1) :
    (∫ x : ℝ, Real.exp (lam * (starRingEnd ℂ v * cayleyKernel (x : ℂ) θ).re) ∂cauchyUHP θ) ≤
      Real.exp (lam ^ 2 / 4 + lam ^ 3) := by
  let Z : ℝ → ℂ := fun x ↦ starRingEnd ℂ v * cayleyKernel (x : ℂ) θ
  let W : ℝ → ℝ := fun x ↦ (Z x).re
  have hZ_cont : Continuous Z := continuous_const.mul (continuous_cayleyKernel_ofReal θ)
  have hW_cont : Continuous W := Complex.continuous_re.comp hZ_cont
  have hZ_norm : ∀ x : ℝ, ‖Z x‖ = 1 := fun x ↦ by
    dsimp [Z]; rw [norm_mul, Complex.norm_conj, hv, norm_cayleyKernel_ofReal, one_mul]
  have hW_abs : ∀ x : ℝ, |W x| ≤ 1 := fun x ↦
    (Complex.abs_re_le_norm (Z x)).trans_eq (hZ_norm x)
  have hint_Z : Integrable Z (cauchyUHP θ) :=
    Integrable.of_bound hZ_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ (hZ_norm x).le)
  have hint_Z2 : Integrable (fun x ↦ Z x ^ 2) (cauchyUHP θ) :=
    Integrable.of_bound (hZ_cont.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_pow, hZ_norm, one_pow])
  have hint_W : Integrable W (cauchyUHP θ) := Complex.reCLM.integrable_comp hint_Z
  have hint_W2 : Integrable (fun x ↦ W x ^ 2) (cauchyUHP θ) :=
    Integrable.of_bound (hW_cont.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow, sq_le_one_iff_abs_le_one, abs_abs]
        exact hW_abs x)
  have hexp_W : ∫ x : ℝ, W x ∂cauchyUHP θ = 0 := by
    have hZ0 : ∫ x : ℝ, Z x ∂cauchyUHP θ = 0 := by
      dsimp [Z]
      rw [integral_const_mul, integral_cayleyKernel_cauchyUHP, cayleyKernel_self, mul_zero]
    have h := Complex.reCLM.integral_comp_comm hint_Z
    change (∫ x : ℝ, W x ∂cauchyUHP θ) = (∫ x : ℝ, Z x ∂cauchyUHP θ).re at h
    rw [h, hZ0, Complex.zero_re]
  have hexp_W2 : ∫ x : ℝ, W x ^ 2 ∂cauchyUHP θ = 1 / 2 := by
    have hZ2_0 : ∫ x : ℝ, Z x ^ 2 ∂cauchyUHP θ = 0 := by
      have heq : (fun x : ℝ ↦ Z x ^ 2) =
          fun x : ℝ ↦ (starRingEnd ℂ v) ^ 2 * cayleyKernel (x : ℂ) θ ^ 2 := by
        ext x; dsimp [Z]; ring
      rw [heq, integral_const_mul,
        integral_cayleyKernel_pow_self_eq_zero θ (by norm_num : 1 ≤ 2), mul_zero]
    have hre_Z2 : ∫ x : ℝ, (Z x ^ 2).re ∂cauchyUHP θ = 0 := by
      have h := Complex.reCLM.integral_comp_comm hint_Z2
      change (∫ x : ℝ, (Z x ^ 2).re ∂cauchyUHP θ) = (∫ x : ℝ, Z x ^ 2 ∂cauchyUHP θ).re at h
      rw [h, hZ2_0, Complex.zero_re]
    have hpt : ∀ x : ℝ, (Z x ^ 2).re = 2 * W x ^ 2 - 1 := fun x ↦ by
      have hns : (Z x).re ^ 2 + (Z x).im ^ 2 = 1 := by
        have h1 : ‖Z x‖ ^ 2 = 1 := by rw [hZ_norm]; norm_num
        rw [Complex.sq_norm, Complex.normSq_apply] at h1
        nlinarith
      have hsq : Z x ^ 2 = Z x * Z x := sq (Z x)
      rw [hsq, Complex.mul_re]
      dsimp [W]
      linarith
    simp_rw [hpt] at hre_Z2
    rw [integral_sub (hint_W2.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hre_Z2
    linarith
  have hlam_abs : ∀ x : ℝ, |lam * W x| ≤ 1 := fun x ↦ by
    rw [abs_mul, abs_of_pos hlam_pos]
    exact (mul_le_mul hlam_le1 (hW_abs x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (lam * W x)) (cauchyUHP θ) :=
    Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul hW_cont)).aestronglyMeasurable
      (Real.exp 1)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact (le_abs_self _).trans (hlam_abs x))
  have hint12 : Integrable (fun x : ℝ ↦ 1 + lam * W x) (cauchyUHP θ) :=
    (integrable_const 1).add (hint_W.const_mul lam)
  have hint123 : Integrable (fun x : ℝ ↦ (1 + lam * W x) + (lam ^ 2 / 2) * W x ^ 2)
      (cauchyUHP θ) := hint12.add (hint_W2.const_mul (lam ^ 2 / 2))
  calc (∫ x : ℝ, Real.exp (lam * W x) ∂cauchyUHP θ)
    _ ≤ ∫ x : ℝ, (((1 + lam * W x) + (lam ^ 2 / 2) * W x ^ 2) + lam ^ 3) ∂cauchyUHP θ := by
      refine integral_mono hint_exp (hint123.add (integrable_const (lam ^ 3))) fun x ↦ ?_
      have h1 := exp_le_quadratic_add_abs_cube (hlam_abs x)
      have hcube : |lam * W x| ^ 3 ≤ lam ^ 3 := by
        rw [abs_mul, abs_of_pos hlam_pos, mul_pow]
        exact mul_le_of_le_one_right (pow_nonneg hlam_pos.le 3)
          (pow_le_one₀ (abs_nonneg _) (hW_abs x))
      have hsq : (lam * W x) ^ 2 / 2 = (lam ^ 2 / 2) * W x ^ 2 := by ring
      linarith
    _ = (∫ x : ℝ, ((1 + lam * W x) + (lam ^ 2 / 2) * W x ^ 2) ∂cauchyUHP θ) +
        ∫ _ : ℝ, lam ^ 3 ∂cauchyUHP θ :=
      integral_add hint123 (integrable_const (lam ^ 3))
    _ = ((∫ x : ℝ, (1 + lam * W x) ∂cauchyUHP θ) +
        ∫ x : ℝ, (lam ^ 2 / 2) * W x ^ 2 ∂cauchyUHP θ) + lam ^ 3 := by
      rw [integral_add hint12 (hint_W2.const_mul (lam ^ 2 / 2))]; simp
    _ = ((∫ _ : ℝ, (1 : ℝ) ∂cauchyUHP θ) + ∫ x : ℝ, lam * W x ∂cauchyUHP θ) +
        (lam ^ 2 / 2) * (1 / 2) + lam ^ 3 := by
      rw [integral_add (integrable_const 1) (hint_W.const_mul lam),
        integral_const_mul (lam ^ 2 / 2) (fun x ↦ W x ^ 2), hexp_W2]
    _ = 1 + lam ^ 2 / 4 + lam ^ 3 := by
      rw [integral_const_mul lam W, hexp_W]; simp; ring
    _ ≤ Real.exp (lam ^ 2 / 4 + lam ^ 3) := by
      linarith [Real.add_one_le_exp (lam ^ 2 / 4 + lam ^ 3)]

private theorem directional_tail_bound (θ : ℍ) {v : ℂ} (hv : ‖v‖ = 1)
    {ρ' : ℝ} (hρ_pos : 0 < ρ') (h2ρ_le1 : 2 * ρ' ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (mleCanonMeasure θ).real {ω | ρ' <
        (n : ℝ)⁻¹ * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re} ≤
      Real.exp (-(n : ℝ) * (ρ' ^ 2 - 8 * ρ' ^ 3)) := by
  let P₀ := mleCanonMeasure θ
  let lam : ℝ := 2 * ρ'
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  let f : ℝ → ℝ := fun x ↦ Real.exp (lam * (starRingEnd ℂ v * cayleyKernel (x : ℂ) θ).re)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.mul (continuous_cayleyKernel_ofReal θ))))
  have hint_prod : ∀ m : ℕ,
      (∫ ω : ℕ → ℝ, (∏ k ∈ Finset.range m, f (ω k)) ∂P₀) ≤
        (Real.exp (lam ^ 2 / 4 + lam ^ 3)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      let A : (ℕ → ℝ) → ℝ := fun ω ↦ ∏ k ∈ Finset.range m, f (ω k)
      let B : (ℕ → ℝ) → ℝ := fun ω ↦ f (ω m)
      have hpeq : (fun ω : ℕ → ℝ ↦ ∏ k ∈ Finset.range (m + 1), f (ω k)) =
          fun ω ↦ A ω * B ω := by ext ω; exact Finset.prod_range_succ _ m
      have hind_m : IndepFun A B P₀ := by
        have hind0 := ProbabilityTheory.iIndepFun.indepFun_finsetProd_of_notMem
          ((iIndepFun_mleCanonSeq θ).comp (fun _ ↦ f) (fun _ ↦ hf_cont.measurable))
          (fun k ↦ hf_cont.measurable.comp (measurable_pi_apply k))
          (s := Finset.range m) (i := m) (by simp)
        have hA_eq : (∏ j ∈ Finset.range m, f ∘ mleCanonSeq j) = A := by
          ext ω; simp [A, mleCanonSeq, Finset.prod_apply]
        have hB_eq : f ∘ mleCanonSeq m = B := by ext ω; rfl
        rwa [hA_eq, hB_eq] at hind0
      have hA_meas : Measurable A :=
        Finset.measurable_prod (Finset.range m) fun k _ ↦
          hf_cont.measurable.comp (measurable_pi_apply k)
      have hB_meas : Measurable B := hf_cont.measurable.comp (measurable_pi_apply m)
      have hint_mul : (∫ ω, A ω * B ω ∂P₀) = (∫ ω, A ω ∂P₀) * (∫ ω, B ω ∂P₀) :=
        hind_m.integral_mul_eq_mul_integral hA_meas.aestronglyMeasurable
          hB_meas.aestronglyMeasurable
      rw [hpeq, hint_mul, pow_succ]
      have hint_B : (∫ ω, B ω ∂P₀) ≤ Real.exp (lam ^ 2 / 4 + lam ^ 3) := by
        have hlaw_m := hasLaw_mleCanonSeq θ m
        have heq : (∫ ω, B ω ∂P₀) = ∫ x : ℝ, f x ∂cauchyUHP θ := by
          rw [← hlaw_m.map_eq, integral_map hlaw_m.aemeasurable hf_cont.aestronglyMeasurable]
          rfl
        exact heq.trans_le (directional_mgf_single_le θ hv hlam_pos h2ρ_le1)
      exact mul_le_mul ih hint_B (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        (pow_nonneg (Real.exp_pos _).le m)
  let prodN : (ℕ → ℝ) → ℝ := fun ω ↦ ∏ k ∈ Finset.range n, f (ω k)
  have hprodN_eq : ∀ ω : ℕ → ℝ, prodN ω =
      Real.exp (lam * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re) := by
    intro ω
    dsimp [prodN, f]
    rw [← Real.exp_sum, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range
        (fun k ↦ lam * (starRingEnd ℂ v * cayleyKernel (ω k : ℂ) θ).re) n]
  have hint_N : Integrable prodN P₀ := by
    refine (integrable_const ((Real.exp 1) ^ n)).mono'
      (Finset.measurable_prod (Finset.range n) fun k _ ↦
        hf_cont.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hprodN_eq, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hsum_abs : ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re ≤
        ∑ j : Fin n, |(starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re| :=
      (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
    calc lam * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re
      _ ≤ lam * ∑ j : Fin n, |(starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re| :=
        mul_le_mul_of_nonneg_left hsum_abs hlam_pos.le
      _ ≤ 1 * ∑ j : Fin n, |(starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re| :=
        mul_le_mul_of_nonneg_right h2ρ_le1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ 1 * ∑ _ : Fin n, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) zero_le_one
        exact (Complex.abs_re_le_norm _).trans_eq
          (by rw [norm_mul, Complex.norm_conj, hv, norm_cayleyKernel_ofReal, one_mul])
      _ = (n : ℝ) * 1 := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub : {ω : ℕ → ℝ | ρ' <
        (n : ℝ)⁻¹ * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re} ⊆
      {ω : ℕ → ℝ | Real.exp ((n : ℝ) * lam * ρ') ≤ prodN ω} := by
    intro ω hω
    change Real.exp ((n : ℝ) * lam * ρ') ≤ prodN ω
    rw [hprodN_eq, Real.exp_le_exp]
    have hsum_gt : (n : ℝ) * ρ' <
        ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re := by
      have hmul := mul_lt_mul_of_pos_left hω hn_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hsum_gt hlam_pos
    linarith
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ by rw [hprodN_eq]; exact (Real.exp_pos _).le)
    hint_N (Real.exp ((n : ℝ) * lam * ρ'))
  have hmono : P₀.real {ω | ρ' <
        (n : ℝ)⁻¹ * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re} ≤
      P₀.real {ω | Real.exp ((n : ℝ) * lam * ρ') ≤ prodN ω} := by
    simp only [Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono hsub)
  have hint_ub := hint_prod n
  rw [← Real.exp_nat_mul] at hint_ub
  have hmul_le : Real.exp ((n : ℝ) * lam * ρ') *
      P₀.real {ω | ρ' <
        (n : ℝ)⁻¹ * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re} ≤
      Real.exp ((n : ℝ) * (lam ^ 2 / 4 + lam ^ 3)) :=
    (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans (hmarkov.trans hint_ub)
  rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at hmul_le
  refine hmul_le.trans_eq ?_
  congr 1
  dsimp [lam]
  ring

private theorem bahadurSlopeReal_pos (θ : ℍ) {ε : ℝ} (hε : 0 < ε) :
    0 < bahadurSlopeReal ε θ := by
  have him : 0 < θ.im := θ.im_pos
  rw [bahadurSlopeReal_eq θ hε.le]
  exact Real.log_pos (by linarith [show 0 < ε ^ 2 / (4 * θ.im * (θ.im + ε)) by positivity])

private theorem one_sub_pow_six_gt {η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1 / 4) :
    1 - η₁ / 2 < (1 - η₁ / 16) ^ 6 := by
  let t : ℝ := η₁ / 16
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ 1 / 64 := by dsimp [t]; linarith
  have hfac : (1 - t) ^ 6 - (1 - 6 * t) =
      t ^ 2 * ((15 - 20 * t) + (15 - 6 * t) * t ^ 2 + t ^ 4) := by ring
  have hnonneg : 0 ≤ (1 - t) ^ 6 - (1 - 6 * t) := by
    rw [hfac]
    have h15_20 : 0 ≤ 15 - 20 * t := by linarith
    have h15_6 : 0 ≤ 15 - 6 * t := by linarith
    positivity
  change 1 - η₁ / 2 < (1 - t) ^ 6
  dsimp [t] at hnonneg ⊢
  linarith

/-- **Uniform two-sided Bahadur rate sandwich for `cauchyMLE` (`Real.log` formulation)**: for
every `θ ∈ ℍ`, i.i.d. sequence `X_k ~ cauchyUHP θ`, and `η > 0`, eventually as `ε → 0⁺` and
eventually as `n → ∞`, `log P(‖θ̂_n - θ‖ > ε) / (n b(ε, θ)) ∈ (-1 - η, -1 + η)`. -/
theorem eventually_cauchyMLE_bahadur_ratio_mem_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ) ∈
        Set.Ioo (-1 - η) (-1 + η) := by
  have him : 0 < θ.im := θ.im_pos
  let η₁ : ℝ := min (η / 2) (1 / 4)
  have hη₁_pos : 0 < η₁ := lt_min (half_pos hη) (by norm_num)
  have hη₁_le : η₁ ≤ 1 / 4 := min_le_right _ _
  have hη₁_lt_η : η₁ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  let ξ : ℝ := η₁ / 16
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  have hξ_le : ξ ≤ 1 / 64 := by dsimp [ξ]; linarith
  have hξ_lt1 : ξ < 1 := by linarith
  have hpow6 : 1 - η₁ / 2 < (1 - ξ) ^ 6 := one_sub_pow_six_gt hη₁_pos hη₁_le
  let η₀ : ℝ := ξ / 3
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  let δ₀ : ℝ := min (θ.im / 4) ((ξ / 3) * θ.im / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀_le_im4 : δ₀ ≤ θ.im / 4 := min_le_left _ _
  have hδ₀_le_ξ : 8 * δ₀ / θ.im ≤ ξ / 3 := by
    have hle : δ₀ ≤ (ξ / 3) * θ.im / 8 := min_le_right _ _
    rw [div_le_iff₀ him]; linarith
  let P₀ := mleCanonMeasure θ
  rcases cauchyMLE_dist_ge_bound θ hδ₀_pos (iIndepFun_mleCanonSeq θ) (hasLaw_mleCanonSeq θ)
      with ⟨β₀, hβ₀, C₀, hC₀_pos, hδ₀_bound⟩
  let c₀ : ℝ := -Real.log β₀
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith [Real.log_neg hβ₀.1 hβ₀.2]
  let c₁ : ℝ := η₀ ^ 2 / 8
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  rcases exists_unit_circle_cover hξ_pos hξ_lt1 with ⟨F, hF_unit, hF_cov⟩
  have hslope_lim := tendsto_bahadurSlopeReal_div_sq θ
  have hub_lim : (1 : ℝ) / (4 * θ.im ^ 2) < ((1 - ξ) ^ 6 / (1 - η₁ / 2)) / (4 * θ.im ^ 2) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hev_slope_ratio : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      bahadurSlopeReal ε θ / ε ^ 2 < ((1 - ξ) ^ 6 / (1 - η₁ / 2)) / (4 * θ.im ^ 2) :=
    hslope_lim.eventually (gt_mem_nhds hub_lim)
  have hslope_tend0 : Tendsto (fun ε : ℝ ↦ bahadurSlopeReal ε θ) (𝓝[>] 0) (𝓝 0) := by
    have hsq_tend : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ((0 : ℝ) ^ 2) = 0 := by norm_num
      conv_rhs => rw [← h0]
      exact ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hslope_lim.mul hsq_tend
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne')
  have hev_slope_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), bahadurSlopeReal ε θ < min c₀ c₁ :=
    hslope_tend0.eventually (gt_mem_nhds (lt_min hc₀_pos hc₁_pos))
  let ε_cap : ℝ := min δ₀ (min θ.im (ξ * θ.im / 4))
  have hε_cap_pos : 0 < ε_cap := lt_min hδ₀_pos (lt_min him (by positivity))
  have hev_cap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε_cap :=
    nhdsWithin_le_nhds (Iio_mem_nhds hε_cap_pos)
  filter_upwards [self_mem_nhdsWithin, hev_cap, hev_slope_ratio, hev_slope_small]
    with ε (hε_pos : 0 < ε) hε_lt_cap hratio hsmall
  have hε_lt_δ₀ : ε < δ₀ := hε_lt_cap.trans_le (min_le_left _ _)
  have hε_lt_im : ε < θ.im := hε_lt_cap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_ξ : ε < ξ * θ.im / 4 :=
    hε_lt_cap.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb_pos : 0 < bahadurSlopeReal ε θ := bahadurSlopeReal_pos θ hε_pos
  have hopen_ε : IsOpen {t : ℍ | ε < ‖(t : ℂ) - (θ : ℂ)‖} :=
    isOpen_lt continuous_const ((UpperHalfPlane.continuous_coe.sub continuous_const).norm)
  have hbgz := bahadur_gupta_zabell_lower_bound
    (T := fun n x ↦ (cauchyMLETuple n x : ℂ))
    (fun n ↦ UpperHalfPlane.continuous_coe.measurable.comp (measurable_cauchyMLETuple n))
    tendsto_cauchyMLETuple_dist_gt_zero θ hε_pos
  have hb_ereal : -(bahadurSlope ε θ : EReal) = ((-bahadurSlopeReal ε θ : ℝ) : EReal) := by
    rw [bahadurSlope_eq θ hε_pos.le, ← bahadurSlopeReal_eq θ hε_pos.le,
      EReal.coe_ennreal_ofReal, max_eq_left hb_pos.le, EReal.coe_neg]
  have hlt_liminf : ((-(1 + η) * bahadurSlopeReal ε θ : ℝ) : EReal) <
      liminf (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((Measure.pi fun _ : Fin n ↦ cauchyUHP θ)
            {x | ε < ‖(cauchyMLETuple n x : ℂ) - (θ : ℂ)‖})) atTop := by
    refine lt_of_lt_of_le ?_ hbgz
    rw [hb_ereal, EReal.coe_lt_coe_iff]
    nlinarith
  have hev_lb := Filter.eventually_lt_of_lt_liminf hlt_liminf
  let ρ : ℝ := (1 - ξ) * ε / (2 * θ.im)
  let ρ' : ℝ := (1 - ξ) * ρ
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ'_pos : 0 < ρ' := by dsimp [ρ']; positivity
  have hρ'_le : ρ' ≤ ε / (2 * θ.im) := by
    dsimp [ρ', ρ]
    have hsq : (1 - ξ) * (1 - ξ) ≤ 1 := by nlinarith
    calc (1 - ξ) * ((1 - ξ) * ε / (2 * θ.im))
      _ = ((1 - ξ) * (1 - ξ)) * (ε / (2 * θ.im)) := by ring
      _ ≤ 1 * (ε / (2 * θ.im)) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = ε / (2 * θ.im) := one_mul _
  have h2ρ'_le1 : 2 * ρ' ≤ 1 := by
    have h2 : ε / (2 * θ.im) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  have h8ρ'_le : 8 * ρ' ≤ ξ := by
    have h2 : 8 * (ε / (2 * θ.im)) ≤ ξ := by
      rw [show 8 * (ε / (2 * θ.im)) = 4 * ε / θ.im by ring, div_le_iff₀ him]
      linarith
    linarith
  have hrate_dir : (1 - η₁ / 2) * bahadurSlopeReal ε θ ≤ ρ' ^ 2 - 8 * ρ' ^ 3 := by
    have h1 : (1 - ξ) ^ 2 ≤ 1 - 8 * ρ' := by nlinarith
    have hρ'_sq : ρ' ^ 2 = (1 - ξ) ^ 4 * ε ^ 2 / (4 * θ.im ^ 2) := by
      dsimp [ρ', ρ]; ring
    have h2 : (1 - ξ) ^ 6 * ε ^ 2 / (4 * θ.im ^ 2) ≤ ρ' ^ 2 - 8 * ρ' ^ 3 := by
      calc (1 - ξ) ^ 6 * ε ^ 2 / (4 * θ.im ^ 2)
        _ = ρ' ^ 2 * (1 - ξ) ^ 2 := by rw [hρ'_sq]; ring
        _ ≤ ρ' ^ 2 * (1 - 8 * ρ') := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ')
        _ = ρ' ^ 2 - 8 * ρ' ^ 3 := by ring
    have h3 : (1 - η₁ / 2) * bahadurSlopeReal ε θ ≤ (1 - ξ) ^ 6 * ε ^ 2 / (4 * θ.im ^ 2) := by
      have hmul := mul_lt_mul_of_pos_right hratio (sq_pos_of_pos hε_pos)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hε_pos.ne')] at hmul
      have hmul2 := mul_lt_mul_of_pos_left hmul (show 0 < 1 - η₁ / 2 by linarith)
      have hrhs : (1 - η₁ / 2) * ((((1 - ξ) ^ 6 / (1 - η₁ / 2)) / (4 * θ.im ^ 2)) * ε ^ 2) =
          (1 - ξ) ^ 6 * ε ^ 2 / (4 * θ.im ^ 2) := by
        have hne1 : 2 - η₁ ≠ 0 := by linarith
        have hne2 : 1 - η₁ / 2 ≠ 0 := by linarith
        field_simp [hne1, hne2, him.ne']
      linarith
    exact h3.trans h2
  let C_tot : ℝ := C₀ + 4 + (F.card : ℝ)
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  have hlog_div_tend : Tendsto
      (fun n : ℕ ↦ Real.log C_tot / ((n : ℝ) * bahadurSlopeReal ε θ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (Real.log C_tot / bahadurSlopeReal ε θ) * (n : ℝ)⁻¹)
        atTop (𝓝 ((Real.log C_tot / bahadurSlopeReal ε θ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    field_simp
  have hev_n_cap := hlog_div_tend.eventually (gt_mem_nhds (half_pos hη₁_pos))
  filter_upwards [eventually_ge_atTop 3, hev_lb, hev_n_cap] with n hn_ge3 hlb_n hn_cap
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnb_pos : 0 < (n : ℝ) * bahadurSlopeReal ε θ := mul_pos hn_pos hb_pos
  have hprob_pos : 0 < P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} :=
    cauchyMLE_tail_prob_pos θ hn_ge3 hε_pos hind hlaw
  constructor
  · have hmeas_eq : (Measure.pi fun _ : Fin n ↦ cauchyUHP θ)
          {x | ε < ‖(cauchyMLETuple n x : ℂ) - (θ : ℂ)‖} =
        P {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} :=
      (mle_measure_eq_pi θ n hind hlaw hopen_ε.measurableSet).symm
    rw [hmeas_eq, ENNReal.log_pos_real' hprob_pos, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
      at hlb_n
    rw [lt_div_iff₀ hnb_pos]
    have hmul := mul_lt_mul_of_pos_left hlb_n hn_pos
    have hmul_rhs :
        (n : ℝ) * ((n : ℝ)⁻¹ * Real.log (P {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}).toReal) =
          Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]; rfl
    have hmul_lhs : (n : ℝ) * (-(1 + η) * bahadurSlopeReal ε θ) =
        (-1 - η) * ((n : ℝ) * bahadurSlopeReal ε θ) := by ring
    linarith
  · have hprob_eq_P0 : P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} =
        P₀.real {ω | ε < ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖} :=
      mle_measureReal_eq_canon θ n hind hlaw hopen_ε.measurableSet
    let E_far : Set (ℕ → ℝ) := {ω | δ₀ ≤ ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖}
    let E_sq : Set (ℕ → ℝ) :=
      {ω | η₀ < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (mleCanonSeq j ω : ℂ) θ ^ 2‖}
    let E_dir : ℂ → Set (ℕ → ℝ) := fun v ↦
      {ω | ρ' < (n : ℝ)⁻¹ * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re}
    have hgood_sub :
        {ω : ℕ → ℝ | HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω)} ∩
          {ω : ℕ → ℝ | ε < ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖} ⊆
        E_far ∪ E_sq ∪ (⋃ v ∈ F, E_dir v) := by
      rintro ω ⟨hmult, hε_gt⟩
      by_cases hfar : δ₀ ≤ ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖
      · exact Or.inl (Or.inl hfar)
      · by_cases hsq : η₀ < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (mleCanonSeq j ω : ℂ) θ ^ 2‖
        · exact Or.inl (Or.inr hsq)
        · right
          let t : ℍ := cauchyMLE mleCanonSeq n ω
          let meanU : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (ω j.1 : ℂ) θ
          have hsum0 : ∑ j : Fin n, cayleyKernel (ω j.1 : ℂ) t = 0 := by
            simpa [t, cauchyMLE_apply, mleCanonSeq] using
              sum_cayleyKernel_cauchyMLETuple hmult
          have hmeanU_gt : ρ < ‖meanU‖ :=
            local_cayley_meanU_lower_bound θ t (by omega : 1 ≤ n) (fun j ↦ ω j.1)
              hξ_pos hξ_lt1 hδ₀_le_im4 hδ₀_le_ξ hε_gt (lt_of_not_ge hfar).le
              (le_of_not_gt hsq) hsum0
          rcases hF_cov meanU (hρ_pos.trans hmeanU_gt) with ⟨v, hvF, hv_re⟩
          refine mem_biUnion hvF ?_
          change ρ' < (n : ℝ)⁻¹ * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re
          have hre_mean : (starRingEnd ℂ v * meanU).re =
              (n : ℝ)⁻¹ * ∑ j : Fin n, (starRingEnd ℂ v * cayleyKernel (ω j.1 : ℂ) θ).re := by
            dsimp [meanU]
            have hinv : ((n : ℂ)⁻¹ : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
            rw [hinv, ← mul_assoc, mul_comm (starRingEnd ℂ v) (((n : ℝ)⁻¹ : ℝ) : ℂ), mul_assoc,
              Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum]
          rw [← hre_mean]
          exact (mul_lt_mul_of_pos_left hmeanU_gt (by linarith)).trans hv_re
    have hae_mult : P₀ {ω | ¬ HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω)} = 0 := by
      have hae0 := ae_injective_and_hasSubhalfMultiplicity hn_ge3
        (iIndepFun_mleCanonSeq θ) (hasLaw_mleCanonSeq θ)
      have hsub0 : {ω | ¬ HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω)} ⊆
          {ω | ¬ (Function.Injective (fun j : Fin n ↦ mleCanonSeq j ω) ∧
            HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω))} :=
        fun _ hω h ↦ hω h.2
      exact measure_mono_null hsub0 (ae_iff.mp hae0)
    have hreal_union : ∀ A B : Set (ℕ → ℝ), P₀.real (A ∪ B) ≤ P₀.real A + P₀.real B := by
      intro A B
      simp only [Measure.real]
      have hne_top : P₀ A + P₀ B ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top P₀ A, measure_ne_top P₀ B⟩
      exact (ENNReal.toReal_mono hne_top (measure_union_le A B)).trans_eq
        (ENNReal.toReal_add (measure_ne_top P₀ A) (measure_ne_top P₀ B))
    have hreal_biUnion : P₀.real (⋃ v ∈ F, E_dir v) ≤ ∑ v ∈ F, P₀.real (E_dir v) := by
      simp only [Measure.real]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun v _ ↦ measure_ne_top P₀ _)
        (measure_biUnion_finset_le F E_dir)).trans_eq ?_
      exact ENNReal.toReal_sum fun v _ ↦ measure_ne_top P₀ _
    have hp_le_sum : P₀.real {ω | ε < ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖} ≤
        P₀.real E_far + P₀.real E_sq + ∑ v ∈ F, P₀.real (E_dir v) := by
      have hm1 : P₀.real {ω | ε < ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖} ≤
          P₀.real ((E_far ∪ E_sq) ∪ ⋃ v ∈ F, E_dir v) := by
        simp only [Measure.real]
        refine ENNReal.toReal_mono (measure_ne_top P₀ _) ?_
        calc P₀ {ω | ε < ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖}
          _ ≤ P₀ ({ω | HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω)} ∩
                {ω | ε < ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖}) +
              P₀ {ω | ¬ HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω)} := by
            refine (measure_mono ?_).trans (measure_union_le _ _)
            intro ω hω
            by_cases hm : HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω)
            · exact Or.inl ⟨hm, hω⟩
            · exact Or.inr hm
          _ = P₀ ({ω | HasSubhalfMultiplicity (fun j : Fin n ↦ mleCanonSeq j ω)} ∩
                {ω | ε < ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖}) := by
            rw [hae_mult, add_zero]
          _ ≤ P₀ ((E_far ∪ E_sq) ∪ ⋃ v ∈ F, E_dir v) := measure_mono hgood_sub
      exact hm1.trans ((hreal_union _ _).trans
        (add_le_add (hreal_union _ _) hreal_biUnion))
    let r_target : ℝ := (1 - η₁ / 2) * (n : ℝ) * bahadurSlopeReal ε θ
    have hc₀_ge : r_target ≤ (n : ℝ) * c₀ := by
      dsimp [r_target]
      have h1 : bahadurSlopeReal ε θ ≤ c₀ := hsmall.le.trans (min_le_left _ _)
      have h2 : (1 - η₁ / 2) * bahadurSlopeReal ε θ ≤ 1 * c₀ :=
        mul_le_mul (by linarith [hη₁_pos]) h1 hb_pos.le zero_le_one
      calc (1 - η₁ / 2) * (n : ℝ) * bahadurSlopeReal ε θ
        _ = (n : ℝ) * ((1 - η₁ / 2) * bahadurSlopeReal ε θ) := by ring
        _ ≤ (n : ℝ) * (1 * c₀) := mul_le_mul_of_nonneg_left h2 hn_pos.le
        _ = (n : ℝ) * c₀ := by rw [one_mul]
    have hc₁_ge : r_target ≤ (n : ℝ) * c₁ := by
      dsimp [r_target]
      have h1 : bahadurSlopeReal ε θ ≤ c₁ := hsmall.le.trans (min_le_right _ _)
      have h2 : (1 - η₁ / 2) * bahadurSlopeReal ε θ ≤ 1 * c₁ :=
        mul_le_mul (by linarith [hη₁_pos]) h1 hb_pos.le zero_le_one
      calc (1 - η₁ / 2) * (n : ℝ) * bahadurSlopeReal ε θ
        _ = (n : ℝ) * ((1 - η₁ / 2) * bahadurSlopeReal ε θ) := by ring
        _ ≤ (n : ℝ) * (1 * c₁) := mul_le_mul_of_nonneg_left h2 hn_pos.le
        _ = (n : ℝ) * c₁ := by rw [one_mul]
    have hE_far_le : P₀.real E_far ≤ C₀ * Real.exp (-r_target) := by
      have hb0 : β₀ ^ n = Real.exp (-(n : ℝ) * c₀) := by
        dsimp [c₀]
        conv_lhs => rw [← Real.exp_log hβ₀.1, ← Real.exp_nat_mul]
        congr 1; ring
      refine (hδ₀_bound n).trans ?_
      rw [hb0]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg hc₀_ge)) hC₀_pos.le
    have hE_sq_le : P₀.real E_sq ≤ 4 * Real.exp (-r_target) := by
      have hsq_b := measureReal_norm_sum_cayleyKernel_sq_gt_le θ
        (by omega : 1 ≤ n) (iIndepFun_mleCanonSeq θ) (hasLaw_mleCanonSeq θ) hη₀_pos
      refine hsq_b.trans ?_
      have heq_c1 : -(n : ℝ) * η₀ ^ 2 / 8 = -((n : ℝ) * c₁) := by dsimp [c₁]; ring
      rw [heq_c1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hc₁_ge)) (by norm_num)
    have hE_dir_le : ∑ v ∈ F, P₀.real (E_dir v) ≤ (F.card : ℝ) * Real.exp (-r_target) := by
      have hr_dir : r_target ≤ (n : ℝ) * (ρ' ^ 2 - 8 * ρ' ^ 3) := by
        dsimp [r_target]
        calc (1 - η₁ / 2) * (n : ℝ) * bahadurSlopeReal ε θ
          _ = (n : ℝ) * ((1 - η₁ / 2) * bahadurSlopeReal ε θ) := by ring
          _ ≤ (n : ℝ) * (ρ' ^ 2 - 8 * ρ' ^ 3) := mul_le_mul_of_nonneg_left hrate_dir hn_pos.le
      calc ∑ v ∈ F, P₀.real (E_dir v)
        _ ≤ ∑ _ ∈ F, Real.exp (-r_target) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          refine (directional_tail_bound θ (hF_unit v hv) hρ'_pos h2ρ'_le1 n (by omega)).trans ?_
          rw [neg_mul]
          exact Real.exp_le_exp.mpr (neg_le_neg hr_dir)
        _ = (F.card : ℝ) * Real.exp (-r_target) := by simp
    have htot_le : P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤
        C_tot * Real.exp (-r_target) := by
      rw [hprob_eq_P0]
      calc P₀.real {ω | ε < ‖(cauchyMLE mleCanonSeq n ω : ℂ) - (θ : ℂ)‖}
        _ ≤ C₀ * Real.exp (-r_target) + 4 * Real.exp (-r_target) +
            (F.card : ℝ) * Real.exp (-r_target) :=
          hp_le_sum.trans (add_le_add (add_le_add hE_far_le hE_sq_le) hE_dir_le)
        _ = C_tot * Real.exp (-r_target) := by dsimp [C_tot]; ring
    have hlog_le : Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) ≤
        Real.log C_tot - r_target := by
      calc Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖})
        _ ≤ Real.log (C_tot * Real.exp (-r_target)) :=
          Real.log_le_log hprob_pos htot_le
        _ = Real.log C_tot - r_target := by
          rw [Real.log_mul hC_tot_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hdiv_le : Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ) ≤
        Real.log C_tot / ((n : ℝ) * bahadurSlopeReal ε θ) - (1 - η₁ / 2) := by
      calc Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
            ((n : ℝ) * bahadurSlopeReal ε θ)
        _ ≤ (Real.log C_tot - r_target) / ((n : ℝ) * bahadurSlopeReal ε θ) :=
          div_le_div_of_nonneg_right hlog_le hnb_pos.le
        _ = Real.log C_tot / ((n : ℝ) * bahadurSlopeReal ε θ) - (1 - η₁ / 2) := by
          dsimp [r_target]
          rw [sub_div]
          congr 1
          field_simp [hn_pos.ne', hb_pos.ne']
    calc Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ)
      _ ≤ Real.log C_tot / ((n : ℝ) * bahadurSlopeReal ε θ) - (1 - η₁ / 2) := hdiv_le
      _ < η₁ / 2 - (1 - η₁ / 2) := sub_lt_sub_right hn_cap _
      _ = -1 + η₁ := by ring
      _ < -1 + η := add_lt_add_right hη₁_lt_η (-1)

/-- As `ε → 0⁺`, both `liminf_{n → ∞}` and `limsup_{n → ∞}` of
`log P(‖θ̂_n - θ‖ > ε) / (n b(ε, θ))` converge to `-1` in `ℝ`. -/
theorem tendsto_liminf_and_limsup_cauchyMLE_bahadur {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
            ((n : ℝ) * bahadurSlopeReal ε θ)) atTop)
        (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
            ((n : ℝ) * bahadurSlopeReal ε θ)) atTop)
        (𝓝[>] 0) (𝓝 (-1)) := by
  let a : ℝ → ℕ → ℝ := fun ε n ↦
    Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
      ((n : ℝ) * bahadurSlopeReal ε θ)
  have hboth : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |liminf (a ε) atTop - (-1)| < δ ∧ |limsup (a ε) atTop - (-1)| < δ := by
    intro δ hδ
    filter_upwards [eventually_cauchyMLE_bahadur_ratio_mem_Ioo θ hind hlaw (half_pos hδ)]
      with ε hev
    have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (a ε) :=
      ⟨-1 + δ / 2, eventually_map.mpr (hev.mono fun _ h ↦ h.2.le)⟩
    have hbdd_dn : IsBoundedUnder (· ≥ ·) atTop (a ε) :=
      ⟨-1 - δ / 2, eventually_map.mpr (hev.mono fun _ h ↦ h.1.le)⟩
    have hcob_ge : IsCoboundedUnder (· ≥ ·) atTop (a ε) := hbdd_up.isCoboundedUnder_flip
    have hcob_le : IsCoboundedUnder (· ≤ ·) atTop (a ε) :=
      isCoboundedUnder_le_of_eventually_le atTop (hev.mono fun _ h ↦ h.1.le)
    have hli_ge : -1 - δ / 2 ≤ liminf (a ε) atTop :=
      le_liminf_of_le hcob_ge (hev.mono fun _ h ↦ h.1.le)
    have hls_le : limsup (a ε) atTop ≤ -1 + δ / 2 :=
      limsup_le_of_le hcob_le (hev.mono fun _ h ↦ h.2.le)
    have hli_le_ls : liminf (a ε) atTop ≤ limsup (a ε) atTop :=
      liminf_le_limsup hbdd_up hbdd_dn
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ (hboth δ hδ).mono fun _ h ↦ h.1,
    Metric.tendsto_nhds.mpr fun δ hδ ↦ (hboth δ hδ).mono fun _ h ↦ h.2⟩

/-- **Theorem 3.2 (`\label{Bahadur-MLE}`, printed `Real.log` formulation)**: the maximum
likelihood estimator `cauchyMLE` achieves exact Bahadur efficiency (`limsup ... = -1`). -/
theorem bahadur_efficiency_cauchyMLE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ)) atTop) (𝓝[>] 0) = -1 :=
  (tendsto_liminf_and_limsup_cauchyMLE_bahadur θ hind hlaw).2.limsup_eq

/-- As `ε → 0⁺`, both `liminf_{n → ∞}` and `limsup_{n → ∞}` of the `EReal` Bahadur ratio
`((n b(ε, θ))⁻¹ : EReal) * ENNReal.log (P {ω | ε < ‖θ̂_n - θ‖})` converge to `(-1 : EReal)`. -/
theorem tendsto_liminf_and_limsup_cauchyMLE_bahadur_ereal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          ((((n : ℝ) * bahadurSlopeReal ε θ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          ((((n : ℝ) * bahadurSlopeReal ε θ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) := by
  let a : ℝ → ℕ → ℝ := fun ε n ↦
    Real.log (P.real {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
      ((n : ℝ) * bahadurSlopeReal ε θ)
  let A : ℝ → ℕ → EReal := fun ε n ↦
    ((((n : ℝ) * bahadurSlopeReal ε θ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖})
  have heq_ev : ∀ {ε : ℝ}, 0 < ε → (fun n ↦ A ε n) =ᶠ[atTop] fun n ↦ ((a ε n : ℝ) : EReal) := by
    intro ε hε
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hp := cauchyMLE_tail_prob_pos θ hn hε hind hlaw
    dsimp [A, a]
    rw [ENNReal.log_pos_real' hp, ← EReal.coe_mul, inv_mul_eq_div]
    rfl
  have hboth : ∀ {s : Set EReal}, s ∈ 𝓝 (-1 : EReal) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), liminf (A ε) atTop ∈ s ∧ limsup (A ε) atTop ∈ s := by
    intro s hs
    have h1 : ((-1 : ℝ) : EReal) = (-1 : EReal) := by norm_num
    have hs_real : ((↑) : ℝ → EReal) ⁻¹' s ∈ 𝓝 (-1 : ℝ) := by
      refine EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.preimage_mem_nhds ?_
      simpa [h1] using hs
    rcases Metric.mem_nhds_iff.mp hs_real with ⟨δ, hδ, hball⟩
    filter_upwards [self_mem_nhdsWithin,
        eventually_cauchyMLE_bahadur_ratio_mem_Ioo θ hind hlaw (half_pos hδ)]
      with ε (hε : 0 < ε) hev
    have hevA : ∀ᶠ n : ℕ in atTop,
        ((-1 - δ / 2 : ℝ) : EReal) ≤ A ε n ∧ A ε n ≤ ((-1 + δ / 2 : ℝ) : EReal) := by
      filter_upwards [heq_ev hε, hev] with n hn_eq hn_ioo
      rw [hn_eq, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨hn_ioo.1.le, hn_ioo.2.le⟩
    have hli_ge : ((-1 - δ / 2 : ℝ) : EReal) ≤ liminf (A ε) atTop :=
      le_liminf_of_le (by isBoundedDefault) (hevA.mono fun _ h ↦ h.1)
    have hls_le : limsup (A ε) atTop ≤ ((-1 + δ / 2 : ℝ) : EReal) :=
      limsup_le_of_le (by isBoundedDefault) (hevA.mono fun _ h ↦ h.2)
    have hli_le_ls : liminf (A ε) atTop ≤ limsup (A ε) atTop :=
      liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
    have hli_lt_top : liminf (A ε) atTop < ⊤ :=
      lt_of_le_of_lt (hli_le_ls.trans hls_le) (EReal.coe_lt_top _)
    have hli_gt_bot : ⊥ < liminf (A ε) atTop :=
      lt_of_lt_of_le (EReal.bot_lt_coe _) hli_ge
    have hls_lt_top : limsup (A ε) atTop < ⊤ :=
      lt_of_le_of_lt hls_le (EReal.coe_lt_top _)
    have hls_gt_bot : ⊥ < limsup (A ε) atTop :=
      lt_of_lt_of_le (EReal.bot_lt_coe _) (hli_ge.trans hli_le_ls)
    lift liminf (A ε) atTop to ℝ using ⟨hli_lt_top.ne, hli_gt_bot.ne'⟩ with x_li hx_li
    lift limsup (A ε) atTop to ℝ using ⟨hls_lt_top.ne, hls_gt_bot.ne'⟩ with x_ls hx_ls
    rw [EReal.coe_le_coe_iff] at hli_ge hls_le hli_le_ls
    have hx_li_ball : x_li ∈ Metric.ball (-1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hx_ls_ball : x_ls ∈ Metric.ball (-1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact ⟨hball hx_li_ball, hball hx_ls_ball⟩
  exact ⟨tendsto_nhds.mpr fun s ho hs ↦ (hboth (ho.mem_nhds hs)).mono fun _ h ↦ h.1,
    tendsto_nhds.mpr fun s ho hs ↦ (hboth (ho.mem_nhds hs)).mono fun _ h ↦ h.2⟩

/-- **Theorem 3.2 (`\label{Bahadur-MLE}`, `EReal` formulation)**: exact Bahadur limit
`limsup_{ε → 0⁺} limsup_{n → ∞} ((n b(ε, θ))⁻¹ : EReal) * ENNReal.log P(‖θ̂_n - θ‖ > ε) = -1`. -/
theorem limsup_limsup_cauchyMLE_bahadur_ereal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        ((((n : ℝ) * bahadurSlopeReal ε θ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖})) atTop)
      (𝓝[>] 0) = (-1 : EReal) :=
  (tendsto_liminf_and_limsup_cauchyMLE_bahadur_ereal θ hind hlaw).2.limsup_eq

end Papers.arxiv_2104_06112
