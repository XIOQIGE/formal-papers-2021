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
public import Papers.arxiv_2104_06112.QuasiArithmeticLDP
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2104_06112.BahadurMLE
import Papers.arxiv_2104_06112.CauchyKL
import Papers.arxiv_2104_06112.MLEConsistency
import Papers.arxiv_2104_06112.MedianAdjusted
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Measurability, Tail Positivity, and MLE Proximity of the One-Step Cauchy Estimator

This module establishes the Borel measurability, strict tail positivity, parameter transfer of
exponential moments, and sub-exponential proximity to the maximum likelihood estimator for the
one-step Cauchy estimator `oneStepEstimator` (`Z_n`) in `arXiv:2104.06112v2` under standard Lean
axioms:

* **Borel measurability and strict tail positivity**: Building on `MedianAdjusted`, proves
  measurability of `sampleGenMean f`, `quasiArithTuple U f`, `oneStepTuple U f`, and
  `oneStepEstimator U f X n`, together with `oneStepEstimator_tail_prob_pos`, guaranteeing
  `0 < P.real {ω | ε < ‖Z_n ω - θ‖}` for all `n ≥ 1` and `ε ≥ 0` so real logarithms remain finite.
* **Parameter-transfer of `HasExpMoment` and sub-exponential closeness `Z_n - θ̂_n` (Eq. (6.6))**:
  Proves `HasExpMoment.mono_theta` (exponential moment integrability under any `cauchyUHP θ`
  transfers to every `cauchyUHP θ'` via uniform density ratio domination), the termwise Cayley
  residual algebra for `Z_n - θ̂_n`, and `oneStepEstimator_sub_cauchyMLE_subexponential` /
  `oneStepEstimator_sub_cauchyMLE_isBigO` (`P(|Z_n - θ̂_n| > ε) = O(exp(-n ε^(3/2)))`).

## Main declarations

* `Papers.«arxiv-2104.06112».oneStepTuple`
* `Papers.«arxiv-2104.06112».measurable_oneStepEstimator`
* `Papers.«arxiv-2104.06112».oneStep_measureReal_eq_pi`
* `Papers.«arxiv-2104.06112».oneStepEstimator_tail_prob_pos`
* `Papers.«arxiv-2104.06112».HasExpMoment.mono_theta`
* `Papers.«arxiv-2104.06112».oneStepEstimator_sub_cauchyMLE_subexponential`
* `Papers.«arxiv-2104.06112».oneStepEstimator_sub_cauchyMLE_isBigO`

## Source correspondence

* Section 4 (`2-LDP-GM-revision.tex`, lines 340–342) and Section 6.2 (`2-LDP-GM-revision.tex`,
  lines 750–845): `oneStepTuple`, Eq. (6.6) (`\label{WTS-main}`), and Eq. (6.8)
  (`\label{tail-MLE}`).
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### 1. Borel measurability and strict tail positivity of `oneStepEstimator` -/

/-- Deterministic one-step estimator tuple map `x ↦ oneStepFrom x (quasiArithTuple U f x)`. -/
noncomputable def oneStepTuple {n : ℕ} (U : Set ℂ) (f : ℂ → ℂ) (x : Fin n → ℝ) : ℂ :=
  oneStepFrom x (quasiArithTuple U f x)

theorem oneStepTuple_def {n : ℕ} (U : Set ℂ) (f : ℂ → ℂ) :
    oneStepTuple U f = fun x : Fin n → ℝ ↦ oneStepFrom x (quasiArithTuple U f x) := by rfl

@[simp]
theorem oneStepTuple_apply {n : ℕ} (U : Set ℂ) (f : ℂ → ℂ) (x : Fin n → ℝ) :
    oneStepTuple U f x = oneStepFrom x (quasiArithTuple U f x) := by rfl

/-- Borel measurability of `sampleGenMean f : (Fin n → ℝ) → ℂ`. -/
theorem measurable_sampleGenMean {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ sampleGenMean f x) := by
  have hfun : (fun x : Fin n → ℝ ↦ sampleGenMean f x) =
      fun x ↦ (n : ℂ)⁻¹ * ∑ j : Fin n, f (x j : ℂ) := by
    ext x
    exact sampleGenMean_apply f x
  rw [hfun]
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    hf.measurable_ofReal.comp (measurable_pi_apply j)).const_mul _

/-- Borel measurability of `quasiArithTuple U f : (Fin n → ℝ) → ℂ`. -/
theorem measurable_quasiArithTuple {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ quasiArithTuple U f x) := by
  have hfun : (fun x : Fin n → ℝ ↦ quasiArithTuple U f x) =
      genInv U f ∘ fun x : Fin n → ℝ ↦ sampleGenMean f x := by
    ext x
    exact quasiArithTuple_apply U f x
  rw [hfun]
  exact hf.measurable_genInv.comp (measurable_sampleGenMean hf n)

/-- Borel measurability of `oneStepTuple U f : (Fin n → ℝ) → ℂ`. -/
theorem measurable_oneStepTuple {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ oneStepTuple U f x) := by
  have hfun : (fun x : Fin n → ℝ ↦ oneStepTuple U f x) =
      (fun p : (Fin n → ℝ) × ℂ ↦ oneStepFrom p.1 p.2) ∘
        fun x : Fin n → ℝ ↦ (x, quasiArithTuple U f x) := by
    ext x
    exact oneStepTuple_apply U f x
  rw [hfun]
  exact (measurable_oneStepFrom_uncurry n).comp
    (measurable_id.prodMk (measurable_quasiArithTuple hf n))

/-- Borel measurability of `oneStepEstimator U f X n` whenever the first `n` coordinates
`X j` (`j < n`) are measurable. -/
theorem measurable_oneStepEstimator_of_lt {Ω : Type*} [MeasurableSpace Ω] {α : ℂ} {U : Set ℂ}
    {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f) {X : ℕ → Ω → ℝ} (n : ℕ)
    (hX : ∀ j, j < n → Measurable (X j)) :
    Measurable (oneStepEstimator U f X n) := by
  have htuple : Measurable (fun ω (j : Fin n) ↦ X j ω) :=
    measurable_pi_iff.mpr fun j ↦ hX j j.isLt
  have hfun : oneStepEstimator U f X n =
      fun ω ↦ oneStepTuple U f (fun j : Fin n ↦ X j ω) := by
    ext ω
    rw [oneStepEstimator_apply, oneStepTuple_apply, quasiArithEstimator_apply,
      quasiArithTuple_apply, sampleGenMean_apply]
  rw [hfun]
  exact (measurable_oneStepTuple hf n).comp htuple

/-- Borel measurability of `oneStepEstimator U f X n` whenever every `X j` is measurable. -/
theorem measurable_oneStepEstimator {Ω : Type*} [MeasurableSpace Ω] {α : ℂ} {U : Set ℂ}
    {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f) {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (oneStepEstimator U f X n) :=
  measurable_oneStepEstimator_of_lt hf n fun j _ ↦ hX j

/-- Product-measure pushforward identity for `oneStepEstimator` on measurable sets. -/
theorem oneStep_measureReal_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {X : ℕ → Ω → ℝ} (θ : ℍ) (n : ℕ) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {S : Set ℂ} (hS : MeasurableSet S) :
    P.real {ω | oneStepEstimator U f X n ω ∈ S} =
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real {x | oneStepTuple U f x ∈ S} := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hpi : HasLaw (fun ω (j : Fin n) ↦ X j ω) (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi fun j ↦ hlaw j
  have hmeas : MeasurableSet {x : Fin n → ℝ | oneStepTuple U f x ∈ S} :=
    measurable_oneStepTuple hf n hS
  have hpre : {ω | oneStepEstimator U f X n ω ∈ S} =
      (fun ω (j : Fin n) ↦ X j ω) ⁻¹' {x | oneStepTuple U f x ∈ S} := by
    ext ω
    simp [oneStepEstimator_apply, oneStepTuple_apply]
  simp only [Measure.real, hpre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hmeas,
    hpi.map_eq]

private theorem norm_oneStepFrom_sub_self_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (y : ℂ) :
    ‖oneStepFrom x y - y‖ ≤ 2 * |y.im| := by
  rw [oneStepFrom_apply, add_sub_cancel_left]
  by_cases him : y.im = 0
  · simp [him]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hraw_norm : ∀ j : Fin n, ‖rawCayley (x j) y‖ = 1 := fun j ↦ by
      rw [rawCayley_apply, norm_div]
      have hconj : (x j : ℂ) - starRingEnd ℂ y = starRingEnd ℂ ((x j : ℂ) - y) := by simp
      rw [hconj, Complex.norm_conj]
      have hne : ‖(x j : ℂ) - y‖ ≠ 0 := by
        rw [norm_ne_zero_iff, sub_ne_zero]
        intro hEq
        have h0 : ((x j : ℂ)).im = y.im := congrArg Complex.im hEq
        simp only [Complex.ofReal_im] at h0
        exact him h0.symm
      exact div_self hne
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_natCast]
    calc (2 * |y.im| / (n : ℝ)) * ‖∑ j : Fin n, rawCayley (x j) y‖
      _ ≤ (2 * |y.im| / (n : ℝ)) * ∑ j : Fin n, ‖rawCayley (x j) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = 2 * |y.im| := by
        simp only [hraw_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        field_simp [hn_pos.ne']

private theorem cauchyUHP_Ioo_pos (θ : ℍ) {a b : ℝ} (hab : a < b) :
    0 < cauchyUHP θ (Set.Ioo a b) := by
  have him : 0 < θ.im := θ.im_pos
  have hwd : cauchyUHP θ = volume.withDensity (cauchyUHPPDF θ) := cauchyUHP_eq_withDensity θ
  let M : ℝ := max (|a - θ.re|) (|b - θ.re|)
  let c₀ : ℝ := θ.im / (Real.pi * (M ^ 2 + θ.im ^ 2))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  rw [hwd, withDensity_apply _ measurableSet_Ioo]
  calc (0 : ℝ≥0∞)
    _ < ENNReal.ofReal c₀ * volume (Set.Ioo a b) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' hvol_pos.ne'
    _ = ∫⁻ _ in Set.Ioo a b, ENNReal.ofReal c₀ ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Set.Ioo a b, cauchyUHPPDF θ x ∂volume := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [cauchyUHPPDF_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [cauchyUHPPDFReal_apply]
      have hmul_eq : Real.pi⁻¹ * θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹ =
          θ.im / (Real.pi * ((x - θ.re) ^ 2 + θ.im ^ 2)) := by
        field_simp
      rw [hmul_eq]
      have hx_le : |x - θ.re| ≤ M := by
        rw [abs_le]
        have ha_le : -M ≤ a - θ.re := neg_le.mp ((neg_le_abs _).trans (le_max_left _ _))
        have hb_le : b - θ.re ≤ M := (le_abs_self _).trans (le_max_right _ _)
        constructor <;> linarith [hx.1, hx.2]
      have hsq_le : (x - θ.re) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (x - θ.re)]
        exact sq_le_sq' (by linarith [abs_nonneg (x - θ.re)]) hx_le
      refine div_le_div_of_nonneg_left him.le (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)

/-- Uniform exponential lower bound on the tail probability
`P.real {ω | ε < ‖oneStepEstimator U f X n ω - θ‖}` for all `n ≥ 1` (`p₀ ^ n` for an open
interval around a real point avoiding `α` at distance `> ε + 1` from `θ`), guaranteeing both
strict positivity (`oneStepEstimator_tail_prob_pos`) and coboundedness of the Bahadur ratio. -/
private theorem exists_oneStepEstimator_tail_ge_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    (θ : ℍ) {ε : ℝ} (hε : 0 ≤ ε) {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {n : ℕ}, 1 ≤ n →
      p₀ ^ n ≤ P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} := by
  let x₀ : ℝ := if ((θ.re + ε + 2 : ℝ) : ℂ) = α then θ.re + ε + 3 else θ.re + ε + 2
  have hx₀_ne : (x₀ : ℂ) ≠ α := by
    dsimp [x₀]
    split_ifs with h
    · intro hEq
      have hre : θ.re + ε + 3 = θ.re + ε + 2 := by
        have h1 := congrArg Complex.re h
        have h2 := congrArg Complex.re hEq
        simp only [Complex.ofReal_re] at h1 h2
        linarith
      linarith
    · exact h
  have hx₀_dist : ε + 2 ≤ ‖(x₀ : ℂ) - (θ : ℂ)‖ := by
    have hre : ε + 2 ≤ |x₀ - θ.re| := by
      dsimp [x₀]
      split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    calc ε + 2
      _ ≤ |x₀ - θ.re| := hre
      _ = |((x₀ : ℂ) - (θ : ℂ)).re| := by simp
      _ ≤ ‖(x₀ : ℂ) - (θ : ℂ)‖ := Complex.abs_re_le_norm _
  have hx₀_slit : (x₀ : ℂ) ∈ closedUHPSlit α := mem_closedUHPSlit_iff.mpr ⟨by simp, hx₀_ne⟩
  have hx₀_U : (x₀ : ℂ) ∈ U := hf.subset_domain hx₀_slit
  have hfx₀_img : f (x₀ : ℂ) ∈ f '' U := ⟨(x₀ : ℂ), hx₀_U, rfl⟩
  have hinv_cont : ContinuousAt (genInv U f) (f (x₀ : ℂ)) :=
    hf.continuousOn_genInv.continuousAt (hf.isOpen_image.mem_nhds hfx₀_img)
  have hinv_val : genInv U f (f (x₀ : ℂ)) = (x₀ : ℂ) := genInv_apply_image hf.injOn hx₀_U
  rcases Metric.continuousAt_iff.mp hinv_cont (1 / 4 : ℝ) (by norm_num) with
    ⟨η_f, hη_f_pos, hinv_ball⟩
  have hf_cont_R : ContinuousAt (fun t : ℝ ↦ f (t : ℂ)) x₀ := by
    have hcontU : ContinuousAt f (x₀ : ℂ) :=
      hf.continuousOn.continuousAt (hf.isOpen_domain.mem_nhds hx₀_U)
    exact hcontU.comp Complex.continuous_ofReal.continuousAt
  rcases Metric.continuousAt_iff.mp hf_cont_R η_f hη_f_pos with ⟨δ₁, hδ₁_pos, hf_ball⟩
  have hS_open : IsOpen {t : ℝ | (t : ℂ) ≠ α} := isOpen_ne.preimage Complex.continuous_ofReal
  rcases Metric.isOpen_iff.mp hS_open x₀ hx₀_ne with ⟨δ₂, hδ₂_pos, hx_ne_ball⟩
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let I : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
  let p₀ : ℝ := (cauchyUHP θ).real I
  have hp₀_pos : 0 < p₀ := by
    have hpos := cauchyUHP_Ioo_pos θ (show x₀ - δ < x₀ + δ by linarith)
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  refine ⟨p₀, hp₀_pos, fun {n} hn ↦ ?_⟩
  have hopen_ε : IsOpen {z : ℂ | ε < ‖z - (θ : ℂ)‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  change p₀ ^ n ≤ P.real {ω | oneStepEstimator U f X n ω ∈ {z : ℂ | ε < ‖z - (θ : ℂ)‖}}
  rw [oneStep_measureReal_eq_pi hf θ n hind hlaw hopen_ε.measurableSet]
  let Box : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ I
  have hsub : Box ⊆ {x : Fin n → ℝ | oneStepTuple U f x ∈ {z : ℂ | ε < ‖z - (θ : ℂ)‖}} := by
    intro x hxBox
    have hx_mem : ∀ j : Fin n, x j ∈ I := fun j ↦ hxBox j (mem_univ j)
    have hx_dist : ∀ j : Fin n, dist (x j) x₀ < δ := fun j ↦ by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(hx_mem j).1, (hx_mem j).2]
    have hmean_ball : dist (sampleGenMean f x) (f (x₀ : ℂ)) < η_f := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiff : sampleGenMean f x - f (x₀ : ℂ) =
          (n : ℂ)⁻¹ * ∑ j : Fin n, (f (x j : ℂ) - f (x₀ : ℂ)) := by
        rw [sampleGenMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]
      rw [dist_eq_norm, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (f (x j : ℂ) - f (x₀ : ℂ))‖
        _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖f (x j : ℂ) - f (x₀ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ < (n : ℝ)⁻¹ * ∑ _ : Fin n, η_f := by
          refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hn_pos)
          have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          refine Finset.sum_lt_sum_of_nonempty hne_fin fun j _ ↦ ?_
          simpa [dist_eq_norm] using hf_ball ((hx_dist j).trans_le (min_le_left _ _))
        _ = η_f := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
    have hy_ball : ‖quasiArithTuple U f x - (x₀ : ℂ)‖ < 1 / 4 := by
      rw [quasiArithTuple_apply, ← hinv_val, ← dist_eq_norm]
      exact hinv_ball hmean_ball
    have hy_im : |(quasiArithTuple U f x).im| < 1 / 4 := by
      have him_eq : (quasiArithTuple U f x - (x₀ : ℂ)).im = (quasiArithTuple U f x).im := by simp
      rw [← him_eq]
      exact (Complex.abs_im_le_norm _).trans_lt hy_ball
    have hstep_le :
        ‖oneStepTuple U f x - quasiArithTuple U f x‖ ≤ 2 * |(quasiArithTuple U f x).im| := by
      rw [oneStepTuple_apply]
      exact norm_oneStepFrom_sub_self_le hn x (quasiArithTuple U f x)
    have hZ_x₀ : ‖oneStepTuple U f x - (x₀ : ℂ)‖ < 3 / 4 := by
      have htri := norm_add_le (oneStepTuple U f x - quasiArithTuple U f x)
        (quasiArithTuple U f x - (x₀ : ℂ))
      rw [sub_add_sub_cancel] at htri
      linarith
    have htriθ : ‖(x₀ : ℂ) - (θ : ℂ)‖ ≤
        ‖oneStepTuple U f x - (x₀ : ℂ)‖ + ‖oneStepTuple U f x - (θ : ℂ)‖ := by
      have h := norm_sub_le (oneStepTuple U f x - (θ : ℂ)) (oneStepTuple U f x - (x₀ : ℂ))
      rw [sub_sub_sub_cancel_left] at h
      linarith
    change ε < ‖oneStepTuple U f x - (θ : ℂ)‖
    linarith
  have hpi_box : (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real Box = p₀ ^ n := by
    simp only [Measure.real, Box, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, p₀]
  rw [← hpi_box]
  exact measureReal_mono hsub

/-- **Strict tail positivity**: for every quasi-arithmetic generator `f`, `θ ∈ ℍ`, sample size
`n ≥ 1`, and radius `ε ≥ 0`, `0 < P.real {ω | ε < ‖oneStepEstimator U f X n ω - θ‖}`. -/
theorem oneStepEstimator_tail_prob_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    0 < P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} := by
  obtain ⟨p₀, hp₀_pos, hpow⟩ := exists_oneStepEstimator_tail_ge_pow hf θ hε hind hlaw
  exact lt_of_lt_of_le (pow_pos hp₀_pos n) (hpow hn)

/-! ### 2. Cauchy parameter-transfer of `HasExpMoment` and exponential closeness `Z_n - θ̂_n` -/

/-- Uniform Cauchy density ratio domination: for any `θ, θ' : ℍ`, the density
`cauchyUHPPDFReal θ' x` is bounded everywhere on `ℝ` by a positive constant multiple of
`cauchyUHPPDFReal θ x`. -/
theorem exists_cauchyUHPPDFReal_le_mul (θ θ' : ℍ) :
    ∃ M > 0, ∀ x : ℝ, cauchyUHPPDFReal θ' x ≤ M * cauchyUHPPDFReal θ x := by
  have him : 0 < θ.im := θ.im_pos
  have him' : 0 < θ'.im := θ'.im_pos
  let K : ℝ := max 2 ((2 * (θ'.re - θ.re) ^ 2 + θ.im ^ 2) / θ'.im ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le two_pos (le_max_left _ _)
  let M : ℝ := (θ'.im / θ.im) * K
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM_pos, fun x ↦ ?_⟩
  have hden : (x - θ.re) ^ 2 + θ.im ^ 2 ≤ K * ((x - θ'.re) ^ 2 + θ'.im ^ 2) := by
    have hsplit : (x - θ.re) ^ 2 ≤ 2 * (x - θ'.re) ^ 2 + 2 * (θ'.re - θ.re) ^ 2 := by
      have hid : x - θ.re = (x - θ'.re) + (θ'.re - θ.re) := by ring
      rw [hid]
      nlinarith [sq_nonneg ((x - θ'.re) - (θ'.re - θ.re))]
    have h2K : (2 : ℝ) ≤ K := le_max_left _ _
    have hcK : 2 * (θ'.re - θ.re) ^ 2 + θ.im ^ 2 ≤ K * θ'.im ^ 2 := by
      rw [← div_le_iff₀ (sq_pos_of_pos him')]
      exact le_max_right _ _
    calc (x - θ.re) ^ 2 + θ.im ^ 2
      _ ≤ 2 * (x - θ'.re) ^ 2 + (2 * (θ'.re - θ.re) ^ 2 + θ.im ^ 2) := by linarith
      _ ≤ K * (x - θ'.re) ^ 2 + K * θ'.im ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right h2K (sq_nonneg _)) hcK
      _ = K * ((x - θ'.re) ^ 2 + θ'.im ^ 2) := by ring
  have hinv : ((x - θ'.re) ^ 2 + θ'.im ^ 2)⁻¹ ≤ K * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹ := by
    have hq1 : 0 < (x - θ'.re) ^ 2 + θ'.im ^ 2 := by positivity
    have hq2 : 0 < (x - θ.re) ^ 2 + θ.im ^ 2 := by positivity
    rw [inv_eq_one_div, le_mul_inv_iff₀ hq2, div_mul_eq_mul_div, div_le_iff₀ hq1]
    nlinarith
  rw [cauchyUHPPDFReal_apply, cauchyUHPPDFReal_apply]
  have hmul_eq : M * (Real.pi⁻¹ * θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹) =
      Real.pi⁻¹ * θ'.im * (K * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹) := by
    dsimp [M]
    field_simp [him.ne']
  rw [hmul_eq]
  exact mul_le_mul_of_nonneg_left hinv (by positivity)

/-- Parameter invariance of `HasExpMoment`: if `HasExpMoment θ f` holds at a single parameter
`θ ∈ ℍ` for a quasi-arithmetic generator `f`, then `HasExpMoment θ' f` holds for **every**
`θ' ∈ ℍ`. -/
theorem HasExpMoment.mono_theta {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} (hexp : HasExpMoment θ f) (θ' : ℍ) :
    HasExpMoment θ' f := by
  rcases hasExpMoment_iff.mp hexp with ⟨lam, hlam, hint_lam⟩
  rcases exists_cauchyUHPPDFReal_le_mul θ θ' with ⟨M, hM_pos, hpdf_le⟩
  rw [hasExpMoment_iff]
  refine ⟨lam, hlam, ?_⟩
  rw [cauchyUHP_def,
    TauCeti.Probability.integrable_cauchyMeasure_iff θ'.re (cauchyScale_ne_zero θ')]
  rw [cauchyUHP_def, TauCeti.Probability.integrable_cauchyMeasure_iff θ.re (cauchyScale_ne_zero θ)]
    at hint_lam
  have hf_meas : Measurable (fun x : ℝ ↦ Real.exp (lam * ‖f (x : ℂ)‖)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hf.measurable_ofReal.norm)
  have hpdf_meas : Measurable (ProbabilityTheory.cauchyPDFReal θ'.re (cauchyScale θ')) :=
    ProbabilityTheory.measurable_cauchyPDFReal _ _
  refine (hint_lam.const_mul M).mono' (hpdf_meas.smul hf_meas).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hpdf_pos' : 0 ≤ ProbabilityTheory.cauchyPDFReal θ'.re (cauchyScale θ') x :=
    (ProbabilityTheory.cauchyPDF_pos θ'.re (cauchyScale_ne_zero θ') x).le
  change ‖ProbabilityTheory.cauchyPDFReal θ'.re (cauchyScale θ') x *
      Real.exp (lam * ‖f (x : ℂ)‖)‖ ≤
    M * (ProbabilityTheory.cauchyPDFReal θ.re (cauchyScale θ) x * Real.exp (lam * ‖f (x : ℂ)‖))
  rw [Real.norm_of_nonneg (mul_nonneg hpdf_pos' (Real.exp_pos _).le)]
  have hpdf_x := hpdf_le x
  rw [cauchyUHPPDFReal_def, cauchyUHPPDFReal_def] at hpdf_x
  calc ProbabilityTheory.cauchyPDFReal θ'.re (cauchyScale θ') x * Real.exp (lam * ‖f (x : ℂ)‖)
    _ ≤ (M * ProbabilityTheory.cauchyPDFReal θ.re (cauchyScale θ) x) *
        Real.exp (lam * ‖f (x : ℂ)‖) :=
      mul_le_mul_of_nonneg_right hpdf_x (Real.exp_pos _).le
    _ = M * (ProbabilityTheory.cauchyPDFReal θ.re (cauchyScale θ) x *
        Real.exp (lam * ‖f (x : ℂ)‖)) := mul_assoc _ _ _

private theorem oneStep_sub_mle_term_identity (x : ℝ) {y t : ℂ}
    (hy : (x : ℂ) - starRingEnd ℂ y ≠ 0) (ht : (x : ℂ) - starRingEnd ℂ t ≠ 0) :
    (y - t) + (2 * (y.im : ℂ) * Complex.I) * (rawCayley x y - rawCayley x t) =
      (y - t) * rawCayley x y + starRingEnd ℂ (y - t) * rawCayley x t -
        starRingEnd ℂ (y - t) * rawCayley x t * rawCayley x y := by
  have hy_conj : 2 * (y.im : ℂ) * Complex.I = y - starRingEnd ℂ y := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [hy_conj, rawCayley_apply, rawCayley_apply, map_sub]
  field_simp [hy, ht]
  ring

private theorem oneStep_sub_mle_decomp {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (y t : ℍ)
    (hsum_t : ∑ j : Fin n, cayleyKernel (x j : ℂ) t = 0) :
    oneStepFrom x (y : ℂ) - (t : ℂ) =
      ((y : ℂ) - (t : ℂ)) * ((n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) y) -
        starRingEnd ℂ ((y : ℂ) - (t : ℂ)) *
          ((n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin n,
      ((y : ℂ) - (t : ℂ)) +
          (2 * ((y : ℂ).im : ℂ) * Complex.I) *
            (cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) t) =
        ((y : ℂ) - (t : ℂ)) * cayleyKernel (x j : ℂ) y +
          starRingEnd ℂ ((y : ℂ) - (t : ℂ)) * cayleyKernel (x j : ℂ) t -
          starRingEnd ℂ ((y : ℂ) - (t : ℂ)) *
            (cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y) := by
    intro j
    have hy := ofReal_sub_conj_ne_zero (x j) y
    have ht := ofReal_sub_conj_ne_zero (x j) t
    have h := oneStep_sub_mle_term_identity (x j) hy ht
    rw [rawCayley_coe, rawCayley_coe] at h
    linear_combination h
  have hsum_eq :
      ∑ j : Fin n, (((y : ℂ) - (t : ℂ)) +
          (2 * ((y : ℂ).im : ℂ) * Complex.I) *
            (cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) t)) =
        ((y : ℂ) - (t : ℂ)) * ∑ j : Fin n, cayleyKernel (x j : ℂ) y -
          starRingEnd ℂ ((y : ℂ) - (t : ℂ)) *
            ∑ j : Fin n, cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_t,
      mul_zero, add_zero]
  have hraw : ∀ j : Fin n, rawCayley (x j) (y : ℂ) = cayleyKernel (x j : ℂ) y :=
    fun j ↦ rawCayley_coe (x j) y
  have h1 :
      (n : ℂ) * (oneStepFrom x (y : ℂ) - (t : ℂ)) =
        ∑ j : Fin n, (((y : ℂ) - (t : ℂ)) +
          (2 * ((y : ℂ).im : ℂ) * Complex.I) *
            (cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) t)) := by
    rw [oneStepFrom_apply]
    simp_rw [hraw]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_t, sub_zero]
    field_simp [hn_ne]
    ring
  rw [← h1] at hsum_eq
  calc oneStepFrom x (y : ℂ) - (t : ℂ)
    _ = (n : ℂ)⁻¹ * ((n : ℂ) * (oneStepFrom x (y : ℂ) - (t : ℂ))) := by
      field_simp [hn_ne]
    _ = (n : ℂ)⁻¹ *
        (((y : ℂ) - (t : ℂ)) * ∑ j : Fin n, cayleyKernel (x j : ℂ) y -
          starRingEnd ℂ ((y : ℂ) - (t : ℂ)) *
            ∑ j : Fin n, cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y) := by
      rw [hsum_eq]
    _ = ((y : ℂ) - (t : ℂ)) * ((n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) y) -
        starRingEnd ℂ ((y : ℂ) - (t : ℂ)) *
          ((n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y) := by
      ring

private theorem norm_mean_cayleyKernel_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (y θ : ℍ) :
    ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) y‖ ≤
      ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ‖ +
        2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsplit : (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) y =
      ((n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ) +
        (n : ℂ)⁻¹ * ∑ j : Fin n, (cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have hdiff :
      ‖(n : ℂ)⁻¹ * ∑ j : Fin n, (cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ)‖ ≤
        2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ)‖
      _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        exact norm_cayleyKernel_sub_le (x j) y θ
      _ = 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
  exact (norm_add_le _ _).trans (add_le_add_right hdiff _)

private theorem norm_mean_cayleyKernel_mul_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (y t θ : ℍ) :
    ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y‖ ≤
      ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ ^ 2‖ +
        2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im +
        2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im +
        4 * ‖(y : ℂ) - (θ : ℂ)‖ * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ j : Fin n,
      cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ ^ 2 =
        (cayleyKernel (x j : ℂ) t - cayleyKernel (x j : ℂ) θ) * cayleyKernel (x j : ℂ) y +
          (cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ) * cayleyKernel (x j : ℂ) θ := by
    intro j
    ring
  have hterm_norm : ∀ j : Fin n,
      ‖cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ ^ 2‖ ≤
        2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im + 2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im +
          4 * ‖(y : ℂ) - (θ : ℂ)‖ * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ^ 2 := by
    intro j
    rw [hterm j]
    have hy_sub : ‖cayleyKernel (x j : ℂ) y‖ ≤
        1 + 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im := by
      calc ‖cayleyKernel (x j : ℂ) y‖ = 1 := norm_cayleyKernel_ofReal (x j) y
        _ ≤ 1 + 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im := le_add_of_nonneg_right (by positivity)
    have ht_diff := norm_cayleyKernel_sub_le (x j) t θ
    have hy_diff := norm_cayleyKernel_sub_le (x j) y θ
    have h1 :
        ‖(cayleyKernel (x j : ℂ) t - cayleyKernel (x j : ℂ) θ) * cayleyKernel (x j : ℂ) y‖ ≤
          (2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im) * (1 + 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im) := by
      rw [norm_mul]
      exact mul_le_mul ht_diff hy_sub (norm_nonneg _) (by positivity)
    have h2 :
        ‖(cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ) * cayleyKernel (x j : ℂ) θ‖ ≤
          2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im := by
      rw [norm_mul, norm_cayleyKernel_ofReal, mul_one]
      exact hy_diff
    have him_ne : θ.im ≠ 0 := θ.im_pos.ne'
    have hmul_eq :
        (2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im) * (1 + 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im) +
            2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im =
          2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im + 2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im +
            4 * ‖(y : ℂ) - (θ : ℂ)‖ * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ^ 2 := by
      field_simp [him_ne]
      ring
    linarith [norm_add_le
      ((cayleyKernel (x j : ℂ) t - cayleyKernel (x j : ℂ) θ) * cayleyKernel (x j : ℂ) y)
      ((cayleyKernel (x j : ℂ) y - cayleyKernel (x j : ℂ) θ) * cayleyKernel (x j : ℂ) θ)]
  have hsplit :
      (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y =
        ((n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (x j : ℂ) θ ^ 2) +
          (n : ℂ)⁻¹ * ∑ j : Fin n,
            (cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y -
              cayleyKernel (x j : ℂ) θ ^ 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hsum_bd :
      ‖(n : ℂ)⁻¹ * ∑ j : Fin n,
          (cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y -
            cayleyKernel (x j : ℂ) θ ^ 2)‖ ≤
        2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im + 2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im +
          4 * ‖(y : ℂ) - (θ : ℂ)‖ * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ^ 2 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n,
          (cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y -
            cayleyKernel (x j : ℂ) θ ^ 2)‖
      _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
          ‖cayleyKernel (x j : ℂ) t * cayleyKernel (x j : ℂ) y -
            cayleyKernel (x j : ℂ) θ ^ 2‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n,
          (2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im + 2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im +
            4 * ‖(y : ℂ) - (θ : ℂ)‖ * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_norm j) (by positivity)
      _ = 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im + 2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im +
          4 * ‖(y : ℂ) - (θ : ℂ)‖ * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
  linarith

/-- Local sub-Gaussian tail bound for `cauchyMLE` (Eq. (6.8) `\label{tail-MLE}`), deduced from
Theorem 3.2 (`eventually_cauchyMLE_bahadur_ratio_mem_Ioo`) and `tendsto_bahadurSlopeReal_div_sq`. -/
private theorem exists_cauchyMLE_local_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (θ : ℍ) {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ c_mle > 0, ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤
        C * Real.exp (-c_mle * (n : ℝ) * η ^ 2) := by
  have him : 0 < θ.im := θ.im_pos
  have hratio := eventually_cauchyMLE_bahadur_ratio_mem_Ioo θ hind hlaw
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hslope_lt : (1 : ℝ) / (8 * θ.im ^ 2) < 1 / (4 * θ.im ^ 2) := by
    refine div_lt_div_of_pos_left one_pos (by positivity) ?_
    nlinarith [sq_pos_of_pos him]
  have hslope := (tendsto_bahadurSlopeReal_div_sq θ).eventually (lt_mem_nhds hslope_lt)
  rcases Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp (hratio.and hslope)) with
    ⟨η₀, hη₀_pos, hball⟩
  let c_mle : ℝ := 1 / (16 * θ.im ^ 2)
  have hc_pos : 0 < c_mle := by dsimp [c_mle]; positivity
  refine ⟨c_mle, hc_pos, η₀, hη₀_pos, fun η hη ↦ ?_⟩
  have hη_mem : η ∈ Metric.ball (0 : ℝ) η₀ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hη.1] using hη.2
  rcases hball η hη_mem hη.1 with ⟨hev_n, hslope_gt⟩
  rcases Filter.eventually_atTop.mp (hev_n.and (eventually_ge_atTop 1)) with ⟨N, hN⟩
  let C : ℝ := Real.exp (c_mle * (N : ℝ) * η ^ 2)
  refine ⟨C, Real.exp_pos _, fun n ↦ ?_⟩
  by_cases hnN : N ≤ n
  · rcases hN n hnN with ⟨hioo, hn1⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hprob_pos : 0 < P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} := by
      by_cases h0 : P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} = 0
      · exfalso
        have hdiv0 : Real.log (P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
            ((n : ℝ) * bahadurSlopeReal η θ) = 0 := by
          rw [h0, Real.log_zero, zero_div]
        rw [hdiv0] at hioo
        linarith [hioo.2]
      · exact lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hb_gt : η ^ 2 / (8 * θ.im ^ 2) < bahadurSlopeReal η θ := by
      have hmul := mul_lt_mul_of_pos_right hslope_gt (sq_pos_of_pos hη.1)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hη.1.ne')] at hmul
      linarith [show (1 : ℝ) / (8 * θ.im ^ 2) * η ^ 2 = η ^ 2 / (8 * θ.im ^ 2) by ring]
    have hb_pos : 0 < bahadurSlopeReal η θ :=
      lt_trans (div_pos (sq_pos_of_pos hη.1) (by positivity)) hb_gt
    have hnb_pos : 0 < (n : ℝ) * bahadurSlopeReal η θ := mul_pos hn_pos hb_pos
    have hlog_lt : Real.log (P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) ≤
        -(1 / 2 : ℝ) * ((n : ℝ) * bahadurSlopeReal η θ) := by
      have h1 : Real.log (P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal η θ) ≤ -(1 / 2 : ℝ) := by
        linarith [hioo.2]
      exact (div_le_iff₀ hnb_pos).mp h1
    have hexp_le : P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤
        Real.exp (-(1 / 2 : ℝ) * ((n : ℝ) * bahadurSlopeReal η θ)) :=
      (Real.log_le_iff_le_exp hprob_pos).mp hlog_lt
    have hrate_le :
        -(1 / 2 : ℝ) * ((n : ℝ) * bahadurSlopeReal η θ) ≤ -c_mle * (n : ℝ) * η ^ 2 := by
      have h1 : c_mle * η ^ 2 ≤ (1 / 2 : ℝ) * bahadurSlopeReal η θ := by
        dsimp [c_mle]
        linarith only [hb_gt,
          show (1 : ℝ) / (16 * θ.im ^ 2) * η ^ 2 = (1 / 2 : ℝ) * (η ^ 2 / (8 * θ.im ^ 2)) by ring]
      nlinarith [mul_le_mul_of_nonneg_left h1 hn_pos.le]
    have hC1 : 1 ≤ C := Real.one_le_exp (by positivity)
    calc P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}
      _ ≤ Real.exp (-c_mle * (n : ℝ) * η ^ 2) := hexp_le.trans (Real.exp_le_exp.mpr hrate_le)
      _ ≤ C * Real.exp (-c_mle * (n : ℝ) * η ^ 2) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hC1
  · push Not at hnN
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN.le
    have hprob_le1 : P.real {ω | η < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤ 1 := by
      have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
      exact measureReal_le_one
    have hpow_le : c_mle * (n : ℝ) * η ^ 2 ≤ c_mle * (N : ℝ) * η ^ 2 := by
      nlinarith [mul_nonneg hc_pos.le (sq_nonneg η)]
    have hprod_ge : 1 ≤ C * Real.exp (-c_mle * (n : ℝ) * η ^ 2) := by
      dsimp [C]
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
    exact hprob_le1.trans hprod_ge

/-- Sub-exponential closeness of `oneStepEstimator` and `cauchyMLE` for small radii: there exist
`c > 0` and `ε₀ > 0` such that for every `ε ∈ (0, ε₀)`,
`P.real {ω | ε < ‖Z_n ω - θ̂_n ω‖} ≤ C(ε) * exp(-c * n * ε)` for all `n`. -/
theorem oneStepEstimator_sub_cauchyMLE_subexponential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ c > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ≤
        C * Real.exp (-c * (n : ℝ) * ε) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have him : 0 < θ.im := θ.im_pos
  rcases quasiArithEstimator_subgaussian_tail hf hexp hind hlaw with
    ⟨cY₁, hcY₁, cY₂, hcY₂, hY_tail⟩
  rcases exists_cauchyMLE_local_subgaussian_tail θ hind hlaw with
    ⟨c_mle, hc_mle, η₀, hη₀, hMLE_tail⟩
  let η_im : ℝ := θ.im / 2
  have hη_im_pos : 0 < η_im := by dsimp [η_im]; positivity
  let κ : ℝ := min cY₂ c_mle
  have hκ_pos : 0 < κ := lt_min hcY₂ hc_mle
  let c : ℝ := min (κ * min 1 (θ.im ^ 2 / 4) / 48)
    (min (1 / (96 : ℝ)) (min (κ * θ.im ^ 2 / 4) (cY₂ * η_im ^ 2)))
  have hc_pos : 0 < c := by
    dsimp [c]
    exact lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  let η_cap : ℝ := min η₀ θ.im
  have hη_cap_pos : 0 < η_cap := lt_min hη₀ him
  let ε₀ : ℝ := min 1 (min (6 * η_cap ^ 2) (24 * η_cap ^ 2 / θ.im ^ 2))
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨c, hc_pos, ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
  have hε_lt6 : ε < 6 * η_cap ^ 2 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt24 : ε < 24 * η_cap ^ 2 / θ.im ^ 2 :=
    hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let r₁ : ℝ := Real.sqrt (ε / 6)
  let r₂ : ℝ := Real.sqrt (ε / 12)
  let r₃ : ℝ := θ.im / 2 * r₂
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  have hr₃_pos : 0 < r₃ := by dsimp [r₃]; positivity
  have hr₁_lt : r₁ < η_cap := by
    dsimp [r₁]
    rw [Real.sqrt_lt' hη_cap_pos]
    linarith
  have hr₂_lt : r₂ < η_cap := by
    have h1 : ε / 12 < ε / 6 := by linarith
    exact (Real.sqrt_lt_sqrt (by positivity) h1).trans hr₁_lt
  have hr₃_lt : r₃ < η_cap := by
    dsimp [r₃, r₂]
    have hsq_lt : (θ.im / 2) ^ 2 * (ε / 12) < η_cap ^ 2 := by
      have hdiv : θ.im ^ 2 * ε < 48 * η_cap ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos him)] at hε_lt24
        linarith
      nlinarith
    have hprod_eq : θ.im / 2 * Real.sqrt (ε / 12) = Real.sqrt ((θ.im / 2) ^ 2 * (ε / 12)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hprod_eq, Real.sqrt_lt' hη_cap_pos]
    exact hsq_lt
  have hr₁_mle_mem : r₁ / 2 ∈ Set.Ioo 0 η₀ :=
    ⟨by positivity, by linarith [hr₁_lt.trans_le (min_le_left _ _)]⟩
  have hr₂_mle_mem : r₂ / 2 ∈ Set.Ioo 0 η₀ :=
    ⟨by positivity, by linarith [hr₂_lt.trans_le (min_le_left _ _)]⟩
  have hr₃_mem : r₃ ∈ Set.Ioo 0 θ.im :=
    ⟨hr₃_pos, hr₃_lt.trans_le (min_le_right _ _)⟩
  have hr₃_mle_mem : r₃ ∈ Set.Ioo 0 η₀ :=
    ⟨hr₃_pos, hr₃_lt.trans_le (min_le_left _ _)⟩
  have hη_im_mem : η_im ∈ Set.Ioo 0 θ.im := ⟨hη_im_pos, by dsimp [η_im]; linarith⟩
  rcases hMLE_tail (r₁ / 2) hr₁_mle_mem with ⟨C_mle1, hC_mle1_pos, hMLE1⟩
  rcases hMLE_tail (r₂ / 2) hr₂_mle_mem with ⟨C_mle2, hC_mle2_pos, hMLE2⟩
  rcases hMLE_tail r₃ hr₃_mle_mem with ⟨C_mle3, hC_mle3_pos, hMLE3⟩
  let C_raw : ℝ := 5 * cY₁ + 2 * C_mle1 + 4 * C_mle2 + 2 * C_mle3 + 20
  have hC_raw_pos : 0 < C_raw := by dsimp [C_raw]; positivity
  let C : ℝ := max C_raw (Real.exp (3 * c * ε))
  have hC_pos : 0 < C := lt_of_lt_of_le hC_raw_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  by_cases hn3 : n < 3
  · have hprob_le1 : P.real {ω | ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ≤ 1 :=
      measureReal_le_one
    have hn_le : (n : ℝ) ≤ 3 := by exact_mod_cast hn3.le
    have hexp_le : c * (n : ℝ) * ε ≤ 3 * c * ε := by
      nlinarith [mul_nonneg hc_pos.le hε_pos.le]
    have hprod_ge : 1 ≤ C * Real.exp (-c * (n : ℝ) * ε) := by
      have h1 : 1 ≤ Real.exp (3 * c * ε) * Real.exp (-c * (n : ℝ) * ε) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    exact hprob_le1.trans hprod_ge
  · push Not at hn3
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    let E_sum : Set Ω :=
      {ω | ∑ j : Fin n, cayleyKernel (X j ω : ℂ) (cauchyMLE X n ω) ≠ 0}
    let E_Yim : Set Ω := {ω | η_im < ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖}
    let E_Ymle1 : Set Ω :=
      {ω | r₁ < ‖quasiArithEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖}
    let E_Ymle2 : Set Ω :=
      {ω | r₂ < ‖quasiArithEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖}
    let E_U : Set Ω := {ω | r₁ < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖}
    let E_U2 : Set Ω := {ω | r₂ < ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ ^ 2‖}
    let E_Y3 : Set Ω := {ω | r₃ < ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖}
    let E_T3 : Set Ω := {ω | r₃ < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}
    have hE_sum_null : P.real E_sum = 0 := by
      have hae := ae_sum_cayleyKernel_cauchyMLE_eq_zero hn3 hind hlaw
      simp only [Measure.real, E_sum, ae_iff.mp hae, ENNReal.toReal_zero]
    have hsub_event : {ω | ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ⊆
        E_sum ∪ E_Yim ∪ E_Ymle1 ∪ E_Ymle2 ∪ E_U ∪ E_U2 ∪ E_Y3 ∪ E_T3 := by
      intro ω hω
      by_cases hsum : ω ∈ E_sum
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hsum))))))
      · by_cases hYim : ω ∈ E_Yim
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hYim))))))
        · by_cases hYm1 : ω ∈ E_Ymle1
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hYm1)))))
          · by_cases hYm2 : ω ∈ E_Ymle2
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hYm2))))
            · by_cases hU : ω ∈ E_U
              · exact Or.inl (Or.inl (Or.inl (Or.inr hU)))
              · by_cases hU2 : ω ∈ E_U2
                · exact Or.inl (Or.inl (Or.inr hU2))
                · by_cases hY3 : ω ∈ E_Y3
                  · exact Or.inl (Or.inr hY3)
                  · by_cases hT3 : ω ∈ E_T3
                    · exact Or.inr hT3
                    · exfalso
                      simp only [E_sum, E_Yim, E_Ymle1, E_Ymle2, E_U, E_U2, E_Y3, E_T3,
                        mem_ofPred_eq, not_lt, not_not] at hsum hYim hYm1 hYm2 hU hU2 hY3 hT3
                      have hy_im_pos : 0 < (quasiArithEstimator U f X n ω).im := by
                        have him_diff : |(quasiArithEstimator U f X n ω).im - θ.im| ≤
                            ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ := by
                          simpa using
                            Complex.abs_im_le_norm (quasiArithEstimator U f X n ω - (θ : ℂ))
                        have hle := (neg_le_of_abs_le him_diff).trans' (neg_le_neg hYim)
                        dsimp [η_im] at hle
                        linarith
                      let y : ℍ := ⟨quasiArithEstimator U f X n ω, hy_im_pos⟩
                      let t : ℍ := cauchyMLE X n ω
                      let d : ℂ := (y : ℂ) - (t : ℂ)
                      let meanU1 : ℂ := (n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) y
                      let meanU3 : ℂ := (n : ℂ)⁻¹ *
                        ∑ j : Fin n, cayleyKernel (X j ω : ℂ) t * cayleyKernel (X j ω : ℂ) y
                      have hdecomp := oneStep_sub_mle_decomp hn1 (fun j : Fin n ↦ X j ω) y t hsum
                      have hZ_eq : oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ) =
                          d * meanU1 - starRingEnd ℂ d * meanU3 := by
                        rw [oneStepEstimator_apply]
                        exact hdecomp
                      have hU1_le : ‖meanU1‖ ≤ 2 * r₁ := by
                        have h1 := norm_mean_cayleyKernel_le hn1 (fun j : Fin n ↦ X j ω) y θ
                        have h2 : 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im ≤ r₁ := by
                          have hdiv : 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im ≤ r₂ := by
                            rw [div_le_iff₀ him]
                            linarith [show ‖(y : ℂ) - (θ : ℂ)‖ ≤ θ.im / 2 * r₂ from hY3]
                          exact hdiv.trans (Real.sqrt_le_sqrt (by linarith))
                        linarith
                      have hU3_le : ‖meanU3‖ ≤ 4 * r₂ := by
                        have h1 := norm_mean_cayleyKernel_mul_le hn1 (fun j : Fin n ↦ X j ω) y t θ
                        have hy3' : ‖(y : ℂ) - (θ : ℂ)‖ ≤ θ.im / 2 * r₂ := hY3
                        have ht3' : ‖(t : ℂ) - (θ : ℂ)‖ ≤ θ.im / 2 * r₂ := hT3
                        have h2 : 2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im ≤ r₂ := by
                          rw [div_le_iff₀ him]; linarith only [hy3']
                        have h3 : 2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ≤ r₂ := by
                          rw [div_le_iff₀ him]; linarith only [ht3']
                        have h4 :
                            4 * ‖(y : ℂ) - (θ : ℂ)‖ * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ^ 2 ≤ r₂ := by
                          have hprod : (2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im) *
                              (2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im) ≤ r₂ * r₂ :=
                            mul_le_mul h2 h3 (by positivity) hr₂_pos.le
                          have hr2_le1 : r₂ ≤ 1 := by
                            dsimp [r₂]
                            rw [Real.sqrt_le_one]
                            linarith only [hε_lt1]
                          have hr2_sq : r₂ * r₂ ≤ r₂ := by nlinarith only [hr₂_pos, hr2_le1]
                          have heq : (2 * ‖(y : ℂ) - (θ : ℂ)‖ / θ.im) *
                              (2 * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im) =
                              4 * ‖(y : ℂ) - (θ : ℂ)‖ * ‖(t : ℂ) - (θ : ℂ)‖ / θ.im ^ 2 := by
                            field_simp [him.ne']
                            ring
                          linarith only [hprod, hr2_sq, heq]
                        have hU2' : ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ ^ 2‖ ≤
                            r₂ := hU2
                        linarith only [h1, hU2', h2, h3, h4]
                      have htri : ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖ ≤
                          ‖d‖ * ‖meanU1‖ + ‖d‖ * ‖meanU3‖ := by
                        rw [hZ_eq]
                        calc ‖d * meanU1 - starRingEnd ℂ d * meanU3‖
                          _ ≤ ‖d * meanU1‖ + ‖starRingEnd ℂ d * meanU3‖ := norm_sub_le _ _
                          _ = ‖d‖ * ‖meanU1‖ + ‖d‖ * ‖meanU3‖ := by
                            rw [norm_mul d meanU1, norm_mul (starRingEnd ℂ d) meanU3,
                              Complex.norm_conj]
                      have ht1 : ‖d‖ * ‖meanU1‖ ≤ 2 * r₁ ^ 2 := by
                        calc ‖d‖ * ‖meanU1‖
                          _ ≤ r₁ * (2 * r₁) := mul_le_mul hYm1 hU1_le (norm_nonneg _) hr₁_pos.le
                          _ = 2 * r₁ ^ 2 := by ring
                      have ht3 : ‖d‖ * ‖meanU3‖ ≤ 4 * r₂ ^ 2 := by
                        calc ‖d‖ * ‖meanU3‖
                          _ ≤ r₂ * (4 * r₂) := mul_le_mul hYm2 hU3_le (norm_nonneg _) hr₂_pos.le
                          _ = 4 * r₂ ^ 2 := by ring
                      have hr₁_sq : r₁ ^ 2 = ε / 6 := Real.sq_sqrt (by positivity)
                      have hr₂_sq : r₂ ^ 2 = ε / 12 := Real.sq_sqrt (by positivity)
                      have hω' : ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖ := hω
                      linarith only [htri, ht1, ht3, hr₁_sq, hr₂_sq, hω', hε_pos]
    have hP_sum : P.real {ω | ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ≤
        P.real E_sum + P.real E_Yim + P.real E_Ymle1 + P.real E_Ymle2 + P.real E_U +
          P.real E_U2 + P.real E_Y3 + P.real E_T3 := by
      have h1 := measureReal_mono (μ := P) hsub_event
      have h2 := measureReal_union_le (μ := P)
        (E_sum ∪ E_Yim ∪ E_Ymle1 ∪ E_Ymle2 ∪ E_U ∪ E_U2 ∪ E_Y3) E_T3
      have h3 := measureReal_union_le (μ := P)
        (E_sum ∪ E_Yim ∪ E_Ymle1 ∪ E_Ymle2 ∪ E_U ∪ E_U2) E_Y3
      have h4 := measureReal_union_le (μ := P) (E_sum ∪ E_Yim ∪ E_Ymle1 ∪ E_Ymle2 ∪ E_U) E_U2
      have h5 := measureReal_union_le (μ := P) (E_sum ∪ E_Yim ∪ E_Ymle1 ∪ E_Ymle2) E_U
      have h6 := measureReal_union_le (μ := P) (E_sum ∪ E_Yim ∪ E_Ymle1) E_Ymle2
      have h7 := measureReal_union_le (μ := P) (E_sum ∪ E_Yim) E_Ymle1
      have h8 := measureReal_union_le (μ := P) E_sum E_Yim
      linarith only [h1, h2, h3, h4, h5, h6, h7, h8]
    have hYmle_bound : ∀ {r : ℝ}, r ∈ Set.Ioo 0 η_cap →
        ∀ (C_m : ℝ), 0 < C_m →
          (P.real {ω | r / 2 < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤
            C_m * Real.exp (-c_mle * (n : ℝ) * (r / 2) ^ 2)) →
          P.real {ω | r < ‖quasiArithEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ≤
            (cY₁ + C_m) * Real.exp (-κ * (n : ℝ) * (r / 2) ^ 2) := by
      intro r hr C_m hCm hmle
      have hr2_mem : r / 2 ∈ Set.Ioo 0 θ.im :=
        ⟨by linarith only [hr.1], by linarith only [hr.2.trans_le (min_le_right _ _), him]⟩
      have hsub : {ω | r < ‖quasiArithEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ⊆
          {ω | r / 2 < ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖} ∪
            {ω | r / 2 < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} := by
        intro ω hω
        by_contra hnot
        rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_lt, not_lt] at hnot
        have htri : ‖quasiArithEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖ ≤
            ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ +
              ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖ := by
          have h := norm_sub_le (quasiArithEstimator U f X n ω - (θ : ℂ))
            ((cauchyMLE X n ω : ℂ) - (θ : ℂ))
          rwa [sub_sub_sub_cancel_right] at h
        have hω' : r < ‖quasiArithEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖ := hω
        linarith only [hnot.1, hnot.2, htri, hω']
      have hy_b := hY_tail n hn2 (r / 2) hr2_mem
      have hk1 : -cY₂ * (n : ℝ) * (r / 2) ^ 2 ≤ -κ * (n : ℝ) * (r / 2) ^ 2 := by
        have hle : κ ≤ cY₂ := min_le_left _ _
        have hnn : 0 ≤ (n : ℝ) * (r / 2) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right hle hnn
        linarith only [hm]
      have hk2 : -c_mle * (n : ℝ) * (r / 2) ^ 2 ≤ -κ * (n : ℝ) * (r / 2) ^ 2 := by
        have hle : κ ≤ c_mle := min_le_right _ _
        have hnn : 0 ≤ (n : ℝ) * (r / 2) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right hle hnn
        linarith only [hm]
      have h1 : P.real {ω | r / 2 < ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖} ≤
          cY₁ * Real.exp (-κ * (n : ℝ) * (r / 2) ^ 2) :=
        hy_b.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk1) hcY₁.le)
      have h2 : P.real {ω | r / 2 < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤
          C_m * Real.exp (-κ * (n : ℝ) * (r / 2) ^ 2) :=
        hmle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk2) hCm.le)
      have hm := (measureReal_mono hsub).trans (measureReal_union_le (μ := P) _ _)
      linarith only [hm, h1, h2]
    have hc_le_1 : c * (n : ℝ) * ε ≤ cY₂ * (n : ℝ) * η_im ^ 2 := by
      have hc_le : c ≤ cY₂ * η_im ^ 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : c * ε ≤ cY₂ * η_im ^ 2 :=
        (mul_le_mul_of_nonneg_left hε_lt1.le hc_pos.le).trans_eq (mul_one _) |>.trans hc_le
      calc c * (n : ℝ) * ε = (n : ℝ) * (c * ε) := by ring
        _ ≤ (n : ℝ) * (cY₂ * η_im ^ 2) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = cY₂ * (n : ℝ) * η_im ^ 2 := by ring
    have hc_le_r1 : c * (n : ℝ) * ε ≤ κ * (n : ℝ) * (r₁ / 2) ^ 2 := by
      have hr1_sq : (r₁ / 2) ^ 2 = ε / 24 := by
        dsimp [r₁]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      have hc_le : c ≤ κ / 24 := by
        have hmin : min 1 (θ.im ^ 2 / 4) ≤ 1 := min_le_left _ _
        have h1 : c ≤ κ * min 1 (θ.im ^ 2 / 4) / 48 := min_le_left _ _
        have h2 : κ * min 1 (θ.im ^ 2 / 4) / 48 ≤ κ / 24 := by
          have hmul := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmin hκ_pos.le) (by norm_num : (0 : ℝ) ≤ 48)
          linarith only [hmul, hκ_pos]
        exact h1.trans h2
      rw [hr1_sq]
      have h1 : c * ε ≤ κ * (ε / 24) :=
        (mul_le_mul_of_nonneg_right hc_le hε_pos.le).trans_eq (by ring)
      calc c * (n : ℝ) * ε = (n : ℝ) * (c * ε) := by ring
        _ ≤ (n : ℝ) * (κ * (ε / 24)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = κ * (n : ℝ) * (ε / 24) := by ring
    have hc_le_r2 : c * (n : ℝ) * ε ≤ κ * (n : ℝ) * (r₂ / 2) ^ 2 := by
      have hr2_sq : (r₂ / 2) ^ 2 = ε / 48 := by
        dsimp [r₂]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      have hc_le : c ≤ κ / 48 := by
        have hmin : min 1 (θ.im ^ 2 / 4) ≤ 1 := min_le_left _ _
        have h1 : c ≤ κ * min 1 (θ.im ^ 2 / 4) / 48 := min_le_left _ _
        have h2 : κ * min 1 (θ.im ^ 2 / 4) / 48 ≤ κ / 48 := by
          have hmul := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmin hκ_pos.le) (by norm_num : (0 : ℝ) ≤ 48)
          linarith only [hmul]
        exact h1.trans h2
      rw [hr2_sq]
      have h1 : c * ε ≤ κ * (ε / 48) :=
        (mul_le_mul_of_nonneg_right hc_le hε_pos.le).trans_eq (by ring)
      calc c * (n : ℝ) * ε = (n : ℝ) * (c * ε) := by ring
        _ ≤ (n : ℝ) * (κ * (ε / 48)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = κ * (n : ℝ) * (ε / 48) := by ring
    have hc_le_r3_Y : c * (n : ℝ) * ε ≤ cY₂ * (n : ℝ) * r₃ ^ 2 := by
      have hr3_sq : r₃ ^ 2 = θ.im ^ 2 * ε / 48 := by
        dsimp [r₃, r₂]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hc_le : c ≤ cY₂ * (θ.im ^ 2 / 4) / 48 := by
        have hmin : min 1 (θ.im ^ 2 / 4) ≤ θ.im ^ 2 / 4 := min_le_right _ _
        have hk : κ ≤ cY₂ := min_le_left _ _
        have h1 : c ≤ κ * min 1 (θ.im ^ 2 / 4) / 48 := min_le_left _ _
        have h2 : κ * min 1 (θ.im ^ 2 / 4) / 48 ≤ cY₂ * (θ.im ^ 2 / 4) / 48 :=
          div_le_div_of_nonneg_right
            (mul_le_mul hk hmin (by positivity) hcY₂.le) (by norm_num : (0 : ℝ) ≤ 48)
        exact h1.trans h2
      rw [hr3_sq]
      have h1 : c * ε ≤ cY₂ * (θ.im ^ 2 * ε / 48) := by
        have hmul := mul_le_mul_of_nonneg_right hc_le hε_pos.le
        have hnn : 0 ≤ cY₂ * θ.im ^ 2 * ε := by positivity
        linarith only [hmul, hnn,
          show cY₂ * (θ.im ^ 2 / 4) / 48 * ε = cY₂ * θ.im ^ 2 * ε / 192 by ring,
          show cY₂ * (θ.im ^ 2 * ε / 48) = cY₂ * θ.im ^ 2 * ε / 48 by ring]
      calc c * (n : ℝ) * ε = (n : ℝ) * (c * ε) := by ring
        _ ≤ (n : ℝ) * (cY₂ * (θ.im ^ 2 * ε / 48)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = cY₂ * (n : ℝ) * (θ.im ^ 2 * ε / 48) := by ring
    have hc_le_r3_M : c * (n : ℝ) * ε ≤ c_mle * (n : ℝ) * r₃ ^ 2 := by
      have hr3_sq : r₃ ^ 2 = θ.im ^ 2 * ε / 48 := by
        dsimp [r₃, r₂]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hc_le : c ≤ c_mle * (θ.im ^ 2 / 4) / 48 := by
        have hmin : min 1 (θ.im ^ 2 / 4) ≤ θ.im ^ 2 / 4 := min_le_right _ _
        have hk : κ ≤ c_mle := min_le_right _ _
        have h1 : c ≤ κ * min 1 (θ.im ^ 2 / 4) / 48 := min_le_left _ _
        have h2 : κ * min 1 (θ.im ^ 2 / 4) / 48 ≤ c_mle * (θ.im ^ 2 / 4) / 48 :=
          div_le_div_of_nonneg_right
            (mul_le_mul hk hmin (by positivity) hc_mle.le) (by norm_num : (0 : ℝ) ≤ 48)
        exact h1.trans h2
      rw [hr3_sq]
      have h1 : c * ε ≤ c_mle * (θ.im ^ 2 * ε / 48) := by
        have hmul := mul_le_mul_of_nonneg_right hc_le hε_pos.le
        have hnn : 0 ≤ c_mle * θ.im ^ 2 * ε := by positivity
        linarith only [hmul, hnn,
          show c_mle * (θ.im ^ 2 / 4) / 48 * ε = c_mle * θ.im ^ 2 * ε / 192 by ring,
          show c_mle * (θ.im ^ 2 * ε / 48) = c_mle * θ.im ^ 2 * ε / 48 by ring]
      calc c * (n : ℝ) * ε = (n : ℝ) * (c * ε) := by ring
        _ ≤ (n : ℝ) * (c_mle * (θ.im ^ 2 * ε / 48)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = c_mle * (n : ℝ) * (θ.im ^ 2 * ε / 48) := by ring
    have hc_le_U1 : c * (n : ℝ) * ε ≤ (n : ℝ) * r₁ ^ 2 / 8 := by
      have hr1_sq : r₁ ^ 2 = ε / 6 := Real.sq_sqrt (by positivity)
      have hc_le : c ≤ 1 / 48 := by
        have h1 : c ≤ 1 / (96 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
        linarith only [h1]
      rw [hr1_sq]
      have h1 : c * ε ≤ (ε / 6) / 8 := by
        have hmul := mul_le_mul_of_nonneg_right hc_le hε_pos.le
        linarith only [hmul]
      calc c * (n : ℝ) * ε = (n : ℝ) * (c * ε) := by ring
        _ ≤ (n : ℝ) * ((ε / 6) / 8) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = (n : ℝ) * (ε / 6) / 8 := by ring
    have hc_le_U2 : c * (n : ℝ) * ε ≤ (n : ℝ) * r₂ ^ 2 / 8 := by
      have hr2_sq : r₂ ^ 2 = ε / 12 := Real.sq_sqrt (by positivity)
      have hc_le : c ≤ 1 / 96 := (min_le_right _ _).trans (min_le_left _ _)
      rw [hr2_sq]
      have h1 : c * ε ≤ (ε / 12) / 8 := by
        have hmul := mul_le_mul_of_nonneg_right hc_le hε_pos.le
        linarith only [hmul]
      calc c * (n : ℝ) * ε = (n : ℝ) * (c * ε) := by ring
        _ ≤ (n : ℝ) * ((ε / 12) / 8) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = (n : ℝ) * (ε / 12) / 8 := by ring
    have hE_Yim_le : P.real E_Yim ≤ cY₁ * Real.exp (-c * (n : ℝ) * ε) :=
      (hY_tail n hn2 η_im hη_im_mem).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hcY₁.le)
    have hE_Ym1_le : P.real E_Ymle1 ≤ (cY₁ + C_mle1) * Real.exp (-c * (n : ℝ) * ε) :=
      (hYmle_bound ⟨hr₁_pos, hr₁_lt⟩ C_mle1 hC_mle1_pos (hMLE1 n)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    have hE_Ym2_le : P.real E_Ymle2 ≤ (cY₁ + C_mle2) * Real.exp (-c * (n : ℝ) * ε) :=
      (hYmle_bound ⟨hr₂_pos, hr₂_lt⟩ C_mle2 hC_mle2_pos (hMLE2 n)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    have hE_U_le : P.real E_U ≤ 4 * Real.exp (-c * (n : ℝ) * ε) :=
      (measureReal_norm_sum_cayleyKernel_gt_le θ hn1 hind hlaw hr₁_pos).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    have hE_U2_le : P.real E_U2 ≤ 4 * Real.exp (-c * (n : ℝ) * ε) :=
      (measureReal_norm_sum_cayleyKernel_sq_gt_le θ hn1 hind hlaw hr₂_pos).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    have hE_Y3_le : P.real E_Y3 ≤ cY₁ * Real.exp (-c * (n : ℝ) * ε) :=
      (hY_tail n hn2 r₃ hr₃_mem).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hcY₁.le)
    have hE_T3_le : P.real E_T3 ≤ C_mle3 * Real.exp (-c * (n : ℝ) * ε) :=
      (hMLE3 n).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_mle3_pos.le)
    calc P.real {ω | ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖}
      _ ≤ (4 * cY₁ + C_mle1 + C_mle2 + C_mle3 + 8) * Real.exp (-c * (n : ℝ) * ε) := by
        have htot :
            0 + cY₁ * Real.exp (-c * (n : ℝ) * ε) +
                (cY₁ + C_mle1) * Real.exp (-c * (n : ℝ) * ε) +
                (cY₁ + C_mle2) * Real.exp (-c * (n : ℝ) * ε) +
                4 * Real.exp (-c * (n : ℝ) * ε) +
                4 * Real.exp (-c * (n : ℝ) * ε) +
                cY₁ * Real.exp (-c * (n : ℝ) * ε) +
                C_mle3 * Real.exp (-c * (n : ℝ) * ε) =
              (4 * cY₁ + C_mle1 + C_mle2 + C_mle3 + 8) * Real.exp (-c * (n : ℝ) * ε) := by
          ring
        linarith
      _ ≤ C_raw * Real.exp (-c * (n : ℝ) * ε) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp [C_raw]
        linarith [hcY₁, hC_mle1_pos, hC_mle2_pos, hC_mle3_pos]
      _ ≤ C * Real.exp (-c * (n : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- **Equation (6.6) (`\label{WTS-main}`)**: for all sufficiently small `ε > 0`,
`P(|Z_n - θ̂_n| > ε) = O(exp(-n ε^(3/2)))` as `n → ∞`. -/
theorem oneStepEstimator_sub_cauchyMLE_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hexp : HasExpMoment θ f) {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (fun n : ℕ ↦ P.real {ω | ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖})
        =O[atTop] (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ε ^ (3 / 2 : ℝ))) := by
  rcases oneStepEstimator_sub_cauchyMLE_subexponential hf θ hexp hind hlaw with
    ⟨c, hc_pos, ε₀, hε₀_pos, hbound⟩
  let ε₁ : ℝ := min ε₀ (c ^ 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (sq_pos_of_pos hc_pos)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε₁_pos)]
    with ε (hε_pos : 0 < ε) hε_lt
  have hε_mem : ε ∈ Set.Ioo 0 ε₀ := ⟨hε_pos, hε_lt.trans_le (min_le_left _ _)⟩
  have hε_lt_csq : ε < c ^ 2 := hε_lt.trans_le (min_le_right _ _)
  have hsqrt_lt : Real.sqrt ε < c := by
    rw [Real.sqrt_lt' hc_pos]
    exact hε_lt_csq
  have hrpow_eq : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hrpow_le : ε ^ (3 / 2 : ℝ) ≤ c * ε := by
    rw [hrpow_eq]
    nlinarith [hε_pos]
  rcases hbound ε hε_mem with ⟨C, _, hC_bd⟩
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp_le : Real.exp (-c * (n : ℝ) * ε) ≤ Real.exp (-(n : ℝ) * ε ^ (3 / 2 : ℝ)) := by
    rw [Real.exp_le_exp]
    have hneg : -c * (n : ℝ) * ε ≤ -(n : ℝ) * ε ^ (3 / 2 : ℝ) := by
      have h1 : (n : ℝ) * ε ^ (3 / 2 : ℝ) ≤ (n : ℝ) * (c * ε) :=
        mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg n)
      linarith
    exact hneg
  exact (hC_bd n).trans (mul_le_mul_of_nonneg_left hexp_le (by linarith))


end Papers.arxiv_2104_06112
