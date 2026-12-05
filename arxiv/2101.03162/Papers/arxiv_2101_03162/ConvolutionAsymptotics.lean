module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imène Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03162.ElementPDF
public import Papers.arxiv_2101_03162.SmallGainAsymptotics
public import Papers.arxiv_2101_03162.SystemModel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# N-Fold Positive Convolution and Small-Argument Log-Power Asymptotics

This module formalizes the iterated positive-half-line convolution density `iterPositiveConv`,
its probability pushforward law for sums of independent positive random variables, parametric
Gamma-type exponential tail bounds, and inductive small-argument $y^{2N-1} (-\ln y)^N$ expansions
used in Section 4 of Trigui, Agbogla, Benjillali, Ajib, and Zhu, *Bit Error Rate Analysis for
Reconfigurable Intelligent Surfaces with Phase Errors* (`arXiv:2101.03162v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.03162».positiveConv` and `Papers.«arxiv-2101.03162».iterPositiveConv` —
  two-fold and `N`-fold positive-half-line convolution densities.
* `Papers.«arxiv-2101.03162».hasLaw_sum_iterPositiveConv` and
  `Papers.«arxiv-2101.03162».hasPDF_sum_iterPositiveConv` — exact pushforward law and density of
  finite sums of independent identically distributed positive random variables.
* `Papers.«arxiv-2101.03162».iterPositiveConv_le_gamma_tail` — global Gamma-type exponential tail
  bound `iterPositiveConv f N y ≤ B ^ N / Gamma N * y ^ (N - 1) * exp (-c * y)` on `(0, ∞)`.
* `Papers.«arxiv-2101.03162».exists_abs_iterPositiveConv_sub_le` and
  `Papers.«arxiv-2101.03162».tendsto_iterPositiveConv_div_nhdsGT_zero` — sharp remainder bound
  `O(y ^ (2 * N - 1) * (1 - log y) ^ (N - 1))` on `(0, 1]` and leading
  `y ^ (2 * N - 1) * (-log y) ^ N` asymptotic as `y → 0+`.

## Source correspondence

Provides the `N`-fold positive convolution density and small-argument logarithmic asymptotic engine
behind Section 4 (`\label{l1}`–`\label{fx}`, Eqs. (20)–(24)) of
`RIS_TWCL.tex` (`arXiv:2101.03162v1`).

## Formalization notes

None in this parametric convolution engine (see `DiversityAnalysis` for the specialization to Eq.
(24), `\label{fx}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2101_03162

/-! ### Section 1: Positive-half-line convolution and iterated density -/

/-- Positive-half-line convolution of two real densities `f` and `g`, equal to
`∫ u in 0..y, f u * g (y - u)` for `0 < y` and `0` for `y ≤ 0`. -/
def positiveConv (f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then ∫ u in (0 : ℝ)..y, f u * g (y - u) else 0

/-- Defining equation for `positiveConv`. -/
theorem positiveConv_def (f g : ℝ → ℝ) (y : ℝ) :
    positiveConv f g y = if 0 < y then ∫ u in (0 : ℝ)..y, f u * g (y - u) else 0 :=
  (rfl)

/-- Evaluation of `positiveConv` on `(0, ∞)`. -/
@[simp]
theorem positiveConv_of_pos {f g : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    positiveConv f g y = ∫ u in (0 : ℝ)..y, f u * g (y - u) := by
  rw [positiveConv_def, ite_eq_left hy]

/-- Evaluation of `positiveConv` on `(-∞, 0]`. -/
@[simp]
theorem positiveConv_of_nonpos {f g : ℝ → ℝ} {y : ℝ} (hy : y ≤ 0) :
    positiveConv f g y = 0 := by
  rw [positiveConv_def, ite_eq_right (not_lt.mpr hy)]

/-- Nonnegativity of `positiveConv f g` when `f` and `g` are nonnegative. -/
theorem positiveConv_nonneg {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (y : ℝ) :
    0 ≤ positiveConv f g y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [positiveConv_of_nonpos hy]
  · rw [positiveConv_of_pos hy]
    exact intervalIntegral.integral_nonneg hy.le fun u _ ↦ mul_nonneg (hf u) (hg (y - u))

/-- Borel measurability of `positiveConv f g` when `f` and `g` are Borel measurable. -/
@[fun_prop]
theorem measurable_positiveConv {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (positiveConv f g) := by
  let H : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ p.1 then f p.2 * g (p.1 - p.2) else 0
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_Ioi.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  have hH_meas : Measurable H :=
    Measurable.ite hS ((hf.comp measurable_snd).mul
      (hg.comp (measurable_fst.sub measurable_snd))) measurable_const
  have heq : positiveConv f g = fun y ↦ ∫ u, H (y, u) := by
    ext y
    rcases le_or_gt y 0 with hy | hy
    · rw [positiveConv_of_nonpos hy]
      have h0 : ∀ u : ℝ, H (y, u) = 0 :=
        fun u ↦ ite_eq_right fun h ↦ by linarith [h.1]
      simp [h0]
    · rw [positiveConv_of_pos hy, intervalIntegral.integral_of_le hy.le,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioc 0 y
      · simp [H, hy, hu.1, hu.2]
      · have hnot : ¬ (0 < y ∧ 0 < u ∧ u ≤ y) := fun h ↦ hu ⟨h.2.1, h.2.2⟩
        simp [H, Set.indicator_of_notMem hu, hnot]
  rw [heq]
  exact hH_meas.stronglyMeasurable.integral_prod_right'.measurable

/-- Iterated `N`-fold positive-half-line convolution of a density `f`. -/
def iterPositiveConv (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => f
  | n + 2 => positiveConv (iterPositiveConv f (n + 1)) f

/-- At `N = 0`, `iterPositiveConv f 0` is identically zero. -/
@[simp]
theorem iterPositiveConv_zero (f : ℝ → ℝ) : iterPositiveConv f 0 = 0 :=
  (rfl)

/-- At `N = 1`, `iterPositiveConv f 1` equals `f`. -/
@[simp]
theorem iterPositiveConv_one (f : ℝ → ℝ) : iterPositiveConv f 1 = f :=
  (rfl)

/-- Defining recursion step for `iterPositiveConv f (n + 2)`. -/
theorem iterPositiveConv_add_two (f : ℝ → ℝ) (n : ℕ) :
    iterPositiveConv f (n + 2) = positiveConv (iterPositiveConv f (n + 1)) f :=
  (rfl)

/-- Recursion step `iterPositiveConv f (N + 1) = positiveConv (iterPositiveConv f N) f` for
`1 ≤ N`. -/
@[simp]
theorem iterPositiveConv_succ (f : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    iterPositiveConv f (N + 1) = positiveConv (iterPositiveConv f N) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rfl

/-- Borel measurability of `iterPositiveConv f N`. -/
@[fun_prop]
theorem measurable_iterPositiveConv {f : ℝ → ℝ} (hf : Measurable f) :
    ∀ N : ℕ, Measurable (iterPositiveConv f N)
  | 0 => measurable_const
  | 1 => hf
  | n + 2 => measurable_positiveConv (measurable_iterPositiveConv hf (n + 1)) hf

/-- Nonnegativity of `iterPositiveConv f N` when `f` is nonnegative. -/
theorem iterPositiveConv_nonneg {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    ∀ (N : ℕ) (y : ℝ), 0 ≤ iterPositiveConv f N y
  | 0, _ => le_rfl
  | 1, y => hf y
  | n + 2, y => positiveConv_nonneg (iterPositiveConv_nonneg hf (n + 1)) hf y

/-- Vanishing of `iterPositiveConv f N` on `(-∞, 0]` when `f` vanishes on `(-∞, 0]`. -/
theorem iterPositiveConv_of_nonpos {f : ℝ → ℝ} (hf0 : ∀ z ≤ 0, f z = 0) :
    ∀ (N : ℕ) {y : ℝ}, y ≤ 0 → iterPositiveConv f N y = 0
  | 0, _, _ => rfl
  | 1, _, hy => hf0 _ hy
  | _ + 2, _, hy => positiveConv_of_nonpos hy

private lemma map_add_withDensity_positiveConv {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ z, 0 ≤ g z)
    (hf0 : ∀ x ≤ 0, f x = 0) (hg0 : ∀ z ≤ 0, g z = 0)
    (hf_int : Integrable f) (hg_int : Integrable g) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).prod
      (volume.withDensity fun z ↦ ENNReal.ofReal (g z))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      volume.withDensity fun y ↦ ENNReal.ofReal (positiveConv f g y) := by
  classical
  let μf := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let μg := volume.withDensity fun z ↦ ENNReal.ofReal (g z)
  have hfin_f : IsFiniteMeasure μf := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hfin_g : IsFiniteMeasure μg := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    exact ENNReal.ofReal_lt_top⟩
  let K : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ u, ENNReal.ofReal (f u * g (y - u))
  have hK_meas : Measurable K :=
    (((hf_meas.comp measurable_snd).mul
      (hg_meas.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal).lintegral_prod_right'
  have hmap_K : ((μf.prod μg).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) = volume.withDensity K := by
    ext A hA
    have hL : ((μf.prod μg).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) A =
        ∫⁻ p, (if p.1 + p.2 ∈ A then (1 : ℝ≥0∞) else 0) ∂(μf.prod μg) := by
      rw [Measure.map_apply measurable_add hA, ← lintegral_indicator_one (measurable_add hA)]
      refine lintegral_congr fun p ↦ ?_
      rw [Set.indicator_apply, Pi.one_apply, Set.mem_preimage]
    have hR : (volume.withDensity K) A = ∫⁻ y, (if y ∈ A then K y else 0) := by
      rw [withDensity_apply _ hA, ← lintegral_indicator hA K]
      refine lintegral_congr fun y ↦ by rw [Set.indicator_apply]
    rw [hL, hR]
    have hprod : ∫⁻ p, (if p.1 + p.2 ∈ A then (1 : ℝ≥0∞) else 0) ∂(μf.prod μg) =
        ∫⁻ u, ENNReal.ofReal (f u) *
          ∫⁻ v, ENNReal.ofReal (g v) * (if u + v ∈ A then (1 : ℝ≥0∞) else 0) := by
      rw [lintegral_prod _ (Measurable.ite (measurable_add hA)
        measurable_const measurable_const).aemeasurable,
        lintegral_withDensity_eq_lintegral_mul _ hf_meas.ennreal_ofReal]
      · refine lintegral_congr fun u ↦ ?_
        change ENNReal.ofReal (f u) *
            (∫⁻ v, (if u + v ∈ A then (1 : ℝ≥0∞) else 0) ∂μg) =
          ENNReal.ofReal (f u) *
            ∫⁻ v, ENNReal.ofReal (g v) * (if u + v ∈ A then (1 : ℝ≥0∞) else 0)
        congr 1
        dsimp only [μg]
        rw [lintegral_withDensity_eq_lintegral_mul _ hg_meas.ennreal_ofReal]
        · rfl
        · exact Measurable.ite (hA.preimage (measurable_const.add measurable_id))
            measurable_const measurable_const
      · exact Measurable.lintegral_prod_right'
          (Measurable.ite (measurable_add hA) measurable_const measurable_const)
    have hinner : ∀ u : ℝ,
        ENNReal.ofReal (f u) *
          (∫⁻ v, ENNReal.ofReal (g v) * (if u + v ∈ A then (1 : ℝ≥0∞) else 0)) =
        ∫⁻ y, (if y ∈ A then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f u * g (y - u)) := by
      intro u
      let φ : ℝ → ℝ≥0∞ :=
        fun y ↦ ENNReal.ofReal (g (y - u)) * (if y ∈ A then (1 : ℝ≥0∞) else 0)
      have hφ_meas : Measurable φ :=
        ((hg_meas.comp (measurable_id.sub measurable_const)).ennreal_ofReal).mul
          (Measurable.ite hA measurable_const measurable_const)
      have htrans : (∫⁻ v, ENNReal.ofReal (g v) * (if u + v ∈ A then (1 : ℝ≥0∞) else 0)) =
          ∫⁻ y, φ y := by
        have h1 := lintegral_add_left_eq_self (μ := volume) φ u
        simpa [φ, add_sub_cancel_left] using h1
      rw [htrans, ← lintegral_const_mul _ hφ_meas]
      refine lintegral_congr fun y ↦ ?_
      dsimp only [φ]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (hf_nn u), mul_comm]
    rw [hprod]
    simp_rw [hinner]
    rw [lintegral_lintegral_swap
      ((Measurable.ite (measurable_snd hA) measurable_const measurable_const).mul
        (((hf_meas.comp measurable_fst).mul
          (hg_meas.comp (measurable_snd.sub measurable_fst))).ennreal_ofReal)).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A <;> simp [hy, K]
  have hK_lt_top : ∀ᵐ y ∂volume, K y < ⊤ := by
    refine ae_lt_top hK_meas ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmap_K]
    exact measure_ne_top _ _
  rw [hmap_K]
  refine withDensity_congr_ae ?_
  filter_upwards [hK_lt_top] with y hy_fin
  rcases le_or_gt y 0 with hy | hy
  · rw [positiveConv_of_nonpos hy, ENNReal.ofReal_zero]
    have hzero : ∀ u : ℝ, ENNReal.ofReal (f u * g (y - u)) = 0 := by
      intro u
      rcases le_or_gt u 0 with hu | hu
      · simp [hf0 u hu]
      · simp [hg0 (y - u) (by linarith)]
    simp [K, hzero]
  · have hsupp : ∀ u : ℝ, u ∉ Set.Ioc 0 y → ENNReal.ofReal (f u * g (y - u)) = 0 := by
      intro u hu
      rcases le_or_gt u 0 with hu0 | hu0
      · simp [hf0 u hu0]
      · have huy : y ≤ u := le_of_not_gt fun hyu ↦ hu ⟨hu0, hyu.le⟩
        simp [hg0 (y - u) (by linarith)]
    have hK_eq : K y = ∫⁻ u in Set.Ioc 0 y, ENNReal.ofReal (f u * g (y - u)) := by
      dsimp only [K]
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioc 0 y
      · simp [hu]
      · simp [hu, hsupp u hu]
    have hint_y : IntegrableOn (fun u ↦ f u * g (y - u)) (Set.Ioc 0 y) := by
      refine ⟨(hf_meas.mul
        (hg_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine (lintegral_congr_ae (.of_forall fun u ↦ ?_)).trans_lt (hK_eq ▸ hy_fin)
      rw [Real.eNorm_eq_ofReal (mul_nonneg (hf_nn u) (hg_nn (y - u)))]
    rw [hK_eq, positiveConv_of_pos hy, intervalIntegral.integral_of_le hy.le,
      ofReal_integral_eq_lintegral_ofReal hint_y
        (ae_of_all _ fun u ↦ mul_nonneg (hf_nn u) (hg_nn (y - u)))]

private lemma integrable_of_integral_Ioi_eq_one {f : ℝ → ℝ}
    (hf0 : ∀ z ≤ 0, f z = 0) (hf1 : ∫ z in Set.Ioi 0, f z = 1) :
    Integrable f := by
  have hint_on : IntegrableOn f (Set.Ioi 0) := by
    by_contra hnot
    exact zero_ne_one (integral_undef hnot ▸ hf1)
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.Ioi 0) fun z hz ↦ ?_).mp hint_on
  by_contra hle
  exact hz (hf0 z (not_lt.mp hle))

/-- Integrability of `iterPositiveConv f N` when `f` is a nonnegative probability density on
`(0, ∞)`. -/
theorem integrable_iterPositiveConv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ z, 0 ≤ f z) (hf0 : ∀ z ≤ 0, f z = 0) (hf1 : ∫ z in Set.Ioi 0, f z = 1) :
    ∀ N : ℕ, Integrable (iterPositiveConv f N)
  | 0 => integrable_zero _ _ _
  | 1 => integrable_of_integral_Ioi_eq_one hf0 hf1
  | n + 2 => by
    have hf_int := integrable_of_integral_Ioi_eq_one hf0 hf1
    have hprev_int := integrable_iterPositiveConv hf_meas hf_nn hf0 hf1 (n + 1)
    have hmap := map_add_withDensity_positiveConv
      (measurable_iterPositiveConv hf_meas (n + 1)) hf_meas
      (iterPositiveConv_nonneg hf_nn (n + 1)) hf_nn
      (fun x hx ↦ iterPositiveConv_of_nonpos hf0 (n + 1) hx) hf0
      hprev_int hf_int
    let μ1 := volume.withDensity fun x ↦ ENNReal.ofReal (iterPositiveConv f (n + 1) x)
    let μ2 := volume.withDensity fun z ↦ ENNReal.ofReal (f z)
    have hfin1 : IsFiniteMeasure μ1 := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hprev_int
          (ae_of_all _ (iterPositiveConv_nonneg hf_nn (n + 1)))]
      exact ENNReal.ofReal_lt_top⟩
    have hfin2 : IsFiniteMeasure μ2 := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
      exact ENNReal.ofReal_lt_top⟩
    have hfin_map : IsFiniteMeasure ((μ1.prod μ2).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
      Measure.isFiniteMeasure_map (μ1.prod μ2) (fun p : ℝ × ℝ ↦ p.1 + p.2)
    exact TauCeti.Probability.integrable_of_eq_withDensity hmap
      (measurable_iterPositiveConv hf_meas (n + 2)).aemeasurable
      (ae_of_all _ (iterPositiveConv_nonneg hf_nn (n + 2)))

/-- Probability pushforward law for the sum of `N` (`1 ≤ N`) mutually independent random variables
on `(Ω, P)` with common positive-half-line PDF `f`. -/
theorem hasLaw_sum_iterPositiveConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ z, 0 ≤ f z)
    (hf0 : ∀ z ≤ 0, f z = 0) (hf1 : ∫ z in Set.Ioi 0, f z = 1)
    {N : ℕ} (hN : 1 ≤ N) {Z : Fin N → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun Z P)
    (hZ : ∀ i, ProbabilityTheory.HasLaw (Z i)
      (volume.withDensity fun z ↦ ENNReal.ofReal (f z)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ i : Fin N, Z i ω)
      (volume.withDensity fun y ↦ ENNReal.ofReal (iterPositiveConv f N y)) P := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hfun : (fun ω ↦ ∑ i : Fin 1, Z i ω) = Z 0 := by
      ext ω
      simp
    rw [hfun, iterPositiveConv_one]
    exact hZ 0
  | succ m hm ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
    have hZ_ae : ∀ i : Fin (n + 2), AEMeasurable (Z i) P := fun i ↦ (hZ i).aemeasurable
    let Z' : Fin (n + 2) → Ω → ℝ := fun i ↦ (hZ_ae i).mk (Z i)
    have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦ (hZ_ae i).measurable_mk
    have hZ_eq : ∀ i, Z i =ᵐ[P] Z' i := fun i ↦ (hZ_ae i).ae_eq_mk
    have hind' : ProbabilityTheory.iIndepFun Z' P := hind.congr hZ_eq
    have hind_pre : ProbabilityTheory.iIndepFun (fun i : Fin (n + 1) ↦ Z (Fin.castSucc i)) P :=
      hind.precomp (Fin.castSucc_injective (n + 1))
    have ih_sum := ih hind_pre (fun i ↦ hZ (Fin.castSucc i))
    let S : Set (Fin (n + 2)) := Set.range Fin.castSucc
    let T : Set (Fin (n + 2)) := {Fin.last (n + 1)}
    have hST : Disjoint S T := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last i hi
    have hblock := TauCeti.Probability.indep_blockSigma_of_disjoint hind' hZ'_meas hST
    let A' : Ω → ℝ := fun ω ↦ ∑ i : Fin (n + 1), Z' (Fin.castSucc i) ω
    let B' : Ω → ℝ := Z' (Fin.last (n + 1))
    have hA'_meas_blk : Measurable[TauCeti.Probability.blockSigma Z' S] A' := by
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact TauCeti.Probability.measurable_blockSigma_of_mem ⟨i, rfl⟩
    have hB'_meas_blk : Measurable[TauCeti.Probability.blockSigma Z' T] B' :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := Z') (S := T) (Set.mem_singleton (Fin.last (n + 1)))
    have hind_AB' : ProbabilityTheory.IndepFun A' B' P := by
      rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      exact (ProbabilityTheory.Indep_iff _ _ _).mp hblock _ _ (hA'_meas_blk hs) (hB'_meas_blk ht)
    have hA_eq : (fun ω ↦ ∑ i : Fin (n + 1), Z (Fin.castSucc i) ω) =ᵐ[P] A' := by
      have hall := ae_all_iff.mpr fun i : Fin (n + 1) ↦ hZ_eq (Fin.castSucc i)
      filter_upwards [hall] with ω hω
      exact Finset.sum_congr rfl fun i _ ↦ hω i
    have hind_AB : ProbabilityTheory.IndepFun
        (fun ω ↦ ∑ i : Fin (n + 1), Z (Fin.castSucc i) ω) (Z (Fin.last (n + 1))) P :=
      hind_AB'.congr hA_eq.symm (hZ_eq (Fin.last (n + 1))).symm
    have hsum_eq : (fun ω ↦ ∑ i : Fin (n + 2), Z i ω) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
          (fun ω ↦ (∑ i : Fin (n + 1), Z (Fin.castSucc i) ω, Z (Fin.last (n + 1)) ω)) := by
      ext ω
      simp [Fin.sum_univ_castSucc]
    have hae_sum : AEMeasurable (fun ω ↦ ∑ i : Fin (n + 2), Z i ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hZ_ae i
    refine ⟨hae_sum, ?_⟩
    rw [hsum_eq, ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
      (ih_sum.aemeasurable.prodMk (hZ (Fin.last (n + 1))).aemeasurable),
      hind_AB.map_prod_eq_prod_map_map ih_sum.aemeasurable (hZ (Fin.last (n + 1))).aemeasurable,
      ih_sum.map_eq, (hZ (Fin.last (n + 1))).map_eq, iterPositiveConv_add_two]
    exact map_add_withDensity_positiveConv
      (measurable_iterPositiveConv hf_meas (n + 1)) hf_meas
      (iterPositiveConv_nonneg hf_nn (n + 1)) hf_nn
      (fun x hx ↦ iterPositiveConv_of_nonpos hf0 (n + 1) hx) hf0
      (integrable_iterPositiveConv hf_meas hf_nn hf0 hf1 (n + 1))
      (integrable_of_integral_Ioi_eq_one hf0 hf1)

/-- `HasPDF` corollary for the sum of `N` (`1 ≤ N`) i.i.d. positive random variables with PDF
`f`. -/
theorem hasPDF_sum_iterPositiveConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ z, 0 ≤ f z)
    (hf0 : ∀ z ≤ 0, f z = 0) (hf1 : ∫ z in Set.Ioi 0, f z = 1)
    {N : ℕ} (hN : 1 ≤ N) {Z : Fin N → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun Z P)
    (hZ : ∀ i, ProbabilityTheory.HasLaw (Z i)
      (volume.withDensity fun z ↦ ENNReal.ofReal (f z)) P) :
    MeasureTheory.HasPDF (fun ω ↦ ∑ i : Fin N, Z i ω) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_iterPositiveConv hf_meas N).ennreal_ofReal.aemeasurable
    (hasLaw_sum_iterPositiveConv hf_meas hf_nn hf0 hf1 hN hind hZ)

/-- Unit normalization of `iterPositiveConv f N` over `(0, ∞)` for `1 ≤ N`. -/
theorem integral_Ioi_iterPositiveConv_eq_one {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ z, 0 ≤ f z) (hf0 : ∀ z ≤ 0, f z = 0) (hf1 : ∫ z in Set.Ioi 0, f z = 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ y in Set.Ioi 0, iterPositiveConv f N y = 1 := by
  let μf : Measure ℝ := volume.withDensity fun z ↦ ENNReal.ofReal (f z)
  have hf_int := integrable_of_integral_Ioi_eq_one hf0 hf1
  have hprob_f : IsProbabilityMeasure μf := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
        (fun z hz ↦ hf0 z (not_lt.mp hz)), hf1, ENNReal.ofReal_one]⟩
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ μf
  let Z : Fin N → (Fin N → ℝ) → ℝ := fun i ω ↦ ω i
  have hind : ProbabilityTheory.iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hZ : ∀ i : Fin N, ProbabilityTheory.HasLaw (Z i) μf P :=
    fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μf) i).hasLaw
  have hlaw := hasLaw_sum_iterPositiveConv hf_meas hf_nn hf0 hf1 hN hind hZ
  have hintN := integrable_iterPositiveConv hf_meas hf_nn hf0 hf1 N
  have huniv : ENNReal.ofReal (∫ y, iterPositiveConv f N y) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hintN (ae_of_all _ (iterPositiveConv_nonneg hf_nn N)),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hall : ∫ y, iterPositiveConv f N y = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (iterPositiveConv_nonneg hf_nn N))
      zero_le_one).mp (huniv.trans ENNReal.ofReal_one.symm)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
    (fun y hy ↦ iterPositiveConv_of_nonpos hf0 N (not_lt.mp hy)), hall]

/-! ### Section 2: Parametric exponential tail bound and small-argument asymptotic -/

/-- Parametric Gamma-type exponential tail bound for `iterPositiveConv f N`: if `f` is measurable,
nonnegative, and satisfies `f z ≤ B * exp (-c * z)` on `(0, ∞)`, then for all `N ≥ 1` and `y > 0`,
`iterPositiveConv f N y ≤ B ^ N * y ^ (N - 1) / (N - 1)! * exp (-c * y)`. -/
theorem iterPositiveConv_le_gamma_tail {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ z, 0 ≤ f z) {B c : ℝ} (hB : 0 < B)
    (htail : ∀ z > 0, f z ≤ B * Real.exp (-c * z)) {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 < y) :
    iterPositiveConv f N y ≤
      B ^ N * y ^ (N - 1) / ((N - 1).factorial : ℝ) * Real.exp (-c * y) := by
  induction N, hN using Nat.le_induction generalizing y with
  | base => simpa [Nat.factorial_zero] using htail y hy
  | succ m hm ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have ih_pt : ∀ u > 0, iterPositiveConv f (n + 1) u ≤
        B ^ (n + 1) * u ^ n / (n.factorial : ℝ) * Real.exp (-c * u) :=
      fun u hu ↦ ih hu
    rw [show n + 2 - 1 = n + 1 by omega, iterPositiveConv_add_two, positiveConv_of_pos hy,
      intervalIntegral.integral_of_le hy.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    let g : ℝ → ℝ := fun u ↦
      (B ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-c * y)) * u ^ n
    have hg_int : IntegrableOn g (Set.Ioo 0 y) := by
      have h1 : IntegrableOn g (Set.Ioc 0 y) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
          (Continuous.intervalIntegrable (by continuity) 0 y)
      rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
    have hle_pt : ∀ u ∈ Set.Ioo 0 y,
        iterPositiveConv f (n + 1) u * f (y - u) ≤ g u := by
      intro u hu
      have hu0 : 0 < u := hu.1
      have hyu : 0 < y - u := sub_pos.mpr hu.2
      calc iterPositiveConv f (n + 1) u * f (y - u)
          ≤ (B ^ (n + 1) * u ^ n / (n.factorial : ℝ) * Real.exp (-c * u)) *
              (B * Real.exp (-c * (y - u))) :=
            mul_le_mul (ih_pt u hu0) (htail (y - u) hyu) (hf_nn _) (by positivity)
        _ = (B ^ (n + 1) * B) / (n.factorial : ℝ) *
              (Real.exp (-c * u) * Real.exp (-c * (y - u))) * u ^ n := by ring
        _ = g u := by
            dsimp only [g]
            rw [← pow_succ, ← Real.exp_add]
            congr 3
            ring
    have hf_int : IntegrableOn (fun u ↦ iterPositiveConv f (n + 1) u * f (y - u))
        (Set.Ioo 0 y) := by
      refine Integrable.mono' hg_int
        (((measurable_iterPositiveConv hf_meas (n + 1)).mul
          (hf_meas.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (iterPositiveConv_nonneg hf_nn (n + 1) u) (hf_nn (y - u)))]
      exact hle_pt u hu
    have hmono := setIntegral_mono_on hf_int hg_int measurableSet_Ioo hle_pt
    have heval : ∫ u in Set.Ioo 0 y, g u =
        B ^ (n + 2) * y ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (-c * y) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy.le]
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac_ne, hn1_ne]
    exact hmono.trans_eq heval

private lemma positiveConv_eq_integral_Ioo {g f : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    positiveConv g f y = y * ∫ t in Set.Ioo (0 : ℝ) 1, g (t * y) * f ((1 - t) * y) := by
  have hcomp := intervalIntegral.integral_comp_mul_right
    (fun u ↦ g u * f (y - u)) (a := (0 : ℝ)) (b := 1) hy.ne'
  simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
  have h1 : ∫ u in (0 : ℝ)..y, g u * f (y - u) =
      y * ∫ t in (0 : ℝ)..1, g (t * y) * f (y - t * y) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  rw [positiveConv_of_pos hy, h1, intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  have hsub : y - t * y = (1 - t) * y := by ring
  rw [hsub]

private lemma integral_Ioo_pow_mul_one_sub {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (2 * N - 1) * (1 - t) =
      1 / ((2 * (N : ℝ)) * (2 * (N : ℝ) + 1)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have heq : (fun t : ℝ ↦ t ^ (2 * N - 1) * (1 - t)) =
      fun t : ℝ ↦ t ^ (2 * N - 1) - t ^ (2 * N) := by
    ext t
    have hpow : t ^ (2 * N - 1) * t = t ^ (2 * N) := by
      rw [← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega]
    calc t ^ (2 * N - 1) * (1 - t) = t ^ (2 * N - 1) - t ^ (2 * N - 1) * t := by ring
      _ = t ^ (2 * N - 1) - t ^ (2 * N) := by rw [hpow]
  rw [heq, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by continuity) 0 1)
    (Continuous.intervalIntegrable (by continuity) 0 1),
    integral_pow, integral_pow, show 2 * N - 1 + 1 = 2 * N by omega,
    one_pow, one_pow, zero_pow (by omega), zero_pow (by omega)]
  have hsub : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h1 : (2 * (N : ℝ)) ≠ 0 := by positivity
  have h2 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  rw [hsub]
  push_cast
  field_simp [h1, h2]
  ring

private lemma gamma_two_mul_succ {N : ℕ} (hN : 1 ≤ N) :
    Real.Gamma (2 * ((N + 1 : ℕ) : ℝ)) =
      (2 * (N : ℝ)) * (2 * (N : ℝ) + 1) * Real.Gamma (2 * (N : ℝ)) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (2 * (N : ℝ)) ≠ 0 := by positivity
  have h2 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  have harg : (2 : ℝ) * ((N + 1 : ℕ) : ℝ) = (2 * (N : ℝ) + 1) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_add_one h2,
    show 2 * (N : ℝ) + 1 = 2 * (N : ℝ) + (1 : ℝ) from rfl,
    Real.Gamma_add_one h1]
  ring

private lemma mul_one_sub_log_pow_le (j : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u * (1 - Real.log u) ^ j ≤ (j : ℝ) ^ j := by
  rcases j with _ | k
  · simp [hu.2.le]
  · have hu0 : 0 < u := hu.1
    let s : ℝ := -Real.log u
    have hs0 : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hu0.le hu.2.le)
    have hj_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hj_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hstep : 1 + s ≤ ((k + 1 : ℕ) : ℝ) * Real.exp (s / ((k + 1 : ℕ) : ℝ)) := by
      have hexp := Real.add_one_le_exp (s / ((k + 1 : ℕ) : ℝ))
      have hmul := mul_le_mul_of_nonneg_left hexp hj_pos.le
      have hlin : 1 + s ≤ ((k + 1 : ℕ) : ℝ) * (s / ((k + 1 : ℕ) : ℝ) + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hj_pos.ne', mul_one]
        linarith
      exact hlin.trans hmul
    have hpow : (1 + s) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.exp s := by
      calc (1 + s) ^ (k + 1)
          ≤ (((k + 1 : ℕ) : ℝ) * Real.exp (s / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) hstep (k + 1)
        _ = ((k + 1 : ℕ) : ℝ) ^ (k + 1) * (Real.exp (s / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) :=
            mul_pow _ _ _
        _ = ((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.exp s := by
            rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hj_pos.ne']
    have hues : u * Real.exp s = 1 := by
      dsimp only [s]
      rw [Real.exp_neg, Real.exp_log hu0, mul_inv_cancel₀ hu0.ne']
    have h1s : 1 - Real.log u = 1 + s := by dsimp only [s]; ring
    rw [h1s]
    calc u * (1 + s) ^ (k + 1)
        ≤ u * (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.exp s) :=
          mul_le_mul_of_nonneg_left hpow hu0.le
      _ = ((k + 1 : ℕ) : ℝ) ^ (k + 1) * (u * Real.exp s) := by ring
      _ = ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by rw [hues, mul_one]

private lemma integrableOn_log_weight {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ (2 * N - 1) * (1 - t) * (1 - Real.log t) ^ N * (1 - Real.log (1 - t)))
      (Set.Ioo 0 1) := by
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    (by fun_prop : Measurable fun t : ℝ ↦
      t ^ (2 * N - 1) * (1 - t) * (1 - Real.log t) ^ N *
        (1 - Real.log (1 - t))).aestronglyMeasurable
    ((N : ℝ) ^ N) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1mt_mem : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht1, by linarith⟩
  have hlogt : 0 ≤ 1 - Real.log t := by linarith [Real.log_nonpos ht0.le ht.2.le]
  have hlog1t : 0 ≤ 1 - Real.log (1 - t) := by linarith [Real.log_nonpos ht1.le (by linarith)]
  have hnn : 0 ≤ t ^ (2 * N - 1) * (1 - t) * (1 - Real.log t) ^ N * (1 - Real.log (1 - t)) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hpow_split : t ^ (2 * N - 1) = t ^ (2 * N - 2) * t := by
    rw [← pow_succ, show 2 * N - 2 + 1 = 2 * N - 1 by omega]
  have htpow_le : t ^ (2 * N - 2) ≤ 1 := pow_le_one₀ ht0.le ht.2.le
  have hb1 := mul_one_sub_log_pow_le N ht
  have hb2 : (1 - t) * (1 - Real.log (1 - t)) ≤ 1 := by
    simpa using mul_one_sub_log_pow_le 1 h1mt_mem
  calc t ^ (2 * N - 1) * (1 - t) * (1 - Real.log t) ^ N * (1 - Real.log (1 - t))
      = t ^ (2 * N - 2) * (t * (1 - Real.log t) ^ N) *
          ((1 - t) * (1 - Real.log (1 - t))) := by rw [hpow_split]; ring
    _ ≤ 1 * (N : ℝ) ^ N * 1 :=
        mul_le_mul (mul_le_mul htpow_le hb1 (by positivity) zero_le_one)
          hb2 (by positivity) (by positivity)
    _ = (N : ℝ) ^ N := by ring

private lemma pow_add_sub_pow_le {N : ℕ} (hN : 1 ≤ N) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    (x + a) ^ N - x ^ N ≤ (N : ℝ) * a * (x + a) ^ (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have ih' : (x + a) ^ (n + 1) - x ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * a * (x + a) ^ n := by
      simpa using ih
    have hsplit : (x + a) ^ (n + 2) - x ^ (n + 2) =
        a * (x + a) ^ (n + 1) + ((x + a) ^ (n + 1) - x ^ (n + 1)) * x := by ring
    have hmul : ((x + a) ^ (n + 1) - x ^ (n + 1)) * x ≤
        ((n + 1 : ℕ) : ℝ) * a * (x + a) ^ n * (x + a) := by
      have h1 : ((x + a) ^ (n + 1) - x ^ (n + 1)) * x ≤
          ((n + 1 : ℕ) : ℝ) * a * (x + a) ^ n * x :=
        mul_le_mul_of_nonneg_right ih' hx
      have h2 : ((n + 1 : ℕ) : ℝ) * a * (x + a) ^ n * x ≤
          ((n + 1 : ℕ) : ℝ) * a * (x + a) ^ n * (x + a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h1.trans h2
    rw [hsplit]
    calc a * (x + a) ^ (n + 1) + ((x + a) ^ (n + 1) - x ^ (n + 1)) * x
        ≤ a * (x + a) ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a * (x + a) ^ n * (x + a) :=
          add_le_add le_rfl hmul
      _ = ((n + 2 : ℕ) : ℝ) * a * (x + a) ^ (n + 1) := by push_cast; ring

private lemma log_binomial_diff_bound {N : ℕ} (hN : 1 ≤ N) {x a b : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(x + a) ^ N * (x + b) - x ^ (N + 1)| ≤
      ((N : ℝ) + 1) * (1 + x) ^ N * (1 + a) ^ N * (1 + b) := by
  have hnonneg : 0 ≤ (x + a) ^ N * (x + b) - x ^ (N + 1) := by
    rw [sub_nonneg, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hx (by linarith) N) (by linarith) hx (by positivity)
  rw [abs_of_nonneg hnonneg,
    show (x + a) ^ N * (x + b) - x ^ (N + 1) =
      (x + a) ^ N * b + ((x + a) ^ N - x ^ N) * x by ring]
  have hxa : x + a ≤ (1 + x) * (1 + a) := by nlinarith
  have hp1 : (x + a) ^ N * b ≤ (1 + x) ^ N * (1 + a) ^ N * (1 + b) := by
    calc (x + a) ^ N * b
        ≤ ((1 + x) * (1 + a)) ^ N * (1 + b) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hxa N) (by linarith) hb (by positivity)
      _ = (1 + x) ^ N * (1 + a) ^ N * (1 + b) := by rw [mul_pow]
  have hp2 : ((x + a) ^ N - x ^ N) * x ≤ (N : ℝ) * (1 + x) ^ N * (1 + a) ^ N * (1 + b) := by
    have hdiff := pow_add_sub_pow_le hN hx ha
    have h1 : ((x + a) ^ N - x ^ N) * x ≤ (N : ℝ) * a * (x + a) ^ (N - 1) * x :=
      mul_le_mul_of_nonneg_right hdiff hx
    have h2 : (N : ℝ) * a * (x + a) ^ (N - 1) * x ≤
        (N : ℝ) * (1 + a) * ((1 + x) * (1 + a)) ^ (N - 1) * (1 + x) := by
      have ha1 : a ≤ 1 + a := by linarith
      have hx1 : x ≤ 1 + x := by linarith
      have hpow : (x + a) ^ (N - 1) ≤ ((1 + x) * (1 + a)) ^ (N - 1) :=
        pow_le_pow_left₀ (by positivity) hxa (N - 1)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by positivity))
        hpow (by positivity) (by positivity)) hx1 hx (by positivity)
    have h3 : (N : ℝ) * (1 + a) * ((1 + x) * (1 + a)) ^ (N - 1) * (1 + x) =
        (N : ℝ) * (1 + x) ^ N * (1 + a) ^ N := by
      rw [mul_pow]
      have hxN : (1 + x) ^ (N - 1) * (1 + x) = (1 + x) ^ N := by
        rw [← pow_succ, show N - 1 + 1 = N by omega]
      have haN : (1 + a) * (1 + a) ^ (N - 1) = (1 + a) ^ N := by
        rw [mul_comm, ← pow_succ, show N - 1 + 1 = N by omega]
      calc (N : ℝ) * (1 + a) * ((1 + x) ^ (N - 1) * (1 + a) ^ (N - 1)) * (1 + x)
          = (N : ℝ) * ((1 + x) ^ (N - 1) * (1 + x)) * ((1 + a) * (1 + a) ^ (N - 1)) := by ring
        _ = (N : ℝ) * (1 + x) ^ N * (1 + a) ^ N := by rw [hxN, haN]
    calc ((x + a) ^ N - x ^ N) * x
        ≤ (N : ℝ) * a * (x + a) ^ (N - 1) * x := h1
      _ ≤ (N : ℝ) * (1 + a) * ((1 + x) * (1 + a)) ^ (N - 1) * (1 + x) := h2
      _ = (N : ℝ) * (1 + x) ^ N * (1 + a) ^ N := h3
      _ ≤ (N : ℝ) * (1 + x) ^ N * (1 + a) ^ N * (1 + b) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  calc (x + a) ^ N * b + ((x + a) ^ N - x ^ N) * x
      ≤ (1 + x) ^ N * (1 + a) ^ N * (1 + b) +
          (N : ℝ) * (1 + x) ^ N * (1 + a) ^ N * (1 + b) := add_le_add hp1 hp2
    _ = ((N : ℝ) + 1) * (1 + x) ^ N * (1 + a) ^ N * (1 + b) := by ring

/-- Parametric small-argument `z (-log z)` expansion for `iterPositiveConv f N`: if `f` is Borel
measurable and satisfies `|f z - A * z * (-log z)| ≤ C₀ * z` on `(0, 1]` with `0 < A` and `0 < C₀`,
then for every `N ≥ 1` there exists `C > 0` such that on `(0, 1]`,
`|iterPositiveConv f N y - A ^ N / Gamma (2 * N) * y ^ (2 * N - 1) * (-log y) ^ N|
  ≤ C * y ^ (2 * N - 1) * (1 - log y) ^ (N - 1)`. -/
theorem exists_abs_iterPositiveConv_sub_le {f : ℝ → ℝ} (hf_meas : Measurable f)
    {A C₀ : ℝ} (hA : 0 < A) (hC₀ : 0 < C₀)
    (hf_approx : ∀ z ∈ Set.Ioc (0 : ℝ) 1, |f z - A * z * (-Real.log z)| ≤ C₀ * z)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C > 0, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |iterPositiveConv f N y -
          A ^ N / Real.Gamma (2 * (N : ℝ)) * y ^ (2 * N - 1) * (-Real.log y) ^ N| ≤
        C * y ^ (2 * N - 1) * (1 - Real.log y) ^ (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨C₀, hC₀, fun y hy ↦ ?_⟩
    have hg2 : Real.Gamma (2 * ((1 : ℕ) : ℝ)) = 1 := by simp
    simpa [hg2] using hf_approx y hy
  | succ k hk ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let m : ℕ := n + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
    obtain ⟨Cm, hCm_pos, ihm⟩ := ih
    let cm : ℝ := A ^ m / Real.Gamma (2 * (m : ℝ))
    have hgm_pos : 0 < Real.Gamma (2 * (m : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hcm_pos : 0 < cm := div_pos (pow_pos hA m) hgm_pos
    let W : ℝ → ℝ := fun t ↦
      t ^ (2 * m - 1) * (1 - t) * (1 - Real.log t) ^ m * (1 - Real.log (1 - t))
    have hW_int : IntegrableOn W (Set.Ioo 0 1) := integrableOn_log_weight hm
    have hW_int_nn : 0 ≤ ∫ t in Set.Ioo 0 1, W t := by
      refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
      have h1 : 0 ≤ 1 - Real.log t := by linarith [Real.log_nonpos ht.1.le ht.2.le]
      have h2 : 0 ≤ 1 - Real.log (1 - t) := by
        linarith [Real.log_nonpos (sub_pos.mpr ht.2).le (by linarith [ht.1])]
      have h3 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
      have h4 : 0 ≤ t := ht.1.le
      dsimp only [W]
      positivity
    let K : ℝ := Cm * (A + C₀) + cm * C₀ + cm * A * ((m : ℝ) + 1)
    have hK_pos : 0 < K := by positivity
    let Cnext : ℝ := K * (∫ t in Set.Ioo 0 1, W t) + 1
    refine ⟨Cnext, by positivity, fun y hy ↦ ?_⟩
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    let x : ℝ := -Real.log y
    have hx0 : 0 ≤ x := neg_nonneg.mpr (Real.log_nonpos hy0.le hy1)
    have h2next : 2 * (n + 2) - 1 = 2 * m + 1 := by omega
    have hsub_next : n + 2 - 1 = m := by omega
    rw [iterPositiveConv_add_two, positiveConv_eq_integral_Ioo hy0, h2next, hsub_next]
    let mainIntegrand : ℝ → ℝ := fun t ↦
      cm * A * y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) * x ^ (m + 1)
    have hmain_int : IntegrableOn mainIntegrand (Set.Ioo 0 1) := by
      have h1 : IntegrableOn mainIntegrand (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (Continuous.intervalIntegrable (by continuity) 0 1)
      rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
    have hmain_eval : ∫ t in Set.Ioo 0 1, mainIntegrand t =
        A ^ (n + 2) / Real.Gamma (2 * ((n + 2 : ℕ) : ℝ)) *
          y ^ (2 * m + 1) * (-Real.log y) ^ (n + 2) := by
      have heq_f : mainIntegrand = fun t ↦
          (cm * A * y ^ (2 * m + 1) * x ^ (m + 1)) * (t ^ (2 * m - 1) * (1 - t)) := by
        ext t; dsimp only [mainIntegrand]; ring
      rw [heq_f, integral_const_mul, integral_Ioo_pow_mul_one_sub hm]
      have hgm_next : Real.Gamma (2 * ((n + 2 : ℕ) : ℝ)) =
          (2 * (m : ℝ)) * (2 * (m : ℝ) + 1) * Real.Gamma (2 * (m : ℝ)) :=
        gamma_two_mul_succ hm
      have hm1 : (2 * (m : ℝ)) ≠ 0 := by positivity
      have hm2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have hm_eq : m + 1 = n + 2 := rfl
      rw [hgm_next, ← hm_eq]
      dsimp only [cm, x]
      rw [pow_succ A m]
      field_simp [hgm_pos.ne', hm1, hm2]
    let convIntegrand : ℝ → ℝ := fun t ↦
      y * (iterPositiveConv f m (t * y) * f ((1 - t) * y))
    have hpt_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |convIntegrand t - mainIntegrand t| ≤
          (K * y ^ (2 * m + 1) * (1 + x) ^ m) * W t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      let u : ℝ := t * y
      let v : ℝ := (1 - t) * y
      have hu_mem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos ht0 hy0,
        (mul_le_mul_of_nonneg_right ht.2.le hy0.le).trans (by linarith)⟩
      have ht1_le : 1 - t ≤ 1 := by linarith
      have hv_mem : v ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos ht1 hy0,
        (mul_le_mul_of_nonneg_right ht1_le hy0.le).trans (by linarith)⟩
      let a : ℝ := -Real.log t
      let b : ℝ := -Real.log (1 - t)
      have ha0 : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2.le)
      have hb0 : 0 ≤ b := neg_nonneg.mpr (Real.log_nonpos ht1.le (by linarith))
      have hlogu : -Real.log u = x + a := by
        dsimp only [u, x, a]
        rw [Real.log_mul ht0.ne' hy0.ne']
        ring
      have hlogv : -Real.log v = x + b := by
        dsimp only [v, x, b]
        rw [Real.log_mul ht1.ne' hy0.ne']
        ring
      have h1logu : 1 - Real.log u ≤ (1 + x) * (1 + a) := by
        have : 1 - Real.log u = 1 + (x + a) := by linarith [hlogu]
        rw [this]
        nlinarith
      have h1logv : 1 - Real.log v ≤ (1 + x) * (1 + b) := by
        have : 1 - Real.log v = 1 + (x + b) := by linarith [hlogv]
        rw [this]
        nlinarith
      let Mm_u : ℝ := cm * u ^ (2 * m - 1) * (-Real.log u) ^ m
      let M1_v : ℝ := A * v * (-Real.log v)
      let Em : ℝ := iterPositiveConv f m u - Mm_u
      let E1 : ℝ := f v - M1_v
      have hEm_le : |Em| ≤ Cm * u ^ (2 * m - 1) * ((1 + x) ^ (m - 1) * (1 + a) ^ (m - 1)) := by
        calc |Em|
            ≤ Cm * u ^ (2 * m - 1) * (1 - Real.log u) ^ (m - 1) := ihm u hu_mem
          _ ≤ Cm * u ^ (2 * m - 1) * ((1 + x) * (1 + a)) ^ (m - 1) := by
              gcongr
              linarith [Real.log_nonpos hu_mem.1.le hu_mem.2]
          _ = Cm * u ^ (2 * m - 1) * ((1 + x) ^ (m - 1) * (1 + a) ^ (m - 1)) := by
              rw [mul_pow (1 + x) (1 + a)]
      have hE1_le : |E1| ≤ C₀ * v := hf_approx v hv_mem
      have hfv_le : |f v| ≤ (A + C₀) * v * ((1 + x) * (1 + b)) := by
        have hf_eq : f v = M1_v + E1 := by dsimp only [E1]; ring
        have hM1_le : |M1_v| ≤ A * v * (1 - Real.log v) := by
          dsimp only [M1_v]
          have hlv : 0 ≤ -Real.log v := by linarith [hlogv]
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h1ge : 1 ≤ 1 - Real.log v := by linarith [hlogv]
        calc |f v|
            ≤ |M1_v| + |E1| := by rw [hf_eq]; exact abs_add_le _ _
          _ ≤ A * v * (1 - Real.log v) + C₀ * v * 1 :=
              add_le_add hM1_le (by rw [mul_one]; exact hE1_le)
          _ ≤ A * v * (1 - Real.log v) + C₀ * v * (1 - Real.log v) := by
              have hv0 : 0 ≤ v := hv_mem.1.le
              gcongr
          _ = (A + C₀) * v * (1 - Real.log v) := by ring
          _ ≤ (A + C₀) * v * ((1 + x) * (1 + b)) := by gcongr
      have hMm_le : |Mm_u| ≤ cm * u ^ (2 * m - 1) * ((1 + x) ^ m * (1 + a) ^ m) := by
        dsimp only [Mm_u]
        rw [hlogu, abs_of_nonneg (by positivity)]
        have hxa : x + a ≤ (1 + x) * (1 + a) := by nlinarith
        calc cm * u ^ (2 * m - 1) * (x + a) ^ m
            ≤ cm * u ^ (2 * m - 1) * ((1 + x) * (1 + a)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxa m) (by positivity)
          _ = cm * u ^ (2 * m - 1) * ((1 + x) ^ m * (1 + a) ^ m) := by
              rw [mul_pow (1 + x) (1 + a)]
      have huv_pow : y * u ^ (2 * m - 1) * v =
          y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) := by
        dsimp only [u, v]
        rw [mul_pow]
        have hy_pow : y * y ^ (2 * m - 1) * y = y ^ (2 * m + 1) := by
          calc y * y ^ (2 * m - 1) * y = y ^ (2 * m - 1) * y ^ 2 := by ring
            _ = y ^ (2 * m - 1 + 2) := (pow_add y (2 * m - 1) 2).symm
            _ = y ^ (2 * m + 1) := by rw [show 2 * m - 1 + 2 = 2 * m + 1 by omega]
        calc y * (t ^ (2 * m - 1) * y ^ (2 * m - 1)) * ((1 - t) * y)
            = (y * y ^ (2 * m - 1) * y) * (t ^ (2 * m - 1) * (1 - t)) := by ring
          _ = y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) := by rw [hy_pow]
      have hW_eq : t ^ (2 * m - 1) * (1 - t) * (1 + a) ^ m * (1 + b) = W t := by
        dsimp only [W, a, b]
        ring_nf
      have hdecomp : convIntegrand t - mainIntegrand t =
          y * (Em * f v) + y * (Mm_u * E1) + (y * (Mm_u * M1_v) - mainIntegrand t) := by
        dsimp only [convIntegrand, Em, E1]
        ring
      have hb_term1 : |y * (Em * f v)| ≤
          Cm * (A + C₀) * y ^ (2 * m + 1) * (1 + x) ^ m * W t := by
        rw [abs_mul, abs_mul, abs_of_pos hy0]
        have hx_m : (1 + x) ^ (m - 1) * (1 + x) = (1 + x) ^ m := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        have ha_le : (1 + a) ^ (m - 1) ≤ (1 + a) ^ m :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc y * (|Em| * |f v|)
            ≤ y * ((Cm * u ^ (2 * m - 1) * ((1 + x) ^ (m - 1) * (1 + a) ^ (m - 1))) *
                ((A + C₀) * v * ((1 + x) * (1 + b)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hEm_le hfv_le (abs_nonneg _) (by positivity)) hy0.le
          _ = Cm * (A + C₀) * (y * u ^ (2 * m - 1) * v) *
                ((1 + x) ^ (m - 1) * (1 + x)) * (1 + a) ^ (m - 1) * (1 + b) := by ring
          _ = Cm * (A + C₀) * y ^ (2 * m + 1) * (1 + x) ^ m *
                (t ^ (2 * m - 1) * (1 - t) * (1 + a) ^ (m - 1) * (1 + b)) := by
              rw [huv_pow, hx_m]; ring
          _ ≤ Cm * (A + C₀) * y ^ (2 * m + 1) * (1 + x) ^ m *
                (t ^ (2 * m - 1) * (1 - t) * (1 + a) ^ m * (1 + b)) := by gcongr
          _ = Cm * (A + C₀) * y ^ (2 * m + 1) * (1 + x) ^ m * W t := by rw [hW_eq]
      have hb_term2 : |y * (Mm_u * E1)| ≤
          cm * C₀ * y ^ (2 * m + 1) * (1 + x) ^ m * W t := by
        rw [abs_mul, abs_mul, abs_of_pos hy0]
        calc y * (|Mm_u| * |E1|)
            ≤ y * ((cm * u ^ (2 * m - 1) * ((1 + x) ^ m * (1 + a) ^ m)) * (C₀ * v)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hMm_le hE1_le (abs_nonneg _) (by positivity)) hy0.le
          _ = cm * C₀ * (y * u ^ (2 * m - 1) * v) * (1 + x) ^ m * (1 + a) ^ m := by ring
          _ = cm * C₀ * y ^ (2 * m + 1) * (1 + x) ^ m *
                (t ^ (2 * m - 1) * (1 - t) * (1 + a) ^ m * 1) := by rw [huv_pow]; ring
          _ ≤ cm * C₀ * y ^ (2 * m + 1) * (1 + x) ^ m *
                (t ^ (2 * m - 1) * (1 - t) * (1 + a) ^ m * (1 + b)) := by
              gcongr
              linarith
          _ = cm * C₀ * y ^ (2 * m + 1) * (1 + x) ^ m * W t := by rw [hW_eq]
      have hb_term3 : |y * (Mm_u * M1_v) - mainIntegrand t| ≤
          cm * A * ((m : ℝ) + 1) * y ^ (2 * m + 1) * (1 + x) ^ m * W t := by
        have hfac : y * (Mm_u * M1_v) - mainIntegrand t =
            cm * A * y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) *
              ((x + a) ^ m * (x + b) - x ^ (m + 1)) := by
          dsimp only [Mm_u, M1_v, mainIntegrand]
          rw [hlogu, hlogv]
          calc y * (cm * u ^ (2 * m - 1) * (x + a) ^ m * (A * v * (x + b))) -
                cm * A * y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) * x ^ (m + 1)
              = cm * A * (y * u ^ (2 * m - 1) * v) * ((x + a) ^ m * (x + b)) -
                cm * A * y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) * x ^ (m + 1) := by ring
            _ = cm * A * y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) *
                  ((x + a) ^ m * (x + b) - x ^ (m + 1)) := by rw [huv_pow]; ring
        rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
        calc cm * A * y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) *
              |(x + a) ^ m * (x + b) - x ^ (m + 1)|
            ≤ cm * A * y ^ (2 * m + 1) * (t ^ (2 * m - 1) * (1 - t)) *
                (((m : ℝ) + 1) * (1 + x) ^ m * (1 + a) ^ m * (1 + b)) :=
              mul_le_mul_of_nonneg_left (log_binomial_diff_bound hm hx0 ha0 hb0) (by positivity)
          _ = cm * A * ((m : ℝ) + 1) * y ^ (2 * m + 1) * (1 + x) ^ m *
                (t ^ (2 * m - 1) * (1 - t) * (1 + a) ^ m * (1 + b)) := by ring
          _ = cm * A * ((m : ℝ) + 1) * y ^ (2 * m + 1) * (1 + x) ^ m * W t := by rw [hW_eq]
      rw [hdecomp]
      calc |y * (Em * f v) + y * (Mm_u * E1) + (y * (Mm_u * M1_v) - mainIntegrand t)|
          ≤ |y * (Em * f v) + y * (Mm_u * E1)| +
              |y * (Mm_u * M1_v) - mainIntegrand t| := abs_add_le _ _
        _ ≤ |y * (Em * f v)| + |y * (Mm_u * E1)| +
              |y * (Mm_u * M1_v) - mainIntegrand t| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ Cm * (A + C₀) * y ^ (2 * m + 1) * (1 + x) ^ m * W t +
              cm * C₀ * y ^ (2 * m + 1) * (1 + x) ^ m * W t +
              cm * A * ((m : ℝ) + 1) * y ^ (2 * m + 1) * (1 + x) ^ m * W t :=
            add_le_add (add_le_add hb_term1 hb_term2) hb_term3
        _ = (K * y ^ (2 * m + 1) * (1 + x) ^ m) * W t := by dsimp only [K]; ring
    have hdiff_int : IntegrableOn (fun t ↦ convIntegrand t - mainIntegrand t) (Set.Ioo 0 1) := by
      refine Integrable.mono' (hW_int.const_mul (K * y ^ (2 * m + 1) * (1 + x) ^ m))
        (((measurable_const.mul
          (((measurable_iterPositiveConv hf_meas m).comp (measurable_id.mul_const y)).mul
            (hf_meas.comp ((measurable_const.sub measurable_id).mul_const y)))).sub
          (by fun_prop : Measurable mainIntegrand))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simpa [Real.norm_eq_abs] using hpt_bound t ht
    have hconv_int : IntegrableOn convIntegrand (Set.Ioo 0 1) :=
      (hdiff_int.add hmain_int).congr_fun
        (fun t _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioo
    have hint_y : y * ∫ t in Set.Ioo 0 1, iterPositiveConv f m (t * y) * f ((1 - t) * y) =
        ∫ t in Set.Ioo 0 1, convIntegrand t :=
      (integral_const_mul y _).symm
    rw [hint_y, ← hmain_eval, ← integral_sub hconv_int hmain_int]
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Ioo 0 1)) (fun t ↦ convIntegrand t - mainIntegrand t)
    simp_rw [Real.norm_eq_abs] at hnorm
    have hmono := setIntegral_mono_on hdiff_int.abs
      (hW_int.const_mul (K * y ^ (2 * m + 1) * (1 + x) ^ m)) measurableSet_Ioo hpt_bound
    have h1x : 1 + x = 1 - Real.log y := by dsimp only [x]; ring
    calc |∫ t in Set.Ioo 0 1, (convIntegrand t - mainIntegrand t)|
        ≤ ∫ t in Set.Ioo 0 1, (K * y ^ (2 * m + 1) * (1 + x) ^ m) * W t :=
          hnorm.trans hmono
      _ = (K * (∫ t in Set.Ioo 0 1, W t)) * y ^ (2 * m + 1) * (1 - Real.log y) ^ m := by
          rw [integral_const_mul, h1x]
          ring
      _ ≤ Cnext * y ^ (2 * m + 1) * (1 - Real.log y) ^ m := by
          have : 0 ≤ y ^ (2 * m + 1) * (1 - Real.log y) ^ m := by
            rw [← h1x]
            positivity
          dsimp only [Cnext]
          nlinarith

/-- Small-argument ratio asymptotic for `iterPositiveConv f N`: under the hypotheses of
`exists_abs_iterPositiveConv_sub_le`, for all `N ≥ 1`,
`iterPositiveConv f N y / (A ^ N / Gamma (2 * N) * y ^ (2 * N - 1) * (-log y) ^ N) → 1`
as `y → 0+`. -/
theorem tendsto_iterPositiveConv_div_nhdsGT_zero {f : ℝ → ℝ} (hf_meas : Measurable f)
    {A C₀ : ℝ} (hA : 0 < A) (hC₀ : 0 < C₀)
    (hf_approx : ∀ z ∈ Set.Ioc (0 : ℝ) 1, |f z - A * z * (-Real.log z)| ≤ C₀ * z)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun y ↦ iterPositiveConv f N y /
        (A ^ N / Real.Gamma (2 * (N : ℝ)) * y ^ (2 * N - 1) * (-Real.log y) ^ N))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iterPositiveConv_sub_le hf_meas hA hC₀ hf_approx hN
  let cN : ℝ := A ^ N / Real.Gamma (2 * (N : ℝ))
  have hcN : 0 < cN := div_pos (pow_pos hA N) (Real.Gamma_pos_of_pos (by positivity))
  have hneg_log : Tendsto (fun y : ℝ ↦ -Real.log y) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have h1_ratio : Tendsto (fun y : ℝ ↦ (1 - Real.log y) / (-Real.log y)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun y : ℝ ↦ 1 / (-Real.log y) + 1) (𝓝[>] 0) (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop hneg_log).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    have hlog_ne : Real.log y ≠ 0 := (Real.log_neg hy.1 hy.2).ne
    field_simp [hlog_ne]
    ring
  have herr : Tendsto
      (fun y : ℝ ↦ (C / cN) * ((1 - Real.log y) / (-Real.log y)) ^ (N - 1) / (-Real.log y))
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_const_nhds.mul (h1_ratio.pow (N - 1))).div_atTop hneg_log
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    Metric.tendsto_nhds.mp herr ε hε] with y hy1 hy2
  have hy_pos : 0 < y := hy1.1
  have hy_lt1 : y < 1 := hy1.2
  have hlog_pos : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy_pos hy_lt1)
  have hden_pos : 0 < cN * y ^ (2 * N - 1) * (-Real.log y) ^ N := by positivity
  change dist (iterPositiveConv f N y / (cN * y ^ (2 * N - 1) * (-Real.log y) ^ N)) 1 < ε
  rw [Real.dist_eq, show iterPositiveConv f N y /
      (cN * y ^ (2 * N - 1) * (-Real.log y) ^ N) - 1 =
    (iterPositiveConv f N y - cN * y ^ (2 * N - 1) * (-Real.log y) ^ N) /
      (cN * y ^ (2 * N - 1) * (-Real.log y) ^ N) by field_simp [hden_pos.ne'],
    abs_div, abs_of_pos hden_pos]
  have hle : |iterPositiveConv f N y - cN * y ^ (2 * N - 1) * (-Real.log y) ^ N| /
      (cN * y ^ (2 * N - 1) * (-Real.log y) ^ N) ≤
      (C / cN) * ((1 - Real.log y) / (-Real.log y)) ^ (N - 1) / (-Real.log y) := by
    have hpowN : (-Real.log y) ^ N = (-Real.log y) ^ (N - 1) * (-Real.log y) := by
      rw [← pow_succ, show N - 1 + 1 = N by omega]
    calc |iterPositiveConv f N y - cN * y ^ (2 * N - 1) * (-Real.log y) ^ N| /
          (cN * y ^ (2 * N - 1) * (-Real.log y) ^ N)
        ≤ (C * y ^ (2 * N - 1) * (1 - Real.log y) ^ (N - 1)) /
            (cN * y ^ (2 * N - 1) * (-Real.log y) ^ N) :=
          div_le_div_of_nonneg_right (hbound y ⟨hy_pos, hy_lt1.le⟩) hden_pos.le
      _ = (C / cN) * ((1 - Real.log y) / (-Real.log y)) ^ (N - 1) / (-Real.log y) := by
          rw [hpowN, div_pow]
          have hyp_ne : y ^ (2 * N - 1) ≠ 0 := pow_ne_zero _ hy_pos.ne'
          have hlp_ne : (-Real.log y) ^ (N - 1) ≠ 0 := pow_ne_zero _ hlog_pos.ne'
          field_simp [hcN.ne', hyp_ne, hlp_ne, hlog_pos.ne']
  have herr_nn : 0 ≤ (C / cN) * ((1 - Real.log y) / (-Real.log y)) ^ (N - 1) / (-Real.log y) := by
    have h1l : 0 ≤ 1 - Real.log y := by linarith
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at hy2
  exact hle.trans_lt hy2

end Papers.arxiv_2101_03162
