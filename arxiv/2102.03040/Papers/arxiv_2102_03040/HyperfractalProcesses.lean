module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Papers.arxiv_2102_03040.HyperfractalGrid

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hyperfractal Point Processes for Mobile Users and Fixed 5G NR Infrastructure

Stochastic point-process construction of the urban vehicular network and fixed gNB infrastructure
(`Section 2.2` and `Remark 2` of `arXiv:2102.03040v1`) on canonical `Measure` and
`TauCeti.Probability.IsPoissonRandomMeasure` carriers:

1. **Mobile users Poisson point process $\Phi$ (`Section 2.2.1`, Eq. `\label{eq:dens_mobiles}`)**:
   1-dimensional street intensity `mobileLineIntensity a p l = a * (p / 2) * ((1 - p) / 2) ^ l`,
   spatial intensity measure `mobileIntensityMeasure a p` on `EuclideanSpace ℝ (Fin 2)` with total
   mass `ENNReal.ofReal a`, and canonical Poisson point process `mobilePoissonLaw a p`.
2. **gNB auxiliary Poisson process $\Phi_r$ and support measure $\Xi$ (`Section 2.2.2`,
   Eq. `\label{eq:intersection}`, `Remark 2`)**: discrete intersection probability
   `intersectionProb p' h v = (p') ^ 2 * ((1 - p') / 2) ^ (h + v)`, Poisson mean
   `intersectionMean ρ p' h v = ρ * intersectionProb p' h v`, discrete intensity measure
   `gnbIntensityMeasure ρ p'` with total mass `ENNReal.ofReal ρ`, canonical Poisson process
   `gnbPoissonLaw ρ p'`, and simple support measure `gnbSupportMeasure`.
3. **Independent Bernoulli occupancy (`Remark 2`)**: proof from `IsPoissonRandomMeasure.voidProb_eq`
   and `IsPoissonRandomMeasure.iIndepFun_eval` that distinct intersections are independently
   occupied by a gNB with probability `1 - exp(-intersectionMean ρ p' h v)`.

## Main declarations

- `Papers.«arxiv-2102.03040».mobileLineIntensity`,
  `Papers.«arxiv-2102.03040».mobileStreetMeasure`,
  `Papers.«arxiv-2102.03040».mobileIntensityMeasure`,
  `Papers.«arxiv-2102.03040».mobilePoissonLaw`.
- `Papers.«arxiv-2102.03040».intersectionProb`,
  `Papers.«arxiv-2102.03040».intersectionMean`,
  `Papers.«arxiv-2102.03040».gnbIntensityMeasure`,
  `Papers.«arxiv-2102.03040».gnbPoissonLaw`,
  `Papers.«arxiv-2102.03040».gnbSupportMeasure`.
- `Papers.«arxiv-2102.03040».gnb_voidProb_eq`,
  `Papers.«arxiv-2102.03040».gnb_single_voidProb`,
  `Papers.«arxiv-2102.03040».gnb_single_occupancy_prob`,
  `Papers.«arxiv-2102.03040».gnb_void_indepFun_of_disjoint`,
  `Papers.«arxiv-2102.03040».gnb_void_inter_probReal`.

## Source correspondence

- `Section 2.2.1` (`lines 395–430`, Eq. `\label{eq:dens_mobiles}`): `mobileLineIntensity`,
  `mobileStreetMeasure`, `mobileIntensityMeasure`, `mobileIntensityMeasure_univ`,
  `isPoissonRandomMeasure_mobilePoissonLaw`.
- `Section 2.2.2` (`lines 473–496`, Eq. `\label{eq:intersection}`, `Remark 2`):
  `intersectionProb`, `intersectionMean`, `gnbIntensityMeasure`, `gnbIntensityMeasure_univ`,
  `isPoissonRandomMeasure_gnbPoissonLaw`, `gnbSupportMeasure`, `gnb_single_voidProb`,
  `gnb_single_occupancy_prob`, `gnb_void_indepFun_of_disjoint`.

## Formalization notes

- None. (Equation `(2)` in line 475 includes `ρ` in `p(h, v)` while lines 495, 544, and 552 write
  `ρ p(H, V)` with unit-normalized `p(H, V) = (p')^2 ((1 - p') / 2)^(H + V)`; we separate
  `intersectionProb p' h v` and `intersectionMean ρ p' h v = ρ * intersectionProb p' h v` cleanly.)
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open Function MeasureTheory ProbabilityTheory Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Mobile users hyperfractal intensity and Poisson point process -/

section MobileProcess

/-- 1-dimensional mobile node intensity `a * (p / 2) * ((1 - p) / 2) ^ l` on each street of
level `l`. -/
noncomputable def mobileLineIntensity (a p : ℝ) (l : ℕ) : ℝ :=
  a * (p / 2) * ((1 - p) / 2) ^ l

/-- Function-level unfolding equation for `mobileLineIntensity`. -/
theorem mobileLineIntensity_def :
    mobileLineIntensity = fun (a p : ℝ) (l : ℕ) ↦ a * (p / 2) * ((1 - p) / 2) ^ l := rfl

/-- Pointwise evaluation of `mobileLineIntensity`. -/
@[simp, grind =]
theorem mobileLineIntensity_apply (a p : ℝ) (l : ℕ) :
    mobileLineIntensity a p l = a * (p / 2) * ((1 - p) / 2) ^ l := rfl

/-- Nonnegativity of `mobileLineIntensity a p l` for `0 ≤ a` and `0 ≤ p ≤ 1`. -/
theorem mobileLineIntensity_nonneg {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℕ) :
    0 ≤ mobileLineIntensity a p l := by
  rw [mobileLineIntensity_apply]
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Intensity measure of mobile users along the single unit street segment `(l, dir, k)`. -/
noncomputable def mobileStreetMeasure (a p : ℝ) (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (mobileLineIntensity a p l) •
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).map (streetPoint l dir k)

/-- Function-level unfolding equation for `mobileStreetMeasure`. -/
theorem mobileStreetMeasure_def :
    mobileStreetMeasure = fun (a p : ℝ) (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) ↦
      ENNReal.ofReal (mobileLineIntensity a p l) •
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).map (streetPoint l dir k) := rfl

/-- Total mass of `mobileStreetMeasure a p l dir k`. -/
@[simp]
theorem mobileStreetMeasure_univ (a p : ℝ) (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    mobileStreetMeasure a p l dir k univ = ENNReal.ofReal (mobileLineIntensity a p l) := by
  rw [mobileStreetMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_streetPoint l dir k) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one]

/-- Integration against `mobileStreetMeasure a p l dir k` reduces to a 1D integral on `[0, 1]`
for measurable `f`. -/
theorem integral_mobileStreetMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (a p : ℝ) (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l))
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Measurable f) :
    ∫ x, f x ∂mobileStreetMeasure a p l dir k =
      (ENNReal.ofReal (mobileLineIntensity a p l)).toReal •
        ∫ t in Icc (0 : ℝ) 1, f (streetPoint l dir k t) := by
  rw [mobileStreetMeasure, integral_smul_measure]
  congr 1
  exact integral_map (measurable_streetPoint l dir k).aemeasurable hf.aestronglyMeasurable

/-- Total spatial intensity measure `Λ_Φ` of mobile users on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mobileIntensityMeasure (a p : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum fun s : (l : ℕ) × StreetDir × Fin (2 ^ l) ↦
    mobileStreetMeasure a p s.1 s.2.1 s.2.2

/-- Function-level unfolding equation for `mobileIntensityMeasure`. -/
theorem mobileIntensityMeasure_def :
    mobileIntensityMeasure = fun a p : ℝ ↦
      Measure.sum fun s : (l : ℕ) × StreetDir × Fin (2 ^ l) ↦
        mobileStreetMeasure a p s.1 s.2.1 s.2.2 := rfl

private lemma tsum_level_mobileIntensity {a p : ℝ} (_ha : 0 ≤ a) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' l : ℕ, (2 ^ (l + 1) : ℝ) * mobileLineIntensity a p l) = a := by
  have hterm : (fun l : ℕ ↦ (2 ^ (l + 1) : ℝ) * mobileLineIntensity a p l) =
      fun l : ℕ ↦ (a * p) * (1 - p) ^ l := by
    ext l
    rw [mobileLineIntensity_apply, div_pow, pow_succ']
    field_simp
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)]
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1 : 1 - (1 - p) = p := by ring
  rw [h1]
  field_simp

/-- Total expected mobile users under `mobileIntensityMeasure a p` equals `ENNReal.ofReal a`
for `0 ≤ a` and `0 < p ≤ 1`. -/
theorem mobileIntensityMeasure_univ {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    mobileIntensityMeasure a p univ = ENNReal.ofReal a := by
  rw [mobileIntensityMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [mobileStreetMeasure_univ]
  rw [tsum_sigma']
  have hlevel : ∀ l : ℕ,
      (∑' _p_idx : StreetDir × Fin (2 ^ l), ENNReal.ofReal (mobileLineIntensity a p l)) =
        ENNReal.ofReal ((2 ^ (l + 1) : ℝ) * mobileLineIntensity a p l) := by
    intro l
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      card_streetDir, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [pow_succ']
  simp_rw [hlevel]
  have hsum_real : Summable fun l : ℕ ↦ (2 ^ (l + 1) : ℝ) * mobileLineIntensity a p l := by
    have hterm : (fun l : ℕ ↦ (2 ^ (l + 1) : ℝ) * mobileLineIntensity a p l) =
        fun l : ℕ ↦ (a * p) * (1 - p) ^ l := by
      ext l
      rw [mobileLineIntensity_apply, div_pow, pow_succ']
      field_simp
    rw [hterm]
    exact (summable_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun l ↦ mul_nonneg (by positivity) (mobileLineIntensity_nonneg ha hp0.le hp1 l)) hsum_real,
    tsum_level_mobileIntensity ha hp0 hp1]

/-- `mobileIntensityMeasure a p` is concentrated on `hyperfractalSupport`. -/
theorem mobileIntensityMeasure_compl_support_eq_zero (a p : ℝ) :
    mobileIntensityMeasure a p hyperfractalSupportᶜ = 0 := by
  rw [mobileIntensityMeasure, Measure.sum_apply _ measurableSet_hyperfractalSupport.compl,
    tsum_eq_zero_iff]
  rintro ⟨l, dir, k⟩
  rw [mobileStreetMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_streetPoint l dir k) measurableSet_hyperfractalSupport.compl]
  have hdisj : Disjoint (streetPoint l dir k ⁻¹' hyperfractalSupportᶜ) (Icc (0 : ℝ) 1) := by
    rw [Set.disjoint_left]
    intro t ht ht_icc
    apply ht
    exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨dir, mem_iUnion.mpr ⟨k, t, ht_icc, rfl⟩⟩⟩
  rw [Measure.restrict_apply
    (measurable_streetPoint l dir k measurableSet_hyperfractalSupport.compl),
    hdisj.inter_eq, measure_empty, mul_zero]

/-- `mobileIntensityMeasure a p` is sigma-finite whenever `0 ≤ a` and `0 ≤ p ≤ 1`. -/
theorem sigmaFinite_mobileIntensityMeasure {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    SigmaFinite (mobileIntensityMeasure a p) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hzero : mobileIntensityMeasure a 0 = 0 := by
      ext s hs
      rw [mobileIntensityMeasure, Measure.sum_apply _ hs]
      simp [mobileStreetMeasure]
    rw [hzero]
    infer_instance
  · let _ : IsFiniteMeasure (mobileIntensityMeasure a p) :=
      ⟨by rw [mobileIntensityMeasure_univ ha hp_pos hp1]; exact ENNReal.ofReal_lt_top⟩
    infer_instance

/-- Canonical Poisson point process law `mobilePoissonLaw a p` for mobile users. -/
noncomputable def mobilePoissonLaw (a p : ℝ) :
    Measure (Measure (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if h : SigmaFinite (mobileIntensityMeasure a p) then
    @Measure.poissonLaw _ _ (mobileIntensityMeasure a p) h
  else
    Measure.dirac 0

/-- Under `0 ≤ a` and `0 ≤ p ≤ 1`, `mobilePoissonLaw a p` equals
`(mobileIntensityMeasure a p).poissonLaw`. -/
theorem mobilePoissonLaw_eq_poissonLaw {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mobilePoissonLaw a p =
      @Measure.poissonLaw _ _ (mobileIntensityMeasure a p)
        (sigmaFinite_mobileIntensityMeasure ha hp0 hp1) := by
  simp [mobilePoissonLaw, sigmaFinite_mobileIntensityMeasure ha hp0 hp1]

/-- Under `0 ≤ a` and `0 ≤ p ≤ 1`, the coordinate identity map on `mobilePoissonLaw a p` is a
`TauCeti.Probability.IsPoissonRandomMeasure` with intensity `mobileIntensityMeasure a p`. -/
theorem isPoissonRandomMeasure_mobilePoissonLaw {a p : ℝ}
    (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPoissonRandomMeasure (mobilePoissonLaw a p) id (mobileIntensityMeasure a p) := by
  let _ : SigmaFinite (mobileIntensityMeasure a p) :=
    sigmaFinite_mobileIntensityMeasure ha hp0 hp1
  rw [mobilePoissonLaw_eq_poissonLaw ha hp0 hp1]
  exact isPoissonRandomMeasure_poissonLaw (mobileIntensityMeasure a p)

/-- `mobilePoissonLaw a p` is a probability measure whenever `0 ≤ a` and `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_mobilePoissonLaw {a p : ℝ}
    (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (mobilePoissonLaw a p) :=
  (isPoissonRandomMeasure_mobilePoissonLaw ha hp0 hp1).isProbabilityMeasure

end MobileProcess

/-! ### 2. gNB auxiliary Poisson process `Φ_r` and support measure `Ξ` -/

section GNBProcess

/-- Normalized intersection probability `(p') ^ 2 * ((1 - p') / 2) ^ (h + v)` at level `(h, v)`. -/
noncomputable def intersectionProb (p' : ℝ) (h v : ℕ) : ℝ :=
  (p') ^ 2 * ((1 - p') / 2) ^ (h + v)

/-- Function-level unfolding equation for `intersectionProb`. -/
theorem intersectionProb_def :
    intersectionProb = fun (p' : ℝ) (h v : ℕ) ↦ (p') ^ 2 * ((1 - p') / 2) ^ (h + v) := rfl

/-- Pointwise evaluation of `intersectionProb`. -/
@[simp, grind =]
theorem intersectionProb_apply (p' : ℝ) (h v : ℕ) :
    intersectionProb p' h v = (p') ^ 2 * ((1 - p') / 2) ^ (h + v) := rfl

/-- Nonnegativity of `intersectionProb p' h v` for `p' ≤ 1`. -/
theorem intersectionProb_nonneg {p' : ℝ} (hp'1 : p' ≤ 1) (h v : ℕ) :
    0 ≤ intersectionProb p' h v := by
  rw [intersectionProb_apply]
  have hq' : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1
  positivity

/-- Discrete Poisson mean `ρ * intersectionProb p' h v` of `Φ_r` at level `(h, v)`. -/
noncomputable def intersectionMean (ρ p' : ℝ) (h v : ℕ) : ℝ :=
  ρ * intersectionProb p' h v

/-- Function-level unfolding equation for `intersectionMean`. -/
theorem intersectionMean_def :
    intersectionMean = fun (ρ p' : ℝ) (h v : ℕ) ↦ ρ * intersectionProb p' h v := rfl

/-- Pointwise evaluation of `intersectionMean`. -/
@[simp, grind =]
theorem intersectionMean_apply (ρ p' : ℝ) (h v : ℕ) :
    intersectionMean ρ p' h v = ρ * intersectionProb p' h v := rfl

/-- Nonnegativity of `intersectionMean ρ p' h v` for `0 ≤ ρ` and `p' ≤ 1`. -/
theorem intersectionMean_nonneg {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'1 : p' ≤ 1) (h v : ℕ) :
    0 ≤ intersectionMean ρ p' h v :=
  mul_nonneg hρ (intersectionProb_nonneg hp'1 h v)

/-- Index type `(h, v, i, j)` enumerating all dyadic intersections `intersectionPoint h v i j`. -/
abbrev IntersectionIdx : Type :=
  (h : ℕ) × (v : ℕ) × Fin (2 ^ v) × Fin (2 ^ h)

/-- Point evaluation of `IntersectionIdx`. -/
noncomputable def intersectionOfIdx (q : IntersectionIdx) : EuclideanSpace ℝ (Fin 2) :=
  intersectionPoint q.1 q.2.1 q.2.2.1 q.2.2.2

/-- Function-level unfolding equation for `intersectionOfIdx`. -/
theorem intersectionOfIdx_def :
    intersectionOfIdx = fun q : IntersectionIdx ↦
      intersectionPoint q.1 q.2.1 q.2.2.1 q.2.2.2 := rfl

/-- Pointwise evaluation of `intersectionOfIdx`. -/
@[simp, grind =]
theorem intersectionOfIdx_apply (q : IntersectionIdx) :
    intersectionOfIdx q = intersectionPoint q.1 q.2.1 q.2.2.1 q.2.2.2 := rfl

/-- Injectivity of `intersectionOfIdx`. -/
theorem intersectionOfIdx_injective : Function.Injective intersectionOfIdx :=
  intersectionPoint_injective

/-- Auxiliary Poisson intensity measure `Λ_{Φ_r}` supported on `hyperfractalIntersections`. -/
noncomputable def gnbIntensityMeasure (ρ p' : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum fun q : IntersectionIdx ↦
    ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1) • Measure.dirac (intersectionOfIdx q)

/-- Function-level unfolding equation for `gnbIntensityMeasure`. -/
theorem gnbIntensityMeasure_def :
    gnbIntensityMeasure = fun ρ p' : ℝ ↦
      Measure.sum fun q : IntersectionIdx ↦
        ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1) •
          Measure.dirac (intersectionOfIdx q) := rfl

/-- Mass assigned by `gnbIntensityMeasure ρ p'` to any measurable set `A`. -/
theorem gnbIntensityMeasure_apply (ρ p' : ℝ) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) :
    gnbIntensityMeasure ρ p' A =
      ∑' q : IntersectionIdx,
        A.indicator (fun _ ↦ ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1))
          (intersectionOfIdx q) := by
  rw [gnbIntensityMeasure, Measure.sum_apply _ hA]
  refine tsum_congr fun q ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  by_cases hmem : intersectionOfIdx q ∈ A
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

/-- Single-intersection mass under `gnbIntensityMeasure ρ p'`. -/
theorem gnbIntensityMeasure_singleton (ρ p' : ℝ) (q : IntersectionIdx) :
    gnbIntensityMeasure ρ p' {intersectionOfIdx q} =
      ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1) := by
  rw [gnbIntensityMeasure_apply ρ p' (measurableSet_singleton _)]
  refine (tsum_eq_single q fun q' hq' ↦ ?_).trans
    (Set.indicator_of_mem (mem_singleton _) _)
  have hne : intersectionOfIdx q' ∉ ({intersectionOfIdx q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun h ↦ hq' (intersectionOfIdx_injective (mem_singleton_iff.mp h))
  exact Set.indicator_of_notMem hne _

private lemma summable_intersectionMean_grid {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦ (2 ^ (p.1 + p.2) : ℝ) * intersectionMean ρ p' p.1 p.2) ∧
      (∑' p : ℕ × ℕ, (2 ^ (p.1 + p.2) : ℝ) * intersectionMean ρ p' p.1 p.2) = ρ := by
  have hq'0 : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1
  have hq'1 : 1 - p' < 1 := sub_lt_self 1 hp'0
  have heq : (fun p : ℕ × ℕ ↦ (2 ^ (p.1 + p.2) : ℝ) * intersectionMean ρ p' p.1 p.2) =
      fun p : ℕ × ℕ ↦ (ρ * p' * (1 - p') ^ p.1) * (p' * (1 - p') ^ p.2) := by
    ext ⟨h, v⟩
    rw [intersectionMean_apply, intersectionProb_apply, div_pow, pow_add, pow_add]
    field_simp
  rw [heq]
  have hs1 : Summable fun h : ℕ ↦ ρ * p' * (1 - p') ^ h :=
    (summable_geometric_of_lt_one hq'0 hq'1).mul_left _
  have hs2 : Summable fun v : ℕ ↦ p' * (1 - p') ^ v :=
    (summable_geometric_of_lt_one hq'0 hq'1).mul_left _
  have hprod : Summable fun p : ℕ × ℕ ↦
      (ρ * p' * (1 - p') ^ p.1) * (p' * (1 - p') ^ p.2) :=
    hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine ⟨hprod, ?_⟩
  rw [hprod.tsum_prod' fun h ↦ hs2.mul_left (ρ * p' * (1 - p') ^ h)]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hq'0 hq'1]
  have hp'_ne : p' ≠ 0 := hp'0.ne'
  have h1 : 1 - (1 - p') = p' := by ring
  rw [h1]
  field_simp

/-- Total expected points of `Φ_r` equals `ENNReal.ofReal ρ` for `0 ≤ ρ` and `0 < p' ≤ 1`. -/
theorem gnbIntensityMeasure_univ {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' ≤ 1) :
    gnbIntensityMeasure ρ p' univ = ENNReal.ofReal ρ := by
  rw [gnbIntensityMeasure_apply ρ p' MeasurableSet.univ]
  simp only [indicator_univ]
  rw [tsum_sigma']
  have hinner1 : ∀ h : ℕ,
      (∑' q : (v : ℕ) × Fin (2 ^ v) × Fin (2 ^ h), ENNReal.ofReal (intersectionMean ρ p' h q.1)) =
        ∑' v : ℕ, ENNReal.ofReal ((2 ^ (h + v) : ℝ) * intersectionMean ρ p' h v) := by
    intro h
    rw [tsum_sigma']
    refine tsum_congr fun v ↦ ?_
    change (∑' _ : Fin (2 ^ v) × Fin (2 ^ h), ENNReal.ofReal (intersectionMean ρ p' h v)) = _
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [pow_add, mul_comm (2 ^ v : ℝ) (2 ^ h : ℝ)]
  simp_rw [hinner1]
  rw [← tsum_prod' (f := fun p : ℕ × ℕ ↦
    ENNReal.ofReal ((2 ^ (p.1 + p.2) : ℝ) * intersectionMean ρ p' p.1 p.2))]
  obtain ⟨hsum, hval⟩ := summable_intersectionMean_grid hρ hp'0 hp'1
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun ⟨h, v⟩ ↦ mul_nonneg (by positivity) (intersectionMean_nonneg hρ hp'1 h v)) hsum, hval]

/-- `gnbIntensityMeasure ρ p'` is sigma-finite for `0 ≤ ρ` and `0 ≤ p' ≤ 1`. -/
theorem sigmaFinite_gnbIntensityMeasure {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    SigmaFinite (gnbIntensityMeasure ρ p') := by
  rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
  · have hzero : gnbIntensityMeasure ρ 0 = 0 := by
      ext s hs
      rw [gnbIntensityMeasure_apply ρ 0 hs]
      simp
    rw [hzero]
    infer_instance
  · let _ : IsFiniteMeasure (gnbIntensityMeasure ρ p') :=
      ⟨by rw [gnbIntensityMeasure_univ hρ hp'_pos hp'1]; exact ENNReal.ofReal_lt_top⟩
    infer_instance

/-- Canonical law `gnbPoissonLaw ρ p'` of the auxiliary gNB Poisson point process `Φ_r`. -/
noncomputable def gnbPoissonLaw (ρ p' : ℝ) :
    Measure (Measure (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if h : SigmaFinite (gnbIntensityMeasure ρ p') then
    @Measure.poissonLaw _ _ (gnbIntensityMeasure ρ p') h
  else
    Measure.dirac 0

/-- Under `0 ≤ ρ` and `0 ≤ p' ≤ 1`, `gnbPoissonLaw ρ p'` equals
`(gnbIntensityMeasure ρ p').poissonLaw`. -/
theorem gnbPoissonLaw_eq_poissonLaw {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    gnbPoissonLaw ρ p' =
      @Measure.poissonLaw _ _ (gnbIntensityMeasure ρ p')
        (sigmaFinite_gnbIntensityMeasure hρ hp'0 hp'1) := by
  simp [gnbPoissonLaw, sigmaFinite_gnbIntensityMeasure hρ hp'0 hp'1]

/-- Under `0 ≤ ρ` and `0 ≤ p' ≤ 1`, the coordinate identity map on `gnbPoissonLaw ρ p'` is a
`TauCeti.Probability.IsPoissonRandomMeasure` with intensity `gnbIntensityMeasure ρ p'`. -/
theorem isPoissonRandomMeasure_gnbPoissonLaw {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    IsPoissonRandomMeasure (gnbPoissonLaw ρ p') id (gnbIntensityMeasure ρ p') := by
  let _ : SigmaFinite (gnbIntensityMeasure ρ p') :=
    sigmaFinite_gnbIntensityMeasure hρ hp'0 hp'1
  rw [gnbPoissonLaw_eq_poissonLaw hρ hp'0 hp'1]
  exact isPoissonRandomMeasure_poissonLaw (gnbIntensityMeasure ρ p')

/-- `gnbPoissonLaw ρ p'` is a probability measure whenever `0 ≤ ρ` and `0 ≤ p' ≤ 1`. -/
theorem isProbabilityMeasure_gnbPoissonLaw {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
  (isPoissonRandomMeasure_gnbPoissonLaw hρ hp'0 hp'1).isProbabilityMeasure

/-- Simple gNB support measure `Ξ` induced by an auxiliary configuration `ω`: places mass `1`
at every street intersection where `ω` has at least one point. -/
noncomputable def gnbSupportMeasure (ω : Measure (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum fun q : IntersectionIdx ↦
    if 1 ≤ ω {intersectionOfIdx q} then Measure.dirac (intersectionOfIdx q) else 0

/-- Function-level unfolding equation for `gnbSupportMeasure`. -/
theorem gnbSupportMeasure_def :
    gnbSupportMeasure = fun ω : Measure (EuclideanSpace ℝ (Fin 2)) ↦
      Measure.sum fun q : IntersectionIdx ↦
        if 1 ≤ ω {intersectionOfIdx q} then Measure.dirac (intersectionOfIdx q) else 0 := rfl

/-- Measurability of `ω ↦ gnbSupportMeasure ω A` for any measurable set `A`. -/
@[fun_prop]
theorem measurable_gnbSupportMeasure_apply {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) :
    Measurable fun ω : Measure (EuclideanSpace ℝ (Fin 2)) ↦ gnbSupportMeasure ω A := by
  have heq : (fun ω : Measure (EuclideanSpace ℝ (Fin 2)) ↦ gnbSupportMeasure ω A) =
      fun ω ↦ ∑' q : IntersectionIdx,
        if 1 ≤ ω {intersectionOfIdx q} then
          A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (intersectionOfIdx q)
        else 0 := by
    ext ω
    rw [gnbSupportMeasure, Measure.sum_apply _ hA]
    refine tsum_congr fun q ↦ ?_
    split_ifs with h1
    · rw [Measure.dirac_apply' _ hA]
    · simp
  rw [heq]
  refine Measurable.tsum fun q ↦ ?_
  have hm : MeasurableSet {ω : Measure (EuclideanSpace ℝ (Fin 2)) | 1 ≤ ω {intersectionOfIdx q}} :=
    measurableSet_le measurable_const (Measure.measurable_coe (measurableSet_singleton _))
  exact Measurable.ite hm measurable_const measurable_const

private lemma gnbSupportMeasure_singleton_eq (ω : Measure (EuclideanSpace ℝ (Fin 2)))
    (q : IntersectionIdx) :
    gnbSupportMeasure ω {intersectionOfIdx q} =
      if 1 ≤ ω {intersectionOfIdx q} then 1 else 0 := by
  rw [gnbSupportMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
  refine (tsum_eq_single q fun q' hq' ↦ ?_).trans ?_
  · have hne : intersectionOfIdx q' ∉ ({intersectionOfIdx q} : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun h ↦ hq' (intersectionOfIdx_injective (mem_singleton_iff.mp h))
    split_ifs
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem hne]
    · simp
  · split_ifs
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (mem_singleton _), Pi.one_apply]
    · simp

private lemma ae_gnbSupportMeasure_eq_zero_iff {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : A ⊆ hyperfractalIntersections) :
    ∀ᵐ ω ∂gnbPoissonLaw ρ p', gnbSupportMeasure ω A = 0 ↔ ω A = 0 := by
  have hprm := isPoissonRandomMeasure_gnbPoissonLaw hρ hp'0 hp'1
  have hfin : ∀ q : IntersectionIdx,
      gnbIntensityMeasure ρ p' {intersectionOfIdx q} < ∞ := fun q ↦ by
    rw [gnbIntensityMeasure_singleton]
    exact ENNReal.ofReal_lt_top
  have hae_nat : ∀ᵐ ω ∂gnbPoissonLaw ρ p', ∀ q : IntersectionIdx,
      ∃ n : ℕ, ω {intersectionOfIdx q} = (n : ℝ≥0∞) :=
    ae_all_iff.mpr fun q ↦ hprm.ae_exists_eq_natCast (measurableSet_singleton _) (hfin q)
  have hAc : A.Countable := (Set.countable_range intersectionOfIdx).mono hA
  filter_upwards [hae_nat] with ω hω
  have hmeas_single : ∀ x ∈ A, MeasurableSet ({x} : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun x _ ↦ measurableSet_singleton x
  have hdisj : A.PairwiseDisjoint (fun x ↦ ({x} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy
  have hω_union : ω A = ∑' x : A, ω {x.1} := by
    have hmb := measure_biUnion (μ := ω) hAc hdisj hmeas_single
    rwa [biUnion_of_singleton A] at hmb
  have hsupp_union : gnbSupportMeasure ω A = ∑' x : A, gnbSupportMeasure ω {x.1} := by
    have hmb := measure_biUnion (μ := gnbSupportMeasure ω) hAc hdisj hmeas_single
    rwa [biUnion_of_singleton A] at hmb
  rw [hsupp_union, hω_union, tsum_eq_zero_iff, tsum_eq_zero_iff]
  refine forall_congr' fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨q, hxq⟩ := hA hx
  have hxq' : x = intersectionOfIdx q := hxq.symm
  change gnbSupportMeasure ω {x} = 0 ↔ ω {x} = 0
  rw [hxq', gnbSupportMeasure_singleton_eq]
  obtain ⟨n, hn⟩ := hω q
  rw [hn]
  cases n <;> simp

/-- Void probability of the gNB support measure `Ξ` on any subset
`A ⊆ hyperfractalIntersections`. -/
theorem gnb_voidProb_eq {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : A ⊆ hyperfractalIntersections) :
    (gnbPoissonLaw ρ p') {ω | gnbSupportMeasure ω A = 0} =
      ENNReal.ofReal (Real.exp (-(gnbIntensityMeasure ρ p' A).toReal)) := by
  have hprm := isPoissonRandomMeasure_gnbPoissonLaw hρ hp'0 hp'1
  have hAc : A.Countable := (Set.countable_range intersectionOfIdx).mono hA
  have hAm : MeasurableSet A := hAc.measurableSet
  have hae := ae_gnbSupportMeasure_eq_zero_iff hρ hp'0 hp'1 hA
  have hmeq : (gnbPoissonLaw ρ p') {ω | gnbSupportMeasure ω A = 0} =
      (gnbPoissonLaw ρ p').voidProb id A := by
    rw [Measure.voidProb_def]
    exact measure_congr hae
  rw [hmeq, hprm.voidProb_eq hAm]
  by_cases htop : gnbIntensityMeasure ρ p' A = ∞
  · have hle : gnbIntensityMeasure ρ p' A ≤ gnbIntensityMeasure ρ p' univ :=
      measure_mono (subset_univ A)
    rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
    · have hzero : gnbIntensityMeasure ρ 0 A = 0 := by
        rw [gnbIntensityMeasure_apply ρ 0 hAm]
        simp
      rw [hzero] at htop
      exact absurd htop (by simp)
    · have huniv : gnbIntensityMeasure ρ p' univ = ENNReal.ofReal ρ :=
        gnbIntensityMeasure_univ hρ hp'_pos hp'1
      rw [htop, huniv] at hle
      exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)
  · rw [← ENNReal.coe_toNNReal htop, ENNReal.expNeg_coe, ENNReal.coe_toReal]
    rfl

/-- Single-intersection void probability: the probability that intersection `(h, v, i, j)` has no
gNB is `exp(-intersectionMean ρ p' h v)`. -/
theorem gnb_single_voidProb {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω {intersectionPoint h v i j} = 0} =
      Real.exp (-intersectionMean ρ p' h v) := by
  let q : IntersectionIdx := ⟨h, v, i, j⟩
  have hsub : ({intersectionPoint h v i j} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      hyperfractalIntersections :=
    singleton_subset_iff.mpr ⟨q, rfl⟩
  rw [Measure.real_def, gnb_voidProb_eq hρ hp'0 hp'1 hsub]
  change
    (ENNReal.ofReal (Real.exp (-(gnbIntensityMeasure ρ p' {intersectionOfIdx q}).toReal))).toReal =
      _
  rw [gnbIntensityMeasure_singleton,
    ENNReal.toReal_ofReal (intersectionMean_nonneg hρ hp'1 h v),
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Single-intersection gNB occupancy probability: an intersection of level `(h, v)` is occupied
by a gNB with probability `1 - exp(-intersectionMean ρ p' h v)`. -/
theorem gnb_single_occupancy_prob {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω {intersectionPoint h v i j} ≠ 0} =
      1 - Real.exp (-intersectionMean ρ p' h v) := by
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  have hm : MeasurableSet {ω : Measure (EuclideanSpace ℝ (Fin 2)) |
      gnbSupportMeasure ω {intersectionPoint h v i j} = 0} :=
    measurableSet_eq_fun (measurable_gnbSupportMeasure_apply (measurableSet_singleton _))
      measurable_const
  have hcompl : {ω : Measure (EuclideanSpace ℝ (Fin 2)) |
      gnbSupportMeasure ω {intersectionPoint h v i j} ≠ 0} =
      {ω : Measure (EuclideanSpace ℝ (Fin 2)) |
        gnbSupportMeasure ω {intersectionPoint h v i j} = 0}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub hm, gnb_single_voidProb hρ hp'0 hp'1 h v i j]

/-- Independence of gNB void indicators across pairwise disjoint intersection subsets. -/
theorem gnb_void_indepFun_of_disjoint {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    {ι : Type*} {A : ι → Set (EuclideanSpace ℝ (Fin 2))}
    (hA : ∀ k, A k ⊆ hyperfractalIntersections) (hd : Pairwise (Disjoint on A)) :
    iIndepFun (fun k ω ↦ if gnbSupportMeasure ω (A k) = 0 then (1 : ℝ) else 0)
      (gnbPoissonLaw ρ p') := by
  have hprm := isPoissonRandomMeasure_gnbPoissonLaw hρ hp'0 hp'1
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦
    ((Set.countable_range intersectionOfIdx).mono (hA k)).measurableSet
  have hind := hprm.iIndepFun_eval hAm hd
  let φ : ℝ≥0∞ → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hcomp := hind.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  refine hcomp.congr fun k ↦ ?_
  have hae := ae_gnbSupportMeasure_eq_zero_iff hρ hp'0 hp'1 (hA k)
  filter_upwards [hae] with ω hω
  dsimp [φ, Function.comp_def]
  by_cases hs : gnbSupportMeasure ω (A k) = 0
  · have hω0 : ω (A k) = 0 := hω.mp hs
    simp [hs, hω0]
  · have hω0 : ω (A k) ≠ 0 := fun h ↦ hs (hω.mpr h)
    simp [hs, hω0]

/-- Product formula for the joint void probability of two disjoint intersection subsets, proved
directly from `gnb_voidProb_eq` and `measure_union` on disjoint measurable sets. -/
theorem gnb_void_inter_probReal {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ hyperfractalIntersections) (hB : B ⊆ hyperfractalIntersections)
    (hAB : Disjoint A B) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω A = 0 ∧ gnbSupportMeasure ω B = 0} =
      (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω A = 0} *
        (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω B = 0} := by
  have hAc : A.Countable := (Set.countable_range intersectionOfIdx).mono hA
  have hBc : B.Countable := (Set.countable_range intersectionOfIdx).mono hB
  have hAm : MeasurableSet A := hAc.measurableSet
  have hBm : MeasurableSet B := hBc.measurableSet
  have hAB_sub : A ∪ B ⊆ hyperfractalIntersections := union_subset hA hB
  have hset_eq : {ω : Measure (EuclideanSpace ℝ (Fin 2)) |
      gnbSupportMeasure ω A = 0 ∧ gnbSupportMeasure ω B = 0} =
      {ω | gnbSupportMeasure ω (A ∪ B) = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, measure_union hAB hBm, add_eq_zero]
  have hfinA : gnbIntensityMeasure ρ p' A ≠ ∞ := by
    intro htop
    have hle := measure_mono (subset_univ A) (μ := gnbIntensityMeasure ρ p')
    rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
    · rw [gnbIntensityMeasure_apply ρ 0 hAm] at htop; simp at htop
    · rw [htop, gnbIntensityMeasure_univ hρ hp'_pos hp'1] at hle
      exact not_le_of_gt ENNReal.ofReal_lt_top hle
  have hfinB : gnbIntensityMeasure ρ p' B ≠ ∞ := by
    intro htop
    have hle := measure_mono (subset_univ B) (μ := gnbIntensityMeasure ρ p')
    rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
    · rw [gnbIntensityMeasure_apply ρ 0 hBm] at htop; simp at htop
    · rw [htop, gnbIntensityMeasure_univ hρ hp'_pos hp'1] at hle
      exact not_le_of_gt ENNReal.ofReal_lt_top hle
  rw [hset_eq, Measure.real_def, Measure.real_def, Measure.real_def,
    gnb_voidProb_eq hρ hp'0 hp'1 hAB_sub,
    gnb_voidProb_eq hρ hp'0 hp'1 hA,
    gnb_voidProb_eq hρ hp'0 hp'1 hB,
    measure_union hAB hBm, ENNReal.toReal_add hfinA hfinB,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    neg_add, Real.exp_add]

end GNBProcess

end Papers.arxiv_2102_03040
