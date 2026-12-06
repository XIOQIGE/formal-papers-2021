module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
   stationary random processes", arXiv:2110.01998, https://arxiv.org/abs/2110.01998. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_01998.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne

/-!
# Canonical Gaussian Probability Space and Series Convergence

This module constructs the canonical probability space for the i.i.d. standard normal sequence
$\{\kappa_k\}_{k \in \mathbb{Z} \setminus \{0\}}$ used in Section 3 of Formica–Ostrovsky–Sirota
(`arXiv:2110.01998`), together with the paired symmetric real Gaussian variables
$g_k = (\kappa_k + \kappa_{-k}) / \sqrt{2}$, $L^2$ convergence via the Khinchin–Kolmogorov
one-series theorem, a.s. absolute summability for $\Delta > 1$, a.s. divergence of the absolute
series for $\Delta \le 1$, symmetry bounds for independent Gaussian tails, the complex and real
stationary Gaussian processes on the same sample space, and Kolmogorov's 0-1 tail law.

## Main declarations

* `Papers.arxiv_2110_01998.GaussOmega`,
  `Papers.arxiv_2110_01998.gaussMeasure`, `Papers.arxiv_2110_01998.kappa`:
  canonical infinite product of `gaussianReal 0 1` indexed by $\mathbb{Z} \setminus \{0\}$.
* `Papers.arxiv_2110_01998.symGauss`: paired i.i.d. $N(0, 1)$ real Gaussian variables
  $(\kappa_k + \kappa_{-k}) / \sqrt{2}$ for $k \in \mathbb{N}_+$.
* `Papers.arxiv_2110_01998.ae_tendsto_weighted_symGauss`,
  `Papers.arxiv_2110_01998.measure_inter_nonneg_tail_ge_half`: a.s. convergence of $\ell^2$
  weighted Gaussian series and $\ge 1/2$ conditional nonnegativity of independent tail sums.
* `Papers.arxiv_2110_01998.ae_summable_rpow_mul_kappa`: a.s. absolute summability for
  $\Delta > 1$.
* `Papers.arxiv_2110_01998.ae_not_summable_rpow_mul_abs_symGauss`: a.s. divergence of
  $\sum k^{-\Delta} |g_k|$ for $\Delta \le 1$.
* `Papers.arxiv_2110_01998.ae_exists_tendsto_complex_series`,
  `Papers.arxiv_2110_01998.gaussProcess`, `Papers.arxiv_2110_01998.realGaussProcess`:
  complex and real stationary Gaussian Fourier series and their a.s. convergence for $\Delta > 1/2$.
* `Papers.arxiv_2110_01998.measure_tail_eq_zero_or_one_of_symGauss`: Kolmogorov 0-1 law for the
  paired Gaussian tail $\sigma$-algebra.

## Source correspondence

- `main.tex`, Section 3 (around equation `(key rand process)`):
  standard Gaussian sequence $\{\kappa_k\}$, convergence regimes, and stationary realizations.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology Real Complex

namespace Papers.arxiv_2110_01998

section CanonicalSpace

/-- Canonical sample space $\mathbb{R}^{\mathbb{Z} \setminus \{0\}}$ for the Gaussian sequence. -/
abbrev GaussOmega : Type := NzInt → ℝ

/-- Canonical infinite product probability measure of i.i.d. standard normal distributions on
`GaussOmega`. -/
@[expose] noncomputable def gaussMeasure : Measure GaussOmega :=
  Measure.infinitePi (fun _ : NzInt ↦ ProbabilityTheory.gaussianReal 0 1)

/-- Unfolding lemma for `gaussMeasure`. -/
lemma gaussMeasure_def :
    gaussMeasure = Measure.infinitePi (fun _ : NzInt ↦ ProbabilityTheory.gaussianReal 0 1) := rfl

/-- `gaussMeasure` is a probability measure. -/
instance instIsProbabilityMeasureGaussMeasure : IsProbabilityMeasure gaussMeasure := by
  rw [gaussMeasure_def]; infer_instance

/-- Positive integer index embedded into `NzInt`. -/
@[expose] def posNz (k : ℕ+) : NzInt := ⟨(k : ℤ), Int.natCast_ne_zero.mpr k.ne_zero⟩

/-- Negative integer index `-k` embedded into `NzInt`. -/
@[expose] def negNz (k : ℕ+) : NzInt :=
  ⟨-(k : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr k.ne_zero)⟩

@[simp] lemma posNz_coe (k : ℕ+) : ((posNz k : NzInt) : ℤ) = k := rfl

@[simp] lemma negNz_coe (k : ℕ+) : ((negNz k : NzInt) : ℤ) = -k := rfl

/-- Positive and negative `NzInt` embeddings of the same `k : ℕ+` are distinct. -/
lemma posNz_ne_negNz (k : ℕ+) : posNz k ≠ negNz k := by
  intro h
  have h1 : (k : ℤ) = -(k : ℤ) := congrArg Subtype.val h
  have hk : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
  omega

/-- Coordinate projection $\kappa_k(\omega) = \omega_k$ on `GaussOmega`. -/
@[expose] def kappa (k : NzInt) (ω : GaussOmega) : ℝ := ω k

@[simp] lemma kappa_apply (k : NzInt) (ω : GaussOmega) : kappa k ω = ω k := rfl

/-- Integer-indexed wrapper for `kappa`, returning `0` at index `0`. -/
@[expose] def kappaInt (k : ℤ) (ω : GaussOmega) : ℝ :=
  if hk : k = 0 then 0 else kappa ⟨k, hk⟩ ω

@[simp] lemma kappaInt_zero (ω : GaussOmega) : kappaInt 0 ω = 0 := dite_eq_left rfl

/-- Evaluation of `kappaInt` at any nonzero integer index `k ≠ 0`. -/
lemma kappaInt_of_ne_zero {k : ℤ} (hk : k ≠ 0) (ω : GaussOmega) :
    kappaInt k ω = kappa ⟨k, hk⟩ ω := dite_eq_right hk

@[simp] lemma kappaInt_coe (k : NzInt) (ω : GaussOmega) :
    kappaInt (k : ℤ) ω = kappa k ω := dite_eq_right k.2

@[simp] lemma kappaInt_posNz (k : ℕ+) (ω : GaussOmega) :
    kappaInt (k : ℤ) ω = kappa (posNz k) ω := kappaInt_coe (posNz k) ω

@[simp] lemma kappaInt_negNz (k : ℕ+) (ω : GaussOmega) :
    kappaInt (-(k : ℤ)) ω = kappa (negNz k) ω := kappaInt_coe (negNz k) ω

/-- Each coordinate $\kappa_k$ is measurable. -/
@[fun_prop]
lemma measurable_kappa (k : NzInt) : Measurable (kappa k) := measurable_pi_apply k

/-- Each coordinate $\kappa_k$ is a.e.-measurable under `gaussMeasure`. -/
@[fun_prop]
lemma aemeasurable_kappa (k : NzInt) : AEMeasurable (kappa k) gaussMeasure :=
  (measurable_kappa k).aemeasurable

/-- Each $\kappa_k$ has standard normal law $N(0, 1)$ under `gaussMeasure`. -/
lemma hasLaw_kappa (k : NzInt) : HasLaw (kappa k) (gaussianReal 0 1) gaussMeasure where
  aemeasurable := aemeasurable_kappa k
  map_eq := Measure.infinitePi_map_eval _ k

/-- The family $\{\kappa_k\}_{k \in \mathbb{Z} \setminus \{0\}}$ is mutually independent under
`gaussMeasure`. -/
lemma iIndepFun_kappa : iIndepFun kappa gaussMeasure :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- Each $\kappa_k$ has mean zero. -/
lemma integral_kappa_eq_zero (k : NzInt) : ∫ ω, kappa k ω ∂gaussMeasure = 0 :=
  (hasLaw_kappa k).integral_eq.trans integral_id_gaussianReal

/-- Each $\kappa_k$ belongs to $L^2(\mathrm{gaussMeasure})$. -/
lemma memLp_kappa (k : NzInt) : MemLp (kappa k) 2 gaussMeasure :=
  (hasLaw_kappa k).memLp (memLp_id_gaussianReal' 2 (by norm_num))

/-- Each $\kappa_k$ is integrable. -/
lemma integrable_kappa (k : NzInt) : Integrable (kappa k) gaussMeasure :=
  (memLp_kappa k).integrable one_le_two

/-- Each $\kappa_k$ has second moment $\mathbf{E}[\kappa_k^2] = 1$. -/
lemma integral_kappa_sq_eq_one (k : NzInt) : ∫ ω, (kappa k ω) ^ 2 ∂gaussMeasure = 1 := by
  rw [← variance_of_integral_eq_zero (aemeasurable_kappa k) (integral_kappa_eq_zero k),
    (hasLaw_kappa k).variance_eq, variance_id_gaussianReal, NNReal.coe_one]

/-- First absolute moment $\mathbf{E}[|Z|]$ of a standard normal random variable $Z \sim N(0, 1)$.
-/
@[expose] noncomputable def stdGaussianAbsFirstMoment : ℝ :=
  ∫ x : ℝ, |x| ∂gaussianReal 0 1

/-- Unfolding lemma for `stdGaussianAbsFirstMoment`. -/
lemma stdGaussianAbsFirstMoment_def :
    stdGaussianAbsFirstMoment = ∫ x : ℝ, |x| ∂gaussianReal 0 1 := rfl

private lemma integrable_abs_id_gaussianReal :
    Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl).norm

/-- The first absolute moment of $N(0, 1)$ is strictly positive. -/
lemma stdGaussianAbsFirstMoment_pos : 0 < stdGaussianAbsFirstMoment := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) (fun h0 ↦ ?_)
  have hae : (fun x : ℝ ↦ |x|) =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      integrable_abs_id_gaussianReal).mp h0.symm
  have hae_vol : (fun x : ℝ ↦ |x|) =ᵐ[volume] 0 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hae
  have h_sub : Set.Ioo (1 : ℝ) 2 ⊆ {x : ℝ | |x| ≠ 0} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, abs_ne_zero]; linarith [hx.1]
  have h_null : volume (Set.Ioo (1 : ℝ) 2) = 0 :=
    measure_mono_null h_sub (ae_iff.mp hae_vol)
  rw [Real.volume_Ioo] at h_null
  norm_num at h_null

/-- Every coordinate $\kappa_k$ has the same absolute first moment `stdGaussianAbsFirstMoment`. -/
lemma integral_abs_kappa_eq (k : NzInt) :
    ∫ ω, |kappa k ω| ∂gaussMeasure = stdGaussianAbsFirstMoment :=
  (hasLaw_kappa k).integral_comp continuous_abs.measurable.aestronglyMeasurable

/-- The absolute first moment of every $\kappa_k$ is strictly positive. -/
lemma integral_abs_kappa_pos (k : NzInt) : 0 < ∫ ω, |kappa k ω| ∂gaussMeasure :=
  (integral_abs_kappa_eq k).symm ▸ stdGaussianAbsFirstMoment_pos

end CanonicalSpace

section PairedGaussian

private def pnatBoolEquivNzInt : ℕ+ × Bool ≃ NzInt where
  toFun p := if p.2 then posNz p.1 else negNz p.1
  invFun k := (⟨k.1.natAbs, Int.natAbs_pos.mpr k.2⟩, 0 < k.1)
  left_inv p := by
    rcases p with ⟨k, b⟩
    cases b
    · have hk : ¬ (0 : ℤ) < -(k : ℤ) := by
        have := Int.natCast_pos.mpr k.pos; omega
      exact Prod.ext (Subtype.ext (by simp [negNz]; rfl)) (decide_eq_false hk)
    · have hk : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
      exact Prod.ext (Subtype.ext (by simp [posNz]; rfl)) (decide_eq_true hk)
  right_inv k := by
    rcases k with ⟨k, hk⟩
    by_cases hpos : 0 < k
    · have hcast : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hpos.le
      exact Subtype.ext (by simp [posNz, hpos, hcast])
    · have hneg : k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk
      exact Subtype.ext (by simp [negNz, hpos, abs_of_neg hneg])

private noncomputable def gaussOmegaEquivBlock : GaussOmega ≃ᵐ (ℕ+ → Bool → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) pnatBoolEquivNzInt).symm.trans
    (MeasurableEquiv.curry ℕ+ Bool ℝ)

private lemma gaussOmegaEquivBlock_apply (ω : GaussOmega) (k : ℕ+) (b : Bool) :
    gaussOmegaEquivBlock ω k b = if b then kappa (posNz k) ω else kappa (negNz k) ω := by
  cases b <;> rfl

private lemma gaussMeasure_map_equivBlock :
    gaussMeasure.map gaussOmegaEquivBlock =
      Measure.infinitePi (fun _ : ℕ+ ↦ Measure.infinitePi (fun _ : Bool ↦ gaussianReal 0 1)) := by
  let μ₀ : Measure (ℕ+ × Bool → ℝ) := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
  have hpi : μ₀.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) pnatBoolEquivNzInt) =
      gaussMeasure :=
    Measure.infinitePi_map_piCongrLeft (fun _ : NzInt ↦ gaussianReal 0 1) pnatBoolEquivNzInt
  have hcomp :
      ⇑gaussOmegaEquivBlock ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) pnatBoolEquivNzInt) =
        ⇑(MeasurableEquiv.curry ℕ+ Bool ℝ) := by
    ext x k b
    simp [gaussOmegaEquivBlock]
  rw [← hpi, Measure.map_map (by fun_prop) (by fun_prop), hcomp]
  exact Measure.infinitePi_map_curry (fun (_ : ℕ+) (_ : Bool) ↦ gaussianReal 0 1)

/-- Paired block $(\kappa_k, \kappa_{-k})$ indexed by $k \in \mathbb{N}_+$. -/
@[expose] def pairKappa (k : ℕ+) (ω : GaussOmega) : ℝ × ℝ :=
  (kappa (posNz k) ω, kappa (negNz k) ω)

/-- Each paired block `pairKappa k` is measurable. -/
@[fun_prop]
lemma measurable_pairKappa (k : ℕ+) : Measurable (pairKappa k) := by
  unfold pairKappa; fun_prop

/-- The paired blocks $\{(\kappa_k, \kappa_{-k})\}_{k \in \mathbb{N}_+}$ are mutually independent
under `gaussMeasure`. -/
lemma iIndepFun_pairKappa : iIndepFun pairKappa gaussMeasure := by
  let ν := Measure.infinitePi (fun _ : ℕ+ ↦ Measure.infinitePi (fun _ : Bool ↦ gaussianReal 0 1))
  let Y : ℕ+ → (Bool → ℝ) → ℝ × ℝ := fun _ u ↦ (u true, u false)
  have hY : ∀ k, Measurable (Y k) := fun k ↦ by fun_prop
  have hind_ν : iIndepFun (fun k (u : ℕ+ → Bool → ℝ) ↦ Y k (u k)) ν :=
    iIndepFun_infinitePi hY
  have hcomp : ∀ k, pairKappa k = (fun u : ℕ+ → Bool → ℝ ↦ Y k (u k)) ∘ gaussOmegaEquivBlock := by
    intro k; ext ω <;> simp [pairKappa, Y, gaussOmegaEquivBlock_apply]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hind_meas := hind_ν.measure_inter_preimage_eq_mul S hsets
  have hpre : ∀ k, pairKappa k ⁻¹' sets k =
      gaussOmegaEquivBlock ⁻¹' ((fun u : ℕ+ → Bool → ℝ ↦ Y k (u k)) ⁻¹' sets k) := by
    intro k; rw [hcomp k, Set.preimage_comp]
  simp_rw [hpre, ← Set.preimage_iInter₂]
  have hm_inter : MeasurableSet
      (⋂ i ∈ S, (fun u : ℕ+ → Bool → ℝ ↦ Y i (u i)) ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦
      (hsets i hi).preimage ((hY i).comp (measurable_pi_apply i))
  have hm_each : ∀ i ∈ S,
      MeasurableSet ((fun u : ℕ+ → Bool → ℝ ↦ Y i (u i)) ⁻¹' sets i) := fun i hi ↦
    (hsets i hi).preimage ((hY i).comp (measurable_pi_apply i))
  rw [← Measure.map_apply gaussOmegaEquivBlock.measurable hm_inter, gaussMeasure_map_equivBlock,
    hind_meas]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Measure.map_apply gaussOmegaEquivBlock.measurable (hm_each i hi),
    gaussMeasure_map_equivBlock]

/-- Paired symmetric standard normal variable $g_k = (\kappa_k + \kappa_{-k}) / \sqrt{2}$ for
$k \in \mathbb{N}_+$. -/
@[expose] noncomputable def symGauss (k : ℕ+) (ω : GaussOmega) : ℝ :=
  (kappa (posNz k) ω + kappa (negNz k) ω) / Real.sqrt 2

/-- Each `symGauss k` is measurable. -/
@[fun_prop]
lemma measurable_symGauss (k : ℕ+) : Measurable (symGauss k) := by
  unfold symGauss; fun_prop

/-- Each `symGauss k` is a.e.-measurable under `gaussMeasure`. -/
@[fun_prop]
lemma aemeasurable_symGauss (k : ℕ+) : AEMeasurable (symGauss k) gaussMeasure :=
  (measurable_symGauss k).aemeasurable

/-- The family `{symGauss k}` ($k \in \mathbb{N}_+$) is mutually independent under
`gaussMeasure`. -/
lemma iIndepFun_symGauss : iIndepFun symGauss gaussMeasure := by
  have hcomp : symGauss = fun k ↦ (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2) ∘ pairKappa k := by
    ext k ω; rfl
  rw [hcomp]
  exact iIndepFun_pairKappa.comp _ fun _ ↦ by fun_prop

/-- Each `symGauss k` has standard normal law $N(0, 1)$ under `gaussMeasure`. -/
lemma hasLaw_symGauss (k : ℕ+) : HasLaw (symGauss k) (gaussianReal 0 1) gaussMeasure := by
  have hind : IndepFun (kappa (posNz k)) (kappa (negNz k)) gaussMeasure :=
    iIndepFun_kappa.indepFun (posNz_ne_negNz k)
  have hsum : HasLaw (kappa (posNz k) + kappa (negNz k)) (gaussianReal 0 2) gaussMeasure := by
    refine ⟨(aemeasurable_kappa _).add (aemeasurable_kappa _), ?_⟩
    simpa [show (1 : ℝ≥0) + 1 = 2 by norm_num] using
      gaussianReal_add_gaussianReal_of_indepFun hind (hasLaw_kappa _) (hasLaw_kappa _)
  have hdiv := gaussianReal_div_const hsum (Real.sqrt 2)
  have hv : (2 : ℝ≥0) / NNReal.mk ((Real.sqrt 2) ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [zero_div, hv] at hdiv
  exact hdiv

/-- Each `symGauss k` has mean zero. -/
lemma integral_symGauss_eq_zero (k : ℕ+) : ∫ ω, symGauss k ω ∂gaussMeasure = 0 :=
  (hasLaw_symGauss k).integral_eq.trans integral_id_gaussianReal

/-- Each `symGauss k` belongs to $L^2(\mathrm{gaussMeasure})$. -/
lemma memLp_symGauss (k : ℕ+) : MemLp (symGauss k) 2 gaussMeasure :=
  (hasLaw_symGauss k).memLp (memLp_id_gaussianReal' 2 (by norm_num))

/-- Each `symGauss k` is integrable. -/
lemma integrable_symGauss (k : ℕ+) : Integrable (symGauss k) gaussMeasure :=
  (memLp_symGauss k).integrable one_le_two

/-- Each `symGauss k` has second moment $\mathbf{E}[g_k^2] = 1$. -/
lemma integral_symGauss_sq_eq_one (k : ℕ+) : ∫ ω, (symGauss k ω) ^ 2 ∂gaussMeasure = 1 := by
  rw [← variance_of_integral_eq_zero (aemeasurable_symGauss k) (integral_symGauss_eq_zero k),
    (hasLaw_symGauss k).variance_eq, variance_id_gaussianReal, NNReal.coe_one]

/-- Each `symGauss k` has absolute first moment `stdGaussianAbsFirstMoment`. -/
lemma integral_abs_symGauss_eq (k : ℕ+) :
    ∫ ω, |symGauss k ω| ∂gaussMeasure = stdGaussianAbsFirstMoment :=
  (hasLaw_symGauss k).integral_comp continuous_abs.measurable.aestronglyMeasurable

/-- Coordinatewise sign flip $\omega \mapsto -\omega$ on `GaussOmega`. -/
@[expose] def negOmega (ω : GaussOmega) : GaussOmega := fun k ↦ -ω k

@[simp] lemma negOmega_apply (ω : GaussOmega) (k : NzInt) : negOmega ω k = -ω k := rfl

/-- Coordinatewise sign flip `negOmega` is measurable. -/
lemma measurable_negOmega : Measurable negOmega := by
  unfold negOmega; fun_prop

/-- Sign flip $\omega \mapsto -\omega$ preserves `gaussMeasure`. -/
lemma measurePreserving_negOmega : MeasurePreserving negOmega gaussMeasure gaussMeasure where
  measurable := measurable_negOmega
  map_eq := by
    rw [gaussMeasure_def, show negOmega = fun (ω : GaussOmega) (k : NzInt) ↦ -ω k from rfl,
      Measure.infinitePi_map_pi (fun _ : NzInt ↦ gaussianReal 0 1) (fun _ ↦ measurable_neg)]
    congr 1; funext _
    exact (gaussianReal_map_neg (μ := 0) (v := 1)).trans (by simp)

@[simp] lemma symGauss_negOmega (k : ℕ+) (ω : GaussOmega) :
    symGauss k (negOmega ω) = -symGauss k ω := by
  simp only [symGauss, kappa_apply, negOmega_apply]; ring

end PairedGaussian

section OneSeriesHelpers

private lemma coe_toPNat'_of_pos {k : ℕ} (hk : 0 < k) : (k.toPNat' : ℕ) = k := by
  simp [Nat.toPNat'_coe, hk]

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, g k = ∑ k ∈ Finset.range N, g (k + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have h1 := Finset.mem_Icc.mp hk₁; have h2 := Finset.mem_Icc.mp hk₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
      by omega⟩)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; congr 1; omega)

private lemma ae_exists_tendsto_sum_pnat_of_summable_sq {Y : ℕ+ → GaussOmega → ℝ}
    (hind : iIndepFun Y gaussMeasure) (hLp : ∀ k, MemLp (Y k) 2 gaussMeasure)
    (hmean : ∀ k, ∫ ω, Y k ω ∂gaussMeasure = 0)
    (hsum : Summable (fun k : ℕ+ ↦ ∫ ω, (Y k ω) ^ 2 ∂gaussMeasure)) :
    ∀ᵐ ω ∂gaussMeasure, ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, Y k.toPNat' ω) atTop (𝓝 S) := by
  let toE : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let fromE : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hfrom_to : ∀ x : ℝ, fromE (toE x) = x := fun x ↦ rfl
  let X : ℕ → GaussOmega → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ toE (Y n.succPNat ω)
  have hX_ind : iIndepFun X gaussMeasure := by
    have hpre : iIndepFun (fun n : ℕ ↦ Y n.succPNat) gaussMeasure :=
      hind.precomp Nat.succPNat_injective
    exact hpre.comp (fun _ ↦ toE) (fun _ ↦ toE.continuous.measurable)
  have hX_Lp : ∀ n, MemLp (X n) 2 gaussMeasure := fun n ↦
    toE.comp_memLp' (hLp n.succPNat)
  have hX_mean : ∀ n, ∫ ω, X n ω ∂gaussMeasure = 0 := fun n ↦ by
    change ∫ ω, toE (Y n.succPNat ω) ∂gaussMeasure = 0
    rw [toE.integral_comp_comm ((hLp n.succPNat).integrable one_le_two), hmean, map_zero]
  have hnorm_sq : ∀ x : ℝ, ‖toE x‖ ^ 2 = x ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [toE, Real.norm_eq_abs]
  have hX_sum : Summable (fun n ↦ ∫ ω, ‖X n ω‖ ^ 2 ∂gaussMeasure) := by
    simp_rw [X, hnorm_sq]
    exact hsum.comp_injective Nat.succPNat_injective
  have hconv := ae_exists_tendsto_sum_range_of_summable_norm_sq hX_ind hX_Lp hX_mean hX_sum
  filter_upwards [hconv] with ω ⟨S, hS⟩
  refine ⟨fromE S, ?_⟩
  have hlim := (fromE.continuous.tendsto S).comp hS
  refine hlim.congr fun N ↦ ?_
  simp only [Function.comp_apply, map_sum]
  rw [sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsucc : Nat.succPNat k = (k + 1).toPNat' := by
    apply Subtype.ext; simp [Nat.succPNat, Nat.toPNat']
  simp only [X, hfrom_to, hsucc]

private lemma ae_exists_tendsto_sum_Icc_from_of_summable_sq {Y : ℕ+ → GaussOmega → ℝ}
    (hind : iIndepFun Y gaussMeasure) (hLp : ∀ k, MemLp (Y k) 2 gaussMeasure)
    (hmean : ∀ k, ∫ ω, Y k ω ∂gaussMeasure = 0)
    (hsum : Summable (fun k : ℕ+ ↦ ∫ ω, (Y k ω) ^ 2 ∂gaussMeasure)) (M : ℕ) :
    ∀ᵐ ω ∂gaussMeasure, ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (M + 1) N, Y k.toPNat' ω) atTop (𝓝 S) := by
  filter_upwards [ae_exists_tendsto_sum_pnat_of_summable_sq hind hLp hmean hsum]
    with ω ⟨S, hS⟩
  refine ⟨S - ∑ k ∈ Finset.Icc 1 M, Y k.toPNat' ω, ?_⟩
  have hsplit : ∀ᶠ N in atTop,
      (∑ k ∈ Finset.Icc 1 N, Y k.toPNat' ω) - ∑ k ∈ Finset.Icc 1 M, Y k.toPNat' ω =
        ∑ k ∈ Finset.Icc (M + 1) N, Y k.toPNat' ω := by
    rw [eventually_atTop]
    refine ⟨M, fun N hN ↦ ?_⟩
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 M ∪ Finset.Icc (M + 1) N = Finset.Icc 1 N := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    ring
  exact (hS.sub_const _).congr' hsplit

end OneSeriesHelpers

section WeightedSymGaussAndTail

/-- Asymptotic tail sum $\lim_{N \to \infty} \sum_{k = M + 1}^N c_k g_k$ of the paired symmetric
Gaussian variables `symGauss`. -/
@[expose] noncomputable def symGaussTail (c : ℕ+ → ℝ) (M : ℕ) (ω : GaussOmega) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (M + 1) N, c k.toPNat' * symGauss k.toPNat' ω)

/-- Unfolding lemma for `symGaussTail`. -/
lemma symGaussTail_def (c : ℕ+ → ℝ) (M : ℕ) (ω : GaussOmega) :
    symGaussTail c M ω =
      limUnder atTop
        (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (M + 1) N, c k.toPNat' * symGauss k.toPNat' ω) := rfl

private lemma ae_tendsto_weighted_symGauss_tail {c : ℕ+ → ℝ}
    (hc : Summable (fun k : ℕ+ ↦ c k ^ 2)) (M : ℕ) :
    ∀ᵐ ω ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (M + 1) N, c k.toPNat' * symGauss k.toPNat' ω)
        atTop (𝓝 (symGaussTail c M ω)) := by
  let Y : ℕ+ → GaussOmega → ℝ := fun k ω ↦ c k * symGauss k ω
  have hY_ind : iIndepFun Y gaussMeasure :=
    iIndepFun_symGauss.comp (fun k x ↦ c k * x) (fun k ↦ measurable_const.mul measurable_id)
  have hY_Lp : ∀ k, MemLp (Y k) 2 gaussMeasure := fun k ↦ (memLp_symGauss k).const_mul (c k)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂gaussMeasure = 0 := fun k ↦ by
    simp [Y, integral_const_mul, integral_symGauss_eq_zero]
  have hY_sum : Summable (fun k : ℕ+ ↦ ∫ ω, (Y k ω) ^ 2 ∂gaussMeasure) := by
    have hsq : ∀ k, ∫ ω, (Y k ω) ^ 2 ∂gaussMeasure = c k ^ 2 := fun k ↦ by
      simp only [Y, mul_pow, integral_const_mul, integral_symGauss_sq_eq_one, mul_one]
    simp_rw [hsq]
    exact hc
  filter_upwards [ae_exists_tendsto_sum_Icc_from_of_summable_sq
    hY_ind hY_Lp hY_mean hY_sum M] with ω ⟨S, hS⟩
  rwa [symGaussTail_def, hS.limUnder_eq]

/-- For any $\ell^2$ sequence $(c_k)_{k \in \mathbb{N}_+}$, the weighted symmetric Gaussian series
$\sum_{k=1}^N c_k g_k$ converges almost surely. -/
theorem ae_tendsto_weighted_symGauss {c : ℕ+ → ℝ} (hc : Summable (fun k : ℕ+ ↦ c k ^ 2)) :
    ∀ᵐ ω ∂gaussMeasure, ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, c k.toPNat' * symGauss k.toPNat' ω)
        atTop (𝓝 S) := by
  filter_upwards [ae_tendsto_weighted_symGauss_tail hc 0] with ω hω
  exact ⟨symGaussTail c 0 ω, hω⟩

private lemma measurable_symGaussTail_tailSigma (c : ℕ+ → ℝ) (M : ℕ) :
    Measurable[MeasurableSpace.comap
      (fun ω (k : {k : ℕ+ // M < (k : ℕ)}) ↦ symGauss k.1 ω) inferInstance]
      (symGaussTail c M) := by
  let mTail : MeasurableSpace GaussOmega :=
    MeasurableSpace.comap (fun ω (k : {k : ℕ+ // M < (k : ℕ)}) ↦ symGauss k.1 ω) inferInstance
  have hm_proj : @Measurable GaussOmega ({k : ℕ+ // M < (k : ℕ)} → ℝ) mTail inferInstance
      (fun ω (k : {k : ℕ+ // M < (k : ℕ)}) ↦ symGauss k.1 ω) :=
    @measurable_iff_comap_le GaussOmega ({k : ℕ+ // M < (k : ℕ)} → ℝ) mTail inferInstance _ |>.mpr
      le_rfl
  have hsm_N : ∀ N : ℕ, StronglyMeasurable[mTail]
      (fun ω ↦ ∑ k ∈ Finset.Icc (M + 1) N, c k.toPNat' * symGauss k.toPNat' ω) := by
    intro N
    refine Finset.stronglyMeasurable_fun_sum (Finset.Icc (M + 1) N) fun k hk ↦ ?_
    have hk1 : M + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : 0 < k := by omega
    have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk_pos
    have hk_gt : M < (k.toPNat' : ℕ) := by omega
    have h_eq : (fun ω ↦ symGauss k.toPNat' ω) =
        (fun x : {j : ℕ+ // M < (j : ℕ)} → ℝ ↦ x ⟨k.toPNat', hk_gt⟩) ∘
          (fun ω (j : {j : ℕ+ // M < (j : ℕ)}) ↦ symGauss j.1 ω) := rfl
    have hm_k : Measurable[mTail] (fun ω ↦ symGauss k.toPNat' ω) :=
      h_eq ▸ (measurable_pi_apply ⟨k.toPNat', hk_gt⟩).comp hm_proj
    exact (measurable_const.mul hm_k).stronglyMeasurable
  exact (StronglyMeasurable.limUnder hsm_N).measurable

/-- The tail sum `symGaussTail c M` is independent of the prefix $\sigma$-algebra generated by
`{pairKappa i | i ≤ M}`. -/
lemma indep_pairPrefix_symGaussTail (c : ℕ+ → ℝ) (M : ℕ) :
    Indep
      (MeasurableSpace.comap (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ M}) ↦ pairKappa i.1 ω) inferInstance)
      (MeasurableSpace.comap (symGaussTail c M) inferInstance) gaussMeasure := by
  let S : Set ℕ+ := {i : ℕ+ | (i : ℕ) ≤ M}
  let T : Set ℕ+ := {k : ℕ+ | M < (k : ℕ)}
  have hdisj : Disjoint S T := Set.disjoint_left.mpr fun k h1 h2 ↦
    not_lt_of_ge (show (k : ℕ) ≤ M from h1) (show M < (k : ℕ) from h2)
  have hind_pair := iIndepFun_pairKappa.indepFun_set S T hdisj measurable_pairKappa
  rw [IndepFun_iff_Indep] at hind_pair
  refine indep_of_indep_of_le_right hind_pair ?_
  let mPairT : MeasurableSpace GaussOmega :=
    MeasurableSpace.comap (fun ω (k : T) ↦ pairKappa k.1 ω) inferInstance
  have hm_tail : @Measurable GaussOmega ({k : ℕ+ // M < (k : ℕ)} → ℝ) mPairT inferInstance
      (fun ω (k : {k : ℕ+ // M < (k : ℕ)}) ↦ symGauss k.1 ω) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    have h_eq : (fun ω ↦ symGauss k.1 ω) =
        (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2) ∘
          (fun x : T → ℝ × ℝ ↦ x k) ∘ (fun ω (j : T) ↦ pairKappa j.1 ω) := rfl
    rw [h_eq]
    have hpair_proj : @Measurable GaussOmega (T → ℝ × ℝ) mPairT inferInstance
        (fun ω (j : T) ↦ pairKappa j.1 ω) :=
      @measurable_iff_comap_le GaussOmega (T → ℝ × ℝ) mPairT inferInstance _ |>.mpr le_rfl
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2)).comp
      ((measurable_pi_apply k).comp hpair_proj)
  have hle_tail :
      MeasurableSpace.comap (fun ω (k : {k : ℕ+ // M < (k : ℕ)}) ↦ symGauss k.1 ω) inferInstance ≤
        mPairT :=
    fun _ ⟨_, hu, hs⟩ ↦ hs ▸ hm_tail hu
  exact (measurable_iff_comap_le.mp (measurable_symGaussTail_tailSigma c M)).trans hle_tail

/-- The tail sum `symGaussTail c M` is independent of the prefix $\sigma$-algebra generated by
`{symGauss i | i ≤ M}`. -/
lemma indep_symGaussPrefix_symGaussTail (c : ℕ+ → ℝ) (M : ℕ) :
    Indep
      (MeasurableSpace.comap (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ M}) ↦ symGauss i.1 ω) inferInstance)
      (MeasurableSpace.comap (symGaussTail c M) inferInstance) gaussMeasure := by
  let mPairS : MeasurableSpace GaussOmega :=
    MeasurableSpace.comap (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ M}) ↦ pairKappa i.1 ω) inferInstance
  refine indep_of_indep_of_le_left (indep_pairPrefix_symGaussTail c M) ?_
  have hm_pre : @Measurable GaussOmega ({i : ℕ+ // (i : ℕ) ≤ M} → ℝ) mPairS inferInstance
      (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ M}) ↦ symGauss i.1 ω) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have h_eq : (fun ω ↦ symGauss i.1 ω) =
        (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2) ∘
          (fun x : {j : ℕ+ // (j : ℕ) ≤ M} → ℝ × ℝ ↦ x i) ∘
            (fun ω (j : {j : ℕ+ // (j : ℕ) ≤ M}) ↦ pairKappa j.1 ω) := rfl
    rw [h_eq]
    have hpair_proj : @Measurable GaussOmega ({j : ℕ+ // (j : ℕ) ≤ M} → ℝ × ℝ)
        mPairS inferInstance (fun ω (j : {j : ℕ+ // (j : ℕ) ≤ M}) ↦ pairKappa j.1 ω) :=
      @measurable_iff_comap_le GaussOmega ({j : ℕ+ // (j : ℕ) ≤ M} → ℝ × ℝ)
        mPairS inferInstance _ |>.mpr le_rfl
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2)).comp
      ((measurable_pi_apply i).comp hpair_proj)
  exact fun _ ⟨_, hu, hs⟩ ↦ hs ▸ hm_pre hu

private lemma symGaussTail_negOmega_ae {c : ℕ+ → ℝ} (hc : Summable (fun k : ℕ+ ↦ c k ^ 2))
    (M : ℕ) :
    (fun ω ↦ symGaussTail c M (negOmega ω)) =ᵐ[gaussMeasure] fun ω ↦ -symGaussTail c M ω := by
  have hae1 := ae_tendsto_weighted_symGauss_tail hc M
  have hae2 := measurePreserving_negOmega.quasiMeasurePreserving.ae hae1
  filter_upwards [hae1, hae2] with ω h1 h2
  have hneg : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (M + 1) N, c k.toPNat' * symGauss k.toPNat' (negOmega ω))
      atTop (𝓝 (-symGaussTail c M ω)) := by
    have h_eq : (fun N : ℕ ↦
        ∑ k ∈ Finset.Icc (M + 1) N, c k.toPNat' * symGauss k.toPNat' (negOmega ω)) =
        fun N : ℕ ↦ - ∑ k ∈ Finset.Icc (M + 1) N, c k.toPNat' * symGauss k.toPNat' ω := by
      ext N; simp [symGauss_negOmega, Finset.sum_neg_distrib]
    rw [h_eq]
    exact h1.neg
  exact tendsto_nhds_unique h2 hneg

/-- By sign symmetry of `gaussMeasure`, the event $\{0 \le \mathrm{symGaussTail}\,c\,M\}$ has
probability at least $1/2$. -/
theorem measure_tail_nonneg_ge_half {c : ℕ+ → ℝ} (hc : Summable (fun k : ℕ+ ↦ c k ^ 2))
    (M : ℕ) :
    (1 / 2 : ℝ≥0∞) ≤ gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M ω} := by
  have hmeas_tail : Measurable (symGaussTail c M) :=
    (measurable_symGaussTail_tailSigma c M).mono
      (measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun k ↦ measurable_symGauss k.1))
      le_rfl
  have hset_nonneg : MeasurableSet {ω : GaussOmega | 0 ≤ symGaussTail c M ω} :=
    measurableSet_le measurable_const hmeas_tail
  have hsymm : gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M ω} =
      gaussMeasure {ω : GaussOmega | symGaussTail c M ω ≤ 0} := by
    calc gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M ω}
        = gaussMeasure (negOmega ⁻¹' {ω : GaussOmega | 0 ≤ symGaussTail c M ω}) :=
          (measurePreserving_negOmega.measure_preimage hset_nonneg.nullMeasurableSet).symm
      _ = gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M (negOmega ω)} := rfl
      _ = gaussMeasure {ω : GaussOmega | 0 ≤ -symGaussTail c M ω} := by
          refine measure_congr ?_
          filter_upwards [symGaussTail_negOmega_ae hc M] with ω hω
          simp [hω]
      _ = gaussMeasure {ω : GaussOmega | symGaussTail c M ω ≤ 0} := by
          congr 1; ext ω; simp
  have huniv : ({ω : GaussOmega | 0 ≤ symGaussTail c M ω} ∪
      {ω : GaussOmega | symGaussTail c M ω ≤ 0}) = Set.univ := by
    ext ω; simp [le_total]
  have hsum : (1 : ℝ≥0∞) ≤ 2 * gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M ω} := by
    calc (1 : ℝ≥0∞) = gaussMeasure Set.univ := measure_univ.symm
      _ = gaussMeasure ({ω : GaussOmega | 0 ≤ symGaussTail c M ω} ∪
            {ω : GaussOmega | symGaussTail c M ω ≤ 0}) := by rw [huniv]
      _ ≤ gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M ω} +
            gaussMeasure {ω : GaussOmega | symGaussTail c M ω ≤ 0} := measure_union_le _ _
      _ = 2 * gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M ω} := by
          rw [← hsymm, two_mul]
  calc (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * 1 := by simp [one_div]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M ω}) :=
        mul_le_mul_of_nonneg_left hsum bot_le
    _ = gaussMeasure {ω : GaussOmega | 0 ≤ symGaussTail c M ω} := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- If $A$ is measurable with respect to the prefix $\sigma$-algebra of $\{g_i : i \le M\}$ and
$R = \mathrm{symGaussTail}\,c\,M$ for an $\ell^2$ sequence $c$, then
$\mathbf{P}(A \cap \{R \ge 0\}) \ge \frac{1}{2}\,\mathbf{P}(A)$. -/
theorem measure_inter_nonneg_tail_ge_half {c : ℕ+ → ℝ} (hc : Summable (fun k : ℕ+ ↦ c k ^ 2))
    (M : ℕ) {A : Set GaussOmega}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ M}) ↦ symGauss i.1 ω) inferInstance] A) :
    (1 / 2 : ℝ≥0∞) * gaussMeasure A ≤
      gaussMeasure (A ∩ {ω : GaussOmega | 0 ≤ symGaussTail c M ω}) := by
  have hB : MeasurableSet[MeasurableSpace.comap (symGaussTail c M) inferInstance]
      {ω : GaussOmega | 0 ≤ symGaussTail c M ω} :=
    ⟨Set.Ici 0, measurableSet_Ici, rfl⟩
  have hind := (indep_symGaussPrefix_symGaussTail c M).indepSet_of_measurableSet hA hB
  rw [hind.measure_inter_eq_mul, mul_comm]
  exact mul_le_mul_right (measure_tail_nonneg_ge_half hc M) (gaussMeasure A)

/-- Pair-prefix version of `measure_inter_nonneg_tail_ge_half`: holds for any event $A$ measurable
with respect to `{pairKappa i | i ≤ M}`. -/
theorem measure_inter_nonneg_tail_ge_half_of_pair {c : ℕ+ → ℝ}
    (hc : Summable (fun k : ℕ+ ↦ c k ^ 2)) (M : ℕ) {A : Set GaussOmega}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ M}) ↦ pairKappa i.1 ω) inferInstance] A) :
    (1 / 2 : ℝ≥0∞) * gaussMeasure A ≤
      gaussMeasure (A ∩ {ω : GaussOmega | 0 ≤ symGaussTail c M ω}) := by
  have hB : MeasurableSet[MeasurableSpace.comap (symGaussTail c M) inferInstance]
      {ω : GaussOmega | 0 ≤ symGaussTail c M ω} :=
    ⟨Set.Ici 0, measurableSet_Ici, rfl⟩
  have hind := (indep_pairPrefix_symGaussTail c M).indepSet_of_measurableSet hA hB
  rw [hind.measure_inter_eq_mul, mul_comm]
  exact mul_le_mul_right (measure_tail_nonneg_ge_half hc M) (gaussMeasure A)

end WeightedSymGaussAndTail

section SummabilityAndDivergence

/-- For $\Delta > 1$, the series $\sum_{k \in \mathbb{Z} \setminus \{0\}} |k|^{-\Delta} |\kappa_k|$
is almost surely summable under `gaussMeasure`. -/
theorem ae_summable_rpow_mul_kappa {Δ : ℝ} (hΔ : 1 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, Summable (fun k : NzInt ↦ |(k : ℝ)| ^ (-Δ) * |kappa k ω|) := by
  let F : NzInt → GaussOmega → ℝ≥0∞ :=
    fun k ω ↦ ENNReal.ofReal (|(k : ℝ)| ^ (-Δ) * |kappa k ω|)
  have hF_meas : ∀ k, AEMeasurable (F k) gaussMeasure := fun k ↦
    ((measurable_const.mul
      (continuous_abs.measurable.comp (measurable_kappa k))).ennreal_ofReal).aemeasurable
  have h_tonelli : ∫⁻ ω, ∑' k : NzInt, F k ω ∂gaussMeasure =
      ∑' k : NzInt, ∫⁻ ω, F k ω ∂gaussMeasure := lintegral_tsum hF_meas
  have h_each : ∀ k : NzInt, ∫⁻ ω, F k ω ∂gaussMeasure =
      ENNReal.ofReal (|(k : ℝ)| ^ (-Δ) * stdGaussianAbsFirstMoment) := fun k ↦ by
    have hint : Integrable (fun ω ↦ |(k : ℝ)| ^ (-Δ) * |kappa k ω|) gaussMeasure :=
      (integrable_kappa k).abs.const_mul _
    have hnn : 0 ≤ᵐ[gaussMeasure] fun ω ↦ |(k : ℝ)| ^ (-Δ) * |kappa k ω| :=
      ae_of_all _ fun ω ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul, integral_abs_kappa_eq]
  have h_sum_real : Summable (fun k : NzInt ↦ |(k : ℝ)| ^ (-Δ) * stdGaussianAbsFirstMoment) :=
    ((Real.summable_abs_int_rpow hΔ).subtype _).mul_right stdGaussianAbsFirstMoment
  have h_lt_top : ∫⁻ ω, ∑' k : NzInt, F k ω ∂gaussMeasure < ⊤ := by
    rw [h_tonelli]
    simp_rw [h_each]
    exact h_sum_real.tsum_ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun k ↦
    (measurable_const.mul (continuous_abs.measurable.comp (measurable_kappa k))).ennreal_ofReal)
    h_lt_top.ne] with ω hω
  have h_nn : ∀ k : NzInt, 0 ≤ |(k : ℝ)| ^ (-Δ) * |kappa k ω| := fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  have hω' : ∑' k : NzInt, (((|(k : ℝ)| ^ (-Δ) * |kappa k ω|).toNNReal : ℝ≥0) : ℝ≥0∞) ≠ ∞ := by
    simpa [F, ENNReal.ofReal] using hω.ne
  rw [ENNReal.tsum_coe_ne_top_iff_summable] at hω'
  exact (NNReal.summable_coe.mpr hω').congr fun k ↦ Real.coe_toNNReal _ (h_nn k)

private lemma tendsto_sum_Icc_rpow_atTop {Δ : ℝ} (hΔ : Δ ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ)) atTop atTop := by
  have hns : ¬ Summable (fun k : ℕ ↦ (k : ℝ) ^ (-Δ)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hns1 : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-Δ)) := by
    rwa [summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-Δ)) 1]
  have h_tend := not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k : ℕ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) |>.mp hns1
  refine h_tend.congr fun N ↦ ?_
  rw [sum_Icc_one_eq_sum_range]

private lemma integrable_min_abs_id_gaussianReal :
    Integrable (fun x : ℝ ↦ min |x| 1) (gaussianReal 0 1) :=
  Integrable.of_bound ((continuous_abs.min continuous_const).measurable.aestronglyMeasurable) 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg x) zero_le_one)]
      exact min_le_right _ _)

private lemma truncAbsMoment_pos :
    0 < ∫ x : ℝ, min |x| 1 ∂gaussianReal 0 1 := by
  refine lt_of_le_of_ne
    (integral_nonneg fun x ↦ le_min (abs_nonneg x) zero_le_one) (fun h0 ↦ ?_)
  have hae : (fun x : ℝ ↦ min |x| 1) =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ le_min (abs_nonneg x) zero_le_one)
      integrable_min_abs_id_gaussianReal).mp h0.symm
  have hae_vol : (fun x : ℝ ↦ min |x| 1) =ᵐ[volume] 0 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hae
  have h_sub : Set.Ioo (1 : ℝ) 2 ⊆ {x : ℝ | min |x| 1 ≠ 0} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq]
    have hx_pos : 0 < min |x| 1 := lt_min (by linarith [hx.1, le_abs_self x]) zero_lt_one
    exact hx_pos.ne'
  have h_null : volume (Set.Ioo (1 : ℝ) 2) = 0 :=
    measure_mono_null h_sub (ae_iff.mp hae_vol)
  rw [Real.volume_Ioo] at h_null
  norm_num at h_null

private lemma ae_tendsto_sum_rpow_mul_abs_symGauss_nonneg {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω|)
        atTop atTop := by
  let c₁ : ℝ := ∫ x : ℝ, min |x| 1 ∂gaussianReal 0 1
  have hc₁_pos : 0 < c₁ := truncAbsMoment_pos
  let Z : ℕ+ → GaussOmega → ℝ := fun k ω ↦ min |symGauss k ω| 1
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (continuous_abs.measurable.comp (measurable_symGauss k)).min measurable_const
  have hZ_ind : iIndepFun Z gaussMeasure :=
    iIndepFun_symGauss.comp (fun _ x ↦ min |x| 1)
      (fun _ ↦ continuous_abs.measurable.min measurable_const)
  have hZ_bdd : ∀ k ω, Z k ω ∈ Set.Icc (0 : ℝ) 1 := fun k ω ↦
    ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩
  have hZ_Lp : ∀ k, MemLp (Z k) 2 gaussMeasure := fun k ↦
    MemLp.of_bound (hZ_meas k).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hZ_bdd k ω).1]; exact (hZ_bdd k ω).2)
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂gaussMeasure = c₁ := fun k ↦
    (hasLaw_symGauss k).integral_comp
      (continuous_abs.min continuous_const).measurable.aestronglyMeasurable
  have hZ_var : ∀ k, Var[Z k; gaussMeasure] ≤ 1 := fun k ↦ by
    have h := variance_le_sq_of_bounded (μ := gaussMeasure)
      (ae_of_all _ (hZ_bdd k)) (hZ_meas k).aemeasurable
    linarith [h]
  let Y : ℕ+ → GaussOmega → ℝ := fun k ω ↦ (k : ℝ) ^ (-Δ) * Z k ω
  have hY_Lp : ∀ k, MemLp (Y k) 2 gaussMeasure := fun k ↦ (hZ_Lp k).const_mul _
  have hY_ind : iIndepFun Y gaussMeasure :=
    hZ_ind.comp (fun k x ↦ (k : ℝ) ^ (-Δ) * x) (fun _ ↦ measurable_const.mul measurable_id)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂gaussMeasure = c₁ * (k : ℝ) ^ (-Δ) := fun k ↦ by
    simp only [Y, integral_const_mul, hZ_mean]; ring
  have hY_var : ∀ k : ℕ+, Var[Y k; gaussMeasure] ≤ (k : ℝ) ^ (-Δ) := fun k ↦ by
    have hv := variance_const_mul ((k : ℝ) ^ (-Δ)) (Z k) gaussMeasure
    have hpow : ((k : ℝ) ^ (-Δ)) ^ 2 ≤ (k : ℝ) ^ (-Δ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (k.pos : 1 ≤ (k : ℕ))
      have hsq : ((k : ℝ) ^ (-Δ)) ^ 2 = (k : ℝ) ^ (-2 * Δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      rw [hsq]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    calc Var[Y k; gaussMeasure] = ((k : ℝ) ^ (-Δ)) ^ 2 * Var[Z k; gaussMeasure] := hv
      _ ≤ ((k : ℝ) ^ (-Δ)) ^ 2 * 1 := mul_le_mul_of_nonneg_left (hZ_var k) (sq_nonneg _)
      _ ≤ (k : ℝ) ^ (-Δ) := by simpa using hpow
  let T : ℕ → GaussOmega → ℝ := fun N ω ↦ ∑ k ∈ Finset.Icc 1 N, Y k.toPNat' ω
  let m : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.Icc 1 N, c₁ * (k : ℝ) ^ (-Δ)
  have hm_tend : Tendsto m atTop atTop := by
    have hm_eq : m = fun N : ℕ ↦ c₁ * ∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-Δ) := by
      ext N; simp [m, Finset.mul_sum]
    rw [hm_eq]
    exact Tendsto.const_mul_atTop hc₁_pos (tendsto_sum_Icc_rpow_atTop hΔ1)
  have hT_bound : ∀ N : ℕ, 1 ≤ N →
      gaussMeasure {ω : GaussOmega | T N ω < m N / 2} ≤ ENNReal.ofReal (4 / (c₁ * m N)) := by
    intro N hN
    have hm_pos : 0 < m N := by
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      have hle : c₁ * ((1 : ℕ) : ℝ) ^ (-Δ) ≤ m N :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg hc₁_pos.le (Real.rpow_nonneg (by positivity) _))
          h1
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
      exact lt_of_lt_of_le hc₁_pos hle
    have hT_eq : T N = ∑ k ∈ Finset.Icc 1 N, Y k.toPNat' := by
      ext ω; simp [T]
    have hT_Lp : MemLp (T N) 2 gaussMeasure := by
      rw [hT_eq]
      exact memLp_finsetSum' (Finset.Icc 1 N) fun k _ ↦ hY_Lp k.toPNat'
    have hT_mean : ∫ ω, T N ω ∂gaussMeasure = m N := by
      rw [hT_eq]
      simp_rw [Finset.sum_apply]
      rw [integral_finsetSum _ fun k _ ↦ (hY_Lp (Nat.toPNat' k)).integrable one_le_two]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [hY_mean, coe_toPNat'_of_pos hk_pos]
    have hT_var : Var[T N; gaussMeasure] ≤ m N / c₁ := by
      have h_pair : (Finset.Icc 1 N : Set ℕ).Pairwise
          fun i j ↦ Y i.toPNat' ⟂ᵢ[gaussMeasure] Y j.toPNat' := by
        intro i hi j hj hij
        have hi_pos : 0 < i := by have := (Finset.mem_Icc.mp hi).1; omega
        have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
        refine hY_ind.indepFun fun heq ↦ hij ?_
        have hcoe := congrArg PNat.val heq
        rwa [coe_toPNat'_of_pos hi_pos, coe_toPNat'_of_pos hj_pos] at hcoe
      have hvs := IndepFun.variance_sum (μ := gaussMeasure)
        (fun k _ ↦ hY_Lp k.toPNat') h_pair
      rw [← hT_eq] at hvs
      rw [hvs]
      calc ∑ k ∈ Finset.Icc 1 N, Var[Y k.toPNat'; gaussMeasure]
          ≤ ∑ k ∈ Finset.Icc 1 N, (k.toPNat' : ℝ) ^ (-Δ) :=
            Finset.sum_le_sum fun k _ ↦ hY_var k.toPNat'
        _ = ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
            rw [coe_toPNat'_of_pos hk_pos]
        _ = m N / c₁ := by
            simp only [m, Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [hc₁_pos.ne']
    have hcheb := meas_ge_le_variance_div_sq hT_Lp (c := m N / 2) (by positivity)
    rw [hT_mean] at hcheb
    have hsub : {ω : GaussOmega | T N ω < m N / 2} ⊆
        {ω : GaussOmega | m N / 2 ≤ |T N ω - m N|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      calc m N / 2 ≤ m N - T N ω := by linarith
        _ ≤ |m N - T N ω| := le_abs_self _
        _ = |T N ω - m N| := abs_sub_comm _ _
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_pow]
    calc Var[T N; gaussMeasure] / ((m N) ^ 2 / 2 ^ 2)
        ≤ (m N / c₁) / ((m N) ^ 2 / 2 ^ 2) :=
          div_le_div_of_nonneg_right hT_var (by positivity)
      _ = 4 / (c₁ * m N) := by field_simp [hm_pos.ne', hc₁_pos.ne']; ring
  have h_bdd_null : ∀ n : ℕ, gaussMeasure {ω : GaussOmega | ∀ N : ℕ, T N ω ≤ (n : ℝ)} = 0 := by
    intro n
    have h_tend_zero : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (4 / (c₁ * m N))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h_mul_tend : Tendsto (fun N ↦ c₁ * m N) atTop atTop :=
        Tendsto.const_mul_atTop hc₁_pos hm_tend
      simpa using Tendsto.const_div_atTop h_mul_tend 4
    refine le_antisymm ?_ bot_le
    refine ge_of_tendsto h_tend_zero ?_
    rw [eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm_tend.eventually_gt_atTop (2 * (n : ℝ)))
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hm_gt : 2 * (n : ℝ) < m N := hN₀ N ((le_max_left N₀ 1).trans hN)
    have hsub : {ω : GaussOmega | ∀ M : ℕ, T M ω ≤ (n : ℝ)} ⊆
        {ω : GaussOmega | T N ω < m N / 2} := fun ω hω ↦ by
      calc T N ω ≤ (n : ℝ) := hω N
        _ < m N / 2 := by linarith
    exact (measure_mono hsub).trans (hT_bound N ((le_max_right N₀ 1).trans hN))
  have h_union_null :
      gaussMeasure (⋃ n : ℕ, {ω : GaussOmega | ∀ N : ℕ, T N ω ≤ (n : ℝ)}) = 0 :=
    measure_iUnion_null_iff.mpr h_bdd_null
  have hae_not_union :
      ∀ᵐ ω ∂gaussMeasure, ω ∉ ⋃ n : ℕ, {ω : GaussOmega | ∀ N : ℕ, T N ω ≤ (n : ℝ)} :=
    compl_mem_ae_iff.mpr h_union_null
  filter_upwards [hae_not_union] with ω hω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hω
  have hT_mono : Monotone (fun N ↦ T N ω) := by
    intro M N hMN
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN) ?_
    intro k _ _
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hZ_bdd k.toPNat' ω).1
  have hT_tend : Tendsto (fun N ↦ T N ω) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge b
    obtain ⟨N, hN⟩ := hω n
    exact ⟨N, fun M hNM ↦ hn.trans (hN.le.trans (hT_mono hNM))⟩
  refine tendsto_atTop_mono (fun N ↦ Finset.sum_le_sum fun k hk ↦ ?_) hT_tend
  have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk_pos
  change (k.toPNat' : ℝ) ^ (-Δ) * min |symGauss k.toPNat' ω| 1 ≤
    (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω|
  rw [hkn]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For any $\Delta \le 1$ and any $k_0 \in \mathbb{N}_+$, the partial sums
$\sum_{k = k_0}^N k^{-\Delta} |g_k|$ diverge to $+\infty$ almost surely. -/
theorem ae_tendsto_sum_rpow_mul_abs_symGauss {Δ : ℝ} (hΔ : Δ ≤ 1) (k₀ : ℕ+) :
    ∀ᵐ ω ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (k₀ : ℕ) N, (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω|)
        atTop atTop := by
  have hae1 : ∀ᵐ ω ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-1 : ℝ) * |symGauss k.toPNat' ω|)
        atTop atTop :=
    ae_tendsto_sum_rpow_mul_abs_symGauss_nonneg zero_le_one le_rfl
  have hae_main : ∀ᵐ ω ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω|)
        atTop atTop := by
    rcases le_or_gt 0 Δ with h0 | h0
    · exact ae_tendsto_sum_rpow_mul_abs_symGauss_nonneg h0 hΔ
    · filter_upwards [hae1] with ω hω
      refine tendsto_atTop_mono (fun N ↦ Finset.sum_le_sum fun k hk ↦ ?_) hω
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) (abs_nonneg _)
  filter_upwards [hae_main] with ω hω
  have hsplit : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω|) -
          ∑ k ∈ Finset.Icc (1 : ℕ) ((k₀ : ℕ) - 1), (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω| =
        ∑ k ∈ Finset.Icc (k₀ : ℕ) N, (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω| := by
    rw [eventually_atTop]
    refine ⟨(k₀ : ℕ), fun N hN ↦ ?_⟩
    have hk0_pos : 1 ≤ (k₀ : ℕ) := Nat.succ_le_of_lt k₀.pos
    have hdisj : Disjoint (Finset.Icc 1 ((k₀ : ℕ) - 1)) (Finset.Icc (k₀ : ℕ) N) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 ((k₀ : ℕ) - 1) ∪ Finset.Icc (k₀ : ℕ) N = Finset.Icc 1 N := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    ring
  exact (hω.atTop_add tendsto_const_nhds).congr' hsplit

/-- For any $\Delta \le 1$, almost surely no tail of $\sum_{k} k^{-\Delta} |g_k|$ is summable. -/
theorem ae_not_summable_rpow_mul_abs_symGauss {Δ : ℝ} (hΔ : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ M : ℕ+,
      ¬ Summable (fun k : {k : ℕ+ // M ≤ k} ↦ (k.1 : ℝ) ^ (-Δ) * |symGauss k.1 ω|) := by
  filter_upwards [ae_tendsto_sum_rpow_mul_abs_symGauss hΔ 1] with ω hω M hsum
  let g : ℕ → {k : ℕ+ // M ≤ k} := fun n ↦
    ⟨(n + (M : ℕ)).toPNat', by
      have hpos : 0 < n + (M : ℕ) := by have := M.pos; omega
      change (M : ℕ) ≤ ((n + (M : ℕ)).toPNat' : ℕ)
      rw [coe_toPNat'_of_pos hpos]; omega⟩
  have hg_inj : Function.Injective g := fun n₁ n₂ h ↦ by
    have h1 : ((g n₁).1 : ℕ) = ((g n₂).1 : ℕ) := congrArg (fun x ↦ (x.1 : ℕ)) h
    have hp1 : 0 < n₁ + (M : ℕ) := by have := M.pos; omega
    have hp2 : 0 < n₂ + (M : ℕ) := by have := M.pos; omega
    dsimp [g] at h1
    rw [coe_toPNat'_of_pos hp1, coe_toPNat'_of_pos hp2] at h1
    omega
  have h_shift : Summable (fun n : ℕ ↦
      ((n + (M : ℕ) : ℕ) : ℝ) ^ (-Δ) * |symGauss (n + (M : ℕ)).toPNat' ω|) := by
    refine (hsum.comp_injective hg_inj).congr fun n ↦ ?_
    have hpos : 0 < n + (M : ℕ) := by have := M.pos; omega
    simp [g, coe_toPNat'_of_pos hpos]
  have h_nat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-Δ) * |symGauss n.toPNat' ω|) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-Δ) * |symGauss n.toPNat' ω|)
      (M : ℕ)).mp h_shift
  have h_bdd := (hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)) _).mp
    ((summable_nat_add_iff 1).mpr h_nat).hasSum
  have h_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω|) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-Δ) *
        |symGauss (n + 1).toPNat' ω| := by
    ext N; exact sum_Icc_one_eq_sum_range _ N
  have hω' : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω|) atTop atTop := hω
  rw [h_eq] at hω'
  exact not_tendsto_atTop_of_tendsto_nhds h_bdd hω'

end SummabilityAndDivergence

section ComplexAndRealProcesses

private lemma summable_pnat_rpow_neg_two_mul {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ)) := by
  have h_nat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 * Δ)) := by
    rw [Real.summable_nat_rpow]; linarith
  exact h_nat.subtype (fun n : ℕ ↦ 0 < n)

private lemma ae_exists_tendsto_sum_pnat_pair_combo {Δ : ℝ} (hΔ : 1 / 2 < Δ)
    (a b : ℕ+ → ℝ) (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, |b k| ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) *
          (a k.toPNat' * kappa (posNz k.toPNat') ω +
           b k.toPNat' * kappa (negNz k.toPNat') ω))
        atTop (𝓝 S) := by
  let Y : ℕ+ → GaussOmega → ℝ := fun k ω ↦
    (k : ℝ) ^ (-Δ) * (a k * kappa (posNz k) ω + b k * kappa (negNz k) ω)
  have hY_ind : iIndepFun Y gaussMeasure :=
    iIndepFun_pairKappa.comp (fun k p ↦ (k : ℝ) ^ (-Δ) * (a k * p.1 + b k * p.2))
      (fun k ↦ by fun_prop)
  have hY_Lp : ∀ k, MemLp (Y k) 2 gaussMeasure := fun k ↦
    (((memLp_kappa (posNz k)).const_mul _).add
      ((memLp_kappa (negNz k)).const_mul _)).const_mul _
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂gaussMeasure = 0 := fun k ↦ by
    simp only [Y, integral_const_mul]
    rw [integral_add ((integrable_kappa _).const_mul _) ((integrable_kappa _).const_mul _),
      integral_const_mul, integral_const_mul, integral_kappa_eq_zero, integral_kappa_eq_zero]
    simp
  have hY_sum : Summable (fun k : ℕ+ ↦ ∫ ω, (Y k ω) ^ 2 ∂gaussMeasure) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ ?_) ((summable_pnat_rpow_neg_two_mul hΔ).mul_left 4)
    have h_pt : ∀ ω, (Y k ω) ^ 2 ≤
        2 * (k : ℝ) ^ (-2 * Δ) * ((kappa (posNz k) ω) ^ 2 + (kappa (negNz k) ω) ^ 2) :=
      fun ω ↦ by
        have hsq : ((k : ℝ) ^ (-Δ)) ^ 2 = (k : ℝ) ^ (-2 * Δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
        have ha2 : (a k) ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (a k)) (ha k) 2
        have hb2 : (b k) ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (b k)) (hb k) 2
        have h2ab : (a k * kappa (posNz k) ω + b k * kappa (negNz k) ω) ^ 2 ≤
            2 * ((a k * kappa (posNz k) ω) ^ 2 + (b k * kappa (negNz k) ω) ^ 2) := by
          nlinarith [sq_nonneg (a k * kappa (posNz k) ω - b k * kappa (negNz k) ω)]
        have h1 : (a k * kappa (posNz k) ω + b k * kappa (negNz k) ω) ^ 2 ≤
            2 * ((kappa (posNz k) ω) ^ 2 + (kappa (negNz k) ω) ^ 2) := by
          refine h2ab.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two)
          · rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) ha2
          · rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hb2
        calc (Y k ω) ^ 2
            = ((k : ℝ) ^ (-Δ)) ^ 2 *
                (a k * kappa (posNz k) ω + b k * kappa (negNz k) ω) ^ 2 := by simp only [Y]; ring
          _ ≤ (k : ℝ) ^ (-2 * Δ) *
                (2 * ((kappa (posNz k) ω) ^ 2 + (kappa (negNz k) ω) ^ 2)) := by
              rw [hsq]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
          _ = 2 * (k : ℝ) ^ (-2 * Δ) * ((kappa (posNz k) ω) ^ 2 + (kappa (negNz k) ω) ^ 2) := by
              ring
    calc ∫ ω, (Y k ω) ^ 2 ∂gaussMeasure
        ≤ ∫ ω, 2 * (k : ℝ) ^ (-2 * Δ) *
            ((kappa (posNz k) ω) ^ 2 + (kappa (negNz k) ω) ^ 2) ∂gaussMeasure :=
          integral_mono ((hY_Lp k).integrable_sq)
            ((((memLp_kappa (posNz k)).integrable_sq).add
              ((memLp_kappa (negNz k)).integrable_sq)).const_mul _) h_pt
      _ = 4 * (k : ℝ) ^ (-2 * Δ) := by
          rw [integral_const_mul, integral_add ((memLp_kappa _).integrable_sq)
            ((memLp_kappa _).integrable_sq), integral_kappa_sq_eq_one, integral_kappa_sq_eq_one]
          ring
  refine (ae_exists_tendsto_sum_pnat_of_summable_sq hY_ind hY_Lp hY_mean hY_sum).mono
    fun ω ⟨S, hS⟩ ↦ ⟨S, hS.congr fun N ↦ Finset.sum_congr rfl fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  simp only [Y, coe_toPNat'_of_pos hk_pos]

private lemma kappaInt_nat_eq_posNz {k : ℕ} (hk : 0 < k) (ω : GaussOmega) :
    kappaInt (k : ℤ) ω = kappa (posNz k.toPNat') ω := by
  have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk
  have : (k : ℤ) = ((posNz k.toPNat' : NzInt) : ℤ) := by simp [hkn]
  rw [this, kappaInt_coe]

private lemma kappaInt_neg_nat_eq_negNz {k : ℕ} (hk : 0 < k) (ω : GaussOmega) :
    kappaInt (-(k : ℤ)) ω = kappa (negNz k.toPNat') ω := by
  have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk
  have : -(k : ℤ) = ((negNz k.toPNat' : NzInt) : ℤ) := by simp [hkn]
  rw [this, kappaInt_coe]

/-- For $\Delta > 1/2$, any frequency map $f : \mathbb{N}_+ \to \mathbb{R}$, and any
$t \in \mathbb{R}$, the complex Gaussian partial sums converge almost surely. -/
theorem ae_exists_tendsto_complex_series {Δ : ℝ} (hΔ : 1 / 2 < Δ) (f : ℕ+ → ℝ) (t : ℝ) :
    ∀ᵐ ω ∂gaussMeasure, ∃ S : ℂ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (((k : ℝ) ^ (-Δ) : ℝ) : ℂ) *
          ((kappaInt (k : ℤ) ω : ℂ) * Complex.exp (Complex.I * t * f k.toPNat') +
           (kappaInt (-(k : ℤ)) ω : ℂ) * Complex.exp (-Complex.I * t * f k.toPNat')))
        atTop (𝓝 S) := by
  let aU : ℕ+ → ℝ := fun k ↦ Real.cos (t * f k)
  let aV : ℕ+ → ℝ := fun k ↦ Real.sin (t * f k)
  let bV : ℕ+ → ℝ := fun k ↦ -Real.sin (t * f k)
  have hU_conv := ae_exists_tendsto_sum_pnat_pair_combo hΔ aU aU
    (fun k ↦ Real.abs_cos_le_one _) (fun k ↦ Real.abs_cos_le_one _)
  have hV_conv := ae_exists_tendsto_sum_pnat_pair_combo hΔ aV bV
    (fun k ↦ Real.abs_sin_le_one _) (fun k ↦ by simpa [bV, abs_neg] using Real.abs_sin_le_one _)
  filter_upwards [hU_conv, hV_conv] with ω ⟨Su, hSu⟩ ⟨Sv, hSv⟩
  refine ⟨(Su : ℂ) + Complex.I * (Sv : ℂ), ?_⟩
  have h_re_im : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
      (((k : ℝ) ^ (-Δ) : ℝ) : ℂ) *
        ((kappaInt (k : ℤ) ω : ℂ) * Complex.exp (Complex.I * t * f k.toPNat') +
         (kappaInt (-(k : ℤ)) ω : ℂ) * Complex.exp (-Complex.I * t * f k.toPNat'))) =
      fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (((k : ℝ) ^ (-Δ) * (aU k.toPNat' * kappa (posNz k.toPNat') ω +
          aU k.toPNat' * kappa (negNz k.toPNat') ω) : ℝ) : ℂ) +
        Complex.I * ∑ k ∈ Finset.Icc 1 N,
          (((k : ℝ) ^ (-Δ) * (aV k.toPNat' * kappa (posNz k.toPNat') ω +
            bV k.toPNat' * kappa (negNz k.toPNat') ω) : ℝ) : ℂ) := by
    ext N
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [kappaInt_nat_eq_posNz hk_pos, kappaInt_neg_nat_eq_negNz hk_pos,
      show Complex.I * (t : ℂ) * (f k.toPNat' : ℂ) =
        ((t * f k.toPNat' : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * (t : ℂ) * (f k.toPNat' : ℂ) =
        ((-(t * f k.toPNat') : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Real.cos_neg, Real.sin_neg, aU, aV, bV]
    push_cast
    ring
  rw [h_re_im]
  have hSu' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
      (((k : ℝ) ^ (-Δ) * (aU k.toPNat' * kappa (posNz k.toPNat') ω +
        aU k.toPNat' * kappa (negNz k.toPNat') ω) : ℝ) : ℂ)) atTop (𝓝 (Su : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_sum] using
      (Complex.continuous_ofReal.tendsto Su).comp hSu
  have hSv' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
      (((k : ℝ) ^ (-Δ) * (aV k.toPNat' * kappa (posNz k.toPNat') ω +
        bV k.toPNat' * kappa (negNz k.toPNat') ω) : ℝ) : ℂ)) atTop (𝓝 (Sv : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_sum] using
      (Complex.continuous_ofReal.tendsto Sv).comp hSv
  exact hSu'.add ((tendsto_const_nhds (x := Complex.I)).mul hSv')

/-- Complex-valued stationary Gaussian process on `GaussOmega`:
$\nu(t) = \lim_{N \to \infty} \sum_{0 < |k| \le N} |k|^{-\Delta} \kappa_k e^{i t n(k)}$. -/
@[expose] noncomputable def gaussProcess (n : ℤ → ℤ) (Δ : ℝ) (t : ℝ) (ω : GaussOmega) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
    ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k))

/-- Unfolding lemma for `gaussProcess`. -/
lemma gaussProcess_def (n : ℤ → ℤ) (Δ : ℝ) (t : ℝ) (ω : GaussOmega) :
    gaussProcess n Δ t ω =
      limUnder atTop (fun N : ℕ ↦ ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k)) :=
  rfl

/-- Real-valued stationary Gaussian process on `GaussOmega` with the same covariance as `ν_Δ`:
$X(t) = \sqrt{2} \lim_{N \to \infty} \sum_{k=1}^N k^{-\Delta}
(\kappa_k \cos(n(k) t) + \kappa_{-k} \sin(n(k) t))$. -/
@[expose] noncomputable def realGaussProcess (n : ℤ → ℤ) (Δ : ℝ) (t : ℝ) (ω : GaussOmega) : ℝ :=
  Real.sqrt 2 * limUnder atTop (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
    (k : ℝ) ^ (-Δ) *
      (kappaInt (k : ℤ) ω * Real.cos (n k * t) + kappaInt (-(k : ℤ)) ω * Real.sin (n k * t)))

/-- Unfolding lemma for `realGaussProcess`. -/
lemma realGaussProcess_def (n : ℤ → ℤ) (Δ : ℝ) (t : ℝ) (ω : GaussOmega) :
    realGaussProcess n Δ t ω =
      Real.sqrt 2 * limUnder atTop (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) *
          (kappaInt (k : ℤ) ω * Real.cos (n k * t) +
           kappaInt (-(k : ℤ)) ω * Real.sin (n k * t))) :=
  rfl

private lemma sum_Icc_neg_erase_zero {α : Type*} [AddCommMonoid α] (F : ℤ → α) (N : ℕ) :
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, F k =
      ∑ k ∈ Finset.Icc 1 N, (F (k : ℤ) + F (-(k : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h_pos_not : ((N + 1 : ℕ) : ℤ) ∉ (Finset.Icc (-(N : ℤ)) N).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc, ne_eq, not_and]; omega
    have h_neg_not : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) ((Finset.Icc (-(N : ℤ)) N).erase 0) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc, ne_eq, not_or]; omega
    have h_eq : (Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ)).erase 0 =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) ((Finset.Icc (-(N : ℤ)) N).erase 0)) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]
      omega
    rw [h_eq, Finset.sum_insert h_neg_not, Finset.sum_insert h_pos_not, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    abel

/-- For $\Delta > 1/2$, the partial sums defining `gaussProcess` converge almost surely to
`gaussProcess n Δ t`. -/
theorem ae_tendsto_gaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    ∀ᵐ ω ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k))
        atTop (𝓝 (gaussProcess n Δ t ω)) := by
  let aU : ℕ+ → ℝ := fun k ↦ Real.cos (t * n k)
  let bU : ℕ+ → ℝ := fun k ↦ Real.cos (t * n (-k))
  let aV : ℕ+ → ℝ := fun k ↦ Real.sin (t * n k)
  let bV : ℕ+ → ℝ := fun k ↦ Real.sin (t * n (-k))
  have hU_conv := ae_exists_tendsto_sum_pnat_pair_combo hΔ aU bU
    (fun k ↦ Real.abs_cos_le_one _) (fun k ↦ Real.abs_cos_le_one _)
  have hV_conv := ae_exists_tendsto_sum_pnat_pair_combo hΔ aV bV
    (fun k ↦ Real.abs_sin_le_one _) (fun k ↦ Real.abs_sin_le_one _)
  filter_upwards [hU_conv, hV_conv] with ω ⟨Su, hSu⟩ ⟨Sv, hSv⟩
  have h_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
      ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k))
      atTop (𝓝 ((Su : ℂ) + Complex.I * (Sv : ℂ))) := by
    have h_eq : (fun N : ℕ ↦ ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) * Complex.exp (Complex.I * t * n k)) =
        fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
          (((k : ℝ) ^ (-Δ) * (aU k.toPNat' * kappa (posNz k.toPNat') ω +
            bU k.toPNat' * kappa (negNz k.toPNat') ω) : ℝ) : ℂ) +
          Complex.I * ∑ k ∈ Finset.Icc 1 N,
            (((k : ℝ) ^ (-Δ) * (aV k.toPNat' * kappa (posNz k.toPNat') ω +
              bV k.toPNat' * kappa (negNz k.toPNat') ω) : ℝ) : ℂ) := by
      ext N
      rw [sum_Icc_neg_erase_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk_pos
      have habs1 : |((k : ℤ) : ℝ)| = (k : ℝ) := by simp
      have habs2 : |((-(k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by simp
      rw [kappaInt_nat_eq_posNz hk_pos, kappaInt_neg_nat_eq_negNz hk_pos, habs1, habs2,
        show Complex.I * (t : ℂ) * ((n (k : ℤ) : ℤ) : ℂ) =
          ((t * n (k : ℤ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (t : ℂ) * ((n (-(k : ℤ)) : ℤ) : ℂ) =
          ((t * n (-(k : ℤ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [aU, bU, aV, bV, hkn]
      push_cast
      ring
    rw [h_eq]
    have hSu' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (((k : ℝ) ^ (-Δ) * (aU k.toPNat' * kappa (posNz k.toPNat') ω +
          bU k.toPNat' * kappa (negNz k.toPNat') ω) : ℝ) : ℂ)) atTop (𝓝 (Su : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_sum] using
        (Complex.continuous_ofReal.tendsto Su).comp hSu
    have hSv' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (((k : ℝ) ^ (-Δ) * (aV k.toPNat' * kappa (posNz k.toPNat') ω +
          bV k.toPNat' * kappa (negNz k.toPNat') ω) : ℝ) : ℂ)) atTop (𝓝 (Sv : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_sum] using
        (Complex.continuous_ofReal.tendsto Sv).comp hSv
    exact hSu'.add ((tendsto_const_nhds (x := Complex.I)).mul hSv')
  rwa [gaussProcess_def, h_tend.limUnder_eq]

/-- For $\Delta > 1/2$, the partial sums defining `realGaussProcess` converge almost surely, so the
series converges to `realGaussProcess n Δ t`. -/
theorem ae_tendsto_realGaussProcess (n : ℤ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    ∀ᵐ ω ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) *
          (kappaInt (k : ℤ) ω * Real.cos (n k * t) + kappaInt (-(k : ℤ)) ω * Real.sin (n k * t)))
        atTop (𝓝 (realGaussProcess n Δ t ω)) := by
  let a : ℕ+ → ℝ := fun k ↦ Real.cos (n k * t)
  let b : ℕ+ → ℝ := fun k ↦ Real.sin (n k * t)
  filter_upwards [ae_exists_tendsto_sum_pnat_pair_combo hΔ a b
    (fun k ↦ Real.abs_cos_le_one _) (fun k ↦ Real.abs_sin_le_one _)] with ω ⟨S, hS⟩
  have hS' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
      (k : ℝ) ^ (-Δ) *
        (kappaInt (k : ℤ) ω * Real.cos (n k * t) + kappaInt (-(k : ℤ)) ω * Real.sin (n k * t)))
      atTop (𝓝 S) := by
    refine hS.congr fun N ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk_pos
    rw [kappaInt_nat_eq_posNz hk_pos, kappaInt_neg_nat_eq_negNz hk_pos]
    simp only [a, b, hkn]
    ring
  rw [realGaussProcess_def, hS'.limUnder_eq]
  exact tendsto_const_nhds.mul hS'

end ComplexAndRealProcesses

section ZeroOneLaw

/-- **Kolmogorov 0-1 tail law** on `GaussOmega`: every event measurable with respect to the tail
$\sigma$-algebra of the paired Gaussian blocks $\{(\kappa_k, \kappa_{-k})\}_{k \ge N}$ has
probability $0$ or $1$. -/
theorem measure_tail_eq_zero_or_one_of_symGauss {E : Set GaussOmega}
    (hE : MeasurableSet[limsup (fun N : ℕ ↦
      MeasurableSpace.comap
        (fun ω (k : {k : ℕ+ // N ≤ (k : ℕ)}) ↦ (kappa (posNz k.1) ω, kappa (negNz k.1) ω))
        inferInstance) atTop] E) :
    gaussMeasure E = 0 ∨ gaussMeasure E = 1 := by
  let s : ℕ → MeasurableSpace GaussOmega := fun n ↦
    MeasurableSpace.comap (pairKappa n.succPNat) inferInstance
  have hs_le : ∀ n : ℕ, s n ≤ (inferInstance : MeasurableSpace GaussOmega) := fun n ↦
    measurable_iff_comap_le.mp (measurable_pairKappa n.succPNat)
  have hs_ind : iIndep s gaussMeasure :=
    (iIndepFun_pairKappa.precomp Nat.succPNat_injective).iIndep
  let t : ℕ → MeasurableSpace GaussOmega := fun N ↦
    MeasurableSpace.comap (fun ω (k : {k : ℕ+ // N ≤ (k : ℕ)}) ↦ pairKappa k.1 ω) inferInstance
  have ht_le : ∀ n : ℕ, t (n + 1) ≤ ⨆ m ≥ n, s m := fun n ↦ by
    let mSup : MeasurableSpace GaussOmega := ⨆ m ≥ n, s m
    have hm : @Measurable GaussOmega ({k : ℕ+ // n + 1 ≤ (k : ℕ)} → ℝ × ℝ) mSup inferInstance
        (fun ω (k : {k : ℕ+ // n + 1 ≤ (k : ℕ)}) ↦ pairKappa k.1 ω) := by
      refine @measurable_pi_iff _ _ _ mSup _ _ |>.mpr fun ⟨k, hk⟩ ↦ ?_
      have hk_le : n + 1 ≤ (k : ℕ) := hk
      have hk_pos : 1 ≤ (k : ℕ) := k.pos
      have hm_ge : n ≤ (k : ℕ) - 1 := by omega
      have hsucc : ((k : ℕ) - 1).succPNat = k := by
        apply Subtype.ext
        change (k : ℕ) - 1 + 1 = (k : ℕ)
        omega
      have hm_le : s ((k : ℕ) - 1) ≤ mSup := le_iSup₂ (f := fun m _ ↦ s m) ((k : ℕ) - 1) hm_ge
      have hm_s : @Measurable GaussOmega (ℝ × ℝ) (s ((k : ℕ) - 1)) inferInstance
          (pairKappa ((k : ℕ) - 1).succPNat) :=
        @measurable_iff_comap_le GaussOmega (ℝ × ℝ) (s ((k : ℕ) - 1)) inferInstance _ |>.mpr le_rfl
      rw [hsucc] at hm_s
      exact hm_s.mono hm_le le_rfl
    exact fun _ ⟨_, hu, hs⟩ ↦ hs ▸ hm hu
  have h_anti : Antitone t := fun N₁ N₂ hN ↦ by
    let m₁ : MeasurableSpace GaussOmega := t N₁
    have hm : @Measurable GaussOmega ({k : ℕ+ // N₂ ≤ (k : ℕ)} → ℝ × ℝ) m₁ inferInstance
        (fun ω (k : {k : ℕ+ // N₂ ≤ (k : ℕ)}) ↦ pairKappa k.1 ω) := by
      refine @measurable_pi_iff _ _ _ m₁ _ _ |>.mpr fun ⟨k, hk⟩ ↦ ?_
      have ht1 : @Measurable GaussOmega ({j : ℕ+ // N₁ ≤ (j : ℕ)} → ℝ × ℝ) m₁ inferInstance
          (fun ω (j : {j : ℕ+ // N₁ ≤ (j : ℕ)}) ↦ pairKappa j.1 ω) :=
        @measurable_iff_comap_le GaussOmega ({j : ℕ+ // N₁ ≤ (j : ℕ)} → ℝ × ℝ)
          m₁ inferInstance _ |>.mpr le_rfl
      exact @Measurable.comp _ _ _ m₁ inferInstance inferInstance
        (fun x : {j : ℕ+ // N₁ ≤ (j : ℕ)} → ℝ × ℝ ↦
          x (⟨k, hN.trans hk⟩ : {j : ℕ+ // N₁ ≤ (j : ℕ)}))
        (fun ω (j : {j : ℕ+ // N₁ ≤ (j : ℕ)}) ↦ pairKappa j.1 ω)
        (measurable_pi_apply (⟨k, hN.trans hk⟩ : {j : ℕ+ // N₁ ≤ (j : ℕ)})) ht1
    exact fun _ ⟨_, hu, hs⟩ ↦ hs ▸ hm hu
  have h_limsup_le : limsup t atTop ≤ limsup s atTop := by
    have h1 : limsup t atTop ≤ ⨅ n : ℕ, t (n + 1) := by
      refine le_iInf fun n ↦ limsSup_le_of_le (by isBoundedDefault) ?_
      rw [eventually_map, eventually_atTop]
      exact ⟨n + 1, fun N hN ↦ h_anti hN⟩
    have h2 : (⨅ n : ℕ, ⨆ m ≥ n, s m) ≤ limsup s atTop := by
      rw [limsup_eq_iInf_iSup_of_nat]
    exact h1.trans ((iInf_mono ht_le).trans h2)
  exact measure_zero_or_one_of_measurableSet_limsup_atTop hs_le hs_ind (h_limsup_le E hE)

end ZeroOneLaw

end Papers.arxiv_2110_01998
