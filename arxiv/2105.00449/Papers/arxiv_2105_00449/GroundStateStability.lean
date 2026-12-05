module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Akira Sakai,
   Hisayoshi Toyokawa, Yuki Ueda, "Stability of energy landscape for Ising models",
   arXiv:2105.00449, https://arxiv.org/abs/2105.00449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00449.OrderPreservation
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Ground State Stability Under Hamiltonian Perturbations

Probabilistic ground-state energy-gap bounds for finite-graph Ising Hamiltonians with i.i.d.
standard Gaussian couplings and external fields under $\delta$-perturbations, proved under
standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2105.00449».abs_isingEnergy_sub_le`,
  `Papers.«arxiv-2105.00449».isingEnergy_groundState_sub_le`: uniform $L^\infty$ perturbation
  bound $|H_\delta(\sigma) - H(\sigma)| \le \delta k_G$ and ground-state gap estimate
  $0 \le H(\tilde{\sigma}_G) - H(\sigma_G) \le 2\delta k_G$.
- `Papers.«arxiv-2105.00449».regularizedGamma_half_eq_chiSquaredIntegral`,
  `Papers.«arxiv-2105.00449».cdf_chiSquaredMeasure_eq_regularizedGamma`,
  `Papers.«arxiv-2105.00449».prob_lt_eq_regularizedGamma_of_hasLaw_sum_sq_gaussian`: bridges
  between `TauCeti.regularizedGamma` and the chi-squared cumulative distribution function.
- `Papers.«arxiv-2105.00449».prob_groundState_gap_ge_prob_totalMargin`,
  `Papers.«arxiv-2105.00449».prob_groundState_gap_ge_prob_couplingsEnergy`,
  `Papers.«arxiv-2105.00449».prob_groundState_gap_le_of_Linfty`: first-approach ($L^\infty$)
  lower bound on $\mathbb{P}(0 \le H(\tilde{\sigma}_G) - H(\sigma_G) \le \varepsilon R_H)$.
- `Papers.«arxiv-2105.00449».isingEnergy_groundState_sub_le_link_spin`,
  `Papers.«arxiv-2105.00449».card_linkDiffSet_le_maxDegree_mul_min`,
  `Papers.«arxiv-2105.00449».card_linkDiffSet_add_spinDiffSet_le_of_one_le_maxDegree`,
  `Papers.«arxiv-2105.00449».card_linkDiffSet_add_spinDiffSet_le`: combinatorial link and spin
  overlap bounds on $|W_{\sigma,\tau}| + |D_{\sigma,\tau}|$.
- `Papers.«arxiv-2105.00449».isingEnergy_bot_groundState_sub_le`,
  `Papers.«arxiv-2105.00449».prob_groundState_gap_le_of_orderPreservation`: second-approach
  (order-preservation) lower bound on the ground-state stability probability for all finite simple
  graphs, covering both $1 \le \deg G$ and edgeless graphs ($\deg G = 0$).

## Source correspondence
From `Paper_Stability.tex` (`arXiv:2105.00449`):
- Section 3.2.1 (`sec:FA`, lines 359–414): `abs_isingEnergy_sub_le`,
  `isingEnergy_groundState_sub_le`, `regularizedGamma_half_eq_chiSquaredIntegral`,
  `prob_groundState_gap_ge_prob_totalMargin`, `prob_groundState_gap_ge_prob_couplingsEnergy`,
  `prob_groundState_gap_le_of_Linfty` (Theorem `thmLinfty`).
- Section 3.2.2 (`sec:SA`, lines 418–508): `isingEnergy_groundState_sub_le_link_spin`
  (equation `eq:OPbound`), `card_linkDiffSet_le_maxDegree_mul_min` (Lemma `lem2`),
  `card_linkDiffSet_add_spinDiffSet_le` (Proposition `prop:unif_W+D`, repaired with
  `1 ≤ G.maxDegree ∨ IsEmpty V`), `isingEnergy_bot_groundState_sub_le`,
  `prob_groundState_gap_le_of_orderPreservation` (Theorem `thmop`).

## Formalization Notes
- Proposition 3.6 (`Paper_Stability.tex`, lines 468–473) is false for nonempty
  edgeless graphs (`G.maxDegree = 0`), because line 483–484 multiplies $|D_{\sigma,\tau}| > |V|/2$
  by $-(\deg G - 1) = +1 > 0$. Here `card_linkDiffSet_add_spinDiffSet_le` records the sharp
  hypothesis `1 ≤ G.maxDegree ∨ IsEmpty V`, while `prob_groundState_gap_le_of_orderPreservation`
  is still proved unconditionally for all finite simple graphs via
  `isingEnergy_bot_groundState_sub_le`. See `Papers/arxiv_2105_00449/Errata.lean`.
-/

public section

namespace Papers.arxiv_2105_00449

open Finset ProbabilityTheory SimpleGraph MeasureTheory TauCeti TauCeti.Probability

section FirstApproach

variable {V : Type*}

/-- Uniform $L^\infty$ perturbation bound: under a $\delta$-perturbation,
$|H_\delta(\sigma) - H(\sigma)| \le \delta k_G$ for every spin configuration $\sigma$. -/
theorem abs_isingEnergy_sub_le [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {δ : ℝ} {J J' : G.edgeSet → ℝ} {h h' : V → ℝ}
    (hpert : IsPerturbedWithin G δ J J' h h') (σ : V → Bool) :
    |isingEnergy G J' h' σ - isingEnergy G J h σ| ≤ δ * (graphSizeParam G : ℝ) := by
  have ⟨hJ, hh⟩ := (isPerturbedWithin_iff G δ J J' h h').mp hpert
  have hdiff :
      isingEnergy G J' h' σ - isingEnergy G J h σ =
        ∑ b : G.edgeSet, (J b - J' b) * edgeSpinProd σ b.1 +
          ∑ x : V, (h x - h' x) * isingSpin (σ x) := by
    simp only [isingEnergy_def]
    have hE :
        ∑ b : G.edgeSet, (J b - J' b) * edgeSpinProd σ b.1 =
          ∑ b : G.edgeSet, J b * edgeSpinProd σ b.1 -
            ∑ b : G.edgeSet, J' b * edgeSpinProd σ b.1 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hV :
        ∑ x : V, (h x - h' x) * isingSpin (σ x) =
          ∑ x : V, h x * isingSpin (σ x) - ∑ x : V, h' x * isingSpin (σ x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have hE_le : ∑ b : G.edgeSet, |(J b - J' b) * edgeSpinProd σ b.1| ≤
      (Fintype.card G.edgeSet : ℝ) * δ := by
    calc ∑ b : G.edgeSet, |(J b - J' b) * edgeSpinProd σ b.1|
        = ∑ b : G.edgeSet, |J b - J' b| := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [abs_mul, abs_edgeSpinProd, mul_one]
      _ ≤ ∑ _b : G.edgeSet, δ := Finset.sum_le_sum fun b _ ↦ hJ b
      _ = (Fintype.card G.edgeSet : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hV_le : ∑ x : V, |(h x - h' x) * isingSpin (σ x)| ≤ (Fintype.card V : ℝ) * δ := by
    calc ∑ x : V, |(h x - h' x) * isingSpin (σ x)|
        = ∑ x : V, |h x - h' x| := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [abs_mul, abs_isingSpin, mul_one]
      _ ≤ ∑ _x : V, δ := Finset.sum_le_sum fun x _ ↦ hh x
      _ = (Fintype.card V : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc |isingEnergy G J' h' σ - isingEnergy G J h σ|
      = |∑ b : G.edgeSet, (J b - J' b) * edgeSpinProd σ b.1 +
          ∑ x : V, (h x - h' x) * isingSpin (σ x)| := by rw [hdiff]
    _ ≤ |∑ b : G.edgeSet, (J b - J' b) * edgeSpinProd σ b.1| +
          |∑ x : V, (h x - h' x) * isingSpin (σ x)| := abs_add_le _ _
    _ ≤ ∑ b : G.edgeSet, |(J b - J' b) * edgeSpinProd σ b.1| +
          ∑ x : V, |(h x - h' x) * isingSpin (σ x)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (Fintype.card G.edgeSet : ℝ) * δ + (Fintype.card V : ℝ) * δ := add_le_add hE_le hV_le
    _ = δ * (graphSizeParam G : ℝ) := by
        rw [graphSizeParam_def, Nat.cast_add]; ring

/-- Uniform ground-state energy gap bound: if $\sigma_G$ and $\tilde{\sigma}_G$ are ground states
of $H$ and $H_\delta$ respectively, then
$0 \le H(\tilde{\sigma}_G) - H(\sigma_G) \le 2\delta k_G$. -/
theorem isingEnergy_groundState_sub_le [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {δ : ℝ} {J J' : G.edgeSet → ℝ} {h h' : V → ℝ}
    (hpert : IsPerturbedWithin G δ J J' h h')
    {σG σG' : V → Bool}
    (hσG : IsGroundState (isingEnergy G J h) σG)
    (hσG' : IsGroundState (isingEnergy G J' h') σG') :
    0 ≤ isingEnergy G J h σG' - isingEnergy G J h σG ∧
      isingEnergy G J h σG' - isingEnergy G J h σG ≤ 2 * δ * (graphSizeParam G : ℝ) := by
  have hnonneg : 0 ≤ isingEnergy G J h σG' - isingEnergy G J h σG :=
    sub_nonneg.mpr (isGroundState_le hσG σG')
  have hpert1 : isingEnergy G J h σG' - isingEnergy G J' h' σG' ≤ δ * (graphSizeParam G : ℝ) := by
    have h1 := abs_isingEnergy_sub_le G hpert σG'
    rw [abs_sub_comm] at h1
    exact (le_abs_self _).trans h1
  have hpert2 : isingEnergy G J' h' σG - isingEnergy G J h σG ≤ δ * (graphSizeParam G : ℝ) :=
    (le_abs_self _).trans (abs_isingEnergy_sub_le G hpert σG)
  have hgs : isingEnergy G J' h' σG' - isingEnergy G J' h' σG ≤ 0 :=
    sub_nonpos.mpr (isGroundState_le hσG' σG)
  refine ⟨hnonneg, ?_⟩
  linarith

/-- Explicit chi-squared integral formula for `TauCeti.regularizedGamma (s / 2) (x / 2)`:
for $s > 0$, it equals $(2^{s/2}\Gamma(s/2))^{-1} \int_0^x t^{s/2-1} e^{-t/2}\,dt$ for $x \ge 0$,
and $0$ for $x < 0$. -/
theorem regularizedGamma_half_eq_chiSquaredIntegral (s x : ℝ) (_hs : 0 < s) :
    regularizedGamma (s / 2) (x / 2) =
      if 0 ≤ x then
        (2 ^ (s / 2) * Real.Gamma (s / 2))⁻¹ *
          ∫ t in (0 : ℝ)..x, t ^ (s / 2 - 1) * Real.exp (-t / 2)
      else 0 := by
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    rw [regularizedGamma_eq_div, lowerIncompleteGamma_eq_integral (by positivity)]
    have hcongr :
        ∫ u in (0 : ℝ)..(x / 2), u ^ (s / 2 - 1) * Real.exp (-u) =
          (2 : ℝ) ^ (-(s / 2 - 1)) *
            ∫ u in (0 : ℝ)..(x / 2), (2 * u) ^ (s / 2 - 1) * Real.exp (-(2 * u) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ x / 2)] at hu
        exact hu.1
      have hexp : Real.exp (-(2 * u) / 2) = Real.exp (-u) := by ring_nf
      rw [hexp, Real.mul_rpow (by positivity) hu0]
      have hpow : (2 : ℝ) ^ (-(s / 2 - 1)) * (2 : ℝ) ^ (s / 2 - 1) = 1 := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      calc u ^ (s / 2 - 1) * Real.exp (-u)
          = ((2 : ℝ) ^ (-(s / 2 - 1)) * (2 : ℝ) ^ (s / 2 - 1)) *
              (u ^ (s / 2 - 1) * Real.exp (-u)) := by rw [hpow, one_mul]
        _ = (2 : ℝ) ^ (-(s / 2 - 1)) *
              ((2 : ℝ) ^ (s / 2 - 1) * u ^ (s / 2 - 1) * Real.exp (-u)) := by ring
    have hmul :
        (2 : ℝ) * ∫ u in (0 : ℝ)..(x / 2), (2 * u) ^ (s / 2 - 1) * Real.exp (-(2 * u) / 2) =
          ∫ t in (0 : ℝ)..x, t ^ (s / 2 - 1) * Real.exp (-t / 2) := by
      have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := x / 2)
        (f := fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-t / 2)) (2 : ℝ)
      simpa [show (2 : ℝ) * (x / 2) = x by ring] using h
    have hpow2 : (2 : ℝ) ^ (-(s / 2 - 1)) = 2 * (2 ^ (s / 2))⁻¹ := by
      rw [show -(s / 2 - 1) = 1 + -(s / 2) by ring, Real.rpow_add two_pos,
        Real.rpow_one, Real.rpow_neg two_pos.le]
    rw [hcongr, hpow2]
    have hsub :
        2 * (2 ^ (s / 2))⁻¹ *
            ∫ u in (0 : ℝ)..(x / 2), (2 * u) ^ (s / 2 - 1) * Real.exp (-(2 * u) / 2) =
          (2 ^ (s / 2))⁻¹ *
            ∫ t in (0 : ℝ)..x, t ^ (s / 2 - 1) * Real.exp (-t / 2) := by
      rw [← hmul]
      ring
    rw [hsub, div_eq_mul_inv, mul_inv]
    ring
  · simp only [hx, ↓reduceIte]
    exact regularizedGamma_eq_zero_of_nonpos_right (s / 2) (by linarith)

/-- Bridge between `cdf (chiSquaredMeasure s)` and `TauCeti.regularizedGamma`. -/
theorem cdf_chiSquaredMeasure_eq_regularizedGamma (s x : ℝ) (hs : 0 < s) :
    cdf (chiSquaredMeasure s) x = regularizedGamma (s / 2) (x / 2) :=
  cdf_chiSquaredMeasure_eq hs x

/-- For a nonempty finite family of independent standard Gaussian random variables, the strict
lower tail probability of the sum of squares equals `regularizedGamma`. -/
theorem prob_lt_eq_regularizedGamma_of_hasLaw_sum_sq_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] (hcard : 0 < Fintype.card ι) {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (c : ℝ) :
    P.real {ω | ∑ i : ι, X i ω ^ 2 < c} =
      regularizedGamma ((Fintype.card ι : ℝ) / 2) (c / 2) := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : ι, X i ω ^ 2
  have hS : HasLaw S (chiSquaredMeasure (Fintype.card ι)) P :=
    iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  have _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ι : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  have hmap : P (S ⁻¹' Set.Iio c) = chiSquaredMeasure (Fintype.card ι) (Set.Iio c) := by
    rw [← hS.map_eq, Measure.map_apply_of_aemeasurable hS.aemeasurable measurableSet_Iio]
  have hreal : P.real {ω | S ω < c} = (chiSquaredMeasure (Fintype.card ι)).real (Set.Iio c) := by
    change P.real (S ⁻¹' Set.Iio c) = _
    simp only [Measure.real_def, hmap]
  have hIic :
      chiSquaredMeasure (Fintype.card ι) (Set.Iic c) =
        chiSquaredMeasure (Fintype.card ι) (Set.Iio c) := by
    have hunion : Set.Iic c = Set.Iio c ∪ {c} := Set.Iio_union_right.symm
    have hdisj : Disjoint (Set.Iio c) ({c} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]
      exact Set.notMem_Iio.mpr le_rfl
    rw [hunion, measure_union hdisj (measurableSet_singleton c),
      chiSquaredMeasure_singleton hk c, add_zero]
  have hreal_ic :
      (chiSquaredMeasure (Fintype.card ι)).real (Set.Iio c) =
        (chiSquaredMeasure (Fintype.card ι)).real (Set.Iic c) := by
    simp only [Measure.real_def, hIic]
  rw [hreal, hreal_ic, ← cdf_eq_real, cdf_chiSquaredMeasure_eq_regularizedGamma _ c hk]

/-- For a nonempty graph with independent standard Gaussian couplings and external fields, the
upper tail probability of `couplingsEnergy` equals `1 - regularizedGamma`. -/
theorem prob_couplingsEnergy_ge_eq_one_sub_regularizedGamma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (hk_pos : 0 < graphSizeParam G)
    {J : G.edgeSet → Ω → ℝ} {h : V → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim J h) P)
    (hJ_law : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    (hh_law : ∀ x, HasLaw (h x) (gaussianReal 0 1) P)
    (c : ℝ) :
    P.real {ω | c ≤ couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)} =
      1 - regularizedGamma ((graphSizeParam G : ℝ) / 2) (c / 2) := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : G.edgeSet ⊕ V, Sum.elim J h i ω ^ 2
  have hS_eq : ∀ ω, S ω = couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) := fun ω ↦ by
    simp [S, couplingsEnergy_def, Fintype.sum_sum_type]
  have hcard : 0 < Fintype.card (G.edgeSet ⊕ V) := by
    rw [Fintype.card_sum, ← graphSizeParam_def]
    exact hk_pos
  have hcard_eq : (Fintype.card (G.edgeSet ⊕ V) : ℝ) = (graphSizeParam G : ℝ) := by
    rw [Fintype.card_sum, ← graphSizeParam_def]
  have hlaw_sum : ∀ i : G.edgeSet ⊕ V, HasLaw (Sum.elim J h i) (gaussianReal 0 1) P :=
    Sum.rec hJ_law hh_law
  have hS_law : HasLaw S (chiSquaredMeasure (Fintype.card (G.edgeSet ⊕ V))) P :=
    iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw_sum
  have hnull : NullMeasurableSet {ω | S ω < c} P := by
    change NullMeasurableSet (S ⁻¹' Set.Iio c) P
    exact hS_law.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
  have hcompl : {ω | c ≤ S ω} = {ω | S ω < c}ᶜ := by
    ext ω
    simp [not_lt]
  have huniv : P.real Set.univ = 1 := by
    simp [Measure.real_def]
  have hcompl_eq : P.real {ω | c ≤ S ω} = 1 - P.real {ω | S ω < c} := by
    rw [hcompl, measureReal_compl₀ hnull, huniv]
  have hlt := prob_lt_eq_regularizedGamma_of_hasLaw_sum_sq_gaussian hcard hindep hlaw_sum c
  simp_rw [← hS_eq]
  rw [hcompl_eq, hlt, hcard_eq]

/-- Pointwise comparison reducing the ground-state energy gap event to the total-margin event
$\{\delta k_G \le \frac{1}{2}\varepsilon R_H\}$. -/
theorem prob_groundState_gap_ge_prob_totalMargin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {δ ε : ℝ} {J J' : G.edgeSet → Ω → ℝ} {h h' : V → Ω → ℝ}
    (hpert : ∀ ω, IsPerturbedWithin G δ (fun b ↦ J b ω) (fun b ↦ J' b ω)
      (fun x ↦ h x ω) (fun x ↦ h' x ω))
    {σG σG' : Ω → V → Bool}
    (hσG : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω))
    (hσG' : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) :
    P.real {ω | δ * (graphSizeParam G : ℝ) ≤
        (1 / 2 : ℝ) * ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} ≤
      P.real {ω |
        0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
          isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
            ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} := by
  refine measureReal_mono fun ω hω ↦ ?_
  change δ * (graphSizeParam G : ℝ) ≤
    (1 / 2 : ℝ) * ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) at hω
  have hgap := isingEnergy_groundState_sub_le G (hpert ω) (hσG ω) (hσG' ω)
  exact ⟨hgap.1, by linarith⟩

/-- Pointwise comparison reducing the ground-state energy gap event to the coupling-norm event
$\{\delta k_G \le \frac{1}{2}\varepsilon \sqrt{v_H}\}$. -/
theorem prob_groundState_gap_ge_prob_couplingsEnergy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {δ ε : ℝ} (hε : 0 ≤ ε) {J J' : G.edgeSet → Ω → ℝ} {h h' : V → Ω → ℝ}
    (hpert : ∀ ω, IsPerturbedWithin G δ (fun b ↦ J b ω) (fun b ↦ J' b ω)
      (fun x ↦ h x ω) (fun x ↦ h' x ω))
    {σG σG' : Ω → V → Bool}
    (hσG : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω))
    (hσG' : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) :
    P.real {ω | δ * (graphSizeParam G : ℝ) ≤
        (1 / 2 : ℝ) * ε *
          Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} ≤
      P.real {ω |
        0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
          isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
            ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (prob_groundState_gap_ge_prob_totalMargin G hpert hσG hσG')
  change δ * (graphSizeParam G : ℝ) ≤
    (1 / 2 : ℝ) * ε * Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) at hω
  have hsqrt := sqrt_couplingsEnergy_le_totalMargin G (fun b ↦ J b ω) (fun x ↦ h x ω)
  have hmul : (1 / 2 : ℝ) * ε * Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) ≤
      (1 / 2 : ℝ) * ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) :=
    mul_le_mul_of_nonneg_left hsqrt (by positivity)
  exact hω.trans hmul

/-- First-approach ($L^\infty$) probabilistic ground-state stability bound: for i.i.d. standard
Gaussian couplings and external fields,
$\mathbb{P}(0 \le H(\tilde{\sigma}_G) - H(\sigma_G) \le \varepsilon R_H) \ge
1 - \gamma(k_G; (2\delta k_G / \varepsilon)^2)$. -/
theorem prob_groundState_gap_le_of_Linfty
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {J J' : G.edgeSet → Ω → ℝ} {h h' : V → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim J h) P)
    (hJ_law : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    (hh_law : ∀ x, HasLaw (h x) (gaussianReal 0 1) P)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hpert : ∀ ω, IsPerturbedWithin G δ (fun b ↦ J b ω) (fun b ↦ J' b ω)
      (fun x ↦ h x ω) (fun x ↦ h' x ω))
    {σG σG' : Ω → V → Bool}
    (hσG : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω))
    (hσG' : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) :
    1 - regularizedGamma ((graphSizeParam G : ℝ) / 2)
        (((2 * δ * (graphSizeParam G : ℝ) / ε) ^ 2) / 2) ≤
      P.real {ω |
        0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
          isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
            ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} := by
  by_cases hk : graphSizeParam G = 0
  · have hreg : regularizedGamma ((graphSizeParam G : ℝ) / 2)
        (((2 * δ * (graphSizeParam G : ℝ) / ε) ^ 2) / 2) = 0 := by
      rw [hk]
      exact regularizedGamma_eq_zero_of_nonpos_left (by norm_num) _
    have huniv :
        {ω |
          0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
              isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
              isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
              ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro ω
      have hgap := isingEnergy_groundState_sub_le G (hpert ω) (hσG ω) (hσG' ω)
      have htm_nonneg : 0 ≤ totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) :=
        totalMargin_nonneg _
      have hzero : 2 * δ * (graphSizeParam G : ℝ) = 0 := by rw [hk]; simp
      refine ⟨hgap.1, (hgap.2.trans_eq hzero).trans (mul_nonneg hε.le htm_nonneg)⟩
    have huniv1 : P.real Set.univ = 1 := by simp [Measure.real_def]
    rw [hreg, sub_zero, huniv, huniv1]
  · have hk_pos : 0 < graphSizeParam G := Nat.pos_of_ne_zero hk
    let c : ℝ := (2 * δ * (graphSizeParam G : ℝ) / ε) ^ 2
    have heq :=
      prob_couplingsEnergy_ge_eq_one_sub_regularizedGamma G hk_pos hindep hJ_law hh_law c
    have hsub :
        P.real {ω | c ≤ couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)} ≤
          P.real {ω | δ * (graphSizeParam G : ℝ) ≤
            (1 / 2 : ℝ) * ε *
              Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} := by
      refine measureReal_mono fun ω hω ↦ ?_
      change c ≤ couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) at hω
      have hnonneg : 0 ≤ 2 * δ * (graphSizeParam G : ℝ) / ε := by positivity
      have hsq : 2 * δ * (graphSizeParam G : ℝ) / ε ≤
          Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) := by
        rw [← Real.sqrt_sq hnonneg]
        exact Real.sqrt_le_sqrt hω
      calc δ * (graphSizeParam G : ℝ)
          = (1 / 2 : ℝ) * ε * (2 * δ * (graphSizeParam G : ℝ) / ε) := by
            field_simp [ne_of_gt hε]
        _ ≤ (1 / 2 : ℝ) * ε *
              Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    exact heq.symm.le.trans (hsub.trans
      (prob_groundState_gap_ge_prob_couplingsEnergy G hε.le hpert hσG hσG'))

/-- Corollary of `prob_groundState_gap_le_of_Linfty` written with the single-sided energy-gap
event $\{H(\tilde{\sigma}_G) - H(\sigma_G) \le \varepsilon R_H\}$. -/
theorem prob_groundState_gap_sub_le_of_Linfty
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {J J' : G.edgeSet → Ω → ℝ} {h h' : V → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim J h) P)
    (hJ_law : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    (hh_law : ∀ x, HasLaw (h x) (gaussianReal 0 1) P)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hpert : ∀ ω, IsPerturbedWithin G δ (fun b ↦ J b ω) (fun b ↦ J' b ω)
      (fun x ↦ h x ω) (fun x ↦ h' x ω))
    {σG σG' : Ω → V → Bool}
    (hσG : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω))
    (hσG' : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) :
    1 - regularizedGamma ((graphSizeParam G : ℝ) / 2)
        (((2 * δ * (graphSizeParam G : ℝ) / ε) ^ 2) / 2) ≤
      P.real {ω |
        isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
          ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} :=
  (prob_groundState_gap_le_of_Linfty G hindep hJ_law hh_law hδ hε hpert hσG hσG').trans
    (measureReal_mono fun _ hω ↦ hω.2)

end FirstApproach

section SecondApproach

variable {V : Type*}

/-- Overlap-based ground-state energy-gap bound:
$H(\tilde{\sigma}_G) - H(\sigma_G) \le 2\delta(|W_{\sigma_G,\tilde{\sigma}_G}| +
|D_{\sigma_G,\tilde{\sigma}_G}|)$. -/
theorem isingEnergy_groundState_sub_le_link_spin [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {δ : ℝ} {J J' : G.edgeSet → ℝ} {h h' : V → ℝ}
    (hpert : IsPerturbedWithin G δ J J' h h') {σG σG' : V → Bool}
    (hσG' : IsGroundState (isingEnergy G J' h') σG') :
    isingEnergy G J h σG' - isingEnergy G J h σG ≤
      2 * δ * ((linkDiffSet G σG σG').card + (spinDiffSet σG σG').card) :=
  isingEnergy_sub_le_two_mul_delta_add G hpert (isGroundState_le hσG' σG)

private lemma card_linkDiffSet_le_maxDegree_mul_card [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (σ τ : V → Bool) (S : Finset V)
    (hcover : ∀ b ∈ linkDiffSet G σ τ, ∃ x ∈ S, b.1 ∈ G.incidenceSet x) :
    (linkDiffSet G σ τ).card ≤ G.maxDegree * S.card := by
  classical
  have hsub :
      (linkDiffSet G σ τ).image Subtype.val ⊆ S.biUnion (fun x ↦ G.incidenceFinset x) := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨b, hb, rfl⟩ := he
    obtain ⟨x, hxS, hxinc⟩ := hcover b hb
    exact Finset.mem_biUnion.mpr ⟨x, hxS, (G.mem_incidenceFinset).mpr hxinc⟩
  calc (linkDiffSet G σ τ).card
      = ((linkDiffSet G σ τ).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.coe_injective).symm
    _ ≤ (S.biUnion (fun x ↦ G.incidenceFinset x)).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (G.incidenceFinset x).card := Finset.card_biUnion_le
    _ = ∑ x ∈ S, G.degree x :=
        Finset.sum_congr rfl fun x _ ↦ G.card_incidenceFinset_eq_degree x
    _ ≤ ∑ _x ∈ S, G.maxDegree := Finset.sum_le_sum fun x _ ↦ G.degree_le_maxDegree x
    _ = G.maxDegree * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Combinatorial link-disagreement bound:
$|W_{\sigma,\tau}| \le (\deg G) \cdot \min\{|D_{\sigma,\tau}|, |V \setminus D_{\sigma,\tau}|\}$.
-/
theorem card_linkDiffSet_le_maxDegree_mul_min [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (σ τ : V → Bool) :
    (linkDiffSet G σ τ).card ≤
      G.maxDegree * min (spinDiffSet σ τ).card (Fintype.card V - (spinDiffSet σ τ).card) := by
  classical
  have hleft : (linkDiffSet G σ τ).card ≤ G.maxDegree * (spinDiffSet σ τ).card := by
    refine card_linkDiffSet_le_maxDegree_mul_card G σ τ (spinDiffSet σ τ) fun b hb ↦ ?_
    obtain ⟨e, he⟩ := b
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := he
      have hxor := (mem_linkDiffSet_iff_xor G σ τ hxy).mp hb
      rcases hxor with ⟨hx, _⟩ | ⟨hy, _⟩
      · exact ⟨x, hx, hxy, Sym2.mem_mk_left x y⟩
      · exact ⟨y, hy, hxy, Sym2.mem_mk_right x y⟩
  have hright :
      (linkDiffSet G σ τ).card ≤ G.maxDegree * (Fintype.card V - (spinDiffSet σ τ).card) := by
    rw [← card_compl_spinDiffSet σ τ]
    refine card_linkDiffSet_le_maxDegree_mul_card G σ τ (Finset.univ \ spinDiffSet σ τ)
      fun b hb ↦ ?_
    obtain ⟨e, he⟩ := b
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := he
      have hxor := (mem_linkDiffSet_iff_xor G σ τ hxy).mp hb
      rcases hxor with ⟨_, hy⟩ | ⟨_, hx⟩
      · exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, hxy, Sym2.mem_mk_right x y⟩
      · exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩, hxy, Sym2.mem_mk_left x y⟩
  rcases le_total (spinDiffSet σ τ).card (Fintype.card V - (spinDiffSet σ τ).card) with h | h
  · rw [min_eq_left h]; exact hleft
  · rw [min_eq_right h]; exact hright

/-- Uniform overlap cardinality bound for graphs with $1 \le \deg G$:
$|W_{\sigma,\tau}| + |D_{\sigma,\tau}| \le \frac{(\deg G + 1)|V|}{2}$. -/
theorem card_linkDiffSet_add_spinDiffSet_le_of_one_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (hdeg : 1 ≤ G.maxDegree) (σ τ : V → Bool) :
    ((linkDiffSet G σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
      ((G.maxDegree : ℝ) + 1) * (Fintype.card V : ℝ) / 2 := by
  have hmin := card_linkDiffSet_le_maxDegree_mul_min G σ τ
  have hle1 : ((linkDiffSet G σ τ).card : ℝ) ≤
      (G.maxDegree : ℝ) * (spinDiffSet σ τ).card := by
    exact_mod_cast hmin.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  have hle2 : ((linkDiffSet G σ τ).card : ℝ) ≤
      (G.maxDegree : ℝ) * ((Fintype.card V : ℝ) - (spinDiffSet σ τ).card) := by
    have hnat : (linkDiffSet G σ τ).card ≤
        G.maxDegree * (Fintype.card V - (spinDiffSet σ τ).card) :=
      hmin.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
    have hcard : (spinDiffSet σ τ).card ≤ Fintype.card V := card_spinDiffSet_le σ τ
    have hcast : ((G.maxDegree * (Fintype.card V - (spinDiffSet σ τ).card) : ℕ) : ℝ) =
        (G.maxDegree : ℝ) * ((Fintype.card V : ℝ) - (spinDiffSet σ τ).card) := by
      rw [Nat.cast_mul, Nat.cast_sub hcard]
    exact_mod_cast (by exact_mod_cast hnat : ((linkDiffSet G σ τ).card : ℝ) ≤ _).trans_eq hcast
  have hd : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast hdeg
  by_cases hs : ((spinDiffSet σ τ).card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  · nlinarith
  · have hs' : (Fintype.card V : ℝ) / 2 < (spinDiffSet σ τ).card := lt_of_not_ge hs
    nlinarith

/-- Uniform overlap cardinality bound:
$|W_{\sigma,\tau}| + |D_{\sigma,\tau}| \le \frac{(\deg G + 1)|V|}{2}$ whenever
$1 \le \deg G$ or $V$ is empty. -/
theorem card_linkDiffSet_add_spinDiffSet_le [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (hdeg : 1 ≤ G.maxDegree ∨ IsEmpty V)
    (σ τ : V → Bool) :
    ((linkDiffSet G σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
      ((G.maxDegree : ℝ) + 1) * (Fintype.card V : ℝ) / 2 := by
  rcases hdeg with h1 | hV
  · exact card_linkDiffSet_add_spinDiffSet_le_of_one_le_maxDegree G h1 σ τ
  · have hW : (linkDiffSet G σ τ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b _
      obtain ⟨e, _⟩ := b
      induction e using Sym2.ind with
      | _ x _ => exact hV.false x
    have hD : (spinDiffSet σ τ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x _
      exact hV.false x
    let _ := hV
    simp [hW, hD]

private lemma eq_bot_of_maxDegree_eq_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : G.maxDegree = 0) : G = ⊥ := by
  ext x y
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hpos : 0 < G.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨y, (G.mem_neighborFinset x y).mpr hadj⟩
  have hle : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
  omega

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

/-- Deterministic ground-state stability lemma for edgeless graphs ($G = \bot$, $\deg G = 0$):
if $|V| \delta / \varepsilon \le \sqrt{v_H}$, then
$H(\tilde{\sigma}_G) - H(\sigma_G) \le \varepsilon R_H$. -/
theorem isingEnergy_bot_groundState_sub_le [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : G = ⊥) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    {J J' : G.edgeSet → ℝ} {h h' : V → ℝ}
    (hpert : IsPerturbedWithin G δ J J' h h')
    {σG σG' : V → Bool}
    (hσG : IsGroundState (isingEnergy G J h) σG)
    (hσG' : IsGroundState (isingEnergy G J' h') σG')
    (hcond : (Fintype.card V : ℝ) * δ / ε ≤ Real.sqrt (couplingsEnergy G J h)) :
    isingEnergy G J h σG' - isingEnergy G J h σG ≤ ε * totalMargin (isingEnergy G J h) := by
  classical
  have hempty : IsEmpty G.edgeSet := by
    refine ⟨fun ⟨_, he⟩ ↦ ?_⟩
    rw [hG] at he
    simp at he
  have hsum_edge_zero : ∀ (K : G.edgeSet → ℝ) (σ : V → Bool),
      ∑ b : G.edgeSet, K b * edgeSpinProd σ b.1 = 0 := fun _ _ ↦ Finset.sum_eq_zero fun b _ ↦
    False.elim (hempty.false b)
  have hH_eq : ∀ (K : G.edgeSet → ℝ) (f : V → ℝ) (σ : V → Bool),
      isingEnergy G K f σ = -∑ x : V, f x * isingSpin (σ x) := fun K f σ ↦ by
    rw [isingEnergy_def, hsum_edge_zero, neg_zero, zero_sub]
  have hv_eq : couplingsEnergy G J h = ∑ x : V, h x ^ 2 := by
    rw [couplingsEnergy_def, Fintype.sum_empty, zero_add]
  by_cases hε1 : 1 ≤ ε
  · have htm : isingEnergy G J h σG' - isingEnergy G J h σG ≤ totalMargin (isingEnergy G J h) :=
      (le_abs_self _).trans (abs_sub_le_totalMargin (isingEnergy G J h) σG' σG)
    have htm_nonneg : 0 ≤ totalMargin (isingEnergy G J h) := totalMargin_nonneg _
    exact htm.trans (le_mul_of_one_le_left htm_nonneg hε1)
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    rcases isEmpty_or_nonempty V with hV | hV
    · have hσ_eq : σG' = σG := Subsingleton.elim _ _
      rw [hσ_eq, sub_self]
      exact mul_nonneg hε.le (totalMargin_nonneg _)
    · rcases eq_or_lt_of_le hδ with rfl | hδ_pos
      · have hh_eq : h' = h := by
          ext x
          have hx := ((isPerturbedWithin_iff G 0 J J' h h').mp hpert).2 x
          linarith [abs_nonneg (h x - h' x), abs_sub_le_iff.mp hx]
        have hle : isingEnergy G J h σG' ≤ isingEnergy G J h σG := by
          calc isingEnergy G J h σG'
              = isingEnergy G J' h' σG' := by rw [hH_eq, hH_eq, hh_eq]
            _ ≤ isingEnergy G J' h' σG := isGroundState_le hσG' σG
            _ = isingEnergy G J h σG := by rw [hH_eq, hH_eq, hh_eq]
        have hgap_nonpos : isingEnergy G J h σG' - isingEnergy G J h σG ≤ 0 := sub_nonpos.mpr hle
        exact hgap_nonpos.trans (mul_nonneg hε.le (totalMargin_nonneg _))
      · have hflip_gs : ∀ (f : V → ℝ) (σ : V → Bool),
            IsGroundState (isingEnergy G J f) σ →
            ∀ x : V, 0 ≤ f x * isingSpin (σ x) := by
          intro f σ hgs x
          let σ' : V → Bool := Function.update σ x (!σ x)
          have hle := isGroundState_le hgs σ'
          rw [hH_eq, hH_eq] at hle
          have hsum_diff :
              ∑ y : V, f y * isingSpin (σ' y) =
                (∑ y : V, f y * isingSpin (σ y)) - 2 * (f x * isingSpin (σ x)) := by
            have hadd : ∀ g : V → ℝ, ∑ y : V, g y = g x + ∑ y ∈ Finset.univ.erase x, g y :=
              fun g ↦ (Finset.add_sum_erase Finset.univ g (Finset.mem_univ x)).symm
            rw [hadd (fun y ↦ f y * isingSpin (σ' y)), hadd (fun y ↦ f y * isingSpin (σ y))]
            have hrest :
                ∑ y ∈ Finset.univ.erase x, f y * isingSpin (σ' y) =
                  ∑ y ∈ Finset.univ.erase x, f y * isingSpin (σ y) := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
              simp [σ', hyx]
            have hx_val : isingSpin (σ' x) = -isingSpin (σ x) := by
              simp [σ', isingSpin_not]
            rw [hrest, hx_val]
            ring
          linarith
        have hJ_gs_x : ∀ x : V, 0 ≤ h x * isingSpin (σG x) := hflip_gs h σG hσG
        have hJ_abs_x : ∀ x : V, h x * isingSpin (σG x) = |h x| := fun x ↦ by
          have habs : |h x * isingSpin (σG x)| = |h x| := by
            rw [abs_mul, abs_isingSpin, mul_one]
          rw [← habs, abs_of_nonneg (hJ_gs_x x)]
        have hJ'_gs_x : ∀ x : V, 0 ≤ h' x * isingSpin (σG' x) := by
          intro x
          have hgs' : IsGroundState (isingEnergy G J h') σG' := by
            rw [isGroundState_iff]
            intro τ
            calc isingEnergy G J h' σG' = isingEnergy G J' h' σG' := by rw [hH_eq, hH_eq]
              _ ≤ isingEnergy G J' h' τ := isGroundState_le hσG' τ
              _ = isingEnergy G J h' τ := by rw [hH_eq, hH_eq]
          exact hflip_gs h' σG' hgs' x
        let D : Finset V := spinDiffSet σG σG'
        have hneg_of_mem : ∀ x ∈ D, isingSpin (σG' x) = -isingSpin (σG x) := by
          intro x hx
          have hne : σG x ≠ σG' x := (mem_spinDiffSet_iff σG σG' x).mp hx
          have hbeq : σG' x = !σG x := by
            cases h1 : σG x <;> cases h2 : σG' x <;> simp_all
          rw [hbeq, isingSpin_not]
        have hD_le : ∀ x ∈ D, |h x| ≤ δ := by
          intro x hx
          have hneg := hneg_of_mem x hx
          have hle0 : h' x * isingSpin (σG x) ≤ 0 := by
            have := hJ'_gs_x x
            rw [hneg, mul_neg] at this
            linarith
          have hh := ((isPerturbedWithin_iff G δ J J' h h').mp hpert).2 x
          have hdiff : |(h x - h' x) * isingSpin (σG x)| ≤ δ := by
            rwa [abs_mul, abs_isingSpin, mul_one]
          calc |h x| = h x * isingSpin (σG x) := (hJ_abs_x x).symm
            _ ≤ (h x - h' x) * isingSpin (σG x) := by linarith
            _ ≤ |(h x - h' x) * isingSpin (σG x)| := le_abs_self _
            _ ≤ δ := hdiff
        have hgap_eq :
            isingEnergy G J h σG' - isingEnergy G J h σG = 2 * ∑ x ∈ D, |h x| := by
          rw [hH_eq, hH_eq]
          have hsub :
              -∑ x : V, h x * isingSpin (σG' x) - (-∑ x : V, h x * isingSpin (σG x)) =
                ∑ x : V, h x * (isingSpin (σG x) - isingSpin (σG' x)) := by
            rw [neg_sub_neg, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
          have hD_filt : Finset.univ.filter (fun x : V ↦ x ∈ D) = D := by
            ext x; simp
          have hterm :
              ∑ x : V, h x * (isingSpin (σG x) - isingSpin (σG' x)) =
                ∑ x ∈ D, 2 * |h x| := by
            calc ∑ x : V, h x * (isingSpin (σG x) - isingSpin (σG' x))
                = ∑ x : V, if x ∈ D then 2 * |h x| else 0 := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  by_cases hx : x ∈ D
                  · have hneg := hneg_of_mem x hx
                    simp only [hx, ↓reduceIte, hneg, sub_neg_eq_add, ← two_mul]
                    rw [show h x * (2 * isingSpin (σG x)) = 2 * (h x * isingSpin (σG x)) by ring,
                      hJ_abs_x x]
                  · have heq : σG x = σG' x := by
                      by_contra hne
                      exact hx ((mem_spinDiffSet_iff σG σG' x).mpr hne)
                    simp [hx, heq]
              _ = ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∈ D), 2 * |h x| :=
                  (Finset.sum_filter _ _).symm
              _ = ∑ x ∈ D, 2 * |h x| := by rw [hD_filt]
          rw [hsub, hterm, Finset.mul_sum]
        have hmargin_ge : 2 * ∑ x : V, |h x| ≤ totalMargin (isingEnergy G J h) := by
          let ξ₀ : V → Bool := fun x ↦ decide (0 ≤ h x)
          let η₀ : V → Bool := fun x ↦ !ξ₀ x
          have hξ_spin : ∀ x, h x * isingSpin (ξ₀ x) = |h x| := fun x ↦ by
            by_cases hx : 0 ≤ h x
            · simp [ξ₀, hx, abs_of_nonneg hx]
            · have hlt : h x < 0 := lt_of_not_ge hx
              simp [ξ₀, hx, abs_of_neg hlt]
          have hη_spin : ∀ x, h x * isingSpin (η₀ x) = -|h x| := fun x ↦ by
            simp only [η₀, isingSpin_not, mul_neg, hξ_spin]
          have hdiff : |isingEnergy G J h η₀ - isingEnergy G J h ξ₀| = 2 * ∑ x : V, |h x| := by
            rw [hH_eq, hH_eq]
            simp_rw [hξ_spin, hη_spin, Finset.sum_neg_distrib, neg_neg]
            rw [show (∑ x : V, |h x|) - -∑ x : V, |h x| = 2 * ∑ x : V, |h x| by ring]
            exact abs_of_nonneg
              (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          rw [← hdiff]
          exact abs_sub_le_totalMargin (isingEnergy G J h) η₀ ξ₀
        let n : ℕ := Fintype.card V
        have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos_iff.mpr hV
        have hcond_sq : ((n : ℝ) * δ / ε) ^ 2 ≤ ∑ x : V, h x ^ 2 := by
          have h0 : 0 ≤ (n : ℝ) * δ / ε := by positivity
          have hsq := pow_le_pow_left₀ h0 hcond 2
          rwa [Real.sq_sqrt (couplingsEnergy_nonneg G J h), hv_eq] at hsq
        have hD_lt : D.card < n := by
          by_contra hge
          have hEq : D.card = n := le_antisymm (card_spinDiffSet_le σG σG') (not_lt.mp hge)
          have hD_univ : D = Finset.univ := Finset.eq_univ_of_card D hEq
          have hsum_le : ∑ x : V, h x ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
            calc ∑ x : V, h x ^ 2
                ≤ ∑ _x : V, δ ^ 2 := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  rw [← sq_abs (h x)]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (hD_le x (hD_univ ▸ Finset.mem_univ x)) 2
              _ = (n : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hstrict : (n : ℝ) * δ ^ 2 < ((n : ℝ) * δ / ε) ^ 2 := by
            have h1 : (n : ℝ) * δ ^ 2 ≤ (n : ℝ) ^ 2 * δ ^ 2 := by nlinarith
            have hε2 : ε ^ 2 < 1 := by nlinarith
            have hpos : 0 < (n : ℝ) ^ 2 * δ ^ 2 := by positivity
            have hmul_lt : (n : ℝ) ^ 2 * δ ^ 2 * ε ^ 2 < (n : ℝ) ^ 2 * δ ^ 2 := by nlinarith
            have h2 : (n : ℝ) ^ 2 * δ ^ 2 < (n : ℝ) ^ 2 * δ ^ 2 / ε ^ 2 :=
              (lt_div_iff₀ (sq_pos_of_pos hε)).mpr hmul_lt
            calc (n : ℝ) * δ ^ 2
                ≤ (n : ℝ) ^ 2 * δ ^ 2 := h1
              _ < (n : ℝ) ^ 2 * δ ^ 2 / ε ^ 2 := h2
              _ = ((n : ℝ) * δ / ε) ^ 2 := by ring
          linarith
        have hD_le_sub : (D.card : ℝ) ≤ (n : ℝ) - 1 := by
          have hnat : D.card ≤ n - 1 := Nat.le_pred_of_lt hD_lt
          have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr hV
          have hreal : (D.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub hn1, Nat.cast_one] at hreal
        let A : ℝ := ∑ x ∈ D, |h x|
        let B : ℝ := ∑ x ∈ Finset.univ \ D, |h x|
        have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hA_le : A ≤ (D.card : ℝ) * δ := by
          calc A ≤ ∑ _x ∈ D, δ := Finset.sum_le_sum fun x hx ↦ hD_le x hx
            _ = (D.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hsum_split :
            ∑ x : V, h x ^ 2 = ∑ x ∈ D, h x ^ 2 + ∑ x ∈ Finset.univ \ D, h x ^ 2 := by
          rw [← Finset.sum_sdiff (Finset.subset_univ D), add_comm]
        have hD_sq_le : ∑ x ∈ D, h x ^ 2 ≤ (D.card : ℝ) * δ ^ 2 := by
          calc ∑ x ∈ D, h x ^ 2
              ≤ ∑ _x ∈ D, δ ^ 2 := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                rw [← sq_abs (h x)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hD_le x hx) 2
            _ = (D.card : ℝ) * δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        have hDc_sq_le : ∑ x ∈ Finset.univ \ D, h x ^ 2 ≤ B ^ 2 := by
          have h0 : ∑ x ∈ Finset.univ \ D, |h x| ^ 2 ≤ B ^ 2 :=
            sum_sq_le_sq_sum_of_nonneg (Finset.univ \ D) fun _ _ ↦ abs_nonneg _
          simpa only [sq_abs] using h0
        have hB_sq_ge : ((n : ℝ) * δ / ε) ^ 2 - (D.card : ℝ) * δ ^ 2 ≤ B ^ 2 := by linarith
        have hLHS_sq : ((1 - ε) * A) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 * δ ^ 2 := by
          have h1 : 0 ≤ (1 - ε) * A := mul_nonneg (by linarith) hA_nonneg
          have h2 : (1 - ε) * A ≤ ((n : ℝ) - 1) * δ := by
            calc (1 - ε) * A ≤ (1 - ε) * ((D.card : ℝ) * δ) :=
                  mul_le_mul_of_nonneg_left hA_le (by linarith)
              _ ≤ 1 * ((D.card : ℝ) * δ) :=
                  mul_le_mul_of_nonneg_right (by linarith)
                    (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)
              _ = (D.card : ℝ) * δ := one_mul _
              _ ≤ ((n : ℝ) - 1) * δ := mul_le_mul_of_nonneg_right hD_le_sub hδ_pos.le
          calc ((1 - ε) * A) ^ 2 ≤ (((n : ℝ) - 1) * δ) ^ 2 := pow_le_pow_left₀ h1 h2 2
            _ = ((n : ℝ) - 1) ^ 2 * δ ^ 2 := by ring
        have hRHS_sq : ((n : ℝ) ^ 2 - ((n : ℝ) - 1)) * δ ^ 2 ≤ (ε * B) ^ 2 := by
          have hmul : ε ^ 2 * (((n : ℝ) * δ / ε) ^ 2 - (D.card : ℝ) * δ ^ 2) ≤ ε ^ 2 * B ^ 2 :=
            mul_le_mul_of_nonneg_left hB_sq_ge (sq_nonneg _)
          have heq1 : ε ^ 2 * (((n : ℝ) * δ / ε) ^ 2 - (D.card : ℝ) * δ ^ 2) =
              (n : ℝ) ^ 2 * δ ^ 2 - ε ^ 2 * (D.card : ℝ) * δ ^ 2 := by
            field_simp [ne_of_gt hε]
          have heq2 : ε ^ 2 * B ^ 2 = (ε * B) ^ 2 := by ring
          have hε2 : ε ^ 2 ≤ 1 := by nlinarith
          have hD_nonneg : 0 ≤ (D.card : ℝ) := Nat.cast_nonneg _
          have hterm1 : ε ^ 2 * (D.card : ℝ) ≤ (n : ℝ) - 1 := by
            calc ε ^ 2 * (D.card : ℝ) ≤ 1 * (D.card : ℝ) :=
                  mul_le_mul_of_nonneg_right hε2 hD_nonneg
              _ = (D.card : ℝ) := one_mul _
              _ ≤ (n : ℝ) - 1 := hD_le_sub
          have hterm2 : (ε ^ 2 * (D.card : ℝ)) * δ ^ 2 ≤ ((n : ℝ) - 1) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right hterm1 (sq_nonneg _)
          linarith
        have hmid : ((n : ℝ) - 1) ^ 2 * δ ^ 2 ≤ ((n : ℝ) ^ 2 - ((n : ℝ) - 1)) * δ ^ 2 := by
          have hcoef : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 - ((n : ℝ) - 1) := by nlinarith
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        have hsq_le : ((1 - ε) * A) ^ 2 ≤ (ε * B) ^ 2 := hLHS_sq.trans (hmid.trans hRHS_sq)
        have hAB_rel : (1 - ε) * A ≤ ε * B := by
          have h := (sq_le_sq).mp hsq_le
          rwa [abs_of_nonneg (mul_nonneg (by linarith) hA_nonneg),
            abs_of_nonneg (mul_nonneg hε.le hB_nonneg)] at h
        have hA_le_eps : A ≤ ε * (A + B) := by linarith
        have hsum_AB : A + B = ∑ x : V, |h x| := by
          rw [add_comm]
          exact Finset.sum_sdiff (Finset.subset_univ D)
        calc isingEnergy G J h σG' - isingEnergy G J h σG
            = 2 * A := hgap_eq
          _ ≤ 2 * (ε * (A + B)) := by linarith
          _ = ε * (2 * ∑ x : V, |h x|) := by rw [hsum_AB]; ring
          _ ≤ ε * totalMargin (isingEnergy G J h) := mul_le_mul_of_nonneg_left hmargin_ge hε.le

/-- Order-preservation probabilistic ground-state stability bound: for any finite simple graph
$G$ and i.i.d. standard Gaussian couplings and external fields,
$\mathbb{P}(0 \le H(\tilde{\sigma}_G) - H(\sigma_G) \le \varepsilon R_H) \ge
1 - \gamma(k_G; (\delta |V| (\deg G + 1) / \varepsilon)^2)$. -/
theorem prob_groundState_gap_le_of_orderPreservation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    {J J' : G.edgeSet → Ω → ℝ} {h h' : V → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim J h) P)
    (hJ_law : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    (hh_law : ∀ x, HasLaw (h x) (gaussianReal 0 1) P)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hpert : ∀ ω, IsPerturbedWithin G δ (fun b ↦ J b ω) (fun b ↦ J' b ω)
      (fun x ↦ h x ω) (fun x ↦ h' x ω))
    {σG σG' : Ω → V → Bool}
    (hσG : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω))
    (hσG' : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) :
    1 - regularizedGamma ((graphSizeParam G : ℝ) / 2)
        (((δ * (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + 1) / ε) ^ 2) / 2) ≤
      P.real {ω |
        0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
          isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
            ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} := by
  by_cases hk : graphSizeParam G = 0
  · have hreg : regularizedGamma ((graphSizeParam G : ℝ) / 2)
        (((δ * (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + 1) / ε) ^ 2) / 2) = 0 := by
      rw [hk]
      exact regularizedGamma_eq_zero_of_nonpos_left (by norm_num) _
    have huniv :
        {ω |
          0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
              isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
              isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
              ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro ω
      have hgap := isingEnergy_groundState_sub_le G (hpert ω) (hσG ω) (hσG' ω)
      have htm_nonneg : 0 ≤ totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) :=
        totalMargin_nonneg _
      have hzero : 2 * δ * (graphSizeParam G : ℝ) = 0 := by rw [hk]; simp
      refine ⟨hgap.1, (hgap.2.trans_eq hzero).trans (mul_nonneg hε.le htm_nonneg)⟩
    have huniv1 : P.real Set.univ = 1 := by simp [Measure.real_def]
    rw [hreg, sub_zero, huniv, huniv1]
  · have hk_pos : 0 < graphSizeParam G := Nat.pos_of_ne_zero hk
    let c : ℝ := (δ * (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + 1) / ε) ^ 2
    have heq :=
      prob_couplingsEnergy_ge_eq_one_sub_regularizedGamma G hk_pos hindep hJ_law hh_law c
    have hsub :
        P.real {ω | c ≤ couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)} ≤
          P.real {ω |
            0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
              isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
                ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} := by
      refine measureReal_mono fun ω hω ↦ ?_
      change c ≤ couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) at hω
      have hsqrt : δ * (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + 1) / ε ≤
          Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) :=
        Real.le_sqrt_of_sq_le hω
      have hnonneg : 0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
          isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) :=
        sub_nonneg.mpr (isGroundState_le (hσG ω) (σG' ω))
      refine ⟨hnonneg, ?_⟩
      by_cases hdeg : 1 ≤ G.maxDegree
      · have hlink := isingEnergy_groundState_sub_le_link_spin G (hpert ω) (hσG' ω) (σG := σG ω)
        have hcomb :=
          card_linkDiffSet_add_spinDiffSet_le_of_one_le_maxDegree G hdeg (σG ω) (σG' ω)
        have hmul1 :
            2 * δ * (((linkDiffSet G (σG ω) (σG' ω)).card : ℝ) +
                ((spinDiffSet (σG ω) (σG' ω)).card : ℝ)) ≤
              2 * δ * (((G.maxDegree : ℝ) + 1) * (Fintype.card V : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
        have hmul2 :
            2 * δ * (((G.maxDegree : ℝ) + 1) * (Fintype.card V : ℝ) / 2) ≤
              ε * Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) := by
          have h1 :
              2 * δ * (((G.maxDegree : ℝ) + 1) * (Fintype.card V : ℝ) / 2) =
                ε * (δ * (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + 1) / ε) := by
            field_simp [ne_of_gt hε]
          rw [h1]
          exact mul_le_mul_of_nonneg_left hsqrt hε.le
        have hmargin := sqrt_couplingsEnergy_le_totalMargin G (fun b ↦ J b ω) (fun x ↦ h x ω)
        exact hlink.trans (hmul1.trans (hmul2.trans (mul_le_mul_of_nonneg_left hmargin hε.le)))
      · have hdeg0 : G.maxDegree = 0 := Nat.lt_one_iff.mp (not_le.mp hdeg)
        have hbot : G = ⊥ := eq_bot_of_maxDegree_eq_zero G hdeg0
        have hcond' : (Fintype.card V : ℝ) * δ / ε ≤
            Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) := by
          have hsimp : (Fintype.card V : ℝ) * δ / ε =
              δ * (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + 1) / ε := by
            rw [hdeg0]; simp [mul_comm]
          exact hsimp.le.trans hsqrt
        exact isingEnergy_bot_groundState_sub_le G hbot hδ hε (hpert ω) (hσG ω) (hσG' ω) hcond'
    exact heq.symm.le.trans hsub

/-- Corollary of `prob_groundState_gap_le_of_orderPreservation` written with the single-sided
energy-gap event $\{H(\tilde{\sigma}_G) - H(\sigma_G) \le \varepsilon R_H\}$. -/
theorem prob_groundState_gap_sub_le_of_orderPreservation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    {J J' : G.edgeSet → Ω → ℝ} {h h' : V → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim J h) P)
    (hJ_law : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    (hh_law : ∀ x, HasLaw (h x) (gaussianReal 0 1) P)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hpert : ∀ ω, IsPerturbedWithin G δ (fun b ↦ J b ω) (fun b ↦ J' b ω)
      (fun x ↦ h x ω) (fun x ↦ h' x ω))
    {σG σG' : Ω → V → Bool}
    (hσG : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω))
    (hσG' : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) :
    1 - regularizedGamma ((graphSizeParam G : ℝ) / 2)
        (((δ * (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + 1) / ε) ^ 2) / 2) ≤
      P.real {ω |
        isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
          ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} :=
  (prob_groundState_gap_le_of_orderPreservation G hindep hJ_law hh_law hδ hε hpert hσG hσG').trans
    (measureReal_mono fun _ hω ↦ hω.2)

end SecondApproach

section NonVacuity

/-- Intended-domain non-vacuity check on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) and the edgeless
graph on two vertices (`⊥ : SimpleGraph (Fin 2)`): verifies
`card_linkDiffSet_le_maxDegree_mul_min`, `card_linkDiffSet_add_spinDiffSet_le`,
`isingEnergy_groundState_sub_le`, `isingEnergy_bot_groundState_sub_le`, and joint satisfiability of
`prob_groundState_gap_le_of_Linfty` and `prob_groundState_gap_le_of_orderPreservation` on the
standard Gaussian product space. -/
theorem triangle_groundStateStability_sanity :
    let G : SimpleGraph (Fin 3) := ⊤
    let σ : Fin 3 → Bool := fun _ ↦ true
    let τ : Fin 3 → Bool := fun i ↦ i ≠ 0
    1 ≤ G.maxDegree ∧
      ((linkDiffSet G σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
        ((G.maxDegree : ℝ) + 1) * (Fintype.card (Fin 3) : ℝ) / 2 ∧
      (∀ (δ ε : ℝ), 0 ≤ δ → 0 < ε →
        let P : Measure ((G.edgeSet ⊕ Fin 3) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
        let J : G.edgeSet → ((G.edgeSet ⊕ Fin 3) → ℝ) → ℝ := fun b ω ↦ ω (Sum.inl b)
        let h : Fin 3 → ((G.edgeSet ⊕ Fin 3) → ℝ) → ℝ := fun x ω ↦ ω (Sum.inr x)
        let J' : G.edgeSet → ((G.edgeSet ⊕ Fin 3) → ℝ) → ℝ := fun b ω ↦ J b ω + δ
        let h' : Fin 3 → ((G.edgeSet ⊕ Fin 3) → ℝ) → ℝ := fun x ω ↦ h x ω + δ
        ∃ (σG σG' : ((G.edgeSet ⊕ Fin 3) → ℝ) → Fin 3 → Bool),
          (∀ ω, IsGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω)) ∧
          (∀ ω, IsGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) ∧
          1 - regularizedGamma ((graphSizeParam G : ℝ) / 2)
              (((2 * δ * (graphSizeParam G : ℝ) / ε) ^ 2) / 2) ≤
            P.real {ω |
              0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                  isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
                isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                  isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
                  ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} ∧
          1 - regularizedGamma ((graphSizeParam G : ℝ) / 2)
              (((δ * (Fintype.card (Fin 3) : ℝ) * ((G.maxDegree : ℝ) + 1) / ε) ^ 2) / 2) ≤
            P.real {ω |
              0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                  isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
                isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                  isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
                  ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))}) ∧
      (let B : SimpleGraph (Fin 2) := ⊥
       let h₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
       let h₀' : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 2 else 3 / 2
       let σ₀ : Fin 2 → Bool := fun _ ↦ true
       let τ₀ : Fin 2 → Bool := fun _ ↦ true
       IsPerturbedWithin B (1 / 2) 0 0 h₀ h₀' ∧
         IsGroundState (isingEnergy B 0 h₀) σ₀ ∧
         IsGroundState (isingEnergy B 0 h₀') τ₀ ∧
         (Fintype.card (Fin 2) : ℝ) * (1 / 2 : ℝ) / (1 / 2 : ℝ) ≤
           Real.sqrt (couplingsEnergy B 0 h₀) ∧
         isingEnergy B 0 h₀ τ₀ - isingEnergy B 0 h₀ σ₀ ≤
           (1 / 2 : ℝ) * totalMargin (isingEnergy B 0 h₀)) := by
  classical
  dsimp only
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by
    rw [SimpleGraph.maxDegree_top]
    decide
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact card_linkDiffSet_add_spinDiffSet_le (⊤ : SimpleGraph (Fin 3)) (Or.inl (by omega)) _ _
  · intro δ ε hδ hε
    let G : SimpleGraph (Fin 3) := ⊤
    let P : Measure ((G.edgeSet ⊕ Fin 3) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let J : G.edgeSet → ((G.edgeSet ⊕ Fin 3) → ℝ) → ℝ := fun b ω ↦ ω (Sum.inl b)
    let h : Fin 3 → ((G.edgeSet ⊕ Fin 3) → ℝ) → ℝ := fun x ω ↦ ω (Sum.inr x)
    let J' : G.edgeSet → ((G.edgeSet ⊕ Fin 3) → ℝ) → ℝ := fun b ω ↦ J b ω + δ
    let h' : Fin 3 → ((G.edgeSet ⊕ Fin 3) → ℝ) → ℝ := fun x ω ↦ h x ω + δ
    let σG : ((G.edgeSet ⊕ Fin 3) → ℝ) → Fin 3 → Bool := fun ω ↦
      Classical.choose (exists_isGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)))
    let σG' : ((G.edgeSet ⊕ Fin 3) → ℝ) → Fin 3 → Bool := fun ω ↦
      Classical.choose (exists_isGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)))
    have hσG : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω) :=
      fun ω ↦ Classical.choose_spec
        (exists_isGroundState (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)))
    have hσG' : ∀ ω, IsGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω) :=
      fun ω ↦ Classical.choose_spec
        (exists_isGroundState (isingEnergy G (fun b ↦ J' b ω) (fun x ↦ h' x ω)))
    have hindep : iIndepFun (Sum.elim J h) P := by
      have hcoord : iIndepFun (fun i (ω : (G.edgeSet ⊕ Fin 3) → ℝ) ↦ ω i) P :=
        iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
      have hfun : (fun i (ω : (G.edgeSet ⊕ Fin 3) → ℝ) ↦ ω i) = Sum.elim J h := by
        funext i ω
        cases i <;> rfl
      rwa [hfun] at hcoord
    have hJ_law : ∀ b, HasLaw (J b) (gaussianReal 0 1) P := fun b ↦
      ⟨(measurable_pi_apply (Sum.inl b)).aemeasurable, (measurePreserving_eval _ _).map_eq⟩
    have hh_law : ∀ x, HasLaw (h x) (gaussianReal 0 1) P := fun x ↦
      ⟨(measurable_pi_apply (Sum.inr x)).aemeasurable, (measurePreserving_eval _ _).map_eq⟩
    have hpert : ∀ ω, IsPerturbedWithin G δ (fun b ↦ J b ω) (fun b ↦ J' b ω)
        (fun x ↦ h x ω) (fun x ↦ h' x ω) := by
      intro ω
      rw [isPerturbedWithin_iff]
      refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
      · simp [J', sub_add_cancel_left, abs_neg, abs_of_nonneg hδ]
      · simp [h', sub_add_cancel_left, abs_neg, abs_of_nonneg hδ]
    exact ⟨σG, σG', hσG, hσG',
      prob_groundState_gap_le_of_Linfty G hindep hJ_law hh_law hδ hε hpert hσG hσG',
      prob_groundState_gap_le_of_orderPreservation G hindep hJ_law hh_law hδ hε hpert hσG hσG'⟩
  · let B : SimpleGraph (Fin 2) := ⊥
    let h₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
    let h₀' : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 2 else 3 / 2
    let σ₀ : Fin 2 → Bool := fun _ ↦ true
    let τ₀ : Fin 2 → Bool := fun _ ↦ true
    have hpert : IsPerturbedWithin B (1 / 2) 0 0 h₀ h₀' := by
      rw [isPerturbedWithin_iff]
      refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
      · norm_num
      · fin_cases x <;> norm_num [h₀, h₀']
    have hgs₀ : IsGroundState (isingEnergy B 0 h₀) σ₀ := by
      rw [isGroundState_iff]
      intro τ
      rw [isingEnergy_def, isingEnergy_def]
      have hE0 : ∀ (σ : Fin 2 → Bool),
          ∑ b : B.edgeSet, (0 : B.edgeSet → ℝ) b * edgeSpinProd σ b.1 = 0 := fun _ ↦
        Finset.sum_eq_zero fun b _ ↦ by simp
      rw [hE0 σ₀, hE0 τ, neg_zero, zero_sub, zero_sub, neg_le_neg_iff, Fin.sum_univ_two,
        Fin.sum_univ_two]
      cases τ 0 <;> cases τ 1 <;> norm_num [h₀, σ₀]
    have hgs₀' : IsGroundState (isingEnergy B 0 h₀') τ₀ := by
      rw [isGroundState_iff]
      intro τ
      rw [isingEnergy_def, isingEnergy_def]
      have hE0 : ∀ (σ : Fin 2 → Bool),
          ∑ b : B.edgeSet, (0 : B.edgeSet → ℝ) b * edgeSpinProd σ b.1 = 0 := fun _ ↦
        Finset.sum_eq_zero fun b _ ↦ by simp
      rw [hE0 τ₀, hE0 τ, neg_zero, zero_sub, zero_sub, neg_le_neg_iff, Fin.sum_univ_two,
        Fin.sum_univ_two]
      cases τ 0 <;> cases τ 1 <;> norm_num [h₀', τ₀]
    have hcond : (Fintype.card (Fin 2) : ℝ) * (1 / 2 : ℝ) / (1 / 2 : ℝ) ≤
        Real.sqrt (couplingsEnergy B 0 h₀) := by
      have hv : couplingsEnergy B 0 h₀ = 10 := by
        rw [couplingsEnergy_def]
        have hE0 : ∑ b : B.edgeSet, (0 : B.edgeSet → ℝ) b ^ 2 = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp
        rw [hE0, zero_add, Fin.sum_univ_two]
        norm_num [h₀]
      rw [hv]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      have hsq : (2 : ℝ) * (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [hsq]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    exact ⟨hpert, hgs₀, hgs₀', hcond,
      isingEnergy_bot_groundState_sub_le B rfl (by norm_num) (by norm_num) hpert hgs₀ hgs₀' hcond⟩

end NonVacuity

end Papers.arxiv_2105_00449
