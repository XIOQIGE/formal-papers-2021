module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Hyperbolic Coefficient Inverse Problem, Liouville Reduction, and Data Propagation

This module formalizes the 1D hyperbolic coefficient inverse problem (CIP), the `C⁴` travel-time
diffeomorphism, the Liouville transformation and coefficient recovery ODE, the causal Volterra
integral equation and characteristic jump, the characteristic shift to the overdetermined nonlocal
nonlinear boundary value problem, absorbing boundary conditions, ray-interval and dimensionless
rescaling, near-field propagation, and delay-and-sum / postprocessing operators from
`arXiv:2103.10431v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_10431.IsAdmissibleCoeff1D`, `sampleAdmissibleCoeff1D`, `rescaledRayCoeff`,
  `slantRangeRaySection`: admissible `C³` profiles `c : ℝ → ℝ` valued in `[1, cbar]` on `(0, 1)`
  and `1` outside, nontrivial witness, and central-line `(0, a)` rescaling across `N` rays.
* `Papers.arxiv_2103_10431.travelTime`, `invTravelTime`: `C⁴` travel-time bijection `y(x)` and
  its `C⁴` inverse `x(y)`.
* `Papers.arxiv_2103_10431.liouvilleQ`, `liouvillePotential`, `liouvilleField`,
  `liouville_pde_iff`, `inv_liouvilleQ_solves_ivp`, `eq_of_linear_second_order_ivp`: Liouville
  transformation `(w, Q, p)`, second-order PDE equivalence, and unique recovery of `(Q, x, c)`.
* `Papers.arxiv_2103_10431.heavisideStep`, `IsCausalVolterraSolution`,
  `IsCausalVolterraSolution.characteristic_limits`, `isCausalVolterraSolution_zero_potential`:
  causal Volterra wave integral equation, lightcone jump `w(y, |y|) = 1 / 2` and right limits, and
  zero-potential witness.
* `Papers.arxiv_2103_10431.charShiftField`, `timeDerivField`, `nonlocalPDEOn`,
  `timeDerivField_solves_nonlocal_bvp`, `timeDerivField_solves_nonlocal_bvp_witness`:
  characteristic shift `v(y, t) = w(y, t + y)`, nonlocal nonlinear BVP for
  `V(y, t) = ∂_t v(y, t)`, and non-vacuity witnesses.
* `Papers.arxiv_2103_10431.absorbingBCLeft`, `absorbingBCRight`, `dimensionlessCoeff`,
  `timeShiftPropagate`, `spatialFourierModeEq`, `spatialFourierModeEq_exp`,
  `spatialFourierMode_propagation`, `spatialFourierSynthesis_eq_timeShift`, `delaySumTruncate`,
  `slantPostprocessInner`, `slantPostprocessComp`: absorbing BCs, dimensionless rescaling,
  frequency/time-shift propagation, and thresholding.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Sections 4 & 4.1
  (``, ``, `\eqref{cc}`–`\eqref{pp2}`, Remark 3 ``,
  Remarks 4 & 5, Remark 6 ``) and Section 5 (preamble `\eqref{eq:1}`,
  `\eqref{eq:dimenless}`, Section 5.1 data propagation and `\eqref{trunc}`, and Section 5.2
  slant-range postprocessing).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Set
open scoped Topology

/-! ### Admissible 1D dielectric wave-speed coefficients -/

/-- Admissible 1D hyperbolic PDE coefficient `c : ℝ → ℝ` with upper bound `cbar > 1`: `c` is `C³`
on `ℝ`, takes values in `[1, cbar]` on `(0, 1)`, and equals `1` on `(-∞, 0] ∪ [1, ∞)`. -/
def IsAdmissibleCoeff1D (cbar : ℝ) (c : ℝ → ℝ) : Prop :=
  1 < cbar ∧ ContDiff ℝ 3 c ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, c x ∈ Icc 1 cbar) ∧ ∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → c x = 1

@[simp]
theorem isAdmissibleCoeff1D_iff {cbar : ℝ} {c : ℝ → ℝ} :
    IsAdmissibleCoeff1D cbar c ↔
      1 < cbar ∧ ContDiff ℝ 3 c ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, c x ∈ Icc 1 cbar) ∧ ∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → c x = 1 :=
  Iff.rfl

/-- Every admissible 1D coefficient satisfies `1 ≤ c(x)` on all of `ℝ`. -/
theorem IsAdmissibleCoeff1D.one_le {cbar : ℝ} {c : ℝ → ℝ}
    (hc : IsAdmissibleCoeff1D cbar c) (x : ℝ) : 1 ≤ c x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [hc.2.2.2 x (Or.inl hx)]
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [hc.2.2.2 x (Or.inr hx1)]
    · exact (hc.2.2.1 x ⟨hx, hx1⟩).1

/-- Every admissible 1D coefficient satisfies `c(x) ≤ cbar` on all of `ℝ`. -/
theorem IsAdmissibleCoeff1D.le_cbar {cbar : ℝ} {c : ℝ → ℝ}
    (hc : IsAdmissibleCoeff1D cbar c) (x : ℝ) : c x ≤ cbar := by
  rcases le_or_gt x 0 with hx | hx
  · rw [hc.2.2.2 x (Or.inl hx)]; exact hc.1.le
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [hc.2.2.2 x (Or.inr hx1)]; exact hc.1.le
    · exact (hc.2.2.1 x ⟨hx, hx1⟩).2

/-- Every admissible 1D coefficient is strictly positive on `ℝ`. -/
theorem IsAdmissibleCoeff1D.pos {cbar : ℝ} {c : ℝ → ℝ}
    (hc : IsAdmissibleCoeff1D cbar c) (x : ℝ) : 0 < c x :=
  lt_of_lt_of_le zero_lt_one (hc.one_le x)

private lemma eq_zero_of_eq_const_outside {n : ℕ} {f : ℝ → ℝ} {a b val : ℝ}
    (hf : ContDiff ℝ n f) (hout : ∀ x : ℝ, x ≤ a ∨ b ≤ x → f x = val)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx : x ≤ a ∨ b ≤ x) :
    iteratedDeriv k f x = 0 := by
  have hcont : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (by exact_mod_cast hkn)
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1) with ⟨m, rfl⟩
  have hlt : ∀ z < a, iteratedDeriv (m + 1) f z = 0 := fun z hz ↦ by
    have heq := Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hz)
      fun w hw ↦ hout w (Or.inl hw.le)
    rw [heq.iteratedDeriv_eq, iteratedDeriv_succ']; simp
  have hgt : ∀ z > b, iteratedDeriv (m + 1) f z = 0 := fun z hz ↦ by
    have heq := Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz)
      fun w hw ↦ hout w (Or.inr hw.le)
    rw [heq.iteratedDeriv_eq, iteratedDeriv_succ']; simp
  rcases hx with hxa | hxb
  · exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr (fun z hz ↦ hlt z hz)
      (by rwa [closure_Iio])
  · exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr (fun z hz ↦ hgt z hz)
      (by rwa [closure_Ioi])

/-- Derivatives up to order `3` of an admissible 1D coefficient vanish on `(-∞, 0] ∪ [1, ∞)`. -/
theorem IsAdmissibleCoeff1D.deriv_eq_zero_of_outside {cbar : ℝ} {c : ℝ → ℝ}
    (hc : IsAdmissibleCoeff1D cbar c) {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv c x = 0 ∧ iteratedDeriv 2 c x = 0 ∧ iteratedDeriv 3 c x = 0 :=
  ⟨by rw [← iteratedDeriv_one]
      exact eq_zero_of_eq_const_outside (n := 3) hc.2.1 hc.2.2.2 le_rfl (by decide) hx,
   eq_zero_of_eq_const_outside (n := 3) hc.2.1 hc.2.2.2 (by decide) (by decide) hx,
   eq_zero_of_eq_const_outside (n := 3) hc.2.1 hc.2.2.2 (by decide) le_rfl hx⟩

private lemma hasDerivAt_posPow_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ (n + 2)) ((n + 2 : ℝ) * (max 0 t) ^ (n + 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : (fun s : ℝ ↦ (max 0 s) ^ (n + 2)) =ᶠ[𝓝 t] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦ by simp [max_eq_left hs.le]
    simpa [max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [max_self, zero_pow (Nat.succ_ne_zero n), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun s : ℝ ↦ s⁻¹ • ((max 0 (0 + s)) ^ (n + 2) - (max 0 (0 : ℝ)) ^ (n + 2))) =ᶠ[
        𝓝[≠] 0] fun s : ℝ ↦ (max 0 s) ^ (n + 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · simp [max_eq_left hlt.le]
      · simp [max_eq_right hgt.le, pow_succ', smul_eq_mul, inv_mul_cancel_left₀ hs]
    have hcont : Continuous (fun s : ℝ ↦ (max 0 s) ^ (n + 1)) := by fun_prop
    have htend : Tendsto (fun s : ℝ ↦ (max 0 s) ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hcont.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    exact htend.congr' hslope.symm
  · have heq : (fun s : ℝ ↦ (max 0 s) ^ (n + 2)) =ᶠ[𝓝 t] fun s ↦ s ^ (n + 2) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by simp [max_eq_right hs.le]
    simpa [max_eq_right ht.le] using (hasDerivAt_pow (n + 2) t).congr_of_eventuallyEq heq

private lemma contDiff_posPow : ∀ n : ℕ, ContDiff ℝ n (fun t : ℝ ↦ (max 0 t) ^ (n + 1))
  | 0 => by simp only [zero_add, pow_one, CharP.cast_eq_zero, contDiff_zero]; fun_prop
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hasDerivAt_posPow_succ n t).differentiableAt, by simp, ?_⟩
      rw [show deriv (fun s : ℝ ↦ (max 0 s) ^ (n + 2)) =
          fun t ↦ (n + 2 : ℝ) * (max 0 t) ^ (n + 1) from
          funext fun t ↦ (hasDerivAt_posPow_succ n t).deriv]
      exact contDiff_const.mul (contDiff_posPow n)

/-- Explicit nontrivial `C³` wave-speed profile equal to `1 + x⁴ (1 - x)⁴` on `(0, 1)` and `1`
outside `(0, 1)`. -/
def sampleAdmissibleCoeff1D (x : ℝ) : ℝ := 1 + (max 0 (x * (1 - x))) ^ 4

/-- `sampleAdmissibleCoeff1D` satisfies `IsAdmissibleCoeff1D 2` and exceeds `1` at `x = 1 / 2`. -/
theorem isAdmissibleCoeff1D_sampleAdmissibleCoeff1D :
    IsAdmissibleCoeff1D 2 sampleAdmissibleCoeff1D ∧ 1 < sampleAdmissibleCoeff1D (1 / 2) := by
  refine ⟨⟨by norm_num, contDiff_const.add ((contDiff_posPow 3).comp (by fun_prop)), ?_, ?_⟩, ?_⟩
  · intro x hx
    have hpos : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)
    simp only [sampleAdmissibleCoeff1D, max_eq_right hpos]
    exact ⟨le_add_of_nonneg_right (pow_nonneg hpos 4),
      by linarith [pow_le_one₀ (n := 4) hpos (by nlinarith [hx.1, hx.2])]⟩
  · intro x hx
    have hnp : x * (1 - x) ≤ 0 := hx.elim (fun h ↦ mul_nonpos_of_nonpos_of_nonneg h (by linarith))
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    simp [sampleAdmissibleCoeff1D, max_eq_left hnp]
  · simp only [sampleAdmissibleCoeff1D]; norm_num

/-- Physical ray-interval wave-speed profile `c(x' / a)` obtained by scaling the normalized
interval `(0, 1)` to `(0, a)` along a central line. -/
noncomputable def rescaledRayCoeff (a : ℝ) (c : ℝ → ℝ) (x' : ℝ) : ℝ := c (x' / a)

theorem rescaledRayCoeff_def (a : ℝ) (c : ℝ → ℝ) :
    rescaledRayCoeff a c = fun x' ↦ c (x' / a) := by rfl

@[simp] theorem rescaledRayCoeff_apply (a : ℝ) (c : ℝ → ℝ) (x' : ℝ) :
    rescaledRayCoeff a c x' = c (x' / a) := by rfl

/-- Rescaling an admissible 1D profile `c` from `(0, 1)` to `(0, a)` (`a > 0`) preserves `C³`
regularity, maps `(0, a)` into `[1, cbar]`, and equals `1` on `(-∞, 0] ∪ [a, ∞)`. -/
theorem rescaledRayCoeff_properties {cbar a : ℝ} {c : ℝ → ℝ}
    (hc : IsAdmissibleCoeff1D cbar c) (ha : 0 < a) :
    ContDiff ℝ 3 (rescaledRayCoeff a c) ∧
      (∀ x' ∈ Ioo 0 a, rescaledRayCoeff a c x' ∈ Icc 1 cbar) ∧
      (∀ x' : ℝ, x' ≤ 0 ∨ a ≤ x' → rescaledRayCoeff a c x' = 1) :=
  ⟨hc.2.1.comp (by fun_prop),
   fun x' hx' ↦ hc.2.2.1 (x' / a) ⟨div_pos hx'.1 ha, (div_lt_one ha).mpr hx'.2⟩,
   fun x' hx' ↦ hc.2.2.2 (x' / a)
     (hx'.imp (fun h ↦ div_nonpos_of_nonpos_of_nonneg h ha.le) fun h ↦ (one_le_div ha).mpr h)⟩

/-- Collection of `N` rescaled 1D dielectric cross-section profiles along central lines on
`(0, a)` forming the slant-range image from `cSeq : Fin N → ℝ → ℝ`. -/
noncomputable def slantRangeRaySection {N : ℕ} (a : ℝ) (cSeq : Fin N → ℝ → ℝ)
    (n : Fin N) (x' : ℝ) : ℝ := rescaledRayCoeff a (cSeq n) x'

theorem slantRangeRaySection_def {N : ℕ} (a : ℝ) (cSeq : Fin N → ℝ → ℝ) (n : Fin N) :
    slantRangeRaySection a cSeq n = rescaledRayCoeff a (cSeq n) := by rfl

@[simp] theorem slantRangeRaySection_apply {N : ℕ} (a : ℝ) (cSeq : Fin N → ℝ → ℝ)
    (n : Fin N) (x' : ℝ) : slantRangeRaySection a cSeq n x' = cSeq n (x' / a) := by rfl

/-- Each cross-section `slantRangeRaySection a cSeq n` of an admissible `N`-ray family is `C³`,
takes values in `[1, cbar]` on `(0, a)`, and equals `1` outside `(0, a)`. -/
theorem slantRangeRaySection_properties {N : ℕ} {cbar a : ℝ} {cSeq : Fin N → ℝ → ℝ}
    (hc : ∀ n : Fin N, IsAdmissibleCoeff1D cbar (cSeq n)) (ha : 0 < a) (n : Fin N) :
    ContDiff ℝ 3 (slantRangeRaySection a cSeq n) ∧
      (∀ x' ∈ Ioo 0 a, slantRangeRaySection a cSeq n x' ∈ Icc 1 cbar) ∧
      (∀ x' : ℝ, x' ≤ 0 ∨ a ≤ x' → slantRangeRaySection a cSeq n x' = 1) :=
  rescaledRayCoeff_properties (hc n) ha

/-! ### Travel-time coordinate diffeomorphism and global inverse -/

/-- Travel-time coordinate `y(x) = ∫₀ˣ √(c(s)) ds`. -/
noncomputable def travelTime (c : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, √(c s)

@[simp] theorem travelTime_zero (c : ℝ → ℝ) : travelTime c 0 = 0 := intervalIntegral.integral_same

/-- Fundamental theorem of calculus for `travelTime`: `y'(x) = √(c(x))`. -/
theorem hasDerivAt_travelTime {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c) (x : ℝ) :
    HasDerivAt (travelTime c) (√(c x)) x := by
  have hcont : Continuous (fun s ↦ √(c s)) := hc.2.1.continuous.sqrt
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

theorem deriv_travelTime {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c) (x : ℝ) :
    deriv (travelTime c) x = √(c x) := (hasDerivAt_travelTime hc x).deriv

/-- The derivative of `travelTime` satisfies `1 ≤ y'(x)` everywhere on `ℝ`. -/
theorem one_le_deriv_travelTime {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c)
    (x : ℝ) : 1 ≤ deriv (travelTime c) x := by
  rw [deriv_travelTime hc]; exact Real.one_le_sqrt.mpr (hc.one_le x)

/-- For an admissible `C³` coefficient `c`, `travelTime c` is `C⁴` on `ℝ`. -/
theorem contDiff_travelTime {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c) :
    ContDiff ℝ 4 (travelTime c) := by
  rw [show (4 : WithTop ℕ∞) = 3 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_travelTime hc x).differentiableAt, by simp, ?_⟩
  rw [show deriv (travelTime c) = fun x ↦ √(c x) from funext (deriv_travelTime hc)]
  exact hc.2.1.sqrt fun x ↦ (hc.pos x).ne'

private lemma le_travelTime_sub {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c)
    {a b : ℝ} (hab : a ≤ b) : b - a ≤ travelTime c b - travelTime c a := by
  have hcont : Continuous (fun s ↦ √(c s)) := hc.2.1.continuous.sqrt
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
  have hsub : travelTime c b - travelTime c a = ∫ s in a..b, √(c s) := by
    dsimp only [travelTime]; linarith
  rw [hsub]
  calc b - a = ∫ _ in a..b, (1 : ℝ) := by simp
    _ ≤ ∫ s in a..b, √(c s) := intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hcont.intervalIntegrable a b) fun s _ ↦ Real.one_le_sqrt.mpr (hc.one_le s)

/-- The travel-time map `y(x)` is strictly increasing on `ℝ`. -/
theorem strictMono_travelTime {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c) :
    StrictMono (travelTime c) := fun _ _ hab ↦ by linarith [le_travelTime_sub hc hab.le]

/-- On `(-∞, 0]`, `travelTime c` coincides with the identity `y(x) = x`. -/
theorem travelTime_eq_id_of_nonpos {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c)
    {x : ℝ} (hx : x ≤ 0) : travelTime c x = x := by
  have hcongr : ∫ s in (0 : ℝ)..x, √(c s) = ∫ _ in (0 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_ge hx] at hs; rw [hc.2.2.2 s (Or.inl hs.2), Real.sqrt_one]
  simpa [travelTime] using hcongr

/-- At `x = 1`, the travel time satisfies `travelTime c 1 ≤ √cbar`. -/
theorem travelTime_one_le_sqrt_cbar {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c) :
    travelTime c 1 ≤ √cbar := by
  have hcont : Continuous (fun s ↦ √(c s)) := hc.2.1.continuous.sqrt
  calc travelTime c 1 = ∫ s in (0 : ℝ)..1, √(c s) := rfl
    _ ≤ ∫ _ in (0 : ℝ)..1, √cbar := intervalIntegral.integral_mono_on zero_le_one
        (hcont.intervalIntegrable 0 1) intervalIntegrable_const
        fun s _ ↦ Real.sqrt_le_sqrt (hc.le_cbar s)
    _ = √cbar := by simp

/-- The travel-time coordinate `travelTime c : ℝ → ℝ` is a global bijection. -/
theorem bijective_travelTime {cbar : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c) :
    Function.Bijective (travelTime c) := by
  refine ⟨(strictMono_travelTime hc).injective, fun y ↦ ?_⟩
  have ha : travelTime c (min 0 y) ≤ y := by
    rw [travelTime_eq_id_of_nonpos hc (min_le_left 0 y)]; exact min_le_right 0 y
  have hb : y ≤ travelTime c (max 0 y) := by
    have hgrow := le_travelTime_sub hc (le_max_left 0 y)
    rw [travelTime_zero, sub_zero, sub_zero] at hgrow
    exact le_trans (le_max_right 0 y) hgrow
  obtain ⟨x, _, hxy⟩ := intermediate_value_Icc (le_trans (min_le_left 0 y) (le_max_left 0 y))
    (contDiff_travelTime hc).continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hxy⟩

private noncomputable def travelTimeOrderIso {cbar : ℝ} (c : ℝ → ℝ)
    (hc : IsAdmissibleCoeff1D cbar c) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (travelTime c) (strictMono_travelTime hc)
    (bijective_travelTime hc).surjective

/-- Global inverse `x(y)` of the travel-time coordinate `y(x) = ∫₀ˣ √(c(s)) ds`. -/
noncomputable def invTravelTime {cbar : ℝ} (c : ℝ → ℝ)
    (hc : IsAdmissibleCoeff1D cbar c) : ℝ → ℝ := (travelTimeOrderIso c hc).symm

@[simp] theorem travelTime_invTravelTime {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    (y : ℝ) : travelTime c (invTravelTime c hc y) = y :=
  (travelTimeOrderIso c hc).apply_symm_apply y

@[simp] theorem invTravelTime_travelTime {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    (x : ℝ) : invTravelTime c hc (travelTime c x) = x :=
  (travelTimeOrderIso c hc).symm_apply_apply x

theorem strictMono_invTravelTime {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c) :
    StrictMono (invTravelTime c hc) := (travelTimeOrderIso c hc).symm.strictMono

@[simp] theorem invTravelTime_zero {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c) :
    invTravelTime c hc 0 = 0 := by simpa using invTravelTime_travelTime c hc 0

/-- On `(-∞, 0]`, the inverse travel-time coordinate satisfies `x(y) = y`. -/
theorem invTravelTime_eq_id_of_nonpos {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    {y : ℝ} (hy : y ≤ 0) : invTravelTime c hc y = y := by
  simpa [travelTime_eq_id_of_nonpos hc hy] using invTravelTime_travelTime c hc y

/-- If `travelTime c x > √cbar`, then `1 < x` and hence `c(x) = 1`. -/
theorem coeff_eq_one_of_sqrt_cbar_lt_travelTime {cbar : ℝ} {c : ℝ → ℝ}
    (hc : IsAdmissibleCoeff1D cbar c) {x : ℝ} (hx : √cbar < travelTime c x) : c x = 1 :=
  hc.2.2.2 x (Or.inr ((strictMono_travelTime hc).lt_iff_lt.mp
    (lt_of_le_of_lt (travelTime_one_le_sqrt_cbar hc) hx)).le)

private lemma invTravelTime_outside_of_outside {cbar : ℝ} {c : ℝ → ℝ}
    (hc : IsAdmissibleCoeff1D cbar c) {y : ℝ} (hy : y ≤ 0 ∨ √cbar ≤ y) :
    invTravelTime c hc y ≤ 0 ∨ 1 ≤ invTravelTime c hc y := by
  rcases hy with hy0 | hyc
  · exact Or.inl (by rwa [invTravelTime_eq_id_of_nonpos c hc hy0])
  · right
    have h1 := (strictMono_invTravelTime c hc).monotone
      (le_trans (travelTime_one_le_sqrt_cbar hc) hyc)
    rwa [invTravelTime_travelTime] at h1

/-- Derivative of the inverse travel-time map: `x'(y) = 1 / √(c(x(y)))`. -/
theorem hasDerivAt_invTravelTime {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    (y : ℝ) : HasDerivAt (invTravelTime c hc) (1 / √(c (invTravelTime c hc y))) y := by
  set x := invTravelTime c hc y
  have hstrict : HasStrictDerivAt (travelTime c) (√(c x)) x :=
    (contDiff_travelTime hc).contDiffAt.hasStrictDerivAt (hasDerivAt_travelTime hc x) (by decide)
  have hinv := hstrict.to_local_left_inverse (Real.sqrt_pos.mpr (hc.pos x)).ne'
    (Filter.Eventually.of_forall (invTravelTime_travelTime c hc))
  rw [travelTime_invTravelTime c hc y, ← one_div] at hinv; exact hinv.hasDerivAt

@[simp] theorem deriv_invTravelTime {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    (y : ℝ) : deriv (invTravelTime c hc) y = 1 / √(c (invTravelTime c hc y)) :=
  (hasDerivAt_invTravelTime c hc y).deriv

/-- The inverse travel-time map `x(y)` is a `C⁴` diffeomorphism on `ℝ`. -/
theorem contDiff_invTravelTime {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c) :
    ContDiff ℝ 4 (invTravelTime c hc) := by
  let hhomeo : ℝ ≃ₜ ℝ := (travelTimeOrderIso c hc).toHomeomorph
  have hcoe : (hhomeo : ℝ → ℝ) = travelTime c := rfl
  change ContDiff ℝ 4 (hhomeo.symm : ℝ → ℝ)
  exact hhomeo.contDiff_symm_deriv (f' := fun x ↦ √(c x))
    (fun x ↦ (Real.sqrt_pos.mpr (hc.pos x)).ne')
    (fun x ↦ hcoe ▸ hasDerivAt_travelTime hc x) (hcoe ▸ contDiff_travelTime hc)

/-! ### Liouville transformation and coefficient recovery ODE -/

/-- Liouville amplitude factor `Q(y) = c(x(y)) ^ (-1/4)`. -/
noncomputable def liouvilleQ {cbar : ℝ} (c : ℝ → ℝ)
    (hc : IsAdmissibleCoeff1D cbar c) (y : ℝ) : ℝ := (c (invTravelTime c hc y)) ^ (-(1 / 4 : ℝ))

/-- Liouville potential `p(y) = Q''(y) / Q(y) - 2 (Q'(y) / Q(y))²`. -/
noncomputable def liouvillePotential {cbar : ℝ} (c : ℝ → ℝ)
    (hc : IsAdmissibleCoeff1D cbar c) (y : ℝ) : ℝ :=
  deriv (deriv (liouvilleQ c hc)) y / liouvilleQ c hc y -
    2 * (deriv (liouvilleQ c hc) y / liouvilleQ c hc y) ^ 2

/-- Liouville-transformed wave field `w(y, t) = u(x(y), t) c(x(y)) ^ (1/4)`. -/
noncomputable def liouvilleField {cbar : ℝ} (c : ℝ → ℝ)
    (hc : IsAdmissibleCoeff1D cbar c) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u (invTravelTime c hc p.1, p.2) * (c (invTravelTime c hc p.1)) ^ (1 / 4 : ℝ)

/-- The Liouville factor `Q(y)` is strictly positive everywhere on `ℝ`. -/
theorem liouvilleQ_pos {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c) (y : ℝ) :
    0 < liouvilleQ c hc y := Real.rpow_pos_of_pos (hc.pos _) _

/-- Identity `x'(y) = Q(y)²` relating `invTravelTime` and `liouvilleQ`. -/
theorem deriv_invTravelTime_eq_liouvilleQ_sq {cbar : ℝ} (c : ℝ → ℝ)
    (hc : IsAdmissibleCoeff1D cbar c) (y : ℝ) :
    deriv (invTravelTime c hc) y = (liouvilleQ c hc y) ^ 2 := by
  rw [deriv_invTravelTime, liouvilleQ]
  have hpos : 0 ≤ c (invTravelTime c hc y) := (hc.pos _).le
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]
  norm_num [Real.rpow_neg hpos, ← Real.sqrt_eq_rpow]

private lemma inv_liouvilleQ_eq_rpow {cbar : ℝ} (c : ℝ → ℝ)
    (hc : IsAdmissibleCoeff1D cbar c) (y : ℝ) :
    (liouvilleQ c hc y)⁻¹ = (c (invTravelTime c hc y)) ^ (1 / 4 : ℝ) := by
  rw [liouvilleQ, Real.rpow_neg (hc.pos _).le, inv_inv]

/-- `liouvilleQ c hc` is `C³` on `ℝ`. -/
theorem contDiff_liouvilleQ {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c) :
    ContDiff ℝ 3 (liouvilleQ c hc) := by
  have hcomp : ContDiff ℝ 3 (fun y ↦ c (invTravelTime c hc y)) :=
    hc.2.1.comp ((contDiff_invTravelTime c hc).of_le (by decide))
  exact contDiff_iff_contDiffAt.mpr fun y ↦ hcomp.contDiffAt.rpow_const_of_ne (hc.pos _).ne'

/-- `liouvillePotential c hc` is `C¹` on `ℝ`. -/
theorem contDiff_liouvillePotential {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c) :
    ContDiff ℝ 1 (liouvillePotential c hc) := by
  have hQ3 : ContDiff ℝ 3 (liouvilleQ c hc) := contDiff_liouvilleQ c hc
  have hQ1 : ContDiff ℝ 1 (liouvilleQ c hc) := hQ3.of_le (by decide)
  have hdQ2 : ContDiff ℝ 2 (deriv (liouvilleQ c hc)) := (contDiff_succ_iff_deriv.mp hQ3).2.2
  have hddQ1 : ContDiff ℝ 1 (deriv (deriv (liouvilleQ c hc))) :=
    (contDiff_succ_iff_deriv.mp hdQ2).2.2
  have hne : ∀ y, liouvilleQ c hc y ≠ 0 := fun y ↦ (liouvilleQ_pos c hc y).ne'
  exact (hddQ1.div hQ1 hne).sub
    (contDiff_const.mul (((hdQ2.of_le (by decide)).div hQ1 hne).pow 2))

/-- Outside `(0, √cbar)`, `Q(y) = 1`, `Q'(y) = 0`, `p(y) = 0`, and `w(y, t) = u(x(y), t)`. -/
theorem liouville_outside_identities {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    (u : ℝ × ℝ → ℝ) {y : ℝ} (hy : y ≤ 0 ∨ √cbar ≤ y) (t : ℝ) :
    liouvilleQ c hc y = 1 ∧ deriv (liouvilleQ c hc) y = 0 ∧
      liouvillePotential c hc y = 0 ∧
      liouvilleField c hc u (y, t) = u (invTravelTime c hc y, t) := by
  have hQ : ∀ z, z ≤ 0 ∨ √cbar ≤ z → liouvilleQ c hc z = 1 := fun z hz ↦ by
    rw [liouvilleQ, hc.2.2.2 _ (invTravelTime_outside_of_outside hc hz), Real.one_rpow]
  have hd1 : deriv (liouvilleQ c hc) y = 0 := by
    rw [← iteratedDeriv_one]
    exact eq_zero_of_eq_const_outside (n := 3) (contDiff_liouvilleQ c hc) hQ le_rfl (by decide) hy
  have hd2 : deriv (deriv (liouvilleQ c hc)) y = 0 := by
    have h2 := eq_zero_of_eq_const_outside (n := 3) (contDiff_liouvilleQ c hc) hQ
      (by decide) (by decide) hy (k := 2)
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  refine ⟨hQ y hy, hd1, by simp [liouvillePotential, hd1, hd2], ?_⟩
  simp [liouvilleField, hc.2.2.2 _ (invTravelTime_outside_of_outside hc hy)]

private lemma hasDerivAt_liouville_slice {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    {u : ℝ × ℝ → ℝ} {t : ℝ} (hu : Differentiable ℝ (fun ξ ↦ u (ξ, t))) (y : ℝ) :
    HasDerivAt (fun η ↦ liouvilleField c hc u (η, t))
      (deriv (fun ξ ↦ u (ξ, t)) (invTravelTime c hc y) * liouvilleQ c hc y -
        u (invTravelTime c hc y, t) * deriv (liouvilleQ c hc) y / (liouvilleQ c hc y) ^ 2) y := by
  have hQd : Differentiable ℝ (liouvilleQ c hc) :=
    ((contDiff_liouvilleQ c hc).of_le (by decide)).differentiable one_ne_zero
  have hfn : (fun η ↦ liouvilleField c hc u (η, t)) =
      fun η ↦ u (invTravelTime c hc η, t) / liouvilleQ c hc η := by
    ext η; rw [liouvilleField, ← inv_liouvilleQ_eq_rpow, div_eq_mul_inv]
  rw [hfn]
  have hux : HasDerivAt (fun η ↦ u (invTravelTime c hc η, t))
      (deriv (fun ξ ↦ u (ξ, t)) (invTravelTime c hc y) * (liouvilleQ c hc y) ^ 2) y := by
    have h1 := (hu (invTravelTime c hc y)).hasDerivAt.comp y (hasDerivAt_invTravelTime c hc y)
    rwa [← deriv_invTravelTime, deriv_invTravelTime_eq_liouvilleQ_sq] at h1
  convert hux.div (hQd y).hasDerivAt (liouvilleQ_pos c hc y).ne' using 1
  have hne := (liouvilleQ_pos c hc y).ne'; field_simp [hne]

/-- At `y = 0`, the Liouville field preserves both Dirichlet and Neumann boundary traces:
`w(0, t) = u(0, t)` and `w_y(0, t) = u_x(0, t)`. -/
theorem liouvilleField_traces_zero {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    {u : ℝ × ℝ → ℝ} {t : ℝ} (hu : Differentiable ℝ (fun ξ ↦ u (ξ, t))) :
    liouvilleField c hc u (0, t) = u (0, t) ∧
      deriv (fun η ↦ liouvilleField c hc u (η, t)) 0 = deriv (fun ξ ↦ u (ξ, t)) 0 := by
  obtain ⟨hQ0, hdQ0, _, hw0⟩ := liouville_outside_identities c hc u (Or.inl le_rfl) t
  rw [invTravelTime_zero] at hw0
  exact ⟨hw0, by
    rw [(hasDerivAt_liouville_slice c hc hu 0).deriv, invTravelTime_zero, hQ0, hdQ0]; ring⟩

/-- Second-order chain-rule PDE equivalence for the Liouville transformation:
`c(x(y)) u_{tt}(x(y), t) = u_{xx}(x(y), t)` holds if and only if
`w_{tt}(y, t) = w_{yy}(y, t) + p(y) w(y, t)`. -/
theorem liouville_pde_iff {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (y t : ℝ) :
    c (invTravelTime c hc y) * deriv (deriv (fun τ ↦ u (invTravelTime c hc y, τ))) t =
      deriv (deriv (fun ξ ↦ u (ξ, t))) (invTravelTime c hc y) ↔
      deriv (deriv (fun τ ↦ liouvilleField c hc u (y, τ))) t =
        deriv (deriv (fun η ↦ liouvilleField c hc u (η, t))) y +
          liouvillePotential c hc y * liouvilleField c hc u (y, t) := by
  set x := invTravelTime c hc; set Q := liouvilleQ c hc
  have hQ3 : ContDiff ℝ 3 Q := contDiff_liouvilleQ c hc
  have hQd : Differentiable ℝ Q := (hQ3.of_le (by decide)).differentiable one_ne_zero
  have hdQd : Differentiable ℝ (deriv Q) := (hQ3.of_le (by decide)).differentiable_deriv_two
  have hu_x2 : ContDiff ℝ 2 (fun ξ ↦ u (ξ, t)) := hu.comp (by fun_prop)
  have hu_xd : Differentiable ℝ (fun ξ ↦ u (ξ, t)) :=
    (hu_x2.of_le (by decide)).differentiable one_ne_zero
  have hdu_xd : Differentiable ℝ (deriv (fun ξ ↦ u (ξ, t))) := hu_x2.differentiable_deriv_two
  have hu_t2 : ContDiff ℝ 2 (fun τ ↦ u (x y, τ)) := hu.comp (by fun_prop)
  have hu_td : Differentiable ℝ (fun τ ↦ u (x y, τ)) :=
    (hu_t2.of_le (by decide)).differentiable one_ne_zero
  have hdu_td : Differentiable ℝ (deriv (fun τ ↦ u (x y, τ))) := hu_t2.differentiable_deriv_two
  have hw_tt : deriv (deriv (fun τ ↦ liouvilleField c hc u (y, τ))) t =
      deriv (deriv (fun τ ↦ u (x y, τ))) t / Q y := by
    have h1 : deriv (fun τ ↦ liouvilleField c hc u (y, τ)) =
        fun τ ↦ deriv (fun s ↦ u (x y, s)) τ / Q y := funext fun τ ↦ by
      have heq : (fun s ↦ liouvilleField c hc u (y, s)) = fun s ↦ u (x y, s) / Q y :=
        funext fun s ↦ by rw [liouvilleField, ← inv_liouvilleQ_eq_rpow, div_eq_mul_inv]
      rw [heq, ((hu_td τ).hasDerivAt.div_const (Q y)).deriv]
    rw [h1, ((hdu_td t).hasDerivAt.div_const (Q y)).deriv]
  have hw_yy : deriv (deriv (fun η ↦ liouvilleField c hc u (η, t))) y =
      deriv (deriv (fun ξ ↦ u (ξ, t))) (x y) * (Q y) ^ 3 -
        liouvillePotential c hc y * liouvilleField c hc u (y, t) := by
    rw [funext fun η ↦ (hasDerivAt_liouville_slice c hc hu_xd η).deriv]
    have hx_d : HasDerivAt x ((Q y) ^ 2) y := by
      rw [← deriv_invTravelTime_eq_liouvilleQ_sq, deriv_invTravelTime]
      exact hasDerivAt_invTravelTime c hc y
    have hterm1 : HasDerivAt (fun η ↦ deriv (fun ξ ↦ u (ξ, t)) (x η) * Q η)
        (deriv (deriv (fun ξ ↦ u (ξ, t))) (x y) * (Q y) ^ 2 * Q y +
          deriv (fun ξ ↦ u (ξ, t)) (x y) * deriv Q y) y := by
      have hc1 := (hdu_xd (x y)).hasDerivAt.comp y hx_d; rw [Function.comp_def] at hc1
      exact hc1.mul (hQd y).hasDerivAt
    have hnum : HasDerivAt (fun η ↦ u (x η, t) * deriv Q η)
        (deriv (fun ξ ↦ u (ξ, t)) (x y) * (Q y) ^ 2 * deriv Q y +
          u (x y, t) * deriv (deriv Q) y) y := by
      have hc2 := (hu_xd (x y)).hasDerivAt.comp y hx_d; rw [Function.comp_def] at hc2
      exact hc2.mul (hdQd y).hasDerivAt
    have hden : HasDerivAt (fun η ↦ (Q η) ^ 2) (2 * Q y * deriv Q y) y := by
      convert (hQd y).hasDerivAt.pow 2 using 1; ring
    have hquot : HasDerivAt (fun η ↦ u (x η, t) * deriv Q η / (Q η) ^ 2)
        (((deriv (fun ξ ↦ u (ξ, t)) (x y) * (Q y) ^ 2 * deriv Q y +
          u (x y, t) * deriv (deriv Q) y) * (Q y) ^ 2 -
          u (x y, t) * deriv Q y * (2 * Q y * deriv Q y)) / ((Q y) ^ 2) ^ 2) y :=
      hnum.div hden (pow_ne_zero 2 (liouvilleQ_pos c hc y).ne')
    rw [(hterm1.fun_sub hquot).deriv, show liouvilleField c hc u (y, t) = u (x y, t) / Q y by
      rw [liouvilleField, ← inv_liouvilleQ_eq_rpow, div_eq_mul_inv], liouvillePotential]
    dsimp only [Q]
    have hne : liouvilleQ c hc y ≠ 0 := (liouvilleQ_pos c hc y).ne'; field_simp [hne]; ring
  have hc_eq : c (x y) = ((Q y) ^ 4)⁻¹ := by
    have hpos : 0 ≤ c (x y) := (hc.pos _).le; dsimp [Q, liouvilleQ]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hpos]; norm_num [Real.rpow_neg_one]
  rw [hw_tt, hw_yy, hc_eq]
  have hQne : Q y ≠ 0 := (liouvilleQ_pos c hc y).ne'
  constructor <;> intro h <;> { field_simp [hQne] at h ⊢; linarith }

/-- Coefficient recovery IVP: `S(y) = Q(y)⁻¹ = c(x(y)) ^ (1/4)` solves the linear second-order
ODE `S''(y) + p(y) S(y) = 0` on `ℝ` with initial conditions `S(0) = 1` and `S'(0) = 0`. -/
theorem inv_liouvilleQ_solves_ivp {cbar : ℝ} (c : ℝ → ℝ) (hc : IsAdmissibleCoeff1D cbar c) :
    let S := fun y ↦ (liouvilleQ c hc y)⁻¹
    ContDiff ℝ 3 S ∧ S 0 = 1 ∧ deriv S 0 = 0 ∧
      ∀ y : ℝ, deriv (deriv S) y + liouvillePotential c hc y * S y = 0 := by
  intro S; set Q := liouvilleQ c hc
  have hQ3 : ContDiff ℝ 3 Q := contDiff_liouvilleQ c hc
  have hQd : Differentiable ℝ Q := (hQ3.of_le (by decide)).differentiable one_ne_zero
  have hdQd : Differentiable ℝ (deriv Q) := (hQ3.of_le (by decide)).differentiable_deriv_two
  have hne : ∀ y, Q y ≠ 0 := fun y ↦ (liouvilleQ_pos c hc y).ne'
  have hdS_eq : deriv S = fun y ↦ -deriv Q y / (Q y) ^ 2 := funext fun y ↦ by
    have hinv : HasDerivAt (fun η ↦ 1 / Q η) ((0 * Q y - 1 * deriv Q y) / (Q y) ^ 2) y :=
      (hasDerivAt_const y (1 : ℝ)).div (hQd y).hasDerivAt (hne y)
    rw [show S = fun η ↦ 1 / Q η from funext fun _ ↦ (one_div _).symm, hinv.deriv]; ring
  obtain ⟨hQ0, hdQ0, _, _⟩ := liouville_outside_identities c hc (fun _ ↦ 0) (Or.inl le_rfl) 0
  refine ⟨hQ3.inv hne, by simp [S, hQ0],
    by rw [hdS_eq]; dsimp only [Q]; rw [hdQ0, neg_zero, zero_div], fun y ↦ ?_⟩
  have hden : HasDerivAt (fun η ↦ (Q η) ^ 2) (2 * Q y * deriv Q y) y := by
    convert (hQd y).hasDerivAt.pow 2 using 1; ring
  have hddS : HasDerivAt (fun η ↦ -deriv Q η / (Q η) ^ 2)
      ((-deriv (deriv Q) y * (Q y) ^ 2 - -deriv Q y * (2 * Q y * deriv Q y)) / ((Q y) ^ 2) ^ 2)
      y := ((hdQd y).hasDerivAt.fun_neg).div hden (pow_ne_zero 2 (hne y))
  rw [hdS_eq, hddS.deriv]; dsimp only [S, Q]; rw [liouvillePotential]
  have hy : liouvilleQ c hc y ≠ 0 := (liouvilleQ_pos c hc y).ne'; field_simp [hy]; ring

private lemma eq_zero_of_linear_ode_nonneg {p D : ℝ → ℝ} (hp : Continuous p)
    (hD : ContDiff ℝ 2 D) (hode : ∀ y, deriv (deriv D) y + p y * D y = 0)
    (hD0 : D 0 = 0) (hdD0 : deriv D 0 = 0) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) : D y₀ = 0 := by
  let E : ℝ → ℝ := fun y ↦ (D y) ^ 2 + (deriv D y) ^ 2
  have hDd : Differentiable ℝ D := (hD.of_le (by decide)).differentiable one_ne_zero
  have hdDd : Differentiable ℝ (deriv D) := hD.differentiable_deriv_two
  have hEd : ∀ y, HasDerivAt E
      (2 * D y * deriv D y + 2 * deriv D y * (-p y * D y)) y := fun y ↦ by
    have h1 : HasDerivAt (fun z ↦ (D z) ^ 2) (2 * D y * deriv D y) y := by
      convert (hDd y).hasDerivAt.pow 2 using 1; ring
    have h2 : HasDerivAt (fun z ↦ (deriv D z) ^ 2) (2 * deriv D y * deriv (deriv D) y) y := by
      convert (hdDd y).hasDerivAt.pow 2 using 1; ring
    exact (show deriv (deriv D) y = -p y * D y by linarith [hode y]) ▸ h1.add h2
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (continuous_const.sub hp).abs).bddAbove
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := E) (f' := fun y ↦ 2 * D y * deriv D y + 2 * deriv D y * (-p y * D y))
    (K := max M 0) (a := 0) (b := y₀)
    (fun y _ ↦ (hEd y).continuousAt.continuousWithinAt) (fun y _ ↦ (hEd y).hasDerivWithinAt)
    (by simp [E, hD0, hdD0])
    (fun y hy ↦ by
      have hEnn : 0 ≤ E y := add_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hEnn, show
        2 * D y * deriv D y + 2 * deriv D y * (-p y * D y) = (1 - p y) * (2 * D y * deriv D y)
        by ring, abs_mul]
      have hab : |2 * D y * deriv D y| ≤ E y := abs_le.mpr
        ⟨by dsimp [E]; nlinarith [sq_nonneg (D y + deriv D y)],
         by dsimp [E]; nlinarith [sq_nonneg (D y - deriv D y)]⟩
      exact mul_le_mul (le_trans (hM ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩) (le_max_left M 0)) hab
        (abs_nonneg _) (le_max_right M 0))
    y₀ ⟨hy₀, le_rfl⟩
  exact sq_eq_zero_iff.mp (le_antisymm
    (by dsimp [E] at hzero; nlinarith [sq_nonneg (deriv D y₀)]) (sq_nonneg _))

/-- Grönwall uniqueness on all of `ℝ` for the linear second-order initial value problem
`S''(y) + p(y) S(y) = 0`, `S(0) = s₀`, `S'(0) = s₁`. -/
theorem eq_of_linear_second_order_ivp {p S₁ S₂ : ℝ → ℝ} (hp : Continuous p)
    (hS₁ : ContDiff ℝ 2 S₁) (hS₂ : ContDiff ℝ 2 S₂)
    (hode₁ : ∀ y, deriv (deriv S₁) y + p y * S₁ y = 0)
    (hode₂ : ∀ y, deriv (deriv S₂) y + p y * S₂ y = 0)
    (h0 : S₁ 0 = S₂ 0) (hd0 : deriv S₁ 0 = deriv S₂ 0) : S₁ = S₂ := by
  let D : ℝ → ℝ := fun y ↦ S₁ y - S₂ y
  have hD : ContDiff ℝ 2 D := hS₁.sub hS₂
  have hDd : Differentiable ℝ D := (hD.of_le (by decide)).differentiable one_ne_zero
  have hdDd : Differentiable ℝ (deriv D) := hD.differentiable_deriv_two
  have hdD_eq : deriv D = fun y ↦ deriv S₁ y - deriv S₂ y := funext fun y ↦
    ((((hS₁.of_le (by decide)).differentiable one_ne_zero y).hasDerivAt).fun_sub
      (((hS₂.of_le (by decide)).differentiable one_ne_zero y).hasDerivAt)).deriv
  have hodeD : ∀ y, deriv (deriv D) y + p y * D y = 0 := fun y ↦ by
    rw [hdD_eq, ((hS₁.differentiable_deriv_two y).hasDerivAt.fun_sub
      (hS₂.differentiable_deriv_two y).hasDerivAt).deriv]
    dsimp [D]; linarith [hode₁ y, hode₂ y]
  have hD0 : D 0 = 0 := sub_eq_zero.mpr h0
  have hdD0 : deriv D 0 = 0 := by rw [hdD_eq]; exact sub_eq_zero.mpr hd0
  ext y; suffices D y = 0 by exact sub_eq_zero.mp this
  rcases le_or_gt 0 y with hy | hy
  · exact eq_zero_of_linear_ode_nonneg hp hD hodeD hD0 hdD0 hy
  · let Dn : ℝ → ℝ := fun z ↦ D (-z)
    have hdDn : deriv Dn = fun z ↦ -deriv D (-z) := funext fun z ↦ by
      simpa [Dn, Function.comp_def] using ((hDd (-z)).hasDerivAt.comp z (hasDerivAt_neg z)).deriv
    have hodeDn : ∀ z, deriv (deriv Dn) z + p (-z) * Dn z = 0 := fun z ↦ by
      have hdd : deriv (fun w ↦ -deriv D (-w)) z = deriv (deriv D) (-z) := by
        simpa [Function.comp_def] using
          (((hdDd (-z)).hasDerivAt.comp z (hasDerivAt_neg z)).neg).deriv
      rw [hdDn, hdd]; simpa [Dn] using hodeD (-z)
    simpa [Dn] using eq_zero_of_linear_ode_nonneg (hp.comp continuous_neg)
      (hD.comp contDiff_neg) hodeDn (by dsimp [Dn]; rw [neg_zero]; exact hD0)
      (by change deriv Dn 0 = 0; rw [hdDn]; dsimp only; rw [neg_zero, hdD0, neg_zero])
      (neg_nonneg.mpr hy.le)

/-- Integral recovery formula `x(y) = ∫₀ʸ Q(s)² ds` and unique recovery of `c(x)` from `p(y)`. -/
theorem invTravelTime_eq_integral_and_coeff_unique {cbar₁ cbar₂ : ℝ} {c₁ c₂ : ℝ → ℝ}
    (hc₁ : IsAdmissibleCoeff1D cbar₁ c₁) (hc₂ : IsAdmissibleCoeff1D cbar₂ c₂) :
    (∀ y : ℝ, invTravelTime c₁ hc₁ y = ∫ s in (0 : ℝ)..y, (liouvilleQ c₁ hc₁ s) ^ 2) ∧
      (liouvillePotential c₁ hc₁ = liouvillePotential c₂ hc₂ → c₁ = c₂) := by
  have hint : ∀ {cb : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cb c) (y : ℝ),
      invTravelTime c hc y = ∫ s in (0 : ℝ)..y, (liouvilleQ c hc s) ^ 2 := fun {cb c} hc y ↦ by
    have hcont : Continuous (fun s ↦ (liouvilleQ c hc s) ^ 2) :=
      (contDiff_liouvilleQ c hc).continuous.pow 2
    have hderiv : ∀ s ∈ uIcc 0 y,
        HasDerivAt (invTravelTime c hc) ((liouvilleQ c hc s) ^ 2) s := fun s _ ↦ by
      rw [← deriv_invTravelTime_eq_liouvilleQ_sq, deriv_invTravelTime]
      exact hasDerivAt_invTravelTime c hc s
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 y)).symm
  refine ⟨hint hc₁, fun hp ↦ ?_⟩
  obtain ⟨hS₁_reg, hS₁_0, hdS₁_0, hS₁_ode⟩ := inv_liouvilleQ_solves_ivp c₁ hc₁
  obtain ⟨hS₂_reg, hS₂_0, hdS₂_0, hS₂_ode⟩ := inv_liouvilleQ_solves_ivp c₂ hc₂
  have hS_eq := eq_of_linear_second_order_ivp (contDiff_liouvillePotential c₁ hc₁).continuous
    (hS₁_reg.of_le (by decide)) (hS₂_reg.of_le (by decide))
    hS₁_ode (hp ▸ hS₂_ode) (hS₁_0.trans hS₂_0.symm) (hdS₁_0.trans hdS₂_0.symm)
  have hQ_eq : liouvilleQ c₁ hc₁ = liouvilleQ c₂ hc₂ :=
    funext fun y ↦ inv_injective (congr_fun hS_eq y)
  have hx_eq : invTravelTime c₁ hc₁ = invTravelTime c₂ hc₂ :=
    funext fun y ↦ by rw [hint hc₁, hint hc₂, hQ_eq]
  have hy_eq : travelTime c₁ = travelTime c₂ := funext fun x ↦
    (strictMono_invTravelTime c₂ hc₂).injective
      (by rw [invTravelTime_travelTime, ← hx_eq, invTravelTime_travelTime])
  ext x; exact (Real.sqrt_inj (hc₁.pos x).le (hc₂.pos x).le).mp
    (by rw [← deriv_travelTime hc₁, ← deriv_travelTime hc₂, hy_eq])

/-! ### Characteristic shift and nonlocal nonlinear boundary value problem -/

/-- Computational rectangle `R = (0, b) × (0, Ttilde)` for the shifted hyperbolic CIP. -/
def cipRectangle (b Ttilde : ℝ) : Set (ℝ × ℝ) := Ioo 0 b ×ˢ Ioo 0 Ttilde

/-- Carleman level-set triangle `R_{β, μ, b} = {(y, t) | y > 0, t > 0, y + β t < 2 β b - μ}`. -/
def carlemanTriangle (β μ b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + β * p.2 < 2 * β * b - μ}

/-- Inclusion `R_{β, μ, b} ⊆ R` whenever `β ∈ (0, 1/2)`, `μ ∈ (0, 2 β b)`, and `2 b ≤ Ttilde`. -/
theorem carlemanTriangle_subset_cipRectangle {β μ b Ttilde : ℝ}
    (hβ0 : 0 < β) (hβ : β < 1 / 2) (hμ0 : 0 < μ) (hbT : 2 * b ≤ Ttilde) :
    carlemanTriangle β μ b ⊆ cipRectangle b Ttilde := by
  rintro ⟨y, t⟩ ⟨hy, ht, hsum⟩
  have hbt : 0 < β * t := mul_pos hβ0 ht
  exact ⟨⟨hy, by nlinarith⟩, ⟨ht,
    lt_of_lt_of_le (lt_of_mul_lt_mul_left (by linarith : β * t < β * (2 * b)) hβ0.le) hbT⟩⟩

/-- Characteristic-shifted wave field `v(y, t) = w(y, t + y)`. -/
def charShiftField (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := w (p.1, p.2 + p.1)

/-- Heaviside unit step function `H(z)` equal to `1` for `0 ≤ z` and `0` for `z < 0`. -/
noncomputable def heavisideStep (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

theorem heavisideStep_def : heavisideStep = fun z : ℝ ↦ if 0 ≤ z then 1 else 0 := by rfl

@[simp] theorem heavisideStep_of_nonneg {z : ℝ} (hz : 0 ≤ z) : heavisideStep z = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp] theorem heavisideStep_of_neg {z : ℝ} (hz : z < 0) : heavisideStep z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hz (not_lt.mpr h)

/-- Causal Volterra integral equation for the Liouville-transformed 1D impulse wave field
`w(y, t)` with potential `p : ℝ → ℝ`: `w` vanishes strictly outside `{|y| ≤ t}` and satisfies the
causal diamond integral identity on `ℝ × ℝ`. -/
def IsCausalVolterraSolution (p : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  (∀ q : ℝ × ℝ, q.2 < |q.1| → w q = 0) ∧
    ∀ y t : ℝ, w (y, t) = heavisideStep (t - |y|) / 2 +
      (1 / 2) * ∫ ξ in ((y - t) / 2)..((y + t) / 2), p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), w (ξ, τ)

@[simp] theorem isCausalVolterraSolution_iff {p : ℝ → ℝ} {w : ℝ × ℝ → ℝ} :
    IsCausalVolterraSolution p w ↔
      (∀ q : ℝ × ℝ, q.2 < |q.1| → w q = 0) ∧
        ∀ y t : ℝ, w (y, t) = heavisideStep (t - |y|) / 2 + (1 / 2) *
          ∫ ξ in ((y - t) / 2)..((y + t) / 2), p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), w (ξ, τ) :=
  Iff.rfl

/-- Consistency of the oriented causal diamond integral outside the forward lightcone: if `w`
vanishes for `τ < |ξ|`, then for `t < |y|` the Volterra integral term vanishes identically. -/
theorem causalVolterra_integral_eq_zero_of_lt_abs (p : ℝ → ℝ) {w : ℝ × ℝ → ℝ}
    (hsupp : ∀ q : ℝ × ℝ, q.2 < |q.1| → w q = 0) {y t : ℝ} (ht : t < |y|) :
    (∫ ξ in ((y - t) / 2)..((y + t) / 2), p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), w (ξ, τ)) = 0 := by
  have hinner : ∀ ξ : ℝ, (∫ τ in (|ξ|)..(t - |y - ξ|), w (ξ, τ)) = 0 := fun ξ ↦ by
    have htri : |y| ≤ |ξ| + |y - ξ| := by simpa using abs_add_le ξ (y - ξ)
    have hlt : t - |y - ξ| < |ξ| := by linarith
    have heq : (uIoo (|ξ|) (t - |y - ξ|)).EqOn (fun τ ↦ w (ξ, τ)) (fun _ ↦ 0) := fun τ hτ ↦
      hsupp (ξ, τ) (by rw [uIoo_of_ge hlt.le] at hτ; exact hτ.2)
    rw [intervalIntegral.integral_congr_uIoo heq, intervalIntegral.integral_zero]
  simp [hinner]

/-- Exact characteristic jump value `w(y, |y|) = 1 / 2` along the lightcone `t = |y|`. -/
theorem IsCausalVolterraSolution.eval_abs {p : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hw : IsCausalVolterraSolution p w) (y : ℝ) : w (y, |y|) = 1 / 2 := by
  rw [hw.2 y |y|, sub_self, heavisideStep_of_nonneg le_rfl]
  have hcongr : EqOn (fun ξ ↦ p ξ * ∫ τ in (|ξ|)..(|y| - |y - ξ|), w (ξ, τ))
      (fun _ ↦ 0) (uIcc ((y - |y|) / 2) ((y + |y|) / 2)) := fun ξ hξ ↦ by
    rw [uIcc_of_le (by linarith [abs_nonneg y])] at hξ; rcases hξ with ⟨_, _⟩
    have heq : |y| - |y - ξ| = |ξ| := by
      rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases ξ with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (y - ξ) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    simp [heq]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]; ring

/-- Forward-lightcone support, characteristic jump `w(y, |y|) = 1 / 2`, right-hand characteristic
limit `lim_{t → |y|⁺} w(y, t) = 1 / 2`, and shifted limit `lim_{t → 0⁺} v(y, t) = 1 / 2` for
`0 ≤ y`. -/
theorem IsCausalVolterraSolution.characteristic_limits {p : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hw : IsCausalVolterraSolution p w) (hp : Continuous p)
    (hw_cont : ContinuousOn w {q : ℝ × ℝ | |q.1| ≤ q.2}) :
    (∀ y t : ℝ, t < |y| → w (y, t) = 0) ∧
      (∀ y : ℝ, w (y, |y|) = 1 / 2 ∧ Tendsto (fun t ↦ w (y, t)) (𝓝[>] |y|) (𝓝 (1 / 2))) ∧
      (∀ y : ℝ, 0 ≤ y → charShiftField w (y, 0) = 1 / 2 ∧
        Tendsto (fun t ↦ charShiftField w (y, t)) (𝓝[>] 0) (𝓝 (1 / 2))) := by
  have hw_lim : ∀ y : ℝ, Tendsto (fun t ↦ w (y, t)) (𝓝[>] |y|) (𝓝 (1 / 2)) := fun y ↦ by
    let Iξ : Set ℝ := Icc ((y - (|y| + 1)) / 2) ((y + (|y| + 1)) / 2)
    let K : Set (ℝ × ℝ) := (Iξ ×ˢ Icc 0 (|y| + 1)) ∩ {q : ℝ × ℝ | |q.1| ≤ q.2}
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_fst.abs continuous_snd)
    obtain ⟨Mw, hMw⟩ := (hK.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hw_cont.mono (t := K) inter_subset_right))).bddAbove
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc.image (s := Iξ) hp.norm).bddAbove
    let Cw : ℝ := max Mw 0; let Cp : ℝ := max Mp 0; let L : ℝ := (1 / 2) * (Cp * Cw * (|y| + 1))
    have hCw : ∀ q ∈ K, ‖w q‖ ≤ Cw := fun q hq ↦ le_trans (hMw ⟨q, hq, rfl⟩) (le_max_left Mw 0)
    have hCp : ∀ ξ ∈ Iξ, ‖p ξ‖ ≤ Cp := fun ξ hξ ↦ le_trans (hMp ⟨ξ, hξ, rfl⟩) (le_max_left Mp 0)
    have hbnd : ∀ t ∈ Ioo |y| (|y| + 1),
        1 / 2 - L * (t - |y|) ≤ w (y, t) ∧ w (y, t) ≤ 1 / 2 + L * (t - |y|) := by
      rintro t ⟨ht1, ht2⟩
      have hsub_outer : ∀ ξ ∈ uIoc ((y - t) / 2) ((y + t) / 2),
          ‖p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), w (ξ, τ)‖ ≤ Cp * (Cw * (t - |y|)) := fun ξ hξ ↦ by
        rw [uIoc_of_le (by linarith [abs_nonneg y])] at hξ; rcases hξ with ⟨_, _⟩
        have hξI : ξ ∈ Iξ := ⟨by linarith, by linarith⟩
        have hdiam : |ξ| ≤ t - |y - ξ| ∧ (t - |y - ξ|) - |ξ| ≤ t - |y| := by
          rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases ξ with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases (y - ξ) with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Cw)
          (f := fun τ ↦ w (ξ, τ)) (a := |ξ|) (b := t - |y - ξ|) fun τ hτ ↦ by
            rw [uIoc_of_le hdiam.1] at hτ
            exact hCw (ξ, τ) ⟨⟨hξI, ⟨le_trans (abs_nonneg ξ) hτ.1.le,
              by linarith [abs_nonneg (y - ξ), hτ.2]⟩⟩, hτ.1.le⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hdiam.1)] at h1; rw [norm_mul]
        exact mul_le_mul (hCp ξ hξI)
          (le_trans h1 (mul_le_mul_of_nonneg_left hdiam.2 (le_max_right Mw 0)))
          (norm_nonneg _) (le_max_right Mp 0)
      have houter := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := Cp * (Cw * (t - |y|))) (a := (y - t) / 2) (b := (y + t) / 2) hsub_outer
      have hlen : |(y + t) / 2 - (y - t) / 2| ≤ |y| + 1 := by
        rw [show (y + t) / 2 - (y - t) / 2 = t by ring,
          abs_of_pos (lt_of_le_of_lt (abs_nonneg y) ht1)]; exact ht2.le
      have hCnn : 0 ≤ Cp * (Cw * (t - |y|)) :=
        mul_nonneg (le_max_right Mp 0) (mul_nonneg (le_max_right Mw 0) (sub_nonneg.mpr ht1.le))
      have htot := mul_le_mul_of_nonneg_left
        (le_trans houter (mul_le_mul_of_nonneg_left hlen hCnn)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hdiff : |w (y, t) - 1 / 2| ≤ L * (t - |y|) := by
        rw [hw.2 y t, heavisideStep_of_nonneg (sub_nonneg.mpr ht1.le), add_sub_cancel_left,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
        exact htot.trans_eq (by dsimp [L]; ring)
      obtain ⟨hl1, hl2⟩ := abs_le.mp hdiff; exact ⟨by linarith, by linarith⟩
    have hmem : Ioo |y| (|y| + 1) ∈ 𝓝[>] |y| := Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : |y| < |y| + 1)))
    have hlo : Tendsto (fun t ↦ 1 / 2 - L * (t - |y|)) (𝓝[>] |y|) (𝓝 (1 / 2)) := by
      simpa using ((show Continuous fun t ↦ 1 / 2 - L * (t - |y|) by fun_prop).continuousAt
        (x := |y|)).mono_left nhdsWithin_le_nhds
    have hhi : Tendsto (fun t ↦ 1 / 2 + L * (t - |y|)) (𝓝[>] |y|) (𝓝 (1 / 2)) := by
      simpa using ((show Continuous fun t ↦ 1 / 2 + L * (t - |y|) by fun_prop).continuousAt
        (x := |y|)).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Filter.eventually_of_mem hmem fun t ht ↦ (hbnd t ht).1)
      (Filter.eventually_of_mem hmem fun t ht ↦ (hbnd t ht).2)
  refine ⟨fun y t ht ↦ hw.1 (y, t) ht, fun y ↦ ⟨hw.eval_abs y, hw_lim y⟩, fun y hy ↦ ?_⟩
  have habs : |y| = y := abs_of_nonneg hy
  refine ⟨by simpa [charShiftField, habs] using hw.eval_abs y, (hw_lim y).comp ?_⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [habs] using ((show Continuous fun t : ℝ ↦ t + y by fun_prop).tendsto 0).mono_left
      nhdsWithin_le_nhds,
    Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      change |y| < t + y; linarith⟩

/-- Zero-potential causal fundamental solution `w₀(y, t) = H(t - |y|) / 2` satisfies
`IsCausalVolterraSolution (fun _ ↦ 0)` and is continuous on the forward lightcone `{|y| ≤ t}`. -/
theorem isCausalVolterraSolution_zero_potential :
    let w₀ : ℝ × ℝ → ℝ := fun q ↦ heavisideStep (q.2 - |q.1|) / 2
    IsCausalVolterraSolution (fun _ ↦ 0) w₀ ∧ ContinuousOn w₀ {q : ℝ × ℝ | |q.1| ≤ q.2} := by
  refine ⟨⟨fun ⟨y, t⟩ ht ↦ by simp [heavisideStep_of_neg (sub_neg.mpr ht)], fun y t ↦ by simp⟩,
    continuousOn_const.congr fun ⟨y, t⟩ hq ↦ by
      dsimp; rw [heavisideStep_of_nonneg (sub_nonneg.mpr hq)]⟩

/-- Time-differentiated shifted field `V(y, t) = ∂_t v(y, t)`. -/
noncomputable def timeDerivField (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ v (p.1, t)) p.2

/-- Nonlocal nonlinear hyperbolic PDE `V_{yy}(y, t) - 2 V_{yt}(y, t) + 4 V_y(y, 0) V(y, t) = 0`
on a planar domain `Ω ⊆ ℝ × ℝ`. -/
def nonlocalPDEOn (Ω : Set (ℝ × ℝ)) (V : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω, deriv (deriv (fun y ↦ V (y, p.2))) p.1 -
    2 * deriv (fun t ↦ deriv (fun y ↦ V (y, t)) p.1) p.2 +
    4 * deriv (fun y ↦ V (y, 0)) p.1 * V p = 0

private lemma deriv_fst_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (y t : ℝ) :
    deriv (fun η ↦ f (η, t)) y = fderiv ℝ f (y, t) (1, 0) := by
  simpa [Function.comp_def] using ((hf (y, t)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))).deriv

private lemma deriv_snd_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (y t : ℝ) :
    deriv (fun τ ↦ f (y, τ)) t = fderiv ℝ f (y, t) (0, 1) := by
  simpa [Function.comp_def] using ((hf (y, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))).deriv

private lemma mixed_partials_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (y t : ℝ) :
    deriv (fun τ ↦ deriv (fun η ↦ f (η, τ)) y) t =
      deriv (fun η ↦ deriv (fun τ ↦ f (η, τ)) t) y := by
  have hfd : Differentiable ℝ f := (hf.of_le (by decide)).differentiable one_ne_zero
  have hf'd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hd1 := (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (y, t)
    (hf'd (y, t)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))).deriv
  have hd2 := (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (y, t)
    (hf'd (y, t)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))).deriv
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply, id_eq] at hd1 hd2
  rw [funext fun τ ↦ deriv_fst_eq_fderiv hfd y τ, hd1,
    funext fun η ↦ deriv_snd_eq_fderiv hfd η t, hd2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)

private lemma charShift_second_order_identity {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) (y t : ℝ) :
    deriv (deriv (fun η ↦ charShiftField w (η, t))) y -
      2 * deriv (fun τ ↦ deriv (fun η ↦ charShiftField w (η, τ)) y) t =
      deriv (deriv (fun η ↦ w (η, t + y))) y - deriv (deriv (fun τ ↦ w (y, τ))) (t + y) := by
  have hwd : Differentiable ℝ w := (hw.of_le (by decide)).differentiable one_ne_zero
  have hw'd : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hvy : ∀ η τ, deriv (fun s ↦ charShiftField w (s, τ)) η =
      fderiv ℝ w (η, τ + η) (1, 1) := fun η τ ↦ by
    simpa [charShiftField, Function.comp_def] using ((hwd (η, τ + η)).hasFDerivAt.comp_hasDerivAt
      η ((hasDerivAt_id η).prodMk ((hasDerivAt_id η).const_add τ))).deriv
  have hvyy : deriv (deriv (fun η ↦ charShiftField w (η, t))) y =
      fderiv ℝ (fderiv ℝ w) (y, t + y) (1, 1) (1, 1) := by
    rw [funext fun η ↦ hvy η t]
    simpa [Function.comp_def] using
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (1 : ℝ))).hasFDerivAt.comp
        (y, t + y) (hw'd (y, t + y)).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_id y).prodMk ((hasDerivAt_id y).const_add t))).deriv
  have hvyt : deriv (fun τ ↦ deriv (fun η ↦ charShiftField w (η, τ)) y) t =
      fderiv ℝ (fderiv ℝ w) (y, t + y) (0, 1) (1, 1) := by
    rw [funext fun τ ↦ hvy y τ]
    simpa [Function.comp_def] using
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (1 : ℝ))).hasFDerivAt.comp
        (y, t + y) (hw'd (y, t + y)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t y).prodMk ((hasDerivAt_id t).add_const y))).deriv
  have hwyy : deriv (deriv (fun η ↦ w (η, t + y))) y =
      fderiv ℝ (fderiv ℝ w) (y, t + y) (1, 0) (1, 0) := by
    rw [funext fun η ↦ deriv_fst_eq_fderiv hwd η (t + y)]
    simpa [Function.comp_def] using
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
        (y, t + y) (hw'd (y, t + y)).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_id y).prodMk (hasDerivAt_const y (t + y)))).deriv
  have hwtt : deriv (deriv (fun τ ↦ w (y, τ))) (t + y) =
      fderiv ℝ (fderiv ℝ w) (y, t + y) (0, 1) (0, 1) := by
    rw [funext fun τ ↦ deriv_snd_eq_fderiv hwd y τ]
    simpa [Function.comp_def] using
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
        (y, t + y) (hw'd (y, t + y)).hasFDerivAt).comp_hasDerivAt (t + y)
        ((hasDerivAt_const (t + y) y).prodMk (hasDerivAt_id (t + y)))).deriv
  rw [hvyy, hvyt, hwyy, hwtt]
  set H := fderiv ℝ (fderiv ℝ w) (y, t + y)
  have hsymm : H (1, 0) (0, 1) = H (0, 1) (1, 0) :=
    (hw.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have h11 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
  simp only [h11, map_add, add_apply, hsymm]; ring

/-- Shifted PDE `v_{yy} - 2 v_{yt} + p(y) v = 0`, characteristic trace `v(y, 0) = 1 / 2`, and
potential recovery `p(y) = 4 v_{yt}(y, 0) = 4 V_y(y, 0)`. -/
theorem charShiftField_pde_and_potential {p : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {b : ℝ}
    (hw : ContDiff ℝ 2 w)
    (hpde : ∀ y ∈ Icc 0 b, ∀ τ, y ≤ τ →
      deriv (deriv (fun s ↦ w (y, s))) τ =
        deriv (deriv (fun η ↦ w (η, τ))) y + p y * w (y, τ))
    (hchar : ∀ y ∈ Icc 0 b, w (y, y) = 1 / 2) :
    let v := charShiftField w; let V := timeDerivField v
    (∀ y ∈ Icc 0 b, ∀ t ≥ 0,
      deriv (deriv (fun η ↦ v (η, t))) y -
        2 * deriv (fun τ ↦ deriv (fun η ↦ v (η, τ)) y) t + p y * v (y, t) = 0) ∧
    (∀ y ∈ Icc 0 b, v (y, 0) = 1 / 2) ∧
    (∀ y ∈ Ioo 0 b, p y = 4 * deriv (fun τ ↦ deriv (fun η ↦ v (η, τ)) y) 0) ∧
    (∀ y ∈ Ioo 0 b, p y = 4 * deriv (fun η ↦ V (η, 0)) y) := by
  intro v V
  have hv2 : ContDiff ℝ 2 v := hw.comp (by fun_prop)
  have hvpde : ∀ y ∈ Icc 0 b, ∀ t ≥ 0, deriv (deriv (fun η ↦ v (η, t))) y -
      2 * deriv (fun τ ↦ deriv (fun η ↦ v (η, τ)) y) t + p y * v (y, t) = 0 := fun y hy t _ ↦ by
    have hid := charShift_second_order_identity hw y t
    have hw_eq := hpde y hy (t + y) (by linarith)
    dsimp [v, charShiftField] at hid ⊢; linarith
  have hv0 : ∀ y ∈ Icc 0 b, v (y, 0) = 1 / 2 := fun y hy ↦ by
    simpa [v, charShiftField] using hchar y hy
  have hp_v : ∀ y ∈ Ioo 0 b, p y = 4 * deriv (fun τ ↦ deriv (fun η ↦ v (η, τ)) y) 0 :=
    fun y hy ↦ by
    have hd1 : ∀ z ∈ Ioo 0 b, deriv (fun η ↦ v (η, 0)) z = 0 := fun z hz ↦ by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)
        fun η hη ↦ hv0 η ⟨hη.1.le, hη.2.le⟩).deriv_eq]; simp
    have hvyy0 : deriv (deriv (fun η ↦ v (η, 0))) y = 0 := by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) hd1).deriv_eq]; simp
    have h0 := hvpde y ⟨hy.1.le, hy.2.le⟩ 0 le_rfl
    rw [hvyy0, hv0 y ⟨hy.1.le, hy.2.le⟩] at h0; linarith
  exact ⟨hvpde, hv0, hp_v, fun y hy ↦ by rw [hp_v y hy, mixed_partials_comm hv2 y 0]; rfl⟩

/-- Derivation of the overdetermined nonlocal nonlinear boundary value problem for
`V = ∂_t v = timeDerivField (charShiftField w)`: nonlocal PDE on `R`, boundary traces at `y = 0`
and `y = b`, and potential recovery `p(y) = 4 V_y(y, 0)`. -/
theorem timeDerivField_solves_nonlocal_bvp {p f₀ f₁ : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {b Ttilde : ℝ}
    (hw : ContDiff ℝ 3 w)
    (hpde : ∀ y ∈ Icc 0 b, ∀ τ, y ≤ τ →
      deriv (deriv (fun s ↦ w (y, s))) τ =
        deriv (deriv (fun η ↦ w (η, τ))) y + p y * w (y, τ))
    (hchar : ∀ y ∈ Icc 0 b, w (y, y) = 1 / 2)
    (hf₀ : ∀ τ ∈ Ioo 0 Ttilde, w (0, τ) = f₀ τ)
    (hf₁ : ∀ τ ∈ Ioo 0 Ttilde, deriv (fun η ↦ w (η, τ)) 0 = f₁ τ)
    (hab_b : ∀ τ ∈ Ioo b (b + Ttilde),
      deriv (fun η ↦ w (η, τ)) b + deriv (fun s ↦ w (b, s)) τ = 0) :
    let V := timeDerivField (charShiftField w)
    ContDiff ℝ 2 V ∧ nonlocalPDEOn (cipRectangle b Ttilde) V ∧
      (∀ t ∈ Ioo 0 Ttilde, V (0, t) = deriv f₀ t) ∧
      (∀ t ∈ Ioo 0 Ttilde, deriv (fun y ↦ V (y, t)) 0 = deriv (deriv f₀) t + deriv f₁ t) ∧
      (∀ t ∈ Ioo 0 Ttilde, deriv (fun y ↦ V (y, t)) b = 0) ∧
      (∀ y ∈ Ioo 0 b, p y = 4 * deriv (fun y' ↦ V (y', 0)) y) := by
  intro V; let v := charShiftField w
  have hv3 : ContDiff ℝ 3 v := hw.comp (by fun_prop)
  have hv2 : ContDiff ℝ 2 v := hv3.of_le (by decide)
  have hvd : Differentiable ℝ v := (hv3.of_le (by decide)).differentiable one_ne_zero
  have hwd : Differentiable ℝ w := (hw.of_le (by decide)).differentiable one_ne_zero
  obtain ⟨hvpde, _, _, hpV⟩ := charShiftField_pde_and_potential (hw.of_le (by decide)) hpde hchar
  have hV2 : ContDiff ℝ 2 V := by
    rw [show V = fun q ↦ fderiv ℝ v q (0, 1) from funext fun ⟨y, t⟩ ↦ deriv_snd_eq_fderiv hvd y t]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hv3.fderiv_right (m := 2) (by decide))
  have hvy_c2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ deriv (fun η ↦ v (η, q.2)) q.1) := by
    rw [show (fun q : ℝ × ℝ ↦ deriv (fun η ↦ v (η, q.2)) q.1) = fun q ↦ fderiv ℝ v q (1, 0) from
      funext fun ⟨y, t⟩ ↦ deriv_fst_eq_fderiv hvd y t]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hv3.fderiv_right (m := 2) (by decide))
  have hv_y_trace : ∀ y₀ τ, deriv (fun η ↦ v (η, τ)) y₀ =
      deriv (fun η ↦ w (η, τ + y₀)) y₀ + deriv (fun s ↦ w (y₀, s)) (τ + y₀) := fun y₀ τ ↦ by
    have hvb := ((hwd (y₀, τ + y₀)).hasFDerivAt.comp_hasDerivAt y₀
      ((hasDerivAt_id y₀).prodMk ((hasDerivAt_id y₀).const_add τ))).deriv
    simp only [Function.comp_def, id_eq] at hvb
    have hsplit : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
    change deriv (fun η ↦ w (η, τ + η)) y₀ = _
    rw [hvb, hsplit, map_add, ← deriv_fst_eq_fderiv hwd y₀ (τ + y₀),
      ← deriv_snd_eq_fderiv hwd y₀ (τ + y₀)]
  refine ⟨hV2, ?_, ?_, ?_, ?_, hpV⟩
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    let vy : ℝ × ℝ → ℝ := fun q ↦ deriv (fun η ↦ v (η, q.2)) q.1
    have hvyd : Differentiable ℝ vy := (hvy_c2.of_le (by decide)).differentiable one_ne_zero
    have hVd : Differentiable ℝ V := (hV2.of_le (by decide)).differentiable one_ne_zero
    have hd0 : deriv (fun τ ↦ deriv (deriv (fun η ↦ v (η, τ))) y -
        2 * deriv (fun s ↦ deriv (fun η ↦ v (η, s)) y) τ + p y * v (y, τ)) t = 0 := by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
        fun τ hτ ↦ hvpde y ⟨hy.1.le, hy.2.le⟩ τ hτ.1.le).deriv_eq]; simp
    have hd1 : HasDerivAt (fun τ ↦ deriv (deriv (fun η ↦ v (η, τ))) y)
        (deriv (deriv (fun η ↦ V (η, t))) y) t := by
      have hfn : (fun τ ↦ deriv (deriv (fun η ↦ v (η, τ))) y) =
          fun τ ↦ fderiv ℝ vy (y, τ) (1, 0) := funext fun τ ↦ deriv_fst_eq_fderiv hvyd y τ
      have hc1 : ContDiff ℝ 1 (fun τ ↦ fderiv ℝ vy (y, τ) (1, 0)) :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
          (hvy_c2.fderiv_right (m := 1) le_rfl)).comp (by fun_prop)
      have hval : deriv (fun τ ↦ deriv (fun η ↦ vy (η, τ)) y) t =
          deriv (deriv (fun η ↦ V (η, t))) y := by
        rw [mixed_partials_comm hvy_c2 y t]; congr 1; ext η; exact mixed_partials_comm hv2 η t
      change HasDerivAt (fun τ ↦ deriv (fun η ↦ vy (η, τ)) y) _ t
      rw [← hval]; exact (hfn ▸ hc1.differentiable one_ne_zero t).hasDerivAt
    have hd2 : HasDerivAt (fun τ ↦ 2 * deriv (fun s ↦ deriv (fun η ↦ v (η, s)) y) τ)
        (2 * deriv (fun τ ↦ deriv (fun η ↦ V (η, τ)) y) t) t := by
      have hswap : ∀ τ, deriv (fun s ↦ deriv (fun η ↦ v (η, s)) y) τ =
          deriv (fun η ↦ V (η, τ)) y := fun τ ↦ mixed_partials_comm hv2 y τ
      simp only [hswap]
      have hc1 : ContDiff ℝ 1 (fun τ ↦ deriv (fun η ↦ V (η, τ)) y) := by
        rw [funext fun τ ↦ deriv_fst_eq_fderiv hVd y τ]
        exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
          (hV2.fderiv_right (m := 1) le_rfl)).comp (by fun_prop)
      exact (hc1.differentiable one_ne_zero t).hasDerivAt.const_mul 2
    have hd3 : HasDerivAt (fun τ ↦ p y * v (y, τ)) (p y * V (y, t)) t :=
      (((hv2.comp (by fun_prop : ContDiff ℝ 2 fun τ ↦ (y, τ))).of_le
        (by decide)).differentiable one_ne_zero t).hasDerivAt.const_mul (p y)
    have hcomb := ((hd1.fun_sub hd2).fun_add hd3).deriv
    rw [hd0, hpV y hy] at hcomb; exact hcomb.symm
  · intro t ht
    exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦ by
      simpa [v, charShiftField] using hf₀ τ hτ).deriv_eq
  · intro t ht
    change deriv (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) 0 = _
    rw [← mixed_partials_comm hv2 0 t]
    have hvy0 : ∀ τ ∈ Ioo 0 Ttilde, deriv (fun η ↦ v (η, τ)) 0 = deriv f₀ τ + f₁ τ :=
      fun τ hτ ↦ by
        rw [hv_y_trace 0 τ, add_zero, hf₁ τ hτ,
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ) hf₀).deriv_eq, add_comm]
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hvy0).deriv_eq]
    have hdf0 : DifferentiableAt ℝ (deriv f₀) t := by
      have heqf0 : deriv f₀ =ᶠ[𝓝 t] fun τ ↦ deriv (fun s ↦ w (0, s)) τ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ) hf₀).deriv_eq.symm
      exact (((hw.of_le (by decide) : ContDiff ℝ 2 w).comp
        (by fun_prop : ContDiff ℝ 2 fun s ↦ ((0 : ℝ), s))).differentiable_deriv_two
          t).congr_of_eventuallyEq heqf0
    have hdf1 : DifferentiableAt ℝ f₁ t := by
      have heqf1 : f₁ =ᶠ[𝓝 t] fun τ ↦ fderiv ℝ w (0, τ) (1, 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        rw [← deriv_fst_eq_fderiv hwd 0 τ, hf₁ τ hτ]
      have hw1_c1 : ContDiff ℝ 1 (fun τ ↦ fderiv ℝ w (0, τ) (1, 0)) :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
          (hw.fderiv_right (m := 1) (by decide))).comp (by fun_prop)
      exact (hw1_c1.differentiable one_ne_zero t).congr_of_eventuallyEq heqf1
    exact (hdf0.hasDerivAt.fun_add hdf1.hasDerivAt).deriv
  · intro t ht
    change deriv (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) b = 0
    rw [← mixed_partials_comm hv2 b t]
    have hvyb : ∀ τ ∈ Ioo 0 Ttilde, deriv (fun η ↦ v (η, τ)) b = 0 := fun τ hτ ↦ by
      rw [hv_y_trace b τ]
      simpa [add_comm τ b] using hab_b (b + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hvyb).deriv_eq]; simp

/-- Non-vacuity witness for `timeDerivField_solves_nonlocal_bvp` and `nonlocalPDEOn` on
`cipRectangle 1 2`, using the non-constant smooth traveling solution `w(y, t) = 1 / 2 + sin(t - y)`
and `p = 0`. -/
theorem timeDerivField_solves_nonlocal_bvp_witness :
    let w : ℝ × ℝ → ℝ := fun q ↦ 1 / 2 + Real.sin (q.2 - q.1)
    let p : ℝ → ℝ := fun _ ↦ 0
    let f₀ : ℝ → ℝ := fun τ ↦ 1 / 2 + Real.sin τ
    let f₁ : ℝ → ℝ := fun τ ↦ -Real.cos τ
    let V := timeDerivField (charShiftField w)
    ContDiff ℝ 2 V ∧ nonlocalPDEOn (cipRectangle 1 2) V ∧
      (∀ t ∈ Ioo 0 2, V (0, t) = deriv f₀ t) ∧
      (∀ t ∈ Ioo 0 2, deriv (fun y ↦ V (y, t)) 0 = deriv (deriv f₀) t + deriv f₁ t) ∧
      (∀ t ∈ Ioo 0 2, deriv (fun y ↦ V (y, t)) 1 = 0) ∧
      (∀ y ∈ Ioo 0 1, p y = 4 * deriv (fun y' ↦ V (y', 0)) y) ∧
      V (1 / 2, 0) = 1 ∧ V (1 / 2, 0) ≠ 0 := by
  intro w p f₀ f₁ V
  have hw : ContDiff ℝ 3 w :=
    contDiff_const.add (Real.contDiff_sin.comp (contDiff_snd.sub contDiff_fst))
  have hws : ∀ y : ℝ, deriv (fun s ↦ w (y, s)) = fun s ↦ Real.cos (s - y) := fun y ↦
    funext fun s ↦ by simp [w]
  have hwss : ∀ y s : ℝ, deriv (deriv (fun r ↦ w (y, r))) s = -Real.sin (s - y) := fun y s ↦ by
    rw [hws y]; simp
  have hwy : ∀ s : ℝ, deriv (fun η ↦ w (η, s)) = fun η ↦ -Real.cos (s - η) := fun s ↦
    funext fun η ↦ by
      have h1 : HasDerivAt (fun ξ ↦ 1 / 2 + Real.sin (s - ξ)) (-Real.cos (s - η)) η := by
        simpa [Function.comp_def] using (hasDerivAt_const η (1 / 2 : ℝ)).fun_add
          ((Real.hasDerivAt_sin (s - η)).comp η
            ((hasDerivAt_const η s).fun_sub (hasDerivAt_id η)))
      exact h1.deriv
  have hwyy : ∀ s η : ℝ, deriv (deriv (fun ξ ↦ w (ξ, s))) η = -Real.sin (s - η) := fun s η ↦ by
    rw [hwy s]
    have h1 : HasDerivAt (fun ξ ↦ -Real.cos (s - ξ)) (-Real.sin (s - η)) η := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos (s - η)).comp η
        ((hasDerivAt_const η s).fun_sub (hasDerivAt_id η))).fun_neg
    exact h1.deriv
  obtain ⟨hV2, hPDE, hbc0, hbc1, hbc2, hp⟩ := timeDerivField_solves_nonlocal_bvp
    (p := p) (f₀ := f₀) (f₁ := f₁) (w := w) (b := 1) (Ttilde := 2) hw
    (fun y _ τ _ ↦ by rw [hwss y τ, hwyy τ y]; simp [p]) (fun y _ ↦ by simp [w])
    (fun τ _ ↦ by simp [w, f₀]) (fun τ _ ↦ by rw [hwy τ]; simp [f₁])
    (fun τ _ ↦ by rw [hwy τ, hws 1]; simp)
  have hV_half : V (1 / 2, 0) = 1 := by
    have hshift : (fun t : ℝ ↦ charShiftField w (1 / 2, t)) = fun t ↦ 1 / 2 + Real.sin t :=
      funext fun t ↦ by simp [charShiftField, w]
    change deriv (fun t : ℝ ↦ charShiftField w (1 / 2, t)) 0 = 1
    rw [hshift]; simp
  exact ⟨hV2, hPDE, hbc0, hbc1, hbc2, hp, hV_half, by rw [hV_half]; norm_num⟩

/-- Direct witness for `nonlocalPDEOn (cipRectangle 1 2)` with nonzero nonlocal coefficient:
`V(y, t) = (2 * (y + 1))⁻¹` solves `V_{yy} - 2 V_{yt} + 4 V_y(y, 0) V = 0` with
`V_y(1 / 2, 0) = -2 / 9 ≠ 0` and `V(1 / 2, 0) = 1 / 3 ≠ 0`. -/
theorem nonlocalPDEOn_reciprocal_witness :
    let V : ℝ × ℝ → ℝ := fun q ↦ (2 * (q.1 + 1))⁻¹
    nonlocalPDEOn (cipRectangle 1 2) V ∧
      deriv (fun y ↦ V (y, 0)) (1 / 2) = -2 / 9 ∧ deriv (fun y ↦ V (y, 0)) (1 / 2) ≠ 0 ∧
      V (1 / 2, 0) = 1 / 3 ∧ V (1 / 2, 0) ≠ 0 := by
  intro V
  have hd1 : ∀ η : ℝ, -1 < η → deriv (fun y ↦ (2 * (y + 1))⁻¹) η = -(2 * (η + 1) ^ 2)⁻¹ :=
    fun η hη ↦ by
      have hne : 2 * (η + 1) ≠ 0 := by linarith
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * (y + 1)) 2 η := by
        simpa using ((hasDerivAt_id η).add_const (1 : ℝ)).const_mul 2
      convert (hlin.inv hne).deriv using 1; field_simp [hne]
  have hd2 : ∀ y : ℝ, 0 < y → deriv (deriv (fun η ↦ (2 * (η + 1))⁻¹)) y = (y + 1)⁻¹ ^ 3 :=
    fun y hy ↦ by
      have heq : deriv (fun η ↦ (2 * (η + 1))⁻¹) =ᶠ[𝓝 y] fun η ↦ -(2 * (η + 1) ^ 2)⁻¹ :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < y)) hd1
      rw [heq.deriv_eq]
      have hy1 : y + 1 ≠ 0 := by linarith
      have hsq : HasDerivAt (fun η : ℝ ↦ 2 * (η + 1) ^ 2) (2 * (2 * (y + 1) * 1)) y := by
        simpa using (((hasDerivAt_id y).add_const (1 : ℝ)).pow 2).const_mul 2
      convert (hsq.inv (by positivity)).fun_neg.deriv using 1; field_simp [hy1]
  have hpde : nonlocalPDEOn (cipRectangle 1 2) V := by
    rintro ⟨y, t⟩ ⟨hy, _⟩
    have hy1 : y + 1 ≠ 0 := by linarith [hy.1]
    have ht0 : deriv (fun τ ↦ deriv (fun η ↦ V (η, τ)) y) t = 0 := by simp [V]
    change deriv (deriv (fun η ↦ (2 * (η + 1))⁻¹)) y -
      2 * deriv (fun τ ↦ deriv (fun η ↦ V (η, τ)) y) t +
      4 * deriv (fun η ↦ (2 * (η + 1))⁻¹) y * (2 * (y + 1))⁻¹ = 0
    rw [hd2 y hy.1, ht0, hd1 y (by linarith [hy.1])]; field_simp [hy1]; ring
  have hdy : deriv (fun y ↦ V (y, 0)) (1 / 2) = -2 / 9 := by
    change deriv (fun y ↦ (2 * (y + 1))⁻¹) (1 / 2) =
      -2 / 9; rw [hd1 (1 / 2) (by norm_num)]; norm_num
  have hV : V (1 / 2, 0) = 1 / 3 := by norm_num [V]
  exact ⟨hpde, hdy, by rw [hdy]; norm_num, hV, by rw [hV]; norm_num⟩

/-! ### Absorbing boundary conditions, dimensionless rescaling, and data propagation -/

/-- Left-going absorbing boundary condition `u_x(x, t) - u_t(x, t) = 0`. -/
def absorbingBCLeft (u : ℝ × ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun ξ ↦ u (ξ, t)) x - deriv (fun τ ↦ u (x, τ)) t = 0

/-- Right-going absorbing boundary condition `u_x(x, t) + u_t(x, t) = 0`. -/
def absorbingBCRight (u : ℝ × ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun ξ ↦ u (ξ, t)) x + deriv (fun τ ↦ u (x, τ)) t = 0

/-- Near-field time-shift propagation operator `u(x, t) = φ(t + x - a)`. -/
def timeShiftPropagate (φ : ℝ → ℝ) (a x t : ℝ) : ℝ := φ (t + x - a)

private lemma deriv_affine_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (α β x : ℝ) :
    deriv (fun s ↦ φ (α * s + β)) x = α * deriv φ (α * x + β) ∧
      deriv (deriv (fun s ↦ φ (α * s + β))) x = α ^ 2 * deriv (deriv φ) (α * x + β) := by
  have hφd : Differentiable ℝ φ := (hφ.of_le (by decide)).differentiable one_ne_zero
  have hdφd : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have heq1 : deriv (fun r ↦ φ (α * r + β)) = fun s ↦ α * deriv φ (α * s + β) := funext fun s ↦ by
    have hp : HasDerivAt (fun r ↦ α * r + β) α s := by
      simpa using ((hasDerivAt_id s).const_mul α).add_const β
    have h := ((hφd (α * s + β)).hasDerivAt.comp s hp).deriv
    simp only [Function.comp_def] at h; rw [h, mul_comm]
  refine ⟨congr_fun heq1 x, ?_⟩
  rw [heq1]
  have hp : HasDerivAt (fun r ↦ α * r + β) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).add_const β
  have h2 := (((hdφd (α * x + β)).hasDerivAt.comp x hp).const_mul α).deriv
  simp only [Function.comp_def] at h2; rw [h2]; ring

/-- Left-traveling wave `u(x, t) = φ(t + x - a)` satisfies the 1D free wave equation, the
left-going absorbing boundary condition, and propagates `u(a, t) = φ(t)` to
`u(atilde, t) = φ(t + atilde - a)`. -/
theorem timeShiftPropagate_wave_and_absorbing {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (a atilde x t : ℝ) :
    timeShiftPropagate φ a a t = φ t ∧
      timeShiftPropagate φ a atilde t = φ (t + atilde - a) ∧
      absorbingBCLeft (fun p ↦ timeShiftPropagate φ a p.1 p.2) x t ∧
      deriv (deriv (fun τ ↦ timeShiftPropagate φ a x τ)) t =
        deriv (deriv (fun ξ ↦ timeShiftPropagate φ a ξ t)) x := by
  have hx_eq : (fun ξ ↦ timeShiftPropagate φ a ξ t) = fun ξ ↦ φ (1 * ξ + (t - a)) :=
    funext fun ξ ↦ by dsimp [timeShiftPropagate]; ring_nf
  have ht_eq : (fun τ ↦ timeShiftPropagate φ a x τ) = fun τ ↦ φ (1 * τ + (x - a)) :=
    funext fun τ ↦ by dsimp [timeShiftPropagate]; ring_nf
  obtain ⟨hdx, hddx⟩ := deriv_affine_comp hφ 1 (t - a) x
  obtain ⟨hdt, hddt⟩ := deriv_affine_comp hφ 1 (x - a) t
  have harg : 1 * x + (t - a) = 1 * t + (x - a) := by ring
  refine ⟨by simp [timeShiftPropagate], rfl, ?_, ?_⟩
  · simp only [absorbingBCLeft, hx_eq, ht_eq, hdx, hdt, harg, sub_self]
  · rw [ht_eq, hx_eq, hddt, hddx, harg]

/-- **Remark 3 (``)**: absorbing boundary relation at `x = 0`: `u(0, t) = f₀(t)`,
`u_x(0, t) = f₁(t)`, and `absorbingBCLeft u 0 t` imply `f₁(t) = f₀'(t)`. -/
theorem neumann_eq_deriv_dirichlet_of_absorbingBCLeft {u : ℝ × ℝ → ℝ} {f₀ f₁ : ℝ → ℝ} {T : ℝ}
    (hf₀ : ∀ t ∈ Ioo 0 T, u (0, t) = f₀ t)
    (hf₁ : ∀ t ∈ Ioo 0 T, deriv (fun ξ ↦ u (ξ, t)) 0 = f₁ t)
    (hab : ∀ t ∈ Ioo 0 T, absorbingBCLeft u 0 t) :
    ∀ t ∈ Ioo 0 T, f₁ t = deriv f₀ t := fun t ht ↦ by
  have h0 := hab t ht
  rw [absorbingBCLeft, hf₁ t ht,
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hf₀).deriv_eq] at h0
  exact sub_eq_zero.mp h0

/-- Right-traveling wave `u(x, t) = ψ(t - x)` satisfies `absorbingBCRight` and the free wave
equation, and for `b ≥ √cbar`, `absorbingBCRight` on `u` transfers to
`w_y(b, τ) + w_t(b, τ) = 0`. -/
theorem rightWave_absorbingBCRight_and_liouville {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {cbar b : ℝ} {c : ℝ → ℝ} (hc : IsAdmissibleCoeff1D cbar c) (hb : √cbar ≤ b)
    {u : ℝ × ℝ → ℝ} {x t τ : ℝ} (hu_x : Differentiable ℝ (fun ξ ↦ u (ξ, τ)))
    (hab_u : absorbingBCRight u (invTravelTime c hc b) τ) :
    absorbingBCRight (fun p ↦ ψ (p.2 - p.1)) x t ∧
      deriv (deriv (fun s ↦ ψ (s - x))) t = deriv (deriv (fun ξ ↦ ψ (t - ξ))) x ∧
      deriv (fun η ↦ liouvilleField c hc u (η, τ)) b +
        deriv (fun s ↦ liouvilleField c hc u (b, s)) τ = 0 := by
  have hx_eq : (fun ξ ↦ ψ (t - ξ)) = fun ξ ↦ ψ ((-1) * ξ + t) := funext fun ξ ↦ by ring_nf
  have ht_eq : (fun s ↦ ψ (s - x)) = fun s ↦ ψ (1 * s + (-x)) := funext fun s ↦ by ring_nf
  obtain ⟨hdx, hddx⟩ := deriv_affine_comp hψ (-1) t x
  obtain ⟨hdt, hddt⟩ := deriv_affine_comp hψ 1 (-x) t
  have harg : (-1) * x + t = 1 * t + (-x) := by ring
  obtain ⟨hQb, hdQb, _, _⟩ := liouville_outside_identities c hc u (Or.inr hb) τ
  have hwy : deriv (fun η ↦ liouvilleField c hc u (η, τ)) b =
      deriv (fun ξ ↦ u (ξ, τ)) (invTravelTime c hc b) := by
    rw [(hasDerivAt_liouville_slice c hc hu_x b).deriv, hQb, hdQb]; ring
  have hwt : deriv (fun s ↦ liouvilleField c hc u (b, s)) τ =
      deriv (fun s ↦ u (invTravelTime c hc b, s)) τ := by
    rw [show (fun s ↦ liouvilleField c hc u (b, s)) = fun s ↦ u (invTravelTime c hc b, s) from
      funext fun s ↦ (liouville_outside_identities c hc u (Or.inr hb) s).2.2.2]
  refine ⟨?_, ?_, by rw [hwy, hwt]; exact hab_u⟩
  · simp only [absorbingBCRight, hx_eq, ht_eq, hdx, hdt, harg]; ring
  · rw [ht_eq, hx_eq, hddt, hddx, harg]; ring

/-- Dimensionless rescaled wave-speed coefficient `c̃(x) = c(c₀ x)`. -/
def dimensionlessCoeff (c₀ : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ := c (c₀ * x)

/-- Dimensionless scaling: for `c₀ > 0`, `(c(y) / c₀²) u_{ss}(y, t) = u_{yy}(y, t)` at `y = c₀ x`
is equivalent to `c̃(x) ũ_{tt}(x, t) = ũ_{xx}(x, t)` for `ũ(x, t) = u(c₀ x, t)`. -/
theorem dimensionless_wave_pde_iff {c₀ : ℝ} (hc₀ : 0 < c₀) (c : ℝ → ℝ)
    {u : ℝ × ℝ → ℝ} (x t : ℝ) (hu : ContDiff ℝ 2 (fun y ↦ u (y, t))) :
    c (c₀ * x) / c₀ ^ 2 * deriv (deriv (fun s ↦ u (c₀ * x, s))) t =
      deriv (deriv (fun y ↦ u (y, t))) (c₀ * x) ↔
      dimensionlessCoeff c₀ c x * deriv (deriv (fun s ↦ u (c₀ * x, s))) t =
        deriv (deriv (fun ξ ↦ u (c₀ * ξ, t))) x := by
  have h2 := (deriv_affine_comp hu c₀ 0 x).2
  simp only [add_zero] at h2
  rw [h2, dimensionlessCoeff]
  have hne : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀.ne'
  constructor <;> intro h <;> { field_simp [hne] at h ⊢; linarith }

/-- Frequency-domain spatial propagation ODE `û_x(x) + i k û(x) = 0` on `[a, atilde]`. -/
def spatialFourierModeEq (k a atilde : ℝ) (uhat : ℝ → ℂ) : Prop :=
  ∀ x ∈ Icc a atilde, deriv uhat x + Complex.I * (k : ℂ) * uhat x = 0

/-- Exponential wave mode `x ↦ u₀ * exp (i k (a - x))` is `ℝ`-differentiable and satisfies
`spatialFourierModeEq k a atilde`. -/
theorem spatialFourierModeEq_exp (k a atilde : ℝ) (u₀ : ℂ) :
    Differentiable ℝ (fun x : ℝ ↦ u₀ * Complex.exp (Complex.I * (k : ℂ) * (a - x : ℝ))) ∧
      spatialFourierModeEq k a atilde
        (fun x : ℝ ↦ u₀ * Complex.exp (Complex.I * (k : ℂ) * (a - x : ℝ))) := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun s : ℝ ↦ u₀ * Complex.exp (Complex.I * (k : ℂ) * (a - s : ℝ)))
      (-(Complex.I * (k : ℂ)) *
        (u₀ * Complex.exp (Complex.I * (k : ℂ) * (a - x : ℝ)))) x := fun x ↦ by
    have hcoe : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)
    have hsub : HasDerivAt (fun s : ℝ ↦ ((a - s : ℝ) : ℂ)) (-1 : ℂ) x := by
      simpa [Complex.ofReal_sub] using (hasDerivAt_const x (a : ℂ)).fun_sub hcoe
    have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (a - s : ℝ))
        (-(Complex.I * (k : ℂ))) x := by
      simpa using hsub.const_mul (Complex.I * (k : ℂ))
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (a - s : ℝ)))
        (-(Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (a - x : ℝ))) x := by
      simpa [Function.comp_def, smul_eq_mul] using (Complex.hasDerivAt_exp _).scomp x harg
    convert hexp.const_mul u₀ using 1; ring
  exact ⟨fun x ↦ (hd x).differentiableAt, fun x _ ↦ by rw [(hd x).deriv]; ring⟩

/-- Frequency-domain spatial propagation identity: `spatialFourierModeEq k a atilde uhat` implies
`∂_x (û(x) e^{i k x}) = 0` on `[a, atilde]` and `û(x) = û(a) e^{i k (a - x)}`. -/
theorem spatialFourierMode_propagation {k a atilde : ℝ} {uhat : ℝ → ℂ}
    (huhat : Differentiable ℝ uhat) (hode : spatialFourierModeEq k a atilde uhat) :
    (∀ x ∈ Icc a atilde, deriv (fun s : ℝ ↦ uhat s * Complex.exp (Complex.I * k * s)) x = 0) ∧
      (∀ x ∈ Icc a atilde, uhat x = uhat a * Complex.exp (Complex.I * k * (a - x : ℝ))) := by
  let g : ℝ → ℂ := fun s ↦ uhat s * Complex.exp (Complex.I * k * s)
  have hgd : ∀ s : ℝ, HasDerivAt g
      ((deriv uhat s + Complex.I * k * uhat s) * Complex.exp (Complex.I * k * s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (k : ℂ) * (r : ℂ)) (Complex.I * k) s := by
      simpa [mul_one] using
        (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).const_mul (Complex.I * (k : ℂ))
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * k * r))
        ((Complex.I * k) * Complex.exp (Complex.I * k * s)) s := by
      simpa [Function.comp_def, smul_eq_mul] using (Complex.hasDerivAt_exp _).scomp s hlin
    convert (huhat s).hasDerivAt.mul hexp using 1; ring
  refine ⟨fun x hx ↦ by rw [(hgd x).deriv, hode x hx, zero_mul], fun x hx ↦ ?_⟩
  let F : ℝ → ℂ := fun s ↦ g s - g a
  have hFd : ∀ s, HasDerivAt F
      ((deriv uhat s + Complex.I * k * uhat s) * Complex.exp (Complex.I * k * s)) s :=
    fun s ↦ (hgd s).sub_const (g a)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := F) (f' := fun s ↦ (deriv uhat s + Complex.I * k * uhat s) *
      Complex.exp (Complex.I * k * s)) (K := 0) (a := a) (b := x)
    (fun s _ ↦ (hFd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hFd s).hasDerivWithinAt) (by simp [F])
    (fun s hs ↦ by rw [hode s ⟨hs.1, le_trans hs.2.le hx.2⟩, zero_mul, norm_zero, zero_mul])
    x ⟨hx.1, le_rfl⟩
  have hgeq : g x = g a := sub_eq_zero.mp hzero
  calc uhat x = g x * Complex.exp (-(Complex.I * k * x)) := by
        dsimp [g]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = uhat a * Complex.exp (Complex.I * k * (a - x : ℝ)) := by
        rw [hgeq]; dsimp [g]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Inverse Fourier synthesis over `ω ∈ (0, ∞)` of a solution `uhat` to
`spatialFourierModeEq ω a atilde` with boundary data `uhat a ω = φhat ω` reproduces the
time-shifted wave `∫₀^∞ φhat(ω) e^{-i ω (t + x - a)} dω` for `x ∈ [a, atilde]` and `t : ℝ`. -/
theorem spatialFourierSynthesis_eq_timeShift {a atilde : ℝ} {uhat : ℝ → ℝ → ℂ} {φhat : ℝ → ℂ}
    (huhat : ∀ ω ∈ Ioi (0 : ℝ), Differentiable ℝ (fun x ↦ uhat x ω))
    (hode : ∀ ω ∈ Ioi (0 : ℝ), spatialFourierModeEq ω a atilde (fun x ↦ uhat x ω))
    (hbc : ∀ ω ∈ Ioi (0 : ℝ), uhat a ω = φhat ω)
    (hφint : IntegrableOn φhat (Ioi (0 : ℝ))) :
    ∀ x ∈ Icc a atilde, ∀ t : ℝ,
      IntegrableOn (fun ω : ℝ ↦ uhat x ω * Complex.exp (-Complex.I * ω * t)) (Ioi (0 : ℝ)) ∧
      (∫ ω in Ioi (0 : ℝ), uhat x ω * Complex.exp (-Complex.I * ω * t)) =
        ∫ ω in Ioi (0 : ℝ), φhat ω * Complex.exp (-Complex.I * ω * (t + x - a : ℝ)) := by
  intro x hx t
  let s : ℝ := t + x - a
  have hmeas : AEStronglyMeasurable
      (fun ω : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) := Continuous.aestronglyMeasurable (by fun_prop)
  have hbnd : ∀ᵐ (ω : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
      ‖Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))‖ ≤ 1 :=
    Filter.Eventually.of_forall fun (ω : ℝ) ↦ by
      rw [show -Complex.I * (ω : ℂ) * (s : ℂ) = ((-(ω * s) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hint_rhs : IntegrableOn
      (fun ω : ℝ ↦ φhat ω * Complex.exp (-Complex.I * (ω : ℂ) * (t + x - a : ℝ)))
      (Ioi (0 : ℝ)) :=
    Integrable.congr (hφint.bdd_mul hmeas hbnd)
      (Filter.Eventually.of_forall fun ω ↦ by dsimp [s]; push_cast; ring)
  have heq : EqOn
      (fun ω : ℝ ↦ uhat x ω * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)))
      (fun ω : ℝ ↦ φhat ω * Complex.exp (-Complex.I * (ω : ℂ) * (t + x - a : ℝ)))
      (Ioi (0 : ℝ)) := fun ω hω ↦ by
    have hprop := (spatialFourierMode_propagation (huhat ω hω) (hode ω hω)).2 x hx
    dsimp only
    rw [hprop, hbc ω hω, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  exact ⟨hint_rhs.congr_fun heq.symm measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi heq⟩

/-- Non-trivial joint witness for `spatialFourierModeEq`, `spatialFourierMode_propagation`, and
`spatialFourierSynthesis_eq_timeShift` on `[-8, -1]` with `φhat(ω) = exp (-ω)`. -/
theorem spatialFourier_propagation_witness :
    let a : ℝ := -8
    let atilde : ℝ := -1
    let φhat : ℝ → ℂ := fun ω ↦ Complex.exp (-(ω : ℂ))
    let uhat : ℝ → ℝ → ℂ :=
      fun x ω ↦ Complex.exp (-(ω : ℂ)) * Complex.exp (Complex.I * ω * (a - x : ℝ))
    (∀ ω ∈ Ioi (0 : ℝ), Differentiable ℝ (fun x ↦ uhat x ω)) ∧
      (∀ ω ∈ Ioi (0 : ℝ), spatialFourierModeEq ω a atilde (fun x ↦ uhat x ω)) ∧
      (∀ ω ∈ Ioi (0 : ℝ), uhat a ω = φhat ω) ∧
      IntegrableOn φhat (Ioi (0 : ℝ)) ∧
      (∀ ω ∈ Ioi (0 : ℝ), ∀ x ∈ Icc a atilde,
        deriv (fun s : ℝ ↦ uhat s ω * Complex.exp (Complex.I * ω * s)) x = 0) ∧
      (∀ x ∈ Icc a atilde, ∀ t : ℝ,
        IntegrableOn (fun ω : ℝ ↦ uhat x ω * Complex.exp (-Complex.I * ω * t)) (Ioi (0 : ℝ)) ∧
        (∫ ω in Ioi (0 : ℝ), uhat x ω * Complex.exp (-Complex.I * ω * t)) =
          ∫ ω in Ioi (0 : ℝ), φhat ω * Complex.exp (-Complex.I * ω * (t + x - a : ℝ))) ∧
      uhat (-8) 1 ≠ 0 ∧ φhat 1 ≠ 0 := by
  intro a atilde φhat uhat
  have hexp : ∀ ω ∈ Ioi (0 : ℝ), Differentiable ℝ (fun x ↦ uhat x ω) ∧
      spatialFourierModeEq ω a atilde (fun x ↦ uhat x ω) := fun ω _ ↦
    spatialFourierModeEq_exp ω a atilde (Complex.exp (-(ω : ℂ)))
  have huhat : ∀ ω ∈ Ioi (0 : ℝ), Differentiable ℝ (fun x ↦ uhat x ω) := fun ω h ↦ (hexp ω h).1
  have hode : ∀ ω ∈ Ioi (0 : ℝ), spatialFourierModeEq ω a atilde (fun x ↦ uhat x ω) :=
    fun ω h ↦ (hexp ω h).2
  have hbc : ∀ ω ∈ Ioi (0 : ℝ), uhat a ω = φhat ω := fun ω _ ↦ by simp [uhat, φhat]
  have hcover : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    ext ω; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun hω ↦ ?_, fun ⟨n, hn1, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hn1⟩
    have hpos : 0 < Nat.ceil ω := Nat.ceil_pos.mpr hω
    exact ⟨Nat.ceil ω - 1, Nat.lt_ceil.mp (Nat.sub_lt hpos Nat.one_pos),
      by rw [Nat.sub_add_cancel hpos]; exact Nat.le_ceil ω⟩
  have hloc : ∀ n : ℕ, IntegrableOn φhat (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun n ↦
    ((show Continuous φhat by dsimp [φhat]; fun_prop).intervalIntegrable
      (n : ℝ) ((n + 1 : ℕ) : ℝ)).1
  have hbnd_n : ∀ n : ℕ, ∫ ω in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), ‖φhat ω‖ ≤ (Real.exp (-1)) ^ n :=
    fun n ↦ by
      have hconst : IntegrableOn (fun _ : ℝ ↦ (Real.exp (-1)) ^ n)
          (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hle := setIntegral_mono_on (hloc n).norm hconst measurableSet_Ioc fun ω hω ↦ by
        change ‖Complex.exp (-(ω : ℂ))‖ ≤ (Real.exp (-1)) ^ n
        rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
          ← Real.exp_nsmul (-1) n, nsmul_eq_mul]
        exact Real.exp_le_exp.mpr (by linarith [hω.1])
      refine hle.trans_eq ?_
      rw [← intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ n),
        intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hφint : IntegrableOn φhat (Ioi (0 : ℝ)) := hcover ▸
    integrableOn_iUnion_of_summable_integral_norm hloc
      ((summable_geometric_of_lt_one (Real.exp_pos (-1)).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).of_nonneg_of_le
        (fun n ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) hbnd_n)
  refine ⟨huhat, hode, hbc, hφint,
    fun ω hω ↦ (spatialFourierMode_propagation (huhat ω hω) (hode ω hω)).1,
    spatialFourierSynthesis_eq_timeShift huhat hode hbc hφint, ?_, Complex.exp_ne_zero _⟩
  dsimp [uhat, a]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Delay-and-sum 95% peak truncation `u_sad^tr`: retains `usad p` when
`usad p ≥ (95 / 100) * sup_{q ∈ S} |usad q|` and sets smaller values to `0`. -/
noncomputable def delaySumTruncate (S : Set (ℝ × ℝ)) (usad : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if (95 / 100 : ℝ) * sSup ((fun q ↦ |usad q|) '' S) ≤ usad p then usad p else 0

/-- Range and threshold properties of `delaySumTruncate` on a nonempty domain `S` where `|usad|`
is bounded above. -/
theorem delaySumTruncate_properties {S : Set (ℝ × ℝ)} {usad : ℝ × ℝ → ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove ((fun q ↦ |usad q|) '' S)) (p : ℝ × ℝ) :
    0 ≤ delaySumTruncate S usad p ∧
      (delaySumTruncate S usad p = 0 ∨
        (95 / 100 : ℝ) * sSup ((fun q ↦ |usad q|) '' S) ≤ delaySumTruncate S usad p) ∧
      (p ∈ S → |delaySumTruncate S usad p| ≤ sSup ((fun q ↦ |usad q|) '' S)) := by
  obtain ⟨q₀, hq₀⟩ := hS
  have hsup_nonneg : 0 ≤ sSup ((fun q ↦ |usad q|) '' S) :=
    le_trans (abs_nonneg (usad q₀)) (le_csSup hbdd ⟨q₀, hq₀, rfl⟩)
  dsimp [delaySumTruncate]; split_ifs with h
  · exact ⟨by linarith, Or.inr h, fun hp ↦ le_csSup hbdd ⟨p, hp, rfl⟩⟩
  · exact ⟨le_rfl, Or.inl rfl, fun _ ↦ by simpa using hsup_nonneg⟩

/-- First postprocessing stage `ε̃₂(x_s, y_s)` replacing values below half the slice supremum over
`y_s ∈ [l₁, l₂]` by that slice supremum. -/
noncomputable def slantPostprocessInner (l₁ l₂ : ℝ) (eps1 : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let m := sSup ((fun y ↦ eps1 (p.1, y)) '' Icc l₁ l₂)
  if eps1 p < (1 / 2 : ℝ) * m then m else eps1 p

/-- Final postprocessed slant-range dielectric profile `ε̃_comp(x_s, y_s)` equal to the supremum
of `slantPostprocessInner` on `[s₁, s₂] × [l₁, l₂]` inside the box and `1` outside. -/
noncomputable def slantPostprocessComp (s₁ s₂ l₁ l₂ : ℝ) (eps1 : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let box := Icc s₁ s₂ ×ˢ Icc l₁ l₂
  if p ∈ box then sSup (slantPostprocessInner l₁ l₂ eps1 '' box) else 1

/-- Slice supremum invariance of `slantPostprocessInner` and piecewise constant characterization
of `slantPostprocessComp`. -/
theorem slantPostprocess_characterization {s₁ s₂ l₁ l₂ : ℝ} (hl : l₁ ≤ l₂)
    {eps1 : ℝ × ℝ → ℝ} (p : ℝ × ℝ)
    (hbdd_slice : BddAbove ((fun y ↦ eps1 (p.1, y)) '' Icc l₁ l₂)) :
    sSup ((fun y ↦ slantPostprocessInner l₁ l₂ eps1 (p.1, y)) '' Icc l₁ l₂) =
      sSup ((fun y ↦ eps1 (p.1, y)) '' Icc l₁ l₂) ∧
      (p ∉ Icc s₁ s₂ ×ˢ Icc l₁ l₂ → slantPostprocessComp s₁ s₂ l₁ l₂ eps1 p = 1) := by
  refine ⟨?_, fun hp ↦ by
    unfold slantPostprocessComp; exact ite_eq_right_iff.mpr fun h ↦ absurd h hp⟩
  set M := sSup ((fun y ↦ eps1 (p.1, y)) '' Icc l₁ l₂)
  have hle : ∀ y ∈ Icc l₁ l₂, slantPostprocessInner l₁ l₂ eps1 (p.1, y) ≤ M := fun y hy ↦ by
    dsimp [slantPostprocessInner]; split_ifs
    · exact le_rfl
    · exact le_csSup hbdd_slice ⟨y, hy, rfl⟩
  have hbdd2 : BddAbove ((fun y ↦ slantPostprocessInner l₁ l₂ eps1 (p.1, y)) '' Icc l₁ l₂) :=
    ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hle y hy⟩
  have hne2 : ((fun y ↦ slantPostprocessInner l₁ l₂ eps1 (p.1, y)) '' Icc l₁ l₂).Nonempty :=
    ⟨slantPostprocessInner l₁ l₂ eps1 (p.1, l₁), l₁, ⟨le_rfl, hl⟩, rfl⟩
  apply le_antisymm (csSup_le hne2 (by rintro _ ⟨y, hy, rfl⟩; exact hle y hy))
  rcases le_or_gt 0 M with hM0 | hMneg
  · have hne1 : ((fun y ↦ eps1 (p.1, y)) '' Icc l₁ l₂).Nonempty :=
      ⟨eps1 (p.1, l₁), l₁, ⟨le_rfl, hl⟩, rfl⟩
    refine csSup_le hne1 ?_
    rintro _ ⟨y, hy, rfl⟩
    refine le_trans ?_ (le_csSup hbdd2 ⟨y, hy, rfl⟩)
    dsimp [slantPostprocessInner]; split_ifs <;> linarith
  · have hall : ∀ y ∈ Icc l₁ l₂, slantPostprocessInner l₁ l₂ eps1 (p.1, y) = M := fun y hy ↦ by
      have hyM : eps1 (p.1, y) ≤ M := le_csSup hbdd_slice ⟨y, hy, rfl⟩
      dsimp [slantPostprocessInner]; split_ifs <;> first | rfl | linarith
    exact (hall l₁ ⟨le_rfl, hl⟩).symm.trans_le (le_csSup hbdd2 ⟨l₁, ⟨le_rfl, hl⟩, rfl⟩)

end Papers.arxiv_2103_10431

end
