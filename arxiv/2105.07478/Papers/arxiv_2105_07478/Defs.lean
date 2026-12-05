module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Ducrot, Hao Kang, Pierre Magal, "A
   short proof for Hopf bifurcation in Gurtin-MacCamy’s population dynamics model",
   arXiv:2105.07478, https://arxiv.org/abs/2105.07478, DOI: https://doi.org/10.1090/proc/15892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.HalfLine
public import PaperLib.Analysis.UnboundedOperator.Complexification
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Core Spaces, Operators, and Assumptions for Gurtin-MacCamy Hopf Bifurcation

This module sets up the canonical Banach state spaces, Sobolev trace representative, unbounded
age-structured differential operators, bounded-variation and Stieltjes-measure definitions, and
standing structural and spectral assumptions for Gurtin-MacCamy's age-structured population
dynamics model (`arXiv:2105.07478`, under standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2105.07478».halfLineMeasure`: Lebesgue measure restricted to `(0, ∞)`.
- `Papers.«arxiv-2105.07478».AgeSobolev`: canonical Sobolev space `W^{1,1}((0, ∞), ℝ)`.
- `Papers.«arxiv-2105.07478».ageEval`, `ageTraceZeroCLM`: continuous representative on `[0, ∞)`
  and boundary trace at age `0` for `W^{1,1}((0, ∞), ℝ)`.
- `Papers.«arxiv-2105.07478».StateSpace`, `StateSpaceZero`: `X = ℝ × L¹((0, ∞), ℝ)` with the
  `ℓ¹` product norm `|α| + ‖ψ‖_{L¹}` and its closed subspace `X₀ = {0} × L¹((0, ∞), ℝ)`.
- `Papers.«arxiv-2105.07478».ageOperator`, `birthMap`: linear age operator `A : D(A) ⊂ X → X`
  and nonlinear boundary operator `H : ℝ × X₀ → X`.
- `Papers.«arxiv-2105.07478».IsClassicalPeriodicSolution`, `IsAbstractCauchySolution`: classical
  periodic PDE solutions of `(1.1)` and global `C¹` solutions of the abstract Cauchy problem
  `(2.1)`.
- `Papers.«arxiv-2105.07478».pointwiseVariation`, `IsBoundedVariationHalfLine`,
  `halfLineStieltjesMeasure`: variation `T_F(a)`, bounded variation on `[0, ∞)`, and Borel signed
  Stieltjes measure `μ_F`.
- `Papers.«arxiv-2105.07478».IsFertilityRegular`, `IsEquilibriumBranch`,
  `IsHopfBifurcationPoint`: structural and spectral hypotheses on `(m, b, f, I, w̄, ν₀, ω₀)`.

## Source correspondence

- Equation `(1.1)` (`main.tex:155-161`): `IsClassicalPeriodicSolution`.
- Section 2 (`main.tex:180-249`): `StateSpace`, `StateSpaceZero`, `ageOperatorDomain`,
  `ageOperator`, `birthMap`, `IsAbstractCauchySolution`.
- Definition (`main.tex:256-266`): `pointwiseVariation`, `IsBoundedVariationHalfLine`.
- Assumption 3.2 (`main.tex:279-288`): `fertilityKernel`, `ageWeightedKernel`,
  `IsFertilityRegular`.
- Assumption 3.4 (`main.tex:320-332`): `IsEquilibriumBranch`, `equilibriumDensity`.
- Operators `∂_v H(ν, v̄_ν)`, `B_ν`, and `Δ(ν, λ)` (`main.tex:334-369`): `linearizedBirthCLM`,
  `linearizedOperator`, `spectralHalfPlane`, `charFun`.
- Assumption 3.7 (`main.tex:482-509`): `IsHopfBifurcationPoint`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for downstream statement notes.
-/

public section

namespace Papers.arxiv_2105_07478

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

/-! ### 1. Half-line measure and `W^{1,1}((0, ∞), ℝ)` continuous representative -/

/-- Lebesgue measure restricted to `(0, ∞)`. -/
noncomputable abbrev halfLineMeasure : Measure ℝ :=
  volume.restrict (TauCeti.W1p.halfLineOpens : Set ℝ)

theorem halfLineMeasure_eq : halfLineMeasure = volume.restrict (Ioi (0 : ℝ)) := by rfl

/-- The canonical Sobolev space `W^{1,1}((0, ∞), ℝ)` from `TauCeti.W1p`. -/
abbrev AgeSobolev : Type := TauCeti.W1p volume TauCeti.W1p.halfLineOpens 1

private lemma Ioo_le_halfLineOpens {a b : ℝ} (ha : 0 ≤ a) :
    (⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ TauCeti.W1p.halfLineOpens :=
  fun _ hx ↦ ha.trans_lt hx.1

private noncomputable def restrictAgeToIoo {a b : ℝ} (ha : 0 ≤ a) :
    AgeSobolev →L[ℝ] TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1 :=
  TauCeti.W1p.restrictL (Ioo_le_halfLineOpens ha)

private theorem intervalRep_restrictAge_eq {a b R : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbR : b ≤ R) (u : AgeSobolev) {x : ℝ} (hx : x ∈ Icc a b) :
    TauCeti.W1p.intervalRepresentativeL hab (restrictAgeToIoo ha u) ⟨x, hx⟩ =
      TauCeti.W1p.intervalRepresentativeL ((ha.trans_lt hab).trans_le hbR)
        (restrictAgeToIoo le_rfl u) ⟨x, ha.trans hx.1, hx.2.trans hbR⟩ := by
  have hR : 0 < R := (ha.trans_lt hab).trans_le hbR
  have hsub : Ioo a b ⊆ Ioo 0 R := fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans_le hbR⟩
  have hae :=
    ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (restrictAgeToIoo ha u)).symm.trans
      (TauCeti.W1p.value_restrictL_ae (Ioo_le_halfLineOpens ha) u)).trans
    (ae_restrict_of_ae_restrict_of_subset hsub
      ((TauCeti.W1p.value_restrictL_ae (Ioo_le_halfLineOpens le_rfl) u).symm.trans
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hR (restrictAgeToIoo le_rfl u))))
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae
    ((TauCeti.W1p.intervalRepresentativeL hab _).continuous.comp continuous_projIcc).continuousOn
    ((TauCeti.W1p.intervalRepresentativeL hR _).continuous.comp continuous_projIcc).continuousOn hx
  simpa only [projIcc_of_mem hab.le hx,
    projIcc_of_mem hR.le (show x ∈ Icc 0 R from ⟨ha.trans hx.1, hx.2.trans hbR⟩)] using heq

/-- Continuous representative on `[0, ∞)` of `u ∈ W^{1,1}((0, ∞), ℝ)`, extended by `0` on
`(-∞, 0)`. -/
noncomputable def ageEval (u : AgeSobolev) (x : ℝ) : ℝ :=
  if hx : 0 ≤ x then
    TauCeti.W1p.intervalRepresentativeL (by linarith : (0 : ℝ) < x + 1)
      (restrictAgeToIoo le_rfl u) ⟨x, hx, by linarith⟩
  else 0

@[simp]
theorem ageEval_of_neg (u : AgeSobolev) {x : ℝ} (hx : x < 0) : ageEval u x = 0 := by
  simp [ageEval, not_le.mpr hx]

private theorem ageEval_eq_intervalRepresentativeL {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u : AgeSobolev) {x : ℝ} (hx : x ∈ Icc a b) :
    ageEval u x = TauCeti.W1p.intervalRepresentativeL hab (restrictAgeToIoo ha u) ⟨x, hx⟩ := by
  have hx0 : 0 ≤ x := ha.trans hx.1
  simp only [ageEval, hx0, ↓reduceDIte]
  exact (intervalRep_restrictAge_eq le_rfl (by linarith)
      (le_max_left (x + 1) b) u ⟨hx0, by linarith⟩).trans
    (intervalRep_restrictAge_eq ha hab (le_max_right (x + 1) b) u hx).symm

/-- `ageEval u` is continuous on `[0, ∞)`. -/
theorem continuousOn_ageEval (u : AgeSobolev) : ContinuousOn (ageEval u) (Ici 0) := by
  intro x hx
  have hR : (0 : ℝ) < x + 1 := by linarith [mem_Ici.mp hx]
  have hEq : ∀ t ∈ Icc 0 (x + 1), ageEval u t =
      (TauCeti.W1p.intervalRepresentativeL hR (restrictAgeToIoo le_rfl u) ∘
        projIcc 0 (x + 1) hR.le) t := fun t ht ↦ by
    rw [ageEval_eq_intervalRepresentativeL le_rfl hR u ht, Function.comp_apply,
      projIcc_of_mem hR.le ht]
  refine (((TauCeti.W1p.intervalRepresentativeL hR (restrictAgeToIoo le_rfl u)).continuous.comp
      (continuous_projIcc (h := hR.le))).continuousOn x hx).congr_of_eventuallyEq ?_
    (hEq x ⟨mem_Ici.mp hx, by linarith⟩)
  filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one x))] with t ht
  exact hEq t ⟨ht.1, ht.2.le⟩

/-- `ageEval u` agrees almost everywhere on `(0, ∞)` with `W1p.value u`. -/
theorem value_ae_eq_ageEval (u : AgeSobolev) :
    (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[halfLineMeasure] ageEval u := by
  change (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] ageEval u
  rw [show Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1 : ℝ) by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, hn.trans (lt_add_one _)⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩]
  refine (ae_restrict_iUnion_iff (fun n : ℕ ↦ Ioo (0 : ℝ) (n + 1 : ℝ)) _).2 fun n ↦ ?_
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(TauCeti.W1p.value_restrictL_ae (Ioo_le_halfLineOpens le_rfl) u).symm.trans
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hR (restrictAgeToIoo le_rfl u)),
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, projIcc_of_mem hR.le (Ioo_subset_Icc_self hmem),
    ← ageEval_eq_intervalRepresentativeL le_rfl hR u (Ioo_subset_Icc_self hmem)]

/-- Uniqueness of the continuous representative on `[0, ∞)`. -/
theorem ageEval_eq_of_continuousOn_ae_eq (u : AgeSobolev) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[halfLineMeasure] g)
    {x : ℝ} (hx : 0 ≤ x) : ageEval u x = g x := by
  have hR : (0 : ℝ) < x + 1 := by linarith
  have hsub : Ioo (0 : ℝ) (x + 1) ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have hae' : ageEval u =ᵐ[volume.restrict (Icc 0 (x + 1))] g := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_ae_restrict_of_subset hsub ((value_ae_eq_ageEval u).symm.trans hae)
  exact Measure.eqOn_Icc_of_ae_eq volume hR.ne hae'
    ((continuousOn_ageEval u).mono Icc_subset_Ici_self)
    (hg.mono Icc_subset_Ici_self) ⟨hx, by linarith⟩

@[simp]
theorem ageEval_zero_map (x : ℝ) : ageEval 0 x = 0 := by
  by_cases hx : 0 ≤ x
  · simp [ageEval, hx]
  · exact ageEval_of_neg 0 (not_le.mp hx)

@[simp]
theorem ageEval_add (u v : AgeSobolev) (x : ℝ) :
    ageEval (u + v) x = ageEval u x + ageEval v x := by
  by_cases hx : 0 ≤ x
  · simp [ageEval, hx]
  · simp [ageEval_of_neg _ (not_le.mp hx)]

@[simp]
theorem ageEval_sub (u v : AgeSobolev) (x : ℝ) :
    ageEval (u - v) x = ageEval u x - ageEval v x := by
  by_cases hx : 0 ≤ x
  · simp [ageEval, hx]
  · simp [ageEval_of_neg _ (not_le.mp hx)]

@[simp]
theorem ageEval_neg (u : AgeSobolev) (x : ℝ) : ageEval (-u) x = -ageEval u x := by
  by_cases hx : 0 ≤ x
  · simp [ageEval, hx]
  · simp [ageEval_of_neg _ (not_le.mp hx)]

@[simp]
theorem ageEval_smul (c : ℝ) (u : AgeSobolev) (x : ℝ) :
    ageEval (c • u) x = c * ageEval u x := by
  by_cases hx : 0 ≤ x
  · simp [ageEval, hx]
  · simp [ageEval_of_neg _ (not_le.mp hx)]

/-- Fundamental theorem of calculus for `ageEval u` on `[0, ∞)`. -/
theorem ageEval_sub_eq_integral_gradient (u : AgeSobolev) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ageEval u b - ageEval u a = ∫ t in a..b, (TauCeti.W1p.gradient u : ℝ → ℝ) t := by
  let R : ℝ := max a b + 1
  have hR : 0 < R := by positivity
  have haR : a ∈ Icc 0 R := ⟨ha, (le_max_left a b).trans (lt_add_one _).le⟩
  have hbR : b ∈ Icc 0 R := ⟨hb, (le_max_right a b).trans (lt_add_one _).le⟩
  rw [ageEval_eq_intervalRepresentativeL le_rfl hR u hbR,
    ageEval_eq_intervalRepresentativeL le_rfl hR u haR,
    ← TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hR (restrictAgeToIoo le_rfl u)
      ⟨a, haR⟩ ⟨b, hbR⟩]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc a b ⊆ Ioo 0 R := by
    intro t ht
    rw [mem_uIoc] at ht
    rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · exact ⟨ha.trans_lt ht1, ht2.trans_lt ((le_max_right a b).trans_lt (lt_add_one _))⟩
    · exact ⟨hb.trans_lt ht1, ht2.trans_lt ((le_max_left a b).trans_lt (lt_add_one _))⟩
  have hgrad : ((TauCeti.W1p.gradient (restrictAgeToIoo (a := 0) (b := R) le_rfl u) : ℝ → ℝ)) =ᵐ[
      volume.restrict (Ioo 0 R)] (TauCeti.W1p.gradient u : ℝ → ℝ) :=
    TauCeti.W1p.gradient_restrictL_ae (Ioo_le_halfLineOpens (a := 0) (b := R) le_rfl) u
  exact (ae_restrict_iff' measurableSet_uIoc).mp
    (ae_restrict_of_ae_restrict_of_subset hsub hgrad)

/-- Pointwise evaluation at age `0` as a continuous linear functional on `W^{1,1}((0, ∞), ℝ)`. -/
noncomputable def ageTraceZeroCLM : AgeSobolev →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (TauCeti.W1p.intervalTraceL (p := 1) zero_lt_one)).comp
    (TauCeti.W1p.restrictL (Ioo_le_halfLineOpens (a := 0) (b := 1) le_rfl))

@[simp]
theorem ageTraceZeroCLM_apply (u : AgeSobolev) : ageTraceZeroCLM u = ageEval u 0 := by
  change ((TauCeti.W1p.intervalTraceL (p := 1) zero_lt_one)
    (restrictAgeToIoo le_rfl u)).1 = ageEval u 0
  rw [TauCeti.W1p.intervalTraceL_apply]
  exact (ageEval_eq_intervalRepresentativeL le_rfl zero_lt_one u ⟨le_rfl, zero_le_one⟩).symm

private theorem hasWeakFDerivOn_of_ageFTC {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hg_lp : MemLp g 1 halfLineMeasure)
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t) :
    TauCeti.HasWeakFDerivOn volume TauCeti.W1p.halfLineOpens f (fun x ↦ innerSL ℝ (g x)) := by
  have hg_int : IntegrableOn g (Ioi 0) volume := memLp_one_iff_integrable.mp hg_lp
  have hline : TauCeti.HasWeakLineDerivOn volume TauCeti.W1p.halfLineOpens f g 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, (hf_cont.mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi,
        hg_int.locallyIntegrableOn, fun φ ↦ ?_⟩
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.bddAbove
    let R : ℝ := max M 0 + 1
    have hweakR : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 R, isOpen_Ioo⟩ f g 1 := by
      refine (((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 R, isOpen_Ioo⟩)
          (v := 1) (f 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
            (hg_int.mono_set Ioo_subset_Ioi_self))).congr_ae ?_).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add g))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [Pi.add_apply]
      linarith [hftc 0 t le_rfl ht.1.le]
    exact hweakR.integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, fun x hx ↦
        ⟨φ.tsupport_subset hx, (hM hx).trans_lt ((le_max_left M 0).trans_lt (lt_add_one _))⟩⟩
  refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction v

/-- FTC constructor for `AgeSobolev = W^{1,1}((0, ∞), ℝ)`: given `f, g ∈ L¹((0, ∞), ℝ)` with `f`
continuous on `[0, ∞)` and `f b - f a = ∫ t in a..b, g t` for all `0 ≤ a ≤ b`, builds the element
`u ∈ W^{1,1}((0, ∞), ℝ)` with `ageEval u = f` on `[0, ∞)` and `gradient u =ᵐ g` on `(0, ∞)`. -/
noncomputable def ageSobolevOfFTC {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_lp : MemLp f 1 halfLineMeasure) (hg_lp : MemLp g 1 halfLineMeasure)
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t) : AgeSobolev :=
  TauCeti.W1p.mk (hf_lp.toLp f) (hg_lp.toLp g)
    (((hasWeakFDerivOn_of_ageFTC hf_cont hg_lp hftc).congr_ae
      hf_lp.coeFn_toLp.symm).congr_ae_deriv (hg_lp.coeFn_toLp.mono fun _ hx ↦ by
        dsimp only; rw [hx]))

theorem value_ageSobolevOfFTC_ae {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_lp : MemLp f 1 halfLineMeasure) (hg_lp : MemLp g 1 halfLineMeasure)
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t) :
    (TauCeti.W1p.value (ageSobolevOfFTC hf_cont hf_lp hg_lp hftc) : ℝ → ℝ) =ᵐ[halfLineMeasure]
      f := by
  rw [ageSobolevOfFTC, TauCeti.W1p.value_mk]
  exact hf_lp.coeFn_toLp

@[simp]
theorem ageEval_ageSobolevOfFTC {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_lp : MemLp f 1 halfLineMeasure) (hg_lp : MemLp g 1 halfLineMeasure)
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t) {x : ℝ} (hx : 0 ≤ x) :
    ageEval (ageSobolevOfFTC hf_cont hf_lp hg_lp hftc) x = f x :=
  ageEval_eq_of_continuousOn_ae_eq _ hf_cont
    (value_ageSobolevOfFTC_ae hf_cont hf_lp hg_lp hftc) hx

theorem gradient_ageSobolevOfFTC_ae {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_lp : MemLp f 1 halfLineMeasure) (hg_lp : MemLp g 1 halfLineMeasure)
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t) :
    (TauCeti.W1p.gradient (ageSobolevOfFTC hf_cont hf_lp hg_lp hftc) : ℝ → ℝ) =ᵐ[halfLineMeasure]
      g := by
  rw [ageSobolevOfFTC, TauCeti.W1p.gradient_mk]
  exact hg_lp.coeFn_toLp

/-! ### 2. State space `X`, subspace `X₀`, unbounded operator `A`, and birth map `H` -/

/-- The Banach space `X = ℝ × L¹((0, ∞), ℝ)` endowed with the `ℓ¹` product norm
`‖(α, ψ)‖ = |α| + ‖ψ‖_{L¹}` (`main.tex:181-189`). -/
abbrev StateSpace : Type := WithLp 1 (ℝ × Lp ℝ 1 halfLineMeasure)

theorem stateSpace_norm_eq (x : StateSpace) : ‖x‖ = |x.fst| + ‖x.snd‖ := by
  simpa [Real.norm_eq_abs] using WithLp.prod_norm_eq_add (p := 1) (by simp) x

/-- The closed subspace `X₀ = {0} × L¹((0, ∞), ℝ) ⊂ X` (`main.tex:182`). -/
noncomputable def stateSpaceZeroSubmodule : Submodule ℝ StateSpace :=
  LinearMap.ker (WithLp.fstL 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure)).toLinearMap

theorem stateSpaceZeroSubmodule_def :
    stateSpaceZeroSubmodule =
      LinearMap.ker (WithLp.fstL 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure)).toLinearMap := by rfl

@[simp]
theorem mem_stateSpaceZeroSubmodule_iff {x : StateSpace} :
    x ∈ stateSpaceZeroSubmodule ↔ x.fst = 0 := by rfl

theorem isClosed_stateSpaceZeroSubmodule : IsClosed (stateSpaceZeroSubmodule : Set StateSpace) :=
  (WithLp.fstL 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure)).isClosed_ker

/-- Carrier type for `X₀ = {0} × L¹((0, ∞), ℝ)`. -/
abbrev StateSpaceZero : Type := stateSpaceZeroSubmodule

/-- Canonical linear isometric equivalence between `X₀` and `L¹((0, ∞), ℝ)`. -/
noncomputable def stateSpaceZeroEquivLp : StateSpaceZero ≃ₗᵢ[ℝ] Lp ℝ 1 halfLineMeasure where
  toFun v := (v : StateSpace).snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨WithLp.toLp 1 (0, ψ), mem_stateSpaceZeroSubmodule_iff.mpr rfl⟩
  left_inv v := by
    ext : 1
    apply (WithLp.equiv 1 _).injective
    ext
    · exact (mem_stateSpaceZeroSubmodule_iff.mp v.2).symm
    · rfl
  right_inv _ := rfl
  norm_map' v := by
    change ‖(v : StateSpace).snd‖ = ‖(v : StateSpace)‖
    rw [stateSpace_norm_eq, mem_stateSpaceZeroSubmodule_iff.mp v.2, abs_zero, zero_add]

@[simp]
theorem stateSpaceZeroEquivLp_apply (v : StateSpaceZero) :
    stateSpaceZeroEquivLp v = (v : StateSpace).snd := by rfl

@[simp]
theorem coe_stateSpaceZeroEquivLp_symm (ψ : Lp ℝ 1 halfLineMeasure) :
    (stateSpaceZeroEquivLp.symm ψ : StateSpace) = WithLp.toLp 1 (0, ψ) := by rfl

/-- Continuous linear embedding of `W^{1,1}((0, ∞), ℝ)` into `X` via `ψ ↦ (0, ψ)`. -/
noncomputable def ageSobolevToStateCLM : AgeSobolev →L[ℝ] StateSpace :=
  ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure)).symm :
      ℝ × Lp ℝ 1 halfLineMeasure →L[ℝ] StateSpace).comp
    ((0 : AgeSobolev →L[ℝ] ℝ).prod
      (TauCeti.W1p.valueL (mu := volume) (Omega := TauCeti.W1p.halfLineOpens) (p := 1)))

@[simp]
theorem ageSobolevToStateCLM_apply (ψ : AgeSobolev) :
    ageSobolevToStateCLM ψ = WithLp.toLp 1 ((0 : ℝ), TauCeti.W1p.value ψ) := by
  apply (WithLp.equiv 1 _).injective
  ext : 1
  · rfl
  · exact TauCeti.W1p.valueL_apply ψ

theorem ageSobolevToStateCLM_injective : Function.Injective ageSobolevToStateCLM := by
  intro ψ₁ ψ₂ h
  have hval : TauCeti.W1p.value ψ₁ = TauCeti.W1p.value ψ₂ := by
    have hsnd := congrArg WithLp.snd h
    simpa only [ageSobolevToStateCLM_apply, WithLp.toLp_snd] using hsnd
  exact TauCeti.W1p.ext_value hval

/-- Domain `D(A) = {0} × W^{1,1}((0, ∞), ℝ)` as a submodule of `X` (`main.tex:199`). -/
@[expose] noncomputable def ageOperatorDomain : Submodule ℝ StateSpace :=
  LinearMap.range ageSobolevToStateCLM.toLinearMap

theorem ageOperatorDomain_def :
    ageOperatorDomain = LinearMap.range ageSobolevToStateCLM.toLinearMap := rfl

@[simp]
theorem mem_ageOperatorDomain_iff {x : StateSpace} :
    x ∈ ageOperatorDomain ↔ ∃ ψ : AgeSobolev, WithLp.toLp 1 ((0 : ℝ), TauCeti.W1p.value ψ) = x := by
  simp only [ageOperatorDomain, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    ageSobolevToStateCLM_apply]

/-- Linear equivalence identifying `W^{1,1}((0, ∞), ℝ)` with `D(A) = {0} × W^{1,1}((0, ∞), ℝ)`. -/
noncomputable def ageSobolevEquivDomain : AgeSobolev ≃ₗ[ℝ] ageOperatorDomain :=
  LinearEquiv.ofInjective ageSobolevToStateCLM.toLinearMap ageSobolevToStateCLM_injective

@[simp]
theorem coe_ageSobolevEquivDomain (ψ : AgeSobolev) :
    (ageSobolevEquivDomain ψ : StateSpace) = WithLp.toLp 1 ((0 : ℝ), TauCeti.W1p.value ψ) := by
  change ageSobolevToStateCLM ψ = _
  exact ageSobolevToStateCLM_apply ψ

@[simp]
theorem ageSobolevEquivDomain_symm_coe (x : ageOperatorDomain) :
    WithLp.toLp 1 ((0 : ℝ), TauCeti.W1p.value (ageSobolevEquivDomain.symm x)) =
      (x : StateSpace) := by
  simpa only [coe_ageSobolevEquivDomain] using
    congrArg Subtype.val (ageSobolevEquivDomain.apply_symm_apply x)

/-- Action `ψ ↦ (-ψ(0), -ψ' - m ψ)` of the age-structured differential operator on `W^{1,1}`. -/
noncomputable def ageActionCLM (m : ℝ) : AgeSobolev →L[ℝ] StateSpace :=
  ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure)).symm :
      ℝ × Lp ℝ 1 halfLineMeasure →L[ℝ] StateSpace).comp
    ((-ageTraceZeroCLM).prod
      (-(TauCeti.W1p.gradientL (mu := volume) (Omega := TauCeti.W1p.halfLineOpens) (p := 1)) -
        m • (TauCeti.W1p.valueL (mu := volume) (Omega := TauCeti.W1p.halfLineOpens) (p := 1))))

@[simp]
theorem ageActionCLM_apply (m : ℝ) (ψ : AgeSobolev) :
    ageActionCLM m ψ =
      WithLp.toLp 1 (-ageEval ψ 0, -TauCeti.W1p.gradient ψ - m • TauCeti.W1p.value ψ) := by
  apply (WithLp.equiv 1 _).injective
  ext : 1
  · change -ageTraceZeroCLM ψ = -ageEval ψ 0
    rw [ageTraceZeroCLM_apply]
  · change -TauCeti.W1p.gradientL ψ - m • TauCeti.W1p.valueL ψ =
        -TauCeti.W1p.gradient ψ - m • TauCeti.W1p.value ψ
    rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]

/-- The unbounded linear operator `A : D(A) ⊂ X → X` given by
`A(0, ψ) = (-ψ(0), -ψ' - m ψ)` (`main.tex:191-200`). -/
@[expose] noncomputable def ageOperator (m : ℝ) : StateSpace →ₗ.[ℝ] StateSpace where
  domain := ageOperatorDomain
  toFun := (ageActionCLM m).toLinearMap.comp ageSobolevEquivDomain.symm.toLinearMap

@[simp]
theorem ageOperator_domain (m : ℝ) : (ageOperator m).domain = ageOperatorDomain := rfl

@[simp]
theorem ageOperator_apply_equiv (m : ℝ) (ψ : AgeSobolev) :
    ageOperator m (ageSobolevEquivDomain ψ) =
      WithLp.toLp 1 (-ageEval ψ 0, -TauCeti.W1p.gradient ψ - m • TauCeti.W1p.value ψ) := by
  change ageActionCLM m (ageSobolevEquivDomain.symm (ageSobolevEquivDomain ψ)) = _
  rw [LinearEquiv.symm_apply_apply, ageActionCLM_apply]

/-- Weighted total fertility integral `∫_0^∞ b(a) ψ(a) da` for `ψ ∈ L¹((0, ∞), ℝ)`. -/
noncomputable def birthIntegral (b : ℝ → ℝ) (ψ : Lp ℝ 1 halfLineMeasure) : ℝ :=
  ∫ a, b a * ψ a ∂halfLineMeasure

theorem birthIntegral_def (b : ℝ → ℝ) (ψ : Lp ℝ 1 halfLineMeasure) :
    birthIntegral b ψ = ∫ a, b a * ψ a ∂halfLineMeasure := by rfl

/-- Continuous linear functional `ψ ↦ ∫_0^∞ b(a) ψ(a) da` on `L¹((0, ∞), ℝ)` for `b ∈ L^∞`. -/
noncomputable def birthIntegralCLM (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure) :
    Lp ℝ 1 halfLineMeasure →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := birthIntegral b
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [birthIntegral]
        have h1 : Integrable (fun a ↦ b a * ψ₁ a) halfLineMeasure :=
          MemLp.integrable_mul hb (Lp.memLp ψ₁)
        have h2 : Integrable (fun a ↦ b a * ψ₂ a) halfLineMeasure :=
          MemLp.integrable_mul hb (Lp.memLp ψ₂)
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with a ha
        change b a * (ψ₁ + ψ₂ : Lp ℝ 1 halfLineMeasure) a = b a * ψ₁ a + b a * ψ₂ a
        rw [ha, Pi.add_apply, mul_add]
      map_smul' := fun c ψ ↦ by
        simp only [birthIntegral, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c ψ] with a ha
        change b a * (c • ψ : Lp ℝ 1 halfLineMeasure) a = c * (b a * ψ a)
        rw [ha, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    (eLpNorm b ⊤ halfLineMeasure).toReal
    (fun ψ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, birthIntegral, Real.norm_eq_abs]
      have hψ_int : Integrable (fun a ↦ (ψ : ℝ → ℝ) a) halfLineMeasure :=
        memLp_one_iff_integrable.mp (Lp.memLp ψ)
      have hbound : ∀ᵐ a ∂halfLineMeasure, |b a| ≤ (eLpNorm b ⊤ halfLineMeasure).toReal := by
        filter_upwards [ae_le_eLpNormEssSup (f := b) (μ := halfLineMeasure)] with a ha
        have htop : eLpNorm b ⊤ halfLineMeasure = eLpNormEssSup b halfLineMeasure :=
          eLpNorm_exponent_top hb.aestronglyMeasurable
        rw [← htop] at ha
        simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.toReal_mono hb.eLpNorm_ne_top ha
      calc |∫ a, b a * ψ a ∂halfLineMeasure|
          ≤ ∫ a, |b a * ψ a| ∂halfLineMeasure := abs_integral_le_integral_abs
        _ ≤ ∫ a, (eLpNorm b ⊤ halfLineMeasure).toReal * |ψ a| ∂halfLineMeasure := by
            refine integral_mono_ae (MemLp.integrable_mul hb (Lp.memLp ψ)).abs
              (hψ_int.abs.const_mul _) ?_
            filter_upwards [hbound] with a ha
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
        _ = (eLpNorm b ⊤ halfLineMeasure).toReal * ∫ a, |ψ a| ∂halfLineMeasure :=
            integral_const_mul _ _
        _ = (eLpNorm b ⊤ halfLineMeasure).toReal * ‖ψ‖ := by
            congr 1
            have hnorm := integral_norm_eq_lintegral_eNorm hψ_int.aestronglyMeasurable
            rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm]
            · simpa only [Real.norm_eq_abs] using hnorm
            · exact hψ_int.aestronglyMeasurable)

@[simp]
theorem birthIntegralCLM_apply (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure)
    (ψ : Lp ℝ 1 halfLineMeasure) :
    birthIntegralCLM b hb ψ = birthIntegral b ψ := by rfl

/-- The nonlinear boundary map `H : ℝ × X₀ → X` given by
`H(ν, (0, ψ)) = (f(ν, ∫_0^∞ b(a) ψ(a) da), 0)` (`main.tex:233-243`). -/
noncomputable def birthMap (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × StateSpaceZero) : StateSpace :=
  WithLp.toLp 1 (f (p.1, birthIntegral b (p.2 : StateSpace).snd), 0)

theorem birthMap_def (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × StateSpaceZero) :
    birthMap b f p = WithLp.toLp 1 (f (p.1, birthIntegral b (p.2 : StateSpace).snd), 0) := by rfl

@[simp]
theorem birthMap_fst (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (ν : ℝ) (v : StateSpaceZero) :
    (birthMap b f (ν, v)).fst = f (ν, birthIntegral b (v : StateSpace).snd) := by rfl

@[simp]
theorem birthMap_snd (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (ν : ℝ) (v : StateSpaceZero) :
    (birthMap b f (ν, v)).snd = 0 := by rfl

/-- Classical `C¹` `P`-periodic solution `u : ℝ → ℝ → ℝ` of the Gurtin-MacCamy PDE `(1.1)`
(`main.tex:155-161, 533-535`). -/
structure IsClassicalPeriodicSolution (m : ℝ) (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (ν P : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- Period is strictly positive. -/
  period_pos : 0 < P
  /-- `u` is jointly continuously differentiable on `ℝ × ℝ`. -/
  contDiff : ContDiff ℝ 1 (Function.uncurry u)
  /-- `t ↦ u t a` is `P`-periodic for every `a`. -/
  periodic : ∀ t a, u (t + P) a = u t a
  /-- Age profile `a ↦ u t a` is integrable on `(0, ∞)` for every `t`. -/
  integrable_age : ∀ t, IntegrableOn (u t) (Ioi 0) volume
  /-- Transport-mortality PDE `(∂_t + ∂_a) u(t, a) = -m u(t, a)` on `a > 0`. -/
  transport_eq : ∀ t, ∀ a > 0,
    deriv (fun s ↦ u s a) t + deriv (u t) a = -m * u t a
  /-- Nonlinear birth boundary condition `u(t, 0) = f(ν, ∫_0^∞ b(a) u(t, a) da)`. -/
  boundary_eq : ∀ t, u t 0 = f (ν, ∫ a in Ioi (0 : ℝ), b a * u t a)

/-- Classical global solution `v : ℝ → X₀` on `ℝ` of the abstract Cauchy problem
`v'(t) = A v(t) + H(ν, v(t))` (`main.tex:247-249`). -/
structure IsAbstractCauchySolution (m : ℝ) (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (ν : ℝ) (v : ℝ → StateSpaceZero) : Prop where
  /-- `v` is `C¹` into `X₀`. -/
  contDiff : ContDiff ℝ 1 v
  /-- Each state `v t` belongs to `D(A)`. -/
  mem_domain : ∀ t, (v t : StateSpace) ∈ (ageOperator m).domain
  /-- Differential equation `d/dt (v t : X) = A (v t) + H(ν, v t)`. -/
  deriv_eq : ∀ t,
    deriv (fun s ↦ (v s : StateSpace)) t =
      ageOperator m ⟨(v t : StateSpace), mem_domain t⟩ + birthMap b f (ν, v t)

/-! ### 3. Bounded variation on `[0, ∞)`, Stieltjes measure, and Assumptions 3.2, 3.4, 3.7 -/

/-- Pointwise total variation `T_F(a) ∈ [0, ∞]` of `F : ℝ → ℝ` on `[0, a]` defined over strictly
increasing finite partitions `0 = a₀ < ⋯ < aₙ = a` (`main.tex:256-259`). -/
noncomputable def pointwiseVariation (F : ℝ → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (pts : {p : Fin (n + 1) → ℝ // p 0 = 0 ∧ p (Fin.last n) = a ∧ StrictMono p}),
    ∑ j : Fin n, ENNReal.ofReal |F (pts.1 j.succ) - F (pts.1 j.castSucc)|

theorem pointwiseVariation_def (F : ℝ → ℝ) (a : ℝ) :
    pointwiseVariation F a =
      ⨆ (n : ℕ) (pts : {p : Fin (n + 1) → ℝ // p 0 = 0 ∧ p (Fin.last n) = a ∧ StrictMono p}),
        ∑ j : Fin n, ENNReal.ofReal |F (pts.1 j.succ) - F (pts.1 j.castSucc)| := by rfl

/-- Bounded variation on `[0, ∞)` defined by `sup_{a > 0} T_F(a) < ∞` (`main.tex:260-265`). -/
def IsBoundedVariationHalfLine (F : ℝ → ℝ) : Prop :=
  (⨆ a ∈ Ioi (0 : ℝ), pointwiseVariation F a) < ⊤

theorem isBoundedVariationHalfLine_def (F : ℝ → ℝ) :
    IsBoundedVariationHalfLine F = ((⨆ a ∈ Ioi (0 : ℝ), pointwiseVariation F a) < ⊤) := by rfl

@[simp]
theorem isBoundedVariationHalfLine_iff {F : ℝ → ℝ} :
    IsBoundedVariationHalfLine F ↔ (⨆ a ∈ Ioi (0 : ℝ), pointwiseVariation F a) < ⊤ := by rfl

/-- Extension of `F : ℝ → ℝ` from `[0, ∞)` to `ℝ` keeping `F(0)` constant on `(-∞, 0)`. -/
noncomputable def halfLineConstExtend (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then F x else F 0

theorem halfLineConstExtend_def (F : ℝ → ℝ) (x : ℝ) :
    halfLineConstExtend F x = if 0 ≤ x then F x else F 0 := by rfl

@[simp]
theorem halfLineConstExtend_of_nonneg (F : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineConstExtend F x = F x := by simp [halfLineConstExtend, hx]

@[simp]
theorem halfLineConstExtend_of_neg (F : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    halfLineConstExtend F x = F 0 := by simp [halfLineConstExtend, not_le.mpr hx]

/-- Borel signed Stieltjes measure `μ_F` on `ℝ` supported on `(0, ∞)` associated to a
right-continuous function `F` of bounded variation on `[0, ∞)` (`main.tex:267-271`). -/
noncomputable def halfLineStieltjesMeasure (F : ℝ → ℝ) : MeasureTheory.SignedMeasure ℝ := by
  classical
  exact if h : BoundedVariationOn (halfLineConstExtend F) univ then h.vectorMeasure else 0

theorem halfLineStieltjesMeasure_of_bv {F : ℝ → ℝ}
    (h : BoundedVariationOn (halfLineConstExtend F) univ) :
    halfLineStieltjesMeasure F = h.vectorMeasure := by
  classical
  dsimp only [halfLineStieltjesMeasure]
  split_ifs
  rfl

theorem isFiniteMeasure_variation_halfLineStieltjesMeasure (F : ℝ → ℝ) :
    IsFiniteMeasure (halfLineStieltjesMeasure F).variation := by
  classical
  dsimp only [halfLineStieltjesMeasure]
  split_ifs with h
  · infer_instance
  · rw [VectorMeasure.variation_zero]
    infer_instance

/-- Survival-weighted fertility kernel `χ(a) := b(a) e^{-m a}` (`main.tex:280`). -/
noncomputable def fertilityKernel (m : ℝ) (b : ℝ → ℝ) (a : ℝ) : ℝ :=
  b a * Real.exp (-m * a)

theorem fertilityKernel_def (m : ℝ) (b : ℝ → ℝ) (a : ℝ) :
    fertilityKernel m b a = b a * Real.exp (-m * a) := by rfl

@[simp]
theorem fertilityKernel_apply (m : ℝ) (b : ℝ → ℝ) (a : ℝ) :
    fertilityKernel m b a = b a * Real.exp (-m * a) := by rfl

/-- Age-weighted fertility kernel `τ(a) := a χ(a) = a b(a) e^{-m a}` (`main.tex:286`). -/
noncomputable def ageWeightedKernel (m : ℝ) (b : ℝ → ℝ) (a : ℝ) : ℝ :=
  a * fertilityKernel m b a

theorem ageWeightedKernel_def (m : ℝ) (b : ℝ → ℝ) (a : ℝ) :
    ageWeightedKernel m b a = a * fertilityKernel m b a := by rfl

@[simp]
theorem ageWeightedKernel_apply (m : ℝ) (b : ℝ → ℝ) (a : ℝ) :
    ageWeightedKernel m b a = a * (b a * Real.exp (-m * a)) := by rfl

/-- Regularity and normalization assumptions on the fertility rate (Assumption 3.2,
`main.tex:279-288`). -/
structure IsFertilityRegular (m : ℝ) (b : ℝ → ℝ) : Prop where
  /-- `(i)` `χ ∈ L¹(0, ∞)`. -/
  integrable_kernel : IntegrableOn (fertilityKernel m b) (Ioi 0) volume
  /-- `(i)` Normalization `∫_0^∞ χ(a) da = 1`. -/
  integral_kernel_eq_one : ∫ a in Ioi (0 : ℝ), fertilityKernel m b a = 1
  /-- `(ii)` `τ(a) = a χ(a)` is right-continuous on `[0, ∞)`. -/
  rightContinuous_ageWeighted :
    ∀ a ≥ 0, ContinuousWithinAt (ageWeightedKernel m b) (Ici a) a
  /-- `(ii)` `τ(a) = a χ(a)` is of bounded variation on `[0, ∞)`. -/
  bv_ageWeighted : IsBoundedVariationHalfLine (ageWeightedKernel m b)

/-- Smooth branch of equilibria `w̄_ν = f(ν, w̄_ν)` on an open interval `I` (Assumption 3.4,
`main.tex:320-332`). -/
structure IsEquilibriumBranch (f : ℝ × ℝ → ℝ) (I : Set ℝ) (wBar : ℝ → ℝ) : Prop where
  /-- `I` is open in `ℝ`. -/
  isOpen_interval : IsOpen I
  /-- `I` is order-connected (an interval in `ℝ`). -/
  ordConnected_interval : Set.OrdConnected I
  /-- Equilibrium fixed-point equation `w̄_ν = f(ν, w̄_ν)` for all `ν ∈ I`. -/
  fixedPoint_eq : ∀ ν ∈ I, wBar ν = f (ν, wBar ν)
  /-- Continuous differentiability of `ν ↦ w̄_ν` on `I`. -/
  contDiffOn_wBar : ContDiffOn ℝ 1 wBar I

/-- Equilibrium age-density profile `ū_ν(a) = w̄_ν e^{-m a}` (`main.tex:330`). -/
noncomputable def equilibriumDensity (m : ℝ) (wBar : ℝ → ℝ) (ν a : ℝ) : ℝ :=
  wBar ν * Real.exp (-m * a)

@[simp]
theorem equilibriumDensity_apply (m : ℝ) (wBar : ℝ → ℝ) (ν a : ℝ) :
    equilibriumDensity m wBar ν a = wBar ν * Real.exp (-m * a) := by rfl

/-- Partial derivative `∂_w f(ν, w)` of `f : ℝ × ℝ → ℝ` with respect to its second argument. -/
noncomputable def partialW (f : ℝ × ℝ → ℝ) (ν w : ℝ) : ℝ :=
  deriv (fun y ↦ f (ν, y)) w

theorem partialW_def (f : ℝ × ℝ → ℝ) (ν w : ℝ) :
    partialW f ν w = deriv (fun y ↦ f (ν, y)) w := by rfl

/-- Bounded linear operator `∂_v H(ν, v̄_ν) ∈ 𝓛(X₀, X)` extended to `X` (`main.tex:338-350`),
acting by `(α, φ) ↦ (∂_w f(ν, w̄_ν) ∫_0^∞ b(l) φ(l) dl, 0)`. -/
noncomputable def linearizedBirthCLM (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) : StateSpace →L[ℝ] StateSpace :=
  ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure)).symm :
      ℝ × Lp ℝ 1 halfLineMeasure →L[ℝ] StateSpace).comp
    (((partialW f ν (wBar ν)) •
      (birthIntegralCLM b hb).comp (WithLp.sndL 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure))).prod 0)

@[simp]
theorem linearizedBirthCLM_apply (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) (x : StateSpace) :
    linearizedBirthCLM b hb f wBar ν x =
      WithLp.toLp 1 (partialW f ν (wBar ν) * birthIntegral b x.snd, 0) := by rfl

/-- Linearized operator `B_ν : D(B_ν) = D(A) ⊂ X → X` given by
`B_ν x = A x + ∂_v H(ν, v̄_ν) x` (`main.tex:334-336`). -/
@[expose] noncomputable def linearizedOperator (m : ℝ) (b : ℝ → ℝ)
    (hb : MemLp b ⊤ halfLineMeasure) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) :
    StateSpace →ₗ.[ℝ] StateSpace :=
  (linearizedBirthCLM b hb f wBar ν).toLinearMap +ᵥ ageOperator m

@[simp]
theorem linearizedOperator_domain (m : ℝ) (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) :
    (linearizedOperator m b hb f wBar ν).domain = ageOperatorDomain := rfl

@[simp]
theorem linearizedOperator_apply (m : ℝ) (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) (x : ageOperatorDomain) :
    linearizedOperator m b hb f wBar ν x =
      ageOperator m x + linearizedBirthCLM b hb f wBar ν (x : StateSpace) := by
  change (linearizedBirthCLM b hb f wBar ν) (x : StateSpace) + ageOperator m x = _
  exact add_comm _ _

/-- Spectral half-plane `Ω := {λ ∈ ℂ : Re λ > -m}` (`main.tex:361`). -/
def spectralHalfPlane (m : ℝ) : Set ℂ := {z : ℂ | -m < z.re}

theorem spectralHalfPlane_def (m : ℝ) : spectralHalfPlane m = {z : ℂ | -m < z.re} := by rfl

@[simp]
theorem mem_spectralHalfPlane_iff {m : ℝ} {z : ℂ} : z ∈ spectralHalfPlane m ↔ -m < z.re := by rfl

/-- Characteristic function `Δ(ν, λ) := 1 - ∂_w f(ν, w̄_ν) ∫_0^∞ b(l) e^{-(m + λ) l} dl`
(`main.tex:368`). -/
noncomputable def charFun (m : ℝ) (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ)
    (ν : ℝ) (z : ℂ) : ℂ :=
  1 - (partialW f ν (wBar ν) : ℂ) *
    ∫ l in Ioi (0 : ℝ), (b l : ℂ) * Complex.exp (-(((m : ℂ) + z) * (l : ℂ)))

theorem charFun_def (m : ℝ) (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) (z : ℂ) :
    charFun m b f wBar ν z =
      1 - (partialW f ν (wBar ν) : ℂ) *
        ∫ l in Ioi (0 : ℝ), (b l : ℂ) * Complex.exp (-(((m : ℂ) + z) * (l : ℂ))) := by rfl

/-- Hopf bifurcation spectral assumptions at `(ν₀, ω₀)` (Assumption 3.7, `main.tex:482-509`). -/
structure IsHopfBifurcationPoint (m : ℝ) (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (I : Set ℝ) (wBar : ℝ → ℝ) (ν₀ ω₀ : ℝ) : Prop where
  /-- Critical parameter lies in `I`. -/
  mem_interval : ν₀ ∈ I
  /-- Critical frequency is strictly positive. -/
  omega_pos : 0 < ω₀
  /-- `(i)` Purely imaginary root `Δ(ν₀, i ω₀) = 0`. -/
  charFun_eq_zero : charFun m b f wBar ν₀ ((ω₀ : ℂ) * Complex.I) = 0
  /-- `(ii)` Crandall-Rabinowitz non-resonance `Δ(ν₀, k i ω₀) ≠ 0` for `k ∈ ℕ`, `k ≠ 1`. -/
  nonresonance : ∀ k : ℕ, k ≠ 1 →
    charFun m b f wBar ν₀ ((k : ℂ) * (ω₀ : ℂ) * Complex.I) ≠ 0
  /-- `(iii)` Simplicity `∂_λ Δ(ν₀, i ω₀) ≠ 0`. -/
  simple_root : deriv (charFun m b f wBar ν₀) ((ω₀ : ℂ) * Complex.I) ≠ 0
  /-- `(iv)` Transversality `Re(∂_ν Δ(ν₀, i ω₀) · conj(∂_λ Δ(ν₀, i ω₀))) ≠ 0`. -/
  transversality :
    ((deriv (fun ν : ℝ ↦ charFun m b f wBar ν ((ω₀ : ℂ) * Complex.I)) ν₀) *
      star (deriv (charFun m b f wBar ν₀) ((ω₀ : ℂ) * Complex.I))).re ≠ 0

end Papers.arxiv_2105_07478
