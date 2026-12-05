module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.LinearHeatEstimates
public import Papers.arxiv_2110_11119.LinearHeatFlow
public import Papers.arxiv_2110_11119.SturmLiouvilleForm

import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2110_11119.SturmLiouvilleBasis
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonlinear Heat Flow and Grönwall Link to the Linear Neumann Heat Flow

This module defines strong-in-time `H¹(0, 1)` solutions of the nonlocal nonlinear Neumann heat
equation `∂_t ṽ = ∂_{xx}^2 ṽ - V ṽ + (∫₀¹ V(ξ) ṽ(t, ξ) dξ) ṽ` on `[0, 1]` for a regular
strictly positive potential `V`, constructs the integrating denominator `nonlinearHeatDenom`, and
establishes the Grönwall rescaling link `nonlinearHeatDenom V hV v₀ t • ṽ(t) = Φ^t_ℋ(v₀)`
(`main.tex` §3.2 `\label{ssNC}`, §4.2 `\label{ssNf}`), proved under standard Lean axioms:

1. **Strong-in-time `H¹` solutions and denominator `D(t)`**: weak parabolic formulation
   `IsNonlinearHeatSolutionOn`, integrating factor `nonlinearHeatDenom V hV v₀ t`, strict
   anti-monotonicity on `[0, ∞)` for `v₀ ∈ posH1Set`, and
   `nonlinearHeatDenom V hV v₀ t = 1 - spatialMean v₀ + linearHeatMean V hV v₀ t` (`t ≥ 0`).
2. **Grönwall link between `Φ^t_𝒩` and `Φ^t_ℋ`**: proof that every strong-in-time `H¹` nonlinear
   heat solution satisfies `nonlinearHeatDenom V hV v₀ t • vtilde t = linearHeatFlow V hV t v₀`
   (in particular `g(t) • vtilde t = v(t)` on `unitMeanPosH1Set`), uniqueness on `[0, T]`, and
   definition of `nonlinearHeatFlow`.

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 3.2 `\label{ssNC}`, Eq. `\label{gvtilde}`, Eq. `\label{lNC}`: Grönwall link
  `g ṽ = v` and rescaled representation `Φ^t_𝒩 = g(t)⁻¹ Φ^t_ℋ`.
* Section 4.2 `\label{ssNf}`, Eq. `\label{eqN}`: nonlocal nonlinear Neumann heat equation.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Strong-in-Time `H¹` Nonlinear Heat Solutions and Denominator `D(t)` -/

section NonlinearHeatDenominator

/-- Strong-in-time `H¹(0, 1)` solution predicate on `[0, T]` for the nonlocal nonlinear Neumann
heat equation `∂_t ṽ = ∂_{xx}^2 ṽ - V ṽ + (∫₀¹ V(ξ) ṽ(t, ξ) dξ) ṽ`. -/
def IsNonlinearHeatSolutionOn (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (T : ℝ)
    (v₀ : H1UnitInterval) (vtilde : ℝ → H1UnitInterval)
    (vtilde' : ℝ → L2UnitInterval) : Prop :=
  ContinuousOn vtilde (Icc 0 T) ∧ vtilde 0 = v₀ ∧
    MemLp vtilde' 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ t ∈ Icc 0 T,
      TauCeti.W1p.value (vtilde t) = TauCeti.W1p.value v₀ + ∫ s in (0 : ℝ)..t, vtilde' s) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w : H1UnitInterval,
      ⟪vtilde' t, TauCeti.W1p.value w⟫_ℝ + schrodingerForm V hV (vtilde t) w =
        ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (vtilde t)⟫_ℝ *
          ⟪TauCeti.W1p.value (vtilde t), TauCeti.W1p.value w⟫_ℝ

/-- Unfolding characterization of `IsNonlinearHeatSolutionOn`. -/
theorem isNonlinearHeatSolutionOn_iff {V : ℝ → ℝ} {hV : IsRegularPosPotential V} {T : ℝ}
    {v₀ : H1UnitInterval} {vtilde : ℝ → H1UnitInterval}
    {vtilde' : ℝ → L2UnitInterval} :
    IsNonlinearHeatSolutionOn V hV T v₀ vtilde vtilde' ↔
      ContinuousOn vtilde (Icc 0 T) ∧ vtilde 0 = v₀ ∧
      MemLp vtilde' 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T,
        TauCeti.W1p.value (vtilde t) = TauCeti.W1p.value v₀ + ∫ s in (0 : ℝ)..t, vtilde' s) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w : H1UnitInterval,
        ⟪vtilde' t, TauCeti.W1p.value w⟫_ℝ + schrodingerForm V hV (vtilde t) w =
          ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (vtilde t)⟫_ℝ *
            ⟪TauCeti.W1p.value (vtilde t), TauCeti.W1p.value w⟫_ℝ := Iff.rfl

private lemma isFiniteMeasure_Ioo_nh (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_of_memLp_Ioo_nh {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} (ht : t ∈ Icc 0 T) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) : IntervalIntegrable f volume 0 t :=
  have := isFiniteMeasure_Ioo_nh 0 T
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
    ((hf.integrable one_le_two).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))

private lemma memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_nh 0 T
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) M
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hM s (Ioo_subset_Icc_self hs))

/-- Pointwise evaluation of `linearHeatFlow V hV t v₀` at `Set.projIcc 0 1 zero_le_one x` agrees
with `linearHeatEval V hV v₀ t x` for all `t ≥ 0` and `x ∈ ℝ`. -/
theorem evalH1_linearHeatFlow_projIcc_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    evalH1 (linearHeatFlow V hV t v₀) (Set.projIcc 0 1 zero_le_one x) =
      linearHeatEval V hV v₀ t x := by
  let δ : H1UnitInterval →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (Set.projIcc 0 1 zero_le_one x)).comp evalH1
  refine (((hasSum_linearHeatFlow hV ht v₀).map δ.toAddMonoidHom δ.continuous).congr_fun
    fun n ↦ ?_).unique (hasSum_linearHeatEval hV v₀ ht x)
  simp [δ, eigenfunc_apply]

/-- Inner product with `potentialL2` equals the interval integral against `evalH1 w`. -/
theorem inner_potentialL2_value_eq_integral (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (w : H1UnitInterval) :
    ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value w⟫_ℝ =
      ∫ x in (0 : ℝ)..1, V x * evalH1 w (Set.projIcc 0 1 zero_le_one x) := by
  rw [potentialL2_def, inner_l2OfContinuousOn, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_; filter_upwards [value_ae_eq_evalH1 w] with x hx; rw [hx]

/-- Inner product `⟨V, Φ^t_ℋ v₀⟩_{L²}` written as `∫₀¹ V(x) linearHeatEval V hV v₀ t x dx`. -/
theorem inner_potentialL2_linearHeatFlow_eq_integral {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) :
    ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (linearHeatFlow V hV t v₀)⟫_ℝ =
      ∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ t x := by
  rw [inner_potentialL2_value_eq_integral V hV]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [evalH1_linearHeatFlow_projIcc_eq hV v₀ ht x]

private lemma continuous_inner_potentialL2_linearHeatFlow_max {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval) :
    Continuous (fun s ↦ ⟪potentialL2 V hV.continuousOn,
      TauCeti.W1p.value (linearHeatFlow V hV (max 0 s) v₀)⟫_ℝ) := by
  let L : H1UnitInterval →L[ℝ] ℝ :=
    (innerSL ℝ (potentialL2 V hV.continuousOn)).comp TauCeti.W1p.valueL
  exact (L.continuous.comp ((continuousOn_linearHeatFlow hV v₀).comp_continuous
    (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _)).congr fun s ↦ by
      simp only [L, Function.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        id_eq]
      exact congrArg _ (TauCeti.W1p.valueL_apply _)

/-- Integrating denominator `D(t) = 1 - ∫₀^t ⟨V, Φ^{max(0, s)}_ℋ v₀⟩_{L²} ds` governing the
rescaling between the linear and nonlinear heat flows (`main.tex` §3.2, §4.2). -/
def nonlinearHeatDenom (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t : ℝ) : ℝ :=
  1 - ∫ s in (0 : ℝ)..t,
    ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (linearHeatFlow V hV (max 0 s) v₀)⟫_ℝ

/-- Unfolding identity for `nonlinearHeatDenom`. -/
theorem nonlinearHeatDenom_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t : ℝ) :
    nonlinearHeatDenom V hV v₀ t =
      1 - ∫ s in (0 : ℝ)..t,
        ⟪potentialL2 V hV.continuousOn,
          TauCeti.W1p.value (linearHeatFlow V hV (max 0 s) v₀)⟫_ℝ := by
  rw [nonlinearHeatDenom]

/-- Initial value `nonlinearHeatDenom V hV v₀ 0 = 1`. -/
@[simp, grind =]
theorem nonlinearHeatDenom_zero (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval) :
    nonlinearHeatDenom V hV v₀ 0 = 1 := by
  rw [nonlinearHeatDenom_def, intervalIntegral.integral_same, sub_zero]

/-- Derivative `D'(t) = -⟨V, Φ^t_ℋ v₀⟩_{L²}` for all `t ≥ 0`. -/
theorem hasDerivAt_nonlinearHeatDenom {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (nonlinearHeatDenom V hV v₀)
      (-⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (linearHeatFlow V hV t v₀)⟫_ℝ) t := by
  have hc := continuous_inner_potentialL2_linearHeatFlow_max hV v₀
  have hd := (hasDerivAt_const t (1 : ℝ)).sub
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt)
  convert hd using 1
  · ext s; rw [nonlinearHeatDenom_def, Pi.sub_apply]
  · rw [zero_sub, max_eq_right ht]

/-- Global continuity of `t ↦ nonlinearHeatDenom V hV v₀ t` on `ℝ`. -/
theorem continuous_nonlinearHeatDenom {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) : Continuous (nonlinearHeatDenom V hV v₀) :=
  continuous_const.sub (intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_inner_potentialL2_linearHeatFlow_max hV v₀).intervalIntegrable a b) 0)

/-- Strict anti-monotonicity of `nonlinearHeatDenom V hV v₀` on `[0, ∞)` for `v₀ ∈ posH1Set`. -/
theorem strictAntiOn_nonlinearHeatDenom {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) :
    StrictAntiOn (nonlinearHeatDenom V hV v₀) (Ici (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuous_nonlinearHeatDenom hV v₀).continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_nonlinearHeatDenom hV v₀ ht.le).deriv,
    inner_potentialL2_linearHeatFlow_eq_integral hV v₀ ht.le, neg_lt_zero]
  exact intervalIntegral.integral_pos zero_lt_one
    (hV.continuousOn.mul (contDiffOn_space_linearHeatEval hV v₀ ht).continuousOn)
    (fun x hx ↦ mul_nonneg (hV.nonneg (Ioc_subset_Icc_self hx))
      (linearHeatEval_pos_of_mem_posH1Set hV hv₀ ht.le (Ioc_subset_Icc_self hx)).le)
    ⟨0, left_mem_Icc.2 zero_le_one, mul_pos (hV.pos (left_mem_Icc.2 zero_le_one))
      (linearHeatEval_pos_of_mem_posH1Set hV hv₀ ht.le (left_mem_Icc.2 zero_le_one))⟩

/-- Anti-monotonicity of `nonlinearHeatDenom V hV v₀` on `[0, ∞)` for `v₀ ∈ posH1Set`. -/
theorem antitoneOn_nonlinearHeatDenom {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) :
    AntitoneOn (nonlinearHeatDenom V hV v₀) (Ici (0 : ℝ)) :=
  (strictAntiOn_nonlinearHeatDenom hV hv₀).antitoneOn

/-- Exact identity `D(t) = 1 - g̃₀ + g(t)` relating `nonlinearHeatDenom` and `linearHeatMean`
for all `v₀ : H1UnitInterval` and `t ≥ 0`. -/
theorem nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatDenom V hV v₀ t = 1 - spatialMean v₀ + linearHeatMean V hV v₀ t := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp [nonlinearHeatDenom_zero, linearHeatMean_zero]
  · let φ : ℝ → ℝ := fun s ↦ nonlinearHeatDenom V hV v₀ s - linearHeatMean V hV v₀ s
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      (continuous_nonlinearHeatDenom hV v₀).continuousOn.sub
        ((continuousOn_linearHeatMean hV v₀).mono Icc_subset_Ici_self)
    have hφ_hd : ∀ s ∈ interior (Icc 0 t), HasDerivAt φ 0 s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd1 := hasDerivAt_nonlinearHeatDenom hV v₀ hs.1.le
      rw [inner_potentialL2_linearHeatFlow_eq_integral hV v₀ hs.1.le] at hd1
      convert hd1.sub (hasDerivAt_linearHeatMean hV v₀ hs.1) using 1; ring
    have heq : φ t = φ 0 := le_antisymm
      (antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hφ_cont
        (fun s hs ↦ (hφ_hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hφ_hd s hs).deriv]) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht)
      (monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hφ_cont
        (fun s hs ↦ (hφ_hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hφ_hd s hs).deriv]) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht)
    dsimp only [φ] at heq; rw [nonlinearHeatDenom_zero, linearHeatMean_zero] at heq; linarith

/-- On `unitMeanPosH1Set` (`g̃₀ = 1`), `nonlinearHeatDenom V hV v₀ t = linearHeatMean V hV v₀ t`
for all `t ≥ 0`. -/
theorem nonlinearHeatDenom_eq_linearHeatMean {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatDenom V hV v₀ t = linearHeatMean V hV v₀ t := by
  rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht, hv₀.2]; ring

/-- Product identity `D(t) * g(t)⁻¹ = 1` on `unitMeanPosH1Set` (`t ≥ 0`). -/
theorem nonlinearHeatDenom_mul_inv_linearHeatMean_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatDenom V hV v₀ t * (linearHeatMean V hV v₀ t)⁻¹ = 1 := by
  rw [nonlinearHeatDenom_eq_linearHeatMean hV hv₀ ht]
  exact mul_inv_cancel₀ (linearHeatMean_pos_of_mem_posH1Set hV ht hv₀.1).ne'

end NonlinearHeatDenominator

/-! ### 2. Linking `Φ^t_𝒩` and `Φ^t_ℋ` via Grönwall Uniqueness (`\label{ssNC}`) -/

section LinkingHeatFlows

private lemma continuousOn_value_h1 {T : ℝ} {u : ℝ → H1UnitInterval}
    (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun s ↦ TauCeti.W1p.value (u s)) (Icc 0 T) :=
  ((TauCeti.W1p.valueL (mu := volume) (Omega := unitOpenInterval)
    (p := 2)).continuous.comp_continuousOn hu).congr fun _ _ ↦ (TauCeti.W1p.valueL_apply _).symm

private lemma memLp_smul_add_smul {T : ℝ} {a a' : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha'_cont : ContinuousOn a' (Icc 0 T))
    {u : ℝ → L2UnitInterval} (hu_cont : ContinuousOn u (Icc 0 T))
    {u' : ℝ → L2UnitInterval} (hu'_mem : MemLp u' 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun s ↦ a' s • u s + a s • u' s) 2 (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_nh 0 T
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
  exact (memLp_of_continuousOn_Icc (ha'_cont.smul hu_cont)).add ((hu'_mem.norm.const_mul M).mono'
    ((ha_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).smul hu'_mem.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg _)))

private lemma scalar_bochner_primitive_eq {T : ℝ} (hT : 0 ≤ T)
    {a a' : ℝ → ℝ} (ha_cont : ContinuousOn a (Icc 0 T))
    (ha'_mem : MemLp a' 2 (volume.restrict (Ioo 0 T)))
    (ha_ftc : ∀ t ∈ Icc 0 T, a t = a 0 + ∫ s in (0 : ℝ)..t, a' s)
    {b b' : ℝ → ℝ} (hb_cont : ContinuousOn b (Icc 0 T))
    (hb'_mem : MemLp b' 2 (volume.restrict (Ioo 0 T)))
    (hb_ftc : ∀ t ∈ Icc 0 T, b t = b 0 + ∫ s in (0 : ℝ)..t, b' s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    a t * b t = a 0 * b 0 + ∫ s in (0 : ℝ)..t, (a' s * b s + a s * b' s) := by
  have hsq : ∀ {x x' : ℝ → ℝ}, MemLp x' 2 (volume.restrict (Ioo 0 T)) →
      (∀ s ∈ Icc 0 T, x s = x 0 + ∫ r in (0 : ℝ)..s, x' r) →
      (1 / 2 : ℝ) * x t ^ 2 = (1 / 2 : ℝ) * x 0 ^ 2 + ∫ s in (0 : ℝ)..t, x' s * x s := by
    intro x x' hx'_mem hx_ftc
    have h1 := TauCeti.PDE.half_norm_sq_bochner_primitive_eq (H := ℝ) hT (x 0) hx'_mem ht
    rw [← hx_ftc t ht, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at h1
    rw [h1]; congr 1; refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    rw [← hx_ftc s ⟨hs.1.le, hs.2.trans ht.2⟩, real_inner_eq_re_inner, RCLike.inner_apply,
      conj_trivial, RCLike.re_to_real, mul_comm]
  have hplus := hsq (x := a + b) (x' := a' + b') (ha'_mem.add hb'_mem) fun s hs ↦ by
    simp only [Pi.add_apply]; rw [ha_ftc s hs, hb_ftc s hs,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioo_nh hs ha'_mem)
        (intervalIntegrable_of_memLp_Ioo_nh hs hb'_mem)]; ring
  have hminus := hsq (x := a - b) (x' := a' - b') (ha'_mem.sub hb'_mem) fun s hs ↦ by
    simp only [Pi.sub_apply]; rw [ha_ftc s hs, hb_ftc s hs,
      intervalIntegral.integral_sub (intervalIntegrable_of_memLp_Ioo_nh hs ha'_mem)
        (intervalIntegrable_of_memLp_Ioo_nh hs hb'_mem)]; ring
  have hint_prod : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc 0 T) →
      MemLp g 2 (volume.restrict (Ioo 0 T)) → IntervalIntegrable (fun s ↦ g s * f s) volume 0 t :=
    fun hf hg ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hg.integrable_mul (memLp_of_continuousOn_Icc hf)).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hsub := intervalIntegral.integral_sub
    (hint_prod (ha_cont.add hb_cont) (ha'_mem.add hb'_mem))
    (hint_prod (ha_cont.sub hb_cont) (ha'_mem.sub hb'_mem))
  have hint_id : (∫ s in (0 : ℝ)..t, ((a' s + b' s) * (a s + b s) - (a' s - b' s) * (a s - b s))) =
      2 * ∫ s in (0 : ℝ)..t, (a' s * b s + a s * b' s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  simp only [Pi.add_apply, Pi.sub_apply] at hplus hminus hsub; linarith

private lemma smul_bochner_primitive_eq {T : ℝ} (hT : 0 ≤ T)
    {a a' : ℝ → ℝ} (ha_cont : ContinuousOn a (Icc 0 T)) (ha'_cont : ContinuousOn a' (Icc 0 T))
    (ha_ftc : ∀ t ∈ Icc 0 T, a t = a 0 + ∫ s in (0 : ℝ)..t, a' s)
    {u : ℝ → L2UnitInterval} (hu_cont : ContinuousOn u (Icc 0 T))
    {u' : ℝ → L2UnitInterval} (hu'_mem : MemLp u' 2 (volume.restrict (Ioo 0 T)))
    (hu_ftc : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, u' s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    a t • u t = a 0 • u 0 + ∫ s in (0 : ℝ)..t, (a' s • u s + a s • u' s) := by
  have := isFiniteMeasure_Ioo_nh 0 T
  refine ext_inner_left ℝ fun y ↦ ?_
  let L : L2UnitInterval →L[ℝ] ℝ := innerSL ℝ y
  rw [← innerSL_apply_apply (𝕜 := ℝ), ← innerSL_apply_apply (𝕜 := ℝ)]
  change L (a t • u t) = L (a 0 • u 0 + ∫ s in (0 : ℝ)..t, (a' s • u s + a s • u' s))
  rw [map_add, ← L.intervalIntegral_comp_comm
    (intervalIntegrable_of_memLp_Ioo_nh ht (memLp_smul_add_smul ha_cont ha'_cont hu_cont hu'_mem))]
  have hLu'_mem : MemLp (fun s ↦ L (u' s)) 2 (volume.restrict (Ioo 0 T)) :=
    (hu'_mem.norm.const_mul ‖L‖).mono'
      (L.continuous.comp_aestronglyMeasurable hu'_mem.aestronglyMeasurable)
      (.of_forall fun s ↦ L.le_opNorm (u' s))
  simpa only [map_smul, smul_eq_mul, map_add] using scalar_bochner_primitive_eq hT ha_cont
    (memLp_of_continuousOn_Icc ha'_cont) ha_ftc (b := fun s ↦ L (u s))
    (L.continuous.comp_continuousOn hu_cont) hLu'_mem
    (fun s hs ↦ by
      rw [hu_ftc s hs, map_add, ← L.intervalIntegral_comp_comm
        (intervalIntegrable_of_memLp_Ioo_nh hs hu'_mem)]) ht

/-- Grönwall link (`main.tex` §3.2): for any strong-in-time `H¹` nonlinear heat solution
`(vtilde, vtilde')` on `[0, T]` (`T ≥ 0`) with initial datum `v₀`,
`nonlinearHeatDenom V hV v₀ t • vtilde t = linearHeatFlow V hV t v₀` for all `t ∈ [0, T]`. -/
theorem nonlinearHeatDenom_smul_eq_linearHeatFlow {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {T : ℝ} (hT : 0 ≤ T) {v₀ : H1UnitInterval} {vtilde : ℝ → H1UnitInterval}
    {vtilde' : ℝ → L2UnitInterval} (hsol : IsNonlinearHeatSolutionOn V hV T v₀ vtilde vtilde')
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    nonlinearHeatDenom V hV v₀ t • vtilde t = linearHeatFlow V hV t v₀ := by
  have := isFiniteMeasure_Ioo_nh 0 T
  obtain ⟨hvt_cont, hvt0, hvt'_mem, hvt_ftc, hpde_nl⟩ := isNonlinearHeatSolutionOn_iff.mp hsol
  obtain ⟨hv_cont, hv0, hv'_mem, hv_ftc, hpde_lin⟩ :=
    isLinearHeatSolutionOn_iff.mp (isLinearHeatSolutionOn_linearHeatFlow hV hT v₀)
  set D : ℝ → ℝ := nonlinearHeatDenom V hV v₀
  set D' : ℝ → ℝ := fun s ↦
    -⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (linearHeatFlow V hV (max 0 s) v₀)⟫_ℝ
  have hD_cont : ContinuousOn D (Icc 0 T) := (continuous_nonlinearHeatDenom hV v₀).continuousOn
  have hD'_cont : ContinuousOn D' (Icc 0 T) :=
    (continuous_inner_potentialL2_linearHeatFlow_max hV v₀).neg.continuousOn
  have hD_ftc : ∀ s ∈ Icc 0 T, D s = D 0 + ∫ r in (0 : ℝ)..s, D' r := fun s _ ↦ by
    dsimp only [D, D']
    rw [nonlinearHeatDenom_zero, nonlinearHeatDenom_def, intervalIntegral.integral_neg]; ring
  let f : ℝ → H1UnitInterval := fun s ↦ D s • vtilde s - linearHeatFlow V hV s v₀
  let f' : ℝ → L2UnitInterval := fun s ↦
    D' s • TauCeti.W1p.value (vtilde s) + D s • vtilde' s - linearHeatTimeDeriv V v₀ s
  have hf0 : TauCeti.W1p.value (f 0) = 0 := by
    dsimp only [f, D]
    rw [nonlinearHeatDenom_zero, one_smul, hvt0, hv0, sub_self, ← TauCeti.W1p.valueL_apply,
      map_zero]
  have hp_mem := memLp_smul_add_smul hD_cont hD'_cont (continuousOn_value_h1 hvt_cont) hvt'_mem
  have hf'_mem : MemLp f' 2 (volume.restrict (Ioo 0 T)) := hp_mem.sub hv'_mem
  have hf_ftc : ∀ s ∈ Icc 0 T,
      TauCeti.W1p.value (f s) = TauCeti.W1p.value (f 0) + ∫ r in (0 : ℝ)..s, f' r := fun s hs ↦ by
    have hval_f : ∀ r, TauCeti.W1p.value (f r) =
        D r • TauCeti.W1p.value (vtilde r) - TauCeti.W1p.value (linearHeatFlow V hV r v₀) :=
      fun r ↦ by simp only [f, ← TauCeti.W1p.valueL_apply, map_sub, map_smul]
    simp only [hval_f]
    rw [smul_bochner_primitive_eq hT (a := D) hD_cont hD'_cont hD_ftc
      (continuousOn_value_h1 hvt_cont) hvt'_mem (fun r hr ↦ by rw [hvt_ftc r hr, hvt0]) hs,
      hv_ftc s hs, intervalIntegral.integral_sub (intervalIntegrable_of_memLp_Ioo_nh hs hp_mem)
        (intervalIntegrable_of_memLp_Ioo_nh hs hv'_mem), hv0]
    abel
  have hpde_f : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ⟪f' s, TauCeti.W1p.value (f s)⟫_ℝ + schrodingerForm V hV (f s) (f s) =
        ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (f s)⟫_ℝ *
          ⟪TauCeti.W1p.value (vtilde s), TauCeti.W1p.value (f s)⟫_ℝ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hpde_nl, hpde_lin] with s hs hs_nl hs_lin
    have h1D := congrArg (D s * ·) (hs_nl (f s)); have h2 := hs_lin (f s)
    have hval_f : TauCeti.W1p.value (f s) =
        D s • TauCeti.W1p.value (vtilde s) - TauCeti.W1p.value (linearHeatFlow V hV s v₀) := by
      simp only [f, ← TauCeti.W1p.valueL_apply, map_sub, map_smul]
    have hform_f : schrodingerForm V hV (f s) (f s) =
        D s * schrodingerForm V hV (vtilde s) (f s) -
          schrodingerForm V hV (linearHeatFlow V hV s v₀) (f s) := by
      rw [schrodingerForm_symm hV (f s)]
      simp only [f, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      rw [schrodingerForm_symm hV (linearHeatFlow V hV s v₀) (vtilde s)]
    have hinner_f : ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (f s)⟫_ℝ =
        D s * ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (vtilde s)⟫_ℝ + D' s := by
      rw [hval_f, inner_sub_right, inner_smul_right]; dsimp only [D']
      rw [max_eq_right hs.1.le]; ring
    dsimp only [f']
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hform_f, hinner_f]
    ring_nf at h1D ⊢; linarith
  obtain ⟨Mvt, hMvt⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_value_h1 hvt_cont)
  let K : ℝ := 2 * (‖potentialL2 V hV.continuousOn‖ * max 0 Mvt)
  let φ : ℝ → ℝ := fun s ↦ ‖TauCeti.W1p.value (f s)‖ ^ 2
  have hf_val_cont := continuousOn_value_h1 (hD_cont.smul hvt_cont |>.sub hv_cont)
  have hφ_cont : ContinuousOn φ (Icc 0 T) := (hf_val_cont.norm).pow 2
  have hgronwall : ∀ r ∈ Icc 0 T, φ r ≤ 0 + K * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hnorm := TauCeti.PDE.half_norm_sq_bochner_primitive_eq hT
      (TauCeti.W1p.value (f 0)) hf'_mem hr
    rw [← hf_ftc r hr, hf0, norm_zero, zero_pow two_ne_zero, mul_zero] at hnorm
    have hprim_eq : ∫ s in (0 : ℝ)..r, ⟪f' s, 0 + ∫ u in (0 : ℝ)..s, f' u⟫_ℝ =
        ∫ s in (0 : ℝ)..r, ⟪f' s, TauCeti.W1p.value (f s)⟫_ℝ :=
      intervalIntegral.integral_congr_ae <| .of_forall fun s hs ↦ by
        rw [uIoc_of_le hr.1] at hs; rw [hf_ftc s ⟨hs.1.le, hs.2.trans hr.2⟩, hf0]
    rw [hprim_eq] at hnorm
    have hform_int : 0 ≤ ∫ s in (0 : ℝ)..r, schrodingerForm V hV (f s) (f s) :=
      intervalIntegral.integral_nonneg hr.1 fun s _ ↦
        (isCoercive_schrodingerForm hV).apply_self_nonneg (f s)
    have h1 : IntervalIntegrable (fun s ↦ ⟪f' s, TauCeti.W1p.value (f s)⟫_ℝ) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        ((hf'_mem.integrable_inner (𝕜 := ℝ) (memLp_of_continuousOn_Icc hf_val_cont)).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
    have h2 : IntervalIntegrable (fun s ↦ schrodingerForm V hV (f s) (f s)) volume 0 r :=
      (((ContinuousLinearMap.continuous₂ (schrodingerForm V hV)).comp_continuousOn
        ((hD_cont.smul hvt_cont |>.sub hv_cont).prodMk
          (hD_cont.smul hvt_cont |>.sub hv_cont))).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have h3 : IntervalIntegrable
        (fun s ↦ ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (f s)⟫_ℝ *
          ⟪TauCeti.W1p.value (vtilde s), TauCeti.W1p.value (f s)⟫_ℝ) volume 0 r :=
      (((((innerSL ℝ (potentialL2 V hV.continuousOn)).continuous.comp_continuousOn hf_val_cont).mul
        ((continuous_inner : Continuous fun p : L2UnitInterval × L2UnitInterval ↦
          ⟪p.1, p.2⟫_ℝ).comp_continuousOn
          ((continuousOn_value_h1 hvt_cont).prodMk hf_val_cont)))).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hpde_int : (∫ s in (0 : ℝ)..r, ⟪f' s, TauCeti.W1p.value (f s)⟫_ℝ) +
        (∫ s in (0 : ℝ)..r, schrodingerForm V hV (f s) (f s)) =
        ∫ s in (0 : ℝ)..r, ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (f s)⟫_ℝ *
          ⟪TauCeti.W1p.value (vtilde s), TauCeti.W1p.value (f s)⟫_ℝ := by
      rw [← intervalIntegral.integral_add h1 h2, intervalIntegral.integral_of_le hr.1,
        intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) hpde_f))
    have hbound_int : (∫ s in (0 : ℝ)..r,
          ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (f s)⟫_ℝ *
            ⟪TauCeti.W1p.value (vtilde s), TauCeti.W1p.value (f s)⟫_ℝ) ≤
        (‖potentialL2 V hV.continuousOn‖ * max 0 Mvt) * ∫ s in (0 : ℝ)..r, φ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr.1 h3
        ((hφ_cont.mono (Icc_subset_Icc_right hr.2)).const_mul _ |>.intervalIntegrable_of_Icc
          hr.1) fun s hs ↦ ?_
      calc _ ≤ |⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (f s)⟫_ℝ| *
              |⟪TauCeti.W1p.value (vtilde s), TauCeti.W1p.value (f s)⟫_ℝ| :=
            le_abs_self _ |>.trans (abs_mul _ _).le
        _ ≤ (‖potentialL2 V hV.continuousOn‖ * ‖TauCeti.W1p.value (f s)‖) *
              (‖TauCeti.W1p.value (vtilde s)‖ * ‖TauCeti.W1p.value (f s)‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (by positivity)
        _ ≤ (‖potentialL2 V hV.continuousOn‖ * ‖TauCeti.W1p.value (f s)‖) *
              (max 0 Mvt * ‖TauCeti.W1p.value (f s)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              ((hMvt s ⟨hs.1, hs.2.trans hr.2⟩).trans (le_max_right 0 Mvt))
              (norm_nonneg _)) (by positivity)
        _ = (‖potentialL2 V hV.continuousOn‖ * max 0 Mvt) * φ s := by dsimp only [φ]; ring
    dsimp only [φ, K]; linarith
  have hle0 := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity) hgronwall t ht
  rw [zero_mul] at hle0
  have hval0 : TauCeti.W1p.value (f t) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
  exact sub_eq_zero.mp (TauCeti.W1p.ext_value (hval0.trans (by
    rw [← TauCeti.W1p.valueL_apply, map_zero])))

/-- Grönwall identity `g(t) • ṽ(t) = Φ^t_ℋ(v₀)` (`main.tex` §3.2 Eq. `\label{gvtilde}`) for any
strong-in-time `H¹` nonlinear heat solution on `[0, T]` with `v₀ ∈ unitMeanPosH1Set`. -/
theorem linearHeatMean_smul_eq_linearHeatFlow {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {T : ℝ} (hT : 0 ≤ T) {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set)
    {vtilde : ℝ → H1UnitInterval} {vtilde' : ℝ → L2UnitInterval}
    (hsol : IsNonlinearHeatSolutionOn V hV T v₀ vtilde vtilde') {t : ℝ} (ht : t ∈ Icc 0 T) :
    linearHeatMean V hV v₀ t • vtilde t = linearHeatFlow V hV t v₀ := by
  rw [← nonlinearHeatDenom_eq_linearHeatMean hV hv₀ ht.1]
  exact nonlinearHeatDenom_smul_eq_linearHeatFlow hV hT hsol ht

/-- Uniqueness of strong-in-time `H¹` nonlinear heat solutions on `[0, T]` whenever the
integrating denominator `nonlinearHeatDenom V hV v₀` stays strictly positive on `[0, T]`. -/
theorem eqOn_of_isNonlinearHeatSolutionOn {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {T : ℝ} (hT : 0 ≤ T) {v₀ : H1UnitInterval}
    (hD : ∀ t ∈ Icc 0 T, 0 < nonlinearHeatDenom V hV v₀ t)
    {v₁ v₂ : ℝ → H1UnitInterval} {v₁' v₂' : ℝ → L2UnitInterval}
    (h₁ : IsNonlinearHeatSolutionOn V hV T v₀ v₁ v₁')
    (h₂ : IsNonlinearHeatSolutionOn V hV T v₀ v₂ v₂') :
    EqOn v₁ v₂ (Icc 0 T) := fun t ht ↦ by
  have h1 := nonlinearHeatDenom_smul_eq_linearHeatFlow hV hT h₁ ht
  have h2 := nonlinearHeatDenom_smul_eq_linearHeatFlow hV hT h₂ ht
  have hne := (hD t ht).ne'
  rw [← inv_smul_smul₀ hne (v₁ t), h1, ← h2, inv_smul_smul₀ hne]

/-- Explicit `L²(0, 1)` time derivative of the rescaled nonlinear heat trajectory for `t > 0`. -/
def nonlinearHeatTimeDeriv (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t : ℝ) : L2UnitInterval :=
  if 0 < t then
    (⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (linearHeatFlow V hV t v₀)⟫_ℝ /
        nonlinearHeatDenom V hV v₀ t ^ 2) •
      TauCeti.W1p.value (linearHeatFlow V hV t v₀) +
      (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatTimeDeriv V v₀ t
  else 0

/-- On any interval `[0, T]` (`T ≥ 0`) where `0 < nonlinearHeatDenom V hV v₀`, the rescaled
trajectory `t ↦ (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀` is a strong-in-time
`H¹(0, 1)` solution of the nonlinear heat equation. -/
theorem isNonlinearHeatSolutionOn_smul_inv_denom {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {T : ℝ} (hT : 0 ≤ T) {v₀ : H1UnitInterval}
    (hD : ∀ t ∈ Icc 0 T, 0 < nonlinearHeatDenom V hV v₀ t) :
    IsNonlinearHeatSolutionOn V hV T v₀
      (fun t ↦ (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀)
      (nonlinearHeatTimeDeriv V hV v₀) := by
  have := isFiniteMeasure_Ioo_nh 0 T
  obtain ⟨hv_cont, hv0, hv'_mem, hv_ftc, hpde_lin⟩ :=
    isLinearHeatSolutionOn_iff.mp (isLinearHeatSolutionOn_linearHeatFlow hV hT v₀)
  set D : ℝ → ℝ := nonlinearHeatDenom V hV v₀
  set D' : ℝ → ℝ := fun s ↦
    -⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (linearHeatFlow V hV (max 0 s) v₀)⟫_ℝ
  let a : ℝ → ℝ := fun s ↦ (D s)⁻¹
  let a' : ℝ → ℝ := fun s ↦ -D' s / D s ^ 2
  have ha_cont : ContinuousOn a (Icc 0 T) := fun s hs ↦
    ((continuous_nonlinearHeatDenom hV v₀).continuousAt.inv₀ (hD s hs).ne').continuousWithinAt
  have hnum_c : Continuous (fun s ↦ -D' s) := continuous_neg.comp
    (continuous_neg.comp (continuous_inner_potentialL2_linearHeatFlow_max hV v₀))
  have hden_c : Continuous (fun s ↦ D s ^ 2) := (continuous_nonlinearHeatDenom hV v₀).pow 2
  have ha'_cont : ContinuousOn a' (Icc 0 T) := fun s hs ↦
    (hnum_c.continuousAt.div hden_c.continuousAt (pow_ne_zero 2 (hD s hs).ne')).continuousWithinAt
  have ha_ftc : ∀ t ∈ Icc 0 T, a t = a 0 + ∫ s in (0 : ℝ)..t, a' s := fun t ht ↦ by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (ha_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        have hd := (hasDerivAt_nonlinearHeatDenom hV v₀ hs.1.le).inv
          (hD s ⟨hs.1.le, hs.2.le.trans ht.2⟩).ne'
        convert hd using 1; dsimp only [a', D']; rw [max_eq_right hs.1.le])
      ((ha'_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    linarith
  have hae_deriv : nonlinearHeatTimeDeriv V hV v₀ =ᵐ[volume.restrict (Ioo 0 T)]
      fun s ↦ a' s • TauCeti.W1p.value (linearHeatFlow V hV s v₀) +
        a s • linearHeatTimeDeriv V v₀ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [nonlinearHeatTimeDeriv, ite_eq_left hs.1]
    dsimp only [a, a', D, D']; rw [max_eq_right hs.1.le, neg_neg]
  refine ⟨ha_cont.smul hv_cont, by simp [D, hv0],
    MemLp.ae_eq hae_deriv.symm
      (memLp_smul_add_smul ha_cont ha'_cont (continuousOn_value_h1 hv_cont) hv'_mem),
    fun t ht ↦ ?_, ?_⟩
  · have hsmul := smul_bochner_primitive_eq hT ha_cont ha'_cont ha_ftc
      (continuousOn_value_h1 hv_cont) hv'_mem (fun s hs ↦ by rw [hv_ftc s hs, hv0]) ht
    have ha0 : a 0 = 1 := by simp [a, D]
    rw [ha0, one_smul, hv0] at hsmul
    have hint_congr : ∫ s in (0 : ℝ)..t,
          (a' s • TauCeti.W1p.value (linearHeatFlow V hV s v₀) +
            a s • linearHeatTimeDeriv V v₀ s) =
        ∫ s in (0 : ℝ)..t, nonlinearHeatTimeDeriv V hV v₀ s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hae_deriv.symm))
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, hsmul, hint_congr]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hpde_lin] with s hs hlin w
    dsimp only [D]
    have hval_smul :
        TauCeti.W1p.value ((nonlinearHeatDenom V hV v₀ s)⁻¹ • linearHeatFlow V hV s v₀) =
          (nonlinearHeatDenom V hV v₀ s)⁻¹ • TauCeti.W1p.value (linearHeatFlow V hV s v₀) := by
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    rw [nonlinearHeatTimeDeriv, ite_eq_left hs.1, inner_add_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, map_smul, smul_apply, smul_eq_mul,
      hval_smul, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    have hDne : nonlinearHeatDenom V hV v₀ s ≠ 0 := (hD s (Ioo_subset_Icc_self hs)).ne'
    have h1 : (nonlinearHeatDenom V hV v₀ s)⁻¹ *
          ⟪linearHeatTimeDeriv V v₀ s, TauCeti.W1p.value w⟫_ℝ +
        (nonlinearHeatDenom V hV v₀ s)⁻¹ *
          schrodingerForm V hV (linearHeatFlow V hV s v₀) w = 0 := by
      rw [← mul_add, hlin w, mul_zero]
    have h2 : (⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (linearHeatFlow V hV s v₀)⟫_ℝ /
          nonlinearHeatDenom V hV v₀ s ^ 2) *
        ⟪TauCeti.W1p.value (linearHeatFlow V hV s v₀), TauCeti.W1p.value w⟫_ℝ =
        (nonlinearHeatDenom V hV v₀ s)⁻¹ *
          ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (linearHeatFlow V hV s v₀)⟫_ℝ *
          ((nonlinearHeatDenom V hV v₀ s)⁻¹ *
            ⟪TauCeti.W1p.value (linearHeatFlow V hV s v₀), TauCeti.W1p.value w⟫_ℝ) := by
      field_simp [hDne]
    linarith

/-- Nonlinear Neumann heat flow `Φ^t_𝒩 : H¹(0, 1) → H¹(0, 1)` (`id` for `t ≤ 0`, and
`D(t)⁻¹ • Φ^t_ℋ(v₀)` for `t > 0`, `main.tex` Eq. `\label{lNC}`). -/
def nonlinearHeatFlow (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (v₀ : H1UnitInterval) : H1UnitInterval :=
  if t ≤ 0 then v₀ else (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀

/-- Unfolding identity for `nonlinearHeatFlow`. -/
theorem nonlinearHeatFlow_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (v₀ : H1UnitInterval) :
    nonlinearHeatFlow V hV t v₀ =
      if t ≤ 0 then v₀ else (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀ := by
  rw [nonlinearHeatFlow]

/-- Initial identity `nonlinearHeatFlow V hV 0 v₀ = v₀`. -/
@[simp, grind =]
theorem nonlinearHeatFlow_zero (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval) :
    nonlinearHeatFlow V hV 0 v₀ = v₀ := by
  rw [nonlinearHeatFlow_def, ite_eq_left le_rfl]

/-- Evaluation of `nonlinearHeatFlow` for `t > 0`. -/
theorem nonlinearHeatFlow_of_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t)
    (v₀ : H1UnitInterval) :
    nonlinearHeatFlow V hV t v₀ =
      (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀ := by
  rw [nonlinearHeatFlow_def, ite_eq_right (not_le.mpr ht)]

/-- Evaluation of `nonlinearHeatFlow` for all `t ≥ 0`. -/
theorem nonlinearHeatFlow_eq_inv_denom_smul {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) (v₀ : H1UnitInterval) :
    nonlinearHeatFlow V hV t v₀ =
      (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [linearHeatFlow_zero]
  · exact nonlinearHeatFlow_of_pos hV ht_pos v₀

/-- Rescaled flow formula `Φ^t_𝒩(v₀) = g(t)⁻¹ • Φ^t_ℋ(v₀)` on `unitMeanPosH1Set` (`t ≥ 0`,
`main.tex` §3.2 Eq. `\label{lNC}` and §4.2.4 Eq. `\label{vetvtilde}`). -/
theorem nonlinearHeatFlow_eq_inv_linearHeatMean_smul {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatFlow V hV t v₀ = (linearHeatMean V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀ := by
  rw [nonlinearHeatFlow_eq_inv_denom_smul hV ht v₀,
    nonlinearHeatDenom_eq_linearHeatMean hV hv₀ ht]

/-- `nonlinearHeatFlow` is a strong-in-time `H¹(0, 1)` solution on `[0, T]` whenever
`0 < nonlinearHeatDenom V hV v₀` on `[0, T]`. -/
theorem isNonlinearHeatSolutionOn_nonlinearHeatFlow {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {T : ℝ} (hT : 0 ≤ T) {v₀ : H1UnitInterval}
    (hD : ∀ t ∈ Icc 0 T, 0 < nonlinearHeatDenom V hV v₀ t) :
    IsNonlinearHeatSolutionOn V hV T v₀ (fun t ↦ nonlinearHeatFlow V hV t v₀)
      (nonlinearHeatTimeDeriv V hV v₀) := by
  obtain ⟨hc, _, hm, hftc, hpde⟩ :=
    isNonlinearHeatSolutionOn_iff.mp (isNonlinearHeatSolutionOn_smul_inv_denom hV hT hD)
  have heq : EqOn (fun t ↦ nonlinearHeatFlow V hV t v₀)
      (fun t ↦ (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀) (Icc 0 T) :=
    fun t ht ↦ nonlinearHeatFlow_eq_inv_denom_smul hV ht.1 v₀
  refine ⟨hc.congr heq, nonlinearHeatFlow_zero V hV v₀, hm, fun t ht ↦ ?_, ?_⟩
  · rw [show (fun t ↦ nonlinearHeatFlow V hV t v₀) t =
      (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀ from heq ht]
    exact hftc t ht
  · filter_upwards [hpde, ae_restrict_mem measurableSet_Ioo] with t ht htI w
    rw [show nonlinearHeatFlow V hV t v₀ =
      (nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀ from
      heq (Ioo_subset_Icc_self htI)]
    exact ht w

end LinkingHeatFlows

end Papers.arxiv_2110_11119
