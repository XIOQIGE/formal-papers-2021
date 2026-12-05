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

public import PaperLib.Analysis.PDE.DirichletSpectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis
public import Papers.arxiv_2110_11119.SturmLiouvilleForm

import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Papers.arxiv_2110_11119.SturmLiouvilleEstimates
import Papers.arxiv_2110_11119.SturmLiouvilleGroundState
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Heat Flow, Regularizing Semigroup, Classical PDE, and Koopman Action

Linear Neumann heat flow `∂_t v = ∂_{xx}^2 v - V v` on `[0, 1]` for a regular strictly positive
potential `V`, proved under standard Lean axioms: strong-in-time `H¹` solutions and uniqueness
(`IsLinearHeatSolutionOn`, `linearHeat_energy_identity`, `eqOn_of_isLinearHeatSolutionOn`), the
`L²` and `L² → H¹` regularizing semigroups (`linearHeatFlowL2`, `linearHeatFlowOfL2`,
`linearHeatFlow`), classical `C²` spatial regularity and pointwise PDE (`linearHeatEval`), and
the linear heat Koopman operator `linearHeatKoopmanH1` on `C(H¹(0, 1), ℝ)` (`arXiv:2110.11119v1`
§4.1.1 `\label{sssHest}`, §4.1.3 `\label{devH}`, §4.1.6 `\label{sssHK}`).

## Formalization notes
None.
-/

public section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology
namespace Papers.arxiv_2110_11119

/-! ### 1. Strong-in-Time `H¹` Linear Heat Solutions and Uniqueness -/

section WeakSolutionUniqueness

/-- Strong-in-time `H¹(0, 1)` solution predicate on `[0, T]` for `∂_t v = ∂_{xx}^2 v - V v`. -/
def IsLinearHeatSolutionOn (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (T : ℝ)
    (v₀ : H1UnitInterval) (v : ℝ → H1UnitInterval) (v' : ℝ → L2UnitInterval) : Prop :=
  ContinuousOn v (Icc 0 T) ∧ v 0 = v₀ ∧ MemLp v' 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ t ∈ Icc 0 T, TauCeti.W1p.value (v t) = TauCeti.W1p.value v₀ + ∫ s in (0 : ℝ)..t, v' s) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w : H1UnitInterval,
      ⟪v' t, TauCeti.W1p.value w⟫_ℝ + schrodingerForm V hV (v t) w = 0

/-- Unfolding characterization of `IsLinearHeatSolutionOn`. -/
theorem isLinearHeatSolutionOn_iff {V : ℝ → ℝ} {hV : IsRegularPosPotential V} {T : ℝ}
    {v₀ : H1UnitInterval} {v : ℝ → H1UnitInterval} {v' : ℝ → L2UnitInterval} :
    IsLinearHeatSolutionOn V hV T v₀ v v' ↔ ContinuousOn v (Icc 0 T) ∧ v 0 = v₀ ∧
      MemLp v' 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, TauCeti.W1p.value (v t) = TauCeti.W1p.value v₀ + ∫ s in (0 : ℝ)..t, v' s) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w : H1UnitInterval,
        ⟪v' t, TauCeti.W1p.value w⟫_ℝ + schrodingerForm V hV (v t) w = 0 := Iff.rfl

private lemma isFiniteMeasure_Ioo_local (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_of_memLp_Ioo {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} (ht : t ∈ Icc 0 T) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) : IntervalIntegrable f volume 0 t :=
  have := isFiniteMeasure_Ioo_local 0 T
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
    ((hf.integrable one_le_two).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))

private lemma exp_neg_mul_sq (a t : ℝ) : (Real.exp (-a * t)) ^ 2 = Real.exp (-2 * a * t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma hasDerivAt_exp_neg_mul (a s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s :=
  (((hasDerivAt_id' s).const_mul (-a)).congr_deriv (mul_one _)).exp.congr_deriv (by ring)

/-- `L²` energy identity for any strong-in-time `H¹` linear heat solution on `[0, T]`. -/
theorem linearHeat_energy_identity {V : ℝ → ℝ} {hV : IsRegularPosPotential V} {T : ℝ}
    (hT : 0 ≤ T) {v₀ : H1UnitInterval} {v : ℝ → H1UnitInterval} {v' : ℝ → L2UnitInterval}
    (hsol : IsLinearHeatSolutionOn V hV T v₀ v v') {t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 / 2 : ℝ) * ‖TauCeti.W1p.value (v t)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, schrodingerForm V hV (v s) (v s) =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.value v₀‖ ^ 2 := by
  have := isFiniteMeasure_Ioo_local 0 T
  rcases hsol with ⟨hv_cont, _, hv'_mem, hv_ftc, hpde⟩
  have hnorm := TauCeti.PDE.half_norm_sq_bochner_primitive_eq hT (TauCeti.W1p.value v₀) hv'_mem ht
  rw [← hv_ftc t ht] at hnorm
  have hval_cont : ContinuousOn (fun s ↦ TauCeti.W1p.value (v s)) (Icc 0 T) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := unitOpenInterval)
      (p := 2)).continuous.comp_continuousOn hv_cont).congr fun s _ ↦
        (TauCeti.W1p.valueL_apply _).symm
  have hv'_int : IntervalIntegrable (fun s ↦ ⟪v' s, TauCeti.W1p.value (v s)⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hv'_mem.integrable_inner (𝕜 := ℝ) (hval_cont.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hform_cont : ContinuousOn (fun s ↦ schrodingerForm V hV (v s) (v s)) (Icc 0 T) :=
    (ContinuousLinearMap.continuous₂ (schrodingerForm V hV)).comp_continuousOn
      (hv_cont.prodMk hv_cont)
  have hform_int := (hform_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have hprim_eq : ∫ s in (0 : ℝ)..t, ⟪v' s, TauCeti.W1p.value v₀ + ∫ r in (0 : ℝ)..s, v' r⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪v' s, TauCeti.W1p.value (v s)⟫_ℝ :=
    intervalIntegral.integral_congr_ae <| .of_forall fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs; rw [hv_ftc s ⟨hs.1.le, hs.2.trans ht.2⟩]
  have hpde_t := (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hpde).mono
    fun s hs ↦ hs (v s)
  rw [ae_restrict_iff' measurableSet_Ioo] at hpde_t
  have hpde_int : (∫ s in (0 : ℝ)..t, ⟪v' s, TauCeti.W1p.value (v s)⟫_ℝ) +
      (∫ s in (0 : ℝ)..t, schrodingerForm V hV (v s) (v s)) = 0 := by
    rw [← intervalIntegral.integral_add hv'_int hform_int, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_congr_ae measurableSet_Ioo hpde_t).trans (integral_zero _ _)
  linarith

/-- Uniqueness of strong-in-time `H¹` linear heat solutions on `[0, T]`. -/
theorem eqOn_of_isLinearHeatSolutionOn {V : ℝ → ℝ} {hV : IsRegularPosPotential V} {T : ℝ}
    (hT : 0 ≤ T) {v₀ : H1UnitInterval} {v₁ v₂ : ℝ → H1UnitInterval}
    {v₁' v₂' : ℝ → L2UnitInterval} (h₁ : IsLinearHeatSolutionOn V hV T v₀ v₁ v₁')
    (h₂ : IsLinearHeatSolutionOn V hV T v₀ v₂ v₂') :
    EqOn v₁ v₂ (Icc 0 T) ∧ v₁' =ᵐ[volume.restrict (Ioo 0 T)] v₂' := by
  have := isFiniteMeasure_Ioo_local 0 T
  set w : ℝ → H1UnitInterval := fun t ↦ v₁ t - v₂ t
  set w' : ℝ → L2UnitInterval := fun t ↦ v₁' t - v₂' t
  have hv0 : TauCeti.W1p.value (0 : H1UnitInterval) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hw_sol : IsLinearHeatSolutionOn V hV T 0 w w' := by
    refine ⟨h₁.1.sub h₂.1, by simp [w, h₁.2.1, h₂.2.1], h₁.2.2.1.sub h₂.2.2.1, fun t ht ↦ ?_, ?_⟩
    · rw [show TauCeti.W1p.value (w t) = TauCeti.W1p.value (v₁ t) - TauCeti.W1p.value (v₂ t) by
          simp only [w, ← TauCeti.W1p.valueL_apply, map_sub], hv0, zero_add, h₁.2.2.2.1 t ht,
        h₂.2.2.2.1 t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          (intervalIntegrable_of_memLp_Ioo ht h₁.2.2.1)
          (intervalIntegrable_of_memLp_Ioo ht h₂.2.2.1)]
    · filter_upwards [h₁.2.2.2.2, h₂.2.2.2.2] with t ht₁ ht₂ u
      dsimp only [w, w']; rw [inner_sub_left, map_sub, sub_apply]; linarith [ht₁ u, ht₂ u]
  have hw_eq0 : ∀ t ∈ Icc 0 T, v₁ t = v₂ t := fun t ht ↦ by
    have hen := linearHeat_energy_identity hT hw_sol ht
    rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero] at hen
    have := intervalIntegral.integral_nonneg (μ := volume) ht.1 fun s _ ↦
      (isCoercive_schrodingerForm hV).apply_self_nonneg (w s)
    exact sub_eq_zero.mp (TauCeti.W1p.ext_value ((norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg ‖TauCeti.W1p.value (w t)‖]).trans hv0.symm))
  refine ⟨hw_eq0, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  rcases eq_or_lt_of_le hT with rfl | _
  · exact .of_forall fun t ht ↦ False.elim (lt_irrefl 0 (ht.1.trans ht.2))
  · filter_upwards [(intervalIntegrable_of_memLp_Ioo (right_mem_Icc.2 hT)
      hw_sol.2.2.1).ae_hasDerivAt_integral] with t ht ht_mem
    have hd0 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, w' s) 0 t :=
      (hasDerivAt_const t (0 : L2UnitInterval)).congr_of_eventuallyEq <|
        Filter.Eventually.mono (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun r hr ↦ by
          have hftc := hw_sol.2.2.2.1 r (Ioo_subset_Icc_self hr)
          dsimp only [w] at hftc
          rw [sub_eq_zero.mpr (hw_eq0 r (Ioo_subset_Icc_self hr)), hv0, zero_add] at hftc
          exact hftc.symm
    exact sub_eq_zero.mp ((ht (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht_mem) 0
      left_mem_uIcc).unique hd0)

end WeakSolutionUniqueness

/-! ### 2. `L²` Semigroup, `L² → H¹` Regularization, and `H¹` Linear Heat Flow -/

section HeatSemigroup

/-- `L²(0, 1)` linear heat semigroup `e^{-t A} u₀` generated by `A = -∂_{xx}^2 + V`. -/
def linearHeatFlowL2 (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    L2UnitInterval →L[ℝ] L2UnitInterval :=
  TauCeti.PDE.modalParabolicSemigroup (eigenbasisL2 V hV) (eigenval V) t

/-- Initial identity `linearHeatFlowL2 V hV 0 = id`. -/
theorem linearHeatFlowL2_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    linearHeatFlowL2 V hV 0 = ContinuousLinearMap.id ℝ L2UnitInterval :=
  TauCeti.PDE.modalParabolicSemigroup_zero (eigenbasisL2 V hV) (monotone_eigenval hV)

/-- Semigroup law on `L²(0, 1)` for `t, s ≥ 0`. -/
theorem linearHeatFlowL2_add {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linearHeatFlowL2 V hV (t + s) = (linearHeatFlowL2 V hV t).comp (linearHeatFlowL2 V hV s) :=
  TauCeti.PDE.modalParabolicSemigroup_add (eigenbasisL2 V hV) (monotone_eigenval hV) ht hs

/-- Modal Fourier coefficient action of `linearHeatFlowL2`. -/
theorem fourierCoeffL2_linearHeatFlowL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) (u₀ : L2UnitInterval) (n : ℕ) :
    fourierCoeffL2 V n (linearHeatFlowL2 V hV t u₀) =
      Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ := by
  rw [linearHeatFlowL2, fourierCoeffL2_apply, ← eigenbasisL2_apply hV n,
    TauCeti.PDE.inner_basis_modalParabolicSemigroup _ (monotone_eigenval hV) ht u₀ n,
    eigenbasisL2_apply hV n, ← fourierCoeffL2_apply]; congr 2; ring

/-- Unconditional `L²(0, 1)` eigenfunction series for `linearHeatFlowL2` (`t ≥ 0`). -/
theorem hasSum_linearHeatFlowL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) (u₀ : L2UnitInterval) :
    HasSum (fun n ↦ (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncL2 V n)
      (linearHeatFlowL2 V hV t u₀) := by
  refine (TauCeti.PDE.hasSum_modalParabolicSemigroup (eigenbasisL2 V hV)
    (monotone_eigenval hV) ht u₀).congr_fun fun n ↦ ?_
  rw [eigenbasisL2_apply hV n, ← fourierCoeffL2_apply, smul_smul]; congr 2; ring_nf

/-- Spectral-gap `L²(0, 1)` decay bound `‖linearHeatFlowL2 V hV t u₀‖ ≤ e^{-μ₀ t} ‖u₀‖`. -/
theorem norm_linearHeatFlowL2_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (t : ℝ)
    (u₀ : L2UnitInterval) :
    ‖linearHeatFlowL2 V hV t u₀‖ ≤ Real.exp (-eigenval V 0 * t) * ‖u₀‖ := by
  have h :=
    TauCeti.PDE.norm_modalParabolicSemigroup_apply_le (eigenbasisL2 V hV) (eigenval V) t u₀
  rwa [← linearHeatFlowL2, show -t * eigenval V 0 = -eigenval V 0 * t by ring] at h

private lemma exp_neg_eigenval_le_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : Real.exp (-eigenval V n * t) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (eigenval_pos hV n).le) ht)

private lemma mul_exp_neg_two_mul_le (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    μ * Real.exp (-2 * μ * t) ≤ (2 * Real.exp 1 * t)⁻¹ := by
  have hmul : (2 * t) * (μ * Real.exp (-2 * μ * t)) ≤ (Real.exp 1)⁻¹ :=
    calc (2 * t) * (μ * Real.exp (-2 * μ * t)) = (2 * μ * t) * Real.exp (-2 * μ * t) := by ring
      _ ≤ Real.exp (2 * μ * t - 1) * Real.exp (-2 * μ * t) := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (2 * μ * t - 1)]) (Real.exp_pos _).le
      _ = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_add, show (2 * μ * t - 1) + (-2 * μ * t) = -1 by ring, Real.exp_neg]
  exact ((le_div_iff₀' (by positivity)).mpr hmul).trans_eq (by field_simp [ht.ne'])

private lemma abs_fourierCoeffL2_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ)
    (u₀ : L2UnitInterval) : |fourierCoeffL2 V n u₀| ≤ ‖u₀‖ := by
  rw [fourierCoeffL2_apply]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eigenfuncL2 hV n, one_mul])

private lemma summable_smul_eigenfuncH1_of_summable {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {a : ℕ → ℝ} (ha : Summable (fun n ↦ eigenval V n * a n ^ 2)) :
    Summable (fun n ↦ a n • eigenfuncH1 V n) := by
  rw [summable_iff_vanishing_norm]; intro ε hε
  have hγ : 0 < min 1 (infPot V) := lt_min zero_lt_one hV.infPot_pos
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 ha (min 1 (infPot V) * ε ^ 2) (by positivity)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hlt := hs₀ s hs
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (eigenval_pos hV n).le
      (sq_nonneg _)), ← schrodingerForm_sum_eigen hV s (eigenval V) (eigenfuncH1 V)
      (fun n _ ↦ schrodingerForm_eigenfuncH1_self hV n)
      (fun m _ n _ hmn ↦ schrodingerForm_eigenfuncH1_eq_zero hV hmn) a] at hlt
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left
    ((min_one_infPot_mul_norm_sq_le_schrodingerForm hV _).trans_lt hlt) hγ.le)

private lemma fourierCoeff_tsum_smul_eigenfuncH1 {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {a : ℕ → ℝ} (ha : Summable (fun n ↦ a n • eigenfuncH1 V n)) (k : ℕ) :
    fourierCoeff V k (∑' n, a n • eigenfuncH1 V n) = a k := by
  have h1 : HasSum (fun n ↦ fourierCoeff V k (a n • eigenfuncH1 V n))
      (fourierCoeff V k (∑' n, a n • eigenfuncH1 V n)) :=
    ha.hasSum.map (fourierCoeff V k).toAddMonoidHom (fourierCoeff V k).continuous
  refine (h1.congr_fun fun n ↦ ?_).unique (hasSum_ite_eq k (a k))
  rw [map_smul, smul_eq_mul, fourierCoeff_eigenfuncH1 hV k n]
  by_cases hnk : n = k <;> simp [hnk, Ne.symm]

private lemma norm_sq_tsum_smul_eigenfuncH1_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {a : ℕ → ℝ} (ha : Summable (fun n ↦ eigenval V n * a n ^ 2)) :
    min 1 (infPot V) * ‖∑' n, a n • eigenfuncH1 V n‖ ^ 2 ≤ ∑' n, eigenval V n * a n ^ 2 := by
  have hsum := summable_smul_eigenfuncH1_of_summable hV ha
  exact (min_one_infPot_mul_norm_sq_le_schrodingerForm hV _).trans_eq
    ((hasSum_eigenval_mul_fourierCoeff_sq hV _).congr_fun fun n ↦ by
      rw [fourierCoeff_tsum_smul_eigenfuncH1 hV hsum n]).tsum_eq.symm

private lemma eigenval_heatL2_term_le (V : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (u₀ : L2UnitInterval) (n : ℕ) :
    eigenval V n * (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) ^ 2 ≤
      (2 * Real.exp 1 * t)⁻¹ * fourierCoeffL2 V n u₀ ^ 2 := by
  rw [mul_pow, exp_neg_mul_sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_exp_neg_two_mul_le (eigenval V n) ht) (sq_nonneg _)

private lemma summable_eigenval_heatL2_sq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 < t) (u₀ : L2UnitInterval) : Summable (fun n ↦ eigenval V n *
      (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) ^ 2) :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (eigenval_pos hV n).le (sq_nonneg _))
    (eigenval_heatL2_term_le V ht u₀) ((hasSum_fourierCoeffL2_sq hV u₀).summable.mul_left _)

private lemma linearHeatOfL2Aux_norm_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 < t) (u₀ : L2UnitInterval) :
    ‖∑' n, (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncH1 V n‖ ≤
      ((2 * Real.exp 1 * min 1 (infPot V))⁻¹ ^ (1 / 2 : ℝ) / Real.sqrt t) * ‖u₀‖ := by
  have ha := summable_eigenval_heatL2_sq hV ht u₀
  have hp := (hasSum_fourierCoeffL2_sq hV u₀).mul_left (2 * Real.exp 1 * t)⁻¹
  have hγ : 0 < min 1 (infPot V) := lt_min zero_lt_one hV.infPot_pos
  have hsqrt := Real.sqrt_le_sqrt (show ‖∑' n, (Real.exp (-eigenval V n * t) *
      fourierCoeffL2 V n u₀) • eigenfuncH1 V n‖ ^ 2 ≤
      ((2 * Real.exp 1 * min 1 (infPot V))⁻¹ / t) * ‖u₀‖ ^ 2 by
    have hrhs : ((2 * Real.exp 1 * min 1 (infPot V))⁻¹ / t) * ‖u₀‖ ^ 2 =
        ((2 * Real.exp 1 * t)⁻¹ * ‖u₀‖ ^ 2) / min 1 (infPot V) := by
      field_simp [hγ.ne', ht.ne', (Real.exp_pos (1 : ℝ)).ne']
    rw [hrhs, le_div_iff₀' hγ]
    exact (norm_sq_tsum_smul_eigenfuncH1_le hV ha).trans ((ha.tsum_le_tsum
      (eigenval_heatL2_term_le V ht u₀) hp.summable).trans_eq hp.tsum_eq))
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg u₀), Real.sqrt_div (by positivity), Real.sqrt_eq_rpow] at hsqrt

private def linearHeatOfL2CLM (V : ℝ → ℝ) (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t) :
    L2UnitInterval →L[ℝ] H1UnitInterval :=
  let hs := fun u₀ ↦
    (summable_smul_eigenfuncH1_of_summable hV (summable_eigenval_heatL2_sq hV ht u₀)).hasSum
  LinearMap.mkContinuous
    { toFun := fun u₀ ↦ ∑' n, (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) •
        eigenfuncH1 V n
      map_add' := fun u₁ u₂ ↦ HasSum.tsum_eq <| ((hs u₁).add (hs u₂)).congr_fun
        fun n ↦ by simp only [map_add, mul_add, add_smul]
      map_smul' := fun r u₀ ↦ HasSum.tsum_eq <| ((hs u₀).const_smul r).congr_fun
        fun n ↦ by rw [map_smul, smul_eq_mul, smul_smul, mul_left_comm] }
    ((2 * Real.exp 1 * min 1 (infPot V))⁻¹ ^ (1 / 2 : ℝ) / Real.sqrt t)
    (linearHeatOfL2Aux_norm_le hV ht)

/-- Regularizing linear heat flow `L²(0, 1) →L[ℝ] H¹(0, 1)` for `t > 0` (`0` for `t ≤ 0`). -/
def linearHeatFlowOfL2 (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    L2UnitInterval →L[ℝ] H1UnitInterval := if ht : 0 < t then linearHeatOfL2CLM V hV ht else 0

/-- For `t ≤ 0`, `linearHeatFlowOfL2 V hV t = 0`. -/
theorem linearHeatFlowOfL2_of_nonpos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : t ≤ 0) : linearHeatFlowOfL2 V hV t = 0 := by
  rw [linearHeatFlowOfL2, dite_eq_right (not_lt.mpr ht)]

/-- Unconditional `H¹(0, 1)` eigenfunction series for `linearHeatFlowOfL2` (`t > 0`). -/
theorem hasSum_linearHeatFlowOfL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t)
    (u₀ : L2UnitInterval) :
    HasSum (fun n ↦ (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncH1 V n)
      (linearHeatFlowOfL2 V hV t u₀) := by
  rw [linearHeatFlowOfL2, dite_eq_left ht]
  exact (summable_smul_eigenfuncH1_of_summable hV (summable_eigenval_heatL2_sq hV ht u₀)).hasSum

/-- Compatibility of `linearHeatFlowOfL2` with `linearHeatFlowL2` via `TauCeti.W1p.value`. -/
theorem value_linearHeatFlowOfL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t)
    (u₀ : L2UnitInterval) :
    TauCeti.W1p.value (linearHeatFlowOfL2 V hV t u₀) = linearHeatFlowL2 V hV t u₀ := by
  have h1 : HasSum (fun n ↦ TauCeti.W1p.valueL
      ((Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncH1 V n))
      (TauCeti.W1p.valueL (linearHeatFlowOfL2 V hV t u₀)) :=
    (hasSum_linearHeatFlowOfL2 hV ht u₀).map TauCeti.W1p.valueL.toAddMonoidHom
      TauCeti.W1p.valueL.continuous
  rw [TauCeti.W1p.valueL_apply] at h1
  refine (h1.congr_fun fun n ↦ ?_).unique (hasSum_linearHeatFlowL2 hV ht.le u₀)
  rw [map_smul, TauCeti.W1p.valueL_apply, eigenfuncL2_def]

/-- Modal Fourier coefficient of `linearHeatFlowOfL2 V hV t u₀` (`t > 0`). -/
theorem fourierCoeff_linearHeatFlowOfL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 < t) (u₀ : L2UnitInterval) (n : ℕ) :
    fourierCoeff V n (linearHeatFlowOfL2 V hV t u₀) =
      Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ := by
  rw [fourierCoeff_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
    value_linearHeatFlowOfL2 hV ht u₀, fourierCoeffL2_linearHeatFlowL2 hV ht.le u₀ n]

/-- Regularizing `L² → H¹` estimate `‖linearHeatFlowOfL2 V hV t u₀‖ ≤ (C₁ / √t) ‖u₀‖`. -/
theorem norm_linearHeatFlowOfL2_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t)
    (u₀ : L2UnitInterval) : ‖linearHeatFlowOfL2 V hV t u₀‖ ≤
      ((2 * Real.exp 1 * min 1 (infPot V))⁻¹ ^ (1 / 2 : ℝ) / Real.sqrt t) * ‖u₀‖ := by
  have hγ : 0 < min 1 (infPot V) := lt_min zero_lt_one hV.infPot_pos
  rw [linearHeatFlowOfL2, dite_eq_left ht]
  exact (linearHeatOfL2CLM V hV ht).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (by positivity) (linearHeatOfL2Aux_norm_le hV ht)) u₀

/-- Linear heat flow `Φ^t_ℋ : H¹(0, 1) →L[ℝ] H¹(0, 1)` (`id` for `t ≤ 0`). -/
def linearHeatFlow (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    H1UnitInterval →L[ℝ] H1UnitInterval := if t ≤ 0 then ContinuousLinearMap.id ℝ H1UnitInterval
  else (linearHeatFlowOfL2 V hV t).comp TauCeti.W1p.valueL

/-- Initial identity `linearHeatFlow V hV 0 = id`. -/
theorem linearHeatFlow_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    linearHeatFlow V hV 0 = ContinuousLinearMap.id ℝ H1UnitInterval := by
  rw [linearHeatFlow, ite_eq_left le_rfl]

/-- Evaluation of `linearHeatFlow` for `0 < t` agrees with `linearHeatFlowOfL2`. -/
theorem linearHeatFlow_of_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t)
    (v₀ : H1UnitInterval) :
    linearHeatFlow V hV t v₀ = linearHeatFlowOfL2 V hV t (TauCeti.W1p.value v₀) := by
  rw [linearHeatFlow, ite_eq_right (not_le.mpr ht), ContinuousLinearMap.comp_apply,
    TauCeti.W1p.valueL_apply]

/-- Compatibility of `linearHeatFlow` with `linearHeatFlowL2` via `TauCeti.W1p.value`. -/
theorem value_linearHeatFlow {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t)
    (v₀ : H1UnitInterval) : TauCeti.W1p.value (linearHeatFlow V hV t v₀) =
      linearHeatFlowL2 V hV t (TauCeti.W1p.value v₀) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [linearHeatFlow_zero, linearHeatFlowL2_zero]
  · rw [linearHeatFlow_of_pos hV ht_pos v₀, value_linearHeatFlowOfL2 hV ht_pos]

/-- Semigroup law for `linearHeatFlow` (`t, s ≥ 0`). -/
theorem linearHeatFlow_add {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) :
    linearHeatFlow V hV (t + s) = (linearHeatFlow V hV t).comp (linearHeatFlow V hV s) := by
  refine ContinuousLinearMap.ext fun v₀ ↦ TauCeti.W1p.ext_value ?_
  rw [ContinuousLinearMap.comp_apply, value_linearHeatFlow hV (add_nonneg ht hs),
    value_linearHeatFlow hV ht, value_linearHeatFlow hV hs, linearHeatFlowL2_add hV ht hs,
    ContinuousLinearMap.comp_apply]

/-- Modal Fourier coefficient evolution `c_n(Φ^t_ℋ v₀) = e^{-μ_n t} c_n(v₀)` (`t ≥ 0`). -/
theorem fourierCoeff_linearHeatFlow {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) (v₀ : H1UnitInterval) (n : ℕ) :
    fourierCoeff V n (linearHeatFlow V hV t v₀) =
      Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ := by
  rw [fourierCoeff_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
    value_linearHeatFlow hV ht v₀, fourierCoeffL2_linearHeatFlowL2 hV ht _ n,
    ← TauCeti.W1p.valueL_apply, ← ContinuousLinearMap.comp_apply, ← fourierCoeff_def]

/-- Unconditional `H¹(0, 1)` eigenfunction expansion of `linearHeatFlow` (`t ≥ 0`). -/
theorem hasSum_linearHeatFlow {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t)
    (v₀ : H1UnitInterval) :
    HasSum (fun n ↦ (Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) • eigenfuncH1 V n)
      (linearHeatFlow V hV t v₀) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [linearHeatFlow_zero, ContinuousLinearMap.id_apply, mul_zero, neg_zero,
      Real.exp_zero, one_mul] using hasSum_fourierCoeff_smul_eigenfuncH1 hV v₀
  · rw [linearHeatFlow_of_pos hV ht_pos]
    exact (hasSum_linearHeatFlowOfL2 hV ht_pos (TauCeti.W1p.value v₀)).congr_fun fun n ↦ by
      rw [fourierCoeff_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]

/-- Uniform `H¹ → H¹` stability bound `‖linearHeatFlow V hV t v₀‖ ≤ √(C_V / γ_V) ‖v₀‖`. -/
theorem norm_linearHeatFlow_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 ≤ t)
    (v₀ : H1UnitInterval) :
    ‖linearHeatFlow V hV t v₀‖ ≤ Real.sqrt (potConst V / min 1 (infPot V)) * ‖v₀‖ := by
  have hterm : ∀ n : ℕ, eigenval V n * (Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) ^ 2 ≤
      eigenval V n * (fourierCoeff V n v₀) ^ 2 := fun n ↦ by
    rw [mul_pow, ← mul_assoc, mul_comm (eigenval V n) _]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (eigenval_pos hV n).le
      (pow_le_one₀ (n := 2) (Real.exp_pos _).le (exp_neg_eigenval_le_one hV n ht))) (sq_nonneg _)
  have ha := Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (eigenval_pos hV _).le (sq_nonneg _))
    hterm (hasSum_eigenval_mul_fourierCoeff_sq hV v₀).summable
  have h1 := norm_sq_tsum_smul_eigenfuncH1_le hV ha
  rw [(hasSum_linearHeatFlow hV ht v₀).tsum_eq] at h1
  have hγ : 0 < min 1 (infPot V) := lt_min zero_lt_one hV.infPot_pos
  have hsqrt := Real.sqrt_le_sqrt (show ‖linearHeatFlow V hV t v₀‖ ^ 2 ≤
      (potConst V / min 1 (infPot V)) * ‖v₀‖ ^ 2 by
    rw [div_mul_eq_mul_div, le_div_iff₀' hγ]
    exact (h1.trans ((ha.tsum_le_tsum hterm
      (hasSum_eigenval_mul_fourierCoeff_sq hV v₀).summable).trans_eq
      (hasSum_eigenval_mul_fourierCoeff_sq hV v₀).tsum_eq)).trans (schrodingerForm_self_le hV v₀))
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg (potConst_pos V).le hγ.le),
    Real.sqrt_sq (norm_nonneg v₀)] at hsqrt

/-- Strong `H¹(0, 1)` continuity of `t ↦ linearHeatFlow V hV t v₀` on `[0, ∞)`. -/
theorem continuousOn_linearHeatFlow {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) : ContinuousOn (fun t ↦ linearHeatFlow V hV t v₀) (Ici 0) := by
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hγ : 0 < min 1 (infPot V) := lt_min zero_lt_one hV.infPot_pos
  let F : ℕ → ℝ → ℝ := fun n t ↦ eigenval V n *
    ((Real.exp (-eigenval V n * t) - Real.exp (-eigenval V n * t₀)) * fourierCoeff V n v₀) ^ 2
  have hF_bd : ∀ n, ∀ t ∈ Ici (0 : ℝ), F n t ≤ eigenval V n * (fourierCoeff V n v₀) ^ 2 :=
    fun n t ht ↦ by
      have hsq : (Real.exp (-eigenval V n * t) - Real.exp (-eigenval V n * t₀)) ^ 2 ≤ 1 := by
        nlinarith [Real.exp_pos (-eigenval V n * t), Real.exp_pos (-eigenval V n * t₀),
          exp_neg_eigenval_le_one hV n ht, exp_neg_eigenval_le_one hV n ht₀]
      dsimp only [F]; rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (eigenval_pos hV n).le hsq) (sq_nonneg _)
  have hF_cont : ContinuousOn (fun t ↦ ∑' n, F n t) (Ici 0) :=
    continuousOn_tsum (fun n ↦ Continuous.continuousOn (by dsimp only [F]; fun_prop))
      (hasSum_eigenval_mul_fourierCoeff_sq hV v₀).summable fun n t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (eigenval_pos hV n).le (sq_nonneg _))]
        exact hF_bd n t ht
  have hF0 : (∑' n, F n t₀) = 0 := by simp [F]
  obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (by
    simpa only [hF0] using (hF_cont t₀ ht₀).tendsto)
    (min 1 (infPot V) * ε ^ 2) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hdiff_sum : linearHeatFlow V hV t v₀ - linearHeatFlow V hV t₀ v₀ = ∑' n,
      ((Real.exp (-eigenval V n * t) - Real.exp (-eigenval V n * t₀)) * fourierCoeff V n v₀) •
        eigenfuncH1 V n :=
    (((hasSum_linearHeatFlow hV ht v₀).sub (hasSum_linearHeatFlow hV ht₀ v₀)).congr_fun
      fun n ↦ by rw [← sub_smul, ← sub_mul]).tsum_eq.symm
  have hnorm_le := norm_sq_tsum_smul_eigenfuncH1_le hV (Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (eigenval_pos hV n).le (sq_nonneg _)) (fun n ↦ hF_bd n t ht)
    (hasSum_eigenval_mul_fourierCoeff_sq hV v₀).summable)
  have hFt_lt : ∑' n, F n t < min 1 (infPot V) * ε ^ 2 := by
    have h1 := hlt ht hdist
    rw [Real.dist_eq, sub_zero] at h1
    exact (abs_of_nonneg (tsum_nonneg fun n ↦
      mul_nonneg (eigenval_pos hV n).le (sq_nonneg _))).symm.trans_lt h1
  rw [dist_eq_norm, hdiff_sum]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left (hnorm_le.trans_lt hFt_lt) hγ.le)

/-- Explicit `L²(0, 1)` time derivative `v'(t) = ∑' n, -μ_n e^{-μ_n t} c_n(v₀) e_n` (`t > 0`). -/
def linearHeatTimeDeriv (V : ℝ → ℝ) (v₀ : H1UnitInterval) (t : ℝ) : L2UnitInterval :=
  if 0 < t then
    ∑' n, (-eigenval V n * Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) • eigenfuncL2 V n
  else 0

private lemma summable_linearHeatTimeDeriv_terms {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) : Summable (fun n ↦
      (-eigenval V n * Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) •
        eigenfuncL2 V n) := by
  let c : ℕ → ℝ := fun n ↦ -eigenval V n * Real.exp (-eigenval V n * t) * fourierCoeff V n v₀
  have hc_sq : Summable (fun n ↦ (c n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rw [show (c n) ^ 2 = (eigenval V n * Real.exp (-2 * eigenval V n * t)) *
        (eigenval V n * (fourierCoeff V n v₀) ^ 2) by
        dsimp only [c]; rw [mul_pow, mul_pow, neg_sq, exp_neg_mul_sq]; ring]
      exact mul_le_mul_of_nonneg_right (mul_exp_neg_two_mul_le (eigenval V n) ht)
        (mul_nonneg (eigenval_pos hV n).le (sq_nonneg _)))
      ((hasSum_eigenval_mul_fourierCoeff_sq hV v₀).summable.mul_left (2 * Real.exp 1 * t)⁻¹)
  exact ((eigenbasisL2 V hV).hasSum_repr_symm
    ⟨c, memℓp_gen (by simpa using hc_sq)⟩).summable.congr fun n ↦ by
      simp [c, eigenbasisL2_apply hV n]

private lemma fourierCoeffL2_linearHeatTimeDeriv {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    fourierCoeffL2 V k (linearHeatTimeDeriv V v₀ t) =
      -eigenval V k * Real.exp (-eigenval V k * t) * fourierCoeff V k v₀ := by
  rw [linearHeatTimeDeriv, ite_eq_left ht]
  have h1 : HasSum (fun n ↦ fourierCoeffL2 V k
      ((-eigenval V n * Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) • eigenfuncL2 V n))
      (fourierCoeffL2 V k (∑' n, (-eigenval V n * Real.exp (-eigenval V n * t) *
        fourierCoeff V n v₀) • eigenfuncL2 V n)) :=
    (summable_linearHeatTimeDeriv_terms hV v₀ ht).hasSum.map
      (fourierCoeffL2 V k).toAddMonoidHom (fourierCoeffL2 V k).continuous
  refine (h1.congr_fun fun n ↦ ?_).unique (hasSum_ite_eq k _)
  rw [map_smul, smul_eq_mul, fourierCoeffL2_apply]
  by_cases hnk : n = k
  · subst hnk; simp [norm_eigenfuncL2 hV]
  · simp [hnk, inner_eigenfuncL2_eq_zero hV (Ne.symm hnk)]

private lemma memLp_linearHeatTimeDeriv {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {T : ℝ}
    (hT : 0 ≤ T) (v₀ : H1UnitInterval) :
    MemLp (linearHeatTimeDeriv V v₀) 2 (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_local 0 T
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hmeas : AEStronglyMeasurable (linearHeatTimeDeriv V v₀) ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦ (-eigenval V n * Real.exp (-eigenval V n * t) *
          fourierCoeff V n v₀) • eigenfuncL2 V n).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [linearHeatTimeDeriv, ite_eq_left ht.1]
    exact (summable_linearHeatTimeDeriv_terms hV v₀ ht.1).hasSum.tendsto_sum_nat
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩
  let f : ℕ → ℝ → ℝ := fun n t ↦
    (eigenval V n * Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) ^ 2
  have hnorm_ae : ∀ᵐ t ∂ν, ENNReal.ofReal (‖linearHeatTimeDeriv V v₀ t‖ ^ 2) =
      ∑' n, ENNReal.ofReal (f n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hp : HasSum (fun n ↦ f n t) (‖linearHeatTimeDeriv V v₀ t‖ ^ 2) :=
      (hasSum_fourierCoeffL2_sq hV (linearHeatTimeDeriv V v₀ t)).congr_fun fun n ↦ by
        rw [fourierCoeffL2_linearHeatTimeDeriv hV v₀ ht.1 n]; dsimp only [f]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hp.summable, hp.tsum_eq]
  have hterm_le : ∀ n, ∫⁻ t, ENNReal.ofReal (f n t) ∂ν ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * eigenval V n * (fourierCoeff V n v₀) ^ 2) := fun n ↦ by
    have hμ := eigenval_pos hV n
    rw [← ofReal_integral_eq_lintegral_ofReal ((by fun_prop :
      Continuous (f n)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (.of_forall fun _ ↦ sq_nonneg _), show (∫ t, f n t ∂ν) =
        (eigenval V n ^ 2 * (fourierCoeff V n v₀) ^ 2) *
          ∫ t in (0 : ℝ)..T, Real.exp (-2 * eigenval V n * t) by
        rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun t ↦ by
          dsimp only [f]; rw [mul_pow, mul_pow, exp_neg_mul_sq]; ring),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
        ((hasDerivAt_exp_neg_mul (2 * eigenval V n) t).neg.div_const (2 * eigenval V n)).congr_deriv
          (by field_simp [hμ.ne'])) ((by fun_prop : Continuous fun t ↦
        Real.exp (-2 * eigenval V n * t)).intervalIntegrable 0 T)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.neg_apply, mul_zero, Real.exp_zero]
    have hsub_le : (-Real.exp (-(2 * eigenval V n) * T)) / (2 * eigenval V n) -
        (-1 : ℝ) / (2 * eigenval V n) ≤ 1 / (2 * eigenval V n) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.exp_pos (-(2 * eigenval V n) * T)]) (by positivity)
    exact (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by field_simp [hμ.ne'])
  have hs : HasSum (fun n ↦ (1 / 2 : ℝ) * eigenval V n * (fourierCoeff V n v₀) ^ 2)
      ((1 / 2 : ℝ) * schrodingerForm V hV v₀ v₀) :=
    ((hasSum_eigenval_mul_fourierCoeff_sq hV v₀).mul_left (1 / 2 : ℝ)).congr_fun
      fun n ↦ mul_assoc _ _ _
  rw [hasFiniteIntegral_iff_norm]
  calc ∫⁻ a, ENNReal.ofReal ‖‖linearHeatTimeDeriv V v₀ a‖ ^ 2‖ ∂ν
      = ∫⁻ a, ∑' n, ENNReal.ofReal (f n a) ∂ν := by
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; exact lintegral_congr_ae hnorm_ae
    _ = ∑' n, ∫⁻ a, ENNReal.ofReal (f n a) ∂ν :=
        lintegral_tsum fun n ↦ (by fun_prop : Continuous (f n)).aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * schrodingerForm V hV v₀ v₀) :=
        (tsum_le_tsum hterm_le).trans_eq (by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦
            mul_nonneg (mul_nonneg (by norm_num) (eigenval_pos hV n).le) (sq_nonneg _))
            hs.summable, hs.tsum_eq])
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- `linearHeatFlow` is a strong-in-time `H¹` linear heat solution on `[0, T]` for `T ≥ 0`. -/
theorem isLinearHeatSolutionOn_linearHeatFlow {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {T : ℝ} (hT : 0 ≤ T) (v₀ : H1UnitInterval) :
    IsLinearHeatSolutionOn V hV T v₀ (fun t ↦ linearHeatFlow V hV t v₀)
      (linearHeatTimeDeriv V v₀) := by
  have hv_mem := memLp_linearHeatTimeDeriv hV hT v₀
  refine ⟨(continuousOn_linearHeatFlow hV v₀).mono Icc_subset_Ici_self,
    by simp [linearHeatFlow_zero], hv_mem, fun t ht ↦ ?_, ?_⟩
  · apply (eigenbasisL2 V hV).repr.injective; refine lp.ext (funext fun n ↦ ?_)
    have hcomm := (fourierCoeffL2 V n).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_Ioo ht hv_mem)
    rw [map_add, lp.coeFn_add, Pi.add_apply, eigenbasisL2_repr_apply hV,
      eigenbasisL2_repr_apply hV, eigenbasisL2_repr_apply hV, ← TauCeti.W1p.valueL_apply,
      ← ContinuousLinearMap.comp_apply, ← fourierCoeff_def,
      fourierCoeff_linearHeatFlow hV ht.1 v₀ n, ← TauCeti.W1p.valueL_apply,
      ← ContinuousLinearMap.comp_apply, ← fourierCoeff_def, ← hcomm,
      show (∫ s in (0 : ℝ)..t, fourierCoeffL2 V n (linearHeatTimeDeriv V v₀ s)) =
          ∫ s in (0 : ℝ)..t, -eigenval V n * Real.exp (-eigenval V n * s) * fourierCoeff V n v₀ by
        simp_rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_ae measurableSet_Ioo
          (.of_forall fun s hs ↦ fourierCoeffL2_linearHeatTimeDeriv hV v₀ hs.1 n),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
        ((hasDerivAt_exp_neg_mul (eigenval V n) s).mul_const (fourierCoeff V n v₀)).congr_deriv
          (by ring))
        ((by fun_prop : Continuous fun s ↦ -eigenval V n * Real.exp (-eigenval V n * s) *
          fourierCoeff V n v₀).intervalIntegrable 0 t)]
    rw [mul_zero, Real.exp_zero]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht w
    let L₁ : L2UnitInterval →L[ℝ] ℝ := innerSL ℝ (TauCeti.W1p.valueL w)
    have h1 : HasSum (fun n ↦ L₁ ((-eigenval V n * Real.exp (-eigenval V n * t) *
        fourierCoeff V n v₀) • eigenfuncL2 V n)) (L₁ (linearHeatTimeDeriv V v₀ t)) := by
      rw [linearHeatTimeDeriv, ite_eq_left ht.1]
      exact (summable_linearHeatTimeDeriv_terms hV v₀ ht.1).hasSum.map L₁.toAddMonoidHom
        L₁.continuous
    have hs_v' : HasSum (fun n ↦ (-eigenval V n * Real.exp (-eigenval V n * t) *
          fourierCoeff V n v₀) * fourierCoeff V n w)
        ⟪linearHeatTimeDeriv V v₀ t, TauCeti.W1p.value w⟫_ℝ := by
      rw [← TauCeti.W1p.valueL_apply, real_inner_comm]
      refine h1.congr_fun fun n ↦ ?_
      simp only [L₁, map_smul, smul_eq_mul, innerSL_apply_apply, fourierCoeff_def,
        ContinuousLinearMap.comp_apply, fourierCoeffL2_apply]
      congr 1; exact real_inner_comm (TauCeti.W1p.valueL w) (eigenfuncL2 V n)
    let L₂ : H1UnitInterval →L[ℝ] ℝ := schrodingerForm V hV w
    have h2 : HasSum (fun n ↦ L₂ ((Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) •
        eigenfuncH1 V n)) (L₂ (linearHeatFlow V hV t v₀)) :=
      (hasSum_linearHeatFlow hV ht.1.le v₀).map L₂.toAddMonoidHom L₂.continuous
    have hs_form : HasSum (fun n ↦ (Real.exp (-eigenval V n * t) * fourierCoeff V n v₀) *
          (eigenval V n * fourierCoeff V n w))
        (schrodingerForm V hV (linearHeatFlow V hV t v₀) w) := by
      rw [schrodingerForm_symm hV]; refine h2.congr_fun fun n ↦ ?_; dsimp only [L₂]
      rw [map_smul, smul_eq_mul, schrodingerForm_symm hV, schrodingerForm_eigenfuncH1 hV n w,
        ← fourierCoeff_apply]
    exact ((hs_v'.add hs_form).congr_fun fun n ↦ by ring).unique hasSum_zero

end HeatSemigroup

/-! ### 3. Pointwise Classical `C²` Representation and Heat PDE (`t > 0`) -/

section ClassicalHeatEvaluation

private def dIcc (f : ℝ → ℝ) : ℝ → ℝ := derivWithin f (Icc (0 : ℝ) 1)

/-- Pointwise evaluation of the regularizing `L² → H¹` linear heat flow on `[0, 1]`. -/
def linearHeatEvalOfL2 (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    (t x : ℝ) : ℝ := evalH1 (linearHeatFlowOfL2 V hV t u₀) (Set.projIcc 0 1 zero_le_one x)

/-- Pointwise evaluation of the `H¹` linear heat flow on `[0, 1]`. -/
def linearHeatEval (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t x : ℝ) : ℝ := evalH1 (linearHeatFlow V hV t v₀) (Set.projIcc 0 1 zero_le_one x)

/-- For `t > 0`, `linearHeatEval` agrees everywhere with `linearHeatEvalOfL2`. -/
theorem linearHeatEval_eq_linearHeatEvalOfL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    linearHeatEval V hV v₀ t x = linearHeatEvalOfL2 V hV (TauCeti.W1p.value v₀) t x := by
  rw [linearHeatEval, linearHeatEvalOfL2, linearHeatFlow_of_pos hV ht]

private lemma hasSum_evalH1_projIcc (V : ℝ → ℝ) {c : ℕ → ℝ} {v : H1UnitInterval}
    (hv : HasSum (fun n ↦ c n • eigenfuncH1 V n) v) (x : ℝ) :
    HasSum (fun n ↦ c n * eigenfunc V n x) (evalH1 v (Set.projIcc 0 1 zero_le_one x)) := by
  let δ : H1UnitInterval →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (Set.projIcc 0 1 zero_le_one x)).comp evalH1
  have h1 : HasSum (fun n ↦ δ (c n • eigenfuncH1 V n)) (δ v) :=
    hv.map δ.toAddMonoidHom δ.continuous
  refine h1.congr_fun fun n ↦ ?_
  simp only [δ, ContinuousLinearMap.comp_apply, map_smul, ContinuousMap.evalCLM_apply,
    smul_eq_mul, eigenfunc_apply]

/-- Pointwise eigenfunction series expansion for `linearHeatEvalOfL2` (`t > 0`). -/
theorem hasSum_linearHeatEvalOfL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasSum (fun n ↦ Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ * eigenfunc V n x)
      (linearHeatEvalOfL2 V hV u₀ t x) :=
  hasSum_evalH1_projIcc V (hasSum_linearHeatFlowOfL2 hV ht u₀) x

/-- Pointwise eigenfunction series expansion for `linearHeatEval` (`t ≥ 0`). -/
theorem hasSum_linearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasSum (fun n ↦ Real.exp (-eigenval V n * t) * fourierCoeff V n v₀ * eigenfunc V n x)
      (linearHeatEval V hV v₀ t x) :=
  hasSum_evalH1_projIcc V (hasSum_linearHeatFlow hV ht v₀) x

private lemma summable_one_add_eigenval_pow_mul_exp {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (p : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n ↦ (1 + eigenval V n) ^ p * Real.exp (-eigenval V n * t)) := by
  let K : ℝ := (infPot V)⁻¹ + 1
  have hK_nn : 0 ≤ K := by dsimp [K]; have := hV.infPot_pos; positivity
  refine Summable.of_nonneg_of_le (fun n ↦ by have := (eigenval_pos hV n).le; positivity)
    (fun n ↦ ?_)
    ((summable_one_div_eigenval hV).mul_left (K ^ p * ((p + 1).factorial / t ^ (p + 1))))
  have hμ := eigenval_pos hV n
  have h1 : 1 ≤ (infPot V)⁻¹ * eigenval V n := by
    rw [inv_mul_eq_div, one_le_div hV.infPot_pos]; exact infPot_le_eigenval hV n
  have hpow : (1 + eigenval V n) ^ p ≤ K ^ p * (eigenval V n) ^ p :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + eigenval V n ≤ K * eigenval V n)
      p).trans_eq (mul_pow _ _ _)
  have hexp :
      (eigenval V n * t) ^ (p + 1) * Real.exp (-eigenval V n * t) ≤ (p + 1).factorial := by
    have hA := (div_le_iff₀' (by positivity : (0 : ℝ) < (p + 1).factorial)).mp
      (Real.pow_div_factorial_le_exp (eigenval V n * t) (by positivity) (p + 1))
    exact (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one])
  have hμ_exp : (eigenval V n) ^ (p + 1) * Real.exp (-eigenval V n * t) ≤
      (p + 1).factorial / t ^ (p + 1) := by
    rw [mul_pow] at hexp; rw [le_div_iff₀ (pow_pos ht _)]
    exact (by ring : eigenval V n ^ (p + 1) * Real.exp (-eigenval V n * t) * t ^ (p + 1) =
      eigenval V n ^ (p + 1) * t ^ (p + 1) * Real.exp (-eigenval V n * t)).le.trans hexp
  calc (1 + eigenval V n) ^ p * Real.exp (-eigenval V n * t)
      ≤ K ^ p * ((eigenval V n) ^ p * Real.exp (-eigenval V n * t)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = K ^ p * (((eigenval V n) ^ (p + 1) * Real.exp (-eigenval V n * t)) *
          (1 / eigenval V n)) := by rw [pow_succ]; field_simp [hμ.ne']
    _ ≤ (K ^ p * ((p + 1).factorial / t ^ (p + 1))) * (1 / eigenval V n) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_exp (by positivity))
          (pow_nonneg hK_nn p)).trans_eq (by ring)

private lemma abs_eigenfunc_bound {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |eigenfunc V n x| ≤ 2 * (1 + eigenval V n) := by
  have hsq : Real.sqrt (eigenval V n) ≤ 1 + eigenval V n := by
    nlinarith [Real.sqrt_nonneg (eigenval V n), Real.sq_sqrt (eigenval_pos hV n).le]
  linarith [abs_eigenfunc_le hV n hx, hsq, (eigenval_pos hV n).le]

private lemma abs_secondDerivWithin_eigenfunc_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |dIcc (dIcc (eigenfunc V n)) x| ≤ (2 * potConst V) * (1 + eigenval V n) ^ 2 := by
  have hμ := (eigenval_pos hV n).le
  have hV_bd : V x ≤ potConst V := (hV.le_supPot hx).trans (le_max_right 1 _)
  have h1 : 1 ≤ potConst V := one_le_potConst V
  have hV_le : |V x - eigenval V n| ≤ potConst V * (1 + eigenval V n) := by
    rw [abs_le]; constructor <;> nlinarith [hV.nonneg hx]
  rw [show dIcc (dIcc (eigenfunc V n)) x = (V x - eigenval V n) * eigenfunc V n x by
    dsimp only [dIcc]; linarith [secondDerivWithin_eigenfunc_sub_mul_eq hV n hx], abs_mul]
  exact (mul_le_mul hV_le (abs_eigenfunc_bound hV n hx) (abs_nonneg _)
    (mul_nonneg (potConst_pos V).le (by linarith))).trans_eq (by ring)

private lemma norm_heatMode_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    (t : ℝ) (n : ℕ) {φ C : ℝ} {p : ℕ} (hφ : |φ| ≤ C * (1 + eigenval V n) ^ p) :
    ‖Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ * φ‖ ≤
      (‖u₀‖ * C) * ((1 + eigenval V n) ^ p * Real.exp (-eigenval V n * t)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_fourierCoeffL2_le hV n u₀)
    (Real.exp_pos _).le) hφ (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma hasDerivWithinAt_tsum_Icc {f f' : ℕ → ℝ → ℝ} {u u' : ℕ → ℝ}
    (hf_cont : ∀ n, ContinuousOn (f n) (Icc 0 1)) (hf'_cont : ∀ n, ContinuousOn (f' n) (Icc 0 1))
    (hf_deriv : ∀ n, ∀ ξ ∈ Ioo (0 : ℝ) 1, HasDerivAt (f n) (f' n ξ) ξ)
    (hu_sum : Summable u) (hu_bd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖f n x‖ ≤ u n)
    (hu'_sum : Summable u') (hu'_bd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖f' n x‖ ≤ u' n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∑' n, f n y) (∑' n, f' n x) (Icc 0 1) x := by
  have hcont' : ContinuousOn (fun y ↦ ∑' n, f' n y) (Icc 0 1) :=
    continuousOn_tsum hf'_cont hu'_sum hu'_bd
  have hftc : ∀ y ∈ Icc (0 : ℝ) 1,
      (∑' n, f n y) = (∑' n, f n 0) + ∫ ξ in (0 : ℝ)..y, ∑' n, f' n ξ := fun y hy ↦ by
    have hsub : Ioo (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hy.2)
    have hswap : ∫ ξ in (0 : ℝ)..y, (∑' n, f' n ξ) = ∑' n, ∫ ξ in (0 : ℝ)..y, f' n ξ := by
      simp_rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo]
      refine (integral_tsum_of_summable_integral_norm
        (fun n ↦ (hf'_cont n).integrableOn_Icc.mono_set hsub) ?_).symm
      have := isFiniteMeasure_Ioo_local 0 y
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (hu'_sum.mul_left y)
      rw [← (show (∫ _ in Ioo (0 : ℝ) y, u' n) = y * u' n by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hy.1])]
      exact setIntegral_mono_on ((hf'_cont n).norm.integrableOn_Icc.mono_set hsub)
        (integrableOn_const (hs := by simp)) measurableSet_Ioo
        fun ξ hξ ↦ hu'_bd n ξ ⟨hξ.1.le, hξ.2.le.trans hy.2⟩
    rw [hswap]; simp_rw [fun n ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
      ((hf_cont n).mono (Icc_subset_Icc_right hy.2))
      (fun ξ hξ ↦ hf_deriv n ξ ⟨hξ.1, hξ.2.trans_le hy.2⟩)
      (((hf'_cont n).mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)]
    rw [(Summable.of_norm_bounded hu_sum fun n ↦ hu_bd n y hy).tsum_sub
      (Summable.of_norm_bounded hu_sum fun n ↦ hu_bd n 0 (left_mem_Icc.2 zero_le_one))]; ring
  have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right
    ((hcont'.intervalIntegrable_of_Icc zero_le_one).mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2))
    ⟨Icc 0 1, self_mem_nhdsWithin, hcont'.aestronglyMeasurable measurableSet_Icc⟩
    (hcont' x hx)).const_add (∑' n, f n 0)).congr hftc (hftc x hx)

private lemma linearHeatEvalOfL2_deriv_data {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t : ℝ} (ht : 0 < t) :
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun y ↦ linearHeatEvalOfL2 V hV u₀ t y)
      (∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ * dIcc (eigenfunc V n) x)
      (Icc (0 : ℝ) 1) x) ∧
    ContDiffOn ℝ 2 (fun x ↦ linearHeatEvalOfL2 V hV u₀ t x) (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, dIcc (dIcc (fun y ↦ linearHeatEvalOfL2 V hV u₀ t y)) x =
      ∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
        dIcc (dIcc (eigenfunc V n)) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Summable (fun n ↦ Real.exp (-eigenval V n * t) *
      fourierCoeffL2 V n u₀ * dIcc (dIcc (eigenfunc V n)) x)) := by
  have hu0 := fun n x (hx : x ∈ Icc (0 : ℝ) 1) ↦
    norm_heatMode_le hV u₀ t n (φ := eigenfunc V n x) (C := 2 * potConst V) (p := 1) (by
      rw [pow_one]
      exact (abs_eigenfunc_bound hV n hx).trans (mul_le_mul_of_nonneg_right
        (by linarith [one_le_potConst V]) (by have := (eigenval_pos hV n).le; positivity)))
  have hu1 : ∀ n x, x ∈ Icc (0 : ℝ) 1 →
      ‖Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ * dIcc (eigenfunc V n) x‖ ≤
        (‖u₀‖ * (2 * potConst V)) * ((1 + eigenval V n) ^ 1 * Real.exp (-eigenval V n * t)) :=
    fun n x hx ↦ norm_heatMode_le hV u₀ t n (φ := dIcc (eigenfunc V n) x) (by
      rw [pow_one]
      have hμ := (eigenval_pos hV n).le
      have hpos : 0 ≤ potConst V * (1 + eigenval V n) :=
        mul_nonneg (potConst_pos V).le (by linarith)
      exact (abs_derivWithin_eigenfunc_le hV n hx).trans (by linarith))
  have hu2 := fun n x (hx : x ∈ Icc (0 : ℝ) 1) ↦
    norm_heatMode_le hV u₀ t n (abs_secondDerivWithin_eigenfunc_le hV n hx)
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hcd2 : ∀ n, ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (eigenfunc V n) (Icc (0 : ℝ) 1) :=
    fun n ↦ (contDiffOn_eigenfunc hV n).of_le (by norm_num)
  have hc1 := fun n ↦ (contDiffOn_eigenfunc hV n).continuousOn_derivWithin hud (by norm_num)
  have hc2 := fun n ↦
    ((contDiffOn_succ_iff_derivWithin hud).mp (hcd2 n)).2.2.continuousOn_derivWithin hud le_rfl
  have hs1 := (summable_one_add_eigenval_pow_mul_exp hV 1 ht).mul_left (‖u₀‖ * (2 * potConst V))
  have hs2 := (summable_one_add_eigenval_pow_mul_exp hV 2 ht).mul_left (‖u₀‖ * (2 * potConst V))
  have hd0 := fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦
    (hasDerivWithinAt_tsum_Icc (fun n ↦ continuousOn_const.mul (continuousOn_eigenfunc hV n))
      (fun n ↦ continuousOn_const.mul (hc1 n)) (fun n ξ hξ ↦
        (((contDiffOn_eigenfunc hV n).differentiableOn (by norm_num) ξ
          (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds hξ.1 hξ.2)).const_mul _) hs1 hu0 hs1 hu1 hx).congr
      (fun y _ ↦ (hasSum_linearHeatEvalOfL2 hV u₀ ht y).tsum_eq.symm)
      (hasSum_linearHeatEvalOfL2 hV u₀ ht x).tsum_eq.symm
  have hd0_eq : EqOn (dIcc (fun y ↦ linearHeatEvalOfL2 V hV u₀ t y))
      (fun y ↦ ∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
        dIcc (eigenfunc V n) y) (Icc (0 : ℝ) 1) := fun x hx ↦ (hd0 x hx).derivWithin (hud x hx)
  have hd1 := fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦ (hasDerivWithinAt_tsum_Icc
    (fun n ↦ continuousOn_const.mul (hc1 n)) (fun n ↦ continuousOn_const.mul (hc2 n))
    (fun n ξ hξ ↦ ((((contDiffOn_succ_iff_derivWithin hud).mp (hcd2 n)).2.2.differentiableOn
      one_ne_zero ξ (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hξ.1 hξ.2)).const_mul _) hs1 hu1 hs2 hu2 hx).congr hd0_eq (hd0_eq hx)
  refine ⟨hd0, (contDiffOn_succ_iff_derivWithin hud).mpr
      ⟨fun x hx ↦ (hd0 x hx).differentiableWithinAt, fun h ↦ absurd h (by simp),
        (contDiffOn_succ_iff_derivWithin hud).mpr
          ⟨fun x hx ↦ (hd1 x hx).differentiableWithinAt, fun h ↦ absurd h (by simp),
            contDiffOn_zero.mpr ((continuousOn_tsum (fun n ↦ continuousOn_const.mul (hc2 n))
              hs2 hu2).congr fun x hx ↦ (hd1 x hx).derivWithin (hud x hx))⟩⟩,
    fun x hx ↦ (hd1 x hx).derivWithin (hud x hx),
    fun x hx ↦ Summable.of_norm_bounded hs2 fun n ↦ hu2 n x hx⟩

/-- Spatial `ContDiffOn ℝ 2` regularity on `[0, 1]` of `linearHeatEvalOfL2` for `t > 0`. -/
theorem contDiffOn_space_linearHeatEvalOfL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun x ↦ linearHeatEvalOfL2 V hV u₀ t x) (Icc (0 : ℝ) 1) :=
  (linearHeatEvalOfL2_deriv_data hV u₀ ht).2.1

/-- Spatial `ContDiffOn ℝ 2` regularity on `[0, 1]` of `linearHeatEval` for `t > 0`. -/
theorem contDiffOn_space_linearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun x ↦ linearHeatEval V hV v₀ t x) (Icc (0 : ℝ) 1) :=
  (contDiffOn_space_linearHeatEvalOfL2 hV (TauCeti.W1p.value v₀) ht).congr
    fun x _ ↦ linearHeatEval_eq_linearHeatEvalOfL2 hV v₀ ht x

/-- Homogeneous Neumann boundary condition `∂_x v(t, 0) = 0` for `linearHeatEvalOfL2`. -/
theorem derivWithin_linearHeatEvalOfL2_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ linearHeatEvalOfL2 V hV u₀ t x) (Icc (0 : ℝ) 1) 0 = 0 := by
  have hx := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  rw [((linearHeatEvalOfL2_deriv_data hV u₀ ht).1 0 hx).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 hx)]; simp [dIcc, derivWithin_eigenfunc_zero hV]

/-- Homogeneous Neumann boundary condition `∂_x v(t, 1) = 0` for `linearHeatEvalOfL2`. -/
theorem derivWithin_linearHeatEvalOfL2_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ linearHeatEvalOfL2 V hV u₀ t x) (Icc (0 : ℝ) 1) 1 = 0 := by
  have hx := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  rw [((linearHeatEvalOfL2_deriv_data hV u₀ ht).1 1 hx).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 hx)]; simp [dIcc, derivWithin_eigenfunc_one hV]

/-- Homogeneous Neumann boundary condition `∂_x v(t, 0) = 0` for `linearHeatEval`. -/
theorem derivWithin_linearHeatEval_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ linearHeatEval V hV v₀ t x) (Icc (0 : ℝ) 1) 0 = 0 := by
  convert derivWithin_linearHeatEvalOfL2_zero hV (TauCeti.W1p.value v₀) ht using 2
  ext x; exact linearHeatEval_eq_linearHeatEvalOfL2 hV v₀ ht x

/-- Homogeneous Neumann boundary condition `∂_x v(t, 1) = 0` for `linearHeatEval`. -/
theorem derivWithin_linearHeatEval_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ linearHeatEval V hV v₀ t x) (Icc (0 : ℝ) 1) 1 = 0 := by
  convert derivWithin_linearHeatEvalOfL2_one hV (TauCeti.W1p.value v₀) ht using 2
  ext x; exact linearHeatEval_eq_linearHeatEvalOfL2 hV v₀ ht x

/-- Pointwise classical heat PDE `∂_t v = ∂_{xx}^2 v - V v` for `linearHeatEvalOfL2`. -/
theorem hasDerivAt_time_linearHeatEvalOfL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ linearHeatEvalOfL2 V hV u₀ s x)
      (derivWithin (derivWithin (fun y ↦ linearHeatEvalOfL2 V hV u₀ t y) (Icc (0 : ℝ) 1))
        (Icc (0 : ℝ) 1) x - V x * linearHeatEvalOfL2 V hV u₀ t x) t := by
  let g : ℕ → ℝ → ℝ := fun n s ↦
    Real.exp (-eigenval V n * s) * (fourierCoeffL2 V n u₀ * eigenfunc V n x)
  let g' : ℕ → ℝ → ℝ := fun n s ↦
    -eigenval V n * Real.exp (-eigenval V n * s) * (fourierCoeffL2 V n u₀ * eigenfunc V n x)
  let u : ℕ → ℝ := fun n ↦
    (‖u₀‖ * 2) * ((1 + eigenval V n) ^ 2 * Real.exp (-eigenval V n * (t / 2)))
  have hg_deriv : ∀ n s, HasDerivAt (g n) (g' n s) s := fun n s ↦
    (hasDerivAt_exp_neg_mul (eigenval V n) s).mul_const _
  have hg_bd : ∀ n s, s ∈ Ioi (t / 2) → ‖g' n s‖ ≤ u n := fun n s hs ↦ by
    have hμ := eigenval_pos hV n
    rw [Real.norm_eq_abs]; dsimp only [g']
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hμ, abs_of_pos (Real.exp_pos _), abs_mul]
    have hle1 : eigenval V n ≤ 1 + eigenval V n := by linarith
    have hexp_le : Real.exp (-eigenval V n * s) ≤ Real.exp (-eigenval V n * (t / 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_Ioi.mp hs).le (neg_nonpos.mpr hμ.le))
    exact (mul_le_mul (mul_le_mul hle1 hexp_le (Real.exp_pos _).le (by positivity))
      (mul_le_mul (abs_fourierCoeffL2_le hV n u₀) (abs_eigenfunc_bound hV n hx)
        (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
      (by dsimp only [u]; rw [pow_two]; ring)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected
    ((summable_one_add_eigenval_pow_mul_exp hV 2 (half_pos ht)).mul_left _) isOpen_Ioi
    isPreconnected_Ioi (fun n s _ ↦ hg_deriv n s) hg_bd (show t / 2 < t by linarith)
    ((hasSum_linearHeatEvalOfL2 hV u₀ ht x).summable.congr fun n ↦ by dsimp only [g]; ring)
    (show t / 2 < t by linarith)
  have hev : (fun s ↦ ∑' n, g n s) =ᶠ[𝓝 t] fun s ↦ linearHeatEvalOfL2 V hV u₀ s x :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
      (tsum_congr fun n ↦ by dsimp only [g]; ring).trans
        (hasSum_linearHeatEvalOfL2 hV u₀ hs x).tsum_eq
  have hderiv_eq := htsum_deriv.congr_of_eventuallyEq hev.symm
  obtain ⟨_, _, h2, hs2⟩ := linearHeatEvalOfL2_deriv_data hV u₀ ht
  have hrhs : dIcc (dIcc (fun y ↦ linearHeatEvalOfL2 V hV u₀ t y)) x -
      V x * linearHeatEvalOfL2 V hV u₀ t x = ∑' n, g' n t := by
    rw [h2 x hx, ← (hasSum_linearHeatEvalOfL2 hV u₀ ht x).tsum_eq, ← tsum_mul_left,
      ← (hs2 x hx).tsum_sub ((hasSum_linearHeatEvalOfL2 hV u₀ ht x).summable.mul_left (V x))]
    refine tsum_congr fun n ↦ ?_; dsimp only [g', dIcc]
    calc _ = Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
            (derivWithin (derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x -
              V x * eigenfunc V n x) := by ring
      _ = _ := by rw [secondDerivWithin_eigenfunc_sub_mul_eq hV n hx]; ring
  change HasDerivAt _ (dIcc (dIcc (fun y ↦ linearHeatEvalOfL2 V hV u₀ t y)) x -
    V x * linearHeatEvalOfL2 V hV u₀ t x) t
  rwa [hrhs]

/-- Pointwise classical heat PDE `∂_t v = ∂_{xx}^2 v - V v` for `linearHeatEval`. -/
theorem hasDerivAt_time_linearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ linearHeatEval V hV v₀ s x)
      (derivWithin (derivWithin (fun y ↦ linearHeatEval V hV v₀ t y) (Icc (0 : ℝ) 1))
        (Icc (0 : ℝ) 1) x - V x * linearHeatEval V hV v₀ t x) t := by
  have hev : (fun s ↦ linearHeatEvalOfL2 V hV (TauCeti.W1p.value v₀) s x) =ᶠ[𝓝 t]
      fun s ↦ linearHeatEval V hV v₀ s x :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
      (linearHeatEval_eq_linearHeatEvalOfL2 hV v₀ hs x).symm
  have h0 := (hasDerivAt_time_linearHeatEvalOfL2 hV (TauCeti.W1p.value v₀) ht
    hx).congr_of_eventuallyEq hev.symm
  have hspatial : (fun y ↦ linearHeatEvalOfL2 V hV (TauCeti.W1p.value v₀) t y) =
      fun y ↦ linearHeatEval V hV v₀ t y :=
    funext fun y ↦ (linearHeatEval_eq_linearHeatEvalOfL2 hV v₀ ht y).symm
  rwa [hspatial, ← linearHeatEval_eq_linearHeatEvalOfL2 hV v₀ ht x] at h0

end ClassicalHeatEvaluation

/-! ### 4. Linear Heat Koopman Flow on `C(H¹(0, 1), ℝ)` -/

section LinearHeatKoopman

/-- Linear heat Koopman operator `𝒦^t_ℋ` on `C(H¹(0, 1), ℝ)`. -/
def linearHeatKoopmanH1 (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ : C(H1UnitInterval, ℝ)) : C(H1UnitInterval, ℝ) :=
  ϕ.comp (ContinuousMap.ofClass (linearHeatFlow V hV t))

/-- Evaluation formula for `linearHeatKoopmanH1`. -/
theorem linearHeatKoopmanH1_apply {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ : C(H1UnitInterval, ℝ)) (v₀ : H1UnitInterval) :
    linearHeatKoopmanH1 V hV t ϕ v₀ = ϕ (linearHeatFlow V hV t v₀) := by
  rw [linearHeatKoopmanH1]; rfl

/-- Additivity of `linearHeatKoopmanH1`. -/
theorem linearHeatKoopmanH1_add {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ₁ ϕ₂ : C(H1UnitInterval, ℝ)) : linearHeatKoopmanH1 V hV t (ϕ₁ + ϕ₂) =
      linearHeatKoopmanH1 V hV t ϕ₁ + linearHeatKoopmanH1 V hV t ϕ₂ := by
  ext v₀; simp [linearHeatKoopmanH1_apply]

/-- Homogeneity of `linearHeatKoopmanH1`. -/
theorem linearHeatKoopmanH1_smul {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (t : ℝ) (r : ℝ)
    (ϕ : C(H1UnitInterval, ℝ)) :
    linearHeatKoopmanH1 V hV t (r • ϕ) = r • linearHeatKoopmanH1 V hV t ϕ := by
  ext v₀; simp [linearHeatKoopmanH1_apply]

/-- Multiplicativity of `linearHeatKoopmanH1`. -/
theorem linearHeatKoopmanH1_mul {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ₁ ϕ₂ : C(H1UnitInterval, ℝ)) : linearHeatKoopmanH1 V hV t (ϕ₁ * ϕ₂) =
      linearHeatKoopmanH1 V hV t ϕ₁ * linearHeatKoopmanH1 V hV t ϕ₂ := by
  ext v₀; simp [linearHeatKoopmanH1_apply]

/-- Preservation of `1` by `linearHeatKoopmanH1`. -/
theorem linearHeatKoopmanH1_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (t : ℝ) :
    linearHeatKoopmanH1 V hV t 1 = 1 := by
  ext v₀; simp [linearHeatKoopmanH1_apply]

/-- Initial identity `𝒦⁰_ℋ ϕ = ϕ`. -/
theorem linearHeatKoopmanH1_zero_time {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (ϕ : C(H1UnitInterval, ℝ)) : linearHeatKoopmanH1 V hV 0 ϕ = ϕ := by
  ext v₀; simp [linearHeatKoopmanH1_apply, linearHeatFlow_zero]

/-- Semigroup law `𝒦^{t+s}_ℋ ϕ = 𝒦^s_ℋ (𝒦^t_ℋ ϕ)` for `t, s ≥ 0`. -/
theorem linearHeatKoopmanH1_time_add {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (ϕ : C(H1UnitInterval, ℝ)) :
    linearHeatKoopmanH1 V hV (t + s) ϕ =
      linearHeatKoopmanH1 V hV s (linearHeatKoopmanH1 V hV t ϕ) := by
  ext v₀; simp [linearHeatKoopmanH1_apply, linearHeatFlow_add hV ht hs]

/-- Eigenvalue relation `𝒦^t_ℋ c_n = e^{-μ_n t} c_n` (`t ≥ 0`). -/
theorem linearHeatKoopmanH1_fourierCoeff {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) :
    linearHeatKoopmanH1 V hV t (ContinuousMap.ofClass (fourierCoeff V n)) =
      Real.exp (-eigenval V n * t) • ContinuousMap.ofClass (fourierCoeff V n) := by
  ext v₀; simp [linearHeatKoopmanH1_apply, fourierCoeff_linearHeatFlow hV ht v₀ n]

/-- Product eigen-observable `σ_ν(v) = c_{q₀}(v) ∏_{i=1}^m c_{q_i}(v)` on `H¹(0, 1)`. -/
def linearHeatProductObs (V : ℝ → ℝ) (ν : KoopmanIndex) : C(H1UnitInterval, ℝ) :=
  ContinuousMap.ofClass (fourierCoeff V ν.q₀) *
    ∏ i : Fin ν.m, ContinuousMap.ofClass (fourierCoeff V (ν.tail i : ℕ))

@[simp, grind =]
theorem linearHeatProductObs_apply (V : ℝ → ℝ) (ν : KoopmanIndex) (v : H1UnitInterval) :
    linearHeatProductObs V ν v =
      fourierCoeff V ν.q₀ v * ∏ i : Fin ν.m, fourierCoeff V (ν.tail i : ℕ) v := by
  rw [linearHeatProductObs, ContinuousMap.mul_apply, ContinuousMap.coe_ofClass,
    ContinuousMap.prod_apply]; rfl

/-- Linear heat Koopman exponent `μ_{q₀} + ∑_{i=1}^m μ_{q_i}` indexed by `KoopmanIndex`. -/
def linearHeatEigenSum (V : ℝ → ℝ) (ν : KoopmanIndex) : ℝ :=
  eigenval V ν.q₀ + ∑ i : Fin ν.m, eigenval V (ν.tail i : ℕ)

/-- Shifted Koopman eigenvalue `λ_ν = (μ_{q₀} - μ₀) + ∑_{i=1}^m (μ_{q_i} - μ₀)`. -/
def koopmanEigenval (V : ℝ → ℝ) (ν : KoopmanIndex) : ℝ :=
  (eigenval V ν.q₀ - eigenval V 0) + ∑ i : Fin ν.m, (eigenval V (ν.tail i : ℕ) - eigenval V 0)

/-- Relation between `linearHeatEigenSum` and `koopmanEigenval`. -/
theorem linearHeatEigenSum_eq_koopmanEigenval_add (V : ℝ → ℝ) (ν : KoopmanIndex) :
    linearHeatEigenSum V ν = koopmanEigenval V ν + ((ν.m : ℝ) + 1) * eigenval V 0 := by
  rw [linearHeatEigenSum, koopmanEigenval, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Product eigen-observable relation `𝒦^t_ℋ σ_ν = e^{-λ_ν^ℋ t} σ_ν` (`t ≥ 0`). -/
theorem linearHeatKoopmanH1_linearHeatProductObs {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) (ν : KoopmanIndex) :
    linearHeatKoopmanH1 V hV t (linearHeatProductObs V ν) =
      Real.exp (-linearHeatEigenSum V ν * t) • linearHeatProductObs V ν := by
  ext v₀
  simp only [linearHeatKoopmanH1_apply, ContinuousMap.smul_apply, smul_eq_mul,
    linearHeatProductObs_apply, fourierCoeff_linearHeatFlow hV ht v₀, Finset.prod_mul_distrib,
    ← Real.exp_sum, linearHeatEigenSum, neg_add, add_mul, Real.exp_add]
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring

end LinearHeatKoopman

end Papers.arxiv_2110_11119
