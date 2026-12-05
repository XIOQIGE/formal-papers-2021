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

public import Papers.arxiv_2105_07478.Defs
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Semigroup Generation, Integrated Semigroup, and Equilibria for Gurtin-MacCamy Dynamics

Proves density of `D(A)` in `X₀`, the `C₀`-semigroup `T_{A₀}(t)` and generator `A₀`, the integrated
semigroup `S_A(t)` and generator identity, `C²`/Lipschitz regularity of `H`, stationary equilibria,
and Fréchet differentiability of `H` at `v̄_ν` (`arXiv:2105.07478`).
-/

public section
namespace Papers.arxiv_2105_07478
open MeasureTheory Set Filter Topology TauCeti.W1p TauCeti.Semigroups
open scoped ENNReal NNReal Real

private local instance instCompleteStateZero : CompleteSpace StateSpaceZero :=
  isClosed_stateSpaceZeroSubmodule.isComplete.completeSpace_coe
private noncomputable abbrev μ₀ := halfLineMeasure
private noncomputable abbrev X₀ := stateSpaceZeroSubmodule
private noncomputable abbrev eLp := stateSpaceZeroEquivLp
private noncomputable abbrev toX := ageSobolevToStateCLM
private noncomputable abbrev eqDom := ageSobolevEquivDomain
private noncomputable abbrev L1 := Lp ℝ 1 μ₀
private noncomputable abbrev lp (a : ℝ) (ψ : L1) : StateSpace := WithLp.toLp 1 (a, ψ)
private noncomputable abbrev toNN := Real.toNNReal
private noncomputable abbrev resHL : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] L1 :=
  LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (halfLineOpens : Set ℝ)
private lemma μ₀_eq : μ₀ = volume.restrict (Ioi (0 : ℝ)) := rfl
private lemma coeFn_resHL (u : Lp ℝ 1 (volume : Measure ℝ)) : (resHL u : ℝ → ℝ) =ᵐ[μ₀] u :=
  LpToLpRestrictCLM_coeFn ℝ (halfLineOpens : Set ℝ) u
private lemma exp_abs (m : ℝ) {a R : ℝ} (ha : 0 ≤ a) (hR : a ≤ R) :
    Real.exp (-m * a) ≤ Real.exp (|m| * R) := Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
  rw [abs_mul, _root_.abs_neg, abs_of_nonneg ha]; gcongr
private lemma x_ext {x y : StateSpace} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.equiv 1 _).injective (Prod.ext h1 h2)
private lemma ageOp_eqDom {m : ℝ} {x : StateSpace} {hx : x ∈ (ageOperator m).domain}
    {ψ : AgeSobolev} (hψ : x = toX ψ) :
    ageOperator m ⟨x, hx⟩ = lp (-ageEval ψ 0) (-gradient ψ - m • value ψ) := by
  rw [show (⟨x, hx⟩ : (ageOperator m).domain) = eqDom ψ from Subtype.ext (hψ.trans (by simp)),
    ageOperator_apply_equiv]
private noncomputable def extZ : L1 →ₗᵢ[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ)))).toLinearIsometry
    |>.comp (TauCeti.extendByZeroLpₗᵢ ℝ volume (s := (halfLineOpens : Set ℝ))
      measurableSet_Ioi.nullMeasurableSet (subset_univ _))
private lemma coeFn_extZ (ψ : L1) : (extZ ψ : ℝ → ℝ) =ᵐ[volume] (Ioi 0).indicator ψ :=
  ((ae_restrict_iff' MeasurableSet.univ).mp
    (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) (s := (halfLineOpens : Set ℝ)) (t := univ)
      measurableSet_Ioi.nullMeasurableSet (subset_univ _) ψ)).mono fun x h ↦
    (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ)
      (Measure.restrict_univ (μ := (volume : Measure ℝ))) _ x).trans (h (mem_univ x))
private lemma exists_ind_rep (u : L1) : ∃ u₀ : ℝ → ℝ, Measurable u₀ ∧ (∀ x ≤ 0, u₀ x = 0) ∧
    (u : ℝ → ℝ) =ᵐ[μ₀] u₀ ∧ Integrable u₀ volume := by
  let u₀ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator ((Lp.memLp u).aestronglyMeasurable.mk u)
  have hu : (u : ℝ → ℝ) =ᵐ[μ₀] u₀ := by
    filter_upwards [(Lp.memLp u).aestronglyMeasurable.ae_eq_mk,
      μ₀_eq.symm ▸ ae_restrict_mem measurableSet_Ioi] with a h1 h0; simp [u₀, h1, h0]
  have hu_ext : (extZ u : ℝ → ℝ) =ᵐ[volume] u₀ := by
    filter_upwards [coeFn_extZ u, (ae_restrict_iff' measurableSet_Ioi).mp
      (show (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u₀ by simpa [μ₀_eq] using hu)] with a h1 h2
    rw [h1]; by_cases ha0 : a ∈ Ioi (0 : ℝ) <;> simp [u₀, ha0, h2]
  exact ⟨u₀, (Lp.memLp u).aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
    measurableSet_Ioi, fun x hx ↦ indicator_of_notMem (not_lt.mpr hx) _, hu,
    (memLp_one_iff_integrable.mp (Lp.memLp _)).congr hu_ext⟩
private lemma memLp_Ioc (f g : ℝ → ℝ) (r : ℝ) (hg : Continuous g)
    (heq : ∀ a > 0, f a = if a ≤ r then g a else 0) : MemLp f 1 μ₀ := by
  rw [μ₀_eq, memLp_one_iff_integrable]
  exact ((((hg.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := r))).mono_set
    Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).integrableOn).congr_fun
    (fun a ha ↦ by rw [heq a ha]; by_cases har : a ≤ r <;>
      simp [har, show a ∈ Ioc 0 r ↔ a ≤ r from ⟨fun h ↦ h.2, fun h ↦ ⟨ha, h⟩⟩]) measurableSet_Ioi
private lemma memLp_iiv {g : ℝ → ℝ} (hg : MemLp g 1 μ₀) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable g volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <|
  (memLp_one_iff_integrable.mp hg).mono_measure <| μ₀_eq ▸ Measure.restrict_mono
    (fun _ (h : _ ∈ Ioc a b) ↦ ha.trans_lt h.1) le_rfl

/-- Every element of `D(A)` lies in `X₀`. -/
theorem ageOperatorDomain_le_stateSpaceZeroSubmodule :
    ageOperatorDomain ≤ stateSpaceZeroSubmodule := by
  rintro x hx; obtain ⟨ψ, rfl⟩ := mem_ageOperatorDomain_iff.mp hx
  exact mem_stateSpaceZeroSubmodule_iff.mpr rfl
private lemma denseRange_value : DenseRange (value : AgeSobolev → L1) := by
  rw [Metric.denseRange_iff]; intro u ε hε
  obtain ⟨g, hgs, hgc, hgu⟩ :=
    (Lp.memLp (extZ u)).exist_eLpNorm_sub_le (by simp) le_rfl (half_pos hε)
  have hgl : MemLp g 1 μ₀ := hgc.continuous.memLp_of_hasCompactSupport hgs
  have hg'l : MemLp (deriv g) 1 μ₀ :=
    (hgc.continuous_deriv (by simp)).memLp_of_hasCompactSupport hgs.deriv
  have hftc : ∀ a b, 0 ≤ a → a ≤ b → g b - g a = ∫ t in a..b, deriv g t := fun a b _ _ ↦
    (intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hgc.differentiable (by simp) t)
      ((hgc.continuous_deriv (by simp)).intervalIntegrable a b)).symm
  let ψ : AgeSobolev := ageSobolevOfFTC hgc.continuous.continuousOn hgl hg'l hftc
  have hdiff : (u : ℝ → ℝ) - value ψ =ᵐ[μ₀] fun a ↦ extZ u a - g a := by
    filter_upwards [μ₀_eq.symm ▸ ae_restrict_of_ae (coeFn_extZ u),
      μ₀_eq.symm ▸ ae_restrict_mem measurableSet_Ioi,
      value_ageSobolevOfFTC_ae hgc.continuous.continuousOn hgl hg'l hftc] with a ha ha0 hv
    rw [Pi.sub_apply, hv, ha, indicator_of_mem ha0]
  refine ⟨ψ, ?_⟩; rw [Lp.dist_def, eLpNorm_congr_ae hdiff]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hgu)).trans_lt (half_lt_self hε)

/-- The topological closure of `D(A)` as a submodule of `X` equals `X₀`. -/
theorem topologicalClosure_ageOperatorDomain_eq :
    ageOperatorDomain.topologicalClosure = stateSpaceZeroSubmodule := by
  refine le_antisymm (ageOperatorDomain.topologicalClosure_minimal
    ageOperatorDomain_le_stateSpaceZeroSubmodule isClosed_stateSpaceZeroSubmodule) fun x hx ↦ ?_
  change x ∈ (ageOperatorDomain.topologicalClosure : Set StateSpace)
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp denseRange_value x.snd ε hε
  exact ⟨toX ψ, ⟨ψ, rfl⟩, by
    simpa [dist_eq_norm, stateSpace_norm_eq, mem_stateSpaceZeroSubmodule_iff.mp hx] using hψ⟩

/-- Set-level closure identity `closure D(A) = X₀` in `X`. -/
theorem closure_ageOperatorDomain_eq :
    closure (ageOperatorDomain : Set StateSpace) = (stateSpaceZeroSubmodule : Set StateSpace) := by
  rw [← Submodule.topologicalClosure_coe, topologicalClosure_ageOperatorDomain_eq]

/-- Domain `D(A₀) = {v ∈ X₀ : v ∈ D(A) ∧ A v ∈ X₀}` of the part of `A` in `X₀`. -/
noncomputable def ageOperatorPartDomain (m : ℝ) : Submodule ℝ StateSpaceZero where
  carrier := {v : StateSpaceZero |
    ∃ h : (v : StateSpace) ∈ (ageOperator m).domain, ageOperator m ⟨(v : StateSpace), h⟩ ∈ X₀}
  zero_mem' := ⟨(ageOperator m).domain.zero_mem, by
    rw [show (⟨((0 : StateSpaceZero) : StateSpace), (ageOperator m).domain.zero_mem⟩ :
      (ageOperator m).domain) = 0 from rfl, (ageOperator m).map_zero]; exact X₀.zero_mem⟩
  add_mem' := fun {v₁ v₂} ⟨h₁, hv₁⟩ ⟨h₂, hv₂⟩ ↦ ⟨(ageOperator m).domain.add_mem h₁ h₂,
    (ageOperator m).map_add ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ ▸ X₀.add_mem hv₁ hv₂⟩
  smul_mem' := fun c {v} ⟨h, hv⟩ ↦ ⟨(ageOperator m).domain.smul_mem c h,
    (ageOperator m).map_smul c ⟨v, h⟩ ▸ X₀.smul_mem c hv⟩

/-- Membership in `D(A₀)` is equivalent to belonging to `{0} × W^{1,1}` with zero trace at `0`. -/
theorem mem_ageOperatorPartDomain_iff {m : ℝ} {v : StateSpaceZero} : v ∈ ageOperatorPartDomain m ↔
    ∃ ψ : AgeSobolev, ageEval ψ 0 = 0 ∧ (v : StateSpace) = ageSobolevToStateCLM ψ := by
  refine ⟨fun ⟨hdom, hmem⟩ ↦ ?_, fun ⟨ψ, hψ0, hv⟩ ↦ ?_⟩
  · rcases mem_ageOperatorDomain_iff.mp hdom with ⟨ψ, hψ⟩
    refine ⟨ψ, ?_, hψ.symm.trans (ageSobolevToStateCLM_apply ψ).symm⟩
    rw [ageOp_eqDom (hψ.symm.trans (ageSobolevToStateCLM_apply ψ).symm),
      mem_stateSpaceZeroSubmodule_iff] at hmem; exact neg_eq_zero.mp hmem
  · exact ⟨hv ▸ ⟨ψ, rfl⟩, by rw [ageOp_eqDom hv, mem_stateSpaceZeroSubmodule_iff]; simp [hψ0]⟩
private noncomputable abbrev memA0 := @mem_ageOperatorPartDomain_iff

/-- The part `A₀ : D(A₀) ⊂ X₀ → X₀` of the age operator `A` in `X₀`. -/
noncomputable def ageOperatorPart (m : ℝ) : StateSpaceZero →ₗ.[ℝ] StateSpaceZero where
  domain := ageOperatorPartDomain m
  toFun := { toFun := fun v ↦ ⟨ageOperator m ⟨(v.1 : StateSpace), v.2.choose⟩, v.2.choose_spec⟩
             map_add' := fun v₁ v₂ ↦ Subtype.ext <|
               (ageOperator m).map_add ⟨v₁.1, v₁.2.choose⟩ ⟨v₂.1, v₂.2.choose⟩
             map_smul' := fun c v ↦ Subtype.ext <| (ageOperator m).map_smul c ⟨v.1, v.2.choose⟩ }

@[simp] theorem ageOperatorPart_domain (m : ℝ) :
    (ageOperatorPart m).domain = ageOperatorPartDomain m := by rfl

/-- Coercion of `A₀ v` to `X` agrees with `A v`. -/
theorem coe_ageOperatorPart_apply (m : ℝ) (v : (ageOperatorPart m).domain)
    (hv : ((v : StateSpaceZero) : StateSpace) ∈ (ageOperator m).domain) :
    (ageOperatorPart m v : StateSpace) = ageOperator m ⟨(v : StateSpace), hv⟩ := by rfl
private lemma tr_extZ_ae (t : ℝ) (ψ : L1) : (Measure.translateLp volume 1 (-t) (extZ ψ) : ℝ → ℝ)
    =ᵐ[volume] fun a ↦ (Ioi (0 : ℝ)).indicator (ψ : ℝ → ℝ) (a - t) :=
  (Measure.coeFn_translateLp (mu := volume) (p := 1) (-t) _).trans <|
    ((measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_extZ ψ)).trans (.of_eq (by ext a; simp [sub_eq_add_neg]))
private lemma extZ_resHL_eq {u : Lp ℝ 1 (volume : Measure ℝ)}
    (hu : ∀ᵐ a ∂volume, a ≤ 0 → u a = 0) : extZ (resHL u) = u := by
  apply Lp.ext; filter_upwards [coeFn_extZ (resHL u),
    (ae_restrict_iff' measurableSet_Ioi).mp (coeFn_resHL u), hu] with a h1 h2 h3
  rw [h1]; by_cases ha0 : 0 < a; · simp [ha0, h2 ha0]
  · simp [ha0, h3 (not_lt.mp ha0)]

/-- Age-shift semigroup operator `T̂_{A₀}(t)` on `L¹((0, ∞), ℝ)`. -/
noncomputable def ageShiftLpCLM (m : ℝ) (t : ℝ≥0) :
    Lp ℝ 1 halfLineMeasure →L[ℝ] Lp ℝ 1 halfLineMeasure :=
  Real.exp (-m * (t : ℝ)) • resHL.comp
    (((Measure.translateLp volume 1 (-(t : ℝ))).toLinearIsometry.toContinuousLinearMap).comp
      extZ.toContinuousLinearMap)

/-- Pointwise almost-everywhere formula for `ageShiftLpCLM`. -/
theorem ageShiftLpCLM_coeFn_ae (m : ℝ) (t : ℝ≥0) (ψ : Lp ℝ 1 halfLineMeasure) :
    (ageShiftLpCLM m t ψ : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun a ↦ if (t : ℝ) ≤ a then Real.exp (-m * (t : ℝ)) * ψ (a - t) else 0 := by
  let u := Measure.translateLp volume 1 (-(t : ℝ)) (extZ ψ)
  filter_upwards [Lp.coeFn_smul (Real.exp (-m * (t : ℝ))) (resHL u), coeFn_resHL u,
    μ₀_eq.symm ▸ ae_restrict_of_ae (tr_extZ_ae t ψ),
    μ₀_eq.symm ▸ ae_restrict_of_ae (volume.ae_ne (t : ℝ))] with a h1 h2 h3 hat
  change (Real.exp (-m * (t : ℝ)) • resHL u : L1) a = _
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
  by_cases hta : (t : ℝ) ≤ a; · simp [hta, sub_pos.mpr (lt_of_le_of_ne hta hat.symm)]
  · simp [hta, show ¬(0 < a - (t : ℝ)) by linarith]

@[simp] theorem ageShiftLpCLM_zero (m : ℝ) :
    ageShiftLpCLM m 0 = ContinuousLinearMap.id ℝ (Lp ℝ 1 halfLineMeasure) := by
  ext ψ : 1; apply Lp.ext; filter_upwards [ageShiftLpCLM_coeFn_ae m 0 ψ,
    μ₀_eq.symm ▸ ae_restrict_mem measurableSet_Ioi] with a ha ha0
  rw [ha, ite_eq_left_iff.mpr fun h ↦ absurd ha0.le (by simpa using h)]; simp

/-- Semigroup composition law `T̂_{A₀}(s + t) = T̂_{A₀}(s) ∘ T̂_{A₀}(t)` for `s, t ≥ 0`. -/
theorem ageShiftLpCLM_add (m : ℝ) (s t : ℝ≥0) :
    ageShiftLpCLM m (s + t) = (ageShiftLpCLM m s).comp (ageShiftLpCLM m t) := by
  ext ψ : 1
  have hut : ∀ᵐ a ∂volume, a ≤ 0 → Measure.translateLp volume 1 (-(t : ℝ)) (extZ ψ) a = 0 :=
    (tr_extZ_ae t ψ).mono fun a ha ha0 ↦
      ha.trans (indicator_of_notMem (by simp; linarith [t.coe_nonneg]) _)
  rw [ageShiftLpCLM, ageShiftLpCLM, ageShiftLpCLM]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul, ← Real.exp_add]
  congr 1; · congr 1; push_cast; ring
  · change resHL (Measure.translateLp volume 1 (-((s + t : ℝ≥0) : ℝ)) (extZ ψ)) =
      resHL (Measure.translateLp volume 1 (-(s : ℝ))
        (extZ (resHL (Measure.translateLp volume 1 (-(t : ℝ)) (extZ ψ)))))
    rw [extZ_resHL_eq hut, NNReal.coe_add, show -((s : ℝ) + t) = -s + -t by ring,
      Measure.translateLp_add]
    simp [LinearIsometryEquiv.trans_apply]

/-- Exact `L¹` norm identity `‖T̂_{A₀}(t) ψ‖ = e^{-m t} ‖ψ‖` for `t ≥ 0`. -/
theorem norm_ageShiftLpCLM_apply (m : ℝ) (t : ℝ≥0) (ψ : Lp ℝ 1 halfLineMeasure) :
    ‖ageShiftLpCLM m t ψ‖ = Real.exp (-m * (t : ℝ)) * ‖ψ‖ := by
  let ut := Measure.translateLp volume 1 (-(t : ℝ)) (extZ ψ)
  have hut : ∀ᵐ a ∂volume, a ≤ 0 → ut a = 0 := (tr_extZ_ae t ψ).mono fun a ha ha0 ↦
    ha.trans (indicator_of_notMem (by simp; linarith [t.coe_nonneg]) _)
  change ‖Real.exp (-m * (t : ℝ)) • resHL ut‖ = _
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← extZ.norm_map (resHL ut),
    extZ_resHL_eq hut, (Measure.translateLp volume 1 (-(t : ℝ))).norm_map, extZ.norm_map]
private noncomputable abbrev T0 := ageShiftLpCLM
private lemma cont_ageShift (m : ℝ) (ψ : L1) : Continuous (fun t : ℝ≥0 ↦ T0 m t ψ) :=
  (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
    (resHL.continuous.comp ((Measure.continuous_translateLp (by simp) (extZ ψ)).comp
      NNReal.continuous_coe.neg))

/-- Strong continuity of `T̂_{A₀}(t)` as `t → 0` in `ℝ≥0`. -/
theorem tendsto_ageShiftLpCLM_zero (m : ℝ) (ψ : Lp ℝ 1 halfLineMeasure) :
    Tendsto (fun t : ℝ≥0 ↦ ageShiftLpCLM m t ψ) (𝓝 0) (𝓝 ψ) := by
  simpa [ageShiftLpCLM_zero] using ((cont_ageShift m ψ).continuousAt (x := 0)).tendsto
private noncomputable def shiftSemigroup (m : ℝ) : StronglyContinuousSemigroup L1 :=
  ⟨fun t ↦ T0 m t, ageShiftLpCLM_zero m, fun s t ↦ ageShiftLpCLM_add m s t,
    fun ψ ↦ (cont_ageShift m ψ).continuousAt⟩

/-- The strongly continuous semigroup `T_{A₀}(t)` on `X₀ = {0} × L¹((0, ∞), ℝ)`. -/
noncomputable def ageSemigroup (m : ℝ) : StronglyContinuousSemigroup StateSpaceZero :=
  (shiftSemigroup m).similar stateSpaceZeroEquivLp.symm.toContinuousLinearEquiv
private noncomputable abbrev TS := ageSemigroup

/-- Second-component formula `(T_{A₀}(t) v).2 = T̂_{A₀}(t) v.2` for `v ∈ X₀`. -/
@[simp] theorem ageSemigroup_apply_snd (m : ℝ) (t : ℝ≥0) (v : StateSpaceZero) :
    (ageSemigroup m t v : StateSpace).snd = ageShiftLpCLM m t (v : StateSpace).snd := by
  rw [ageSemigroup, StronglyContinuousSemigroup.similar_apply_apply]
  change (eLp.symm (T0 m t (eLp v)) : StateSpace).snd = _; simp

/-- Exponential operator-norm bound `‖T_{A₀}(t)‖ ≤ e^{-m t}` for all `t ≥ 0`. -/
theorem norm_ageSemigroup_le (m : ℝ) (t : ℝ≥0) : ‖ageSemigroup m t‖ ≤ Real.exp (-m * (t : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  rw [ageSemigroup, StronglyContinuousSemigroup.similar_apply_apply]
  change ‖eLp.symm (T0 m t (eLp v))‖ ≤ _
  rw [eLp.symm.norm_map, norm_ageShiftLpCLM_apply, eLp.norm_map]
private lemma hb_ageSemigroup (m : ℝ) : (TS m).HasGrowthBound (-m) 1 :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun s hs ↦ by
    rw [one_mul, StronglyContinuousSemigroup.realOperator_def]
    simpa [Real.coe_toNNReal s hs] using norm_ageSemigroup_le m (toNN s)
private lemma shift0_ae {u : L1} {f : ℝ → ℝ} (hf : (extZ u : ℝ → ℝ) =ᵐ[volume] f) (r : ℝ≥0) :
    (T0 0 r u : ℝ → ℝ) =ᵐ[μ₀] fun a ↦ f (a - r) := by
  rw [show T0 0 r u = resHL (Measure.translateLp volume 1 (-(r : ℝ)) (extZ u)) by
    simp [ageShiftLpCLM]]
  exact (coeFn_resHL _).trans <| ae_restrict_of_ae <| (Measure.coeFn_translateLp (mu := volume)
    (p := 1) (-(r : ℝ)) _).trans <| ((measurePreserving_add_right volume
      (-(r : ℝ))).quasiMeasurePreserving.ae_eq_comp hf).trans
    (.of_eq (by ext a; simp [sub_eq_add_neg]))
private lemma tendsto_shift0_quot {ψ : AgeSobolev} (hψ0 : ageEval ψ 0 = 0) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (T0 0 (toNN t) (value ψ) - value ψ))
      (𝓝[>] 0) (𝓝 (-gradient ψ)) := by
  let G : L1 := gradient ψ; obtain ⟨g₀, hg₀m, hg₀n, hG, hg₀i⟩ := exists_ind_rep G
  have heval : ∀ x : ℝ, ageEval ψ x = ∫ s in (0 : ℝ)..x, g₀ s := fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · have hs := ageEval_sub_eq_integral_gradient ψ le_rfl hx
      rw [hψ0, sub_zero, intervalIntegral.integral_of_le hx] at hs
      rw [hs, intervalIntegral.integral_of_le hx]; exact setIntegral_congr_ae measurableSet_Ioc
        (((ae_restrict_iff' measurableSet_Ioi).mp hG).mono fun s hs h ↦ hs h.1)
    · rw [ageEval_of_neg ψ hx, intervalIntegral.integral_symm, intervalIntegral.integral_of_le
        hx.le, setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ∈ Ioc x 0) ↦ hg₀n s hs.2,
        neg_zero]
  have hval_ext : (extZ (value ψ) : ℝ → ℝ) =ᵐ[volume] ageEval ψ := by
    filter_upwards [coeFn_extZ (value ψ),
      (ae_restrict_iff' measurableSet_Ioi).mp (value_ae_eq_ageEval ψ)] with a h1 h2
    rw [h1]; by_cases ha0 : a ∈ Ioi (0 : ℝ); · rw [indicator_of_mem ha0, h2 ha0]
    · rw [indicator_of_notMem ha0]; rcases (not_lt.mp ha0).eq_or_lt with rfl | hlt
      · exact hψ0.symm
      · exact (ageEval_of_neg ψ hlt).symm
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp
    (hg₀i.tendsto_integral_norm_translate_sub (c := id) (b := 0) tendsto_id) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t (ht0 : 0 < t) hdist_t ↦ ?_⟩
  have htδ : t < δ := by rwa [Real.dist_0_eq_abs, abs_of_pos ht0] at hdist_t
  rw [dist_eq_norm, Lp.norm_def]
  have hquot_ae : (((1 / t) • (T0 0 (toNN t) (value ψ) - value ψ) - -G : L1) : ℝ → ℝ) =ᵐ[μ₀]
      fun a ↦ t⁻¹ * ∫ r in Ioc 0 t, (g₀ a - g₀ (a - r)) := by
    let Q := T0 0 (toNN t) (value ψ) - value ψ
    filter_upwards [Lp.coeFn_sub ((1 / t) • Q) (-G), Lp.coeFn_smul (1 / t) Q,
      Lp.coeFn_sub (T0 0 (toNN t) (value ψ)) (value ψ), Lp.coeFn_neg G,
      shift0_ae hval_ext (toNN t), value_ae_eq_ageEval ψ, hG] with a h1 h2 h3 h4 h5 hv hg
    rw [Real.coe_toNNReal t ht0.le] at h5
    change (((1 / t) • Q - -G : L1) : ℝ → ℝ) a = _; rw [h1, Pi.sub_apply, h2, Pi.smul_apply,
      smul_eq_mul, one_div, h3, Pi.sub_apply, h4, Pi.neg_apply, sub_neg_eq_add, h5, hv, hg]
    have hc := intervalIntegral.integral_comp_sub_left (f := g₀) (a := (0 : ℝ)) (b := t) a
    rw [sub_zero] at hc
    have hdiff : ageEval ψ (a - t) - ageEval ψ a = -∫ r in (0 : ℝ)..t, g₀ (a - r) := by
      rw [heval (a - t), heval a, ← neg_sub (∫ s in (0 : ℝ)..a, g₀ s),
        intervalIntegral.integral_interval_sub_left
          hg₀i.intervalIntegrable hg₀i.intervalIntegrable, hc]
    have hint_r : IntervalIntegrable (fun r ↦ g₀ (a - r)) volume 0 t := by
      simpa using (hg₀i.intervalIntegrable (a := a) (b := a - t)).comp_sub_left a
    rw [hdiff, ← intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_sub
      intervalIntegrable_const hint_r, mul_sub, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]; ring
  change (eLpNorm (((1 / t) • (T0 0 (toNN t) (value ψ) - value ψ) - -G : L1) : ℝ → ℝ)
    1 μ₀).toReal < ε
  rw [eLpNorm_congr_ae hquot_ae, eLpNorm_one_eq_lintegral_eNorm
    ((Lp.memLp _).aestronglyMeasurable.congr hquot_ae)]
  have hm2 : Measurable (Function.uncurry fun a r : ℝ ↦ ‖g₀ a - g₀ (a - r)‖ₑ) :=
    ((hg₀m.comp measurable_fst).sub (hg₀m.comp (measurable_fst.sub measurable_snd))).eNorm
  let F : ℝ → ℝ → ℝ≥0∞ := fun a r ↦ ‖g₀ a - g₀ (a - r)‖ₑ
  have hle1 : (∫⁻ a, ‖t⁻¹ * ∫ r in Ioc 0 t, (g₀ a - g₀ (a - r))‖ₑ ∂μ₀) ≤
      ENNReal.ofReal t⁻¹ * ∫⁻ r in Ioc 0 t, (∫⁻ a, F a r ∂μ₀) := calc
    _ ≤ ∫⁻ a, (ENNReal.ofReal t⁻¹ * ∫⁻ r in Ioc 0 t, F a r) ∂μ₀ := lintegral_mono fun a ↦ by
        rw [eNorm_mul, Real.eNorm_of_nonneg (inv_pos.mpr ht0).le]
        exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le
    _ = ENNReal.ofReal t⁻¹ * ∫⁻ a, (∫⁻ r in Ioc 0 t, F a r) ∂μ₀ :=
        lintegral_const_mul _ (hm2.lintegral_prod_right' (ν := volume.restrict (Ioc 0 t)))
    _ = ENNReal.ofReal t⁻¹ * ∫⁻ r in Ioc 0 t, (∫⁻ a, F a r ∂μ₀) := congrArg _
        (lintegral_lintegral_swap (μ := μ₀) (ν := volume.restrict (Ioc 0 t)) hm2.aemeasurable)
  have hle2 : (∫⁻ r in Ioc 0 t, ∫⁻ a, F a r ∂μ₀) ≤ ∫⁻ _ in Ioc 0 t, ENNReal.ofReal (ε / 2) := by
    refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ (lintegral_mono' Measure.restrict_le_self
      le_rfl).trans ?_
    have h0 : ∫ z : ℝ, ‖g₀ (z - r) - g₀ z‖ ≤ ε / 2 := (le_abs_self _).trans <| by
      have hdr : dist r 0 < δ := by
        rw [Real.dist_0_eq_abs, abs_of_pos hr.1]; exact hr.2.trans_lt htδ
      simpa [Real.dist_eq] using (hδ hdr).le
    calc (∫⁻ a, ‖g₀ a - g₀ (a - r)‖ₑ ∂volume)
        = ∫⁻ a, ‖g₀ (a - r) - g₀ a‖ₑ ∂volume := lintegral_congr fun a ↦ by rw [← eNorm_neg, neg_sub]
      _ = ENNReal.ofReal (∫ a, ‖g₀ (a - r) - g₀ a‖ ∂volume) :=
          (ofReal_integral_norm_eq_lintegral_eNorm ((hg₀i.comp_sub_right r).sub hg₀i)).symm
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal h0
  have hle3 : ENNReal.ofReal t⁻¹ * ∫⁻ _ in Ioc 0 t, ENNReal.ofReal (ε / 2) =
      ENNReal.ofReal (ε / 2) := by
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_left_comm, ← ENNReal.ofReal_mul
      (inv_pos.mpr ht0).le, inv_mul_cancel₀ ht0.ne', ENNReal.ofReal_one, mul_one]
  exact (ENNReal.toReal_le_of_le_ofReal (by linarith) ((hle1.trans
    (mul_le_mul_of_nonneg_left hle2 zero_le)).trans_eq hle3)).trans_lt (half_lt_self hε)
private lemma exists_part0_sub (y : StateSpaceZero) :
    ∃ x : (ageOperatorPart 0).domain, (1 : ℝ) • (x : StateSpaceZero) - ageOperatorPart 0 x = y := by
  let u : L1 := eLp y; obtain ⟨u₀, _, hu₀n, hu_ae, hu₀i⟩ := exists_ind_rep u
  let h : ℝ → ℝ := fun s ↦ Real.exp s * u₀ s
  have hh_iiv : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b ↦
    (hu₀i.intervalIntegrable (a := a) (b := b)).continuousOn_mul Real.continuous_exp.continuousOn
  let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then Real.exp (-x) * ∫ s in (0 : ℝ)..x, h s else 0
  let g : ℝ → ℝ := fun x ↦ u₀ x - f x
  have hf_cont : ContinuousOn f (Ici 0) := ((Real.continuous_exp.comp continuous_neg).mul
    (intervalIntegral.continuous_primitive hh_iiv 0)).continuousOn.congr fun x hx ↦ by
      simp [f, mem_Ici.mp hx]
  have hf_lp : MemLp f 1 μ₀ := by
    let k : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun t ↦ Real.exp (-t)
    have hk_int : Integrable k volume := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      |>.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi).integrable_indicator measurableSet_Ioi
    refine memLp_one_iff_integrable.mpr (((hk_int.integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hu₀i).integrableOn).congr_fun
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi)
    dsimp only [f]; rw [MeasureTheory.convolution_lsmul_swap, ite_eq_left_iff.mpr fun h ↦
      absurd hx.le h, intervalIntegral.integral_of_le hx.le, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ((volume.ae_ne x).mono fun s hsx ↦ ?_); by_cases hs0 : 0 < s
    · by_cases hsle : s ≤ x
      · dsimp only [k, h]; rw [indicator_of_mem (show s ∈ Ioc 0 x from ⟨hs0, hsle⟩), smul_eq_mul,
          indicator_of_mem (show x - s ∈ Ioi (0 : ℝ) from sub_pos.mpr (lt_of_le_of_ne hsle hsx)),
          ← mul_assoc, ← Real.exp_add]; congr 2; ring
      · simp [k, hs0, hsle, show ¬(0 < x - s) by linarith]
    · simp [k, hs0, hu₀n s (not_lt.mp hs0)]
  have hg_lp : MemLp g 1 μ₀ := ((Lp.memLp u).ae_eq hu_ae).sub hf_lp
  have hf_prim : ∀ c ≥ (0 : ℝ), f c = ∫ t in (0 : ℝ)..c, g t := fun c hc ↦ by
    have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le (E := ℝ)
      hc (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ Real.exp (-t)) (hh_iiv 0 c)
    have hlhs : ∫ t in (0 : ℝ)..c, deriv (fun s : ℝ ↦ Real.exp (-s)) t • ∫ s in (0 : ℝ)..t, h s =
        -∫ t in (0 : ℝ)..c, f t := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hc] at ht; simp [show deriv (fun s : ℝ ↦ Real.exp (-s)) t = -Real.exp (-t) by
        simpa using ((hasDerivAt_id t).neg.exp).deriv, f, ht.1]
    rw [hlhs, show Real.exp (-c) • ∫ s in (0 : ℝ)..c, h s = f c by simp [f, hc],
      show ∫ t in (0 : ℝ)..c, Real.exp (-t) • h t = ∫ t in (0 : ℝ)..c, u₀ t from
        intervalIntegral.integral_congr fun t _ ↦ by simp [h, ← mul_assoc, ← Real.exp_add]] at hibp
    have hsub := intervalIntegral.integral_sub (hu₀i.intervalIntegrable (a := 0) (b := c))
      (memLp_iiv hf_lp le_rfl hc); dsimp only [g]; linarith
  have hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t := fun a b ha hab ↦ by
    rw [hf_prim b (ha.trans hab), hf_prim a ha]; exact intervalIntegral.integral_interval_sub_left
      (memLp_iiv hg_lp le_rfl (ha.trans hab)) (memLp_iiv hg_lp le_rfl ha)
  let ψ : AgeSobolev := ageSobolevOfFTC hf_cont hf_lp hg_lp hftc
  have hψ0 : ageEval ψ 0 = 0 := by
    rw [ageEval_ageSobolevOfFTC hf_cont hf_lp hg_lp hftc le_rfl]; simp [f]
  let v : StateSpaceZero := ⟨toX ψ, ageOperatorDomain_le_stateSpaceZeroSubmodule ⟨ψ, rfl⟩⟩
  let x₀ : (ageOperatorPart 0).domain := ⟨v, memA0.mpr ⟨ψ, hψ0, rfl⟩⟩
  have hv_dom : ((x₀ : StateSpaceZero) : StateSpace) ∈ (ageOperator 0).domain := ⟨ψ, rfl⟩
  have hAx₀ : eLp (ageOperatorPart 0 x₀) = -gradient ψ := by
    rw [stateSpaceZeroEquivLp_apply, coe_ageOperatorPart_apply 0 x₀ hv_dom,
      ageOp_eqDom (show ((x₀ : StateSpaceZero) : StateSpace) = toX ψ from rfl),
      WithLp.toLp_snd, zero_smul, sub_zero]
  refine ⟨x₀, eLp.injective ?_⟩
  rw [map_sub, one_smul, show eLp v = value ψ by simp [v], hAx₀, sub_neg_eq_add]
  apply Lp.ext; filter_upwards [Lp.coeFn_add (value ψ) (gradient ψ),
    value_ageSobolevOfFTC_ae hf_cont hf_lp hg_lp hftc,
    gradient_ageSobolevOfFTC_ae hf_cont hf_lp hg_lp hftc, hu_ae] with a h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4]; dsimp only [g]; ring
private lemma gen_ageSemigroup_zero : (TS 0).generator = ageOperatorPart 0 := by
  have hle : ageOperatorPart 0 ≤ (TS 0).generator := by
    refine (TS 0).le_generator_of_forall_tendsto fun x ↦ ?_; obtain ⟨ψ, hψ0, hx_coe⟩ := memA0.mp x.2
    have hx_lp : eLp x.1 = value ψ := by
      rw [stateSpaceZeroEquivLp_apply, hx_coe, ageSobolevToStateCLM_apply, WithLp.toLp_snd]
    have hAx_lp : eLp (ageOperatorPart 0 x) = -gradient ψ := by
      rw [stateSpaceZeroEquivLp_apply, coe_ageOperatorPart_apply 0 x (hx_coe ▸ ⟨ψ, rfl⟩),
        ageOp_eqDom hx_coe, WithLp.toLp_snd, zero_smul, sub_zero]
    have hlim := (eLp.symm.continuous.tendsto _).comp (hAx_lp ▸ tendsto_shift0_quot hψ0)
    rw [LinearIsometryEquiv.symm_apply_apply] at hlim
    refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t _
    apply eLp.injective; rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, map_smul,
      map_sub, hx_lp, StronglyContinuousSemigroup.realOperator_def, stateSpaceZeroEquivLp_apply,
      ageSemigroup_apply_snd, ← stateSpaceZeroEquivLp_apply, hx_lp]
  have hb : (TS 0).HasGrowthBound 0 1 := by simpa using hb_ageSemigroup 0
  have hB := (TS 0).mem_resolventSet_generator hb zero_lt_one
  symm; refine LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun y hy ↦ ?_)
  obtain ⟨x, hx⟩ := exists_part0_sub ((1 : ℝ) • y - (TS 0).generator ⟨y, hy⟩)
  obtain ⟨x', hx'coe, hx'val⟩ := LinearPMap.exists_of_le hle x
  have hxy : x' = (⟨y, hy⟩ : (TS 0).generator.domain) :=
    (LinearPMap.smul_sub_bijective hB).injective (by simp only [← hx'coe, ← hx'val]; exact hx)
  have hcoe : (x : StateSpaceZero) = y := hx'coe.trans (congrArg Subtype.val hxy)
  exact hcoe ▸ x.property

/-- The infinitesimal generator of `T_{A₀}` on `X₀` coincides with the part `A₀` of `A` in `X₀`. -/
theorem ageSemigroup_generator_eq (m : ℝ) : (ageSemigroup m).generator = ageOperatorPart m := by
  have hshift : ageSemigroup m = (TS 0).expShift m := by
    refine StronglyContinuousSemigroup.ext fun t ↦ ?_; ext v : 1; apply eLp.injective
    rw [StronglyContinuousSemigroup.expShift_apply_apply, map_smul, stateSpaceZeroEquivLp_apply,
      stateSpaceZeroEquivLp_apply, ageSemigroup_apply_snd, ageSemigroup_apply_snd]
    simp [ageShiftLpCLM]
  rw [hshift, StronglyContinuousSemigroup.generator_expShift, gen_ageSemigroup_zero]
  refine LinearPMap.ext
    (by ext v; simp [LinearPMap.subScalar_domain, memA0]) fun x _ hx₂ ↦ ?_
  obtain ⟨ψ, hψ0, hx_coe⟩ := memA0.mp hx₂; apply eLp.injective
  have hA : ∀ μ : ℝ, eLp (ageOperatorPart μ ⟨x, (ageOperatorPart_domain μ).symm ▸
      memA0.mpr ⟨ψ, hψ0, hx_coe⟩⟩) = -gradient ψ - μ • value ψ := fun μ ↦ by
    have hx_dom : (x : StateSpace) ∈ (ageOperator μ).domain := by rw [hx_coe]; exact ⟨ψ, rfl⟩
    rw [stateSpaceZeroEquivLp_apply, coe_ageOperatorPart_apply μ _ hx_dom,
      ageOp_eqDom hx_coe, WithLp.toLp_snd]
  rw [LinearPMap.subScalar_apply, map_sub, map_smul, hA 0, hA m, zero_smul, sub_zero,
    stateSpaceZeroEquivLp_apply, hx_coe, ageSobolevToStateCLM_apply, WithLp.toLp_snd]
private lemma memLp_bdUnit (m t : ℝ) :
    MemLp (fun a ↦ if a ≤ t then Real.exp (-m * a) else 0) 1 μ₀ :=
  memLp_Ioc _ (fun a ↦ Real.exp (-m * a)) t (by fun_prop) fun _ _ ↦ rfl
private noncomputable def bdUnit (m t : ℝ) : L1 :=
  (memLp_bdUnit m t).toLp (fun a ↦ if a ≤ t then Real.exp (-m * a) else 0)

/-- Boundary age-profile operator `L(t) : ℝ →L[ℝ] L¹((0, ∞), ℝ)`. -/
noncomputable def boundaryAgeProfileCLM (m : ℝ) (t : ℝ≥0) : ℝ →L[ℝ] Lp ℝ 1 halfLineMeasure :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (bdUnit m (t : ℝ))
private noncomputable abbrev Lb := boundaryAgeProfileCLM

/-- Pointwise almost-everywhere formula for `boundaryAgeProfileCLM`. -/
theorem boundaryAgeProfileCLM_coeFn_ae (m : ℝ) (t : ℝ≥0) (α : ℝ) :
    (boundaryAgeProfileCLM m t α : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun a ↦ if a ≤ (t : ℝ) then Real.exp (-m * a) * α else 0 := by
  change (α • bdUnit m (t : ℝ) : L1) =ᵐ[μ₀] _
  filter_upwards [Lp.coeFn_smul α (bdUnit m (t : ℝ)),
    (memLp_bdUnit m (t : ℝ)).coeFn_toLp] with a h1 h2
  dsimp only [bdUnit] at h1 ⊢; rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  split_ifs <;> simp [mul_comm]
private noncomputable def intOrbitCLM (m : ℝ) (t : ℝ≥0) : L1 →L[ℝ] L1 := LinearMap.mkContinuous
  { toFun := fun ψ ↦ eLp (∫ s in Ioc 0 (t : ℝ), (TS m).realOperator s (eLp.symm ψ))
    map_add' := fun ψ₁ ψ₂ ↦ by simp_rw [map_add]; rw [integral_add
      ((TS m).continuous_realOperator_apply _).integrableOn_Ioc
      ((TS m).continuous_realOperator_apply _).integrableOn_Ioc, map_add]
    map_smul' := fun c ψ ↦ by simp_rw [map_smul, integral_smul]; rw [map_smul, RingHom.id_apply] }
  ((t : ℝ) * Real.exp (|m| * (t : ℝ))) fun ψ ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [eLp.norm_map]
    have hbd : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ),
        ‖(TS m).realOperator s (eLp.symm ψ)‖ ≤ Real.exp (|m| * (t : ℝ)) * ‖ψ‖ := fun s hs ↦ by
      rw [StronglyContinuousSemigroup.realOperator_def]
      have hle := (TS m (toNN s)).le_opNorm (eLp.symm ψ)
      have hop := norm_ageSemigroup_le m (toNN s)
      rw [Real.coe_toNNReal s hs.1.le] at hop; rw [eLp.symm.norm_map] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (hop.trans (exp_abs m hs.1.le hs.2))
        (norm_nonneg ψ))
    have hint := norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hbd
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toReal] at hint; exact hint.trans_eq (by ring)

/-- Explicit integrated semigroup `S_A(t) ∈ 𝓛(X)` generated by `A`. -/
noncomputable def ageIntegratedSemigroup (m : ℝ) (t : ℝ≥0) : StateSpace →L[ℝ] StateSpace :=
  ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ L1).symm : ℝ × L1 →L[ℝ] StateSpace).comp
    ((0 : StateSpace →L[ℝ] ℝ).prod ((Lb m t).comp (WithLp.fstL 1 ℝ ℝ _) +
      (intOrbitCLM m t).comp (WithLp.sndL 1 ℝ ℝ _)))
private noncomputable abbrev SA := ageIntegratedSemigroup

@[simp] theorem ageIntegratedSemigroup_apply (m : ℝ) (t : ℝ≥0) (x : StateSpace) :
    ageIntegratedSemigroup m t x =
      WithLp.toLp 1 (0, boundaryAgeProfileCLM m t x.fst +
        stateSpaceZeroEquivLp (∫ s in Ioc 0 (t : ℝ),
          (ageSemigroup m).realOperator s (stateSpaceZeroEquivLp.symm x.snd))) := by rfl

/-- Initial condition `S_A(0) = 0`. -/
@[simp] theorem ageIntegratedSemigroup_zero (m : ℝ) : ageIntegratedSemigroup m 0 = 0 := by
  ext x : 1; rw [ageIntegratedSemigroup_apply, zero_apply]; refine x_ext rfl ?_
  change Lb m 0 x.fst +
    eLp (∫ s in Ioc 0 (0 : ℝ), (TS m).realOperator s (eLp.symm x.snd)) = 0
  rw [Ioc_self, setIntegral_empty, map_zero, add_zero]; apply Lp.ext
  filter_upwards [boundaryAgeProfileCLM_coeFn_ae m 0 x.fst, Lp.coeFn_zero ℝ 1 μ₀,
    ae_restrict_mem measurableSet_Ioi] with a ha hz ha0
  rw [ha, hz, Pi.zero_apply, NNReal.coe_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha0)]

/-- Every value `S_A(t) x` belongs to `X₀`. -/
theorem ageIntegratedSemigroup_mem_stateSpaceZero (m : ℝ) (t : ℝ≥0) (x : StateSpace) :
    ageIntegratedSemigroup m t x ∈ stateSpaceZeroSubmodule := by simp [ageIntegratedSemigroup_apply]

/-- Strong continuity `t ↦ S_A(t) x` on `ℝ≥0`. -/
theorem continuous_ageIntegratedSemigroup_apply (m : ℝ) (x : StateSpace) :
    Continuous (fun t : ℝ≥0 ↦ ageIntegratedSemigroup m t x) := by
  have hunit : Continuous (fun t : ℝ≥0 ↦ bdUnit m (t : ℝ)) := by
    rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
    let C : ℝ := Real.exp (|m| * ((t₀ : ℝ) + 1)); have hC : 0 < C := Real.exp_pos _
    refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (div_pos hε (by positivity)), fun t ht ↦ ?_⟩
    have ht1 : |(t : ℝ) - t₀| < 1 := (NNReal.dist_eq t t₀ ▸ ht).trans_le (min_le_left _ _)
    have htε : |(t : ℝ) - t₀| < ε / (2 * C) :=
      (NNReal.dist_eq t t₀ ▸ ht).trans_le (min_le_right _ _)
    dsimp only [bdUnit]; rw [dist_edist, Lp.edist_toLp_toLp, eLpNorm_one_eq_lintegral_eNorm
      ((memLp_bdUnit m t).aestronglyMeasurable.sub
        (memLp_bdUnit m t₀).aestronglyMeasurable)]
    have hle : (∫⁻ a, ‖((fun a ↦ if a ≤ (t : ℝ) then Real.exp (-m * a) else 0) -
          fun a ↦ if a ≤ (t₀ : ℝ) then Real.exp (-m * a) else 0) a‖ₑ ∂μ₀) ≤
        ENNReal.ofReal (|(t : ℝ) - t₀| * C) := by
      rw [μ₀_eq, ← lintegral_indicator measurableSet_Ioi]
      refine (lintegral_mono (g := (Ioc (min (t : ℝ) t₀) (max (t : ℝ) t₀)).indicator
        fun _ ↦ ENNReal.ofReal C) fun a ↦ ?_).trans ?_
      · by_cases ha0 : a ∈ Ioi (0 : ℝ); swap; · simp [ha0]
        by_cases h1 : a ≤ (t : ℝ) <;> by_cases h2 : a ≤ (t₀ : ℝ)
        · simp [ha0, h1, h2]
        · rw [indicator_of_mem ha0, indicator_of_mem (show a ∈ Ioc (min (t : ℝ) t₀) (max (t : ℝ) t₀)
            from ⟨lt_of_le_of_lt (min_le_right _ _) (not_le.mp h2), h1.trans (le_max_left _ _)⟩)]
          simpa [h1, h2, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using
            ENNReal.ofReal_le_ofReal (exp_abs m ha0.le (h1.trans (by linarith [(abs_lt.mp ht1).2])))
        · rw [indicator_of_mem ha0, indicator_of_mem (show a ∈ Ioc (min (t : ℝ) t₀) (max (t : ℝ) t₀)
            from ⟨lt_of_le_of_lt (min_le_left _ _) (not_le.mp h1), h2.trans (le_max_right _ _)⟩)]
          simpa [h1, h2, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using
            ENNReal.ofReal_le_ofReal (exp_abs m ha0.le (h2.trans (by linarith)))
        · simp [ha0, h1, h2]
      · rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
          max_sub_min_eq_abs, abs_sub_comm (t₀ : ℝ) t, mul_comm,
          ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans_lt <| by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp htε; dsimp only [C] at this; linarith
  have horb : Continuous (fun t : ℝ≥0 ↦ eLp (∫ s in Ioc 0 (t : ℝ),
      (TS m).realOperator s (eLp.symm x.snd))) := by
    rw [show (fun t : ℝ≥0 ↦ eLp (∫ s in Ioc 0 (t : ℝ), (TS m).realOperator s (eLp.symm x.snd))) =
      fun t : ℝ≥0 ↦ eLp (∫ s in (0 : ℝ)..t, (TS m).realOperator s (eLp.symm x.snd)) by
        ext t : 1; exact congrArg _ (intervalIntegral.integral_of_le t.2).symm]
    exact eLp.continuous.comp ((intervalIntegral.continuous_primitive (fun _ _ ↦
      ((TS m).continuous_realOperator_apply _).intervalIntegrable _ _) 0).comp
      NNReal.continuous_coe)
  exact (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ L1).symm.continuous.comp
    (continuous_const.prodMk ((continuous_const.smul hunit).add horb))
private lemma cont_bdProfile (m α : ℝ) : Continuous fun s : ℝ ↦ Lb m (toNN s) α := by
  rw [show (fun s : ℝ ↦ Lb m (toNN s) α) =
    fun s ↦ (WithLp.sndL 1 ℝ ℝ _) (SA m (toNN s) (lp α 0)) by
      ext s : 1; simp [ageIntegratedSemigroup_apply, lp]]
  exact (WithLp.sndL 1 ℝ ℝ _).continuous.comp
    ((continuous_ageIntegratedSemigroup_apply m _).comp continuous_real_toNNReal)
private noncomputable def intBdSob (m r α : ℝ) : AgeSobolev :=
  let f : ℝ → ℝ := fun a ↦ max (r - a) 0 * Real.exp (-m * a) * α
  let g_raw : ℝ → ℝ := fun a ↦ (-1 - m * (r - a)) * Real.exp (-m * a) * α
  let g : ℝ → ℝ := fun a ↦ if a < r then g_raw a else 0
  have hf_lp : MemLp f 1 μ₀ :=
    memLp_Ioc f (fun a ↦ (r - a) * Real.exp (-m * a) * α) r (by fun_prop) fun a _ ↦ by
      by_cases har : a ≤ r; · simp [f, har]
      · simp [f, har, max_eq_right (by linarith : r - a ≤ 0)]
  have hg_lp : MemLp g 1 μ₀ := (memLp_Ioc _ g_raw r (by fun_prop) fun _ _ ↦ rfl).ae_eq <|
    (μ₀_eq.symm ▸ ae_restrict_of_ae (volume.ae_ne r)).mono fun a har ↦ by
      by_cases hlt : a < r; · simp [g, hlt, hlt.le]
      · simp [g, hlt, show ¬a ≤ r from fun h ↦ har (le_antisymm h (not_lt.mp hlt))]
  have hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ s in a..b, g s := fun a b ha hab ↦ by
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (by fun_prop : Continuous f).continuousOn (fun x _ ↦ ?_) (memLp_iiv hg_lp ha hab)).symm
    rcases lt_or_ge x r with hxr | hrx
    · have hd0 : HasDerivAt (fun y ↦ (r - y) * Real.exp (-m * y) * α) (g_raw x) x :=
        ((((hasDerivAt_id x).const_sub r).mul (by simpa [mul_comm] using
          ((hasDerivAt_id x).const_mul (-m)).exp)).mul_const α).congr_deriv
          (by dsimp only [g_raw]; simp only [id_eq, neg_mul]; ring)
      have heq : f =ᶠ[𝓝 x] fun y ↦ (r - y) * Real.exp (-m * y) * α := by
        filter_upwards [Iio_mem_nhds hxr] with y hy; simp [f, max_eq_left (sub_nonneg.mpr hy.le)]
      rw [show g x = g_raw x by simp [g, hxr]]; exact (heq.hasDerivAt_iff.mpr hd0).hasDerivWithinAt
    · have heq : f =ᶠ[𝓝[>] x] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
        simp [f, max_eq_right (by linarith : r - y ≤ 0)]
      rw [show g x = 0 by simp [g, not_lt.mpr hrx]]
      exact (heq.hasDerivWithinAt_iff (by simp [f, max_eq_right (by linarith : r - x ≤ 0)])).mpr
        (hasDerivWithinAt_const x (Ioi x) 0)
  ageSobolevOfFTC (by fun_prop : Continuous f).continuousOn hf_lp hg_lp hftc
private lemma int_bdProfile_eq (m α : ℝ) (t : ℝ≥0) :
    (∫ s in Ioc 0 (t : ℝ), Lb m (toNN s) α) = value (intBdSob m (t : ℝ) α) := by
  let lhs := ∫ s in Ioc 0 (t : ℝ), Lb m (toNN s) α
  let rhs := value (intBdSob m (t : ℝ) α)
  have hrhs_ae : (rhs : ℝ → ℝ) =ᵐ[μ₀] fun a ↦ max ((t : ℝ) - a) 0 * Real.exp (-m * a) * α :=
    value_ageSobolevOfFTC_ae _ _ _ _
  have horb : IntegrableOn (fun s ↦ Lb m (toNN s) α) (Ioc 0 (t : ℝ)) volume :=
    (cont_bdProfile m α).integrableOn_Ioc
  apply Lp.ext; refine (memLp_one_iff_integrable.mp (Lp.memLp lhs)).ae_eq_of_forall_integral_smul_eq
    (memLp_one_iff_integrable.mp (Lp.memLp rhs)) fun φ ↦ ?_
  have hφb : MemLp (φ : ℝ → ℝ) ⊤ μ₀ :=
    memLp_top_of_bound φ.continuous.aestronglyMeasurable ‖φ‖ (.of_forall φ.norm_coe_le_norm)
  have hclm := (birthIntegralCLM (φ : ℝ → ℝ) hφb).integral_comp_comm horb
  simp only [birthIntegralCLM_apply, birthIntegral_def, ← smul_eq_mul] at hclm; rw [← hclm]
  have hs_eq : EqOn (fun s ↦ ∫ a, φ a • Lb m (toNN s) α a ∂μ₀) (fun s ↦
      ∫ a in Ioc 0 (t : ℝ), if a ≤ s then φ a * (Real.exp (-m * a) * α) else 0) (Ioc 0 t) :=
    fun s hs ↦ by
      dsimp only; have hae := boundaryAgeProfileCLM_coeFn_ae m (toNN s) α
      rw [integral_congr_ae (hae.mono fun a ha ↦ by
          rw [smul_eq_mul, ha, Real.coe_toNNReal s hs.1.le, mul_ite, mul_zero]), halfLineMeasure_eq,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun a ↦ ?_); by_cases ha0 : 0 < a
      · by_cases has : a ≤ s; · simp [ha0, has, has.trans hs.2]
        · by_cases hat : a ≤ (t : ℝ) <;> simp [ha0, has, hat]
      · simp [ha0]
  let ν : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hprod : Integrable (Function.uncurry fun s a : ℝ ↦
      if a ≤ s then φ a * (Real.exp (-m * a) * α) else 0) (ν.prod ν) := by
    refine Integrable.of_bound ((Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ φ p.2 * (Real.exp (-m * p.2) * α)).measurable)
        measurable_const).aestronglyMeasurable) (‖φ‖ * (Real.exp (|m| * (t : ℝ)) * |α|)) ?_
    rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod
      measurableSet_Ioc)] with p hp; rw [Function.uncurry]; split_ifs
    · have hφn : |φ p.2| ≤ ‖φ‖ := φ.norm_coe_le_norm p.2
      have hen : |Real.exp (-m * p.2)| ≤ Real.exp (|m| * (t : ℝ)) := by
        rw [abs_of_pos (Real.exp_pos _)]; exact exp_abs m hp.2.1.le hp.2.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]; gcongr
    · rw [norm_zero]; positivity
  have hrhs_int : (∫ a, φ a • rhs a ∂μ₀) =
      ∫ a, φ a * (max ((t : ℝ) - a) 0 * Real.exp (-m * a) * α) ∂μ₀ :=
    integral_congr_ae (hrhs_ae.mono fun a ha ↦ by change φ a • rhs a = _; rw [smul_eq_mul, ha])
  rw [setIntegral_congr_fun measurableSet_Ioc hs_eq, integral_integral_swap hprod]
  change _ = ∫ a, φ a • rhs a ∂μ₀
  rw [hrhs_int, μ₀_eq, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun a ↦ ?_); by_cases ha0 : 0 < a
  · by_cases hat : a ≤ (t : ℝ)
    · rw [indicator_of_mem (show a ∈ Ioc 0 (t : ℝ) from ⟨ha0, hat⟩),
        indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha0),
        show (∫ s in Ioc 0 (t : ℝ), if a ≤ s then φ a * (Real.exp (-m * a) * α) else 0) =
          ∫ s in Icc a (t : ℝ), φ a * (Real.exp (-m * a) * α) by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (.of_forall fun s ↦ ?_); by_cases has : a ≤ s
          · by_cases hst : s ≤ (t : ℝ) <;> simp [has, hst, ha0.trans_le has]
          · by_cases hs0 : s ∈ Ioc 0 (t : ℝ) <;> simp [has, hs0],
        setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
        max_eq_left (by linarith), smul_eq_mul]; ring
    · rw [indicator_of_notMem (show a ∉ Ioc 0 (t : ℝ) from fun hm ↦ hat hm.2),
        indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha0),
        max_eq_right (by linarith : (t : ℝ) - a ≤ 0)]; ring
  · simp [show a ∉ Ioi (0 : ℝ) from ha0, show a ∉ Ioc 0 (t : ℝ) from fun h ↦ ha0 h.1]
private lemma ageOp_intBdSob (m α : ℝ) (t : ℝ≥0) :
    ageOperator m (eqDom (intBdSob m (t : ℝ) α)) = SA m t (lp α 0) - (t : ℝ) • lp α 0 := by
  let φ := intBdSob m (t : ℝ) α
  have hφ0 : ageEval φ 0 = (t : ℝ) * α := by
    dsimp only [φ, intBdSob]; rw [ageEval_ageSobolevOfFTC _ _ _ _ le_rfl]; simp
  have hv_ae : (value φ : ℝ → ℝ) =ᵐ[μ₀] fun a ↦ max ((t : ℝ) - a) 0 * Real.exp (-m * a) * α :=
    value_ageSobolevOfFTC_ae _ _ _ _
  have hg_ae : (gradient φ : ℝ → ℝ) =ᵐ[μ₀]
      fun a ↦ if a < (t : ℝ) then (-1 - m * ((t : ℝ) - a)) * Real.exp (-m * a) * α else 0 :=
    gradient_ageSobolevOfFTC_ae _ _ _ _
  rw [ageOperator_apply_equiv, hφ0, ageIntegratedSemigroup_apply]; refine x_ext (by simp [lp]) ?_
  change -gradient φ - m • value φ = (SA m t (lp α 0) - (t : ℝ) • lp α 0).snd
  simp only [WithLp.sub_snd, WithLp.smul_snd, ageIntegratedSemigroup_apply, lp, WithLp.toLp_fst,
    WithLp.toLp_snd, map_zero, integral_zero, add_zero, smul_zero, sub_zero]; apply Lp.ext
  filter_upwards [Lp.coeFn_sub (-gradient φ) (m • value φ), Lp.coeFn_neg (gradient φ),
    Lp.coeFn_smul m (value φ), hv_ae, hg_ae, boundaryAgeProfileCLM_coeFn_ae m t α,
    μ₀_eq.symm ▸ ae_restrict_of_ae (volume.ae_ne (t : ℝ))] with a h1 h2 h3 hv hg hb hat
  rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, Pi.smul_apply, smul_eq_mul, hg, hv, hb]
  by_cases hlt : a < (t : ℝ)
  · simp only [hlt, hlt.le, ↓reduceIte, max_eq_left (sub_nonneg.mpr hlt.le)]; ring
  · simp [hlt, show ¬a ≤ (t : ℝ) from fun h ↦ hat (le_antisymm h (not_lt.mp hlt)),
      max_eq_right (by linarith [not_lt.mp hlt] : (t : ℝ) - a ≤ 0)]
private lemma int_ageInt_homog (m : ℝ) (t : ℝ≥0) (ψ : L1) :
    ∃ hdom : (∫ s in Ioc 0 (t : ℝ), SA m (toNN s) (lp 0 ψ)) ∈ (ageOperator m).domain,
      ageOperator m ⟨_, hdom⟩ = SA m t (lp 0 ψ) - (t : ℝ) • lp 0 ψ := by
  let v : StateSpaceZero := eLp.symm ψ
  let w : ℝ → StateSpaceZero := fun s ↦ ∫ r in Ioc 0 s, (TS m).realOperator r v
  have hw_cont : ContinuousOn w (Icc 0 (t : ℝ)) := (intervalIntegral.continuous_primitive
    (fun a b ↦ ((TS m).continuous_realOperator_apply v).intervalIntegrable a b)
    0).continuousOn.congr fun s hs ↦ (intervalIntegral.integral_of_le hs.1).symm
  have hw_int : IntegrableOn w (Ioc 0 (t : ℝ)) volume :=
    (hw_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg_int : IntegrableOn (fun s ↦ (TS m).realOperator s v - v) (Ioc 0 t) volume :=
    (((TS m).continuous_realOperator_apply v).sub continuous_const).integrableOn_Ioc
  have hmem_G : (∫ s in Ioc 0 (t : ℝ), w s, w (t : ℝ) - (t : ℝ) • v) ∈ (TS m).generator.graph := by
    let lam : ℝ := |m| + 1; have hb := hb_ageSemigroup m
    have hlam : -m < lam := by have := neg_le_abs m; linarith
    have hrhs : ∫ s in Ioc 0 (t : ℝ), ((TS m).realOperator s v - v) = w (t : ℝ) - (t : ℝ) • v := by
      rw [integral_sub ((TS m).continuous_realOperator_apply v).integrableOn_Ioc
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)),
        setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_toReal]
    rw [← hrhs, (TS m).mem_generator_graph_iff_resolvent_eq hb lam hlam]; dsimp only
    let R := (TS m).resolvent hb lam hlam
    have hlam_w : IntegrableOn (fun s ↦ lam • w s) (Ioc 0 (t : ℝ)) volume := hw_int.smul lam
    have hsub_int : IntegrableOn (fun s ↦ lam • w s - ((TS m).realOperator s v - v))
        (Ioc 0 (t : ℝ)) volume := hlam_w.sub hg_int
    rw [← integral_smul, ← integral_sub hlam_w hg_int, ← R.integral_comp_comm hsub_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      ((TS m).mem_generator_graph_iff_resolvent_eq hb lam hlam
        (w s, (TS m).realOperator s v - v)).mp <| ((TS m).generator.mem_graph_iff).mpr
          ⟨⟨w s, (TS m).generator_domain ▸ (TS m).integral_orbit_mem_domain v s⟩, rfl,
            (TS m).generator_integral_orbit v s⟩
  obtain ⟨u_part, hu_coe, hu_val⟩ :=
    ((ageOperatorPart m).mem_graph_iff).mp (ageSemigroup_generator_eq m ▸ hmem_G)
  dsimp only at hu_coe hu_val
  have hint_eq : (∫ s in Ioc 0 (t : ℝ), SA m (toNN s) (lp 0 ψ)) =
      ((u_part : StateSpaceZero) : StateSpace) := by
    have hcongr : EqOn (fun s ↦ SA m (toNN s) (lp 0 ψ)) (fun s ↦ X₀.subtypeL (w s)) (Ioc 0 t) :=
      fun s hs ↦ by
        dsimp only; rw [ageIntegratedSemigroup_apply]
        refine x_ext (mem_stateSpaceZeroSubmodule_iff.mp (w s).2).symm ?_
        change Lb m (toNN s) 0 + eLp (∫ r in Ioc 0 (toNN s : ℝ), (TS m).realOperator r v)
          = (w s : StateSpace).snd
        rw [map_zero, zero_add, Real.coe_toNNReal s hs.1.le, stateSpaceZeroEquivLp_apply]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, X₀.subtypeL.integral_comp_comm hw_int,
      ← hu_coe]; rfl
  refine ⟨hint_eq ▸ u_part.2.choose, ?_⟩
  rw [show (⟨_, hint_eq ▸ u_part.2.choose⟩ : (ageOperator m).domain) =
      ⟨(u_part : StateSpace), u_part.2.choose⟩ from Subtype.ext hint_eq,
    ← coe_ageOperatorPart_apply m u_part u_part.2.choose, hu_val, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, coe_stateSpaceZeroEquivLp_symm ψ]
  congr 1; rw [ageIntegratedSemigroup_apply]
  refine x_ext (mem_stateSpaceZeroSubmodule_iff.mp (w (t : ℝ)).2) ?_
  change (w (t : ℝ) : StateSpace).snd = Lb m t 0 + eLp (w (t : ℝ))
  rw [map_zero, zero_add, stateSpaceZeroEquivLp_apply]
private lemma int_ageInt_split (m : ℝ) (t : ℝ≥0) (x : StateSpace) :
    (∫ s in Ioc 0 (t : ℝ), SA m (toNN s) x) = toX (intBdSob m (t : ℝ) x.fst) +
      ∫ s in Ioc 0 (t : ℝ), SA m (toNN s) (lp 0 x.snd) := by
  have hx : x = lp x.fst 0 + lp 0 x.snd := x_ext (by simp [lp]) (by simp [lp])
  let emb : L1 →L[ℝ] StateSpace :=
    ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ L1).symm : ℝ × L1 →L[ℝ] StateSpace).comp (.inr ℝ ℝ _)
  have hbd : (∫ s in Ioc 0 (t : ℝ), SA m (toNN s) (lp x.fst 0)) =
      toX (intBdSob m (t : ℝ) x.fst) := by
    rw [show (fun s ↦ SA m (toNN s) (lp x.fst 0)) = fun s ↦ emb (Lb m (toNN s) x.fst)
        by ext s : 1; simp [ageIntegratedSemigroup_apply, emb, lp],
      emb.integral_comp_comm (cont_bdProfile m x.fst).integrableOn_Ioc,
      int_bdProfile_eq m x.fst t, ageSobolevToStateCLM_apply]; rfl
  rw [← hbd]; conv_lhs => enter [2, s]; rw [hx, map_add]
  exact integral_add
    ((continuous_ageIntegratedSemigroup_apply m _).comp continuous_real_toNNReal).integrableOn_Ioc
    ((continuous_ageIntegratedSemigroup_apply m _).comp continuous_real_toNNReal).integrableOn_Ioc

/-- The time integral `∫_0^t S_A(s) x ds` belongs to `D(A)` for every `x ∈ X` and `t ≥ 0`. -/
theorem integral_ageIntegratedSemigroup_mem_domain (m : ℝ) (t : ℝ≥0) (x : StateSpace) :
    (∫ s in Ioc 0 (t : ℝ), ageIntegratedSemigroup m (Real.toNNReal s) x) ∈
      (ageOperator m).domain := by
  rw [int_ageInt_split m t x]
  exact (ageOperator m).domain.add_mem ⟨_, rfl⟩ (int_ageInt_homog m t x.snd).choose

/-- Integrated-semigroup generator identity `A (∫_0^t S_A(s) x ds) = S_A(t) x - t x`. -/
theorem ageOperator_integral_ageIntegratedSemigroup (m : ℝ) (t : ℝ≥0) (x : StateSpace) :
    ageOperator m ⟨∫ s in Ioc 0 (t : ℝ), ageIntegratedSemigroup m (Real.toNNReal s) x,
      integral_ageIntegratedSemigroup_mem_domain m t x⟩ =
      ageIntegratedSemigroup m t x - (t : ℝ) • x := by
  have hx : x = lp x.fst 0 + lp 0 x.snd := x_ext (by simp [lp]) (by simp [lp])
  obtain ⟨hdom2, heq2⟩ := int_ageInt_homog m t x.snd
  let d1 : (ageOperator m).domain := eqDom (intBdSob m (t : ℝ) x.fst)
  let d2 : (ageOperator m).domain := ⟨_, hdom2⟩
  have hd_eq : (⟨∫ s in Ioc 0 (t : ℝ), SA m (toNN s) x,
      integral_ageIntegratedSemigroup_mem_domain m t x⟩ : (ageOperator m).domain) = d1 + d2 :=
    Subtype.ext <| by rw [Submodule.coe_add]; simpa only [d1, d2, coe_ageSobolevEquivDomain,
      ageSobolevToStateCLM_apply] using int_ageInt_split m t x
  rw [hd_eq, (ageOperator m).map_add, ageOp_intBdSob m x.fst t, heq2]
  conv_rhs => rw [hx, map_add, smul_add]
  change ageIntegratedSemigroup m t (lp x.fst 0) - _ + _ = _; module
private noncomputable def birthArg (b : ℝ → ℝ) (hb : MemLp b ⊤ μ₀) :
    ℝ × StateSpaceZero →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ StateSpaceZero).prod
    (((birthIntegralCLM b hb).comp (WithLp.sndL 1 ℝ ℝ L1)).comp
      (X₀.subtypeL.comp (ContinuousLinearMap.snd ℝ ℝ StateSpaceZero)))
private noncomputable def scalarToState : ℝ →L[ℝ] StateSpace :=
  ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ L1).symm : ℝ × L1 →L[ℝ] StateSpace).comp (.inl ℝ ℝ _)
private lemma birthMap_comp (b : ℝ → ℝ) (hb : MemLp b ⊤ μ₀) (f : ℝ × ℝ → ℝ) :
    birthMap b f = scalarToState ∘ f ∘ birthArg b hb := by
  ext p : 1; rw [birthMap_def]
  change _ = lp (f (p.1, birthIntegralCLM b hb (p.2 : StateSpace).snd)) 0
  rw [birthIntegralCLM_apply]

/-- `C²` regularity of `H : ℝ × X₀ → X` when `b ∈ L^∞((0, ∞), ℝ)` and `f ∈ C²(ℝ × ℝ, ℝ)`. -/
theorem contDiff_birthMap {b : ℝ → ℝ} (hb : MemLp b ⊤ halfLineMeasure)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (birthMap b f) := by
  rw [birthMap_comp b hb f]; exact scalarToState.contDiff.comp (hf.comp (birthArg b hb).contDiff)

/-- Lipschitz continuity of `H` on every closed ball `closedBall 0 R ⊂ ℝ × X₀`. -/
theorem lipschitzOnWith_birthMap_closedBall {b : ℝ → ℝ} (hb : MemLp b ⊤ halfLineMeasure)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (birthMap b f) (Metric.closedBall 0 R) := by
  let L := birthArg b hb; let R' : ℝ := ‖L‖ * max R 0
  have hmaps : MapsTo L (Metric.closedBall 0 R) (Metric.closedBall 0 R') := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hp ⊢
    exact (L.le_opNorm p).trans
      (mul_le_mul_of_nonneg_left (hp.trans (le_max_left R 0)) (norm_nonneg L))
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R').exists_bound_of_continuousOn
    (hf1.continuous_fderiv (by simp)).continuousOn
  let M₀ : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hlip_f : LipschitzOnWith M₀ f (Metric.closedBall 0 R') :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun x _ ↦ hf1.differentiable (by simp) x)
      (fun x hx ↦ NNReal.coe_le_coe.mp ((hM x hx).trans (le_max_left M 0))) (convex_closedBall 0 R')
  refine ⟨‖scalarToState‖₊ * (M₀ * ‖L‖₊), ?_⟩; rw [birthMap_comp b hb f]
  exact scalarToState.lipschitzWith.comp_lipschitzOnWith
    (hlip_f.comp L.lipschitzWith.lipschitzOnWith hmaps)

/-- Exponential age profile `a ↦ w e^{-m a}` as an element of `W^{1,1}((0, ∞), ℝ)` for `m > 0`. -/
noncomputable def equilibriumAgeSobolev (m : ℝ) (hm : 0 < m) (w : ℝ) : AgeSobolev :=
  have hexp : IntegrableOn (fun a ↦ Real.exp (-m * a)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0
  ageSobolevOfFTC (by fun_prop : Continuous fun a ↦ w * Real.exp (-m * a)).continuousOn
    (memLp_one_iff_integrable.mpr (hexp.const_mul w))
    (memLp_one_iff_integrable.mpr ((hexp.const_mul w).const_mul (-m)))
    fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((((hasDerivAt_id t).const_mul (-m)).exp).const_mul w).congr_deriv
        (by simp only [id_eq]; ring))
      ((by fun_prop : Continuous fun t ↦ -m * (w * Real.exp (-m * t))).intervalIntegrable a b)).symm

@[simp] theorem ageEval_equilibriumAgeSobolev (m : ℝ) (hm : 0 < m) (w : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ageEval (equilibriumAgeSobolev m hm w) a = w * Real.exp (-m * a) :=
  ageEval_ageSobolevOfFTC _ _ _ _ ha

/-- Almost-everywhere value formula for `equilibriumAgeSobolev`. -/
theorem value_equilibriumAgeSobolev_ae (m : ℝ) (hm : 0 < m) (w : ℝ) :
    (TauCeti.W1p.value (equilibriumAgeSobolev m hm w) : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun a ↦ w * Real.exp (-m * a) := value_ageSobolevOfFTC_ae _ _ _ _

/-- Almost-everywhere weak-gradient formula for `equilibriumAgeSobolev`. -/
theorem gradient_equilibriumAgeSobolev_ae (m : ℝ) (hm : 0 < m) (w : ℝ) :
    (TauCeti.W1p.gradient (equilibriumAgeSobolev m hm w) : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun a ↦ -m * (w * Real.exp (-m * a)) := gradient_ageSobolevOfFTC_ae _ _ _ _
private noncomputable abbrev eqSob := equilibriumAgeSobolev
private lemma ageOp_eqSob (m : ℝ) (hm : 0 < m) (w : ℝ) :
    ageOperator m (eqDom (eqSob m hm w)) = lp (-w) 0 := by
  let ψ := eqSob m hm w; rw [ageOperator_apply_equiv, ageEval_equilibriumAgeSobolev m hm w le_rfl]
  refine x_ext (by simp [lp]) ?_; change -gradient ψ - m • value ψ = 0; apply Lp.ext
  filter_upwards [Lp.coeFn_sub (-gradient ψ) (m • value ψ), Lp.coeFn_neg (gradient ψ),
    Lp.coeFn_smul m (value ψ), gradient_equilibriumAgeSobolev_ae m hm w,
    value_equilibriumAgeSobolev_ae m hm w, Lp.coeFn_zero ℝ 1 μ₀] with a h1 h2 h3 hg hv hz
  rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, Pi.smul_apply, smul_eq_mul, hg, hv, hz,
    Pi.zero_apply]; ring
private lemma birthInt_eqSob {m : ℝ} (hm : 0 < m) {b : ℝ → ℝ}
    (hχ : ∫ a in Ioi (0 : ℝ), fertilityKernel m b a = 1) (w : ℝ) :
    birthIntegral b (value (eqSob m hm w)) = w := by
  rw [birthIntegral_def, show ∫ a, b a * value (eqSob m hm w) a ∂μ₀ =
      ∫ a, w * fertilityKernel m b a ∂μ₀ from
    integral_congr_ae ((value_equilibriumAgeSobolev_ae m hm w).mono fun a ha ↦ by
      dsimp only at ha ⊢; rw [ha, fertilityKernel_apply]; ring),
    integral_const_mul, μ₀_eq, hχ, mul_one]

/-- Equilibrium state `v̄_ν = (0, ū_ν) ∈ X₀` associated to `w̄_ν` for `m > 0`. -/
noncomputable def equilibriumState (m : ℝ) (hm : 0 < m) (wBar : ℝ → ℝ) (ν : ℝ) : StateSpaceZero :=
  ⟨ageSobolevToStateCLM (equilibriumAgeSobolev m hm (wBar ν)),
    ageOperatorDomain_le_stateSpaceZeroSubmodule ⟨_, rfl⟩⟩

@[simp] theorem coe_equilibriumState (m : ℝ) (hm : 0 < m) (wBar : ℝ → ℝ) (ν : ℝ) :
    (equilibriumState m hm wBar ν : StateSpace) =
      ageSobolevToStateCLM (equilibriumAgeSobolev m hm (wBar ν)) := by rfl

/-- Almost-everywhere age-density formula for the second component of `equilibriumState`. -/
theorem equilibriumState_snd_ae (m : ℝ) (hm : 0 < m) (wBar : ℝ → ℝ) (ν : ℝ) :
    ((equilibriumState m hm wBar ν : StateSpace).snd : ℝ → ℝ) =ᵐ[halfLineMeasure]
      equilibriumDensity m wBar ν := by
  rw [coe_equilibriumState, ageSobolevToStateCLM_apply, WithLp.toLp_snd]
  exact (value_equilibriumAgeSobolev_ae m hm (wBar ν)).mono fun a ha ↦ by
    rw [ha, equilibriumDensity_apply]
private noncomputable abbrev eqSt := equilibriumState

/-- Stationary equilibrium characterization `A v + H(ν, v) = 0` in `X₀`. -/
theorem isEquilibrium_iff_exists_const {m : ℝ} (hm : 0 < m) {b : ℝ → ℝ}
    (hχ : ∫ a in Ioi (0 : ℝ), fertilityKernel m b a = 1)
    (f : ℝ × ℝ → ℝ) (ν : ℝ) (v : StateSpaceZero) :
    (∃ hv : (v : StateSpace) ∈ (ageOperator m).domain,
      ageOperator m ⟨(v : StateSpace), hv⟩ + birthMap b f (ν, v) = 0) ↔
      ∃ w : ℝ, w = f (ν, w) ∧ v = ⟨ageSobolevToStateCLM (equilibriumAgeSobolev m hm w),
        ageOperatorDomain_le_stateSpaceZeroSubmodule ⟨_, rfl⟩⟩ := by
  constructor
  · rintro ⟨hv, heq⟩; let ψ : AgeSobolev := eqDom.symm ⟨(v : StateSpace), hv⟩
    have hψ_dom : (⟨(v : StateSpace), hv⟩ : (ageOperator m).domain) = eqDom ψ :=
      (eqDom.apply_symm_apply _).symm
    have heq' : ageOperator m (eqDom ψ) + birthMap b f (ν, v) = 0 := hψ_dom ▸ heq
    have hfst := congrArg WithLp.fst heq'; have hsnd := congrArg WithLp.snd heq'
    simp only [WithLp.add_fst, WithLp.zero_fst, ageOperator_apply_equiv, WithLp.toLp_fst,
      birthMap_fst] at hfst
    simp only [WithLp.add_snd, WithLp.zero_snd, ageOperator_apply_equiv, WithLp.toLp_snd,
      birthMap_snd, add_zero] at hsnd
    let w : ℝ := ageEval ψ 0
    let v_eq : StateSpaceZero := ⟨toX (eqSob m hm w),
      ageOperatorDomain_le_stateSpaceZeroSubmodule ⟨_, rfl⟩⟩
    have hv_eq_dom : (v_eq : StateSpace) ∈ (ageOperator m).domain := ⟨_, rfl⟩
    have hA_diff : ageOperator m ⟨((v - v_eq : StateSpaceZero) : StateSpace),
        (ageOperator m).domain.sub_mem hv hv_eq_dom⟩ = 0 := by
      rw [show (⟨((v - v_eq : StateSpaceZero) : StateSpace), _⟩ : (ageOperator m).domain) =
          ⟨(v : StateSpace), hv⟩ - ⟨(v_eq : StateSpace), hv_eq_dom⟩ from rfl,
        (ageOperator m).map_sub, show (⟨(v_eq : StateSpace), hv_eq_dom⟩ : (ageOperator m).domain) =
          eqDom (eqSob m hm w) from Subtype.ext (by simp [v_eq]),
        ageOp_eqSob m hm w, hψ_dom, ageOperator_apply_equiv]
      exact x_ext (by simp [w, lp]) (by simpa [lp] using hsnd)
    have hres0 : (0 : ℝ) ∈ LinearPMap.resolventSet (ageOperatorPart m) :=
      ageSemigroup_generator_eq m ▸ (TS m).mem_resolventSet_generator (hb_ageSemigroup m)
        (neg_lt_zero.mpr hm)
    have hzero : (⟨v - v_eq, ⟨(ageOperator m).domain.sub_mem hv hv_eq_dom,
        hA_diff ▸ X₀.zero_mem⟩⟩ : (ageOperatorPart m).domain) = 0 :=
      LinearPMap.eq_zero_of_apply_eq_smul hres0 _ <| by
        rw [zero_smul]; exact Subtype.ext ((coe_ageOperatorPart_apply m _ _).trans hA_diff)
    have hv_eq_v : v = v_eq := sub_eq_zero.mp (congrArg Subtype.val hzero)
    refine ⟨w, ?_, hv_eq_v⟩
    rw [hv_eq_v, show (v_eq : StateSpace).snd = value (eqSob m hm w) by simp [v_eq],
      birthInt_eqSob hm hχ w] at hfst; linarith
  · rintro ⟨w, hw, rfl⟩
    have hv : toX (eqSob m hm w) ∈ (ageOperator m).domain := ⟨eqSob m hm w, rfl⟩; refine ⟨hv, ?_⟩
    rw [show (⟨toX (eqSob m hm w), hv⟩ : (ageOperator m).domain) =
        eqDom (eqSob m hm w) from Subtype.ext (by simp), ageOp_eqSob m hm w]
    refine x_ext ?_ (by simp [lp])
    change -w + (birthMap b f (ν, ⟨toX (eqSob m hm w), _⟩)).fst = 0
    rw [birthMap_fst, Subtype.coe_mk, ageSobolevToStateCLM_apply, WithLp.toLp_snd,
      birthInt_eqSob hm hχ w]; linarith

/-- Each point `v̄_ν` along an equilibrium branch defines a constant global `C¹` solution. -/
theorem isAbstractCauchySolution_equilibrium {m : ℝ} (hm : 0 < m) {b : ℝ → ℝ}
    (hχ : ∫ a in Ioi (0 : ℝ), fertilityKernel m b a = 1)
    {f : ℝ × ℝ → ℝ} {I : Set ℝ} {wBar : ℝ → ℝ} (hBranch : IsEquilibriumBranch f I wBar)
    {ν : ℝ} (hν : ν ∈ I) :
    IsAbstractCauchySolution m b f ν (fun _ ↦ equilibriumState m hm wBar ν) where
  contDiff := contDiff_const
  mem_domain _ := ⟨equilibriumAgeSobolev m hm (wBar ν), rfl⟩
  deriv_eq _ := by
    rw [deriv_const]
    exact ((isEquilibrium_iff_exists_const hm hχ f ν (eqSt m hm wBar ν)).mpr
      ⟨wBar ν, hBranch.fixedPoint_eq ν hν, rfl⟩).choose_spec.symm

/-- Fréchet derivative of `v ↦ H(ν, v)` on `X₀` at `v̄_ν`. -/
theorem hasFDerivAt_birthMap_equilibrium {m : ℝ} (hm : 0 < m) {b : ℝ → ℝ}
    (hb : MemLp b ⊤ halfLineMeasure) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hχ : ∫ a in Ioi (0 : ℝ), fertilityKernel m b a = 1) (wBar : ℝ → ℝ) (ν : ℝ) :
    HasFDerivAt (fun v : StateSpaceZero ↦ birthMap b f (ν, v))
      ((linearizedBirthCLM b hb f wBar ν).comp stateSpaceZeroSubmodule.subtypeL)
      (equilibriumState m hm wBar ν) := by
  let L₀ : StateSpaceZero →L[ℝ] ℝ :=
    (birthIntegralCLM b hb).comp ((WithLp.sndL 1 ℝ ℝ _).comp X₀.subtypeL)
  have hL₀ : L₀ (eqSt m hm wBar ν) = wBar ν := by
    change birthIntegralCLM b hb (eqSt m hm wBar ν : StateSpace).snd = wBar ν
    rw [coe_equilibriumState, ageSobolevToStateCLM_apply, WithLp.toLp_snd, birthIntegralCLM_apply]
    exact birthInt_eqSob hm hχ (wBar ν)
  have hdf : HasDerivAt (fun y : ℝ ↦ f (ν, y)) (partialW f ν (wBar ν)) (L₀ (eqSt m hm wBar ν)) := by
    rw [hL₀, partialW_def]
    exact (((hf.comp (contDiff_const.prodMk contDiff_id)).of_le one_le_two).differentiable
      (by simp) (wBar ν)).hasDerivAt
  have hcomp : HasFDerivAt (fun v : StateSpaceZero ↦ scalarToState (f (ν, L₀ v)))
      (scalarToState.comp (partialW f ν (wBar ν) • L₀)) (eqSt m hm wBar ν) :=
    scalarToState.hasFDerivAt.comp (eqSt m hm wBar ν)
      (hdf.comp_hasFDerivAt (eqSt m hm wBar ν) L₀.hasFDerivAt)
  have hfun : (fun v : StateSpaceZero ↦ scalarToState (f (ν, L₀ v))) =
      fun v : StateSpaceZero ↦ birthMap b f (ν, v) := by
    ext v : 1; rw [birthMap_def]
    change lp (f (ν, birthIntegralCLM b hb (v : StateSpace).snd)) 0 = _; rw [birthIntegralCLM_apply]
  have hclm : scalarToState.comp (partialW f ν (wBar ν) • L₀) =
      (linearizedBirthCLM b hb f wBar ν).comp X₀.subtypeL := by
    ext v : 1; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      linearizedBirthCLM_apply]
    change lp (partialW f ν (wBar ν) * birthIntegralCLM b hb (v : StateSpace).snd) 0 = _
    simp [birthIntegralCLM_apply, lp]
  rwa [hfun, hclm] at hcomp

end Papers.arxiv_2105_07478
