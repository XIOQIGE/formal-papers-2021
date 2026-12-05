module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_07989.Preisach.Operators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Phase Space `U`, Positive Invariance, Grönwall Stability, and Global Well-Posedness

This submodule builds on `Preisach.Relay` and `Preisach.Operators` to formalize the metric phase
space `U ⊂ ℝ² × L¹(Π; ℝ)`, positive invariance of the simplex `sirSimplex`, Grönwall stability,
and global forward existence and uniqueness for the coupled SIR–Preisach ODE system from §3.2–3.3
and §6.1 of Dmitrii Rachinskii and Samiha Rouf (`arXiv:2103.07989v1`), under standard Lean axioms:

- `PreisachPhasePoint`, `phaseToProdL1`, `phaseDist_eq`: the phase space `U` over `sirSimplex` and
  the metric induced by `ℝ² × L¹(Π; ℝ)`.
- `IsPreisachSIRSolutionOn`, `IsPreisachSIRSolution`: coupled SIR–Preisach ODE solutions on
  `[0, T]` and `[0, ∞)`, and equivalence with the Volterra integral formulation.
- `sirSimplex_invariant_on`, `sirSimplex_invariant`: positive invariance of `sirSimplex` and
  persistence of relay compatibility along any solution.
- `preisachSIR_gronwall_bound`, `existsUnique_preisachSIRSolutionOn`,
  `existsUnique_preisachSIRSolution`: Grönwall stability, uniform Picard–Lindelöf contraction,
  semigroup concatenation, and global existence and uniqueness on `[0, ∞)`.

## Source correspondence

- Source file: `Paper_copy.tex` (`arXiv:2103.07989v1`).
- Section 3.3 & Appendix 6.1 (lines 475–499, 839–845): `PreisachPhasePoint`,
  `infectionFreeEquilibrium`, `IsPreisachSIRSolution`, `sirSimplex_invariant`,
  `preisachSIR_gronwall_bound`, and `existsUnique_preisachSIRSolution`.

## Formalization notes

None in this submodule.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2103_07989

/-! ### 8. Metric Phase Space `U ⊂ ℝ² × L¹(Π; ℝ)` -/

theorem integrableOn_of_isCompatibleInit {i₀ : ℝ} {r₀ : (ℝ × ℝ) → ℝ}
    (hr₀ : IsCompatibleInit i₀ r₀) :
    IntegrableOn r₀ preisachTriangle volume := by
  have := isFiniteMeasure_restrict_preisachTriangle
  refine MeasureTheory.Integrable.of_bound hr₀.1.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with α hα
  rw [Real.norm_eq_abs]
  rcases (hr₀.2 α hα).1 with h | h <;> simp [h]

/-- A point `(I₀, S₀, r₀) ∈ U` in the phase space of the SIR–Preisach system:
`(I₀, S₀) ∈ sirSimplex` and `r₀` is compatible with `I₀`. -/
structure PreisachPhasePoint where
  /-- Initial infected population density `I₀`. -/
  I₀ : ℝ
  /-- Initial susceptible population density `S₀`. -/
  S₀ : ℝ
  /-- Initial relay state function `r₀ : ℝ × ℝ → ℝ` on `Π`. -/
  r₀ : (ℝ × ℝ) → ℝ
  /-- Nonnegativity `0 ≤ I₀`. -/
  nonneg_I : 0 ≤ I₀
  /-- Nonnegativity `0 ≤ S₀`. -/
  nonneg_S : 0 ≤ S₀
  /-- Simplex total-population bound `I₀ + S₀ ≤ 1`. -/
  sum_le_one : I₀ + S₀ ≤ 1
  /-- Compatibility of `r₀` with `I₀` on `Π`. -/
  compat : IsCompatibleInit I₀ r₀

/-- Natural embedding of `U` into `ℝ² × L¹(Π; ℝ)`. -/
noncomputable def phaseToProdL1 (u : PreisachPhasePoint) :
    (ℝ × ℝ) × ((ℝ × ℝ) →₁[volume.restrict preisachTriangle] ℝ) :=
  ((u.I₀, u.S₀), (integrableOn_of_isCompatibleInit u.compat).toL1 u.r₀)

/-- Induced pseudometric on `U` from `ℝ² × L¹(Π; ℝ)`. -/
noncomputable instance instPseudoMetricSpacePreisachPhasePoint :
    PseudoMetricSpace PreisachPhasePoint :=
  PseudoMetricSpace.induced phaseToProdL1 inferInstance

theorem phaseDist_def (u₁ u₂ : PreisachPhasePoint) :
    dist u₁ u₂ = dist (phaseToProdL1 u₁) (phaseToProdL1 u₂) :=
  rfl

theorem L1_dist_toL1_eq_integral {f g : (ℝ × ℝ) → ℝ}
    (hf : Integrable f (volume.restrict preisachTriangle))
    (hg : Integrable g (volume.restrict preisachTriangle)) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ α in preisachTriangle, |f α - g α| := by
  rw [dist_eq_norm, ← MeasureTheory.Integrable.toL1_sub,
    MeasureTheory.Integrable.norm_toL1_eq_lintegral_norm]
  have h_nn : 0 ≤ᵐ[volume.restrict preisachTriangle] fun α ↦ |f α - g α| :=
    Eventually.of_forall (fun _ ↦ abs_nonneg _)
  have h_ae := (hf.sub hg).aestronglyMeasurable.norm
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae h_nn h_ae]
  simp only [Real.norm_eq_abs]
  rfl

theorem phaseDist_eq (u₁ u₂ : PreisachPhasePoint) :
    dist u₁ u₂ =
      max (max |u₁.I₀ - u₂.I₀| |u₁.S₀ - u₂.S₀|)
        (∫ α in preisachTriangle, |u₁.r₀ α - u₂.r₀ α|) := by
  have hr := L1_dist_toL1_eq_integral (integrableOn_of_isCompatibleInit u₁.compat)
    (integrableOn_of_isCompatibleInit u₂.compat)
  change max (max |u₁.I₀ - u₂.I₀| |u₁.S₀ - u₂.S₀|)
      (dist ((integrableOn_of_isCompatibleInit u₁.compat).integrable.toL1 u₁.r₀)
        ((integrableOn_of_isCompatibleInit u₂.compat).integrable.toL1 u₂.r₀)) = _
  rw [hr]

/-- Infection-free equilibrium `E_* = (0, 1, 0) ∈ U`. -/
def infectionFreeEquilibrium : PreisachPhasePoint where
  I₀ := 0
  S₀ := 1
  r₀ := fun _ ↦ 0
  nonneg_I := le_rfl
  nonneg_S := zero_le_one
  sum_le_one := by norm_num
  compat := by
    refine ⟨measurable_const, fun α hα ↦ ⟨Or.inl rfl, fun _ ↦ rfl, fun _hle ↦ ?_⟩⟩
    exfalso
    linarith [hα.1, hα.2.1]

@[simp, grind =]
theorem infectionFreeEquilibrium_I₀ : infectionFreeEquilibrium.I₀ = 0 := rfl

@[simp, grind =]
theorem infectionFreeEquilibrium_S₀ : infectionFreeEquilibrium.S₀ = 1 := rfl

@[simp, grind =]
theorem infectionFreeEquilibrium_r₀ (α : ℝ × ℝ) : infectionFreeEquilibrium.r₀ α = 0 := rfl

theorem preisachState_congr {r₀₁ r₀₂ : (ℝ × ℝ) → ℝ} {I₁ I₂ : ℝ → ℝ} {t : ℝ} {α : ℝ × ℝ}
    (hr₀_eq : r₀₁ α = r₀₂ α) (hr₀_nn : 0 ≤ r₀₁ α) (hr₀_le : r₀₁ α ≤ 1)
    (hI : ∀ τ ∈ Set.Icc 0 t, I₁ τ = I₂ τ) :
    preisachState r₀₁ I₁ t α = preisachState r₀₂ I₂ t α := by
  refine le_antisymm ?_ ?_
  · exact preisachState_mono (fun τ hτ ↦ (hI τ hτ).le) hr₀_eq.le hr₀_nn (hr₀_eq ▸ hr₀_le)
  · exact preisachState_mono (fun τ hτ ↦ (hI τ hτ).symm.le) hr₀_eq.symm.le
      (hr₀_eq ▸ hr₀_nn) hr₀_le

theorem preisachState_congr_I {r₀ : (ℝ × ℝ) → ℝ} {I₁ I₂ : ℝ → ℝ} {t : ℝ} {α : ℝ × ℝ}
    (hr₀_nn : 0 ≤ r₀ α) (hr₀_le : r₀ α ≤ 1)
    (hI : ∀ τ ∈ Set.Icc 0 t, I₁ τ = I₂ τ) :
    preisachState r₀ I₁ t α = preisachState r₀ I₂ t α :=
  preisachState_congr rfl hr₀_nn hr₀_le hI

/-! ### 9. SIR–Preisach Differential System and Positive Invariance -/

/-- Solution of the coupled SIR–Preisach system on `[0, T]`. -/
def IsPreisachSIRSolutionOn (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (r₀ : (ℝ × ℝ) → ℝ)
    (I S : ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn I (Set.Icc 0 T) ∧ ContinuousOn S (Set.Icc 0 T) ∧
  ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt I (preisachOp Rnat Rint q r₀ I t * S t * I t - I t) (Set.Icc 0 T) t ∧
    HasDerivWithinAt S (-preisachOp Rnat Rint q r₀ I t * S t * I t - ρ * S t + ρ)
      (Set.Icc 0 T) t

theorem isPreisachSIRSolutionOn_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (r₀ : (ℝ × ℝ) → ℝ)
    (I S : ℝ → ℝ) (T : ℝ) :
    IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ I S T ↔
      ContinuousOn I (Set.Icc 0 T) ∧ ContinuousOn S (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt I (preisachOp Rnat Rint q r₀ I t * S t * I t - I t) (Set.Icc 0 T) t ∧
        HasDerivWithinAt S (-preisachOp Rnat Rint q r₀ I t * S t * I t - ρ * S t + ρ)
          (Set.Icc 0 T) t :=
  Iff.rfl

/-- Global forward solution of the coupled SIR–Preisach system on `[0, ∞)`. -/
def IsPreisachSIRSolution (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (r₀ : (ℝ × ℝ) → ℝ)
    (I S : ℝ → ℝ) : Prop :=
  ContinuousOn I (Set.Ici 0) ∧ ContinuousOn S (Set.Ici 0) ∧
  ∀ t ∈ Set.Ici 0,
    HasDerivWithinAt I (preisachOp Rnat Rint q r₀ I t * S t * I t - I t) (Set.Ici 0) t ∧
    HasDerivWithinAt S (-preisachOp Rnat Rint q r₀ I t * S t * I t - ρ * S t + ρ)
      (Set.Ici 0) t

theorem isPreisachSIRSolution_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (r₀ : (ℝ × ℝ) → ℝ)
    (I S : ℝ → ℝ) :
    IsPreisachSIRSolution Rnat Rint ρ q r₀ I S ↔
      ContinuousOn I (Set.Ici 0) ∧ ContinuousOn S (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici 0,
        HasDerivWithinAt I (preisachOp Rnat Rint q r₀ I t * S t * I t - I t) (Set.Ici 0) t ∧
        HasDerivWithinAt S (-preisachOp Rnat Rint q r₀ I t * S t * I t - ρ * S t + ρ)
          (Set.Ici 0) t :=
  Iff.rfl

theorem isPreisachSIRSolutionOn_of_solution {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ}
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} {T : ℝ}
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S) :
    IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ I S T := by
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
  refine ⟨hsol.1.mono hsub, hsol.2.1.mono hsub, fun t ht ↦ ?_⟩
  have hd := hsol.2.2 t ht.1
  exact ⟨hd.1.mono hsub, hd.2.mono hsub⟩

private lemma continuousOn_rhs_I {Rnat Rint : ℝ} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hI : ContinuousOn I (Set.Icc 0 T)) (hS : ContinuousOn S (Set.Icc 0 T))
    (hr₀ : IsCompatibleInit (I 0) r₀) :
    ContinuousOn (fun t ↦ preisachOp Rnat Rint q r₀ I t * S t * I t - I t) (Set.Icc 0 T) :=
  (((continuousOn_preisachOp_Icc hq hT hI hr₀).mul hS).mul hI).sub hI

private lemma continuousOn_rhs_S {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hI : ContinuousOn I (Set.Icc 0 T)) (hS : ContinuousOn S (Set.Icc 0 T))
    (hr₀ : IsCompatibleInit (I 0) r₀) :
    ContinuousOn (fun t ↦ -preisachOp Rnat Rint q r₀ I t * S t * I t - ρ * S t + ρ)
      (Set.Icc 0 T) :=
  ((((((continuousOn_preisachOp_Icc hq hT hI hr₀).neg).mul hS).mul hI).sub
    (continuousOn_const.mul hS)).add continuousOn_const)

private lemma intervalIntegral_hasDerivWithinAt_Icc {f : ℝ → ℝ} {T t : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, f τ) (f t) (Set.Icc 0 T) t := by
  have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hint : IntervalIntegrable f volume 0 t := (hf.mono hsub).intervalIntegrable_of_Icc ht.1
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

theorem isPreisachSIRSolutionOn_iff_integral {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr₀ : IsCompatibleInit (I 0) r₀) :
    IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ I S T ↔
      ContinuousOn I (Set.Icc 0 T) ∧ ContinuousOn S (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        I t = I 0 + ∫ τ in (0 : ℝ)..t, (preisachOp Rnat Rint q r₀ I τ * S τ * I τ - I τ) ∧
        S t = S 0 +
          ∫ τ in (0 : ℝ)..t, (-preisachOp Rnat Rint q r₀ I τ * S τ * I τ - ρ * S τ + ρ) := by
  constructor
  · rintro ⟨hIc, hSc, hderiv⟩
    refine ⟨hIc, hSc, fun t ht ↦ ?_⟩
    have hfI := continuousOn_rhs_I (Rnat := Rnat) (Rint := Rint) hq hT hIc hSc hr₀
    have hfS := continuousOn_rhs_S (Rnat := Rnat) (Rint := Rint) (ρ := ρ) hq hT hIc hSc hr₀
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
    have hintI : IntervalIntegrable
        (fun τ ↦ preisachOp Rnat Rint q r₀ I τ * S τ * I τ - I τ) volume 0 t :=
      (hfI.mono hsub).intervalIntegrable_of_Icc ht.1
    have hintS : IntervalIntegrable
        (fun τ ↦ -preisachOp Rnat Rint q r₀ I τ * S τ * I τ - ρ * S τ + ρ) volume 0 t :=
      (hfS.mono hsub).intervalIntegrable_of_Icc ht.1
    have hIeq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hIc.mono hsub)
      (fun τ hτ ↦ ((hderiv τ (hsub ⟨hτ.1.le, hτ.2.le⟩)).1.mono hsub).mono_of_mem_nhdsWithin
        (by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Set.Iio t, isOpen_Iio.mem_nhds hτ.2,
            fun x ⟨hx1, hx2⟩ ↦ ⟨hτ.1.le.trans hx2.le, hx1.le⟩⟩))
      hintI
    have hSeq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hSc.mono hsub)
      (fun τ hτ ↦ ((hderiv τ (hsub ⟨hτ.1.le, hτ.2.le⟩)).2.mono hsub).mono_of_mem_nhdsWithin
        (by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Set.Iio t, isOpen_Iio.mem_nhds hτ.2,
            fun x ⟨hx1, hx2⟩ ↦ ⟨hτ.1.le.trans hx2.le, hx1.le⟩⟩))
      hintS
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hIc, hSc, hint⟩
    refine ⟨hIc, hSc, fun t ht ↦ ?_⟩
    have hfI := continuousOn_rhs_I (Rnat := Rnat) (Rint := Rint) hq hT hIc hSc hr₀
    have hfS := continuousOn_rhs_S (Rnat := Rnat) (Rint := Rint) (ρ := ρ) hq hT hIc hSc hr₀
    have hdI := (intervalIntegral_hasDerivWithinAt_Icc hfI ht).const_add (I 0)
    have hdS := (intervalIntegral_hasDerivWithinAt_Icc hfS ht).const_add (S 0)
    exact ⟨hdI.congr (fun τ hτ ↦ (hint τ hτ).1) (hint t ht).1,
      hdS.congr (fun τ hτ ↦ (hint τ hτ).2) (hint t ht).2⟩

private lemma isConst_of_hasDerivWithinAt_Icc_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, f t = f 0 := by
  have h_mono : MonotoneOn f (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hf
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have h_anti : MonotoneOn (fun t ↦ (-1 : ℝ) * f t) (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (continuousOn_const.mul hf) (f' := fun _ ↦ 0) ?_ (fun _ _ ↦ le_rfl)
    intro t ht
    simpa using ((hd t (interior_subset ht)).const_mul (-1 : ℝ)).mono interior_subset
  intro t ht
  exact le_antisymm (by have := h_anti ⟨le_rfl, hT⟩ ht ht.1; linarith)
    (h_mono ⟨le_rfl, hT⟩ ht ht.1)

/-- Positive invariance of `D` and relay-compatibility persistence on `[0, T]`. -/
theorem sirSimplex_invariant_on {Rnat Rint ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hsol : IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ I S T)
    (hr₀ : IsCompatibleInit (I 0) r₀) (h0 : (I 0, S 0) ∈ sirSimplex) :
    ∀ t ∈ Set.Icc 0 T, (I t, S t) ∈ sirSimplex ∧
      IsCompatibleInit (I t) (preisachState r₀ I t) := by
  have hR_cont : ContinuousOn (preisachOp Rnat Rint q r₀ I) (Set.Icc 0 T) :=
    continuousOn_preisachOp_Icc hq hT hsol.1 hr₀
  let fI : ℝ → ℝ := fun τ ↦ preisachOp Rnat Rint q r₀ I τ * S τ - 1
  have hfI_cont : ContinuousOn fI (Set.Icc 0 T) :=
    (hR_cont.mul hsol.2.1).sub continuousOn_const
  let hI : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, fI τ
  have hhI_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt hI (fI t) (Set.Icc 0 T) t :=
    fun t ht ↦ intervalIntegral_hasDerivWithinAt_Icc hfI_cont ht
  have hhI_cont : ContinuousOn hI (Set.Icc 0 T) :=
    fun t ht ↦ (hhI_deriv t ht).continuousWithinAt
  have hI_pos_part : ∀ t ∈ Set.Icc 0 T, 0 ≤ I t := by
    let gI : ℝ → ℝ := fun t ↦ I t * Real.exp (-hI t)
    have hgI_cont : ContinuousOn gI (Set.Icc 0 T) :=
      hsol.1.mul (Real.continuous_exp.comp_continuousOn hhI_cont.neg)
    have hgI_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt gI 0 (Set.Icc 0 T) t := by
      intro t ht
      have h_exp : HasDerivWithinAt (fun τ ↦ Real.exp (-hI τ))
          ((-fI t) * Real.exp (-hI t)) (Set.Icc 0 T) t := by
        have hcomp := (Real.hasDerivAt_exp (-hI t)).comp_hasDerivWithinAt t (hhI_deriv t ht).neg
        simpa only [Function.comp_def, Pi.neg_apply, mul_comm] using hcomp
      have h_prod := (hsol.2.2 t ht).1.mul h_exp
      convert h_prod using 1
      dsimp [fI]
      ring
    intro t ht
    have h_eq := isConst_of_hasDerivWithinAt_Icc_zero hT hgI_cont hgI_deriv t ht
    have hhI0 : hI 0 = 0 := intervalIntegral.integral_same
    have hg0 : gI 0 = I 0 := by simp [gI, hhI0]
    have hIt_eq : I t = I 0 * Real.exp (hI t) := by
      have h_mul : I t * Real.exp (-hI t) = I 0 := by simpa [gI, hg0] using h_eq
      calc I t = (I t * Real.exp (-hI t)) * Real.exp (hI t) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = I 0 * Real.exp (hI t) := by rw [h_mul]
    rw [hIt_eq]
    exact mul_nonneg h0.1 (Real.exp_pos _).le
  let fS : ℝ → ℝ := fun τ ↦ preisachOp Rnat Rint q r₀ I τ * I τ + ρ
  have hfS_cont : ContinuousOn fS (Set.Icc 0 T) :=
    (hR_cont.mul hsol.1).add continuousOn_const
  let hS : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, fS τ
  have hhS_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt hS (fS t) (Set.Icc 0 T) t :=
    fun t ht ↦ intervalIntegral_hasDerivWithinAt_Icc hfS_cont ht
  have hhS_cont : ContinuousOn hS (Set.Icc 0 T) :=
    fun t ht ↦ (hhS_deriv t ht).continuousWithinAt
  have hS_pos_part : ∀ t ∈ Set.Icc 0 T, 0 ≤ S t := by
    let gS : ℝ → ℝ := fun t ↦ S t * Real.exp (hS t)
    have hgS_cont : ContinuousOn gS (Set.Icc 0 T) :=
      hsol.2.1.mul (Real.continuous_exp.comp_continuousOn hhS_cont)
    have hgS_mono : MonotoneOn gS (Set.Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hgS_cont
        (f' := fun t ↦ ρ * Real.exp (hS t)) ?_ ?_
      · intro t ht
        have ht_icc := interior_subset ht
        have h_exp : HasDerivWithinAt (fun τ ↦ Real.exp (hS τ))
            (fS t * Real.exp (hS t)) (Set.Icc 0 T) t := by
          have hcomp := (Real.hasDerivAt_exp (hS t)).comp_hasDerivWithinAt t (hhS_deriv t ht_icc)
          simpa only [Function.comp_def, mul_comm] using hcomp
        have h_prod := ((hsol.2.2 t ht_icc).2.mul h_exp).mono interior_subset
        convert h_prod using 1
        dsimp [fS]
        ring
      · intro t _
        exact mul_nonneg hρ₀ (Real.exp_pos _).le
    intro t ht
    have hhS0 : hS 0 = 0 := intervalIntegral.integral_same
    have hg0 : gS 0 = S 0 := by simp [gS, hhS0]
    have h_le := hgS_mono ⟨le_rfl, hT⟩ ht ht.1
    rw [hg0] at h_le
    have h_nonneg : 0 ≤ S t * Real.exp (hS t) := h0.2.1.trans h_le
    exact nonneg_of_mul_nonneg_left h_nonneg (Real.exp_pos _)
  have hSum_le : ∀ t ∈ Set.Icc 0 T, I t + S t ≤ 1 := by
    let gW : ℝ → ℝ := fun t ↦ (1 - I t - S t) * Real.exp (ρ * t)
    have hgW_cont : ContinuousOn gW (Set.Icc 0 T) :=
      ((continuousOn_const.sub hsol.1).sub hsol.2.1).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
    have hgW_mono : MonotoneOn gW (Set.Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hgW_cont
        (f' := fun t ↦ (1 - ρ) * I t * Real.exp (ρ * t)) ?_ ?_
      · intro t ht
        have ht_icc := interior_subset ht
        have h1 : HasDerivWithinAt (fun τ ↦ 1 - I τ - S τ)
            (-(preisachOp Rnat Rint q r₀ I t * S t * I t - I t) -
              (-preisachOp Rnat Rint q r₀ I t * S t * I t - ρ * S t + ρ))
            (Set.Icc 0 T) t := by
          convert ((hasDerivWithinAt_const t (Set.Icc 0 T) 1).sub
            (hsol.2.2 t ht_icc).1).sub (hsol.2.2 t ht_icc).2 using 1
          ring
        have h2 : HasDerivWithinAt (fun τ ↦ Real.exp (ρ * τ)) (ρ * Real.exp (ρ * t))
            (Set.Icc 0 T) t := by
          have hlin : HasDerivWithinAt (fun τ ↦ ρ * τ) ρ (Set.Icc 0 T) t := by
            simpa using (hasDerivWithinAt_id t (Set.Icc 0 T)).const_mul ρ
          have hcomp := (Real.hasDerivAt_exp (ρ * t)).comp_hasDerivWithinAt t hlin
          simpa only [Function.comp_def, mul_comm] using hcomp
        have h_prod := (h1.mul h2).mono interior_subset
        convert h_prod using 1
        ring
      · intro t ht
        have hIt_nn := hI_pos_part t (interior_subset ht)
        have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
        exact mul_nonneg (mul_nonneg h1ρ hIt_nn) (Real.exp_pos _).le
    intro t ht
    have hg0 : gW 0 = 1 - I 0 - S 0 := by simp [gW]
    have h_le := hgW_mono ⟨le_rfl, hT⟩ ht ht.1
    rw [hg0] at h_le
    have h0_diff : 0 ≤ 1 - I 0 - S 0 := by linarith [h0.2.2]
    have h_nonneg : 0 ≤ (1 - I t - S t) * Real.exp (ρ * t) := h0_diff.trans h_le
    have h_diff_nn := nonneg_of_mul_nonneg_left h_nonneg (Real.exp_pos _)
    linarith
  intro t ht
  refine ⟨⟨hI_pos_part t ht, hS_pos_part t ht, hSum_le t ht⟩, ?_⟩
  exact isCompatibleInit_preisachState ht.1
    (hsol.1.mono fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩) hr₀

theorem sirSimplex_invariant {Rnat Rint ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ}
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S)
    (hr₀ : IsCompatibleInit (I 0) r₀) (h0 : (I 0, S 0) ∈ sirSimplex) :
    ∀ t ∈ Set.Ici 0, (I t, S t) ∈ sirSimplex ∧
      IsCompatibleInit (I t) (preisachState r₀ I t) := by
  intro t ht
  have hT : 0 ≤ t := Set.mem_Ici.mp ht
  exact sirSimplex_invariant_on hρ₀ hρ₁ hq hT
    (isPreisachSIRSolutionOn_of_solution hsol) hr₀ h0 t ⟨hT, le_rfl⟩

/-! ### 10. Grönwall Stability and Global Existence / Uniqueness -/

private lemma sir_rhs_diff_le {R₁ R₂ S₁ I₁ S₂ I₂ ρ Rnat MI MS ΔR ΔS ΔI : ℝ}
    (hρ₀ : 0 ≤ ρ) (hR₁ : |R₁| ≤ Rnat) (hS₁ : |S₁| ≤ MS) (hI₂ : |I₂| ≤ MI) (hS₂ : |S₂| ≤ MS)
    (hdR : |R₁ - R₂| ≤ ΔR) (hdS : |S₁ - S₂| ≤ ΔS) (hdI : |I₁ - I₂| ≤ ΔI) :
    |(R₁ * S₁ * I₁ - I₁) - (R₂ * S₂ * I₂ - I₂)| ≤
      ΔR * MS * MI + Rnat * ΔS * MI + Rnat * MS * ΔI + ΔI ∧
    |(-R₁ * S₁ * I₁ - ρ * S₁ + ρ) - (-R₂ * S₂ * I₂ - ρ * S₂ + ρ)| ≤
      ΔR * MS * MI + Rnat * ΔS * MI + Rnat * MS * ΔI + ρ * ΔS := by
  have h0R : 0 ≤ Rnat := (abs_nonneg R₁).trans hR₁
  have h0S : 0 ≤ MS := (abs_nonneg S₁).trans hS₁
  have h0I : 0 ≤ MI := (abs_nonneg I₂).trans hI₂
  have h0ΔR : 0 ≤ ΔR := (abs_nonneg _).trans hdR
  have h0ΔS : 0 ≤ ΔS := (abs_nonneg _).trans hdS
  have h0ΔI : 0 ≤ ΔI := (abs_nonneg _).trans hdI
  have h_alg1 : (R₁ * S₁ * I₁ - I₁) - (R₂ * S₂ * I₂ - I₂) =
      (R₁ - R₂) * S₂ * I₂ + R₁ * (S₁ - S₂) * I₂ + R₁ * S₁ * (I₁ - I₂) - (I₁ - I₂) := by
    ring
  have h_alg2 : (-R₁ * S₁ * I₁ - ρ * S₁ + ρ) - (-R₂ * S₂ * I₂ - ρ * S₂ + ρ) =
      -(R₁ - R₂) * S₂ * I₂ - R₁ * (S₁ - S₂) * I₂ - R₁ * S₁ * (I₁ - I₂) - ρ * (S₁ - S₂) := by
    ring
  constructor
  · rw [h_alg1]
    have htri :
        |(R₁ - R₂) * S₂ * I₂ + R₁ * (S₁ - S₂) * I₂ + R₁ * S₁ * (I₁ - I₂) - (I₁ - I₂)| ≤
          |R₁ - R₂| * |S₂| * |I₂| + |R₁| * |S₁ - S₂| * |I₂| +
            |R₁| * |S₁| * |I₁ - I₂| + |I₁ - I₂| := by
      calc _ ≤ |(R₁ - R₂) * S₂ * I₂ + R₁ * (S₁ - S₂) * I₂ + R₁ * S₁ * (I₁ - I₂)| +
            |I₁ - I₂| := abs_sub _ _
        _ ≤ |(R₁ - R₂) * S₂ * I₂ + R₁ * (S₁ - S₂) * I₂| + |R₁ * S₁ * (I₁ - I₂)| +
            |I₁ - I₂| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by
            have h1 : |(R₁ - R₂) * S₂ * I₂ + R₁ * (S₁ - S₂) * I₂| ≤
                |R₁ - R₂| * |S₂| * |I₂| + |R₁| * |S₁ - S₂| * |I₂| := by
              calc _ ≤ |(R₁ - R₂) * S₂ * I₂| + |R₁ * (S₁ - S₂) * I₂| := abs_add_le _ _
                _ = _ := by simp only [abs_mul]
            have h2 : |R₁ * S₁ * (I₁ - I₂)| = |R₁| * |S₁| * |I₁ - I₂| := by simp only [abs_mul]
            linarith
    exact htri.trans (by gcongr)
  · rw [h_alg2]
    have htri :
        |-(R₁ - R₂) * S₂ * I₂ - R₁ * (S₁ - S₂) * I₂ - R₁ * S₁ * (I₁ - I₂) - ρ * (S₁ - S₂)| ≤
          |R₁ - R₂| * |S₂| * |I₂| + |R₁| * |S₁ - S₂| * |I₂| +
            |R₁| * |S₁| * |I₁ - I₂| + ρ * |S₁ - S₂| := by
      calc _ ≤ |-(R₁ - R₂) * S₂ * I₂ - R₁ * (S₁ - S₂) * I₂ - R₁ * S₁ * (I₁ - I₂)| +
            |ρ * (S₁ - S₂)| := abs_sub _ _
        _ ≤ |-(R₁ - R₂) * S₂ * I₂ - R₁ * (S₁ - S₂) * I₂| + |R₁ * S₁ * (I₁ - I₂)| +
            ρ * |S₁ - S₂| := by rw [abs_mul, abs_of_nonneg hρ₀]; gcongr; exact abs_sub _ _
        _ ≤ _ := by
            have h1 : |-(R₁ - R₂) * S₂ * I₂ - R₁ * (S₁ - S₂) * I₂| ≤
                |R₁ - R₂| * |S₂| * |I₂| + |R₁| * |S₁ - S₂| * |I₂| := by
              calc _ ≤ |-(R₁ - R₂) * S₂ * I₂| + |R₁ * (S₁ - S₂) * I₂| := abs_sub _ _
                _ = _ := by simp only [abs_mul, neg_mul, abs_neg]
            have h2 : |R₁ * S₁ * (I₁ - I₂)| = |R₁| * |S₁| * |I₁ - I₂| := by simp only [abs_mul]
            linarith
    exact htri.trans (by gcongr)

private lemma sSup_image_Icc_mono {f : ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (hf : ContinuousOn f (Set.Icc 0 t₂)) :
    sSup (f '' Set.Icc 0 t₁) ≤ sSup (f '' Set.Icc 0 t₂) := by
  have hne1 : (f '' Set.Icc 0 t₁).Nonempty := ⟨f 0, 0, ⟨le_rfl, ht₁⟩, rfl⟩
  have hne2 : (Set.Icc 0 t₂).Nonempty := ⟨0, ⟨le_rfl, ht₁.trans h12⟩⟩
  obtain ⟨τ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne2 hf
  have hbdd2 : BddAbove (f '' Set.Icc 0 t₂) := ⟨f τ₀, fun y ⟨τ, hτ, hy⟩ ↦ hy ▸ hmax hτ⟩
  exact csSup_le_csSup hbdd2 hne1 (Set.image_mono (Set.Icc_subset_Icc_right h12))

private lemma continuousOn_sSup_Icc {f : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ sSup (f '' Set.Icc 0 t)) (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have h_uc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at h_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := h_uc ε hε
  refine ⟨δ, hδ_pos, fun s hs hst ↦ ?_⟩
  have h_abs_le : ∀ {a b : ℝ}, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → dist a b < δ →
      sSup (f '' Set.Icc 0 b) - sSup (f '' Set.Icc 0 a) < ε := by
    intro a b ha hb hab hdist
    have hne_b : (Set.Icc 0 b).Nonempty := ⟨0, ⟨le_rfl, hb.1⟩⟩
    obtain ⟨τ, hτ, hτ_max⟩ := isCompact_Icc.exists_isMaxOn hne_b
      (hf.mono fun x hx ↦ ⟨hx.1, hx.2.trans hb.2⟩)
    have h_sup_b : sSup (f '' Set.Icc 0 b) = f τ := by
      apply le_antisymm
      · exact csSup_le (hne_b.image f) (fun y ⟨x, hx, hy⟩ ↦ hy ▸ hτ_max hx)
      · exact le_csSup ⟨f τ, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hτ_max hx⟩ ⟨τ, hτ, rfl⟩
    rw [h_sup_b]
    rcases le_or_gt τ a with hτa | haτ
    · have hbdd_a : BddAbove (f '' Set.Icc 0 a) :=
        ⟨f τ, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hτ_max ⟨hx.1, hx.2.trans hab⟩⟩
      have h_le_a : f τ ≤ sSup (f '' Set.Icc 0 a) := le_csSup hbdd_a ⟨τ, ⟨hτ.1, hτa⟩, rfl⟩
      linarith
    · have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans hb.2⟩
      have hτ_dist : dist τ a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr haτ)]
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)] at hdist
        linarith [hτ.2]
      have hfa : f a ≤ sSup (f '' Set.Icc 0 a) := by
        have hne_a : (Set.Icc 0 a).Nonempty := ⟨0, ⟨le_rfl, ha.1⟩⟩
        obtain ⟨σ, _, hσ_max⟩ := isCompact_Icc.exists_isMaxOn hne_a
          (hf.mono fun x hx ↦ ⟨hx.1, hx.2.trans ha.2⟩)
        exact le_csSup ⟨f σ, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hσ_max hx⟩ ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩
      have hdiff := (Real.dist_eq (f τ) (f a)) ▸ hδ τ hτT a ha hτ_dist
      linarith [(abs_lt.mp hdiff).2]
  rw [Real.dist_eq]
  rcases le_total s t with hst' | hts'
  · have hmono := sSup_image_Icc_mono hs.1 hst' (hf.mono fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
    exact h_abs_le hs ht hst' hst
  · have hmono := sSup_image_Icc_mono ht.1 hts' (hf.mono fun x hx ↦ ⟨hx.1, hx.2.trans hs.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    exact h_abs_le ht hs hts' (dist_comm s t ▸ hst)

private lemma gronwall_integral_step {w : ℝ → ℝ} {T C₀ B : ℝ} (hT : 0 ≤ T) (_hC₀ : 0 ≤ C₀)
    (hB : 0 < B) (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_ineq : ∀ t ∈ Set.Icc 0 T, w t ≤ C₀ + B * ∫ τ in (0 : ℝ)..t, w τ) :
    ∀ t ∈ Set.Icc 0 T, w t ≤ C₀ * Real.exp (B * t) := by
  let u : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, w τ
  have hu_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (w t) (Set.Icc 0 T) t :=
    fun t ht ↦ intervalIntegral_hasDerivWithinAt_Icc hw_cont ht
  let z : ℝ → ℝ := fun t ↦ u t * Real.exp (-B * t)
  have hz_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt z ((w t - B * u t) * Real.exp (-B * t)) (Set.Icc 0 T) t := by
    intro t ht
    have h_exp : HasDerivWithinAt (fun τ ↦ Real.exp (-B * τ))
        ((-B) * Real.exp (-B * t)) (Set.Icc 0 T) t := by
      have hlin : HasDerivWithinAt (fun τ ↦ -B * τ) (-B) (Set.Icc 0 T) t := by
        simpa using (hasDerivWithinAt_id t (Set.Icc 0 T)).const_mul (-B)
      have hcomp := (Real.hasDerivAt_exp (-B * t)).comp_hasDerivWithinAt t hlin
      simpa only [Function.comp_def, mul_comm] using hcomp
    convert (hu_deriv t ht).mul h_exp using 1
    ring
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    fun t ht ↦ (hz_deriv t ht).continuousWithinAt
  let Z : ℝ → ℝ := fun t ↦ z t + (C₀ / B) * Real.exp (-B * t)
  have hZ_cont : ContinuousOn Z (Set.Icc 0 T) :=
    hz_cont.add (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)))
  have hZ_anti : MonotoneOn (fun t ↦ (-1 : ℝ) * Z t) (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (continuousOn_const.mul hZ_cont)
      (f' := fun t ↦ -((w t - B * u t) * Real.exp (-B * t) +
        (C₀ / B) * ((-B) * Real.exp (-B * t)))) ?_ ?_
    · intro t ht
      have ht_icc := interior_subset ht
      have h_exp : HasDerivWithinAt (fun τ ↦ (C₀ / B) * Real.exp (-B * τ))
          ((C₀ / B) * ((-B) * Real.exp (-B * t))) (Set.Icc 0 T) t := by
        have hlin : HasDerivWithinAt (fun τ ↦ -B * τ) (-B) (Set.Icc 0 T) t := by
          simpa using (hasDerivWithinAt_id t (Set.Icc 0 T)).const_mul (-B)
        have hcomp := (Real.hasDerivAt_exp (-B * t)).comp_hasDerivWithinAt t hlin
        have hcomp' : HasDerivWithinAt (fun τ ↦ Real.exp (-B * τ))
            ((-B) * Real.exp (-B * t)) (Set.Icc 0 T) t := by
          simpa only [Function.comp_def, mul_comm] using hcomp
        exact (hasDerivWithinAt_const t (Set.Icc 0 T) (C₀ / B)).mul hcomp' |>.congr_deriv
          (by ring)
      have h_add : HasDerivWithinAt Z ((w t - B * u t) * Real.exp (-B * t) +
          (C₀ / B) * ((-B) * Real.exp (-B * t))) (Set.Icc 0 T) t :=
        (hz_deriv t ht_icc).add h_exp
      convert (h_add.const_mul (-1 : ℝ)).mono interior_subset using 1
      ring
    · intro t ht
      have ht_icc := interior_subset ht
      have h_bound := hw_ineq t ht_icc
      have h1 : w t - B * u t ≤ C₀ := by linarith
      have h2 : (C₀ / B) * (-B) = -C₀ := by field_simp [hB.ne']
      have h_neg : (w t - B * u t) * Real.exp (-B * t) +
          (C₀ / B) * ((-B) * Real.exp (-B * t)) ≤ 0 := by
        nlinarith [Real.exp_pos (-B * t)]
      linarith
  intro t ht
  have hu0 : u 0 = 0 := intervalIntegral.integral_same
  have hZ0 : Z 0 = C₀ / B := by simp [Z, z, hu0]
  have h_le : (-1 : ℝ) * Z 0 ≤ (-1 : ℝ) * Z t := hZ_anti ⟨le_rfl, hT⟩ ht ht.1
  have hZt_le : z t + (C₀ / B) * Real.exp (-B * t) ≤ C₀ / B := by linarith [hZ0]
  have h_mul : (z t + (C₀ / B) * Real.exp (-B * t)) * Real.exp (B * t) ≤
      (C₀ / B) * Real.exp (B * t) :=
    mul_le_mul_of_nonneg_right hZt_le (Real.exp_pos _).le
  have hexp_cancel : Real.exp (-B * t) * Real.exp (B * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hu_eq : z t * Real.exp (B * t) = u t := by
    dsimp [z]
    rw [mul_assoc, hexp_cancel, mul_one]
  rw [add_mul, hu_eq, mul_assoc, hexp_cancel, mul_one] at h_mul
  have hBu : B * (u t + C₀ / B) ≤ B * ((C₀ / B) * Real.exp (B * t)) :=
    mul_le_mul_of_nonneg_left h_mul hB.le
  have hC1 : B * (C₀ / B) = C₀ := by field_simp [hB.ne']
  have hC2 : B * ((C₀ / B) * Real.exp (B * t)) = C₀ * Real.exp (B * t) := by
    rw [← mul_assoc, hC1]
  rw [mul_add, hC1, hC2] at hBu
  exact (hw_ineq t ht).trans (by linarith)

/-- Grönwall stability bound on `[0, T]` for any two SIR–Preisach solutions starting in `U`. -/
theorem preisachSIR_gronwall_bound {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {r₀₁ r₀₂ : (ℝ × ℝ) → ℝ} {I₁ S₁ I₂ S₂ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsol₁ : IsPreisachSIRSolutionOn Rnat Rint ρ q r₀₁ I₁ S₁ T)
    (hsol₂ : IsPreisachSIRSolutionOn Rnat Rint ρ q r₀₂ I₂ S₂ T)
    (hr₀₁ : IsCompatibleInit (I₁ 0) r₀₁) (hr₀₂ : IsCompatibleInit (I₂ 0) r₀₂)
    (h0₁ : (I₁ 0, S₁ 0) ∈ sirSimplex) (h0₂ : (I₂ 0, S₂ 0) ∈ sirSimplex) :
    let Lq := (Rnat - Rint) * preisachSup q
    let B := 4 * Lq + 4 * Rnat + ρ + 1
    let C₀ := |I₁ 0 - I₂ 0| + |S₁ 0 - S₂ 0| +
      2 * Lq * T * ∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|
    ∀ t ∈ Set.Icc 0 T,
      |I₁ t - I₂ t| + |S₁ t - S₂ t| ≤ C₀ * Real.exp (B * t) ∧
      ∫ α in preisachTriangle, |preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α| ≤
        (∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|) + 2 * (C₀ * Real.exp (B * t)) := by
  intro Lq B C₀
  have hinv₁ := sirSimplex_invariant_on hρ₀ hρ₁ hq hT hsol₁ hr₀₁ h0₁
  have hinv₂ := sirSimplex_invariant_on hρ₀ hρ₁ hq hT hsol₂ hr₀₂ h0₂
  let d : ℝ → ℝ := fun τ ↦ |I₁ τ - I₂ τ| + |S₁ τ - S₂ τ|
  have hd_cont : ContinuousOn d (Set.Icc 0 T) :=
    (hsol₁.1.sub hsol₂.1).abs.add (hsol₁.2.1.sub hsol₂.2.1).abs
  let w : ℝ → ℝ := fun t ↦ sSup (d '' Set.Icc 0 t)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := continuousOn_sSup_Icc hT hd_cont
  have hw_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t := by
    intro t ht
    have hne : (Set.Icc 0 t).Nonempty := ⟨0, ⟨le_rfl, ht.1⟩⟩
    obtain ⟨τ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
      (hd_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩)
    exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      (le_csSup ⟨d τ₀, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hmax hx⟩ ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hd_le_w : ∀ {τ t : ℝ}, t ∈ Set.Icc 0 T → τ ∈ Set.Icc 0 t → d τ ≤ w t := by
    intro τ t ht hτ
    have hne : (Set.Icc 0 t).Nonempty := ⟨0, ⟨le_rfl, ht.1⟩⟩
    obtain ⟨τ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
      (hd_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩)
    exact le_csSup ⟨d τ₀, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hmax hx⟩ ⟨τ, hτ, rfl⟩
  have hLq_nn : 0 ≤ Lq := mul_nonneg (sub_nonneg.mpr hR) hq.preisachSup_nonneg
  have hRnat_nn : 0 ≤ Rnat := hR₀.trans hR
  have hB_pos : 0 < B := by linarith
  have h_int1 := (isPreisachSIRSolutionOn_iff_integral hq hT hr₀₁).mp hsol₁
  have h_int2 := (isPreisachSIRSolutionOn_iff_integral hq hT hr₀₂).mp hsol₂
  have hfI1 := continuousOn_rhs_I (Rnat := Rnat) (Rint := Rint) hq hT hsol₁.1 hsol₁.2.1 hr₀₁
  have hfI2 := continuousOn_rhs_I (Rnat := Rnat) (Rint := Rint) hq hT hsol₂.1 hsol₂.2.1 hr₀₂
  have hfS1 := continuousOn_rhs_S (Rnat := Rnat) (Rint := Rint) (ρ := ρ) hq hT hsol₁.1
    hsol₁.2.1 hr₀₁
  have hfS2 := continuousOn_rhs_S (Rnat := Rnat) (Rint := Rint) (ρ := ρ) hq hT hsol₂.1
    hsol₂.2.1 hr₀₂
  have hw_ineq : ∀ t ∈ Set.Icc 0 T, w t ≤ C₀ + B * ∫ τ in (0 : ℝ)..t, w τ := by
    intro t ht
    have hne : (Set.Icc 0 t).Nonempty := ⟨0, ⟨le_rfl, ht.1⟩⟩
    refine csSup_le (hne.image d) ?_
    rintro y ⟨s, hs, rfl⟩
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h_I_eq := (h_int1.2.2 s hsT).1
    have h_I2_eq := (h_int2.2.2 s hsT).1
    have h_S_eq := (h_int1.2.2 s hsT).2
    have h_S2_eq := (h_int2.2.2 s hsT).2
    have hsub_s : Set.Icc 0 s ⊆ Set.Icc 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hsT.2⟩
    have hiI1 : IntervalIntegrable _ volume 0 s := (hfI1.mono hsub_s).intervalIntegrable_of_Icc hs.1
    have hiI2 : IntervalIntegrable _ volume 0 s := (hfI2.mono hsub_s).intervalIntegrable_of_Icc hs.1
    have hiS1 : IntervalIntegrable _ volume 0 s := (hfS1.mono hsub_s).intervalIntegrable_of_Icc hs.1
    have hiS2 : IntervalIntegrable _ volume 0 s := (hfS2.mono hsub_s).intervalIntegrable_of_Icc hs.1
    have h_sub_I : I₁ s - I₂ s = (I₁ 0 - I₂ 0) +
        ∫ τ in (0 : ℝ)..s, ((preisachOp Rnat Rint q r₀₁ I₁ τ * S₁ τ * I₁ τ - I₁ τ) -
          (preisachOp Rnat Rint q r₀₂ I₂ τ * S₂ τ * I₂ τ - I₂ τ)) := by
      rw [intervalIntegral.integral_sub hiI1 hiI2]; linarith
    have h_sub_S : S₁ s - S₂ s = (S₁ 0 - S₂ 0) +
        ∫ τ in (0 : ℝ)..s, ((-preisachOp Rnat Rint q r₀₁ I₁ τ * S₁ τ * I₁ τ - ρ * S₁ τ + ρ) -
          (-preisachOp Rnat Rint q r₀₂ I₂ τ * S₂ τ * I₂ τ - ρ * S₂ τ + ρ)) := by
      rw [intervalIntegral.integral_sub hiS1 hiS2]; linarith
    let rdiff : ℝ := ∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|
    have h_pw : ∀ τ ∈ Set.Icc 0 s,
        ‖(preisachOp Rnat Rint q r₀₁ I₁ τ * S₁ τ * I₁ τ - I₁ τ) -
         (preisachOp Rnat Rint q r₀₂ I₂ τ * S₂ τ * I₂ τ - I₂ τ)‖ ≤
          Lq * rdiff + (2 * Lq + 2 * Rnat + 1) * w τ ∧
        ‖(-preisachOp Rnat Rint q r₀₁ I₁ τ * S₁ τ * I₁ τ - ρ * S₁ τ + ρ) -
         (-preisachOp Rnat Rint q r₀₂ I₂ τ * S₂ τ * I₂ τ - ρ * S₂ τ + ρ)‖ ≤
          Lq * rdiff + (2 * Lq + 2 * Rnat + ρ) * w τ := by
      intro τ hτ
      have hτT : τ ∈ Set.Icc 0 T := hsub_s hτ
      have hτ_inv₁ := (hinv₁ τ hτT).1
      have hτ_inv₂ := (hinv₂ τ hτT).1
      have hR1 := preisachOp_bounds hR hq hτ.1
        (hsol₁.1.mono fun x hx ↦ ⟨hx.1, hx.2.trans hτT.2⟩) hr₀₁
      have hLip := preisachOp_lipschitz hR hq hτ.1
        (hsol₁.1.mono fun x hx ↦ ⟨hx.1, hx.2.trans hτT.2⟩)
        (hsol₂.1.mono fun x hx ↦ ⟨hx.1, hx.2.trans hτT.2⟩) hr₀₁ hr₀₂
      have h_sup_le : sSup ((fun x ↦ |I₁ x - I₂ x|) '' Set.Icc 0 τ) ≤ w τ := by
        refine csSup_le ⟨|I₁ 0 - I₂ 0|, 0, ⟨le_rfl, hτ.1⟩, rfl⟩ ?_
        rintro z ⟨x, hx, rfl⟩
        exact (le_add_of_nonneg_right (abs_nonneg (S₁ x - S₂ x))).trans (hd_le_w hτT hx)
      have hR_diff : |preisachOp Rnat Rint q r₀₁ I₁ τ - preisachOp Rnat Rint q r₀₂ I₂ τ| ≤
          Lq * (rdiff + 2 * w τ) :=
        hLip.trans (mul_le_mul_of_nonneg_left (by linarith) hLq_nn)
      have h_dw : |I₁ τ - I₂ τ| + |S₁ τ - S₂ τ| ≤ w τ := hd_le_w hτT ⟨hτ.1, le_rfl⟩
      have hS₁_b : |S₁ τ| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hτ_inv₁.2.1], by linarith [hτ_inv₁.1, hτ_inv₁.2.2]⟩
      have hS₂_b : |S₂ τ| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hτ_inv₂.2.1], by linarith [hτ_inv₂.1, hτ_inv₂.2.2]⟩
      have hI₂_b : |I₂ τ| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hτ_inv₂.1], by linarith [hτ_inv₂.2.1, hτ_inv₂.2.2]⟩
      have hR₁_b : |preisachOp Rnat Rint q r₀₁ I₁ τ| ≤ Rnat :=
        abs_le.mpr ⟨by linarith [hR₀, hR1.1], hR1.2⟩
      have hdS_τ : |S₁ τ - S₂ τ| ≤ w τ := by linarith [abs_nonneg (I₁ τ - I₂ τ)]
      have hdI_τ : |I₁ τ - I₂ τ| ≤ w τ := by linarith [abs_nonneg (S₁ τ - S₂ τ)]
      have h_alg := sir_rhs_diff_le hρ₀ hR₁_b hS₁_b hI₂_b hS₂_b hR_diff hdS_τ hdI_τ
      simp only [Real.norm_eq_abs, mul_one] at h_alg ⊢
      exact ⟨h_alg.1.trans (by nlinarith [hw_nn τ hτT]),
        h_alg.2.trans (by nlinarith [hw_nn τ hτT])⟩
    have hw_int_s : IntervalIntegrable w volume 0 s :=
      (hw_cont.mono hsub_s).intervalIntegrable_of_Icc hs.1
    have h_int_I_le :
        |∫ τ in (0 : ℝ)..s, ((preisachOp Rnat Rint q r₀₁ I₁ τ * S₁ τ * I₁ τ - I₁ τ) -
          (preisachOp Rnat Rint q r₀₂ I₂ τ * S₂ τ * I₂ τ - I₂ τ))| ≤
          ∫ τ in (0 : ℝ)..s, (Lq * rdiff + (2 * Lq + 2 * Rnat + 1) * w τ) := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le hs.1
          (ae_of_all _ fun τ hτ ↦ (h_pw τ ⟨hτ.1.le, hτ.2⟩).1)
          (intervalIntegrable_const.add (hw_int_s.const_mul _))
    have h_int_S_le :
        |∫ τ in (0 : ℝ)..s, ((-preisachOp Rnat Rint q r₀₁ I₁ τ * S₁ τ * I₁ τ - ρ * S₁ τ + ρ) -
          (-preisachOp Rnat Rint q r₀₂ I₂ τ * S₂ τ * I₂ τ - ρ * S₂ τ + ρ))| ≤
          ∫ τ in (0 : ℝ)..s, (Lq * rdiff + (2 * Lq + 2 * Rnat + ρ) * w τ) := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le hs.1
          (ae_of_all _ fun τ hτ ↦ (h_pw τ ⟨hτ.1.le, hτ.2⟩).2)
          (intervalIntegrable_const.add (hw_int_s.const_mul _))
    have h_sum_int :
        (∫ τ in (0 : ℝ)..s, (Lq * rdiff + (2 * Lq + 2 * Rnat + 1) * w τ)) +
        (∫ τ in (0 : ℝ)..s, (Lq * rdiff + (2 * Lq + 2 * Rnat + ρ) * w τ)) =
        2 * Lq * rdiff * s + B * ∫ τ in (0 : ℝ)..s, w τ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hw_int_s.const_mul _),
        intervalIntegral.integral_add intervalIntegrable_const (hw_int_s.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp only [sub_zero, smul_eq_mul]
      dsimp [B]
      ring
    have h_int_st : ∫ τ in (0 : ℝ)..s, w τ ≤ ∫ τ in (0 : ℝ)..t, w τ :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
          hw_nn τ ⟨hτ.1.le, hτ.2.trans ht.2⟩)
        ((hw_cont.mono (show Set.Icc 0 t ⊆ Set.Icc 0 T from
          fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1)
    have h_dI : |I₁ s - I₂ s| ≤ |I₁ 0 - I₂ 0| +
        ∫ τ in (0 : ℝ)..s, (Lq * rdiff + (2 * Lq + 2 * Rnat + 1) * w τ) := by
      calc |I₁ s - I₂ s| ≤ |I₁ 0 - I₂ 0| +
            |∫ τ in (0 : ℝ)..s, ((preisachOp Rnat Rint q r₀₁ I₁ τ * S₁ τ * I₁ τ - I₁ τ) -
              (preisachOp Rnat Rint q r₀₂ I₂ τ * S₂ τ * I₂ τ - I₂ τ))| := by
                rw [h_sub_I]; exact abs_add_le _ _
        _ ≤ _ := add_le_add le_rfl h_int_I_le
    have h_dS : |S₁ s - S₂ s| ≤ |S₁ 0 - S₂ 0| +
        ∫ τ in (0 : ℝ)..s, (Lq * rdiff + (2 * Lq + 2 * Rnat + ρ) * w τ) := by
      calc |S₁ s - S₂ s| ≤ |S₁ 0 - S₂ 0| +
            |∫ τ in (0 : ℝ)..s, ((-preisachOp Rnat Rint q r₀₁ I₁ τ * S₁ τ * I₁ τ - ρ * S₁ τ + ρ) -
              (-preisachOp Rnat Rint q r₀₂ I₂ τ * S₂ τ * I₂ τ - ρ * S₂ τ + ρ))| := by
                rw [h_sub_S]; exact abs_add_le _ _
        _ ≤ _ := add_le_add le_rfl h_int_S_le
    have h_rdiff_nn : 0 ≤ rdiff :=
      MeasureTheory.setIntegral_nonneg measurableSet_preisachTriangle (fun _ _ ↦ abs_nonneg _)
    have h_sT : 2 * Lq * rdiff * s ≤ 2 * Lq * rdiff * T := by
      have : 0 ≤ 2 * Lq * rdiff := by positivity
      exact mul_le_mul_of_nonneg_left hsT.2 this
    dsimp [d]
    calc |I₁ s - I₂ s| + |S₁ s - S₂ s|
        ≤ |I₁ 0 - I₂ 0| + |S₁ 0 - S₂ 0| +
            (2 * Lq * rdiff * s + B * ∫ τ in (0 : ℝ)..s, w τ) := by linarith
      _ ≤ |I₁ 0 - I₂ 0| + |S₁ 0 - S₂ 0| +
            (2 * Lq * rdiff * T + B * ∫ τ in (0 : ℝ)..t, w τ) := by gcongr
      _ = C₀ + B * ∫ τ in (0 : ℝ)..t, w τ := by dsimp [C₀, rdiff]; ring
  have hC₀_nn : 0 ≤ C₀ := by
    have h_rdiff_nn : 0 ≤ ∫ α in preisachTriangle, |r₀₁ α - r₀₂ α| :=
      MeasureTheory.setIntegral_nonneg measurableSet_preisachTriangle (fun _ _ ↦ abs_nonneg _)
    have : 0 ≤ 2 * Lq * T * ∫ α in preisachTriangle, |r₀₁ α - r₀₂ α| := by positivity
    linarith [abs_nonneg (I₁ 0 - I₂ 0), abs_nonneg (S₁ 0 - S₂ 0)]
  have hw_exp := gronwall_integral_step hT hC₀_nn hB_pos hw_cont hw_ineq
  intro t ht
  refine ⟨(hd_le_w ht ⟨ht.1, le_rfl⟩).trans (hw_exp t ht), ?_⟩
  have h_r := preisachState_L1_lipschitz ht.1
    (hsol₁.1.mono fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩)
    (hsol₂.1.mono fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩) hr₀₁ hr₀₂
  have h_sup_le : sSup ((fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc 0 t) ≤ w t := by
    refine csSup_le ⟨|I₁ 0 - I₂ 0|, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
    rintro z ⟨x, hx, rfl⟩
    exact (le_add_of_nonneg_right (abs_nonneg (S₁ x - S₂ x))).trans (hd_le_w ht hx)
  exact h_r.trans (by
    gcongr
    exact h_sup_le.trans (hw_exp t ht))

private lemma exists_preisachSIRSolutionOn_local {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint)
    (hR : Rint ≤ Rnat) (hρ₀ : 0 ≤ ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (u : PreisachPhasePoint) :
    let Lq := (Rnat - Rint) * preisachSup q
    let B := 8 * Lq + 8 * Rnat + 2 * ρ + 1
    let M := 4 * Rnat + 3 * ρ + 2
    let δ := 1 / (2 * max B M)
    0 < δ ∧
    ∃ I S : ℝ → ℝ, I 0 = u.I₀ ∧ S 0 = u.S₀ ∧
      IsPreisachSIRSolutionOn Rnat Rint ρ q u.r₀ I S δ := by
  intro Lq B M δ
  have hLq_nn : 0 ≤ Lq := mul_nonneg (sub_nonneg.mpr hR) hq.preisachSup_nonneg
  have hRnat_nn : 0 ≤ Rnat := hR₀.trans hR
  have hB_pos : 1 ≤ B := by linarith
  have hM_pos : 2 ≤ M := by linarith
  have hB_nn : 0 ≤ B := by dsimp [B]; linarith
  have hM_nn : 0 ≤ M := by dsimp [M]; linarith
  have hδ_pos : 0 < δ := by positivity
  refine ⟨hδ_pos, ?_⟩
  let dom := Set.Icc (0 : ℝ) δ
  let clamp : ℝ → dom := fun τ ↦ ⟨min (max τ 0) δ,
    ⟨le_min (le_max_right _ _) hδ_pos.le, min_le_right _ _⟩⟩
  have hclamp_cont : Continuous clamp := Continuous.subtype_mk
    ((continuous_id.max continuous_const).min continuous_const) _
  have hclamp_zero : clamp 0 = ⟨0, ⟨le_rfl, hδ_pos.le⟩⟩ := by
    ext; simp [clamp, hδ_pos.le]
  have hclamp_mem : ∀ {t : ℝ} (ht : t ∈ dom), clamp t = ⟨t, ht⟩ := by
    intro t ht; ext; simp [clamp, ht.1, ht.2]
  let extI : C(dom, ℝ × ℝ) → ℝ → ℝ := fun φ τ ↦ (φ (clamp τ)).1
  let extS : C(dom, ℝ × ℝ) → ℝ → ℝ := fun φ τ ↦ (φ (clamp τ)).2
  let Kset : Set C(dom, ℝ × ℝ) :=
    {φ | φ ⟨0, ⟨le_rfl, hδ_pos.le⟩⟩ = (u.I₀, u.S₀) ∧ ∀ t : dom, dist (φ t) (u.I₀, u.S₀) ≤ 1}
  have hK_closed : IsClosed Kset := by
    have h1 : IsClosed {φ : C(dom, ℝ × ℝ) | φ ⟨0, ⟨le_rfl, hδ_pos.le⟩⟩ = (u.I₀, u.S₀)} :=
      isClosed_eq (continuous_eval_const (⟨0, ⟨le_rfl, hδ_pos.le⟩⟩ : dom)) continuous_const
    have h2 : IsClosed {φ : C(dom, ℝ × ℝ) | ∀ t : dom, dist (φ t) (u.I₀, u.S₀) ≤ 1} := by
      have : {φ : C(dom, ℝ × ℝ) | ∀ t : dom, dist (φ t) (u.I₀, u.S₀) ≤ 1} =
          ⋂ t : dom, {φ : C(dom, ℝ × ℝ) | dist (φ t) (u.I₀, u.S₀) ≤ 1} := by
        ext φ; simp
      rw [this]
      exact isClosed_iInter fun t ↦
        isClosed_le ((continuous_eval_const t).dist continuous_const) continuous_const
    exact h1.inter h2
  have hK_ne : Nonempty Kset :=
    ⟨⟨ContinuousMap.const dom (u.I₀, u.S₀), rfl, fun _ ↦ by simp⟩⟩
  have hK_complete : CompleteSpace Kset := hK_closed.completeSpace_coe
  have h_ext_bounds : ∀ (φ : Kset) (τ : ℝ), |extI φ.1 τ| ≤ 2 ∧ |extS φ.1 τ| ≤ 2 := by
    intro φ τ
    have hd := φ.2.2 (clamp τ)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have hI0 : |u.I₀| ≤ 1 := abs_le.mpr ⟨by linarith [u.nonneg_I],
      by linarith [u.nonneg_S, u.sum_le_one]⟩
    have hS0 : |u.S₀| ≤ 1 := abs_le.mpr ⟨by linarith [u.nonneg_S],
      by linarith [u.nonneg_I, u.sum_le_one]⟩
    have hd1 : |extI φ.1 τ - u.I₀| ≤ 1 := (le_max_left _ _).trans hd
    have hd2 : |extS φ.1 τ - u.S₀| ≤ 1 := (le_max_right _ _).trans hd
    exact ⟨by calc |extI φ.1 τ| = |(extI φ.1 τ - u.I₀) + u.I₀| := by ring_nf
        _ ≤ |extI φ.1 τ - u.I₀| + |u.I₀| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add hd1 hI0
        _ = 2 := by norm_num,
      by calc |extS φ.1 τ| = |(extS φ.1 τ - u.S₀) + u.S₀| := by ring_nf
        _ ≤ |extS φ.1 τ - u.S₀| + |u.S₀| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add hd2 hS0
        _ = 2 := by norm_num⟩
  let fI_op : Kset → ℝ → ℝ := fun φ τ ↦
    preisachOp Rnat Rint q u.r₀ (extI φ.1) τ * extS φ.1 τ * extI φ.1 τ - extI φ.1 τ
  let fS_op : Kset → ℝ → ℝ := fun φ τ ↦
    -preisachOp Rnat Rint q u.r₀ (extI φ.1) τ * extS φ.1 τ * extI φ.1 τ - ρ * extS φ.1 τ + ρ
  have hf_cont : ∀ φ : Kset,
      ContinuousOn (fI_op φ) dom ∧ ContinuousOn (fS_op φ) dom := by
    intro φ
    have hIc : ContinuousOn (extI φ.1) dom :=
      (continuous_fst.comp (φ.1.continuous.comp hclamp_cont)).continuousOn
    have hSc : ContinuousOn (extS φ.1) dom :=
      (continuous_snd.comp (φ.1.continuous.comp hclamp_cont)).continuousOn
    have h0 : extI φ.1 0 = u.I₀ := by dsimp [extI]; rw [hclamp_zero, φ.2.1]
    have hcomp : IsCompatibleInit (extI φ.1 0) u.r₀ := h0.symm ▸ u.compat
    exact ⟨continuousOn_rhs_I hq hδ_pos.le hIc hSc hcomp,
      continuousOn_rhs_S hq hδ_pos.le hIc hSc hcomp⟩
  have hf_bound : ∀ (φ : Kset) (τ : ℝ), τ ∈ dom →
      |fI_op φ τ| ≤ M ∧ |fS_op φ τ| ≤ M := by
    intro φ τ hτ
    have h0 : extI φ.1 0 = u.I₀ := by dsimp [extI]; rw [hclamp_zero, φ.2.1]
    have hIc : ContinuousOn (extI φ.1) (Set.Icc 0 τ) :=
      (continuous_fst.comp (φ.1.continuous.comp hclamp_cont)).continuousOn
    have hRb := preisachOp_bounds hR hq hτ.1 hIc (h0.symm ▸ u.compat)
    have hRabs : |preisachOp Rnat Rint q u.r₀ (extI φ.1) τ| ≤ Rnat :=
      abs_le.mpr ⟨by linarith [hR₀, hRb.1], hRb.2⟩
    obtain ⟨hbI, hbS⟩ := h_ext_bounds φ τ
    constructor
    · dsimp [fI_op]
      calc |preisachOp Rnat Rint q u.r₀ (extI φ.1) τ * extS φ.1 τ * extI φ.1 τ - extI φ.1 τ|
          ≤ |preisachOp Rnat Rint q u.r₀ (extI φ.1) τ * extS φ.1 τ * extI φ.1 τ| +
            |extI φ.1 τ| := abs_sub _ _
        _ = |preisachOp Rnat Rint q u.r₀ (extI φ.1) τ| * |extS φ.1 τ| * |extI φ.1 τ| +
            |extI φ.1 τ| := by simp [abs_mul]
        _ ≤ Rnat * 2 * 2 + 2 := by gcongr
        _ ≤ M := by dsimp [M]; linarith
    · dsimp [fS_op]
      have h1 : |-preisachOp Rnat Rint q u.r₀ (extI φ.1) τ * extS φ.1 τ * extI φ.1 τ -
            ρ * extS φ.1 τ + ρ| ≤
            |preisachOp Rnat Rint q u.r₀ (extI φ.1) τ| * |extS φ.1 τ| * |extI φ.1 τ| +
              ρ * |extS φ.1 τ| + ρ := by
        calc _ ≤ |-preisachOp Rnat Rint q u.r₀ (extI φ.1) τ * extS φ.1 τ * extI φ.1 τ -
              ρ * extS φ.1 τ| + |ρ| := abs_add_le _ _
          _ ≤ |-preisachOp Rnat Rint q u.r₀ (extI φ.1) τ * extS φ.1 τ * extI φ.1 τ| +
              |ρ * extS φ.1 τ| + |ρ| := by gcongr; exact abs_sub _ _
          _ = _ := by simp [abs_mul, abs_of_nonneg hρ₀]
      refine h1.trans ?_
      calc _ ≤ Rnat * 2 * 2 + ρ * 2 + ρ := by gcongr
        _ ≤ M := by dsimp [M]; linarith
  let Tmap : Kset → Kset := fun φ ↦ by
    let gFun : dom → ℝ × ℝ := fun t ↦
      (u.I₀ + ∫ τ in (0 : ℝ)..t.1, fI_op φ τ, u.S₀ + ∫ τ in (0 : ℝ)..t.1, fS_op φ τ)
    have hgCont : Continuous gFun := by
      have hgI : Continuous (fun t : dom ↦ u.I₀ + ∫ τ in (0 : ℝ)..t.1, fI_op φ τ) := by
        have hdI : ∀ t : dom, HasDerivWithinAt (fun x ↦ u.I₀ + ∫ τ in (0 : ℝ)..x, fI_op φ τ)
            (fI_op φ t.1) dom t.1 := fun t ↦
          (intervalIntegral_hasDerivWithinAt_Icc (hf_cont φ).1 t.2).const_add u.I₀
        exact continuousOn_iff_continuous_domRestrict.mp
          (fun t ht ↦ (hdI ⟨t, ht⟩).continuousWithinAt)
      have hgS : Continuous (fun t : dom ↦ u.S₀ + ∫ τ in (0 : ℝ)..t.1, fS_op φ τ) := by
        have hdS : ∀ t : dom, HasDerivWithinAt (fun x ↦ u.S₀ + ∫ τ in (0 : ℝ)..x, fS_op φ τ)
            (fS_op φ t.1) dom t.1 := fun t ↦
          (intervalIntegral_hasDerivWithinAt_Icc (hf_cont φ).2 t.2).const_add u.S₀
        exact continuousOn_iff_continuous_domRestrict.mp
          (fun t ht ↦ (hdS ⟨t, ht⟩).continuousWithinAt)
      exact hgI.prodMk hgS
    let cFun : C(dom, ℝ × ℝ) := ⟨gFun, hgCont⟩
    refine ⟨cFun, ?_, ?_⟩
    · ext <;> simp [cFun, gFun]
    · intro t
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h_b1 : |∫ τ in (0 : ℝ)..t.1, fI_op φ τ| ≤ M * δ := by
        rw [← Real.norm_eq_abs]
        have h1 : ‖∫ τ in (0 : ℝ)..t.1, fI_op φ τ‖ ≤ ∫ _ in (0 : ℝ)..t.1, M := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 (ae_of_all _ fun τ hτ ↦ ?_)
            intervalIntegrable_const
          rw [Real.norm_eq_abs]
          exact (hf_bound φ τ ⟨hτ.1.le, hτ.2.trans t.2.2⟩).1
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right t.2.2 hM_nn).trans_eq (mul_comm _ _))
      have h_b2 : |∫ τ in (0 : ℝ)..t.1, fS_op φ τ| ≤ M * δ := by
        rw [← Real.norm_eq_abs]
        have h1 : ‖∫ τ in (0 : ℝ)..t.1, fS_op φ τ‖ ≤ ∫ _ in (0 : ℝ)..t.1, M := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 (ae_of_all _ fun τ hτ ↦ ?_)
            intervalIntegrable_const
          rw [Real.norm_eq_abs]
          exact (hf_bound φ τ ⟨hτ.1.le, hτ.2.trans t.2.2⟩).2
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right t.2.2 hM_nn).trans_eq (mul_comm _ _))
      have hMδ : M * δ ≤ 1 := by
        dsimp [δ]
        have : M ≤ 2 * max B M := by linarith [le_max_right B M]
        rw [mul_one_div, div_le_one (by positivity)]
        exact this
      exact max_le (by simpa [cFun, gFun] using h_b1.trans hMδ)
        (by simpa [cFun, gFun] using h_b2.trans hMδ)
  have hT_contract : ContractingWith (1 / 2 : NNReal) Tmap := by
    refine ⟨by norm_num, fun φ₁ φ₂ ↦ ?_⟩
    have h_dist_eq : dist (Tmap φ₁) (Tmap φ₂) ≤ (1 / 2 : ℝ) * dist φ₁ φ₂ := by
      change dist (Tmap φ₁).1 (Tmap φ₂).1 ≤ (1 / 2 : ℝ) * dist φ₁.1 φ₂.1
      rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
      intro t
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h_pw_diff : ∀ τ ∈ Set.Icc 0 t.1,
          |fI_op φ₁ τ - fI_op φ₂ τ| ≤ B * dist φ₁.1 φ₂.1 ∧
          |fS_op φ₁ τ - fS_op φ₂ τ| ≤ B * dist φ₁.1 φ₂.1 := by
        intro τ hτ
        have h0₁ : extI φ₁.1 0 = u.I₀ := by dsimp [extI]; rw [hclamp_zero, φ₁.2.1]
        have h0₂ : extI φ₂.1 0 = u.I₀ := by dsimp [extI]; rw [hclamp_zero, φ₂.2.1]
        have hI1c : ContinuousOn (extI φ₁.1) (Set.Icc 0 τ) :=
          (continuous_fst.comp (φ₁.1.continuous.comp hclamp_cont)).continuousOn
        have hI2c : ContinuousOn (extI φ₂.1) (Set.Icc 0 τ) :=
          (continuous_fst.comp (φ₂.1.continuous.comp hclamp_cont)).continuousOn
        have hLip := preisachOp_lipschitz hR hq hτ.1 hI1c hI2c
          (h0₁.symm ▸ u.compat) (h0₂.symm ▸ u.compat)
        have h_r0 : ∫ α in preisachTriangle, |u.r₀ α - u.r₀ α| = 0 := by simp
        have h_supI : sSup ((fun s ↦ |extI φ₁.1 s - extI φ₂.1 s|) '' Set.Icc 0 τ) ≤
            dist φ₁.1 φ₂.1 := by
          refine csSup_le ⟨|extI φ₁.1 0 - extI φ₂.1 0|, 0, ⟨le_rfl, hτ.1⟩, rfl⟩ ?_
          rintro z ⟨s, _, rfl⟩
          have h := ContinuousMap.dist_apply_le_dist (clamp s) (f := φ₁.1) (g := φ₂.1)
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
          exact (le_max_left _ _).trans h
        have hRdiff :
            |preisachOp Rnat Rint q u.r₀ (extI φ₁.1) τ -
              preisachOp Rnat Rint q u.r₀ (extI φ₂.1) τ| ≤ 2 * Lq * dist φ₁.1 φ₂.1 := by
          rw [h_r0, zero_add] at hLip
          calc _ ≤ Lq * (2 * dist φ₁.1 φ₂.1) :=
                hLip.trans (mul_le_mul_of_nonneg_left (by linarith) hLq_nn)
            _ = 2 * Lq * dist φ₁.1 φ₂.1 := by ring
        have hR1b := preisachOp_bounds hR hq hτ.1 hI1c (h0₁.symm ▸ u.compat)
        have hR1abs : |preisachOp Rnat Rint q u.r₀ (extI φ₁.1) τ| ≤ Rnat :=
          abs_le.mpr ⟨by linarith [hR₀, hR1b.1], hR1b.2⟩
        obtain ⟨hI1b, hS1b⟩ := h_ext_bounds φ₁ τ
        obtain ⟨hI2b, hS2b⟩ := h_ext_bounds φ₂ τ
        have h_cl := ContinuousMap.dist_apply_le_dist (clamp τ) (f := φ₁.1) (g := φ₂.1)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h_cl
        have hdI : |extI φ₁.1 τ - extI φ₂.1 τ| ≤ dist φ₁.1 φ₂.1 := (le_max_left _ _).trans h_cl
        have hdS : |extS φ₁.1 τ - extS φ₂.1 τ| ≤ dist φ₁.1 φ₂.1 := (le_max_right _ _).trans h_cl
        have h_alg := sir_rhs_diff_le hρ₀ hR1abs hS1b hI2b hS2b hRdiff hdS hdI
        dsimp [fI_op, fS_op, B]
        exact ⟨h_alg.1.trans (by nlinarith [dist_nonneg (x := φ₁.1) (y := φ₂.1)]),
          h_alg.2.trans (by nlinarith [dist_nonneg (x := φ₁.1) (y := φ₂.1)])⟩
      have hsub_t : Set.Icc 0 t.1 ⊆ dom := fun x hx ↦ ⟨hx.1, hx.2.trans t.2.2⟩
      have hiI1 : IntervalIntegrable (fI_op φ₁) volume 0 t.1 :=
        ((hf_cont φ₁).1.mono hsub_t).intervalIntegrable_of_Icc t.2.1
      have hiI2 : IntervalIntegrable (fI_op φ₂) volume 0 t.1 :=
        ((hf_cont φ₂).1.mono hsub_t).intervalIntegrable_of_Icc t.2.1
      have hiS1 : IntervalIntegrable (fS_op φ₁) volume 0 t.1 :=
        ((hf_cont φ₁).2.mono hsub_t).intervalIntegrable_of_Icc t.2.1
      have hiS2 : IntervalIntegrable (fS_op φ₂) volume 0 t.1 :=
        ((hf_cont φ₂).2.mono hsub_t).intervalIntegrable_of_Icc t.2.1
      have h_i_diff1 :
          |((Tmap φ₁).1 t).1 - ((Tmap φ₂).1 t).1| ≤ (B * dist φ₁.1 φ₂.1) * δ := by
        have h_sub : ((Tmap φ₁).1 t).1 - ((Tmap φ₂).1 t).1 =
            ∫ τ in (0 : ℝ)..t.1, (fI_op φ₁ τ - fI_op φ₂ τ) := by
          change (u.I₀ + ∫ τ in (0 : ℝ)..t.1, fI_op φ₁ τ) -
              (u.I₀ + ∫ τ in (0 : ℝ)..t.1, fI_op φ₂ τ) = _
          rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hiI1 hiI2]
        rw [h_sub, ← Real.norm_eq_abs]
        have h1 : ‖∫ τ in (0 : ℝ)..t.1, (fI_op φ₁ τ - fI_op φ₂ τ)‖ ≤
            ∫ _ in (0 : ℝ)..t.1, (B * dist φ₁.1 φ₂.1) := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 (ae_of_all _ fun τ hτ ↦ ?_)
            intervalIntegrable_const
          rw [Real.norm_eq_abs]
          exact (h_pw_diff τ ⟨hτ.1.le, hτ.2⟩).1
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right t.2.2
          (mul_nonneg hB_nn dist_nonneg)).trans_eq (mul_comm _ _))
      have h_i_diff2 :
          |((Tmap φ₁).1 t).2 - ((Tmap φ₂).1 t).2| ≤ (B * dist φ₁.1 φ₂.1) * δ := by
        have h_sub : ((Tmap φ₁).1 t).2 - ((Tmap φ₂).1 t).2 =
            ∫ τ in (0 : ℝ)..t.1, (fS_op φ₁ τ - fS_op φ₂ τ) := by
          change (u.S₀ + ∫ τ in (0 : ℝ)..t.1, fS_op φ₁ τ) -
              (u.S₀ + ∫ τ in (0 : ℝ)..t.1, fS_op φ₂ τ) = _
          rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hiS1 hiS2]
        rw [h_sub, ← Real.norm_eq_abs]
        have h1 : ‖∫ τ in (0 : ℝ)..t.1, (fS_op φ₁ τ - fS_op φ₂ τ)‖ ≤
            ∫ _ in (0 : ℝ)..t.1, (B * dist φ₁.1 φ₂.1) := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 (ae_of_all _ fun τ hτ ↦ ?_)
            intervalIntegrable_const
          rw [Real.norm_eq_abs]
          exact (h_pw_diff τ ⟨hτ.1.le, hτ.2⟩).2
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right t.2.2
          (mul_nonneg hB_nn dist_nonneg)).trans_eq (mul_comm _ _))
      have hBδ : B * δ ≤ 1 / 2 := by
        dsimp [δ]
        have : B ≤ max B M := le_max_left B M
        calc B * (1 / (2 * max B M)) = (B / max B M) * (1 / 2) := by ring
          _ ≤ 1 * (1 / 2) := by gcongr; exact (div_le_one (by positivity)).mpr this
          _ = 1 / 2 := one_mul _
      have hBδ_dist : (B * dist φ₁.1 φ₂.1) * δ ≤ (1 / 2 : ℝ) * dist φ₁.1 φ₂.1 := by
        calc (B * dist φ₁.1 φ₂.1) * δ = (B * δ) * dist φ₁.1 φ₂.1 := by ring
          _ ≤ (1 / 2 : ℝ) * dist φ₁.1 φ₂.1 := mul_le_mul_of_nonneg_right hBδ dist_nonneg
      exact max_le (h_i_diff1.trans hBδ_dist) (h_i_diff2.trans hBδ_dist)
    rw [edist_dist, edist_dist]
    have hcoe : ((1 / 2 : NNReal) : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]
      simp
    rw [hcoe, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h_dist_eq
  let φ_star : Kset := hT_contract.fixedPoint Tmap
  have hfix := hT_contract.fixedPoint_isFixedPt
  have h0I : extI φ_star.1 0 = u.I₀ := by dsimp [extI]; rw [hclamp_zero, φ_star.2.1]
  have h0S : extS φ_star.1 0 = u.S₀ := by dsimp [extS]; rw [hclamp_zero, φ_star.2.1]
  refine ⟨extI φ_star.1, extS φ_star.1, h0I, h0S, ?_⟩
  rw [isPreisachSIRSolutionOn_iff_integral hq hδ_pos.le (h0I.symm ▸ u.compat)]
  have hIc : ContinuousOn (extI φ_star.1) dom :=
    (continuous_fst.comp (φ_star.1.continuous.comp hclamp_cont)).continuousOn
  have hSc : ContinuousOn (extS φ_star.1) dom :=
    (continuous_snd.comp (φ_star.1.continuous.comp hclamp_cont)).continuousOn
  refine ⟨hIc, hSc, fun t ht ↦ ?_⟩
  have h_eq : (Tmap φ_star).1 ⟨t, ht⟩ = φ_star.1 ⟨t, ht⟩ :=
    congrArg (fun x : Kset ↦ x.1 ⟨t, ht⟩) hfix
  have h1 := congrArg Prod.fst h_eq
  have h2 := congrArg Prod.snd h_eq
  have hclamp_t : clamp t = ⟨t, ht⟩ := hclamp_mem ht
  change u.I₀ + ∫ τ in (0 : ℝ)..t, fI_op φ_star τ = (φ_star.1 ⟨t, ht⟩).1 at h1
  change u.S₀ + ∫ τ in (0 : ℝ)..t, fS_op φ_star τ = (φ_star.1 ⟨t, ht⟩).2 at h2
  refine ⟨?_, ?_⟩
  · change extI φ_star.1 t = extI φ_star.1 0 + ∫ τ in (0 : ℝ)..t, fI_op φ_star τ
    dsimp [extI] at h0I ⊢
    rw [hclamp_t, h0I, ← h1]
  · change extS φ_star.1 t = extS φ_star.1 0 + ∫ τ in (0 : ℝ)..t, fS_op φ_star τ
    dsimp [extS] at h0S ⊢
    rw [hclamp_t, h0S, ← h2]

private lemma hasDerivWithinAt_Icc_union {f f' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h1 : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt f (f' t) (Set.Icc 0 a) t)
    (h2 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc 0 b, HasDerivWithinAt f (f' t) (Set.Icc 0 b) t := by
  intro t ht
  rcases lt_trichotomy t a with hta | heq | hat
  · have h_nhds : Set.Icc 0 a ∈ 𝓝[Set.Icc 0 b] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio a, isOpen_Iio.mem_nhds hta, fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1.le⟩⟩
    exact (h1 t ⟨ht.1, hta.le⟩).mono_of_mem_nhdsWithin h_nhds
  · subst heq
    have h_eq : Set.Icc 0 t ∪ Set.Icc t b = Set.Icc 0 b := Set.Icc_union_Icc_eq_Icc ha hab
    rw [← h_eq]
    exact (h1 t ⟨ha, le_rfl⟩).union (h2 t ⟨le_rfl, hab⟩)
  · have h_nhds : Set.Icc a b ∈ 𝓝[Set.Icc 0 b] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioi a, isOpen_Ioi.mem_nhds hat, fun x ⟨hx1, hx2⟩ ↦ ⟨hx1.le, hx2.2⟩⟩
    exact (h2 t ⟨hat.le, ht.2⟩).mono_of_mem_nhdsWithin h_nhds

private lemma continuousOn_Icc_union {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h1 : ContinuousOn f (Set.Icc 0 a)) (h2 : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn f (Set.Icc 0 b) := by
  intro t ht
  rcases lt_trichotomy t a with hta | heq | hat
  · have h_nhds : Set.Icc 0 a ∈ 𝓝[Set.Icc 0 b] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio a, isOpen_Iio.mem_nhds hta, fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1.le⟩⟩
    exact (h1 t ⟨ht.1, hta.le⟩).mono_of_mem_nhdsWithin h_nhds
  · subst heq
    have h_eq : Set.Icc 0 t ∪ Set.Icc t b = Set.Icc 0 b := Set.Icc_union_Icc_eq_Icc ha hab
    rw [← h_eq]
    exact (h1 t ⟨ha, le_rfl⟩).union (h2 t ⟨le_rfl, hab⟩)
  · have h_nhds : Set.Icc a b ∈ 𝓝[Set.Icc 0 b] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioi a, isOpen_Ioi.mem_nhds hat, fun x ⟨hx1, hx2⟩ ↦ ⟨hx1.le, hx2.2⟩⟩
    exact (h2 t ⟨hat.le, ht.2⟩).mono_of_mem_nhdsWithin h_nhds

private lemma isPreisachSIRSolutionOn_concat {Rnat Rint ρ : ℝ} (q : ℝ × ℝ → ℝ)
    {r₀ : (ℝ × ℝ) → ℝ} {I₁ S₁ I₂ S₂ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr₀ : IsCompatibleInit (I₁ 0) r₀)
    (h1 : IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ I₁ S₁ a)
    (h2 : IsPreisachSIRSolutionOn Rnat Rint ρ q (preisachState r₀ I₁ a) I₂ S₂ b)
    (hI20 : I₂ 0 = I₁ a) (hS20 : S₂ 0 = S₁ a) :
    let I := fun t ↦ if t ≤ a then I₁ t else I₂ (t - a)
    let S := fun t ↦ if t ≤ a then S₁ t else S₂ (t - a)
    IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ I S (a + b) ∧
      (∀ t ∈ Set.Icc 0 a, I t = I₁ t ∧ S t = S₁ t) ∧
      (∀ t ∈ Set.Icc 0 b, I (a + t) = I₂ t ∧ S (a + t) = S₂ t) := by
  intro I S
  have hr₀_01 : ∀ α ∈ preisachTriangle, 0 ≤ r₀ α ∧ r₀ α ≤ 1 := fun α hα ↦ by
    rcases (hr₀.2 α hα).1 with h | h <;> exact ⟨by linarith, by linarith⟩
  have h_left : ∀ t ∈ Set.Icc 0 a, I t = I₁ t ∧ S t = S₁ t := fun t ht ↦ by
    simp [I, S, ht.2]
  have h_right : ∀ t ∈ Set.Icc 0 b, I (a + t) = I₂ t ∧ S (a + t) = S₂ t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [I, S, hI20, hS20]
    · have hgt : ¬ a + t ≤ a := by linarith [lt_of_le_of_ne ht.1 (Ne.symm ht0)]
      simp [I, S, hgt]
  have hr₀_I : IsCompatibleInit (I 0) r₀ := (h_left 0 ⟨le_rfl, ha⟩).1.symm ▸ hr₀
  have h_ab1 : ContinuousOn I (Set.Icc 0 a) :=
    h1.1.congr fun t ht ↦ (h_left t ht).1
  have h_ab2 : ContinuousOn I (Set.Icc a (a + b)) := by
    have hcomp : ContinuousOn (fun t ↦ I₂ (t - a)) (Set.Icc a (a + b)) :=
      h2.1.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcomp.congr fun t ht ↦ ?_
    have ht0 : t - a ∈ Set.Icc 0 b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [add_sub_cancel] using (h_right (t - a) ht0).1
  have h_S1 : ContinuousOn S (Set.Icc 0 a) :=
    h1.2.1.congr fun t ht ↦ (h_left t ht).2
  have h_S2 : ContinuousOn S (Set.Icc a (a + b)) := by
    have hcomp : ContinuousOn (fun t ↦ S₂ (t - a)) (Set.Icc a (a + b)) :=
      h2.2.1.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcomp.congr fun t ht ↦ ?_
    have ht0 : t - a ∈ Set.Icc 0 b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [add_sub_cancel] using (h_right (t - a) ht0).2
  have hIc : ContinuousOn I (Set.Icc 0 (a + b)) :=
    continuousOn_Icc_union ha (by linarith) h_ab1 h_ab2
  have hSc : ContinuousOn S (Set.Icc 0 (a + b)) :=
    continuousOn_Icc_union ha (by linarith) h_S1 h_S2
  have h_op_left : ∀ {t : ℝ}, t ∈ Set.Icc 0 a →
      preisachOp Rnat Rint q r₀ I t = preisachOp Rnat Rint q r₀ I₁ t := by
    intro t ht
    rw [preisachOp_def, preisachOp_def]
    congr 2
    refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
    rw [preisachState_congr_I (hr₀_01 α hα).1 (hr₀_01 α hα).2
      (fun τ hτ ↦ (h_left τ ⟨hτ.1, hτ.2.trans ht.2⟩).1)]
  have h_d1I : ∀ t ∈ Set.Icc 0 a,
      HasDerivWithinAt I (preisachOp Rnat Rint q r₀ I t * S t * I t - I t) (Set.Icc 0 a) t := by
    intro t ht
    rw [h_op_left ht, (h_left t ht).1, (h_left t ht).2]
    exact (h1.2.2 t ht).1.congr (fun τ hτ ↦ (h_left τ hτ).1) (h_left t ht).1
  have h_d1S : ∀ t ∈ Set.Icc 0 a,
      HasDerivWithinAt S (-preisachOp Rnat Rint q r₀ I t * S t * I t - ρ * S t + ρ)
        (Set.Icc 0 a) t := by
    intro t ht
    rw [h_op_left ht, (h_left t ht).1, (h_left t ht).2]
    exact (h1.2.2 t ht).2.congr (fun τ hτ ↦ (h_left τ hτ).2) (h_left t ht).2
  have h_op_right : ∀ {t : ℝ}, t ∈ Set.Icc a (a + b) →
      preisachOp Rnat Rint q r₀ I t =
        preisachOp Rnat Rint q (preisachState r₀ I₁ a) I₂ (t - a) := by
    intro t ht
    let u := t - a
    have hu : u ∈ Set.Icc 0 b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h_cat : preisachOp Rnat Rint q (preisachState r₀ I a) (fun τ ↦ I (a + τ)) u =
        preisachOp Rnat Rint q r₀ I (a + u) :=
      preisachOp_add q ha hu.1 (hIc.mono fun x hx ↦ ⟨ha.trans hx.1, by linarith [hx.2, hu.2]⟩)
    have h_au : a + u = t := by dsimp [u]; ring
    rw [h_au] at h_cat
    rw [← h_cat, preisachOp_def, preisachOp_def]
    congr 2
    refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
    have hst : preisachState r₀ I a α = preisachState r₀ I₁ a α :=
      preisachState_congr_I (hr₀_01 α hα).1 (hr₀_01 α hα).2 (fun τ hτ ↦ (h_left τ hτ).1)
    have hnn := preisachState_nonneg (I := I) (t := a) hα hr₀_I
    have hle1 := preisachState_le_one (I := I) (t := a) hα hr₀_I
    congr 1
    exact preisachState_congr hst hnn hle1
      (fun τ hτ ↦ (h_right τ ⟨hτ.1, hτ.2.trans hu.2⟩).1)
  have hmaps : Set.MapsTo (fun x : ℝ ↦ x - a) (Set.Icc a (a + b)) (Set.Icc 0 b) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h_d2I : ∀ t ∈ Set.Icc a (a + b),
      HasDerivWithinAt I (preisachOp Rnat Rint q r₀ I t * S t * I t - I t)
        (Set.Icc a (a + b)) t := by
    intro t ht
    have hu : t - a ∈ Set.Icc 0 b := hmaps ht
    have hcomp : HasDerivWithinAt (fun x ↦ I₂ (x - a))
        (preisachOp Rnat Rint q (preisachState r₀ I₁ a) I₂ (t - a) * S₂ (t - a) * I₂ (t - a) -
          I₂ (t - a)) (Set.Icc a (a + b)) t := by
      have hsub : HasDerivWithinAt (fun x : ℝ ↦ x - a) 1 (Set.Icc a (a + b)) t :=
        (hasDerivWithinAt_id t _).sub_const a
      simpa only [Function.comp_def, mul_one] using (h2.2.2 (t - a) hu).1.comp t hsub hmaps
    have heq_t : I t = I₂ (t - a) ∧ S t = S₂ (t - a) := by
      simpa [add_sub_cancel] using h_right (t - a) hu
    rw [h_op_right ht, heq_t.1, heq_t.2]
    refine hcomp.congr (fun x hx ↦ ?_) heq_t.1
    have hx0 : x - a ∈ Set.Icc 0 b := hmaps hx
    simpa [add_sub_cancel] using (h_right (x - a) hx0).1
  have h_d2S : ∀ t ∈ Set.Icc a (a + b),
      HasDerivWithinAt S (-preisachOp Rnat Rint q r₀ I t * S t * I t - ρ * S t + ρ)
        (Set.Icc a (a + b)) t := by
    intro t ht
    have hu : t - a ∈ Set.Icc 0 b := hmaps ht
    have hcomp : HasDerivWithinAt (fun x ↦ S₂ (x - a))
        (-preisachOp Rnat Rint q (preisachState r₀ I₁ a) I₂ (t - a) * S₂ (t - a) * I₂ (t - a) -
          ρ * S₂ (t - a) + ρ) (Set.Icc a (a + b)) t := by
      have hsub : HasDerivWithinAt (fun x : ℝ ↦ x - a) 1 (Set.Icc a (a + b)) t :=
        (hasDerivWithinAt_id t _).sub_const a
      simpa only [Function.comp_def, mul_one] using (h2.2.2 (t - a) hu).2.comp t hsub hmaps
    have heq_t : I t = I₂ (t - a) ∧ S t = S₂ (t - a) := by
      simpa [add_sub_cancel] using h_right (t - a) hu
    rw [h_op_right ht, heq_t.1, heq_t.2]
    refine hcomp.congr (fun x hx ↦ ?_) heq_t.2
    have hx0 : x - a ∈ Set.Icc 0 b := hmaps hx
    simpa [add_sub_cancel] using (h_right (x - a) hx0).2
  refine ⟨⟨hIc, hSc, fun t ht ↦ ⟨?_, ?_⟩⟩, h_left, h_right⟩
  · exact hasDerivWithinAt_Icc_union ha (by linarith) h_d1I h_d2I t ht
  · exact hasDerivWithinAt_Icc_union ha (by linarith) h_d1S h_d2S t ht

theorem existsUnique_preisachSIRSolutionOn {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint)
    (hR : Rint ≤ Rnat) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (u : PreisachPhasePoint) {T : ℝ} (hT : 0 ≤ T) :
    ∃ I S : ℝ → ℝ, I 0 = u.I₀ ∧ S 0 = u.S₀ ∧
      IsPreisachSIRSolutionOn Rnat Rint ρ q u.r₀ I S T ∧
      ∀ I' S' : ℝ → ℝ, I' 0 = u.I₀ → S' 0 = u.S₀ →
        IsPreisachSIRSolutionOn Rnat Rint ρ q u.r₀ I' S' T →
        ∀ t ∈ Set.Icc 0 T, I' t = I t ∧ S' t = S t := by
  let Lq := (Rnat - Rint) * preisachSup q
  let B := 8 * Lq + 8 * Rnat + 2 * ρ + 1
  let M := 4 * Rnat + 3 * ρ + 2
  let δ := 1 / (2 * max B M)
  have hδ_pos : 0 < δ := (exists_preisachSIRSolutionOn_local hR₀ hR hρ₀ hq u).1
  have h_step : ∀ n : ℕ, ∀ v : PreisachPhasePoint,
      ∃ I S : ℝ → ℝ, I 0 = v.I₀ ∧ S 0 = v.S₀ ∧
        IsPreisachSIRSolutionOn Rnat Rint ρ q v.r₀ I S (n * δ) := by
    intro n
    induction n with
    | zero =>
      intro v
      refine ⟨fun _ ↦ v.I₀, fun _ ↦ v.S₀, rfl, rfl, ?_⟩
      simp only [Nat.cast_zero, zero_mul, isPreisachSIRSolutionOn_def, Set.Icc_self]
      refine ⟨continuousOn_const, continuousOn_const, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := ht
      subst ht0
      constructor <;>
        · rw [hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
          simpa using fun _ hs ↦ mem_of_mem_nhds hs
    | succ k ih =>
      intro v
      obtain ⟨_, I₁, S₁, hI10, hS10, hsol₁⟩ := exists_preisachSIRSolutionOn_local hR₀ hR hρ₀ hq v
      have hkδ : 0 ≤ δ := hδ_pos.le
      have hinv := sirSimplex_invariant_on hρ₀ hρ₁ hq hkδ hsol₁ (hI10.symm ▸ v.compat)
        (by simpa [hI10, hS10] using ⟨v.nonneg_I, v.nonneg_S, v.sum_le_one⟩)
        δ ⟨hkδ, le_rfl⟩
      let v' : PreisachPhasePoint :=
        ⟨I₁ δ, S₁ δ, preisachState v.r₀ I₁ δ, hinv.1.1, hinv.1.2.1, hinv.1.2.2, hinv.2⟩
      obtain ⟨I₂, S₂, hI20, hS20, hsol₂⟩ := ih v'
      obtain ⟨hcat, _, _⟩ := isPreisachSIRSolutionOn_concat q hkδ (by positivity)
        (hI10.symm ▸ v.compat) hsol₁ hsol₂ hI20 hS20
      refine ⟨fun t ↦ if t ≤ δ then I₁ t else I₂ (t - δ),
        fun t ↦ if t ≤ δ then S₁ t else S₂ (t - δ), ?_, ?_, ?_⟩
      · simp [hkδ, hI10]
      · simp [hkδ, hS10]
      · simpa [Nat.cast_succ, add_mul, one_mul, add_comm] using hcat
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hTn : T ≤ n * δ := by
    have := (div_lt_iff₀ hδ_pos).mp hn
    linarith
  obtain ⟨I, S, hI0, hS0, hsol_n⟩ := h_step n u
  have hsub : Set.Icc 0 T ⊆ Set.Icc 0 (n * δ) := Set.Icc_subset_Icc_right hTn
  have hsol_T : IsPreisachSIRSolutionOn Rnat Rint ρ q u.r₀ I S T :=
    ⟨hsol_n.1.mono hsub, hsol_n.2.1.mono hsub, fun t ht ↦
      ⟨(hsol_n.2.2 t (hsub ht)).1.mono hsub, (hsol_n.2.2 t (hsub ht)).2.mono hsub⟩⟩
  refine ⟨I, S, hI0, hS0, hsol_T, fun I' S' hI'0 hS'0 hsol' t ht ↦ ?_⟩
  have hG := preisachSIR_gronwall_bound hR₀ hR hρ₀ hρ₁ hq hT hsol' hsol_T
    (hI'0.symm ▸ u.compat) (hI0.symm ▸ u.compat)
    (by simpa [hI'0, hS'0] using ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩)
    (by simpa [hI0, hS0] using ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩) t ht
  have hC0 : |I' 0 - I 0| + |S' 0 - S 0| +
      2 * ((Rnat - Rint) * preisachSup q) * T *
        ∫ α in preisachTriangle, |u.r₀ α - u.r₀ α| = 0 := by
    simp [hI'0, hI0, hS'0, hS0]
  rw [hC0, zero_mul] at hG
  have h1 := hG.1
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (S' t - S t)])),
    sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (I' t - I t)]))⟩

/-- Global existence and uniqueness on `[0, ∞)` for the SIR–Preisach system. -/
theorem existsUnique_preisachSIRSolution {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (u : PreisachPhasePoint) :
    ∃ I S : ℝ → ℝ, I 0 = u.I₀ ∧ S 0 = u.S₀ ∧
      IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S ∧
      ∀ I' S' : ℝ → ℝ, I' 0 = u.I₀ → S' 0 = u.S₀ →
        IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I' S' →
        ∀ t ∈ Set.Ici 0, I' t = I t ∧ S' t = S t := by
  let chooseOn := fun (n : ℕ) ↦
    existsUnique_preisachSIRSolutionOn hR₀ hR hρ₀ hρ₁ hq u (Nat.cast_nonneg n)
  let In : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (chooseOn n)
  let Sn : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (Classical.choose_spec (chooseOn n))
  have h_spec : ∀ n : ℕ, In n 0 = u.I₀ ∧ Sn n 0 = u.S₀ ∧
      IsPreisachSIRSolutionOn Rnat Rint ρ q u.r₀ (In n) (Sn n) n ∧
      ∀ I' S' : ℝ → ℝ, I' 0 = u.I₀ → S' 0 = u.S₀ →
        IsPreisachSIRSolutionOn Rnat Rint ρ q u.r₀ I' S' n →
        ∀ t ∈ Set.Icc 0 (n : ℝ), I' t = In n t ∧ S' t = Sn n t :=
    fun n ↦ Classical.choose_spec (Classical.choose_spec (chooseOn n))
  have h_agree : ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ Set.Icc 0 (m : ℝ),
      In m t = In n t ∧ Sn m t = Sn n t := by
    intro m n hmn t ht
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have hsub : Set.Icc (0 : ℝ) m ⊆ Set.Icc 0 n := Set.Icc_subset_Icc_right hmn'
    have hsol_m : IsPreisachSIRSolutionOn Rnat Rint ρ q u.r₀ (In n) (Sn n) m :=
      ⟨(h_spec n).2.2.1.1.mono hsub, (h_spec n).2.2.1.2.1.mono hsub, fun τ hτ ↦
        ⟨((h_spec n).2.2.1.2.2 τ (hsub hτ)).1.mono hsub,
         ((h_spec n).2.2.1.2.2 τ (hsub hτ)).2.mono hsub⟩⟩
    have hpair := (h_spec m).2.2.2 (In n) (Sn n) (h_spec n).1 (h_spec n).2.1 hsol_m t ht
    exact ⟨hpair.1.symm, hpair.2.symm⟩
  let idx : ℝ → ℕ := fun t ↦ Nat.floor (max t 0) + 1
  have h_lt_idx : ∀ {t : ℝ}, 0 ≤ t → t < idx t := fun {t} ht ↦ by
    dsimp [idx]
    rw [max_eq_left ht]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  let I : ℝ → ℝ := fun t ↦ In (idx t) t
  let S : ℝ → ℝ := fun t ↦ Sn (idx t) t
  have h_eq_on : ∀ {n : ℕ} {t : ℝ}, t ∈ Set.Icc 0 (n : ℝ) → I t = In n t ∧ S t = Sn n t := by
    intro n t ht
    dsimp [I, S]
    rcases le_total (idx t) n with hle | hle
    · exact h_agree hle t ⟨ht.1, (h_lt_idx ht.1).le⟩
    · have hpair := h_agree hle t ht
      exact ⟨hpair.1.symm, hpair.2.symm⟩
  have hI0 : I 0 = u.I₀ := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ) := by simp
    have h := (h_eq_on (n := 0) h0mem).1
    simpa [(h_spec 0).1] using h
  have hS0 : S 0 = u.S₀ := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ) := by simp
    have h := (h_eq_on (n := 0) h0mem).2
    simpa [(h_spec 0).2.1] using h
  have hIc : ContinuousOn I (Set.Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    let n : ℕ := idx t
    have h_nhds : Set.Icc 0 (n : ℝ) ∈ 𝓝[Set.Ici 0] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio (n : ℝ), isOpen_Iio.mem_nhds (h_lt_idx ht0),
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
    have hc := (h_spec n).2.2.1.1 t ⟨ht0, (h_lt_idx ht0).le⟩
    refine (hc.congr_of_eventuallyEq ?_ (h_eq_on ⟨ht0, (h_lt_idx ht0).le⟩).1).mono_of_mem_nhdsWithin
      h_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h_eq_on hx).1
  have hSc : ContinuousOn S (Set.Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    let n : ℕ := idx t
    have h_nhds : Set.Icc 0 (n : ℝ) ∈ 𝓝[Set.Ici 0] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio (n : ℝ), isOpen_Iio.mem_nhds (h_lt_idx ht0),
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
    have hc := (h_spec n).2.2.1.2.1 t ⟨ht0, (h_lt_idx ht0).le⟩
    refine (hc.congr_of_eventuallyEq ?_ (h_eq_on ⟨ht0, (h_lt_idx ht0).le⟩).2).mono_of_mem_nhdsWithin
      h_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h_eq_on hx).2
  have h_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt I (preisachOp Rnat Rint q u.r₀ I t * S t * I t - I t) (Set.Ici 0) t ∧
      HasDerivWithinAt S (-preisachOp Rnat Rint q u.r₀ I t * S t * I t - ρ * S t + ρ)
        (Set.Ici 0) t := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    let n : ℕ := idx t
    have h_nhds : Set.Icc 0 (n : ℝ) ∈ 𝓝[Set.Ici 0] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio (n : ℝ), isOpen_Iio.mem_nhds (h_lt_idx ht0),
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
    have hd := (h_spec n).2.2.1.2.2 t ⟨ht0, (h_lt_idx ht0).le⟩
    have heq := h_eq_on (n := n) ⟨ht0, (h_lt_idx ht0).le⟩
    have hr₀_01 : ∀ α ∈ preisachTriangle, 0 ≤ u.r₀ α ∧ u.r₀ α ≤ 1 := fun α hα ↦ by
      rcases (u.compat.2 α hα).1 with h | h <;> exact ⟨by linarith, by linarith⟩
    have hR : preisachOp Rnat Rint q u.r₀ I t = preisachOp Rnat Rint q u.r₀ (In n) t := by
      rw [preisachOp_def, preisachOp_def]
      congr 2
      refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
      rw [preisachState_congr_I (hr₀_01 α hα).1 (hr₀_01 α hα).2
        (fun τ hτ ↦ (h_eq_on ⟨hτ.1, hτ.2.trans (h_lt_idx ht0).le⟩).1)]
    rw [hR, heq.1, heq.2]
    refine ⟨(hd.1.congr (fun x hx ↦ (h_eq_on hx).1) heq.1).mono_of_mem_nhdsWithin h_nhds,
      (hd.2.congr (fun x hx ↦ (h_eq_on hx).2) heq.2).mono_of_mem_nhdsWithin h_nhds⟩
  refine ⟨I, S, hI0, hS0, ⟨hIc, hSc, h_deriv⟩, fun I' S' hI'0 hS'0 hsol' t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  let n : ℕ := idx t
  have h_eq' := (h_spec n).2.2.2 I' S' hI'0 hS'0
    (isPreisachSIRSolutionOn_of_solution hsol') t ⟨ht0, (h_lt_idx ht0).le⟩
  have heq := h_eq_on (n := n) ⟨ht0, (h_lt_idx ht0).le⟩
  exact ⟨h_eq'.1.trans heq.1.symm, h_eq'.2.trans heq.2.symm⟩

end Papers.arxiv_2103_07989

