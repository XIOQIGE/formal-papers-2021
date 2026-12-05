module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.GroupPosterior

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Joint Hierarchical CRM--IBP Kernels and Scaled Poisson Kernels

Formalizes the Giry-measurable finite-base joint `(μ, Z) | B₀` kernels (`crmIBPKernel`,
`hibpFullJointKernel`), the unconditional joint hierarchical law `hibpFullJointLaw` of
`(B₀, (μ, Z))` together with its marginals, Laplace determinacy, and unconditional joint Laplace
functional, and the Giry-measurable scaled Poisson kernel `scaledPoissonLawKernel`.

## Main declarations

- Joint kernels and laws: `crmIBPKernel`, `crmIBPKernel_apply_of_isFiniteMeasure`,
  `crmIBPKernel_apply_of_not_isFiniteMeasure`, `isProbabilityMeasure_crmIBPJointLaw`,
  `isMarkovKernel_crmIBPKernel`, `fst_crmIBPJointLaw`, `snd_crmIBPJointLaw`,
  `fst_crmIBPKernel`, `snd_crmIBPKernel`, `hibpFullJointKernel`, `hibpFullJointKernel_apply`,
  `isMarkovKernel_hibpFullJointKernel`, `fst_hibpFullJointKernel`, `snd_hibpFullJointKernel`,
  `hibpFullJointLaw`, `hibpFullJointLaw_def`, `isProbabilityMeasure_hibpFullJointLaw`,
  `map_crm_hibpFullJointLaw`, `map_base_ibp_hibpFullJointLaw`,
  `measure_hibpFull_eq_of_joint_laplaceFunctional_eq`, `laplaceFunctional_hibpFullJointLaw`.
- Scaled Poisson kernel: `scaledPoissonLawKernel`, `scaledPoissonLawKernel_apply`,
  `isMarkovKernel_scaledPoissonLawKernel`.

## Source correspondence

Supports Section 3.4 Proposition 3.4 (``) of `arXiv:2103.11407v1`
(`HIBPslabposteriorSubmit.tex`) by assembling the Giry-measurable `(B₀, (μ, Z))` joint law and the
scaled Poisson random measure kernel `t ↦ (t • ρ).poissonLaw` under standard Lean axioms.

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure

/-! ### Shared Private Helpers -/

private def toFiniteBaseHP {X : Type*} [MeasurableSpace X] (B : Measure X) : FiniteMeasure X :=
  @dite _ (IsFiniteMeasure B) (Classical.propDecidable _) (fun hB ↦ ⟨B, hB⟩) (fun _ ↦ 0)

private lemma toFiniteBaseHP_of_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    (B : Measure X) [hB : IsFiniteMeasure B] : (toFiniteBaseHP B : Measure X) = B := by
  simp only [toFiniteBaseHP, hB, ↓reduceDIte, FiniteMeasure.toMeasure_mk]

private lemma toFiniteBaseHP_of_not_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    {B : Measure X} (hB : ¬ IsFiniteMeasure B) : (toFiniteBaseHP B : Measure X) = 0 := by
  simp only [toFiniteBaseHP, hB, ↓reduceDIte, FiniteMeasure.toMeasure_zero]

private lemma measurable_toFiniteBaseHP {X : Type*} [MeasurableSpace X] :
    Measurable (toFiniteBaseHP (X := X)) := by
  classical
  have hcoe : (fun B : Measure X ↦ (toFiniteBaseHP B).val) =
      fun B ↦ if IsFiniteMeasure B then B else 0 := by
    funext B; by_cases hB : IsFiniteMeasure B <;> simp [toFiniteBaseHP, hB]
  exact (hcoe ▸ Measurable.ite FiniteMeasure.measurableSet_isFiniteMeasure
    measurable_id measurable_const).subtype_mk

/-! ### Section 1: Joint Hierarchical `(B₀, μ, Z)` Kernels and Laws -/

/-- Giry-measurable finite-base joint `(μ_j, Z_j) | B₀` Markov kernel, agreeing with
`crmIBPJointLaw B₀ ν G M` on finite `B₀` and defaulting to `crmIBPJointLaw 0 ν G M` otherwise. -/
def crmIBPKernel {X : Type*} [MeasurableSpace X] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    Kernel (Measure X) (Measure X × (Fin M → Measure X)) where
  toFun B :=
    let κ : Kernel (X × ℝ≥0) (Fin M → ℝ≥0) := (piMarkKernel G M).comap Prod.snd measurable_snd
    (Measure.infinitePi fun n : ℕ ↦
        (((toFiniteBaseHP B : Measure X).prod (ν.poissonPiece n)) ⊗ₘ κ).finitePoissonLawOf).map
      fun N ↦ (crmFromMarkedPRM (Measure.sum N), ibpMeasureFromPRM (Measure.sum N))
  measurable' := by
    let piece (n : ℕ) : FiniteMeasure ℝ≥0 := ⟨ν.poissonPiece n, inferInstance⟩
    let κ : Kernel (X × ℝ≥0) (Fin M → ℝ≥0) := (piMarkKernel G M).comap Prod.snd measurable_snd
    let baseInt (n : ℕ) (B : Measure X) : Measure (X × ℝ≥0) :=
      (toFiniteBaseHP B : Measure X).prod (ν.poissonPiece n)
    have hbaseInt (n : ℕ) : Measurable (baseInt n) :=
      FiniteMeasure.measurable_fun_prod.comp
        (measurable_toFiniteBaseHP.prodMk (measurable_const (a := piece n)))
    have hpieceInt (n : ℕ) : Measurable fun B : Measure X ↦ baseInt n B ⊗ₘ κ := by
      refine Measure.measurable_measure.mpr fun s hs ↦ ?_
      have hval (B : Measure X) :
          (baseInt n B ⊗ₘ κ) s = ∫⁻ q, κ q (Prod.mk q ⁻¹' s) ∂baseInt n B := by
        let _ : IsFiniteMeasure (toFiniteBaseHP B : Measure X) := (toFiniteBaseHP B).prop
        exact Measure.compProd_apply hs
      simp_rw [hval]
      exact (Measure.measurable_lintegral (Kernel.measurable_kernel_prodMk_left hs)).comp
        (hbaseInt n)
    let pieceLaw (n : ℕ) (B : Measure X) :
        ProbabilityMeasure (Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) :=
      ⟨(baseInt n B ⊗ₘ κ).finitePoissonLawOf, inferInstance⟩
    have hpi : Measurable fun B : Measure X ↦
        Measure.infinitePi fun n : ℕ ↦
          (pieceLaw n B : Measure (Measure ((X × ℝ≥0) × (Fin M → ℝ≥0)))) :=
      TauCeti.MeasureTheory.measurable_infinitePi.comp
        (Measurable.of_eval fun n ↦ Measurable.subtype_mk
          (Measure.measurable_finitePoissonLawOf.comp (hpieceInt n)))
    exact (Measure.measurable_map _
      ((measurable_crmFromMarkedPRM.prodMk measurable_ibpMeasureFromPRM).comp
        Measure.measurable_sum)).comp hpi

private lemma crmIBPKernel_eq_of_finite {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) (B : Measure X) [IsFiniteMeasure B] :
    (Measure.infinitePi fun n : ℕ ↦
        ((B.prod (ν.poissonPiece n)) ⊗ₘ
          ((piMarkKernel G M).comap Prod.snd measurable_snd)).finitePoissonLawOf).map
      (fun N ↦ (crmFromMarkedPRM (Measure.sum N), ibpMeasureFromPRM (Measure.sum N))) =
      crmIBPJointLaw B ν G M := by
  let κ : Kernel (X × ℝ≥0) (Fin M → ℝ≥0) := (piMarkKernel G M).comap Prod.snd measurable_snd
  let P : Measure (ℕ → Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) :=
    Measure.infinitePi fun n : ℕ ↦ ((B.prod (ν.poissonPiece n)) ⊗ₘ κ).finitePoissonLawOf
  have hsum_eq : P.map Measure.sum = (markedIBPIntensity B ν G M).poissonLaw := by
    have hid : (markedIBPIntensity B ν G M).poissonLaw =
        (markedIBPIntensity B ν G M).poissonLaw.map id := Measure.map_id.symm
    rw [hid]
    refine Measure.map_eq_of_laplaceFunctional_eq Measure.measurable_sum.aemeasurable
      measurable_id.aemeasurable fun g hg ↦ ?_
    have hL (n : ℕ) :
        P.laplaceFunctional (fun N ↦ N n) g =
          (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg (g p) : ℝ≥0∞)
            ∂((B.prod (ν.poissonPiece n)) ⊗ₘ κ)) : ℝ≥0∞) := by
      calc P.laplaceFunctional (fun N ↦ N n) g
          = (((B.prod (ν.poissonPiece n)) ⊗ₘ κ).finitePoissonLawOf).laplaceFunctional id g := by
            simpa only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq] using
              (measurePreserving_eval_infinitePi
                (fun k : ℕ ↦ ((B.prod (ν.poissonPiece k)) ⊗ₘ κ).finitePoissonLawOf)
                n).lintegral_comp (Measure.measurable_expNeg_lintegral measurable_id hg)
        _ = _ := Measure.laplaceFunctional_finitePoissonLawOf _ hg
    have hsum :=
      (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
        (fun n ↦ measurable_pi_apply n) hg hL
    change P.laplaceFunctional Measure.sum g = _ at hsum
    rw [hsum, Measure.laplaceFunctional_poissonLaw _ hg, markedIBPIntensity_def]
    congr 2
    have hh : Measurable fun p : (X × ℝ≥0) × (Fin M → ℝ≥0) ↦
        1 - (ENNReal.expNeg (g p) : ℝ≥0∞) := by fun_prop
    rw [lintegral_sum_measure]
    have hcp (n : ℕ) :
        ∫⁻ p, 1 - (ENNReal.expNeg (g p) : ℝ≥0∞) ∂((B.prod (ν.poissonPiece n)) ⊗ₘ κ) =
          ∫⁻ x, ∫⁻ s, ∫⁻ a, 1 - (ENNReal.expNeg (g ((x, s), a)) : ℝ≥0∞) ∂κ (x, s)
            ∂ν.poissonPiece n ∂B := by
      rw [Measure.lintegral_compProd hh,
        lintegral_prod _ (hh.lintegral_kernel_prod_right' (κ := κ)).aemeasurable]
    simp_rw [hcp]
    rw [← lintegral_tsum fun n ↦
      ((hh.lintegral_kernel_prod_right' (κ := κ)).lintegral_prod_right').aemeasurable]
    have hinner (x : X) :
        ∑' n, ∫⁻ s, ∫⁻ a, 1 - (ENNReal.expNeg (g ((x, s), a)) : ℝ≥0∞) ∂κ (x, s)
            ∂ν.poissonPiece n =
          ∫⁻ s, ∫⁻ a, 1 - (ENNReal.expNeg (g ((x, s), a)) : ℝ≥0∞) ∂κ (x, s) ∂ν := by
      rw [← lintegral_sum_measure, Measure.sum_poissonPiece]
    simp_rw [hinner, ← lintegral_prod _ (hh.lintegral_kernel_prod_right' (κ := κ)).aemeasurable,
      ← Measure.lintegral_compProd hh]
    rfl
  rw [crmIBPJointLaw_def, ← hsum_eq,
    Measure.map_map (measurable_crmFromMarkedPRM.prodMk measurable_ibpMeasureFromPRM)
      Measure.measurable_sum]
  rfl

/-- On finite `B`, `crmIBPKernel ν G M B` equals `crmIBPJointLaw B ν G M`. -/
theorem crmIBPKernel_apply_of_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) (B : Measure X) [IsFiniteMeasure B] :
    crmIBPKernel ν G M B = crmIBPJointLaw B ν G M := by
  dsimp [crmIBPKernel]; rw [toFiniteBaseHP_of_isFiniteMeasure]
  exact crmIBPKernel_eq_of_finite ν G M B

/-- On non-finite `B`, `crmIBPKernel ν G M B` defaults to `crmIBPJointLaw 0 ν G M`. -/
theorem crmIBPKernel_apply_of_not_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) {B : Measure X} (hB : ¬ IsFiniteMeasure B) :
    crmIBPKernel ν G M B = crmIBPJointLaw (0 : Measure X) ν G M := by
  dsimp [crmIBPKernel]; rw [toFiniteBaseHP_of_not_isFiniteMeasure hB]
  exact crmIBPKernel_eq_of_finite ν G M 0

/-- Every `crmIBPJointLaw B ν G M` is a probability measure. -/
instance isProbabilityMeasure_crmIBPJointLaw {X : Type*} [MeasurableSpace X]
    (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    IsProbabilityMeasure (crmIBPJointLaw B ν G M) := by
  rw [crmIBPJointLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_crmFromMarkedPRM.prodMk measurable_ibpMeasureFromPRM).aemeasurable).mpr
    inferInstance

/-- `crmIBPKernel ν G M` is a Markov kernel. -/
instance isMarkovKernel_crmIBPKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    IsMarkovKernel (crmIBPKernel (X := X) ν G M) :=
  ⟨fun B ↦ by
    classical
    by_cases hB : IsFiniteMeasure B
    · rw [crmIBPKernel_apply_of_isFiniteMeasure ν G M B]; infer_instance
    · rw [crmIBPKernel_apply_of_not_isFiniteMeasure ν G M hB]; infer_instance⟩

/-- First marginal of `crmIBPJointLaw B ν G M` is `crmLaw ν B`. -/
theorem fst_crmIBPJointLaw {X : Type*} [MeasurableSpace X] (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    (crmIBPJointLaw B ν G M).fst = crmLaw ν B := by
  rw [Measure.fst, crmIBPJointLaw_def, Measure.map_map measurable_fst
    (measurable_crmFromMarkedPRM.prodMk measurable_ibpMeasureFromPRM),
    ← Measure.map_id (μ := crmLaw ν B)]
  refine Measure.map_eq_of_laplaceFunctional_eq measurable_crmFromMarkedPRM.aemeasurable
    aemeasurable_id fun f hf ↦ ?_
  have h1 : (markedIBPIntensity B ν G M).poissonLaw.laplaceFunctional crmFromMarkedPRM f =
      ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f x ∂p.1 +
        ∑ i : Fin M, ∫⁻ x, (0 : ℝ≥0∞) ∂p.2 i) : ℝ≥0∞) ∂crmIBPJointLaw B ν G M := by
    rw [crmIBPJointLaw_def, lintegral_map (by fun_prop)
      (measurable_crmFromMarkedPRM.prodMk measurable_ibpMeasureFromPRM),
      Measure.laplaceFunctional_def]
    simp only [lintegral_zero, Finset.sum_const_zero, add_zero]
  rw [show (Prod.fst ∘ fun a ↦ (crmFromMarkedPRM a, ibpMeasureFromPRM a)) =
      crmFromMarkedPRM from rfl,
    h1, laplaceFunctional_crmIBPJointLaw B ν G M hf (fun _ ↦ measurable_const)]
  have hL := laplaceFunctional_crmLaw ν B hf
  rw [hL]; simp

/-- Second marginal of `crmIBPJointLaw B ν G M` is `ibpLaw B ν G M`. -/
theorem snd_crmIBPJointLaw {X : Type*} [MeasurableSpace X] (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    (crmIBPJointLaw B ν G M).snd = ibpLaw B ν G M := by
  rw [Measure.snd, crmIBPJointLaw_def, Measure.map_map measurable_snd
    (measurable_crmFromMarkedPRM.prodMk measurable_ibpMeasureFromPRM), ibpLaw_def]
  rfl

/-- First marginal of `crmIBPKernel ν G M B` is `crmKernel ν B`. -/
theorem fst_crmIBPKernel {X : Type*} [MeasurableSpace X] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) (B : Measure X) :
    (crmIBPKernel ν G M B).fst = crmKernel ν B := by
  classical
  by_cases hB : IsFiniteMeasure B
  · rw [crmIBPKernel_apply_of_isFiniteMeasure ν G M B, fst_crmIBPJointLaw,
      crmKernel_apply_of_isFiniteMeasure]
  · rw [crmIBPKernel_apply_of_not_isFiniteMeasure ν G M hB, fst_crmIBPJointLaw,
      crmKernel_apply_of_not_isFiniteMeasure ν hB]

/-- Second marginal of `crmIBPKernel ν G M B` is `ibpKernel ν G M B`. -/
theorem snd_crmIBPKernel {X : Type*} [MeasurableSpace X] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) (B : Measure X) :
    (crmIBPKernel ν G M B).snd = ibpKernel ν G M B := by
  classical
  by_cases hB : IsFiniteMeasure B
  · rw [crmIBPKernel_apply_of_isFiniteMeasure ν G M B, snd_crmIBPJointLaw,
      ibpKernel_apply_of_isFiniteMeasure]
  · rw [crmIBPKernel_apply_of_not_isFiniteMeasure ν G M hB, snd_crmIBPJointLaw,
      ibpKernel_apply_of_not_isFiniteMeasure ν G M hB]

/-- Joint `(μ, Z) | B₀` Markov kernel across `J` groups. -/
def hibpFullJointKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    Kernel (Measure X) ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X)) where
  toFun B₀ := (Measure.pi fun j : Fin J ↦ crmIBPKernel (ν j) (G j) (M j) B₀).map
    fun p ↦ (fun j ↦ (p j).1, fun j ↦ (p j).2)
  measurable' := by
    let p (j : Fin J) (B₀ : Measure X) :
        ProbabilityMeasure (Measure X × (Fin (M j) → Measure X)) :=
      ⟨crmIBPKernel (ν j) (G j) (M j) B₀, inferInstance⟩
    have hp (j : Fin J) : Measurable (p j) :=
      (crmIBPKernel (X := X) (ν j) (G j) (M j)).measurable.subtype_mk
    have hpi : Measurable fun B₀ : Measure X ↦
        Measure.pi fun j : Fin J ↦ crmIBPKernel (ν j) (G j) (M j) B₀ := by
      have heq : (fun B₀ : Measure X ↦
            Measure.pi fun j : Fin J ↦ crmIBPKernel (ν j) (G j) (M j) B₀) =
          fun B₀ ↦ (ProbabilityMeasure.pi fun j ↦ p j B₀).toMeasure := by
        funext B₀; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
      rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p hp
    have hm : Measurable fun p : (∀ j : Fin J, Measure X × (Fin (M j) → Measure X)) ↦
        (fun j ↦ (p j).1, fun j ↦ (p j).2) :=
      (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j))
    exact (Measure.measurable_map _ hm).comp hpi

/-- Evaluation of `hibpFullJointKernel`. -/
@[simp, grind =] theorem hibpFullJointKernel_apply {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (B₀ : Measure X) :
    hibpFullJointKernel ν G M B₀ =
      (Measure.pi fun j : Fin J ↦ crmIBPKernel (ν j) (G j) (M j) B₀).map
        fun p ↦ (fun j ↦ (p j).1, fun j ↦ (p j).2) := (rfl)

/-- `hibpFullJointKernel ν G M` is a Markov kernel. -/
instance isMarkovKernel_hibpFullJointKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    IsMarkovKernel (hibpFullJointKernel (X := X) ν G M) := by
  refine ⟨fun B₀ ↦ ?_⟩
  have hm : Measurable fun p : (∀ j : Fin J, Measure X × (Fin (M j) → Measure X)) ↦
      (fun j ↦ (p j).1, fun j ↦ (p j).2) := by fun_prop
  rw [hibpFullJointKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- First marginal of `hibpFullJointKernel ν G M B₀` is the conditional CRM product. -/
theorem fst_hibpFullJointKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (B₀ : Measure X) :
    (hibpFullJointKernel ν G M B₀).fst = Measure.pi fun j : Fin J ↦ crmKernel (ν j) B₀ := by
  have hm : Measurable fun p : (∀ j : Fin J, Measure X × (Fin (M j) → Measure X)) ↦
      (fun j ↦ (p j).1, fun j ↦ (p j).2) := by fun_prop
  rw [Measure.fst, hibpFullJointKernel_apply, Measure.map_map measurable_fst hm]
  change (Measure.pi fun j : Fin J ↦ crmIBPKernel (ν j) (G j) (M j) B₀).map
    (fun p j ↦ Prod.fst (p j)) = _
  rw [Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
  congr 1; funext j; exact fst_crmIBPKernel (ν j) (G j) (M j) B₀

/-- Second marginal of `hibpFullJointKernel ν G M B₀` is `hibpGroupKernel ν G M B₀`. -/
theorem snd_hibpFullJointKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (B₀ : Measure X) :
    (hibpFullJointKernel ν G M B₀).snd = hibpGroupKernel ν G M B₀ := by
  have hm : Measurable fun p : (∀ j : Fin J, Measure X × (Fin (M j) → Measure X)) ↦
      (fun j ↦ (p j).1, fun j ↦ (p j).2) := by fun_prop
  rw [Measure.snd, hibpFullJointKernel_apply, Measure.map_map measurable_snd hm]
  change (Measure.pi fun j : Fin J ↦ crmIBPKernel (ν j) (G j) (M j) B₀).map
    (fun p j ↦ Prod.snd (p j)) = _
  rw [Measure.pi_map_pi fun _ ↦ measurable_snd.aemeasurable, hibpGroupKernel_apply]
  congr 1; funext j; exact snd_crmIBPKernel (ν j) (G j) (M j) B₀

/-- Full hierarchical joint law of `(B₀, (μ, Z))`. -/
def hibpFullJointLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    Measure (Measure X × ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X))) :=
  (crmLaw τ₀ G₀) ⊗ₘ hibpFullJointKernel ν G M

/-- Defining equation for `hibpFullJointLaw`. -/
theorem hibpFullJointLaw_def {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    hibpFullJointLaw G₀ τ₀ ν G M = (crmLaw τ₀ G₀) ⊗ₘ hibpFullJointKernel ν G M := (rfl)

/-- Every `hibpFullJointLaw G₀ τ₀ ν G M` is a probability measure. -/
instance isProbabilityMeasure_hibpFullJointLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    IsProbabilityMeasure (hibpFullJointLaw G₀ τ₀ ν G M) := by
  rw [hibpFullJointLaw_def]; infer_instance

/-- Marginalizing `hibpFullJointLaw` to `μ` yields `multivariateCRMLaw G₀ τ₀ ν`. -/
theorem map_crm_hibpFullJointLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    (hibpFullJointLaw G₀ τ₀ ν G M).map (fun q ↦ q.2.1) = multivariateCRMLaw G₀ τ₀ ν := by
  rw [hibpFullJointLaw_def, show (fun q : Measure X ×
      ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X)) ↦ q.2.1) =
      Prod.fst ∘ Prod.snd from rfl, ← Measure.map_map measurable_fst measurable_snd]
  change ((crmLaw τ₀ G₀ ⊗ₘ hibpFullJointKernel ν G M).snd).map Prod.fst =
    multivariateCRMLaw G₀ τ₀ ν
  rw [Measure.snd_compProd, Measure.map_bind
    (hibpFullJointKernel (X := X) ν G M).measurable.aemeasurable measurable_fst.aemeasurable]
  change (crmLaw τ₀ G₀).bind (fun B₀ ↦ (hibpFullJointKernel ν G M B₀).fst) = _
  simp_rw [fst_hibpFullJointKernel]; rw [multivariateCRMLaw_def]

/-- Marginalizing `hibpFullJointLaw` to `(B₀, Z)` yields `hibpJointLaw G₀ τ₀ ν G M`. -/
theorem map_base_ibp_hibpFullJointLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    (hibpFullJointLaw G₀ τ₀ ν G M).map (fun q ↦ (q.1, q.2.2)) = hibpJointLaw G₀ τ₀ ν G M := by
  rw [hibpFullJointLaw_def, hibpJointLaw_def]
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  let proj : Measure X × ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X)) →
      Measure X × (∀ j : Fin J, Fin (M j) → Measure X) := fun q ↦ (q.1, q.2.2)
  have hm : Measurable proj := by fun_prop
  rw [Measure.map_apply hm (hE.prod hF), Measure.compProd_apply (hm (hE.prod hF)),
    Measure.compProd_apply (hE.prod hF)]
  refine lintegral_congr fun B₀ ↦ ?_
  by_cases hB : B₀ ∈ E
  · have hpre : Prod.mk B₀ ⁻¹' (proj ⁻¹' (E ×ˢ F)) = Prod.snd ⁻¹' F := by
      ext p; simp [proj, hB]
    have hpre2 : Prod.mk B₀ ⁻¹' (E ×ˢ F) = F := by ext p; simp [hB]
    rw [hpre, hpre2, ← Measure.map_apply measurable_snd hF, ← Measure.snd,
      snd_hibpFullJointKernel]
  · have hpre : Prod.mk B₀ ⁻¹' (proj ⁻¹' (E ×ˢ F)) = ∅ := by ext p; simp [proj, hB]
    have hpre2 : Prod.mk B₀ ⁻¹' (E ×ˢ F) = ∅ := by ext p; simp [hB]
    rw [hpre, hpre2, measure_empty, measure_empty]

/-- Laplace determinacy for joint laws on `(B₀, (μ, Z))`. -/
theorem measure_hibpFull_eq_of_joint_laplaceFunctional_eq {X : Type*} [MeasurableSpace X]
    {J : ℕ} {M : Fin J → ℕ}
    {P Q : Measure (Measure X × ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X)))}
    [IsFiniteMeasure P]
    (h : ∀ (f₀ : X → ℝ≥0∞) (g : Fin J → X → ℝ≥0∞) (f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞),
      Measurable f₀ → (∀ j, Measurable (g j)) → (∀ j i, Measurable (f j i)) →
      ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∫⁻ x, g j x ∂p.2.1 j +
          ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2.2 j i) : ℝ≥0∞) ∂P =
        ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∫⁻ x, g j x ∂p.2.1 j +
          ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2.2 j i) : ℝ≥0∞) ∂Q) :
    P = Q := by
  let idx := Option (Fin J ⊕ Σ j : Fin J, Fin (M j))
  let toOpt : Measure X × ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X)) →
      idx → Measure X := fun p o ↦ match o with
    | none => p.1
    | some (.inl j) => p.2.1 j
    | some (.inr s) => p.2.2 s.1 s.2
  let fromOpt : (idx → Measure X) →
      Measure X × ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X)) :=
    fun W ↦ (W none, (fun j ↦ W (some (.inl j)), fun j i ↦ W (some (.inr ⟨j, i⟩))))
  have hto : Measurable toOpt := measurable_pi_iff.mpr fun o ↦ by
    rcases o with _ | (j | s)
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply s.2).comp
        ((measurable_pi_apply s.1).comp (measurable_snd.comp measurable_snd))
  have hfrom : Measurable fromOpt := by fun_prop
  have hinv : fromOpt ∘ toOpt = id := rfl
  let e := Fintype.equivFin idx
  have hmap : P.map toOpt = Q.map toOpt := by
    let toF (W : idx → Measure X) k := W (e.symm k)
    let fromF (U : Fin (Fintype.card idx) → Measure X) o := U (e o)
    have htF : Measurable toF := by fun_prop
    have hfF : Measurable fromF := by fun_prop
    have hlF : fromF ∘ toF = id := by funext W o; dsimp [fromF, toF]; rw [e.symm_apply_apply]
    have hF : (P.map toOpt).map toF = (Q.map toOpt).map toF :=
      map_pi_eq_of_joint_laplaceFunctional_eq htF.aemeasurable htF.aemeasurable fun hTest hh ↦ by
        have hsum (p : Measure X × ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X))) :
            (∑ k, ∫⁻ x, hTest k x ∂toOpt p (e.symm k)) =
              ∫⁻ x, hTest (e none) x ∂p.1 + ∑ j, ∫⁻ x, hTest (e (some (.inl j))) x ∂p.2.1 j +
                ∑ j, ∑ i, ∫⁻ x, hTest (e (some (.inr ⟨j, i⟩))) x ∂p.2.2 j i := by
          rw [← Equiv.sum_comp e fun k ↦ ∫⁻ x, hTest k x ∂toOpt p (e.symm k), Fintype.sum_option,
            Fintype.sum_sum_type, Fintype.sum_sigma]
          simp only [Equiv.symm_apply_apply, add_assoc]; rfl
        rw [lintegral_map (by fun_prop) hto, lintegral_map (by fun_prop) hto]
        simpa only [toF, Function.comp_apply, hsum] using
          h (hTest (e none)) (fun j ↦ hTest (e (some (.inl j))))
            (fun j i ↦ hTest (e (some (.inr ⟨j, i⟩)))) (hh _) (fun j ↦ hh _) (fun j i ↦ hh _)
    rw [← Measure.map_id (μ := P.map toOpt), ← Measure.map_id (μ := Q.map toOpt), ← hlF,
      ← Measure.map_map hfF htF, ← Measure.map_map hfF htF, hF]
  rw [← Measure.map_id (μ := P), ← Measure.map_id (μ := Q), ← hinv,
    ← Measure.map_map hfrom hto, ← Measure.map_map hfrom hto, hmap]

/-- Unconditional joint Laplace functional of `hibpFullJointLaw G₀ τ₀ ν G M`. -/
theorem laplaceFunctional_hibpFullJointLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    {M : Fin J → ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    {f₀ : X → ℝ≥0∞} (hf₀ : Measurable f₀)
    {g : Fin J → X → ℝ≥0∞} (hg : ∀ j, Measurable (g j))
    {f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞} (hf : ∀ j i, Measurable (f j i)) :
    ∫⁻ q, (ENNReal.expNeg (∫⁻ x, f₀ x ∂q.1 + ∑ j, ∫⁻ x, g j x ∂q.2.1 j +
        ∑ j, ∑ i, ∫⁻ x, f j i x ∂q.2.2 j i) : ℝ≥0∞) ∂hibpFullJointLaw G₀ τ₀ ν G M =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y +
        ∑ j : Fin J, ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * g j y) : ℝ≥0∞) *
          ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s) ∂ν j)) : ℝ≥0∞))
        ∂τ₀ ∂G₀) : ℝ≥0∞) := by
  let Ψ (y : X) : ℝ≥0∞ := ∑ j : Fin J, ∫⁻ s,
    (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * g j y) : ℝ≥0∞) *
      ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s) ∂ν j
  have hΨ_inner (j : Fin J) : Measurable fun q : X × ℝ≥0 ↦
      (1 : ℝ≥0∞) - (ENNReal.expNeg ((q.2 : ℝ≥0∞) * g j q.1) : ℝ≥0∞) *
        ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i q.1) : ℝ≥0∞) ∂G j q.2 :=
    measurable_const.sub ((measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
        ((hg j).comp measurable_fst)))).mul (Finset.measurable_prod Finset.univ fun i _ ↦
      (show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * f j i r.1.1) : ℝ≥0∞) by
        fun_prop).lintegral_kernel_prod_right' (κ := (G j).comap Prod.snd measurable_snd)))
  have hΨ_m : Measurable Ψ := Finset.measurable_sum Finset.univ fun j _ ↦
    (hΨ_inner j).lintegral_prod_right'
  have hm_lap : Measurable fun q : Measure X ×
      ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X)) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂q.1 + ∑ j, ∫⁻ x, g j x ∂q.2.1 j +
        ∑ j, ∑ i, ∫⁻ x, f j i x ∂q.2.2 j i) : ℝ≥0∞) := by fun_prop
  rw [hibpFullJointLaw_def, Measure.lintegral_compProd hm_lap]
  have hae : (fun B₀ ↦ ∫⁻ mz, (ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀ + ∑ j, ∫⁻ x, g j x ∂mz.1 j +
        ∑ j, ∑ i, ∫⁻ x, f j i x ∂mz.2 j i) : ℝ≥0∞) ∂hibpFullJointKernel ν G M B₀) =ᵐ[
      crmLaw τ₀ G₀] fun B₀ ↦ (ENNReal.expNeg (∫⁻ y, (f₀ y + Ψ y) ∂B₀) : ℝ≥0∞) := by
    filter_upwards [ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀] with B₀ hB₀
    let _ : IsFiniteMeasure B₀ := hB₀
    have hm_map : Measurable fun p : (∀ j : Fin J, Measure X × (Fin (M j) → Measure X)) ↦
        (fun j ↦ (p j).1, fun j ↦ (p j).2) := by fun_prop
    rw [hibpFullJointKernel_apply, lintegral_map (by fun_prop) hm_map]
    dsimp only [Function.comp_apply]
    simp_rw [add_assoc, ENNReal.expNeg_add, ENNReal.coe_mul]
    rw [lintegral_const_mul _ (by fun_prop)]
    have hpt (p : ∀ j : Fin J, Measure X × (Fin (M j) → Measure X)) :
        (ENNReal.expNeg (∑ j, ∫⁻ x, g j x ∂(p j).1) : ℝ≥0∞) *
          (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂(p j).2 i) : ℝ≥0∞) =
          ∏ j : Fin J, (ENNReal.expNeg (∫⁻ x, g j x ∂(p j).1 +
            ∑ i, ∫⁻ x, f j i x ∂(p j).2 i) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← Finset.sum_add_distrib,
        ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    simp_rw [hpt]
    rw [lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ crmIBPKernel (ν j) (G j) (M j) B₀)
      (g := fun j p ↦ (ENNReal.expNeg (∫⁻ x, g j x ∂p.1 + ∑ i, ∫⁻ x, f j i x ∂p.2 i) : ℝ≥0∞))
      fun j ↦ by fun_prop]
    have hprod :
        (∏ j : Fin J, ∫⁻ p, (ENNReal.expNeg (∫⁻ x, g j x ∂p.1 +
          ∑ i, ∫⁻ x, f j i x ∂p.2 i) : ℝ≥0∞) ∂crmIBPKernel (ν j) (G j) (M j) B₀) =
          ∏ j : Fin J, (ENNReal.expNeg (∫⁻ y, ∫⁻ s, (1 -
            (ENNReal.expNeg ((s : ℝ≥0∞) * g j y) : ℝ≥0∞) *
              ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s)
            ∂ν j ∂B₀) : ℝ≥0∞) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [crmIBPKernel_apply_of_isFiniteMeasure,
          laplaceFunctional_crmIBPJointLaw B₀ (ν j) (G j) (M j) (hg j) (hf j)]
    rw [hprod, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← ENNReal.coe_mul,
      ← ENNReal.expNeg_add, lintegral_add_left hf₀]
    congr 2
    rw [← lintegral_finsetSum Finset.univ fun j _ ↦ (hΨ_inner j).lintegral_prod_right']
  rw [lintegral_congr_ae hae]
  have hL0 := laplaceFunctional_crmLaw τ₀ G₀ (f := fun y ↦ f₀ y + Ψ y) (hf₀.add hΨ_m)
  rw [Measure.laplaceFunctional_def] at hL0; simp only [id_eq] at hL0
  simpa only [Ψ] using hL0

/-- Giry-measurable Markov kernel `t ↦ (t • ρ).poissonLaw` on `ℝ≥0` via `ρ.poissonPiece`. -/
def scaledPoissonLawKernel (ρ : Measure ℝ≥0) [SigmaFinite ρ] : Kernel ℝ≥0 (Measure ℝ≥0) where
  toFun t :=
    (Measure.infinitePi fun n : ℕ ↦ (t • ρ.poissonPiece n).finitePoissonLawOf).map Measure.sum
  measurable' := by
    let sPiece (n : ℕ) (t : ℝ≥0) : Measure ℝ≥0 := t • ρ.poissonPiece n
    have hsPiece (n : ℕ) : Measurable (sPiece n) := by
      refine Measure.measurable_measure.mpr fun A _ ↦ ?_
      simp only [sPiece, smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact measurable_coe_nnreal_ennreal.mul_const _
    let pieceLaw (n : ℕ) (t : ℝ≥0) : ProbabilityMeasure (Measure ℝ≥0) :=
      ⟨(sPiece n t).finitePoissonLawOf, inferInstance⟩
    have hpieceLaw (n : ℕ) : Measurable (pieceLaw n) :=
      (Measure.measurable_finitePoissonLawOf.comp (hsPiece n)).subtype_mk
    have hpi : Measurable fun t : ℝ≥0 ↦
        Measure.infinitePi fun n : ℕ ↦ (pieceLaw n t : Measure (Measure ℝ≥0)) :=
      TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval hpieceLaw)
    exact (Measure.measurable_map _ Measure.measurable_sum).comp hpi

/-- Evaluation of `scaledPoissonLawKernel ρ` as `(t • ρ).poissonLaw`. -/
@[simp, grind =] theorem scaledPoissonLawKernel_apply (ρ : Measure ℝ≥0) [SigmaFinite ρ]
    (t : ℝ≥0) : scaledPoissonLawKernel ρ t = (t • ρ).poissonLaw := by
  let P : Measure (ℕ → Measure ℝ≥0) :=
    Measure.infinitePi fun n : ℕ ↦ (t • ρ.poissonPiece n).finitePoissonLawOf
  have hid : (t • ρ).poissonLaw = (t • ρ).poissonLaw.map id := Measure.map_id.symm
  change P.map Measure.sum = (t • ρ).poissonLaw
  rw [hid]
  refine Measure.map_eq_of_laplaceFunctional_eq Measure.measurable_sum.aemeasurable
    measurable_id.aemeasurable fun g hg ↦ ?_
  have hL (n : ℕ) : P.laplaceFunctional (fun N ↦ N n) g =
      (ENNReal.expNeg (∫⁻ s, 1 - (ENNReal.expNeg (g s) : ℝ≥0∞) ∂(t • ρ.poissonPiece n)) :
        ℝ≥0∞) := by
    calc P.laplaceFunctional (fun N ↦ N n) g
        = (t • ρ.poissonPiece n).finitePoissonLawOf.laplaceFunctional id g := by
          simpa only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq] using
            (measurePreserving_eval_infinitePi
              (fun k : ℕ ↦ (t • ρ.poissonPiece k).finitePoissonLawOf) n).lintegral_comp
              (Measure.measurable_expNeg_lintegral measurable_id hg)
      _ = _ := Measure.laplaceFunctional_finitePoissonLawOf _ hg
  have hsum := (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
    (fun n ↦ measurable_pi_apply n) hg hL
  change P.laplaceFunctional Measure.sum g = _ at hsum
  rw [hsum, Measure.laplaceFunctional_poissonLaw _ hg]
  congr 2
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure]
  rw [show (∑' n, (t : ℝ≥0) • ∫⁻ s, (1 - (ENNReal.expNeg (g s) : ℝ≥0∞)) ∂ρ.poissonPiece n) =
      (t : ℝ≥0∞) * ∑' n, ∫⁻ s, (1 - (ENNReal.expNeg (g s) : ℝ≥0∞)) ∂ρ.poissonPiece n from by
    simp_rw [ENNReal.smul_def, smul_eq_mul]; exact ENNReal.tsum_mul_left]
  congr 1; rw [← lintegral_sum_measure, Measure.sum_poissonPiece]

/-- `scaledPoissonLawKernel ρ` is a Markov kernel. -/
instance isMarkovKernel_scaledPoissonLawKernel (ρ : Measure ℝ≥0) [SigmaFinite ρ] :
    IsMarkovKernel (scaledPoissonLawKernel ρ) :=
  ⟨fun t ↦ by rw [scaledPoissonLawKernel_apply]; infer_instance⟩

end Papers.arxiv_2103_11407
