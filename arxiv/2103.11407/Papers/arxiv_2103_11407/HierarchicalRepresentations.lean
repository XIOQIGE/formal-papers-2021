module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.RandomMeasure.BetaProcess
public import Papers.arxiv_2103_11407.CRMLaws

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Spike-and-Slab IBP Random Measures, Measurable HIBP Kernels, and Hierarchical Laws

Spike-and-slab IBP marked Poisson random measures, multivariate Laplace determination,
Giry-measurable finite-base HIBP Markov kernels, atomic base representations, and unconditional
hierarchical CRM and HIBP laws on `Measure X`.

## Main declarations

- Marked IBP processes, Giry-measurable kernel, and multivariate determination:
  `piMarkKernel`, `markedIBPIntensity`, `ibpMeasureFromPRM`, `ibpLaw`, `ibpKernel`,
  `isMarkovKernel_ibpKernel`, `ibpKernel_apply_of_isFiniteMeasure`,
  `ibpKernel_apply_of_not_isFiniteMeasure`, `laplaceFunctional_ibpLaw`,
  `map_pi_eq_of_joint_laplaceFunctional_eq`, `measure_pi_eq_of_joint_laplaceFunctional_eq`.
- Hierarchical atomic representations, unconditional HIBP laws, and multivariate CRM:
  `crmLaw_fixedAtomMeasure_eq_fixedAtomLaw_subordinatorLaw`, `atomIBPLaw`,
  `laplace_atomIBPLaw`, `ibpLaw_fixedAtomMeasure_eq_sum_atoms`, `hibpGroupKernel`,
  `isMarkovKernel_hibpGroupKernel`, `hibpLaw`, `isProbabilityMeasure_hibpLaw`,
  `laplaceFunctional_hibpLaw`, `hibpJointLaw`, `isProbabilityMeasure_hibpJointLaw`,
  `jointSubordinatorLevyMeasure`, `lintegral_jointSubordinatorLevyMeasure`,
  `laplaceFunctional_hierarchicalCRM_unconditional`, `multivariateCRMLaw`,
  `isProbabilityMeasure_multivariateCRMLaw`, `laplaceFunctional_multivariateCRMLaw`,
  `jointSubordinatorLevyMeasure_eq_withDensity`.

## Source correspondence

Formalizes Sections 2.2 and 2.3 (``, ``, ``,
Proposition `` and Corollary) of `arXiv:2103.11407v1`
(`HIBPslabposteriorSubmit.tex`), together with the Giry-measurable finite-base HIBP kernels
(`ibpKernel`, `hibpGroupKernel`) and unconditional hierarchical laws (`hibpLaw`, `hibpJointLaw`,
`multivariateCRMLaw`).

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

/-! ### Section 2.2: Spike-and-Slab IBP Random Measures and Multivariate Determination -/

section MarkedIBP

private lemma measurable_pi_markov {ι α : Type*} {β : ι → Type*} [Fintype ι]
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)] (K : ∀ i, Kernel α (β i))
    [∀ i, IsMarkovKernel (K i)] :
    Measurable fun a : α ↦ Measure.pi fun i ↦ K i a := by
  let p (i : ι) (a : α) : ProbabilityMeasure (β i) := ⟨K i a, inferInstance⟩
  have heq : (fun a : α ↦ Measure.pi fun i ↦ K i a) =
      fun a ↦ (ProbabilityMeasure.pi fun i ↦ p i a).toMeasure := by
    funext a; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
  rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p
    fun i ↦ (K i).measurable.subtype_mk

/-- Product mark kernel sending `s : ℝ≥0` to `(G s)^{⊗ Fin M}` on `Fin M → ℝ≥0`. -/
def piMarkKernel (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    Kernel ℝ≥0 (Fin M → ℝ≥0) where
  toFun s := Measure.pi (fun _ : Fin M ↦ G s)
  measurable' := measurable_pi_markov fun _ : Fin M ↦ G

/-- Evaluation of `Papers.arxiv_2103_11407.piMarkKernel`. -/
@[simp, grind =] theorem piMarkKernel_apply (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (s : ℝ≥0) : piMarkKernel G M s = Measure.pi (fun _ : Fin M ↦ G s) := (rfl)

/-- `piMarkKernel G M` is a Markov kernel. -/
instance isMarkovKernel_piMarkKernel (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    IsMarkovKernel (piMarkKernel G M) := ⟨fun s ↦ by rw [piMarkKernel_apply]; infer_instance⟩

variable {X : Type*} [MeasurableSpace X]

/-- Marked Poisson intensity measure on `(X × ℝ≥0) × (Fin M → ℝ≥0)` with base measure `B`,
Lévy measure `ν`, and `M`-customer i.i.d. mark kernel `G`. -/
def markedIBPIntensity (B : Measure X) (ν : Measure ℝ≥0)
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    Measure ((X × ℝ≥0) × (Fin M → ℝ≥0)) :=
  (B.prod ν) ⊗ₘ ((piMarkKernel G M).comap Prod.snd measurable_snd)

/-- Defining equation for `Papers.arxiv_2103_11407.markedIBPIntensity`. -/
theorem markedIBPIntensity_def (B : Measure X) (ν : Measure ℝ≥0)
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    markedIBPIntensity B ν G M =
      (B.prod ν) ⊗ₘ ((piMarkKernel G M).comap Prod.snd measurable_snd) := (rfl)

/-- Every `markedIBPIntensity B ν G M` is `σ`-finite. -/
instance sigmaFinite_markedIBPIntensity (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    SigmaFinite (markedIBPIntensity B ν G M) :=
  sigmaFinite_compProd_of_isMarkovKernel (B.prod ν)
    ((piMarkKernel G M).comap Prod.snd measurable_snd)

/-- Extracts the `M`-tuple of customer measures `Z^{(i)} = ∑_k A_k^{(i)} δ_{ω_k}` from a
marked point measure `N` on `(X × ℝ≥0) × (Fin M → ℝ≥0)`. -/
def ibpMeasureFromPRM {M : ℕ} (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) (i : Fin M) :
    Measure X :=
  (N.withDensity fun p ↦ (p.2 i : ℝ≥0∞)).map (Prod.fst ∘ Prod.fst)

/-- Defining equation for `Papers.arxiv_2103_11407.ibpMeasureFromPRM`. -/
theorem ibpMeasureFromPRM_def {M : ℕ} (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) (i : Fin M) :
    ibpMeasureFromPRM N i =
      (N.withDensity fun p ↦ (p.2 i : ℝ≥0∞)).map (Prod.fst ∘ Prod.fst) := (rfl)

/-- Lebesgue integration against `ibpMeasureFromPRM N i`. -/
theorem lintegral_ibpMeasureFromPRM {M : ℕ} (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) (i : Fin M)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂ibpMeasureFromPRM N i = ∫⁻ p, (p.2 i : ℝ≥0∞) * g p.1.1 ∂N := by
  have hm : Measurable (fun p : (X × ℝ≥0) × (Fin M → ℝ≥0) ↦ (p.2 i : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp measurable_snd)
  rw [ibpMeasureFromPRM_def, lintegral_map hg (measurable_fst.comp measurable_fst)]
  exact lintegral_withDensity_eq_lintegral_mul N hm (hg.comp (measurable_fst.comp measurable_fst))

/-- `ibpMeasureFromPRM` is Giry-measurable as a map into `Fin M → Measure X`. -/
@[fun_prop] theorem measurable_ibpMeasureFromPRM {M : ℕ} :
    Measurable (ibpMeasureFromPRM (X := X) (M := M)) :=
  measurable_pi_iff.mpr fun i ↦
    (Measure.measurable_map (Prod.fst ∘ Prod.fst) (measurable_fst.comp measurable_fst)).comp
      (Measure.measurable_withDensity_const
        (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp measurable_snd)))

/-- Joint law on `Fin M → Measure X` of `M` spike-and-slab IBP random measures with base `B`,
Lévy measure `ν`, and mark kernel `G`. -/
def ibpLaw (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) : Measure (Fin M → Measure X) :=
  (markedIBPIntensity B ν G M).poissonLaw.map ibpMeasureFromPRM

/-- Defining equation for `Papers.arxiv_2103_11407.ibpLaw`. -/
theorem ibpLaw_def (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    ibpLaw B ν G M = (markedIBPIntensity B ν G M).poissonLaw.map ibpMeasureFromPRM := (rfl)

/-- Every `ibpLaw B ν G M` is a probability measure on `Fin M → Measure X`. -/
instance isProbabilityMeasure_ibpLaw (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    IsProbabilityMeasure (ibpLaw B ν G M) :=
  (Measure.isProbabilityMeasure_map_iff measurable_ibpMeasureFromPRM.aemeasurable).mpr
    inferInstance

private def toFiniteBase (B : Measure X) : FiniteMeasure X :=
  @dite _ (IsFiniteMeasure B) (Classical.propDecidable _) (fun hB ↦ ⟨B, hB⟩) (fun _ ↦ 0)

private lemma toFiniteBase_of_isFiniteMeasure (B : Measure X) [hB : IsFiniteMeasure B] :
    (toFiniteBase B : Measure X) = B := by
  simp only [toFiniteBase, hB, ↓reduceDIte, FiniteMeasure.toMeasure_mk]

private lemma toFiniteBase_of_not_isFiniteMeasure {B : Measure X} (hB : ¬ IsFiniteMeasure B) :
    (toFiniteBase B : Measure X) = 0 := by
  simp only [toFiniteBase, hB, ↓reduceDIte, FiniteMeasure.toMeasure_zero]

private lemma measurable_toFiniteBase : Measurable (toFiniteBase (X := X)) := by
  classical
  have hcoe : (fun B : Measure X ↦ (toFiniteBase B).val) =
      fun B ↦ if IsFiniteMeasure B then B else 0 := by
    funext B; by_cases hB : IsFiniteMeasure B <;> simp [toFiniteBase, hB]
  exact (hcoe ▸ Measurable.ite FiniteMeasure.measurableSet_isFiniteMeasure
    measurable_id measurable_const).subtype_mk

/-- Canonical Giry-measurable finite-base IBP Markov kernel `B ↦ ibpLaw B ν G M` on finite
base measures `B` (defaulting to `ibpLaw 0 ν G M` outside finite measures). Splitting `ν` into
finite pieces `ν.poissonPiece n` makes `((toFiniteBase B : Measure X).prod (ν.poissonPiece n)) ⊗ₘ κ`
a measurable family of finite intensity measures so `Measure.finitePoissonLawOf` applies without
choosing `spanningSets` in `B`. -/
def ibpKernel (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) : Kernel (Measure X) (Fin M → Measure X) where
  toFun B :=
    let κ : Kernel (X × ℝ≥0) (Fin M → ℝ≥0) := (piMarkKernel G M).comap Prod.snd measurable_snd
    (Measure.infinitePi fun n : ℕ ↦
        (((toFiniteBase B : Measure X).prod (ν.poissonPiece n)) ⊗ₘ κ).finitePoissonLawOf).map
      fun N : ℕ → Measure ((X × ℝ≥0) × (Fin M → ℝ≥0)) ↦ ibpMeasureFromPRM (Measure.sum N)
  measurable' := by
    let piece (n : ℕ) : FiniteMeasure ℝ≥0 := ⟨ν.poissonPiece n, inferInstance⟩
    let κ : Kernel (X × ℝ≥0) (Fin M → ℝ≥0) := (piMarkKernel G M).comap Prod.snd measurable_snd
    let baseInt (n : ℕ) (B : Measure X) : Measure (X × ℝ≥0) :=
      (toFiniteBase B : Measure X).prod (ν.poissonPiece n)
    have hbaseInt (n : ℕ) : Measurable (baseInt n) :=
      FiniteMeasure.measurable_fun_prod.comp
        (measurable_toFiniteBase.prodMk (measurable_const (a := piece n)))
    have hpieceInt (n : ℕ) : Measurable fun B : Measure X ↦ baseInt n B ⊗ₘ κ := by
      refine Measure.measurable_measure.mpr fun s hs ↦ ?_
      have hval (B : Measure X) :
          (baseInt n B ⊗ₘ κ) s = ∫⁻ q, κ q (Prod.mk q ⁻¹' s) ∂baseInt n B := by
        let _ : IsFiniteMeasure (toFiniteBase B : Measure X) := (toFiniteBase B).prop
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
    exact (Measure.measurable_map _ (measurable_ibpMeasureFromPRM.comp Measure.measurable_sum)).comp
      hpi

private lemma ibpKernel_eq_ibpLaw_of_finite (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) (B : Measure X) [IsFiniteMeasure B] :
    (Measure.infinitePi fun n : ℕ ↦
        ((B.prod (ν.poissonPiece n)) ⊗ₘ
          ((piMarkKernel G M).comap Prod.snd measurable_snd)).finitePoissonLawOf).map
      (fun N : ℕ → Measure ((X × ℝ≥0) × (Fin M → ℝ≥0)) ↦ ibpMeasureFromPRM (Measure.sum N)) =
      ibpLaw B ν G M := by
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
  rw [ibpLaw_def, ← hsum_eq, Measure.map_map measurable_ibpMeasureFromPRM Measure.measurable_sum]
  rfl

/-- On every finite base measure `B`, `ibpKernel ν G M B` agrees with `ibpLaw B ν G M`. -/
theorem ibpKernel_apply_of_isFiniteMeasure (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) (B : Measure X) [IsFiniteMeasure B] :
    ibpKernel ν G M B = ibpLaw B ν G M := by
  dsimp [ibpKernel]; rw [toFiniteBase_of_isFiniteMeasure]
  exact ibpKernel_eq_ibpLaw_of_finite ν G M B

/-- On every non-finite base measure `B`, `ibpKernel ν G M B` defaults to `ibpLaw 0 ν G M`. -/
theorem ibpKernel_apply_of_not_isFiniteMeasure (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) {B : Measure X} (hB : ¬ IsFiniteMeasure B) :
    ibpKernel ν G M B = ibpLaw (0 : Measure X) ν G M := by
  dsimp [ibpKernel]; rw [toFiniteBase_of_not_isFiniteMeasure hB]
  exact ibpKernel_eq_ibpLaw_of_finite ν G M 0

/-- `ibpKernel ν G M` is a Markov kernel from `Measure X` to `Fin M → Measure X`. -/
instance isMarkovKernel_ibpKernel (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    IsMarkovKernel (ibpKernel (X := X) ν G M) :=
  ⟨fun B ↦ by
    classical
    by_cases hB : IsFiniteMeasure B
    · rw [ibpKernel_apply_of_isFiniteMeasure ν G M B]; infer_instance
    · rw [ibpKernel_apply_of_not_isFiniteMeasure ν G M hB]; infer_instance⟩

private lemma lintegral_piMarkKernel_one_sub_expNeg {M : ℕ}
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (s : ℝ≥0) (u : Fin M → ℝ≥0∞) :
    ∫⁻ a, (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)) ∂piMarkKernel G M s =
      1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s := by
  rw [piMarkKernel_apply]
  have hm : Measurable fun a : Fin M → ℝ≥0 ↦
      (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i)).mul_const (u i)))
  have hle (a : Fin M → ℝ≥0) : (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  rw [lintegral_sub hm (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle), lintegral_const, measure_univ,
    mul_one]
  congr 1; simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  exact lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ G s)
    fun i ↦ measurable_expNeg_mul_nnreal (u i)

private lemma measurable_one_sub_prod_lintegral_mark {M : ℕ}
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {f : Fin M → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    Measurable fun q : X × ℝ≥0 ↦
      1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f i q.1) : ℝ≥0∞) ∂G q.2 := by
  refine measurable_const.sub (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
  have hm2 : Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
      (ENNReal.expNeg ((r.2 : ℝ≥0∞) * f i r.1.1) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
        ((hf i).comp (measurable_fst.comp measurable_fst))))
  exact hm2.lintegral_kernel_prod_right' (κ := G.comap Prod.snd measurable_snd)

/-- **Joint Laplace functional** of `ibpLaw B ν G M` for measurable `f : Fin M → X → ℝ≥0∞`. -/
theorem laplaceFunctional_ibpLaw (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    {f : Fin M → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ Z, (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞) ∂ibpLaw B ν G M =
      (ENNReal.expNeg (∫⁻ x, ∫⁻ s,
        (1 - ∏ i, ∫⁻ a, (ENNReal.expNeg ((a : ℝ≥0∞) * f i x) : ℝ≥0∞) ∂G s) ∂ν ∂B) : ℝ≥0∞) := by
  have hmZ : Measurable fun Z : Fin M → Measure X ↦
      (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (Measure.measurable_lintegral (hf i)).comp (measurable_pi_apply i)))
  rw [ibpLaw_def, lintegral_map hmZ measurable_ibpMeasureFromPRM]
  let F : (X × ℝ≥0) × (Fin M → ℝ≥0) → ℝ≥0∞ := fun p ↦ ∑ i, (p.2 i : ℝ≥0∞) * f i p.1.1
  have hF : Measurable F := Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      ((hf i).comp (measurable_fst.comp measurable_fst))
  have hlin (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) :
      ∑ i, ∫⁻ x, f i x ∂ibpMeasureFromPRM N i = ∫⁻ p, F p ∂N := by
    simp_rw [lintegral_ibpMeasureFromPRM N _ (hf _)]
    exact (lintegral_finsetSum Finset.univ fun i _ ↦
      (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp measurable_snd)).mul
        ((hf i).comp (measurable_fst.comp measurable_fst))).symm
  simp_rw [hlin]
  have hPL := Measure.laplaceFunctional_poissonLaw (markedIBPIntensity B ν G M) hF
  rw [Measure.laplaceFunctional_def] at hPL; simp only [id_eq] at hPL
  have hm1 : Measurable fun p : (X × ℝ≥0) × (Fin M → ℝ≥0) ↦
      1 - (ENNReal.expNeg (F p) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hF))
  rw [hPL, markedIBPIntensity_def, Measure.lintegral_compProd hm1]
  rw [← lintegral_prod _ (measurable_one_sub_prod_lintegral_mark G hf).aemeasurable]
  congr 2
  refine lintegral_congr fun q ↦ ?_
  rw [Kernel.comap_apply]
  exact lintegral_piMarkKernel_one_sub_expNeg G q.2 (fun i ↦ f i q.1)

/-- **Multivariate random-measure Laplace determination**: equal joint Laplace functionals on
measurable `f : Fin M → X → ℝ≥0∞` (with `P` finite) force equal laws on `Fin M → Measure X`. -/
theorem map_pi_eq_of_joint_laplaceFunctional_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {M : ℕ} {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P]
    {Z : Ω → Fin M → Measure X} {W : Ω' → Fin M → Measure X}
    (hZ : AEMeasurable Z P) (hW : AEMeasurable W Q)
    (h : ∀ f : Fin M → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
      ∫⁻ ω, (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z ω i) : ℝ≥0∞) ∂P =
        ∫⁻ ω, (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂W ω i) : ℝ≥0∞) ∂Q) :
    P.map Z = Q.map W := by
  let pack : (Fin M → Measure X) → Measure (Fin M × X) :=
    fun μ ↦ Measure.sum fun i ↦ (μ i).map (Prod.mk i)
  let unpack : Measure (Fin M × X) → Fin M → Measure X :=
    fun ν i ↦ (ν.restrict (({i} : Set (Fin M)) ×ˢ Set.univ)).map Prod.snd
  have hmk (i : Fin M) : Measurable (Prod.mk i : X → Fin M × X) :=
    measurable_const.prodMk measurable_id
  have hpack_m : Measurable pack :=
    Measure.measurable_sum.comp (measurable_pi_iff.mpr fun i ↦
      (Measure.measurable_map (Prod.mk i) (hmk i)).comp (measurable_pi_apply i))
  have hunpack_m : Measurable unpack :=
    measurable_pi_iff.mpr fun i ↦
      (Measure.measurable_map Prod.snd measurable_snd).comp
        (Measure.measurable_restrict_const (MeasurableSet.of_discrete.prod MeasurableSet.univ))
  have hleft_inv (μ : Fin M → Measure X) : unpack (pack μ) = μ := by
    funext i; ext A hA
    have hS : MeasurableSet (Prod.snd ⁻¹' A ∩ ({i} : Set (Fin M)) ×ˢ Set.univ) :=
      (measurable_snd hA).inter (MeasurableSet.of_discrete.prod MeasurableSet.univ)
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA),
      Measure.sum_apply _ hS, tsum_eq_single i]
    · rw [Measure.map_apply (hmk i) hS]; congr 1; ext x; simp
    · intro j hj; rw [Measure.map_apply (hmk j) hS]
      have hempty : Prod.mk j ⁻¹' (Prod.snd ⁻¹' A ∩ ({i} : Set (Fin M)) ×ˢ Set.univ) = ∅ := by
        ext x; simp [hj]
      rw [hempty, measure_empty]
  have hpack_eq : P.map (pack ∘ Z) = Q.map (pack ∘ W) := by
    refine Measure.map_eq_of_laplaceFunctional_eq (hpack_m.comp_aemeasurable hZ)
      (hpack_m.comp_aemeasurable hW) fun F hF ↦ ?_
    have hlin (μ : Fin M → Measure X) :
        ∫⁻ p, F p ∂pack μ = ∑ i, ∫⁻ x, F (i, x) ∂μ i := by
      simp only [pack, lintegral_sum_measure, tsum_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ lintegral_map hF (hmk i)
    simpa only [Measure.laplaceFunctional_def, Function.comp_apply, hlin] using
      h (fun i x ↦ F (i, x)) fun i ↦ hF.comp (hmk i)
  calc P.map Z
      = P.map (unpack ∘ (pack ∘ Z)) := by congr 1; funext ω; exact (hleft_inv (Z ω)).symm
    _ = (P.map (pack ∘ Z)).map unpack :=
          (AEMeasurable.map_map_of_aemeasurable hunpack_m.aemeasurable
            (hpack_m.comp_aemeasurable hZ)).symm
    _ = (Q.map (pack ∘ W)).map unpack := by rw [hpack_eq]
    _ = Q.map (unpack ∘ (pack ∘ W)) :=
          AEMeasurable.map_map_of_aemeasurable hunpack_m.aemeasurable
            (hpack_m.comp_aemeasurable hW)
    _ = Q.map W := by congr 1; funext ω; exact hleft_inv (W ω)

/-- Two laws on `Fin M → Measure X` (with the first finite) coincide if their joint Laplace
functionals agree on all measurable `f : Fin M → X → ℝ≥0∞`. -/
theorem measure_pi_eq_of_joint_laplaceFunctional_eq
    {M : ℕ} {P Q : Measure (Fin M → Measure X)} [IsFiniteMeasure P]
    (h : ∀ f : Fin M → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
      ∫⁻ Z, (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞) ∂P =
        ∫⁻ Z, (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞) ∂Q) : P = Q := by
  simpa only [Measure.map_id] using
    map_pi_eq_of_joint_laplaceFunctional_eq (P := P) (Q := Q) (Z := id) (W := id)
      aemeasurable_id aemeasurable_id h

end MarkedIBP

/-! ### Section 2.3: Hierarchical Atomic Representations, HIBP Laws, and Multivariate CRM -/

section HierarchicalRepresentations
variable {X : Type*} [MeasurableSpace X]

/-- **Atomic base representation of a CRM**: for a purely atomic `σ`-finite base measure
`B₀ = ∑' k, τ_k δ_{Y_k}`, `crmLaw ν B₀` equals `fixedAtomLawENNReal Y (subordinatorLaw ν ∘ τ)`. -/
theorem crmLaw_fixedAtomMeasure_eq_fixedAtomLaw_subordinatorLaw
    {ι : Type*} [Countable ι] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)] :
    crmLaw ν (fixedAtomMeasure Y τ) =
      fixedAtomLawENNReal Y (fun k ↦ subordinatorLaw ν (τ k)) := by
  have h := Measure.map_eq_of_laplaceFunctional_eq (P := crmLaw ν (fixedAtomMeasure Y τ))
    (Q := fixedAtomLawENNReal Y (fun k ↦ subordinatorLaw ν (τ k))) (N := id) (M := id)
    aemeasurable_id aemeasurable_id fun f hf ↦ ?_
  · simpa only [Measure.map_id] using h
  · rw [laplaceFunctional_crmLaw ν (fixedAtomMeasure Y τ) hf,
      laplaceFunctional_fixedAtomLawENNReal Y (fun k ↦ subordinatorLaw ν (τ k)) hf,
      lintegral_fixedAtomMeasure Y τ (measurable_one_sub_expNeg_mul hf).lintegral_prod_right',
      ENNReal.coe_expNeg_tsum]
    exact tprod_congr fun k ↦ by
      simpa only [mul_comm _ (f (Y k))] using (laplace_subordinatorLaw ν (τ k) (f (Y k))).symm

/-- Law on `Fin M → ℝ≥0∞` of the per-atom mark sum vector `i ↦ ∑_l A_l^{(i)}` generated from a
marked Poisson random measure with intensity `(t • ν) ⊗ₘ piMarkKernel G M`. -/
def atomIBPLaw (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) (t : ℝ≥0) : Measure (Fin M → ℝ≥0∞) :=
  let _ : SigmaFinite ((t • ν) ⊗ₘ piMarkKernel G M) :=
    sigmaFinite_compProd_of_isMarkovKernel (t • ν) (piMarkKernel G M)
  ((t • ν) ⊗ₘ piMarkKernel G M).poissonLaw.map (fun N i ↦ ∫⁻ p, (p.2 i : ℝ≥0∞) ∂N)

/-- Defining equation for `Papers.arxiv_2103_11407.atomIBPLaw`. -/
theorem atomIBPLaw_def (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) (t : ℝ≥0) :
    atomIBPLaw ν G M t =
      let _ : SigmaFinite ((t • ν) ⊗ₘ piMarkKernel G M) :=
        sigmaFinite_compProd_of_isMarkovKernel (t • ν) (piMarkKernel G M)
      ((t • ν) ⊗ₘ piMarkKernel G M).poissonLaw.map (fun N i ↦ ∫⁻ p, (p.2 i : ℝ≥0∞) ∂N) := (rfl)

/-- Every `atomIBPLaw ν G M t` is a probability measure on `Fin M → ℝ≥0∞`. -/
instance isProbabilityMeasure_atomIBPLaw (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) (t : ℝ≥0) :
    IsProbabilityMeasure (atomIBPLaw ν G M t) := by
  let _ : SigmaFinite ((t • ν) ⊗ₘ piMarkKernel G M) :=
    sigmaFinite_compProd_of_isMarkovKernel (t • ν) (piMarkKernel G M)
  have hm : Measurable fun (N : Measure (ℝ≥0 × (Fin M → ℝ≥0))) (i : Fin M) ↦
      ∫⁻ p, (p.2 i : ℝ≥0∞) ∂N :=
    measurable_pi_iff.mpr fun i ↦ Measure.measurable_lintegral
      (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp measurable_snd))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Joint Laplace transform of `atomIBPLaw ν G M t` at any vector `u : Fin M → ℝ≥0∞`. -/
theorem laplace_atomIBPLaw (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) (t : ℝ≥0) (u : Fin M → ℝ≥0∞) :
    ∫⁻ a, (ENNReal.expNeg (∑ i, a i * u i) : ℝ≥0∞) ∂atomIBPLaw ν G M t =
      (ENNReal.expNeg ((t : ℝ≥0∞) * ∫⁻ s,
        (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s) ∂ν) : ℝ≥0∞) := by
  let _ : SigmaFinite ((t • ν) ⊗ₘ piMarkKernel G M) :=
    sigmaFinite_compProd_of_isMarkovKernel (t • ν) (piMarkKernel G M)
  have hmMap : Measurable fun (N : Measure (ℝ≥0 × (Fin M → ℝ≥0))) (i : Fin M) ↦
      ∫⁻ p, (p.2 i : ℝ≥0∞) ∂N :=
    measurable_pi_iff.mpr fun i ↦ Measure.measurable_lintegral
      (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp measurable_snd))
  have hmA : Measurable fun a : Fin M → ℝ≥0∞ ↦ (ENNReal.expNeg (∑ i, a i * u i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).mul measurable_const))
  rw [atomIBPLaw_def, lintegral_map hmA hmMap]
  let F : ℝ≥0 × (Fin M → ℝ≥0) → ℝ≥0∞ := fun p ↦ ∑ i, (p.2 i : ℝ≥0∞) * u i
  have hF : Measurable F := Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp measurable_snd)).mul_const _
  have hlin (N : Measure (ℝ≥0 × (Fin M → ℝ≥0))) :
      ∑ i, (∫⁻ p, (p.2 i : ℝ≥0∞) ∂N) * u i = ∫⁻ p, F p ∂N := by
    have hterm (i : Fin M) : (∫⁻ p, (p.2 i : ℝ≥0∞) ∂N) * u i =
        ∫⁻ p, (p.2 i : ℝ≥0∞) * u i ∂N :=
      (lintegral_mul_const (u i) (measurable_coe_nnreal_ennreal.comp
        ((measurable_pi_apply i).comp measurable_snd))).symm
    simp_rw [hterm]
    exact (lintegral_finsetSum Finset.univ fun i _ ↦
      (measurable_coe_nnreal_ennreal.comp
        ((measurable_pi_apply i).comp measurable_snd)).mul_const (u i)).symm
  simp_rw [hlin]
  have hPL := Measure.laplaceFunctional_poissonLaw ((t • ν) ⊗ₘ piMarkKernel G M) hF
  rw [Measure.laplaceFunctional_def] at hPL; simp only [id_eq] at hPL
  have hm1 : Measurable fun p : ℝ≥0 × (Fin M → ℝ≥0) ↦ 1 - (ENNReal.expNeg (F p) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hF))
  rw [hPL, Measure.lintegral_compProd hm1, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 3; exact lintegral_congr fun s ↦ lintegral_piMarkKernel_one_sub_expNeg G s u

/-- **Atomic base representation of a spike-and-slab IBP** (Proposition 2.1): for purely atomic
`σ`-finite `B₀ = ∑' k, τ_k δ_{Y_k}`, `ibpLaw B₀ ν G M` equals the law of
`i ↦ ∑' k, A_k^{(i)} δ_{Y_k}` with independent `A_k ~ atomIBPLaw ν G M (τ k)`. -/
theorem ibpLaw_fixedAtomMeasure_eq_sum_atoms
    {ι : Type*} [Countable ι] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)] :
    ibpLaw (fixedAtomMeasure Y τ) ν G M =
      (Measure.infinitePi fun k ↦ atomIBPLaw ν G M (τ k)).map
        (fun A i ↦ fixedAtomMeasureENNReal Y (fun k ↦ A k i)) := by
  have hmPhi : Measurable fun (A : ι → Fin M → ℝ≥0∞) (i : Fin M) ↦
      fixedAtomMeasureENNReal Y (fun k ↦ A k i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_fixedAtomMeasureENNReal Y).comp
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply i).comp (measurable_pi_apply k))
  have h := map_pi_eq_of_joint_laplaceFunctional_eq (P := ibpLaw (fixedAtomMeasure Y τ) ν G M)
    (Q := Measure.infinitePi fun k ↦ atomIBPLaw ν G M (τ k))
    (Z := id) (W := fun A i ↦ fixedAtomMeasureENNReal Y (fun k ↦ A k i))
    aemeasurable_id hmPhi.aemeasurable fun f hf ↦ ?_
  · simpa only [Measure.map_id] using h
  · simp only [id_eq]
    rw [laplaceFunctional_ibpLaw (fixedAtomMeasure Y τ) ν G M hf,
      lintegral_fixedAtomMeasure Y τ
        (measurable_one_sub_prod_lintegral_mark G hf).lintegral_prod_right',
      ENNReal.coe_expNeg_tsum]
    have hsum_swap (A : ι → Fin M → ℝ≥0∞) :
        ∑ i, ∫⁻ x, f i x ∂fixedAtomMeasureENNReal Y (fun k ↦ A k i) =
          ∑' k, ∑ i, A k i * f i (Y k) := by
      simp_rw [lintegral_fixedAtomMeasureENNReal Y _ (hf _)]
      exact (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    simp_rw [hsum_swap]
    rw [lintegral_expNeg_tsum_infinitePi (fun k ↦ atomIBPLaw ν G M (τ k))
      (g := fun k (a : Fin M → ℝ≥0∞) ↦ ∑ i, a i * f i (Y k))
      (fun k ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).mul measurable_const)]
    exact tprod_congr fun k ↦ (laplace_atomIBPLaw ν G M (τ k) (fun i ↦ f i (Y k))).symm

/-- Conditional HIBP Markov kernel across `J` independent groups given shared base `B₀`,
sending `B₀` to `⨂ j : Fin J, ibpKernel (ν j) (G j) (M j) B₀`. -/
def hibpGroupKernel {J : ℕ} (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    Kernel (Measure X) (∀ j : Fin J, Fin (M j) → Measure X) where
  toFun B₀ := Measure.pi fun j : Fin J ↦ ibpKernel (ν j) (G j) (M j) B₀
  measurable' := by
    let p (j : Fin J) (B₀ : Measure X) : ProbabilityMeasure (Fin (M j) → Measure X) :=
      ⟨ibpKernel (ν j) (G j) (M j) B₀, inferInstance⟩
    have hp (j : Fin J) : Measurable (p j) :=
      (ibpKernel (X := X) (ν j) (G j) (M j)).measurable.subtype_mk
    have heq : (fun B₀ : Measure X ↦
          Measure.pi fun j : Fin J ↦ ibpKernel (ν j) (G j) (M j) B₀) =
        fun B₀ ↦ (ProbabilityMeasure.pi fun j ↦ p j B₀).toMeasure := by
      funext B₀; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
    rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p hp

/-- Evaluation of `Papers.arxiv_2103_11407.hibpGroupKernel`. -/
@[simp, grind =] theorem hibpGroupKernel_apply {J : ℕ} (ν : Fin J → Measure ℝ≥0)
    [∀ j, SigmaFinite (ν j)] (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (B₀ : Measure X) :
    hibpGroupKernel ν G M B₀ = Measure.pi fun j : Fin J ↦ ibpKernel (ν j) (G j) (M j) B₀ :=
  (rfl)

/-- `hibpGroupKernel ν G M` is a Markov kernel. -/
instance isMarkovKernel_hibpGroupKernel {J : ℕ} (ν : Fin J → Measure ℝ≥0)
    [∀ j, SigmaFinite (ν j)] (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) : IsMarkovKernel (hibpGroupKernel (X := X) ν G M) :=
  ⟨fun B₀ ↦ by rw [hibpGroupKernel_apply]; infer_instance⟩

/-- On every finite base measure `B₀`, `hibpGroupKernel ν G M B₀` agrees with the product
of `ibpLaw B₀ (ν j) (G j) (M j)`. -/
theorem hibpGroupKernel_apply_of_isFiniteMeasure {J : ℕ} (ν : Fin J → Measure ℝ≥0)
    [∀ j, SigmaFinite (ν j)] (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (B₀ : Measure X) [IsFiniteMeasure B₀] :
    hibpGroupKernel ν G M B₀ = Measure.pi fun j : Fin J ↦ ibpLaw B₀ (ν j) (G j) (M j) := by
  rw [hibpGroupKernel_apply]; simp_rw [ibpKernel_apply_of_isFiniteMeasure]

/-- On every non-finite base measure `B₀`, `hibpGroupKernel ν G M B₀` defaults to the
product of `ibpLaw 0 (ν j) (G j) (M j)`. -/
theorem hibpGroupKernel_apply_of_not_isFiniteMeasure {J : ℕ} (ν : Fin J → Measure ℝ≥0)
    [∀ j, SigmaFinite (ν j)] (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) {B₀ : Measure X} (hB₀ : ¬ IsFiniteMeasure B₀) :
    hibpGroupKernel ν G M B₀ =
      Measure.pi fun j : Fin J ↦ ibpLaw (0 : Measure X) (ν j) (G j) (M j) := by
  rw [hibpGroupKernel_apply]
  exact congrArg Measure.pi (funext fun j ↦ ibpKernel_apply_of_not_isFiniteMeasure _ _ _ hB₀)

/-- Unconditional marginal HIBP law on `∀ j : Fin J, Fin (M j) → Measure X` obtained by
mixing `hibpGroupKernel ν G M` over `B₀ ~ crmLaw τ₀ G₀`. -/
def hibpLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    Measure (∀ j : Fin J, Fin (M j) → Measure X) :=
  (crmLaw τ₀ G₀).bind (hibpGroupKernel ν G M)

/-- Defining equation for `Papers.arxiv_2103_11407.hibpLaw`. -/
theorem hibpLaw_def {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    hibpLaw G₀ τ₀ ν G M = (crmLaw τ₀ G₀).bind (hibpGroupKernel ν G M) := (rfl)

/-- Every `hibpLaw G₀ τ₀ ν G M` is a probability measure. -/
instance isProbabilityMeasure_hibpLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    IsProbabilityMeasure (hibpLaw G₀ τ₀ ν G M) :=
  isProbabilityMeasure_bind (hibpGroupKernel (X := X) ν G M).measurable.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- Lebesgue integration against `hibpLaw G₀ τ₀ ν G M`. -/
theorem lintegral_hibpLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    {g : (∀ j : Fin J, Fin (M j) → Measure X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Z, g Z ∂hibpLaw G₀ τ₀ ν G M =
      ∫⁻ B₀, ∫⁻ Z, g Z ∂hibpGroupKernel ν G M B₀ ∂crmLaw τ₀ G₀ :=
  Measure.lintegral_bind (hibpGroupKernel (X := X) ν G M).measurable.aemeasurable hg.aemeasurable

/-- Unconditional joint Laplace functional of `hibpLaw G₀ τ₀ ν G M` for a finite base measure `G₀`
and Lévy-integrable `τ₀`. -/
theorem laplaceFunctional_hibpLaw {J : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    {f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞} (hf : ∀ j i, Measurable (f j i)) :
    ∫⁻ Z, (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞)
        ∂hibpLaw G₀ τ₀ ν G M =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ s₀,
        (1 - (ENNReal.expNeg ((s₀ : ℝ≥0∞) * ∑ j, ∫⁻ s,
          (1 - ∏ i, ∫⁻ a, (ENNReal.expNeg ((a : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s)
          ∂ν j) : ℝ≥0∞))
        ∂τ₀ ∂G₀) : ℝ≥0∞) := by
  let ψ : Fin J → X → ℝ≥0∞ := fun j y ↦ ∫⁻ s,
    (1 - ∏ i, ∫⁻ a, (ENNReal.expNeg ((a : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s) ∂ν j
  have hψ_m (j : Fin J) : Measurable (ψ j) :=
    (measurable_one_sub_prod_lintegral_mark (G j) (hf j)).lintegral_prod_right'
  have hmZ : Measurable fun Z : ∀ j : Fin J, Fin (M j) → Measure X ↦
      (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf j i)).comp
            ((measurable_pi_apply i).comp (measurable_pi_apply j))))
  rw [lintegral_hibpLaw G₀ τ₀ ν G M hmZ]
  have hae : (fun B₀ ↦ ∫⁻ Z, (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞)
        ∂hibpGroupKernel ν G M B₀) =ᵐ[crmLaw τ₀ G₀]
      fun B₀ ↦ (ENNReal.expNeg (∫⁻ y, ∑ j, ψ j y ∂B₀) : ℝ≥0∞) := by
    filter_upwards [ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀] with B₀ hB₀
    let _ : IsFiniteMeasure B₀ := hB₀
    rw [hibpGroupKernel_apply_of_isFiniteMeasure]
    have hpt (Z : ∀ j : Fin J, Fin (M j) → Measure X) :
        (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) =
          ∏ j, (ENNReal.expNeg (∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) := by
      rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    simp_rw [hpt]
    rw [lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ ibpLaw B₀ (ν j) (G j) (M j))
      (g := fun j Zj ↦ (ENNReal.expNeg (∑ i, ∫⁻ x, f j i x ∂Zj i) : ℝ≥0∞))
      fun j ↦ measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf j i)).comp (measurable_pi_apply i)))]
    simp_rw [laplaceFunctional_ibpLaw B₀ _ _ _ (hf _), ← ENNReal.ofNNReal_finsetProd,
      ← ENNReal.expNeg_sum, lintegral_finsetSum Finset.univ fun j _ ↦ hψ_m j]
    rfl
  rw [lintegral_congr_ae hae]
  have hL := laplaceFunctional_crmLaw τ₀ G₀ (Finset.measurable_sum Finset.univ fun j _ ↦ hψ_m j)
  rw [Measure.laplaceFunctional_def] at hL; simp only [id_eq] at hL; rw [hL]

/-- Joint law of the shared CRM base `B₀ ~ crmLaw τ₀ G₀` and the `J`-group HIBP array
`(Z_j)_{j : Fin J} ~ hibpGroupKernel ν G M B₀`. -/
def hibpJointLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    Measure (Measure X × (∀ j : Fin J, Fin (M j) → Measure X)) :=
  (crmLaw τ₀ G₀) ⊗ₘ hibpGroupKernel ν G M

/-- Defining equation for `Papers.arxiv_2103_11407.hibpJointLaw`. -/
theorem hibpJointLaw_def {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    hibpJointLaw G₀ τ₀ ν G M = (crmLaw τ₀ G₀) ⊗ₘ hibpGroupKernel ν G M := (rfl)

/-- Every `hibpJointLaw G₀ τ₀ ν G M` is a probability measure. -/
instance isProbabilityMeasure_hibpJointLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    IsProbabilityMeasure (hibpJointLaw G₀ τ₀ ν G M) := by
  rw [hibpJointLaw_def]; infer_instance

/-- First marginal of `hibpJointLaw G₀ τ₀ ν G M` is `crmLaw τ₀ G₀`. -/
theorem fst_hibpJointLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    (hibpJointLaw G₀ τ₀ ν G M).fst = crmLaw τ₀ G₀ :=
  Measure.fst_compProd (crmLaw τ₀ G₀) (hibpGroupKernel ν G M)

/-- Second marginal of `hibpJointLaw G₀ τ₀ ν G M` is `hibpLaw G₀ τ₀ ν G M`. -/
theorem snd_hibpJointLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    (hibpJointLaw G₀ τ₀ ν G M).snd = hibpLaw G₀ τ₀ ν G M :=
  Measure.snd_compProd (crmLaw τ₀ G₀) (hibpGroupKernel ν G M)

/-- Lebesgue integration against `hibpJointLaw G₀ τ₀ ν G M`. -/
theorem lintegral_hibpJointLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    {g : Measure X × (∀ j : Fin J, Fin (M j) → Measure X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂hibpJointLaw G₀ τ₀ ν G M =
      ∫⁻ B₀, ∫⁻ Z, g (B₀, Z) ∂hibpGroupKernel ν G M B₀ ∂crmLaw τ₀ G₀ :=
  Measure.lintegral_compProd hg

/-- Under `IsFiniteMeasure G₀` and Lévy integrability of `τ₀`, the first coordinate `p.1` of
`hibpJointLaw G₀ τ₀ ν G M` is almost surely a finite measure. -/
theorem ae_isFiniteMeasure_fst_hibpJointLaw {J : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    ∀ᵐ p ∂hibpJointLaw G₀ τ₀ ν G M, IsFiniteMeasure p.1 :=
  Measure.ae_compProd_of_ae_fst (hibpGroupKernel ν G M)
    FiniteMeasure.measurableSet_isFiniteMeasure (ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀)

/-- Joint Lévy measure on `Fin J → ℝ≥0∞` of hierarchical subordinators driven by `τ₀` on `ℝ≥0`:
`τ₀.bind (fun lam ↦ Measure.pi fun j ↦ subordinatorLaw (ν j) lam)`. -/
def jointSubordinatorLevyMeasure {J : ℕ} (τ₀ : Measure ℝ≥0) (ν : Fin J → Measure ℝ≥0)
    [∀ j, SigmaFinite (ν j)] : Measure (Fin J → ℝ≥0∞) :=
  τ₀.bind (fun lam ↦ Measure.pi fun j ↦ subordinatorLaw (ν j) lam)

/-- Defining equation for `Papers.arxiv_2103_11407.jointSubordinatorLevyMeasure`. -/
theorem jointSubordinatorLevyMeasure_def {J : ℕ} (τ₀ : Measure ℝ≥0)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] :
    jointSubordinatorLevyMeasure τ₀ ν =
      τ₀.bind (fun lam ↦ Measure.pi fun j ↦ subordinatorLaw (ν j) lam) := (rfl)

private lemma measurable_pi_subordinatorLaw {J : ℕ} (ν : Fin J → Measure ℝ≥0)
    [∀ j, SigmaFinite (ν j)] :
    Measurable fun lam : ℝ≥0 ↦ Measure.pi fun j ↦ subordinatorLaw (ν j) lam := by
  let p (j : Fin J) (lam : ℝ≥0) : ProbabilityMeasure ℝ≥0∞ :=
    ⟨subordinatorLaw (ν j) lam, inferInstance⟩
  have hp (j : Fin J) : Measurable (p j) := (measurable_subordinatorLaw (ν j)).subtype_mk
  have heq : (fun lam : ℝ≥0 ↦ Measure.pi fun j ↦ subordinatorLaw (ν j) lam) =
      fun lam ↦ (ProbabilityMeasure.pi fun j ↦ p j lam).toMeasure := by
    funext lam; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
  rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p hp

/-- Lebesgue integration against `jointSubordinatorLevyMeasure τ₀ ν`. -/
theorem lintegral_jointSubordinatorLevyMeasure {J : ℕ} (τ₀ : Measure ℝ≥0)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    {g : (Fin J → ℝ≥0∞) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v, g v ∂jointSubordinatorLevyMeasure τ₀ ν =
      ∫⁻ lam, ∫⁻ v, g v ∂Measure.pi (fun j ↦ subordinatorLaw (ν j) lam) ∂τ₀ :=
  Measure.lintegral_bind (measurable_pi_subordinatorLaw ν).aemeasurable hg.aemeasurable

/-- **Unconditional joint Laplace functional of hierarchical CRMs**: integrating the conditional
product `∏ j, crmLaplaceFunctional (ν j) B₀ (f j)` over `B₀ ~ crmLaw τ₀ G₀` yields the
multivariate CRM Laplace functional with joint Lévy measure `jointSubordinatorLevyMeasure τ₀ ν`.
-/
theorem laplaceFunctional_hierarchicalCRM_unconditional {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    {f : Fin J → X → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ B₀, (∏ j, crmLaplaceFunctional (ν j) B₀ (f j)) ∂crmLaw τ₀ G₀ =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ v, (1 - (ENNReal.expNeg (∑ j, v j * f j y) : ℝ≥0∞))
        ∂jointSubordinatorLevyMeasure τ₀ ν ∂G₀) : ℝ≥0∞) := by
  let φ : Fin J → X → ℝ≥0∞ :=
    fun j y ↦ ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * f j y) : ℝ≥0∞)) ∂ν j
  have hφ_m (j : Fin J) : Measurable (φ j) :=
    (measurable_one_sub_expNeg_mul (hf j)).lintegral_prod_right'
  have hprod (B₀ : Measure X) : ∏ j, crmLaplaceFunctional (ν j) B₀ (f j) =
      (ENNReal.expNeg (∫⁻ y, ∑ j, φ j y ∂B₀) : ℝ≥0∞) := by
    simp only [crmLaplaceFunctional_def, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum]
    rw [lintegral_finsetSum Finset.univ fun j _ ↦ hφ_m j]
  simp_rw [hprod]
  have hL := laplaceFunctional_crmLaw τ₀ G₀ (Finset.measurable_sum Finset.univ fun j _ ↦ hφ_m j)
  rw [Measure.laplaceFunctional_def] at hL; simp only [id_eq] at hL; rw [hL]
  congr 2; refine lintegral_congr fun y ↦ ?_
  have hm_v : Measurable fun v : Fin J → ℝ≥0∞ ↦
      1 - (ENNReal.expNeg (∑ j, v j * f j y) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j : Measurable fun v : Fin J → ℝ≥0∞ ↦ v j).mul_const (f j y)))))
  rw [lintegral_jointSubordinatorLevyMeasure τ₀ ν hm_v]
  refine lintegral_congr fun lam ↦ ?_
  have hm_exp : Measurable fun v : Fin J → ℝ≥0∞ ↦
      (ENNReal.expNeg (∑ j, v j * f j y) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j : Measurable fun v : Fin J → ℝ≥0∞ ↦ v j).mul_const (f j y))))
  have hle (v : Fin J → ℝ≥0∞) : (ENNReal.expNeg (∑ j, v j * f j y) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  rw [lintegral_sub hm_exp (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle), lintegral_const, measure_univ,
    mul_one]
  simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  have hpi := lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ subordinatorLaw (ν j) lam)
    (g := fun j (v : ℝ≥0∞) ↦ (ENNReal.expNeg (v * f j y) : ℝ≥0∞))
    fun j ↦ measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_id.mul_const (f j y)))
  rw [hpi, Finset.mul_sum, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
    simpa only [φ, mul_comm _ (f j y)] using (laplace_subordinatorLaw (ν j) lam (f j y)).symm

private lemma measurable_pi_crmKernel {J : ℕ} (ν : Fin J → Measure ℝ≥0)
    [∀ j, SigmaFinite (ν j)] :
    Measurable fun B₀ : Measure X ↦ Measure.pi fun j : Fin J ↦ crmKernel (ν j) B₀ := by
  let p (j : Fin J) (B₀ : Measure X) : ProbabilityMeasure (Measure X) :=
    ⟨crmKernel (ν j) B₀, inferInstance⟩
  have hp (j : Fin J) : Measurable (p j) := (crmKernel (X := X) (ν j)).measurable.subtype_mk
  have heq : (fun B₀ : Measure X ↦ Measure.pi fun j : Fin J ↦ crmKernel (ν j) B₀) =
      fun B₀ ↦ (ProbabilityMeasure.pi fun j ↦ p j B₀).toMeasure := by
    funext B₀; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
  rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p hp

/-- Unconditional joint law of `J` hierarchical CRMs `(μ₁, ..., μ_J)` conditionally
independent with `μ_j | B₀ ~ crmKernel (ν j) B₀` and shared base `B₀ ~ crmLaw τ₀ G₀`. -/
def multivariateCRMLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] :
    Measure (Fin J → Measure X) :=
  (crmLaw τ₀ G₀).bind fun B₀ ↦ Measure.pi fun j : Fin J ↦ crmKernel (ν j) B₀

/-- Defining equation for `Papers.arxiv_2103_11407.multivariateCRMLaw`. -/
theorem multivariateCRMLaw_def {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] :
    multivariateCRMLaw G₀ τ₀ ν =
      (crmLaw τ₀ G₀).bind fun B₀ ↦ Measure.pi fun j : Fin J ↦ crmKernel (ν j) B₀ := (rfl)

/-- Every `multivariateCRMLaw G₀ τ₀ ν` is a probability measure on `Fin J → Measure X`. -/
instance isProbabilityMeasure_multivariateCRMLaw {J : ℕ} (G₀ : Measure X) [SigmaFinite G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] :
    IsProbabilityMeasure (multivariateCRMLaw G₀ τ₀ ν) :=
  isProbabilityMeasure_bind (measurable_pi_crmKernel ν).aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- **Corollary 2.1 (Unconditional multivariate CRM Laplace functional)**: when `G₀` is finite
and `τ₀` satisfies Lévy integrability `∫⁻ s, (1 - exp (-s)) ∂τ₀ < ∞`, `B₀ ~ crmLaw τ₀ G₀`
is almost surely finite (`ae_isFiniteMeasure_crmLaw`), so `crmKernel (ν j) B₀` coincides
`a.e.` with `crmLaw (ν j) B₀` and the unconditional Laplace functional of
`multivariateCRMLaw G₀ τ₀ ν` equals the multivariate CRM Laplace functional with joint Lévy
measure `jointSubordinatorLevyMeasure τ₀ ν`. -/
theorem laplaceFunctional_multivariateCRMLaw {J : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    {f : Fin J → X → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ μ, (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂μ j) : ℝ≥0∞) ∂multivariateCRMLaw G₀ τ₀ ν =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ v, (1 - (ENNReal.expNeg (∑ j, v j * f j y) : ℝ≥0∞))
        ∂jointSubordinatorLevyMeasure τ₀ ν ∂G₀) : ℝ≥0∞) := by
  have hm_fun : Measurable fun μ : Fin J → Measure X ↦
      (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂μ j) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (Measure.measurable_lintegral (hf j)).comp (measurable_pi_apply j)))
  rw [multivariateCRMLaw_def,
    Measure.lintegral_bind (measurable_pi_crmKernel ν).aemeasurable hm_fun.aemeasurable]
  have hpi (B₀ : Measure X) :
      ∫⁻ μ, (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂μ j) : ℝ≥0∞)
          ∂Measure.pi (fun j ↦ crmKernel (ν j) B₀) =
        ∏ j, (crmKernel (ν j) B₀).laplaceFunctional id (f j) := by
    have hpt (μ : Fin J → Measure X) :
        (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂μ j) : ℝ≥0∞) =
          ∏ j, (ENNReal.expNeg (∫⁻ x, f j x ∂μ j) : ℝ≥0∞) := by
      rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    simp_rw [hpt, Measure.laplaceFunctional_def, id_eq]
    exact lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ crmKernel (ν j) B₀)
      (g := fun j μj ↦ (ENNReal.expNeg (∫⁻ x, f j x ∂μj) : ℝ≥0∞))
      fun j ↦ Measure.measurable_expNeg_lintegral measurable_id (hf j)
  simp_rw [hpi]
  have hae : (fun B₀ ↦ ∏ j, (crmKernel (ν j) B₀).laplaceFunctional id (f j)) =ᵐ[crmLaw τ₀ G₀]
      fun B₀ ↦ ∏ j, crmLaplaceFunctional (ν j) B₀ (f j) := by
    filter_upwards [ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀] with B₀ hB₀
    let _ : IsFiniteMeasure B₀ := hB₀
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [crmKernel_apply_of_isFiniteMeasure, laplaceFunctional_crmLaw_eq _ _ (hf j)]
  rw [lintegral_congr_ae hae]
  exact laplaceFunctional_hierarchicalCRM_unconditional G₀ τ₀ ν hf

/-- **Joint Lévy density formula** (Corollary 2.1): when each subordinator marginal
`subordinatorLaw (ν j) lam` has jointly measurable density `f j lam` against a `σ`-finite base
measure `η` on `ℝ≥0∞`, `jointSubordinatorLevyMeasure τ₀ ν` has density
`v ↦ ∫⁻ lam, (∏ j, f j lam (v j)) ∂τ₀` against `Measure.pi fun _ ↦ η`. -/
theorem jointSubordinatorLevyMeasure_eq_withDensity {J : ℕ}
    (τ₀ : Measure ℝ≥0) [SFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (η : Measure ℝ≥0∞) [SigmaFinite η] (f : Fin J → ℝ≥0 → ℝ≥0∞ → ℝ≥0∞)
    (hf_meas : ∀ j, Measurable (Function.uncurry (f j)))
    (hf_dens : ∀ j lam, subordinatorLaw (ν j) lam = η.withDensity (f j lam)) :
    jointSubordinatorLevyMeasure τ₀ ν =
      (Measure.pi fun _ : Fin J ↦ η).withDensity (fun v ↦ ∫⁻ lam, (∏ j, f j lam (v j)) ∂τ₀) := by
  ext A hA
  rw [jointSubordinatorLevyMeasure_def,
    Measure.bind_apply hA (measurable_pi_subordinatorLaw ν).aemeasurable,
    withDensity_apply _ hA]
  have hpi (lam : ℝ≥0) :
      Measure.pi (fun j ↦ subordinatorLaw (ν j) lam) A =
        ∫⁻ v in A, (∏ j, f j lam (v j)) ∂(Measure.pi fun _ : Fin J ↦ η) := by
    let _ : ∀ j : Fin J, SigmaFinite (η.withDensity (f j lam)) := fun j ↦ by
      rw [← hf_dens j lam]; infer_instance
    have hprod_eq : Measure.pi (fun j ↦ subordinatorLaw (ν j) lam) =
        (Measure.pi fun _ : Fin J ↦ η).withDensity (fun v ↦ ∏ j, f j lam (v j)) := by
      simp_rw [hf_dens]
      exact TauCeti.pi_withDensity (fun _ : Fin J ↦ η) fun j ↦
        (hf_meas j).comp measurable_prodMk_left
    rw [hprod_eq, withDensity_apply _ hA]
  simp_rw [hpi]
  have hm_prod : Measurable (Function.uncurry fun (lam : ℝ≥0) (v : Fin J → ℝ≥0∞) ↦
      ∏ j, f j lam (v j)) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (hf_meas j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact lintegral_lintegral_swap (μ := τ₀)
    (ν := (Measure.pi fun _ : Fin J ↦ η).restrict A) hm_prod.aemeasurable

end HierarchicalRepresentations

end Papers.arxiv_2103_11407
