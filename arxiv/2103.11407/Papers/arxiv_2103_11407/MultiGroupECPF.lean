module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.MarginalECPF

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.PointProcess.Poisson.Finite

/-!
# Multi-Group ECPF via Lemma 2.1 Location Variables and Campbell–Mecke

Formalizes Corollary 3.2 (`propMulti1`, Equation `(3.13)` ``) directly from
the `crmLaw τ₀ G₀`-marginalized Lemma 2.1 location-and-count process `lemma21LocLaw` and the
Campbell–Mecke formula for Poisson random measures `(G₀ × τ₀).poissonLaw`, linking part `(i)` to
the ordered cluster law in part `(ii)` under standard Lean axioms.

## Main declarations

- Lemma 2.1 location-and-count law: `lemma21LocKernel`, `lemma21LocLaw`,
  `lemma21LocLaw_map_diracSum_eq_poissonSharingLaw`, `lemma21LocKernel_slice_eq`,
  `lemma21LocLaw_slice_eq`.
- Mecke multi-group ECPF identity: `sigmaFinite_realLevyMeasure`, `multiGroupECPF_mecke_eq`,
  `multiGroupECPF_mecke_eq_mul_ordered_cluster`.

## Source correspondence

Formalizes Section 3.2.2 Corollary 3.2 (``, Equation `(3.13)`
``) via Lemma 2.1 (``, Equation `(2.25)`) of
`arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`) under standard Lean axioms.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure

private noncomputable def normBaseMeasure {X : Type*} [MeasurableSpace X] (x₀ : X)
    (B₀ : Measure X) : Measure X :=
  @ite _ (IsFiniteMeasure B₀ ∧ B₀ Set.univ ≠ 0) (Classical.propDecidable _)
    ((B₀ Set.univ)⁻¹ • B₀) (Measure.dirac x₀)

private lemma isProbabilityMeasure_normBaseMeasure {X : Type*} [MeasurableSpace X] (x₀ : X)
    (B₀ : Measure X) : IsProbabilityMeasure (normBaseMeasure x₀ B₀) := by
  by_cases h : IsFiniteMeasure B₀ ∧ B₀ Set.univ ≠ 0
  · have heq : normBaseMeasure x₀ B₀ = (B₀ Set.univ)⁻¹ • B₀ := by
      dsimp only [normBaseMeasure]
      split_ifs; rfl
    rw [isProbabilityMeasure_iff, heq, smul_apply, smul_eq_mul]
    let _ := h.1; exact ENNReal.inv_mul_cancel h.2 (measure_ne_top B₀ Set.univ)
  · have heq : normBaseMeasure x₀ B₀ = Measure.dirac x₀ := by
      dsimp only [normBaseMeasure]
      split_ifs; rfl
    rw [heq]; infer_instance

private noncomputable def normBaseProb {X : Type*} [MeasurableSpace X] (x₀ : X)
    (B₀ : Measure X) : ProbabilityMeasure X :=
  ⟨normBaseMeasure x₀ B₀, isProbabilityMeasure_normBaseMeasure x₀ B₀⟩

private lemma measurable_normBaseProb {X : Type*} [MeasurableSpace X] (x₀ : X) :
    Measurable (normBaseProb x₀) := by
  classical
  refine Measurable.subtype_mk ?_
  have hset : MeasurableSet {B₀ : Measure X | IsFiniteMeasure B₀ ∧ B₀ Set.univ ≠ 0} :=
    FiniteMeasure.measurableSet_isFiniteMeasure.inter
      ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0).compl)
  have hsmul : Measurable fun B₀ : Measure X ↦ (B₀ Set.univ)⁻¹ • B₀ :=
    Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      simp_rw [smul_apply, smul_eq_mul]
      exact (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hA)
  have heq : (fun B₀ : Measure X ↦ normBaseMeasure x₀ B₀) =
      fun B₀ ↦ if B₀ ∈ {B : Measure X | IsFiniteMeasure B ∧ B Set.univ ≠ 0} then
        (B₀ Set.univ)⁻¹ • B₀ else Measure.dirac x₀ := by
    funext B₀; dsimp only [normBaseMeasure]
    split_ifs <;> first | rfl | contradiction
  change Measurable fun B₀ ↦ normBaseMeasure x₀ B₀
  rw [heq]
  exact Measurable.ite hset hsmul (measurable_const (a := Measure.dirac x₀))

private noncomputable def lemma21PoissonCountKernel {X : Type*} [MeasurableSpace X]
    (c : ℝ≥0) : Kernel (Measure X) ℕ where
  toFun B₀ := poissonMeasure (c * (B₀ Set.univ).toNNReal)
  measurable' := TauCeti.Probability.measurable_poissonMeasure.comp
    (measurable_const.mul (Measure.measurable_coe MeasurableSet.univ).ennreal_toNNReal)

private instance {X : Type*} [MeasurableSpace X] (c : ℝ≥0) :
    IsMarkovKernel (lemma21PoissonCountKernel (X := X) c) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

private noncomputable def lemma21LocSeqKernel {X : Type*} [MeasurableSpace X] (x₀ : X) :
    Kernel (Measure X) (ℕ → X) where
  toFun B₀ := Measure.infinitePi fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X)
  measurable' :=
    TauCeti.MeasureTheory.measurable_infinitePi_const.comp (measurable_normBaseProb x₀)

private instance {X : Type*} [MeasurableSpace X] (x₀ : X) :
    IsMarkovKernel (lemma21LocSeqKernel x₀) :=
  ⟨fun B₀ ↦ by
    change IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X))
    infer_instance⟩

/-- Lemma 2.1 conditional location-and-count Markov kernel sending `B₀` to independent group
samples `(ξ_j, \tilde{ω}_{j,\ell})`, where `ξ_j ~ Po(ψ_j B₀(X))` and `\tilde{ω}_{j,\ell}` are
i.i.d. `(B₀ univ)⁻¹ • B₀` (with Dirac fallback `δ_{x₀}` on null/non-finite `B₀`). -/
def lemma21LocKernel {X : Type*} [MeasurableSpace X] {J : ℕ} (x₀ : X) (ψ : Fin J → ℝ≥0) :
    Kernel (Measure X) (Fin J → ℕ × (ℕ → X)) :=
  piMarkovKernel fun j : Fin J ↦
    (lemma21PoissonCountKernel (ψ j)).prod (lemma21LocSeqKernel x₀)

/-- Evaluation of `lemma21LocKernel`. -/
@[simp, grind =] theorem lemma21LocKernel_apply {X : Type*} [MeasurableSpace X] {J : ℕ}
    (x₀ : X) (ψ : Fin J → ℝ≥0) (B₀ : Measure X) :
    lemma21LocKernel x₀ ψ B₀ = Measure.pi fun j : Fin J ↦
      (poissonMeasure (ψ j * (B₀ Set.univ).toNNReal)).prod
        (Measure.infinitePi fun _ : ℕ ↦
          @ite _ (IsFiniteMeasure B₀ ∧ B₀ Set.univ ≠ 0) (Classical.propDecidable _)
            ((B₀ Set.univ)⁻¹ • B₀) (Measure.dirac x₀)) := by
  simp only [lemma21LocKernel, piMarkovKernel_apply]
  refine congrArg Measure.pi (funext fun j ↦ ?_)
  rw [Kernel.prod_apply]; congr 2

/-- `lemma21LocKernel x₀ ψ` is a Markov kernel. -/
instance isMarkovKernel_lemma21LocKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (x₀ : X) (ψ : Fin J → ℝ≥0) : IsMarkovKernel (lemma21LocKernel x₀ ψ) := by
  unfold lemma21LocKernel; infer_instance

/-- Unconditional marginal law of the Lemma 2.1 location-and-count variables
`((\tilde{ω}_{j,\ell}, ξ_j), j ∈ [J])` under `B₀ ~ crmLaw τ₀ G₀` (Corollary 3.2(i)). -/
def lemma21LocLaw {X : Type*} [MeasurableSpace X] {J : ℕ} (x₀ : X)
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ψ : Fin J → ℝ≥0) : Measure (Fin J → ℕ × (ℕ → X)) :=
  (crmLaw τ₀ G₀).bind (lemma21LocKernel x₀ ψ)

/-- Defining equation for `lemma21LocLaw`. -/
theorem lemma21LocLaw_def {X : Type*} [MeasurableSpace X] {J : ℕ} (x₀ : X)
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ψ : Fin J → ℝ≥0) :
    lemma21LocLaw x₀ G₀ τ₀ ψ = (crmLaw τ₀ G₀).bind (lemma21LocKernel x₀ ψ) := (rfl)

/-- Every `lemma21LocLaw` is a probability measure. -/
instance isProbabilityMeasure_lemma21LocLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (x₀ : X) (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ψ : Fin J → ℝ≥0) : IsProbabilityMeasure (lemma21LocLaw x₀ G₀ τ₀ ψ) :=
  isProbabilityMeasure_bind (lemma21LocKernel x₀ ψ).measurable.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- Pushing `lemma21LocLaw x₀ G₀ τ₀ ψ` forward under empirical Dirac sums recovers
`poissonSharingLaw G₀ τ₀ ψ` (`Proposition 3.1`). -/
theorem lemma21LocLaw_map_diracSum_eq_poissonSharingLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (x₀ : X) (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞) (ψ : Fin J → ℝ≥0) :
    (lemma21LocLaw x₀ G₀ τ₀ ψ).map
        (fun q j ↦ ∑ ℓ ∈ Finset.range (q j).1, Measure.dirac ((q j).2 ℓ)) =
      poissonSharingLaw G₀ τ₀ ψ := by
  let φ : ℕ × (ℕ → X) → Measure X := fun p ↦ ∑ ℓ ∈ Finset.range p.1, Measure.dirac (p.2 ℓ)
  have hφ : Measurable φ := measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun ℓ _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply ℓ)
  let Φ : (Fin J → ℕ × (ℕ → X)) → (Fin J → Measure X) := fun q j ↦ φ (q j)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun j ↦ hφ.comp (measurable_pi_apply j)
  have hmap_k : Measurable fun a ↦ (lemma21LocKernel x₀ ψ a).map Φ :=
    (Measure.measurable_map Φ hΦ).comp (lemma21LocKernel x₀ ψ).measurable
  change (lemma21LocLaw x₀ G₀ τ₀ ψ).map Φ = poissonSharingLaw G₀ τ₀ ψ
  ext S hS
  rw [lemma21LocLaw_def, poissonSharingLaw_def,
    Measure.map_bind (lemma21LocKernel x₀ ψ).measurable.aemeasurable hΦ.aemeasurable,
    Measure.bind_apply hS hmap_k.aemeasurable,
    Measure.bind_apply hS (poissonSharingKernel (X := X) ψ).measurable.aemeasurable]
  refine lintegral_congr_ae ((ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀).mono fun B₀ hB₀ ↦ ?_)
  dsimp only; congr 1
  rw [lemma21LocKernel_apply, poissonSharingKernel_apply]
  have hpi := Measure.pi_map_pi (μ := fun j : Fin J ↦
      (poissonMeasure (ψ j * (B₀ Set.univ).toNNReal)).prod
        (Measure.infinitePi fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X)))
    (fun _ ↦ hφ.aemeasurable)
  have hite : (fun _ : ℕ ↦
        @ite _ (IsFiniteMeasure B₀ ∧ B₀ Set.univ ≠ 0) (Classical.propDecidable _)
          ((B₀ Set.univ)⁻¹ • B₀) (Measure.dirac x₀)) =
      fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X) := rfl
  simp_rw [hite] at *
  change (Measure.pi _).map (fun q j ↦ φ (q j)) = _
  rw [hpi]
  refine congrArg Measure.pi (funext fun j ↦ ?_)
  rw [← TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi
      (ψ j * (B₀ Set.univ).toNNReal) (normBaseProb x₀ B₀ : Measure X),
    Measure.finitePoissonLawOf_def]
  by_cases hzero : ψ j = 0 ∨ B₀ Set.univ = 0
  · have hrate0 : ψ j * (B₀ Set.univ).toNNReal = 0 := by
      rcases hzero with h0 | h0 <;> simp [h0]
    have hsmul0 : (ψ j) • B₀ = 0 := by
      rcases hzero with h0 | h0
      · simp [h0]
      · rw [Measure.measure_univ_eq_zero.mp h0, smul_zero]
    rw [hrate0, hsmul0]; simp [finitePoissonLaw_zero]
  · push Not at hzero; rcases hzero with ⟨hψ0, hB0⟩
    have hcoe : (ψ j : ℝ≥0∞) ≠ 0 ∧ (ψ j : ℝ≥0∞) ≠ ∞ :=
      ⟨ENNReal.coe_ne_zero.mpr hψ0, ENNReal.coe_ne_top⟩
    have hnorm : (normBaseProb x₀ B₀ : Measure X) = (B₀ Set.univ)⁻¹ • B₀ := by
      have hB₀_fin : IsFiniteMeasure B₀ ∧ B₀ Set.univ ≠ 0 := ⟨hB₀, hB0⟩
      change normBaseMeasure x₀ B₀ = _; dsimp only [normBaseMeasure]
      exact ite_eq_left hB₀_fin
    rw [show (((ψ j) • B₀) Set.univ).toNNReal = ψ j * (B₀ Set.univ).toNNReal by
        rw [ENNReal.smul_def, smul_apply, smul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe],
      ENNReal.smul_def, smul_apply, smul_eq_mul,
      ENNReal.mul_inv (Or.inl hcoe.1) (Or.inl hcoe.2), smul_smul,
      mul_assoc (ψ j : ℝ≥0∞)⁻¹, mul_comm (B₀ Set.univ)⁻¹ (ψ j : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel hcoe.1 hcoe.2, one_mul, ← hnorm]

private lemma pi_restrict_univ_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (A : ∀ i, Set (α i)) :
    (Measure.pi μ).restrict (Set.univ.pi A) = Measure.pi (fun i ↦ (μ i).restrict (A i)) := by
  refine (Measure.pi_eq fun B hB ↦ ?_).symm
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hB),
    show Set.univ.pi B ∩ Set.univ.pi A = Set.univ.pi (fun i ↦ B i ∩ A i) by
      ext x; simp [forall_and],
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hB i)).symm

private lemma pi_smul_fun {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (c : ι → ℝ≥0∞) (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  let _ (i : ι) : IsFiniteMeasure (c i • μ i) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (hc i).lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq fun B _ ↦ ?_
  simp_rw [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

private lemma measure_pi_fin_zero_eq {X : Type*} [MeasurableSpace X] (μ₁ μ₂ : Measure X) :
    (Measure.pi fun _ : Fin 0 ↦ μ₁) = Measure.pi fun _ : Fin 0 ↦ μ₂ := by
  ext S _
  by_cases hmem : (default : Fin 0 → X) ∈ S
  · have hS : S = Set.univ := by ext x; rw [Unique.eq_default x]; simp [hmem]
    subst hS; simp [Measure.pi_empty_univ]
  · have hS : S = ∅ := by ext x; rw [Unique.eq_default x]; simp [hmem]
    subst hS; simp

/-- **Lemma 2.1 conditional slice law**: restricting `lemma21LocKernel x₀ ψ B₀` to fixed group
counts `d` and projecting to `(Fin (d j) → X)` yields `∏ j, exp(-(ψ_j B₀(X))) * (ψ_j^{d_j}/d_j!)`
times the unnormalized product measure `∏ j, B₀^{\otimes d_j}`. -/
theorem lemma21LocKernel_slice_eq {X : Type*} [MeasurableSpace X] {J : ℕ} (x₀ : X)
    (ψ : Fin J → ℝ≥0) (d : Fin J → ℕ) (B₀ : Measure X) [hB₀ : IsFiniteMeasure B₀] :
    ((lemma21LocKernel x₀ ψ B₀).restrict {q | ∀ j, (q j).1 = d j}).map
        (fun q j (ℓ : Fin (d j)) ↦ (q j).2 ℓ) =
      (∏ j : Fin J, (ENNReal.expNeg ((ψ j : ℝ≥0∞) * B₀ Set.univ) : ℝ≥0∞) *
          ((ψ j : ℝ≥0∞) ^ d j / ((d j).factorial : ℝ≥0∞))) •
        Measure.pi fun j : Fin J ↦ Measure.pi fun _ : Fin (d j) ↦ B₀ := by
  let E : Set (Fin J → ℕ × (ℕ → X)) := {q | ∀ j, (q j).1 = d j}
  let p (j : Fin J) : Measure (ℕ × (ℕ → X)) :=
    (poissonMeasure (ψ j * (B₀ Set.univ).toNNReal)).prod
      (Measure.infinitePi fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X))
  let projj (j : Fin J) (r : ℕ × (ℕ → X)) (ℓ : Fin (d j)) : X := r.2 ℓ
  have hprojj (j : Fin J) : Measurable (projj j) :=
    measurable_pi_iff.mpr fun ℓ ↦ (measurable_pi_apply (ℓ : ℕ)).comp measurable_snd
  have hc_ne_top (j : Fin J) : (ENNReal.expNeg ((ψ j : ℝ≥0∞) * B₀ Set.univ) : ℝ≥0∞) *
      ((ψ j : ℝ≥0∞) ^ d j / ((d j).factorial : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.div_ne_top
      (ENNReal.pow_ne_top ENNReal.coe_ne_top) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hite : (fun _ : ℕ ↦
        @ite _ (IsFiniteMeasure B₀ ∧ B₀ Set.univ ≠ 0) (Classical.propDecidable _)
          ((B₀ Set.univ)⁻¹ • B₀) (Measure.dirac x₀)) =
      fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X) := rfl
  rw [lemma21LocKernel_apply]
  simp_rw [hite]
  rw [show (Measure.pi fun j : Fin J ↦
        (poissonMeasure (ψ j * (B₀ Set.univ).toNNReal)).prod
          (Measure.infinitePi fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X))) =
      Measure.pi p from rfl,
    show ({q : Fin J → ℕ × (ℕ → X) | ∀ j, (q j).1 = d j} : Set _) =
      Set.univ.pi (fun j : Fin J ↦ {r : ℕ × (ℕ → X) | r.1 = d j}) by ext; simp,
    pi_restrict_univ_pi p _]
  change (Measure.pi fun j ↦ (p j).restrict {r | r.1 = d j}).map (fun q j ↦ projj j (q j)) = _
  rw [Measure.pi_map_pi (fun j ↦ (hprojj j).aemeasurable), ← pi_smul_fun _ _ hc_ne_top]
  refine congrArg Measure.pi (funext fun j ↦ ?_)
  have hcoord : ((p j).restrict {r : ℕ × (ℕ → X) | r.1 = d j}).map (projj j) =
      poissonMeasure (ψ j * (B₀ Set.univ).toNNReal) {d j} •
        Measure.pi (fun _ : Fin (d j) ↦ (normBaseProb x₀ B₀ : Measure X)) := by
    have hinf : (Measure.infinitePi fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X)).map
        (fun ω (ℓ : Fin (d j)) ↦ ω ℓ) =
        Measure.pi (fun _ : Fin (d j) ↦ (normBaseProb x₀ B₀ : Measure X)) := by
      simpa only [ProbabilityMeasure.coe_mk] using
        TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (normBaseProb x₀ B₀) (d j)
    have hpm : Measurable (fun ω : ℕ → X ↦ fun ℓ : Fin (d j) ↦ ω ℓ) := by fun_prop
    rw [show ({r : ℕ × (ℕ → X) | r.1 = d j} : Set _) = ({d j} : Set ℕ) ×ˢ Set.univ by ext; simp,
      show p j = (poissonMeasure (ψ j * (B₀ Set.univ).toNNReal)).prod
        (Measure.infinitePi fun _ : ℕ ↦ (normBaseProb x₀ B₀ : Measure X)) from rfl,
      ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_singleton, Measure.prod_smul_left,
      show projj j = (fun ω (ℓ : Fin (d j)) ↦ ω ℓ) ∘ Prod.snd from rfl,
      Measure.map_smul _ (hpm.comp measurable_snd).aemeasurable,
      ← Measure.map_map hpm measurable_snd]
    change _ • Measure.map _ ((Measure.dirac (d j)).prod _).snd = _
    rw [Measure.snd_prod, hinf]
  rw [hcoord]
  by_cases hB0 : B₀ Set.univ = 0
  · have hB0_eq : B₀ = 0 := Measure.measure_univ_eq_zero.mp hB0
    subst hB0_eq
    rcases eq_or_ne (d j) 0 with hd0 | hd0
    · rw [hd0]; simp only [zero_apply, ENNReal.toNNReal_zero, mul_zero, NNReal.coe_zero,
        poissonMeasure_singleton, pow_zero, neg_zero, Real.exp_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, ENNReal.ofReal_one, ENNReal.coe_one, ENNReal.expNeg_zero,
        one_smul]
      exact measure_pi_fin_zero_eq _ _
    · have hpi0 : (Measure.pi fun _ : Fin (d j) ↦ (0 : Measure X)) = 0 := by
        rw [← Measure.measure_univ_eq_zero,
          show (Set.univ : Set (Fin (d j) → X)) = Set.univ.pi fun _ ↦ Set.univ by ext; simp,
          Measure.pi_pi]
        simp [zero_pow hd0]
      simp [hd0, hpi0]
  · have hB₀_fin : IsFiniteMeasure B₀ ∧ B₀ Set.univ ≠ 0 := ⟨hB₀, hB0⟩
    have hnorm : (normBaseProb x₀ B₀ : Measure X) = (B₀ Set.univ)⁻¹ • B₀ := by
      change normBaseMeasure x₀ B₀ = _; dsimp only [normBaseMeasure]
      exact ite_eq_left hB₀_fin
    have hpi_smul : (Measure.pi fun _ : Fin (d j) ↦ (B₀ Set.univ)⁻¹ • B₀) =
        ((B₀ Set.univ)⁻¹ ^ d j) • Measure.pi (fun _ : Fin (d j) ↦ B₀) := by
      refine Measure.pi_eq fun T _ ↦ ?_
      simp_rw [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hb_fin : B₀ Set.univ ≠ ∞ := measure_ne_top B₀ Set.univ
    have hpoiss : poissonMeasure (ψ j * (B₀ Set.univ).toNNReal) {d j} =
        ((ENNReal.expNeg ((ψ j : ℝ≥0∞) * B₀ Set.univ) : ℝ≥0∞) *
          ((ψ j : ℝ≥0∞) ^ d j / ((d j).factorial : ℝ≥0∞))) * (B₀ Set.univ) ^ d j := by
      have hbn : (((B₀ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) = B₀ Set.univ :=
        ENNReal.coe_toNNReal hb_fin
      have hbr : (((B₀ Set.univ).toNNReal : ℝ≥0) : ℝ) = (B₀ Set.univ).toReal := by
        rw [← ENNReal.coe_toReal, hbn]
      rw [poissonMeasure_singleton, NNReal.coe_mul, mul_pow, hbr,
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg _) _),
        ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hb_fin, ENNReal.ofReal_natCast,
        show ENNReal.ofReal (Real.exp (-((ψ j : ℝ) * (B₀ Set.univ).toReal))) =
          (ENNReal.expNeg ((ψ j : ℝ≥0∞) * B₀ Set.univ) : ℝ≥0∞) by
            rw [← hbn, ← ENNReal.coe_mul, ENNReal.expNeg_coe,
              ENNReal.ofNNReal_toNNReal, NNReal.coe_mul, ENNReal.coe_toReal, hbr],
        div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hnorm, hpi_smul, smul_smul, hpoiss, mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel hB0 hb_fin, one_pow, mul_one]

/-- **Lemma 2.1 slice representation** (`Corollary 3.2(i)`): restricting `lemma21LocLaw x₀ G₀ τ₀ ψ`
to `{q | ∀ j, (q j).1 = d j}` and projecting to `∀ j, Fin (d j) → X` yields the `crmLaw τ₀ G₀`
integral of `∏ j, exp(-(ψ_j B₀(X))) * (ψ_j ^ d_j / d_j!) • B₀^{\otimes d_j}`. -/
theorem lemma21LocLaw_slice_eq {X : Type*} [MeasurableSpace X] {J : ℕ} (x₀ : X)
    (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ψ : Fin J → ℝ≥0) (d : Fin J → ℕ)
    {S : Set (∀ j : Fin J, Fin (d j) → X)} (hS : MeasurableSet S) :
    ((lemma21LocLaw x₀ G₀ τ₀ ψ).restrict {q | ∀ j, (q j).1 = d j}).map
        (fun q j (ℓ : Fin (d j)) ↦ (q j).2 ℓ) S =
      ∫⁻ B₀, @dite _ (IsFiniteMeasure B₀) (Classical.propDecidable _) (fun _hB₀ ↦
          ((∏ j : Fin J, (ENNReal.expNeg ((ψ j : ℝ≥0∞) * B₀ Set.univ) : ℝ≥0∞) *
              ((ψ j : ℝ≥0∞) ^ d j / ((d j).factorial : ℝ≥0∞))) •
            Measure.pi fun j : Fin J ↦ Measure.pi fun _ : Fin (d j) ↦ B₀) S)
        (fun _ ↦ 0) ∂(crmLaw τ₀ G₀) := by
  let E : Set (Fin J → ℕ × (ℕ → X)) := {q | ∀ j, (q j).1 = d j}
  let proj : (Fin J → ℕ × (ℕ → X)) → (∀ j : Fin J, Fin (d j) → X) := fun q j ℓ ↦ (q j).2 ℓ
  have hE : MeasurableSet E := by
    rw [show E = Set.univ.pi (fun j : Fin J ↦ {p : ℕ × (ℕ → X) | p.1 = d j}) by ext; simp [E]]
    exact MeasurableSet.univ_pi fun j ↦ measurable_fst (measurableSet_singleton (d j))
  have hproj : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun ℓ ↦
    (measurable_pi_apply (ℓ : ℕ)).comp (measurable_snd.comp (measurable_pi_apply j))
  rw [Measure.map_apply hproj hS, Measure.restrict_apply (hproj hS), lemma21LocLaw_def,
    Measure.bind_apply ((hproj hS).inter hE) (lemma21LocKernel x₀ ψ).measurable.aemeasurable]
  refine lintegral_congr_ae ((ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀).mono fun B₀ hB₀ ↦ ?_)
  dsimp only; rw [dite_eq_left hB₀]
  rw [show lemma21LocKernel x₀ ψ B₀ (proj ⁻¹' S ∩ E) =
    ((lemma21LocKernel x₀ ψ B₀).restrict E).map proj S from
      by rw [Measure.map_apply hproj hS, Measure.restrict_apply (hproj hS)],
    lemma21LocKernel_slice_eq x₀ ψ d B₀]

private lemma measurable_pow_expNeg (κ : ℝ≥0) (m : ℕ) :
    Measurable fun s : ℝ≥0 ↦ (s : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞) :=
  (measurable_coe_nnreal_ennreal.pow_const m).mul (measurable_coe_nnreal_ennreal.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_coe_nnreal_ennreal)))

private lemma lintegral_mecke_prod_pow_expNeg {X ι : Type*} [MeasurableSpace X]
    (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (A : ι → Set X) (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Disjoint on A)) (counts : ι → ℕ) (S : Finset ι) :
    ∫⁻ N : Measure (X × ℝ≥0),
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (Measure.levyItoJumpMeasure 0 N) Set.univ) : ℝ≥0∞) *
          ∏ k ∈ S, ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ counts k ∂N
        ∂(G₀.prod τ₀).poissonLaw =
      (ENNReal.expNeg (G₀ Set.univ * mtpTotalRate τ₀ κ) : ℝ≥0∞) *
        ∏ k ∈ S, (G₀ (A k) * baseJumpMoment τ₀ κ (counts k)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    have hL := (isPoissonRandomMeasure_poissonLaw (G₀.prod τ₀)).laplaceFunctional_levyItoJumpMeasure
      (0 : Measure X) (measurable_const (a := (κ : ℝ≥0∞)))
    simp only [Measure.laplaceFunctional_def, id_eq, lintegral_const, zero_apply, mul_zero,
      zero_add] at hL
    rw [hL]; congr 2
    rw [lintegral_prod _ (measurable_one_sub_expNeg_mul measurable_const).aemeasurable]
    simp_rw [mul_comm _ (κ : ℝ≥0∞)]
    rw [lintegral_const, ← mtpTotalRate_def, mul_comm]
  | @insert k₀ S hk₀ ih =>
    have hΦ : Measurable fun N : Measure (X × ℝ≥0) ↦
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (Measure.levyItoJumpMeasure 0 N) Set.univ) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp (measurable_const.mul
        ((Measure.measurable_coe MeasurableSet.univ).comp
          (Measure.measurable_levyItoJumpMeasure 0))))
    have hterm (k : ι) : Measurable fun N : Measure (X × ℝ≥0) ↦
        ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ counts k ∂N := by
      simp_rw [← lintegral_indicator ((hA_meas k).prod MeasurableSet.univ)]
      exact Measure.measurable_lintegral
        (((measurable_coe_nnreal_ennreal.comp measurable_snd).pow_const (counts k)).indicator
          ((hA_meas k).prod MeasurableSet.univ))
    have hprod_m : Measurable fun N : Measure (X × ℝ≥0) ↦
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (Measure.levyItoJumpMeasure 0 N) Set.univ) : ℝ≥0∞) *
          ∏ k ∈ S, ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ counts k ∂N :=
      hΦ.mul (Finset.measurable_prod S fun k _ ↦ hterm k)
    let g : (X × ℝ≥0) × Measure (X × ℝ≥0) → ℝ≥0∞ := fun q ↦
      ((A k₀ ×ˢ Set.univ).indicator (fun p : X × ℝ≥0 ↦ (p.2 : ℝ≥0∞) ^ counts k₀) q.1) *
        ((ENNReal.expNeg ((κ : ℝ≥0∞) * (Measure.levyItoJumpMeasure 0 q.2) Set.univ) : ℝ≥0∞) *
          ∏ k ∈ S, ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ counts k ∂q.2)
    have hg : Measurable g :=
      ((((measurable_coe_nnreal_ennreal.comp measurable_snd).pow_const (counts k₀)).indicator
        ((hA_meas k₀).prod MeasurableSet.univ)).comp measurable_fst).mul
        (hprod_m.comp measurable_snd)
    have hlhs : (∫⁻ N : Measure (X × ℝ≥0),
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (Measure.levyItoJumpMeasure 0 N) Set.univ) : ℝ≥0∞) *
          ∏ k ∈ insert k₀ S, ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ counts k ∂N
        ∂(G₀.prod τ₀).poissonLaw) =
        ∫⁻ N, ∫⁻ p, g (p, N) ∂N ∂(G₀.prod τ₀).poissonLaw := by
      refine lintegral_congr fun N ↦ ?_
      rw [Finset.prod_insert hk₀, ← mul_assoc, mul_comm (ENNReal.expNeg _ : ℝ≥0∞), mul_assoc,
        ← lintegral_indicator ((hA_meas k₀).prod MeasurableSet.univ)]
      exact (lintegral_mul_const _ (((measurable_coe_nnreal_ennreal.comp measurable_snd).pow_const
        (counts k₀)).indicator ((hA_meas k₀).prod MeasurableSet.univ))).symm
    rw [hlhs]
    have hme := (isPoissonRandomMeasure_poissonLaw (G₀.prod τ₀)).lintegral_mecke hg
    simp only [id_eq] at hme; rw [hme]
    have hstep (p : X × ℝ≥0) :
        (∫⁻ N, g (p, N + Measure.dirac p) ∂(G₀.prod τ₀).poissonLaw) =
          ((A k₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
            ((p.2 : ℝ≥0∞) ^ counts k₀ *
              (ENNReal.expNeg ((κ : ℝ≥0∞) * (p.2 : ℝ≥0∞)) : ℝ≥0∞))) *
            ((ENNReal.expNeg (G₀ Set.univ * mtpTotalRate τ₀ κ) : ℝ≥0∞) *
              ∏ k ∈ S, (G₀ (A k) * baseJumpMoment τ₀ κ (counts k))) := by
      rcases p with ⟨x, s⟩
      by_cases hx : x ∈ A k₀
      · have hg_eq (N : Measure (X × ℝ≥0)) :
            g ((x, s), N + Measure.dirac (x, s)) =
              ((s : ℝ≥0∞) ^ counts k₀ * (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) *
                ((ENNReal.expNeg ((κ : ℝ≥0∞) * (Measure.levyItoJumpMeasure 0 N) Set.univ) : ℝ≥0∞) *
                  ∏ k ∈ S, ∫⁻ q in A k ×ˢ Set.univ, (q.2 : ℝ≥0∞) ^ counts k ∂N) := by
          dsimp only [g]
          rw [indicator_of_mem (mem_prod.mpr ⟨hx, mem_univ s⟩),
            Measure.levyItoJumpMeasure_apply 0 (N + Measure.dirac (x, s)) MeasurableSet.univ,
            Measure.levyItoJumpMeasure_apply 0 N MeasurableSet.univ]
          simp only [zero_apply, zero_add, Set.univ_prod_univ, setLIntegral_univ]
          have hd : ∫⁻ a : X × ℝ≥0, (a.2 : ℝ≥0∞) ∂Measure.dirac (x, s) = s := by
            simpa only [Function.comp_apply] using
              lintegral_dirac' (x, s) (measurable_coe_nnreal_ennreal.comp measurable_snd)
          have hprod_k (k : ι) (hk : k ∈ S) :
              (∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ counts k ∂(N + Measure.dirac (x, s))) =
                ∫⁻ q in A k ×ˢ Set.univ, (q.2 : ℝ≥0∞) ^ counts k ∂N := by
            have hnot : (x, s) ∉ A k ×ˢ Set.univ := fun hmem ↦
              (hA_disj (ne_of_mem_of_not_mem hk hk₀)).le_bot ⟨hmem.1, hx⟩
            have hd2 := lintegral_dirac' (x, s) (((measurable_coe_nnreal_ennreal.comp
                measurable_snd).pow_const (counts k)).indicator
                  ((hA_meas k).prod MeasurableSet.univ))
            dsimp only [Function.comp_apply] at hd2
            rw [← lintegral_indicator ((hA_meas k).prod MeasurableSet.univ),
              lintegral_add_measure, hd2, indicator_of_notMem hnot, add_zero,
              lintegral_indicator ((hA_meas k).prod MeasurableSet.univ)]
          rw [lintegral_add_measure, hd, mul_add, ENNReal.expNeg_add, ENNReal.coe_mul,
            Finset.prod_congr rfl hprod_k]
          ring
        simp_rw [hg_eq, lintegral_const_mul _ hprod_m, ih, indicator_of_mem hx, one_mul]
      · simp [g, indicator_of_notMem (show (x, s) ∉ A k₀ ×ˢ Set.univ from fun h ↦ hx h.1),
          indicator_of_notMem hx]
    have hstep_m : Measurable fun x : X × ℝ≥0 ↦
        (A k₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) x.1 *
          ((x.2 : ℝ≥0∞) ^ counts k₀ * (ENNReal.expNeg ((κ : ℝ≥0∞) * (x.2 : ℝ≥0∞)) : ℝ≥0∞)) :=
      ((measurable_const.indicator (hA_meas k₀)).comp measurable_fst).mul
        ((measurable_pow_expNeg κ (counts k₀)).comp measurable_snd)
    simp_rw [hstep]
    rw [lintegral_mul_const _ hstep_m, lintegral_prod _ hstep_m.aemeasurable,
      show (∫⁻ x, ∫⁻ s, (A k₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * ((s : ℝ≥0∞) ^ counts k₀ *
          (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) ∂τ₀ ∂G₀) =
        G₀ (A k₀) * baseJumpMoment τ₀ κ (counts k₀) by
        simp_rw [lintegral_const_mul _ (measurable_pow_expNeg κ (counts k₀)),
          ← baseJumpMoment_def, lintegral_mul_const _ (measurable_const.indicator (hA_meas k₀)),
          lintegral_indicator_const (hA_meas k₀), one_mul],
      Finset.prod_insert hk₀]
    ring

/-- Any measurable nonnegative real Lévy density `τ` integrating `(1 - exp (-x * κ)) * τ x` on
`(0, ∞)` for some `κ > 0` induces a `σ`-finite `ℝ≥0` Lévy measure. -/
theorem sigmaFinite_realLevyMeasure {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_nn : ∀ x > 0, 0 ≤ τ x) {κ : ℝ} (hκ : 0 < κ)
    (hint : IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * τ x) (Ioi 0)) :
    SigmaFinite ((volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then τ x else 0)).map
      Real.toNNReal) := by
  let τ' : ℝ → ℝ := fun x ↦ if 0 < x then τ x else 0
  have hτ'_m : Measurable τ' := Measurable.ite measurableSet_Ioi hτ_m measurable_const
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (τ' x)
  let τ₀ : Measure ℝ≥0 := μ.map Real.toNNReal
  let S : ℕ → Set ℝ≥0 := fun n ↦ ({0} : Set ℝ≥0) ∪ Ici (((n + 1 : ℝ)⁻¹).toNNReal)
  refine ⟨⟨⟨S, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · have hc_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Ici (((n + 1 : ℝ)⁻¹).toNNReal)) :=
      Set.disjoint_singleton_left.mpr fun hmem ↦ lt_irrefl (0 : ℝ) <|
        hc_pos.trans_le (by simpa [Real.coe_toNNReal _ hc_pos.le] using NNReal.coe_le_coe.mpr hmem)
    have h0 : τ₀ {0} = 0 := by
      rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0),
        show Real.toNNReal ⁻¹' {0} = Iic (0 : ℝ) by ext x; simp,
        withDensity_apply _ measurableSet_Iic]
      exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [τ', not_lt.mpr hx]
    have hden_pos : 0 < 1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hint_fin : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-x * κ)) * τ x) < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun x hx ↦ mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [hx.out]))) (hτ_nn x hx)))]
      exact ENNReal.ofReal_lt_top
    rw [show τ₀ (S n) = τ₀ {0} + τ₀ (Ici (((n + 1 : ℝ)⁻¹).toNNReal)) from
        measure_union hdisj measurableSet_Ici,
      h0, zero_add, Measure.map_apply measurable_real_toNNReal measurableSet_Ici,
      show Real.toNNReal ⁻¹' Ici (((n + 1 : ℝ)⁻¹).toNNReal) = Ici ((n + 1 : ℝ)⁻¹) by
        ext x; simp only [mem_preimage, mem_Ici, ← NNReal.coe_le_coe,
          Real.coe_toNNReal _ hc_pos.le]
        by_cases hx : 0 ≤ x
        · simp [Real.coe_toNNReal _ hx]
        · have hx' : x < 0 := lt_of_not_ge hx
          simp [Real.toNNReal_of_nonpos hx'.le, not_le.mpr (hx'.trans hc_pos), not_le.mpr hc_pos],
      withDensity_apply _ measurableSet_Ici]
    have hbound : ∫⁻ x in Ici ((n + 1 : ℝ)⁻¹), ENNReal.ofReal (τ' x) ≤
        ENNReal.ofReal (1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ))⁻¹ *
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-x * κ)) * τ x) :=
      calc ∫⁻ x in Ici ((n + 1 : ℝ)⁻¹), ENNReal.ofReal (τ' x)
          ≤ ∫⁻ x in Ici ((n + 1 : ℝ)⁻¹), ENNReal.ofReal
              ((1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ))⁻¹ * ((1 - Real.exp (-x * κ)) * τ x)) := by
            refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            have hx0 : 0 < x := lt_of_lt_of_le hc_pos hx
            have h1_ge : 1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ) ≤ 1 - Real.exp (-x * κ) := by
              have hx' : (n + 1 : ℝ)⁻¹ ≤ x := hx
              have hle : -x * κ ≤ -((n + 1 : ℝ)⁻¹) * κ := by nlinarith [hx', hκ]
              linarith [Real.exp_le_exp.mpr hle]
            calc τ' x = (1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ))⁻¹ *
                  ((1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ)) * τ x) := by
                  dsimp only [τ']; split_ifs; rw [inv_mul_cancel_left₀ hden_pos.ne']
              _ ≤ (1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ))⁻¹ * ((1 - Real.exp (-x * κ)) * τ x) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h1_ge (hτ_nn x hx0)) (inv_nonneg.mpr hden_pos.le)
        _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal
              ((1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ))⁻¹ * ((1 - Real.exp (-x * κ)) * τ x)) :=
            lintegral_mono_set (Ici_subset_Ioi.mpr hc_pos)
        _ = ENNReal.ofReal (1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ))⁻¹ *
              ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-x * κ)) * τ x) := by
            simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
            exact lintegral_const_mul _ (by fun_prop)
    exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top
      (ENNReal.ofReal_lt_top (r := (1 - Real.exp (-((n + 1 : ℝ)⁻¹) * κ))⁻¹)) hint_fin)
  · ext s; simp only [mem_iUnion, mem_univ, iff_true, S, mem_union, mem_singleton_iff, mem_Ici]
    rcases eq_or_ne s 0 with rfl | hs0
    · exact ⟨0, Or.inl rfl⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0))
      refine ⟨n, Or.inr ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      simpa [one_div] using hn.le

private lemma lintegral_pow_expNeg_pushRealToNNReal_mg {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_zero : ∀ x ≤ 0, τ x = 0) (hτ_nn : ∀ x > 0, 0 ≤ τ x) (κ : ℝ≥0) (m : ℕ) :
    ∫⁻ t, (t : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞)
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) =
      ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ m * Real.exp (-v * (κ : ℝ)) * τ v) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (τ x)
  have hae_pos : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) := by
    rw [ae_iff, show {x : ℝ | ¬x ∈ Ioi 0} = Iic 0 by ext; simp,
      withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hτ_zero x hx]
  rw [lintegral_map (measurable_pow_expNeg κ m) measurable_real_toNNReal]
  change ∫⁻ a, _ ∂μ = _
  rw [← Measure.restrict_eq_self_of_ae_mem hae_pos,
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [show ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ^ m = ENNReal.ofReal (x ^ m) by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal x hx.le, ← ENNReal.ofReal_pow hx.le],
        show (ENNReal.expNeg ((κ : ℝ≥0∞) * ((x.toNNReal : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) =
          ENNReal.ofReal (Real.exp (-x * (κ : ℝ))) by
          rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul,
            Real.coe_toNNReal x hx.le]; congr 2; ring,
        ← ENNReal.ofReal_mul (pow_nonneg hx.le m)]]
  dsimp only [μ]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hτ_m.ennreal_ofReal (by fun_prop)
      measurableSet_Ioi]
  exact setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
    simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hτ_nn v hv), mul_comm]

/-- **Corollary 3.2(i) Mecke atom-partition ECPF identity** (``, Equation
`(3.13)` ``): for pairwise-disjoint measurable cluster sets `A k`, the
Mecke expectation under the CRM Poisson point process `N ~ (G₀ × τ₀).poissonLaw` of
`(∏ j, ψ_j^{d_j} / d_j!) * exp(-κ B₀(X)) * ∏ k, ∫_{A_k × ℝ≥0} s^{n_k} dN(x, s)` equals the
multi-group ECPF measure evaluated on `∏ k, G0_bar (A k)`. -/
theorem multiGroupECPF_mecke_eq {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0) (n : Fin J → Fin r → ℕ)
    {τ : ℝ → ℝ} (hτ_m : Measurable τ) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    (ψ : Fin J → ℝ≥0) (hψ : ∑ j, ψ j ≠ 0)
    (hint_mom : ∀ k, IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * τ x)
    (A : Fin r → Set X) (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Disjoint on A)) :
    let κ : ℝ := ∑ j, (ψ j : ℝ)
    let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let hκ_pos : 0 < κ := by dsimp [κ]; exact_mod_cast (pos_iff_ne_zero.mpr hψ)
    let hint_pos : IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * τ x) (Ioi 0) := by
      by_contra hnot; rw [integral_undef hnot] at hpos; exact lt_irrefl 0 hpos
    let τ₀ : Measure ℝ≥0 :=
      (volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then τ x else 0)).map Real.toNNReal
    let _ : SigmaFinite τ₀ := sigmaFinite_realLevyMeasure hτ_m hτ_nn hκ_pos hint_pos
    ENNReal.ofReal (∏ j : Fin J, (ψ j : ℝ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ)) *
        ∫⁻ N : Measure (X × ℝ≥0),
          (ENNReal.expNeg (((∑ j, ψ j : ℝ≥0) : ℝ≥0∞) *
              (Measure.levyItoJumpMeasure 0 N) Set.univ) : ℝ≥0∞) *
            (∏ k : Fin r, ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ (∑ j, n j k) ∂N)
          ∂(G₀.prod τ₀).poissonLaw =
      ((ENNReal.ofReal ((((∑ k, ∑ j, n j k).factorial : ℝ) *
          ∏ j : Fin J, (((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ))) *
          ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ)) • Measure.pi (fun _ : Fin r ↦ G0_bar))
        (Set.univ.pi A) := by
  intro κ γ₀ G0_bar hκ_pos hint_pos τ₀ _
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  let τ' : ℝ → ℝ := fun x ↦ if 0 < x then τ x else 0
  have hτ'_m : Measurable τ' := Measurable.ite measurableSet_Ioi hτ_m measurable_const
  have hτ'_zero : ∀ x ≤ 0, τ' x = 0 := fun x hx ↦ by simp [τ', not_lt.mpr hx]
  have hτ'_nn : ∀ x > 0, 0 ≤ τ' x := fun x hx ↦ by simpa [τ', hx] using hτ_nn x hx
  set κNN : ℝ≥0 := ∑ j, ψ j
  have hκ_eq : (κNN : ℝ) = κ := NNReal.coe_sum _ _
  have hrate_eq : mtpTotalRate τ₀ κNN =
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x) :=
    (mtpTotalRate_pushRealToNNReal hτ'_m hτ'_zero hτ'_nn κNN
      (hint_pos.congr_fun (fun x hx ↦ by simp [τ', hx.out, hκ_eq]) measurableSet_Ioi)).trans
      (congrArg ENNReal.ofReal (setIntegral_congr_fun measurableSet_Ioi
        fun x hx ↦ by simp [τ', hx.out, hκ_eq]))
  have hmom_eq (k : Fin r) : baseJumpMoment τ₀ κNN (∑ j, n j k) =
      ENNReal.ofReal (κ ^ (∑ j, n j k))⁻¹ * ENNReal.ofReal (ecpfWeight τ κ (∑ j, n j k)) := by
    have huniv := lintegral_pow_expNeg_pushRealToNNReal_mg hτ'_m hτ'_zero hτ'_nn κNN (∑ j, n j k)
    rw [baseJumpMoment_def, huniv,
      show (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal
          (v ^ (∑ j, n j k) * Real.exp (-v * (κNN : ℝ)) * τ' v)) =
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (∑ j, n j k) * Real.exp (-v * κ) * τ v) from
        setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by simp [τ', hv.out, hκ_eq],
      ← ofReal_integral_eq_lintegral_ofReal (hint_mom k) ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun v hv ↦ mul_nonneg (mul_nonneg (pow_nonneg hv.out.le _)
          (Real.exp_nonneg _)) (hτ_nn v hv))),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hκ_pos.le _))]
    congr 1; rw [ecpfWeight_def, show ∫ v in Ioi (0 : ℝ), κ ^ (∑ j, n j k) * v ^ (∑ j, n j k) *
        Real.exp (-v * κ) * τ v =
        κ ^ (∑ j, n j k) * ∫ v in Ioi (0 : ℝ), v ^ (∑ j, n j k) * Real.exp (-v * κ) * τ v by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring,
      inv_mul_cancel_left₀ (pow_ne_zero _ hκ_pos.ne')]
  have hexp_eq : (ENNReal.expNeg (G₀ Set.univ * mtpTotalRate τ₀ κNN) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)) := by
    rw [hrate_eq, ← ENNReal.ofReal_toReal (measure_ne_top G₀ Set.univ),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    change (ENNReal.expNeg (((γ₀ * _).toNNReal : ℝ≥0) : ℝ≥0∞) : ℝ≥0∞) = _
    rw [ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal,
      Real.coe_toNNReal _ (mul_nonneg ENNReal.toReal_nonneg hpos.le)]
    congr 2; ring
  have hG₀_bar : (∏ k : Fin r, G₀ (A k)) =
      ENNReal.ofReal (γ₀ ^ r) * (Measure.pi fun _ : Fin r ↦ G0_bar) (Set.univ.pi A) := by
    rw [Measure.pi_pi]
    have hpt (k : Fin r) : G₀ (A k) = ENNReal.ofReal γ₀ * G0_bar (A k) := by
      rw [ENNReal.ofReal_toReal (measure_ne_top G₀ Set.univ)]
      simp only [G0_bar, smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hG₀ (measure_ne_top G₀ Set.univ), one_mul]
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  have hew_nn (k : Fin r) : 0 ≤ ecpfWeight τ κ (∑ j, n j k) := by
    rw [ecpfWeight_def]; exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hκ_pos.le _) (pow_nonneg hx.out.le _))
        (Real.exp_nonneg _)) (hτ_nn x hx)
  have hκ_prod : (∏ k : Fin r, ENNReal.ofReal (κ ^ (∑ j, n j k))⁻¹) =
      ENNReal.ofReal (κ ^ (∑ k : Fin r, ∑ j : Fin J, n j k))⁻¹ := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ inv_nonneg.mpr (pow_nonneg hκ_pos.le _)]
    congr 1; simp_rw [← inv_pow, Finset.prod_pow_eq_pow_sum]
  rw [lintegral_mecke_prod_pow_expNeg G₀ τ₀ κNN A hA_meas hA_disj (fun k ↦ ∑ j, n j k) Finset.univ,
    hexp_eq]
  simp_rw [hmom_eq, Finset.prod_mul_distrib]
  rw [hG₀_bar, hκ_prod, ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hew_nn k, smul_apply, smul_eq_mul,
    show ENNReal.ofReal (∏ j : Fin J, (ψ j : ℝ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ)) *
        (ENNReal.ofReal (Real.exp (-γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)) *
          ((ENNReal.ofReal (γ₀ ^ r) * (Measure.pi fun _ : Fin r ↦ G0_bar) (Set.univ.pi A)) *
            (ENNReal.ofReal (κ ^ (∑ k : Fin r, ∑ j : Fin J, n j k))⁻¹ *
              ENNReal.ofReal (∏ k : Fin r, ecpfWeight τ κ (∑ j, n j k))))) =
      (ENNReal.ofReal (∏ j : Fin J, (ψ j : ℝ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ)) *
        ENNReal.ofReal (Real.exp (-γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)) *
        ENNReal.ofReal (γ₀ ^ r) * ENNReal.ofReal (κ ^ (∑ k : Fin r, ∑ j : Fin J, n j k))⁻¹ *
        ENNReal.ofReal (∏ k : Fin r, ecpfWeight τ κ (∑ j, n j k))) *
        (Measure.pi fun _ : Fin r ↦ G0_bar) (Set.univ.pi A) by ring,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg ENNReal.toReal_nonneg r)),
    ← ENNReal.ofReal_mul (mul_nonneg
      (mul_nonneg (by positivity) (pow_nonneg ENNReal.toReal_nonneg r))
      (inv_nonneg.mpr (pow_nonneg hκ_pos.le _)))]
  congr 2; rw [ecpf_def]
  have hdiv : ∏ j : Fin J, ((ψ j : ℝ) / κ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ) =
      (∏ j : Fin J, (ψ j : ℝ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ)) *
        (κ ^ (∑ j : Fin J, ∑ k : Fin r, n j k))⁻¹ := by
    simp_rw [div_pow, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Finset.prod_pow_eq_pow_sum]; ring
  have hsum_comm : ∑ k : Fin r, ∑ j : Fin J, n j k = ∑ j : Fin J, ∑ k : Fin r, n j k :=
    Finset.sum_comm
  have hNfac : ((∑ k : Fin r, ∑ j : Fin J, n j k).factorial : ℝ) ≠ 0 := by positivity
  have hcomm : (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(x * κ))) * τ x) =
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(κ * x))) * τ x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_comm x κ]
  rw [hdiv, hsum_comm]; field_simp [hNfac]
  rw [hcomm]; ring

/-- **Corollary 3.2(i)+(ii) combined Mecke & ordered-cluster identity**: the Mecke atom-partition
expectation equals `((r! * ∏ k, ∏ j, n_{j,k}!) / ∏ j, d_j!)` times the ordered cluster law
evaluated on `Set.univ.pi A`. -/
theorem multiGroupECPF_mecke_eq_mul_ordered_cluster {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (n : Fin J → Fin r → ℕ) (hcounts : ∀ k, 1 ≤ ∑ j, n j k)
    {τ : ℝ → ℝ} (hτ_m : Measurable τ) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    (ψ : Fin J → ℝ≥0) (hψ : ∑ j, ψ j ≠ 0)
    (hint_mom : ∀ k, IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * τ x)
    (A : Fin r → Set X) (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Disjoint on A)) :
    let κ : ℝ := ∑ j, (ψ j : ℝ)
    let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x).toNNReal
    let hκ_pos : 0 < κ := by dsimp [κ]; exact_mod_cast (pos_iff_ne_zero.mpr hψ)
    let hint_pos : IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * τ x) (Ioi 0) := by
      by_contra hnot; rw [integral_undef hnot] at hpos; exact lt_irrefl 0 hpos
    let τ₀ : Measure ℝ≥0 :=
      (volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then τ x else 0)).map Real.toNNReal
    let _ : SigmaFinite τ₀ := sigmaFinite_realLevyMeasure hτ_m hτ_nn hκ_pos hint_pos
    ENNReal.ofReal (∏ j : Fin J, (ψ j : ℝ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ)) *
        ∫⁻ N : Measure (X × ℝ≥0),
          (ENNReal.expNeg (((∑ j, ψ j : ℝ≥0) : ℝ≥0∞) *
              (Measure.levyItoJumpMeasure 0 N) Set.univ) : ℝ≥0∞) *
            (∏ k : Fin r, ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ (∑ j, n j k) ∂N)
          ∂(G₀.prod τ₀).poissonLaw =
      (ENNReal.ofReal (((r.factorial : ℝ) * ∏ k : Fin r, ∏ j : Fin J, ((n j k).factorial : ℝ)) /
          ∏ j : Fin J, ((∑ k, n j k).factorial : ℝ)) •
        ((poissonMeasure rate {r} *
          ∏ k : Fin r, mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j k}) •
          Measure.pi (fun _ : Fin r ↦ G0_bar))) (Set.univ.pi A) := by
  intro κ γ₀ G0_bar rate hκ_pos hint_pos τ₀ _
  rw [multiGroupECPF_mecke_eq G₀ hG₀ n hτ_m hτ_nn ψ hψ hint_mom hpos A hA_meas hA_disj,
    multiGroupECPF_eq_mul_ordered_cluster G₀ hG₀ n hcounts hτ_m hτ_nn ψ hψ hint_mom hpos]

end Papers.arxiv_2103_11407
