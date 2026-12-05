module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.PoissonSharing
public import TauCeti.Probability.Distributions.Gamma.Poisson

import TauCeti.Geometry.Convex.ConvexSpace.NNReal
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Hierarchical Poisson IBP, Mixed Poisson Laws, and Gamma--Negative Binomial Count Matrices

Hierarchical Poisson IBP representations given `\mu_1, \dots, \mu_J, B_0` and given `B_0`,
infinitely divisible multivariate mixed Poisson distributions, uniform Multinomial conditioning,
and the Gamma subordinator / Negative Binomial random count matrix specialization of Section 2.5.

## Main declarations

- Conditional Poisson IBP given `\mu_j` and sum process:
  `laplaceFunctional_ibpLaw_poisson`, `map_sum_ibpLaw_poisson`,
  `ibpLaw_fixedAtomMeasure_poisson_given_crm`.
- Mixed Poisson laws and hierarchical Poisson IBP given `B_0` (Proposition 2.3):
  `mixedPiPoissonMeasure`, `atomIBPLaw_poisson_eq_mixedPiPoissonMeasure`,
  `ibpLaw_fixedAtomMeasure_poisson_eq`, `hibpGroupKernel_fixedAtomMeasure_poisson_eq`,
  `map_sum_ibpLaw_fixedAtomMeasure_poisson_eq`, `restrict_mixedPiPoissonMeasure_uniform`,
  `cond_mixedPiPoissonMeasure_uniform`, `mixedPiPoissonMeasure_singleton_eq`,
  `mixedPiPoissonMeasure_real_singleton_eq`, `pi_mixedPoissonMeasure_singleton_eq`,
  `pi_mixedPoissonMeasure_real_singleton_eq`.
- Gamma subordinator and Negative Binomial count-matrix specialization (Section 2.5.1):
  `subordinatorLawNNReal_gammaLevyMeasureNNReal`,
  `subordinatorLaw_gammaLevyMeasureNNReal_map_toReal`,
  `mixedPoissonMeasure_gammaSubordinator_eq_negativeBinomial`,
  `map_sum_ibpLaw_fixedAtomMeasure_poisson_gamma_eq`,
  `map_sum_hibpGroupKernel_fixedAtomMeasure_poisson_gamma_eq`.

## Source correspondence

Formalizes Section 2.5 (Proposition ``, ``,
``, ``) and Section 2.5.1 ("Connection to priors
for random count matrices") of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`).

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

section HierarchicalPoissonIBP
variable {X : Type*} [MeasurableSpace X]

/-- **Joint Laplace functional of the Poisson IBP** `ibpLaw B ν (poissonMarkKernel r) M`. -/
theorem laplaceFunctional_ibpLaw_poisson (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (r : ℝ≥0) (M : ℕ)
    {f : Fin M → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ Z, (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞)
        ∂ibpLaw B ν (poissonMarkKernel r) M =
      (ENNReal.expNeg (∫⁻ x, ∫⁻ s,
        (1 - (ENNReal.expNeg ((s : ℝ≥0∞) *
          ((r : ℝ≥0∞) * ∑ i, (1 - (ENNReal.expNeg (f i x) : ℝ≥0∞)))) : ℝ≥0∞))
        ∂ν ∂B) : ℝ≥0∞) := by
  rw [laplaceFunctional_ibpLaw B ν (poissonMarkKernel r) M hf]
  congr 2; refine lintegral_congr fun x ↦ lintegral_congr fun s ↦ ?_; congr 1
  simp_rw [poissonMarkKernel_apply, lintegral_poissonMark_expNeg]
  rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Summing the `M` customer processes of `ibpLaw B ν (poissonMarkKernel r) M` produces a single
Poisson IBP random measure with scaled rate `M * r`. -/
theorem map_sum_ibpLaw_poisson (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (r : ℝ≥0) (M : ℕ) :
    (ibpLaw B ν (poissonMarkKernel r) M).map (fun Z ↦ ∑ i, Z i) =
      (ibpLaw B ν (poissonMarkKernel ((M : ℝ≥0) * r)) 1).map (fun W ↦ W 0) := by
  have hmSum : Measurable fun Z : Fin M → Measure X ↦ ∑ i, Z i :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  refine Measure.map_eq_of_laplaceFunctional_eq hmSum.aemeasurable
    (measurable_pi_apply (0 : Fin 1)).aemeasurable fun f hf ↦ ?_
  have hL : (ibpLaw B ν (poissonMarkKernel r) M).laplaceFunctional (fun Z ↦ ∑ i, Z i) f =
      ∫⁻ Z, (ENNReal.expNeg (∑ i, ∫⁻ x, f x ∂Z i) : ℝ≥0∞)
        ∂ibpLaw B ν (poissonMarkKernel r) M := by
    simp only [Measure.laplaceFunctional_def, lintegral_finsetSum_measure]
  have hR : (ibpLaw B ν (poissonMarkKernel ((M : ℝ≥0) * r)) 1).laplaceFunctional
        (fun W ↦ W 0) f =
      ∫⁻ W, (ENNReal.expNeg (∑ i : Fin 1, ∫⁻ x, f x ∂W i) : ℝ≥0∞)
        ∂ibpLaw B ν (poissonMarkKernel ((M : ℝ≥0) * r)) 1 := by
    simp only [Measure.laplaceFunctional_def, Fin.sum_univ_one]
  rw [hL, hR, laplaceFunctional_ibpLaw_poisson B ν r M (fun _ ↦ hf),
    laplaceFunctional_ibpLaw_poisson B ν ((M : ℝ≥0) * r) 1 (fun _ ↦ hf)]
  congr 2; refine lintegral_congr fun x ↦ lintegral_congr fun s ↦ ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.coe_mul, ENNReal.coe_natCast]; ring_nf

/-- **Proposition 2.3 (conditional representation given `\mu_j = ∑_k s_{j,k} δ_{ω_{j,k}}`)**:
given an atomic realization `\mu_j = fixedAtomMeasure ω s` with
`[SigmaFinite (fixedAtomMeasure ω s)]`, `M` independent `Poisson(r • \mu_j)` random measures
`i ↦ (r • \mu_j).poissonLaw` equal `i ↦ ∑_k P_k^{(i)}(r * s_k) δ_{ω_k}` and their sum equals
`∑_k P_k(M * r * s_k) δ_{ω_k}`. -/
theorem ibpLaw_fixedAtomMeasure_poisson_given_crm {ι : Type*} [Countable ι]
    (ω : ι → X) (s : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure ω s)] (r : ℝ≥0) (M : ℕ) :
    (Measure.pi fun _ : Fin M ↦ (r • fixedAtomMeasure ω s).poissonLaw) =
      (Measure.pi fun _ : Fin M ↦ fixedAtomLawENNReal ω
        (fun k ↦ (poissonMeasure (r * s k)).map (Nat.cast : ℕ → ℝ≥0∞))) ∧
    (Measure.pi fun _ : Fin M ↦ (r • fixedAtomMeasure ω s).poissonLaw).map (fun Z ↦ ∑ i, Z i) =
      fixedAtomLawENNReal ω
        (fun k ↦ (poissonMeasure (((M : ℝ≥0) * r) * s k)).map (Nat.cast : ℕ → ℝ≥0∞)) := by
  refine ⟨?_, ?_⟩
  · congr 1; funext _; exact poissonLaw_fixedAtomMeasure ω s r
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      poissonLaw_sum_superposition_fixedAtomMeasure ω s (fun _ : Fin M ↦ r)

/-- Multivariate mixed Poisson law on `Fin M → ℕ` with common random scale `σ ~ ρ` and coordinate
rate multipliers `r : Fin M → ℝ≥0`. -/
def mixedPiPoissonMeasure {M : ℕ} (ρ : Measure ℝ≥0) (r : Fin M → ℝ≥0) : Measure (Fin M → ℕ) :=
  ρ.bind fun σ ↦ Measure.pi fun i ↦ poissonMeasure (r i * σ)

/-- Defining equation for `mixedPiPoissonMeasure`. -/
theorem mixedPiPoissonMeasure_def {M : ℕ} (ρ : Measure ℝ≥0) (r : Fin M → ℝ≥0) :
    mixedPiPoissonMeasure ρ r = ρ.bind fun σ ↦ Measure.pi fun i ↦ poissonMeasure (r i * σ) := (rfl)

/-- `mixedPiPoissonMeasure ρ r` is a probability measure whenever `ρ` is. -/
instance isProbabilityMeasure_mixedPiPoissonMeasure {M : ℕ} (ρ : Measure ℝ≥0)
    [IsProbabilityMeasure ρ] (r : Fin M → ℝ≥0) :
    IsProbabilityMeasure (mixedPiPoissonMeasure ρ r) := by
  have hm : Measurable fun σ : ℝ≥0 ↦ Measure.pi fun i : Fin M ↦ poissonMeasure (r i * σ) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun i ↦ measurable_const.mul measurable_id)
  exact isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)

/-- **Per-atom mixed Poisson representation** (Proposition 2.3(i)): under Lévy integrability
`∫⁻ s, (1 - exp (-s)) ∂ν < ∞`, `atomIBPLaw ν (poissonMarkKernel r) M t` equals the `ℝ≥0∞`-embedded
multivariate mixed Poisson law with mixing measure `subordinatorLawNNReal ν t`. -/
theorem atomIBPLaw_poisson_eq_mixedPiPoissonMeasure (ν : Measure ℝ≥0) [SigmaFinite ν]
    (hν : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν < ∞)
    (r : ℝ≥0) (M : ℕ) (t : ℝ≥0) :
    atomIBPLaw ν (poissonMarkKernel r) M t =
      (mixedPiPoissonMeasure (subordinatorLawNNReal ν t) (fun _ : Fin M ↦ r)).map
        (fun (k : Fin M → ℕ) (i : Fin M) ↦ (k i : ℝ≥0∞)) := by
  let _ : IsProbabilityMeasure
      ((mixedPiPoissonMeasure (subordinatorLawNNReal ν t) (fun _ : Fin M ↦ r)).map
        (fun (k : Fin M → ℕ) (i : Fin M) ↦ (k i : ℝ≥0∞))) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n ↦ ?_
  have hprod_eq (v : Fin M → ℝ≥0∞) : ∏ i, EReal.exp (-(v i : EReal)) ^ n i =
      (ENNReal.expNeg (∑ i, v i * (n i : ℝ≥0∞)) : ℝ≥0∞) := by
    simp only [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd, ENNReal.expNeg_mul_natCast,
      ENNReal.coe_pow, ENNReal.coe_expNeg]
  simp_rw [hprod_eq]
  rw [laplace_atomIBPLaw, lintegral_map (by fun_prop) Measurable.of_discrete,
    mixedPiPoissonMeasure_def]
  have hmKern : Measurable fun σ : ℝ≥0 ↦ Measure.pi fun _ : Fin M ↦ poissonMeasure (r * σ) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun _ ↦ measurable_const.mul measurable_id)
  rw [Measure.lintegral_bind hmKern.aemeasurable Measurable.of_discrete.aemeasurable]
  have hinner (σ : ℝ≥0) :
      ∫⁻ k : Fin M → ℕ, (ENNReal.expNeg (∑ i, (k i : ℝ≥0∞) * (n i : ℝ≥0∞)) : ℝ≥0∞)
          ∂Measure.pi (fun _ : Fin M ↦ poissonMeasure (r * σ)) =
        (ENNReal.expNeg (((r : ℝ≥0∞) * ∑ i, (1 - (ENNReal.expNeg (n i) : ℝ≥0∞))) *
          (σ : ℝ≥0∞)) : ℝ≥0∞) := by
    have hpt (k : Fin M → ℕ) : (ENNReal.expNeg (∑ i, (k i : ℝ≥0∞) * (n i : ℝ≥0∞)) : ℝ≥0∞) =
        ∏ i, (ENNReal.expNeg ((n i : ℝ≥0∞) * (k i : ℝ≥0∞)) : ℝ≥0∞) := by
      simp only [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
    simp_rw [hpt]
    rw [lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ poissonMeasure (r * σ))
      (g := fun i (m : ℕ) ↦ (ENNReal.expNeg ((n i : ℝ≥0∞) * (m : ℝ≥0∞)) : ℝ≥0∞))
      fun _ ↦ Measurable.of_discrete]
    simp_rw [lintegral_expNeg_mul_natCast_poissonMeasure]
    rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.mul_sum, ENNReal.coe_mul]
    congr 2; ring
  simp_rw [hinner]; rw [laplace_subordinatorLawNNReal ν t hν]
  congr 3; refine lintegral_congr fun s ↦ ?_; congr 1
  simp_rw [poissonMarkKernel_apply, lintegral_poissonMark_expNeg]
  rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Hierarchical Poisson IBP mixed-Poisson representation** (Proposition 2.3): for atomic
`σ`-finite `B₀ = ∑' k, τ_k δ_{Y_k}` and Lévy-integrable `ν`, `ibpLaw B₀ ν (poissonMarkKernel r) M`
equals the law of `i ↦ ∑' k, P_k^{(i)} δ_{Y_k}` with independent mixed Poisson vectors `P_k`. -/
theorem ibpLaw_fixedAtomMeasure_poisson_eq {ι : Type*} [Countable ι]
    (ν : Measure ℝ≥0) [SigmaFinite ν]
    (hν : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν < ∞)
    (r : ℝ≥0) (M : ℕ) (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)] :
    ibpLaw (fixedAtomMeasure Y τ) ν (poissonMarkKernel r) M =
      (Measure.infinitePi fun k ↦
          mixedPiPoissonMeasure (subordinatorLawNNReal ν (τ k)) (fun _ ↦ r)).map
        (fun P i ↦ fixedAtomMeasureENNReal Y (fun k ↦ (P k i : ℝ≥0∞))) := by
  rw [ibpLaw_fixedAtomMeasure_eq_sum_atoms ν (poissonMarkKernel r) M Y τ]
  simp_rw [atomIBPLaw_poisson_eq_mixedPiPoissonMeasure ν hν r M]
  have hmPhi : Measurable fun (A : ι → Fin M → ℝ≥0∞) (i : Fin M) ↦
      fixedAtomMeasureENNReal Y (fun k ↦ A k i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_fixedAtomMeasureENNReal Y).comp
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply i).comp (measurable_pi_apply k))
  have hmCast : Measurable fun (P : ι → Fin M → ℕ) (k : ι) (i : Fin M) ↦ (P k i : ℝ≥0∞) :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := fun (p : Fin M → ℕ) (i : Fin M) ↦ (p i : ℝ≥0∞))).comp
        (measurable_pi_apply k)
  rw [← Measure.infinitePi_map_pi
      (fun k ↦ mixedPiPoissonMeasure (subordinatorLawNNReal ν (τ k)) (fun _ ↦ r))
      (f := fun _ (p : Fin M → ℕ) (i : Fin M) ↦ (p i : ℝ≥0∞)) (fun _ ↦ Measurable.of_discrete),
    Measure.map_map hmPhi hmCast]; rfl

/-- **Multi-group Hierarchical Poisson IBP given `B₀`** (Proposition 2.3 Equation `FullPoissHIBP`
across `j ∈ [J]`): for finite atomic `B₀ = fixedAtomMeasure Y τ`, `hibpGroupKernel` with
`poissonMarkKernel (r j)` factors into `J` independent mixed-Poisson fixed-atom processes. -/
theorem hibpGroupKernel_fixedAtomMeasure_poisson_eq {ι : Type*} [Countable ι] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (hν : ∀ j, ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν j < ∞)
    (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (Y : ι → X) (τ : ι → ℝ≥0) [IsFiniteMeasure (fixedAtomMeasure Y τ)] :
    hibpGroupKernel ν (fun j ↦ poissonMarkKernel (r j)) M (fixedAtomMeasure Y τ) =
      Measure.pi (α := fun j : Fin J ↦ Fin (M j) → Measure X) fun j ↦
        (Measure.infinitePi fun k ↦
            mixedPiPoissonMeasure (subordinatorLawNNReal (ν j) (τ k))
              (fun _ : Fin (M j) ↦ r j)).map
          (fun (P : ι → Fin (M j) → ℕ) (i : Fin (M j)) ↦
            fixedAtomMeasureENNReal Y (fun k ↦ (P k i : ℝ≥0∞))) := by
  rw [hibpGroupKernel_apply_of_isFiniteMeasure]
  congr 1; funext j
  exact ibpLaw_fixedAtomMeasure_poisson_eq (ν j) (hν j) (r j) (M j) Y τ

/-- Sum process of the atomic hierarchical Poisson IBP: summing across the `M` customers produces
the fixed-atom random measure with independent `mixedPoissonMeasure` atom counts of rate
`M * r * σ_k`. -/
theorem map_sum_ibpLaw_fixedAtomMeasure_poisson_eq {ι : Type*} [Countable ι]
    (ν : Measure ℝ≥0) [SigmaFinite ν]
    (hν : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν < ∞)
    (r : ℝ≥0) (M : ℕ) (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)] :
    (ibpLaw (fixedAtomMeasure Y τ) ν (poissonMarkKernel r) M).map (fun Z ↦ ∑ i, Z i) =
      fixedAtomLawENNReal Y (fun k ↦
        (mixedPoissonMeasure ((subordinatorLawNNReal ν (τ k)).map
          (fun σ ↦ (M : ℝ≥0) * r * σ))).map (Nat.cast : ℕ → ℝ≥0∞)) := by
  rw [map_sum_ibpLaw_poisson, ibpLaw_fixedAtomMeasure_poisson_eq ν hν ((M : ℝ≥0) * r) 1 Y τ]
  have hmPhi : Measurable fun (P : ι → Fin 1 → ℕ) (i : Fin 1) ↦
      fixedAtomMeasureENNReal Y (fun k ↦ (P k i : ℝ≥0∞)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_fixedAtomMeasureENNReal Y).comp
      (measurable_pi_iff.mpr fun k ↦
        Measurable.of_discrete.comp ((measurable_pi_apply i).comp (measurable_pi_apply k)))
  have hmScale : Measurable fun σ : ℝ≥0 ↦ (M : ℝ≥0) * r * σ := measurable_const.mul measurable_id
  have hmPi : Measurable fun σ : ℝ≥0 ↦
      Measure.pi fun _ : Fin 1 ↦ poissonMeasure ((M : ℝ≥0) * r * σ) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp (Measurable.of_eval fun _ ↦ hmScale)
  have hmPois : Measurable fun σ : ℝ≥0 ↦ poissonMeasure ((M : ℝ≥0) * r * σ) :=
    TauCeti.Probability.measurable_poissonMeasure.comp hmScale
  rw [Measure.map_map (measurable_pi_apply (0 : Fin 1)) hmPhi, fixedAtomLawENNReal_def]
  have hcoord (k : ι) :
      (mixedPiPoissonMeasure (subordinatorLawNNReal ν (τ k)) (fun _ : Fin 1 ↦ (M : ℝ≥0) * r)).map
          (fun p : Fin 1 → ℕ ↦ (p 0 : ℝ≥0∞)) =
        (mixedPoissonMeasure ((subordinatorLawNNReal ν (τ k)).map
          (fun σ ↦ (M : ℝ≥0) * r * σ))).map (Nat.cast : ℕ → ℝ≥0∞) := by
    rw [mixedPiPoissonMeasure_def, mixedPoissonMeasure_def,
      Measure.bind_map hmScale.aemeasurable
        TauCeti.Probability.measurable_poissonMeasure.aemeasurable,
      Measure.map_bind hmPi.aemeasurable Measurable.of_discrete.aemeasurable,
      Measure.map_bind hmPois.aemeasurable Measurable.of_discrete.aemeasurable]
    congr 1; funext σ
    have hev : (Measure.pi fun _ : Fin 1 ↦ poissonMeasure ((M : ℝ≥0) * r * σ)).map
        (fun p : Fin 1 → ℕ ↦ p 0) = poissonMeasure ((M : ℝ≥0) * r * σ) :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ poissonMeasure ((M : ℝ≥0) * r * σ)) 0).map_eq
    have hcomp : (fun p : Fin 1 → ℕ ↦ (p 0 : ℝ≥0∞)) =
        (Nat.cast : ℕ → ℝ≥0∞) ∘ (fun p : Fin 1 → ℕ ↦ p 0) := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete
      (f := fun p : Fin 1 → ℕ ↦ p 0) (measurable_pi_apply (0 : Fin 1)), hev]
  simp_rw [← hcoord]
  have hmCast : Measurable fun (P : ι → Fin 1 → ℕ) (k : ι) ↦ (P k 0 : ℝ≥0∞) :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := fun p : Fin 1 → ℕ ↦ (p 0 : ℝ≥0∞))).comp (measurable_pi_apply k)
  rw [← Measure.infinitePi_map_pi
      (fun k ↦ mixedPiPoissonMeasure (subordinatorLawNNReal ν (τ k))
        (fun _ : Fin 1 ↦ (M : ℝ≥0) * r))
      (f := fun _ (p : Fin 1 → ℕ) ↦ (p 0 : ℝ≥0∞)) (fun _ ↦ Measurable.of_discrete),
    Measure.map_map (measurable_fixedAtomMeasureENNReal Y) hmCast]; rfl

/-- Unconditional restriction of an equal-rate mixed Poisson law to `{k | ∑ i, k i = n}` factors
as the mixed-Poisson total probability times `multinomialMeasure n (uniformSimplex M)`. -/
theorem restrict_mixedPiPoissonMeasure_uniform {M : ℕ} [NeZero M]
    (ρ : Measure ℝ≥0) (r : ℝ≥0) (n : ℕ) :
    (mixedPiPoissonMeasure ρ (fun _ : Fin M ↦ r)).restrict {k | ∑ i, k i = n} =
      mixedPoissonMeasure (ρ.map fun σ ↦ (M : ℝ≥0) * r * σ) {n} •
        multinomialMeasure n (uniformSimplex M) := by
  have hmScale : Measurable fun σ : ℝ≥0 ↦ (M : ℝ≥0) * r * σ := measurable_const.mul measurable_id
  have hmPois : Measurable fun σ : ℝ≥0 ↦ poissonMeasure ((M : ℝ≥0) * r * σ) :=
    TauCeti.Probability.measurable_poissonMeasure.comp hmScale
  have hmKern : Measurable fun σ : ℝ≥0 ↦ Measure.pi fun _ : Fin M ↦ poissonMeasure (r * σ) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun _ ↦ measurable_const.mul measurable_id)
  have hrate (σ : ℝ≥0) (i : Fin M) :
      ((M : ℝ≥0) * r * σ) * (uniformSimplex M).weights i = r * σ := by
    have hM : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [uniformSimplex_weights_apply]
    calc ((M : ℝ≥0) * r * σ) * (M : ℝ≥0)⁻¹ = ((M : ℝ≥0) * (M : ℝ≥0)⁻¹) * (r * σ) := by ring
      _ = r * σ := by rw [mul_inv_cancel₀ hM, one_mul]
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.restrict_apply (measurableSet_singleton k), smul_apply, smul_eq_mul,
    mixedPiPoissonMeasure_def, mixedPoissonMeasure_def,
    Measure.bind_map hmScale.aemeasurable
      TauCeti.Probability.measurable_poissonMeasure.aemeasurable,
    Measure.bind_apply (measurableSet_singleton n) hmPois.aemeasurable]
  by_cases hk : ∑ i, k i = n
  · rw [Set.singleton_inter_of_mem (s := {l : Fin M → ℕ | ∑ i, l i = n}) hk,
      Measure.bind_apply (measurableSet_singleton k) hmKern.aemeasurable]
    have hpt (σ : ℝ≥0) : (Measure.pi fun _ : Fin M ↦ poissonMeasure (r * σ)) {k} =
        poissonMeasure ((M : ℝ≥0) * r * σ) {n} * multinomialMeasure n (uniformSimplex M) {k} := by
      have hr := congrArg (fun μ : Measure (Fin M → ℕ) ↦ μ {k})
        (restrict_pi_poissonMeasure_mul_weights ((M : ℝ≥0) * r * σ) (uniformSimplex M) n)
      simp only [hrate, Measure.restrict_apply (measurableSet_singleton k),
        Set.singleton_inter_of_mem (s := {l : Fin M → ℕ | ∑ i, l i = n}) hk,
        smul_apply, smul_eq_mul] at hr
      exact hr
    simp_rw [hpt]
    have hmEval : Measurable fun σ : ℝ≥0 ↦ poissonMeasure ((M : ℝ≥0) * r * σ) {n} :=
      (Measure.measurable_coe (measurableSet_singleton n)).comp hmPois
    exact lintegral_mul_const _ hmEval
  · rw [Set.singleton_inter_of_notMem (s := {l : Fin M → ℕ | ∑ i, l i = n}) hk, measure_empty,
      multinomialMeasure_singleton, ite_eq_right hk, mul_zero]

/-- **Multinomial conditioning for equal-rate mixed Poisson vectors** (Proposition 2.3(ii)):
conditioning `mixedPiPoissonMeasure ρ (fun _ ↦ r)` on `∑ i, k i = n` yields
`multinomialMeasure n (uniformSimplex M)`. -/
theorem cond_mixedPiPoissonMeasure_uniform {M : ℕ} [NeZero M]
    (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] (r : ℝ≥0) (n : ℕ)
    (hpos : mixedPoissonMeasure (ρ.map fun σ ↦ (M : ℝ≥0) * r * σ) {n} ≠ 0) :
    cond (mixedPiPoissonMeasure ρ (fun _ : Fin M ↦ r)) {k | ∑ i, k i = n} =
      multinomialMeasure n (uniformSimplex M) := by
  let _ := isProbabilityMeasure_multinomialMeasure n (uniformSimplex M)
  have hmass : mixedPiPoissonMeasure ρ (fun _ : Fin M ↦ r) {k | ∑ i, k i = n} =
      mixedPoissonMeasure (ρ.map fun σ ↦ (M : ℝ≥0) * r * σ) {n} := by
    simpa using congrArg (fun μ : Measure (Fin M → ℕ) ↦ μ Set.univ)
      (restrict_mixedPiPoissonMeasure_uniform ρ r n)
  rw [ProbabilityTheory.cond, hmass, restrict_mixedPiPoissonMeasure_uniform, smul_smul,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_smul]

/-- Joint `ℝ≥0∞`-valued pmf of an equal-rate multivariate mixed Poisson vector. -/
theorem mixedPiPoissonMeasure_singleton_eq {M : ℕ} [NeZero M]
    (ρ : Measure ℝ≥0) (r : ℝ≥0) (k : Fin M → ℕ) :
    mixedPiPoissonMeasure ρ (fun _ : Fin M ↦ r) {k} =
      multinomialMeasure (∑ i, k i) (uniformSimplex M) {k} *
        ∫⁻ σ, poissonMeasure ((M : ℝ≥0) * r * σ) {∑ i, k i} ∂ρ := by
  have hmScale : Measurable fun σ : ℝ≥0 ↦ (M : ℝ≥0) * r * σ := measurable_const.mul measurable_id
  have hmPois : Measurable fun σ : ℝ≥0 ↦ poissonMeasure ((M : ℝ≥0) * r * σ) :=
    TauCeti.Probability.measurable_poissonMeasure.comp hmScale
  have hr := congrArg (fun μ : Measure (Fin M → ℕ) ↦ μ {k})
    (restrict_mixedPiPoissonMeasure_uniform ρ r (∑ i, k i))
  simp only [Measure.restrict_apply (measurableSet_singleton k),
    Set.singleton_inter_of_mem (s := {l : Fin M → ℕ | ∑ i, l i = ∑ i, k i}) rfl,
    smul_apply, smul_eq_mul, mixedPoissonMeasure_def] at hr
  rw [Measure.bind_map hmScale.aemeasurable
      TauCeti.Probability.measurable_poissonMeasure.aemeasurable,
    Measure.bind_apply (measurableSet_singleton (∑ i, k i)) hmPois.aemeasurable] at hr
  rw [hr, mul_comm]

/-- Explicit real-valued joint pmf of an equal-rate multivariate mixed Poisson vector
(Proposition 2.3(iii), Equation `mixedPoisson1pmf`). -/
theorem mixedPiPoissonMeasure_real_singleton_eq {M : ℕ} [NeZero M]
    (ρ : Measure ℝ≥0) (r : ℝ≥0) (k : Fin M → ℕ) :
    (mixedPiPoissonMeasure ρ (fun _ : Fin M ↦ r)).real {k} =
      (((∑ i, k i).factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        ((M : ℝ)⁻¹ ^ (∑ i, k i)) *
        ((∫ σ, (((M : ℝ≥0) * r * σ : ℝ≥0) : ℝ) ^ (∑ i, k i) *
          Real.exp (-((((M : ℝ≥0) * r * σ : ℝ≥0) : ℝ))) ∂ρ) / ((∑ i, k i).factorial : ℝ)) := by
  rw [measureReal_def, mixedPiPoissonMeasure_singleton_eq ρ r k, ENNReal.toReal_mul,
    multinomialMeasure_singleton, ite_eq_left rfl, multinomialWeight_toReal,
    multinomialWeightReal_def, lintegral_poisson_real_singleton ρ ((M : ℝ≥0) * r) (∑ i, k i),
    multinomial_coe_eq_div]
  simp only [uniformSimplex_weights_apply, NNReal.coe_inv, NNReal.coe_natCast,
    Finset.prod_pow_eq_pow_sum]

/-- Across-group `ℝ≥0∞`-valued product pmf of independent mixed Poisson totals. -/
theorem pi_mixedPoissonMeasure_singleton_eq {J : ℕ}
    (ρ : Fin J → Measure ℝ≥0) [∀ j, IsFiniteMeasure (ρ j)]
    (M : Fin J → ℕ) (r : Fin J → ℝ≥0) (n : Fin J → ℕ) :
    (Measure.pi fun j : Fin J ↦
        mixedPoissonMeasure ((ρ j).map fun σ ↦ (M j : ℝ≥0) * r j * σ)) {n} =
      ∏ j : Fin J, ∫⁻ σ, poissonMeasure ((M j : ℝ≥0) * r j * σ) {n j} ∂ρ j := by
  rw [Measure.pi_singleton]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmScale : Measurable fun σ : ℝ≥0 ↦ (M j : ℝ≥0) * r j * σ :=
    measurable_const.mul measurable_id
  have hmPois : Measurable fun σ : ℝ≥0 ↦ poissonMeasure ((M j : ℝ≥0) * r j * σ) :=
    TauCeti.Probability.measurable_poissonMeasure.comp hmScale
  rw [mixedPoissonMeasure_def,
    Measure.bind_map hmScale.aemeasurable
      TauCeti.Probability.measurable_poissonMeasure.aemeasurable,
    Measure.bind_apply (measurableSet_singleton (n j)) hmPois.aemeasurable]

/-- Explicit real-valued across-group product pmf of independent mixed Poisson totals
(Proposition 2.3(iv), Equation `mixedPoisson2pmf`). -/
theorem pi_mixedPoissonMeasure_real_singleton_eq {J : ℕ}
    (ρ : Fin J → Measure ℝ≥0) [∀ j, IsFiniteMeasure (ρ j)]
    (M : Fin J → ℕ) (r : Fin J → ℝ≥0) (n : Fin J → ℕ) :
    (Measure.pi fun j : Fin J ↦
        mixedPoissonMeasure ((ρ j).map fun σ ↦ (M j : ℝ≥0) * r j * σ)).real {n} =
      ∏ j : Fin J,
        (∫ σ, (((M j : ℝ≥0) * r j * σ : ℝ≥0) : ℝ) ^ (n j) *
          Real.exp (-((((M j : ℝ≥0) * r j * σ : ℝ≥0) : ℝ))) ∂ρ j) / ((n j).factorial : ℝ) := by
  rw [measureReal_def, pi_mixedPoissonMeasure_singleton_eq, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    lintegral_poisson_real_singleton (ρ j) ((M j : ℝ≥0) * r j) (n j)

/-! #### Section 2.5.1: Gamma--Poisson / Negative Binomial Count Matrix Specialization -/

/-- The `ℝ≥0`-valued marginal law of the Gamma subordinator at time `τ > 0` equals
`(gammaMeasure (θ * τ) ζ).map Real.toNNReal`. -/
theorem subordinatorLawNNReal_gammaLevyMeasureNNReal {θ ζ : ℝ} (hθ : 0 < θ) (hζ : 0 < ζ)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    subordinatorLawNNReal (gammaLevyMeasureNNReal θ ζ) τ =
      (gammaMeasure (θ * (τ : ℝ)) ζ).map Real.toNNReal := by
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  let _ : IsProbabilityMeasure (gammaMeasure (θ * (τ : ℝ)) ζ) :=
    isProbabilityMeasure_gammaMeasure (mul_pos hθ hτ') hζ
  let _ : IsProbabilityMeasure ((gammaMeasure (θ * (τ : ℝ)) ζ).map Real.toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  have hν_fin : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞))
      ∂gammaLevyMeasureNNReal θ ζ < ∞ := by
    have h1 := lintegral_one_sub_expNeg_gammaLevyMeasureNNReal hθ hζ 1
    simpa only [ENNReal.coe_one, mul_one] using h1.trans_lt ENNReal.ofReal_lt_top
  refine TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ ?_
  have hLHS : ∫ σ : ℝ≥0, Real.exp (-(n : ℝ) * (σ : ℝ))
        ∂subordinatorLawNNReal (gammaLevyMeasureNNReal θ ζ) τ =
      (1 + (n : ℝ) / ζ) ^ (-(θ * (τ : ℝ))) := by
    have hpt (σ : ℝ≥0) : ENNReal.ofReal (Real.exp (-(n : ℝ) * (σ : ℝ))) =
        (ENNReal.expNeg (((n : ℝ≥0) : ℝ≥0∞) * (σ : ℝ≥0∞)) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul,
        NNReal.coe_natCast, neg_mul]
    have hint_n : Integrable (fun σ : ℝ≥0 ↦ Real.exp (-(n : ℝ) * (σ : ℝ)))
        (subordinatorLawNNReal (gammaLevyMeasureNNReal θ ζ) τ) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun σ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        nlinarith [Nat.cast_nonneg (α := ℝ) n, σ.coe_nonneg])
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    simp_rw [hpt] at h1
    rw [laplace_subordinatorLawNNReal _ τ hν_fin ((n : ℝ≥0) : ℝ≥0∞),
      lintegral_one_sub_expNeg_gammaLevyMeasureNNReal hθ hζ (n : ℝ≥0)] at h1
    have h1n : (1 : ℝ) ≤ 1 + (n : ℝ) / ζ := le_add_of_nonneg_right (by positivity)
    have hlog_nonneg : 0 ≤ θ * Real.log (1 + (n : ℝ) / ζ) :=
      mul_nonneg hθ.le (Real.log_nonneg h1n)
    have harg : (τ : ℝ≥0∞) * ENNReal.ofReal (θ * Real.log (1 + ((n : ℝ≥0) : ℝ) / ζ)) =
        (((τ * Real.toNNReal (θ * Real.log (1 + (n : ℝ) / ζ)) : ℝ≥0) : ℝ≥0∞)) := by
      rw [NNReal.coe_natCast, ENNReal.coe_mul]; rfl
    rw [harg, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h2
    rw [h2, NNReal.coe_mul, Real.coe_toNNReal _ hlog_nonneg,
      Real.rpow_def_of_pos (zero_lt_one.trans_le h1n)]; congr 1; ring
  have hRHS : ∫ σ : ℝ≥0, Real.exp (-(n : ℝ) * (σ : ℝ))
        ∂((gammaMeasure (θ * (τ : ℝ)) ζ).map Real.toNNReal) =
      (1 + (n : ℝ) / ζ) ^ (-(θ * (τ : ℝ))) := by
    rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
      integral_congr_ae ((TauCeti.Probability.ae_pos_gammaMeasure (θ * (τ : ℝ)) ζ).mono
        fun x hx ↦ by rw [Real.coe_toNNReal x hx.le])]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (a := θ * (τ : ℝ)) (r := ζ)
      (mul_pos hθ hτ') hζ (t := -(n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [mgf, id_eq] at hmgf; rw [hmgf]; congr 1; ring
  rw [hLHS, hRHS]

/-- Pushing the `ℝ≥0∞`-valued Gamma subordinator marginal forward to `ℝ` via `ENNReal.toReal`
yields `gammaMeasure (θ * τ) ζ`. -/
theorem subordinatorLaw_gammaLevyMeasureNNReal_map_toReal {θ ζ : ℝ} (hθ : 0 < θ) (hζ : 0 < ζ)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    (subordinatorLaw (gammaLevyMeasureNNReal θ ζ) τ).map ENNReal.toReal =
      gammaMeasure (θ * (τ : ℝ)) ζ := by
  have hcomp : ENNReal.toReal = ((↑) : ℝ≥0 → ℝ) ∘ ENNReal.toNNReal := by
    funext v; exact (ENNReal.coe_toNNReal_eq_toReal v).symm
  rw [hcomp, ← Measure.map_map NNReal.continuous_coe.measurable ENNReal.measurable_toNNReal,
    ← subordinatorLawNNReal_def, subordinatorLawNNReal_gammaLevyMeasureNNReal hθ hζ hτ,
    Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
  have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[gammaMeasure (θ * (τ : ℝ)) ζ] id :=
    (TauCeti.Probability.ae_pos_gammaMeasure (θ * (τ : ℝ)) ζ).mono fun x hx ↦
      Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

/-- **Gamma--Poisson / Negative Binomial specialization**: mixing `Poisson(M * r * σ)` against
the Gamma subordinator marginal yields `negativeBinomialMeasure (θ * τ) (ζ / (ζ + M * r))`. -/
theorem mixedPoissonMeasure_gammaSubordinator_eq_negativeBinomial {θ ζ : ℝ}
    (hθ : 0 < θ) (hζ : 0 < ζ) {τ : ℝ≥0} (hτ : 0 < τ) (M : ℕ) (r : ℝ≥0) :
    mixedPoissonMeasure ((subordinatorLawNNReal (gammaLevyMeasureNNReal θ ζ) τ).map
        fun σ ↦ (M : ℝ≥0) * r * σ) =
      negativeBinomialMeasure (θ * (τ : ℝ)) (ζ / (ζ + ((M : ℝ) * (r : ℝ)))) := by
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hmScale : Measurable fun σ : ℝ≥0 ↦ (M : ℝ≥0) * r * σ := measurable_const.mul measurable_id
  have hmPois : Measurable fun σ : ℝ≥0 ↦ poissonMeasure ((M : ℝ≥0) * r * σ) :=
    TauCeti.Probability.measurable_poissonMeasure.comp hmScale
  rw [subordinatorLawNNReal_gammaLevyMeasureNNReal hθ hζ hτ, mixedPoissonMeasure_def,
    Measure.bind_map hmScale.aemeasurable
      TauCeti.Probability.measurable_poissonMeasure.aemeasurable,
    Measure.bind_map measurable_real_toNNReal.aemeasurable hmPois.aemeasurable]
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
    TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal
      (mul_pos hθ hτ') hζ ((M : ℝ≥0) * r)

/-- **Gamma--Negative Binomial representation of the hierarchical Poisson IBP sum process**: when
the group CRM has Gamma Lévy measure `gammaLevyMeasureNNReal θ ζ` and atomic base
`B₀ = ∑' k, τ_k δ_{Y_k}` with `τ_k > 0`, summing across the `M` customers produces the fixed-atom
random measure with independent `NegativeBinomial(θ * τ_k, ζ / (ζ + M * r))` weights. -/
theorem map_sum_ibpLaw_fixedAtomMeasure_poisson_gamma_eq {ι : Type*} [Countable ι]
    {θ ζ : ℝ} (hθ : 0 < θ) (hζ : 0 < ζ) (r : ℝ≥0) (M : ℕ)
    (Y : ι → X) (τ : ι → ℝ≥0) (hτ : ∀ k, 0 < τ k) [SigmaFinite (fixedAtomMeasure Y τ)] :
    (ibpLaw (fixedAtomMeasure Y τ) (gammaLevyMeasureNNReal θ ζ) (poissonMarkKernel r) M).map
        (fun Z ↦ ∑ i, Z i) =
      fixedAtomLawENNReal Y (fun k ↦
        (negativeBinomialMeasure (θ * (τ k : ℝ)) (ζ / (ζ + ((M : ℝ) * (r : ℝ))))).map
          (Nat.cast : ℕ → ℝ≥0∞)) := by
  have hν_fin : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞))
      ∂gammaLevyMeasureNNReal θ ζ < ∞ := by
    have h1 := lintegral_one_sub_expNeg_gammaLevyMeasureNNReal hθ hζ 1
    simpa only [ENNReal.coe_one, mul_one] using h1.trans_lt ENNReal.ofReal_lt_top
  rw [map_sum_ibpLaw_fixedAtomMeasure_poisson_eq (gammaLevyMeasureNNReal θ ζ) hν_fin r M Y τ]
  congr 1; funext k
  rw [mixedPoissonMeasure_gammaSubordinator_eq_negativeBinomial hθ hζ (hτ k) M r]

/-- **Multi-group Gamma--Negative Binomial count matrix representation** (Section 2.5.1): across
`j ∈ [J]`, summing each group's `M j` customer processes under `hibpGroupKernel` with Gamma Lévy
measures `gammaLevyMeasureNNReal (θ j) (ζ j)` yields `J` conditionally independent fixed-atom
Negative Binomial random measures given finite `B₀ = fixedAtomMeasure Y τ`. -/
theorem map_sum_hibpGroupKernel_fixedAtomMeasure_poisson_gamma_eq {ι : Type*} [Countable ι]
    {J : ℕ} {θ ζ : Fin J → ℝ} (hθ : ∀ j, 0 < θ j) (hζ : ∀ j, 0 < ζ j)
    (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (Y : ι → X) (τ : ι → ℝ≥0) (hτ : ∀ k, 0 < τ k) [IsFiniteMeasure (fixedAtomMeasure Y τ)] :
    (hibpGroupKernel (fun j ↦ gammaLevyMeasureNNReal (θ j) (ζ j))
        (fun j ↦ poissonMarkKernel (r j)) M (fixedAtomMeasure Y τ)).map
      (fun Z j ↦ ∑ i, Z j i) =
    Measure.pi fun j : Fin J ↦ fixedAtomLawENNReal Y (fun k ↦
      (negativeBinomialMeasure (θ j * (τ k : ℝ))
        (ζ j / (ζ j + ((M j : ℝ) * (r j : ℝ))))).map (Nat.cast : ℕ → ℝ≥0∞)) := by
  rw [hibpGroupKernel_apply_of_isFiniteMeasure,
    Measure.pi_map_pi (fun _ : Fin J ↦
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).aemeasurable)]
  congr 1; funext j
  exact map_sum_ibpLaw_fixedAtomMeasure_poisson_gamma_eq (hθ j) (hζ j) (r j) (M j) Y τ hτ

end HierarchicalPoissonIBP
end Papers.arxiv_2103_11407
