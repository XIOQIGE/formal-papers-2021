module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.HierarchicalCoupling

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Hierarchical Posterior Laws, Kernels, and Subordinator Decompositions

Defines the joint `(B₀, μ)` and group CRM `μ = (μ₁, ..., μ_J)` posterior laws and Giry kernels
given observed shared atoms `Ỹ`, subcluster counts `X = n`, and observed subcluster mark arrays
`Â` (`posteriorGroupBaseCRMLaw`, `posteriorGroupBaseCRMKernel`, `posteriorGroupCRMLaw`,
`posteriorGroupCRMKernel`), together with the unmarked subordinator / fixed-atom decompositions of
Equation `(3.18)` (``) under standard Lean axioms.

## Main declarations

- Posterior laws and kernels: `posteriorGroupBaseCRMLaw`, `posteriorGroupBaseCRMKernel`,
  `posteriorGroupCRMLaw`, `posteriorGroupCRMLaw_eq_map`, `posteriorGroupCRMKernel`.
- Unmarked and atomic decompositions (`(3.18)`): `posteriorUnmarkedGroupLaw`,
  `posteriorUnmarkedGroupLaw_given_base_eq_crmKernel`,
  `posteriorUnmarkedGroupLaw_given_base_eq_subordinator`,
  `posteriorUnmarkedGroupLaw_eq_bind_posteriorBaseCRMLaw`,
  `posteriorUnmarkedGroupLaw_fixedAtom_eq`.

## Source correspondence

Formalizes the posterior measure representations of Section 3.4 Proposition 3.4
(``, Equations `` and ``) of
`arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`) under standard Lean axioms.

## Formalization notes

Proposition 3.4 (``) writes `∫₀¹` instead of `∫₀^∞` in the Laplace exponent of
`\tilde{\sigma}_j(t)`; our formulation integrates over `[0, ∞)` (`ℝ≥0`). See
`PoissonSharing.subordinator_laplace_Ioo_counterexample`.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure

/-! ### Shared Private Helpers -/

private lemma measurable_smul_dirac_hp {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {c : Ω → ℝ≥0∞} {y : Ω → X} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma measurable_finset_sum_smul_dirac_hp {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (s : Finset ι) {c : ι → Ω → ℝ≥0∞} (hc : ∀ i, Measurable (c i))
    {y : ι → Ω → X} (hy : ∀ i, Measurable (y i)) :
    Measurable fun ω ↦ ∑ i ∈ s, c i ω • Measure.dirac (y i ω) :=
  Finset.measurable_sum s fun i _ ↦ measurable_smul_dirac_hp (hc i) (hy i)

private lemma measurable_base_add_atoms_hp {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {r : ℕ} {B : Ω → Measure X} (hB : Measurable B)
    {L : Ω → Fin r → ℝ≥0} (hL : Measurable L)
    {Y : Ω → Fin r → X} (hY : Measurable Y) :
    Measurable fun q : Ω ↦ B q + ∑ k : Fin r, (L q k : ℝ≥0∞) • Measure.dirac (Y q k) :=
  hB.add (measurable_finset_sum_smul_dirac_hp Finset.univ
    (fun k ↦ measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply k).comp hL))
    (fun k ↦ (measurable_pi_apply k).comp hY))

private lemma measurable_unmarked_sum_hp {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {J r : ℕ} {μ : Ω → Fin J → Measure X} (hμ : Measurable μ)
    {s : Ω → Fin J → Fin r → Measure ℝ≥0} (hs : Measurable s)
    {Y : Ω → Fin r → X} (hY : Measurable Y) :
    Measurable fun q : Ω ↦ fun j : Fin J ↦
      μ q j + ∑ k : Fin r, (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂s q j k) • Measure.dirac (Y q k) :=
  measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp hμ).add
    (measurable_finset_sum_smul_dirac_hp Finset.univ
      (fun k ↦ (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hs)))
      (fun k ↦ (measurable_pi_apply k).comp hY))

private lemma measurable_group_sum_hp {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {J r : ℕ} {n : Fin J → Fin r → ℕ}
    {μ : Ω → Fin J → Measure X} (hμ : Measurable μ)
    {s : Ω → Fin J → Fin r → Measure ℝ≥0} (hs : Measurable s)
    {S : Ω → ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0} (hS : Measurable S)
    {Y : Ω → Fin r → X} (hY : Measurable Y) :
    Measurable fun q : Ω ↦ fun j : Fin J ↦
      μ q j + ∑ k : Fin r, (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂s q j k) • Measure.dirac (Y q k) +
        ∑ k : Fin r, (∑ l : Fin (n j k), (S q j k l : ℝ≥0∞)) • Measure.dirac (Y q k) :=
  measurable_pi_iff.mpr fun j ↦
    (((measurable_pi_apply j).comp (measurable_unmarked_sum_hp hμ hs hY))).add
      (measurable_finset_sum_smul_dirac_hp Finset.univ
        (fun k ↦ Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_coe_nnreal_ennreal.comp
            ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp
              ((measurable_pi_apply j).comp hS))))
        (fun k ↦ (measurable_pi_apply k).comp hY))

/-! ### Section 1: Joint `(B₀, μ)` and Group CRM Posterior Laws and Kernels -/

/-- Joint posterior law of `(B₀, μ)` given observed atoms `Y : Fin r → X`, active subcluster
counts `n : Fin J → Fin r → ℕ`, and subcluster marks `a : ∀ j k, Fin (n j k) → Fin (M j) → ℝ≥0`,
representing `(B̃_{0,J}, L̃)` together with `(μ̃_{j,M_j}, s̃_{j,k}, S_{j,k,l})` as in
Equation `(3.17)` (``). -/
def posteriorGroupBaseCRMLaw {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    Measure (Measure X × (Fin J → Measure X)) :=
  let κ : ℝ≥0 := ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal
  let K_mu : Kernel (Measure X) (Fin J → Measure X) :=
    piMarkovKernel fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
  let K_s : Kernel (Fin r → ℝ≥0) (Fin J → Fin r → Measure ℝ≥0) :=
    piMarkovKernel fun j : Fin J ↦
      piMarkovKernel fun k : Fin r ↦
        (scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).comap
          (fun L : Fin r → ℝ≥0 ↦ L k) (measurable_pi_apply k)
  let P_Bmu : Measure (Measure X × (Fin J → Measure X)) :=
    (crmLaw (tiltedLevyMeasure τ₀ κ) G₀) ⊗ₘ K_mu
  let P_Ls : Measure ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) :=
    (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k)) ⊗ₘ K_s
  let P_S : Measure (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) :=
    Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j k) ↦
      groupJumpPosteriorKernel (ν j) (G j) (M j) (a j k l)
  ((P_Bmu.prod P_Ls).prod P_S).map fun q ↦
    (q.1.1.1 + ∑ k : Fin r, (q.1.2.1 k : ℝ≥0∞) • Measure.dirac (Y k),
     fun j : Fin J ↦ q.1.1.2 j +
       ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.1.2.2 j k) • Measure.dirac (Y k) +
       ∑ k : Fin r, (∑ l : Fin (n j k), (q.2 j k l : ℝ≥0∞)) • Measure.dirac (Y k))

/-- Defining equation for `posteriorGroupBaseCRMLaw`. -/
theorem posteriorGroupBaseCRMLaw_def {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    posteriorGroupBaseCRMLaw G₀ τ₀ ν G M n Y a =
      let κ : ℝ≥0 := ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal
      let K_mu : Kernel (Measure X) (Fin J → Measure X) :=
        piMarkovKernel fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
      let K_s : Kernel (Fin r → ℝ≥0) (Fin J → Fin r → Measure ℝ≥0) :=
        piMarkovKernel fun j : Fin J ↦
          piMarkovKernel fun k : Fin r ↦
            (scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).comap
              (fun L : Fin r → ℝ≥0 ↦ L k) (measurable_pi_apply k)
      let P_Bmu : Measure (Measure X × (Fin J → Measure X)) :=
        (crmLaw (tiltedLevyMeasure τ₀ κ) G₀) ⊗ₘ K_mu
      let P_Ls : Measure ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) :=
        (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k)) ⊗ₘ K_s
      let P_S : Measure (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) :=
        Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j k) ↦
          groupJumpPosteriorKernel (ν j) (G j) (M j) (a j k l)
      ((P_Bmu.prod P_Ls).prod P_S).map fun q ↦
        (q.1.1.1 + ∑ k : Fin r, (q.1.2.1 k : ℝ≥0∞) • Measure.dirac (Y k),
         fun j : Fin J ↦ q.1.1.2 j +
           ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.1.2.2 j k) • Measure.dirac (Y k) +
           ∑ k : Fin r, (∑ l : Fin (n j k), (q.2 j k l : ℝ≥0∞)) • Measure.dirac (Y k)) :=
  (rfl)

/-- `posteriorGroupBaseCRMLaw` is a probability measure whenever each active base jump posterior
measure is a probability measure. -/
instance isProbabilityMeasure_posteriorGroupBaseCRMLaw {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) (∑ j, n j k))] :
    IsProbabilityMeasure (posteriorGroupBaseCRMLaw G₀ τ₀ ν G M n Y a) := by
  let Ω := ((Measure X × (Fin J → Measure X)) ×
      ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0))) ×
    (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0)
  have hmB := measurable_base_add_atoms_hp
    (measurable_fst.comp (measurable_fst.comp measurable_fst) : Measurable fun q : Ω ↦ q.1.1.1)
    (measurable_fst.comp (measurable_snd.comp measurable_fst)) (measurable_const (a := Y))
  have hmμ := measurable_group_sum_hp (n := n)
    (measurable_snd.comp (measurable_fst.comp measurable_fst) :
      Measurable fun q : Ω ↦ q.1.1.2)
    (measurable_snd.comp (measurable_snd.comp measurable_fst)) measurable_snd
    (measurable_const (a := Y))
  rw [posteriorGroupBaseCRMLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (hmB.prodMk hmμ).aemeasurable).mpr inferInstance

/-- Giry-measurable Markov kernel mapping `(Y, a)` to `posteriorGroupBaseCRMLaw G₀ τ₀ ν G M n Y a`.
-/
def posteriorGroupBaseCRMKernel {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) :
    Kernel ((Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0))
      (Measure X × (Fin J → Measure X)) where
  toFun p := posteriorGroupBaseCRMLaw G₀ τ₀ ν G M n p.1 p.2
  measurable' := by
    let κ : ℝ≥0 := ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal
    let K_mu : Kernel (Measure X) (Fin J → Measure X) :=
      piMarkovKernel fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
    let K_s : Kernel (Fin r → ℝ≥0) (Fin J → Fin r → Measure ℝ≥0) :=
      piMarkovKernel fun j : Fin J ↦
        piMarkovKernel fun k : Fin r ↦
          (scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).comap
            (fun L : Fin r → ℝ≥0 ↦ L k) (measurable_pi_apply k)
    let P_Bmu : Measure (Measure X × (Fin J → Measure X)) :=
      (crmLaw (tiltedLevyMeasure τ₀ κ) G₀) ⊗ₘ K_mu
    let P_Ls : Measure ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) :=
      (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k)) ⊗ₘ K_s
    let Obs := (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    let Lat := ((Measure X × (Fin J → Measure X)) ×
        ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0))) ×
      (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0)
    let K_S : Kernel Obs (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) :=
      (piMarkovKernel fun j : Fin J ↦ piMarkovKernel fun k : Fin r ↦
        piMarkovKernel fun l : Fin (n j k) ↦
          (groupJumpPosteriorKernel (ν j) (G j) (M j)).comap
            (fun a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0 ↦ a j k l)
            ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp
              (measurable_pi_apply j)))).comap Prod.snd measurable_snd
    let K_lat : Kernel Obs Lat :=
      (Kernel.const Obs (P_Bmu.prod P_Ls)) ×ₖ K_S
    let Φ : Obs × Lat → Measure X × (Fin J → Measure X) := fun q ↦
      (q.2.1.1.1 + ∑ k : Fin r, (q.2.1.2.1 k : ℝ≥0∞) • Measure.dirac (q.1.1 k),
       fun j : Fin J ↦ q.2.1.1.2 j +
         ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.1.2.2 j k) • Measure.dirac (q.1.1 k) +
         ∑ k : Fin r, (∑ l : Fin (n j k), (q.2.2 j k l : ℝ≥0∞)) • Measure.dirac (q.1.1 k))
    have hΦ : Measurable Φ := by
      have hmB : Measurable fun q : Obs × Lat ↦
          q.2.1.1.1 + ∑ k : Fin r, (q.2.1.2.1 k : ℝ≥0∞) • Measure.dirac (q.1.1 k) :=
        measurable_base_add_atoms_hp
          (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
          (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
          (measurable_fst.comp measurable_fst)
      have hmμ : Measurable fun q : Obs × Lat ↦ fun j : Fin J ↦ q.2.1.1.2 j +
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.1.2.2 j k) • Measure.dirac (q.1.1 k) +
          ∑ k : Fin r, (∑ l : Fin (n j k), (q.2.2 j k l : ℝ≥0∞)) • Measure.dirac (q.1.1 k) :=
        measurable_group_sum_hp
          (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
          (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
          (measurable_snd.comp measurable_snd)
          (measurable_fst.comp measurable_fst)
      exact hmB.prodMk hmμ
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have heq (p : Obs) : posteriorGroupBaseCRMLaw G₀ τ₀ ν G M n p.1 p.2 E =
        ∫⁻ q, E.indicator 1 (Φ (p, q)) ∂K_lat p := by
      have hK : K_lat p = (P_Bmu.prod P_Ls).prod
          (Measure.pi fun j ↦ Measure.pi fun k ↦ Measure.pi fun l : Fin (n j k) ↦
            groupJumpPosteriorKernel (ν j) (G j) (M j) (p.2 j k l)) := by
        dsimp only [K_lat, K_S]
        rw [Kernel.prod_apply, Kernel.const_apply, Kernel.comap_apply]
        congr 1; simp [piMarkovKernel_apply]
      have hfp : Measurable (Φ ∘ Prod.mk p) := hΦ.comp measurable_prodMk_left
      dsimp only [posteriorGroupBaseCRMLaw]
      change (Measure.map (Φ ∘ Prod.mk p) ((P_Bmu.prod P_Ls).prod
          (Measure.pi fun j ↦ Measure.pi fun k ↦ Measure.pi fun l : Fin (n j k) ↦
            groupJumpPosteriorKernel (ν j) (G j) (M j) (p.2 j k l)))) E = _
      rw [← hK, Measure.map_apply hfp hE, ← lintegral_indicator_one (hfp hE)]; rfl
    simp_rw [heq]
    exact ((measurable_const.indicator hE).comp hΦ).lintegral_kernel_prod_right'

/-- Evaluation of `posteriorGroupBaseCRMKernel`. -/
@[simp, grind =] theorem posteriorGroupBaseCRMKernel_apply {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ)
    (p : (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)) :
    posteriorGroupBaseCRMKernel G₀ τ₀ ν G M n p =
      posteriorGroupBaseCRMLaw G₀ τ₀ ν G M n p.1 p.2 := (rfl)

/-- `posteriorGroupBaseCRMKernel` is a Markov kernel. -/
instance isMarkovKernel_posteriorGroupBaseCRMKernel {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) (∑ j, n j k))] :
    IsMarkovKernel (posteriorGroupBaseCRMKernel G₀ τ₀ ν G M n) :=
  ⟨fun p ↦ by rw [posteriorGroupBaseCRMKernel_apply]; infer_instance⟩

/-- Posterior law of the group CRMs `μ = (μ₁, ..., μ_J)` given `(Ỹ, X = n, Â = a)`
(Proposition 3.4, Equation `(3.17)` ``). -/
def posteriorGroupCRMLaw {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    Measure (Fin J → Measure X) :=
  (posteriorGroupBaseCRMLaw G₀ τ₀ ν G M n Y a).snd

/-- Defining equation for `posteriorGroupCRMLaw`. -/
theorem posteriorGroupCRMLaw_def {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    posteriorGroupCRMLaw G₀ τ₀ ν G M n Y a =
      (posteriorGroupBaseCRMLaw G₀ τ₀ ν G M n Y a).snd := (rfl)

/-- Every `posteriorGroupCRMLaw` is a probability measure whenever each active base jump posterior
measure is a probability measure. -/
instance isProbabilityMeasure_posteriorGroupCRMLaw {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) (∑ j, n j k))] :
    IsProbabilityMeasure (posteriorGroupCRMLaw G₀ τ₀ ν G M n Y a) := by
  rw [posteriorGroupCRMLaw_def]; infer_instance

/-- Explicit `(3.17)` pushforward identity for `posteriorGroupCRMLaw`. -/
theorem posteriorGroupCRMLaw_eq_map {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    posteriorGroupCRMLaw G₀ τ₀ ν G M n Y a =
      let κ : ℝ≥0 := ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal
      let K_mu : Kernel (Measure X) (Fin J → Measure X) :=
        piMarkovKernel fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
      let K_s : Kernel (Fin r → ℝ≥0) (Fin J → Fin r → Measure ℝ≥0) :=
        piMarkovKernel fun j : Fin J ↦
          piMarkovKernel fun k : Fin r ↦
            (scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).comap
              (fun L : Fin r → ℝ≥0 ↦ L k) (measurable_pi_apply k)
      let P_Bmu : Measure (Measure X × (Fin J → Measure X)) :=
        (crmLaw (tiltedLevyMeasure τ₀ κ) G₀) ⊗ₘ K_mu
      let P_Ls : Measure ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) :=
        (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k)) ⊗ₘ K_s
      let P_S : Measure (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) :=
        Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j k) ↦
          groupJumpPosteriorKernel (ν j) (G j) (M j) (a j k l)
      ((P_Bmu.prod P_Ls).prod P_S).map fun q (j : Fin J) ↦ q.1.1.2 j +
        ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.1.2.2 j k) • Measure.dirac (Y k) +
        ∑ k : Fin r, (∑ l : Fin (n j k), (q.2 j k l : ℝ≥0∞)) • Measure.dirac (Y k) := by
  let Ω := ((Measure X × (Fin J → Measure X)) ×
      ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0))) ×
    (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0)
  have hm_full : Measurable fun q : Ω ↦
      (q.1.1.1 + ∑ k : Fin r, (q.1.2.1 k : ℝ≥0∞) • Measure.dirac (Y k),
       fun j : Fin J ↦ q.1.1.2 j +
         ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.1.2.2 j k) • Measure.dirac (Y k) +
         ∑ k : Fin r, (∑ l : Fin (n j k), (q.2 j k l : ℝ≥0∞)) • Measure.dirac (Y k)) :=
    (measurable_base_add_atoms_hp
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
      (measurable_const (a := Y))).prodMk
      (measurable_group_sum_hp
        (measurable_snd.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
        measurable_snd (measurable_const (a := Y)))
  rw [posteriorGroupCRMLaw_def, Measure.snd, posteriorGroupBaseCRMLaw_def,
    Measure.map_map measurable_snd hm_full]
  rfl

/-- Giry-measurable Markov kernel mapping `(Y, a)` to `posteriorGroupCRMLaw G₀ τ₀ ν G M n Y a`. -/
def posteriorGroupCRMKernel {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) :
    Kernel ((Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0))
      (Fin J → Measure X) where
  toFun p := posteriorGroupCRMLaw G₀ τ₀ ν G M n p.1 p.2
  measurable' :=
    (Measure.measurable_map Prod.snd measurable_snd).comp
      (posteriorGroupBaseCRMKernel G₀ τ₀ ν G M n).measurable

/-- Evaluation of `posteriorGroupCRMKernel`. -/
@[simp, grind =] theorem posteriorGroupCRMKernel_apply {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ)
    (p : (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)) :
    posteriorGroupCRMKernel G₀ τ₀ ν G M n p = posteriorGroupCRMLaw G₀ τ₀ ν G M n p.1 p.2 := (rfl)

/-- `posteriorGroupCRMKernel` is a Markov kernel. -/
instance isMarkovKernel_posteriorGroupCRMKernel {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) (∑ j, n j k))] :
    IsMarkovKernel (posteriorGroupCRMKernel G₀ τ₀ ν G M n) :=
  ⟨fun p ↦ by rw [posteriorGroupCRMKernel_apply]; infer_instance⟩

/-! ### Section 2: Unmarked Subordinator and Fixed-Atom Decompositions (`(3.18)`) -/

/-- Joint law of the first two (unmarked) terms of Equation `(3.17)`:
`j ↦ μ̃_{j,M_j} + ∑ k, (∫⁻ s, s ∂s̃_{j,k}) • δ_{Y_k}`, given `B̃_{0,J} ~ crmLaw τ_{0,J} G₀`
and `L̃_k ~ baseJumpPosteriorMeasure τ₀ κ (counts k)`. -/
def posteriorUnmarkedGroupLaw {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (Y : Fin r → X) (counts : Fin r → ℕ) : Measure (Fin J → Measure X) :=
  let κ : ℝ≥0 := ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal
  let K_mu : Kernel (Measure X) (Fin J → Measure X) :=
    piMarkovKernel fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
  let K_s : Kernel (Fin r → ℝ≥0) (Fin J → Fin r → Measure ℝ≥0) :=
    piMarkovKernel fun j : Fin J ↦ piMarkovKernel fun k : Fin r ↦
      (scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).comap
        (fun L : Fin r → ℝ≥0 ↦ L k) (measurable_pi_apply k)
  let P_Bmu := (crmLaw (tiltedLevyMeasure τ₀ κ) G₀) ⊗ₘ K_mu
  let P_Ls := (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (counts k)) ⊗ₘ K_s
  (P_Bmu.prod P_Ls).map fun q (j : Fin J) ↦
    q.1.2 j + ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.2 j k) • Measure.dirac (Y k)

/-- Defining equation for `posteriorUnmarkedGroupLaw`. -/
theorem posteriorUnmarkedGroupLaw_def {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (Y : Fin r → X) (counts : Fin r → ℕ) :
    posteriorUnmarkedGroupLaw G₀ τ₀ ν G M Y counts =
      let κ : ℝ≥0 := ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal
      let K_mu : Kernel (Measure X) (Fin J → Measure X) :=
        piMarkovKernel fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
      let K_s : Kernel (Fin r → ℝ≥0) (Fin J → Fin r → Measure ℝ≥0) :=
        piMarkovKernel fun j : Fin J ↦ piMarkovKernel fun k : Fin r ↦
          (scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).comap
            (fun L : Fin r → ℝ≥0 ↦ L k) (measurable_pi_apply k)
      let P_Bmu := (crmLaw (tiltedLevyMeasure τ₀ κ) G₀) ⊗ₘ K_mu
      let P_Ls := (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (counts k)) ⊗ₘ K_s
      (P_Bmu.prod P_Ls).map fun q (j : Fin J) ↦
        q.1.2 j + ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.2 j k) • Measure.dirac (Y k) := (rfl)

/-- Every `posteriorUnmarkedGroupLaw` is a probability measure whenever each active base jump
posterior measure is a probability measure. -/
instance isProbabilityMeasure_posteriorUnmarkedGroupLaw {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (Y : Fin r → X) (counts : Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) (counts k))] :
    IsProbabilityMeasure (posteriorUnmarkedGroupLaw G₀ τ₀ ν G M Y counts) := by
  let Ω := (Measure X × (Fin J → Measure X)) ×
    ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0))
  have hm := measurable_unmarked_sum_hp
    (measurable_snd.comp measurable_fst : Measurable fun q : Ω ↦ q.1.2)
    (measurable_snd.comp measurable_snd) (measurable_const (a := Y))
  rw [posteriorUnmarkedGroupLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Given finite `B̃_{0,J}` and `L̃`, the Poisson-sum representation
`j ↦ μ̃_{j,M_j} + ∑ k, (∫⁻ s, s ∂s̃_{j,k}) • δ_{Y_k}` equals
`Measure.pi fun j ↦ crmKernel ρ_{j,M_j} (B̃_{0,J} + ∑ k, L̃_k δ_{Y_k})`. -/
theorem posteriorUnmarkedGroupLaw_given_base_eq_crmKernel {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (B_tilde : Measure X) [IsFiniteMeasure B_tilde] (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    ((Measure.pi fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).prod
        (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦
          scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))).map
        (fun p j ↦ p.1 j +
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.2 j k) • Measure.dirac (Y k)) =
      Measure.pi fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
        (B_tilde + ∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) := by
  let Φ (j : Fin J) (q : Measure X × (Fin r → Measure ℝ≥0)) : Measure X :=
    q.1 + ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2 k) • Measure.dirac (Y k)
  have hΦ (j : Fin J) : Measurable (Φ j) :=
    measurable_fst.add (measurable_finset_sum_smul_dirac_hp Finset.univ
      (fun k ↦ (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
        ((measurable_pi_apply k).comp measurable_snd))
      (fun _ ↦ measurable_const))
  let zip : (Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0) →
      (Fin J → Measure X × (Fin r → Measure ℝ≥0)) := fun p j ↦ (p.1 j, p.2 j)
  have hm_zip : Measurable zip :=
    measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hm_pi : Measurable fun q : (Fin J → Measure X × (Fin r → Measure ℝ≥0)) ↦
      fun j ↦ Φ j (q j) :=
    measurable_pi_iff.mpr fun j ↦ (hΦ j).comp (measurable_pi_apply j)
  have hzip_eq : (fun p : (Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0) ↦ fun j ↦ p.1 j +
      ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.2 j k) • Measure.dirac (Y k)) =
      (fun q j ↦ Φ j (q j)) ∘ zip := rfl
  have hpi_zip : ((Measure.pi fun j : Fin J ↦
        crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).prod
      (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦
        scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))).map zip =
      Measure.pi fun j : Fin J ↦
        (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).prod
          (Measure.pi fun k : Fin r ↦
            scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k)) := by
    let _ (j : Fin J) : IsProbabilityMeasure
        (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde) := inferInstance
    let _ (j : Fin J) : IsProbabilityMeasure (Measure.pi fun k : Fin r ↦
        scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k)) := inferInstance
    refine (Measure.pi_eq fun T hT ↦ ?_).symm
    have hpre : zip ⁻¹' Set.univ.pi T =
        {p | ∀ j, (p.1 j, p.2 j) ∈ T j} := by ext p; simp [zip]
    rw [Measure.map_apply hm_zip (.univ_pi hT), Measure.prod_apply (hm_zip (.univ_pi hT))]
    simp_rw [hpre]
    have hsec (p1 : Fin J → Measure X) :
        (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦
            scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))
          (Prod.mk p1 ⁻¹' {p | ∀ j, (p.1 j, p.2 j) ∈ T j}) =
        ∏ j : Fin J, (Measure.pi fun k : Fin r ↦
            scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))
          (Prod.mk (p1 j) ⁻¹' T j) := by
      rw [show Prod.mk p1 ⁻¹' {p : (Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0) |
            ∀ j, (p.1 j, p.2 j) ∈ T j} =
          Set.univ.pi fun j ↦ Prod.mk (p1 j) ⁻¹' T j by ext q; simp,
        Measure.pi_pi]
    simp_rw [hsec]
    have hmQ (j : Fin J) : Measurable fun x : Measure X ↦
        (Measure.pi fun k : Fin r ↦
          scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))
          (Prod.mk x ⁻¹' T j) := by
      simpa using (Kernel.const (Measure X) (Measure.pi fun k : Fin r ↦
        scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
          (L k))).measurable_kernel_prodMk_left (hT j)
    rw [lintegral_pi_prod_of_isProbabilityMeasure _ hmQ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Measure.prod_apply (hT j)]
  rw [hzip_eq, ← Measure.map_map hm_pi hm_zip, hpi_zip,
    Measure.pi_map_pi fun j ↦ (hΦ j).aemeasurable]
  congr 1; funext j
  simp only [Φ, scaledPoissonLawKernel_apply]
  exact (crmKernel_add_finset_dirac_eq_map_poissonLaw
    (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde Y L).symm

/-- Subordinator equivalence for the conditional unmarked component in Equation `(3.18)` given
finite `B̃_{0,J}` and `L̃`. -/
theorem posteriorUnmarkedGroupLaw_given_base_eq_subordinator {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (B_tilde : Measure X) [IsFiniteMeasure B_tilde] (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    ((Measure.pi fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).prod
        (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦
          scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))).map
        (fun p j ↦ p.1 j +
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.2 j k) • Measure.dirac (Y k)) =
      Measure.pi fun j : Fin J ↦
        ((crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).prod
          (Measure.pi fun k : Fin r ↦
            subordinatorLaw (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))).map
          (fun p ↦ p.1 + ∑ k : Fin r, p.2 k • Measure.dirac (Y k)) := by
  rw [posteriorUnmarkedGroupLaw_given_base_eq_crmKernel]
  congr 1; funext j
  exact crmKernel_add_finset_dirac_ennreal (postThinnedLevyMeasure (ν j) (G j) (M j))
    B_tilde Y L

/-- Integrating `(B̃_{0,J}, L̃)` over its posterior law identifies `posteriorUnmarkedGroupLaw`
with pushing `posteriorBaseCRMLaw` through `B₀ ↦ Measure.pi j ↦ crmKernel ρ_j B₀`. -/
theorem posteriorUnmarkedGroupLaw_eq_bind_posteriorBaseCRMLaw {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (Y : Fin r → X) (counts : Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) (counts k))] :
    posteriorUnmarkedGroupLaw G₀ τ₀ ν G M Y counts =
      (posteriorBaseCRMLaw G₀ τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) Y counts).bind
        (fun B₀ ↦ Measure.pi fun j : Fin J ↦
          crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B₀) := by
  let κ : ℝ≥0 := ∑ j : Fin J, (ibpRate (ν j) (G j) (M j)).toNNReal
  let K_mu : Kernel (Measure X) (Fin J → Measure X) :=
    piMarkovKernel fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
  let K_s : Kernel (Fin r → ℝ≥0) (Fin J → Fin r → Measure ℝ≥0) :=
    piMarkovKernel fun j : Fin J ↦ piMarkovKernel fun k : Fin r ↦
      (scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).comap
        (fun L : Fin r → ℝ≥0 ↦ L k) (measurable_pi_apply k)
  let B_law := crmLaw (tiltedLevyMeasure τ₀ κ) G₀
  let L_law := Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (counts k)
  let Φ : (Measure X × (Fin J → Measure X)) ×
      ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) → Fin J → Measure X :=
    fun q j ↦ q.1.2 j + ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.2 j k) • Measure.dirac (Y k)
  have hΦ : Measurable Φ := measurable_unmarked_sum_hp
    (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
    (measurable_const (a := Y))
  have hm_B0 : Measurable fun p : Measure X × (Fin r → ℝ≥0) ↦
      p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k) :=
    measurable_base_add_atoms_hp measurable_fst measurable_snd (measurable_const (a := Y))
  have h_tau : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂tiltedLevyMeasure τ₀ κ < ∞ := by
    rw [tiltedLevyMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (by fun_prop : Measurable fun s : ℝ≥0 ↦
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)).aemeasurable
      (by fun_prop : Measurable fun s : ℝ≥0 ↦ 1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)).aemeasurable]
    exact (lintegral_mono fun s ↦ mul_le_of_le_one_left bot_le
      (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))).trans_lt hτ₀
  have _ : IsProbabilityMeasure (posteriorUnmarkedGroupLaw G₀ τ₀ ν G M Y counts) := inferInstance
  ext E hE
  rw [posteriorUnmarkedGroupLaw_def, Measure.map_apply hΦ hE, ← lintegral_indicator_one (hΦ hE)]
  have hLHS : ∫⁻ q : (Measure X × (Fin J → Measure X)) ×
        ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)),
        (Φ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂((B_law ⊗ₘ K_mu).prod (L_law ⊗ₘ K_s)) =
      ∫⁻ B_tilde : Measure X, ∫⁻ L : Fin r → ℝ≥0,
        (K_mu B_tilde).prod (K_s L) {p | (fun j ↦ p.1 j +
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.2 j k) • Measure.dirac (Y k)) ∈ E}
        ∂L_law ∂B_law := by
    let g_all : (Measure X × (Fin r → ℝ≥0)) ×
        ((Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0)) → ℝ≥0∞ :=
      fun w ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) fun j ↦
        w.2.1 j + ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂w.2.2 j k) • Measure.dirac (Y k)
    have hm_g : Measurable g_all := (measurable_const.indicator hE).comp
      (measurable_unmarked_sum_hp (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd) (measurable_const (a := Y)))
    have hind (q : (Measure X × (Fin J → Measure X)) ×
        ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0))) :
        (Φ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) q = g_all ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by
      dsimp only [g_all, Φ]
      by_cases hq : (fun j ↦ q.1.2 j +
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.2 j k) • Measure.dirac (Y k)) ∈ E <;>
        simp [hq]
    simp_rw [hind]
    have hm_q1 : Measurable fun q : (Measure X × (Fin J → Measure X)) ×
        ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) ↦
        ((q.1.1, q.2.1), (q.1.2, q.2.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    rw [lintegral_prod (fun q : (Measure X × (Fin J → Measure X)) ×
          ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) ↦
          g_all ((q.1.1, q.2.1), (q.1.2, q.2.2))) (hm_g.comp hm_q1).aemeasurable]
    have hinner1 (bm : Measure X × (Fin J → Measure X)) :
        ∫⁻ ls : (Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0),
          g_all ((bm.1, ls.1), (bm.2, ls.2)) ∂(L_law ⊗ₘ K_s) =
        ∫⁻ L : Fin r → ℝ≥0, ∫⁻ st : Fin J → Fin r → Measure ℝ≥0,
          g_all ((bm.1, L), (bm.2, st)) ∂K_s L ∂L_law :=
      Measure.lintegral_compProd (hm_g.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd)))
    simp_rw [hinner1]
    have hm_ls : Measurable fun q : (Measure X × (Fin J → Measure X)) × (Fin r → ℝ≥0) ↦
        ∫⁻ st : Fin J → Fin r → Measure ℝ≥0, g_all ((q.1.1, q.2), (q.1.2, st)) ∂K_s q.2 := by
      have hm_arg : Measurable fun r : ((Measure X × (Fin J → Measure X)) × (Fin r → ℝ≥0)) ×
          (Fin J → Fin r → Measure ℝ≥0) ↦ ((r.1.1.1, r.1.2), (r.1.1.2, r.2)) :=
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
      exact (hm_g.comp hm_arg).lintegral_kernel_prod_right'
        (κ := K_s.comap Prod.snd measurable_snd)
    rw [Measure.lintegral_compProd hm_ls.lintegral_prod_right']
    refine lintegral_congr fun B_tilde ↦ ?_
    have hm_bl : Measurable fun p : (Fin J → Measure X) × (Fin r → ℝ≥0) ↦
        ∫⁻ st : Fin J → Fin r → Measure ℝ≥0,
          g_all ((B_tilde, p.2), (p.1, st)) ∂K_s p.2 := by
      have hm_arg : Measurable fun q : ((Fin J → Measure X) × (Fin r → ℝ≥0)) ×
          (Fin J → Fin r → Measure ℝ≥0) ↦ ((B_tilde, q.1.2), (q.1.1, q.2)) :=
        (measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      exact (hm_g.comp hm_arg).lintegral_kernel_prod_right'
        (κ := K_s.comap Prod.snd measurable_snd)
    rw [lintegral_lintegral_swap hm_bl.aemeasurable]
    refine lintegral_congr fun L ↦ ?_
    dsimp only
    have hm_mu_st : Measurable fun q : (Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0) ↦
        g_all ((B_tilde, L), q) := hm_g.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_prod _ hm_mu_st.aemeasurable]
    have hpt (q : (Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0)) :
        g_all ((B_tilde, L), q) =
          {p : (Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0) | (fun j ↦ p.1 j +
            ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.2 j k) • Measure.dirac (Y k)) ∈ E}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) q := by
      dsimp only [g_all]
      by_cases hq : (fun j ↦ q.1 j +
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2 j k) • Measure.dirac (Y k)) ∈ E <;>
        simp [hq]
    simp_rw [hpt]
    have hm_pre : MeasurableSet
        {p : (Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0) | (fun j ↦ p.1 j +
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.2 j k) • Measure.dirac (Y k)) ∈ E} :=
      measurableSet_preimage (measurable_unmarked_sum_hp measurable_fst measurable_snd
        (measurable_const (a := Y))) hE
    rw [lintegral_indicator hm_pre, setLIntegral_one]
  change ∫⁻ q, (Φ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) q
      ∂((B_law ⊗ₘ K_mu).prod (L_law ⊗ₘ K_s)) = _
  rw [hLHS, show (fun B₀ ↦ Measure.pi fun j : Fin J ↦
      crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B₀) = K_mu from
    funext fun B₀ ↦ (piMarkovKernel_apply _ B₀).symm,
    Measure.bind_apply hE K_mu.measurable.aemeasurable, posteriorBaseCRMLaw_def,
    lintegral_map (f := fun B₀ ↦ K_mu B₀ E) ((Measure.measurable_coe hE).comp K_mu.measurable)
      hm_B0]
  have hm_out : Measurable fun p : Measure X × (Fin r → ℝ≥0) ↦
      K_mu (p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k)) E :=
    ((Measure.measurable_coe hE).comp K_mu.measurable).comp hm_B0
  change _ = ∫⁻ p, K_mu (p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k)) E
    ∂(B_law.prod L_law)
  rw [lintegral_prod _ hm_out.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isFiniteMeasure_crmLaw (tiltedLevyMeasure τ₀ κ) G₀ h_tau] with B_tilde hBt
  let _ : IsFiniteMeasure B_tilde := hBt
  refine lintegral_congr fun L ↦ ?_
  have hgiv := posteriorUnmarkedGroupLaw_given_base_eq_crmKernel ν G M B_tilde Y L
  have hm_map := measurable_unmarked_sum_hp
    (measurable_fst : Measurable fun p : (Fin J → Measure X) × (Fin J → Fin r → Measure ℝ≥0) ↦
      p.1)
    measurable_snd (measurable_const (a := Y))
  have hgiv_E := congrArg (fun m : Measure (Fin J → Measure X) ↦ m E) hgiv
  rw [Measure.map_apply hm_map hE] at hgiv_E
  simp only [K_mu, K_s, piMarkovKernel_apply, Kernel.comap_apply]
  convert hgiv_E; rfl

/-- **Fixed-atom subordinator representation of Equation `(3.18)`** (``):
when `B̃_{0,J} = fixedAtomMeasure Y' τ'` (`∑' k, τ'_k δ_{Y'_k}`), the conditional law of the
unmarked component `j ↦ μ̃_{j,M_j} + ∑ k, (∫⁻ s, s ∂s̃_{j,k}) • δ_{Y_k}` given `(B̃_{0,J}, L̃)`
equals independent copies across `j` of
`∑' k, \tilde{\sigma}_{j,k}(τ'_k) δ_{Y'_k} + ∑ k, \varsigma_{j,k}(L_k) δ_{Y_k}`. -/
theorem posteriorUnmarkedGroupLaw_fixedAtom_eq {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {J r : ℕ} (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (Y' : ι → X) (τ' : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y' τ')]
    [IsFiniteMeasure (fixedAtomMeasure Y' τ')] (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    ((Measure.pi fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
        (fixedAtomMeasure Y' τ')).prod
        (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦
          scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))).map
        (fun p j ↦ p.1 j +
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.2 j k) • Measure.dirac (Y k)) =
      Measure.pi fun j : Fin J ↦
        ((fixedAtomLawENNReal Y'
            (fun k ↦ subordinatorLaw (postThinnedLevyMeasure (ν j) (G j) (M j)) (τ' k))).prod
          (Measure.pi fun k : Fin r ↦
            subordinatorLaw (postThinnedLevyMeasure (ν j) (G j) (M j)) (L k))).map
          (fun p ↦ p.1 + ∑ k : Fin r, p.2 k • Measure.dirac (Y k)) := by
  rw [posteriorUnmarkedGroupLaw_given_base_eq_subordinator]
  congr 1; funext j
  rw [crmKernel_apply_of_isFiniteMeasure,
    crmLaw_fixedAtomMeasure_eq_fixedAtomLaw_subordinatorLaw
      (postThinnedLevyMeasure (ν j) (G j) (M j)) Y' τ']

end Papers.arxiv_2103_11407
