module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07279.RelativeEntropy
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Relative Sanov Rate Function and Contraction Identification

Subsequence pullback of large deviation principles, the coupled relative Sanov rate function
`\mathfrak{J}_A`, its chain-rule simplification, and its contraction-principle identification
via conditional independent couplings for Lemma 3.3. The empirical-measure laws, coupled LDPs
(Lemma 3.3), identical-distribution identities, and independence theorems live in
`Papers/arxiv_2106_07279/EmpiricalLDP.lean`.

## Main declarations

- `hasLDP_comp_tendsto`, `hasLDP_emp_subseq_of_map_eq`:
  subsequence pullback of `TauCeti.Probability.HasLDP` and Sanov LDP along `N = n * (M + 1)`.
- `relSanovRateGen`, `relSanovRate`, `relSanovRateGen_eq_klDiv_add`, `relSanovRate_eq_klDiv_add`:
  coupled rate functions and their chain-rule simplification.
- `pairProjMap`, `continuous_pairProjMap`, `measurable_patchCoord`, `contractedRate_pairProjMap`,
  `isGoodRateFunction_relSanovRateGen`, `isGoodRateFunction_relSanovRate`:
  contraction identification and goodness of the relative Sanov rate function.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 3: proof of Lemma `\label{relative_Sanov}` (contraction-principle rate identification
  `\mathfrak{J}' = \mathfrak{J}` and goodness of `\mathfrak{J}_A`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2106_07279

/-! ### 1. Subsequence pullback of large deviation principles -/

section SubsequenceLDP

/-- Pullback of `TauCeti.Probability.HasLDP` along a filter map `Tendsto f l' l`. -/
theorem hasLDP_comp_tendsto {ι ι' X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {l' : Filter ι'} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : TauCeti.Probability.HasLDP l ε μ I) {f : ι' → ι} (hf : Tendsto f l' l) :
    TauCeti.Probability.HasLDP l' (ε ∘ f) (μ ∘ f) I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG :=
    (h.lower_bound G hG).trans (hf.liminf_le_liminf_comp (u := fun i ↦
      ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)))
  upper_bound F hF :=
    (limsup_le_iff).2 fun b hb ↦
      hf.eventually (eventually_lt_of_limsup_lt ((h.upper_bound F hF).trans_lt hb))

private theorem tendsto_mul_succ_sub_one {n : ℕ} (hn : 0 < n) :
    Tendsto (fun M : ℕ ↦ n * (M + 1) - 1) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun M hM ↦ ?_⟩
  have hnm : M + 1 ≤ n * (M + 1) := Nat.le_mul_of_pos_left (M + 1) hn
  omega

theorem hasLDP_map_prob_prod {ι' E₁ E₂ : Type*}
    [TopologicalSpace E₁] [PolishSpace E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [TopologicalSpace E₂] [PolishSpace E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    {l : Filter ι'} {ε : ι' → ℝ≥0} {μ : ι' → Measure (ProbabilityMeasure E₁)}
    {I : ProbabilityMeasure E₁ → ℝ≥0∞}
    {f : ProbabilityMeasure E₁ → ProbabilityMeasure E₂ × ProbabilityMeasure E₂}
    (h : TauCeti.Probability.HasLDP l ε μ I) (hI : TauCeti.Probability.IsGoodRateFunction I)
    (hf : Continuous f) :
    TauCeti.Probability.HasLDP l ε (fun i ↦ (μ i).map f)
      (TauCeti.Probability.contractedRate f I) :=
  TauCeti.Probability.HasLDP.map h hI hf

private theorem isGoodRateFunction_contractedRate_prob_prod {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [TopologicalSpace E₂] [PolishSpace E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    {f : ProbabilityMeasure E₁ → ProbabilityMeasure E₂ × ProbabilityMeasure E₂}
    {I : ProbabilityMeasure E₁ → ℝ≥0∞}
    (hI : TauCeti.Probability.IsGoodRateFunction I) (hf : Continuous f) :
    TauCeti.Probability.IsGoodRateFunction (TauCeti.Probability.contractedRate f I) :=
  TauCeti.Probability.IsGoodRateFunction.contractedRate hI hf

/-- Pullback of Polish Sanov's theorem along the volume subsequence `N = n * (M + 1)`. -/
theorem hasLDP_emp_subseq_of_map_eq {E Ω : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    (μ₀ : ProbabilityMeasure E) {f : ℕ → Ω → ProbabilityMeasure E}
    (hf : ∀ M, P.map (f M) =
      (Measure.pi fun _ : Fin (n * (M + 1) - 1 + 1) ↦ (μ₀ : Measure E)).map
        TauCeti.Probability.empiricalMeasureOfFintype) :
    TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (f M)) (TauCeti.Probability.sanovRate μ₀) := by
  have hbase := hasLDP_comp_tendsto (TauCeti.Probability.hasLDP_empiricalMeasure_polish μ₀)
    (tendsto_mul_succ_sub_one hn)
  have h_speed : ((fun k : ℕ ↦ ((k + 1 : ℝ≥0))⁻¹) ∘ fun M : ℕ ↦ n * (M + 1) - 1) =
      fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹ := by
    ext M
    simp only [Function.comp_apply]
    have hnm : n * (M + 1) - 1 + 1 = n * (M + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hn (Nat.succ_pos M))
    have hcast : ((n * (M + 1) - 1 : ℕ) : ℝ≥0) + 1 = (n : ℝ≥0) * ((M : ℝ≥0) + 1) := by
      exact_mod_cast hnm
    rw [hcast]
  have h_meas : ((fun k : ℕ ↦
      (Measure.pi fun _ : Fin (k + 1) ↦ (μ₀ : Measure E)).map
        TauCeti.Probability.empiricalMeasureOfFintype) ∘ fun M : ℕ ↦ n * (M + 1) - 1) =
      fun M : ℕ ↦ P.map (f M) :=
    funext fun M ↦ (hf M).symm
  rwa [h_speed, h_meas] at hbase

end SubsequenceLDP

/-! ### 2. Relative Sanov rate function and contraction-principle identification -/

section ContractionRate

/-- General coupled rate function `\mathfrak{J}_B(\nu, \theta)` on `ProbabilityMeasure (ι → S) ×
ProbabilityMeasure (ι → S)` for coordinates agreeing on `B : Finset ι`. -/
def relSanovRateGen {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι)
    (p : ProbabilityMeasure (ι → S) × ProbabilityMeasure (ι → S)) : ℝ≥0∞ := by
  classical
  exact if marginal p.1 B = marginal p.2 B then
    klDiv (marginal p.1 B : Measure (B → S))
        (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) +
      klDiv (p.1 : Measure (ι → S))
        (marginalProd p.1 (ProbabilityMeasure.pi μ) B : Measure (ι → S)) +
      klDiv (p.2 : Measure (ι → S))
        (marginalProd p.2 (ProbabilityMeasure.pi μ) B : Measure (ι → S))
  else ∞

theorem relSanovRateGen_def {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι)
    (p : ProbabilityMeasure (ι → S) × ProbabilityMeasure (ι → S)) :
    relSanovRateGen μ B p =
      (let _ := Classical.decEq (ProbabilityMeasure (B → S))
       if marginal p.1 B = marginal p.2 B then
        klDiv (marginal p.1 B : Measure (B → S))
            (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) +
          klDiv (p.1 : Measure (ι → S))
            (marginalProd p.1 (ProbabilityMeasure.pi μ) B : Measure (ι → S)) +
          klDiv (p.2 : Measure (ι → S))
            (marginalProd p.2 (ProbabilityMeasure.pi μ) B : Measure (ι → S))
      else ∞) := by
  classical
  rfl

@[simp]
theorem relSanovRateGen_of_eq {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι)
    {p : ProbabilityMeasure (ι → S) × ProbabilityMeasure (ι → S)}
    (hp : marginal p.1 B = marginal p.2 B) :
    relSanovRateGen μ B p =
      klDiv (marginal p.1 B : Measure (B → S))
          (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) +
        klDiv (p.1 : Measure (ι → S))
          (marginalProd p.1 (ProbabilityMeasure.pi μ) B : Measure (ι → S)) +
        klDiv (p.2 : Measure (ι → S))
          (marginalProd p.2 (ProbabilityMeasure.pi μ) B : Measure (ι → S)) := by
  classical
  simp [relSanovRateGen, hp]

@[simp]
theorem relSanovRateGen_of_ne {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι)
    {p : ProbabilityMeasure (ι → S) × ProbabilityMeasure (ι → S)}
    (hp : marginal p.1 B ≠ marginal p.2 B) :
    relSanovRateGen μ B p = ∞ := by
  classical
  simp [relSanovRateGen, hp]

/-- Relative Sanov rate function `\mathfrak{J}_A(\nu, \theta)` for species subset `A : PSet n`. -/
def relSanovRate (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (A : PSet n)
    (p : ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S)) : ℝ≥0∞ :=
  relSanovRateGen μ (subPSet A.1) p

theorem relSanovRate_def (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (A : PSet n)
    (p : ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S)) :
    relSanovRate n μ A p = relSanovRateGen μ (subPSet A.1) p := by rfl

@[simp]
theorem relSanovRate_of_eq (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (A : PSet n)
    {p : ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S)}
    (hp : psetMarginal p.1 A.1 = psetMarginal p.2 A.1) :
    relSanovRate n μ A p =
      klDiv (psetMarginal p.1 A.1 : Measure (subPSet A.1 → S))
          (psetMarginal (productPSet μ) A.1 : Measure (subPSet A.1 → S)) +
        klDiv (p.1 : Measure (PSet n → S))
          (marginalProd p.1 (productPSet μ) (subPSet A.1) : Measure (PSet n → S)) +
        klDiv (p.2 : Measure (PSet n → S))
          (marginalProd p.2 (productPSet μ) (subPSet A.1) : Measure (PSet n → S)) := by
  rw [relSanovRate_def, relSanovRateGen_of_eq]
  · simp only [psetMarginal_def, productPSet_def]
  · simpa only [psetMarginal_def] using hp

@[simp]
theorem relSanovRate_of_ne (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (A : PSet n)
    {p : ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S)}
    (hp : psetMarginal p.1 A.1 ≠ psetMarginal p.2 A.1) :
    relSanovRate n μ A p = ∞ := by
  rw [relSanovRate_def, relSanovRateGen_of_ne]
  simpa only [psetMarginal_def] using hp

/-- Chain-rule simplification of `relSanovRateGen`: when `marginal p.1 B = marginal p.2 B`,
`\mathfrak{J}_B(\nu, \theta) = H(\nu | \mu) + H(\theta | \theta^{(B)} \otimes \mu^{(B^c)})`. -/
theorem relSanovRateGen_eq_klDiv_add {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] [StandardBorelSpace S] (μ : ι → ProbabilityMeasure S) (B : Finset ι)
    {p : ProbabilityMeasure (ι → S) × ProbabilityMeasure (ι → S)}
    (hp : marginal p.1 B = marginal p.2 B) :
    relSanovRateGen μ B p =
      klDiv (p.1 : Measure (ι → S)) (ProbabilityMeasure.pi μ : Measure (ι → S)) +
        klDiv (p.2 : Measure (ι → S))
          (marginalProd p.2 (ProbabilityMeasure.pi μ) B : Measure (ι → S)) := by
  rw [relSanovRateGen_of_eq μ B hp, ← klDiv_eq_klDiv_marginal_add_klDiv_marginalProd p.1 μ B]

/-- Chain-rule simplification of `relSanovRate` (`main.tex:541-542`). -/
theorem relSanovRate_eq_klDiv_add (n : ℕ) {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (A : PSet n)
    {p : ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S)}
    (hp : psetMarginal p.1 A.1 = psetMarginal p.2 A.1) :
    relSanovRate n μ A p =
      klDiv (p.1 : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) +
        klDiv (p.2 : Measure (PSet n → S))
          (marginalProd p.2 (productPSet μ) (subPSet A.1) : Measure (PSet n → S)) := by
  rw [relSanovRate_def, relSanovRateGen_eq_klDiv_add μ (subPSet A.1)
    (by simpa only [psetMarginal_def] using hp), productPSet_def]

/-- Continuous projection sending a joint law on `(ι → S) × (↥Bᶜ → S)` to the pair of
marginals sharing the `B`-coordinates and replacing `Bᶜ`-coordinates in the second component. -/
def pairProjMap {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] (B : Finset ι)
    (ρ : ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) :
    ProbabilityMeasure (ι → S) × ProbabilityMeasure (ι → S) :=
  (ρ.map Prod.fst, ρ.map (fun q ↦ patchCoord Bᶜ q.1 q.2))

theorem pairProjMap_def {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (B : Finset ι) (ρ : ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) :
    pairProjMap B ρ = (ρ.map Prod.fst, ρ.map (fun q ↦ patchCoord Bᶜ q.1 q.2)) := by rfl

@[simp]
theorem pairProjMap_fst {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (B : Finset ι) (ρ : ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) :
    (pairProjMap B ρ).1 = ρ.map Prod.fst := by rfl

@[simp]
theorem pairProjMap_snd {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (B : Finset ι) (ρ : ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) :
    (pairProjMap B ρ).2 = ρ.map (fun q ↦ patchCoord Bᶜ q.1 q.2) := by rfl

theorem continuous_pairProjMap {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (B : Finset ι) : Continuous (pairProjMap (S := S) B) :=
  (ProbabilityMeasure.continuous_map continuous_fst).prodMk
    (ProbabilityMeasure.continuous_map (continuous_patchCoord Bᶜ))

theorem measurable_patchCoord {ι S : Type*} [MeasurableSpace S] (B : Finset ι) :
    Measurable (fun q : (ι → S) × (B → S) ↦ patchCoord B q.1 q.2) := by
  classical
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ B
  · have h : (fun q : (ι → S) × (B → S) ↦ patchCoord B q.1 q.2 i) =
        (fun y : B → S ↦ y ⟨i, hi⟩) ∘ Prod.snd :=
      funext fun q ↦ patchCoord_apply_mem q.1 q.2 hi
    rw [h]
    exact (measurable_pi_apply _).comp measurable_snd
  · have h : (fun q : (ι → S) × (B → S) ↦ patchCoord B q.1 q.2 i) =
        (fun x : ι → S ↦ x i) ∘ Prod.fst :=
      funext fun q ↦ patchCoord_apply_not_mem q.1 q.2 hi
    rw [h]
    exact (measurable_pi_apply _).comp measurable_fst

/-- Three-factor measurable equivalence splitting `(ι → S) × (↥Bᶜ → S)` into
`(B → S) × ((↥Bᶜ → S) × (↥Bᶜ → S))`. -/
private def tripleSplitEquiv {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (B : Finset ι) :
    ((ι → S) × (↥Bᶜ → S)) ≃ᵐ (B → S) × ((↥Bᶜ → S) × (↥Bᶜ → S)) where
  toFun q := (coordProj B q.1, (coordProj Bᶜ q.1, q.2))
  invFun t := ((coordSplitMeasurableEquiv B).symm (t.1, t.2.1), t.2.2)
  left_inv q := by
    rcases q with ⟨x, y⟩
    refine Prod.ext ?_ rfl
    dsimp only
    rw [coordSplitMeasurableEquiv_symm_apply, ← coordSplitEquiv_apply,
      (coordSplitEquiv B).symm_apply_apply]
  right_inv t := by
    rcases t with ⟨u, y₁, y₂⟩
    have h1 : coordProj B ((coordSplitMeasurableEquiv (S := S) B).symm (u, y₁)) = u :=
      funext fun i ↦ by
        rw [coordProj_apply, coordSplitMeasurableEquiv_symm_apply,
          coordSplitEquiv_symm_apply_mem B _ i.2]
    have h2 : coordProj Bᶜ ((coordSplitMeasurableEquiv (S := S) B).symm (u, y₁)) = y₁ :=
      funext fun i ↦ by
        rw [coordProj_apply, coordSplitMeasurableEquiv_symm_apply,
          coordSplitEquiv_symm_apply_not_mem B _ (Finset.mem_compl.1 i.2)]
    exact Prod.ext h1 (Prod.ext h2 rfl)
  measurable_toFun :=
    ((measurable_coordProj B).comp measurable_fst).prodMk
      (((measurable_coordProj Bᶜ).comp measurable_fst).prodMk measurable_snd)
  measurable_invFun :=
    ((coordSplitMeasurableEquiv B).symm.measurable.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)

private theorem tripleSplitEquiv_comp_fst {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] (B : Finset ι) :
    (Prod.map id Prod.fst : (B → S) × ((↥Bᶜ → S) × (↥Bᶜ → S)) → (B → S) × (↥Bᶜ → S)) ∘
        tripleSplitEquiv B =
      coordSplitMeasurableEquiv B ∘ Prod.fst := by
  ext ⟨x, y⟩ i <;> simp [tripleSplitEquiv, coordSplitMeasurableEquiv_apply, coordSplitEquiv_apply]

private theorem tripleSplitEquiv_comp_patch {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] (B : Finset ι) :
    (Prod.map id Prod.snd : (B → S) × ((↥Bᶜ → S) × (↥Bᶜ → S)) → (B → S) × (↥Bᶜ → S)) ∘
        tripleSplitEquiv B =
      coordSplitMeasurableEquiv B ∘
        (fun q : (ι → S) × (↥Bᶜ → S) ↦ patchCoord Bᶜ q.1 q.2) := by
  ext ⟨x, y⟩ i
  · simp [tripleSplitEquiv, coordSplitMeasurableEquiv_apply, coordSplitEquiv_apply]
  · simp [tripleSplitEquiv, coordSplitMeasurableEquiv_apply, coordSplitEquiv_apply]

private theorem map_tripleSplitEquiv_pi_prod {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
        ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) :
        Measure ((ι → S) × (↥Bᶜ → S))).map (tripleSplitEquiv B) =
      (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)).prod
        ((marginal (ProbabilityMeasure.pi μ) Bᶜ : Measure (↥Bᶜ → S)).prod
          (marginal (ProbabilityMeasure.pi μ) Bᶜ : Measure (↥Bᶜ → S))) := by
  let πμ := ProbabilityMeasure.pi μ
  let e₂ := coordSplitMeasurableEquiv (S := S) B
  have hdecomp : (tripleSplitEquiv (S := S) B : ((ι → S) × (↥Bᶜ → S)) → _) =
      (MeasurableEquiv.prodAssoc (α := B → S) (β := ↥Bᶜ → S) (γ := ↥Bᶜ → S)) ∘
        (Prod.map e₂ id) := by
    ext ⟨x, y⟩ i <;>
      simp [tripleSplitEquiv, e₂, coordSplitMeasurableEquiv_apply, coordSplitEquiv_apply,
        MeasurableEquiv.prodAssoc]
  rw [ProbabilityMeasure.toMeasure_prod, hdecomp,
    ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (e₂.measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ e₂.measurable measurable_id, Measure.map_id,
    ProbabilityMeasure.toMeasure_pi,
    (measurePreserving_coordSplitMeasurableEquiv_pi μ B).map_eq,
    Measure.prodAssoc_prod]

private theorem kernel_prod_map_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) (η : Kernel α γ) [IsSFiniteKernel κ]
    [IsMarkovKernel η] : (κ ×ₖ η).map Prod.fst = κ := by
  ext a s hs
  rw [Kernel.map_apply _ measurable_fst, Measure.map_apply measurable_fst hs,
    ← Measure.map_apply measurable_fst hs, Kernel.prod_apply, Measure.map_fst_prod,
    measure_univ, one_smul]

private theorem kernel_prod_map_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) (η : Kernel α γ) [IsMarkovKernel κ]
    [IsSFiniteKernel η] : (κ ×ₖ η).map Prod.snd = η := by
  ext a s hs
  rw [Kernel.map_apply _ measurable_snd, Measure.map_apply measurable_snd hs,
    ← Measure.map_apply measurable_snd hs, Kernel.prod_apply, Measure.map_snd_prod,
    measure_univ, one_smul]

private theorem klDiv_fst_add_klDiv_snd_le_klDiv_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (τ : Measure (α × β)) [IsProbabilityMeasure τ]
    (π₁ : Measure α) [IsProbabilityMeasure π₁]
    (π₂ : Measure β) [IsProbabilityMeasure π₂] :
    klDiv τ.fst π₁ + klDiv τ.snd π₂ ≤ klDiv τ (π₁.prod π₂) := by
  have h1 : klDiv τ (π₁.prod π₂) = klDiv τ.fst π₁ + klDiv τ (τ.fst.prod π₂) := by
    conv_lhs => rw [← τ.disintegrate τ.condKernel, ← Measure.compProd_const (μ := π₁) (ν := π₂)]
    rw [InformationTheory.klDiv_compProd_eq_add τ.fst π₁ τ.condKernel (Kernel.const α π₂),
      τ.disintegrate τ.condKernel, Measure.compProd_const]
  have h2 : klDiv τ.snd π₂ ≤ klDiv τ (τ.fst.prod π₂) := by
    have hmap := klDiv_map_le τ (τ.fst.prod π₂) measurable_snd
    rwa [← Measure.snd, Measure.map_snd_prod, measure_univ, one_smul] at hmap
  rw [h1]
  exact add_le_add_right h2 _

/-- Marginal compatibility is necessary for `pairProjMap B ρ = (ν, θ)`. -/
private theorem marginal_eq_of_pairProjMap_eq {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] {B : Finset ι} {ρ : ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))}
    {ν θ : ProbabilityMeasure (ι → S)} (h : pairProjMap B ρ = (ν, θ)) :
    marginal ν B = marginal θ B := by
  have h1 : ρ.map Prod.fst = ν := congrArg Prod.fst h
  have h2 : ρ.map (fun q ↦ patchCoord Bᶜ q.1 q.2) = θ := congrArg Prod.snd h
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_marginal, toMeasure_marginal, ← h1, ← h2,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_coordProj B) measurable_fst,
    Measure.map_map (measurable_coordProj B) (measurable_patchCoord Bᶜ)]
  congr 1
  ext q i
  simp only [Function.comp_apply, coordProj_apply,
    patchCoord_apply_not_mem q.1 q.2 (Finset.notMem_compl.2 i.2)]

/-- Contraction-principle identification for `pairProjMap B` (`main.tex:380-406`). -/
theorem contractedRate_pairProjMap {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    TauCeti.Probability.contractedRate (pairProjMap (S := S) B)
      (TauCeti.Probability.sanovRate
        ((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ))) =
      relSanovRateGen μ B := by
  ext ⟨ν, θ⟩
  let πμ := ProbabilityMeasure.pi μ
  let μ_prod : ProbabilityMeasure ((ι → S) × (↥Bᶜ → S)) := πμ.prod (marginal πμ Bᶜ)
  let e₂ := coordSplitMeasurableEquiv (S := S) B
  let e₃ := tripleSplitEquiv (S := S) B
  let π_B : Measure (B → S) := (marginal πμ B : Measure (B → S))
  let π_Bc : Measure (↥Bᶜ → S) := (marginal πμ Bᶜ : Measure (↥Bᶜ → S))
  have hμ_map : (μ_prod : Measure ((ι → S) × (↥Bᶜ → S))).map e₃ = π_B.prod (π_Bc.prod π_Bc) :=
    map_tripleSplitEquiv_pi_prod μ B
  by_cases h_eq : marginal ν B = marginal θ B
  · rw [relSanovRateGen_of_eq μ B h_eq]
    have hne_Bc : Nonempty (↥Bᶜ → S) := by
      obtain ⟨x⟩ := ν.nonempty
      exact ⟨fun i ↦ x i.1⟩
    let ν_s : Measure ((B → S) × (↥Bᶜ → S)) := (ν : Measure (ι → S)).map e₂
    let θ_s : Measure ((B → S) × (↥Bᶜ → S)) := (θ : Measure (ι → S)).map e₂
    have hνs_prob : IsProbabilityMeasure ν_s :=
      (Measure.isProbabilityMeasure_map_iff e₂.measurable.aemeasurable).2 inferInstance
    have hθs_prob : IsProbabilityMeasure θ_s :=
      (Measure.isProbabilityMeasure_map_iff e₂.measurable.aemeasurable).2 inferInstance
    have he2_fst : Prod.fst ∘ (e₂ : (ι → S) → (B → S) × (↥Bᶜ → S)) = coordProj B :=
      funext fun x ↦ by simp [e₂, coordSplitMeasurableEquiv_apply, coordSplitEquiv_apply]
    have hνs_fst : ν_s.fst = (marginal ν B : Measure (B → S)) := by
      rw [Measure.fst, Measure.map_map measurable_fst e₂.measurable, he2_fst, toMeasure_marginal]
    have hθs_fst : θ_s.fst = (marginal θ B : Measure (B → S)) := by
      rw [Measure.fst, Measure.map_map measurable_fst e₂.measurable, he2_fst, toMeasure_marginal]
    have h_fst_eq : ν_s.fst = θ_s.fst := by rw [hνs_fst, hθs_fst, h_eq]
    have he2_inj : ∀ m₁ m₂ : Measure (ι → S), m₁.map e₂ = m₂.map e₂ → m₁ = m₂ := by
      intro m₁ m₂ hm
      have := congrArg (fun m ↦ m.map e₂.symm) hm
      simpa [Measure.map_map e₂.symm.measurable e₂.measurable] using this
    refine le_antisymm ?_ ?_
    · let κ := ν_s.condKernel ×ₖ θ_s.condKernel
      let ρ_s : Measure ((B → S) × ((↥Bᶜ → S) × (↥Bᶜ → S))) := ν_s.fst ⊗ₘ κ
      have hρs_prob : IsProbabilityMeasure ρ_s := inferInstance
      let ρ : ProbabilityMeasure ((ι → S) × (↥Bᶜ → S)) :=
        ⟨ρ_s.map e₃.symm,
          (Measure.isProbabilityMeasure_map_iff e₃.symm.measurable.aemeasurable).2 inferInstance⟩
      have hρ_fst : ρ.map Prod.fst = ν := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        refine he2_inj _ _ ?_
        have hcomp : (e₂ : (ι → S) → _) ∘ Prod.fst ∘ e₃.symm =
            (Prod.map id Prod.fst : (B → S) × ((↥Bᶜ → S) × (↥Bᶜ → S)) → _) := by
          rw [← Function.comp_assoc, ← tripleSplitEquiv_comp_fst B]
          ext t <;> simp [e₃]
        change ((ρ_s.map e₃.symm).map Prod.fst).map e₂ = ν_s
        rw [Measure.map_map e₂.measurable measurable_fst,
          Measure.map_map (e₂.measurable.comp measurable_fst) e₃.symm.measurable,
          show (e₂ ∘ Prod.fst) ∘ e₃.symm = (Prod.map id Prod.fst) from hcomp,
          ← Measure.compProd_map (μ := ν_s.fst) (κ := κ) measurable_fst,
          kernel_prod_map_fst, Measure.disintegrate]
      have hρ_snd : ρ.map (fun q ↦ patchCoord Bᶜ q.1 q.2) = θ := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        refine he2_inj _ _ ?_
        let g : ((ι → S) × (↥Bᶜ → S)) → (ι → S) := fun q ↦ patchCoord Bᶜ q.1 q.2
        have hg : Measurable g := measurable_patchCoord Bᶜ
        have hcomp : (e₂ : (ι → S) → _) ∘ g ∘ e₃.symm =
            (Prod.map id Prod.snd : (B → S) × ((↥Bᶜ → S) × (↥Bᶜ → S)) → _) := by
          rw [← Function.comp_assoc, ← tripleSplitEquiv_comp_patch B]
          ext t <;> simp [e₃]
        change ((ρ_s.map e₃.symm).map g).map e₂ = θ_s
        rw [Measure.map_map e₂.measurable hg,
          Measure.map_map (e₂.measurable.comp hg) e₃.symm.measurable,
          show (e₂ ∘ g) ∘ e₃.symm = (Prod.map id Prod.snd) from hcomp,
          ← Measure.compProd_map (μ := ν_s.fst) (κ := κ) measurable_snd,
          kernel_prod_map_snd, h_fst_eq, Measure.disintegrate]
      have hρ_mem : pairProjMap (S := S) B ρ = (ν, θ) := Prod.ext hρ_fst hρ_snd
      have hle := TauCeti.Probability.contractedRate_le (x := ρ)
        (f := pairProjMap (S := S) B) (I := TauCeti.Probability.sanovRate μ_prod)
      rw [hρ_mem] at hle
      refine hle.trans_eq ?_
      rw [TauCeti.Probability.sanovRate_def, ← klDiv_map_measurableEquiv e₃ (ρ : Measure _) _]
      have hρ_map : (ρ : Measure ((ι → S) × (↥Bᶜ → S))).map e₃ = ρ_s := by
        change (ρ_s.map e₃.symm).map e₃ = ρ_s
        rw [Measure.map_map e₃.measurable e₃.symm.measurable]
        simp
      rw [hρ_map, hμ_map, ← Measure.compProd_const (μ := π_B) (ν := π_Bc.prod π_Bc),
        TauCeti.klDiv_compProd_eq_add_lintegral, hνs_fst]
      simp only [Kernel.const_apply]
      have hm_kl : Measurable (fun u ↦ klDiv (ν_s.condKernel u) π_Bc) :=
        Kernel.measurable_klDiv ν_s.condKernel (Kernel.const _ π_Bc)
      have h_lin : ∫⁻ u, klDiv (κ u) (π_Bc.prod π_Bc) ∂(marginal ν B : Measure (B → S)) =
          ∫⁻ u, klDiv (ν_s.condKernel u) (Kernel.const (B → S) π_Bc u) ∂ν_s.fst +
            ∫⁻ u, klDiv (θ_s.condKernel u) (Kernel.const (B → S) π_Bc u) ∂θ_s.fst := by
        have hsum : (fun u ↦ klDiv (κ u) (π_Bc.prod π_Bc)) =
            fun u ↦ klDiv (ν_s.condKernel u) π_Bc + klDiv (θ_s.condKernel u) π_Bc := by
          ext u
          rw [Kernel.prod_apply, TauCeti.klDiv_prod_prod]
        simp only [Kernel.const_apply]
        rw [hsum, lintegral_add_left hm_kl, hνs_fst, hθs_fst, h_eq]
      rw [h_lin,
        ← TauCeti.klDiv_compProd_right (μ := ν_s.fst) (κ := ν_s.condKernel)
          (η := Kernel.const (B → S) π_Bc),
        ← TauCeti.klDiv_compProd_right (μ := θ_s.fst) (κ := θ_s.condKernel)
          (η := Kernel.const (B → S) π_Bc),
        ν_s.disintegrate ν_s.condKernel, θ_s.disintegrate θ_s.condKernel,
        Measure.compProd_const, Measure.compProd_const, hνs_fst, hθs_fst]
      have hmp₁ := klDiv_map_measurableEquiv e₂ (ν : Measure (ι → S))
        (marginalProd ν πμ B : Measure (ι → S))
      have hmp₂ := klDiv_map_measurableEquiv e₂ (θ : Measure (ι → S))
        (marginalProd θ πμ B : Measure (ι → S))
      rw [map_coordSplit_marginalProd] at hmp₁ hmp₂
      rw [← hmp₁, ← hmp₂, add_assoc]
    · rw [TauCeti.Probability.le_contractedRate_iff]
      intro ρ hρ
      rw [TauCeti.Probability.sanovRate_def, ← klDiv_map_measurableEquiv e₃ (ρ : Measure _) _]
      set ρ_s : Measure ((B → S) × ((↥Bᶜ → S) × (↥Bᶜ → S))) :=
        (ρ : Measure ((ι → S) × (↥Bᶜ → S))).map e₃
      have hρs_prob : IsProbabilityMeasure ρ_s :=
        (Measure.isProbabilityMeasure_map_iff e₃.measurable.aemeasurable).2 inferInstance
      have hρ_fst_eq : ρ.map Prod.fst = ν := congrArg Prod.fst hρ
      have hρ_snd_eq : ρ.map (fun q ↦ patchCoord Bᶜ q.1 q.2) = θ := congrArg Prod.snd hρ
      have hρs_map_fst : ρ_s.map (Prod.map id Prod.fst) = ν_s := by
        change ((ρ : Measure _).map e₃).map (Prod.map id Prod.fst) = ν_s
        rw [Measure.map_map (measurable_id.prodMap measurable_fst) e₃.measurable,
          tripleSplitEquiv_comp_fst, ← Measure.map_map e₂.measurable measurable_fst,
          ← ProbabilityMeasure.toMeasure_map, hρ_fst_eq]
      have hρs_map_snd : ρ_s.map (Prod.map id Prod.snd) = θ_s := by
        have hg : Measurable (fun q : (ι → S) × (↥Bᶜ → S) ↦ patchCoord Bᶜ q.1 q.2) :=
          measurable_patchCoord Bᶜ
        change ((ρ : Measure _).map e₃).map (Prod.map id Prod.snd) = θ_s
        rw [Measure.map_map (measurable_id.prodMap measurable_snd) e₃.measurable,
          tripleSplitEquiv_comp_patch, ← Measure.map_map e₂.measurable hg,
          ← ProbabilityMeasure.toMeasure_map, hρ_snd_eq]
      have hρs_fst : ρ_s.fst = (marginal ν B : Measure (B → S)) := by
        have hcomp : Prod.fst ∘ (e₃ : ((ι → S) × (↥Bᶜ → S)) → _) = coordProj B ∘ Prod.fst := rfl
        rw [Measure.fst, Measure.map_map measurable_fst e₃.measurable, hcomp,
          ← Measure.map_map (measurable_coordProj B) measurable_fst,
          ← ProbabilityMeasure.toMeasure_map, hρ_fst_eq, toMeasure_marginal]
      rw [hμ_map]
      conv_rhs =>
        rw [← ρ_s.disintegrate ρ_s.condKernel,
          ← Measure.compProd_const (μ := π_B) (ν := π_Bc.prod π_Bc)]
      rw [TauCeti.klDiv_compProd_eq_add_lintegral]
      simp only [Kernel.const_apply]
      have heq₁ : (fun u ↦ klDiv (ρ_s.condKernel u).fst π_Bc) =
          fun u ↦ klDiv ((ρ_s.condKernel.map Prod.fst) u) (Kernel.const (B → S) π_Bc u) := by
        ext u
        rw [Kernel.map_apply _ measurable_fst, Measure.fst, Kernel.const_apply]
      have h_lin_ge :
          ∫⁻ u, klDiv (ρ_s.condKernel u).fst π_Bc ∂ρ_s.fst +
              ∫⁻ u, klDiv (ρ_s.condKernel u).snd π_Bc ∂ρ_s.fst ≤
            ∫⁻ u, klDiv (ρ_s.condKernel u) (π_Bc.prod π_Bc) ∂ρ_s.fst := by
        rw [← lintegral_add_left]
        · exact lintegral_mono fun u ↦
            klDiv_fst_add_klDiv_snd_le_klDiv_prod (ρ_s.condKernel u) π_Bc π_Bc
        · rw [heq₁]
          exact Kernel.measurable_klDiv (ρ_s.condKernel.map Prod.fst) (Kernel.const _ π_Bc)
      have hterm₁ : ∫⁻ u, klDiv (ρ_s.condKernel u).fst π_Bc ∂ρ_s.fst =
          klDiv (ν : Measure (ι → S)) (marginalProd ν πμ B : Measure (ι → S)) := by
        rw [heq₁, ← TauCeti.klDiv_compProd_right, Measure.compProd_map measurable_fst,
          ρ_s.disintegrate ρ_s.condKernel, hρs_map_fst, Measure.compProd_const, hρs_fst,
          ← map_coordSplit_marginalProd ν πμ B, klDiv_map_measurableEquiv e₂]
      have hterm₂ : ∫⁻ u, klDiv (ρ_s.condKernel u).snd π_Bc ∂ρ_s.fst =
          klDiv (θ : Measure (ι → S)) (marginalProd θ πμ B : Measure (ι → S)) := by
        have heq₂ : (fun u ↦ klDiv (ρ_s.condKernel u).snd π_Bc) =
            fun u ↦ klDiv ((ρ_s.condKernel.map Prod.snd) u) (Kernel.const (B → S) π_Bc u) := by
          ext u
          rw [Kernel.map_apply _ measurable_snd, Measure.snd, Kernel.const_apply]
        rw [heq₂, ← TauCeti.klDiv_compProd_right, Measure.compProd_map measurable_snd,
          ρ_s.disintegrate ρ_s.condKernel, hρs_map_snd, Measure.compProd_const, hρs_fst, h_eq,
          ← map_coordSplit_marginalProd θ πμ B, klDiv_map_measurableEquiv e₂]
      rw [hρs_fst]
      have hadd := add_le_add_right (hterm₁ ▸ hterm₂ ▸ h_lin_ge)
        (klDiv (marginal ν B : Measure (B → S)) π_B)
      simpa only [add_assoc, hρs_fst] using hadd
  · rw [relSanovRateGen_of_ne μ B h_eq, TauCeti.Probability.contractedRate_apply]
    have hempty : (pairProjMap (S := S) B ⁻¹' {(ν, θ)} :
        Set (ProbabilityMeasure ((ι → S) × (↥Bᶜ → S)))) = ∅ := by
      ext ρ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hρ ↦ h_eq (marginal_eq_of_pairProjMap_eq hρ)
    rw [hempty]
    simp

/-- `relSanovRateGen μ B` is a good rate function on `ProbabilityMeasure (ι → S) ×
ProbabilityMeasure (ι → S)`. -/
theorem isGoodRateFunction_relSanovRateGen {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    TauCeti.Probability.IsGoodRateFunction (relSanovRateGen μ B) := by
  rw [← contractedRate_pairProjMap μ B]
  exact isGoodRateFunction_contractedRate_prob_prod
    (TauCeti.Probability.isGoodRateFunction_sanovRate_polish
      ((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ)))
    (continuous_pairProjMap B)

/-- `relSanovRate n μ A` is a good rate function. -/
theorem isGoodRateFunction_relSanovRate (n : ℕ) {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (A : PSet n) :
    TauCeti.Probability.IsGoodRateFunction (relSanovRate n μ A) :=
  isGoodRateFunction_relSanovRateGen μ (subPSet A.1)

end ContractionRate

end Papers.arxiv_2106_07279
