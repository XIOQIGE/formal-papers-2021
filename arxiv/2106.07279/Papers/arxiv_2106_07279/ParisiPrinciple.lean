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

public import Papers.arxiv_2106_07279.GibbsPrinciple
public import Papers.arxiv_2106_07279.ParisiOptimality

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Fin.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Parisi Variational Principle for the Nonhierarchical Perceptron GREM

Proof of Theorem 2.2 (`solution_T_Par`): for any continuous bounded `φ : (PSet n → S) →ᵇ ℝ`,
`gibbsValue n μ φ = ⨅ T : Chain n, chainGibbsValue n μ T φ` and
`= ⨅ T : Chain n, sInf ((fun m ↦ normalizedParisiFunctional n μ T m φ) '' parisiSimplex n)`.

The proof establishes the unified entropy-splitting inequality on sub-marginals, the flat-block
collapse property of `parisiPhi`, and an explicit chain-swap construction `R` permuting a target
subset `J₁` to the front of a flat Parisi block `[l, k]`. This repairs the gap in the source proof
of `\label{second_case}` (`main.tex` lines 789-807) where a positive derivative `\partial_k P^T`
only forces constancy back to the left endpoint `l` of the flat block containing `k` rather than
all the way to `l = 0`; combining the chain swap with KKT condition 3
(`stepKL_prefix_sum_eq_of_lt_succ`) at `l - 1` yields full feasibility `G^T(m*) ∈ feasibleSet n μ`.

## Main declarations

- `gibbsMeasure_mem_feasibleSet_of_isMinOn`: the generalized Gibbs measure of any minimizing chain
  `T` and Parisi minimizer `m*` satisfies all nonhierarchical constraints `C_J`.
- `gibbsValue_eq_iInf_chainGibbsValue`, `gibbsValue_eq_iInf_sInf_normalizedParisiFunctional`,
  `gibbsValue_eq_iInf_normalizedParisiFunctional`, `exists_chain_minimizer_gibbsValue`:
  Theorem 2.2 (`solution_T_Par`).

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 2: Theorem `\label{solution_T_Par}`, eq. `\label{free_en_Par}`.
- Section 4: Proof of Theorem `\label{solution_T_Par}` (`\label{upper_bound}`,
  First case `\label{deriv_non_pos}`-`\label{aswell}`, Second case `\label{T_tilde}`-`\label{bo1}`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2106_07279/ParisiCounterexamples.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ProbabilityTheory ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. Unified entropy splitting and sub-marginal projection bound -/

section EntropySplitting

private theorem toMeasure_marginal_marginalProd_eq_map {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] (ν : ProbabilityMeasure (ι → S)) (μ : ι → ProbabilityMeasure S)
    (B E : Finset ι) :
    (marginal (marginalProd ν (ProbabilityMeasure.pi μ) B) E : Measure (E → S)) =
      ((marginal ν (E ∩ B) : Measure (↥(E ∩ B) → S)).prod
        (marginal (ProbabilityMeasure.pi μ) (E \ B) : Measure (↥(E \ B) → S))).map
        (fun p : (↥(E ∩ B) → S) × (↥(E \ B) → S) ↦ fun e : E ↦
          if he : e.1 ∈ B then p.1 ⟨e.1, Finset.mem_inter.2 ⟨e.2, he⟩⟩
          else p.2 ⟨e.1, Finset.mem_sdiff.2 ⟨e.2, he⟩⟩) := by
  let Φ : ((↥(E ∩ B) → S) × (↥(E \ B) → S)) → (E → S) := fun p e ↦
    if he : e.1 ∈ B then p.1 ⟨e.1, Finset.mem_inter.2 ⟨e.2, he⟩⟩
    else p.2 ⟨e.1, Finset.mem_sdiff.2 ⟨e.2, he⟩⟩
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_iff.2 fun e ↦ ?_
    by_cases he : e.1 ∈ B
    · have hfn : (fun p : (↥(E ∩ B) → S) × (↥(E \ B) → S) ↦ Φ p e) =
          (fun q : ↥(E ∩ B) → S ↦ q ⟨e.1, Finset.mem_inter.2 ⟨e.2, he⟩⟩) ∘ Prod.fst := by
        ext p; simp [Φ, he]
      rw [hfn]
      exact (measurable_pi_apply _).comp measurable_fst
    · have hfn : (fun p : (↥(E ∩ B) → S) × (↥(E \ B) → S) ↦ Φ p e) =
          (fun q : ↥(E \ B) → S ↦ q ⟨e.1, Finset.mem_sdiff.2 ⟨e.2, he⟩⟩) ∘ Prod.snd := by
        ext p; simp [Φ, he]
      rw [hfn]
      exact (measurable_pi_apply _).comp measurable_snd
  have hEB : E ∩ B ⊆ B := Finset.inter_subset_right
  have hEc : E \ B ⊆ Bᶜ := fun x hx ↦ Finset.mem_compl.2 (Finset.mem_sdiff.1 hx).2
  have hcomp : Φ ∘ Prod.map (subCoordProj hEB) (subCoordProj hEc) =
      coordProj (S := S) E ∘ (coordSplitEquiv B).symm := by
    ext ⟨u, v⟩ e
    simp only [Function.comp_apply, Prod.map_apply, coordProj_apply, Φ]
    by_cases he : e.1 ∈ B
    · simp only [he, ↓reduceDIte, coordSplitEquiv_symm_apply_mem, subCoordProj_apply]
    · simp only [he, ↓reduceDIte, subCoordProj_apply]
      rw [coordSplitEquiv_symm_apply_not_mem B (u, v) he]
  rw [← toMeasure_marginal_map_subCoordProj ν hEB,
    ← toMeasure_marginal_map_subCoordProj (ProbabilityMeasure.pi μ) hEc,
    Measure.map_prod_map _ _ (measurable_subCoordProj hEB) (measurable_subCoordProj hEc),
    Measure.map_map hΦ_meas ((measurable_subCoordProj hEB).prodMap (measurable_subCoordProj hEc)),
    hcomp, toMeasure_marginal, toMeasure_marginalProd,
    Measure.map_map (measurable_coordProj E)
      (by
        have h1 : ((coordSplitEquiv (S := S) B).symm : (B → S) × (↥Bᶜ → S) → ι → S) =
            (coordSplitMeasurableEquiv (S := S) B).symm :=
          funext fun p ↦ (coordSplitMeasurableEquiv_symm_apply B p).symm
        rw [h1]; exact (coordSplitMeasurableEquiv B).symm.measurable)]

private theorem klDiv_marginal_eq_klDiv_marginal_add_klDiv_marginalProd
    {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [StandardBorelSpace S]
    (ν : ProbabilityMeasure (ι → S)) (μ : ι → ProbabilityMeasure S)
    {E B : Finset ι} (hBE : B ⊆ E) :
    klDiv (marginal ν E : Measure (E → S))
        (marginal (ProbabilityMeasure.pi μ) E : Measure (E → S)) =
      klDiv (marginal ν B : Measure (B → S))
        (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) +
      klDiv (marginal ν E : Measure (E → S))
        (marginal (marginalProd ν (ProbabilityMeasure.pi μ) B) E : Measure (E → S)) := by
  let B_E : Finset E := Finset.univ.filter fun e : E ↦ e.1 ∈ B
  have hcr := klDiv_eq_klDiv_marginal_add_klDiv_marginalProd (marginal ν E) (fun e : E ↦ μ e.1) B_E
  rw [← marginal_pi] at hcr
  let eB : (B_E → S) ≃ᵐ (B → S) :=
    { toFun := fun f y ↦ f ⟨⟨y.1, hBE y.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2⟩⟩
      invFun := fun g x ↦ g ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _ }
  have hmB (ρ : ProbabilityMeasure (ι → S)) :
      (marginal (marginal ρ E) B_E : Measure (B_E → S)).map eB =
        (marginal ρ B : Measure (B → S)) := by
    rw [toMeasure_marginal, toMeasure_marginal, toMeasure_marginal,
      Measure.map_map eB.measurable (measurable_coordProj B_E),
      Measure.map_map (eB.measurable.comp (measurable_coordProj B_E)) (measurable_coordProj E)]
    congr 1; ext x i; simp [coordProj_apply, eB]
  have hterm1 :
      klDiv (marginal (marginal ν E) B_E : Measure (B_E → S))
        (marginal (marginal (ProbabilityMeasure.pi μ) E) B_E : Measure (B_E → S)) =
      klDiv (marginal ν B : Measure (B → S))
        (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) := by
    rw [← hmB ν, ← hmB (ProbabilityMeasure.pi μ), klDiv_map_measurableEquiv]
  let eEB : (↥(E ∩ B) → S) ≃ᵐ (B → S) :=
    { toFun := fun f y ↦ f ⟨y.1, Finset.mem_inter.2 ⟨hBE y.2, y.2⟩⟩
      invFun := fun g x ↦ g ⟨x.1, (Finset.mem_inter.1 x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _ }
  let eEc : (↥(E \ B) → S) ≃ᵐ (↥B_Eᶜ → S) :=
    { toFun := fun f x ↦ f ⟨x.1.1, Finset.mem_sdiff.2 ⟨x.1.2, by
        simpa [B_E] using Finset.mem_compl.1 x.2⟩⟩
      invFun := fun g y ↦ g ⟨⟨y.1, (Finset.mem_sdiff.1 y.2).1⟩, by
        simpa [B_E] using (Finset.mem_sdiff.1 y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _ }
  have hmEc :
      (marginal (ProbabilityMeasure.pi μ) (E \ B) : Measure (↥(E \ B) → S)).map eEc =
        (marginal (marginal (ProbabilityMeasure.pi μ) E) B_Eᶜ : Measure (↥B_Eᶜ → S)) := by
    rw [toMeasure_marginal, toMeasure_marginal, toMeasure_marginal,
      Measure.map_map eEc.measurable (measurable_coordProj (E \ B)),
      Measure.map_map (measurable_coordProj B_Eᶜ) (measurable_coordProj E)]
    congr 1; ext x i; simp [coordProj_apply, eEc]
  have hmEB :
      (marginal ν B : Measure (B → S)).map eEB.symm =
        (marginal ν (E ∩ B) : Measure (↥(E ∩ B) → S)) := by
    rw [toMeasure_marginal, toMeasure_marginal,
      Measure.map_map eEB.symm.measurable (measurable_coordProj B)]
    congr 1; ext x i; simp [coordProj_apply, eEB]
  have hmB' :
      (marginal ν (E ∩ B) : Measure (↥(E ∩ B) → S)).map (eB.symm ∘ eEB) =
        (marginal (marginal ν E) B_E : Measure (B_E → S)) := by
    have heq_EB : (marginal ν (E ∩ B) : Measure (↥(E ∩ B) → S)).map eEB =
        (marginal ν B : Measure (B → S)) := by
      rw [← hmEB, Measure.map_map eEB.measurable eEB.symm.measurable,
        show (⇑eEB ∘ ⇑eEB.symm) = id from funext eEB.right_inv, Measure.map_id]
    rw [← Measure.map_map eB.symm.measurable eEB.measurable, heq_EB, ← hmB ν,
      Measure.map_map eB.symm.measurable eB.measurable,
      show (⇑eB.symm ∘ ⇑eB) = id from funext eB.left_inv, Measure.map_id]
  have hmp_eq :
      (marginalProd (marginal ν E) (marginal (ProbabilityMeasure.pi μ) E) B_E :
          Measure (E → S)) =
        (marginal (marginalProd ν (ProbabilityMeasure.pi μ) B) E : Measure (E → S)) := by
    rw [marginal_pi, toMeasure_marginal_marginalProd_eq_map ν μ B E, toMeasure_marginalProd,
      ← marginal_pi, ← hmB', ← hmEc,
      Measure.map_prod_map _ _ (eB.symm.measurable.comp eEB.measurable) eEc.measurable,
      Measure.map_map (by
        have h1 : ((coordSplitEquiv (S := S) B_E).symm : (B_E → S) × (↥B_Eᶜ → S) → E → S) =
            (coordSplitMeasurableEquiv (S := S) B_E).symm :=
          funext fun p ↦ (coordSplitMeasurableEquiv_symm_apply B_E p).symm
        rw [h1]; exact (coordSplitMeasurableEquiv B_E).symm.measurable)
        ((eB.symm.measurable.comp eEB.measurable).prodMap eEc.measurable)]
    congr 1
    ext ⟨u, v⟩ e
    simp only [Function.comp_apply, Prod.map_apply]
    by_cases he : e.1 ∈ B
    · have heB : e ∈ B_E := Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
      rw [coordSplitEquiv_symm_apply_mem B_E _ heB]
      simp [he, eB, eEB]
    · have heB : e ∉ B_E := by simp [B_E, he]
      rw [coordSplitEquiv_symm_apply_not_mem B_E _ heB]
      simp [he, eEc]
  rw [hterm1, hmp_eq] at hcr
  exact hcr

private theorem klDiv_marginal_le_add_klDiv_marginal_marginalProd
    {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [StandardBorelSpace S]
    (ν : ProbabilityMeasure (ι → S)) (μ : ι → ProbabilityMeasure S)
    {E A B : Finset ι} (hAE : A ⊆ E) :
    klDiv (marginal ν A : Measure (A → S))
        (marginal (ProbabilityMeasure.pi μ) A : Measure (A → S)) ≤
      klDiv (marginal ν (A ∩ B) : Measure (↥(A ∩ B) → S))
        (marginal (ProbabilityMeasure.pi μ) (A ∩ B) : Measure (↥(A ∩ B) → S)) +
      klDiv (marginal ν E : Measure (E → S))
        (marginal (marginalProd ν (ProbabilityMeasure.pi μ) B) E : Measure (E → S)) := by
  have h1 := klDiv_marginal_eq_klDiv_marginal_add_klDiv_marginalProd ν μ
    (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hmpA :
      (marginal (marginalProd ν (ProbabilityMeasure.pi μ) (A ∩ B)) A : Measure (A → S)) =
        (marginal (marginalProd ν (ProbabilityMeasure.pi μ) B) A : Measure (A → S)) := by
    rw [toMeasure_marginal_marginalProd_eq_map ν μ (A ∩ B) A,
      toMeasure_marginal_marginalProd_eq_map ν μ B A]
    let eI : (↥(A ∩ (A ∩ B)) → S) ≃ᵐ (↥(A ∩ B) → S) :=
      { toFun := fun f x ↦ f ⟨x.1, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 x.2).1, x.2⟩⟩
        invFun := fun g x ↦ g ⟨x.1, (Finset.mem_inter.1 x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _ }
    let eD : (↥(A \ (A ∩ B)) → S) ≃ᵐ (↥(A \ B) → S) :=
      { toFun := fun f x ↦ f ⟨x.1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 x.2).1,
          fun h ↦ (Finset.mem_sdiff.1 x.2).2 (Finset.mem_inter.1 h).2⟩⟩
        invFun := fun g x ↦ g ⟨x.1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 x.2).1,
          fun h ↦ (Finset.mem_sdiff.1 x.2).2
            (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 x.2).1, h⟩)⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _ }
    have hmI :
        (marginal ν (A ∩ (A ∩ B)) : Measure (↥(A ∩ (A ∩ B)) → S)).map eI =
          (marginal ν (A ∩ B) : Measure (↥(A ∩ B) → S)) := by
      rw [toMeasure_marginal, toMeasure_marginal,
        Measure.map_map eI.measurable (measurable_coordProj _)]
      congr 1; ext x i; simp [coordProj_apply, eI]
    have hmD :
        (marginal (ProbabilityMeasure.pi μ) (A \ (A ∩ B)) : Measure (↥(A \ (A ∩ B)) → S)).map eD =
          (marginal (ProbabilityMeasure.pi μ) (A \ B) : Measure (↥(A \ B) → S)) := by
      rw [toMeasure_marginal, toMeasure_marginal,
        Measure.map_map eD.measurable (measurable_coordProj _)]
      congr 1; ext x i; simp [coordProj_apply, eD]
    rw [← hmI, ← hmD, Measure.map_prod_map _ _ eI.measurable eD.measurable,
      Measure.map_map (by
        refine measurable_pi_iff.2 fun e ↦ ?_
        by_cases he : e.1 ∈ B
        · have hfn : (fun p : (↥(A ∩ B) → S) × (↥(A \ B) → S) ↦
              if he' : e.1 ∈ B then p.1 ⟨e.1, Finset.mem_inter.2 ⟨e.2, he'⟩⟩
              else p.2 ⟨e.1, Finset.mem_sdiff.2 ⟨e.2, he'⟩⟩) =
              (fun q : ↥(A ∩ B) → S ↦ q ⟨e.1, Finset.mem_inter.2 ⟨e.2, he⟩⟩) ∘ Prod.fst := by
            ext p; simp [he]
          rw [hfn]; exact (measurable_pi_apply _).comp measurable_fst
        · have hfn : (fun p : (↥(A ∩ B) → S) × (↥(A \ B) → S) ↦
              if he' : e.1 ∈ B then p.1 ⟨e.1, Finset.mem_inter.2 ⟨e.2, he'⟩⟩
              else p.2 ⟨e.1, Finset.mem_sdiff.2 ⟨e.2, he'⟩⟩) =
              (fun q : ↥(A \ B) → S ↦ q ⟨e.1, Finset.mem_sdiff.2 ⟨e.2, he⟩⟩) ∘ Prod.snd := by
            ext p; simp [he]
          rw [hfn]; exact (measurable_pi_apply _).comp measurable_snd)
        (eI.measurable.prodMap eD.measurable)]
    congr 1
    ext ⟨u, v⟩ e
    simp only [Function.comp_apply, Prod.map_apply]
    by_cases he : e.1 ∈ B
    · have heI : e.1 ∈ A ∩ B := Finset.mem_inter.2 ⟨e.2, he⟩
      simp [he, heI, eI]
    · have heI : e.1 ∉ A ∩ B := fun h ↦ he (Finset.mem_inter.1 h).2
      simp [he, heI, eD]
  have hpush :
      klDiv (marginal ν A : Measure (A → S))
          (marginal (marginalProd ν (ProbabilityMeasure.pi μ) B) A : Measure (A → S)) ≤
        klDiv (marginal ν E : Measure (E → S))
          (marginal (marginalProd ν (ProbabilityMeasure.pi μ) B) E : Measure (E → S)) := by
    rw [← toMeasure_marginal_map_subCoordProj ν hAE,
      ← toMeasure_marginal_map_subCoordProj (marginalProd ν (ProbabilityMeasure.pi μ) B) hAE]
    exact klDiv_map_le _ _ (measurable_subCoordProj hAE)
  rw [hmpA] at h1
  exact h1.trans_le (add_le_add le_rfl hpush)

end EntropySplitting

/-! ### 2. Block collapse and explicit chain swap -/

section BlockCollapseAndSwap

private def sdiffSplitEquiv {n : ℕ} {S : Type*} [MeasurableSpace S] (T : Chain n)
    {k : Fin n} {b : Fin (n + 1)} (hkb : k.succ ≤ b) :
    ((levelSet T k → S) × (↥(prefixPSet T b \ prefixPSet T k.succ) → S)) ≃ᵐ
      (↥(prefixPSet T b \ prefixPSet T k.castSucc) → S) where
  toFun p i :=
    if hi : i.1 ∈ levelSet T k then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 i.2).1, fun hs ↦
      hi ((Finset.mem_union.1 ((prefixPSet_succ T k) ▸ hs)).resolve_left
        (Finset.mem_sdiff.1 i.2).2)⟩⟩
  invFun w :=
    (fun j ↦ w ⟨j.1, Finset.mem_sdiff.2 ⟨prefixPSet_mono T hkb
      (levelSet_subset_prefixPSet_succ T k j.2),
      fun h ↦ (mem_levelSet.1 j.2).2 (mem_prefixPSet.1 h)⟩⟩,
     fun j ↦ w ⟨j.1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 j.2).1, fun hc ↦
      (Finset.mem_sdiff.1 j.2).2 (prefixPSet_mono T (Fin.castSucc_le_succ k) hc)⟩⟩)
  left_inv p := by
    ext j
    · simp [j.2]
    · have hj : j.1 ∉ levelSet T k := fun h ↦
        (Finset.mem_sdiff.1 j.2).2 (levelSet_subset_prefixPSet_succ T k h)
      simp [hj]
  right_inv w := by
    ext i; dsimp; split_ifs <;> rfl
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i.1 ∈ levelSet T k
    · convert (measurable_pi_apply (⟨i.1, hi⟩ : levelSet T k)).comp measurable_fst using 1
      ext p; have h₁ := mem_levelSet.1 hi; simp [h₁]
    · have hi' : i.1 ∈ prefixPSet T b \ prefixPSet T k.succ :=
        Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 i.2).1, fun hs ↦
          hi ((Finset.mem_union.1 ((prefixPSet_succ T k) ▸ hs)).resolve_left
            (Finset.mem_sdiff.1 i.2).2)⟩
      convert (measurable_pi_apply (⟨i.1, hi'⟩ :
        ↥(prefixPSet T b \ prefixPSet T k.succ))).comp measurable_snd using 1
      ext p; have h₁ : ¬ (i.1.1 ⊆ T.level k.succ ∧ ¬ i.1.1 ⊆ T.level k.castSucc) :=
        fun h ↦ hi (mem_levelSet.2 h)
      simp [h₁]
  measurable_invFun := (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)

private theorem patchCoord_sdiff_eq {n : ℕ} {S : Type*} [MeasurableSpace S] (T : Chain n)
    {k : Fin n} {b : Fin (n + 1)} (hkb : k.succ ≤ b) (x : PSet n → S) (y₁ : levelSet T k → S)
    (y₂ : ↥(prefixPSet T b \ prefixPSet T k.succ) → S) :
    patchCoord (prefixPSet T b \ prefixPSet T k.succ) (patchCoord (levelSet T k) x y₁) y₂ =
      patchCoord (prefixPSet T b \ prefixPSet T k.castSucc) x
        (sdiffSplitEquiv T hkb (y₁, y₂)) := by
  classical
  ext J
  by_cases hJ_c : J ∈ prefixPSet T b \ prefixPSet T k.castSucc
  · rw [patchCoord_apply_mem _ _ hJ_c]
    dsimp only [sdiffSplitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    by_cases hJ_L : J ∈ levelSet T k
    · have hJ_ns : J ∉ prefixPSet T b \ prefixPSet T k.succ := fun h ↦
        (Finset.mem_sdiff.1 h).2 (levelSet_subset_prefixPSet_succ T k hJ_L)
      simp only [hJ_L, ↓reduceDIte, patchCoord_apply_not_mem _ _ hJ_ns,
        patchCoord_apply_mem _ _ hJ_L]
    · have hJ_s : J ∈ prefixPSet T b \ prefixPSet T k.succ :=
        Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hJ_c).1, fun hs ↦
          hJ_L ((Finset.mem_union.1 ((prefixPSet_succ T k) ▸ hs)).resolve_left
            (Finset.mem_sdiff.1 hJ_c).2)⟩
      simp only [hJ_L, ↓reduceDIte, patchCoord_apply_mem _ _ hJ_s]
  · rw [patchCoord_apply_not_mem _ _ hJ_c]
    have hJ_ns : J ∉ prefixPSet T b \ prefixPSet T k.succ := fun h ↦ hJ_c
      (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 h).1, fun hc ↦
        (Finset.mem_sdiff.1 h).2 (prefixPSet_mono T (Fin.castSucc_le_succ k) hc)⟩)
    have hJ_nL : J ∉ levelSet T k := fun h ↦ hJ_c
      (Finset.mem_sdiff.2 ⟨prefixPSet_mono T hkb (levelSet_subset_prefixPSet_succ T k h),
        fun hc ↦ (mem_levelSet.1 h).2 (mem_prefixPSet.1 hc)⟩)
    rw [patchCoord_apply_not_mem _ _ hJ_ns, patchCoord_apply_not_mem _ _ hJ_nL]

private theorem measurePreserving_sdiff_split {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) {k : Fin n} {b : Fin (n + 1)}
    (hkb : k.succ ≤ b) :
    MeasurePreserving (sdiffSplitEquiv (S := S) T hkb)
      ((marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)).prod
        (marginal (productPSet μ) (prefixPSet T b \ prefixPSet T k.succ) :
          Measure (↥(prefixPSet T b \ prefixPSet T k.succ) → S)))
      (marginal (productPSet μ) (prefixPSet T b \ prefixPSet T k.castSucc) :
        Measure (↥(prefixPSet T b \ prefixPSet T k.castSucc) → S)) := by
  let D_s := prefixPSet T b \ prefixPSet T k.succ
  let D_c := prefixPSet T b \ prefixPSet T k.castSucc
  let e := sdiffSplitEquiv (S := S) T hkb
  simp_rw [toMeasure_marginal_productPSet]
  refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have hpre : e ⁻¹' Set.pi Set.univ s =
      (Set.univ.pi fun j : levelSet T k ↦ s ⟨j.1, Finset.mem_sdiff.2 ⟨prefixPSet_mono T hkb
        (levelSet_subset_prefixPSet_succ T k j.2),
        fun hc ↦ (mem_levelSet.1 j.2).2 (mem_prefixPSet.1 hc)⟩⟩) ×ˢ
      (Set.univ.pi fun j : D_s ↦ s ⟨j.1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 j.2).1,
        fun hc ↦ (Finset.mem_sdiff.1 j.2).2
          (prefixPSet_mono T (Fin.castSucc_le_succ k) hc)⟩⟩) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hj := h ⟨j.1, Finset.mem_sdiff.2 ⟨prefixPSet_mono T hkb
          (levelSet_subset_prefixPSet_succ T k j.2),
          fun hc ↦ (mem_levelSet.1 j.2).2 (mem_prefixPSet.1 hc)⟩⟩
        dsimp only [e, sdiffSplitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at hj
        simp only [j.2, ↓reduceDIte] at hj
        exact hj
      · have hj := h ⟨j.1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 j.2).1, fun hc ↦
          (Finset.mem_sdiff.1 j.2).2 (prefixPSet_mono T (Fin.castSucc_le_succ k) hc)⟩⟩
        have hnj : j.1 ∉ levelSet T k := fun hL ↦
          (Finset.mem_sdiff.1 j.2).2 (levelSet_subset_prefixPSet_succ T k hL)
        dsimp only [e, sdiffSplitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at hj
        simp only [hnj, ↓reduceDIte] at hj
        exact hj
    · rintro ⟨hu, hv⟩ i
      dsimp only [e, sdiffSplitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      split_ifs with hi
      · exact hu ⟨i.1, hi⟩
      · exact hv ⟨i.1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 i.2).1, fun hs ↦
          hi ((Finset.mem_union.1 ((prefixPSet_succ T k) ▸ hs)).resolve_left
            (Finset.mem_sdiff.1 i.2).2)⟩⟩
  let s' : PSet n → Set S := fun i ↦ if hi : i ∈ D_c then s ⟨i, hi⟩ else Set.univ
  have hprod (C : Finset (PSet n)) (hC : C ⊆ D_c) :
      (∏ i : C, (μ i.1 : Measure S) (s ⟨i.1, hC i.2⟩)) = ∏ i ∈ C, (μ i : Measure S) (s' i) :=
    (Fintype.prod_congr _ _ fun i ↦ by dsimp only [s']; simp [hC i.2]).trans
      (Finset.prod_coe_sort C fun i ↦ (μ i : Measure S) (s' i))
  have hsub_L : levelSet T k ⊆ D_c := fun J hJ ↦
    Finset.mem_sdiff.2 ⟨prefixPSet_mono T hkb (levelSet_subset_prefixPSet_succ T k hJ),
      fun hc ↦ (mem_levelSet.1 hJ).2 (mem_prefixPSet.1 hc)⟩
  have hsub_s : D_s ⊆ D_c := fun J hJ ↦
    Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hJ).1, fun hc ↦
      (Finset.mem_sdiff.1 hJ).2 (prefixPSet_mono T (Fin.castSucc_le_succ k) hc)⟩
  have hdisj : Disjoint (levelSet T k) D_s := Finset.disjoint_left.2 fun J hL hs ↦
    (Finset.mem_sdiff.1 hs).2 (levelSet_subset_prefixPSet_succ T k hL)
  have hunion : levelSet T k ∪ D_s = D_c := by
    ext J; simp only [Finset.mem_union, Finset.mem_sdiff, D_s, D_c]
    constructor
    · rintro (hL | ⟨hb, hs⟩)
      · exact ⟨prefixPSet_mono T hkb (levelSet_subset_prefixPSet_succ T k hL),
          fun hc ↦ (mem_levelSet.1 hL).2 (mem_prefixPSet.1 hc)⟩
      · exact ⟨hb, fun hc ↦ hs (prefixPSet_mono T (Fin.castSucc_le_succ k) hc)⟩
    · rintro ⟨hb, hc⟩
      by_cases hs : J ∈ prefixPSet T k.succ
      · exact Or.inl ((Finset.mem_union.1 ((prefixPSet_succ T k) ▸ hs)).resolve_left hc)
      · exact Or.inr ⟨hb, hs⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, hprod _ Subset.rfl, hprod _ hsub_L,
    hprod _ hsub_s, ← hunion, Finset.prod_union hdisj]

private theorem parisiPhi_block_collapse {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (φ : (PSet n → S) →ᵇ ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ (r : ℕ) (a b : Fin (n + 1)), b.1 - a.1 = r → a ≤ b →
      (∀ i : Fin n, a.1 ≤ i.1 → i.1 < b.1 → m i = c) →
      ∀ x : PSet n → S,
        parisiPhi μ T m φ a x =
          c⁻¹ * Real.log (∫ y : ↥(prefixPSet T b \ prefixPSet T a) → S,
            Real.exp (c * parisiPhi μ T m φ b
              (patchCoord (prefixPSet T b \ prefixPSet T a) x y))
            ∂(marginal (productPSet μ) (prefixPSet T b \ prefixPSet T a) :
              Measure (↥(prefixPSet T b \ prefixPSet T a) → S)))
  | 0, a, b, hr, hab, _, x => by
    have heq : a = b := Fin.ext (by have := Fin.le_def.1 hab; omega)
    subst heq
    have hpatch (y : ↥(prefixPSet T a \ prefixPSet T a) → S) :
        patchCoord (prefixPSet T a \ prefixPSet T a) x y = x := by
      ext J; exact patchCoord_apply_not_mem x y (by simp)
    simp_rw [hpatch, integral_const, probReal_univ, one_smul,
      Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  | r + 1, a, b, hr, hab, hconst, x => by
    have hkn : a.1 < n := by
      have : a.1 < b.1 := by have := Fin.le_def.1 hab; omega
      exact lt_of_lt_of_le this (Fin.is_le b)
    let k : Fin n := ⟨a.1, hkn⟩
    have hka : k.castSucc = a := Fin.ext rfl
    have hkb : k.succ ≤ b := Fin.le_def.2 (by simp only [Fin.val_succ, k]; omega)
    have hmk : m k = c := hconst k (by simp [k]) (by simp [k]; omega)
    have hih (z : PSet n → S) :
        parisiPhi μ T m φ k.succ z =
          c⁻¹ * Real.log (∫ y₂ : ↥(prefixPSet T b \ prefixPSet T k.succ) → S,
            Real.exp (c * parisiPhi μ T m φ b
              (patchCoord (prefixPSet T b \ prefixPSet T k.succ) z y₂))
            ∂(marginal (productPSet μ) (prefixPSet T b \ prefixPSet T k.succ) :
              Measure (↥(prefixPSet T b \ prefixPSet T k.succ) → S))) :=
      parisiPhi_block_collapse μ T hm φ hc r k.succ b (by simp [k]; omega) hkb
        (fun i hi1 hi2 ↦ hconst i (by simp [k] at hi1 ⊢; omega) hi2) z
    let D_s := prefixPSet T b \ prefixPSet T k.succ
    let D_c := prefixPSet T b \ prefixPSet T k.castSucc
    let μ_L : Measure (levelSet T k → S) := (marginal (productPSet μ) (levelSet T k) : Measure _)
    let μ_s : Measure (D_s → S) := (marginal (productPSet μ) D_s : Measure _)
    let μ_c : Measure (D_c → S) := (marginal (productPSet μ) D_c : Measure _)
    have hmp := measurePreserving_sdiff_split (S := S) μ T hkb
    have hint_prod : Integrable (fun p : (levelSet T k → S) × (D_s → S) ↦
        Real.exp (c * parisiPhi μ T m φ b (patchCoord D_s (patchCoord (levelSet T k) x p.1) p.2)))
        (μ_L.prod μ_s) := by
      refine Integrable.of_bound ?_ (Real.exp (c * ‖φ‖)) (Filter.Eventually.of_forall fun p ↦ ?_)
      · have hcm : Continuous (fun p : (levelSet T k → S) × (D_s → S) ↦
            patchCoord D_s (patchCoord (levelSet T k) x p.1) p.2) :=
          (continuous_patchCoord D_s).comp
            (((continuous_patchCoord_snd (levelSet T k) x).comp continuous_fst).prodMk
              continuous_snd)
        exact (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_parisiPhi μ T hm φ b).comp hcm))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_parisiPhi_le μ T hm φ b _)) hc.le)
    have hinner_pos (y₁ : levelSet T k → S) :
        0 < ∫ y₂ : D_s → S,
          Real.exp (c * parisiPhi μ T m φ b (patchCoord D_s (patchCoord (levelSet T k) x y₁) y₂))
          ∂μ_s := by
      have hint_y : Integrable (fun y₂ : D_s → S ↦ Real.exp (c * parisiPhi μ T m φ b
          (patchCoord D_s (patchCoord (levelSet T k) x y₁) y₂))) μ_s :=
        Integrable.of_bound
          (Real.continuous_exp.comp (continuous_const.mul ((continuous_parisiPhi μ T hm φ b).comp
            (continuous_patchCoord_snd D_s _)))).aestronglyMeasurable
          (Real.exp (c * ‖φ‖)) (Filter.Eventually.of_forall fun y₂ ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (abs_parisiPhi_le μ T hm φ b _)) hc.le))
      refine lt_of_lt_of_le (Real.exp_pos (-(c * ‖φ‖))) ?_
      simpa using integral_mono (integrable_const _) hint_y fun y₂ ↦ Real.exp_le_exp.2 (by
        have := (abs_le.1 (abs_parisiPhi_le μ T hm φ b
          (patchCoord D_s (patchCoord (levelSet T k) x y₁) y₂))).1
        nlinarith)
    have hstep_int :
        (∫ y₁ : levelSet T k → S, Real.exp (c * parisiPhi μ T m φ k.succ
            (patchCoord (levelSet T k) x y₁)) ∂μ_L) =
          ∫ w : D_c → S, Real.exp (c * parisiPhi μ T m φ b (patchCoord D_c x w)) ∂μ_c := by
      have hcongr : (fun y₁ : levelSet T k → S ↦
          Real.exp (c * parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y₁))) =
          fun y₁ ↦ ∫ y₂ : D_s → S,
            Real.exp (c * parisiPhi μ T m φ b (patchCoord D_s (patchCoord (levelSet T k) x y₁) y₂))
            ∂μ_s := by
        ext y₁
        rw [hih (patchCoord (levelSet T k) x y₁), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
          Real.exp_log (hinner_pos y₁)]
      rw [hcongr, ← integral_prod _ hint_prod]
      have hcomp2 : (fun p : (levelSet T k → S) × (D_s → S) ↦
          Real.exp (c * parisiPhi μ T m φ b
            (patchCoord D_s (patchCoord (levelSet T k) x p.1) p.2))) =
          fun p ↦ Real.exp (c * parisiPhi μ T m φ b
            (patchCoord D_c x (sdiffSplitEquiv T hkb p))) := by
        ext ⟨y₁, y₂⟩; rw [patchCoord_sdiff_eq T hkb x y₁ y₂]
      rw [hcomp2]
      exact hmp.integral_comp' (g := fun w : D_c → S ↦
        Real.exp (c * parisiPhi μ T m φ b (patchCoord D_c x w)))
    rw [← hka, parisiPhi_castSucc, hmk, hstep_int]

private theorem exists_swapChain {n : ℕ} (T : Chain n) {l k : Fin n} (hlk : l < k)
    {J : PSet n} (hJ_k : J ∈ levelSet T k) :
    ∃ (R : Chain n) (rJ : Fin n),
      (∀ r : Fin (n + 1), r ≤ l.castSucc → R.level r = T.level r) ∧
      (∀ r : Fin (n + 1), k.succ ≤ r → R.level r = T.level r) ∧
      R.level rJ.succ = T.level l.castSucc ∪ J.1 := by
  classical
  have hJk_sub : J.1 ⊆ T.level k.succ := (mem_levelSet.1 hJ_k).1
  have hJk_not : ¬ J.1 ⊆ T.level k.castSucc := (mem_levelSet.1 hJ_k).2
  let J₁ : Finset (Fin n) := J.1 \ T.level l.castSucc
  have hJ₁_ne : J₁.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    exact hJk_not (hne.trans (T.strictMono.monotone (Fin.castSucc_le_castSucc_iff.2 hlk.le)))
  let p : ℕ := J₁.card
  have hp_pos : 0 < p := Finset.card_pos.2 hJ₁_ne
  let Mset : Finset (Fin n) := T.level k.succ \ (T.level l.castSucc ∪ J₁)
  let q : ℕ := Mset.card
  have hdisj_LJ : Disjoint (T.level l.castSucc) J₁ := disjoint_sdiff_self_right
  have hdisj_LM : Disjoint (T.level l.castSucc ∪ J₁) Mset := disjoint_sdiff_self_right
  have hunion_LJ : T.level l.castSucc ∪ J₁ = T.level l.castSucc ∪ J.1 :=
    Finset.union_sdiff_self_eq_union
  have hsub_LJ : T.level l.castSucc ∪ J₁ ⊆ T.level k.succ := by
    rw [hunion_LJ]
    exact Finset.union_subset (T.strictMono.monotone (Fin.castSucc_le_succ k |>.trans'
      (Fin.castSucc_le_castSucc_iff.2 hlk.le))) hJk_sub
  have hunion_all : T.level l.castSucc ∪ J₁ ∪ Mset = T.level k.succ :=
    Finset.union_sdiff_of_subset hsub_LJ
  have hcard_sum : l.1 + p + q = k.1 + 1 := by
    have h1 := congrArg Finset.card hunion_all
    rw [Finset.card_union_of_disjoint hdisj_LM, Finset.card_union_of_disjoint hdisj_LJ,
      T.card_level, T.card_level] at h1
    simpa [p, q] using h1
  let u : Fin p ≃o J₁ := J₁.orderIsoOfFin rfl
  let v : Fin q ≃o Mset := Mset.orderIsoOfFin rfl
  let Rlevel (r : Fin (n + 1)) : Finset (Fin n) :=
    if r.1 ≤ l.1 then T.level r
    else if r.1 ≤ l.1 + p then
      T.level l.castSucc ∪ (Finset.univ.filter fun a : Fin p ↦ a.1 < r.1 - l.1).image
        (fun a ↦ (u a : Fin n))
    else if r.1 ≤ k.1 + 1 then
      T.level l.castSucc ∪ J₁ ∪ (Finset.univ.filter fun b : Fin q ↦ b.1 < r.1 - (l.1 + p)).image
        (fun b ↦ (v b : Fin n))
    else T.level r
  have hR_le (r : Fin (n + 1)) (hr : r ≤ l.castSucc) : Rlevel r = T.level r := by
    have h1 : r.1 ≤ l.1 := by simpa [Fin.le_def] using hr
    simp [Rlevel, h1]
  have hR_ge (r : Fin (n + 1)) (hr : k.succ ≤ r) : Rlevel r = T.level r := by
    have hr' : k.1 + 1 ≤ r.1 := by simpa [Fin.le_def] using hr
    rcases eq_or_lt_of_le hr' with heq | hgt
    · by_cases hq0 : q = 0
      · have hnl : ¬ r.1 ≤ l.1 := by omega
        have hle : r.1 ≤ l.1 + p := by omega
        have hfilt : (Finset.univ.filter fun a : Fin p ↦ a.1 < r.1 - l.1) = Finset.univ :=
          Finset.filter_eq_self.2 fun a _ ↦ by omega
        have him : Finset.univ.image (fun a : Fin p ↦ (u a : Fin n)) = J₁ := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (u a).2, fun hz ↦ ⟨u.symm ⟨z, hz⟩, by simp⟩⟩
        simp only [Rlevel, hnl, hle, ↓reduceIte, hfilt, him]
        rw [← Finset.union_empty (T.level l.castSucc ∪ J₁),
          ← (Finset.card_eq_zero.1 hq0 : Mset = ∅), hunion_all,
          show k.succ = r from Fin.ext (by simp [heq])]
      · have hnl : ¬ r.1 ≤ l.1 := by omega
        have hnl' : ¬ r.1 ≤ l.1 + p := by omega
        have hfilt : (Finset.univ.filter fun b : Fin q ↦ b.1 < r.1 - (l.1 + p)) = Finset.univ :=
          Finset.filter_eq_self.2 fun b _ ↦ by omega
        have him : Finset.univ.image (fun b : Fin q ↦ (v b : Fin n)) = Mset := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (v b).2, fun hz ↦ ⟨v.symm ⟨z, hz⟩, by simp⟩⟩
        have hle : r.1 ≤ k.1 + 1 := heq.symm.le
        simp only [Rlevel, hnl, hnl', hle, ↓reduceIte, hfilt, him]
        rw [hunion_all, show k.succ = r from Fin.ext (by simp [heq])]
    · dsimp only [Rlevel]
      split_ifs <;> first | rfl | omega
  have hR_step (r : Fin n) :
      ∃ z : Fin n, z ∉ Rlevel r.castSucc ∧ Rlevel r.succ = insert z (Rlevel r.castSucc) := by
    by_cases h1 : r.1 + 1 ≤ l.1
    · have hc : Rlevel r.castSucc = T.level r.castSucc := by simp [Rlevel, (by omega : r.1 ≤ l.1)]
      have hs : Rlevel r.succ = T.level r.succ := by simp [Rlevel, h1]
      have hss : T.level r.castSucc ⊂ T.level r.succ := T.strictMono Fin.castSucc_lt_succ
      have hcard_d : (T.level r.succ \ T.level r.castSucc).card = 1 := by
        rw [Finset.card_sdiff_of_subset hss.subset, T.card_level, T.card_level]; simp
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard_d
      have hwd : w ∈ T.level r.succ \ T.level r.castSucc := by
        rw [hw]; exact Finset.mem_singleton_self w
      have hw_not : w ∉ T.level r.castSucc := (Finset.mem_sdiff.1 hwd).2
      have hsub : T.level r.succ = insert w (T.level r.castSucc) := by
        ext x; simp only [Finset.mem_insert]
        constructor
        · intro hx
          by_cases hxc : x ∈ T.level r.castSucc
          · exact Or.inr hxc
          · have hxd : x ∈ T.level r.succ \ T.level r.castSucc := Finset.mem_sdiff.2 ⟨hx, hxc⟩
            rw [hw, Finset.mem_singleton] at hxd; exact Or.inl hxd
        · rintro (rfl | hxc); exacts [(Finset.mem_sdiff.1 hwd).1, hss.subset hxc]
      exact ⟨w, hc ▸ hw_not, by rw [hs, hc, hsub]⟩
    · by_cases h2 : r.1 + 1 ≤ l.1 + p
      · let a0 : Fin p := ⟨r.1 - l.1, by omega⟩
        have hs : Rlevel r.succ =
            T.level l.castSucc ∪ (Finset.univ.filter fun a : Fin p ↦ a.1 < r.1 + 1 - l.1).image
              (fun a ↦ (u a : Fin n)) := by
          dsimp only [Rlevel]
          split_ifs <;> try (exfalso; simp only [Fin.val_succ] at *; omega)
          rfl
        have hfilt : (Finset.univ.filter fun a : Fin p ↦ a.1 < r.1 + 1 - l.1) =
            insert a0 (Finset.univ.filter fun a : Fin p ↦ a.1 < r.1 - l.1) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ha; rcases eq_or_lt_of_le (by omega : a.1 ≤ r.1 - l.1) with heq | hlt
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr hlt
          · rintro (rfl | ha)
            · dsimp [a0]; omega
            · omega
        have hc : Rlevel r.castSucc =
            T.level l.castSucc ∪ (Finset.univ.filter fun a : Fin p ↦ a.1 < r.1 - l.1).image
              (fun a ↦ (u a : Fin n)) := by
          by_cases hrl : r.1 = l.1
          · rw [hR_le r.castSucc (Fin.le_def.2 (by simp [hrl]))]
            have hfe : (Finset.univ.filter fun a : Fin p ↦ a.1 < r.1 - l.1) = ∅ := by
              ext a; simp [hrl]
            rw [hfe, Finset.image_empty, Finset.union_empty,
              show r.castSucc = l.castSucc from Fin.ext (by simp [hrl])]
          · dsimp only [Rlevel]
            split_ifs <;> try (exfalso; simp only [Fin.val_castSucc] at *; omega)
            rfl
        have hz_not : (u a0 : Fin n) ∉ Rlevel r.castSucc := by
          rw [hc, Finset.mem_union, not_or]
          refine ⟨Finset.disjoint_right.1 hdisj_LJ (u a0).2, ?_⟩
          rw [Finset.mem_image]
          rintro ⟨a, ha, heq⟩
          have ha_eq : a = a0 := u.injective (Subtype.ext heq)
          have ha_lt := (Finset.mem_filter.1 ha).2
          rw [ha_eq] at ha_lt; simp [a0] at ha_lt
        refine ⟨(u a0 : Fin n), hz_not, ?_⟩
        rw [hs, hc, hfilt, Finset.image_insert, Finset.union_insert]
      · by_cases h3 : r.1 + 1 ≤ k.1 + 1
        · let b0 : Fin q := ⟨r.1 - (l.1 + p), by omega⟩
          have hs : Rlevel r.succ =
              T.level l.castSucc ∪ J₁ ∪
                (Finset.univ.filter fun b : Fin q ↦ b.1 < r.1 + 1 - (l.1 + p)).image
                  (fun b ↦ (v b : Fin n)) := by
            dsimp only [Rlevel]
            split_ifs <;> try (exfalso; simp only [Fin.val_succ] at *; omega)
            rfl
          have hfilt : (Finset.univ.filter fun b : Fin q ↦ b.1 < r.1 + 1 - (l.1 + p)) =
              insert b0 (Finset.univ.filter fun b : Fin q ↦ b.1 < r.1 - (l.1 + p)) := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hb; rcases eq_or_lt_of_le (by omega : b.1 ≤ r.1 - (l.1 + p)) with heq | hlt
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr hlt
            · rintro (rfl | hb)
              · dsimp [b0]; omega
              · omega
          have hc : Rlevel r.castSucc =
              T.level l.castSucc ∪ J₁ ∪
                (Finset.univ.filter fun b : Fin q ↦ b.1 < r.1 - (l.1 + p)).image
                  (fun b ↦ (v b : Fin n)) := by
            by_cases hrp : r.1 = l.1 + p
            · dsimp only [Rlevel]
              have hrnl : ¬ r.castSucc.1 ≤ l.1 := by simp [hrp]; omega
              have hrle : r.castSucc.1 ≤ l.1 + p := by simp [hrp]
              have hfe_a : (Finset.univ.filter fun a : Fin p ↦ a.1 < r.castSucc.1 - l.1) =
                  Finset.univ := Finset.filter_eq_self.2 fun a _ ↦ by simp [hrp]
              have him_a : Finset.univ.image (fun a : Fin p ↦ (u a : Fin n)) = J₁ := by
                ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (u a).2, fun hz ↦ ⟨u.symm ⟨z, hz⟩, by simp⟩⟩
              have hfe_b : (Finset.univ.filter fun b : Fin q ↦ b.1 < r.1 - (l.1 + p)) = ∅ := by
                ext b; simp [hrp]
              simp only [hrnl, hrle, ↓reduceIte, hfe_a, him_a, hfe_b, Finset.image_empty,
                Finset.union_empty]
            · dsimp only [Rlevel]
              split_ifs <;> try (exfalso; simp only [Fin.val_castSucc] at *; omega)
              rfl
          have hz_not : (v b0 : Fin n) ∉ Rlevel r.castSucc := by
            rw [hc, Finset.mem_union, not_or]
            refine ⟨Finset.disjoint_right.1 hdisj_LM (v b0).2, ?_⟩
            rw [Finset.mem_image]
            rintro ⟨b, hb, heq⟩
            have hb_eq : b = b0 := v.injective (Subtype.ext heq)
            have hb_lt := (Finset.mem_filter.1 hb).2
            rw [hb_eq] at hb_lt; simp [b0] at hb_lt
          refine ⟨(v b0 : Fin n), hz_not, ?_⟩
          rw [hs, hc, hfilt, Finset.image_insert, Finset.union_insert]
        · have hc : Rlevel r.castSucc = T.level r.castSucc :=
            hR_ge r.castSucc (Fin.le_def.2 (by simp; omega))
          have hs : Rlevel r.succ = T.level r.succ :=
            hR_ge r.succ (Fin.le_def.2 (by simp; omega))
          have hss : T.level r.castSucc ⊂ T.level r.succ := T.strictMono Fin.castSucc_lt_succ
          have hcard_d : (T.level r.succ \ T.level r.castSucc).card = 1 := by
            rw [Finset.card_sdiff_of_subset hss.subset, T.card_level, T.card_level]; simp
          obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard_d
          have hwd : w ∈ T.level r.succ \ T.level r.castSucc := by
            rw [hw]; exact Finset.mem_singleton_self w
          have hw_not : w ∉ T.level r.castSucc := (Finset.mem_sdiff.1 hwd).2
          have hsub : T.level r.succ = insert w (T.level r.castSucc) := by
            ext x; simp only [Finset.mem_insert]
            constructor
            · intro hx
              by_cases hxc : x ∈ T.level r.castSucc
              · exact Or.inr hxc
              · have hxd : x ∈ T.level r.succ \ T.level r.castSucc := Finset.mem_sdiff.2 ⟨hx, hxc⟩
                rw [hw, Finset.mem_singleton] at hxd; exact Or.inl hxd
            · rintro (rfl | hxc); exacts [(Finset.mem_sdiff.1 hwd).1, hss.subset hxc]
          exact ⟨w, hc ▸ hw_not, by rw [hs, hc, hsub]⟩
  have hR_strict : StrictMono Rlevel := Fin.strictMono_iff_lt_succ.2 fun r ↦ by
    obtain ⟨z, hz_not, h_ins⟩ := hR_step r
    rw [h_ins]; exact Finset.ssubset_insert hz_not
  have hR_card : ∀ r : Fin (n + 1), (Rlevel r).card = r.1 := by
    intro r
    induction r using Fin.induction with
    | zero => rw [hR_le 0 (Fin.zero_le _), T.level_zero, Finset.card_empty]; rfl
    | succ r ih =>
      obtain ⟨z, hz_not, h_ins⟩ := hR_step r
      rw [h_ins, Finset.card_insert_of_notMem hz_not, ih]; rfl
  let R : Chain n :=
    { level := Rlevel
      level_zero := by rw [hR_le 0 (Fin.zero_le _), T.level_zero]
      level_last := by
        rw [hR_ge (Fin.last n) (Fin.le_last _), T.level_last]
      strictMono := hR_strict
      card_level := hR_card }
  have hrJ_lt : l.1 + p - 1 < n := by
    have : l.1 + p ≤ k.1 + 1 := by omega
    have := k.isLt; omega
  let rJ : Fin n := ⟨l.1 + p - 1, hrJ_lt⟩
  have hrJ_val : rJ.succ.1 = l.1 + p := by simp [rJ]; omega
  refine ⟨R, rJ, hR_le, hR_ge, ?_⟩
  change Rlevel rJ.succ = T.level l.castSucc ∪ J.1
  have hr1 : ¬ rJ.succ.1 ≤ l.1 := by omega
  have hr2 : rJ.succ.1 ≤ l.1 + p := hrJ_val.le
  have hfilt : (Finset.univ.filter fun a : Fin p ↦ a.1 < l.1 + p - l.1) = Finset.univ :=
    Finset.filter_eq_self.2 fun a _ ↦ by omega
  have him : Finset.univ.image (fun a : Fin p ↦ (u a : Fin n)) = J₁ := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (u a).2, fun hz ↦ ⟨u.symm ⟨z, hz⟩, by simp⟩⟩
  simp only [Rlevel, hr1, hr2, ↓reduceIte]
  rw [hrJ_val, hfilt, him, hunion_LJ]

private theorem parisiPhi_eq_of_ge {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S)
    {R T : Chain n} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (φ : (PSet n → S) →ᵇ ℝ) {k : Fin n}
    (hge : ∀ r : Fin (n + 1), k.succ ≤ r → R.level r = T.level r) :
    ∀ (d : ℕ) (r : Fin (n + 1)), n - r.1 = d → k.succ ≤ r →
      ∀ x : PSet n → S, parisiPhi μ R m φ r x = parisiPhi μ T m φ r x
  | 0, r, hd, _, x => by
    have hr : r = Fin.last n := Fin.ext (by simp; omega); subst hr
    simp [parisiPhi_last]
  | d + 1, r, hd, hrk, x => by
    have hrn : r.1 < n := by omega
    let j : Fin n := ⟨r.1, hrn⟩
    have hj : j.castSucc = r := Fin.ext rfl
    have hjs : k.succ ≤ j.succ := hrk.trans (Fin.castSucc_le_succ j)
    have hL : levelSet R j = levelSet T j := by
      ext J; simp only [mem_levelSet, hge j.castSucc (hj ▸ hrk), hge j.succ hjs]
    let eL : (levelSet T j → S) ≃ᵐ (levelSet R j → S) :=
      { toFun := fun y i ↦ y ⟨i.1, hL ▸ i.2⟩
        invFun := fun y i ↦ y ⟨i.1, hL.symm ▸ i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _ }
    have hm_L : (marginal (productPSet μ) (levelSet R j) : Measure (levelSet R j → S)) =
        (marginal (productPSet μ) (levelSet T j) : Measure (levelSet T j → S)).map eL := by
      rw [toMeasure_marginal, toMeasure_marginal,
        Measure.map_map eL.measurable (measurable_coordProj (levelSet T j))]
      congr 1; ext x i; simp [coordProj_apply, eL]
    have hcont : Continuous (fun y : levelSet R j → S ↦
        Real.exp (m j * parisiPhi μ R m φ j.succ (patchCoord (levelSet R j) x y))) :=
      Real.continuous_exp.comp (continuous_const.mul ((continuous_parisiPhi μ R hm φ j.succ).comp
        (continuous_patchCoord_snd (levelSet R j) x)))
    have hpatch (y : levelSet T j → S) :
        patchCoord (levelSet R j) x (eL y) = patchCoord (levelSet T j) x y := by
      ext J
      by_cases hJ : J ∈ levelSet T j
      · have hJR : J ∈ levelSet R j := hL ▸ hJ
        rw [patchCoord_apply_mem _ _ hJR, patchCoord_apply_mem _ _ hJ]; rfl
      · have hJR : J ∉ levelSet R j := fun h ↦ hJ (hL ▸ h)
        rw [patchCoord_apply_not_mem _ _ hJR, patchCoord_apply_not_mem _ _ hJ]
    rw [← hj, parisiPhi_castSucc, parisiPhi_castSucc, hm_L,
      integral_map eL.measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [hpatch y, parisiPhi_eq_of_ge μ hm φ hge d j.succ (by simp [j]; omega) hjs]

private theorem parisiPhi_eq_of_le_block {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S)
    {R T : Chain n} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (φ : (PSet n → S) →ᵇ ℝ)
    {l k : Fin n} (hlk : l ≤ k)
    (hle : ∀ r : Fin (n + 1), r ≤ l.castSucc → R.level r = T.level r)
    (hge : ∀ r : Fin (n + 1), k.succ ≤ r → R.level r = T.level r)
    (hconst : ∀ i : Fin n, l ≤ i → i ≤ k → m i = m l) :
    ∀ (d : ℕ) (r : Fin (n + 1)), l.castSucc.1 - r.1 = d → r ≤ l.castSucc →
      ∀ x : PSet n → S, parisiPhi μ R m φ r x = parisiPhi μ T m φ r x
  | 0, r, hd, hrl, x => by
    have hr : r = l.castSucc := Fin.ext (by have := Fin.le_def.1 hrl; omega)
    subst hr
    have hk_eq (z : PSet n → S) :
        parisiPhi μ R m φ k.succ z = parisiPhi μ T m φ k.succ z :=
      parisiPhi_eq_of_ge μ hm φ hge (n - k.succ.1) k.succ rfl le_rfl z
    have hD : prefixPSet R k.succ \ prefixPSet R l.castSucc =
        prefixPSet T k.succ \ prefixPSet T l.castSucc := by
      simp only [prefixPSet_def, hle l.castSucc le_rfl, hge k.succ le_rfl]
    let D_R := prefixPSet R k.succ \ prefixPSet R l.castSucc
    let D_T := prefixPSet T k.succ \ prefixPSet T l.castSucc
    have hDRT : D_R = D_T := hD
    let eD : (D_T → S) ≃ᵐ (D_R → S) :=
      { toFun := fun y i ↦ y ⟨i.1, hDRT ▸ i.2⟩
        invFun := fun y i ↦ y ⟨i.1, hDRT.symm ▸ i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _ }
    have hm_D : (marginal (productPSet μ) D_R : Measure (D_R → S)) =
        (marginal (productPSet μ) D_T : Measure (D_T → S)).map eD := by
      rw [toMeasure_marginal, toMeasure_marginal,
        Measure.map_map eD.measurable (measurable_coordProj D_T)]
      congr 1; ext x i; simp [coordProj_apply, eD]
    have hcont : Continuous (fun y : D_R → S ↦
        Real.exp (m l * parisiPhi μ R m φ k.succ (patchCoord D_R x y))) :=
      Real.continuous_exp.comp (continuous_const.mul ((continuous_parisiPhi μ R hm φ k.succ).comp
        (continuous_patchCoord_snd D_R x)))
    have hpatch (y : D_T → S) : patchCoord D_R x (eD y) = patchCoord D_T x y := by
      ext J
      by_cases hJ : J ∈ D_T
      · have hJR : J ∈ D_R := hDRT ▸ hJ
        rw [patchCoord_apply_mem _ _ hJR, patchCoord_apply_mem _ _ hJ]; rfl
      · have hJR : J ∉ D_R := fun h ↦ hJ (hDRT ▸ h)
        rw [patchCoord_apply_not_mem _ _ hJR, patchCoord_apply_not_mem _ _ hJ]
    have hlk_c : l.castSucc ≤ k.succ := Fin.le_def.2 (by simp; omega)
    have hconst' (i : Fin n) (h1 : l.castSucc.1 ≤ i.1) (h2 : i.1 < k.succ.1) : m i = m l :=
      hconst i (Fin.le_def.2 (by simpa using h1)) (Fin.le_def.2 (by simpa [Fin.val_succ] using h2))
    rw [parisiPhi_block_collapse μ R hm φ (hm l) (k.succ.1 - l.castSucc.1) l.castSucc k.succ rfl
        hlk_c hconst' x,
      parisiPhi_block_collapse μ T hm φ (hm l) (k.succ.1 - l.castSucc.1) l.castSucc k.succ rfl
        hlk_c hconst' x,
      show prefixPSet R k.succ \ prefixPSet R l.castSucc = D_R from rfl,
      show prefixPSet T k.succ \ prefixPSet T l.castSucc = D_T from rfl,
      hm_D, integral_map eD.measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [hpatch y, hk_eq]
  | d + 1, r, hd, hrl, x => by
    have hrl_lt : r.1 < l.castSucc.1 := by have := Fin.le_def.1 hrl; omega
    have hrn : r.1 < n := lt_of_lt_of_le hrl_lt (Fin.is_le l.castSucc)
    let j : Fin n := ⟨r.1, hrn⟩
    have hj : j.castSucc = r := Fin.ext rfl
    have hjs : j.succ ≤ l.castSucc :=
      Fin.le_def.2 (by simp only [Fin.val_succ, Fin.val_castSucc, j] at *; omega)
    have hL : levelSet R j = levelSet T j := by
      ext J; simp only [mem_levelSet, hle j.castSucc (hj ▸ hrl), hle j.succ hjs]
    let eL : (levelSet T j → S) ≃ᵐ (levelSet R j → S) :=
      { toFun := fun y i ↦ y ⟨i.1, hL ▸ i.2⟩
        invFun := fun y i ↦ y ⟨i.1, hL.symm ▸ i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _ }
    have hm_L : (marginal (productPSet μ) (levelSet R j) : Measure (levelSet R j → S)) =
        (marginal (productPSet μ) (levelSet T j) : Measure (levelSet T j → S)).map eL := by
      rw [toMeasure_marginal, toMeasure_marginal,
        Measure.map_map eL.measurable (measurable_coordProj (levelSet T j))]
      congr 1; ext x i; simp [coordProj_apply, eL]
    have hcont : Continuous (fun y : levelSet R j → S ↦
        Real.exp (m j * parisiPhi μ R m φ j.succ (patchCoord (levelSet R j) x y))) :=
      Real.continuous_exp.comp (continuous_const.mul ((continuous_parisiPhi μ R hm φ j.succ).comp
        (continuous_patchCoord_snd (levelSet R j) x)))
    have hpatch (y : levelSet T j → S) :
        patchCoord (levelSet R j) x (eL y) = patchCoord (levelSet T j) x y := by
      ext J
      by_cases hJ : J ∈ levelSet T j
      · have hJR : J ∈ levelSet R j := hL ▸ hJ
        rw [patchCoord_apply_mem _ _ hJR, patchCoord_apply_mem _ _ hJ]; rfl
      · have hJR : J ∉ levelSet R j := fun h ↦ hJ (hL ▸ h)
        rw [patchCoord_apply_not_mem _ _ hJR, patchCoord_apply_not_mem _ _ hJ]
    rw [← hj, parisiPhi_castSucc, parisiPhi_castSucc, hm_L,
      integral_map eL.measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [hpatch y, parisiPhi_eq_of_le_block μ hm φ hlk hle hge hconst d j.succ
      (by simp only [Fin.val_succ, Fin.val_castSucc, j] at *; omega) hjs]

private theorem fin_sum_sub_Icc {n : ℕ} (f : Fin (n + 1) → ℝ) {l k : Fin n} (hlk : l ≤ k) :
    (∑ i ∈ Finset.Icc l k, (f i.succ - f i.castSucc)) = f k.succ - f l.castSucc := by
  have aux : ∀ r : ℕ, ∀ k' : Fin n, l ≤ k' → k'.1 - l.1 = r →
      (∑ i ∈ Finset.Icc l k', (f i.succ - f i.castSucc)) = f k'.succ - f l.castSucc := by
    intro r; induction r with
    | zero =>
      intro k' hlk' hk0
      have heq : l = k' := Fin.ext (by have := Fin.le_def.1 hlk'; omega)
      subst heq; simp
    | succ r ih =>
      intro k' hlk' hkr
      have hk_gt : l.1 < k'.1 := by omega
      let k0 : Fin n := ⟨k'.1 - 1, by omega⟩
      have hk0_le : l ≤ k0 := Fin.le_def.2 (by simp [k0]; omega)
      have hk0_lt : k0 < k' := Fin.lt_def.2 (by simp [k0]; omega)
      have hIcc : Finset.Icc l k' = insert k' (Finset.Icc l k0) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : l.1 ≤ i.1 := Fin.le_def.1 h1
          have h2' : i.1 ≤ k'.1 := Fin.le_def.1 h2
          rcases eq_or_lt_of_le h2' with heq | hlt
          · exact Or.inl heq
          · exact Or.inr ⟨Fin.le_def.2 h1', Fin.le_def.2 (by dsimp [k0]; omega)⟩
        · rintro (heq | ⟨h1, h2⟩)
          · exact ⟨Fin.le_def.2 (by have := Fin.le_def.1 hlk'; omega), Fin.le_def.2 (by omega)⟩
          · exact ⟨h1, Fin.le_def.2 (by
              have : i.1 ≤ k0.1 := Fin.le_def.1 h2; dsimp [k0] at *; omega)⟩
      have hk_not : k' ∉ Finset.Icc l k0 := by
        simp only [Finset.mem_Icc, not_and]; intro _; exact not_le_of_gt hk0_lt
      rw [hIcc, Finset.sum_insert hk_not, ih k0 hk0_le (by simp [k0]; omega),
        show k0.succ = k'.castSucc from Fin.ext (by simp [k0]; omega)]
      ring
  exact aux (k.1 - l.1) k hlk rfl

private theorem swapChain_functional_and_gibbsMeasure_eq {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) {R T : Chain n} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (φ : (PSet n → S) →ᵇ ℝ) {l k : Fin n} (hlk : l ≤ k)
    (hle : ∀ r : Fin (n + 1), r ≤ l.castSucc → R.level r = T.level r)
    (hge : ∀ r : Fin (n + 1), k.succ ≤ r → R.level r = T.level r)
    (hconst : ∀ i : Fin n, l ≤ i → i ≤ k → m i = m l) :
    normalizedParisiFunctional n μ R m φ = normalizedParisiFunctional n μ T m φ ∧
      gibbsMeasure μ R m hm φ = gibbsMeasure μ T m hm φ := by
  have hphi_le (r : Fin (n + 1)) (hr : r ≤ l.castSucc) (x : PSet n → S) :
      parisiPhi μ R m φ r x = parisiPhi μ T m φ r x :=
    parisiPhi_eq_of_le_block μ hm φ hlk hle hge hconst (l.castSucc.1 - r.1) r rfl hr x
  have hphi_ge (r : Fin (n + 1)) (hr : k.succ ≤ r) (x : PSet n → S) :
      parisiPhi μ R m φ r x = parisiPhi μ T m φ r x :=
    parisiPhi_eq_of_ge μ hm φ hge (n - r.1) r rfl hr x
  have hfunc : normalizedParisiFunctional n μ R m φ = normalizedParisiFunctional n μ T m φ := by
    simp only [normalizedParisiFunctional_def, parisiFunctional_def, parisiPhiZero_def]
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact hphi_le 0 (Fin.zero_le _) x
  refine ⟨hfunc, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_gibbsMeasure, toMeasure_gibbsMeasure, gibbsRawMeasure_def, gibbsRawMeasure_def]
  congr 1; ext x; rw [gibbsDensity_def, gibbsDensity_def]; congr 2
  let S_lt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i < l
  let S_mid : Finset (Fin n) := Finset.Icc l k
  let S_gt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k < i
  have hdisj1 : Disjoint S_lt S_mid := Finset.disjoint_left.2 fun i h1 h2 ↦
    not_lt_of_ge (Finset.mem_Icc.1 h2).1 (Finset.mem_filter.1 h1).2
  have hdisj2 : Disjoint (S_lt ∪ S_mid) S_gt := Finset.disjoint_left.2 fun i h1 h2 ↦ by
    have hik := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with hlt | hmid
    · exact not_lt_of_ge ((Finset.mem_filter.1 hlt).2.le.trans hlk) hik
    · exact not_lt_of_ge (Finset.mem_Icc.1 hmid).2 hik
  have hunion : S_lt ∪ S_mid ∪ S_gt = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ,
      true_and, iff_true, S_lt, S_mid, S_gt]
    rcases lt_or_ge i l with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt i k with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hsum_split (C : Chain n) :
      (∑ i : Fin n, m i * (parisiPhi μ C m φ i.succ x - parisiPhi μ C m φ i.castSucc x)) =
        (∑ i ∈ S_lt, m i * (parisiPhi μ C m φ i.succ x - parisiPhi μ C m φ i.castSucc x)) +
        (∑ i ∈ S_mid, m i * (parisiPhi μ C m φ i.succ x - parisiPhi μ C m φ i.castSucc x)) +
        (∑ i ∈ S_gt, m i * (parisiPhi μ C m φ i.succ x - parisiPhi μ C m φ i.castSucc x)) := by
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hsum_lt :
      (∑ i ∈ S_lt, m i * (parisiPhi μ R m φ i.succ x - parisiPhi μ R m φ i.castSucc x)) =
        ∑ i ∈ S_lt, m i * (parisiPhi μ T m φ i.succ x - parisiPhi μ T m φ i.castSucc x) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i < l := (Finset.mem_filter.1 hi).2
    have h1 : i.succ ≤ l.castSucc :=
      Fin.le_def.2 (by simpa [Fin.val_succ, Fin.val_castSucc] using hil)
    rw [hphi_le i.succ h1 x, hphi_le i.castSucc ((Fin.castSucc_le_succ i).trans h1) x]
  have hsum_gt :
      (∑ i ∈ S_gt, m i * (parisiPhi μ R m φ i.succ x - parisiPhi μ R m φ i.castSucc x)) =
        ∑ i ∈ S_gt, m i * (parisiPhi μ T m φ i.succ x - parisiPhi μ T m φ i.castSucc x) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : k < i := (Finset.mem_filter.1 hi).2
    have h1 : k.succ ≤ i.castSucc :=
      Fin.le_def.2 (by simpa [Fin.val_succ, Fin.val_castSucc] using hik)
    rw [hphi_ge i.castSucc h1 x, hphi_ge i.succ (h1.trans (Fin.castSucc_le_succ i)) x]
  have hsum_mid (C : Chain n) :
      (∑ i ∈ S_mid, m i * (parisiPhi μ C m φ i.succ x - parisiPhi μ C m φ i.castSucc x)) =
        m l * (parisiPhi μ C m φ k.succ x - parisiPhi μ C m φ l.castSucc x) := by
    rw [show (∑ i ∈ S_mid,
          m i * (parisiPhi μ C m φ i.succ x - parisiPhi μ C m φ i.castSucc x)) =
        ∑ i ∈ Finset.Icc l k,
          m l * (parisiPhi μ C m φ i.succ x - parisiPhi μ C m φ i.castSucc x) from
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hconst i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2],
      ← Finset.mul_sum, fin_sum_sub_Icc (fun r ↦ parisiPhi μ C m φ r x) hlk]
  rw [hsum_split R, hsum_split T, hsum_lt, hsum_gt, hsum_mid R, hsum_mid T,
    hphi_ge k.succ le_rfl x, hphi_le l.castSucc le_rfl x]

end BlockCollapseAndSwap

/-! ### 3. Main Theorem 2.2 (`solution_T_Par`): Parisi Variational Principle -/

section MainTheorem

private theorem klDiv_marginal_subPSet_le_of_not_nonempty {n : ℕ} {S : Type*} [MeasurableSpace S]
    (G : ProbabilityMeasure (PSet n → S)) (μ : PSet n → ProbabilityMeasure S)
    {J₀ : Finset (Fin n)} (hJ₀ : ¬ J₀.Nonempty) :
    klDiv (marginal G (subPSet J₀) : Measure (subPSet J₀ → S))
        (marginal (productPSet μ) (subPSet J₀) : Measure (subPSet J₀ → S)) ≤
      ENNReal.ofReal ((J₀.card : ℝ) / (n : ℝ) * Real.log 2) := by
  rw [Finset.not_nonempty_iff_eq_empty] at hJ₀
  have hsub0 : subPSet J₀ = ∅ := by rw [hJ₀, subPSet_empty]
  have heq : (marginal G (subPSet J₀) : Measure (subPSet J₀ → S)) =
      (marginal (productPSet μ) (subPSet J₀) : Measure (subPSet J₀ → S)) := by
    have : Subsingleton (subPSet J₀ → S) := ⟨fun _ _ ↦ funext fun i ↦ by
      have hi : i.1 ∈ (∅ : Finset (PSet n)) := hsub0 ▸ i.2
      exact absurd hi (Finset.notMem_empty _)⟩
    refine Measure.ext fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hs, measure_univ, measure_univ]
  rw [heq, klDiv_self]; exact bot_le

private theorem constraintSet_of_stepKL_le {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) {m : Fin n → ℝ} (hm_pos : ∀ i, 0 < m i)
    (φ : (PSet n → S) →ᵇ ℝ) {J : PSet n} {k : Fin n} (hJk : J ∈ levelSet T k)
    (hk_deriv : (stepKL μ T m hm_pos φ k).toReal ≤ Real.log 2 / (n : ℝ))
    (ih : ∀ J₀ : Finset (Fin n), J₀.card < J.1.card →
      klDiv (marginal (gibbsMeasure μ T m hm_pos φ) (subPSet J₀) : Measure (subPSet J₀ → S))
          (marginal (productPSet μ) (subPSet J₀) : Measure (subPSet J₀ → S)) ≤
        ENNReal.ofReal ((J₀.card : ℝ) / (n : ℝ) * Real.log 2)) :
    gibbsMeasure μ T m hm_pos φ ∈ constraintSet n μ J.1 := by
  classical
  let G := gibbsMeasure μ T m hm_pos φ
  have hJk_sub : J.1 ⊆ T.level k.succ := (mem_levelSet.1 hJk).1
  have hJk_not : ¬ J.1 ⊆ T.level k.castSucc := (mem_levelSet.1 hJk).2
  let J₀ : Finset (Fin n) := J.1 ∩ T.level k.castSucc
  have hJ₀_ssub : J₀ ⊂ J.1 := by
    rw [Finset.ssubset_iff_of_subset Finset.inter_subset_left]
    obtain ⟨a, haJ, ha_not⟩ := Finset.not_subset.1 hJk_not
    exact ⟨a, haJ, fun h ↦ ha_not (Finset.mem_inter.1 h).2⟩
  have hJ₀_kl := ih J₀ (Finset.card_lt_card hJ₀_ssub)
  have hstep_le :
      klDiv (marginal G (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
          (marginal (marginalProd G (productPSet μ) (prefixPSet T k.castSucc))
            (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) ≤
        ENNReal.ofReal (Real.log 2 / (n : ℝ)) := by
    rw [show G = gibbsMeasure μ T m hm_pos φ from rfl,
      ← gibbsPrefixMarginal_def μ T m hm_pos φ k.succ,
      ← stepKL_def, stepKL_eq_ofReal, ← toReal_stepKL]
    exact ENNReal.ofReal_le_ofReal hk_deriv
  have hsub_A : subPSet J.1 ⊆ prefixPSet T k.succ := by
    rw [prefixPSet_def]; exact subPSet_mono hJk_sub
  have hinter : subPSet J.1 ∩ prefixPSet T k.castSucc = subPSet J₀ := by
    ext A; simp only [Finset.mem_inter, mem_subPSet, mem_prefixPSet, Finset.subset_inter_iff, J₀]
  have hsplit := klDiv_marginal_le_add_klDiv_marginal_marginalProd G μ hsub_A
    (B := prefixPSet T k.castSucc)
  rw [hinter, ← productPSet_def] at hsplit
  rw [mem_constraintSet, psetMarginal_def, psetMarginal_def]
  refine hsplit.trans ((add_le_add hJ₀_kl hstep_le).trans ?_)
  have hnn1 : 0 ≤ (J₀.card : ℝ) / (n : ℝ) * Real.log 2 := by positivity
  have hnn2 : 0 ≤ Real.log 2 / (n : ℝ) := by positivity
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hJ₀_add : (J₀.card : ℝ) + 1 ≤ (J.1.card : ℝ) := by
    exact_mod_cast Finset.card_lt_card hJ₀_ssub
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hlog0 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  calc (J₀.card : ℝ) / (n : ℝ) * Real.log 2 + Real.log 2 / (n : ℝ)
      = ((J₀.card : ℝ) + 1) / (n : ℝ) * Real.log 2 := by ring
    _ ≤ (J.1.card : ℝ) / (n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hJ₀_add hn0.le) hlog0

private theorem constraintSet_of_stepKL_gt {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (φ : (PSet n → S) →ᵇ ℝ)
    (hT_min : ∀ R : Chain n, chainGibbsValue n μ T φ ≤ chainGibbsValue n μ R φ)
    {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (hmin : IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m)
    (hminP : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m)
    {J : PSet n} {k : Fin n} (hJk : J ∈ levelSet T k)
    (hk_gt : Real.log 2 / (n : ℝ) < (stepKL μ T m (mem_parisiSimplex.1 hm).1 φ k).toReal)
    (ih : ∀ J₀ : Finset (Fin n), J₀.card < J.1.card →
      klDiv (marginal (gibbsMeasure μ T m (mem_parisiSimplex.1 hm).1 φ) (subPSet J₀) :
          Measure (subPSet J₀ → S))
          (marginal (productPSet μ) (subPSet J₀) : Measure (subPSet J₀ → S)) ≤
        ENNReal.ofReal ((J₀.card : ℝ) / (n : ℝ) * Real.log 2)) :
    gibbsMeasure μ T m (mem_parisiSimplex.1 hm).1 φ ∈ constraintSet n μ J.1 := by
  classical
  have hm_pos := (mem_parisiSimplex.1 hm).1
  have hm_mono := (mem_parisiSimplex.1 hm).2.1
  let G := gibbsMeasure μ T m hm_pos φ
  have hJk_not : ¬ J.1 ⊆ T.level k.castSucc := (mem_levelSet.1 hJk).2
  let s : Finset (Fin n) :=
    Finset.univ.filter fun l : Fin n ↦ l ≤ k ∧ ∀ i : Fin n, l ≤ i → i ≤ k → m i = m k
  have hs_ne : s.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl,
    fun i h1 h2 ↦ by rw [le_antisymm h2 h1]⟩⟩
  obtain ⟨l, hl_mem, hl_min⟩ : ∃ l ∈ s, ∀ j ∈ s, l ≤ j :=
    ⟨s.min' hs_ne, Finset.min'_mem s hs_ne, fun j hj ↦ Finset.min'_le s j hj⟩
  have hlk_le : l ≤ k := (Finset.mem_filter.1 hl_mem).2.1
  have hconst_k : ∀ i : Fin n, l ≤ i → i ≤ k → m i = m k := (Finset.mem_filter.1 hl_mem).2.2
  have hconst_l : ∀ i : Fin n, l ≤ i → i ≤ k → m i = m l := fun i hi1 hi2 ↦
    (hconst_k i hi1 hi2).trans (hconst_k l le_rfl hlk_le).symm
  have hlk : l < k := by
    refine lt_of_le_of_ne hlk_le fun heq ↦ ?_
    have hleft : ∀ j : Fin n, j < k → m j < m k := by
      intro j hjk
      refine lt_of_le_of_ne (hm_mono hjk.le) fun hmj ↦ ?_
      have hj_mem : j ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk.le,
        fun i hij hik ↦ le_antisymm (hm_mono hik) (hmj ▸ hm_mono hij)⟩
      have hj_le : l ≤ j := hl_min j hj_mem
      rw [heq] at hj_le
      exact not_le_of_gt hjk hj_le
    exact not_le_of_gt hk_gt (stepKL_le_of_left_endpoint μ T hm φ hminP hleft)
  obtain ⟨R, rJ, hR_le, hR_ge, hR_J⟩ := exists_swapChain T hlk hJk
  have hswap := swapChain_functional_and_gibbsMeasure_eq μ hm_pos φ hlk_le hR_le hR_ge hconst_l
  have hm_R_min :
      IsMinOn (fun m' ↦ normalizedParisiFunctional n μ R m' φ) (parisiSimplex n) m := by
    intro m' hm'
    calc normalizedParisiFunctional n μ R m φ
        = normalizedParisiFunctional n μ T m φ := hswap.1
      _ = chainGibbsValue n μ T φ :=
          (chainGibbsValue_eq_normalizedParisiFunctional_of_isMinOn μ T hn hm φ hmin).symm
      _ ≤ chainGibbsValue n μ R φ := hT_min R
      _ ≤ normalizedParisiFunctional n μ R m' φ :=
          chainGibbsValue_le_normalizedParisiFunctional μ R hn hm' φ
  have hR_feas : gibbsMeasure μ R m hm_pos φ ∈ chainFeasibleSet n μ R :=
    gibbsMeasure_mem_chainFeasibleSet_of_isMinOn μ R hm φ
      (fun m' hm' ↦ by
        have h1 := hm_R_min hm'
        change normalizedParisiFunctional n μ R m φ ≤
          normalizedParisiFunctional n μ R m' φ at h1
        simp only [normalizedParisiFunctional_def] at h1
        change parisiFunctional n μ R m φ ≤ parisiFunctional n μ R m' φ
        linarith)
  rw [hswap.2] at hR_feas
  have hG_E : G ∈ constraintSet n μ (T.level l.castSucc ∪ J.1) := by
    have := (mem_chainFeasibleSet n μ R G).1 hR_feas rJ
    rwa [hR_J] at this
  let E := subPSet (T.level l.castSucc ∪ J.1)
  let B := prefixPSet T l.castSucc
  let J₁ : Finset (Fin n) := J.1 \ T.level l.castSucc
  let J₀ : Finset (Fin n) := J.1 ∩ T.level l.castSucc
  have hJ₁_ne : J₁.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    exact hJk_not (hne.trans (T.strictMono.monotone (Fin.castSucc_le_castSucc_iff.2 hlk.le)))
  have hcard_J : J₀.card + J₁.card = J.1.card := Finset.card_inter_add_card_sdiff _ _
  have hcard_E : (T.level l.castSucc ∪ J.1).card = l.1 + J₁.card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint
      disjoint_sdiff_self_right, T.card_level, Fin.val_castSucc]
  have hkl_E :
      klDiv (marginal G E : Measure (E → S))
          (marginal (productPSet μ) E : Measure (E → S)) ≤
        ENNReal.ofReal (((l.1 + J₁.card : ℕ) : ℝ) / (n : ℝ) * Real.log 2) := by
    rw [mem_constraintSet, psetMarginal_def, psetMarginal_def, hcard_E] at hG_E
    exact hG_E
  have hkl_B :
      klDiv (marginal G B : Measure (B → S))
          (marginal (productPSet μ) B : Measure (B → S)) =
        ENNReal.ofReal ((l.1 : ℝ) / (n : ℝ) * Real.log 2) := by
    by_cases hl0 : l.1 = 0
    · have hlz : l.castSucc = 0 := Fin.ext hl0
      rw [show B = prefixPSet T l.castSucc from rfl, hlz,
        klDiv_prefixZero_eq_zero μ T G, hl0]
      simp
    · let l1 : Fin n := ⟨l.1 - 1, by omega⟩
      have hl1_succ : l1.succ = l.castSucc := Fin.ext (by simp [l1]; omega)
      have hl1_lt : l1.1 + 1 < n := by simp [l1]; omega
      have hl1_lt_m : m l1 < m ⟨l1.1 + 1, hl1_lt⟩ := by
        have hl1_eq_l : (⟨l1.1 + 1, hl1_lt⟩ : Fin n) = l := Fin.ext (by simp [l1]; omega)
        rw [hl1_eq_l]
        refine lt_of_le_of_ne (hm_mono (Fin.le_def.2 (by simp [l1]))) fun heq ↦ ?_
        have hl1_mem : l1 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Fin.le_def.2 (by simp [l1]) : l1 ≤ l).trans hlk_le,
          fun i hi1 hi2 ↦ by
            rcases lt_or_ge i l with hil | hil
            · have hi_eq : i = l1 := Fin.ext (by
                have : l1.1 ≤ i.1 := hi1; have : i.1 < l.1 := hil; simp [l1] at *; omega)
              rw [hi_eq, heq, hconst_k l le_rfl hlk_le]
            · exact hconst_k i hil hi2⟩
        exact (not_le_of_gt (Fin.lt_def.2 (by simp [l1]; omega) : l1 < l))
          (hl_min l1 hl1_mem)
      have hsum0 := stepKL_prefix_sum_eq_of_lt_succ μ T hm φ hminP hl1_lt hl1_lt_m
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_le_fin,
        ← toReal_klDiv_gibbsPrefixMarginal_eq_sum_stepKL μ T hm_pos φ l1,
        gibbsPrefixMarginal_def, hl1_succ] at hsum0
      have hfinB :
          klDiv (marginal G B : Measure (B → S))
              (marginal (productPSet μ) B : Measure (B → S)) ≠ ∞ :=
        ne_top_of_le_ne_top (klDiv_gibbs_ne_top μ T hm_pos φ)
          (klDiv_marginal_le_klDiv G (productPSet μ) B)
      have hrealB :
          (klDiv (marginal G B : Measure (B → S))
              (marginal (productPSet μ) B : Measure (B → S))).toReal =
            (l.1 : ℝ) / (n : ℝ) * Real.log 2 := by
        have hval : ((l1.1 + 1 : ℕ) : ℝ) = (l.1 : ℝ) := by
          exact_mod_cast (by simp [l1]; omega : l1.1 + 1 = l.1)
        have hmul : ((l1.1 + 1 : ℕ) : ℝ) * (Real.log 2 / (n : ℝ)) =
            (l.1 : ℝ) / (n : ℝ) * Real.log 2 := by rw [hval]; ring
        change (klDiv (marginal G B : Measure (B → S))
          (marginal (productPSet μ) B : Measure (B → S))).toReal - _ = 0 at hsum0
        linarith
      rw [← ENNReal.ofReal_toReal hfinB, hrealB]
  have hBE : B ⊆ E := by
    rw [show B = prefixPSet T l.castSucc from rfl, prefixPSet_def]
    exact subPSet_mono Finset.subset_union_left
  have hcr := klDiv_marginal_eq_klDiv_marginal_add_klDiv_marginalProd G μ hBE
  rw [← productPSet_def, hkl_B] at hcr
  have hkl_step_B :
      klDiv (marginal G E : Measure (E → S))
          (marginal (marginalProd G (productPSet μ) B) E : Measure (E → S)) ≤
        ENNReal.ofReal ((J₁.card : ℝ) / (n : ℝ) * Real.log 2) := by
    have h1 :
        ENNReal.ofReal ((l.1 : ℝ) / (n : ℝ) * Real.log 2) +
            klDiv (marginal G E : Measure (E → S))
              (marginal (marginalProd G (productPSet μ) B) E : Measure (E → S)) ≤
          ENNReal.ofReal ((l.1 : ℝ) / (n : ℝ) * Real.log 2) +
            ENNReal.ofReal ((J₁.card : ℝ) / (n : ℝ) * Real.log 2) := by
      rw [← hcr]
      refine hkl_E.trans_eq ?_
      have hnn1 : 0 ≤ (l.1 : ℝ) / (n : ℝ) * Real.log 2 :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)
      have hnn2 : 0 ≤ (J₁.card : ℝ) / (n : ℝ) * Real.log 2 :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1; push_cast; ring
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h1
  have hJ₀_lt : J₀.card < J.1.card := by
    have hpos : 0 < J₁.card := Finset.card_pos.2 hJ₁_ne
    omega
  have hJ₀_kl :
      klDiv (marginal G (subPSet J₀) : Measure (subPSet J₀ → S))
          (marginal (productPSet μ) (subPSet J₀) : Measure (subPSet J₀ → S)) ≤
        ENNReal.ofReal ((J₀.card : ℝ) / (n : ℝ) * Real.log 2) := ih J₀ hJ₀_lt
  have hsub_A : subPSet J.1 ⊆ E := subPSet_mono Finset.subset_union_right
  have hinter : subPSet J.1 ∩ B = subPSet J₀ := by
    ext A; simp only [Finset.mem_inter, mem_subPSet, B, mem_prefixPSet, Finset.subset_inter_iff, J₀]
  have hsplit := klDiv_marginal_le_add_klDiv_marginal_marginalProd G μ hsub_A (B := B)
  rw [hinter, ← productPSet_def] at hsplit
  rw [mem_constraintSet, psetMarginal_def, psetMarginal_def]
  refine hsplit.trans ((add_le_add hJ₀_kl hkl_step_B).trans ?_)
  have hnn1 : 0 ≤ (J₀.card : ℝ) / (n : ℝ) * Real.log 2 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)
  have hnn2 : 0 ≤ (J₁.card : ℝ) / (n : ℝ) * Real.log 2 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  have hcast : (J₀.card : ℝ) + (J₁.card : ℝ) = (J.1.card : ℝ) := by exact_mod_cast hcard_J
  exact le_of_eq (congrArg ENNReal.ofReal (by rw [← hcast]; ring))

/-- Minimality of a chain `T` and Parisi parameter `m*` implies full nonhierarchical feasibility
`gibbsMeasure μ T m* hm_pos φ ∈ feasibleSet n μ`. -/
theorem gibbsMeasure_mem_feasibleSet_of_isMinOn {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) {T : Chain n} (φ : (PSet n → S) →ᵇ ℝ)
    (hT_min : ∀ R : Chain n, chainGibbsValue n μ T φ ≤ chainGibbsValue n μ R φ)
    {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    (hmin : IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m) :
    gibbsMeasure μ T m (mem_parisiSimplex.1 hm).1 φ ∈ feasibleSet n μ := by
  classical
  have hm_pos := (mem_parisiSimplex.1 hm).1
  have hminP : IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m := by
    intro m' hm'
    have h1 := hmin hm'
    change normalizedParisiFunctional n μ T m φ ≤ normalizedParisiFunctional n μ T m' φ at h1
    simp only [normalizedParisiFunctional_def] at h1
    change parisiFunctional n μ T m φ ≤ parisiFunctional n μ T m' φ
    linarith
  let G := gibbsMeasure μ T m hm_pos φ
  have hcard_ind : ∀ r : ℕ, ∀ J : PSet n, J.1.card = r → G ∈ constraintSet n μ J.1 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro J hJcard
      have ih_set : ∀ J₀ : Finset (Fin n), J₀.card < J.1.card →
          klDiv (marginal G (subPSet J₀) : Measure (subPSet J₀ → S))
              (marginal (productPSet μ) (subPSet J₀) : Measure (subPSet J₀ → S)) ≤
            ENNReal.ofReal ((J₀.card : ℝ) / (n : ℝ) * Real.log 2) := by
        intro J₀ hJ₀
        by_cases hne : J₀.Nonempty
        · have h1 := ih J₀.card (hJcard ▸ hJ₀) ⟨J₀, hne⟩ rfl
          rwa [mem_constraintSet, psetMarginal_def, psetMarginal_def] at h1
        · exact klDiv_marginal_subPSet_le_of_not_nonempty G μ hne
      let k : Fin n := levelIndex T J
      have hJk : J ∈ levelSet T k := levelIndex_spec T J
      by_cases hk_deriv : (stepKL μ T m hm_pos φ k).toReal ≤ Real.log 2 / (n : ℝ)
      · exact constraintSet_of_stepKL_le hn μ T hm_pos φ hJk hk_deriv ih_set
      · exact constraintSet_of_stepKL_gt hn μ T φ hT_min hm hmin hminP hJk
          (not_le.1 hk_deriv) ih_set
  rw [mem_feasibleSet]; intro J
  exact hcard_ind J.1.card J rfl

/-- **Theorem 2.2 (`solution_T_Par`, Gibbs form)**: The limiting free energy of the nonhierarchical
Perceptron GREM equals the minimum over all inclusion chains `T : Chain n` of `chainGibbsValue`. -/
theorem gibbsValue_eq_iInf_chainGibbsValue {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsValue n μ φ = ⨅ T : Chain n, chainGibbsValue n μ T φ := by
  have hle : gibbsValue n μ φ ≤ ⨅ T : Chain n, chainGibbsValue n μ T φ :=
    le_ciInf fun T ↦ gibbsValue_le_chainGibbsValue μ T φ
  obtain ⟨T, _, hT_min⟩ := (Finset.univ : Finset (Chain n)).exists_min_image
    (fun R : Chain n ↦ chainGibbsValue n μ R φ) Finset.univ_nonempty
  obtain ⟨m, hm, hmin⟩ := exists_isMinOn_normalizedParisiFunctional μ T hn φ
  have hm_pos := (mem_parisiSimplex.1 hm).1
  have hG_feas : gibbsMeasure μ T m hm_pos φ ∈ feasibleSet n μ :=
    gibbsMeasure_mem_feasibleSet_of_isMinOn hn μ φ (fun R ↦ hT_min R (Finset.mem_univ R)) hm hmin
  have hG_obj : gibbsObjective μ φ (gibbsMeasure μ T m hm_pos φ) = chainGibbsValue n μ T φ := by
    rw [gibbsObjective_gibbsMeasure_eq_of_isMinOn μ T hn hm φ hmin,
      chainGibbsValue_eq_normalizedParisiFunctional_of_isMinOn μ T hn hm φ hmin]
  have hge : ⨅ R : Chain n, chainGibbsValue n μ R φ ≤ gibbsValue n μ φ := by
    refine (ciInf_le (Finite.bddBelow_range _) T).trans ?_
    rw [← hG_obj, gibbsValue_def]
    exact le_csSup (gibbsObjective_bddAbove_on_feasibleSet μ φ) ⟨_, hG_feas, rfl⟩
  exact le_antisymm hle hge

/-- **Theorem 2.2 (`solution_T_Par`, Parisi form)**: The limiting free energy equals the minimum
over all chains `T : Chain n` and Parisi parameters `m ∈ parisiSimplex n` of
`normalizedParisiFunctional`. -/
theorem gibbsValue_eq_iInf_sInf_normalizedParisiFunctional {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsValue n μ φ =
      ⨅ T : Chain n, sInf ((fun m ↦ normalizedParisiFunctional n μ T m φ) '' parisiSimplex n) := by
  rw [gibbsValue_eq_iInf_chainGibbsValue hn μ φ]
  congr 1; ext T
  exact chainGibbsValue_eq_sInf_normalizedParisiFunctional μ T hn φ

/-- **Theorem 2.2 (`solution_T_Par`, subtype `iInf` form)**:
`gibbsValue n μ φ = ⨅ T : Chain n, ⨅ m : parisiSimplex n,`
`normalizedParisiFunctional n μ T m.1 φ`. -/
theorem gibbsValue_eq_iInf_normalizedParisiFunctional {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsValue n μ φ =
      ⨅ T : Chain n, ⨅ m : parisiSimplex n, normalizedParisiFunctional n μ T m.1 φ := by
  rw [gibbsValue_eq_iInf_sInf_normalizedParisiFunctional hn μ φ]
  congr 1; ext T
  rw [sInf_image']

/-- Attained minimum version of **Theorem 2.2 (`solution_T_Par`)**: there exist an optimal chain
`T : Chain n` and optimal Parisi parameter `m* ∈ parisiSimplex n` attaining `gibbsValue n μ φ`. -/
theorem exists_chain_minimizer_gibbsValue {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) :
    ∃ (T : Chain n) (m : Fin n → ℝ) (_ : m ∈ parisiSimplex n),
      gibbsValue n μ φ = chainGibbsValue n μ T φ ∧
      gibbsValue n μ φ = normalizedParisiFunctional n μ T m φ ∧
      (∀ R : Chain n, chainGibbsValue n μ T φ ≤ chainGibbsValue n μ R φ) ∧
      IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m := by
  obtain ⟨T, _, hT_min⟩ := (Finset.univ : Finset (Chain n)).exists_min_image
    (fun R : Chain n ↦ chainGibbsValue n μ R φ) Finset.univ_nonempty
  obtain ⟨m, hm, hmin⟩ := exists_isMinOn_normalizedParisiFunctional μ T hn φ
  have h1 : gibbsValue n μ φ = chainGibbsValue n μ T φ := by
    rw [gibbsValue_eq_iInf_chainGibbsValue hn μ φ]
    exact le_antisymm (ciInf_le (Finite.bddBelow_range _) T)
      (le_ciInf fun R ↦ hT_min R (Finset.mem_univ R))
  have h2 : gibbsValue n μ φ = normalizedParisiFunctional n μ T m φ := by
    rw [h1, chainGibbsValue_eq_normalizedParisiFunctional_of_isMinOn μ T hn hm φ hmin]
  exact ⟨T, m, hm, h1, h2, fun R ↦ hT_min R (Finset.mem_univ R), hmin⟩

end MainTheorem

end Papers.arxiv_2106_07279
