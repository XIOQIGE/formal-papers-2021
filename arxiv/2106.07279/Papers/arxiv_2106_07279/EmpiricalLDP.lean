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

public import Papers.arxiv_2106_07279.RelativeSanov
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Empirical Measure Laws, Independence, and Relative Sanov Theorem

Joint independence and marginal law assumptions for the nonhierarchical and coarse-grained
Perceptron GREM disorders, exact finite-volume laws, identical-distribution identities,
independence under disjoint spin coordinates, single and marginal Sanov LDPs, and Lemma 3.3
(Relative Sanov Theorem) for both `empMeasure` and `chainEmpMeasure`.

## Main declarations

- `IsDisorderLaw`, `IsChainDisorderLaw`:
  exact i.i.d. disorder specifications from Section 2.
- `hasLaw_empMeasure`, `map_empMeasure_eq`, `identDistrib_empMeasure`, `hasLDP_empMeasure`:
  exact law, identical distribution, and Sanov LDP for `empMeasure`.
- `psetMarginal_empMeasure_eq_of_eq_on`, `hasLaw_psetMarginal_empMeasure`,
  `identDistrib_psetMarginal_empMeasure`, `hasLDP_psetMarginal_empMeasure`:
  marginal agreement, exact law, identical distribution, and Sanov LDP for `empMeasure`.
- `hasLaw_pair_empMeasure`, `map_pair_empMeasure_eq`, `identDistrib_pair_empMeasure`,
  `hasLDP_pair_empMeasure`, `indepFun_empMeasure_of_disjoint`:
  coupled law, Lemma 3.3 (Relative Sanov Theorem), and disjoint-spin independence for `empMeasure`.
- `hasLaw_chainEmpMeasure`, `map_chainEmpMeasure_eq`, `identDistrib_chainEmpMeasure`,
  `hasLDP_chainEmpMeasure`, `marginal_chainEmpMeasure_eq_of_eq_on_level`,
  `hasLaw_prefixMarginal_chainEmpMeasure`, `identDistrib_prefixMarginal_chainEmpMeasure`,
  `hasLDP_prefixMarginal_chainEmpMeasure`, `indepFun_chainEmpMeasure_of_disjoint_level_one`,
  `hasLaw_pair_chainEmpMeasure`, `map_pair_chainEmpMeasure_eq`,
  `identDistrib_pair_chainEmpMeasure`, `hasLDP_pair_chainEmpMeasure`:
  coarse-grained analogs for `chainEmpMeasure`.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 2: independence and law assumptions for `X_{\alpha, i}` and
  `Y^T_{\alpha, i}`.
- Section 3: Lemma `\label{relative_Sanov}` and the empirical Sanov, marginal, identical
  distribution, and independence inputs to Propositions `\label{prop_1_G}`,
  and `\label{relevant_prop}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2106_07279

/-! ### 1. Disorder law predicates -/

section DisorderLaw

/-- Nonhierarchical disorder law assumption (`main.tex` Section 2): the random variables
`{X^J_{a, i}}` are jointly independent under `P` and each `X^J_{a, i}` has law `μ J`. -/
def IsDisorderLaw {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure Ω) (μ : PSet n → ProbabilityMeasure S)
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S) : Prop :=
  iIndepFun (fun p : (Σ J : PSet n, ((j : J.1) → ℕ) × ℕ) ↦ X p.1 p.2.1 p.2.2) P ∧
    ∀ (J : PSet n) (a : (j : J.1) → ℕ) (i : ℕ), HasLaw (X J a i) (μ J : Measure S) P

theorem IsDisorderLaw_def {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure Ω) (μ : PSet n → ProbabilityMeasure S)
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S) :
    IsDisorderLaw P μ X =
      (iIndepFun (fun p : (Σ J : PSet n, ((j : J.1) → ℕ) × ℕ) ↦ X p.1 p.2.1 p.2.2) P ∧
        ∀ (J : PSet n) (a : (j : J.1) → ℕ) (i : ℕ), HasLaw (X J a i) (μ J : Measure S) P) := by
  rfl

@[simp]
theorem isDisorderLaw_iff {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure Ω) (μ : PSet n → ProbabilityMeasure S)
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S) :
    IsDisorderLaw P μ X ↔
      iIndepFun (fun p : (Σ J : PSet n, ((j : J.1) → ℕ) × ℕ) ↦ X p.1 p.2.1 p.2.2) P ∧
        ∀ (J : PSet n) (a : (j : J.1) → ℕ) (i : ℕ), HasLaw (X J a i) (μ J : Measure S) P := by
  exact Iff.rfl

theorem IsDisorderLaw.iIndepFun {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (h : IsDisorderLaw P μ X) :
    iIndepFun (fun p : (Σ J : PSet n, ((j : J.1) → ℕ) × ℕ) ↦ X p.1 p.2.1 p.2.2) P :=
  h.1

theorem IsDisorderLaw.hasLaw {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (h : IsDisorderLaw P μ X)
    (J : PSet n) (a : (j : J.1) → ℕ) (i : ℕ) : HasLaw (X J a i) (μ J : Measure S) P :=
  h.2 J a i

theorem IsDisorderLaw.isProbabilityMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (h : IsDisorderLaw P μ X) :
    IsProbabilityMeasure P :=
  h.1.iIndep.isProbabilityMeasure

/-- Coarse-grained disorder law assumption along a chain `T` (`main.tex` Section 2): the random
variables `{Y^J_{a, i}}` are jointly independent under `P` and each `Y^J_{a, i}` has law `μ J`. -/
def IsChainDisorderLaw {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure Ω) (μ : PSet n → ProbabilityMeasure S) (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S) : Prop :=
  iIndepFun
      (fun p : (Σ J : PSet n, ((k : T.level (levelIndex T J).succ) → ℕ) × ℕ) ↦
        Y p.1 p.2.1 p.2.2) P ∧
    ∀ (J : PSet n) (a : (k : T.level (levelIndex T J).succ) → ℕ) (i : ℕ),
      HasLaw (Y J a i) (μ J : Measure S) P

theorem IsChainDisorderLaw_def {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure Ω) (μ : PSet n → ProbabilityMeasure S) (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S) :
    IsChainDisorderLaw P μ T Y =
      (iIndepFun
          (fun p : (Σ J : PSet n, ((k : T.level (levelIndex T J).succ) → ℕ) × ℕ) ↦
            Y p.1 p.2.1 p.2.2) P ∧
        ∀ (J : PSet n) (a : (k : T.level (levelIndex T J).succ) → ℕ) (i : ℕ),
          HasLaw (Y J a i) (μ J : Measure S) P) := by
  rfl

@[simp]
theorem isChainDisorderLaw_iff {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure Ω) (μ : PSet n → ProbabilityMeasure S) (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S) :
    IsChainDisorderLaw P μ T Y ↔
      iIndepFun
          (fun p : (Σ J : PSet n, ((k : T.level (levelIndex T J).succ) → ℕ) × ℕ) ↦
            Y p.1 p.2.1 p.2.2) P ∧
        ∀ (J : PSet n) (a : (k : T.level (levelIndex T J).succ) → ℕ) (i : ℕ),
          HasLaw (Y J a i) (μ J : Measure S) P := by
  exact Iff.rfl

theorem IsChainDisorderLaw.iIndepFun {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (h : IsChainDisorderLaw P μ T Y) :
    iIndepFun
      (fun p : (Σ J : PSet n, ((k : T.level (levelIndex T J).succ) → ℕ) × ℕ) ↦
        Y p.1 p.2.1 p.2.2) P :=
  h.1

theorem IsChainDisorderLaw.hasLaw {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (h : IsChainDisorderLaw P μ T Y) (J : PSet n)
    (a : (k : T.level (levelIndex T J).succ) → ℕ) (i : ℕ) :
    HasLaw (Y J a i) (μ J : Measure S) P :=
  h.2 J a i

theorem IsChainDisorderLaw.isProbabilityMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (h : IsChainDisorderLaw P μ T Y) : IsProbabilityMeasure P :=
  h.1.iIndep.isProbabilityMeasure

end DisorderLaw

/-! ### 2. General empirical-measure laws, couplings, and independence -/

section GeneralField

private theorem empiricalMeasure_eq_empiricalMeasureOfFintype {α : Type*} [MeasurableSpace α]
    (x : ℕ → α) (N : ℕ) :
    TauCeti.Probability.empiricalMeasure x N =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (N + 1) ↦ x i.1) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
    ← Fin.sum_univ_eq_sum_range]

private theorem map_empiricalMeasureOfFintype_pi_congr {E : Type*} [MeasurableSpace E]
    (m : Measure E) {k₁ k₂ : ℕ} (h : k₁ = k₂) [Nonempty (Fin k₁)] [Nonempty (Fin k₂)] :
    (Measure.pi fun _ : Fin k₁ ↦ m).map TauCeti.Probability.empiricalMeasureOfFintype =
      (Measure.pi fun _ : Fin k₂ ↦ m).map TauCeti.Probability.empiricalMeasureOfFintype := by
  subst h
  rfl

private theorem measurable_probMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) :
    Measurable (fun ρ : ProbabilityMeasure α ↦ ρ.map f) := by
  have h1 : Measurable (fun ρ : ProbabilityMeasure α ↦ (ρ : Measure α).map f) :=
    (Measure.measurable_map f hf).comp measurable_subtype_coe
  have hwrap : (fun ρ : ProbabilityMeasure α ↦ ρ.map f) = fun ρ ↦
      ⟨(ρ : Measure α).map f,
        (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance⟩ :=
    funext fun ρ ↦ ProbabilityMeasure.toMeasure_injective (ProbabilityMeasure.toMeasure_map ρ)
  rw [hwrap]
  exact h1.subtype_mk

/-- Measurability of `pairProjMap B` on probability measures without topological hypotheses. -/
theorem measurable_pairProjMap {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (B : Finset ι) : Measurable (pairProjMap (S := S) B) := by
  rw [show pairProjMap (S := S) B =
      fun ρ ↦ (ρ.map Prod.fst, ρ.map (fun q ↦ patchCoord Bᶜ q.1 q.2)) from
    funext (pairProjMap_def B)]
  exact (measurable_probMap measurable_fst).prodMk (measurable_probMap (measurable_patchCoord Bᶜ))

private def piCurryProdEquiv (κ ι S : Type*) [MeasurableSpace S] :
    (κ × ι → S) ≃ᵐ (κ → ι → S) where
  toFun f k j := f (k, j)
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun j ↦ measurable_pi_apply (k, j)
  measurable_invFun :=
    measurable_pi_iff.2 fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private theorem measurePreserving_piCurryProdEquiv {κ ι S : Type*} [Fintype κ] [Fintype ι]
    [MeasurableSpace S] (μ : ι → ProbabilityMeasure S) :
    MeasurePreserving (piCurryProdEquiv κ ι S)
      (Measure.pi fun p : κ × ι ↦ (μ p.2 : Measure S))
      (Measure.pi fun _ : κ ↦ Measure.pi fun j : ι ↦ (μ j : Measure S)) := by
  refine ⟨(piCurryProdEquiv κ ι S).measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (piCurryProdEquiv κ ι S).measurable (MeasurableSet.univ_pi hs)]
  have hinv : MeasurePreserving (piCurryProdEquiv κ ι S).symm
      (Measure.pi fun _ : κ ↦ Measure.pi fun j : ι ↦ (μ j : Measure S))
      (Measure.pi fun p : κ × ι ↦ (μ p.2 : Measure S)) := by
    refine ⟨(piCurryProdEquiv κ ι S).symm.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply (piCurryProdEquiv κ ι S).symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre : (piCurryProdEquiv κ ι S).symm ⁻¹' Set.univ.pi t =
        Set.univ.pi fun k : κ ↦ Set.univ.pi fun j : ι ↦ t (k, j) := by
      ext g
      simp [piCurryProdEquiv]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  have heq := (MeasurePreserving.symm (piCurryProdEquiv κ ι S).symm hinv).map_eq
  rw [MeasurableEquiv.symm_symm] at heq
  rw [← Measure.map_apply (piCurryProdEquiv κ ι S).measurable (MeasurableSet.univ_pi hs), heq,
    Measure.pi_pi]

private def piPairSumEquiv (κ ι S : Type*) [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (B : Finset ι) :
    (κ × (ι ⊕ ↥Bᶜ) → S) ≃ᵐ (κ → (ι → S) × (↥Bᶜ → S)) where
  toFun f k := (fun j ↦ f (k, Sum.inl j), fun j ↦ f (k, Sum.inr j))
  invFun g p := Sum.elim (g p.1).1 (g p.1).2 p.2
  left_inv f := funext fun ⟨k, s⟩ ↦ by cases s <;> rfl
  right_inv g := funext fun k ↦ Prod.ext rfl rfl
  measurable_toFun :=
    measurable_pi_iff.2 fun k ↦
      (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (k, Sum.inl j)).prodMk
        (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (k, Sum.inr j))
  measurable_invFun :=
    measurable_pi_iff.2 fun ⟨k, s⟩ ↦ by
      cases s with
      | inl j => exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_pi_apply k))
      | inr j => exact (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply k))

private theorem measurePreserving_piPairSumEquiv {κ ι S : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace S] (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    MeasurePreserving (piPairSumEquiv κ ι S B)
      (Measure.pi fun p : κ × (ι ⊕ ↥Bᶜ) ↦
        Sum.elim (fun j : ι ↦ (μ j : Measure S)) (fun j : ↥Bᶜ ↦ (μ j.1 : Measure S)) p.2)
      (Measure.pi fun _ : κ ↦
        (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
          ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) : Measure ((ι → S) × (↥Bᶜ → S)))) := by
  have : ∀ p : κ × (ι ⊕ ↥Bᶜ), IsProbabilityMeasure
      (Sum.elim (fun j : ι ↦ (μ j : Measure S)) (fun j : ↥Bᶜ ↦ (μ j.1 : Measure S)) p.2) :=
    fun ⟨_, s⟩ ↦ by cases s <;> dsimp <;> infer_instance
  have hinv : MeasurePreserving (piPairSumEquiv κ ι S B).symm
      (Measure.pi fun _ : κ ↦
        (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
          ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) : Measure ((ι → S) × (↥Bᶜ → S))))
      (Measure.pi fun p : κ × (ι ⊕ ↥Bᶜ) ↦
        Sum.elim (fun j : ι ↦ (μ j : Measure S)) (fun j : ↥Bᶜ ↦ (μ j.1 : Measure S)) p.2) := by
    refine ⟨(piPairSumEquiv κ ι S B).symm.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply (piPairSumEquiv κ ι S B).symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre : (piPairSumEquiv κ ι S B).symm ⁻¹' Set.univ.pi t =
        Set.univ.pi fun k : κ ↦
          (Set.univ.pi fun j : ι ↦ t (k, Sum.inl j)) ×ˢ
            (Set.univ.pi fun j : ↥Bᶜ ↦ t (k, Sum.inr j)) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
        piPairSumEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
        Prod.forall, Sum.forall, Sum.elim_inl, Sum.elim_inr]
    rw [hpre, Measure.pi_pi]
    have hfac (k : κ) :
        (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
          ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) : Measure ((ι → S) × (↥Bᶜ → S)))
          ((Set.univ.pi fun j : ι ↦ t (k, Sum.inl j)) ×ˢ
            (Set.univ.pi fun j : ↥Bᶜ ↦ t (k, Sum.inr j))) =
        (∏ j : ι, (μ j : Measure S) (t (k, Sum.inl j))) *
          (∏ j : ↥Bᶜ, (μ j.1 : Measure S) (t (k, Sum.inr j))) := by
      rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod, ProbabilityMeasure.toMeasure_pi,
        toMeasure_marginal_pi, Measure.pi_pi, Measure.pi_pi]
    simp_rw [hfac, Fintype.prod_prod_type, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  simpa using MeasurePreserving.symm (piPairSumEquiv κ ι S B).symm hinv

private theorem hasLaw_field_empiricalMeasure {ι S Ω : Type*} {τ : ι → Type*}
    [Fintype ι] [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ι → ProbabilityMeasure S} {F : (J : ι) → τ J → ℕ → Ω → S}
    (hind : iIndepFun (fun p : (Σ J : ι, τ J × ℕ) ↦ F p.1 p.2.1 p.2.2) P)
    (hlaw : ∀ J t i, HasLaw (F J t i) (μ J : Measure S) P)
    (a : (J : ι) → τ J) (N : ℕ) :
    HasLaw (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a J) i ω) N)
      ((Measure.pi fun _ : Fin (N + 1) ↦ (ProbabilityMeasure.pi μ : Measure (ι → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P := by
  let idx : Fin (N + 1) × ι → (Σ J : ι, τ J × ℕ) := fun p ↦ ⟨p.2, (a p.2, p.1.1)⟩
  have hidx : Function.Injective idx := by
    intro ⟨i₁, J₁⟩ ⟨i₂, J₂⟩ h
    have hJ : J₁ = J₂ := congrArg Sigma.fst h
    subst hJ
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    exact Prod.ext (Fin.ext (congrArg Prod.snd h2)) rfl
  have hind_fin : iIndepFun (fun p : Fin (N + 1) × ι ↦ F p.2 (a p.2) p.1.1) P :=
    hind.precomp hidx
  have hpi : HasLaw (fun ω (p : Fin (N + 1) × ι) ↦ F p.2 (a p.2) p.1.1 ω)
      (Measure.pi fun p : Fin (N + 1) × ι ↦ (μ p.2 : Measure S)) P :=
    hind_fin.hasLaw_pi fun p ↦ hlaw p.2 (a p.2) p.1.1
  have hcur : HasLaw (fun ω (i : Fin (N + 1)) (J : ι) ↦ F J (a J) i.1 ω)
      (Measure.pi fun _ : Fin (N + 1) ↦ (ProbabilityMeasure.pi μ : Measure (ι → S))) P := by
    rw [ProbabilityMeasure.toMeasure_pi]
    have hc : (fun ω (i : Fin (N + 1)) (J : ι) ↦ F J (a J) i.1 ω) =
        fun ω ↦ (piCurryProdEquiv (Fin (N + 1)) ι S) (fun p ↦ F p.2 (a p.2) p.1.1 ω) := rfl
    rw [hc]
    exact (measurePreserving_piCurryProdEquiv (κ := Fin (N + 1)) μ).fun_comp_hasLaw hpi
  have hemp : HasLaw
      (fun ω ↦ TauCeti.Probability.empiricalMeasureOfFintype
        (fun (i : Fin (N + 1)) (J : ι) ↦ F J (a J) i.1 ω))
      ((Measure.pi fun _ : Fin (N + 1) ↦ (ProbabilityMeasure.pi μ : Measure (ι → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P :=
    (hasLaw_map TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable).fun_comp
      hcur
  have heq : (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a J) i ω) N) =
      fun ω ↦ TauCeti.Probability.empiricalMeasureOfFintype
        (fun (i : Fin (N + 1)) (J : ι) ↦ F J (a J) i.1 ω) :=
    funext fun ω ↦ empiricalMeasure_eq_empiricalMeasureOfFintype (fun i J ↦ F J (a J) i ω) N
  rwa [heq]

private theorem hasLaw_field_marginal_empiricalMeasure {ι S Ω : Type*} {τ : ι → Type*}
    [Fintype ι] [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ι → ProbabilityMeasure S} {F : (J : ι) → τ J → ℕ → Ω → S}
    (hind : iIndepFun (fun p : (Σ J : ι, τ J × ℕ) ↦ F p.1 p.2.1 p.2.2) P)
    (hlaw : ∀ J t i, HasLaw (F J t i) (μ J : Measure S) P)
    (a : (J : ι) → τ J) (B : Finset ι) (N : ℕ) :
    HasLaw (fun ω ↦ marginal (TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a J) i ω) N) B)
      ((Measure.pi fun _ : Fin (N + 1) ↦
        (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P := by
  have hindB : iIndepFun (fun p : (Σ J : B, τ J.1 × ℕ) ↦ F p.1.1 p.2.1 p.2.2) P := by
    refine hind.precomp (g := fun p : (Σ J : B, τ J.1 × ℕ) ↦ ⟨p.1.1, p.2⟩) ?_
    intro ⟨⟨J₁, h₁⟩, t₁, i₁⟩ ⟨⟨J₂, h₂⟩, t₂, i₂⟩ h
    have hJ : J₁ = J₂ := congrArg Sigma.fst h
    subst hJ
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    cases h2
    rfl
  have hB := hasLaw_field_empiricalMeasure (ι := B) (τ := fun J : B ↦ τ J.1)
    (μ := fun J : B ↦ μ J.1) (F := fun J : B ↦ F J.1) hindB (fun J t i ↦ hlaw J.1 t i)
    (fun J : B ↦ a J.1) N
  have heq : (fun ω ↦ marginal
      (TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a J) i ω) N) B) =
      fun ω ↦ TauCeti.Probability.empiricalMeasure (fun i (J : B) ↦ F J.1 (a J.1) i ω) N := by
    refine funext fun ω ↦ ?_
    rw [marginal_def, empiricalMeasure_eq_empiricalMeasureOfFintype,
      empiricalMeasure_eq_empiricalMeasureOfFintype,
      TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_coordProj B)]
    refine congrArg
      (TauCeti.Probability.empiricalMeasureOfFintype (α := B → S) (κ := Fin (N + 1)))
      (funext fun i ↦ funext fun J ↦ ?_)
    exact coordProj_apply B _ J
  rwa [heq, marginal_pi]

private theorem hasLaw_field_pair_empiricalMeasure {ι S Ω : Type*} {τ : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ι → ProbabilityMeasure S} {F : (J : ι) → τ J → ℕ → Ω → S}
    (hind : iIndepFun (fun p : (Σ J : ι, τ J × ℕ) ↦ F p.1 p.2.1 p.2.2) P)
    (hlaw : ∀ J t i, HasLaw (F J t i) (μ J : Measure S) P)
    {B : Finset ι} {a a' : (J : ι) → τ J}
    (h_eq : ∀ J ∈ B, a J = a' J) (h_ne : ∀ J ∉ B, a J ≠ a' J) (N : ℕ) :
    HasLaw
      (fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a J) i ω) N,
        TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a' J) i ω) N))
      (((Measure.pi fun _ : Fin (N + 1) ↦
        (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
          ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) : Measure ((ι → S) × (↥Bᶜ → S)))).map
        TauCeti.Probability.empiricalMeasureOfFintype).map (pairProjMap B)) P := by
  let idx : Fin (N + 1) × (ι ⊕ ↥Bᶜ) → (Σ J : ι, τ J × ℕ)
    | (i, Sum.inl J) => ⟨J, (a J, i.1)⟩
    | (i, Sum.inr J) => ⟨J.1, (a' J.1, i.1)⟩
  have hidx : Function.Injective idx := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h
    cases s₁ with
    | inl J₁ =>
      cases s₂ with
      | inl J₂ =>
        have hJ : J₁ = J₂ := congrArg Sigma.fst h
        subst hJ
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        exact Prod.ext (Fin.ext (congrArg Prod.snd h2)) rfl
      | inr J₂ =>
        have hJ : J₁ = J₂.1 := congrArg Sigma.fst h
        subst hJ
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        exact absurd (congrArg Prod.fst h2) (h_ne J₂.1 (Finset.mem_compl.1 J₂.2))
    | inr J₁ =>
      cases s₂ with
      | inl J₂ =>
        have hJ : J₁.1 = J₂ := congrArg Sigma.fst h
        subst hJ
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        exact absurd (congrArg Prod.fst h2).symm (h_ne J₁.1 (Finset.mem_compl.1 J₁.2))
      | inr J₂ =>
        have hJ : J₁.1 = J₂.1 := congrArg Sigma.fst h
        have hJ' : J₁ = J₂ := Subtype.ext hJ
        subst hJ'
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        exact Prod.ext (Fin.ext (congrArg Prod.snd h2)) rfl
  have hind_fin : iIndepFun (fun p : Fin (N + 1) × (ι ⊕ ↥Bᶜ) ↦
      F (idx p).1 (idx p).2.1 (idx p).2.2) P :=
    hind.precomp hidx
  have hpi : HasLaw
      (fun ω (p : Fin (N + 1) × (ι ⊕ ↥Bᶜ)) ↦ F (idx p).1 (idx p).2.1 (idx p).2.2 ω)
      (Measure.pi fun p : Fin (N + 1) × (ι ⊕ ↥Bᶜ) ↦
        Sum.elim (fun j : ι ↦ (μ j : Measure S)) (fun j : ↥Bᶜ ↦ (μ j.1 : Measure S)) p.2) P := by
    refine hind_fin.hasLaw_pi fun ⟨i, s⟩ ↦ ?_
    cases s with
    | inl J => exact hlaw J (a J) i.1
    | inr J => exact hlaw J.1 (a' J.1) i.1
  let W : Ω → Fin (N + 1) → (ι → S) × (↥Bᶜ → S) :=
    fun ω i ↦ (fun J ↦ F J (a J) i.1 ω, fun J ↦ F J.1 (a' J.1) i.1 ω)
  have hW : HasLaw W
      (Measure.pi fun _ : Fin (N + 1) ↦
        (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
          ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) : Measure ((ι → S) × (↥Bᶜ → S)))) P :=
    (measurePreserving_piPairSumEquiv (κ := Fin (N + 1)) μ B).fun_comp_hasLaw hpi
  have hMN : HasLaw (fun ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (W ω))
      ((Measure.pi fun _ : Fin (N + 1) ↦
        (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
          ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) : Measure ((ι → S) × (↥Bᶜ → S)))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P :=
    (hasLaw_map TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable).fun_comp hW
  have hpair : HasLaw (fun ω ↦ pairProjMap B (TauCeti.Probability.empiricalMeasureOfFintype (W ω)))
      (((Measure.pi fun _ : Fin (N + 1) ↦
        (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
          ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) : Measure ((ι → S) × (↥Bᶜ → S)))).map
        TauCeti.Probability.empiricalMeasureOfFintype).map (pairProjMap B)) P :=
    (hasLaw_map (measurable_pairProjMap B).aemeasurable).fun_comp hMN
  have heq : (fun ω ↦ pairProjMap B (TauCeti.Probability.empiricalMeasureOfFintype (W ω))) =
      fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a J) i ω) N,
        TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a' J) i ω) N) := by
    refine funext fun ω ↦ Prod.ext ?_ ?_
    · rw [pairProjMap_fst, TauCeti.Probability.map_empiricalMeasureOfFintype measurable_fst,
        empiricalMeasure_eq_empiricalMeasureOfFintype]
      rfl
    · rw [pairProjMap_snd,
        TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_patchCoord Bᶜ)]
      dsimp only
      rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
      refine congrArg
        (TauCeti.Probability.empiricalMeasureOfFintype (α := ι → S) (κ := Fin (N + 1)))
        (funext fun i ↦ funext fun J ↦ ?_)
      by_cases hJ : J ∈ B
      · have hJc : J ∉ Bᶜ := Finset.notMem_compl.2 hJ
        simp only [Function.comp_apply, patchCoord_apply_not_mem _ _ hJc, W, h_eq J hJ]
      · have hJc : J ∈ Bᶜ := Finset.mem_compl.2 hJ
        simp only [Function.comp_apply, patchCoord_apply_mem _ _ hJc, W]
  rwa [heq] at hpair

private theorem indepFun_field_empiricalMeasure {ι S Ω : Type*} {τ : ι → Type*}
    [Finite ι] [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ι → ProbabilityMeasure S} {F : (J : ι) → τ J → ℕ → Ω → S}
    (hind : iIndepFun (fun p : (Σ J : ι, τ J × ℕ) ↦ F p.1 p.2.1 p.2.2) P)
    (hlaw : ∀ J t i, HasLaw (F J t i) (μ J : Measure S) P)
    {a a' : (J : ι) → τ J} (h_ne : ∀ J : ι, a J ≠ a' J) (N : ℕ) :
    IndepFun (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a J) i ω) N)
      (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a' J) i ω) N) P := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  let idx₁ : Fin (N + 1) × ι → (Σ J : ι, τ J × ℕ) := fun p ↦ ⟨p.2, (a p.2, p.1.1)⟩
  let idx₂ : Fin (N + 1) × ι → (Σ J : ι, τ J × ℕ) := fun p ↦ ⟨p.2, (a' p.2, p.1.1)⟩
  let S₁ : Finset (Σ J : ι, τ J × ℕ) := Finset.univ.image idx₁
  let S₂ : Finset (Σ J : ι, τ J × ℕ) := Finset.univ.image idx₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.1 hx₁ with ⟨⟨i₁, J₁⟩, _, rfl⟩
    rcases Finset.mem_image.1 hx₂ with ⟨⟨i₂, J₂⟩, _, h⟩
    have hJ : J₂ = J₁ := congrArg Sigma.fst h
    subst hJ
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    exact h_ne J₂ (congrArg Prod.fst h2).symm
  have hindS := hind.indepFun_finset₀ S₁ S₂ hdisj (fun p ↦ (hlaw p.1 p.2.1 p.2.2).aemeasurable)
  let φ₁ : (S₁ → S) → ProbabilityMeasure (ι → S) := fun g ↦
    TauCeti.Probability.empiricalMeasureOfFintype fun (i : Fin (N + 1)) (J : ι) ↦
      g ⟨idx₁ (i, J), Finset.mem_image_of_mem idx₁ (Finset.mem_univ (i, J))⟩
  let φ₂ : (S₂ → S) → ProbabilityMeasure (ι → S) := fun g ↦
    TauCeti.Probability.empiricalMeasureOfFintype fun (i : Fin (N + 1)) (J : ι) ↦
      g ⟨idx₂ (i, J), Finset.mem_image_of_mem idx₂ (Finset.mem_univ (i, J))⟩
  have hφ₁ : Measurable φ₁ :=
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun J ↦ measurable_pi_apply _)
  have hφ₂ : Measurable φ₂ :=
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun J ↦ measurable_pi_apply _)
  have hcomp := hindS.comp hφ₁ hφ₂
  have h1 : φ₁ ∘ (fun ω (p : S₁) ↦ F p.1.1 p.1.2.1 p.1.2.2 ω) =
      fun ω ↦ TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a J) i ω) N :=
    funext fun ω ↦ (empiricalMeasure_eq_empiricalMeasureOfFintype
      (fun i J ↦ F J (a J) i ω) N).symm
  have h2 : φ₂ ∘ (fun ω (p : S₂) ↦ F p.1.1 p.1.2.1 p.1.2.2 ω) =
      fun ω ↦ TauCeti.Probability.empiricalMeasure (fun i J ↦ F J (a' J) i ω) N :=
    funext fun ω ↦ (empiricalMeasure_eq_empiricalMeasureOfFintype
      (fun i J ↦ F J (a' J) i ω) N).symm
  rwa [h1, h2] at hcomp

/-- General coupled Sanov LDP along `N = n * (M + 1)` via contraction of `pairProjMap B`. -/
theorem hasLDP_pair_empiricalMeasure {ι S Ω : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    (μ : ι → ProbabilityMeasure S) (B : Finset ι)
    {f₁ f₂ : ℕ → Ω → ProbabilityMeasure (ι → S)}
    (hf : ∀ M, P.map (fun ω ↦ (f₁ M ω, f₂ M ω)) =
      ((Measure.pi fun _ : Fin (n * (M + 1) - 1 + 1) ↦
        (((ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ) :
          ProbabilityMeasure ((ι → S) × (↥Bᶜ → S))) : Measure ((ι → S) × (↥Bᶜ → S)))).map
        TauCeti.Probability.empiricalMeasureOfFintype).map (pairProjMap B)) :
    TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M ↦ P.map (fun ω ↦ (f₁ M ω, f₂ M ω))) (relSanovRateGen μ B) := by
  let μ_prod : ProbabilityMeasure ((ι → S) × (↥Bᶜ → S)) :=
    (ProbabilityMeasure.pi μ).prod (marginal (ProbabilityMeasure.pi μ) Bᶜ)
  have hbase := hasLDP_comp_tendsto (TauCeti.Probability.hasLDP_empiricalMeasure_polish μ_prod)
    (show Tendsto (fun M : ℕ ↦ n * (M + 1) - 1) atTop atTop from by
      refine tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun M hM ↦ ?_⟩
      have hnm : M + 1 ≤ n * (M + 1) := Nat.le_mul_of_pos_left (M + 1) hn
      omega)
  have h_speed : ((fun k : ℕ ↦ ((k + 1 : ℝ≥0))⁻¹) ∘ fun M : ℕ ↦ n * (M + 1) - 1) =
      fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹ := by
    ext M
    simp only [Function.comp_apply]
    have hnm : n * (M + 1) - 1 + 1 = n * (M + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hn (Nat.succ_pos M))
    have hcast : ((n * (M + 1) - 1 : ℕ) : ℝ≥0) + 1 = (n : ℝ≥0) * ((M : ℝ≥0) + 1) := by
      exact_mod_cast hnm
    rw [hcast]
  rw [h_speed] at hbase
  have hmap := hasLDP_map_prob_prod hbase
    (TauCeti.Probability.isGoodRateFunction_sanovRate_polish μ_prod)
    (continuous_pairProjMap (S := S) B)
  rw [contractedRate_pairProjMap μ B] at hmap
  dsimp only [Function.comp_def] at hmap
  have hmeas : (fun M : ℕ ↦
      ((Measure.pi fun _ : Fin (n * (M + 1) - 1 + 1) ↦ (μ_prod : Measure _)).map
        TauCeti.Probability.empiricalMeasureOfFintype).map (pairProjMap B)) =
      fun M : ℕ ↦ P.map (fun ω ↦ (f₁ M ω, f₂ M ω)) :=
    funext fun M ↦ (hf M).symm
  rwa [hmeas] at hmap

end GeneralField

/-! ### 3. Nonhierarchical empirical measure: laws, LDPs, and Lemma 3.3 -/

section NonhierarchicalEmp

/-- Exact law of `empMeasure X M α` for any volume parameter `M`. -/
theorem hasLaw_empMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) (α : Config n M) :
    HasLaw (empMeasure X M α)
      ((Measure.pi fun _ : Fin (n * M - 1 + 1) ↦ (productPSet μ : Measure (PSet n → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P := by
  have hemp : empMeasure X M α = fun ω ↦
      TauCeti.Probability.empiricalMeasure (fun i J ↦ X J (restrictSpin α J) i ω) (n * M - 1) :=
    funext fun ω ↦ by rw [empMeasure_def]; simp_rw [disorderVec_def]
  rw [hemp, productPSet_def]
  exact hasLaw_field_empiricalMeasure hX.1 hX.2 (restrictSpin α) (n * M - 1)

/-- Pushforward law of `empMeasure X M α` on `Fin (n * M)` when `n * M ≠ 0`. -/
theorem map_empMeasure_eq {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) [NeZero (n * M)] (α : Config n M) :
    P.map (empMeasure X M α) =
      (Measure.pi fun _ : Fin (n * M) ↦ (productPSet μ : Measure (PSet n → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype := by
  have hN : n * M - 1 + 1 = n * M := Nat.sub_add_cancel (Nat.pos_of_neZero (n * M))
  rw [(hasLaw_empMeasure hX M α).map_eq]
  exact map_empiricalMeasureOfFintype_pi_congr (productPSet μ : Measure (PSet n → S)) hN

/-- Empirical measures `empMeasure X M α` are identically distributed across configurations `α`. -/
theorem identDistrib_empMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) (α α' : Config n M) :
    IdentDistrib (empMeasure X M α) (empMeasure X M α') P P :=
  ⟨(hasLaw_empMeasure hX M α).aemeasurable, (hasLaw_empMeasure hX M α').aemeasurable,
    (hasLaw_empMeasure hX M α).map_eq.trans (hasLaw_empMeasure hX M α').map_eq.symm⟩

/-- Sanov LDP for `empMeasure X (M + 1) (α M)` along `N = n * (M + 1)`. -/
theorem hasLDP_empMeasure {n : ℕ} {S Ω : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hn : 0 < n) (hX : IsDisorderLaw P μ X) (α : ∀ M : ℕ, Config n (M + 1)) :
    TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (empMeasure X (M + 1) (α M)))
      (TauCeti.Probability.sanovRate (productPSet μ)) :=
  hasLDP_emp_subseq_of_map_eq hn (productPSet μ) fun M ↦
    (hasLaw_empMeasure hX (M + 1) (α M)).map_eq

/-- Pointwise agreement of `psetMarginal (empMeasure X M α ω) J` when `α` and `α'` agree on `J`. -/
theorem psetMarginal_empMeasure_eq_of_eq_on {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S) {M : ℕ} {J : Finset (Fin n)}
    {α α' : Config n M} (h : ∀ j ∈ J, α j = α' j) (ω : Ω) :
    psetMarginal (empMeasure X M α ω) J = psetMarginal (empMeasure X M α' ω) J := by
  rw [psetMarginal_def, psetMarginal_def, marginal_def, marginal_def, empMeasure_def,
    empMeasure_def, empiricalMeasure_eq_empiricalMeasureOfFintype,
    empiricalMeasure_eq_empiricalMeasureOfFintype,
    TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_coordProj (subPSet J)),
    TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_coordProj (subPSet J))]
  congr 1
  ext i K
  simp only [Function.comp_apply, coordProj_apply, disorderVec_apply]
  have hspin : restrictSpin α K.1 = restrictSpin α' K.1 :=
    funext fun j ↦ by simp [restrictSpin_apply, h j.1 (mem_subPSet.1 K.2 j.2)]
  rw [hspin]

/-- Exact law of `psetMarginal (empMeasure X M α ·) J`. -/
theorem hasLaw_psetMarginal_empMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) (α : Config n M) (J : Finset (Fin n)) :
    HasLaw (fun ω ↦ psetMarginal (empMeasure X M α ω) J)
      ((Measure.pi fun _ : Fin (n * M - 1 + 1) ↦
        (psetMarginal (productPSet μ) J : Measure (subPSet J → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P := by
  have hemp : (fun ω ↦ psetMarginal (empMeasure X M α ω) J) = fun ω ↦
      marginal (TauCeti.Probability.empiricalMeasure (fun i K ↦ X K (restrictSpin α K) i ω)
        (n * M - 1)) (subPSet J) :=
    funext fun ω ↦ by rw [psetMarginal_def, empMeasure_def]; simp_rw [disorderVec_def]
  rw [hemp, psetMarginal_def, productPSet_def]
  exact hasLaw_field_marginal_empiricalMeasure hX.1 hX.2 (restrictSpin α) (subPSet J) (n * M - 1)

/-- Identical distribution of `psetMarginal (empMeasure X M α ·) J` across configurations. -/
theorem identDistrib_psetMarginal_empMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) (α α' : Config n M) (J : Finset (Fin n)) :
    IdentDistrib (fun ω ↦ psetMarginal (empMeasure X M α ω) J)
      (fun ω ↦ psetMarginal (empMeasure X M α' ω) J) P P :=
  ⟨(hasLaw_psetMarginal_empMeasure hX M α J).aemeasurable,
    (hasLaw_psetMarginal_empMeasure hX M α' J).aemeasurable,
    (hasLaw_psetMarginal_empMeasure hX M α J).map_eq.trans
      (hasLaw_psetMarginal_empMeasure hX M α' J).map_eq.symm⟩

/-- Sanov LDP for the marginal empirical measure `psetMarginal (empMeasure X (M + 1) (α M) ·) J`. -/
theorem hasLDP_psetMarginal_empMeasure {n : ℕ} {S Ω : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hn : 0 < n) (hX : IsDisorderLaw P μ X) (J : Finset (Fin n))
    (α : ∀ M : ℕ, Config n (M + 1)) :
    TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (fun ω ↦ psetMarginal (empMeasure X (M + 1) (α M) ω) J))
      (TauCeti.Probability.sanovRate (psetMarginal (productPSet μ) J)) :=
  hasLDP_emp_subseq_of_map_eq hn (psetMarginal (productPSet μ) J) fun M ↦
    (hasLaw_psetMarginal_empMeasure hX (M + 1) (α M) J).map_eq

private theorem restrictSpin_eq_of_eq_on {n M : ℕ} {A : Finset (Fin n)} {α α' : Config n M}
    (h_eq : ∀ j ∈ A, α j = α' j) {J : PSet n} (hJ : J ∈ subPSet A) :
    restrictSpin α J = restrictSpin α' J :=
  funext fun j ↦ by simp [restrictSpin_apply, h_eq j.1 (mem_subPSet.1 hJ j.2)]

private theorem restrictSpin_ne_of_ne_off {n M : ℕ} {A : Finset (Fin n)} {α α' : Config n M}
    (h_ne : ∀ j ∉ A, α j ≠ α' j) {J : PSet n} (hJ : J ∉ subPSet A) :
    restrictSpin α J ≠ restrictSpin α' J := by
  have hnsub : ¬ J.1 ⊆ A := fun hsub ↦ hJ (mem_subPSet.2 hsub)
  obtain ⟨j, hjJ, hjA⟩ := Finset.not_subset.1 hnsub
  intro hspin
  have hv := congrFun hspin ⟨j, hjJ⟩
  simp only [restrictSpin_apply] at hv
  exact h_ne j hjA (Fin.ext hv)

/-- Exact coupled law of `(empMeasure X M α, empMeasure X M α')` for agreement set `A`. -/
theorem hasLaw_pair_empMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) (A : PSet n) {α α' : Config n M}
    (h_eq : ∀ j ∈ A.1, α j = α' j) (h_ne : ∀ j ∉ A.1, α j ≠ α' j) :
    HasLaw (fun ω ↦ (empMeasure X M α ω, empMeasure X M α' ω))
      (((Measure.pi fun _ : Fin (n * M - 1 + 1) ↦
        (((productPSet μ).prod (marginal (productPSet μ) (subPSet A.1)ᶜ) :
          ProbabilityMeasure ((PSet n → S) × (↥(subPSet A.1)ᶜ → S))) :
            Measure ((PSet n → S) × (↥(subPSet A.1)ᶜ → S)))).map
        TauCeti.Probability.empiricalMeasureOfFintype).map (pairProjMap (subPSet A.1))) P := by
  have hemp : (fun ω ↦ (empMeasure X M α ω, empMeasure X M α' ω)) = fun ω ↦
      (TauCeti.Probability.empiricalMeasure (fun i J ↦ X J (restrictSpin α J) i ω) (n * M - 1),
       TauCeti.Probability.empiricalMeasure (fun i J ↦ X J (restrictSpin α' J) i ω) (n * M - 1)) :=
    funext fun ω ↦ by rw [empMeasure_def, empMeasure_def]; simp_rw [disorderVec_def]
  rw [hemp, productPSet_def]
  exact hasLaw_field_pair_empiricalMeasure hX.1 hX.2 (B := subPSet A.1)
    (fun _ hJ ↦ restrictSpin_eq_of_eq_on h_eq hJ)
    (fun _ hJ ↦ restrictSpin_ne_of_ne_off h_ne hJ) (n * M - 1)

/-- Pushforward law of `(empMeasure X M α, empMeasure X M α')` on `Fin (n * M)` when `n * M ≠ 0`. -/
theorem map_pair_empMeasure_eq {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) [NeZero (n * M)] (A : PSet n)
    {α α' : Config n M} (h_eq : ∀ j ∈ A.1, α j = α' j) (h_ne : ∀ j ∉ A.1, α j ≠ α' j) :
    P.map (fun ω ↦ (empMeasure X M α ω, empMeasure X M α' ω)) =
      ((Measure.pi fun _ : Fin (n * M) ↦
        (((productPSet μ).prod (marginal (productPSet μ) (subPSet A.1)ᶜ) :
          ProbabilityMeasure ((PSet n → S) × (↥(subPSet A.1)ᶜ → S))) :
            Measure ((PSet n → S) × (↥(subPSet A.1)ᶜ → S)))).map
        TauCeti.Probability.empiricalMeasureOfFintype).map (pairProjMap (subPSet A.1)) := by
  have hN : n * M - 1 + 1 = n * M := Nat.sub_add_cancel (Nat.pos_of_neZero (n * M))
  rw [(hasLaw_pair_empMeasure hX M A h_eq h_ne).map_eq]
  exact congrArg (fun m ↦ m.map (pairProjMap (subPSet A.1)))
    (map_empiricalMeasureOfFintype_pi_congr
      (((productPSet μ).prod (marginal (productPSet μ) (subPSet A.1)ᶜ) :
        ProbabilityMeasure ((PSet n → S) × (↥(subPSet A.1)ᶜ → S))) :
          Measure ((PSet n → S) × (↥(subPSet A.1)ᶜ → S))) hN)

/-- Identical distribution of coupled empirical measures with the same agreement set `A`. -/
theorem identDistrib_pair_empMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) (A : PSet n)
    {α₁ α₁' α₂ α₂' : Config n M}
    (h_eq₁ : ∀ j ∈ A.1, α₁ j = α₁' j) (h_ne₁ : ∀ j ∉ A.1, α₁ j ≠ α₁' j)
    (h_eq₂ : ∀ j ∈ A.1, α₂ j = α₂' j) (h_ne₂ : ∀ j ∉ A.1, α₂ j ≠ α₂' j) :
    IdentDistrib (fun ω ↦ (empMeasure X M α₁ ω, empMeasure X M α₁' ω))
      (fun ω ↦ (empMeasure X M α₂ ω, empMeasure X M α₂' ω)) P P :=
  ⟨(hasLaw_pair_empMeasure hX M A h_eq₁ h_ne₁).aemeasurable,
    (hasLaw_pair_empMeasure hX M A h_eq₂ h_ne₂).aemeasurable,
    (hasLaw_pair_empMeasure hX M A h_eq₁ h_ne₁).map_eq.trans
      (hasLaw_pair_empMeasure hX M A h_eq₂ h_ne₂).map_eq.symm⟩

/-- **Lemma 3.3 (Relative Sanov Theorem, `relative_Sanov`)**: for configurations `(α M, α' M)`
with agreement set `A : PSet n`, the pair `(empMeasure X (M + 1) (α M), empMeasure X (M + 1)
(α' M))` satisfies an LDP at speed `(n * (M + 1))⁻¹` with good rate function `relSanovRate n μ A`
(goodness is `isGoodRateFunction_relSanovRate`). -/
theorem hasLDP_pair_empMeasure {n : ℕ} {S Ω : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hn : 0 < n) (hX : IsDisorderLaw P μ X) (A : PSet n)
    (α α' : ∀ M : ℕ, Config n (M + 1))
    (h_eq : ∀ M, ∀ j ∈ A.1, α M j = α' M j)
    (h_ne : ∀ M, ∀ j ∉ A.1, α M j ≠ α' M j) :
    TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (fun ω ↦ (empMeasure X (M + 1) (α M) ω, empMeasure X (M + 1) (α' M) ω)))
      (relSanovRate n μ A) := by
  have hrate : relSanovRate n μ A = relSanovRateGen μ (subPSet A.1) :=
    funext fun _ ↦ relSanovRate_def n μ A _
  rw [hrate]
  exact hasLDP_pair_empiricalMeasure hn μ (subPSet A.1) fun M ↦ by
    rw [(hasLaw_pair_empMeasure hX (M + 1) A (h_eq M) (h_ne M)).map_eq, productPSet_def]

/-- Independence of `empMeasure X M α` and `empMeasure X M α'` when `α` and `α'` disagree in
every species coordinate. -/
theorem indepFun_empMeasure_of_disjoint {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S}
    (hX : IsDisorderLaw P μ X) (M : ℕ) {α α' : Config n M}
    (h_ne : ∀ j : Fin n, α j ≠ α' j) :
    IndepFun (empMeasure X M α) (empMeasure X M α') P := by
  have hspin : ∀ J : PSet n, restrictSpin α J ≠ restrictSpin α' J := fun J ↦ by
    obtain ⟨j, hj⟩ := J.2
    intro h
    have hv := congrFun h ⟨j, hj⟩
    simp only [restrictSpin_apply] at hv
    exact h_ne j (Fin.ext hv)
  have hemp1 : empMeasure X M α = fun ω ↦
      TauCeti.Probability.empiricalMeasure (fun i J ↦ X J (restrictSpin α J) i ω) (n * M - 1) :=
    funext fun ω ↦ by rw [empMeasure_def]; simp_rw [disorderVec_def]
  have hemp2 : empMeasure X M α' = fun ω ↦
      TauCeti.Probability.empiricalMeasure (fun i J ↦ X J (restrictSpin α' J) i ω) (n * M - 1) :=
    funext fun ω ↦ by rw [empMeasure_def]; simp_rw [disorderVec_def]
  rw [hemp1, hemp2]
  exact indepFun_field_empiricalMeasure hX.1 hX.2 hspin (n * M - 1)

end NonhierarchicalEmp

/-! ### 4. Coarse-grained empirical measure along a chain `T` -/

section ChainEmp

private def chainSpin {n M : ℕ} (T : Chain n) (α : Config n M) (J : PSet n) :
    (k : T.level (levelIndex T J).succ) → ℕ :=
  fun k ↦ (α k.1).1

private theorem levelIndex_succ_le_iff {n : ℕ} (T : Chain n) (J : PSet n) (k : Fin (n + 1)) :
    (levelIndex T J).succ ≤ k ↔ J ∈ prefixPSet T k := by
  have hspec := mem_levelSet.1 (levelIndex_spec T J)
  constructor
  · intro hle
    exact mem_prefixPSet.2 (hspec.1.trans (T.strictMono.monotone hle))
  · intro hmem
    by_contra hnot
    have hlt : k < (levelIndex T J).succ := lt_of_not_ge hnot
    have hle : k ≤ (levelIndex T J).castSucc := Nat.le_of_lt_succ hlt
    exact hspec.2 ((mem_prefixPSet.1 hmem).trans (T.strictMono.monotone hle))

private theorem exists_mem_level_succ_not_mem {n : ℕ} (T : Chain n) (k : Fin n) :
    ∃ j : Fin n, j ∈ T.level k.succ ∧ j ∉ T.level k.castSucc := by
  have hcard : (T.level k.castSucc).card < (T.level k.succ).card := by
    rw [T.card_level, T.card_level]
    exact Nat.lt_succ_self k.1
  have hnsub : ¬ T.level k.succ ⊆ T.level k.castSucc := fun hsub ↦
    (Finset.card_le_card hsub).not_gt hcard
  exact Finset.not_subset.1 hnsub

private theorem chainSpin_eq_of_eq_on_level {n M : ℕ} (T : Chain n) {k : Fin (n + 1)}
    {α α' : Config n M} (h_eq : ∀ j ∈ T.level k, α j = α' j)
    {J : PSet n} (hJ : J ∈ prefixPSet T k) :
    chainSpin T α J = chainSpin T α' J := by
  have hle : (levelIndex T J).succ ≤ k := (levelIndex_succ_le_iff T J k).2 hJ
  funext r
  simp only [chainSpin, h_eq r.1 (T.strictMono.monotone hle r.2)]

private theorem chainSpin_ne_of_ne_next_level {n M : ℕ} (T : Chain n) {k : Fin (n + 1)}
    {α α' : Config n M}
    (h_ne : ∀ (hk : k.1 < n) (j : Fin n),
      j ∈ T.level ⟨k.1 + 1, by omega⟩ → j ∉ T.level k → α j ≠ α' j)
    {J : PSet n} (hJ : J ∉ prefixPSet T k) :
    chainSpin T α J ≠ chainSpin T α' J := by
  have hlt : k < (levelIndex T J).succ :=
    lt_of_not_ge (fun hle ↦ hJ ((levelIndex_succ_le_iff T J k).1 hle))
  have hk : k.1 < n := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hlt) (levelIndex T J).isLt
  let k' : Fin n := ⟨k.1, hk⟩
  have hk'_cast : k'.castSucc = k := Fin.ext rfl
  have hk'_succ : k'.succ = ⟨k.1 + 1, by omega⟩ := Fin.ext rfl
  have hk'_le : k'.succ ≤ (levelIndex T J).succ := Nat.succ_le_of_lt hlt
  obtain ⟨j, hj_succ, hj_not⟩ := exists_mem_level_succ_not_mem T k'
  have hj_mem : j ∈ T.level (levelIndex T J).succ := T.strictMono.monotone hk'_le hj_succ
  intro hspin
  have hv := congrFun hspin ⟨j, hj_mem⟩
  simp only [chainSpin] at hv
  exact h_ne hk j (hk'_succ ▸ hj_succ) (hk'_cast ▸ hj_not) (Fin.ext hv)

/-- Exact law of `chainEmpMeasure T Y M α` for any volume parameter `M`. -/
theorem hasLaw_chainEmpMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) (α : Config n M) :
    HasLaw (chainEmpMeasure T Y M α)
      ((Measure.pi fun _ : Fin (n * M - 1 + 1) ↦ (productPSet μ : Measure (PSet n → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P := by
  have hemp : chainEmpMeasure T Y M α = fun ω ↦
      TauCeti.Probability.empiricalMeasure (fun i J ↦ Y J (chainSpin T α J) i ω) (n * M - 1) :=
    funext fun ω ↦ by rw [chainEmpMeasure_def]; simp_rw [chainDisorderVec_def]; rfl
  rw [hemp, productPSet_def]
  exact hasLaw_field_empiricalMeasure hY.1 hY.2 (chainSpin T α) (n * M - 1)

/-- Pushforward law of `chainEmpMeasure T Y M α` on `Fin (n * M)` when `n * M ≠ 0`. -/
theorem map_chainEmpMeasure_eq {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) [NeZero (n * M)] (α : Config n M) :
    P.map (chainEmpMeasure T Y M α) =
      (Measure.pi fun _ : Fin (n * M) ↦ (productPSet μ : Measure (PSet n → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype := by
  have hN : n * M - 1 + 1 = n * M := Nat.sub_add_cancel (Nat.pos_of_neZero (n * M))
  rw [(hasLaw_chainEmpMeasure hY M α).map_eq]
  exact map_empiricalMeasureOfFintype_pi_congr (productPSet μ : Measure (PSet n → S)) hN

/-- Coarse-grained empirical measures `chainEmpMeasure T Y M α` are identically distributed across
configurations `α`. -/
theorem identDistrib_chainEmpMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) (α α' : Config n M) :
    IdentDistrib (chainEmpMeasure T Y M α) (chainEmpMeasure T Y M α') P P :=
  ⟨(hasLaw_chainEmpMeasure hY M α).aemeasurable, (hasLaw_chainEmpMeasure hY M α').aemeasurable,
    (hasLaw_chainEmpMeasure hY M α).map_eq.trans (hasLaw_chainEmpMeasure hY M α').map_eq.symm⟩

/-- Sanov LDP for `chainEmpMeasure T Y (M + 1) (α M)` along `N = n * (M + 1)`. -/
theorem hasLDP_chainEmpMeasure {n : ℕ} {S Ω : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hn : 0 < n) (hY : IsChainDisorderLaw P μ T Y) (α : ∀ M : ℕ, Config n (M + 1)) :
    TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (chainEmpMeasure T Y (M + 1) (α M)))
      (TauCeti.Probability.sanovRate (productPSet μ)) :=
  hasLDP_emp_subseq_of_map_eq hn (productPSet μ) fun M ↦
    (hasLaw_chainEmpMeasure hY (M + 1) (α M)).map_eq

/-- Pointwise agreement of `psetMarginal (chainEmpMeasure T Y M α ω) (T.level k)` when `α` and
`α'` agree on `T.level k`. -/
theorem marginal_chainEmpMeasure_eq_of_eq_on_level {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    {M : ℕ} {k : Fin (n + 1)} {α α' : Config n M}
    (h : ∀ j ∈ T.level k, α j = α' j) (ω : Ω) :
    psetMarginal (chainEmpMeasure T Y M α ω) (T.level k) =
      psetMarginal (chainEmpMeasure T Y M α' ω) (T.level k) := by
  rw [psetMarginal_def, psetMarginal_def, marginal_def, marginal_def, chainEmpMeasure_def,
    chainEmpMeasure_def, empiricalMeasure_eq_empiricalMeasureOfFintype,
    empiricalMeasure_eq_empiricalMeasureOfFintype,
    TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_coordProj (subPSet (T.level k))),
    TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_coordProj (subPSet (T.level k)))]
  congr 1
  ext i J
  simp only [Function.comp_apply, coordProj_apply, chainDisorderVec_apply]
  have hspin : chainSpin T α J.1 = chainSpin T α' J.1 :=
    chainSpin_eq_of_eq_on_level T h (by simpa only [prefixPSet_def] using J.2)
  change Y J.1 (chainSpin T α J.1) i.1 ω = Y J.1 (chainSpin T α' J.1) i.1 ω
  rw [hspin]

/-- Exact law of `psetMarginal (chainEmpMeasure T Y M α ·) (T.level k)`. -/
theorem hasLaw_prefixMarginal_chainEmpMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) (α : Config n M) (k : Fin (n + 1)) :
    HasLaw (fun ω ↦ psetMarginal (chainEmpMeasure T Y M α ω) (T.level k))
      ((Measure.pi fun _ : Fin (n * M - 1 + 1) ↦
        (psetMarginal (productPSet μ) (T.level k) : Measure (subPSet (T.level k) → S))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P := by
  have hemp : (fun ω ↦ psetMarginal (chainEmpMeasure T Y M α ω) (T.level k)) = fun ω ↦
      marginal (TauCeti.Probability.empiricalMeasure (fun i J ↦ Y J (chainSpin T α J) i ω)
        (n * M - 1)) (subPSet (T.level k)) :=
    funext fun ω ↦ by
      rw [psetMarginal_def, chainEmpMeasure_def]; simp_rw [chainDisorderVec_def]; rfl
  rw [hemp, psetMarginal_def, productPSet_def]
  exact hasLaw_field_marginal_empiricalMeasure hY.1 hY.2 (chainSpin T α)
    (subPSet (T.level k)) (n * M - 1)

/-- Identical distribution of prefix marginals of `chainEmpMeasure T Y`. -/
theorem identDistrib_prefixMarginal_chainEmpMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) (α α' : Config n M) (k : Fin (n + 1)) :
    IdentDistrib (fun ω ↦ psetMarginal (chainEmpMeasure T Y M α ω) (T.level k))
      (fun ω ↦ psetMarginal (chainEmpMeasure T Y M α' ω) (T.level k)) P P :=
  ⟨(hasLaw_prefixMarginal_chainEmpMeasure hY M α k).aemeasurable,
    (hasLaw_prefixMarginal_chainEmpMeasure hY M α' k).aemeasurable,
    (hasLaw_prefixMarginal_chainEmpMeasure hY M α k).map_eq.trans
      (hasLaw_prefixMarginal_chainEmpMeasure hY M α' k).map_eq.symm⟩

/-- Sanov LDP for the prefix marginal `psetMarginal (chainEmpMeasure T Y (M + 1) (α M) ·)
(T.level k)`. -/
theorem hasLDP_prefixMarginal_chainEmpMeasure {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hn : 0 < n) (hY : IsChainDisorderLaw P μ T Y) (k : Fin (n + 1))
    (α : ∀ M : ℕ, Config n (M + 1)) :
    TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (fun ω ↦ psetMarginal (chainEmpMeasure T Y (M + 1) (α M) ω) (T.level k)))
      (TauCeti.Probability.sanovRate (psetMarginal (productPSet μ) (T.level k))) :=
  hasLDP_emp_subseq_of_map_eq hn (psetMarginal (productPSet μ) (T.level k)) fun M ↦
    (hasLaw_prefixMarginal_chainEmpMeasure hY (M + 1) (α M) k).map_eq

/-- Independence of `chainEmpMeasure T Y M α` and `chainEmpMeasure T Y M α'` when `α` and `α'`
disagree on the unique element of `T.level 1`. -/
theorem indepFun_chainEmpMeasure_of_disjoint_level_one {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hn : 0 < n) (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) {α α' : Config n M}
    (h_ne : ∀ j ∈ T.level ⟨1, by omega⟩, α j ≠ α' j) :
    IndepFun (chainEmpMeasure T Y M α) (chainEmpMeasure T Y M α') P := by
  have hspin : ∀ J : PSet n, chainSpin T α J ≠ chainSpin T α' J := fun J ↦
    chainSpin_ne_of_ne_next_level (k := 0) T
      (fun _ j hj _ ↦ h_ne j hj)
      (by simp)
  have hemp1 : chainEmpMeasure T Y M α = fun ω ↦
      TauCeti.Probability.empiricalMeasure (fun i J ↦ Y J (chainSpin T α J) i ω) (n * M - 1) :=
    funext fun ω ↦ by rw [chainEmpMeasure_def]; simp_rw [chainDisorderVec_def]; rfl
  have hemp2 : chainEmpMeasure T Y M α' = fun ω ↦
      TauCeti.Probability.empiricalMeasure (fun i J ↦ Y J (chainSpin T α' J) i ω) (n * M - 1) :=
    funext fun ω ↦ by rw [chainEmpMeasure_def]; simp_rw [chainDisorderVec_def]; rfl
  rw [hemp1, hemp2]
  exact indepFun_field_empiricalMeasure hY.1 hY.2 hspin (n * M - 1)

/-- Exact coupled law of `(chainEmpMeasure T Y M α, chainEmpMeasure T Y M α')` when `α` and `α'`
agree on `T.level k.succ` and disagree on the next chain increment `T.level (k + 2) \ T.level
(k + 1)` (vacuously when `k.1 + 1 = n`). -/
theorem hasLaw_pair_chainEmpMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) (k : Fin n) {α α' : Config n M}
    (h_eq : ∀ j ∈ T.level k.succ, α j = α' j)
    (h_ne : ∀ (hk : k.1 + 1 < n) (j : Fin n),
      j ∈ T.level ⟨k.1 + 2, by omega⟩ → j ∉ T.level k.succ → α j ≠ α' j) :
    HasLaw (fun ω ↦ (chainEmpMeasure T Y M α ω, chainEmpMeasure T Y M α' ω))
      (((Measure.pi fun _ : Fin (n * M - 1 + 1) ↦
        (((productPSet μ).prod (marginal (productPSet μ) (prefixPSet T k.succ)ᶜ) :
          ProbabilityMeasure ((PSet n → S) × (↥(prefixPSet T k.succ)ᶜ → S))) :
            Measure ((PSet n → S) × (↥(prefixPSet T k.succ)ᶜ → S)))).map
        TauCeti.Probability.empiricalMeasureOfFintype).map (pairProjMap (prefixPSet T k.succ)))
      P := by
  have hemp : (fun ω ↦ (chainEmpMeasure T Y M α ω, chainEmpMeasure T Y M α' ω)) = fun ω ↦
      (TauCeti.Probability.empiricalMeasure (fun i J ↦ Y J (chainSpin T α J) i ω) (n * M - 1),
       TauCeti.Probability.empiricalMeasure (fun i J ↦ Y J (chainSpin T α' J) i ω) (n * M - 1)) :=
    funext fun ω ↦ by
      rw [chainEmpMeasure_def, chainEmpMeasure_def]; simp_rw [chainDisorderVec_def]; rfl
  rw [hemp, productPSet_def]
  exact hasLaw_field_pair_empiricalMeasure hY.1 hY.2 (B := prefixPSet T k.succ)
    (fun _ hJ ↦ chainSpin_eq_of_eq_on_level T h_eq hJ)
    (fun _ hJ ↦ chainSpin_ne_of_ne_next_level T h_ne hJ) (n * M - 1)

/-- Pushforward law of `(chainEmpMeasure T Y M α, chainEmpMeasure T Y M α')` on `Fin (n * M)` when
`n * M ≠ 0`. -/
theorem map_pair_chainEmpMeasure_eq {n : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) [NeZero (n * M)] (k : Fin n)
    {α α' : Config n M}
    (h_eq : ∀ j ∈ T.level k.succ, α j = α' j)
    (h_ne : ∀ (hk : k.1 + 1 < n) (j : Fin n),
      j ∈ T.level ⟨k.1 + 2, by omega⟩ → j ∉ T.level k.succ → α j ≠ α' j) :
    P.map (fun ω ↦ (chainEmpMeasure T Y M α ω, chainEmpMeasure T Y M α' ω)) =
      ((Measure.pi fun _ : Fin (n * M) ↦
        (((productPSet μ).prod (marginal (productPSet μ) (prefixPSet T k.succ)ᶜ) :
          ProbabilityMeasure ((PSet n → S) × (↥(prefixPSet T k.succ)ᶜ → S))) :
            Measure ((PSet n → S) × (↥(prefixPSet T k.succ)ᶜ → S)))).map
        TauCeti.Probability.empiricalMeasureOfFintype).map (pairProjMap (prefixPSet T k.succ)) := by
  have hN : n * M - 1 + 1 = n * M := Nat.sub_add_cancel (Nat.pos_of_neZero (n * M))
  rw [(hasLaw_pair_chainEmpMeasure hY M k h_eq h_ne).map_eq]
  exact congrArg (fun m ↦ m.map (pairProjMap (prefixPSet T k.succ)))
    (map_empiricalMeasureOfFintype_pi_congr
      (((productPSet μ).prod (marginal (productPSet μ) (prefixPSet T k.succ)ᶜ) :
        ProbabilityMeasure ((PSet n → S) × (↥(prefixPSet T k.succ)ᶜ → S))) :
          Measure ((PSet n → S) × (↥(prefixPSet T k.succ)ᶜ → S))) hN)

/-- Identical distribution of coupled coarse-grained empirical measures sharing level `k.succ`. -/
theorem identDistrib_pair_chainEmpMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (M : ℕ) (k : Fin n)
    {α₁ α₁' α₂ α₂' : Config n M}
    (h_eq₁ : ∀ j ∈ T.level k.succ, α₁ j = α₁' j)
    (h_ne₁ : ∀ (hk : k.1 + 1 < n) (j : Fin n),
      j ∈ T.level ⟨k.1 + 2, by omega⟩ → j ∉ T.level k.succ → α₁ j ≠ α₁' j)
    (h_eq₂ : ∀ j ∈ T.level k.succ, α₂ j = α₂' j)
    (h_ne₂ : ∀ (hk : k.1 + 1 < n) (j : Fin n),
      j ∈ T.level ⟨k.1 + 2, by omega⟩ → j ∉ T.level k.succ → α₂ j ≠ α₂' j) :
    IdentDistrib (fun ω ↦ (chainEmpMeasure T Y M α₁ ω, chainEmpMeasure T Y M α₁' ω))
      (fun ω ↦ (chainEmpMeasure T Y M α₂ ω, chainEmpMeasure T Y M α₂' ω)) P P :=
  ⟨(hasLaw_pair_chainEmpMeasure hY M k h_eq₁ h_ne₁).aemeasurable,
    (hasLaw_pair_chainEmpMeasure hY M k h_eq₂ h_ne₂).aemeasurable,
    (hasLaw_pair_chainEmpMeasure hY M k h_eq₁ h_ne₁).map_eq.trans
      (hasLaw_pair_chainEmpMeasure hY M k h_eq₂ h_ne₂).map_eq.symm⟩

/-- Coupled relative Sanov LDP for `chainEmpMeasure T Y` sharing level `k.succ` and disagreeing on
the next chain increment. -/
theorem hasLDP_pair_chainEmpMeasure {n : ℕ} {S Ω : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : PSet n → ProbabilityMeasure S} {T : Chain n}
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hn : 0 < n) (hY : IsChainDisorderLaw P μ T Y) (k : Fin n)
    (α α' : ∀ M : ℕ, Config n (M + 1))
    (h_eq : ∀ M, ∀ j ∈ T.level k.succ, α M j = α' M j)
    (h_ne : ∀ M (hk : k.1 + 1 < n) (j : Fin n),
      j ∈ T.level ⟨k.1 + 2, by omega⟩ → j ∉ T.level k.succ → α M j ≠ α' M j) :
    TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (fun ω ↦
        (chainEmpMeasure T Y (M + 1) (α M) ω, chainEmpMeasure T Y (M + 1) (α' M) ω)))
      (relSanovRateGen μ (prefixPSet T k.succ)) :=
  hasLDP_pair_empiricalMeasure hn μ (prefixPSet T k.succ) fun M ↦ by
    rw [(hasLaw_pair_chainEmpMeasure hY (M + 1) k (h_eq M) (h_ne M)).map_eq, productPSet_def]

end ChainEmp

end Papers.arxiv_2106_07279
