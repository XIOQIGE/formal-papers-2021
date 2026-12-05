module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2109_12993.Defs

/-!
# `(D, F)` Ensemble Equivalence, Max-Degree Gate Chains, and Max-Sum Dynamic Programming

Formalization of Lemma 16 (`lem:df-stubstar`), the loopless max-degree formula and linear
gate-chain reduction, and Lemma 19 (`lem:dp-for-maxsum`, exact and truncated max-sum dynamic
programming recurrences) from Section 4 of Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, and
Varun Srikanth, *Constructing bounded degree graphs with prescribed degree and neighbor degree
sequences* (`arXiv:2109.12993`, `main.tex`).

## Main declarations

- **DF–StubStar equivalence**: `dfPairCount`, `EnsembleMatchesDF`,
  `ensembleMatchesDF_iff_exists_perm`, `isMultigraphDFRealization_iff_exists_aligned_ensemble`,
  `isSimpleDFRealization_iff_exists_aligned_ensemble`,
  `isMultigraphDFRealizable_iff_exists_aligned_ensemble`,
  `isLooplessDFRealizable_iff_exists_aligned_ensemble`,
  `isSimpleDFRealizable_iff_exists_aligned_ensemble`,
  `isConnectedSimpleDFRealizable_iff_exists_aligned_ensemble`,
  `isForestDFRealizable_iff_exists_aligned_ensemble`,
  `isTreeDFRealizable_iff_exists_aligned_ensemble`,
  `isCaterpillarDFRealizable_iff_exists_aligned_ensemble`,
  `dfBoundedEquations_iff_forall`, `exists_aligned_ensemble_iff_dfEquations`.
- **Max-degree formula & max-gate chains**: `sup_monoDegSeq_eq_sup_partition`,
  `sup_monoDegSeq_eq_sup_Icc`, `IsMaxGateChain`, `exists_isMaxGateChain_eq_iff`,
  `looplessMaxGateCircuit_iff`.
- **Max-sum DP (`t_{l, k}` and `\tilde{t}_{l, k}`)**: `maxAtMostSum`, `maxAtMostSum_zero_left`,
  `maxAtMostSum_zero_right`, `maxAtMostSum_one_left`, `maxAtMostSum_rec`,
  `maxAtMostSum_eq_prefixSum_sortDesc`, `truncMaxAtMostSum`, `truncDPRec`,
  `truncMaxAtMostSum_zero_left`, `truncMaxAtMostSum_zero_right`, `truncMaxAtMostSum_eq_truncDPRec`,
  `truncMaxAtMostSum_rec`, `sum_min_sub_truncDPRec_eq`, `card_filter_bipartiteDegLeft_eq`,
  `card_filter_monoDegSeq_eq`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`):
- Section 4, Lemma 16 (`\label{lem:df-stubstar}`, eqs. `eq:df-stubstar`,
  `eq:df-stubstar-non-negativity`, `main.tex:473-486`): `dfPairCount`, `EnsembleMatchesDF`,
  `ensembleMatchesDF_iff_exists_perm`, `isMultigraphDFRealization_iff_exists_aligned_ensemble`,
  `isSimpleDFRealization_iff_exists_aligned_ensemble`, `dfBoundedEquations_iff_forall`,
  `exists_aligned_ensemble_iff_dfEquations`.
- Section 4, loopless max-degree & gate circuit (`\label{eq:max-degree-lp}`,
  `main.tex:549-574`): `sup_monoDegSeq_eq_sup_partition`, `sup_monoDegSeq_eq_sup_Icc`,
  `IsMaxGateChain`, `exists_isMaxGateChain_eq_iff`, `looplessMaxGateCircuit_iff`.
- Section 4, Lemma 19 (`\label{lem:dp-for-maxsum}`, eqs. `eq:dp-for-maxsum-init`,
  `eq:dp-for-maxsum`, `main.tex:580-608`): `maxAtMostSum`, `maxAtMostSum_zero_left`,
  `maxAtMostSum_zero_right`, `maxAtMostSum_one_left`, `maxAtMostSum_rec`,
  `maxAtMostSum_eq_prefixSum_sortDesc`.
- Section 4, truncated DP (eqs. `eq:tdp-for-maxsum-init`, `eq:tdp-for-maxsum`,
  `main.tex:614-625`): `truncMaxAtMostSum`, `truncDPRec`, `truncMaxAtMostSum_zero_left`,
  `truncMaxAtMostSum_zero_right`, `truncMaxAtMostSum_eq_truncDPRec`, `truncMaxAtMostSum_rec`,
  `sum_min_sub_truncDPRec_eq`, `card_filter_bipartiteDegLeft_eq`, `card_filter_monoDegSeq_eq`.

## Formalization Notes

- In Lemma 19 (`main.tex:591-592`) and its truncated variant (`main.tex:620-621`), the
  recurrences are stated only for `l > 1` alongside `t_{l, 0} = 0`, omitting the `l = 1`
  evaluation / `t_{0, k} = 0` base case. With `t_{0, k} = 0` (every stub-star label and
  summand in `ℕ` bounded by `0` vanishes), the recurrences hold for all `l ≥ 1`.
-/

public section

namespace Papers.arxiv_2109_12993

open Finset

/-! ### 1. Equivalence of `(D, F)` Realizations and Stub-Star Ensembles -/

section DFEnsembleEquivalence

/-- Multiplicity $y_{d, f}$ of the pair `(d, f)` in `(D, F)` on a finite vertex type `V`. -/
def dfPairCount {V : Type*} [Fintype V] (D F : V → ℕ) (d f : ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ D v = d ∧ F v = f).card

theorem dfPairCount_def {V : Type*} [Fintype V] (D F : V → ℕ) (d f : ℕ) :
    dfPairCount D F d f = (Finset.univ.filter fun v ↦ D v = d ∧ F v = f).card := (rfl)

@[simp, grind =] theorem dfPairCount_comp_equiv {V V' : Type*} [Fintype V] [Fintype V']
    (e : V' ≃ V) (D F : V → ℕ) (d f : ℕ) :
    dfPairCount (D ∘ e) (F ∘ e) d f = dfPairCount D F d f := by
  classical
  simp only [dfPairCount_def, Function.comp_apply]
  exact Finset.card_equiv e fun v ↦ by simp

/-- Predicate asserting that ensemble `S` matches the `(d, f)` multiplicity counts of `(D, F)`. -/
def EnsembleMatchesDF {V : Type*} [Fintype V] (S : V → StubStar) (D F : V → ℕ) : Prop :=
  ∀ d f : ℕ,
    (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = d ∧ p.labelSum = f),
      ensembleCount S p) = dfPairCount D F d f

theorem ensembleMatchesDF_def {V : Type*} [Fintype V] (S : V → StubStar) (D F : V → ℕ) :
    EnsembleMatchesDF S D F =
      (∀ d f : ℕ,
        (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = d ∧ p.labelSum = f),
          ensembleCount S p) = dfPairCount D F d f) := (rfl)

private lemma sum_filter_ensembleCount_eq {V : Type*} [Fintype V] (S : V → StubStar)
    {P : Finset StubStar} (hS : ∀ v, S v ∈ P) (d f : ℕ) :
    (∑ p ∈ P.filter (fun p ↦ p.degree = d ∧ p.labelSum = f), ensembleCount S p) =
      (Finset.univ.filter fun v ↦ (S v).degree = d ∧ (S v).labelSum = f).card := by
  classical
  have hmap : ∀ v ∈ Finset.univ.filter (fun v ↦ (S v).degree = d ∧ (S v).labelSum = f),
      S v ∈ P.filter (fun p ↦ p.degree = d ∧ p.labelSum = f) := fun v hv ↦ by
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hS v, hv.2⟩
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  rw [Finset.sum_const, smul_eq_mul, mul_one, ensembleCount_def]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hv ↦ ⟨⟨hv ▸ hp.2.1, hv ▸ hp.2.2⟩, hv⟩, fun h ↦ h.2⟩

/-- An ensemble `S` satisfies `EnsembleMatchesDF S D F` iff some vertex permutation aligns `S`
pointwise with `(D, F)`. -/
theorem ensembleMatchesDF_iff_exists_perm {V : Type*} [Fintype V] (S : V → StubStar)
    (D F : V → ℕ) :
    EnsembleMatchesDF S D F ↔
      ∃ σ : Equiv.Perm V, ∀ v, (S (σ v)).degree = D v ∧ (S (σ v)).labelSum = F v := by
  classical
  constructor
  · intro h
    have hcard : ∀ df : ℕ × ℕ,
        (Finset.univ.filter fun v : V ↦ (D v, F v) = df).card =
          (Finset.univ.filter fun v : V ↦ ((S v).degree, (S v).labelSum) = df).card := by
      rintro ⟨d, f⟩
      have h1 := sum_filter_ensembleCount_eq S (P := Finset.univ.image S)
        (fun v ↦ Finset.mem_image_of_mem S (Finset.mem_univ v)) d f
      have h2 := h d f
      rw [dfPairCount_def] at h2
      have hcard_eq : (Finset.univ.filter fun v : V ↦ (D v, F v) = (d, f)).card =
          (Finset.univ.filter fun v : V ↦ ((S v).degree, (S v).labelSum) = (d, f)).card := by
        simpa only [Prod.mk.injEq] using h2.symm.trans h1
      exact hcard_eq
    have heq : ∀ df : ℕ × ℕ,
        Nonempty ({v : V // (D v, F v) = df} ≃ {v : V // ((S v).degree, (S v).labelSum) = df}) :=
      fun df ↦ ⟨Fintype.equivOfCardEq (by
        simp only [Fintype.card_subtype]
        exact hcard df)⟩
    let φ : ∀ df : ℕ × ℕ,
        {v : V // (D v, F v) = df} ≃ {v : V // ((S v).degree, (S v).labelSum) = df} :=
      fun df ↦ Classical.choice (heq df)
    let e₁ : V ≃ Σ df : ℕ × ℕ, {v : V // (D v, F v) = df} :=
      (Equiv.sigmaFiberEquiv (fun v : V ↦ (D v, F v))).symm
    let e₂ : (Σ df : ℕ × ℕ, {v : V // ((S v).degree, (S v).labelSum) = df}) ≃ V :=
      Equiv.sigmaFiberEquiv (fun v : V ↦ ((S v).degree, (S v).labelSum))
    let σ : Equiv.Perm V := (e₁.trans (Equiv.sigmaCongrRight φ)).trans e₂
    refine ⟨σ, fun v ↦ ?_⟩
    have hv := (φ (D v, F v) ⟨v, rfl⟩).2
    have he1 : e₁ v = ⟨(D v, F v), ⟨v, rfl⟩⟩ := rfl
    have hσv : σ v = (φ (D v, F v) ⟨v, rfl⟩).1 := by
      dsimp only [σ, Equiv.trans_apply]
      rw [he1]
      rfl
    rw [hσv]
    exact Prod.mk.inj hv
  · rintro ⟨σ, hσ⟩ d f
    rw [sum_filter_ensembleCount_eq S (P := Finset.univ.image S)
      (fun v ↦ Finset.mem_image_of_mem S (Finset.mem_univ v)) d f, dfPairCount_def]
    refine Finset.card_equiv σ.symm fun v ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨(hσ (σ.symm v)).1.symm.trans (by simpa using h.1),
        (hσ (σ.symm v)).2.symm.trans (by simpa using h.2)⟩,
      fun h ↦ ⟨by simpa using (hσ (σ.symm v)).1.trans h.1,
        by simpa using (hσ (σ.symm v)).2.trans h.2⟩⟩

/-- Pointwise multigraph `(D, F)`–stub-star equivalence. -/
theorem isMultigraphDFRealization_iff_exists_aligned_ensemble {V : Type*} {β : Type*}
    [Fintype V] (G : Graph V β) (D F : V → ℕ) :
    IsMultigraphDFRealization G D F ↔
      ∃ S : V → StubStar, IsMultigraphEnsembleRealization G S ∧
        ∀ v, (S v).degree = D v ∧ (S v).labelSum = F v := by
  constructor
  · intro hG
    rw [isMultigraphDFRealization_iff] at hG
    rcases hG with ⟨hV, hE, hD, hF⟩
    refine ⟨multigraphToEnsemble G hE, ?_, fun v ↦ ?_⟩
    · rw [isMultigraphEnsembleRealization_iff]
      exact ⟨hV, hE, fun v ↦ (multigraphToEnsemble_labels G hE v).symm⟩
    · exact ⟨by rw [StubStar.degree_def, multigraphToEnsemble_labels, card_multigraphStubLabels hE,
          hD v],
        by rw [StubStar.labelSum_def, multigraphToEnsemble_labels, ← multigraphNeighborDegSum_def,
          hF v]⟩
  · rintro ⟨S, hS, halign⟩
    have hDF := hS.isMultigraphDFRealization
    rw [isMultigraphDFRealization_iff] at hDF ⊢
    exact ⟨hDF.1, hDF.2.1, fun v ↦ (hDF.2.2.1 v).trans (halign v).1,
      fun v ↦ (hDF.2.2.2 v).trans (halign v).2⟩

/-- Pointwise simple-graph `(D, F)`–stub-star equivalence. -/
theorem isSimpleDFRealization_iff_exists_aligned_ensemble {V : Type*} [Fintype V]
    (G : SimpleGraph V) (D F : V → ℕ) :
    IsSimpleDFRealization G D F ↔
      ∃ S : V → StubStar, IsSimpleEnsembleRealization G S ∧
        ∀ v, (S v).degree = D v ∧ (S v).labelSum = F v := by
  constructor
  · intro hG
    rw [isSimpleDFRealization_iff] at hG
    rcases hG with ⟨hD, hF⟩
    refine ⟨simpleGraphToEnsemble G, ?_, fun v ↦ ?_⟩
    · rw [isSimpleEnsembleRealization_iff]
      exact fun v ↦ (simpleGraphToEnsemble_labels G v).symm
    · exact ⟨by rw [StubStar.degree_def, simpleGraphToEnsemble_labels, card_simpleStubLabels, hD v],
        by rw [StubStar.labelSum_def, simpleGraphToEnsemble_labels, sum_simpleStubLabels, hF v]⟩
  · rintro ⟨S, hS, halign⟩
    have hDF := hS.isSimpleDFRealization
    rw [isSimpleDFRealization_iff] at hDF ⊢
    exact ⟨fun v ↦ (hDF.1 v).trans (halign v).1, fun v ↦ (hDF.2 v).trans (halign v).2⟩

/-- Existential multigraph realizability bridge between `(D, F)` and aligned ensembles. -/
theorem isMultigraphDFRealizable_iff_exists_aligned_ensemble {V : Type*} [Fintype V]
    (D F : V → ℕ) :
    IsMultigraphDFRealizable D F ↔
      ∃ S : V → StubStar, (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
        IsMultigraphEnsembleRealizable S := by
  constructor
  · intro h; rw [isMultigraphDFRealizable_iff] at h; rcases h with ⟨β, G, hG⟩
    obtain ⟨S, hS, halign⟩ := (isMultigraphDFRealization_iff_exists_aligned_ensemble G D F).mp hG
    refine ⟨S, halign, ?_⟩
    rw [isMultigraphEnsembleRealizable_iff]
    exact ⟨β, G, hS⟩
  · rintro ⟨S, halign, hS⟩; rw [isMultigraphEnsembleRealizable_iff] at hS; rcases hS with ⟨β, G, hS⟩
    rw [isMultigraphDFRealizable_iff]
    exact ⟨β, G, (isMultigraphDFRealization_iff_exists_aligned_ensemble G D F).mpr ⟨S, hS, halign⟩⟩

/-- Existential loopless-multigraph realizability bridge between `(D, F)` and aligned ensembles. -/
theorem isLooplessDFRealizable_iff_exists_aligned_ensemble {V : Type*} [Fintype V]
    (D F : V → ℕ) :
    IsLooplessDFRealizable D F ↔
      ∃ S : V → StubStar, (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
        IsLooplessEnsembleRealizable S := by
  constructor
  · intro h; rw [isLooplessDFRealizable_iff] at h; rcases h with ⟨β, G, hL, hG⟩
    obtain ⟨S, hS, halign⟩ := (isMultigraphDFRealization_iff_exists_aligned_ensemble G D F).mp hG
    refine ⟨S, halign, ?_⟩
    rw [isLooplessEnsembleRealizable_iff]
    exact ⟨β, G, hL, hS⟩
  · rintro ⟨S, halign, hS⟩; rw [isLooplessEnsembleRealizable_iff] at hS
    rcases hS with ⟨β, G, hL, hS⟩
    rw [isLooplessDFRealizable_iff]
    exact ⟨β, G, hL,
      (isMultigraphDFRealization_iff_exists_aligned_ensemble G D F).mpr ⟨S, hS, halign⟩⟩

/-- Existential simple-graph realizability bridge between `(D, F)` and aligned ensembles. -/
theorem isSimpleDFRealizable_iff_exists_aligned_ensemble {V : Type*} [Fintype V]
    (D F : V → ℕ) :
    IsSimpleDFRealizable D F ↔
      ∃ S : V → StubStar, (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
        IsSimpleEnsembleRealizable S := by
  constructor
  · intro h; rw [isSimpleDFRealizable_iff] at h; rcases h with ⟨G, hG⟩
    obtain ⟨S, hS, halign⟩ := (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mp hG
    refine ⟨S, halign, ?_⟩
    rw [isSimpleEnsembleRealizable_iff]
    exact ⟨G, hS⟩
  · rintro ⟨S, halign, hS⟩; rw [isSimpleEnsembleRealizable_iff] at hS; rcases hS with ⟨G, hS⟩
    rw [isSimpleDFRealizable_iff]
    exact ⟨G, (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mpr ⟨S, hS, halign⟩⟩

/-- Existential connected simple-graph realizability bridge between `(D, F)` and ensembles. -/
theorem isConnectedSimpleDFRealizable_iff_exists_aligned_ensemble {V : Type*} [Fintype V]
    (D F : V → ℕ) :
    IsConnectedSimpleDFRealizable D F ↔
      ∃ S : V → StubStar, (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
        IsConnectedSimpleEnsembleRealizable S := by
  constructor
  · intro h; rw [isConnectedSimpleDFRealizable_iff] at h; rcases h with ⟨G, hC, hG⟩
    obtain ⟨S, hS, halign⟩ := (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mp hG
    refine ⟨S, halign, ?_⟩
    rw [isConnectedSimpleEnsembleRealizable_iff]
    exact ⟨G, hC, hS⟩
  · rintro ⟨S, halign, hS⟩; rw [isConnectedSimpleEnsembleRealizable_iff] at hS
    rcases hS with ⟨G, hC, hS⟩
    rw [isConnectedSimpleDFRealizable_iff]
    exact ⟨G, hC, (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mpr ⟨S, hS, halign⟩⟩

/-- Existential forest realizability bridge between `(D, F)` and aligned ensembles. -/
theorem isForestDFRealizable_iff_exists_aligned_ensemble {V : Type*} [Fintype V]
    (D F : V → ℕ) :
    IsForestDFRealizable D F ↔
      ∃ S : V → StubStar, (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
        IsForestEnsembleRealizable S := by
  constructor
  · intro h; rw [isForestDFRealizable_iff] at h; rcases h with ⟨G, hA, hG⟩
    obtain ⟨S, hS, halign⟩ := (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mp hG
    refine ⟨S, halign, ?_⟩
    rw [isForestEnsembleRealizable_iff]
    exact ⟨G, hA, hS⟩
  · rintro ⟨S, halign, hS⟩; rw [isForestEnsembleRealizable_iff] at hS
    rcases hS with ⟨G, hA, hS⟩
    rw [isForestDFRealizable_iff]
    exact ⟨G, hA, (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mpr ⟨S, hS, halign⟩⟩

/-- Existential tree realizability bridge between `(D, F)` and aligned ensembles. -/
theorem isTreeDFRealizable_iff_exists_aligned_ensemble {V : Type*} [Fintype V]
    (D F : V → ℕ) :
    IsTreeDFRealizable D F ↔
      ∃ S : V → StubStar, (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
        IsTreeEnsembleRealizable S := by
  constructor
  · intro h; rw [isTreeDFRealizable_iff] at h; rcases h with ⟨G, hT, hG⟩
    obtain ⟨S, hS, halign⟩ := (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mp hG
    refine ⟨S, halign, ?_⟩
    rw [isTreeEnsembleRealizable_iff]
    exact ⟨G, hT, hS⟩
  · rintro ⟨S, halign, hS⟩; rw [isTreeEnsembleRealizable_iff] at hS
    rcases hS with ⟨G, hT, hS⟩
    rw [isTreeDFRealizable_iff]
    exact ⟨G, hT, (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mpr ⟨S, hS, halign⟩⟩

/-- Existential caterpillar realizability bridge between `(D, F)` and aligned ensembles. -/
theorem isCaterpillarDFRealizable_iff_exists_aligned_ensemble {V : Type*} [Fintype V]
    (D F : V → ℕ) :
    IsCaterpillarDFRealizable D F ↔
      ∃ S : V → StubStar, (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
        IsCaterpillarEnsembleRealizable S := by
  constructor
  · intro h; rw [isCaterpillarDFRealizable_iff] at h; rcases h with ⟨G, hC, hG⟩
    obtain ⟨S, hS, halign⟩ := (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mp hG
    refine ⟨S, halign, ?_⟩
    rw [isCaterpillarEnsembleRealizable_iff]
    exact ⟨G, hC, hS⟩
  · rintro ⟨S, halign, hS⟩; rw [isCaterpillarEnsembleRealizable_iff] at hS
    rcases hS with ⟨G, hC, hS⟩
    rw [isCaterpillarDFRealizable_iff]
    exact ⟨G, hC, (isSimpleDFRealization_iff_exists_aligned_ensemble G D F).mpr ⟨S, hS, halign⟩⟩

private lemma boundedPartition_degree_bounds {Δ : ℕ} (p : BoundedPartition Δ) :
    1 ≤ p.1.degree ∧ p.1.degree ≤ Δ ∧ 1 ≤ p.1.labelSum ∧ p.1.labelSum ≤ Δ * Δ := by
  have hp := p.2
  have hsum : p.1.labelSum ≤ p.1.degree * Δ := by
    simpa [StubStar.labelSum_def, StubStar.degree_def] using
      Multiset.sum_le_card_nsmul p.1.labels Δ hp.2.2
  refine ⟨hp.1, hp.2.1, hp.1.trans p.1.degree_le_labelSum, ?_⟩
  exact hsum.trans (Nat.mul_le_mul_right Δ hp.2.1)

private lemma sum_dfPairCount_Icc {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ) :
    (∑ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ), (dfPairCount D F df.1 df.2 : ℤ)) =
      (Finset.univ.filter fun v : V ↦
        1 ≤ D v ∧ D v ≤ Δ ∧ 1 ≤ F v ∧ F v ≤ Δ * Δ).card := by
  classical
  have hcast : (∑ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ), (dfPairCount D F df.1 df.2 : ℤ)) =
      ((∑ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ), dfPairCount D F df.1 df.2 : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast, Nat.cast_inj]
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : V ↦
        1 ≤ D v ∧ D v ≤ Δ ∧ 1 ≤ F v ∧ F v ≤ Δ * Δ),
      (D v, F v) ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ) := fun v hv ↦ by
    rw [Finset.mem_filter] at hv
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hv.2.1, hv.2.2.1⟩, ⟨hv.2.2.2.1, hv.2.2.2.2⟩⟩
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun df hdf ↦ ?_
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hdf
  rw [Finset.sum_const, smul_eq_mul, mul_one, dfPairCount_def]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hd, hf⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Prod.ext hd hf⟩
    · rw [hd]; exact hdf.1.1
    · rw [hd]; exact hdf.1.2
    · rw [hf]; exact hdf.2.1
    · rw [hf]; exact hdf.2.2
  · rintro ⟨_, h⟩
    exact Prod.ext_iff.mp h

/-- Bounded `(D, F)` equations (with `Δ³ + 1` equations, independent of `n` and `F`) are
equivalent to the unbounded equation system over all `(d, f) : ℕ × ℕ`. -/
theorem dfBoundedEquations_iff_forall {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ)
    (x : BoundedPartition Δ → ℤ) :
    ((∑ p : BoundedPartition Δ, x p) = Fintype.card V ∧
      ∀ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ),
        (∑ p : BoundedPartition Δ with p.1.degree = df.1 ∧ p.1.labelSum = df.2, x p) =
          dfPairCount D F df.1 df.2) ↔
      ∀ d f : ℕ,
        (∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, x p) =
          dfPairCount D F d f := by
  classical
  constructor
  · rintro ⟨htot, hbox⟩
    have hsum_box :
        (∑ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ),
          ∑ p : BoundedPartition Δ with p.1.degree = df.1 ∧ p.1.labelSum = df.2, x p) =
        ∑ p : BoundedPartition Δ, x p := by
      have hmaps : ∀ p ∈ (Finset.univ : Finset (BoundedPartition Δ)),
          (p.1.degree, p.1.labelSum) ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ) := fun p _ ↦ by
        have hb := boundedPartition_degree_bounds p
        simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := x)]
      refine Finset.sum_congr rfl fun df _ ↦ ?_
      congr 1
    have hsum_df :
        (∑ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ), (dfPairCount D F df.1 df.2 : ℤ)) =
          Fintype.card V := by
      calc (∑ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ), (dfPairCount D F df.1 df.2 : ℤ))
          = ∑ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ),
              ∑ p : BoundedPartition Δ with p.1.degree = df.1 ∧ p.1.labelSum = df.2, x p :=
            Finset.sum_congr rfl fun df hdf ↦ (hbox df hdf).symm
        _ = ∑ p : BoundedPartition Δ, x p := hsum_box
        _ = Fintype.card V := htot
    rw [sum_dfPairCount_Icc, Nat.cast_inj] at hsum_df
    have hall_in : ∀ v : V, 1 ≤ D v ∧ D v ≤ Δ ∧ 1 ≤ F v ∧ F v ≤ Δ * Δ := fun v ↦ by
      have heq : Finset.univ.filter (fun v : V ↦
          1 ≤ D v ∧ D v ≤ Δ ∧ 1 ≤ F v ∧ F v ≤ Δ * Δ) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [hsum_df, Finset.card_univ])
      have hv : v ∈ Finset.univ.filter (fun v : V ↦
          1 ≤ D v ∧ D v ≤ Δ ∧ 1 ≤ F v ∧ F v ≤ Δ * Δ) := by
        rw [heq]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    intro d f
    by_cases hdf : (d, f) ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ)
    · exact hbox (d, f) hdf
    · have hlhs : (Finset.univ.filter fun p : BoundedPartition Δ ↦
          p.1.degree = d ∧ p.1.labelSum = f) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨rfl, rfl⟩
        have hb := boundedPartition_degree_bounds p
        exact hdf (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩,
          Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩)
      have hrhs : dfPairCount D F d f = 0 := by
        rw [dfPairCount_def, Finset.card_eq_zero]
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨rfl, rfl⟩
        have hb := hall_in v
        exact hdf (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩,
          Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩)
      rw [hlhs, hrhs, Finset.sum_empty, Nat.cast_zero]
  · intro hall
    refine ⟨?_, fun df _ ↦ hall df.1 df.2⟩
    have hmaps1 : ∀ p ∈ (Finset.univ : Finset (BoundedPartition Δ)),
        (p.1.degree, p.1.labelSum) ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ) := fun p _ ↦ by
      have hb := boundedPartition_degree_bounds p
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩
    have hsum1 : ∑ p : BoundedPartition Δ, x p =
        ∑ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ), (dfPairCount D F df.1 df.2 : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps1 (f := x)]
      refine Finset.sum_congr rfl fun df _ ↦ ?_
      rw [← hall df.1 df.2]
      congr 1
    have hbox_all : ∀ v : V, 1 ≤ D v ∧ D v ≤ Δ ∧ 1 ≤ F v ∧ F v ≤ Δ * Δ := fun v ↦ by
      have hpos : 0 < dfPairCount D F (D v) (F v) := by
        rw [dfPairCount_def, Finset.card_pos]
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl, rfl⟩⟩
      by_contra hnot
      have hempty : (Finset.univ.filter fun p : BoundedPartition Δ ↦
          p.1.degree = D v ∧ p.1.labelSum = F v) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨hd, hf⟩
        have hb := boundedPartition_degree_bounds p
        exact hnot ⟨hd ▸ hb.1, hd ▸ hb.2.1, hf ▸ hb.2.2.1, hf ▸ hb.2.2.2⟩
      have h0 := hall (D v) (F v)
      rw [hempty, Finset.sum_empty] at h0
      omega
    rw [hsum1, sum_dfPairCount_Icc, Nat.cast_inj]
    have hfilter : (Finset.univ.filter fun v : V ↦
        1 ≤ D v ∧ D v ≤ Δ ∧ 1 ≤ F v ∧ F v ≤ Δ * Δ) = Finset.univ := by
      ext v; simp [hbox_all v]
    rw [hfilter, Finset.card_univ]

private lemma sum_ensembleCount_subtype_eq {V : Type*} [Fintype V] {Δ : ℕ} (S : V → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (d f : ℕ) :
    (∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f,
        (ensembleCount S p.1 : ℤ)) = dfPairCount (fun v ↦ (S v).degree)
          (fun v ↦ (S v).labelSum) d f := by
  classical
  have hcast : (∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f,
        (ensembleCount S p.1 : ℤ)) =
      ((∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f,
        ensembleCount S p.1 : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast, Nat.cast_inj]
  have hsub : (∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f,
        ensembleCount S p.1) =
      ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = d ∧ p.labelSum = f),
        ensembleCount S p := by
    rw [Finset.sum_filter, Finset.sum_filter]
    symm
    refine Finset.sum_subtype (boundedPartitionFinset Δ) (fun _ ↦ mem_boundedPartitionFinset_iff)
      (fun p ↦ if p.degree = d ∧ p.labelSum = f then ensembleCount S p else 0)
  rw [hsub, sum_filter_ensembleCount_eq S hS d f, dfPairCount_def]

/-- Exact equivalence between integer solutions `x : BoundedPartition Δ → ℤ` of the `(D, F)`
equation system and pointwise-aligned stub-star ensembles `S : V → StubStar`. -/
theorem exists_aligned_ensemble_iff_dfEquations {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ)
    (x : BoundedPartition Δ → ℤ) :
    ((∀ p : BoundedPartition Δ, 0 ≤ x p) ∧
      ∀ d f : ℕ,
        (∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, x p) =
          dfPairCount D F d f) ↔
      ∃ S : V → StubStar, (∀ v, S v ∈ boundedPartitionFinset Δ) ∧
        (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
        ∀ p : BoundedPartition Δ, x p = ensembleCount S p.1 := by
  classical
  constructor
  · rintro ⟨hx_nonneg, heq⟩
    let c : BoundedPartition Δ → ℕ := fun p ↦ (x p).toNat
    have hcx : ∀ p, (c p : ℤ) = x p := fun p ↦ Int.toNat_of_nonneg (hx_nonneg p)
    have hcard_df : ∀ df : ℕ × ℕ,
        (Finset.univ.filter fun v : V ↦ (D v, F v) = df).card =
          Fintype.card (Σ p : {p : BoundedPartition Δ //
            (p.1.degree, p.1.labelSum) = df}, Fin (c p.1)) := by
      rintro ⟨d, f⟩
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      have h1 : (∑ p : {p : BoundedPartition Δ // (p.1.degree, p.1.labelSum) = (d, f)},
          c p.1) =
          ∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, c p := by
        rw [← Finset.sum_coe_sort
          (Finset.univ.filter fun p : BoundedPartition Δ ↦ p.1.degree = d ∧ p.1.labelSum = f) c]
        refine Finset.sum_equiv (Equiv.subtypeEquivRight fun p ↦ ?_) (fun _ ↦ by simp)
          (fun _ _ ↦ rfl)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      rw [h1]
      have h2 := heq d f
      rw [dfPairCount_def] at h2
      have h2' : ((∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, c p : ℕ) : ℤ) =
          ((Finset.univ.filter fun v : V ↦ (D v, F v) = (d, f)).card : ℤ) := by
        push_cast
        rw [Finset.sum_congr rfl fun p _ ↦ hcx p, h2]
        congr 2
      exact (Nat.cast_inj.mp h2').symm
    let φ : ∀ df : ℕ × ℕ,
        {v : V // (D v, F v) = df} ≃
          (Σ p : {p : BoundedPartition Δ // (p.1.degree, p.1.labelSum) = df}, Fin (c p.1)) :=
      fun df ↦ Classical.choice ⟨Fintype.equivOfCardEq (by
        simp only [Fintype.card_subtype]
        exact hcard_df df)⟩
    let ψ₁ : V ≃ Σ df : ℕ × ℕ, {v : V // (D v, F v) = df} :=
      (Equiv.sigmaFiberEquiv (fun v : V ↦ (D v, F v))).symm
    let ψ₂ : (Σ df : ℕ × ℕ,
        (Σ p : {p : BoundedPartition Δ // (p.1.degree, p.1.labelSum) = df}, Fin (c p.1))) ≃
        Σ p : BoundedPartition Δ, Fin (c p) :=
      { toFun := fun ⟨df, p, k⟩ ↦ ⟨p.1, k⟩
        invFun := fun ⟨p, k⟩ ↦ ⟨(p.1.degree, p.1.labelSum), ⟨p, rfl⟩, k⟩
        left_inv := fun ⟨df, ⟨p, hp⟩, k⟩ ↦ by subst hp; rfl
        right_inv := fun ⟨p, k⟩ ↦ rfl }
    let ψ : V ≃ Σ p : BoundedPartition Δ, Fin (c p) :=
      (ψ₁.trans (Equiv.sigmaCongrRight φ)).trans ψ₂
    let S : V → StubStar := fun v ↦ (ψ v).1.1
    refine ⟨S, fun v ↦ mem_boundedPartitionFinset_iff.mpr (ψ v).1.2, fun v ↦ ?_, fun p ↦ ?_⟩
    · have hp_eq : ((ψ v).1.1.degree, (ψ v).1.1.labelSum) = (D v, F v) := by
        dsimp only [ψ, ψ₁, ψ₂, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.coe_fn_mk]
        exact (φ (D v, F v) ⟨v, rfl⟩).1.2
      exact Prod.mk.inj hp_eq
    · rw [← hcx p, Nat.cast_inj, ensembleCount_def]
      have hbij : (Finset.univ.filter fun v : V ↦ S v = p.1).card =
          (Finset.univ.filter fun q : Σ q : BoundedPartition Δ, Fin (c q) ↦ q.1 = p).card := by
        refine Finset.card_equiv ψ fun v ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Subtype.ext_iff]
      rw [hbij]
      have hfib : (Finset.univ.filter fun q : Σ q : BoundedPartition Δ, Fin (c q) ↦ q.1 = p).card =
          Fintype.card (Fin (c p)) := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun ⟨⟨_, k⟩, h⟩ ↦ Fin.cast (congrArg c h) k
            invFun := fun k ↦ ⟨⟨p, k⟩, rfl⟩
            left_inv := fun ⟨⟨q, k⟩, (h : q = p)⟩ ↦ by subst h; rfl
            right_inv := fun k ↦ by rfl }
      rw [hfib, Fintype.card_fin]
  · rintro ⟨S, hS, halign, hx⟩
    refine ⟨fun p ↦ by rw [hx p]; exact Int.natCast_nonneg _, fun d f ↦ ?_⟩
    have hsum := sum_ensembleCount_subtype_eq S hS d f
    have hcongr : (∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, x p) =
        ∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f,
          (ensembleCount S p.1 : ℤ) :=
      Finset.sum_congr rfl fun p _ ↦ hx p
    rw [hcongr, hsum, dfPairCount_def, dfPairCount_def]
    congr 2; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (halign v).1, (halign v).2]

end DFEnsembleEquivalence

/-! ### 2. Loopless Max-Degree Formula and Linear Max-Gate Chains -/

section LooplessMaxGate

/-- Supremum of `monoDegSeq i S v` over `v : V` equals the partition-wise supremum over
`boundedPartitionFinset Δ`. -/
theorem sup_monoDegSeq_eq_sup_partition {V : Type*} [Fintype V] {Δ : ℕ} (S : V → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (i : ℕ) :
    (Finset.univ.sup fun v ↦ monoDegSeq i S v) =
      ((boundedPartitionFinset Δ).filter fun p ↦ p.degree = i).sup
        fun p ↦ min 1 (ensembleCount S p) * p.count i := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun v _ ↦ ?_
    rw [monoDegSeq_apply, chromaticDeg_self]
    split_ifs with hdeg
    · have hmem : S v ∈ (boundedPartitionFinset Δ).filter fun p ↦ p.degree = i :=
        Finset.mem_filter.mpr ⟨hS v, hdeg⟩
      have hcnt : 1 ≤ ensembleCount S (S v) := by
        rw [ensembleCount_def]
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
      have hmin : min 1 (ensembleCount S (S v)) = 1 := min_eq_left hcnt
      calc (S v).count i = min 1 (ensembleCount S (S v)) * (S v).count i := by rw [hmin, one_mul]
        _ ≤ _ := Finset.le_sup (f := fun p ↦ min 1 (ensembleCount S p) * p.count i) hmem
    · exact Nat.zero_le _
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    rcases Nat.eq_zero_or_pos (ensembleCount S p) with hc0 | hcpos
    · simp [hc0]
    · rw [ensembleCount_def] at hcpos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hcpos
      rw [Finset.mem_filter] at hv
      have hle1 : min 1 (ensembleCount S p) * p.count i ≤ p.count i := by
        calc min 1 (ensembleCount S p) * p.count i ≤ 1 * p.count i :=
              Nat.mul_le_mul_right _ (min_le_left _ _)
          _ = p.count i := one_mul _
      refine hle1.trans ?_
      have hmono : monoDegSeq i S v = p.count i := by
        rw [monoDegSeq_apply, chromaticDeg_self, hv.2, ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h)]
      rw [← hmono]
      exact Finset.le_sup (f := fun v ↦ monoDegSeq i S v) (Finset.mem_univ v)

/-- Degree-`i` monochromatic maximum degree expressed as a supremum over `k ∈ Finset.Icc 1 i`. -/
theorem sup_monoDegSeq_eq_sup_Icc {V : Type*} [Fintype V] {Δ : ℕ} (S : V → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (i : ℕ) :
    (Finset.univ.sup fun v ↦ monoDegSeq i S v) =
      (Finset.Icc 1 i).sup fun k ↦
        min 1 (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i ∧ p.count i = k),
          ensembleCount S p) * k := by
  classical
  rw [sup_monoDegSeq_eq_sup_partition S hS i]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    rcases Nat.eq_zero_or_pos (p.count i) with hc0 | hcpos
    · simp [hc0]
    · have hki : p.count i ≤ i := by
        have hle := Multiset.count_le_card i p.labels
        rw [← StubStar.count_def, ← StubStar.degree_def, hp.2] at hle
        exact hle
      have hk_mem : p.count i ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨hcpos, hki⟩
      have hp_sub : p ∈ (boundedPartitionFinset Δ).filter
          (fun q ↦ q.degree = i ∧ q.count i = p.count i) :=
        Finset.mem_filter.mpr ⟨hp.1, hp.2, rfl⟩
      have hsum_ge : ensembleCount S p ≤
          ∑ q ∈ (boundedPartitionFinset Δ).filter (fun q ↦ q.degree = i ∧ q.count i = p.count i),
            ensembleCount S q :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp_sub
      have hmul : min 1 (ensembleCount S p) * p.count i ≤
          min 1 (∑ q ∈ (boundedPartitionFinset Δ).filter
            (fun q ↦ q.degree = i ∧ q.count i = p.count i), ensembleCount S q) * p.count i :=
        Nat.mul_le_mul_right _ (min_le_min_left 1 hsum_ge)
      exact hmul.trans (Finset.le_sup (f := fun k ↦ min 1 (∑ q ∈ (boundedPartitionFinset Δ).filter
        (fun q ↦ q.degree = i ∧ q.count i = k), ensembleCount S q) * k) hk_mem)
  · refine Finset.sup_le fun k hk ↦ ?_
    set F := (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i ∧ p.count i = k)
    rcases Nat.eq_zero_or_pos (∑ p ∈ F, ensembleCount S p) with hsum0 | hsum_pos
    · simp [hsum0]
    · have hnot : ∃ p ∈ F, ensembleCount S p ≠ 0 := by
        by_contra hnone; push Not at hnone
        have := Finset.sum_eq_zero hnone; omega
      obtain ⟨p, hpF, hpne⟩ := hnot
      rw [Finset.mem_filter] at hpF
      have hp_mem : p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i) :=
        Finset.mem_filter.mpr ⟨hpF.1, hpF.2.1⟩
      have hmin1 : min 1 (∑ p ∈ F, ensembleCount S p) * k ≤ 1 * k :=
        Nat.mul_le_mul_right _ (min_le_left _ _)
      have hmin2 : min 1 (ensembleCount S p) * p.count i = 1 * k := by
        rw [hpF.2.2, min_eq_left (Nat.pos_of_ne_zero hpne)]
      exact (hmin1.trans_eq hmin2.symm).trans
        (Finset.le_sup (f := fun p ↦ min 1 (ensembleCount S p) * p.count i) hp_mem)

/-- Inductive chain of `m` `IsMaxGateSolution` gates computing the running maximum over
`v : Fin (m + 1) → ℤ`, with `z 0 = v 0` and each step `z (j + 1) = max (z j) (v (j + 1))`. -/
def IsMaxGateChain {m : ℕ} (M : ℤ) (v : Fin (m + 1) → ℤ) (z : Fin (m + 1) → ℤ)
    (b : Fin m → ℤ) : Prop :=
  z 0 = v 0 ∧ ∀ j : Fin m, IsMaxGateSolution (z j.castSucc) (v j.succ) M (z j.succ) (b j)

theorem isMaxGateChain_def {m : ℕ} (M : ℤ) (v z : Fin (m + 1) → ℤ) (b : Fin m → ℤ) :
    IsMaxGateChain M v z b =
      (z 0 = v 0 ∧ ∀ j : Fin m, IsMaxGateSolution (z j.castSucc) (v j.succ) M (z j.succ) (b j)) :=
  (rfl)

@[simp, grind =] theorem isMaxGateChain_iff {m : ℕ} {M : ℤ} {v z : Fin (m + 1) → ℤ}
    {b : Fin m → ℤ} :
    IsMaxGateChain M v z b ↔
      z 0 = v 0 ∧ ∀ j : Fin m, IsMaxGateSolution (z j.castSucc) (v j.succ) M (z j.succ) (b j) :=
  Iff.rfl

private lemma max_prefix_succ {m : ℕ} (v : Fin (m + 1) → ℤ) (j : Fin m) :
    ((Finset.univ.filter fun t : Fin (m + 1) ↦ t.1 ≤ j.1 + 1).sup'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le _⟩⟩ v) =
    max ((Finset.univ.filter fun t : Fin (m + 1) ↦ t.1 ≤ j.1).sup'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le _⟩⟩ v) (v j.succ) := by
  have hset : (Finset.univ.filter fun t : Fin (m + 1) ↦ t.1 ≤ j.1 + 1) =
      insert j.succ (Finset.univ.filter fun t : Fin (m + 1) ↦ t.1 ≤ j.1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.val_succ]
    omega
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun t ht ↦ ?_
    rw [hset, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact le_max_right _ _
    · exact le_trans (Finset.le_sup' v ht') (le_max_left _ _)
  · refine max_le (Finset.sup'_le _ _ fun t ht ↦ ?_) ?_
    · rw [Finset.mem_filter] at ht
      exact Finset.le_sup' v (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Nat.le_succ_of_le ht.2⟩)
    · exact Finset.le_sup' v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)

/-- A chain of `m` `IsMaxGateSolution` gates with big-`M` bound `∀ t, 0 ≤ v t ∧ v t ≤ M` admits
a solution `(z, b)` with output `zLast` iff `zLast` equals `Finset.univ.sup' univ_nonempty v`. -/
theorem exists_isMaxGateChain_eq_iff {m : ℕ} (M : ℤ) (v : Fin (m + 1) → ℤ)
    (hv : ∀ t, 0 ≤ v t ∧ v t ≤ M) (zLast : ℤ) :
    (∃ (z : Fin (m + 1) → ℤ) (b : Fin m → ℤ),
      IsMaxGateChain M v z b ∧ z (Fin.last m) = zLast) ↔
      zLast = Finset.univ.sup' Finset.univ_nonempty v := by
  let pref : Fin (m + 1) → ℤ := fun s ↦
    (Finset.univ.filter fun t : Fin (m + 1) ↦ t.1 ≤ s.1).sup'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le _⟩⟩ v
  have hpref0 : pref 0 = v 0 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun t ht ↦ ?_
      rw [Finset.mem_filter] at ht
      have ht0 : t = 0 := Fin.ext (Nat.le_zero.mp ht.2)
      rw [ht0]
    · dsimp only [pref]
      exact Finset.le_sup' v (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le _⟩)
  have hpref_last : pref (Fin.last m) = Finset.univ.sup' Finset.univ_nonempty v := by
    have hfull : (Finset.univ.filter fun t : Fin (m + 1) ↦ t.1 ≤ (Fin.last m).1) = Finset.univ := by
      ext t
      exact ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, Nat.le_of_lt_succ t.isLt⟩⟩
    simp only [pref, hfull]
  have hpref_bounds : ∀ s : Fin (m + 1), 0 ≤ pref s ∧ pref s ≤ M := fun s ↦ by
    refine ⟨?_, ?_⟩
    · have h0mem : (0 : Fin (m + 1)) ∈
          Finset.univ.filter fun t : Fin (m + 1) ↦ t.1 ≤ s.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le _⟩
      exact (hv 0).1.trans (Finset.le_sup' v h0mem)
    · exact Finset.sup'_le _ _ fun t _ ↦ (hv t).2
  constructor
  · rintro ⟨z, b, hchain, hlast⟩
    have hz_eq : ∀ s : Fin (m + 1), z s = pref s := fun s ↦ by
      rcases s with ⟨k, hk⟩
      induction k with
      | zero => exact hchain.1.trans hpref0.symm
      | succ k ih =>
        have hk' : k < m := Nat.lt_of_succ_lt_succ hk
        have hgate := (hchain.2 ⟨k, hk'⟩).eq_max
        have ih' := ih (Nat.lt_succ_of_lt hk')
        rw [Fin.castSucc_mk] at hgate
        rw [Fin.succ_mk] at hgate
        rw [hgate, ih']
        exact (max_prefix_succ v ⟨k, hk'⟩).symm
    rw [← hlast, hz_eq (Fin.last m), hpref_last]
  · rintro rfl
    have hex_b : ∀ j : Fin m, ∃ bj : ℤ,
        IsMaxGateSolution (pref j.castSucc) (v j.succ) M (pref j.succ) bj := fun j ↦ by
      have hb1 := hpref_bounds j.castSucc
      have hb2 := hv j.succ
      have hM : |pref j.castSucc - v j.succ| ≤ M := by
        rw [abs_le]; constructor <;> omega
      obtain ⟨bj, hbj⟩ := exists_isMaxGateSolution hM
      have hrec : max (pref j.castSucc) (v j.succ) = pref j.succ :=
        (max_prefix_succ v j).symm
      rw [hrec] at hbj
      exact ⟨bj, hbj⟩
    exact ⟨pref, fun j ↦ Classical.choose (hex_b j),
      ⟨hpref0, fun j ↦ Classical.choose_spec (hex_b j)⟩, hpref_last⟩

/-- Combined `min`/`max`-gate circuit for the loopless degree-`i` maximum-degree condition
(`1 ≤ i`): existence of selector/gate variables `(u, bMin, z, bMax)` computing the max degree in
`D_{i, i}` via `i` `min`-gates and `i - 1` `max`-gates is equivalent to `2 * sup ≤ sum`. -/
theorem looplessMaxGateCircuit_iff {V : Type*} [Fintype V] {Δ i : ℕ} (hi : 1 ≤ i)
    (S : V → StubStar) (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) :
    (∃ (u bMin : Fin i → ℤ) (z : Fin ((i - 1) + 1) → ℤ) (bMax : Fin (i - 1) → ℤ),
      (∀ k : Fin i,
        IsMinGateSolution 1
          (∑ p ∈ (boundedPartitionFinset Δ).filter
            (fun p ↦ p.degree = i ∧ p.count i = k.1 + 1), (ensembleCount S p : ℤ))
          (max 1 (Fintype.card V)) (u k) (bMin k)) ∧
      IsMaxGateChain (i : ℤ)
        (fun k : Fin ((i - 1) + 1) ↦
          u (Fin.cast (by omega : (i - 1) + 1 = i) k) * (k.1 + 1 : ℤ))
        z bMax ∧
      2 * z (Fin.last (i - 1)) ≤
        ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          (ensembleCount S p : ℤ) * (p.count i : ℤ)) ↔
      2 * (Finset.univ.sup fun v ↦ monoDegSeq i S v) ≤
        ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i := by
  classical
  let hcast : (i - 1) + 1 = i := Nat.sub_add_cancel hi
  let cnt : Fin i → ℕ := fun k ↦
    ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i ∧ p.count i = k.1 + 1),
      ensembleCount S p
  have hcnt_cast : ∀ k : Fin i, (cnt k : ℤ) =
      ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i ∧ p.count i = k.1 + 1),
        (ensembleCount S p : ℤ) := fun k ↦ by
    simp [cnt]
  let M : ℤ := max 1 (Fintype.card V)
  have hcnt_le : ∀ k : Fin i, (cnt k : ℤ) ≤ M := fun k ↦ by
    have hsum_le_card : cnt k ≤ Fintype.card V := by
      have hle : cnt k ≤ ∑ p ∈ boundedPartitionFinset Δ, ensembleCount S p :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have htot : ∑ p ∈ boundedPartitionFinset Δ, ensembleCount S p = Fintype.card V := by
        simpa [one_mul] using
          (sum_comp_ensemble_eq_sum_ensembleCount S hS (fun _ ↦ 1)).symm
      omega
    exact le_trans (Int.ofNat_le.mpr hsum_le_card) (le_max_right _ _)
  have hmin_sol : ∀ k : Fin i, ∃ b : ℤ,
      IsMinGateSolution 1 (cnt k : ℤ) M (min 1 (cnt k : ℤ)) b := fun k ↦ by
    apply exists_isMinGateSolution
    have hk0 : (0 : ℤ) ≤ cnt k := Int.natCast_nonneg _
    have hkM := hcnt_le k
    have h1M : (1 : ℤ) ≤ M := le_max_left _ _
    rw [abs_le]; constructor <;> omega
  let w : Fin ((i - 1) + 1) → ℤ := fun k ↦
    min 1 (cnt (Fin.cast hcast k) : ℤ) * (k.1 + 1 : ℤ)
  have hw_bounds : ∀ k : Fin ((i - 1) + 1), 0 ≤ w k ∧ w k ≤ i := fun k ↦ by
    have hmin_b : 0 ≤ min 1 (cnt (Fin.cast hcast k) : ℤ) ∧
        min 1 (cnt (Fin.cast hcast k) : ℤ) ≤ 1 :=
      ⟨le_min (by norm_num) (Int.natCast_nonneg _), min_le_left _ _⟩
    have hk_b : (1 : ℤ) ≤ k.1 + 1 ∧ (k.1 + 1 : ℤ) ≤ i := by
      have hlt := k.2
      omega
    have hk_nonneg : (0 : ℤ) ≤ (k.1 + 1 : ℤ) := by omega
    have hle_mul : min 1 (cnt (Fin.cast hcast k) : ℤ) * (k.1 + 1 : ℤ) ≤ 1 * (i : ℤ) :=
      mul_le_mul hmin_b.2 hk_b.2 hk_nonneg (by norm_num)
    exact ⟨mul_nonneg hmin_b.1 hk_nonneg, by simpa using hle_mul⟩
  have hsup_eq : ((Finset.univ.sup fun v ↦ monoDegSeq i S v : ℕ) : ℤ) =
      Finset.univ.sup' Finset.univ_nonempty w := by
    rw [sup_monoDegSeq_eq_sup_Icc S hS i]
    have hIcc : Finset.Icc 1 i = (Finset.univ : Finset (Fin ((i - 1) + 1))).image
        fun k ↦ k.1 + 1 := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hr1, hri⟩ ↦ ⟨⟨r - 1, by omega⟩, by simp; omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
    have hnat_sup : ((Finset.Icc 1 i).sup fun k ↦ min 1 (∑ p ∈ (boundedPartitionFinset Δ).filter
          (fun p ↦ p.degree = i ∧ p.count i = k), ensembleCount S p) * k : ℕ) =
        (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin ((i - 1) + 1) ↦
          min 1 (cnt (Fin.cast hcast k)) * (k.1 + 1))) := by
      rw [hIcc, Finset.sup_image, Finset.sup'_eq_sup]
      rfl
    have hcast_sup : ((Finset.univ.sup' Finset.univ_nonempty (fun k : Fin ((i - 1) + 1) ↦
          min 1 (cnt (Fin.cast hcast k)) * (k.1 + 1)) : ℕ) : ℤ) =
        Finset.univ.sup' Finset.univ_nonempty w := by
      refine le_antisymm ?_ ?_
      · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k : Fin ((i - 1) + 1) ↦ min 1 (cnt (Fin.cast hcast k)) * (k.1 + 1))
        rw [hk₀]
        refine le_trans ?_ (Finset.le_sup' w (Finset.mem_univ k₀))
        simp [w]
      · refine Finset.sup'_le _ _ fun k hk ↦ ?_
        have hle := Finset.le_sup' (fun k : Fin ((i - 1) + 1) ↦
          min 1 (cnt (Fin.cast hcast k)) * (k.1 + 1)) hk
        have hle' := Int.ofNat_le.mpr hle
        simpa [w] using hle'
    rw [← hcast_sup, ← hnat_sup]
  constructor
  · rintro ⟨u, bMin, z, bMax, hmin, hchain, hineq⟩
    have hu : ∀ k : Fin i, u k = min 1 (cnt k : ℤ) := fun k ↦ by
      have h := (hmin k).eq_min
      rwa [← hcnt_cast k] at h
    have hw_eq : (fun k : Fin ((i - 1) + 1) ↦
        u (Fin.cast (by omega : (i - 1) + 1 = i) k) * (k.1 + 1 : ℤ)) = w := by
      ext k
      simp only [w, hu]
    rw [hw_eq] at hchain
    have hzlast : z (Fin.last (i - 1)) = Finset.univ.sup' Finset.univ_nonempty w :=
      (exists_isMaxGateChain_eq_iff (i : ℤ) w hw_bounds (z (Fin.last (i - 1)))).mp
        ⟨z, bMax, hchain, rfl⟩
    have hineq' : ((2 * (Finset.univ.sup fun v ↦ monoDegSeq i S v) : ℕ) : ℤ) ≤
        ((∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i : ℕ) : ℤ) := by
      push_cast
      rw [hsup_eq, ← hzlast]
      exact hineq
    exact Int.ofNat_le.mp hineq'
  · intro hineq
    obtain ⟨z', bMax', hchain', hzlast'⟩ :=
      (exists_isMaxGateChain_eq_iff (i : ℤ) w hw_bounds
        (Finset.univ.sup' Finset.univ_nonempty w)).mpr rfl
    refine ⟨fun k ↦ min 1 (cnt k : ℤ), fun k ↦ Classical.choose (hmin_sol k),
      z', bMax', fun k ↦ ?_, hchain', ?_⟩
    · rw [← hcnt_cast k]
      exact Classical.choose_spec (hmin_sol k)
    · rw [hzlast', ← hsup_eq]
      have hineq' := Int.ofNat_le.mpr hineq
      simpa using hineq'

end LooplessMaxGate

/-! ### 3. Max-Sum Dynamic Programming (Lemma 19, `lem:dp-for-maxsum`) and Truncated Recurrence -/

section MaxSumDP

private def maxWeightedAtMostSum {n : ℕ} (u : Fin n → ℕ) (g : ℕ → ℕ) (l k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ A.card ≤ k ∧ ∀ v ∈ A, u v ≤ l).sup
    fun A ↦ ∑ v ∈ A, g (u v)

private lemma mem_maxWeightedFilter_empty {n : ℕ} (u : Fin n → ℕ) (l k : ℕ) :
    (∅ : Finset (Fin n)) ∈
      (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ A.card ≤ k ∧ ∀ v ∈ A, u v ≤ l := by
  simp

private lemma maxWeightedAtMostSum_zero_left {n : ℕ} (u : Fin n → ℕ) {g : ℕ → ℕ}
    (hg0 : g 0 = 0) (k : ℕ) : maxWeightedAtMostSum u g 0 k = 0 := by
  rw [maxWeightedAtMostSum]
  refine le_antisymm (Finset.sup_le fun A hA ↦ ?_) (Nat.zero_le _)
  rw [Finset.mem_filter] at hA
  have hzero : ∀ v ∈ A, g (u v) = 0 := fun v hv ↦ by
    have huv : u v = 0 := Nat.le_zero.mp (hA.2.2 v hv)
    rw [huv, hg0]
  rw [Finset.sum_eq_zero hzero]

private lemma maxWeightedAtMostSum_zero_right {n : ℕ} (u : Fin n → ℕ) (g : ℕ → ℕ) (l : ℕ) :
    maxWeightedAtMostSum u g l 0 = 0 := by
  rw [maxWeightedAtMostSum]
  refine le_antisymm (Finset.sup_le fun A hA ↦ ?_) (Nat.zero_le _)
  rw [Finset.mem_filter, Nat.le_zero, Finset.card_eq_zero] at hA
  rw [hA.2.1, Finset.sum_empty]

private lemma maxWeightedAtMostSum_rec {n : ℕ} (u : Fin n → ℕ) (g : ℕ → ℕ)
    {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    maxWeightedAtMostSum u g l k =
      (Finset.range (k + 1)).sup fun k' ↦
        maxWeightedAtMostSum u g (l - 1) (k - k') +
          g l * min k' (Finset.univ.filter fun v ↦ u v = l).card := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun v ↦ u v = l
  set F : ℕ → ℕ → Finset (Finset (Fin n)) := fun r m ↦
    (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ A.card ≤ m ∧ ∀ v ∈ A, u v ≤ r
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun A hA ↦ ?_
    rw [Finset.mem_filter] at hA
    set A_lt := A.filter fun v ↦ u v ≤ l - 1
    set A_eq := A.filter fun v ↦ u v = l
    have hdisj : Disjoint A_lt A_eq := Finset.disjoint_filter.mpr fun v _ hv1 hv2 ↦ by omega
    have hunion : A_lt ∪ A_eq = A := by
      ext v
      simp only [A_lt, A_eq, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ by
        have huv := hA.2.2 v hv
        rcases lt_or_eq_of_le huv with hlt | heq
        · exact Or.inl ⟨hv, Nat.le_pred_of_lt hlt⟩
        · exact Or.inr ⟨hv, heq⟩⟩
    set k' := A_eq.card
    have hk'k : k' ≤ k := (Finset.card_le_card (Finset.filter_subset _ _)).trans hA.2.1
    have hcard_split : A_lt.card + k' = A.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hA_lt_mem : A_lt ∈ F (l - 1) (k - k') := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      have hAcard := hA.2.1
      refine ⟨by omega, fun v hv ↦ (Finset.mem_filter.mp hv).2⟩
    have hk'_le_S : k' ≤ S.card := Finset.card_le_card fun v hv ↦ by
      rw [Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩
    have hsum_lt : ∑ v ∈ A_lt, g (u v) ≤ maxWeightedAtMostSum u g (l - 1) (k - k') :=
      Finset.le_sup (f := fun B ↦ ∑ v ∈ B, g (u v)) hA_lt_mem
    have hsum_eq : ∑ v ∈ A_eq, g (u v) = g l * min k' S.card := by
      rw [min_eq_left hk'_le_S, Finset.sum_congr rfl fun v hv ↦ by
        rw [(Finset.mem_filter.mp hv).2], Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_A : ∑ v ∈ A, g (u v) = ∑ v ∈ A_lt, g (u v) + ∑ v ∈ A_eq, g (u v) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hle_sup := Finset.le_sup (f := fun r ↦ maxWeightedAtMostSum u g (l - 1) (k - r) +
      g l * min r S.card) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'k))
    have hsum_le : ∑ v ∈ A, g (u v) ≤
        maxWeightedAtMostSum u g (l - 1) (k - k') + g l * min k' S.card := by
      rw [hsum_A, hsum_eq]
      exact Nat.add_le_add_right hsum_lt _
    exact hsum_le.trans hle_sup
  · refine Finset.sup_le fun k' hk' ↦ ?_
    rw [Finset.mem_range] at hk'
    have hne : (F (l - 1) (k - k')).Nonempty := ⟨∅, mem_maxWeightedFilter_empty u (l - 1) (k - k')⟩
    obtain ⟨B, hBF, hBsup⟩ := (F (l - 1) (k - k')).exists_mem_eq_sup hne
      (fun B ↦ ∑ v ∈ B, g (u v))
    have hle_S : min k' S.card ≤ S.card := min_le_right k' S.card
    obtain ⟨C, hCS, hCcard⟩ := Finset.exists_subset_card_eq hle_S
    have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun v hvB hvC ↦ by
      have hv1 := ((Finset.mem_filter.mp hBF).2.2 v hvB)
      have hv2 := (Finset.mem_filter.mp (hCS hvC)).2
      omega
    have hBC_mem : B ∪ C ∈ F l k := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨?_, fun v hv ↦ ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hCcard]
        have hBcard := (Finset.mem_filter.mp hBF).2.1
        have := min_le_left k' S.card
        omega
      · rcases Finset.mem_union.mp hv with hvB | hvC
        · exact ((Finset.mem_filter.mp hBF).2.2 v hvB).trans (Nat.sub_le l 1)
        · exact le_of_eq (Finset.mem_filter.mp (hCS hvC)).2
    have hsum_C : ∑ v ∈ C, g (u v) = g l * min k' S.card := by
      rw [Finset.sum_congr rfl fun v hv ↦ by
        rw [(Finset.mem_filter.mp (hCS hv)).2], Finset.sum_const, smul_eq_mul, hCcard, mul_comm]
    have hsum_BC : ∑ v ∈ B ∪ C, g (u v) =
        maxWeightedAtMostSum u g (l - 1) (k - k') + g l * min k' S.card := by
      rw [Finset.sum_union hdisj, maxWeightedAtMostSum, hBsup, hsum_C]
    rw [← hsum_BC]
    exact Finset.le_sup (f := fun A ↦ ∑ v ∈ A, g (u v)) hBC_mem

private lemma sup_powerset_card_le_eq_sum_antitone {n : ℕ} (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (hanti : Antitone (w ∘ σ)) (k : ℕ) :
    ((Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ A.card ≤ k).sup
      (fun A ↦ ∑ v ∈ A, w v) = ∑ idx : Fin n with idx.1 < k, w (σ idx) := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun A hA ↦ ?_
    rw [Finset.mem_filter] at hA
    set T : Finset (Fin n) := A.map σ.symm.toEmbedding
    have hsumT : ∑ idx ∈ T, w (σ idx) = ∑ v ∈ A, w v := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun v _ ↦ by simp
    rw [← hsumT]
    set P : Finset (Fin n) := Finset.univ.filter fun idx : Fin n ↦ idx.1 < k
    by_cases hkn : n ≤ k
    · have hTP : T ⊆ P := fun idx _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ idx, idx.2.trans_le hkn⟩
      exact Finset.sum_le_sum_of_subset hTP
    · have hkn' : k < n := Nat.lt_of_not_ge hkn
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA.2)
        simp [T, hA0]
      · have hPcard : P.card = k := by
          have hbij : P = Finset.univ.map (Fin.castLEEmb hkn'.le) := by
            ext idx
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castLEEmb_apply]
            exact ⟨fun hi ↦ ⟨⟨idx.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
          rw [hbij, Finset.card_map, Finset.card_fin]
        have hTcard : T.card ≤ P.card := by
          rw [hPcard, Finset.card_map]; exact hA.2
        have hdiff : (T \ P).card ≤ (P \ T).card := by
          have h1 := Finset.card_sdiff_add_card_inter T P
          have h2 := Finset.card_sdiff_add_card_inter P T
          rw [Finset.inter_comm] at h2
          omega
        let m₀ : Fin n := ⟨k - 1, by omega⟩
        have hTP_le : ∑ idx ∈ T \ P, w (σ idx) ≤ (T \ P).card * w (σ m₀) := by
          calc ∑ idx ∈ T \ P, w (σ idx)
              ≤ ∑ _idx ∈ T \ P, w (σ m₀) := Finset.sum_le_sum fun idx hidx ↦ by
                have hnotP : ¬ idx.1 < k := by
                  simpa [P] using (Finset.mem_sdiff.mp hidx).2
                exact hanti (Fin.le_def.mpr (by simp only [m₀]; omega))
            _ = (T \ P).card * w (σ m₀) := by rw [Finset.sum_const, smul_eq_mul]
        have hPT_ge : (P \ T).card * w (σ m₀) ≤ ∑ idx ∈ P \ T, w (σ idx) := by
          calc (P \ T).card * w (σ m₀)
              = ∑ _idx ∈ P \ T, w (σ m₀) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ idx ∈ P \ T, w (σ idx) := Finset.sum_le_sum fun idx hidx ↦ by
                have hinP : idx.1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hidx).1).2
                exact hanti (Fin.le_def.mpr (by simp only [m₀]; omega))
        have hsplitT := Finset.sum_sdiff (s₁ := T ∩ P) (s₂ := T) (f := fun idx ↦ w (σ idx))
          Finset.inter_subset_left
        have hsplitP := Finset.sum_sdiff (s₁ := P ∩ T) (s₂ := P) (f := fun idx ↦ w (σ idx))
          Finset.inter_subset_left
        rw [Finset.sdiff_inter_self_left] at hsplitT hsplitP
        rw [Finset.inter_comm P T] at hsplitP
        have hmid : (T \ P).card * w (σ m₀) ≤ (P \ T).card * w (σ m₀) :=
          Nat.mul_le_mul_right _ hdiff
        omega
  · set P : Finset (Fin n) := Finset.univ.filter fun idx : Fin n ↦ idx.1 < k
    set A : Finset (Fin n) := P.map σ.toEmbedding
    have hAmem : A ∈ (Finset.univ : Finset (Fin n)).powerset.filter fun B ↦ B.card ≤ k := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, A,
        Finset.card_map]
      by_cases hkn : k ≤ n
      · have hbij : P = Finset.univ.map (Fin.castLEEmb hkn) := by
          ext idx
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply]
          exact ⟨fun hi ↦ ⟨⟨idx.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [hbij, Finset.card_map, Finset.card_fin]
      · have hP_le : P.card ≤ n := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ P
        omega
    have hsumA : ∑ v ∈ A, w v = ∑ idx ∈ P, w (σ idx) := Finset.sum_map P σ.toEmbedding w
    rw [← hsumA]
    exact Finset.le_sup (f := fun B ↦ ∑ v ∈ B, w v) hAmem

/-- Maximum sum `t_{l, k}` of at most `k` entries of `u : Fin n → ℕ` that are at most `l`. -/
def maxAtMostSum {n : ℕ} (u : Fin n → ℕ) (l k : ℕ) : ℕ :=
  maxWeightedAtMostSum u id l k

theorem maxAtMostSum_def {n : ℕ} (u : Fin n → ℕ) (l k : ℕ) :
    maxAtMostSum u l k =
      ((Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ A.card ≤ k ∧ ∀ v ∈ A, u v ≤ l).sup
        fun A ↦ ∑ v ∈ A, u v := (rfl)

/-- Base case `maxAtMostSum u 0 k = 0`. -/
@[simp] theorem maxAtMostSum_zero_left {n : ℕ} (u : Fin n → ℕ) (k : ℕ) :
    maxAtMostSum u 0 k = 0 :=
  maxWeightedAtMostSum_zero_left u rfl k

/-- Base case `maxAtMostSum u l 0 = 0`. -/
@[simp] theorem maxAtMostSum_zero_right {n : ℕ} (u : Fin n → ℕ) (l : ℕ) :
    maxAtMostSum u l 0 = 0 :=
  maxWeightedAtMostSum_zero_right u id l

/-- Exact dynamic programming recurrence for `maxAtMostSum u l k` valid for all `1 ≤ l`. -/
theorem maxAtMostSum_rec {n : ℕ} (u : Fin n → ℕ) {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    maxAtMostSum u l k =
      (Finset.range (k + 1)).sup fun k' ↦
        maxAtMostSum u (l - 1) (k - k') + l * min k' (Finset.univ.filter fun v ↦ u v = l).card :=
  maxWeightedAtMostSum_rec u id hl k

/-- Closed form for `maxAtMostSum u 1 k` from the `l = 1` evaluation of the DP recurrence. -/
@[simp] theorem maxAtMostSum_one_left {n : ℕ} (u : Fin n → ℕ) (k : ℕ) :
    maxAtMostSum u 1 k = min k (Finset.univ.filter fun v ↦ u v = 1).card := by
  rw [maxAtMostSum_rec u le_rfl k]
  simp only [Nat.sub_self, maxAtMostSum_zero_left, zero_add, one_mul]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun k' hk' ↦ ?_
    rw [Finset.mem_range] at hk'
    exact min_le_min (by omega) le_rfl
  · by_cases hkc : k ≤ (Finset.univ.filter fun v ↦ u v = 1).card
    · rw [min_eq_left hkc]
      have hk := Finset.le_sup
        (f := fun k' ↦ min k' (Finset.univ.filter fun v ↦ u v = 1).card)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      simpa [min_eq_left hkc] using hk
    · have hck : (Finset.univ.filter fun v ↦ u v = 1).card ≤ k := by omega
      rw [min_eq_right hck]
      have hk := Finset.le_sup
        (f := fun k' ↦ min k' (Finset.univ.filter fun v ↦ u v = 1).card)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      simpa [min_eq_right hck] using hk

/-- When `∀ v, u v ≤ i`, `maxAtMostSum u i k` equals the sum of the `k` largest entries of `u`. -/
theorem maxAtMostSum_eq_prefixSum_sortDesc {n : ℕ} (u : Fin n → ℕ) {i : ℕ} (hi : ∀ v, u v ≤ i)
    (k : ℕ) :
    maxAtMostSum u i k = ∑ idx : Fin n with idx.1 < k, u (Tuple.sortDesc u idx) := by
  have hfilt : ((Finset.univ : Finset (Fin n)).powerset.filter
      fun A ↦ A.card ≤ k ∧ ∀ v ∈ A, u v ≤ i) =
      (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ A.card ≤ k := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun v _ ↦ hi v⟩⟩
  rw [maxAtMostSum_def, hfilt]
  exact sup_powerset_card_le_eq_sum_antitone u (Tuple.sortDesc u) (Tuple.antitone_sortDesc u) k

/-- Truncated max-at-most sum `\tilde{t}_{l, k}` summing `min k₀ (u v)` over at most `k`
indices satisfying `u v ≤ l`. -/
def truncMaxAtMostSum {n : ℕ} (u : Fin n → ℕ) (k₀ l k : ℕ) : ℕ :=
  maxWeightedAtMostSum u (fun r ↦ min r k₀) l k

theorem truncMaxAtMostSum_def {n : ℕ} (u : Fin n → ℕ) (k₀ l k : ℕ) :
    truncMaxAtMostSum u k₀ l k =
      ((Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ A.card ≤ k ∧ ∀ v ∈ A, u v ≤ l).sup
        fun A ↦ ∑ v ∈ A, min (u v) k₀ := (rfl)

/-- Base case `truncMaxAtMostSum u k₀ 0 k = 0`. -/
@[simp] theorem truncMaxAtMostSum_zero_left {n : ℕ} (u : Fin n → ℕ) (k₀ k : ℕ) :
    truncMaxAtMostSum u k₀ 0 k = 0 :=
  maxWeightedAtMostSum_zero_left u (Nat.zero_min k₀) k

/-- Base case `truncMaxAtMostSum u k₀ l 0 = 0`. -/
@[simp] theorem truncMaxAtMostSum_zero_right {n : ℕ} (u : Fin n → ℕ) (k₀ l : ℕ) :
    truncMaxAtMostSum u k₀ l 0 = 0 :=
  maxWeightedAtMostSum_zero_right u (fun r ↦ min r k₀) l

/-- Truncated max-sum dynamic programming recurrence `\tilde{t}_{l, k}` defined directly from
a multiplicity sequence `s : ℕ → ℕ` and threshold `k₀`. -/
def truncDPRec (s : ℕ → ℕ) (k₀ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, k =>
      (Finset.range (k + 1)).sup fun k' ↦
        truncDPRec s k₀ l (k - k') + min (l + 1) k₀ * min k' (s (l + 1))

@[simp] theorem truncDPRec_zero_left (s : ℕ → ℕ) (k₀ k : ℕ) : truncDPRec s k₀ 0 k = 0 := (rfl)

@[simp] theorem truncDPRec_zero_right (s : ℕ → ℕ) (k₀ : ℕ) :
    ∀ l : ℕ, truncDPRec s k₀ l 0 = 0
  | 0 => rfl
  | l + 1 => by simp [truncDPRec, truncDPRec_zero_right s k₀ l]

theorem truncDPRec_succ (s : ℕ → ℕ) (k₀ l k : ℕ) :
    truncDPRec s k₀ (l + 1) k =
      (Finset.range (k + 1)).sup fun k' ↦
        truncDPRec s k₀ l (k - k') + min (l + 1) k₀ * min k' (s (l + 1)) := (rfl)

/-- Truncated dynamic programming recurrence for `truncMaxAtMostSum u k₀ l k` for all `1 ≤ l`. -/
theorem truncMaxAtMostSum_rec {n : ℕ} (u : Fin n → ℕ) (k₀ : ℕ) {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    truncMaxAtMostSum u k₀ l k =
      (Finset.range (k + 1)).sup fun k' ↦
        truncMaxAtMostSum u k₀ (l - 1) (k - k') +
          min l k₀ * min k' (Finset.univ.filter fun v ↦ u v = l).card :=
  maxWeightedAtMostSum_rec u (fun r ↦ min r k₀) hl k

/-- Exact identification of `truncMaxAtMostSum u k₀ l k` with `truncDPRec` on the multiplicity
sequence `r ↦ #{v | u v = r}`. -/
theorem truncMaxAtMostSum_eq_truncDPRec {n : ℕ} (u : Fin n → ℕ) (k₀ : ℕ) :
    ∀ l k : ℕ,
      truncMaxAtMostSum u k₀ l k =
        truncDPRec (fun r ↦ (Finset.univ.filter fun v ↦ u v = r).card) k₀ l k
  | 0, k => by simp
  | l + 1, k => by
    rw [truncMaxAtMostSum_rec u k₀ (Nat.le_add_left 1 l) k, truncDPRec_succ]
    refine Finset.sup_congr rfl fun k' _ ↦ ?_
    rw [Nat.add_sub_cancel, truncMaxAtMostSum_eq_truncDPRec u k₀ l (k - k')]

/-- When `∀ v, u v ≤ i`, `(∑ v, min k (u v)) - truncDPRec s k i k` equals the tail sum
`∑ idx : Fin n with k ≤ idx.1, min k (u (Tuple.sortDesc u idx))` appearing in Erdős–Gallai. -/
theorem sum_min_sub_truncDPRec_eq {n : ℕ} (u : Fin n → ℕ) {i : ℕ} (hi : ∀ v, u v ≤ i) (k : ℕ) :
    (∑ v : Fin n, min k (u v)) -
        truncDPRec (fun r ↦ (Finset.univ.filter fun v ↦ u v = r).card) k i k =
      ∑ idx : Fin n with k ≤ idx.1, min k (u (Tuple.sortDesc u idx)) := by
  have hfilt : ((Finset.univ : Finset (Fin n)).powerset.filter
      fun A ↦ A.card ≤ k ∧ ∀ v ∈ A, u v ≤ i) =
      (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ A.card ≤ k := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun v _ ↦ hi v⟩⟩
  have hanti : Antitone ((fun v ↦ min (u v) k) ∘ Tuple.sortDesc u) := by
    intro a b hab
    exact min_le_min_right k (Tuple.antitone_sortDesc u hab)
  have htrunc : truncDPRec (fun r ↦ (Finset.univ.filter fun v ↦ u v = r).card) k i k =
      ∑ idx : Fin n with idx.1 < k, min k (u (Tuple.sortDesc u idx)) := by
    rw [← truncMaxAtMostSum_eq_truncDPRec u k i k, truncMaxAtMostSum_def, hfilt,
      sup_powerset_card_le_eq_sum_antitone (fun v ↦ min (u v) k) (Tuple.sortDesc u) hanti k]
    refine Finset.sum_congr rfl fun idx _ ↦ min_comm _ _
  have hsplit : (∑ v : Fin n, min k (u v)) =
      (∑ idx : Fin n with idx.1 < k, min k (u (Tuple.sortDesc u idx))) +
        ∑ idx : Fin n with k ≤ idx.1, min k (u (Tuple.sortDesc u idx)) := by
    rw [← Equiv.sum_comp (Tuple.sortDesc u) (fun v ↦ min k (u v)),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin n ↦ idx.1 < k)
        (fun idx ↦ min k (u (Tuple.sortDesc u idx)))]
    congr 2
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  omega

/-- For `1 ≤ l`, the count of vertices with `bipartiteDegLeft i j S v = l` equals the ensemble
sum `s_l` over `boundedPartitionFinset Δ`. -/
theorem card_filter_bipartiteDegLeft_eq {V : Type*} [Fintype V] {Δ : ℕ} (S : V → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (i j : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (Finset.univ.filter fun v ↦ bipartiteDegLeft i j S v = l).card =
      ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i ∧ p.count j = l),
        ensembleCount S p := by
  classical
  have hmap : ∀ v ∈ Finset.univ.filter (fun v ↦ bipartiteDegLeft i j S v = l),
      S v ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i ∧ p.count j = l) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hS v, ?_⟩
    rw [bipartiteDegLeft_apply] at hv
    split_ifs at hv with hdeg
    · exact ⟨hdeg, hv.2⟩
    · omega
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  rw [Finset.sum_const, smul_eq_mul, mul_one, ensembleCount_def]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bipartiteDegLeft_apply]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨by rw [hv, ite_eq_left_iff.mpr (fun h ↦ absurd hp.2.1 h),
    hp.2.2], hv⟩⟩

/-- For `1 ≤ l`, the count of vertices with `monoDegSeq i S v = l` equals the ensemble sum `s_l`
over `boundedPartitionFinset Δ`. -/
theorem card_filter_monoDegSeq_eq {V : Type*} [Fintype V] {Δ : ℕ} (S : V → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (i : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (Finset.univ.filter fun v ↦ monoDegSeq i S v = l).card =
      ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i ∧ p.count i = l),
        ensembleCount S p := by
  have hfun : (fun v ↦ monoDegSeq i S v) = fun v ↦ bipartiteDegLeft i i S v := by
    ext v
    rw [monoDegSeq_apply, chromaticDeg_self, bipartiteDegLeft_apply]
  simpa only [hfun] using card_filter_bipartiteDegLeft_eq S hS i i hl

end MaxSumDP

end Papers.arxiv_2109_12993
