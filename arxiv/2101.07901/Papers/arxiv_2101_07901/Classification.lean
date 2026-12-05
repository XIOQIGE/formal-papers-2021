module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Miller, Branden Stone, "Classifying
   Nearly Complete Intersection Ideals Generated in Degree Two", arXiv:2101.07901 (v1),
   https://arxiv.org/abs/2101.07901. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.Defs
public import Papers.arxiv_2101_07901.EdgeIdeal
public import Papers.arxiv_2101_07901.ObstructionTrees

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Classification of Nearly Complete Intersection Ideals Generated in Degree Two

This module completes the formalization of Miller and Stone (`arXiv:2101.07901v1`) by bridging
nearly complete intersection (NCI) ideals in polynomial rings with the combinatorial
vertex-inversion theory of finite simple graphs:

1. **Nearly complete intersection ideals (Definition 2.2, ``)**:
   `IsMinimalMonomialGenerator`, `idealVariableSupport`, `IsGeneratedInDegreeAtLeastTwo`,
   `IsNearlyCompleteIntersectionIdeal` (using `MvPolynomial.IsSquarefreeMonomialIdeal`), and
   `IsNCIEdgeIdeal` (the NCI property for the bookkeeping edge ideal `bookkeepingEdgeIdeal k G`).
2. **Specialization under $x = 1$ and the graph-theoretic NCI equivalence (Lemma 3.2,
   ``)**:
   `idealSetVarOne_bookkeepingEdgeIdeal_eq` identifying `I(G)(v = 1)` with the embedded
   edge-and-singleton ideal of `vertexInversion G v` together with isolated singletons `N_G(v)`,
   yielding `isNCIEdgeIdeal_iff_isInversionNCI` (`IsNCIEdgeIdeal k G ↔ IsInversionNCI G`).
3. **Structural corollaries, small-order bounds, and main classification theorem**:
   - Corollary 3.3 (`IsNCIEdgeIdeal.connected`),
   - Example 2.4 (`isNearlyCompleteIntersectionIdeal_triangleEdgeIdeal`),
   - Example 2.5 (`trianglePlusSingletonGraph`,
     `not_isGeneratedInDegreeAtLeastTwo_trianglePlusSingleton`),
   - Example 3.4 (`not_isNCIEdgeIdeal_sevenVertexExampleGraph`, `isNCIEdgeIdeal_pathGraph_iff`,
     `isNCIEdgeIdeal_cycleGraph_iff`, `isNCIEdgeIdeal_starGraph`),
   - Proposition 3.5 (`isNCIEdgeIdeal_top`),
   - Proposition 3.6 (``: `not_isNCIEdgeIdeal_of_card_le_two`,
     `isNCIEdgeIdeal_of_card_eq_three_or_four`),
   - Theorem 3.7 (``: `not_isNCIEdgeIdeal_iff`),
   - Example 3.8 (`hypergraphEdgeIdeal`, `exampleHypergraphIdeal`, and
     `isNearlyCompleteIntersectionIdeal_exampleHypergraphIdeal`).

## Main declarations

- `Papers.arxiv_2101_07901.IsMinimalMonomialGenerator`,
  `Papers.arxiv_2101_07901.idealVariableSupport`,
  `Papers.arxiv_2101_07901.IsGeneratedInDegreeAtLeastTwo`,
  `Papers.arxiv_2101_07901.IsNearlyCompleteIntersectionIdeal`,
  `Papers.arxiv_2101_07901.IsNCIEdgeIdeal`
- `Papers.arxiv_2101_07901.idealSetVarOne_bookkeepingEdgeIdeal_eq`,
  `Papers.arxiv_2101_07901.isNCIEdgeIdeal_iff_isInversionNCI`
- `Papers.arxiv_2101_07901.IsNCIEdgeIdeal.connected`
- `Papers.arxiv_2101_07901.isNCIEdgeIdeal_top`,
  `Papers.arxiv_2101_07901.not_isNCIEdgeIdeal_of_card_le_two`,
  `Papers.arxiv_2101_07901.isNCIEdgeIdeal_of_card_eq_three_or_four`
- `Papers.arxiv_2101_07901.not_isNCIEdgeIdeal_iff`
- `Papers.arxiv_2101_07901.hypergraphEdgeIdeal`,
  `Papers.arxiv_2101_07901.exampleHypergraphIdeal`,
  `Papers.arxiv_2101_07901.isNearlyCompleteIntersectionIdeal_exampleHypergraphIdeal`

## Source correspondence

Corresponds to `arXiv:2101.07901v1`:
- Section 2, Definition 2.2 (``): `IsMinimalMonomialGenerator`,
  `idealVariableSupport`, `IsNearlyCompleteIntersectionIdeal`.
- Section 2, Example 2.4 & Example 2.5: `isNearlyCompleteIntersectionIdeal_triangleEdgeIdeal`,
  `not_isGeneratedInDegreeAtLeastTwo_trianglePlusSingleton`.
- Section 3, Lemma 3.2 (``): `isNCIEdgeIdeal_iff_isInversionNCI`.
- Section 3, Corollary 3.3: `IsNCIEdgeIdeal.connected`.
- Section 3, Example 3.4: `not_isNCIEdgeIdeal_sevenVertexExampleGraph`,
  `isNCIEdgeIdeal_pathGraph_iff`, `isNCIEdgeIdeal_cycleGraph_iff`, `isNCIEdgeIdeal_starGraph`.
- Section 3, Proposition 3.5: `isNCIEdgeIdeal_top`.
- Section 3, Proposition 3.6 (``): `not_isNCIEdgeIdeal_of_card_le_two`,
  `isNCIEdgeIdeal_of_card_eq_three_or_four`.
- Section 3, Theorem 3.7 (``): `not_isNCIEdgeIdeal_iff`.
- Section 3, Example 3.8: `hypergraphEdgeIdeal`, `exampleHypergraphIdeal`,
  `isNearlyCompleteIntersectionIdeal_exampleHypergraphIdeal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_07901

open Finset MvPolynomial RingTheory.Sequence SimpleGraph

/-! ### 1. Nearly Complete Intersection Ideals (Definition 2.2) -/

section NearlyCompleteIntersection

/-- An exponent vector `e : V →₀ ℕ` is a **minimal monomial generator** of an ideal `I` in
`MvPolynomial V k` if `MvPolynomial.monomial e 1 ∈ I` and no strictly smaller exponent vector
`e' < e` satisfies `MvPolynomial.monomial e' 1 ∈ I`. -/
def IsMinimalMonomialGenerator {k : Type*} [CommSemiring k] {V : Type*}
    (I : Ideal (MvPolynomial V k)) (e : V →₀ ℕ) : Prop :=
  MvPolynomial.monomial e (1 : k) ∈ I ∧
    ∀ e' : V →₀ ℕ, e' < e → MvPolynomial.monomial e' (1 : k) ∉ I

/-- Definitional unfolding of `IsMinimalMonomialGenerator`. -/
theorem isMinimalMonomialGenerator_def {k : Type*} [CommSemiring k] {V : Type*}
    (I : Ideal (MvPolynomial V k)) (e : V →₀ ℕ) :
    IsMinimalMonomialGenerator I e =
      (MvPolynomial.monomial e (1 : k) ∈ I ∧
        ∀ e' : V →₀ ℕ, e' < e → MvPolynomial.monomial e' (1 : k) ∉ I) := rfl

/-- The variable support $\mathrm{Supp}(I)$ of an ideal `I` in `MvPolynomial V k`: the set of
variables appearing in at least one minimal monomial generator of `I`. -/
def idealVariableSupport {k : Type*} [CommSemiring k] {V : Type*}
    (I : Ideal (MvPolynomial V k)) : Set V :=
  {v : V | ∃ e : V →₀ ℕ, IsMinimalMonomialGenerator I e ∧ v ∈ e.support}

/-- Definitional unfolding of `idealVariableSupport`. -/
theorem idealVariableSupport_def {k : Type*} [CommSemiring k] {V : Type*}
    (I : Ideal (MvPolynomial V k)) :
    idealVariableSupport I =
      {v : V | ∃ e : V →₀ ℕ, IsMinimalMonomialGenerator I e ∧ v ∈ e.support} := rfl

/-- An ideal `I` in `MvPolynomial V k` is **generated in degree at least two** if every monomial
appearing in every element of `I` has total degree at least `2`. -/
def IsGeneratedInDegreeAtLeastTwo {k : Type*} [CommSemiring k] {V : Type*}
    (I : Ideal (MvPolynomial V k)) : Prop :=
  ∀ f ∈ I, ∀ e ∈ f.support, 2 ≤ e.degree

/-- Definitional unfolding of `IsGeneratedInDegreeAtLeastTwo`. -/
theorem isGeneratedInDegreeAtLeastTwo_def {k : Type*} [CommSemiring k] {V : Type*}
    (I : Ideal (MvPolynomial V k)) :
    IsGeneratedInDegreeAtLeastTwo I = ∀ f ∈ I, ∀ e ∈ f.support, 2 ≤ e.degree := rfl

/-- A monomial ideal generated by `S : Set (V →₀ ℕ)` is generated in degree at least two whenever
every generator `e ∈ S` satisfies `2 ≤ e.degree`. -/
theorem isGeneratedInDegreeAtLeastTwo_span_monomial {k : Type*} [CommSemiring k] {V : Type*}
    {S : Set (V →₀ ℕ)} (hS : ∀ e ∈ S, 2 ≤ e.degree) :
    IsGeneratedInDegreeAtLeastTwo
      (Ideal.span ((fun e ↦ MvPolynomial.monomial e (1 : k)) '' S)) := by
  classical
  intro f hf
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨e, heS, hpe⟩ := hp
    intro α hα
    rw [← hpe] at hα
    have hαe : α = e := by
      have hsub := MvPolynomial.support_monomial_subset hα
      simpa using hsub
    rw [hαe]
    exact hS e heS
  | zero => intro α hα; simp at hα
  | add x y _ _ ihx ihy =>
    intro α hα
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hx | hy
    · exact ihx α hx
    · exact ihy α hy
  | smul r x _ ihx =>
    intro α hα
    rw [smul_eq_mul] at hα
    have hmul := MvPolynomial.support_mul r x hα
    rw [Finset.mem_add] at hmul
    obtain ⟨β, _, γ, hγ, rfl⟩ := hmul
    have hdeg : (β + γ).degree = β.degree + γ.degree := by
      simp [Finsupp.degree]
    have hγ_deg := ihx γ hγ
    omega

/-- **Definition 2.2 (``)**: A squarefree monomial ideal `I` in
`MvPolynomial V k` over a field `k` is a **nearly complete intersection (NCI)** if:
1. `I` is generated in degree at least two,
2. `I` is not a complete intersection, and
3. for every variable `v ∈ idealVariableSupport I`, the specialized ideal `idealSetVarOne k I v`
   is a complete intersection. -/
def IsNearlyCompleteIntersectionIdeal {k : Type*} [Field k] {V : Type*} [DecidableEq V]
    (I : Ideal (MvPolynomial V k)) : Prop :=
  MvPolynomial.IsSquarefreeMonomialIdeal I ∧
    IsGeneratedInDegreeAtLeastTwo I ∧
    ¬ IsCompleteIntersectionIdeal I ∧
    ∀ v ∈ idealVariableSupport I, IsCompleteIntersectionIdeal (idealSetVarOne k I v)

/-- Definitional unfolding of `IsNearlyCompleteIntersectionIdeal`. -/
theorem isNearlyCompleteIntersectionIdeal_def {k : Type*} [Field k] {V : Type*} [DecidableEq V]
    (I : Ideal (MvPolynomial V k)) :
    IsNearlyCompleteIntersectionIdeal I =
      (MvPolynomial.IsSquarefreeMonomialIdeal I ∧
        IsGeneratedInDegreeAtLeastTwo I ∧
        ¬ IsCompleteIntersectionIdeal I ∧
        ∀ v ∈ idealVariableSupport I, IsCompleteIntersectionIdeal (idealSetVarOne k I v)) := rfl

/-- Characterization of `IsNearlyCompleteIntersectionIdeal`. -/
@[simp, grind =] theorem isNearlyCompleteIntersectionIdeal_iff {k : Type*} [Field k] {V : Type*}
    [DecidableEq V] (I : Ideal (MvPolynomial V k)) :
    IsNearlyCompleteIntersectionIdeal I ↔
      MvPolynomial.IsSquarefreeMonomialIdeal I ∧
        IsGeneratedInDegreeAtLeastTwo I ∧
        ¬ IsCompleteIntersectionIdeal I ∧
        ∀ v ∈ idealVariableSupport I, IsCompleteIntersectionIdeal (idealSetVarOne k I v) := Iff.rfl

/-- A simple graph `G : SimpleGraph V` is a **nearly complete intersection (NCI) graph** (over a
field `k`) if its bookkeeping edge ideal `bookkeepingEdgeIdeal k G` is a nearly complete
intersection ideal. -/
def IsNCIEdgeIdeal (k : Type*) [Field k] {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  IsNearlyCompleteIntersectionIdeal (bookkeepingEdgeIdeal k G)

/-- Definitional unfolding of `IsNCIEdgeIdeal`. -/
theorem isNCIEdgeIdeal_def (k : Type*) [Field k] {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) :
    IsNCIEdgeIdeal k G = IsNearlyCompleteIntersectionIdeal (bookkeepingEdgeIdeal k G) := rfl

end NearlyCompleteIntersection

/-! ### 2. Properties of the Bookkeeping Edge Ideal and Lemma 3.2 -/

section GraphIdealBridge

/-- For any simple graph `G`, `bookkeepingEdgeIdeal k G` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_bookkeepingEdgeIdeal (k : Type*) [CommSemiring k] {V : Type*}
    (G : SimpleGraph V) :
    MvPolynomial.IsSquarefreeMonomialIdeal (bookkeepingEdgeIdeal k G) := by
  rw [bookkeepingEdgeIdeal_def, edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  refine (MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k G.indepLowerSet).sup ?_
  have heq : {p : MvPolynomial V k | ∃ v : V, G.neighborSet v = ∅ ∧ p = MvPolynomial.X v} =
      (MvPolynomial.squarefreeMonomial k) ''
        {σ : Finset V | ∃ v : V, G.neighborSet v = ∅ ∧ σ = {v}} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨{v}, ⟨v, hv, rfl⟩, MvPolynomial.squarefreeMonomial_singleton (R := k) v⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, MvPolynomial.squarefreeMonomial_singleton (R := k) v⟩
  rw [heq]
  exact MvPolynomial.isSquarefreeMonomialIdeal_span_image _

private lemma mem_bookkeepingEdgeIdeal_monomial_iff {k : Type*} [CommSemiring k] [Nontrivial k]
    {V : Type*} (G : SimpleGraph V) (e : V →₀ ℕ) :
    MvPolynomial.monomial e (1 : k) ∈ bookkeepingEdgeIdeal k G ↔
      (∃ u w : V, G.Adj u w ∧ Finsupp.single u 1 + Finsupp.single w 1 ≤ e) ∨
      (∃ z : V, G.neighborSet z = ∅ ∧ Finsupp.single z 1 ≤ e) := by
  classical
  let S : Set (V →₀ ℕ) :=
    {g : V →₀ ℕ | ∃ u w : V, G.Adj u w ∧ g = Finsupp.single u 1 + Finsupp.single w 1} ∪
    {g : V →₀ ℕ | ∃ z : V, G.neighborSet z = ∅ ∧ g = Finsupp.single z 1}
  have hideal : bookkeepingEdgeIdeal k G =
      Ideal.span ((fun g ↦ MvPolynomial.monomial g (1 : k)) '' S) := by
    rw [bookkeepingEdgeIdeal_def, edgeIdeal_def, ← Ideal.span_union]
    congr 1
    ext p
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]
    refine ⟨?_, ?_⟩
    · rintro (⟨u, w, hadj, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨Finsupp.single u 1 + Finsupp.single w 1, Or.inl ⟨u, w, hadj, rfl⟩, rfl⟩
      · exact ⟨Finsupp.single z 1, Or.inr ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, (⟨u, w, hadj, rfl⟩ | ⟨z, hz, rfl⟩), rfl⟩
      · exact Or.inl ⟨u, w, hadj, rfl⟩
      · exact Or.inr ⟨z, hz, rfl⟩
  rw [hideal, mem_ideal_span_monomial_iff]
  have hsupp : (MvPolynomial.monomial e (1 : k)).support = {e} :=
    MvPolynomial.support_monomial.trans (ite_eq_right one_ne_zero)
  simp only [hsupp, Finset.mem_singleton, forall_eq, S, Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, (⟨u, w, hadj, rfl⟩ | ⟨z, hz, rfl⟩), hle⟩
    · exact Or.inl ⟨u, w, hadj, hle⟩
    · exact Or.inr ⟨z, hz, hle⟩
  · rintro (⟨u, w, hadj, hle⟩ | ⟨z, hz, hle⟩)
    · exact ⟨Finsupp.single u 1 + Finsupp.single w 1, Or.inl ⟨u, w, hadj, rfl⟩, hle⟩
    · exact ⟨Finsupp.single z 1, Or.inr ⟨z, hz, rfl⟩, hle⟩

/-- Every vertex belongs to `idealVariableSupport (bookkeepingEdgeIdeal k G)` over any
nontrivial commutative semiring `k`. -/
theorem idealVariableSupport_bookkeepingEdgeIdeal (k : Type*) [CommSemiring k] [Nontrivial k]
    {V : Type*} (G : SimpleGraph V) :
    idealVariableSupport (bookkeepingEdgeIdeal k G) = Set.univ := by
  classical
  ext v
  simp only [idealVariableSupport, IsMinimalMonomialGenerator, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  by_cases hne : (G.neighborSet v).Nonempty
  · obtain ⟨w, hw⟩ := hne
    have hvw : G.Adj v w := hw
    refine ⟨Finsupp.single v 1 + Finsupp.single w 1, ⟨?_, fun e' hlt hmem' ↦ ?_⟩, by simp⟩
    · have hmem : MvPolynomial.X v * MvPolynomial.X w ∈ bookkeepingEdgeIdeal k G :=
        Ideal.mem_sup_left (mul_X_mem_edgeIdeal_of_adj k hvw)
      simpa [MvPolynomial.X, MvPolynomial.monomial_mul_monomial] using hmem
    · have hdeg_lt : e'.degree < 2 := by
        have h1 : e'.degree < (Finsupp.single v 1 + Finsupp.single w 1).degree := by
          obtain ⟨hle, hne_e⟩ := lt_iff_le_and_ne.mp hlt
          by_contra hge
          have heq_deg : e'.degree = (Finsupp.single v 1 + Finsupp.single w 1).degree :=
            le_antisymm (Finsupp.degree_mono hle) (by omega)
          apply hne_e
          ext x
          have hxle := hle x
          by_contra hxne
          have hxlt : e' x < (Finsupp.single v 1 + Finsupp.single w 1 : V →₀ ℕ) x :=
            lt_of_le_of_ne hxle hxne
          have hsum_lt : e'.sum (fun _ n ↦ n) <
              (Finsupp.single v 1 + Finsupp.single w 1).sum (fun _ n ↦ n) := by
            rw [Finsupp.sum_of_support_subset e'
                (Finsupp.support_mono hle) _ (fun _ _ ↦ rfl),
              Finsupp.sum_of_support_subset (Finsupp.single v 1 + Finsupp.single w 1)
                Finset.Subset.rfl _ (fun _ _ ↦ rfl)]
            exact Finset.sum_lt_sum (fun y _ ↦ hle y)
              ⟨x, Finsupp.mem_support_iff.mpr (by omega), hxlt⟩
          change e'.sum (fun _ n ↦ n) =
            (Finsupp.single v 1 + Finsupp.single w 1).sum (fun _ n ↦ n) at heq_deg
          omega
        simpa [map_add, Finsupp.degree_single] using h1
      rw [mem_bookkeepingEdgeIdeal_monomial_iff] at hmem'
      rcases hmem' with ⟨u₁, u₂, _, hle⟩ | ⟨z, hz, hle⟩
      · have h2 : 2 ≤ e'.degree := by
          have := Finsupp.degree_mono hle
          simpa [map_add, Finsupp.degree_single] using this
        omega
      · have hle_e : Finsupp.single z 1 ≤ Finsupp.single v 1 + Finsupp.single w 1 :=
          hle.trans hlt.le
        have hz1 : 1 ≤ (Finsupp.single v 1 + Finsupp.single w 1 : V →₀ ℕ) z := by
          simpa using hle_e z
        by_cases hzv : z = v
        · subst hzv
          rw [hz] at hw
          simp at hw
        · by_cases hzw : z = w
          · subst hzw
            have hv_mem : v ∈ G.neighborSet z := hvw.symm
            rw [hz] at hv_mem
            simp at hv_mem
          · simp [Finsupp.single_eq_of_ne hzv, Finsupp.single_eq_of_ne hzw] at hz1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨Finsupp.single v 1, ⟨?_, fun e' hlt hmem' ↦ ?_⟩, by simp⟩
    · have hmem : MvPolynomial.X v ∈ bookkeepingEdgeIdeal k G :=
        Ideal.mem_sup_right (Ideal.subset_span ⟨v, hne, rfl⟩)
      simpa [MvPolynomial.X] using hmem
    · have he'0 : e' = 0 := by
        ext x
        have hxle := hlt.le x
        by_cases hxv : x = v
        · subst hxv
          by_contra hx0
          simp only [Finsupp.single_eq_same] at hxle
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hx0
          have hx1 : e' x = 1 := by omega
          apply hlt.ne
          ext y
          by_cases hyv : y = x
          · subst hyv; simp [hx1]
          · have hyle : e' y ≤ 0 := by simpa [Finsupp.single_eq_of_ne hyv] using hlt.le y
            simp [Finsupp.single_eq_of_ne hyv, Nat.le_zero.mp hyle]
        · have hyle : e' x ≤ 0 := by simpa [Finsupp.single_eq_of_ne hxv] using hxle
          simp [Nat.le_zero.mp hyle]
      subst he'0
      rw [mem_bookkeepingEdgeIdeal_monomial_iff] at hmem'
      rcases hmem' with ⟨u₁, u₂, _, hle⟩ | ⟨z, _, hle⟩
      · have h1 : (Finsupp.single u₁ 1 + Finsupp.single u₂ 1 : V →₀ ℕ) u₁ ≤ (0 : V →₀ ℕ) u₁ :=
          hle u₁
        simp at h1
      · have h1 : (Finsupp.single z 1 : V →₀ ℕ) z ≤ (0 : V →₀ ℕ) z := hle z
        simp at h1

/-- `bookkeepingEdgeIdeal k G` is generated in degree at least two if and only if `G` has no
isolated vertices (`∀ v : V, (G.neighborSet v).Nonempty`). -/
theorem isGeneratedInDegreeAtLeastTwo_bookkeepingEdgeIdeal_iff (k : Type*) [CommSemiring k]
    [Nontrivial k] {V : Type*} (G : SimpleGraph V) :
    IsGeneratedInDegreeAtLeastTwo (bookkeepingEdgeIdeal k G) ↔
      ∀ v : V, (G.neighborSet v).Nonempty := by
  classical
  refine ⟨fun hdeg v ↦ ?_, fun hne ↦ ?_⟩
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem : MvPolynomial.X v ∈ bookkeepingEdgeIdeal k G :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨v, hemp, rfl⟩)
    have h1 := hdeg (MvPolynomial.X v) hmem (Finsupp.single v 1) (by simp [MvPolynomial.support_X])
    simp at h1
  · have heq : bookkeepingEdgeIdeal k G =
        Ideal.span ((fun e ↦ MvPolynomial.monomial e (1 : k)) ''
          {e : V →₀ ℕ | ∃ u w : V, G.Adj u w ∧ e = Finsupp.single u 1 + Finsupp.single w 1}) := by
      have hbot : Ideal.span
          {p : MvPolynomial V k | ∃ v : V, G.neighborSet v = ∅ ∧ p = MvPolynomial.X v} = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro p ⟨v, hv, rfl⟩
        exact absurd hv (hne v).ne_empty
      rw [bookkeepingEdgeIdeal_def, hbot, sup_bot_eq, edgeIdeal_def]
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_image, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, w, hadj, rfl⟩
        exact ⟨Finsupp.single u 1 + Finsupp.single w 1, ⟨u, w, hadj, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, w, hadj, rfl⟩, rfl⟩
        exact ⟨u, w, hadj, rfl⟩
    rw [heq]
    refine isGeneratedInDegreeAtLeastTwo_span_monomial ?_
    rintro _ ⟨u, w, _, rfl⟩
    simp only [map_add, Finsupp.degree_single]
    omega

/-- **Ideal translation of vertex inversion**: when `G` has no isolated vertices, setting variable
`v` to `1` in `bookkeepingEdgeIdeal k G` yields the embedded edge-and-singleton ideal of
`vertexInversion G v` together with the isolated singletons `{x : {w // w ≠ v} | G.Adj v x.1}`. -/
theorem idealSetVarOne_bookkeepingEdgeIdeal_eq (k : Type*) [CommRing k]
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hne : ∀ z : V, (G.neighborSet z).Nonempty) (v : V) :
    idealSetVarOne k (bookkeepingEdgeIdeal k G) v =
      embeddedEdgeSingletonIdeal k (Function.Embedding.subtype (fun w : V ↦ w ≠ v))
        (vertexInversion G v) {x : {w : V // w ≠ v} | G.Adj v x.1} := by
  let ι : {w : V // w ≠ v} ↪ V := Function.Embedding.subtype (fun w : V ↦ w ≠ v)
  let S : Set {w : V // w ≠ v} := {x : {w : V // w ≠ v} | G.Adj v x.1}
  change Ideal.map (evalVarOne k v) (bookkeepingEdgeIdeal k G) =
    embeddedEdgeSingletonIdeal k ι (vertexInversion G v) S
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, bookkeepingEdgeIdeal_def, sup_le_iff, edgeIdeal_def,
      Ideal.span_le, Ideal.span_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, w, hadj, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, map_mul, evalVarOne_X]
      by_cases huv : u = v
      · have hwv : w ≠ v := huv ▸ (G.ne_of_adj hadj).symm
        simp only [huv, hwv, ↓reduceIte, one_mul]
        exact Ideal.subset_span (Or.inr ⟨⟨w, hwv⟩, show G.Adj v w from huv ▸ hadj, rfl⟩)
      · by_cases hwv : w = v
        · simp only [huv, hwv, ↓reduceIte, mul_one]
          exact Ideal.subset_span (Or.inr ⟨⟨u, huv⟩, show G.Adj v u from hwv ▸ hadj.symm, rfl⟩)
        · simp only [huv, ↓reduceIte, hwv]
          by_cases hvu : G.Adj v u
          · have hxu : MvPolynomial.X (ι ⟨u, huv⟩) ∈
                embeddedEdgeSingletonIdeal k ι (vertexInversion G v) S :=
              Ideal.subset_span (Or.inr ⟨⟨u, huv⟩, hvu, rfl⟩)
            exact Ideal.mul_mem_right _ _ hxu
          · by_cases hvw : G.Adj v w
            · have hxw : MvPolynomial.X (ι ⟨w, hwv⟩) ∈
                  embeddedEdgeSingletonIdeal k ι (vertexInversion G v) S :=
                Ideal.subset_span (Or.inr ⟨⟨w, hwv⟩, hvw, rfl⟩)
              exact Ideal.mul_mem_left _ _ hxw
            · exact Ideal.subset_span
                (Or.inl ⟨⟨u, huv⟩, ⟨w, hwv⟩, ⟨hadj, hvu, hvw⟩, rfl⟩)
    · rintro _ ⟨z, hz, rfl⟩
      exact absurd hz (hne z).ne_empty
  · rw [embeddedEdgeSingletonIdeal_def, Ideal.span_le]
    rintro _ (⟨⟨u, huv⟩, ⟨w, hwv⟩, ⟨hadj, _, _⟩, rfl⟩ | ⟨⟨z, hzv⟩, hvz, rfl⟩)
    · have hmem : MvPolynomial.X u * MvPolynomial.X w ∈ bookkeepingEdgeIdeal k G :=
        Ideal.mem_sup_left (mul_X_mem_edgeIdeal_of_adj k hadj)
      have heval : evalVarOne k v (MvPolynomial.X u * MvPolynomial.X w) =
          MvPolynomial.X (ι ⟨u, huv⟩) * MvPolynomial.X (ι ⟨w, hwv⟩) := by
        simp [ι, huv, hwv]
      rw [← heval]
      exact Ideal.mem_map_of_mem _ hmem
    · have hmem : MvPolynomial.X v * MvPolynomial.X z ∈ bookkeepingEdgeIdeal k G :=
        Ideal.mem_sup_left (mul_X_mem_edgeIdeal_of_adj k hvz)
      have heval : evalVarOne k v (MvPolynomial.X v * MvPolynomial.X z) =
          MvPolynomial.X (ι ⟨z, hzv⟩) := by
        simp [ι, hzv]
      rw [← heval]
      exact Ideal.mem_map_of_mem _ hmem

/-- **Lemma 3.2 (``)**: A finite simple graph `G` is a nearly complete
intersection graph (`IsNCIEdgeIdeal k G`) if and only if `G` is not a disjoint union of edges and
singletons and every vertex inversion `vertexInversion G v` is a disjoint union of edges and
singletons (`IsInversionNCI G`). -/
theorem isNCIEdgeIdeal_iff_isInversionNCI {k : Type*} [Field k] {V : Type*}
    [Finite V] [DecidableEq V] (G : SimpleGraph V) :
    IsNCIEdgeIdeal k G ↔ IsInversionNCI G := by
  refine ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩
  · obtain ⟨_, hdeg, hnot_ci, hinv_ci⟩ := hG
    have hne : ∀ z : V, (G.neighborSet z).Nonempty :=
      (isGeneratedInDegreeAtLeastTwo_bookkeepingEdgeIdeal_iff k G).mp hdeg
    refine ⟨fun hdisj ↦
        hnot_ci ((isCompleteIntersectionIdeal_bookkeepingEdgeIdeal_iff G).mpr hdisj),
      fun v ↦ ?_⟩
    have hv_supp : v ∈ idealVariableSupport (bookkeepingEdgeIdeal k G) := by
      rw [idealVariableSupport_bookkeepingEdgeIdeal]
      exact Set.mem_univ v
    have hci_v := hinv_ci v hv_supp
    rw [idealSetVarOne_bookkeepingEdgeIdeal_eq k G hne v] at hci_v
    exact (isCompleteIntersectionIdeal_embeddedEdgeSingletonIdeal_iff
      (Function.Embedding.subtype (fun w : V ↦ w ≠ v))
      (vertexInversion G v) {x : {w : V // w ≠ v} | G.Adj v x.1}
      (fun x hx ↦ neighborSet_vertexInversion_eq_empty_of_adj hx)).mp hci_v
  · have hne : ∀ z : V, (G.neighborSet z).Nonempty := fun z ↦ hG.nonempty_neighborSet z
    refine ⟨isSquarefreeMonomialIdeal_bookkeepingEdgeIdeal k G,
      (isGeneratedInDegreeAtLeastTwo_bookkeepingEdgeIdeal_iff k G).mpr hne,
      fun hci ↦ hG.1 ((isCompleteIntersectionIdeal_bookkeepingEdgeIdeal_iff G).mp hci),
      fun v _ ↦ ?_⟩
    rw [idealSetVarOne_bookkeepingEdgeIdeal_eq k G hne v]
    exact (isCompleteIntersectionIdeal_embeddedEdgeSingletonIdeal_iff
      (Function.Embedding.subtype (fun w : V ↦ w ≠ v))
      (vertexInversion G v) {x : {w : V // w ≠ v} | G.Adj v x.1}
      (fun x hx ↦ neighborSet_vertexInversion_eq_empty_of_adj hx)).mpr (hG.2 v)

end GraphIdealBridge

/-! ### 3. Corollaries, Bounds, Main Classification Theorem, and Examples -/

section ClassificationAndExamples

/-- **Corollary 3.3**: Every nearly complete intersection graph is connected. -/
theorem IsNCIEdgeIdeal.connected {k : Type*} [Field k] {V : Type*}
    [Finite V] [DecidableEq V] {G : SimpleGraph V} (hG : IsNCIEdgeIdeal k G) :
    G.Connected :=
  ((isNCIEdgeIdeal_iff_isInversionNCI G).mp hG).connected

/-- **Proposition 3.5**: Any complete graph on more than two vertices is a nearly complete
intersection graph. -/
theorem isNCIEdgeIdeal_top (k : Type*) [Field k] {V : Type*}
    [Finite V] [DecidableEq V] (hcard : 2 < Nat.card V) :
    IsNCIEdgeIdeal k (⊤ : SimpleGraph V) := by
  cases nonempty_fintype V
  exact (isNCIEdgeIdeal_iff_isInversionNCI (⊤ : SimpleGraph V)).mpr
    (isInversionNCI_top (by simpa [Nat.card_eq_fintype_card] using hcard))

/-- **Proposition 3.6 (1) (``)**: No graph on at most `2` vertices is a nearly
complete intersection graph. -/
theorem not_isNCIEdgeIdeal_of_card_le_two (k : Type*) [Field k] {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hcard : Fintype.card V ≤ 2) :
    ¬ IsNCIEdgeIdeal k G := by
  rw [isNCIEdgeIdeal_iff_isInversionNCI]
  exact not_isInversionNCI_of_card_le_two hcard

/-- **Proposition 3.6 (2) (``)**: Every connected graph on `3` or `4` vertices
is a nearly complete intersection graph. -/
theorem isNCIEdgeIdeal_of_card_eq_three_or_four (k : Type*) [Field k] {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : Fintype.card V = 3 ∨ Fintype.card V = 4) :
    IsNCIEdgeIdeal k G :=
  (isNCIEdgeIdeal_iff_isInversionNCI G).mpr (isInversionNCI_of_card_eq_three_or_four hconn hcard)

/-- **Theorem 3.7 (``)**: Let `G` be a connected finite simple graph with
`|V(G)| ≥ 5`. Then `G` is not a nearly complete intersection graph if and only if there exist
vertices `v₁, v₂, v₃, v₄, v₅ ∈ V(G)` such that:
1. `v₁` is a leaf in `G[v₁, v₂, v₃, v₄, v₅]`, and
2. `P₅` or the fork tree `T` (`nciForkTree`) is a spanning tree of `G[v₁, v₂, v₃, v₄, v₅]` in
   which the neighbor of `v₁` has degree `2` in the spanning tree. -/
theorem not_isNCIEdgeIdeal_iff (k : Type*) [Field k] {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 5 ≤ Fintype.card V) :
    ¬ IsNCIEdgeIdeal k G ↔ ∃ v₁ v₂ v₃ v₄ v₅ : V, HasObstructionTuple G v₁ v₂ v₃ v₄ v₅ := by
  rw [isNCIEdgeIdeal_iff_isInversionNCI]
  exact not_isInversionNCI_iff hG hcard

/-- **Example 2.4**: The edge ideal `(ab, ac, bc)` of the triangle `K₃` (`⊤ : SimpleGraph (Fin 3)`)
over any field `k` is a nearly complete intersection ideal. -/
theorem isNearlyCompleteIntersectionIdeal_triangleEdgeIdeal (k : Type*) [Field k] :
    IsNearlyCompleteIntersectionIdeal (bookkeepingEdgeIdeal k (⊤ : SimpleGraph (Fin 3))) :=
  isNCIEdgeIdeal_top k (by simp)

/-- **Example 2.5**: The four-vertex graph on `Fin 4` consisting of a triangle `{0, 1, 2}` and an
isolated vertex `3` has bookkeeping edge ideal `(ab, ac, bc, d)`, which is not generated in
degree at least two and therefore is not an NCI ideal. -/
def trianglePlusSingletonGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i ≠ 3 ∧ j ≠ 3
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl

/-- The bookkeeping edge ideal of `trianglePlusSingletonGraph` is not generated in degree `≥ 2`. -/
theorem not_isGeneratedInDegreeAtLeastTwo_trianglePlusSingleton (k : Type*) [Field k] :
    ¬ IsGeneratedInDegreeAtLeastTwo (bookkeepingEdgeIdeal k trianglePlusSingletonGraph) := by
  rw [isGeneratedInDegreeAtLeastTwo_bookkeepingEdgeIdeal_iff]
  push Not
  refine ⟨3, ?_⟩
  ext x
  simp [trianglePlusSingletonGraph]

/-- **Example 3.4 (non-NCI 7-vertex graph)**: `sevenVertexExampleGraph` is not an NCI graph. -/
theorem not_isNCIEdgeIdeal_sevenVertexExampleGraph (k : Type*) [Field k] :
    ¬ IsNCIEdgeIdeal k sevenVertexExampleGraph := by
  rw [isNCIEdgeIdeal_iff_isInversionNCI]
  exact not_isInversionNCI_sevenVertexExampleGraph

/-- **Example 3.4 (paths)**: The path graph `pathGraph n` is an NCI graph if and only if
`n = 3` or `n = 4`. -/
theorem isNCIEdgeIdeal_pathGraph_iff (k : Type*) [Field k] {n : ℕ} :
    IsNCIEdgeIdeal k (pathGraph n) ↔ n = 3 ∨ n = 4 := by
  rw [isNCIEdgeIdeal_iff_isInversionNCI]
  exact isInversionNCI_pathGraph_iff

/-- **Example 3.4 (cycles)**: The cycle graph `cycleGraph n` is an NCI graph if and only if
`n = 3`, `n = 4`, or `n = 5`. -/
theorem isNCIEdgeIdeal_cycleGraph_iff (k : Type*) [Field k] {n : ℕ} :
    IsNCIEdgeIdeal k (cycleGraph n) ↔ n = 3 ∨ n = 4 ∨ n = 5 := by
  rw [isNCIEdgeIdeal_iff_isInversionNCI]
  exact isInversionNCI_cycleGraph_iff

/-- **Example 3.4 (stars)**: Every star graph `starGraph r` on a finite vertex type with more
than two vertices is an NCI graph. -/
theorem isNCIEdgeIdeal_starGraph (k : Type*) [Field k] {V : Type*}
    [Fintype V] [DecidableEq V] (r : V) (hcard : 2 < Fintype.card V) :
    IsNCIEdgeIdeal k (starGraph r) :=
  (isNCIEdgeIdeal_iff_isInversionNCI (starGraph r)).mpr (isInversionNCI_starGraph r hcard)

/-- **Example 3.8 (Hypergraph edge ideal)**: The squarefree monomial ideal associated to a
collection `E : Set (Finset V)` of finite hyperedges on `V`, generated by `∏ v ∈ e, X v` for
`e ∈ E`. -/
noncomputable def hypergraphEdgeIdeal (k : Type*) [CommSemiring k] {V : Type*}
    (E : Set (Finset V)) : Ideal (MvPolynomial V k) :=
  Ideal.span ((fun e : Finset V ↦ ∏ v ∈ e, MvPolynomial.X v) '' E)

/-- The ordered list of 8 hyperedges of the 7-vertex hypergraph `G` in Example 3.8 on `Fin 7`
(`0=a, 1=b, 2=c, 3=d, 4=e, 5=f, 6=g`), yielding `I(G) = (abc, def, ag, bg, cg, dg, eg, fg)`. -/
def exampleHypergraphEdgeList : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {3, 4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

/-- The ideal `I(G) = (abc, def, ag, bg, cg, dg, eg, fg) ⊆ k[a,b,c,d,e,f,g]` of Example 3.8. -/
noncomputable def exampleHypergraphIdeal (k : Type*) [CommSemiring k] :
    Ideal (MvPolynomial (Fin 7) k) :=
  hypergraphEdgeIdeal k {e : Finset (Fin 7) | e ∈ exampleHypergraphEdgeList}

private noncomputable def finsetExponent {V : Type*} (e : Finset V) : V →₀ ℕ :=
  ∑ v ∈ e, Finsupp.single v 1

private lemma prod_X_eq_monomial_finsetExponent (k : Type*) [CommSemiring k] {V : Type*}
    (e : Finset V) :
    (∏ v ∈ e, (MvPolynomial.X v : MvPolynomial V k)) =
      MvPolynomial.monomial (finsetExponent e) (1 : k) := by
  classical
  induction e using Finset.induction_on with
  | empty => simp [finsetExponent]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, finsetExponent, finsetExponent, Finset.sum_insert ha,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma finsetExponent_apply {V : Type*} [DecidableEq V] (e : Finset V) (v : V) :
    finsetExponent e v = if v ∈ e then 1 else 0 := by
  induction e using Finset.induction_on with
  | empty => simp [finsetExponent]
  | insert a s ha ih =>
    simp only [finsetExponent, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert]
    rw [← finsetExponent, ih]
    by_cases hva : a = v
    · subst hva
      simp [ha]
    · simp [hva, Ne.symm hva]

private lemma finsetExponent_support {V : Type*} (e : Finset V) :
    (finsetExponent e).support = e := by
  classical
  ext v
  simp [finsetExponent_apply]

private lemma finsetExponent_degree {V : Type*} (e : Finset V) :
    (finsetExponent e).degree = e.card := by
  classical
  simp [finsetExponent, map_sum, Finsupp.degree_single]

private lemma evalVarOne_prod_X (k : Type*) [CommSemiring k] {V : Type*} [DecidableEq V]
    (x : V) (e : Finset V) :
    evalVarOne k x (∏ v ∈ e, (MvPolynomial.X v : MvPolynomial V k)) =
      MvPolynomial.monomial (finsetExponent (e.erase x)) (1 : k) := by
  rw [prod_X_eq_monomial_finsetExponent, evalVarOne_monomial]
  congr 2
  ext v
  simp only [Finsupp.erase_apply]
  by_cases hvx : v = x
  · subst hvx
    simp [finsetExponent_apply]
  · simp [hvx, finsetExponent_apply]

private lemma finsetExponent_sdiff_add {V : Type*} [DecidableEq V] {g e : Finset V}
    (hge : g ⊆ e) :
    finsetExponent (e \ g) + finsetExponent g = finsetExponent e := by
  ext v
  simp only [Finsupp.add_apply, finsetExponent_apply, Finset.mem_sdiff]
  by_cases hvg : v ∈ g
  · simp [hvg, hge hvg]
  · simp [hvg]

private lemma isCompleteIntersectionIdeal_monomialList_of_pairwise_disjoint {k : Type*} [Field k]
    {V : Type*} (ms : List (V →₀ ℕ)) (hne0 : ∀ e ∈ ms, e ≠ 0)
    (hdisj : ms.Pairwise fun m₁ m₂ ↦ Disjoint (m₁.support : Set V) (m₂.support : Set V)) :
    IsCompleteIntersectionIdeal (monomialIdealOfList k ms) := by
  classical
  let rs : List (MvPolynomial V k) := ms.map fun e ↦ MvPolynomial.monomial e (1 : k)
  have hweak : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial V k) rs := by
    refine ⟨fun i hi ↦ ?_⟩
    have hi' : i < ms.length := by simpa [rs] using hi
    have htake : Ideal.ofList (rs.take i) • (⊤ : Submodule (MvPolynomial V k) (MvPolynomial V k)) =
        monomialIdealOfList k (ms.take i) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, monomialIdealOfList_def, List.map_take]
    rw [htake]
    have hget : rs[i] = MvPolynomial.monomial ms[i] (1 : k) := by simp [rs]
    rw [hget]
    refine isSMulRegular_quotient_monomial_of_disjoint_support (k := k) (ms.take i) ms[i] ?_
    rw [monomialListSupport_def, Set.disjoint_iUnion₂_right]
    intro e he
    have hpair_get := List.pairwise_iff_getElem.mp hdisj
    obtain ⟨j, hj, he_eq⟩ := List.getElem_of_mem he
    have hj_lt : j < (ms.take i).length := hj
    rw [← he_eq, List.getElem_take]
    have hji : j < i := Nat.lt_of_lt_of_le hj_lt (List.length_take_le i ms)
    exact (hpair_get j i (Nat.lt_trans hji hi') hi' hji).symm
  have hne_top : (⊤ : Submodule (MvPolynomial V k) (MvPolynomial V k)) ≠
      Ideal.ofList rs • (⊤ : Submodule (MvPolynomial V k) (MvPolynomial V k)) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    have hle_ker : Ideal.ofList rs ≤
        RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := V)) := by
      rw [Ideal.ofList, Ideal.span_le]
      intro r hr
      change r ∈ rs at hr
      rw [List.mem_map] at hr
      obtain ⟨e, he, rfl⟩ := hr
      rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.constantCoeff_monomial]
      simp [hne0 e he]
    exact (ne_top_of_le_ne_top (RingHom.ker_ne_top MvPolynomial.constantCoeff) hle_ker).symm
  exact ⟨rs, ⟨hweak, hne_top⟩, rfl⟩

private def exampleHypergraphEdgeLists : List (List (Fin 7)) :=
  [[0, 1, 2], [3, 4, 5], [0, 6], [1, 6], [2, 6], [3, 6], [4, 6], [5, 6]]

private lemma exampleHypergraphEdgeList_eq_map :
    exampleHypergraphEdgeList = exampleHypergraphEdgeLists.map List.toFinset := by
  decide

private def exampleHypergraphReducedLists : Fin 7 → List (List (Fin 7))
  | 0 => [[6], [1, 2], [3, 4, 5]]
  | 1 => [[6], [0, 2], [3, 4, 5]]
  | 2 => [[6], [0, 1], [3, 4, 5]]
  | 3 => [[6], [0, 1, 2], [4, 5]]
  | 4 => [[6], [0, 1, 2], [3, 5]]
  | 5 => [[6], [0, 1, 2], [3, 4]]
  | 6 => [[0], [1], [2], [3], [4], [5]]

private lemma idealSetVarOne_exampleHypergraphIdeal_ci (k : Type*) [Field k] (x : Fin 7) :
    IsCompleteIntersectionIdeal (idealSetVarOne k (exampleHypergraphIdeal k) x) := by
  let gs := (exampleHypergraphReducedLists x).map List.toFinset
  let ms := gs.map finsetExponent
  have heq : idealSetVarOne k (exampleHypergraphIdeal k) x = monomialIdealOfList k ms := by
    rw [idealSetVarOne_def, exampleHypergraphIdeal, hypergraphEdgeIdeal,
      exampleHypergraphEdgeList_eq_map]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨e, he, rfl⟩
      rw [Set.mem_ofPred_eq, List.mem_map] at he
      obtain ⟨l, hl, rfl⟩ := he
      simp only [SetLike.mem_coe, Ideal.mem_comap, evalVarOne_prod_X]
      have hcover : ∀ y : Fin 7, ∀ l' ∈ exampleHypergraphEdgeLists,
          ∃ g ∈ exampleHypergraphReducedLists y, ∀ z ∈ g, z ∈ l' ∧ z ≠ y := by decide
      obtain ⟨g, hg_mem, hg_sub⟩ := hcover x l hl
      have hsub : g.toFinset ⊆ l.toFinset.erase x := by
        intro z hz
        rw [List.mem_toFinset] at hz
        rw [Finset.mem_erase, List.mem_toFinset]
        exact ⟨(hg_sub z hz).2, (hg_sub z hz).1⟩
      have hdecomp : MvPolynomial.monomial (finsetExponent (l.toFinset.erase x)) (1 : k) =
          MvPolynomial.monomial (finsetExponent ((l.toFinset.erase x) \ g.toFinset)) (1 : k) *
            MvPolynomial.monomial (finsetExponent g.toFinset) (1 : k) := by
        rw [MvPolynomial.monomial_mul_monomial, mul_one, finsetExponent_sdiff_add hsub]
      rw [hdecomp]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      change MvPolynomial.monomial (finsetExponent g.toFinset) (1 : k) ∈ ms.map _
      exact List.mem_map.mpr
        ⟨finsetExponent g.toFinset,
          List.mem_map.mpr ⟨g.toFinset, List.mem_map.mpr ⟨g, hg_mem, rfl⟩, rfl⟩, rfl⟩
    · rw [monomialIdealOfList_def, Ideal.ofList, Ideal.span_le]
      intro r hr
      change r ∈ ms.map _ at hr
      rw [List.mem_map] at hr
      obtain ⟨m, hm, rfl⟩ := hr
      rw [List.mem_map] at hm
      obtain ⟨e', he', rfl⟩ := hm
      rw [List.mem_map] at he'
      obtain ⟨g, hg, rfl⟩ := he'
      have hrealize : ∀ y : Fin 7, ∀ g' ∈ exampleHypergraphReducedLists y,
          ∃ l ∈ exampleHypergraphEdgeLists, ∀ z : Fin 7, (z ∈ l ∧ z ≠ y) ↔ z ∈ g' := by decide
      obtain ⟨l, hl_mem, hmem_iff⟩ := hrealize x g hg
      have he_erase : l.toFinset.erase x = g.toFinset := by
        ext z
        simp only [Finset.mem_erase, List.mem_toFinset]
        exact ⟨fun ⟨h1, h2⟩ ↦ (hmem_iff z).mp ⟨h2, h1⟩,
          fun hz ↦ ⟨((hmem_iff z).mpr hz).2, ((hmem_iff z).mpr hz).1⟩⟩
      have hmem : MvPolynomial.monomial (finsetExponent (l.toFinset.erase x)) (1 : k) ∈
          Ideal.map (evalVarOne k x)
            (Ideal.span ((fun e : Finset (Fin 7) ↦ ∏ v ∈ e, MvPolynomial.X v) ''
              {e : Finset (Fin 7) | e ∈ exampleHypergraphEdgeLists.map List.toFinset})) := by
        rw [← evalVarOne_prod_X]
        exact Ideal.mem_map_of_mem (evalVarOne k x)
          (Ideal.subset_span ⟨l.toFinset, List.mem_map.mpr ⟨l, hl_mem, rfl⟩, rfl⟩)
      rwa [he_erase] at hmem
  rw [heq]
  refine isCompleteIntersectionIdeal_monomialList_of_pairwise_disjoint ms ?_ ?_
  · intro m hm
    rw [List.mem_map] at hm
    obtain ⟨e', he', rfl⟩ := hm
    rw [List.mem_map] at he'
    obtain ⟨g, hg, rfl⟩ := he'
    have hne : ∀ y : Fin 7, ∀ g' ∈ exampleHypergraphReducedLists y, ∃ v, v ∈ g' := by decide
    obtain ⟨v, hv⟩ := hne x g hg
    intro h0
    have hv0 : finsetExponent g.toFinset v = (0 : Fin 7 →₀ ℕ) v :=
      congrFun (congrArg DFunLike.coe h0) v
    simp [finsetExponent_apply, hv] at hv0
  · refine List.pairwise_map.mpr (List.pairwise_map.mpr ?_)
    have hdisj : ∀ y : Fin 7,
        (exampleHypergraphReducedLists y).Pairwise fun g₁ g₂ ↦ ∀ z ∈ g₁, z ∉ g₂ := by
      intro y; fin_cases y <;> decide
    exact (hdisj x).imp fun hd ↦ by
      rw [finsetExponent_support, finsetExponent_support, Finset.disjoint_coe,
        Finset.disjoint_left]
      intro z hz1 hz2
      rw [List.mem_toFinset] at hz1 hz2
      exact hd z hz1 hz2

private lemma not_isCompleteIntersectionIdeal_exampleHypergraphIdeal (k : Type*) [Field k] :
    ¬ IsCompleteIntersectionIdeal (exampleHypergraphIdeal k) := by
  intro hci
  obtain ⟨rs, hreg, hrs⟩ := hci
  let ms := (exampleHypergraphEdgeLists.map List.toFinset).map finsetExponent
  have hideal : exampleHypergraphIdeal k = monomialIdealOfList k ms := by
    rw [exampleHypergraphIdeal, hypergraphEdgeIdeal, exampleHypergraphEdgeList_eq_map,
      monomialIdealOfList_def, Ideal.ofList]
    congr 1
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, ms, List.mem_map,
      prod_X_eq_monomial_finsetExponent]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨finsetExponent l.toFinset, ⟨l.toFinset, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨e, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨l.toFinset, ⟨l, hl, rfl⟩, rfl⟩
  have hne0 : ∀ m ∈ ms, m ≠ 0 := by
    intro m hm
    rw [List.mem_map] at hm
    obtain ⟨e, he, rfl⟩ := hm
    rw [List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    have hne : ∀ l' ∈ exampleHypergraphEdgeLists, ∃ v, v ∈ l' := by decide
    obtain ⟨v, hv⟩ := hne l hl
    intro h0
    have hv0 : finsetExponent l.toFinset v = (0 : Fin 7 →₀ ℕ) v :=
      congrFun (congrArg DFunLike.coe h0) v
    simp [finsetExponent_apply, hv] at hv0
  have hincomp : ms.Pairwise fun m₁ m₂ ↦ ¬ m₁ ≤ m₂ ∧ ¬ m₂ ≤ m₁ := by
    refine List.pairwise_map.mpr (List.pairwise_map.mpr ?_)
    have hp : exampleHypergraphEdgeLists.Pairwise fun l₁ l₂ ↦
        (∃ z ∈ l₁, z ∉ l₂) ∧ (∃ z ∈ l₂, z ∉ l₁) := by decide
    exact hp.imp fun ⟨⟨z₁, hz1a, hz1b⟩, ⟨z₂, hz2a, hz2b⟩⟩ ↦
      ⟨fun hle ↦ by
        have h1 : finsetExponent _ z₁ ≤ finsetExponent _ z₁ := hle z₁
        simp only [finsetExponent_apply, List.mem_toFinset, hz1a, hz1b, ↓reduceIte] at h1
        omega,
       fun hle ↦ by
        have h1 : finsetExponent _ z₂ ≤ finsetExponent _ z₂ := hle z₂
        simp only [finsetExponent_apply, List.mem_toFinset, hz2a, hz2b, ↓reduceIte] at h1
        omega⟩
  have hlen : rs.length = 8 :=
    (length_eq_of_isRegular_monomialIdealOfList ms hne0 hincomp hreg (hrs.trans hideal)).trans
      (by decide)
  let 𝔪 : Ideal (MvPolynomial (Fin 7) k) :=
    Ideal.span ((MvPolynomial.X : Fin 7 → MvPolynomial (Fin 7) k) '' Set.univ)
  have h𝔪_prime : 𝔪.IsPrime := by
    dsimp [𝔪]
    rw [MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
    exact RingHom.ker_isPrime _
  have hrs_le : Ideal.ofList rs ≤ 𝔪 := by
    rw [hrs, exampleHypergraphIdeal, hypergraphEdgeIdeal, exampleHypergraphEdgeList_eq_map,
      Ideal.span_le]
    rintro _ ⟨e, he, rfl⟩
    rw [Set.mem_ofPred_eq, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    dsimp only
    have hne : ∀ l' ∈ exampleHypergraphEdgeLists, ∃ v, v ∈ l' := by decide
    obtain ⟨v, hv⟩ := hne l hl
    have hv' : v ∈ l.toFinset := List.mem_toFinset.mpr hv
    rw [← Finset.mul_prod_erase _ _ hv']
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, Set.mem_univ v, rfl⟩)
  have hdepth : (rs.length : ℕ∞) ≤ 𝔪.height := by
    have h1 : (rs.length : ℕ∞) ≤
        𝔪.depth (ModuleCat.of (MvPolynomial (Fin 7) k) (MvPolynomial (Fin 7) k)) := by
      rw [Ideal.depth_eq_sSup_length_isWeaklyRegular]
      exact le_sSup ⟨rs, hreg.toIsWeaklyRegular, fun r hr ↦ hrs_le (Ideal.subset_span hr), rfl⟩
    have hann : Module.annihilator (MvPolynomial (Fin 7) k) (MvPolynomial (Fin 7) k) ≤ 𝔪 := by
      intro x hx
      rw [Module.mem_annihilator] at hx
      have h1 := hx 1
      rw [smul_eq_mul, mul_one] at h1
      subst h1
      exact 𝔪.zero_mem
    exact h1.trans (Ideal.depth_le_height 𝔪 _ 𝔪 le_rfl hann)
  have hheight : 𝔪.height ≤ (7 : ℕ∞) := by
    refine (Ideal.height_le_spanRank_toENat 𝔪 h𝔪_prime.ne_top).trans ?_
    have henc : ((MvPolynomial.X : Fin 7 → MvPolynomial (Fin 7) k) '' Set.univ).encard ≤
        (7 : ℕ∞) :=
      (Set.encard_image_le _ _).trans (by simp)
    have hspan_le : 𝔪.spanRank.toENat ≤
        (((MvPolynomial.X : Fin 7 → MvPolynomial (Fin 7) k) '' Set.univ).encard) :=
      OrderHomClass.mono Cardinal.toENat (Submodule.spanRank_span_le_card _)
    exact hspan_le.trans henc
  have hcontra : (8 : ℕ∞) ≤ 7 := by
    have h1 := hdepth.trans hheight
    rw [hlen] at h1
    exact_mod_cast h1
  exact absurd hcontra (by decide)

/-- **Example 3.8**: The ideal `I(G) = (abc, def, ag, bg, cg, dg, eg, fg) ⊆ k[a,b,c,d,e,f,g]` of
the 7-vertex hypergraph `G` is a nearly complete intersection ideal over any field `k`. -/
theorem isNearlyCompleteIntersectionIdeal_exampleHypergraphIdeal (k : Type*) [Field k] :
    IsNearlyCompleteIntersectionIdeal (exampleHypergraphIdeal k) := by
  have hsq : exampleHypergraphIdeal k =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        {e : Finset (Fin 7) | e ∈ exampleHypergraphEdgeList}) := by
    rw [exampleHypergraphIdeal, hypergraphEdgeIdeal]
    simp_rw [← MvPolynomial.squarefreeMonomial_def]
  refine ⟨hsq ▸ MvPolynomial.isSquarefreeMonomialIdeal_span_image _,
    ?_, not_isCompleteIntersectionIdeal_exampleHypergraphIdeal k,
    fun x _ ↦ idealSetVarOne_exampleHypergraphIdeal_ci k x⟩
  · have heq : exampleHypergraphIdeal k =
        Ideal.span ((fun e ↦ MvPolynomial.monomial e (1 : k)) ''
          (finsetExponent '' {e : Finset (Fin 7) | e ∈ exampleHypergraphEdgeList})) := by
      rw [exampleHypergraphIdeal, hypergraphEdgeIdeal, ← Set.image_image]
      congr 1
      ext p
      simp [prod_X_eq_monomial_finsetExponent]
    rw [heq]
    refine isGeneratedInDegreeAtLeastTwo_span_monomial ?_
    rintro _ ⟨e, he, rfl⟩
    rw [finsetExponent_degree]
    rw [Set.mem_ofPred_eq, exampleHypergraphEdgeList_eq_map, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    have hdeg : ∀ l' ∈ exampleHypergraphEdgeLists, l'.Nodup ∧ 2 ≤ l'.length := by decide
    rw [List.toFinset_card_of_nodup (hdeg l hl).1]
    exact (hdeg l hl).2

end ClassificationAndExamples

end Papers.arxiv_2101_07901

end
