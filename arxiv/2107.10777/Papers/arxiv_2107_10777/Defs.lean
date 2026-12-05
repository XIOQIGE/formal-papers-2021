module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Towards a Practical,
   Budget-Oblivious Algorithm for the Adwords Problem under Small Bids", arXiv:2107.10777,
   https://arxiv.org/abs/2107.10777, DOI: https://doi.org/10.1007/s00453-026-01369-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Online.BipartiteMatching
public import Papers.arxiv_2107_10777.ProbabilityTools

/-!
# Tie-Broken Selection, Discrete Measurability, and Online Bipartite Matching (`OBM`)

Paper-local aliases and theorem recalls for deterministic tie-breaking combinators,
discrete-state measurability lemmas, and Online Bipartite Matching (`OBM`) competitive-ratio
interfaces (`arXiv:2107.10777`), backed by `PaperLib.Optimization.Online.BipartiteMatching`:

1. **Deterministic tie-broken selection**: `canonicalTie` and `chooseBest`, with characterization,
   congruence, and subset-stability lemmas.
2. **Discrete-state measurability**: `IsDiscreteMeasurable`, closed under constants,
   post-composition, products, dependent transitions, finite folds, `chooseBest`, real evaluation,
   and `rankMeasure` Bochner integrability.
3. **Online Bipartite Matching (`OBM`), `SimpleGraph` bridges, and competitive ratio**:
   `IsBipartiteMatching`, `HasPerfectMatching`, `bipartiteSimpleGraph`,
   `bipartiteMatchingSubgraph`, `isBipartiteMatching_iff_subgraph_isMatching`,
   `hasPerfectMatching_iff_exists_isPerfectMatching`, `IsOnlineOBMAlg`, and `obmCompetitiveRatio`,
   with nonnegativity and finite-domain attainment.

## Main declarations

- `canonicalTie`, `injective_canonicalTie`, `chooseBest`, `chooseBest_eq_some_iff`,
  `chooseBest_eq_some_of_forall_lt`, `chooseBest_subset_eq_some`.
- `IsDiscreteMeasurable`, `IsDiscreteMeasurable.chooseBest`,
  `IsDiscreteMeasurable.measurable_real`, `IsDiscreteMeasurable.integrable_rankMeasure`.
- `IsBipartiteMatching`, `HasPerfectMatching`, `bipartiteSimpleGraph`,
  `bipartiteSimpleGraph_isBipartiteWith`, `bipartiteMatchingSubgraph`,
  `isBipartiteMatching_iff_subgraph_isMatching`,
  `hasPerfectMatching_iff_exists_isPerfectMatching`.
- `IsOnlineOBMAlg`, `obmRatioSet`, `obmCompetitiveRatio`, `le_obmCompetitiveRatio_iff`,
  `exists_eq_obmCompetitiveRatio`.

## Source correspondence

- `\label{sec.prelim}` (`Prelim.tex`, lines 6–10): `IsBipartiteMatching`, `HasPerfectMatching`,
  `bipartiteSimpleGraph`, `bipartiteMatchingSubgraph`,
  `isBipartiteMatching_iff_subgraph_isMatching`,
  `hasPerfectMatching_iff_exists_isPerfectMatching`, `IsOnlineOBMAlg`.
- `\label{sec.competitive}`, `\label{def.ratio}` (`Prelim.tex`, lines 38–50):
  `obmRatioSet`, `obmCompetitiveRatio`, `le_obmCompetitiveRatio_iff`,
  `exists_eq_obmCompetitiveRatio`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open PaperLib MeasureTheory ProbabilityTheory Set Finset

/-! ### Canonical Index and Deterministic Tie-Broken Selection -/

/-- Canonical numeric tie-breaking index `(Fintype.equivFin A a).val` on a finite type `A`. -/
public abbrev canonicalTie (A : Type*) [Fintype A] (a : A) : ℕ :=
  Optimization.Online.canonicalTie A a

/-- Definitional unfolding of `canonicalTie`. -/
theorem canonicalTie_def (A : Type*) [Fintype A] (a : A) :
    canonicalTie A a = (Fintype.equivFin A a).val :=
  Optimization.Online.canonicalTie_def A a

/-- The canonical tie-breaking index `canonicalTie A` is injective. -/
theorem injective_canonicalTie (A : Type*) [Fintype A] : Function.Injective (canonicalTie A) :=
  Optimization.Online.injective_canonicalTie A

section ChooseBest

variable {A : Type*} [Fintype A]

/-- Selects the candidate in `avail` maximizing `score`, breaking score ties by minimizing `tie`
(and any remaining ties by `canonicalTie A`), or returns `none` when `avail` has no elements. -/
public abbrev chooseBest (tie : A → ℕ) (avail : Set A) (score : A → ℝ) : Option A :=
  Optimization.Online.chooseBest tie avail score

/-- Definitional unfolding of `chooseBest`. -/
theorem chooseBest_def (tie : A → ℕ) (avail : Set A) (score : A → ℝ) :
    chooseBest tie avail score =
      let P : A → Prop := fun j ↦ j ∈ avail ∧ ∀ k ∈ avail, score k ≤ score j ∧
        (score k = score j → tie j ≤ tie k ∧ (tie k = tie j → canonicalTie A j ≤ canonicalTie A k))
      @dite (Option A) (∃ j : A, P j) (Classical.propDecidable _)
        (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) :=
  Optimization.Online.chooseBest_def tie avail score

/-- `chooseBest tie avail score` returns `none` if and only if no candidate belongs to `avail`. -/
theorem chooseBest_eq_none_iff {tie : A → ℕ} {avail : Set A} {score : A → ℝ} :
    chooseBest tie avail score = none ↔ ∀ a : A, a ∉ avail :=
  Optimization.Online.chooseBest_eq_none_iff

/-- Selecting from the empty available set returns `none`. -/
theorem chooseBest_empty (tie : A → ℕ) (score : A → ℝ) :
    chooseBest tie (∅ : Set A) score = none :=
  Optimization.Online.chooseBest_empty tie score

/-- `(chooseBest tie avail score).isSome` holds if and only if `avail` is nonempty. -/
theorem isSome_chooseBest_iff {tie : A → ℕ} {avail : Set A} {score : A → ℝ} :
    (chooseBest tie avail score).isSome ↔ ∃ a : A, a ∈ avail :=
  Optimization.Online.isSome_chooseBest_iff

/-- Under an injective tie-breaking index `tie`, `chooseBest tie avail score = some j` holds iff
`j ∈ avail` maximizes `score` on `avail` and minimizes `tie` among maximizers. -/
theorem chooseBest_eq_some_iff {tie : A → ℕ} (htie : Function.Injective tie) {avail : Set A}
    {score : A → ℝ} {j : A} :
    chooseBest tie avail score = some j ↔
      j ∈ avail ∧ ∀ k ∈ avail, score k < score j ∨ (score k = score j ∧ tie j ≤ tie k) :=
  Optimization.Online.chooseBest_eq_some_iff htie

/-- Any candidate returned by `chooseBest` belongs to `avail`. -/
theorem mem_of_chooseBest_eq_some {tie : A → ℕ} {avail : Set A} {score : A → ℝ} {j : A}
    (h : chooseBest tie avail score = some j) : j ∈ avail :=
  Optimization.Online.mem_of_chooseBest_eq_some h

/-- Any candidate returned by `chooseBest` achieves at least the score of every `k ∈ avail`. -/
theorem score_le_of_chooseBest_eq_some {tie : A → ℕ} {avail : Set A} {score : A → ℝ} {j k : A}
    (h : chooseBest tie avail score = some j) (hk : k ∈ avail) : score k ≤ score j :=
  Optimization.Online.score_le_of_chooseBest_eq_some h hk

/-- If `j ∈ avail` strictly beats every `k ∈ avail` with `k ≠ j`, `chooseBest` returns `some j`. -/
theorem chooseBest_eq_some_of_forall_lt (tie : A → ℕ) {avail : Set A} {score : A → ℝ} {j : A}
    (hj : j ∈ avail) (hlt : ∀ k ∈ avail, k ≠ j → score k < score j) :
    chooseBest tie avail score = some j :=
  Optimization.Online.chooseBest_eq_some_of_forall_lt tie hj hlt

/-- `chooseBest` depends only on membership in `avail` and the values of `score` on `avail`. -/
theorem chooseBest_congr (tie : A → ℕ) {avail₁ avail₂ : Set A} {score₁ score₂ : A → ℝ}
    (havail : ∀ a : A, a ∈ avail₁ ↔ a ∈ avail₂) (hscore : ∀ a ∈ avail₁, score₁ a = score₂ a) :
    chooseBest tie avail₁ score₁ = chooseBest tie avail₂ score₂ :=
  Optimization.Online.chooseBest_congr tie havail hscore

/-- Subset stability of `chooseBest` under an injective tie-breaker `tie`. -/
theorem chooseBest_subset_eq_some {tie : A → ℕ} (htie : Function.Injective tie)
    {avail₁ avail₂ : Set A} {score : A → ℝ} {j : A}
    (hsub : avail₁ ⊆ avail₂) (hbest : chooseBest tie avail₂ score = some j) (hj : j ∈ avail₁) :
    chooseBest tie avail₁ score = some j :=
  Optimization.Online.chooseBest_subset_eq_some htie hsub hbest hj

end ChooseBest

/-! ### Discrete-State Measurability and `rankMeasure` Integrability -/

section DiscreteMeasurable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A map `g : Ω → α` from a measurable space `Ω` into a discrete index type `α` is
discrete-measurable if every fiber `{ω | g ω = a}` is measurable. -/
public abbrev IsDiscreteMeasurable {α : Type*} (g : Ω → α) : Prop :=
  Optimization.Online.IsDiscreteMeasurable g

/-- Equivalence unfolding `IsDiscreteMeasurable`. -/
theorem isDiscreteMeasurable_iff {α : Type*} {g : Ω → α} :
    IsDiscreteMeasurable g ↔ ∀ a : α, MeasurableSet {ω | g ω = a} :=
  Optimization.Online.isDiscreteMeasurable_iff

/-- Any constant map is discrete-measurable. -/
theorem IsDiscreteMeasurable.const {α : Type*} (c : α) :
    IsDiscreteMeasurable (fun _ : Ω ↦ c) :=
  Optimization.Online.IsDiscreteMeasurable.const c

/-- Post-composing a discrete-measurable map into a finite type `α` with any function `f : α → β`
preserves discrete-measurability. -/
theorem IsDiscreteMeasurable.comp {α β : Type*} [Finite α] (f : α → β) {g : Ω → α}
    (hg : IsDiscreteMeasurable g) : IsDiscreteMeasurable (f ∘ g) :=
  Optimization.Online.IsDiscreteMeasurable.comp f hg

/-- Pairing two discrete-measurable maps into a product produces a discrete-measurable map. -/
theorem IsDiscreteMeasurable.prodMk {α β : Type*} {g₁ : Ω → α} {g₂ : Ω → β}
    (hg₁ : IsDiscreteMeasurable g₁) (hg₂ : IsDiscreteMeasurable g₂) :
    IsDiscreteMeasurable (fun ω ↦ (g₁ ω, g₂ ω)) :=
  Optimization.Online.IsDiscreteMeasurable.prodMk hg₁ hg₂

/-- Dependent composition of a discrete-measurable state `g : Ω → α` on a finite type `α` with
a family of discrete-measurable transitions `H : α → Ω → β` is discrete-measurable. -/
theorem IsDiscreteMeasurable.bind {α β : Type*} [Finite α] {g : Ω → α} {H : α → Ω → β}
    (hg : IsDiscreteMeasurable g) (hH : ∀ a : α, IsDiscreteMeasurable (H a)) :
    IsDiscreteMeasurable (fun ω ↦ H (g ω) ω) :=
  Optimization.Online.IsDiscreteMeasurable.bind hg hH

/-- Iterating discrete-measurable step transitions across `Fin n` via `Fin.foldl` on a finite
state type `α` produces a discrete-measurable final state. -/
theorem IsDiscreteMeasurable.finFoldl {α : Type*} [Finite α] (n : ℕ)
    (step : Ω → Fin n → α → α) (s₀ : α)
    (hstep : ∀ (t : Fin n) (s : α), IsDiscreteMeasurable (fun ω ↦ step ω t s)) :
    IsDiscreteMeasurable (fun ω ↦ Fin.foldl n (fun s t ↦ step ω t s) s₀) :=
  Optimization.Online.IsDiscreteMeasurable.finFoldl n step s₀ hstep

/-- Selecting via `chooseBest` from a discrete-measurable state `g : Ω → α` and coordinatewise
measurable real scores `score s · a` yields a discrete-measurable `Option A` outcome. -/
theorem IsDiscreteMeasurable.chooseBest {A α : Type*} [Fintype A] [Finite α]
    (tie : A → ℕ) {g : Ω → α} (hg : IsDiscreteMeasurable g)
    (avail : α → Set A) (score : α → Ω → A → ℝ)
    (hscore : ∀ (s : α) (a : A), Measurable (fun ω ↦ score s ω a)) :
    IsDiscreteMeasurable
      (fun ω ↦ Papers.arxiv_2107_10777.chooseBest tie (avail (g ω)) (score (g ω) ω)) :=
  Optimization.Online.IsDiscreteMeasurable.chooseBest tie hg avail score hscore

/-- Evaluating a finite family of measurable real functions `F : α → Ω → ℝ` along a
discrete-measurable selector `g : Ω → α` yields a measurable real function. -/
theorem IsDiscreteMeasurable.measurable_real {α : Type*} [Finite α] {g : Ω → α}
    (hg : IsDiscreteMeasurable g) {F : α → Ω → ℝ} (hF : ∀ a : α, Measurable (F a)) :
    Measurable (fun ω ↦ F (g ω) ω) :=
  Optimization.Online.IsDiscreteMeasurable.measurable_real hg hF

end DiscreteMeasurable

/-- On `rankMeasure A`, selecting from a finite family of measurable real functions
`F : α → (A → ℝ) → ℝ` via a discrete-measurable selector `g` is Bochner integrable whenever `F` is
uniformly bounded on `(0, 1]^A`. -/
theorem IsDiscreteMeasurable.integrable_rankMeasure {A α : Type*} [Fintype A] [Finite α]
    {g : (A → ℝ) → α} (hg : IsDiscreteMeasurable g) {F : α → (A → ℝ) → ℝ}
    (hF : ∀ a : α, Measurable (F a))
    (hbound : ∃ C : ℝ, ∀ (a : α) (w : A → ℝ),
      (∀ j : A, w j ∈ Set.Ioc (0 : ℝ) 1) → ‖F a w‖ ≤ C) :
    Integrable (fun w ↦ F (g w) w) (rankMeasure A) :=
  hg.integrable_uniformPi hF hbound

/-! ### Online Bipartite Matching (`OBM`), `SimpleGraph` Bridges, and Competitive Ratio -/

section OBMMatching

variable {B S : Type*}

/-- A finite edge set `M : Finset (B × S)` is a bipartite matching in `E : Set (B × S)` if every
edge of `M` belongs to `E` and every left vertex in `B` and right vertex in `S` has degree at most
one in `M`. -/
public abbrev IsBipartiteMatching (E : Set (B × S)) (M : Finset (B × S)) : Prop :=
  Optimization.Online.IsBipartiteMatching E M

/-- Equivalence unfolding `IsBipartiteMatching`. -/
theorem isBipartiteMatching_iff {E : Set (B × S)} {M : Finset (B × S)} :
    IsBipartiteMatching E M ↔
      (∀ e ∈ M, e ∈ E) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) :=
  Optimization.Online.isBipartiteMatching_iff

/-- The empty edge set is a bipartite matching in any graph `E`. -/
theorem isBipartiteMatching_empty (E : Set (B × S)) : IsBipartiteMatching E ∅ :=
  Optimization.Online.isBipartiteMatching_empty E

/-- Monotonicity of `IsBipartiteMatching` in the ambient edge set `E`. -/
theorem IsBipartiteMatching.mono {E₁ E₂ : Set (B × S)} {M : Finset (B × S)}
    (hsub : E₁ ⊆ E₂) (hM : IsBipartiteMatching E₁ M) : IsBipartiteMatching E₂ M :=
  Optimization.Online.IsBipartiteMatching.mono hsub hM

/-- The cardinality of a bipartite matching `M` is at most `Fintype.card B`. -/
theorem IsBipartiteMatching.card_le_card_left [Fintype B] {E : Set (B × S)} {M : Finset (B × S)}
    (hM : IsBipartiteMatching E M) : M.card ≤ Fintype.card B :=
  Optimization.Online.IsBipartiteMatching.card_le_card_left hM

/-- The cardinality of a bipartite matching `M` is at most `Fintype.card S`. -/
theorem IsBipartiteMatching.card_le_card_right [Fintype S] {E : Set (B × S)} {M : Finset (B × S)}
    (hM : IsBipartiteMatching E M) : M.card ≤ Fintype.card S :=
  Optimization.Online.IsBipartiteMatching.card_le_card_right hM

/-- A bipartite graph `E : Set (B × S)` has a perfect matching if there exists `m : B ≃ S` with
`(i, m i) ∈ E` for every `i : B`. -/
public abbrev HasPerfectMatching (E : Set (B × S)) : Prop :=
  Optimization.Online.HasPerfectMatching E

/-- Equivalence unfolding `HasPerfectMatching`. -/
theorem hasPerfectMatching_iff {E : Set (B × S)} :
    HasPerfectMatching E ↔ ∃ m : B ≃ S, ∀ i : B, (i, m i) ∈ E :=
  Optimization.Online.hasPerfectMatching_iff

/-- Canonical `SimpleGraph (B ⊕ S)` associated with a bipartite edge relation `E : Set (B × S)`. -/
public abbrev bipartiteSimpleGraph (E : Set (B × S)) : SimpleGraph (B ⊕ S) :=
  Optimization.Online.bipartiteSimpleGraph E

/-- Adjacency between `Sum.inl i` and `Sum.inr j` in `bipartiteSimpleGraph E`. -/
theorem bipartiteSimpleGraph_adj_inl_inr {E : Set (B × S)} {i : B} {j : S} :
    (bipartiteSimpleGraph E).Adj (.inl i) (.inr j) ↔ (i, j) ∈ E :=
  Optimization.Online.bipartiteSimpleGraph_adj_inl_inr

/-- Adjacency between `Sum.inr j` and `Sum.inl i` in `bipartiteSimpleGraph E`. -/
theorem bipartiteSimpleGraph_adj_inr_inl {E : Set (B × S)} {i : B} {j : S} :
    (bipartiteSimpleGraph E).Adj (.inr j) (.inl i) ↔ (i, j) ∈ E :=
  Optimization.Online.bipartiteSimpleGraph_adj_inr_inl

/-- No two left vertices are adjacent in `bipartiteSimpleGraph E`. -/
theorem bipartiteSimpleGraph_not_adj_inl_inl {E : Set (B × S)} (i₁ i₂ : B) :
    ¬ (bipartiteSimpleGraph E).Adj (.inl i₁) (.inl i₂) :=
  Optimization.Online.bipartiteSimpleGraph_not_adj_inl_inl i₁ i₂

/-- No two right vertices are adjacent in `bipartiteSimpleGraph E`. -/
theorem bipartiteSimpleGraph_not_adj_inr_inr {E : Set (B × S)} (j₁ j₂ : S) :
    ¬ (bipartiteSimpleGraph E).Adj (.inr j₁) (.inr j₂) :=
  Optimization.Online.bipartiteSimpleGraph_not_adj_inr_inr j₁ j₂

/-- `bipartiteSimpleGraph E` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem bipartiteSimpleGraph_isBipartiteWith (E : Set (B × S)) :
    (bipartiteSimpleGraph E).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  Optimization.Online.bipartiteSimpleGraph_isBipartiteWith E

/-- Subgraph of `bipartiteSimpleGraph E` spanned by a finite edge subset `M : Finset (B × S)`
with `M ⊆ E`. -/
public abbrev bipartiteMatchingSubgraph (E : Set (B × S)) (M : Finset (B × S))
    (hE : ∀ e ∈ M, e ∈ E) : (bipartiteSimpleGraph E).Subgraph :=
  Optimization.Online.bipartiteMatchingSubgraph E M hE

/-- Equivalence between `IsBipartiteMatching E M` and `SimpleGraph.Subgraph.IsMatching` on
`bipartiteMatchingSubgraph E M hE`. -/
theorem isBipartiteMatching_iff_subgraph_isMatching {E : Set (B × S)} {M : Finset (B × S)}
    (hE : ∀ e ∈ M, e ∈ E) :
    IsBipartiteMatching E M ↔ (bipartiteMatchingSubgraph E M hE).IsMatching :=
  Optimization.Online.isBipartiteMatching_iff_subgraph_isMatching hE

/-- Equivalence between `HasPerfectMatching E` and `SimpleGraph.Subgraph.IsPerfectMatching` on
`bipartiteSimpleGraph E`. -/
theorem hasPerfectMatching_iff_exists_isPerfectMatching {E : Set (B × S)} :
    HasPerfectMatching E ↔
      ∃ M : (bipartiteSimpleGraph E).Subgraph, M.IsPerfectMatching :=
  Optimization.Online.hasPerfectMatching_iff_exists_isPerfectMatching

/-- On finite vertex sets `B` and `S`, `HasPerfectMatching E` holds iff `Fintype.card B =
Fintype.card S` and `E` contains a bipartite matching `M` of cardinality `Fintype.card B`. -/
theorem hasPerfectMatching_iff_exists_isBipartiteMatching_card_eq [Fintype B] [Fintype S]
    {E : Set (B × S)} :
    HasPerfectMatching E ↔
      Fintype.card B = Fintype.card S ∧
        ∃ M : Finset (B × S), IsBipartiteMatching E M ∧ M.card = Fintype.card B :=
  Optimization.Online.hasPerfectMatching_iff_exists_isBipartiteMatching_card_eq

/-- `Set.univ : Set (B × S)` has a perfect matching whenever `Fintype.card B = Fintype.card S`. -/
theorem hasPerfectMatching_univ_of_card_eq [Fintype B] [Fintype S]
    (hcard : Fintype.card B = Fintype.card S) : HasPerfectMatching (Set.univ : Set (B × S)) :=
  Optimization.Online.hasPerfectMatching_univ_of_card_eq hcard

end OBMMatching

section OBMCompetitiveRatio

variable {B S Ω : Type*} [Fintype B] [MeasurableSpace Ω]

/-- Causal randomized online bipartite matching algorithm producing a valid matching in `E` with
measurable cardinality and prefix-causal decisions. -/
public abbrev IsOnlineOBMAlg
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)) : Prop :=
  Optimization.Online.IsOnlineOBMAlg alg

/-- Equivalence unfolding `IsOnlineOBMAlg`. -/
theorem isOnlineOBMAlg_iff
    {alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)} :
    IsOnlineOBMAlg alg ↔
      (∀ ω E ρ, IsBipartiteMatching E (alg ω E ρ)) ∧
        (∀ ω E₁ E₂ ρ₁ ρ₂ (k : ℕ),
          (∀ t : Fin (Fintype.card B), t.val < k →
            ρ₁ t = ρ₂ t ∧ ∀ j : S, ((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂)) →
          ∀ t : Fin (Fintype.card B), t.val < k →
            ∀ j : S, ((ρ₁ t, j) ∈ alg ω E₁ ρ₁ ↔ (ρ₂ t, j) ∈ alg ω E₂ ρ₂)) ∧
        (∀ E ρ, Measurable (fun ω ↦ ((alg ω E ρ).card : ℝ))) :=
  Optimization.Online.isOnlineOBMAlg_iff

/-- Under any finite measure `μ`, the matching size of an `IsOnlineOBMAlg` is integrable. -/
theorem IsOnlineOBMAlg.integrable_card (μ : Measure Ω) [IsFiniteMeasure μ]
    {alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)}
    (halg : IsOnlineOBMAlg alg) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    Integrable (fun ω ↦ ((alg ω E ρ).card : ℝ)) μ :=
  Optimization.Online.IsOnlineOBMAlg.integrable_card μ halg E ρ

/-- Expected matching-size ratios `(∫ ω, (alg ω E ρ).card ∂μ) / card B` over graphs `E` with a
perfect matching and buyer arrival orders `ρ`. -/
public abbrev obmRatioSet (μ : Measure Ω)
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)) : Set ℝ :=
  Optimization.Online.obmRatioSet μ alg

/-- Definitional unfolding of `obmRatioSet`. -/
theorem obmRatioSet_def (μ : Measure Ω)
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)) :
    obmRatioSet μ alg =
      { r : ℝ | ∃ (E : Set (B × S)) (_ : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B),
        r = (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) } :=
  Optimization.Online.obmRatioSet_def μ alg

/-- Membership characterization for `obmRatioSet`. -/
theorem mem_obmRatioSet_iff {μ : Measure Ω}
    {alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)} {r : ℝ} :
    r ∈ obmRatioSet μ alg ↔
      ∃ (E : Set (B × S)) (_ : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B),
        r = (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) :=
  Optimization.Online.mem_obmRatioSet_iff

/-- Adversarial expected competitive ratio `sInf (obmRatioSet μ alg)` of `alg` under `μ`. -/
public abbrev obmCompetitiveRatio (μ : Measure Ω)
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)) : ℝ :=
  Optimization.Online.obmCompetitiveRatio μ alg

/-- Definitional unfolding of `obmCompetitiveRatio`. -/
theorem obmCompetitiveRatio_def (μ : Measure Ω)
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)) :
    obmCompetitiveRatio μ alg = sInf (obmRatioSet μ alg) :=
  Optimization.Online.obmCompetitiveRatio_def μ alg

/-- The competitive ratio `obmCompetitiveRatio μ alg` is always nonnegative. -/
theorem obmCompetitiveRatio_nonneg (μ : Measure Ω)
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)) :
    0 ≤ obmCompetitiveRatio μ alg :=
  Optimization.Online.obmCompetitiveRatio_nonneg μ alg

/-- For any `E` with `HasPerfectMatching E` and any `ρ`, `obmCompetitiveRatio μ alg` is bounded
above by `(∫ ω, (alg ω E ρ).card ∂μ) / card B`. -/
theorem obmCompetitiveRatio_le (μ : Measure Ω)
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S))
    {E : Set (B × S)} (hE : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B) :
    obmCompetitiveRatio μ alg ≤ (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) :=
  Optimization.Online.obmCompetitiveRatio_le μ alg hE ρ

/-- Lower-bound characterization of `obmCompetitiveRatio μ alg` when
`Fintype.card B = Fintype.card S`. -/
theorem le_obmCompetitiveRatio_iff [Fintype S] (μ : Measure Ω)
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S))
    (hcard : Fintype.card B = Fintype.card S) {c : ℝ} :
    c ≤ obmCompetitiveRatio μ alg ↔
      ∀ (E : Set (B × S)), HasPerfectMatching E →
        ∀ (ρ : Fin (Fintype.card B) ≃ B),
          c ≤ (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) :=
  Optimization.Online.le_obmCompetitiveRatio_iff μ alg hcard

/-- Attainment of `obmCompetitiveRatio μ alg` at a worst-case `(E, ρ)` when
`Fintype.card B = Fintype.card S`. -/
theorem exists_eq_obmCompetitiveRatio [Fintype S] (μ : Measure Ω)
    (alg : Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S))
    (hcard : Fintype.card B = Fintype.card S) :
    ∃ (E : Set (B × S)) (_ : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B),
      obmCompetitiveRatio μ alg =
        (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) :=
  Optimization.Online.exists_eq_obmCompetitiveRatio μ alg hcard

end OBMCompetitiveRatio

end Papers.arxiv_2107_10777
