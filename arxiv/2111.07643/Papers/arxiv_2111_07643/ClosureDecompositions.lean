module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import PaperLib.Probability.GraphicalModel.JunctionFactorization
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2111_07643.MotifConservation
public import Papers.arxiv_2111_07643.Motifs
public import Papers.arxiv_2111_07643.NetworkCTMC

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Moment Closure Scheme: `d`-Chordal Junction Trees and Spatial Homogeneity

Formalization of Sections `\ref{sec:closuredefbg}` and `\ref{sec:motifdecomp}` (part 1,
lines 910–1166) of Bert Wuyts and Jan Sieber, *"Mean-field models of dynamics on networks via
moment closure: an automated procedure"* (`arXiv:2111.07643`): independence maps, `d`-chordality,
diameter bounds for `d`-cliques, minimal triangulation (`tr(G^d)`), and individual-level and
population-level motif decompositions under spatial homogeneity.

## Main declarations

* `Papers.arxiv_2111_07643.indepBeyondDist_iff_isGlobalMarkov`,
  `probDistAt_indepBeyondDist_iff`
* `Papers.arxiv_2111_07643.probDistAt_factorization_of_isDistChordal`,
  `probDistAt_div_factorization_of_isDistChordal`,
  `probDistAt_rooted_div_factorization_of_isDistChordal`,
  `probDistAt_triangulated_factorization`, `exists_minimal_chordal_supergraph`
* `Papers.arxiv_2111_07643.isClique_graphPower_iff`,
  `diameter_le_of_isClique_graphPower`
* `Papers.arxiv_2111_07643.Motif.restrict`, `Motif.subMotif`, `edgeBagFinsetSep`,
  `extendMotifLabel`, `motifProb`, `motifMarginalLaw`
* `Papers.arxiv_2111_07643.motif_junctionTree_factorization_of_isDistChordal`
* `Papers.arxiv_2111_07643.IsSpatiallyHomogeneous`,
  `motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous`,
  `normMotif_junctionTree_factorization_of_spatiallyHomogeneous`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:closuredefbg}` (`\eqref{eq:IMap}`, `\eqref{eq:Gk}`, `\eqref{eq:indepk}`,
    `\eqref{eq:dec:chord}`, `tr(G^d)`, `d`-clique diameter): `indepBeyondDist_iff_isGlobalMarkov`
    through `diameter_le_of_isClique_graphPower`.
  - Section `\ref{sec:motifdecomp}` (`\eqref{eq:dec:moti:chord}`, `\eqref{eq:spatialhom}`,
    `\eqref{eq:dec:mot:chord}`): `Motif.restrict` through
    `normMotif_junctionTree_factorization_of_spatiallyHomogeneous`.

## Formalization Notes

None in this core chordal-decomposition module; see `ClosureConsistency.lean` and
`ClosureExamples.lean` for literal `\eqref{eq:dec:nchord}`, `\eqref{eq:dec:mot:nchord}`, and
`\eqref{eq:MFtria}` discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open ProbabilityTheory

/-- Compatibility alias for `SimpleGraph.SetSeparates`. -/
abbrev _root_.SimpleGraph.Separates {V : Type*} (G : SimpleGraph V) (A B C : Set V) : Prop :=
  G.SetSeparates A B C

/-- Definitional characterization of `SimpleGraph.Separates`. -/
theorem _root_.SimpleGraph.separates_iff {V : Type*} {G : SimpleGraph V} {A B C : Set V} :
    G.Separates A B C ↔
      ∀ u ∈ A, ∀ v ∈ B, ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ C :=
  Iff.rfl

/-! ### 1. Independence Maps, `d`-Chordality, and Minimal Triangulation -/

section IndependenceMapsAndTriangulation

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- **Independence beyond distance `d` (`\eqref{eq:IMap}`, `\eqref{eq:indepk}`)**:
`IsGlobalMarkov (G.graphPower d) (configCondIndep hP)` holds iff separation in `G.graphPower d`
implies conditional independence under `P`. -/
theorem indepBeyondDist_iff_isGlobalMarkov (G : SimpleGraph V) (d : ℕ)
    {P : (V → Fin n) → ℝ} (hP : IsProbDist P) :
    IsGlobalMarkov (G.graphPower d) (configCondIndep hP) ↔
      ∀ ⦃A B C : Set V⦄, (G.graphPower d).Separates A B C → configCondIndep hP A B C :=
  isGlobalMarkov_configCondIndep_iff_forall_separates hP (G.graphPower d)

/-- Specialization of `indepBeyondDist_iff_isGlobalMarkov` to `probDistAt G r P₀ t`. -/
theorem probDistAt_indepBeyondDist_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ReactionRates n} (hr : r.HasNonnegOffDiag) {P₀ : (V → Fin n) → ℝ}
    (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    IsGlobalMarkov (G.graphPower d) (configCondIndep (isProbDist_probDistAt G hr hP₀ ht)) ↔
      ∀ ⦃A B C : Set V⦄, (G.graphPower d).Separates A B C →
        configCondIndep (isProbDist_probDistAt G hr hP₀ ht) A B C :=
  indepBeyondDist_iff_isGlobalMarkov G d (isProbDist_probDistAt G hr hP₀ ht)

/-- **Decomposability at distance `d` (multiplicative form)** over maximal `d`-cliques. -/
theorem probDistAt_factorization_of_isDistChordal (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ReactionRates n} (hr : r.HasNonnegOffDiag) {P₀ : (V → Fin n) → ℝ}
    (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (hchord : G.IsDistChordal d)
    (hGM : IsGlobalMarkov (G.graphPower d) (configCondIndep (isProbDist_probDistAt G hr hP₀ ht))) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ (G.graphPower d).maximalCliquesFinset},
      (G.graphPower d).IsJunctionTree T (fun C ↦ (C.1 : Set V)) ∧
        ∀ [Fintype T.edgeSet] (X : V → Fin n),
          (∏ e ∈ T.edgeFinset, cylinderMarginal (probDistAt G r P₀ t)
              (SimpleGraph.edgeBagSep (fun C ↦ (C.1 : Set V)) e) X) * probDistAt G r P₀ t X =
          ∏ C ∈ (G.graphPower d).maximalCliquesFinset,
            cylinderMarginal (probDistAt G r P₀ t) (C : Set V) X :=
  hGM.exists_distChordal_junctionTree_factorization hchord (isProbDist_probDistAt G hr hP₀ ht)

/-- **Unrooted quotient junction-tree factorization (`\eqref{eq:dec:chord}`)** under positivity. -/
theorem probDistAt_div_factorization_of_isDistChordal (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ReactionRates n} (hr : r.HasNonnegOffDiag) {P₀ : (V → Fin n) → ℝ}
    (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (hchord : G.IsDistChordal d)
    (hpos : ∀ Y, 0 < probDistAt G r P₀ t Y)
    (hGM : IsGlobalMarkov (G.graphPower d) (configCondIndep (isProbDist_probDistAt G hr hP₀ ht))) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ (G.graphPower d).maximalCliquesFinset},
      (G.graphPower d).IsJunctionTree T (fun C ↦ (C.1 : Set V)) ∧
        ∀ [Fintype T.edgeSet] (X : V → Fin n), probDistAt G r P₀ t X =
          (∏ C ∈ (G.graphPower d).maximalCliquesFinset,
            cylinderMarginal (probDistAt G r P₀ t) (C : Set V) X) /
          ∏ e ∈ T.edgeFinset, cylinderMarginal (probDistAt G r P₀ t)
            (SimpleGraph.edgeBagSep (fun C ↦ (C.1 : Set V)) e) X :=
  hGM.exists_distChordal_junctionTree_div_factorization hchord
    (isProbDist_probDistAt G hr hP₀ ht) hpos

/-- **Rooted quotient junction-tree factorization (`\eqref{eq:dec:chord}`)** for chosen root `o`.
-/
theorem probDistAt_rooted_div_factorization_of_isDistChordal (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ReactionRates n} (hr : r.HasNonnegOffDiag) {P₀ : (V → Fin n) → ℝ}
    (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (hchord : G.IsDistChordal d)
    (hpos : ∀ Y, 0 < probDistAt G r P₀ t Y)
    (hGM : IsGlobalMarkov (G.graphPower d) (configCondIndep (isProbDist_probDistAt G hr hP₀ ht))) :
    ∃ (T : SimpleGraph {C : Finset V // C ∈ (G.graphPower d).maximalCliquesFinset})
      (hJT : (G.graphPower d).IsJunctionTree T (fun C ↦ (C.1 : Set V)))
      (o : {C : Finset V // C ∈ (G.graphPower d).maximalCliquesFinset}), ∀ X : V → Fin n,
        probDistAt G r P₀ t X = cylinderMarginal (probDistAt G r P₀ t) (o.1 : Set V) X *
          ∏ i ∈ Finset.univ.erase o, cylinderMarginal (probDistAt G r P₀ t) (i.1 : Set V) X /
            cylinderMarginal (probDistAt G r P₀ t)
              (((hJT.isTreeDecomposition.isTree.treeParent o i).1 : Set V) ∩ (i.1 : Set V)) X := by
  classical
  obtain ⟨T, hJT⟩ := hchord.exists_isJunctionTree_on_maximalCliques
  obtain ⟨o⟩ := hJT.isTreeDecomposition.isTree.connected.nonempty
  exact ⟨T, hJT, o, fun X ↦ hGM.eq_mul_prod_div_treeParent_of_isTreeDecomposition_of_pos
    hJT.isTreeDecomposition (isProbDist_probDistAt G hr hP₀ ht) hpos o X⟩

/-- **Conservative triangulation factorization** on any chordal supergraph `H ≥ G.graphPower d`. -/
theorem probDistAt_triangulated_factorization (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ReactionRates n} (hr : r.HasNonnegOffDiag) {P₀ : (V → Fin n) → ℝ}
    (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) {d : ℕ}
    {H : SimpleGraph V} (hle : G.graphPower d ≤ H) (hH : H.IsChordal)
    (hGM : IsGlobalMarkov (G.graphPower d) (configCondIndep (isProbDist_probDistAt G hr hP₀ ht))) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ H.maximalCliquesFinset},
      H.IsJunctionTree T (fun C ↦ (C.1 : Set V)) ∧
        ∀ [Fintype T.edgeSet] (X : V → Fin n),
          (∏ e ∈ T.edgeFinset, cylinderMarginal (probDistAt G r P₀ t)
              (SimpleGraph.edgeBagSep (fun C ↦ (C.1 : Set V)) e) X) * probDistAt G r P₀ t X =
          ∏ C ∈ H.maximalCliquesFinset, cylinderMarginal (probDistAt G r P₀ t) (C : Set V) X :=
  (hGM.mono hle).exists_junctionTree_factorization_of_isChordal hH
    (isProbDist_probDistAt G hr hP₀ ht)

end IndependenceMapsAndTriangulation

/-- **Existence of minimal chordal triangulation `tr(G^d)`**: minimum-edge and edge-minimal
chordal supergraph of `G.graphPower d`. -/
theorem exists_minimal_chordal_supergraph {W : Type*} [Finite W] (G : SimpleGraph W) (d : ℕ) :
    ∃ H : SimpleGraph W, G.graphPower d ≤ H ∧ H.IsChordal ∧
      (∀ H' : SimpleGraph W, G.graphPower d ≤ H' → H'.IsChordal →
        ∀ [Fintype H.edgeSet] [Fintype H'.edgeSet], H.edgeFinset.card ≤ H'.edgeFinset.card) ∧
      (∀ e ∈ H.edgeSet, e ∉ (G.graphPower d).edgeSet → ¬ (H.deleteEdges {e}).IsChordal) := by
  classical
  let S : Set ℕ :=
    {k : ℕ | ∃ H : SimpleGraph W, G.graphPower d ≤ H ∧ H.IsChordal ∧ H.edgeSet.ncard = k}
  obtain ⟨H, hle, hchord, hcard⟩ := Nat.sInf_mem
    (⟨(⊤ : SimpleGraph W).edgeSet.ncard, ⊤, le_top, SimpleGraph.isChordal_top, rfl⟩ : S.Nonempty)
  have hmin : ∀ H' : SimpleGraph W, G.graphPower d ≤ H' → H'.IsChordal →
      H.edgeSet.ncard ≤ H'.edgeSet.ncard := fun H' hle' hch' ↦
    hcard ▸ Nat.sInf_le ⟨H', hle', hch', rfl⟩
  refine ⟨H, hle, hchord, fun H' hle' hch' _ _ ↦ ?_, fun e heH heG hdel ↦ ?_⟩
  · rw [← Set.ncard_coe_finset H.edgeFinset, SimpleGraph.coe_edgeFinset,
      ← Set.ncard_coe_finset H'.edgeFinset, SimpleGraph.coe_edgeFinset]
    exact hmin H' hle' hch'
  · have hle_del : G.graphPower d ≤ H.deleteEdges {e} := fun u v huv ↦ by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hle huv, fun heq ↦ heG (heq ▸ (G.graphPower d).mem_edgeSet.mpr huv)⟩
    have hlt : (H.deleteEdges {e}).edgeSet.ncard < H.edgeSet.ncard := by
      rw [SimpleGraph.edgeSet_deleteEdges]; exact Set.ncard_sdiff_singleton_lt_of_mem heH
    have := hmin (H.deleteEdges {e}) hle_del hdel; omega

/-- **`d`-clique equivalence (`\ref{sec:closuredefbg}`)**: cliques in `G.graphPower d` are
precisely vertex subsets `C` with pairwise `G`-distance at most `d`. -/
theorem isClique_graphPower_iff {W : Type*} (G : SimpleGraph W) (d : ℕ) (C : Set W) :
    (G.graphPower d).IsClique C ↔ ∀ u ∈ C, ∀ v ∈ C, G.edist u v ≤ d := by
  refine ⟨fun hC u hu v hv ↦ ?_, fun h u hu v hv hne ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; simp
    · exact (SimpleGraph.graphPower_adj.mp (hC hu hv huv)).2
  · exact SimpleGraph.graphPower_adj.mpr ⟨hne, h u hu v hv⟩

/-- **Maximum motif diameter bound (`\ref{sec:closuredefbg}`)**: if `Set.univ` is a clique in
`G.graphPower d`, then `G` has extended diameter `G.ediam ≤ d` and finite diameter `G.diam ≤ d`.
-/
theorem diameter_le_of_isClique_graphPower {W : Type*} (G : SimpleGraph W) (d : ℕ)
    (hC : (G.graphPower d).IsClique (Set.univ : Set W)) :
    G.ediam ≤ d ∧ G.diam ≤ d := by
  have hed : G.ediam ≤ d :=
    SimpleGraph.ediam_le_of_edist_le fun u v ↦
      (isClique_graphPower_iff G d Set.univ).mp hC u trivial v trivial
  exact ⟨hed, ENat.toNat_le_of_le_natCast hed⟩

/-! ### 2. Individual-Level and Population-Level Motif Decompositions -/

section MotifOperators

/-- Restrict a motif `M : Motif m n` along an embedding `e : Fin k ↪ Fin m`. -/
def Motif.restrict {m n k : ℕ} (M : Motif m n) (e : Fin k ↪ Fin m) : Motif k n where
  a := M.a.comap e; x := M.x ∘ e
theorem Motif.restrict_def {m n k : ℕ} (M : Motif m n) (e : Fin k ↪ Fin m) :
    M.restrict e = ⟨M.a.comap e, M.x ∘ e⟩ := rfl
@[simp, grind =] theorem Motif.restrict_a {m n k : ℕ} (M : Motif m n) (e : Fin k ↪ Fin m) :
    (M.restrict e).a = M.a.comap e := rfl
@[simp, grind =] theorem Motif.restrict_x {m n k : ℕ} (M : Motif m n) (e : Fin k ↪ Fin m) :
    (M.restrict e).x = M.x ∘ e := rfl

/-- Canonical restriction of `M` to `S : Finset (Fin m)` ordered via `S.orderEmbOfFin rfl`. -/
def Motif.subMotif {m n : ℕ} (M : Motif m n) (S : Finset (Fin m)) : Motif S.card n :=
  M.restrict (S.orderEmbOfFin rfl).toEmbedding
theorem Motif.subMotif_def {m n : ℕ} (M : Motif m n) (S : Finset (Fin m)) :
    M.subMotif S = M.restrict (S.orderEmbOfFin rfl).toEmbedding := rfl
@[simp, grind =] theorem Motif.subMotif_a {m n : ℕ} (M : Motif m n) (S : Finset (Fin m)) :
    (M.subMotif S).a = M.a.comap (S.orderEmbOfFin rfl).toEmbedding := rfl
@[simp, grind =] theorem Motif.subMotif_x {m n : ℕ} (M : Motif m n) (S : Finset (Fin m)) :
    (M.subMotif S).x = M.x ∘ (S.orderEmbOfFin rfl).toEmbedding := rfl

/-- `Finset`-valued edge-bag separator mapping `s(i, j)` to `bag i ∩ bag j`. -/
def edgeBagFinsetSep {W I : Type*} [DecidableEq W] (bag : I → Finset W) (e : Sym2 I) : Finset W :=
  Sym2.lift ⟨fun i j ↦ bag i ∩ bag j, fun _ _ ↦ Finset.inter_comm _ _⟩ e
theorem edgeBagFinsetSep_def {W I : Type*} [DecidableEq W] (bag : I → Finset W) (e : Sym2 I) :
    edgeBagFinsetSep bag e =
      Sym2.lift ⟨fun i j ↦ bag i ∩ bag j, fun _ _ ↦ Finset.inter_comm _ _⟩ e := rfl
@[simp, grind =] theorem edgeBagFinsetSep_mk {W I : Type*} [DecidableEq W] (bag : I → Finset W)
    (i j : I) : edgeBagFinsetSep bag s(i, j) = bag i ∩ bag j := rfl
@[simp] theorem coe_edgeBagFinsetSep {W I : Type*} [DecidableEq W] (bag : I → Finset W)
    (e : Sym2 I) :
    (edgeBagFinsetSep bag e : Set W) = SimpleGraph.edgeBagSep (fun i ↦ (bag i : Set W)) e := by
  induction e using Sym2.ind with | _ i j => simp only [edgeBagFinsetSep_mk, Finset.coe_inter,
    SimpleGraph.edgeBagSep_mk]

/-- Extend `x : Fin m → Fin n` along `ι : Fin m ↪ V` using `dflt` outside `Set.range ι`. -/
noncomputable def extendMotifLabel {V : Type*} {m n : ℕ} (dflt : V → Fin n) (ι : Fin m ↪ V)
    (x : Fin m → Fin n) (v : V) : Fin n := by
  classical exact if hv : ∃ q : Fin m, ι q = v then x hv.choose else dflt v
theorem extendMotifLabel_def {V : Type*} {m n : ℕ} (dflt : V → Fin n) (ι : Fin m ↪ V)
    (x : Fin m → Fin n) (v : V) [Decidable (∃ q : Fin m, ι q = v)] :
    extendMotifLabel dflt ι x v = if hv : ∃ q : Fin m, ι q = v then x hv.choose else dflt v := by
  unfold extendMotifLabel; split_ifs <;> simp
@[simp] theorem extendMotifLabel_apply_emb {V : Type*} {m n : ℕ} (dflt : V → Fin n)
    (ι : Fin m ↪ V) (x : Fin m → Fin n) (q : Fin m) : extendMotifLabel dflt ι x (ι q) = x q := by
  classical rw [extendMotifLabel_def]; split_ifs with hex
  · exact congrArg x (ι.injective hex.choose_spec)
  · exact absurd ⟨q, rfl⟩ hex

/-- Graph restriction preserves induced occurrence in `G`. -/
theorem graphOccursAt_restrict {V : Type*} {m k : ℕ} (G : SimpleGraph V) {a : SimpleGraph (Fin m)}
    {ι : Fin m ↪ V} (hι : graphOccursAt G a ι) (e : Fin k ↪ Fin m) :
    graphOccursAt G (a.comap e) (e.trans ι) := by
  rw [graphOccursAt_iff] at hι ⊢; exact fun p q ↦ hι (e p) (e q)

end MotifOperators

/-- Every induced occurrence of `a` yields at least one induced occurrence of `a.comap e`. -/
theorem unlabeledCount_restrict_pos {V : Type*} [Fintype V] {m k : ℕ} (G : SimpleGraph V)
    {a : SimpleGraph (Fin m)} (ha : 0 < unlabeledCount G a) (e : Fin k ↪ Fin m) :
    0 < unlabeledCount G (a.comap e) := by
  classical
  rw [unlabeledCount_def, Finset.card_pos] at ha ⊢; obtain ⟨ι, hι⟩ := ha
  exact ⟨e.trans ι, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, graphOccursAt_restrict G (Finset.mem_filter.mp hι).2 e⟩⟩

/-- Existence of an induced occurrence `ι : Fin m ↪ V` when `0 < unlabeledCount G a`. -/
theorem exists_graphOccursAt_of_pos {V : Type*} [Fintype V] {m : ℕ} {a : SimpleGraph (Fin m)}
    {G : SimpleGraph V} (hocc : 0 < unlabeledCount G a) : ∃ ι : Fin m ↪ V, graphOccursAt G a ι := by
  classical
  rw [unlabeledCount_def, Finset.card_pos] at hocc; obtain ⟨ι, hι⟩ := hocc
  exact ⟨ι, (Finset.mem_filter.mp hι).2⟩

section MotifAndPopulationDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}

/-- Probability `⟨[x_ι^a]⟩` that sites `ι : Fin m ↪ V` occupy state labels `M.x` under `P`. -/
noncomputable def motifProb (P : (V → Fin n) → ℝ) (M : Motif m n) (ι : Fin m ↪ V) : ℝ :=
  ∑ X : V → Fin n, if ∀ q : Fin m, X (ι q) = M.x q then P X else 0
theorem motifProb_def (P : (V → Fin n) → ℝ) (M : Motif m n) (ι : Fin m ↪ V) :
    motifProb P M ι = ∑ X : V → Fin n, if ∀ q : Fin m, X (ι q) = M.x q then P X else 0 := rfl

theorem motifProb_nonneg {P : (V → Fin n) → ℝ} (hP : ∀ X, 0 ≤ P X) (M : Motif m n)
    (ι : Fin m ↪ V) : 0 ≤ motifProb P M ι :=
  Finset.sum_nonneg fun X _ ↦ by split_ifs <;> [exact hP X; exact le_rfl]

/-- When `graphOccursAt G M.a ι`, `motifProb P M ι` equals the expected motif indicator. -/
theorem motifProb_eq_sum_motifOccursAt (G : SimpleGraph V) (P : (V → Fin n) → ℝ)
    (M : Motif m n) (ι : Fin m ↪ V) (ha : graphOccursAt G M.a ι) :
    let _ := Classical.decPred fun X ↦ motifOccursAt G X M ι
    motifProb P M ι = ∑ X : V → Fin n, P X * (if motifOccursAt G X M ι then 1 else 0) := by
  rw [motifProb_def]; refine Finset.sum_congr rfl fun X _ ↦ ?_
  split_ifs with hx hocc hocc'
  · rw [mul_one]
  · exact absurd ((motifOccursAt_iff G X M ι).mpr ⟨(graphOccursAt_iff G M.a ι).mp ha, hx⟩) hocc
  · exact absurd ((motifOccursAt_iff G X M ι).mp hocc').2 hx
  · rw [mul_zero]

/-- `motifProb P M ι` equals `cylinderMarginal P (Set.range ι) X_ext` for any extension
`X_ext` of `M.x` along `ι`. -/
theorem motifProb_eq_cylinderMarginal (P : (V → Fin n) → ℝ) (M : Motif m n) (ι : Fin m ↪ V)
    {X_ext : V → Fin n} (hX : ∀ q : Fin m, X_ext (ι q) = M.x q) :
    motifProb P M ι = cylinderMarginal P (Set.range ι) X_ext := by
  classical
  rw [motifProb_def, cylinderMarginal_eq_sum]
  exact Finset.sum_congr rfl fun X _ ↦ ite_congr (propext (⟨fun h _ ⟨q, hq⟩ ↦
    hq ▸ (h q).trans (hX q).symm, fun h q ↦ (h (ι q) ⟨q, rfl⟩).trans (hX q)⟩ :
    (∀ q : Fin m, X (ι q) = M.x q) ↔ (∀ v ∈ Set.range ι, X v = X_ext v)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Marginal probability law on motif coordinates `Fin m → Fin n` induced by `ι`. -/
noncomputable def motifMarginalLaw (P : (V → Fin n) → ℝ) (ι : Fin m ↪ V) (x : Fin m → Fin n) : ℝ :=
  ∑ X : V → Fin n, if ∀ q : Fin m, X (ι q) = x q then P X else 0
theorem motifMarginalLaw_def (P : (V → Fin n) → ℝ) (ι : Fin m ↪ V) (x : Fin m → Fin n) :
    motifMarginalLaw P ι x =
      ∑ X : V → Fin n, if ∀ q : Fin m, X (ι q) = x q then P X else 0 := rfl
@[simp] theorem motifMarginalLaw_eq_motifProb (P : (V → Fin n) → ℝ) (a : SimpleGraph (Fin m))
    (ι : Fin m ↪ V) (x : Fin m → Fin n) : motifMarginalLaw P ι x = motifProb P ⟨a, x⟩ ι := rfl
@[simp] theorem motifMarginalLaw_motif_x (P : (V → Fin n) → ℝ) (M : Motif m n) (ι : Fin m ↪ V) :
    motifMarginalLaw P ι M.x = motifProb P M ι := rfl

/-- Pushing `P` forward along `ι` yields a probability distribution on `Fin m → Fin n`. -/
theorem isProbDist_motifMarginalLaw {P : (V → Fin n) → ℝ} (hP : IsProbDist P) (ι : Fin m ↪ V) :
    IsProbDist (motifMarginalLaw P ι) := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ motifProb_nonneg hP.nonneg ⟨⊥, x⟩ ι, ?_⟩
  simp_rw [motifMarginalLaw_def]; rw [Finset.sum_comm]; trans ∑ X : V → Fin n, P X
  · refine Finset.sum_congr rfl fun X _ ↦ ?_; rw [Finset.sum_eq_single (X ∘ ι)]
    · simp
    · intro x _ hx; exact ite_eq_right_iff.mpr fun h ↦ absurd (funext fun q ↦ (h q).symm) hx
    · simp
  · exact hP.sum_eq_one

/-- Strict positivity of `P` is inherited by `motifMarginalLaw P ι`. -/
theorem motifMarginalLaw_pos_of_pos {P : (V → Fin n) → ℝ} (hP : IsProbDist P)
    (hpos : ∀ X, 0 < P X) (ι : Fin m ↪ V) (x : Fin m → Fin n) : 0 < motifMarginalLaw P ι x := by
  let X₀ := extendMotifLabel hP.nonempty.some ι x
  have hX₀ : ∀ q : Fin m, X₀ (ι q) = x q := fun q ↦ extendMotifLabel_apply_emb _ ι x q
  rw [motifMarginalLaw_def]
  refine (hpos X₀).trans_le ?_
  calc P X₀ = if ∀ q : Fin m, X₀ (ι q) = x q then P X₀ else 0 := by simp [hX₀]
    _ ≤ _ := Finset.single_le_sum (f := fun X : V → Fin n ↦ if ∀ q, X (ι q) = x q then P X else 0)
        (fun X _ ↦ by split_ifs <;> [exact (hpos X).le; exact le_rfl]) (Finset.mem_univ X₀)

/-- Cylinder marginals of `motifMarginalLaw P ι` equal cylinder marginals of `P` on `ι '' S`. -/
theorem cylinderMarginal_motifMarginalLaw_eq (P : (V → Fin n) → ℝ) (ι : Fin m ↪ V)
    (S : Set (Fin m)) (x : Fin m → Fin n) :
    let _ := Classical.decPred fun X : V → Fin n ↦ ∀ q ∈ S, X (ι q) = x q
    cylinderMarginal (motifMarginalLaw P ι) S x =
      ∑ X : V → Fin n, if ∀ q ∈ S, X (ι q) = x q then P X else 0 := by
  intro _; classical
  have hite : ∀ (p : Prop) [Decidable p] (f : (V → Fin n) → ℝ),
      (if p then ∑ X : V → Fin n, f X else 0) = ∑ X : V → Fin n, if p then f X else 0 :=
    fun p _ f ↦ by split_ifs <;> simp
  rw [cylinderMarginal_eq_sum]; simp_rw [motifMarginalLaw_def, hite]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases hXS : ∀ q ∈ S, X (ι q) = x q
  · rw [ite_eq_left hXS, Finset.sum_eq_single (X ∘ ι)]
    · dsimp; rw [ite_eq_left hXS, ite_eq_left fun _ ↦ rfl]
    · intro y _ hy; split_ifs with h1 h2
      · exact absurd (funext fun q ↦ (h2 q).symm) hy
      · rfl
      · rfl
    · simp
  · rw [ite_eq_right hXS]; exact Finset.sum_eq_zero fun y _ ↦ by
      split_ifs with h1 h2
      · exact absurd (fun q hq ↦ (h2 q).trans (h1 q hq)) hXS
      · rfl
      · rfl

/-- Cylinder marginal of `motifMarginalLaw P ι` on `Set.range e` equals `motifProb` of
`M.restrict e` along `e.trans ι`. -/
theorem cylinderMarginal_motifMarginalLaw_range_eq_motifProb (P : (V → Fin n) → ℝ)
    (M : Motif m n) (ι : Fin m ↪ V) {k : ℕ} (e : Fin k ↪ Fin m) :
    cylinderMarginal (motifMarginalLaw P ι) (Set.range e) M.x =
      motifProb P (M.restrict e) (e.trans ι) := by
  classical
  rw [cylinderMarginal_motifMarginalLaw_eq, motifProb_def]
  exact Finset.sum_congr rfl fun X _ ↦ ite_congr (propext (⟨fun h r ↦ h (e r) ⟨r, rfl⟩,
    fun h _ ⟨r, hr⟩ ↦ hr ▸ h r⟩ : (∀ q ∈ Set.range e, X (ι q) = M.x q) ↔
      ∀ r : Fin k, X ((e.trans ι) r) = (M.restrict e).x r)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Cylinder marginal of `motifMarginalLaw P ι` on `S : Finset (Fin m)` equals `motifProb` of
`M.subMotif S`. -/
theorem cylinderMarginal_motifMarginalLaw_finset_eq_motifProb (P : (V → Fin n) → ℝ)
    (M : Motif m n) (ι : Fin m ↪ V) (S : Finset (Fin m)) :
    cylinderMarginal (motifMarginalLaw P ι) (S : Set (Fin m)) M.x =
      motifProb P (M.subMotif S) ((S.orderEmbOfFin rfl).toEmbedding.trans ι) := by
  rw [← Finset.range_orderEmbOfFin S rfl]
  exact cylinderMarginal_motifMarginalLaw_range_eq_motifProb P M ι (S.orderEmbOfFin rfl).toEmbedding

/-- **Individual-level motif junction-tree decomposition (`\eqref{eq:dec:moti:chord}`)**:
when `M.a` is `d`-chordal and `motifMarginalLaw P ι` is globally Markov on `M.a.graphPower d`,
`motifProb P M ι` factorizes over maximal `d`-cliques of `M.a`. -/
theorem motif_junctionTree_factorization_of_isDistChordal {P : (V → Fin n) → ℝ}
    (hP : IsProbDist P) (M : Motif m n) {d : ℕ} (hchord : M.a.IsDistChordal d) (ι : Fin m ↪ V)
    (hGM : IsGlobalMarkov (M.a.graphPower d) (configCondIndep (isProbDist_motifMarginalLaw hP ι))) :
    ∃ T : SimpleGraph {C : Finset (Fin m) // C ∈ (M.a.graphPower d).maximalCliquesFinset},
      (M.a.graphPower d).IsJunctionTree T (fun C ↦ (C.1 : Set (Fin m))) ∧
        (∀ [Fintype T.edgeSet],
          (∏ e ∈ T.edgeFinset, motifProb P (M.subMotif (edgeBagFinsetSep (fun C ↦ C.1) e))
              (((edgeBagFinsetSep (fun C ↦ C.1) e).orderEmbOfFin rfl).toEmbedding.trans ι)) *
            motifProb P M ι = ∏ C ∈ (M.a.graphPower d).maximalCliquesFinset,
              motifProb P (M.subMotif C) ((C.orderEmbOfFin rfl).toEmbedding.trans ι)) ∧
        ((∀ X, 0 < P X) → ∀ [Fintype T.edgeSet], motifProb P M ι =
          (∏ C ∈ (M.a.graphPower d).maximalCliquesFinset,
            motifProb P (M.subMotif C) ((C.orderEmbOfFin rfl).toEmbedding.trans ι)) /
          ∏ e ∈ T.edgeFinset, motifProb P (M.subMotif (edgeBagFinsetSep (fun C ↦ C.1) e))
            (((edgeBagFinsetSep (fun C ↦ C.1) e).orderEmbOfFin rfl).toEmbedding.trans ι)) := by
  obtain ⟨T, hJT, hmul⟩ := hGM.exists_distChordal_junctionTree_factorization hchord
    (isProbDist_motifMarginalLaw hP ι)
  have hcm := fun S : Finset (Fin m) ↦ cylinderMarginal_motifMarginalLaw_finset_eq_motifProb P M ι S
  refine ⟨T, hJT, fun [Fintype T.edgeSet] ↦ ?_, fun hpos [Fintype T.edgeSet] ↦ ?_⟩
  · have h := hmul M.x
    simp_rw [← coe_edgeBagFinsetSep (fun C : {C : Finset (Fin m) // _} ↦ C.1), hcm] at h; exact h
  · have hden : (∏ e ∈ T.edgeFinset, cylinderMarginal (motifMarginalLaw P ι)
          (SimpleGraph.edgeBagSep (fun C ↦ (C.1 : Set (Fin m))) e) M.x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        (cylinderMarginal_pos_of_pos (motifMarginalLaw_pos_of_pos hP hpos ι) _ M.x).ne'
    have hq := (eq_div_iff hden).mpr ((mul_comm _ _).trans (hmul M.x))
    simp_rw [← coe_edgeBagFinsetSep (fun C : {C : Finset (Fin m) // _} ↦ C.1), hcm] at hq
    exact hq

/-- **Spatial homogeneity**: every motif `M` of size `m ≤ k` has equal marginal probability
`motifProb P M ι` across all induced embeddings `ι` of `M.a`. -/
def IsSpatiallyHomogeneous (G : SimpleGraph V) (P : (V → Fin n) → ℝ) (k : ℕ) : Prop :=
  ∀ m ≤ k, ∀ (M : Motif m n) (ι₁ ι₂ : Fin m ↪ V),
    graphOccursAt G M.a ι₁ → graphOccursAt G M.a ι₂ → motifProb P M ι₁ = motifProb P M ι₂
theorem isSpatiallyHomogeneous_def (G : SimpleGraph V) (P : (V → Fin n) → ℝ) (k : ℕ) :
    IsSpatiallyHomogeneous G P k = (∀ m ≤ k, ∀ (M : Motif m n) (ι₁ ι₂ : Fin m ↪ V),
      graphOccursAt G M.a ι₁ → graphOccursAt G M.a ι₂ → motifProb P M ι₁ = motifProb P M ι₂) := rfl
@[simp, grind =] theorem isSpatiallyHomogeneous_iff {G : SimpleGraph V} {P : (V → Fin n) → ℝ}
    {k : ℕ} : IsSpatiallyHomogeneous G P k ↔ ∀ m ≤ k, ∀ (M : Motif m n) (ι₁ ι₂ : Fin m ↪ V),
      graphOccursAt G M.a ι₁ → graphOccursAt G M.a ι₂ → motifProb P M ι₁ = motifProb P M ι₂ :=
  Iff.rfl

theorem motifMarginalLaw_eq_of_spatiallyHomogeneous {G : SimpleGraph V} {P : (V → Fin n) → ℝ}
    {k : ℕ} (hHom : IsSpatiallyHomogeneous G P k) {a : SimpleGraph (Fin m)} (hm : m ≤ k)
    {ι₁ ι₂ : Fin m ↪ V} (h₁ : graphOccursAt G a ι₁) (h₂ : graphOccursAt G a ι₂) :
    motifMarginalLaw P ι₁ = motifMarginalLaw P ι₂ := funext fun x ↦ hHom m hm ⟨a, x⟩ ι₁ ι₂ h₁ h₂

/-- **Equivalence with normalized expected counts (`\eqref{eq:spatialhom}`)**: under spatial
homogeneity up to `k ≥ m`, `motifProb P M ι₀ = ∑ X, P X * normMotifCount G X M`. -/
theorem motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous (G : SimpleGraph V)
    (P : (V → Fin n) → ℝ) {k : ℕ} (hHom : IsSpatiallyHomogeneous G P k)
    {M : Motif m n} (hm : m ≤ k) (hpos : 0 < unlabeledCount G M.a)
    {ι₀ : Fin m ↪ V} (hι₀ : graphOccursAt G M.a ι₀) :
    motifProb P M ι₀ = ∑ X : V → Fin n, P X * normMotifCount G X M := by
  classical
  simp_rw [normMotifCount_def, motifCount_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum :
      (∑ ι : Fin m ↪ V, ∑ X : V → Fin n, P X * (if motifOccursAt G X M ι then (1 : ℝ) else 0)) =
        ∑ ι : Fin m ↪ V, if graphOccursAt G M.a ι then motifProb P M ι₀ else 0 := by
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    by_cases hι : graphOccursAt G M.a ι
    · rw [ite_eq_left hι]
      exact (motifProb_eq_sum_motifOccursAt G P M ι hι).symm.trans (hHom m hm M ι ι₀ hι hι₀)
    · rw [ite_eq_right hι]
      exact Finset.sum_eq_zero fun X _ ↦ by
        rw [ite_eq_right fun h ↦ hι h.1, mul_zero]
  have hnum :
      (∑ ι : Fin m ↪ V, if graphOccursAt G M.a ι then motifProb P M ι₀ else 0) =
        (unlabeledCount G M.a : ℝ) * motifProb P M ι₀ := by
    rw [unlabeledCount_eq_sum, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hsum, hnum, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hpos).ne']

/-- **Population-level motif junction-tree decomposition (`\eqref{eq:dec:mot:chord}`)**:
under spatial homogeneity, `d`-chordality of `M.a`, `0 < unlabeledCount G M.a`, and the global
Markov property on `M.a.graphPower d`, expected normalized counts factorize over maximal
`d`-cliques. -/
theorem normMotif_junctionTree_factorization_of_spatiallyHomogeneous (G : SimpleGraph V)
    {P : (V → Fin n) → ℝ} (hP : IsProbDist P) (M : Motif m n) {d : ℕ}
    (hchord : M.a.IsDistChordal d) (hHom : IsSpatiallyHomogeneous G P m)
    (hocc : 0 < unlabeledCount G M.a)
    (hGM : ∀ ι : Fin m ↪ V, graphOccursAt G M.a ι →
      IsGlobalMarkov (M.a.graphPower d) (configCondIndep (isProbDist_motifMarginalLaw hP ι))) :
    ∃ T : SimpleGraph {C : Finset (Fin m) // C ∈ (M.a.graphPower d).maximalCliquesFinset},
      (M.a.graphPower d).IsJunctionTree T (fun C ↦ (C.1 : Set (Fin m))) ∧
        (∀ [Fintype T.edgeSet],
          (∏ e ∈ T.edgeFinset, ∑ X : V → Fin n,
              P X * normMotifCount G X (M.subMotif (edgeBagFinsetSep (fun C ↦ C.1) e))) *
            (∑ X : V → Fin n, P X * normMotifCount G X M) =
          ∏ C ∈ (M.a.graphPower d).maximalCliquesFinset,
            ∑ X : V → Fin n, P X * normMotifCount G X (M.subMotif C)) ∧
        ((∀ X, 0 < P X) → ∀ [Fintype T.edgeSet],
          (∑ X : V → Fin n, P X * normMotifCount G X M) =
            (∏ C ∈ (M.a.graphPower d).maximalCliquesFinset,
              ∑ X : V → Fin n, P X * normMotifCount G X (M.subMotif C)) /
            ∏ e ∈ T.edgeFinset, ∑ X : V → Fin n,
              P X * normMotifCount G X (M.subMotif (edgeBagFinsetSep (fun C ↦ C.1) e))) := by
  obtain ⟨ι₀, hι₀⟩ := exists_graphOccursAt_of_pos hocc
  obtain ⟨T, hJT, hmul, hdiv⟩ :=
    motif_junctionTree_factorization_of_isDistChordal hP M hchord ι₀ (hGM ι₀ hι₀)
  have hsub : ∀ S : Finset (Fin m),
      motifProb P (M.subMotif S) ((S.orderEmbOfFin rfl).toEmbedding.trans ι₀) =
        ∑ X : V → Fin n, P X * normMotifCount G X (M.subMotif S) := fun S ↦
    motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom
      ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))
      (unlabeledCount_restrict_pos G hocc _) (graphOccursAt_restrict G hι₀ _)
  have hM := motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom le_rfl hocc hι₀
  refine ⟨T, hJT, fun [Fintype T.edgeSet] ↦ ?_, fun hpos [Fintype T.edgeSet] ↦ ?_⟩
  · have hm := @hmul ‹_›; simp_rw [hsub, hM] at hm; exact hm
  · have hd := @hdiv hpos ‹_›; simp_rw [hsub, hM] at hd; exact hd

end MotifAndPopulationDecompositions

end Papers.arxiv_2111_07643
