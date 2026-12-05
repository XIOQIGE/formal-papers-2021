module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci and Jean Paul Zerafa,
"The Erdős–Faber–Lovász Conjecture revisited", Note Mat. 41(2), 1–8 (2021), arXiv:2103.00875,
https://arxiv.org/abs/2103.00875 (DOI: 10.1285/i15900932v41n2p1).
Original paper copyright © 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ErdosFaberLovasz.Correspondence
public import Papers.arxiv_2103_00875.MainAlgorithm

/-!
# Clique-Decompositions, Edge-Colorings, and `(2, r)`-Clique-Decomposition Colorability

This module formalizes Section 3 (``) of John Baptist Gauci and
Jean Paul Zerafa, *The Erdős–Faber–Lovász Conjecture revisited* (`arXiv:2103.00875`,
`Note Mat. 41, No. 2, 1–8 (2021)`; `EFLnote7DEC2021.tex`),
verified under standard Lean axioms:

1. **Clique-decompositions and monochromatic-clique edge colorings (lines 180–184)**:
   - Linking `SimpleGraph.IsEdgeDisjointCliqueDecomp`, `SimpleGraph.cliqueDecompIntersectionGraph`,
     and `SimpleGraph.IsCliqueDecompEdgeColoring` to the forward construction
     `(familyIntersectionGraph Q, sharedIncidenceDecomp Q)` from any `G ∈ EFL_n`, proving that an
     `n`-coloring of `(H, 𝒟)` (or a `𝒟`-compatible edge `n`-coloring of `H`) yields a proper
     `n`-coloring of the shared vertices of `G` and hence `G.chromaticNumber = n`.
   - Recording the full bidirectional correspondence (`cliqueDecompEFLGraph 𝒟 ∈ EFL_n`, round-trip
     graph isomorphism `exists_iso_cliqueDecompEFLGraph`, and round-trip decomposition recovery),
     the all-`2`-clique characterization of the multiplicity-`2` case
     (`HasSharedMultiplicityTwo Q`), and the Araujo-Pardo–Vázquez-Ávila reduction to
     clique-decompositions `(K_n, 𝒟)` of `K_n`.
2. **Problem 1 (``, lines 186–188)**:
   - Formalizing the $n$-colorability question (`TwoOrRCliqueDecompColorableFor`,
     `TwoOrRCliqueDecompProblem`) for clique-decompositions `(K_n, 𝒟)` whose cliques all have
     order `2` or `r` (`3 ≤ r ≤ n - 1`; the accompanying informal question on algorithmic
     efficiency is outside static graph colorability).
   - Proving `ErdosFaberLovaszConjecture → TwoOrRCliqueDecompProblem` and solving the boundary
     case `r = n - 1` unconditionally for all `n ≥ 4` (in particular resolving `n = 4` completely),
     together with near-pencil witnesses.

## Main declarations

- `Papers.arxiv_2103_00875.chromaticNumber_eq_of_colorable_sharedIncidenceDecomp`,
  `Papers.arxiv_2103_00875.chromaticNumber_eq_of_isCliqueDecompEdgeColoring`,
  `Papers.arxiv_2103_00875.efl_cliqueDecomp_correspondence_summary`,
  `Papers.arxiv_2103_00875.efl_of_forall_top_cliqueDecomp`.
- `Papers.arxiv_2103_00875.IsTwoOrRCliqueDecomp`,
  `Papers.arxiv_2103_00875.isTwoOrRCliqueDecomp_def`,
  `Papers.arxiv_2103_00875.isTwoOrRCliqueDecomp_iff`,
  `Papers.arxiv_2103_00875.TwoOrRCliqueDecompColorableFor`,
  `Papers.arxiv_2103_00875.twoOrRCliqueDecompColorableFor_def`,
  `Papers.arxiv_2103_00875.TwoOrRCliqueDecompProblem`,
  `Papers.arxiv_2103_00875.twoOrRCliqueDecompProblem_def`,
  `Papers.arxiv_2103_00875.twoOrRCliqueDecompColorableFor_of_erdosFaberLovaszFor`,
  `Papers.arxiv_2103_00875.twoOrRCliqueDecompProblem_of_erdosFaberLovaszConjecture`,
  `Papers.arxiv_2103_00875.twoOrRCliqueDecompColorableFor_sub_one`,
  `Papers.arxiv_2103_00875.twoOrRCliqueDecompProblem_four`,
  `Papers.arxiv_2103_00875.nearPencil_isTwoOrRCliqueDecomp`.

## Source correspondence

Corresponds to `EFLnote7DEC2021.tex`:
- Section 3 (``, lines 180–184):
  `chromaticNumber_eq_of_colorable_sharedIncidenceDecomp`,
  `chromaticNumber_eq_of_isCliqueDecompEdgeColoring`,
  `efl_cliqueDecomp_correspondence_summary`, and `efl_of_forall_top_cliqueDecomp`.
- Problem 1 (``, lines 186–188):
  `IsTwoOrRCliqueDecomp`, `TwoOrRCliqueDecompColorableFor`, `TwoOrRCliqueDecompProblem`,
  `twoOrRCliqueDecompProblem_of_erdosFaberLovaszConjecture`,
  `twoOrRCliqueDecompColorableFor_sub_one`, `twoOrRCliqueDecompProblem_four`, and
  `nearPencil_isTwoOrRCliqueDecomp`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2103_00875

/-! ### 1. Clique-Decompositions, Edge-Colorings, and EFL Equivalence -/

section CliqueDecompBridge

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}

/-- If the forward clique-decomposition `(familyIntersectionGraph Q, sharedIncidenceDecomp Q)`
admits an `n`-coloring, then `G.induce (sharedVertices Q)` is `n`-colorable and
`G.chromaticNumber = n` (for `1 ≤ n`). -/
theorem chromaticNumber_eq_of_colorable_sharedIncidenceDecomp
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n)
    (hcol : (cliqueDecompIntersectionGraph (sharedIncidenceDecomp Q)).Colorable n) :
    (G.induce (sharedVertices Q)).Colorable n ∧ G.chromaticNumber = n :=
  ⟨(hQ.colorable_induce_sharedVertices_iff_cliqueDecomp n).mpr hcol,
    (hQ.chromaticNumber_eq_iff_colorable_sharedIncidenceDecomp hn).mpr hcol⟩

/-- Equivalently, if `familyIntersectionGraph Q` admits a `(sharedIncidenceDecomp Q)`-compatible
edge `n`-coloring (`1 ≤ n`), then `G.induce (sharedVertices Q)` is `n`-colorable and
`G.chromaticNumber = n`. -/
theorem chromaticNumber_eq_of_isCliqueDecompEdgeColoring
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n)
    {ψ : (familyIntersectionGraph Q).EdgeLabeling (Fin n)}
    (hψ : (familyIntersectionGraph Q).IsCliqueDecompEdgeColoring
      (sharedIncidenceDecomp Q) ψ) :
    (G.induce (sharedVertices Q)).Colorable n ∧ G.chromaticNumber = n :=
  have hcol := hQ.isEdgeDisjointCliqueDecomp_sharedIncidenceDecomp
  chromaticNumber_eq_of_colorable_sharedIncidenceDecomp hQ hn
    ((hcol.colorable_intersectionGraph_iff_exists_edgeColoring n).mpr ⟨ψ, hψ⟩)

/-- Bidirectional correspondence between graphs in `EFL_n` and clique-decompositions on `Fin n`:
1. Every `(G, Q)` in `EFL_n` produces `(familyIntersectionGraph Q, sharedIncidenceDecomp Q)`, is
   isomorphic via a clique-preserving graph isomorphism to `cliqueDecompEFLGraph
   (sharedIncidenceDecomp Q)`, and satisfies `HasSharedMultiplicityTwo Q` iff every clique in
   `sharedIncidenceDecomp Q` has cardinality `2`.
2. Conversely, every clique-decomposition `(H, 𝒟)` on `Fin n` produces `cliqueDecompEFLGraph 𝒟` in
   `EFL_n` whose forward construction recovers `(H, 𝒟)`. -/
theorem efl_cliqueDecomp_correspondence_summary.{u} :
    (∀ ⦃V : Type u⦄ {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V},
      G.IsLinearNCliqueFamily Q →
      (familyIntersectionGraph Q).IsEdgeDisjointCliqueDecomp (sharedIncidenceDecomp Q) ∧
      (∃ ψ : G ≃g cliqueDecompEFLGraph (sharedIncidenceDecomp Q),
        ∀ i : Fin n, (Q i).map ψ.toEquiv.toEmbedding =
          cliqueDecompEFLCliques (sharedIncidenceDecomp Q) (Equiv.refl (Fin n)) i) ∧
      (HasSharedMultiplicityTwo Q ↔ ∀ d ∈ sharedIncidenceDecomp Q, d.card = 2)) ∧
    (∀ {n : ℕ} (H : SimpleGraph (Fin n)) (𝒟 : Finset (Finset (Fin n))),
      H.IsEdgeDisjointCliqueDecomp 𝒟 →
      (cliqueDecompEFLGraph 𝒟).IsEFLGraph n ∧
      familyIntersectionGraph (cliqueDecompEFLCliques 𝒟 (Equiv.refl (Fin n))) = H ∧
      sharedIncidenceDecomp (cliqueDecompEFLCliques 𝒟 (Equiv.refl (Fin n))) = 𝒟) := by
  refine ⟨fun ⦃V⦄ {G} {n} {Q} hQ ↦
      ⟨hQ.isEdgeDisjointCliqueDecomp_sharedIncidenceDecomp,
        hQ.exists_iso_cliqueDecompEFLGraph,
        hasSharedMultiplicityTwo_iff_forall_mem_sharedIncidenceDecomp_card_eq_two Q⟩,
    fun {n} H 𝒟 h𝒟 ↦ ⟨by simpa using h𝒟.isEFLGraph_cliqueDecompEFLGraph,
      h𝒟.familyIntersectionGraph_cliqueDecompEFLCliques,
      h𝒟.sharedIncidenceDecomp_cliqueDecompEFLCliques⟩⟩

/-- Showing that every clique-decomposition `(⊤, 𝒟)` of `K_n` admits an `n`-coloring is equivalent
to `ErdosFaberLovaszFor n` (`1 ≤ n`). -/
theorem efl_of_forall_top_cliqueDecomp {n : ℕ} (hn : 1 ≤ n) :
    (∀ 𝒟 : Finset (Finset (Fin n)),
      (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp 𝒟 →
      (cliqueDecompIntersectionGraph 𝒟).Colorable n) ↔ ErdosFaberLovaszFor n :=
  (erdosFaberLovaszFor_iff_forall_top_cliqueDecomp hn).symm

end CliqueDecompBridge

/-! ### 2. Problem 1: `(2, r)`-Clique-Decompositions of `K_n` -/

section ProblemOne

/-- Predicate asserting that every clique in `𝒟` is either a `2`-clique or an `r`-clique. -/
def IsTwoOrRCliqueDecomp (r : ℕ) {W : Type*} (𝒟 : Finset (Finset W)) : Prop :=
  ∀ D ∈ 𝒟, D.card = 2 ∨ D.card = r

/-- Definitional expansion of `IsTwoOrRCliqueDecomp`. -/
lemma isTwoOrRCliqueDecomp_def (r : ℕ) {W : Type*} (𝒟 : Finset (Finset W)) :
    IsTwoOrRCliqueDecomp r 𝒟 ↔ ∀ D ∈ 𝒟, D.card = 2 ∨ D.card = r := by
  rfl

/-- Logical characterization of `IsTwoOrRCliqueDecomp`. -/
@[simp, grind =]
theorem isTwoOrRCliqueDecomp_iff {r : ℕ} {W : Type*} {𝒟 : Finset (Finset W)} :
    IsTwoOrRCliqueDecomp r 𝒟 ↔ ∀ D ∈ 𝒟, D.card = 2 ∨ D.card = r := by
  rfl

/-- The `n`-colorability property for fixed `(n, r)`: every clique-decomposition `𝒟` of `K_n`
consisting solely of `2`-cliques and `r`-cliques admits an `n`-coloring. -/
def TwoOrRCliqueDecompColorableFor (n r : ℕ) : Prop :=
  ∀ 𝒟 : Finset (Finset (Fin n)),
    (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp 𝒟 →
    IsTwoOrRCliqueDecomp r 𝒟 →
    (cliqueDecompIntersectionGraph 𝒟).Colorable n

/-- Definitional expansion of `TwoOrRCliqueDecompColorableFor`. -/
lemma twoOrRCliqueDecompColorableFor_def (n r : ℕ) :
    TwoOrRCliqueDecompColorableFor n r ↔
      ∀ 𝒟 : Finset (Finset (Fin n)),
        (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp 𝒟 →
        IsTwoOrRCliqueDecomp r 𝒟 →
        (cliqueDecompIntersectionGraph 𝒟).Colorable n := by
  rfl

/-- Uniform `(2, r)`-clique-decomposition colorability statement: for all integers `n` and
`r ∈ {3, ..., n - 1}`, every `{2, r}`-clique-decomposition of `K_n` admits an `n`-coloring. -/
def TwoOrRCliqueDecompProblem : Prop :=
  ∀ n r : ℕ, 3 ≤ r → r ≤ n - 1 → TwoOrRCliqueDecompColorableFor n r

/-- Definitional expansion of `TwoOrRCliqueDecompProblem`. -/
lemma twoOrRCliqueDecompProblem_def :
    TwoOrRCliqueDecompProblem ↔
      ∀ n r : ℕ, 3 ≤ r → r ≤ n - 1 → TwoOrRCliqueDecompColorableFor n r := by
  rfl

/-- Conditional implication: `ErdosFaberLovaszFor n` (`1 ≤ n`) implies
`TwoOrRCliqueDecompColorableFor n r` for every `r`. -/
theorem twoOrRCliqueDecompColorableFor_of_erdosFaberLovaszFor {n r : ℕ} (hn : 1 ≤ n)
    (hEFL : ErdosFaberLovaszFor n) : TwoOrRCliqueDecompColorableFor n r := by
  intro 𝒟 h𝒟 _
  exact (erdosFaberLovaszFor_iff_forall_top_cliqueDecomp hn).mp hEFL 𝒟 h𝒟

/-- Conditional implication: `ErdosFaberLovaszConjecture` implies `TwoOrRCliqueDecompProblem`. -/
theorem twoOrRCliqueDecompProblem_of_erdosFaberLovaszConjecture
    (hEFL : ErdosFaberLovaszConjecture) : TwoOrRCliqueDecompProblem :=
  fun n _ hr hle ↦ twoOrRCliqueDecompColorableFor_of_erdosFaberLovaszFor (by omega)
    (erdosFaberLovaszConjecture_def.mp hEFL n (by omega))

/-- Unconditional boundary resolution for `r = n - 1` (`4 ≤ n`): every clique-decomposition `𝒟`
of `K_n` whose cliques all have size `2` or `n - 1` admits an `n`-coloring (either all cliques
have size `2` and Vizing's edge-coloring bound applies, or there is a unique `(n - 1)`-clique
leaving at most `n - 1` edge-cliques at the excluded vertex so `#𝒟 ≤ n`). -/
theorem twoOrRCliqueDecompColorableFor_sub_one {n : ℕ} (hn : 4 ≤ n) :
    TwoOrRCliqueDecompColorableFor n (n - 1) := by
  intro 𝒟 h𝒟 h2r
  classical
  by_cases hall2 : ∀ D ∈ 𝒟, D.card = 2
  · have hsingle := h𝒟.all_card_eq_two_iff_eq_singleEdgeCliqueDecomp.mp hall2
    rw [hsingle]
    have hvizing : (⊤ : SimpleGraph (Fin n)).lineGraph.Colorable n := by
      have h := (⊤ : SimpleGraph (Fin n)).colorable_lineGraph_maxDegree_add_one
      rwa [maxDegree_top, Fintype.card_fin, Nat.sub_add_cancel (by omega)] at h
    exact hvizing.of_hom
      (singleEdgeIntersectionGraphIsoLineGraph _).toHom
  · push Not at hall2
    obtain ⟨D₀, hD₀, hne2⟩ := hall2
    have hD₀_card : D₀.card = n - 1 := (h2r D₀ hD₀).resolve_left hne2
    have hrest2 : ∀ D ∈ 𝒟, D ≠ D₀ → D.card = 2 := by
      intro D hD hne
      rcases h2r D hD with h2 | hr
      · exact h2
      · exfalso
        have hinter := h𝒟.card_inter_le_one hD hD₀ hne
        have hunion : (D ∪ D₀).card ≤ n := by simpa using Finset.card_le_univ (D ∪ D₀)
        have hiu := Finset.card_union_add_card_inter D D₀
        omega
    have hcompl_card : (Finset.univ \ D₀).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hD₀_card]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl_card
    have hx_not : x ∉ D₀ := by
      have hx_mem : x ∈ Finset.univ \ D₀ := hx ▸ Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp hx_mem).2
    have hmem_x : ∀ D ∈ 𝒟.erase D₀, x ∈ D ∧ ∃ y ∈ D₀, y ∈ D ∧ D = {x, y} := by
      intro D hD
      obtain ⟨hne, hD𝒟⟩ := Finset.mem_erase.mp hD
      have h2 := hrest2 D hD𝒟 hne
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      by_cases hu : u ∈ D₀ <;> by_cases hv : v ∈ D₀
      · exfalso
        have hadj : (⊤ : SimpleGraph (Fin n)).Adj u v := huv
        obtain ⟨D', _, huniq⟩ := h𝒟.unique_mem_of_adj hadj
        exact hne ((huniq {u, v} ⟨hD𝒟, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).trans
          (huniq D₀ ⟨hD₀, hu, hv⟩).symm)
      · have hvx : v = x := by
          have hv_mem : v ∈ Finset.univ \ D₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          rwa [hx, Finset.mem_singleton] at hv_mem
        refine ⟨hvx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), u, hu,
          Finset.mem_insert_self _ _, ?_⟩
        rw [hvx, Finset.pair_comm]
      · have hux : u = x := by
          have hu_mem : u ∈ Finset.univ \ D₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
          rwa [hx, Finset.mem_singleton] at hu_mem
        refine ⟨hux ▸ Finset.mem_insert_self _ _, v, hv,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [hux]
      · have hux : u = x := by
          have hu_mem : u ∈ Finset.univ \ D₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
          rwa [hx, Finset.mem_singleton] at hu_mem
        have hvx : v = x := by
          have hv_mem : v ∈ Finset.univ \ D₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          rwa [hx, Finset.mem_singleton] at hv_mem
        exact False.elim (huv (hux.trans hvx.symm))
    let pick : Finset (Fin n) → Fin n := fun D ↦
      if h : D ∈ 𝒟.erase D₀ then (hmem_x D h).2.choose else x
    have hpick_eq : ∀ {D}, D ∈ 𝒟.erase D₀ →
        ∃ h : D ∈ 𝒟.erase D₀, pick D = (hmem_x D h).2.choose := fun hD ↦
      ⟨hD, by dsimp only [pick]; split_ifs; rfl⟩
    have hcard_erase : (𝒟.erase D₀).card ≤ D₀.card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro D hD
        rw [Finset.mem_coe] at hD ⊢
        obtain ⟨hD', hpeq⟩ := hpick_eq hD
        rw [hpeq]
        exact (hmem_x D hD').2.choose_spec.1
      · intro D₁ h₁ D₂ h₂ heq
        rw [Finset.mem_coe] at h₁ h₂
        obtain ⟨h₁', hpeq₁⟩ := hpick_eq h₁
        obtain ⟨h₂', hpeq₂⟩ := hpick_eq h₂
        rw [hpeq₁, hpeq₂] at heq
        have hD₁ := (Finset.mem_erase.mp h₁').2
        have hD₂ := (Finset.mem_erase.mp h₂').2
        have hx₁ := (hmem_x D₁ h₁').1
        have hx₂ := (hmem_x D₂ h₂').1
        have hy₁ := (hmem_x D₁ h₁').2.choose_spec.2.1
        have hy₂ := (hmem_x D₂ h₂').2.choose_spec.2.1
        have hxy_ne : (hmem_x D₁ h₁').2.choose ≠ x := fun h ↦
          hx_not (h ▸ (hmem_x D₁ h₁').2.choose_spec.1)
        by_contra hne12
        have hle := h𝒟.card_inter_le_one hD₁ hD₂ hne12
        have hsub : ({x, (hmem_x D₁ h₁').2.choose} : Finset (Fin n)) ⊆ D₁ ∩ D₂ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr ⟨hx₁, hx₂⟩
          · rw [Finset.mem_singleton.mp hz]
            exact Finset.mem_inter.mpr ⟨hy₁, heq ▸ hy₂⟩
        have h2 : 2 ≤ (D₁ ∩ D₂).card :=
          (Finset.card_pair hxy_ne.symm).symm ▸ Finset.card_le_card hsub
        omega
    have hcard_𝒟 : 𝒟.card ≤ n := by
      have hsum := Finset.card_erase_add_one hD₀
      omega
    have hcard_coe : Fintype.card ↥𝒟 ≤ n := by simpa using hcard_𝒟
    let f : ↥𝒟 → Fin n := fun D ↦
      ⟨(Fintype.equivFin ↥𝒟 D).val, lt_of_lt_of_le (Fintype.equivFin ↥𝒟 D).isLt hcard_coe⟩
    have hf : Function.Injective f := fun D₁ D₂ heq ↦ by
      have hval := congrArg Fin.val heq
      exact (Fintype.equivFin ↥𝒟).injective (Fin.ext hval)
    exact ⟨Coloring.mk f fun hadj heq ↦ hadj.1 (hf heq)⟩

/-- For `n = 4` (`3 ≤ r ≤ 4 - 1`, forcing `r = 3`), every `(2, r)`-clique-decomposition of `K_4`
admits a `4`-coloring unconditionally. -/
theorem twoOrRCliqueDecompProblem_four :
    ∀ r : ℕ, 3 ≤ r → r ≤ 4 - 1 → TwoOrRCliqueDecompColorableFor 4 r := by
  intro r hr1 hr2
  obtain rfl : r = 3 := by omega
  exact twoOrRCliqueDecompColorableFor_sub_one (by decide)

/-- The near-pencil decomposition `nearPencilCliqueDecomp` (`n ≥ 4`) witnesses a nontrivial
`(2, n - 1)`-clique decomposition of `K_n` attaining chromatic number `n`. -/
theorem nearPencil_isTwoOrRCliqueDecomp {n : ℕ} (hn : 4 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp
        (nearPencilCliqueDecomp (Nat.le_of_succ_le hn)) ∧
      IsTwoOrRCliqueDecomp (n - 1) (nearPencilCliqueDecomp (Nat.le_of_succ_le hn)) ∧
      (cliqueDecompIntersectionGraph
        (nearPencilCliqueDecomp (Nat.le_of_succ_le hn))).chromaticNumber = n := by
  refine ⟨isEdgeDisjointCliqueDecomp_top_nearPencilCliqueDecomp (Nat.le_of_succ_le hn),
    fun D hD ↦ ?_,
    chromaticNumber_cliqueDecompIntersectionGraph_nearPencilCliqueDecomp (Nat.le_of_succ_le hn)⟩
  rcases Finset.mem_insert.mp hD with rfl | hmem
  · right; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  · left
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
    exact Finset.card_pair (Finset.mem_erase.mp hi).1

end ProblemOne

end Papers.arxiv_2103_00875
