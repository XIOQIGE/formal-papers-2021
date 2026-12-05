module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Bravo, Florencia Cubría, Marcelo
   Fiori, Vilmar Trevisan, "Characterization of digraphs with three complementarity
   eigenvalues", arXiv:2112.04097 (v2), https://arxiv.org/abs/2112.04097, DOI:
   https://doi.org/10.1007/s10801-023-01218-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ComplementaritySpectrum

import Mathlib.Data.Set.Card
import Mathlib.Tactic.TFAE

/-!
# Preliminaries: Complementarity Spectrum and Cyclic Structure

Formalization of Section 2 of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan,
*Characterization of digraphs with three complementarity eigenvalues* (`arXiv:2112.04097v2`).

This module establishes the foundational Section 2 results on canonical `Digraph` carriers inside
`Papers.arxiv_2112_04097`:

1. Strict monotonicity of the adjacency spectral radius on proper subdigraphs of a strongly
   connected finite digraph (`lemma_proper_subdigraph_spectralRadius_lt`,
   `lemma_proper_induce_spectralRadius_lt`, `lemma_proper_sub_induce_spectralRadius_lt`,
   `lemma_proper_general_subdigraph_spectralRadius_lt`).
2. Induced strongly connected subdigraph characterization of the complementarity spectrum
   (`thm_complSpectrum_eq_induced_sc`) and its decomposition over strongly connected components
   (`prop_complSpectrum_eq_iUnion_scc`).
3. Three-way `List.TFAE` characterizations for digraphs with one (`#Π(D) = 1`) and two
   (`#Π(D) = 2`) complementarity eigenvalues (`thm_tfae_one_complEigenvalue`,
   `thm_tfae_two_complEigenvalues`).
4. Direct proof of the cyclic-structure characterization of strongly connected digraphs with three
   complementarity eigenvalues (`thm_three_complEigenvalues_necessary`,
   `directedCycle_three_counterexample_three_char`, `thm_three_complEigenvalues_iff`,
   `thm_three_complEigenvalues_iff_full`), together with degree-two refutation helpers for proper
   strongly connected induced subdigraphs.

Note: the literal reverse implication of Theorem 2.5 omits the condition that `D` is neither an
isolated vertex nor a directed cycle (`Nontrivial V` and `¬ D.IsCycleDigraph`), witnessed by
`directedCycle_three_counterexample_three_char`; adding these guards restores the equivalence
(`thm_three_complEigenvalues_iff`, `thm_three_complEigenvalues_iff_full`).

## Main declarations

- `Papers.arxiv_2112_04097.lemma_proper_subdigraph_spectralRadius_lt`,
  `Papers.arxiv_2112_04097.lemma_proper_induce_spectralRadius_lt`,
  `Papers.arxiv_2112_04097.lemma_proper_sub_induce_spectralRadius_lt`,
  `Papers.arxiv_2112_04097.lemma_proper_general_subdigraph_spectralRadius_lt`
- `Papers.arxiv_2112_04097.thm_complSpectrum_eq_induced_sc`,
  `Papers.arxiv_2112_04097.prop_complSpectrum_eq_iUnion_scc`
- `Papers.arxiv_2112_04097.thm_tfae_one_complEigenvalue`,
  `Papers.arxiv_2112_04097.thm_tfae_two_complEigenvalues`
- `Papers.arxiv_2112_04097.thm_three_complEigenvalues_necessary`,
  `Papers.arxiv_2112_04097.directedCycle_three_counterexample_three_char`,
  `Papers.arxiv_2112_04097.thm_three_complEigenvalues_iff`,
  `Papers.arxiv_2112_04097.thm_three_complEigenvalues_iff_full`
- `Papers.arxiv_2112_04097.IsCycleDigraph_outDegree_eq_one`,
  `Papers.arxiv_2112_04097.IsCycleDigraph_inDegree_eq_one`,
  `Papers.arxiv_2112_04097.not_ncard_complSpectrum_eq_three_of_induce_two_out_adj`,
  `Papers.arxiv_2112_04097.not_ncard_complSpectrum_eq_three_of_induce_two_in_adj`

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 2):
  - Lemma 2.1 (`\label{lem:sub}`): `lemma_proper_subdigraph_spectralRadius_lt`,
    `lemma_proper_induce_spectralRadius_lt`,
    `lemma_proper_sub_induce_spectralRadius_lt`,
    `lemma_proper_general_subdigraph_spectralRadius_lt`.
  - Theorem 2.2 (`\label{compl_spect_induced_subdigraphs}`): `thm_complSpectrum_eq_induced_sc`.
  - Proposition 2.3 (`\label{prop:strong}`): `prop_complSpectrum_eq_iUnion_scc`.
  - Theorem 2.4 (`\label{tm:char}`): `thm_tfae_one_complEigenvalue`,
    `thm_tfae_two_complEigenvalues`.
  - Theorem 2.5 (`\label{caracterizacion}`): `thm_three_complEigenvalues_necessary`,
    `directedCycle_three_counterexample_three_char`,
    `thm_three_complEigenvalues_iff`,
    `thm_three_complEigenvalues_iff_full`.
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section Section2Preliminaries

variable {V : Type*}

/-- Any proper spanning subdigraph `H < D` of a loopless strongly connected finite digraph has
strictly smaller adjacency spectral radius (`H.spectralRadius < D.spectralRadius`). -/
theorem lemma_proper_subdigraph_spectralRadius_lt [Fintype V]
    {H D : Digraph V} (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hlt : H < D) :
    H.spectralRadius < D.spectralRadius := by
  have hex : ∃ u v : V, D.Adj u v ∧ ¬ H.Adj u v := by
    by_contra hno
    push Not at hno
    exact hlt.ne (le_antisymm hlt.le fun u v huv ↦ hno u v huv)
  obtain ⟨u, v, huv, _⟩ := hex
  have _ : Nontrivial V := ⟨⟨u, v, fun h ↦ hL u (h ▸ huv)⟩⟩
  exact hD.spectralRadius_lt_of_lt_right hlt

/-- Any proper induced subdigraph `D.induce S` (`S ≠ Set.univ`) of a strongly connected finite
digraph on at least two vertices has strictly smaller adjacency spectral radius. -/
theorem lemma_proper_induce_spectralRadius_lt [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) {S : Set V} [Fintype S] (hS : S ≠ Set.univ) :
    (D.induce S).spectralRadius < D.spectralRadius := by
  classical
  let S' : Finset V := S.toFinset
  have hS'_ne : S' ≠ Finset.univ := fun hU ↦ hS (by simpa [S', Set.toFinset_eq_univ] using hU)
  let e : S' ≃ S :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hiso : (D.induce (S' : Set V)).Iso (D.induce S) :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp only [induce_adj]; rfl }
  rw [← hiso.spectralRadius_eq]
  exact hD.spectralRadius_induce_lt hS'_ne

/-- Any subdigraph `H ≤ D.induce S` on a proper vertex subset `S ≠ Set.univ` of a strongly
connected finite digraph on at least two vertices satisfies `H.spectralRadius < D.spectralRadius`.
-/
theorem lemma_proper_sub_induce_spectralRadius_lt [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) {S : Set V} [Fintype S]
    (hS : S ≠ Set.univ) {H : Digraph S} (hHD : H ≤ D.induce S) :
    H.spectralRadius < D.spectralRadius :=
  (spectralRadius_mono hHD).trans_lt (lemma_proper_induce_spectralRadius_lt hD hS)

/-- General subdigraph form of `\label{lem:sub}` matching Section 2's definition of a proper
subdigraph `(S, E')` (`S ⊆ V`, `H ≤ D.induce S`, and at least one arc of `D` absent from `H`): for
any loopless strongly connected finite digraph `D`, `H.spectralRadius < D.spectralRadius`. -/
theorem lemma_proper_general_subdigraph_spectralRadius_lt [Fintype V]
    {D : Digraph V} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    {S : Set V} [Fintype S] {H : Digraph S} (hHD : H ≤ D.induce S)
    (hproper : ∃ u v : V, D.Adj u v ∧ ¬ ∃ (hu : u ∈ S) (hv : v ∈ S), H.Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    H.spectralRadius < D.spectralRadius := by
  obtain ⟨u₀, v₀, huv₀, hnotH⟩ := hproper
  have _ : Nontrivial V := ⟨⟨u₀, v₀, fun h ↦ hL u₀ (h ▸ huv₀)⟩⟩
  by_cases hSU : S = Set.univ
  · let H' : Digraph V :=
      { Adj := fun a b ↦ H.Adj ⟨a, hSU ▸ Set.mem_univ a⟩ ⟨b, hSU ▸ Set.mem_univ b⟩ }
    have hiso : H.Iso H' :=
      { toEquiv :=
          { toFun := fun x ↦ x.1
            invFun := fun a ↦ ⟨a, hSU ▸ Set.mem_univ a⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := by
          intro a b
          change H.Adj ⟨a.1, _⟩ ⟨b.1, _⟩ ↔ H.Adj a b
          rfl }
    have hle : H' ≤ D := fun a b hab ↦ induce_adj.mp (hHD hab)
    have hlt : H' < D := lt_of_le_of_ne hle fun heq ↦ by
      have hadjH' : H'.Adj u₀ v₀ := heq ▸ huv₀
      exact hnotH ⟨hSU ▸ Set.mem_univ u₀, hSU ▸ Set.mem_univ v₀, hadjH'⟩
    rw [hiso.spectralRadius_eq]
    exact hD.spectralRadius_lt_of_lt_right hlt
  · exact lemma_proper_sub_induce_spectralRadius_lt hD hSU hHD

/-- The complementarity spectrum of a finite digraph equals the set of spectral radii of its
nonempty strongly connected induced subdigraphs. -/
theorem thm_complSpectrum_eq_induced_sc [Fintype V] (D : Digraph V) :
    D.complSpectrum =
      {r : ℝ | ∃ (S : Set V) (_ : Fintype S),
        S.Nonempty ∧ (D.induce S).IsStronglyConnected ∧ (D.induce S).spectralRadius = r} :=
  D.complSpectrum_eq_image_stronglyConnected

/-- The complementarity spectrum of a finite digraph equals the union of the complementarity
spectra of the subdigraphs induced on its strongly connected components. -/
theorem prop_complSpectrum_eq_iUnion_scc [Fintype V] (D : Digraph V) :
    D.complSpectrum = ⋃ C : D.SCC, (D.induce (C.finset : Set V)).complSpectrum :=
  D.complSpectrum_eq_iUnion_scc

/-- Characterization of finite loopless digraphs on a nonempty vertex type having one
complementarity eigenvalue (`#Π(D) = 1`): `D.complSpectrum = {0}`, `D.complSpectrum.ncard = 1`,
and `D.IsAcyclic` are mutually equivalent. -/
theorem thm_tfae_one_complEigenvalue [Fintype V] [Nonempty V] {D : Digraph V}
    (hL : D.IsLoopless) :
    List.TFAE [
      D.complSpectrum = {0},
      D.complSpectrum.ncard = 1,
      D.IsAcyclic
    ] :=
  tfae_complSpectrum_eq_singleton_zero hL

/-- Characterization of finite loopless digraphs having two complementarity eigenvalues
(`#Π(D) = 2`): `D.complSpectrum = {0, 1}`, `D.complSpectrum.ncard = 2`, and the condition that
`D` is not acyclic and every strongly connected component is a singleton or a directed cycle
digraph are mutually equivalent. -/
theorem thm_tfae_two_complEigenvalues [Fintype V] {D : Digraph V} (hL : D.IsLoopless) :
    List.TFAE [
      D.complSpectrum = {0, 1},
      D.complSpectrum.ncard = 2,
      ¬ D.IsAcyclic ∧
        ∀ C : D.SCC, Subsingleton C.carrier ∨ (D.induce (C.finset : Set V)).IsCycleDigraph
    ] :=
  tfae_complSpectrum_eq_zero_one hL

/-- Necessary condition for `#Π(D) = 3` (forward direction of `\label{caracterizacion}`): if a
finite loopless strongly connected digraph `D` has three complementarity eigenvalues, then
`Nontrivial V`, `¬ D.IsCycleDigraph`, `1 < D.spectralRadius`,
`D.complSpectrum = {0, 1, D.spectralRadius}`, and every nonempty proper strongly connected induced
subdigraph of `D` is a singleton or a directed cycle digraph. -/
theorem thm_three_complEigenvalues_necessary [Fintype V] {D : Digraph V} (hL : D.IsLoopless)
    (hD : D.IsStronglyConnected) (hcard : D.complSpectrum.ncard = 3) :
    Nontrivial V ∧ ¬ D.IsCycleDigraph ∧ 1 < D.spectralRadius ∧
      D.complSpectrum = {0, 1, D.spectralRadius} ∧
      ∀ S : Set V, S.Nonempty → S ≠ Set.univ → (D.induce S).IsStronglyConnected →
        Subsingleton S ∨ (D.induce S).IsCycleDigraph := by
  classical
  -- Step 1: `V` has at least two vertices; otherwise `D` is empty (`#Π = 0`) or acyclic (`#Π = 1`).
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    rcases isEmpty_or_nonempty V with hE | hNE
    · rw [D.complSpectrum_isEmpty, Set.ncard_empty] at hcard; omega
    · have hacyc : D.IsAcyclic := fun v hv ↦ by
        obtain ⟨u, huv, _⟩ := TransGen.head'_iff.mp hv
        exact hL v (Subsingleton.elim u v ▸ huv)
      have h1 := ((thm_tfae_one_complEigenvalue hL).out 3 2).mp hacyc
      omega
  -- Step 2: By `\label{tm:char}`(1), `D` is not acyclic, so `0, 1 ∈ Π(D)`; nor is `D` a cycle.
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦ by
    have h1 := ((thm_tfae_one_complEigenvalue hL).out 3 2).mp hacyc
    omega
  have hnotC : ¬ D.IsCycleDigraph := fun hcyc ↦ by
    have h2 : D.complSpectrum.ncard = 2 := by
      rw [hcyc.complSpectrum_eq, Set.ncard_pair zero_ne_one]
    omega
  have h1ρ : 1 < D.spectralRadius := hD.one_lt_spectralRadius_iff_not_isCycleDigraph.mpr hnotC
  have hsub01ρ : ({0, 1, D.spectralRadius} : Set ℝ) ⊆ D.complSpectrum := by
    rintro r (rfl | rfl | rfl)
    · exact zero_mem_complSpectrum_of_isLoopless hL
    · exact one_mem_complSpectrum_of_not_isAcyclic hL hnot_acyc
    · exact D.spectralRadius_mem_complSpectrum
  have hcard01ρ : ({0, 1, D.spectralRadius} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (by linarith)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    push Not
    exact ⟨by norm_num, by linarith⟩
  have h01ρ : D.complSpectrum = {0, 1, D.spectralRadius} :=
    (Set.eq_of_subset_of_ncard_le hsub01ρ (by rw [hcard, hcard01ρ])
      D.complSpectrum_finite).symm
  -- Step 3: Any proper induced SC subdigraph `D'` neither singleton nor cycle would satisfy
  -- `1 < ρ(D') < ρ(D)`, forcing `#Π(D) ≥ 4`, contradicting `#Π(D) = 3`.
  refine ⟨hnt, hnotC, h1ρ, h01ρ, fun S hSne hSU hSsc ↦ ?_⟩
  rcases subsingleton_or_nontrivial S with hsub | hntS
  · exact Or.inl hsub
  · right
    by_contra hnotS_cyc
    have h1_lt_S : 1 < (D.induce S).spectralRadius :=
      hSsc.one_lt_spectralRadius_iff_not_isCycleDigraph.mpr hnotS_cyc
    have hS_lt_ρ : (D.induce S).spectralRadius < D.spectralRadius :=
      lemma_proper_induce_spectralRadius_lt hD hSU
    have hS_mem : (D.induce S).spectralRadius ∈ ({0, 1, D.spectralRadius} : Set ℝ) := by
      rw [← h01ρ]
      exact D.spectralRadius_induce_mem_complSpectrum hSne
    rcases hS_mem with h0 | h1 | hρ
    · linarith
    · linarith
    · rw [Set.mem_singleton_iff] at hρ
      linarith

/-- Sharpness counterexample to the literal reverse implication of `\label{caracterizacion}`:
`directedCycle 3` on `Fin 3` is a finite loopless strongly connected digraph whose nonempty proper
strongly connected induced subdigraphs are all singletons, yet its complementarity spectrum is
`{0, 1}` of cardinality `2 ≠ 3`. -/
theorem directedCycle_three_counterexample_three_char :
    (directedCycle 3).IsLoopless ∧
      (directedCycle 3).IsStronglyConnected ∧
      Nontrivial (Fin 3) ∧
      (∀ S : Set (Fin 3), S.Nonempty → S ≠ Set.univ →
        ((directedCycle 3).induce S).IsStronglyConnected →
        Subsingleton S ∨ ((directedCycle 3).induce S).IsCycleDigraph) ∧
      (directedCycle 3).complSpectrum.ncard ≠ 3 := by
  obtain ⟨hL, hsc, hsub, _, hcard⟩ := directedCycle_three_complSpectrum
  refine ⟨hL, hsc, inferInstance, fun S hSne hSU hSsc ↦ Or.inl (hsub S hSne hSU hSsc), ?_⟩
  omega

/-- Sharp characterization of `#Π(D) = 3` (`\label{caracterizacion}`): a finite loopless strongly
connected digraph on at least two vertices that is not a directed cycle has three complementarity
eigenvalues if and only if every nonempty proper strongly connected induced subdigraph is a
singleton or a directed cycle digraph. -/
theorem thm_three_complEigenvalues_iff [Fintype V] [Nontrivial V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hnotC : ¬ D.IsCycleDigraph) :
    D.complSpectrum.ncard = 3 ↔
      ∀ S : Set V, S.Nonempty → S ≠ Set.univ → (D.induce S).IsStronglyConnected →
        Subsingleton S ∨ (D.induce S).IsCycleDigraph := by
  classical
  refine ⟨fun hcard ↦ (thm_three_complEigenvalues_necessary hL hD hcard).2.2.2.2, fun hall ↦ ?_⟩
  -- Following lines 223–224: `D` is strongly connected on ≥ 2 vertices and not a cycle, so
  -- `1 < ρ(D)`, `0, 1 ∈ Π(D)`, and every proper SC induced subdigraph contributes `0` or `1`.
  have h1ρ : 1 < D.spectralRadius := hD.one_lt_spectralRadius_iff_not_isCycleDigraph.mpr hnotC
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦ by linarith [hacyc.spectralRadius_eq_zero]
  have h01ρ : D.complSpectrum = {0, 1, D.spectralRadius} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro r hr
      rw [thm_complSpectrum_eq_induced_sc] at hr
      obtain ⟨S, _, hSne, hSsc, rfl⟩ := hr
      by_cases hU : S = Set.univ
      · subst hU
        have hiso : (D.induce Set.univ).Iso D :=
          { toEquiv := Equiv.Set.univ V
            map_rel_iff' := by intro a b; simp only [induce_adj]; rfl }
        simp [hiso.spectralRadius_eq]
      · rcases hall S hSne hU hSsc with hsub | hcyc
        · have hacycS : (D.induce S).IsAcyclic := fun v hv ↦ by
            obtain ⟨u, huv, _⟩ := TransGen.head'_iff.mp hv
            exact (hL.induce S) v (Subsingleton.elim u v ▸ huv)
          simp [hacycS.spectralRadius_eq_zero]
        · simp [hcyc.spectralRadius_eq_one]
    · rintro r (rfl | rfl | rfl)
      · exact zero_mem_complSpectrum_of_isLoopless hL
      · exact one_mem_complSpectrum_of_not_isAcyclic hL hnot_acyc
      · exact D.spectralRadius_mem_complSpectrum
  rw [h01ρ, Set.ncard_insert_of_notMem, Set.ncard_pair (by linarith)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  push Not
  exact ⟨by norm_num, by linarith⟩

/-- Unconditional equivalence form of `\label{caracterizacion}` on any finite loopless strongly
connected digraph `D`: `D` has three complementarity eigenvalues if and only if `V` is nontrivial,
`D` is not a directed cycle, and every nonempty proper strongly connected induced subdigraph of `D`
is a singleton or a directed cycle digraph. -/
theorem thm_three_complEigenvalues_iff_full [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) :
    D.complSpectrum.ncard = 3 ↔
      Nontrivial V ∧ ¬ D.IsCycleDigraph ∧
        ∀ S : Set V, S.Nonempty → S ≠ Set.univ → (D.induce S).IsStronglyConnected →
          Subsingleton S ∨ (D.induce S).IsCycleDigraph := by
  constructor
  · intro hcard
    obtain ⟨hnt, hnotC, _, _, hall⟩ := thm_three_complEigenvalues_necessary hL hD hcard
    exact ⟨hnt, hnotC, hall⟩
  · rintro ⟨hnt, hnotC, hall⟩
    exact (thm_three_complEigenvalues_iff hL hD hnotC).mpr hall

end Section2Preliminaries

section Helpers

variable {V : Type*}

/-- Every vertex of a finite directed cycle digraph has out-degree `1`. -/
theorem IsCycleDigraph_outDegree_eq_one [Fintype V] {D : Digraph V}
    (hD : D.IsCycleDigraph) (v : V) : D.outDegree v = 1 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hD
  rw [← φ.outDegree_eq v, outDegree_directedCycle (by omega)]

/-- Every vertex of a finite directed cycle digraph has in-degree `1`. -/
theorem IsCycleDigraph_inDegree_eq_one [Fintype V] {D : Digraph V}
    (hD : D.IsCycleDigraph) (v : V) : D.inDegree v = 1 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hD
  rw [← φ.inDegree_eq v, inDegree_directedCycle (by omega)]

/-- If a finite loopless strongly connected digraph `D` admits a nonempty proper strongly connected
induced subdigraph `D.induce S` having a vertex of out-degree at least `2`, then
`D.complSpectrum.ncard ≠ 3`. -/
theorem not_ncard_complSpectrum_eq_three_of_induce_outDegree_ge_two [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) {S : Set V} [Fintype S]
    (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : (D.induce S).IsStronglyConnected) {u : S} (hdeg : 2 ≤ (D.induce S).outDegree u) :
    D.complSpectrum.ncard ≠ 3 := by
  classical
  intro hcard
  have hall := (thm_three_complEigenvalues_necessary hL hD hcard).2.2.2.2
  rcases hall S hSne hSU hSsc with hsub | hcyc
  · rw [outDegree_eq_card_filter] at hdeg
    have hle1 : (Finset.univ.filter fun w : S ↦ (D.induce S).Adj u w).card ≤ 1 := by
      have hsub' : (Finset.univ.filter fun w : S ↦ (D.induce S).Adj u w).card ≤
          (Finset.univ : Finset S).card := Finset.card_le_univ _
      have hcard1 : (Finset.univ : Finset S).card ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr hsub
      exact hsub'.trans hcard1
    omega
  · have h1 := IsCycleDigraph_outDegree_eq_one hcyc u
    omega

/-- If a finite loopless strongly connected digraph `D` admits a nonempty proper strongly connected
induced subdigraph `D.induce S` having a vertex of in-degree at least `2`, then
`D.complSpectrum.ncard ≠ 3`. -/
theorem not_ncard_complSpectrum_eq_three_of_induce_inDegree_ge_two [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) {S : Set V} [Fintype S]
    (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : (D.induce S).IsStronglyConnected) {u : S} (hdeg : 2 ≤ (D.induce S).inDegree u) :
    D.complSpectrum.ncard ≠ 3 := by
  classical
  intro hcard
  have hall := (thm_three_complEigenvalues_necessary hL hD hcard).2.2.2.2
  rcases hall S hSne hSU hSsc with hsub | hcyc
  · rw [inDegree_eq_card_filter] at hdeg
    have hle1 : (Finset.univ.filter fun w : S ↦ (D.induce S).Adj w u).card ≤ 1 := by
      have hsub' : (Finset.univ.filter fun w : S ↦ (D.induce S).Adj w u).card ≤
          (Finset.univ : Finset S).card := Finset.card_le_univ _
      have hcard1 : (Finset.univ : Finset S).card ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr hsub
      exact hsub'.trans hcard1
    omega
  · have h1 := IsCycleDigraph_inDegree_eq_one hcyc u
    omega

/-- Convenient out-degree witness for `not_ncard_complSpectrum_eq_three_of_induce_outDegree_ge_two`
from two distinct out-neighbors `v₁, v₂ ∈ S` of `u ∈ S`. -/
theorem not_ncard_complSpectrum_eq_three_of_induce_two_out_adj [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) {S : Set V} (hSne : S.Nonempty)
    (hSU : S ≠ Set.univ) (hSsc : (D.induce S).IsStronglyConnected) {u v₁ v₂ : S}
    (hne : v₁ ≠ v₂) (h1 : D.Adj u.1 v₁.1) (h2 : D.Adj u.1 v₂.1) :
    D.complSpectrum.ncard ≠ 3 := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  refine not_ncard_complSpectrum_eq_three_of_induce_outDegree_ge_two hL hD hSne hSU hSsc
    (u := u) ?_
  rw [outDegree_eq_card_filter]
  have hsub : ({v₁, v₂} : Finset S) ⊆ Finset.univ.filter fun w : S ↦ (D.induce S).Adj u w := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hw with rfl | rfl
    · exact induce_adj.mpr h1
    · exact induce_adj.mpr h2
  calc 2 = ({v₁, v₂} : Finset S).card := (Finset.card_pair hne).symm
    _ ≤ (Finset.univ.filter fun w : S ↦ (D.induce S).Adj u w).card := Finset.card_le_card hsub

/-- Convenient in-degree witness for `not_ncard_complSpectrum_eq_three_of_induce_inDegree_ge_two`
from two distinct in-neighbors `v₁, v₂ ∈ S` of `u ∈ S`. -/
theorem not_ncard_complSpectrum_eq_three_of_induce_two_in_adj [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) {S : Set V} (hSne : S.Nonempty)
    (hSU : S ≠ Set.univ) (hSsc : (D.induce S).IsStronglyConnected) {u v₁ v₂ : S}
    (hne : v₁ ≠ v₂) (h1 : D.Adj v₁.1 u.1) (h2 : D.Adj v₂.1 u.1) :
    D.complSpectrum.ncard ≠ 3 := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  refine not_ncard_complSpectrum_eq_three_of_induce_inDegree_ge_two hL hD hSne hSU hSsc
    (u := u) ?_
  rw [inDegree_eq_card_filter]
  have hsub : ({v₁, v₂} : Finset S) ⊆ Finset.univ.filter fun w : S ↦ (D.induce S).Adj w u := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hw with rfl | rfl
    · exact induce_adj.mpr h1
    · exact induce_adj.mpr h2
  calc 2 = ({v₁, v₂} : Finset S).card := (Finset.card_pair hne).symm
    _ ≤ (Finset.univ.filter fun w : S ↦ (D.induce S).Adj w u).card := Finset.card_le_card hsub

/-- Reachability along a cyclically indexed walk `f : Fin m → V` (`0 < m`) satisfying
`D.Adj (f i) (f ((i + 1) % m))` for every `i`. -/
theorem reflTransGen_cycle_of_succ {D : Digraph V} {m : ℕ} (hm : 0 < m)
    (f : Fin m → V)
    (hstep : ∀ i : Fin m, D.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))
    (a b : Fin m) : ReflTransGen D.Adj (f a) (f b) := by
  have hwalk : ∀ k : ℕ, ReflTransGen D.Adj (f a) (f ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩) := by
    intro k
    induction k with
    | zero =>
      have ha : (⟨(a.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
      rw [ha]
    | succ k ih =>
      let mid : Fin m := ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩
      have hadj := hstep mid
      have hnxt : (⟨(mid.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(a.val + (k + 1)) % m, Nat.mod_lt _ hm⟩ := by
        ext
        dsimp [mid]
        rw [Nat.mod_add_mod, add_assoc]
      rw [hnxt] at hadj
      exact ih.tail hadj
  let d : ℕ := (b.val + m - a.val) % m
  have hmod : (a.val + d) % m = b.val := by
    dsimp [d]
    have ha := a.isLt
    have hb := b.isLt
    rw [Nat.add_mod_mod, show a.val + (b.val + m - a.val) = b.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have heq : (⟨(a.val + d) % m, Nat.mod_lt _ hm⟩ : Fin m) = b := Fin.ext hmod
  rw [← heq]
  exact hwalk d

end Helpers

end Papers.arxiv_2112_04097
