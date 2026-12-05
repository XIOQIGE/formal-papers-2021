module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Sanitt, John Talbot, "The density
   Tur\'an problem for hypergraphs", arXiv:2108.13709, https://arxiv.org/abs/2108.13709.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Pi

/-!
# Blow-Ups, Transversals, Disjoint Degree, and Critical Edge Density (`arXiv:2108.13709`)

Formalization of the foundational `k`-uniform hypergraph invariants, complete and partial
blow-ups, `H`-transversals, partial `H`-transversals, edge and blow-up densities, and critical
edge density from Section 1 (`sec:introduction`) of Adam Sanitt and John Talbot,
*"The density Turán problem for hypergraphs"* (`arXiv:2108.13709`).

## Main declarations

- **Hypergraph links and disjoint degree**: `Papers.arxiv_2108_13709.link`,
  `Papers.arxiv_2108_13709.disjointDegree`, `Papers.arxiv_2108_13709.maxDisjointDegree`,
  `Papers.arxiv_2108_13709.maxDisjointDegree_le_maxDegree`,
  `Papers.arxiv_2108_13709.maxDisjointDegree_eq_maxDegree_of_two`,
  `Papers.arxiv_2108_13709.maxDisjointDegree_eq_maxDegree_of_isLinear`.
- **Blow-ups and transversals**: `Papers.arxiv_2108_13709.completeBlowUp`,
  `Papers.arxiv_2108_13709.IsBlowUp`, `Papers.arxiv_2108_13709.uniformCompleteBlowUp`,
  `Papers.arxiv_2108_13709.IsTransversal`, `Papers.arxiv_2108_13709.HasTransversal`,
  `Papers.arxiv_2108_13709.IsPartialTransversal`.
- **Edge density and critical edge density**: `Papers.arxiv_2108_13709.edgeDensityAt`,
  `Papers.arxiv_2108_13709.blowUpDensity`, `Papers.arxiv_2108_13709.criticalEdgeDensity`.

## Source correspondence

- `arxiv.tex`:
  - Section 1 (`sec:introduction`, lines 52–74): `link`, `disjointDegree`, `maxDisjointDegree`,
    `completeBlowUp`, `IsBlowUp`, `uniformCompleteBlowUp`, `IsTransversal`, `HasTransversal`,
    `edgeDensityAt`, `blowUpDensity`, `criticalEdgeDensity`.
  - Section 4 (`proof:sec`, lines 221–222): `IsPartialTransversal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

/-! ### Hypergraph links and disjoint degree -/

section DisjointDegree

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- The **link** (or **neighbourhood**) `Γ_H(v) = {B ∈ (V choose (k - 1)) | {v} ∪ B ∈ E(H)}`
of a vertex `v` in a `k`-uniform hypergraph `H`. -/
def link (H : UniformHypergraph k V) (v : V) : Finset (Finset V) :=
  (H.edges.filter (v ∈ ·)).image (·.erase v)

/-- Definitional unfolding of `link H v`. -/
lemma link_def (H : UniformHypergraph k V) (v : V) :
    link H v = (H.edges.filter (v ∈ ·)).image (·.erase v) := by rfl

/-- Membership characterization for `link H v`: `B ∈ link H v` iff `v ∉ B` and `insert v B` is
an edge of `H`. -/
@[simp, grind =]
theorem mem_link_iff {H : UniformHypergraph k V} {v : V} {B : Finset V} :
    B ∈ link H v ↔ v ∉ B ∧ insert v B ∈ H.edges := by
  rw [link_def, mem_image]
  refine ⟨?_, fun ⟨hv, he⟩ ↦ ⟨insert v B, mem_filter.mpr ⟨he, mem_insert_self v B⟩,
    erase_insert hv⟩⟩
  rintro ⟨e, he, rfl⟩; rcases mem_filter.mp he with ⟨heH, hve⟩
  exact ⟨notMem_erase v e, by rwa [insert_erase hve]⟩

/-- Every finset in `link H v` avoids `v`. -/
lemma notMem_of_mem_link {H : UniformHypergraph k V} {v : V} {B : Finset V}
    (hB : B ∈ link H v) : v ∉ B := (mem_link_iff.mp hB).1

/-- Every finset in `link H v` has cardinality `k - 1`. -/
lemma card_eq_of_mem_link {H : UniformHypergraph k V} {v : V} {B : Finset V}
    (hB : B ∈ link H v) : #B = k - 1 := by
  rcases mem_link_iff.mp hB with ⟨hv, he⟩
  have hc := H.edge_card _ he; rw [card_insert_of_notMem hv] at hc; omega

/-- The link of `v` has cardinality equal to `H.degree v`. -/
theorem card_link_eq_degree (H : UniformHypergraph k V) (v : V) : #(link H v) = H.degree v := by
  rw [link_def, degree_def, incEdges_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  rw [← insert_erase (mem_filter.mp he₁).2, ← insert_erase (mem_filter.mp he₂).2, hEq]

/-- The **disjoint degree** of `v` in `H`: the maximum size of a pairwise disjoint subcollection
of `link H v`. -/
def disjointDegree (H : UniformHypergraph k V) (v : V) : ℕ :=
  ((link H v).powerset.filter fun S ↦ ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → Disjoint B₁ B₂).sup
    Finset.card

/-- Definitional unfolding of `disjointDegree H v`. -/
lemma disjointDegree_def (H : UniformHypergraph k V) (v : V) :
    disjointDegree H v = ((link H v).powerset.filter fun S ↦
      ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → Disjoint B₁ B₂).sup Finset.card := by rfl

private lemma mem_disjointDegree_filter_iff {H : UniformHypergraph k V} {v : V}
    {S : Finset (Finset V)} :
    S ∈ (link H v).powerset.filter (fun S ↦ ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → Disjoint B₁ B₂) ↔
      S ⊆ link H v ∧ (S : Set (Finset V)).PairwiseDisjoint id :=
  mem_filter.trans (and_congr_left fun _ ↦ mem_powerset)

/-- Any pairwise disjoint subcollection of `link H v` has size at most `disjointDegree H v`. -/
lemma card_le_disjointDegree_of_subset {H : UniformHypergraph k V} {v : V}
    {S : Finset (Finset V)} (hS : S ⊆ link H v)
    (hdisj : (S : Set (Finset V)).PairwiseDisjoint id) : #S ≤ disjointDegree H v :=
  disjointDegree_def H v ▸ le_sup (mem_disjointDegree_filter_iff.mpr ⟨hS, hdisj⟩)

private lemma exists_subset_link_card_eq_disjointDegree (H : UniformHypergraph k V) (v : V) :
    ∃ S ⊆ link H v, (S : Set (Finset V)).PairwiseDisjoint id ∧ #S = disjointDegree H v := by
  let P := (link H v).powerset.filter fun S ↦ ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → Disjoint B₁ B₂
  have hne : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨S, hSP, hSmax⟩ := exists_mem_eq_sup P hne Finset.card
  rcases mem_disjointDegree_filter_iff.mp hSP with ⟨hSsub, hSdisj⟩
  exact ⟨S, hSsub, hSdisj, hSmax.symm⟩

/-- For `2 ≤ k`, `j ≤ disjointDegree H v` iff there exist `j` pairwise disjoint sets in
`link H v`. -/
theorem le_disjointDegree_iff_exists_fin (hk : 2 ≤ k) {H : UniformHypergraph k V} {v : V}
    {j : ℕ} :
    j ≤ disjointDegree H v ↔
      ∃ B : Fin j → Finset V, (∀ i, B i ∈ link H v) ∧ Pairwise (Disjoint on B) := by
  constructor
  · intro hj
    obtain ⟨S, hSsub, hSdisj, hScard⟩ := exists_subset_link_card_eq_disjointDegree H v
    obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq (hScard ▸ hj)
    let e : Fin j ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    exact ⟨fun i ↦ (e i).1, fun i ↦ hSsub (hTS (e i).2), fun i₁ i₂ hne ↦
      hSdisj (hTS (e i₁).2) (hTS (e i₂).2) (Subtype.coe_ne_coe.mpr (e.injective.ne hne))⟩
  · rintro ⟨B, hBlink, hBdisj⟩
    have hinj : Function.Injective B := fun i₁ i₂ hEq ↦ by
      by_contra hne; have hdisj : Disjoint (B i₁) (B i₂) := hBdisj hne
      rw [hEq, disjoint_self_iff_empty] at hdisj
      have hcard := card_eq_of_mem_link (hBlink i₂); rw [hdisj, card_empty] at hcard; omega
    have hle := card_le_disjointDegree_of_subset (S := univ.image B)
      (image_subset_iff.mpr fun i _ ↦ hBlink i) (by
        rintro x hx y hy hxy
        rcases mem_image.mp (Finset.mem_coe.mp hx) with ⟨i₁, _, rfl⟩
        rcases mem_image.mp (Finset.mem_coe.mp hy) with ⟨i₂, _, rfl⟩
        exact hBdisj fun hi ↦ hxy (congrArg B hi))
    rwa [card_image_of_injective _ hinj, card_fin] at hle

/-- The **maximum disjoint degree** `Δ₀(H) = max_{v ∈ V} disjointDegree H v`. -/
def maxDisjointDegree [Fintype V] [Nonempty V] (H : UniformHypergraph k V) : ℕ :=
  (univ.image (disjointDegree H)).max' (univ_nonempty.image (disjointDegree H))

/-- Definitional unfolding of `maxDisjointDegree H`. -/
lemma maxDisjointDegree_def [Fintype V] [Nonempty V] (H : UniformHypergraph k V) :
    maxDisjointDegree H =
      (univ.image (disjointDegree H)).max' (univ_nonempty.image (disjointDegree H)) := by rfl

/-- Every vertex has disjoint degree at most `maxDisjointDegree H`. -/
@[simp]
lemma disjointDegree_le_maxDisjointDegree [Fintype V] [Nonempty V]
    (H : UniformHypergraph k V) (v : V) : disjointDegree H v ≤ maxDisjointDegree H :=
  maxDisjointDegree_def H ▸ le_max' _ _ (mem_image_of_mem (disjointDegree H) (mem_univ v))

/-- Every vertex has disjoint degree at most its degree: `disjointDegree H v ≤ H.degree v`. -/
theorem disjointDegree_le_degree (H : UniformHypergraph k V) (v : V) :
    disjointDegree H v ≤ H.degree v := by
  obtain ⟨S, hSsub, -, hScard⟩ := exists_subset_link_card_eq_disjointDegree H v
  rw [← hScard, ← card_link_eq_degree H v]; exact card_le_card hSsub

/-- The maximum disjoint degree never exceeds the maximum degree:
`maxDisjointDegree H ≤ H.maxDegree`. -/
theorem maxDisjointDegree_le_maxDegree [Fintype V] [Nonempty V] (H : UniformHypergraph k V) :
    maxDisjointDegree H ≤ H.maxDegree := by
  rw [maxDisjointDegree_def]; refine max'_le _ _ _ fun d hd ↦ ?_
  rcases mem_image.mp hd with ⟨v, _, rfl⟩
  exact (disjointDegree_le_degree H v).trans (H.degree_le_maxDegree v)

private lemma disjointDegree_eq_degree_of_pairwiseDisjoint {H : UniformHypergraph k V} {v : V}
    (hdisj : (link H v : Set (Finset V)).PairwiseDisjoint id) :
    disjointDegree H v = H.degree v :=
  le_antisymm (disjointDegree_le_degree H v)
    ((card_link_eq_degree H v) ▸ card_le_disjointDegree_of_subset Subset.rfl hdisj)

/-- For `2`-uniform hypergraphs, `maxDisjointDegree H = H.maxDegree`. -/
theorem maxDisjointDegree_eq_maxDegree_of_two [Fintype V] [Nonempty V]
    (H : UniformHypergraph 2 V) : maxDisjointDegree H = H.maxDegree := by
  have hdeg : ∀ v : V, disjointDegree H v = H.degree v := fun v ↦
    disjointDegree_eq_degree_of_pairwiseDisjoint fun B₁ hB₁ B₂ hB₂ hne ↦ by
      obtain ⟨x, hx⟩ := card_eq_one.mp (by simpa using card_eq_of_mem_link (Finset.mem_coe.mp hB₁))
      obtain ⟨y, hy⟩ := card_eq_one.mp (by simpa using card_eq_of_mem_link (Finset.mem_coe.mp hB₂))
      subst hx hy; exact disjoint_singleton.mpr fun hxy ↦ hne (by rw [hxy])
  simp only [maxDisjointDegree_def, maxDegree_def]; congr 1; exact image_congr fun v _ ↦ hdeg v

/-- For linear `k`-uniform hypergraphs, `maxDisjointDegree H = H.maxDegree`. -/
theorem maxDisjointDegree_eq_maxDegree_of_isLinear [Fintype V] [Nonempty V]
    {H : UniformHypergraph k V} (hlin : H.toHypergraph.IsLinear) :
    maxDisjointDegree H = H.maxDegree := by
  have hdeg : ∀ v : V, disjointDegree H v = H.degree v := fun v ↦
    disjointDegree_eq_degree_of_pairwiseDisjoint fun B₁ hB₁ B₂ hB₂ hne ↦ by
      rcases mem_link_iff.mp (Finset.mem_coe.mp hB₁) with ⟨hv₁, he₁⟩
      rcases mem_link_iff.mp (Finset.mem_coe.mp hB₂) with ⟨hv₂, he₂⟩
      have hee : ((insert v B₁ : Finset V) : Set V) ≠ ((insert v B₂ : Finset V) : Set V) := by
        intro hEq; have hb := congrArg (·.erase v) (Finset.coe_injective hEq)
        rw [erase_insert hv₁, erase_insert hv₂] at hb; exact hne hb
      have hsub := hlin.inter_subsingleton
        (coe_mem_toHypergraph_edgeSet.mpr he₁) (coe_mem_toHypergraph_edgeSet.mpr he₂) hee
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hv₁ ?_
      exact (hsub ⟨Finset.mem_coe.mpr (mem_insert_of_mem hx₁),
          Finset.mem_coe.mpr (mem_insert_of_mem hx₂)⟩
        ⟨Finset.mem_coe.mpr (mem_insert_self v B₁),
          Finset.mem_coe.mpr (mem_insert_self v B₂)⟩) ▸ hx₁
  simp only [maxDisjointDegree_def, maxDegree_def]; congr 1; exact image_congr fun v _ ↦ hdeg v

end DisjointDegree

/-! ### Blow-ups, transversals, and partial transversals -/

section BlowUp

variable {k : ℕ} {V : Type*}

private lemma mem_blowUpEdgeMap_iff {A : V → Type*} {e : Finset V} {s : ∀ v ∈ e, A v}
    {x : Σ v, A v} :
    x ∈ e.attach.map ⟨fun v ↦ ⟨v.1, s v.1 v.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩ ↔
      ∃ h : x.1 ∈ e, x.2 = s x.1 h := by
  rw [mem_map]; constructor
  · rintro ⟨⟨v, hv⟩, -, heq⟩; rcases x with ⟨vx, ax⟩
    obtain rfl : v = vx := congrArg Sigma.fst heq
    exact ⟨hv, (eq_of_heq (Sigma.ext_iff.mp heq).2).symm⟩
  · rintro ⟨hx, hax⟩; rcases x with ⟨vx, ax⟩; dsimp only at hx hax; subst hax
    exact ⟨⟨vx, hx⟩, mem_attach _ _, rfl⟩

private lemma blowUp_pi_inj {A : V → Type*} (e : Finset V) :
    Function.Injective (fun s : ∀ v ∈ e, A v ↦ e.attach.map
      ⟨fun v ↦ ⟨v.1, s v.1 v.2⟩, fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩) := by
  intro s₁ s₂ hEq; funext v hv; dsimp only at hEq
  have hmem : (⟨v, s₁ v hv⟩ : Σ w, A w) ∈ e.attach.map
      ⟨fun w ↦ ⟨w.1, s₂ w.1 w.2⟩, fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩ :=
    hEq ▸ mem_blowUpEdgeMap_iff.mpr ⟨hv, rfl⟩
  exact (mem_blowUpEdgeMap_iff.mp hmem).2

private lemma blowUp_disjiUnion_disjoint {H : UniformHypergraph k V} {A : V → Type*}
    [∀ v, Fintype (A v)] :
    (H.edges : Set (Finset V)).PairwiseDisjoint (fun e ↦
      (@Finset.pi _ _ (Classical.decEq V) e fun v ↦ (Finset.univ : Finset (A v))).map
        ⟨_, blowUp_pi_inj (A := A) e⟩) := by
  intro e₁ _ e₂ _ hne
  refine disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
  rcases mem_map.mp hf₁ with ⟨s₁, -, rfl⟩; rcases mem_map.mp hf₂ with ⟨s₂, -, hEq⟩
  have hEq' : e₂.attach.map ⟨fun w ↦ ⟨w.1, s₂ w.1 w.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩ =
      e₁.attach.map ⟨fun w ↦ ⟨w.1, s₁ w.1 w.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩ := hEq
  ext v; constructor
  · intro hv
    have hm : (⟨v, s₁ v hv⟩ : Σ w, A w) ∈ e₁.attach.map ⟨fun w ↦ ⟨w.1, s₁ w.1 w.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩ := mem_blowUpEdgeMap_iff.mpr ⟨hv, rfl⟩
    exact (mem_blowUpEdgeMap_iff.mp (hEq' ▸ hm)).1
  · intro hv
    have hm : (⟨v, s₂ v hv⟩ : Σ w, A w) ∈ e₂.attach.map ⟨fun w ↦ ⟨w.1, s₂ w.1 w.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩ := mem_blowUpEdgeMap_iff.mpr ⟨hv, rfl⟩
    exact (mem_blowUpEdgeMap_iff.mp (hEq'.symm ▸ hm)).1

/-- The **complete blow-up** of `H` with vertex classes `A v`: edges are `k`-sets choosing one
vertex from each class `A v` for `v ∈ e`, across all edges `e ∈ H.edges`. -/
noncomputable def completeBlowUp (H : UniformHypergraph k V) (A : V → Type*)
    [∀ v, Fintype (A v)] : UniformHypergraph k (Σ v, A v) where
  edges := H.edges.disjiUnion
    (fun e ↦ (@Finset.pi _ _ (Classical.decEq V) e fun v ↦ (Finset.univ : Finset (A v))).map
      ⟨_, fun _ _ hEq ↦ by exact blowUp_pi_inj (A := A) e hEq⟩)
    (fun _ h₁ _ h₂ hne ↦ by exact blowUp_disjiUnion_disjoint h₁ h₂ hne)
  edge_card f hf := by
    rcases mem_disjiUnion.mp hf with ⟨e, he, hf⟩; rcases mem_map.mp hf with ⟨s, -, rfl⟩
    exact (card_map _).trans ((card_attach).trans (H.edge_card e he))

/-- Definitional unfolding of `completeBlowUp H A`. -/
lemma completeBlowUp_def (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)] :
    (completeBlowUp H A).edges = H.edges.disjiUnion
      (fun e ↦ (@Finset.pi _ _ (Classical.decEq V) e fun v ↦ (Finset.univ : Finset (A v))).map
        ⟨_, fun _ _ hEq ↦ by exact blowUp_pi_inj (A := A) e hEq⟩)
      (fun _ h₁ _ h₂ hne ↦ by exact blowUp_disjiUnion_disjoint h₁ h₂ hne) := by rfl

private lemma mem_completeBlowUp_edges_iff_pi {H : UniformHypergraph k V} {A : V → Type*}
    [∀ v, Fintype (A v)] {f : Finset (Σ v, A v)} :
    f ∈ (completeBlowUp H A).edges ↔
      ∃ e ∈ H.edges, ∃ s : ∀ v ∈ e, A v,
        f = e.attach.map ⟨fun v ↦ ⟨v.1, s v.1 v.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩ := by
  rw [completeBlowUp_def]
  refine Iff.trans mem_disjiUnion ⟨?_, ?_⟩
  · rintro ⟨e, he, hf⟩; rcases mem_map.mp hf with ⟨s, -, rfl⟩; exact ⟨e, he, s, rfl⟩
  · rintro ⟨e, he, s, rfl⟩
    exact ⟨e, he, mem_map.mpr ⟨s, (@Finset.mem_pi _ _ (Classical.decEq V) _ _ _).mpr
      fun _ _ ↦ mem_univ _, rfl⟩⟩

private lemma image_fst_blowUpEdgeMap [DecidableEq V] {A : V → Type*} {e : Finset V}
    (s : ∀ v ∈ e, A v) :
    (e.attach.map ⟨fun v ↦ ⟨v.1, s v.1 v.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩).image Sigma.fst = e := by
  ext v; simp only [mem_image]
  exact ⟨fun ⟨_, hx, hxv⟩ ↦ hxv ▸ (mem_blowUpEdgeMap_iff.mp hx).1,
    fun hv ↦ ⟨⟨v, s v hv⟩, mem_blowUpEdgeMap_iff.mpr ⟨hv, rfl⟩, rfl⟩⟩

/-- Membership characterization for edges of `completeBlowUp H A` via first projections. -/
@[simp, grind =]
theorem mem_completeBlowUp_edges_iff [DecidableEq V] {H : UniformHypergraph k V}
    {A : V → Type*} [∀ v, Fintype (A v)] {f : Finset (Σ v, A v)} :
    f ∈ (completeBlowUp H A).edges ↔
      #f = k ∧ #(f.image Sigma.fst) = k ∧ f.image Sigma.fst ∈ H.edges := by
  rw [mem_completeBlowUp_edges_iff_pi]; constructor
  · rintro ⟨e, he, s, rfl⟩
    exact ⟨by rw [card_map, card_attach, H.edge_card e he],
      by rw [image_fst_blowUpEdgeMap, H.edge_card e he],
      by rw [image_fst_blowUpEdgeMap]; exact he⟩
  · rintro ⟨hfk, hpk, hpe⟩
    refine ⟨f.image Sigma.fst, hpe, ?_⟩
    have hinj : Set.InjOn Sigma.fst (f : Set (Σ v, A v)) :=
      (card_image_iff (f := Sigma.fst) (s := f)).mp (by rw [hpk, hfk])
    have hchoose : ∀ v ∈ f.image Sigma.fst, ∃ x ∈ f, x.1 = v := fun _ hv ↦ mem_image.mp hv
    let s : ∀ v ∈ f.image Sigma.fst, A v := fun v hv ↦
      cast (congrArg A (hchoose v hv).choose_spec.2) (hchoose v hv).choose.2
    refine ⟨s, ?_⟩
    ext x; rw [mem_blowUpEdgeMap_iff]; constructor
    · intro hx
      have hv := mem_image_of_mem Sigma.fst hx
      have hx' := (hchoose x.1 hv).choose_spec
      exact ⟨hv, eq_of_heq ((Sigma.ext_iff.mp (hinj hx hx'.1 hx'.2.symm)).2.trans
        (cast_heq (congrArg A hx'.2) (hchoose x.1 hv).choose.2).symm)⟩
    · rintro ⟨hv, hax⟩
      have hx' := (hchoose x.1 hv).choose_spec
      exact (Sigma.ext hx'.2.symm ((heq_of_eq hax).trans
        (cast_heq (congrArg A hx'.2) (hchoose x.1 hv).choose.2))) ▸ hx'.1

/-- Every edge of `completeBlowUp H A` projects injectively to `V`. -/
lemma injOn_fst_of_mem_completeBlowUp {H : UniformHypergraph k V}
    {A : V → Type*} [∀ v, Fintype (A v)] {f : Finset (Σ v, A v)}
    (hf : f ∈ (completeBlowUp H A).edges) : Set.InjOn Sigma.fst (f : Set (Σ v, A v)) := by
  classical
  have h := mem_completeBlowUp_edges_iff.mp hf
  exact (card_image_iff (f := Sigma.fst) (s := f)).mp (by rw [h.2.1, h.1])

/-- Number of edges in `completeBlowUp H A` lying over a given edge `e ∈ H.edges`. -/
theorem card_completeBlowUp_filter_eq [DecidableEq V] {H : UniformHypergraph k V}
    (A : V → Type*) [∀ v, Fintype (A v)] {e : Finset V} (he : e ∈ H.edges) :
    #((completeBlowUp H A).edges.filter (·.image Sigma.fst = e)) = ∏ v ∈ e, Fintype.card (A v) := by
  have hfilt : (completeBlowUp H A).edges.filter (·.image Sigma.fst = e) =
      (@Finset.pi _ _ (Classical.decEq V) e fun v ↦ (Finset.univ : Finset (A v))).map
        ⟨_, blowUp_pi_inj (A := A) e⟩ := by
    ext f; rw [mem_filter, mem_completeBlowUp_edges_iff_pi, mem_map]; constructor
    · rintro ⟨⟨e', _, s', rfl⟩, himg⟩
      obtain rfl : e' = e := (image_fst_blowUpEdgeMap s').symm.trans himg
      exact ⟨s', (@Finset.mem_pi _ _ (Classical.decEq V) _ _ _).mpr fun _ _ ↦ mem_univ _, rfl⟩
    · rintro ⟨s, -, rfl⟩; exact ⟨⟨e, he, s, rfl⟩, image_fst_blowUpEdgeMap s⟩
  rw [hfilt, card_map]; simp_rw [← Finset.card_univ (α := A _)]
  exact @Finset.card_pi _ _ (Classical.decEq V) e (fun v ↦ (Finset.univ : Finset (A v)))

/-- A `k`-uniform hypergraph `G` on `Σ v, A v` is a **blow-up** of `H` if `G.edges` is a subset
of `(completeBlowUp H A).edges`. -/
def IsBlowUp (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)]
    (G : UniformHypergraph k (Σ v, A v)) : Prop := G.edges ⊆ (completeBlowUp H A).edges

/-- Definitional unfolding of `IsBlowUp H A G`. -/
lemma isBlowUp_def (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)]
    (G : UniformHypergraph k (Σ v, A v)) :
    IsBlowUp H A G ↔ G.edges ⊆ (completeBlowUp H A).edges := by exact Iff.rfl

/-- Characterization of `IsBlowUp H A G`. -/
@[simp, grind =]
theorem isBlowUp_iff {H : UniformHypergraph k V} {A : V → Type*} [∀ v, Fintype (A v)]
    {G : UniformHypergraph k (Σ v, A v)} :
    IsBlowUp H A G ↔ G.edges ⊆ (completeBlowUp H A).edges := by exact Iff.rfl

/-- The complete blow-up `completeBlowUp H A` is a blow-up of `H`. -/
lemma isBlowUp_completeBlowUp (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)] :
    IsBlowUp H A (completeBlowUp H A) := Subset.rfl

/-- The **complete `n`-blow-up** `Ĥ(n)` of `H`, with vertex classes `Fin n`. -/
noncomputable def uniformCompleteBlowUp (H : UniformHypergraph k V) (n : ℕ) :
    UniformHypergraph k (Σ _ : V, Fin n) := completeBlowUp H (fun _ ↦ Fin n)

/-- Definitional unfolding of `uniformCompleteBlowUp H n`. -/
lemma uniformCompleteBlowUp_def (H : UniformHypergraph k V) (n : ℕ) :
    uniformCompleteBlowUp H n = completeBlowUp H (fun _ ↦ Fin n) := by rfl

/-- Membership characterization for edges of `uniformCompleteBlowUp H n`. -/
@[simp, grind =]
theorem mem_uniformCompleteBlowUp_edges_iff [DecidableEq V] {H : UniformHypergraph k V}
    {n : ℕ} {f : Finset (Σ _ : V, Fin n)} :
    f ∈ (uniformCompleteBlowUp H n).edges ↔
      #f = k ∧ #(f.image Sigma.fst) = k ∧ f.image Sigma.fst ∈ H.edges :=
  mem_completeBlowUp_edges_iff

/-- Number of edges in `uniformCompleteBlowUp H n` lying over `e ∈ H.edges`. -/
theorem card_uniformCompleteBlowUp_filter_eq [DecidableEq V] {H : UniformHypergraph k V}
    (n : ℕ) {e : Finset V} (he : e ∈ H.edges) :
    #((uniformCompleteBlowUp H n).edges.filter (·.image Sigma.fst = e)) = n ^ k := by
  rw [uniformCompleteBlowUp_def, card_completeBlowUp_filter_eq _ he]
  simp [H.edge_card e he]

/-- `(X, K)` is an **`H`-transversal** in `G` if `X` meets each vertex class `{v} × A v` in
exactly one vertex, `K` is a subgraph of `G` on vertex set `X`, and `K` is isomorphic to `H`. -/
def IsTransversal (H : UniformHypergraph k V) (A : V → Type*)
    (G : UniformHypergraph k (Σ v, A v)) (X : Finset (Σ v, A v))
    (K : UniformHypergraph k X) : Prop :=
  (∀ v : V, ∃! x, x ∈ X ∧ x.1 = v) ∧
    (∀ e ∈ K.edges, e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.edges) ∧ K.IsIso H

/-- Definitional unfolding of `IsTransversal H A G X K`. -/
lemma isTransversal_def (H : UniformHypergraph k V) (A : V → Type*)
    (G : UniformHypergraph k (Σ v, A v)) (X : Finset (Σ v, A v)) (K : UniformHypergraph k X) :
    IsTransversal H A G X K ↔ (∀ v : V, ∃! x, x ∈ X ∧ x.1 = v) ∧
      (∀ e ∈ K.edges, e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.edges) ∧ K.IsIso H := by
  exact Iff.rfl

/-- Filter-cardinality characterization of `IsTransversal H A G X K`. -/
@[simp, grind =]
theorem isTransversal_iff [DecidableEq V] {H : UniformHypergraph k V} {A : V → Type*}
    {G : UniformHypergraph k (Σ v, A v)} {X : Finset (Σ v, A v)} {K : UniformHypergraph k X} :
    IsTransversal H A G X K ↔
      (∀ v : V, #(X.filter (·.1 = v)) = 1) ∧
        (∀ e ∈ K.edges, e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.edges) ∧ K.IsIso H := by
  rw [isTransversal_def]; refine and_congr_left fun _ ↦ forall_congr' fun v ↦ ?_; rw [card_eq_one]
  refine ⟨fun ⟨x, hx, hu⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · ext y; simp only [mem_filter, mem_singleton]; exact ⟨fun hy ↦ hu y hy, fun hy ↦ hy ▸ hx⟩
  · have hmem : ∀ y, (y ∈ X ∧ y.1 = v) ↔ y = x := fun y ↦ by
      simpa only [mem_filter, mem_singleton] using Finset.ext_iff.mp hx y
    exact ⟨x, (hmem x).mpr rfl, fun y hy ↦ (hmem y).mp hy⟩

/-- `G` **has an `H`-transversal** if there exist `X` and `K` forming an `H`-transversal in `G`. -/
def HasTransversal (H : UniformHypergraph k V) (A : V → Type*)
    (G : UniformHypergraph k (Σ v, A v)) : Prop :=
  ∃ X K, IsTransversal H A G X K

/-- Definitional unfolding of `HasTransversal H A G`. -/
lemma hasTransversal_def (H : UniformHypergraph k V) (A : V → Type*)
    (G : UniformHypergraph k (Σ v, A v)) :
    HasTransversal H A G ↔ ∃ X K, IsTransversal H A G X K := by exact Iff.rfl

private lemma hasTransversal_iff_exists_section_map [Finite V] {H : UniformHypergraph k V}
    {A : V → Type*} {G : UniformHypergraph k (Σ v, A v)}
    (hG : ∀ f ∈ G.edges, ∃ e ∈ H.edges, ∃ s : ∀ v ∈ e, A v,
      f = e.attach.map ⟨fun v ↦ ⟨v.1, s v.1 v.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩) :
    HasTransversal H A G ↔
      ∃ s : ∀ v : V, A v,
        ∀ e ∈ H.edges, e.map ⟨fun v ↦ ⟨v, s v⟩, fun _ _ h ↦ congrArg Sigma.fst h⟩ ∈ G.edges := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨X, K, hX, hKsub, hKiso⟩
    let π : X ≃ V :=
      { toFun := fun x ↦ x.1.1
        invFun := fun v ↦ ⟨(hX v).choose, (hX v).choose_spec.1.1⟩
        left_inv := fun x ↦ Subtype.ext ((hX x.1.1).choose_spec.2 x.1 ⟨x.2, rfl⟩).symm
        right_inv := fun v ↦ (hX v).choose_spec.1.2 }
    let s : ∀ v : V, A v := fun v ↦ cast (congrArg A (π.right_inv v)) (π.symm v).1.2
    have hπsymm : ∀ v : V, (π.symm v).1 = ⟨v, s v⟩ := fun v ↦
      Sigma.ext (π.right_inv v) (cast_heq (congrArg A (π.right_inv v)) (π.symm v).1.2).symm
    let K' := K.mapEquiv π
    have hK'sub : K'.edges ⊆ H.edges := fun e he ↦ by
      rw [mem_mapEquiv_edges_iff] at he
      obtain ⟨e', he', s', hfeq⟩ := hG _ (hKsub _ he)
      have heeq : e' = e := by
        ext v
        have hv1 : v ∈ e' ↔ ∃ x ∈ e'.attach.map ⟨fun w ↦ ⟨w.1, s' w.1 w.2⟩,
            fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩, x.1 = v :=
          ⟨fun hv ↦ ⟨⟨v, s' v hv⟩, mem_blowUpEdgeMap_iff.mpr ⟨hv, rfl⟩, rfl⟩,
            fun ⟨_, hx, hxv⟩ ↦ hxv ▸ (mem_blowUpEdgeMap_iff.mp hx).1⟩
        rw [hv1, ← hfeq]
        refine ⟨?_, fun hv ↦ ⟨(π.symm v).1,
          mem_map.mpr ⟨π.symm v, mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩, π.right_inv v⟩⟩
        rintro ⟨x, hx, rfl⟩
        rcases mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases mem_map.mp hy with ⟨w, hw, rfl⟩
        change π (π.symm w) ∈ e; rwa [π.apply_symm_apply w]
      rwa [← heeq]
    rcases isIso_iff.mp hKiso with ⟨φ⟩
    have hK'eq : K'.edges = H.edges :=
      eq_of_subset_of_card_le hK'sub (by rw [card_edges_mapEquiv, φ.card_edges_eq])
    refine ⟨s, fun e he ↦ ?_⟩
    rw [← hK'eq, mem_mapEquiv_edges_iff] at he
    convert hKsub _ he using 1
    ext x; simp only [mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨π.symm v, ⟨v, hv, rfl⟩, hπsymm v⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, (hπsymm v).symm⟩
  · rintro ⟨s, hs⟩
    let emb : V ↪ Σ v, A v := ⟨fun v ↦ ⟨v, s v⟩, fun _ _ h ↦ congrArg Sigma.fst h⟩
    let X : Finset (Σ v, A v) := Finset.univ.map emb
    have hX : ∀ v : V, ∃! x, x ∈ X ∧ x.1 = v := fun v ↦
      ⟨emb v, ⟨mem_map.mpr ⟨v, mem_univ v, rfl⟩, rfl⟩, fun y ⟨hyX, hy1⟩ ↦ by
        rcases mem_map.mp hyX with ⟨w, -, rfl⟩; obtain rfl : w = v := hy1; rfl⟩
    let φ : V ≃ X :=
      { toFun := fun v ↦ ⟨emb v, mem_map.mpr ⟨v, mem_univ v, rfl⟩⟩
        invFun := fun x ↦ x.1.1, left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Subtype.ext <| by
          rcases mem_map.mp x.2 with ⟨w, -, hw⟩
          have hw' : w = x.1.1 := congrArg Sigma.fst hw; rw [← hw, hw'] }
    have hφsymm : ∀ y : X, emb (φ.symm y) = y.1 := fun y ↦ by
      rcases mem_map.mp y.2 with ⟨w, -, hw⟩
      have hw' : w = y.1.1 := congrArg Sigma.fst hw; change emb y.1.1 = y.1; rw [← hw, hw']; rfl
    refine ⟨X, H.mapEquiv φ, hX, fun f hf ↦ ?_, isIso_iff.mpr ⟨(H.isoMapEquiv φ).symm⟩⟩
    rw [mem_mapEquiv_edges_iff] at hf
    have heq : f.map ⟨Subtype.val, Subtype.val_injective⟩ = (f.map φ.symm.toEmbedding).map emb := by
      ext x; simp only [mem_map, Function.Embedding.coeFn_mk]; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨φ.symm y, ⟨y, hy, rfl⟩, hφsymm y⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (hφsymm y).symm⟩
    rw [heq]; exact hs _ hf

/-- A blow-up `G` of `H` contains an `H`-transversal iff there is a section `s : ∀ v, A v`
sending every edge of `H` into `G.edges`. -/
theorem hasTransversal_iff_exists_section [Finite V] [DecidableEq V] {H : UniformHypergraph k V}
    {A : V → Type*} [∀ v, Fintype (A v)] [∀ v, DecidableEq (A v)]
    {G : UniformHypergraph k (Σ v, A v)} (hG : IsBlowUp H A G) :
    HasTransversal H A G ↔
      ∃ s : ∀ v : V, A v, ∀ e ∈ H.edges, e.image (fun v ↦ ⟨v, s v⟩) ∈ G.edges := by
  have hG' : ∀ f ∈ G.edges, ∃ e ∈ H.edges, ∃ s : ∀ v ∈ e, A v,
      f = e.attach.map ⟨fun v ↦ ⟨v.1, s v.1 v.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩ :=
    fun f hf ↦ mem_completeBlowUp_edges_iff_pi.mp (hG hf)
  rw [hasTransversal_iff_exists_section_map hG']
  constructor <;> rintro ⟨s, hs⟩ <;> refine ⟨s, fun e he ↦ ?_⟩
  · have himg : e.image (fun v ↦ ⟨v, s v⟩) =
        e.map ⟨fun v ↦ ⟨v, s v⟩, fun _ _ h ↦ congrArg Sigma.fst h⟩ :=
      (map_eq_image ⟨fun v ↦ ⟨v, s v⟩, fun _ _ h ↦ congrArg Sigma.fst h⟩ e).symm
    rw [himg]; exact hs e he
  · have himg : e.map ⟨fun v ↦ ⟨v, s v⟩, fun _ _ h ↦ congrArg Sigma.fst h⟩ =
        e.image (fun v ↦ ⟨v, s v⟩) :=
      map_eq_image ⟨fun v ↦ ⟨v, s v⟩, fun _ _ h ↦ congrArg Sigma.fst h⟩ e
    rw [himg]; exact hs e he

section PartialTransversal

variable [DecidableEq V] {A : V → Type*}

/-- `P ⊆ V(G)` is a **partial `H`-transversal** in `G` if `P` contains at most one vertex from
each vertex class `A v` and induces every hyperedge `e ∈ H.edges` with `e ⊆ P.image Sigma.fst`.
-/
def IsPartialTransversal (H : UniformHypergraph k V) (G : UniformHypergraph k (Σ v, A v))
    (P : Finset (Σ v, A v)) : Prop :=
  (∀ v : V, #(P.filter (·.1 = v)) ≤ 1) ∧
    ∀ e ∈ H.edges, e ⊆ P.image Sigma.fst → P.filter (·.1 ∈ e) ∈ G.edges

/-- Definitional unfolding of `IsPartialTransversal H G P`. -/
lemma isPartialTransversal_def (H : UniformHypergraph k V) (G : UniformHypergraph k (Σ v, A v))
    (P : Finset (Σ v, A v)) :
    IsPartialTransversal H G P =
      ((∀ v : V, #(P.filter (·.1 = v)) ≤ 1) ∧
        ∀ e ∈ H.edges, e ⊆ P.image Sigma.fst → P.filter (·.1 ∈ e) ∈ G.edges) := by rfl

/-- Characterization of `IsPartialTransversal H G P`. -/
@[simp, grind =]
theorem isPartialTransversal_iff {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ v, A v)} {P : Finset (Σ v, A v)} :
    IsPartialTransversal H G P ↔
      (∀ v : V, #(P.filter (·.1 = v)) ≤ 1) ∧
        ∀ e ∈ H.edges, e ⊆ P.image Sigma.fst → P.filter (·.1 ∈ e) ∈ G.edges := by exact Iff.rfl

/-- `P.filter (·.1 = v)` has cardinality at most `1` for all `v` iff `Sigma.fst` is injective on
`P`. -/
lemma forall_card_filter_le_one_iff_injOn {P : Finset (Σ v, A v)} :
    (∀ v : V, #(P.filter (·.1 = v)) ≤ 1) ↔ Set.InjOn Sigma.fst (P : Set (Σ v, A v)) := by
  constructor
  · intro hP x hx y hy hxy
    exact card_le_one.mp (hP y.1) x (mem_filter.mpr ⟨hx, hxy⟩) y (mem_filter.mpr ⟨hy, rfl⟩)
  · intro hinj v
    exact card_le_one.mpr fun x hx y hy ↦
      hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- Injectivity formulation of `IsPartialTransversal H G P`. -/
theorem isPartialTransversal_iff_injOn {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ v, A v)} {P : Finset (Σ v, A v)} :
    IsPartialTransversal H G P ↔
      Set.InjOn Sigma.fst (P : Set (Σ v, A v)) ∧
        ∀ e ∈ H.edges, e ⊆ P.image Sigma.fst → P.filter (·.1 ∈ e) ∈ G.edges :=
  isPartialTransversal_iff.trans (and_congr_left fun _ ↦ forall_card_filter_le_one_iff_injOn)

/-- The empty vertex set is a partial `H`-transversal whenever `1 ≤ k`. -/
lemma isPartialTransversal_empty (H : UniformHypergraph k V)
    (G : UniformHypergraph k (Σ v, A v)) (hk : 1 ≤ k) : IsPartialTransversal H G ∅ := by
  refine isPartialTransversal_iff.mpr ⟨fun _ ↦ by simp, fun e he hsub ↦ ?_⟩
  rw [image_empty, subset_empty] at hsub
  have hc := H.edge_card e he; rw [hsub, card_empty] at hc; omega

/-- Any subset of a partial `H`-transversal is again a partial `H`-transversal. -/
theorem IsPartialTransversal.subset {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ v, A v)} {P Q : Finset (Σ v, A v)}
    (hP : IsPartialTransversal H G P) (hQP : Q ⊆ P) : IsPartialTransversal H G Q := by
  rcases isPartialTransversal_iff_injOn.mp hP with ⟨hinj, hEdges⟩
  refine isPartialTransversal_iff_injOn.mpr ⟨hinj.mono hQP, fun e he hsub ↦ ?_⟩
  have hfilt : Q.filter (·.1 ∈ e) = P.filter (·.1 ∈ e) := by
    ext x; simp only [mem_filter]
    refine ⟨fun ⟨hxQ, hxe⟩ ↦ ⟨hQP hxQ, hxe⟩, fun ⟨hxP, hxe⟩ ↦ ⟨?_, hxe⟩⟩
    obtain ⟨y, hyQ, hy1⟩ := mem_image.mp (hsub hxe)
    exact (hinj hxP (hQP hyQ) hy1.symm) ▸ hyQ
  exact hfilt ▸ hEdges e he (hsub.trans (image_subset_image hQP))

/-- An `H`-free blow-up `G` cannot support a partial `H`-transversal meeting every vertex class of
`H`. -/
theorem image_fst_ne_univ_of_not_hasTransversal [Fintype V] [∀ v, Fintype (A v)]
    {H : UniformHypergraph k V} {G : UniformHypergraph k (Σ v, A v)}
    (hG : IsBlowUp H A G) (hfree : ¬ HasTransversal H A G)
    {P : Finset (Σ v, A v)} (hP : IsPartialTransversal H G P) :
    P.image Sigma.fst ≠ Finset.univ := by
  classical
  intro huniv
  rcases isPartialTransversal_iff_injOn.mp hP with ⟨hinj, hmem⟩
  have huniq : ∀ v : V, ∃ x ∈ P, x.1 = v := fun v ↦ mem_image.mp (huniv ▸ mem_univ v)
  let s : ∀ v : V, A v := fun v ↦
    cast (congrArg A (huniq v).choose_spec.2) (huniq v).choose.2
  have hs_mem : ∀ v : V, (⟨v, s v⟩ : Σ w, A w) ∈ P := fun v ↦ by
    have hsp := (huniq v).choose_spec
    exact (Sigma.ext hsp.2.symm (cast_heq (congrArg A hsp.2) (huniq v).choose.2) :
      (⟨v, s v⟩ : Σ w, A w) = (huniq v).choose) ▸ hsp.1
  refine hfree ((hasTransversal_iff_exists_section hG).mpr ⟨s, fun e he ↦ ?_⟩)
  have himg : e.image (fun v ↦ (⟨v, s v⟩ : Σ w, A w)) = P.filter (·.1 ∈ e) := by
    ext x; simp only [mem_image, mem_filter]; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hs_mem v, hv⟩
    · rintro ⟨hxP, hxe⟩; exact ⟨x.1, hxe, hinj (hs_mem x.1) hxP rfl⟩
  rw [himg]; exact hmem e he (huniv.symm ▸ subset_univ e)

/-- In an `H`-free blow-up `G`, every partial `H`-transversal has strictly fewer than `|V|`
vertices. -/
theorem card_lt_card_verts_of_isPartialTransversal [Fintype V] [∀ v, Fintype (A v)]
    {H : UniformHypergraph k V} {G : UniformHypergraph k (Σ v, A v)}
    (hG : IsBlowUp H A G) (hfree : ¬ HasTransversal H A G)
    {P : Finset (Σ v, A v)} (hP : IsPartialTransversal H G P) : #P < Fintype.card V := by
  have hne := image_fst_ne_univ_of_not_hasTransversal hG hfree hP
  have hlt : #(P.image Sigma.fst) < Fintype.card V := by
    rw [← card_univ]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hne⟩)
  rwa [card_image_of_injOn (isPartialTransversal_iff_injOn.mp hP).1] at hlt

end PartialTransversal

end BlowUp

/-! ### Edge density, blow-up density, and critical edge density -/

section Density

variable {k : ℕ} {V : Type*}

/-- The **edge density** `d_e(G)` of a blow-up `G` over `e ∈ H.edges`. -/
noncomputable def edgeDensityAt (_H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)]
    (G : UniformHypergraph k (Σ v, A v)) (e : Finset V) : ℝ :=
  (#(@Finset.filter _ (fun f ↦ ∀ v : V, (∃ x ∈ f, x.1 = v) ↔ v ∈ e)
    (Classical.decPred _) G.edges) : ℝ) / ∏ v ∈ e, (Fintype.card (A v) : ℝ)

/-- Definitional unfolding of `edgeDensityAt H A G e`. -/
lemma edgeDensityAt_def (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)]
    (G : UniformHypergraph k (Σ v, A v)) (e : Finset V) :
    edgeDensityAt H A G e =
      (#(@Finset.filter _ (fun f ↦ ∀ v : V, (∃ x ∈ f, x.1 = v) ↔ v ∈ e)
        (Classical.decPred _) G.edges) : ℝ) / ∏ v ∈ e, (Fintype.card (A v) : ℝ) := by rfl

/-- Explicit `Finset.image` formula for `edgeDensityAt H A G e` under `[DecidableEq V]`. -/
lemma edgeDensityAt_eq [DecidableEq V] (H : UniformHypergraph k V) (A : V → Type*)
    [∀ v, Fintype (A v)] (G : UniformHypergraph k (Σ v, A v)) (e : Finset V) :
    edgeDensityAt H A G e =
      (#(G.edges.filter (·.image Sigma.fst = e)) : ℝ) / ∏ v ∈ e, (Fintype.card (A v) : ℝ) := by
  rw [edgeDensityAt_def]
  have hfilt : @Finset.filter _ (fun f ↦ ∀ v : V, (∃ x ∈ f, x.1 = v) ↔ v ∈ e)
      (Classical.decPred _) G.edges = G.edges.filter (·.image Sigma.fst = e) := by
    ext f; simp only [mem_filter, Finset.ext_iff, mem_image]
  rw [hfilt]

/-- The edge density `edgeDensityAt H A G e` is nonnegative. -/
lemma edgeDensityAt_nonneg (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)]
    (G : UniformHypergraph k (Σ v, A v)) (e : Finset V) : 0 ≤ edgeDensityAt H A G e :=
  edgeDensityAt_def H A G e ▸
    div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- In a blow-up `G` of `H`, every edge `e ∈ H.edges` has `edgeDensityAt H A G e ≤ 1`. -/
lemma edgeDensityAt_le_one {H : UniformHypergraph k V} {A : V → Type*} [∀ v, Fintype (A v)]
    {G : UniformHypergraph k (Σ v, A v)} (hG : IsBlowUp H A G) {e : Finset V}
    (he : e ∈ H.edges) : edgeDensityAt H A G e ≤ 1 := by
  classical
  rw [edgeDensityAt_eq]
  have hle : #(G.edges.filter (·.image Sigma.fst = e)) ≤ ∏ v ∈ e, Fintype.card (A v) :=
    card_completeBlowUp_filter_eq A he ▸
      card_le_card (filter_subset_filter _ (isBlowUp_iff.mp hG))
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- The **blow-up density** `d(G) = min_{e ∈ E(H)} d_e(G)`. -/
noncomputable def blowUpDensity (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)]
    (G : UniformHypergraph k (Σ v, A v)) : ℝ :=
  sInf (edgeDensityAt H A G '' (H.edges : Set (Finset V)))

/-- Definitional unfolding of `blowUpDensity H A G`. -/
lemma blowUpDensity_def (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)]
    (G : UniformHypergraph k (Σ v, A v)) :
    blowUpDensity H A G = sInf (edgeDensityAt H A G '' (H.edges : Set (Finset V))) := by rfl

/-- When `H.edges` is nonempty, `blowUpDensity H A G` equals the minimum of `edgeDensityAt` over
`H.edges`. -/
theorem blowUpDensity_eq_min' {H : UniformHypergraph k V} {A : V → Type*} [∀ v, Fintype (A v)]
    {G : UniformHypergraph k (Σ v, A v)} (hne : H.edges.Nonempty) :
    blowUpDensity H A G = H.edges.inf' hne (edgeDensityAt H A G) := by
  rw [blowUpDensity_def]
  refine le_antisymm ?_ (le_csInf ((hne.to_set).image _) ?_)
  · refine csInf_le (H.edges.finite_toSet.image _).bddBelow ?_
    obtain ⟨e, he, hmin⟩ := exists_mem_eq_inf' hne (edgeDensityAt H A G)
    exact ⟨e, he, hmin.symm⟩
  · rintro _ ⟨e, he, rfl⟩; exact inf'_le _ he

/-- The blow-up density `blowUpDensity H A G` is nonnegative. -/
theorem blowUpDensity_nonneg (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)]
    (G : UniformHypergraph k (Σ v, A v)) : 0 ≤ blowUpDensity H A G :=
  blowUpDensity_def H A G ▸
    Real.sInf_nonneg (by rintro _ ⟨e, -, rfl⟩; exact edgeDensityAt_nonneg H A G e)

/-- Every blow-up `G` of `H` satisfies `blowUpDensity H A G ≤ 1`. -/
theorem blowUpDensity_le_one {H : UniformHypergraph k V} {A : V → Type*} [∀ v, Fintype (A v)]
    {G : UniformHypergraph k (Σ v, A v)} (hG : IsBlowUp H A G) : blowUpDensity H A G ≤ 1 := by
  by_cases hne : H.edges.Nonempty
  · obtain ⟨e, he⟩ := hne; rw [blowUpDensity_def]
    exact (csInf_le (H.edges.finite_toSet.image _).bddBelow
      (Set.mem_image_of_mem _ he)).trans (edgeDensityAt_le_one hG he)
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [blowUpDensity_def, hne, coe_empty, Set.image_empty, Real.sInf_empty]; norm_num

/-- Every edge `e ∈ H.edges` has `blowUpDensity H A G ≤ edgeDensityAt H A G e`. -/
theorem blowUpDensity_le_edgeDensityAt {H : UniformHypergraph k V} {A : V → Type*}
    [∀ v, Fintype (A v)] {G : UniformHypergraph k (Σ v, A v)}
    {e : Finset V} (he : e ∈ H.edges) :
    blowUpDensity H A G ≤ edgeDensityAt H A G e :=
  blowUpDensity_def H A G ▸ csInf_le (H.edges.finite_toSet.image _).bddBelow
    (Set.mem_image_of_mem _ he)

/-- The **critical edge density** `d_crit(H)` of `H`: the supremum of `d(G)` over all
`H`-free blow-ups `G` of `H` with nonempty finite vertex classes. -/
noncomputable def criticalEdgeDensity (H : UniformHypergraph k V) : ℝ :=
  sSup { d : ℝ | ∃ (a : V → ℕ), (∀ v, 0 < a v) ∧
    ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
      ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧ d = blowUpDensity H (fun v ↦ Fin (a v)) G }

/-- Definitional unfolding of `criticalEdgeDensity H`. -/
lemma criticalEdgeDensity_def (H : UniformHypergraph k V) :
    criticalEdgeDensity H =
      sSup { d : ℝ | ∃ (a : V → ℕ), (∀ v, 0 < a v) ∧
        ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
          ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧
            d = blowUpDensity H (fun v ↦ Fin (a v)) G } := by
  rfl

/-- The defining set of `criticalEdgeDensity H` is bounded above by `1`. -/
lemma bddAbove_criticalEdgeDensity_set (H : UniformHypergraph k V) :
    BddAbove { d : ℝ | ∃ (a : V → ℕ), (∀ v, 0 < a v) ∧
      ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
        ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧ d = blowUpDensity H (fun v ↦ Fin (a v)) G } :=
  ⟨1, by rintro d ⟨a, -, G, hG, -, rfl⟩; exact blowUpDensity_le_one hG⟩

/-- The critical edge density `criticalEdgeDensity H` is nonnegative. -/
theorem criticalEdgeDensity_nonneg (H : UniformHypergraph k V) : 0 ≤ criticalEdgeDensity H :=
  criticalEdgeDensity_def H ▸ Real.sSup_nonneg
    (by rintro d ⟨a, -, G, -, -, rfl⟩; exact blowUpDensity_nonneg H _ G)

/-- The critical edge density `criticalEdgeDensity H` is at most `1`. -/
theorem criticalEdgeDensity_le_one (H : UniformHypergraph k V) : criticalEdgeDensity H ≤ 1 := by
  rw [criticalEdgeDensity_def]
  set S := { d : ℝ | ∃ (a : V → ℕ), (∀ v, 0 < a v) ∧
    ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
      ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧ d = blowUpDensity H (fun v ↦ Fin (a v)) G }
  by_cases hne : S.Nonempty
  · exact csSup_le hne (by rintro d ⟨a, -, G, hG, -, rfl⟩; exact blowUpDensity_le_one hG)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

end Density

end Papers.arxiv_2108_13709
