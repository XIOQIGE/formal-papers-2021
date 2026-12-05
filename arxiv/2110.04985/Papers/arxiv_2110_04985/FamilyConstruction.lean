module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe,
   "Constructing Families of Cospectral Regular Graphs", arXiv:2110.04985 (v1),
   https://arxiv.org/abs/2110.04985, DOI: https://doi.org/10.1017/s096354832000019x.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.CyclicEdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2110_04985.EdgeReplaceable
public import Papers.arxiv_2110_04985.VertexReplaceable

/-!
# Families of Cospectral Regular Graphs and Cyclic Edge Connectivity

Formalizes single-sided and two-sided families of cospectral `k`-regular graphs from replaceable
vertices and edges (`arXiv:2110.04985v1`, Sections 2–3, L91 & L167), the singleton right-factor
remark (L187), the cyclic edge connectivity bound `λ_c ≤ k` for `3 ≤ k` (L187), and the `k = 2`
(`C₃`) boundary sharpness witnesses, under standard Lean axioms.

## Main declarations

* Single-sided `Fin m` families (Section 2, L91): `vertexCompSingleFamily`,
  `edgeCompSingleFamily`, with `_def`/`_apply` APIs, order identities
  (`card_vertexCompSingleFamily`, `card_edgeCompSingleFamily`), regularity
  (`isRegularOfDegree_vertexCompSingleFamily`, `isRegularOfDegree_edgeCompSingleFamily`), pairwise
  cospectrality (`vertexCompSingleFamily_areCospectral`, `edgeCompSingleFamily_areCospectral`), and
  connectedness (`vertexCompSingleFamily_connected`, `edgeCompSingleFamily_connected`).
* Two-sided `Fin m × Fin n` families and singleton right-factor remark (Section 3, L167 & L187):
  `vertexCompFamily`, `edgeCompFamily`, with `_def`/`_apply` APIs, order identities
  (`card_vertexCompFamily_add_two`, `card_vertexCompFamily`, `card_edgeCompFamily`), regularity
  (`isRegularOfDegree_vertexCompFamily`, `isRegularOfDegree_edgeCompFamily`), pairwise
  cospectrality (`vertexCompFamily_areCospectral`, `edgeCompFamily_areCospectral`), connectedness
  (`vertexCompFamily_connected_of_preconnected_{left,right}`,
  `edgeCompFamily_connected_of_not_isBridge_{left,right}`), and `n = 1` singleton reductions
  (`vertexCompFamily_singleton_right{,_areCospectral}`,
  `edgeCompFamily_singleton_right{,_areCospectral}`).
* Cyclic edge connectivity bounds (`3 ≤ k`, Section 3, L187) and `k = 2` (`C₃`) boundary sharpness
  witnesses: `cyclicEdgeConnectivity_vertexComp_le`, `cyclicEdgeConnectivity_edgeComp_le_two`,
  `cyclicEdgeConnectivity_edgeComp_le`, `cyclicEdgeConnectivity_vertexCompFamily_le`,
  `cyclicEdgeConnectivity_edgeCompFamily_le`, `not_iso_vertexComp_of_lt_cyclicEdgeConnectivity`,
  `not_iso_edgeComp_of_lt_cyclicEdgeConnectivity`,
  `cyclicEdgeConnectivity_eq_top_of_connected_of_isRegularOfDegree_two`,
  `cyclicEdgeConnectivity_vertexComp_cycleGraph_three`, and
  `cyclicEdgeConnectivity_edgeComp_cycleGraph_three`.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Sections 2–3:
* Section 2, L91: `vertexCompSingleFamily`, `edgeCompSingleFamily`, and their regularity,
  cospectrality, and connectedness theorems.
* Section 3, L167: `vertexCompFamily`, `edgeCompFamily`, `card_vertexCompFamily`,
  `isRegularOfDegree_vertexCompFamily`, `vertexCompFamily_areCospectral`, and the edge-composition
  counterparts.
* Section 3, L187 (first remark): `cyclicEdgeConnectivity_vertexComp_le`,
  `cyclicEdgeConnectivity_edgeComp_le_two`, `cyclicEdgeConnectivity_edgeComp_le`,
  `cyclicEdgeConnectivity_vertexCompFamily_le`, `cyclicEdgeConnectivity_edgeCompFamily_le`,
  `not_iso_vertexComp_of_lt_cyclicEdgeConnectivity`,
  `not_iso_edgeComp_of_lt_cyclicEdgeConnectivity`, together with the `k = 2` sharpness witnesses
  `cyclicEdgeConnectivity_vertexComp_cycleGraph_three` and
  `cyclicEdgeConnectivity_edgeComp_cycleGraph_three`.
* Section 3, L187 (second remark): `vertexCompFamily_singleton_right`,
  `vertexCompFamily_singleton_right_areCospectral`, `edgeCompFamily_singleton_right`,
  `edgeCompFamily_singleton_right_areCospectral`.

## Formalization Notes

None (the `λ_c ≤ k` bound in Section 3, L187 holds for `3 ≤ k`, while connected `2`-regular
compositions have `λ_c = ⊤` as witnessed by `C₃` compositions).
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph

private lemma isRegularOfDegree_congr {V : Type*} [Fintype V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) {k : ℕ}
    (h : G₁.IsRegularOfDegree k) : G₂.IsRegularOfDegree k := by subst hG; convert h

private lemma areCospectral_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ G₁' : SimpleGraph V₁) (G₂ G₂' : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₁'.Adj] [DecidableRel G₂.Adj] [DecidableRel G₂'.Adj]
    (h₁ : G₁ = G₁') (h₂ : G₂ = G₂') (h : G₁.AreCospectral G₂) : G₁'.AreCospectral G₂' := by
  subst h₁ h₂; convert h

private def vertexCompCongrEquiv {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (u : V₁) (v : V₂) {f₁ f₂ : G.neighborSet u ≃ H.neighborSet v} (hf : f₁ = f₂) :
    vertexComp G H u v f₁ ≃g vertexComp G H u v f₂ := hf ▸ RelIso.refl _
private def edgeCompCongrEquiv {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (e₁ : Sym2 V₁) (e₂ : Sym2 V₂) {f₁ f₂ : (e₁ : Set V₁) ≃ (e₂ : Set V₂)} (hf : f₁ = f₂) :
    edgeComp G H e₁ e₂ f₁ ≃g edgeComp G H e₁ e₂ f₂ := hf ▸ RelIso.refl _

/-! ### 1. Single-Sided `Fin m` Families (Section 2, L91) -/

section VertexSingle

variable {m : ℕ} {VG : Fin m → Type*} {VH : Type*} (i₀ : Fin m)
  (G : ∀ i : Fin m, SimpleGraph (VG i)) (u : ∀ i : Fin m, VG i)
  (g : ∀ i : Fin m, (G i₀).neighborSet (u i₀) ≃ (G i).neighborSet (u i))
  (H : SimpleGraph VH) (h : VH) (f : (G i₀).neighborSet (u i₀) ≃ H.neighborSet h)

/-- Single-sided family of vertex compositions `(G i ∘ H)` (``, L91). -/
@[expose] def vertexCompSingleFamily :
    ∀ i : Fin m, SimpleGraph (↥({u i} : Set (VG i))ᶜ ⊕ ↥({h} : Set VH)ᶜ) :=
  fun i ↦ vertexComp (G i) H (u i) h ((g i).symm.trans f)

/-- Definitional expansion of `vertexCompSingleFamily`. -/
theorem vertexCompSingleFamily_def : vertexCompSingleFamily i₀ G u g H h f =
    fun i ↦ vertexComp (G i) H (u i) h ((g i).symm.trans f) := rfl

/-- Evaluation of `vertexCompSingleFamily` at `i : Fin m`. -/
@[simp, grind =] theorem vertexCompSingleFamily_apply (i : Fin m) :
    vertexCompSingleFamily i₀ G u g H h f i =
      vertexComp (G i) H (u i) h ((g i).symm.trans f) := rfl

/-- Order identity `|V(G_i ∘ H)| + 2 = |V(G_i)| + |V(H)|` for `vertexCompSingleFamily`. -/
theorem card_vertexCompSingleFamily [∀ i, Fintype (VG i)] [∀ i, DecidableEq (VG i)]
    [Fintype VH] [DecidableEq VH] (i : Fin m) :
    Fintype.card (↥({u i} : Set (VG i))ᶜ ⊕ ↥({h} : Set VH)ᶜ) + 2 =
      Fintype.card (VG i) + Fintype.card VH :=
  card_vertexComp (u i) h

/-- Every member of `vertexCompSingleFamily` is `k`-regular when each `G i` and `H` are. -/
theorem isRegularOfDegree_vertexCompSingleFamily [∀ i, Fintype (VG i)]
    [∀ i, DecidableEq (VG i)] [Fintype VH] [DecidableEq VH] [∀ i, DecidableRel (G i).Adj]
    [DecidableRel H.Adj] {k : ℕ} (hG : ∀ i, (G i).IsRegularOfDegree k)
    (hH : H.IsRegularOfDegree k)
    [∀ i, DecidableRel (vertexCompSingleFamily i₀ G u g H h f i).Adj] (i : Fin m) :
    (vertexCompSingleFamily i₀ G u g H h f i).IsRegularOfDegree k :=
  isRegularOfDegree_congr (vertexComp (G i) H (u i) h ((g i).symm.trans f))
    (vertexCompSingleFamily i₀ G u g H h f i) rfl
    (isRegularOfDegree_vertexComp (hG i) hH (u i) h ((g i).symm.trans f))

/-- Pairwise cospectrality of `vertexCompSingleFamily` (L91). -/
theorem vertexCompSingleFamily_areCospectral [∀ i, Fintype (VG i)] [∀ i, DecidableEq (VG i)]
    [Fintype VH] [DecidableEq VH] [∀ i, DecidableRel (G i).Adj]
    (hg : ∀ i, AreReplaceableVerticesWith (G i₀) (G i) (u i₀) (u i) (g i))
    [∀ i, DecidableRel (vertexCompSingleFamily i₀ G u g H h f i).Adj] (i₁ i₂ : Fin m) :
    (vertexCompSingleFamily i₀ G u g H h f i₁).AreCospectral
      (vertexCompSingleFamily i₀ G u g H h f i₂) := by
  classical
  have hcos := ((hg i₁).symm.trans (hg i₂)).vertexComp_areCospectral h ((g i₁).symm.trans f)
  exact areCospectral_congr
    (vertexComp (G i₁) H (u i₁) h ((g i₁).symm.trans f))
    (vertexCompSingleFamily i₀ G u g H h f i₁)
    (vertexComp (G i₂) H (u i₂) h ((g i₂).symm.trans f))
    (vertexCompSingleFamily i₀ G u g H h f i₂) rfl rfl
    (hcos.trans (vertexCompCongrEquiv (G i₂) H (u i₂) h (by ext; simp)).areCospectral)

/-- Connectedness of `vertexCompSingleFamily` when `G i` are connected and `H \ {h}` is
preconnected. -/
theorem vertexCompSingleFamily_connected (hG : ∀ i, (G i).Connected)
    (hH_pre : (H.induce ({h} : Set VH)ᶜ).Preconnected)
    (hne : ((G i₀).neighborSet (u i₀)).Nonempty) (i : Fin m) :
    (vertexCompSingleFamily i₀ G u g H h f i).Connected := by
  obtain ⟨a, ha⟩ := hne
  exact vertexComp_connected_of_preconnected_right (hG i) (u i) h hH_pre
    ((g i).symm.trans f) ⟨(g i ⟨a, ha⟩).1, (g i ⟨a, ha⟩).2⟩

end VertexSingle

section EdgeSingle

variable {m : ℕ} {VG : Fin m → Type*} {VH : Type*} (i₀ : Fin m)
  (G : ∀ i : Fin m, SimpleGraph (VG i)) (e : ∀ i : Fin m, Sym2 (VG i))
  (g : ∀ i : Fin m, (e i₀ : Set (VG i₀)) ≃ (e i : Set (VG i)))
  (H : SimpleGraph VH) (h : Sym2 VH) (f : (e i₀ : Set (VG i₀)) ≃ (h : Set VH))

/-- Single-sided family of edge compositions `(G i ◇ H)` (``). -/
@[expose] def edgeCompSingleFamily : ∀ i : Fin m, SimpleGraph (VG i ⊕ VH) :=
  fun i ↦ edgeComp (G i) H (e i) h ((g i).symm.trans f)

/-- Definitional expansion of `edgeCompSingleFamily`. -/
theorem edgeCompSingleFamily_def : edgeCompSingleFamily i₀ G e g H h f =
    fun i ↦ edgeComp (G i) H (e i) h ((g i).symm.trans f) := rfl

/-- Evaluation of `edgeCompSingleFamily` at `i : Fin m`. -/
@[simp, grind =] theorem edgeCompSingleFamily_apply (i : Fin m) :
    edgeCompSingleFamily i₀ G e g H h f i = edgeComp (G i) H (e i) h ((g i).symm.trans f) := rfl

/-- Order identity `|V(G_i ◇ H)| = |V(G_i)| + |V(H)|` for `edgeCompSingleFamily`. -/
theorem card_edgeCompSingleFamily [∀ i, Fintype (VG i)] [Fintype VH] (i : Fin m) :
    Fintype.card (VG i ⊕ VH) = Fintype.card (VG i) + Fintype.card VH :=
  card_edgeComp

/-- Every member of `edgeCompSingleFamily` is `k`-regular when each `G i` and `H` are. -/
theorem isRegularOfDegree_edgeCompSingleFamily [∀ i, Fintype (VG i)] [Fintype VH]
    [∀ i, DecidableRel (G i).Adj] (he : ∀ i, e i ∈ (G i).edgeSet) [DecidableRel H.Adj]
    (hh : h ∈ H.edgeSet) {k : ℕ} (hG : ∀ i, (G i).IsRegularOfDegree k)
    (hH : H.IsRegularOfDegree k)
    [∀ i, DecidableRel (edgeCompSingleFamily i₀ G e g H h f i).Adj] (i : Fin m) :
    (edgeCompSingleFamily i₀ G e g H h f i).IsRegularOfDegree k := by
  classical
  exact isRegularOfDegree_congr (edgeComp (G i) H (e i) h ((g i).symm.trans f))
    (edgeCompSingleFamily i₀ G e g H h f i) rfl
    (isRegularOfDegree_edgeComp (hG i) hH (he i) hh ((g i).symm.trans f))

/-- Pairwise cospectrality of `edgeCompSingleFamily`. -/
theorem edgeCompSingleFamily_areCospectral [∀ i, Fintype (VG i)] [∀ i, DecidableEq (VG i)]
    [Fintype VH] [DecidableEq VH] [∀ i, DecidableRel (G i).Adj]
    (hg : ∀ i, AreReplaceableEdgesWith (G i₀) (G i) (e i₀) (e i) (g i))
    [∀ i, DecidableRel (edgeCompSingleFamily i₀ G e g H h f i).Adj] (i₁ i₂ : Fin m) :
    (edgeCompSingleFamily i₀ G e g H h f i₁).AreCospectral
      (edgeCompSingleFamily i₀ G e g H h f i₂) := by
  classical
  have : DecidableRel H.Adj := Classical.decRel H.Adj
  have hcos :=
    ((hg i₁).symm.trans (hg i₂)).edgeComp_areCospectral (H := H) h ((g i₁).symm.trans f)
  exact areCospectral_congr
    (edgeComp (G i₁) H (e i₁) h ((g i₁).symm.trans f)) (edgeCompSingleFamily i₀ G e g H h f i₁)
    (edgeComp (G i₂) H (e i₂) h ((g i₂).symm.trans f)) (edgeCompSingleFamily i₀ G e g H h f i₂)
    rfl rfl (hcos.trans (edgeCompCongrEquiv (G i₂) H (e i₂) h (by ext; simp)).areCospectral)

/-- Connectedness of `edgeCompSingleFamily` when `G i` and `H` are connected and `h` is not a
bridge of `H`. -/
theorem edgeCompSingleFamily_connected (hG : ∀ i, (G i).Connected) (hH : H.Connected)
    (hn : ¬ H.IsBridge h) (i : Fin m) :
    (edgeCompSingleFamily i₀ G e g H h f i).Connected :=
  edgeComp_connected_of_not_isBridge_right (hG i) hH (e i) hn ((g i).symm.trans f)

end EdgeSingle

/-! ### 2. Two-Sided `Fin m × Fin n` Families and Singleton Remark (Section 3, L167 & L187) -/

section VertexDouble

variable {m n : ℕ} {VG : Fin m → Type*} {VH : Fin n → Type*} (i₀ : Fin m) (j₀ : Fin n)
  (G : ∀ i : Fin m, SimpleGraph (VG i)) (u : ∀ i : Fin m, VG i)
  (g : ∀ i : Fin m, (G i₀).neighborSet (u i₀) ≃ (G i).neighborSet (u i))
  (H : ∀ j : Fin n, SimpleGraph (VH j)) (v : ∀ j : Fin n, VH j)
  (h : ∀ j : Fin n, (H j₀).neighborSet (v j₀) ≃ (H j).neighborSet (v j))
  (f : (G i₀).neighborSet (u i₀) ≃ (H j₀).neighborSet (v j₀))

/-- Two-sided `Fin m × Fin n` family of vertex compositions (Section 3, L167). -/
@[expose] def vertexCompFamily :
    ∀ p : Fin m × Fin n,
      SimpleGraph (↥({u p.1} : Set (VG p.1))ᶜ ⊕ ↥({v p.2} : Set (VH p.2))ᶜ) :=
  fun p ↦ vertexComp (G p.1) (H p.2) (u p.1) (v p.2) (((g p.1).symm.trans f).trans (h p.2))

/-- Definitional expansion of `vertexCompFamily`. -/
theorem vertexCompFamily_def : vertexCompFamily i₀ j₀ G u g H v h f = fun p : Fin m × Fin n ↦
    vertexComp (G p.1) (H p.2) (u p.1) (v p.2) (((g p.1).symm.trans f).trans (h p.2)) := rfl

/-- Evaluation of `vertexCompFamily` at `(i, j) : Fin m × Fin n`. -/
@[simp, grind =] theorem vertexCompFamily_apply (i : Fin m) (j : Fin n) :
    vertexCompFamily i₀ j₀ G u g H v h f (i, j) =
      vertexComp (G i) (H j) (u i) (v j) (((g i).symm.trans f).trans (h j)) := rfl

/-- Order identity `|V(G_i ∘ H_j)| + 2 = |V(G_i)| + |V(H_j)|` (Section 3, L167). -/
theorem card_vertexCompFamily_add_two [∀ i, Fintype (VG i)] [∀ i, DecidableEq (VG i)]
    [∀ j, Fintype (VH j)] [∀ j, DecidableEq (VH j)] (i : Fin m) (j : Fin n) :
    Fintype.card (↥({u i} : Set (VG i))ᶜ ⊕ ↥({v j} : Set (VH j))ᶜ) + 2 =
      Fintype.card (VG i) + Fintype.card (VH j) :=
  card_vertexComp (u i) (v j)

/-- Vertex count `|V(G_i ∘ H_j)| = N + M - 2` (Section 3, L167). -/
theorem card_vertexCompFamily [∀ i, Fintype (VG i)] [∀ i, DecidableEq (VG i)]
    [∀ j, Fintype (VH j)] [∀ j, DecidableEq (VH j)] (i : Fin m) (j : Fin n) :
    Fintype.card (↥({u i} : Set (VG i))ᶜ ⊕ ↥({v j} : Set (VH j))ᶜ) =
      Fintype.card (VG i) + Fintype.card (VH j) - 2 := by
  have := card_vertexCompFamily_add_two u v i j; omega

/-- Every graph in `vertexCompFamily` is `k`-regular when each `G i` and `H j` are. -/
theorem isRegularOfDegree_vertexCompFamily [∀ i, Fintype (VG i)] [∀ i, DecidableEq (VG i)]
    [∀ j, Fintype (VH j)] [∀ j, DecidableEq (VH j)] [∀ i, DecidableRel (G i).Adj]
    [∀ j, DecidableRel (H j).Adj] {k : ℕ} (hG : ∀ i, (G i).IsRegularOfDegree k)
    (hH : ∀ j, (H j).IsRegularOfDegree k)
    [∀ p, DecidableRel (vertexCompFamily i₀ j₀ G u g H v h f p).Adj] (i : Fin m) (j : Fin n) :
    (vertexCompFamily i₀ j₀ G u g H v h f (i, j)).IsRegularOfDegree k :=
  isRegularOfDegree_congr
    (vertexComp (G i) (H j) (u i) (v j) (((g i).symm.trans f).trans (h j)))
    (vertexCompFamily i₀ j₀ G u g H v h f (i, j)) rfl
    (isRegularOfDegree_vertexComp (hG i) (hH j) (u i) (v j) (((g i).symm.trans f).trans (h j)))

/-- Pairwise cospectrality of all `m * n` graphs in `vertexCompFamily` (Section 3, L167). -/
theorem vertexCompFamily_areCospectral [∀ i, Fintype (VG i)] [∀ i, DecidableEq (VG i)]
    [∀ j, Fintype (VH j)] [∀ j, DecidableEq (VH j)] [∀ i, DecidableRel (G i).Adj]
    (hg : ∀ i, AreReplaceableVerticesWith (G i₀) (G i) (u i₀) (u i) (g i))
    [∀ j, DecidableRel (H j).Adj]
    (hh : ∀ j, AreReplaceableVerticesWith (H j₀) (H j) (v j₀) (v j) (h j))
    [∀ p, DecidableRel (vertexCompFamily i₀ j₀ G u g H v h f p).Adj] (p₁ p₂ : Fin m × Fin n) :
    (vertexCompFamily i₀ j₀ G u g H v h f p₁).AreCospectral
      (vertexCompFamily i₀ j₀ G u g H v h f p₂) := by
  classical
  have hcos := ((hg p₁.1).symm.trans (hg p₂.1)).vertexComp_areCospectral_two
    ((hh p₁.2).symm.trans (hh p₂.2)) (((g p₁.1).symm.trans f).trans (h p₁.2))
  exact areCospectral_congr
    (vertexComp (G p₁.1) (H p₁.2) (u p₁.1) (v p₁.2) (((g p₁.1).symm.trans f).trans (h p₁.2)))
    (vertexCompFamily i₀ j₀ G u g H v h f p₁)
    (vertexComp (G p₂.1) (H p₂.2) (u p₂.1) (v p₂.2) (((g p₂.1).symm.trans f).trans (h p₂.2)))
    (vertexCompFamily i₀ j₀ G u g H v h f p₂) rfl rfl
    (hcos.trans (vertexCompCongrEquiv (G p₂.1) (H p₂.2) (u p₂.1) (v p₂.2)
      (by ext; simp)).areCospectral)

/-- Connectedness of `vertexCompFamily` when `G i` are connected and `H j \ {v j}` are
preconnected. -/
theorem vertexCompFamily_connected_of_preconnected_right (hG : ∀ i, (G i).Connected)
    (hH_pre : ∀ j, ((H j).induce ({v j} : Set (VH j))ᶜ).Preconnected)
    (hne : ((G i₀).neighborSet (u i₀)).Nonempty) (i : Fin m) (j : Fin n) :
    (vertexCompFamily i₀ j₀ G u g H v h f (i, j)).Connected :=
  let ⟨a, ha⟩ := hne
  vertexComp_connected_of_preconnected_right (hG i) (u i) (v j) (hH_pre j)
    (((g i).symm.trans f).trans (h j)) ⟨(g i ⟨a, ha⟩).1, (g i ⟨a, ha⟩).2⟩

/-- Connectedness of `vertexCompFamily` when `G i \ {u i}` are preconnected and `H j` are
connected. -/
theorem vertexCompFamily_connected_of_preconnected_left
    (hG_pre : ∀ i, ((G i).induce ({u i} : Set (VG i))ᶜ).Preconnected)
    (hH : ∀ j, (H j).Connected) (hne : ((H j₀).neighborSet (v j₀)).Nonempty)
    (i : Fin m) (j : Fin n) :
    (vertexCompFamily i₀ j₀ G u g H v h f (i, j)).Connected :=
  let ⟨b, hb⟩ := hne
  vertexComp_connected_of_preconnected_left (u i) (v j) (hG_pre i) (hH j)
    (((g i).symm.trans f).trans (h j)) ⟨(h j ⟨b, hb⟩).1, (h j ⟨b, hb⟩).2⟩

/-- Singleton right-factor remark (Section 3, L187, second remark): for `n = 1` with `H₀` at
`v₀`, `vertexCompFamily` reduces to `vertexCompSingleFamily`. -/
theorem vertexCompFamily_singleton_right {VH₀ : Type*} (H₀ : SimpleGraph VH₀) (v₀ : VH₀)
    (f₀ : (G i₀).neighborSet (u i₀) ≃ H₀.neighborSet v₀) (i : Fin m) :
    vertexCompFamily i₀ (0 : Fin 1) G u g (fun _ ↦ H₀) (fun _ ↦ v₀)
      (fun _ ↦ Equiv.refl _) f₀ (i, 0) = vertexCompSingleFamily i₀ G u g H₀ v₀ f₀ i := by
  ext a b; rcases a with x | y <;> rcases b with x' | y' <;> rfl

/-- Singleton right-factor cospectrality (Section 3, L187, second remark). -/
theorem vertexCompFamily_singleton_right_areCospectral [∀ i, Fintype (VG i)]
    [∀ i, DecidableEq (VG i)] {VH₀ : Type*} [Fintype VH₀] [DecidableEq VH₀]
    [∀ i, DecidableRel (G i).Adj]
    (hg : ∀ i, AreReplaceableVerticesWith (G i₀) (G i) (u i₀) (u i) (g i))
    (H₀ : SimpleGraph VH₀) (v₀ : VH₀) (f₀ : (G i₀).neighborSet (u i₀) ≃ H₀.neighborSet v₀)
    [∀ p, DecidableRel (vertexCompFamily i₀ (0 : Fin 1) G u g (fun _ ↦ H₀) (fun _ ↦ v₀)
      (fun _ ↦ Equiv.refl _) f₀ p).Adj] (i₁ i₂ : Fin m) :
    (vertexCompFamily i₀ (0 : Fin 1) G u g (fun _ ↦ H₀) (fun _ ↦ v₀)
      (fun _ ↦ Equiv.refl _) f₀ (i₁, 0)).AreCospectral
      (vertexCompFamily i₀ (0 : Fin 1) G u g (fun _ ↦ H₀) (fun _ ↦ v₀)
        (fun _ ↦ Equiv.refl _) f₀ (i₂, 0)) := by
  classical
  exact vertexCompFamily_areCospectral i₀ (0 : Fin 1) G u g (fun _ ↦ H₀) (fun _ ↦ v₀)
    (fun _ ↦ Equiv.refl _) f₀ hg (fun _ ↦ AreReplaceableVerticesWith.refl H₀ v₀) (i₁, 0) (i₂, 0)

end VertexDouble

section EdgeDouble

variable {m n : ℕ} {VG : Fin m → Type*} {VH : Fin n → Type*} (i₀ : Fin m) (j₀ : Fin n)
  (G : ∀ i : Fin m, SimpleGraph (VG i)) (e₁ : ∀ i : Fin m, Sym2 (VG i))
  (g : ∀ i : Fin m, (e₁ i₀ : Set (VG i₀)) ≃ (e₁ i : Set (VG i)))
  (H : ∀ j : Fin n, SimpleGraph (VH j)) (e₂ : ∀ j : Fin n, Sym2 (VH j))
  (h : ∀ j : Fin n, (e₂ j₀ : Set (VH j₀)) ≃ (e₂ j : Set (VH j)))
  (f : (e₁ i₀ : Set (VG i₀)) ≃ (e₂ j₀ : Set (VH j₀)))

/-- Two-sided `Fin m × Fin n` family of edge compositions (Section 3, L167). -/
@[expose] def edgeCompFamily : ∀ p : Fin m × Fin n, SimpleGraph (VG p.1 ⊕ VH p.2) :=
  fun p ↦ edgeComp (G p.1) (H p.2) (e₁ p.1) (e₂ p.2) (((g p.1).symm.trans f).trans (h p.2))

/-- Definitional expansion of `edgeCompFamily`. -/
theorem edgeCompFamily_def : edgeCompFamily i₀ j₀ G e₁ g H e₂ h f = fun p : Fin m × Fin n ↦
    edgeComp (G p.1) (H p.2) (e₁ p.1) (e₂ p.2) (((g p.1).symm.trans f).trans (h p.2)) := rfl

/-- Evaluation of `edgeCompFamily` at `(i, j) : Fin m × Fin n`. -/
@[simp, grind =] theorem edgeCompFamily_apply (i : Fin m) (j : Fin n) :
    edgeCompFamily i₀ j₀ G e₁ g H e₂ h f (i, j) =
      edgeComp (G i) (H j) (e₁ i) (e₂ j) (((g i).symm.trans f).trans (h j)) := rfl

/-- Vertex count `|V(G_i ◇ H_j)| = N + M` for `edgeCompFamily`. -/
theorem card_edgeCompFamily [∀ i, Fintype (VG i)] [∀ j, Fintype (VH j)] (i : Fin m) (j : Fin n) :
    Fintype.card (VG i ⊕ VH j) = Fintype.card (VG i) + Fintype.card (VH j) :=
  card_edgeComp

/-- Every graph in `edgeCompFamily` is `k`-regular when each `G i` and `H j` are. -/
theorem isRegularOfDegree_edgeCompFamily [∀ i, Fintype (VG i)] [∀ j, Fintype (VH j)]
    [∀ i, DecidableRel (G i).Adj] (he₁ : ∀ i, e₁ i ∈ (G i).edgeSet) [∀ j, DecidableRel (H j).Adj]
    (he₂ : ∀ j, e₂ j ∈ (H j).edgeSet) {k : ℕ} (hG : ∀ i, (G i).IsRegularOfDegree k)
    (hH : ∀ j, (H j).IsRegularOfDegree k)
    [∀ p, DecidableRel (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f p).Adj] (i : Fin m) (j : Fin n) :
    (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f (i, j)).IsRegularOfDegree k := by
  classical
  exact isRegularOfDegree_congr
    (edgeComp (G i) (H j) (e₁ i) (e₂ j) (((g i).symm.trans f).trans (h j)))
    (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f (i, j)) rfl
    (isRegularOfDegree_edgeComp (hG i) (hH j) (he₁ i) (he₂ j) (((g i).symm.trans f).trans (h j)))

/-- Pairwise cospectrality of all `m * n` graphs in `edgeCompFamily` (Section 3, L167). -/
theorem edgeCompFamily_areCospectral [∀ i, Fintype (VG i)] [∀ i, DecidableEq (VG i)]
    [∀ j, Fintype (VH j)] [∀ j, DecidableEq (VH j)] [∀ i, DecidableRel (G i).Adj]
    (hg : ∀ i, AreReplaceableEdgesWith (G i₀) (G i) (e₁ i₀) (e₁ i) (g i))
    [∀ j, DecidableRel (H j).Adj]
    (hh : ∀ j, AreReplaceableEdgesWith (H j₀) (H j) (e₂ j₀) (e₂ j) (h j))
    [∀ p, DecidableRel (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f p).Adj] (p₁ p₂ : Fin m × Fin n) :
    (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f p₁).AreCospectral
      (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f p₂) := by
  classical
  have hcos := ((hg p₁.1).symm.trans (hg p₂.1)).edgeComp_areCospectral_two
    ((hh p₁.2).symm.trans (hh p₂.2)) (((g p₁.1).symm.trans f).trans (h p₁.2))
  exact areCospectral_congr
    (edgeComp (G p₁.1) (H p₁.2) (e₁ p₁.1) (e₂ p₁.2) (((g p₁.1).symm.trans f).trans (h p₁.2)))
    (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f p₁)
    (edgeComp (G p₂.1) (H p₂.2) (e₁ p₂.1) (e₂ p₂.2) (((g p₂.1).symm.trans f).trans (h p₂.2)))
    (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f p₂) rfl rfl
    (hcos.trans (edgeCompCongrEquiv (G p₂.1) (H p₂.2) (e₁ p₂.1) (e₂ p₂.2)
      (by ext; simp)).areCospectral)

/-- Connectedness of `edgeCompFamily` when `G i` and `H j` are connected and `e₂ j` is not a
bridge of `H j`. -/
theorem edgeCompFamily_connected_of_not_isBridge_right (hG : ∀ i, (G i).Connected)
    (hH : ∀ j, (H j).Connected) (hn : ∀ j, ¬ (H j).IsBridge (e₂ j)) (i : Fin m) (j : Fin n) :
    (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f (i, j)).Connected :=
  edgeComp_connected_of_not_isBridge_right (hG i) (hH j) (e₁ i) (hn j)
    (((g i).symm.trans f).trans (h j))

/-- Connectedness of `edgeCompFamily` when `G i` and `H j` are connected and `e₁ i` is not a
bridge of `G i`. -/
theorem edgeCompFamily_connected_of_not_isBridge_left (hG : ∀ i, (G i).Connected)
    (hn : ∀ i, ¬ (G i).IsBridge (e₁ i)) (hH : ∀ j, (H j).Connected) (i : Fin m) (j : Fin n) :
    (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f (i, j)).Connected :=
  edgeComp_connected_of_not_isBridge_left (hG i) (hH j) (hn i) (e₂ j)
    (((g i).symm.trans f).trans (h j))

/-- Singleton right-factor remark for `edgeCompFamily` (`n = 1`). -/
theorem edgeCompFamily_singleton_right {VH₀ : Type*} (H₀ : SimpleGraph VH₀) (e₂₀ : Sym2 VH₀)
    (f₀ : (e₁ i₀ : Set (VG i₀)) ≃ (e₂₀ : Set VH₀)) (i : Fin m) :
    edgeCompFamily i₀ (0 : Fin 1) G e₁ g (fun _ ↦ H₀) (fun _ ↦ e₂₀)
      (fun _ ↦ Equiv.refl _) f₀ (i, 0) = edgeCompSingleFamily i₀ G e₁ g H₀ e₂₀ f₀ i := by
  ext a b; rcases a with x | y <;> rcases b with x' | y' <;> rfl

/-- Singleton right-factor cospectrality for `edgeCompFamily` (`n = 1`) along `e₂₀`. -/
theorem edgeCompFamily_singleton_right_areCospectral [∀ i, Fintype (VG i)]
    [∀ i, DecidableEq (VG i)] {VH₀ : Type*} [Fintype VH₀] [DecidableEq VH₀]
    [∀ i, DecidableRel (G i).Adj]
    (hg : ∀ i, AreReplaceableEdgesWith (G i₀) (G i) (e₁ i₀) (e₁ i) (g i))
    (H₀ : SimpleGraph VH₀) {e₂₀ : Sym2 VH₀} (he₂₀ : e₂₀ ∈ H₀.edgeSet)
    (f₀ : (e₁ i₀ : Set (VG i₀)) ≃ (e₂₀ : Set VH₀))
    [∀ p, DecidableRel (edgeCompFamily i₀ (0 : Fin 1) G e₁ g (fun _ ↦ H₀) (fun _ ↦ e₂₀)
      (fun _ ↦ Equiv.refl _) f₀ p).Adj] (i₁ i₂ : Fin m) :
    (edgeCompFamily i₀ (0 : Fin 1) G e₁ g (fun _ ↦ H₀) (fun _ ↦ e₂₀)
      (fun _ ↦ Equiv.refl _) f₀ (i₁, 0)).AreCospectral
      (edgeCompFamily i₀ (0 : Fin 1) G e₁ g (fun _ ↦ H₀) (fun _ ↦ e₂₀)
        (fun _ ↦ Equiv.refl _) f₀ (i₂, 0)) := by
  classical
  exact edgeCompFamily_areCospectral i₀ (0 : Fin 1) G e₁ g (fun _ ↦ H₀) (fun _ ↦ e₂₀)
    (fun _ ↦ Equiv.refl _) f₀ hg (fun _ ↦ AreReplaceableEdgesWith.refl H₀ he₂₀) (i₁, 0) (i₂, 0)

end EdgeDouble

/-! ### 3. Cyclic Edge Connectivity Bounds (`3 ≤ k`) and `k = 2` (`C₃`) Sharpness Witnesses -/

section CyclicConnectivity

private lemma degree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (iso : G ≃g H) (x : V) : H.degree (iso x) = G.degree x := by
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ iso.symm w)
    (fun w hw ↦ by rw [mem_neighborFinset] at hw ⊢; simpa using iso.symm.map_adj_iff.mpr hw)
    (fun _ _ _ _ h ↦ iso.symm.injective h)
    (fun a ha ↦ ⟨iso a, by rw [mem_neighborFinset] at ha ⊢; exact iso.map_adj_iff.mpr ha,
      iso.symm_apply_apply a⟩)

private lemma two_le_degree_induce_compl_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hG : G.IsRegularOfDegree k) (u : V) (x : ↥({u} : Set V)ᶜ) :
    2 ≤ (G.induce ({u} : Set V)ᶜ).degree x := by
  classical
  have hcard : ((G.neighborFinset x.1).erase u).card ≤ (G.induce ({u} : Set V)ᶜ).degree x := by
    rw [← (G.induce ({u} : Set V)ᶜ).card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun w hw ↦ ?_
    obtain ⟨hwu, hwx⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_image.mpr ⟨⟨w, hwu⟩, ((G.induce ({u} : Set V)ᶜ).mem_neighborFinset x
      ⟨w, hwu⟩).mpr ((G.mem_neighborFinset x.1 w).mp hwx), rfl⟩
  by_cases hmem : u ∈ G.neighborFinset x.1
  · have h1 := Finset.card_erase_add_one hmem
    rw [G.card_neighborFinset_eq_degree, hG.degree_eq x.1] at h1; omega
  · rw [Finset.erase_eq_of_notMem hmem, G.card_neighborFinset_eq_degree, hG.degree_eq x.1]
      at hcard; omega

private lemma two_le_degree_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hG : G.IsRegularOfDegree k) {e : Sym2 V} (he : e ∈ G.edgeSet) (u : V) :
    2 ≤ (G.deleteEdges ({e} : Set (Sym2 V))).degree u := by
  classical
  have hne_diag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
  by_cases hu : u ∈ (e : Set V)
  · obtain ⟨w, hwu, hew⟩ : ∃ w : V, w ≠ u ∧ s(u, w) = e := by
      induction e using Sym2.ind with
      | h a b =>
        rcases (by simpa using hu : u = a ∨ u = b) with rfl | rfl
        · exact ⟨b, Ne.symm ((Sym2.mk_isDiag_iff).not.mp hne_diag), rfl⟩
        · exact ⟨a, (Sym2.mk_isDiag_iff).not.mp hne_diag, Sym2.eq_swap⟩
    have hcard : ((G.neighborFinset u).erase w).card ≤
        (G.deleteEdges ({e} : Set (Sym2 V))).degree u := by
      rw [← (G.deleteEdges ({e} : Set (Sym2 V))).card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun z hz ↦ ?_
      obtain ⟨hzw, huz⟩ := Finset.mem_erase.mp hz
      rw [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨(G.mem_neighborFinset _ _).mp huz, fun h ↦ ?_⟩
      rcases Sym2.eq_iff.mp (h.trans hew.symm) with ⟨_, rfl⟩ | ⟨huw, _⟩ <;> simp_all
    by_cases hmem : w ∈ G.neighborFinset u
    · have h1 := Finset.card_erase_add_one hmem
      rw [G.card_neighborFinset_eq_degree, hG.degree_eq u] at h1; omega
    · rw [Finset.erase_eq_of_notMem hmem, G.card_neighborFinset_eq_degree, hG.degree_eq u]
        at hcard; omega
  · have hcard : G.degree u ≤ (G.deleteEdges ({e} : Set (Sym2 V))).degree u := by
      rw [← G.card_neighborFinset_eq_degree,
        ← (G.deleteEdges ({e} : Set (Sym2 V))).card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun z hz ↦ ?_
      rw [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨(G.mem_neighborFinset _ _).mp hz, fun hse ↦ hu (hse ▸ Sym2.mem_mk_left u z)⟩
    rw [hG.degree_eq u] at hcard; omega

private lemma degree_induce_image_inl {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (G₁ : SimpleGraph α) {J : SimpleGraph (α ⊕ β)} [DecidableRel G₁.Adj] [DecidableRel J.Adj]
    (hadj : ∀ x y : α, J.Adj (.inl x) (.inl y) ↔ G₁.Adj x y) (x₀ : α)
    (hz : Sum.inl x₀ ∈ ((Finset.univ.image Sum.inl : Finset (α ⊕ β)) : Set (α ⊕ β))) :
    (J.induce ((Finset.univ.image Sum.inl : Finset (α ⊕ β)) : Set (α ⊕ β))).degree
      ⟨Sum.inl x₀, hz⟩ = G₁.degree x₀ := by
  let S : Finset (α ⊕ β) := Finset.univ.image Sum.inl
  let iso : G₁ ≃g J.induce (S : Set (α ⊕ β)) := RelIso.mk
    { toFun := fun a ↦ ⟨.inl a, by simp [S]⟩
      invFun := fun
        | ⟨.inl a, _⟩ => a
        | ⟨.inr _, hw⟩ => False.elim (by simp [S] at hw)
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ by
        rcases w with ⟨a | b, hw⟩
        · rfl
        · exact False.elim (by simp [S] at hw) }
    (fun {a b} ↦ hadj a b)
  exact degree_eq_of_iso iso x₀

private lemma degree_induce_compl_image_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G₂ : SimpleGraph β) {J : SimpleGraph (α ⊕ β)}
    [DecidableRel G₂.Adj] [DecidableRel J.Adj]
    (hadj : ∀ x y : β, J.Adj (.inr x) (.inr y) ↔ G₂.Adj x y) (y₀ : β)
    (hz : Sum.inr y₀ ∈ ((Finset.univ.image Sum.inl : Finset (α ⊕ β)) : Set (α ⊕ β))ᶜ) :
    (J.induce ((Finset.univ.image Sum.inl : Finset (α ⊕ β)) : Set (α ⊕ β))ᶜ).degree
      ⟨Sum.inr y₀, hz⟩ = G₂.degree y₀ := by
  let S : Finset (α ⊕ β) := Finset.univ.image Sum.inl
  let iso : G₂ ≃g J.induce (S : Set (α ⊕ β))ᶜ := RelIso.mk
    { toFun := fun b ↦ ⟨.inr b, by simp [S]⟩
      invFun := fun
        | ⟨.inl _, hw⟩ => False.elim (by simp [S] at hw)
        | ⟨.inr b, _⟩ => b
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ by
        rcases w with ⟨a | b, hw⟩
        · exact False.elim (by simp [S] at hw)
        · rfl }
    (fun {a b} ↦ hadj a b)
  exact degree_eq_of_iso iso y₀

/-- **Cyclic edge connectivity bound for `vertexComp` (`3 ≤ k`, Section 3, L187)**:
for `k`-regular `G` and `H` (`3 ≤ k`), `(vertexComp G H u v f).cyclicEdgeConnectivity ≤ k`. -/
theorem cyclicEdgeConnectivity_vertexComp_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v) {k : ℕ} (hk : 3 ≤ k)
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k) :
    (vertexComp G H u v f).cyclicEdgeConnectivity ≤ k := by
  classical
  let W := ↥({u} : Set V₁)ᶜ ⊕ ↥({v} : Set V₂)ᶜ
  let J : SimpleGraph W := vertexComp G H u v f
  let S : Finset W := Finset.univ.image Sum.inl
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp
      (by rw [G.card_neighborFinset_eq_degree, hG.degree_eq u]; omega)
    exact ⟨.inl ⟨a, (G.ne_of_adj ((G.mem_neighborFinset u a).mp ha)).symm⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hScne : Sᶜ.Nonempty := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (by rw [H.card_neighborFinset_eq_degree, hH.degree_eq v]; omega)
    exact ⟨.inr ⟨b, (H.ne_of_adj ((H.mem_neighborFinset v b).mp hb)).symm⟩,
      Finset.mem_compl.mpr (by simp [S])⟩
  have hdegS : ∀ x : (S : Set W), 2 ≤ (J.induce (S : Set W)).degree x := by
    rintro ⟨z, hz⟩; obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    rw [degree_induce_image_inl (G.induce ({u} : Set V₁)ᶜ) (fun _ _ ↦ Iff.rfl)]
    exact two_le_degree_induce_compl_singleton hk hG u x₀
  have hdegSc : ∀ y : (Sᶜ : Set W), 2 ≤ (J.induce (Sᶜ : Set W)).degree y := by
    rintro ⟨z, hz⟩; rcases z with x₀ | y₀
    · exact (hz (by simp [S])).elim
    · rw [degree_induce_compl_image_inl (H.induce ({v} : Set V₂)ᶜ) (fun _ _ ↦ Iff.rfl)]
      exact two_le_degree_induce_compl_singleton hk hH v y₀
  have hbd_card : (J.edgeBoundaryFinset S).card = k := by
    rw [← hG.degree_eq u, ← G.card_neighborSet_eq_degree]; symm
    let ϕ (a : G.neighborSet u) : Sym2 W :=
      s(.inl ⟨a.1, (G.ne_of_adj ((G.mem_neighborSet _ _).mp a.2)).symm⟩,
        .inr ⟨(f a).1, (H.ne_of_adj ((H.mem_neighborSet _ _).mp (f a).2)).symm⟩)
    refine Finset.card_bij (fun a _ ↦ ϕ a)
      (fun a _ ↦ sym2_mem_edgeBoundaryFinset_iff.mpr ⟨(vertexComp_adj_inl_inr G H u v f _ _).mpr
        ⟨a.2, rfl⟩, Or.inl ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [S]⟩⟩)
      (fun _ _ _ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨habs, _⟩
        · exact Subtype.ext (congrArg (Subtype.val : ↥({u} : Set V₁)ᶜ → V₁) (Sum.inl.inj hx))
        · cases habs)
      (fun e he ↦ by
        suffices ∀ p q : W, J.Adj p q → p ∈ S → q ∉ S →
            ∃ a : G.neighborSet u, ∃ _ : a ∈ Finset.univ, ϕ a = s(p, q) by
          induction e using Sym2.inductionOn with
          | _ p q =>
            obtain ⟨hpq, (⟨hp, hq⟩ | ⟨hq, hp⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
            · exact this p q hpq hp hq
            · obtain ⟨a, ha, heq⟩ := this q p hpq.symm hq hp
              exact ⟨a, ha, heq.trans Sym2.eq_swap⟩
        intro p q hpq hp hq
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
        rcases q with x' | y
        · exact (hq (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
        · obtain ⟨hx, hy⟩ := (vertexComp_adj_inl_inr G H u v f x y).mp hpq
          let b : ↥({v} : Set V₂)ᶜ := ⟨(f ⟨x.1, hx⟩).1,
            (H.ne_of_adj ((H.mem_neighborSet _ _).mp (f ⟨x.1, hx⟩).2)).symm⟩
          exact ⟨⟨x.1, hx⟩, Finset.mem_univ _, congrArg (fun z : W ↦ s(Sum.inl x, z))
            (congrArg Sum.inr (Subtype.ext hy : b = y))⟩)
  simpa [hbd_card] using
    J.cyclicEdgeConnectivity_le_card_edgeBoundaryFinset S hSne hScne hdegS hdegSc

/-- **Repaired cyclic edge connectivity bound for `edgeComp` (`3 ≤ k`)**: for `k`-regular
`G` and `H` (`3 ≤ k`) and edges `e₁ ∈ G.edgeSet`, `e₂ ∈ H.edgeSet`,
`(edgeComp G H e₁ e₂ f).cyclicEdgeConnectivity ≤ 2`. -/
theorem cyclicEdgeConnectivity_edgeComp_le_two {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) {k : ℕ} (hk : 3 ≤ k)
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k) :
    (edgeComp G H e₁ e₂ f).cyclicEdgeConnectivity ≤ 2 := by
  classical
  let J : SimpleGraph (V₁ ⊕ V₂) := edgeComp G H e₁ e₂ f
  let S : Finset (V₁ ⊕ V₂) := Finset.univ.image Sum.inl
  have hSne : S.Nonempty := by
    induction e₁ using Sym2.ind with | h u₁ _ => exact ⟨.inl u₁, by simp [S]⟩
  have hScne : Sᶜ.Nonempty := by
    induction e₂ using Sym2.ind with | h v₁ _ => exact ⟨.inr v₁, by simp [S]⟩
  have hdegS : ∀ x : (S : Set (V₁ ⊕ V₂)), 2 ≤ (J.induce (S : Set (V₁ ⊕ V₂))).degree x := by
    rintro ⟨z, hz⟩; obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    rw [degree_induce_image_inl (G.deleteEdges ({e₁} : Set (Sym2 V₁))) (fun _ _ ↦ by simp [J])]
    exact two_le_degree_deleteEdges_singleton hk hG he₁ u₀
  have hdegSc : ∀ y : (Sᶜ : Set (V₁ ⊕ V₂)), 2 ≤ (J.induce (Sᶜ : Set (V₁ ⊕ V₂))).degree y := by
    rintro ⟨z, hz⟩; rcases z with u₀ | v₀
    · exact (hz (by simp [S])).elim
    · rw [degree_induce_compl_image_inl (H.deleteEdges ({e₂} : Set (Sym2 V₂)))
        (fun _ _ ↦ by simp [J])]
      exact two_le_degree_deleteEdges_singleton hk hH he₂ v₀
  have hbd_card : (J.edgeBoundaryFinset S).card = 2 := by
    have he₁_card : Fintype.card (e₁ : Set V₁) = 2 := by
      have hne_diag : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeSet he₁
      induction e₁ using Sym2.ind with
      | h a b =>
        rw [Fintype.card_of_finset' ({a, b} : Finset V₁) (fun x ↦ by simp),
          Finset.card_pair ((Sym2.mk_isDiag_iff).not.mp hne_diag)]
    rw [← he₁_card]; symm
    refine Finset.card_bij (fun (a : (e₁ : Set V₁)) _ ↦ s(.inl a.1, .inr (f a).1))
      (fun a _ ↦ sym2_mem_edgeBoundaryFinset_iff.mpr
        ⟨(edgeComp_adj_inl_inr G H e₁ e₂ f _ _).mpr ⟨a.2, rfl⟩,
          Or.inl ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [S]⟩⟩)
      (fun _ _ _ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨habs, _⟩
        · exact Subtype.ext (Sum.inl.inj hx)
        · cases habs)
      (fun e he ↦ by
        suffices ∀ p q : V₁ ⊕ V₂, J.Adj p q → p ∈ S → q ∉ S →
            ∃ a : (e₁ : Set V₁), ∃ _ : a ∈ Finset.univ, s(.inl a.1, .inr (f a).1) = s(p, q) by
          induction e using Sym2.inductionOn with
          | _ p q =>
            obtain ⟨hpq, (⟨hp, hq⟩ | ⟨hq, hp⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
            · exact this p q hpq hp hq
            · obtain ⟨a, ha, heq⟩ := this q p hpq.symm hq hp
              exact ⟨a, ha, heq.trans Sym2.eq_swap⟩
        intro p q hpq hp hq
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
        rcases q with u' | v
        · exact (hq (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
        · obtain ⟨hu, hv⟩ := (edgeComp_adj_inl_inr G H e₁ e₂ f u v).mp hpq
          exact ⟨⟨u, hu⟩, Finset.mem_univ _, by simp [hv]⟩)
  simpa [hbd_card] using
    J.cyclicEdgeConnectivity_le_card_edgeBoundaryFinset S hSne hScne hdegS hdegSc

/-- Cyclic edge connectivity of `edgeComp G H e₁ e₂ f` is at most `k` when `3 ≤ k`. -/
theorem cyclicEdgeConnectivity_edgeComp_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) {k : ℕ} (hk : 3 ≤ k)
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k) :
    (edgeComp G H e₁ e₂ f).cyclicEdgeConnectivity ≤ k :=
  (cyclicEdgeConnectivity_edgeComp_le_two he₁ he₂ f hk hG hH).trans
    (by exact_mod_cast (by omega : 2 ≤ k))

/-- Every member of `vertexCompFamily` for `3 ≤ k` satisfies `λ_c ≤ k` (Section 3, L187). -/
theorem cyclicEdgeConnectivity_vertexCompFamily_le {m n : ℕ} {VG : Fin m → Type*}
    [∀ i, Fintype (VG i)] {VH : Fin n → Type*} [∀ j, Fintype (VH j)] (i₀ : Fin m) (j₀ : Fin n)
    {G : ∀ i : Fin m, SimpleGraph (VG i)} [∀ i, DecidableRel (G i).Adj] (u : ∀ i : Fin m, VG i)
    (g : ∀ i : Fin m, (G i₀).neighborSet (u i₀) ≃ (G i).neighborSet (u i))
    {H : ∀ j : Fin n, SimpleGraph (VH j)} [∀ j, DecidableRel (H j).Adj] (v : ∀ j : Fin n, VH j)
    (h : ∀ j : Fin n, (H j₀).neighborSet (v j₀) ≃ (H j).neighborSet (v j))
    (f : (G i₀).neighborSet (u i₀) ≃ (H j₀).neighborSet (v j₀)) {k : ℕ} (hk : 3 ≤ k)
    (hG : ∀ i, (G i).IsRegularOfDegree k) (hH : ∀ j, (H j).IsRegularOfDegree k)
    (i : Fin m) (j : Fin n) :
    (vertexCompFamily i₀ j₀ G u g H v h f (i, j)).cyclicEdgeConnectivity ≤ k :=
  cyclicEdgeConnectivity_vertexComp_le (u i) (v j) (((g i).symm.trans f).trans (h j)) hk
    (hG i) (hH j)

/-- Every member of `edgeCompFamily` for `3 ≤ k` satisfies `λ_c ≤ k` (Section 3, L187). -/
theorem cyclicEdgeConnectivity_edgeCompFamily_le {m n : ℕ} {VG : Fin m → Type*}
    [∀ i, Fintype (VG i)] {VH : Fin n → Type*} [∀ j, Fintype (VH j)] (i₀ : Fin m) (j₀ : Fin n)
    {G : ∀ i : Fin m, SimpleGraph (VG i)} [∀ i, DecidableRel (G i).Adj]
    {e₁ : ∀ i : Fin m, Sym2 (VG i)} (he₁ : ∀ i, e₁ i ∈ (G i).edgeSet)
    (g : ∀ i : Fin m, (e₁ i₀ : Set (VG i₀)) ≃ (e₁ i : Set (VG i)))
    {H : ∀ j : Fin n, SimpleGraph (VH j)} [∀ j, DecidableRel (H j).Adj]
    {e₂ : ∀ j : Fin n, Sym2 (VH j)} (he₂ : ∀ j, e₂ j ∈ (H j).edgeSet)
    (h : ∀ j : Fin n, (e₂ j₀ : Set (VH j₀)) ≃ (e₂ j : Set (VH j)))
    (f : (e₁ i₀ : Set (VG i₀)) ≃ (e₂ j₀ : Set (VH j₀))) {k : ℕ} (hk : 3 ≤ k)
    (hG : ∀ i, (G i).IsRegularOfDegree k) (hH : ∀ j, (H j).IsRegularOfDegree k)
    (i : Fin m) (j : Fin n) :
    (edgeCompFamily i₀ j₀ G e₁ g H e₂ h f (i, j)).cyclicEdgeConnectivity ≤ k :=
  cyclicEdgeConnectivity_edgeComp_le (he₁ i) (he₂ j) (((g i).symm.trans f).trans (h j)) hk
    (hG i) (hH j)

/-- Unconstructibility corollary (Section 3, L187): for `3 ≤ k`, no graph `K` with
`(k : ℕ∞) < K.cyclicEdgeConnectivity` is isomorphic to a `vertexComp` of `k`-regular graphs. -/
theorem not_iso_vertexComp_of_lt_cyclicEdgeConnectivity {V V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] {K : SimpleGraph V} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hK : (k : ℕ∞) < K.cyclicEdgeConnectivity) (hG : G.IsRegularOfDegree k)
    (hH : H.IsRegularOfDegree k) (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v) :
    IsEmpty (K ≃g vertexComp G H u v f) :=
  ⟨fun iso ↦ not_lt_of_ge (iso.cyclicEdgeConnectivity_eq.symm ▸
    cyclicEdgeConnectivity_vertexComp_le u v f hk hG hH) hK⟩

/-- Unconstructibility corollary (Section 3, L187): for `3 ≤ k`, no graph `K` with
`(k : ℕ∞) < K.cyclicEdgeConnectivity` is isomorphic to an `edgeComp` of `k`-regular graphs. -/
theorem not_iso_edgeComp_of_lt_cyclicEdgeConnectivity {V V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K : SimpleGraph V} {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k) (hK : (k : ℕ∞) < K.cyclicEdgeConnectivity)
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k) {e₁ : Sym2 V₁}
    (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) : IsEmpty (K ≃g edgeComp G H e₁ e₂ f) :=
  ⟨fun iso ↦ not_lt_of_ge (iso.cyclicEdgeConnectivity_eq.symm ▸
    cyclicEdgeConnectivity_edgeComp_le he₁ he₂ f hk hG hH) hK⟩

/-- Every finite connected `2`-regular graph has cyclic edge connectivity `⊤`. -/
theorem cyclicEdgeConnectivity_eq_top_of_connected_of_isRegularOfDegree_two {V : Type*}
    [Fintype V] {C : SimpleGraph V} [DecidableRel C.Adj]
    (hC_conn : C.Connected) (hC_reg : C.IsRegularOfDegree 2) :
    C.cyclicEdgeConnectivity = ⊤ := by
  classical
  refine top_le_iff.mp (le_cyclicEdgeConnectivity_iff.mpr fun F hF ↦ ?_)
  obtain ⟨_, u, v, p, _, hp, _, hnr⟩ := isCyclicEdgeCut_iff_exists_isCycle.mp hF
  let pC : C.Walk u u := p.map (Hom.ofLE (C.deleteEdges_le F))
  have hpC : pC.IsCycle := hp.map Function.injective_id
  have hclosed : ∀ {w z : V}, w ∈ pC.support → C.Adj w z → z ∈ pC.support := by
    intro w z hw hadj
    have hz_mem : z ∈ pC.toSubgraph.neighborSet w := by
      have hsub : pC.toSubgraph.neighborSet w ⊆ C.neighborSet w :=
        fun _ ha ↦ (C.mem_neighborSet w _).mpr ha.adj_sub
      have hncard_C : (C.neighborSet w).ncard = 2 := by
        rw [← C.coe_neighborFinset w, Set.ncard_coe_finset, C.card_neighborFinset_eq_degree,
          hC_reg.degree_eq w]
      rw [Set.eq_of_subset_of_ncard_le hsub
        (by have := hpC.ncard_neighborSet_toSubgraph_eq_two hw; omega)]
      exact (C.mem_neighborSet w z).mpr hadj
    simpa using hz_mem.snd_mem
  have hv_mem : v ∈ pC.support := by
    obtain ⟨wuv⟩ := hC_conn u v
    suffices ∀ {a b : V} (q : C.Walk a b), a ∈ pC.support → b ∈ pC.support from
      this wuv pC.start_mem_support
    intro a b q; induction q with
    | nil => exact id
    | @cons _ _ _ hxy _ ih => exact fun hx ↦ ih (hclosed hx hxy)
  exact (hnr (Walk.reachable_of_mem_support p.start_mem_support
    (by simpa [pC, Walk.support_map] using hv_mem))).elim

/-- **Boundary sharpness for `vertexComp` at `k = 2`**: composing two copies of `C₃` at `0`
yields a connected `2`-regular graph whose cyclic edge connectivity is `⊤` (`¬ (· ≤ 2)`). -/
theorem cyclicEdgeConnectivity_vertexComp_cycleGraph_three
    (f : (cycleGraph 3).neighborSet 0 ≃ (cycleGraph 3).neighborSet 0) :
    let G₂ := vertexComp (cycleGraph 3) (cycleGraph 3) 0 0 f
    G₂.Connected ∧ G₂.IsRegularOfDegree 2 ∧ G₂.cyclicEdgeConnectivity = ⊤ ∧
      ¬ (G₂.cyclicEdgeConnectivity ≤ (2 : ℕ)) := by
  classical
  have hpre : ((cycleGraph 3).induce ({(0 : Fin 3)} : Set (Fin 3))ᶜ).Preconnected := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩; revert ha hb; fin_cases a <;> fin_cases b <;> intro ha hb <;>
      first | exact (ha rfl).elim | exact (hb rfl).elim | exact Reachable.rfl
            | exact Adj.reachable (show (cycleGraph 3).Adj 1 2 by decide)
            | exact Adj.reachable (show (cycleGraph 3).Adj 2 1 by decide)
  have hconn := vertexComp_connected_of_preconnected_right
    (connected_cycleGraph_add_one (n := 2)) 0 0 hpre f ⟨1, by decide⟩
  have hreg := isRegularOfDegree_vertexComp (fun _ ↦ cycleGraph_degree_three_le (n := 0))
    (fun _ ↦ cycleGraph_degree_three_le (n := 0)) 0 0 f
  have htop := cyclicEdgeConnectivity_eq_top_of_connected_of_isRegularOfDegree_two hconn hreg
  exact ⟨hconn, hreg, htop, by simp [htop]⟩

/-- **Boundary sharpness for `edgeComp` at `k = 2`**: composing two copies of `C₃` along
`s(0, 1)` yields a connected `2`-regular graph whose cyclic edge connectivity is `⊤`
(`¬ (· ≤ 2)`). -/
theorem cyclicEdgeConnectivity_edgeComp_cycleGraph_three
    (f : ((s((0 : Fin 3), 1) : Sym2 (Fin 3)) : Set (Fin 3)) ≃
      ((s((0 : Fin 3), 1) : Sym2 (Fin 3)) : Set (Fin 3))) :
    let H₂ := edgeComp (cycleGraph 3) (cycleGraph 3) s(0, 1) s(0, 1) f
    H₂.Connected ∧ H₂.IsRegularOfDegree 2 ∧ H₂.cyclicEdgeConnectivity = ⊤ ∧
      ¬ (H₂.cyclicEdgeConnectivity ≤ (2 : ℕ)) := by
  classical
  have hnb : ¬ (cycleGraph 3).IsBridge s((0 : Fin 3), 1) := by
    rw [isBridge_iff, not_not]
    exact (show ((cycleGraph 3).deleteEdges {s(0, 1)}).Adj 0 2 by decide).reachable.trans
      (show ((cycleGraph 3).deleteEdges {s((0 : Fin 3), 1)}).Adj 2 1 by decide).reachable
  have hconn := edgeComp_connected_of_not_isBridge_right
    (connected_cycleGraph_add_one (n := 2)) (connected_cycleGraph_add_one (n := 2)) s(0, 1) hnb f
  have hreg := isRegularOfDegree_edgeComp (fun _ ↦ cycleGraph_degree_three_le (n := 0))
    (fun _ ↦ cycleGraph_degree_three_le (n := 0)) (by decide) (by decide) f
  have htop := cyclicEdgeConnectivity_eq_top_of_connected_of_isRegularOfDegree_two hconn hreg
  exact ⟨hconn, hreg, htop, by simp [htop]⟩

end CyclicConnectivity

end Papers.arxiv_2110_04985
