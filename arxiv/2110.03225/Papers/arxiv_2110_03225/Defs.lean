module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinglensana Phanjoubam, Sainkupar Mn
   Mawiong, "On general Sombor index", arXiv:2110.03225, https://arxiv.org/abs/2110.03225, DOI:
   https://doi.org/10.1142/S1793557123500523. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Parametric
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# General Sombor Index and Bi-Regular Graph Characterizations (`arXiv:2110.03225v1`, §§1–2)

This module formalizes Section 1 (definition of the general Sombor index $SO_\alpha(G)$, its
specializations to the Sombor and forgotten indices, and bridges to canonical upstream topological
indices) and the structural graph-theoretic part of Section 2 (bi-degreed and bi-regular graphs,
Lemma 2.1, and Remark 2.2) of Phanjoubam and Mawiong, *On general Sombor index*
(`arXiv:2110.03225v1`), under standard Lean axioms.

## Main declarations

- **Section 1 (Topological indices and $SO_\alpha(G)$)**:
  `Papers.arxiv_2110_03225.generalSomborIndex`,
  `Papers.arxiv_2110_03225.generalSomborIndex_def`,
  `Papers.arxiv_2110_03225.generalSomborIndex_eq_sum_edgeFinset`,
  `Papers.arxiv_2110_03225.generalSomborIndex_bot`,
  `Papers.arxiv_2110_03225.generalSomborIndex_zero`,
  `Papers.arxiv_2110_03225.generalSomborIndex_one`,
  `Papers.arxiv_2110_03225.generalSomborIndex_two`,
  `Papers.arxiv_2110_03225.generalSomborIndex_nonneg`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pos`,
  `Papers.arxiv_2110_03225.generalSomborIndex_eq_zero_iff`,
  `Papers.arxiv_2110_03225.generalSomborIndex_iso`,
  `Papers.arxiv_2110_03225.generalSomborIndex_eq_of_eq`,
  `Papers.arxiv_2110_03225.generalSomborIndex_sum`,
  `Papers.arxiv_2110_03225.generalSomborIndex_induce_support`,
  `Papers.arxiv_2110_03225.generalSomborIndex_of_isRegularOfDegree`,
  `Papers.arxiv_2110_03225.sumConnectivityIndex`,
  `Papers.arxiv_2110_03225.generalFirstZagrebIndex_three_eq_forgottenIndex`.
- **Section 2 (Bi-degreed and bi-regular characterizations)**:
  `Papers.arxiv_2110_03225.IsBidegreed`,
  `Papers.arxiv_2110_03225.IsBiregular`,
  `Papers.arxiv_2110_03225.lemma1_biregular_tfae`,
  `Papers.arxiv_2110_03225.remark1_biregular_sq_tfae`,
  `Papers.arxiv_2110_03225.const_deg_sq_sum_iff_isRegular_or_isBiregular`,
  `Papers.arxiv_2110_03225.const_deg_sq_sum_iff_forall_adj`,
  `Papers.arxiv_2110_03225.isBidegreed_completeBipartiteGraph_one_two`,
  `Papers.arxiv_2110_03225.isBiregular_completeBipartiteGraph_one_two`,
  `Papers.arxiv_2110_03225.exists_isBidegreed_and_isBiregular`.

## Source correspondence

- `main.tex` lines 100–112: `generalFirstZagrebIndex_three_eq_forgottenIndex`,
  `sumConnectivityIndex`, `generalSomborIndex`, `generalSomborIndex_one`,
  `generalSomborIndex_two`.
- `main.tex` lines 114–115: `IsBidegreed`, `IsBiregular`.
- `main.tex` lines 117–123 (``): `lemma1_biregular_tfae`.
- `main.tex` lines 124–132 (``): `remark1_biregular_sq_tfae`,
  `const_deg_sq_sum_iff_isRegular_or_isBiregular`.

## Formalization Notes

None for the definitions and Section 2 statements in this module.
-/

public section

namespace Papers.arxiv_2110_03225

open SimpleGraph
open scoped Finset

/-! ### 1. Definition and Basic API for the General Sombor Index -/

section TopologicalIndices

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **general Sombor index** of a finite simple graph `G` with real parameter `α`:
$$SO_\alpha(G) = \sum_{uv \in E(G)} \bigl(d_G(u)^2 + d_G(v)^2\bigr)^{\alpha / 2}.$$
Bridged directly to `SimpleGraph.generalSomborIndex G (α / 2)` from
`PaperLib.Combinatorics.TopologicalIndex.Parametric`. -/
noncomputable def generalSomborIndex (α : ℝ) : ℝ :=
  SimpleGraph.generalSomborIndex G (α / 2)

theorem generalSomborIndex_def (α : ℝ) :
    generalSomborIndex G α = SimpleGraph.generalSomborIndex G (α / 2) := by rfl

/-- Explicit edge-finset sum form of `generalSomborIndex`. -/
theorem generalSomborIndex_eq_sum_edgeFinset (α : ℝ) :
    generalSomborIndex G α = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2),
        fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e := by
  rw [generalSomborIndex_def, SimpleGraph.generalSomborIndex_def,
    SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]

/-- The **sum-connectivity index** $\chi(G) = \sum_{uv \in E(G)} (d_G(u) + d_G(v))^{-1/2}$,
specialized from `SimpleGraph.generalSumConnectivityIndex`. -/
noncomputable def sumConnectivityIndex : ℝ :=
  SimpleGraph.generalSumConnectivityIndex G (-1 / 2)

theorem sumConnectivityIndex_def :
    sumConnectivityIndex G = SimpleGraph.generalSumConnectivityIndex G (-1 / 2) := by rfl

/-- Explicit edge-finset sum form of `sumConnectivityIndex`. -/
theorem sumConnectivityIndex_eq_sum_edgeFinset :
    sumConnectivityIndex G = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ 1 / Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ)),
        fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e := by
  rw [sumConnectivityIndex_def, SimpleGraph.generalSumConnectivityIndex_def,
    SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ (-1 / 2 : ℝ) =
      1 / Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ))
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, one_div]

/-- When `p = 3`, the general first Zagreb index (`SimpleGraph.genZerothOrderRandicIndex`) equals
the forgotten index `G.forgottenIndex`. -/
theorem generalFirstZagrebIndex_three_eq_forgottenIndex :
    G.genZerothOrderRandicIndex 3 = G.forgottenIndex := by
  rw [G.genZerothOrderRandicIndex_eq_sum 3, G.forgottenIndex_eq_sum_degree_cube]
  exact Finset.sum_congr rfl fun u _ ↦ Real.rpow_natCast (G.degree u : ℝ) 3

@[simp]
theorem generalSomborIndex_bot (α : ℝ) :
    generalSomborIndex (⊥ : SimpleGraph V) α = 0 :=
  SimpleGraph.generalSomborIndex_bot (α / 2)

@[simp]
theorem generalSomborIndex_zero :
    generalSomborIndex G 0 = (#G.edgeFinset : ℝ) := by
  rw [generalSomborIndex_def, zero_div, SimpleGraph.generalSomborIndex_zero]

/-- At `α = 1`, the general Sombor index specializes to the Sombor index $SO(G)$. -/
@[simp]
theorem generalSomborIndex_one :
    generalSomborIndex G 1 = G.somborIndex := by
  rw [generalSomborIndex_def]
  exact SimpleGraph.generalSomborIndex_one_div_two G

/-- At `α = 2`, the general Sombor index specializes to the forgotten index $F(G)$. -/
@[simp]
theorem generalSomborIndex_two :
    generalSomborIndex G 2 = G.forgottenIndex := by
  rw [generalSomborIndex_def, div_self two_ne_zero]
  exact SimpleGraph.generalSomborIndex_one G

/-- Nonnegativity of `generalSomborIndex`. -/
theorem generalSomborIndex_nonneg (α : ℝ) : 0 ≤ generalSomborIndex G α :=
  SimpleGraph.generalSomborIndex_nonneg G (α / 2)

/-- Strict positivity of `generalSomborIndex` when `G` has at least one edge. -/
theorem generalSomborIndex_pos {α : ℝ} (hm : 1 ≤ #G.edgeFinset) :
    0 < generalSomborIndex G α :=
  SimpleGraph.generalSomborIndex_pos G (Finset.card_pos.mp hm) (α / 2)

end TopologicalIndices

section GeneralSomborOps

/-- Graph isomorphisms preserve `generalSomborIndex`. -/
theorem generalSomborIndex_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α : ℝ) :
    generalSomborIndex G α = generalSomborIndex H α :=
  SimpleGraph.Iso.generalSomborIndex_eq e (α / 2)

/-- Equality of graphs on `V` implies equality of `generalSomborIndex` across arbitrary
`DecidableRel` instances. -/
theorem generalSomborIndex_eq_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) (α : ℝ) :
    generalSomborIndex G α = generalSomborIndex H α :=
  generalSomborIndex_iso ⟨Equiv.refl V, by intro a b; simp [h]⟩ α

/-- `generalSomborIndex G α = 0` if and only if `G` is edgeless (`⊥`). -/
theorem generalSomborIndex_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    generalSomborIndex G α = 0 ↔ G = ⊥ := by
  constructor
  · intro h0
    by_contra hne
    have hm : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr (G.edgeFinset_nonempty.mpr hne)
    exact (generalSomborIndex_pos G hm).ne' h0
  · intro hbot
    rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot]

/-- Additivity of `generalSomborIndex` over disjoint unions of simple graphs. -/
theorem generalSomborIndex_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [inst : DecidableRel (G ⊕g H).Adj] (α : ℝ) :
    generalSomborIndex (G ⊕g H) α = generalSomborIndex G α + generalSomborIndex H α := by
  have heq : inst = TauCeti.instDecidableRelSumAdj G H := Subsingleton.elim _ _
  subst heq
  simp only [generalSomborIndex_def, SimpleGraph.generalSomborIndex_def]
  exact SimpleGraph.edgeDegreeSum_sum G H _ _

/-- Deleting isolated vertices (restricting to `G.support`) leaves `generalSomborIndex`
unchanged. -/
theorem generalSomborIndex_induce_support {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    generalSomborIndex (G.induce G.support) α = generalSomborIndex G α := by
  rw [generalSomborIndex_eq_sum_edgeFinset, generalSomborIndex_eq_sum_edgeFinset,
    ← G.map_edgeFinset_induce_of_support_subset subset_rfl, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change (((G.induce G.support).degree u : ℝ) ^ 2 +
        ((G.induce G.support).degree v : ℝ) ^ 2) ^ (α / 2) =
      ((G.degree u.val : ℝ) ^ 2 + (G.degree v.val : ℝ) ^ 2) ^ (α / 2)
    rw [G.degree_induce_support u, G.degree_induce_support v]

/-- Closed form of $SO_\alpha(G)$ on any `d`-regular graph (`d ≥ 1`):
$SO_\alpha(G) = (2 : \mathbb{R})^{\alpha / 2} \cdot |E(G)| \cdot d^\alpha$. -/
theorem generalSomborIndex_of_isRegularOfDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (hd_pos : 1 ≤ d) (α : ℝ) :
    generalSomborIndex G α = (2 : ℝ) ^ (α / 2) * (#G.edgeFinset : ℝ) * (d : ℝ) ^ α := by
  rw [generalSomborIndex_def, hd.generalSomborIndex_eq (α / 2)]
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (d : ℝ) 2,
    ← Real.rpow_mul hd_real.le]
  ring_nf

end GeneralSomborOps

/-! ### 2. Regular, Bi-Degreed, and Bi-Regular Graphs (Lemma 2.1 and Remark 2.2) -/

section RegularBiregular

/-- A finite simple graph `G` is **bi-degreed** if it has exactly two distinct vertex degrees. -/
def IsBidegreed {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.degreeSet.card = 2

theorem isBidegreed_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBidegreed G ↔ G.degreeSet.card = 2 := by rfl

@[simp]
theorem isBidegreed_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBidegreed G ↔ G.degreeSet.card = 2 := by rfl

/-- Bridge between the paper's terminology `IsBidegreed` and
`PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues`'s `SimpleGraph.IsBiregular`. -/
theorem isBidegreed_iff_threeEigenvalues_isBiregular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBidegreed G ↔ SimpleGraph.IsBiregular G :=
  isBidegreed_iff G |>.trans (SimpleGraph.isBiregular_iff G).symm

/-- A finite simple graph `G` is **bi-regular** (or **semi-regular bipartite**) if `G` is
connected and admits a bipartition `V = A ∪ B` into nonempty disjoint partite sets such that
every vertex in `A` has degree `G.maxDegree` and every vertex in `B` has degree `G.minDegree`. -/
def IsBiregular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧
    G.IsBipartiteWith A B ∧ (∀ u ∈ A, G.degree u = G.maxDegree) ∧
    (∀ v ∈ B, G.degree v = G.minDegree)

theorem isBiregular_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBiregular G ↔ G.Connected ∧ ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧
      A ∪ B = Set.univ ∧ G.IsBipartiteWith A B ∧ (∀ u ∈ A, G.degree u = G.maxDegree) ∧
      (∀ v ∈ B, G.degree v = G.minDegree) := by rfl

/-- Every bi-regular graph is connected. -/
theorem IsBiregular.connected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsBiregular G) : G.Connected := h.1

/-- Every bi-regular graph is bipartite. -/
theorem IsBiregular.isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsBiregular G) : G.IsBipartite := by
  rcases h.2 with ⟨_, _, _, _, _, hbp, _, _⟩
  exact hbp.isBipartite

/-- Bridge to `PaperLib.Combinatorics.TopologicalIndex.Randic`'s
`SimpleGraph.IsBiregularOfDegrees`. -/
theorem IsBiregular.isBiregularOfDegrees {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsBiregular G) :
    G.IsBiregularOfDegrees G.maxDegree G.minDegree := by
  rcases h.2 with ⟨A, B, _, _, huniv, hbp, hdegA, hdegB⟩
  refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · have hu : u ∈ A ∪ B := by rw [huniv]; trivial
    rcases hu with huA | huB
    · exact Or.inl (hdegA u huA)
    · exact Or.inr (hdegB u huB)
  · rcases hbp.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · exact Or.inl ⟨hdegA u huA, hdegB v hvB⟩
    · exact Or.inr ⟨hdegB u huB, hdegA v hvA⟩

private lemma isRegular_iff_degree_eq {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [G.LocallyFinite] : G.IsRegular ↔ ∀ u v : V, G.degree u = G.degree v := by
  constructor
  · rintro ⟨d, hd⟩ u v; rw [hd.degree_eq u, hd.degree_eq v]
  · intro h; obtain ⟨v₀⟩ := ‹Nonempty V›; exact ⟨G.degree v₀, fun u ↦ h u v₀⟩

private lemma degree_eq_of_even_walk {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hstep : ∀ ⦃u v w : V⦄, G.Adj u w → G.Adj w v → G.degree u = G.degree v) :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v), p.length = 2 * k → G.degree u = G.degree v
  | 0, u, v, p, hp => by cases p with | nil => rfl | cons _ _ => simp at hp
  | k + 1, u, v, p, hp => by
    cases p with
    | nil => simp at hp
    | cons h₁ p₁ =>
      cases p₁ with
      | nil => simp at hp; omega
      | cons h₂ p₂ =>
        simp only [Walk.length_cons] at hp
        exact (hstep h₁ h₂).trans (degree_eq_of_even_walk hstep k p₂ (by omega))

private lemma isBiregular_of_twoStep_degree_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnreg : ¬ G.IsRegular)
    (hstep : ∀ ⦃u v w : V⦄, G.Adj u w → G.Adj w v → G.degree u = G.degree v) :
    IsBiregular G := by
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨u₀⟩ := hne
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnreg ⟨0, fun v ↦ G.degree_eq_zero_of_subsingleton v⟩
  obtain ⟨z₀, hz₀⟩ := exists_ne u₀
  obtain ⟨p₀⟩ := hconn.preconnected u₀ z₀
  have hp₀_ne : ¬ p₀.Nil := fun hnil ↦ hz₀ (Walk.Nil.eq hnil).symm
  obtain ⟨v₀, hadj₀⟩ : ∃ v₀, G.Adj u₀ v₀ := by
    cases p₀ with
    | nil => exact absurd Walk.Nil.nil hp₀_ne
    | cons h _ => exact ⟨_, h⟩
  let E : Set V := {x | ∃ p : G.Walk u₀ x, Even p.length}
  let O : Set V := {x | ∃ p : G.Walk u₀ x, Odd p.length}
  have hE_deg : ∀ x ∈ E, G.degree x = G.degree u₀ := by
    rintro x ⟨p, k, hk⟩
    exact (degree_eq_of_even_walk hstep k p (by omega)).symm
  have hO_deg : ∀ y ∈ O, G.degree y = G.degree v₀ := by
    rintro y ⟨p, k, hk⟩
    have hcons : (Walk.cons hadj₀.symm p).length = 2 * (k + 1) := by
      simp [Walk.length_cons, hk]; ring
    exact (degree_eq_of_even_walk hstep (k + 1) (Walk.cons hadj₀.symm p) hcons).symm
  have huniv : E ∪ O = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨p⟩ := hconn.preconnected u₀ x
    rcases Nat.even_or_odd p.length with hev | hodd
    · exact Or.inl ⟨p, hev⟩
    · exact Or.inr ⟨p, hodd⟩
  have hdeg_ne : G.degree u₀ ≠ G.degree v₀ := by
    intro heq; apply hnreg; refine ⟨G.degree u₀, fun x ↦ ?_⟩
    have hx : x ∈ E ∪ O := by rw [huniv]; trivial
    rcases hx with hxE | hxO
    · exact hE_deg x hxE
    · rw [hO_deg x hxO, heq]
  have hdisj : Disjoint E O := by
    rw [Set.disjoint_left]; intro x hxE hxO
    exact hdeg_ne ((hE_deg x hxE).symm.trans (hO_deg x hxO))
  have hbp : G.IsBipartiteWith E O := by
    refine ⟨hdisj, fun x y hxy ↦ ?_⟩
    have hx : x ∈ E ∪ O := by rw [huniv]; trivial
    rcases hx with ⟨p, hev⟩ | ⟨p, hodd⟩
    · refine Or.inl ⟨⟨p, hev⟩, ⟨p.concat hxy, ?_⟩⟩
      rcases hev with ⟨k, hk⟩; exact ⟨k, by simp [Walk.length_concat, hk, two_mul]⟩
    · refine Or.inr ⟨⟨p, hodd⟩, ⟨p.concat hxy, ?_⟩⟩
      rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by simp [Walk.length_concat, hk]; ring⟩
  have hu₀ : u₀ ∈ E := ⟨Walk.nil, ⟨0, rfl⟩⟩
  have hv₀ : v₀ ∈ O := ⟨hadj₀.toWalk, ⟨0, by simp⟩⟩
  by_cases hlt : G.degree v₀ < G.degree u₀
  · have hmax : G.maxDegree = G.degree u₀ := le_antisymm
      (G.maxDegree_le_of_forall_degree_le _ fun x ↦ by
        rcases (by rw [huniv]; trivial : x ∈ E ∪ O) with hxE | hxO
        · rw [hE_deg x hxE]
        · rw [hO_deg x hxO]; omega) (G.degree_le_maxDegree u₀)
    have hmin : G.minDegree = G.degree v₀ := le_antisymm (G.minDegree_le_degree v₀)
      (G.le_minDegree_of_forall_le_degree _ fun x ↦ by
        rcases (by rw [huniv]; trivial : x ∈ E ∪ O) with hxE | hxO
        · rw [hE_deg x hxE]; omega
        · rw [hO_deg x hxO])
    exact ⟨hconn, E, O, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, huniv, hbp,
      fun u hu ↦ by rw [hE_deg u hu, hmax], fun v hv ↦ by rw [hO_deg v hv, hmin]⟩
  · have hlt' : G.degree u₀ < G.degree v₀ := by omega
    have hmax : G.maxDegree = G.degree v₀ := le_antisymm
      (G.maxDegree_le_of_forall_degree_le _ fun x ↦ by
        rcases (by rw [huniv]; trivial : x ∈ E ∪ O) with hxE | hxO
        · rw [hE_deg x hxE]; omega
        · rw [hO_deg x hxO]) (G.degree_le_maxDegree v₀)
    have hmin : G.minDegree = G.degree u₀ := le_antisymm (G.minDegree_le_degree u₀)
      (G.le_minDegree_of_forall_le_degree _ fun x ↦ by
        rcases (by rw [huniv]; trivial : x ∈ E ∪ O) with hxE | hxO
        · rw [hE_deg x hxE]
        · rw [hO_deg x hxO]; omega)
    exact ⟨hconn, O, E, ⟨v₀, hv₀⟩, ⟨u₀, hu₀⟩, by rw [Set.union_comm, huniv], hbp.symm,
      fun u hu ↦ by rw [hO_deg u hu, hmax], fun v hv ↦ by rw [hE_deg v hv, hmin]⟩

private lemma isBiregular_iff_isBidegreed_and_const_sub {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnreg : ¬ G.IsRegular) :
    IsBiregular G ↔
      IsBidegreed G ∧ ∃ c : ℕ, 0 < c ∧
        ∀ ⦃u v : V⦄, G.Adj u v → Int.natAbs ((G.degree u : ℤ) - G.degree v) = c := by
  have hne : Nonempty V := hconn.nonempty
  constructor
  · rintro ⟨_, A, B, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, huniv, hbp, hdegA, hdegB⟩
    have hne_mm : G.minDegree ≠ G.maxDegree :=
      fun heq ↦ hnreg ((G.isRegular_iff_minDegree_eq_maxDegree).mpr heq)
    have hlt_mm : G.minDegree < G.maxDegree := by
      have hle := (G.minDegree_le_degree u₀).trans (G.degree_le_maxDegree u₀)
      omega
    have himg : G.degreeSet = {G.maxDegree, G.minDegree} := by
      ext d
      simp only [SimpleGraph.mem_degreeSet_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        rcases (by rw [huniv]; trivial : x ∈ A ∪ B) with hxA | hxB
        · exact Or.inl (hdegA x hxA)
        · exact Or.inr (hdegB x hxB)
      · rintro (rfl | rfl)
        · exact ⟨u₀, hdegA u₀ hu₀⟩
        · exact ⟨v₀, hdegB v₀ hv₀⟩
    refine ⟨?_, G.maxDegree - G.minDegree, by omega, fun u v huv ↦ ?_⟩
    · rw [isBidegreed_iff, himg, Finset.card_pair hne_mm.symm]
    · rcases hbp.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hdegA u hu, hdegB v hv]; omega
      · rw [hdegB u hu, hdegA v hv]; omega
  · rintro ⟨hbi, c, _, hdiff⟩
    apply isBiregular_of_twoStep_degree_eq hconn hnreg
    intro u v w huw hwv
    have h1 := hdiff huw
    have h2 := hdiff hwv.symm
    obtain ⟨a, b, _, himg⟩ := Finset.card_eq_two.mp (isBidegreed_iff G |>.mp hbi)
    have hu_mem : G.degree u ∈ ({a, b} : Finset ℕ) :=
      himg ▸ (SimpleGraph.mem_degreeSet_iff G (G.degree u)).mpr ⟨u, rfl⟩
    have hv_mem : G.degree v ∈ ({a, b} : Finset ℕ) :=
      himg ▸ (SimpleGraph.mem_degreeSet_iff G (G.degree v)).mpr ⟨v, rfl⟩
    have hw_mem : G.degree w ∈ ({a, b} : Finset ℕ) :=
      himg ▸ (SimpleGraph.mem_degreeSet_iff G (G.degree w)).mpr ⟨w, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem hw_mem
    rcases hw_mem with hw | hw <;> rcases hu_mem with hu | hu <;> rcases hv_mem with hv | hv <;>
      omega

private lemma isBiregular_iff_const_degree_add {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnreg : ¬ G.IsRegular) :
    IsBiregular G ↔
      ∃ c : ℕ, 0 < c ∧ ∀ ⦃u v : V⦄, G.Adj u v → G.degree u + G.degree v = c := by
  have hne : Nonempty V := hconn.nonempty
  constructor
  · rintro ⟨_, A, B, _, _, _, hbp, hdegA, hdegB⟩
    have hpos : 0 < G.maxDegree := by
      by_contra h0
      have hmax0 : G.maxDegree = 0 := by omega
      exact hnreg ⟨0, fun v ↦ Nat.eq_zero_of_le_zero ((G.degree_le_maxDegree v).trans hmax0.le)⟩
    refine ⟨G.maxDegree + G.minDegree, by omega, fun u v huv ↦ ?_⟩
    rcases hbp.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hdegA u hu, hdegB v hv]
    · rw [hdegB u hu, hdegA v hv, add_comm]
  · rintro ⟨c, _, hsum⟩
    apply isBiregular_of_twoStep_degree_eq hconn hnreg
    intro u v w huw hwv
    have h1 := hsum huw
    have h2 := hsum hwv
    omega

/-- **Lemma 2.1** (``): For a connected non-regular finite simple graph `G`, the
following three statements are equivalent:
1. `G` is bi-regular;
2. `G` is bi-degreed and `|d_G(u) - d_G(v)| > 0` is constant across all edges `uv` of `G`;
3. `d_G(u) + d_G(v) > 0` is constant across all edges `uv` of `G`. -/
theorem lemma1_biregular_tfae {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnreg : ¬ G.IsRegular) :
    List.TFAE [
      IsBiregular G,
      IsBidegreed G ∧ ∃ c : ℕ, 0 < c ∧
        ∀ ⦃u v : V⦄, G.Adj u v → Int.natAbs ((G.degree u : ℤ) - G.degree v) = c,
      ∃ c : ℕ, 0 < c ∧ ∀ ⦃u v : V⦄, G.Adj u v → G.degree u + G.degree v = c] := by
  tfae_have 1 ↔ 2 := isBiregular_iff_isBidegreed_and_const_sub hconn hnreg
  tfae_have 1 ↔ 3 := isBiregular_iff_const_degree_add hconn hnreg
  tfae_finish

/-- **Remark 2.2** (``): For a connected non-regular finite simple graph `G`,
condition (3) of Lemma 2.1 can be replaced by `d_G(u)^2 + d_G(v)^2 > 0` being constant across all
edges `uv` of `G`. -/
theorem remark1_biregular_sq_tfae {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnreg : ¬ G.IsRegular) :
    List.TFAE [
      IsBiregular G,
      IsBidegreed G ∧ ∃ c : ℕ, 0 < c ∧
        ∀ ⦃u v : V⦄, G.Adj u v → Int.natAbs ((G.degree u : ℤ) - G.degree v) = c,
      ∃ c : ℕ, 0 < c ∧
        ∀ ⦃u v : V⦄, G.Adj u v → G.degree u ^ 2 + G.degree v ^ 2 = c] := by
  have hne : Nonempty V := hconn.nonempty
  tfae_have 1 ↔ 2 := isBiregular_iff_isBidegreed_and_const_sub hconn hnreg
  tfae_have 1 → 3 := by
    rintro ⟨_, A, B, _, _, _, hbp, hdegA, hdegB⟩
    have hpos : 0 < G.maxDegree := by
      by_contra h0
      have hmax0 : G.maxDegree = 0 := by omega
      exact hnreg ⟨0, fun v ↦ Nat.eq_zero_of_le_zero ((G.degree_le_maxDegree v).trans hmax0.le)⟩
    refine ⟨G.maxDegree ^ 2 + G.minDegree ^ 2, by positivity, fun u v huv ↦ ?_⟩
    rcases hbp.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hdegA u hu, hdegB v hv]
    · rw [hdegB u hu, hdegA v hv, add_comm]
  tfae_have 3 → 1 := by
    rintro ⟨c, _, hsq⟩
    apply isBiregular_of_twoStep_degree_eq hconn hnreg
    intro u v w huw hwv
    have h1 := hsq huw
    have h2 := hsq hwv.symm
    have heq_sq : G.degree u ^ 2 = G.degree v ^ 2 := by omega
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) heq_sq
  tfae_finish

/-- On any connected finite simple graph `G` (including regular non-bipartite graphs), `d_G(u)^2 +
d_G(v)^2` is constant across all edges if and only if `G` is regular or bi-regular. -/
theorem const_deg_sq_sum_iff_isRegular_or_isBiregular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (∃ c : ℝ, ∀ ⦃u v : V⦄, G.Adj u v → (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = c) ↔
      G.IsRegular ∨ IsBiregular G := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases hreg : G.IsRegular
    · exact Or.inl hreg
    · refine Or.inr (isBiregular_of_twoStep_degree_eq hconn hreg fun u v w huw hwv ↦ ?_)
      have h1 := hc huw
      have h2 := hc hwv.symm
      have hsq : (G.degree u : ℝ) ^ 2 = (G.degree v : ℝ) ^ 2 := by linarith
      have hsq_nat : G.degree u ^ 2 = G.degree v ^ 2 := by exact_mod_cast hsq
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq_nat
  · rintro (⟨d, hd⟩ | hbi)
    · exact ⟨2 * (d : ℝ) ^ 2, fun u v _ ↦ by rw [hd.degree_eq u, hd.degree_eq v]; ring⟩
    · rcases hbi.2 with ⟨A, B, _, _, _, hbp, hdegA, hdegB⟩
      refine ⟨(G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2, fun u v huv ↦ ?_⟩
      rcases hbp.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hdegA u hu, hdegB v hv]
      · rw [hdegB u hu, hdegA v hv, add_comm]

/-- For a general (possibly disconnected) finite simple graph `G`, `d_G(u)^2 + d_G(v)^2` is
constant across all edges if and only if `d_G(u)^2 + d_G(v)^2` takes a constant value on
`G.edgeFinset`. On `G.Connected`, this sharpens to `G.IsRegular ∨ IsBiregular G`. -/
theorem const_deg_sq_sum_iff_forall_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (∃ c : ℝ, ∀ ⦃u v : V⦄, G.Adj u v → (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = c) ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
        (G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2 =
          (G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2 := by
  constructor
  · rintro ⟨c, hc⟩ u₁ v₁ u₂ v₂ h1 h2
    rw [hc h1, hc h2]
  · intro h
    rcases G.edgeFinset.eq_empty_or_nonempty with hem | ⟨e, he⟩
    · refine ⟨0, fun u v huv ↦ ?_⟩
      exfalso
      have hm : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
      rw [hem] at hm
      exact Finset.notMem_empty _ hm
    · induction e using Sym2.ind with
      | _ u₀ v₀ =>
        have huv₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
        exact ⟨(G.degree u₀ : ℝ) ^ 2 + (G.degree v₀ : ℝ) ^ 2,
          fun u v huv ↦ h huv huv₀⟩

/-- Unconditional non-degenerate witness: the complete bipartite graph $K_{1, 2}$
(`completeBipartiteGraph (Fin 1) (Fin 2)`) is bi-degreed with degree set `{1, 2}`. -/
theorem isBidegreed_completeBipartiteGraph_one_two
    {inst : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj} :
    @IsBidegreed _ _ (completeBipartiteGraph (Fin 1) (Fin 2)) inst := by
  let G := completeBipartiteGraph (Fin 1) (Fin 2)
  have hdegSet : G.degreeSet = {2, 1} := by
    ext d
    simp only [SimpleGraph.mem_degreeSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | inl u =>
        rw [SimpleGraph.degree_completeBipartiteGraph_inl 1 2 u]
        exact Or.inl rfl
      | inr v =>
        rw [SimpleGraph.degree_completeBipartiteGraph_inr 1 2 v]
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨.inl 0, SimpleGraph.degree_completeBipartiteGraph_inl 1 2 0⟩
      · exact ⟨.inr 0, SimpleGraph.degree_completeBipartiteGraph_inr 1 2 0⟩
  rw [isBidegreed_iff, hdegSet]
  exact Finset.card_pair (by decide)

/-- Unconditional non-degenerate witness: the complete bipartite graph $K_{1, 2}$
(`completeBipartiteGraph (Fin 1) (Fin 2)`) is bi-regular (connected, non-regular, and bipartite
with partite degrees `2 = Δ(K_{1, 2})` and `1 = δ(K_{1, 2})`). -/
theorem isBiregular_completeBipartiteGraph_one_two
    {inst : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj} :
    @IsBiregular _ _ (completeBipartiteGraph (Fin 1) (Fin 2)) inst := by
  let G := completeBipartiteGraph (Fin 1) (Fin 2)
  have hconn : G.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    cases x with
    | inl u =>
      cases y with
      | inl u' =>
        exact (Adj.reachable (by simp [G] : G.Adj (.inl u) (.inr 0))).trans
          (Adj.reachable (by simp [G]))
      | inr v =>
        exact Adj.reachable (by simp [G])
    | inr v =>
      cases y with
      | inl u =>
        exact Adj.reachable (by simp [G])
      | inr v' =>
        exact (Adj.reachable (by simp [G] : G.Adj (.inr v) (.inl 0))).trans
          (Adj.reachable (by simp [G]))
  refine ⟨hconn, Set.range Sum.inl, Set.range Sum.inr, ⟨.inl 0, 0, rfl⟩, ⟨.inr 0, 0, rfl⟩,
    ?_, SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 1) (Fin 2), ?_, ?_⟩
  · ext x
    cases x <;> simp
  · rintro _ ⟨u, rfl⟩
    rw [SimpleGraph.degree_completeBipartiteGraph_inl 1 2 u,
      SimpleGraph.maxDegree_completeBipartiteGraph (by decide) (by decide)]
    rfl
  · rintro _ ⟨v, rfl⟩
    rw [SimpleGraph.degree_completeBipartiteGraph_inr 1 2 v,
      SimpleGraph.minDegree_completeBipartiteGraph (by decide) (by decide)]
    rfl

/-- Unconditional existential non-degenerate witness: there exists a finite simple graph that is
simultaneously bi-degreed and bi-regular (`K_{1, 2}`). -/
theorem exists_isBidegreed_and_isBiregular :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsBidegreed G ∧ IsBiregular G := by
  classical
  exact ⟨Fin 1 ⊕ Fin 2, inferInstance, completeBipartiteGraph (Fin 1) (Fin 2),
    Classical.decRel _, isBidegreed_completeBipartiteGraph_one_two,
    isBiregular_completeBipartiteGraph_one_two⟩

end RegularBiregular

end Papers.arxiv_2110_03225
