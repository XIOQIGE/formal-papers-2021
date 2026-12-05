module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Yaping Mao, Kinkar Chandra Das,
   Yilun Shang, "Nordhaus-Guddum type results for the Steiner Gutman index of graphs",
   arXiv:2107.05742, https://arxiv.org/abs/2107.05742. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.Revan
public import Papers.arxiv_2107_05742.SteinerDist

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Powerset

/-!
# Steiner Graph Indices and Complement Degree Helpers

Steiner topological indices (`steinerWienerIndex`, `steinerDegreeDistance`, `gutmanIndex`,
`steinerGutmanIndex`), pendant counts, and shared degree-product and complement helpers for
`arXiv:2107.05742` (`main.tex`), formalized under standard Lean
axioms inside `Papers.arxiv_2107_05742` on top of `SteinerDist`, `SimpleGraph.wienerIndex`,
`SimpleGraph.IsRegular`, and `SimpleGraph.minDegree_compl`.

## Main declarations

- **Topological indices and pendant counts**:
  `steinerWienerIndex` ($\mathrm{SW}_k$), `steinerDegreeDistance` ($\mathrm{SDD}_k$),
  `gutmanIndex` ($\mathrm{Gut}$), `steinerGutmanIndex` ($\mathrm{SGut}_k$), and
  `pendantCount`, together with `_def` and `_iso` invariance theorems, `k = 1, 2, n`
  specializations (`steinerWienerIndex_one`, `two_mul_steinerWienerIndex_two`,
  `steinerWienerIndex_two_eq_wienerIndex`, `steinerWienerIndex_card`,
  `steinerGutmanIndex_two_eq_gutmanIndex`, `steinerGutmanIndex_card_of_connected`,
  `steinerGutmanIndex_card_of_isRegularOfDegree`), and complement evaluation
  `steinerGutmanIndex_compl_eq`.
- **Degree-product and complement helpers**:
  `degree_pos_of_connected`, `minDegree_pos_of_connected`,
  `card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex`,
  `steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree`,
  `steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff`,
  `steinerGutmanIndex_eq_card_verts_sub_one_mul_sum_prod_degree_iff`,
  `sum_powersetCard_sum_degree`, `two_mul_card_edgeFinset_le`,
  `two_mul_card_edgeFinset_compl`, `four_le_card_of_connected_of_compl_connected`,
  `one_le_minDegree_and_maxDegree_le_card_sub_two`.

## Source correspondence

Corresponds to `main.tex`:
- **Section 1 (Introduction)**: definitions and specializations of Steiner $k$-Wiener index
  $\mathrm{SW}_k(G)$, $k$-center Steiner degree distance $\mathrm{SDD}_k(G)$, Gutman index
  $\mathrm{Gut}(G)$, and Steiner $k$-Gutman index $\mathrm{SGut}_k(G)$.
- **Section 2 (Proof ingredients)**: sandwich bounds on $\mathrm{SGut}_k(G)$, equality criteria,
  and double counting of vertex degrees over $k$-subsets.
- **Section 3 (Complement helpers)**: order bound $n \ge 4$ and degree/edge relations between a
  connected graph $G$ and its connected complement $\overline{G}$.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

/-! ### 1. Steiner Topological Indices and Pendant Count -/

section Indices

variable {V W : Type*}

private lemma two_mul_sum_powersetCard_two [Fintype V] [DecidableEq V]
    (g : V → V → ℕ) (hsymm : ∀ u v, g u v = g v u) (hdiag : ∀ v, g v v = 0)
    (F : Finset V → ℕ) (hF : ∀ u v, u ≠ v → F {u, v} = g u v) :
    2 * (∑ S ∈ (Finset.univ : Finset V).powersetCard 2, F S) = ∑ u : V, ∑ v : V, g u v := by
  have hprod : ∑ u : V, ∑ v : V, g u v =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, g p.1 p.2 := by
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × V)) (fun p ↦ p.1 ≠ p.2)]
    have h1 : (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2) =
        (Finset.univ : Finset V).offDiag := by
      ext ⟨u, v⟩
      simp [Finset.mem_offDiag]
    have h2 : ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ ¬ p.1 ≠ p.2), g p.1 p.2 =
        0 := Finset.sum_eq_zero fun ⟨u, v⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hp
      subst hp
      exact hdiag u
    rw [h1, h2, add_zero]
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset V).offDiag)
    (t := (Finset.univ : Finset V).powersetCard 2)
    (g := fun p ↦ ({p.1, p.2} : Finset V))
    (fun p hp ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_offDiag.mp hp).2.2⟩)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
  have hfib : (Finset.univ : Finset V).offDiag.filter (fun p ↦ ({p.1, p.2} : Finset V) = {a, b}) =
      {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, heq⟩
      have hx : x ∈ ({a, b} : Finset V) := heq ▸ by simp
      have hy : y ∈ ({a, b} : Finset V) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hxy
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, rfl⟩
      · exact ⟨hab.symm, Finset.pair_comm _ _⟩
  have hne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
  rw [hfib, Finset.sum_pair hne, hF a b hab, hsymm b a, ← two_mul]

private lemma even_double_sum_of_symm_diag_zero [Fintype V]
    (g : V → V → ℕ) (hsymm : ∀ u v, g u v = g v u) (hdiag : ∀ v, g v v = 0) :
    Even (∑ u : V, ∑ v : V, g u v) := by
  classical
  let F : Finset V → ℕ := fun S ↦ (∑ a ∈ S, ∑ b ∈ S, g a b) / 2
  have hF : ∀ u v, u ≠ v → F {u, v} = g u v := fun u v huv ↦ by
    dsimp [F]
    rw [Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv,
      hdiag u, hdiag v, zero_add, add_zero, hsymm v u, ← two_mul, Nat.mul_div_right _ (by decide)]
  rw [← two_mul_sum_powersetCard_two g hsymm hdiag F hF]
  exact even_two_mul _

private lemma map_symm_map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (S' : Finset W) :
    (S'.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = S' := by
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨v, ⟨w', hw', hv⟩, hw⟩
    have hww' : w = w' := by
      rw [← hw, ← hv]
      exact e.right_inv w'
    exact hww' ▸ hw'
  · intro hw
    exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.right_inv w⟩

private lemma sum_powersetCard_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (k : ℕ) (f : Finset V → ℕ) (f' : Finset W → ℕ)
    (hf : ∀ S : Finset V, f S = f' (S.map e.toEquiv.toEmbedding)) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard k, f S =
      ∑ S' ∈ (Finset.univ : Finset W).powersetCard k, f' S' := by
  refine Finset.sum_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro S' hS'
    rw [Finset.mem_powersetCard] at hS'
    exact ⟨S'.map e.symm.toEquiv.toEmbedding, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map, hS'.2]⟩, map_symm_map_iso e S'⟩
  · intro S _
    exact hf S

/-- The **Steiner $k$-Wiener index** $\mathrm{SW}_k(G) = \sum_{S \subseteq V, |S| = k} d_G(S)$. -/
noncomputable def steinerWienerIndex [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ∑ S ∈ (Finset.univ : Finset V).powersetCard k, steinerDist G S

/-- Definitional formula for `steinerWienerIndex`. -/
lemma steinerWienerIndex_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    steinerWienerIndex G k = ∑ S ∈ (Finset.univ : Finset V).powersetCard k, steinerDist G S := by
  rw [steinerWienerIndex]

/-- Graph isomorphisms preserve `steinerWienerIndex`. -/
theorem steinerWienerIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (k : ℕ) : steinerWienerIndex G k = steinerWienerIndex G' k := by
  rw [steinerWienerIndex_def, steinerWienerIndex_def]
  exact sum_powersetCard_iso e k _ _ fun S ↦ (steinerDist_iso e S).symm

/-- For a connected finite simple graph, `steinerWienerIndex G 1 = 0`. -/
theorem steinerWienerIndex_one [Fintype V] {G : SimpleGraph V} :
    G.Connected → steinerWienerIndex G 1 = 0 := by
  intro _
  rw [steinerWienerIndex_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
  exact steinerDist_singleton G v

/-- Twice `steinerWienerIndex G 2` equals the ordered vertex-pair distance sum
$\sum_{u, v \in V} d_G(u, v)$ for any connected finite simple graph. -/
theorem two_mul_steinerWienerIndex_two [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    2 * steinerWienerIndex G 2 = ∑ u : V, ∑ v : V, G.dist u v := by
  classical
  rw [steinerWienerIndex_def]
  exact two_mul_sum_powersetCard_two G.dist (fun _ _ ↦ G.dist_comm) (fun _ ↦ G.dist_self)
    (steinerDist G) (fun u v _ ↦ steinerDist_pair hG u v)

/-- For a connected finite simple graph, `steinerWienerIndex G 2` equals the Wiener index
`G.wienerIndex`. -/
theorem steinerWienerIndex_two_eq_wienerIndex [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : steinerWienerIndex G 2 = G.wienerIndex := by
  have h2 := two_mul_steinerWienerIndex_two hG
  have hw := G.two_mul_wienerIndex
  simp_rw [transmission_def] at hw
  omega

/-- For a connected finite simple graph,
`steinerWienerIndex G (Fintype.card V) = Fintype.card V - 1`. -/
theorem steinerWienerIndex_card [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    steinerWienerIndex G (Fintype.card V) = Fintype.card V - 1 := by
  rw [steinerWienerIndex_def, ← Finset.card_univ, Finset.powersetCard_self,
    Finset.sum_singleton, Finset.card_univ, steinerDist_univ hG]

/-- The **$k$-center Steiner degree distance**
$\mathrm{SDD}_k(G) = \sum_{S \subseteq V, |S| = k} (\sum_{v \in S} \deg_G(v)) d_G(S)$. -/
noncomputable def steinerDegreeDistance [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset V).powersetCard k, (∑ v ∈ S, G.degree v) * steinerDist G S

/-- Definitional formula for `steinerDegreeDistance`. -/
lemma steinerDegreeDistance_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    steinerDegreeDistance G k =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k, (∑ v ∈ S, G.degree v) * steinerDist G S := by
  simp only [steinerDegreeDistance]
  congr!

/-- Graph isomorphisms preserve `steinerDegreeDistance`. -/
theorem steinerDegreeDistance_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (k : ℕ) : steinerDegreeDistance G k = steinerDegreeDistance G' k := by
  classical
  rw [steinerDegreeDistance_def, steinerDegreeDistance_def]
  refine sum_powersetCard_iso e k _ _ fun S ↦ ?_
  rw [Finset.sum_map, steinerDist_iso e S]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ (e.degree_eq v).symm

/-- The **Gutman index**
$\mathrm{Gut}(G) = \frac{1}{2} \sum_{u, v \in V} \deg_G(u) \deg_G(v) d_G(u, v)$. -/
noncomputable def gutmanIndex [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (∑ u : V, ∑ v : V, G.degree u * G.degree v * G.dist u v) / 2

/-- Definitional formula for `gutmanIndex`. -/
lemma gutmanIndex_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    gutmanIndex G = (∑ u : V, ∑ v : V, G.degree u * G.degree v * G.dist u v) / 2 := by
  simp only [gutmanIndex]
  congr!

/-- Twice the Gutman index equals the ordered vertex-pair sum
$\sum_{u, v \in V} \deg_G(u) \deg_G(v) d_G(u, v)$. -/
theorem two_mul_gutmanIndex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * gutmanIndex G = ∑ u : V, ∑ v : V, G.degree u * G.degree v * G.dist u v := by
  rw [gutmanIndex_def]
  refine Nat.mul_div_cancel' (even_iff_two_dvd.mp ?_)
  exact even_double_sum_of_symm_diag_zero (fun u v ↦ G.degree u * G.degree v * G.dist u v)
    (fun u v ↦ by rw [mul_comm (G.degree u) (G.degree v), G.dist_comm])
    (fun v ↦ by simp)

/-- Graph isomorphisms preserve `gutmanIndex`. -/
theorem gutmanIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : gutmanIndex G = gutmanIndex G' := by
  classical
  rw [gutmanIndex_def, gutmanIndex_def]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  simp only [RelIso.coe_fn_toEquiv]
  rw [e.degree_eq u, e.degree_eq v, e.dist_eq u v]

/-- The **Steiner $k$-Gutman index**
$\mathrm{SGut}_k(G) = \sum_{S \subseteq V, |S| = k} (\prod_{v \in S} \deg_G(v)) d_G(S)$. -/
noncomputable def steinerGutmanIndex [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset V).powersetCard k, (∏ v ∈ S, G.degree v) * steinerDist G S

/-- Definitional formula for `steinerGutmanIndex`. -/
lemma steinerGutmanIndex_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    steinerGutmanIndex G k =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k, (∏ v ∈ S, G.degree v) * steinerDist G S := by
  simp only [steinerGutmanIndex]
  congr!

/-- Expansion of `steinerGutmanIndex Gᶜ k` in terms of `Fintype.card V - 1 - G.degree v`. -/
theorem steinerGutmanIndex_compl_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    steinerGutmanIndex Gᶜ k =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
        (∏ v ∈ S, (Fintype.card V - 1 - G.degree v)) * steinerDist Gᶜ S := by
  classical
  rw [steinerGutmanIndex_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [G.degree_compl v]

/-- Graph isomorphisms preserve `steinerGutmanIndex`. -/
theorem steinerGutmanIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (k : ℕ) : steinerGutmanIndex G k = steinerGutmanIndex G' k := by
  classical
  rw [steinerGutmanIndex_def, steinerGutmanIndex_def]
  refine sum_powersetCard_iso e k _ _ fun S ↦ ?_
  rw [Finset.prod_map, steinerDist_iso e S]
  congr 1
  exact Finset.prod_congr rfl fun v _ ↦ (e.degree_eq v).symm

/-- For a connected finite simple graph, `steinerGutmanIndex G 2` equals the Gutman index
`gutmanIndex G`. -/
theorem steinerGutmanIndex_two_eq_gutmanIndex [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    steinerGutmanIndex G 2 = gutmanIndex G := by
  classical
  have h2 : 2 * steinerGutmanIndex G 2 =
      ∑ u : V, ∑ v : V, G.degree u * G.degree v * G.dist u v := by
    rw [steinerGutmanIndex_def]
    refine two_mul_sum_powersetCard_two (fun u v ↦ G.degree u * G.degree v * G.dist u v)
      (fun u v ↦ by rw [mul_comm (G.degree u) (G.degree v), G.dist_comm])
      (fun v ↦ by simp)
      (fun S ↦ (∏ v ∈ S, G.degree v) * steinerDist G S) ?_
    intro u v huv
    rw [Finset.prod_pair huv, steinerDist_pair hG u v]
  have hg := two_mul_gutmanIndex G
  omega

/-- For a connected finite simple graph of order `n`, `steinerGutmanIndex G n` equals the product
of all vertex degrees multiplied by `n - 1`. -/
theorem steinerGutmanIndex_card_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    steinerGutmanIndex G (Fintype.card V) = (∏ v : V, G.degree v) * (Fintype.card V - 1) := by
  rw [steinerGutmanIndex_def, ← Finset.card_univ, Finset.powersetCard_self,
    Finset.sum_singleton, Finset.card_univ, steinerDist_univ hG]

/-- For a connected `d`-regular finite simple graph of order `n`,
`steinerGutmanIndex G n = d ^ n * (n - 1)`. -/
theorem steinerGutmanIndex_card_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree d) :
    steinerGutmanIndex G (Fintype.card V) = d ^ Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [steinerGutmanIndex_card_of_connected hG]
  congr 1
  trans ∏ _v : V, d
  · exact Finset.prod_congr rfl fun v _ ↦ by convert hreg v
  · simp

/-- The **pendant count** of `G`, i.e., the number of vertices of degree `1`. -/
noncomputable def pendantCount [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).filter fun v ↦ G.degree v = 1).card

/-- Definitional formula for `pendantCount`. -/
lemma pendantCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendantCount G = ((Finset.univ : Finset V).filter fun v ↦ G.degree v = 1).card := by
  simp only [pendantCount]
  congr!

/-- Graph isomorphisms preserve `pendantCount`. -/
theorem pendantCount_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : pendantCount G = pendantCount G' := by
  classical
  rw [pendantCount_def, pendantCount_def]
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [e.degree_eq v, hv]
  · intro v₁ _ v₂ _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    have he := e.degree_eq (e.symm w)
    rw [e.apply_symm_apply, hw] at he
    exact he.symm

end Indices

/-! ### 2. Shared Degree-Product and Complement Helpers -/

section SharedHelpers

variable {V : Type*}

/-- Every vertex of a connected finite graph on at least two vertices has degree at least `1`. -/
theorem degree_pos_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) : ∀ v : V, 1 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact fun v ↦ hG.preconnected.degree_pos_of_nontrivial v

/-- A connected finite graph on at least two vertices has minimum degree at least `1`. -/
theorem minDegree_pos_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) : 1 ≤ G.minDegree := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hG.one_le_minDegree

/-- Lower Steiner-distance sandwich bound on `steinerGutmanIndex`. -/
theorem card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (k : ℕ) :
    (k - 1) * (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) ≤
      steinerGutmanIndex G k := by
  rw [steinerGutmanIndex_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hle : k - 1 ≤ steinerDist G S := by
    rw [← (Finset.mem_powersetCard.mp hS).2]
    exact card_sub_one_le_steinerDist hG S
  rw [mul_comm (k - 1)]
  exact Nat.mul_le_mul_left _ hle

/-- Upper Steiner-distance sandwich bound on `steinerGutmanIndex`. -/
theorem steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (k : ℕ) :
    steinerGutmanIndex G k ≤
      (Fintype.card V - 1) *
        (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) := by
  rw [steinerGutmanIndex_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [mul_comm (Fintype.card V - 1)]
  exact Nat.mul_le_mul_left _ (steinerDist_le_card_sub_one hG S)

/-- For a connected finite graph and `2 ≤ k ≤ Fintype.card V`, equality holds in the lower
Steiner-distance sandwich bound on `steinerGutmanIndex` if and only if every `k`-subset has
Steiner distance `k - 1`. -/
theorem steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    steinerGutmanIndex G k =
        (k - 1) * (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) ↔
      ∀ S ∈ (Finset.univ : Finset V).powersetCard k, steinerDist G S = k - 1 := by
  have hn : 2 ≤ Fintype.card V := hk2.trans hkn
  have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ degree_pos_of_connected hG hn v
  rw [steinerGutmanIndex_def, Finset.mul_sum]
  simp_rw [mul_comm (k - 1) _]
  have hle : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
      (∏ v ∈ S, G.degree v) * (k - 1) ≤ (∏ v ∈ S, G.degree v) * steinerDist G S := by
    intro S hS
    refine Nat.mul_le_mul_left _ ?_
    rw [← (Finset.mem_powersetCard.mp hS).2]
    exact card_sub_one_le_steinerDist hG S
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  refine forall₂_congr fun S _ ↦ ?_
  have hprod_pos : 0 < ∏ v ∈ S, G.degree v := Finset.prod_pos fun v _ ↦ hdeg_pos v
  constructor
  · intro h
    exact (Nat.mul_left_cancel hprod_pos h).symm
  · intro h
    rw [h]

/-- For a connected finite graph and `2 ≤ k ≤ Fintype.card V`, equality holds in the upper
Steiner-distance sandwich bound on `steinerGutmanIndex` if and only if `k = Fintype.card V`. -/
theorem steinerGutmanIndex_eq_card_verts_sub_one_mul_sum_prod_degree_iff [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    steinerGutmanIndex G k =
        (Fintype.card V - 1) *
          (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) ↔
      k = Fintype.card V := by
  have hn : 2 ≤ Fintype.card V := hk2.trans hkn
  have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ degree_pos_of_connected hG hn v
  rw [steinerGutmanIndex_def, Finset.mul_sum]
  simp_rw [mul_comm (Fintype.card V - 1) _]
  have hle : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
      (∏ v ∈ S, G.degree v) * steinerDist G S ≤
        (∏ v ∈ S, G.degree v) * (Fintype.card V - 1) :=
    fun S _ ↦ Nat.mul_le_mul_left _ (steinerDist_le_card_sub_one hG S)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro hall
    obtain ⟨S₀, hS₀, hS₀_dist⟩ := exists_powersetCard_steinerDist_eq hG (by omega) hkn
    have hprod_pos : 0 < ∏ v ∈ S₀, G.degree v := Finset.prod_pos fun v _ ↦ hdeg_pos v
    have heq := Nat.mul_left_cancel hprod_pos (hall S₀ hS₀)
    omega
  · rintro rfl S hS
    rw [← Finset.card_univ, Finset.powersetCard_self, Finset.mem_singleton] at hS
    subst hS
    rw [steinerDist_univ hG]

/-- Double counting of vertex degrees over all `k`-element vertex subsets when `1 ≤ k ≤ |V|`. -/
theorem sum_powersetCard_sum_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} :
    1 ≤ k → k ≤ Fintype.card V →
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∑ v ∈ S, G.degree v =
        2 * #G.edgeFinset * (Fintype.card V - 1).choose (k - 1) := by
  intro hk1 _
  classical
  have hswap :
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∑ v ∈ S, G.degree v =
        ∑ v : V, ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
          (if v ∈ S then G.degree v else 0) := by
    calc ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∑ v ∈ S, G.degree v
        = ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
            ∑ v : V, (if v ∈ S then G.degree v else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ v : V, ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
            (if v ∈ S then G.degree v else 0) := Finset.sum_comm
  rw [hswap]
  have hvert : ∀ v : V,
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k, (if v ∈ S then G.degree v else 0) =
        G.degree v * (Fintype.card V - 1).choose (k - 1) := fun v ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hfilt : ((Finset.univ : Finset V).powersetCard k).filter (fun S ↦ v ∈ S) =
        ((Finset.univ : Finset V).powersetCard k).filter ({v} ⊆ ·) := by
      ext S
      simp [Finset.singleton_subset_iff]
    rw [hfilt, Finset.card_filter_powersetCard_subset {v} Finset.univ k
      (Finset.subset_univ _) (by simpa using hk1), Finset.card_univ, Finset.card_singleton]
  simp_rw [hvert, ← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]

/-- Every finite graph satisfies `2 * #G.edgeFinset ≤ |V| * (|V| - 1)`. -/
theorem two_mul_card_edgeFinset_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * #G.edgeFinset ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * (Fintype.card V - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Complement edge-count identity:
`2 * #Gᶜ.edgeFinset = |V| * (|V| - 1) - 2 * #G.edgeFinset`. -/
theorem two_mul_card_edgeFinset_compl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    2 * #Gᶜ.edgeFinset = Fintype.card V * (Fintype.card V - 1) - 2 * #G.edgeFinset := by
  have hsum : 2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset = Fintype.card V * (Fintype.card V - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← Gᶜ.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_add_distrib]
    have hdeg : ∀ v : V, G.degree v + Gᶜ.degree v = Fintype.card V - 1 := fun v ↦ by
      rw [G.degree_compl]
      have hlt : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
      omega
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- If both `G` and its complement `Gᶜ` are connected on at least `2` vertices, then `|V| ≥ 4`. -/
theorem four_le_card_of_connected_of_compl_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hGc : Gᶜ.Connected) (hn : 2 ≤ Fintype.card V) :
    4 ≤ Fintype.card V := by
  classical
  have h1 : Fintype.card V ≤ #G.edgeFinset + 1 := by
    have := hG.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at this
  have h2 : Fintype.card V ≤ #Gᶜ.edgeFinset + 1 := by
    have := hGc.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at this
  have hc := two_mul_card_edgeFinset_compl G
  have hle := two_mul_card_edgeFinset_le G
  have h4 : 4 * (Fintype.card V - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by omega
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

/-- If both `G` and `Gᶜ` are connected on at least `2` vertices, then `1 ≤ G.minDegree` and
`G.maxDegree ≤ |V| - 2`. -/
theorem one_le_minDegree_and_maxDegree_le_card_sub_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ G.minDegree ∧ G.maxDegree ≤ Fintype.card V - 2 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨hG.one_le_minDegree, ?_⟩
  have hminc : 1 ≤ Gᶜ.minDegree := hGc.one_le_minDegree
  rw [G.minDegree_compl] at hminc
  omega

end SharedHelpers

end Papers.arxiv_2107_05742

end
