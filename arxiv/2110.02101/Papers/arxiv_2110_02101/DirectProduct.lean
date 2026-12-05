module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeepamol J Palathingal, Aparna Lakshmanan
   S, Greg Markowsky, "The transformation of edge-regular and pseudo strongly regular graphs
   under graph operations", arXiv:2110.02101 (v1), https://arxiv.org/abs/2110.02101. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PseudoStronglyRegular
public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Section 5: Direct Product of Edge-Regular and Pseudo Strongly Regular Graphs

Formalization of Section 5 of `main.tex`, treating edge-regularity
and pseudo strong regularity under the direct (tensor/Kronecker) product `G₁.tensorProd G₂`.

## Main declarations

- **Common-neighbor and degree API**: `commonNeighborsTensorProdEquiv`,
  `card_commonNeighbors_tensorProd`, `card_commonNeighbors_self`,
  `isRegularOfDegree_tensorProd`.
- **Edge-regularity of direct products**: `isEdgeRegularWith_tensorProd`,
  `isEdgeRegular_tensorProd`.
- **Pseudo strong regularity of direct products**: `isPseudoSRGWith_of_isRegularOfDegree_one`,
  `isPseudoSRGWith_tensorProd_of_deg_one`, `isSRGWith_tensorProd_top_top`,
  `isPseudoSRGWith_tensorProd_top_top`, `isPseudoStronglyRegular_tensorProd_iff`,
  `not_isPseudoStronglyRegular_tensorProd_of_ne_top`,
  `not_isPseudoStronglyRegular_tensorProd_of_ne_card`,
  `not_exists_edgeRegularWith_common_eq_deg_of_pos`.
- **Concrete witnesses and source-remark counterexamples**:
  `bot_fin_two_tensorProd_top_fin_three_isPseudoSRGWith`,
  `top_fin_two_tensorProd_top_fin_two_isPseudoSRGWith`,
  `top_fin_two_tensorProd_twoK2_isPseudoSRGWith`,
  `top_fin_three_tensorProd_top_fin_three_isPseudoSRGWith`,
  `not_isPseudoStronglyRegular_top_fin_three_tensorProd_top_fin_two`.

## Source correspondence

From Section 5 (`\section{Direct product}`) of `main.tex`:
- Theorem `\label{13}`: `isEdgeRegularWith_tensorProd` and `isEdgeRegular_tensorProd`.
- Remark on pseudo strong regularity of direct products (`main.tex` line 141):
  `isPseudoStronglyRegular_tensorProd_iff` gives the exact characterization for nonempty finite
  regular factors (`k₁ = 0 ∨ k₂ = 0 ∨ (k₁ = 1 ∧ k₂ = 1) ∨ (G₁ = ⊤ ∧ G₂ = ⊤ ∧ card V₁ = card V₂)`),
  while `not_isPseudoStronglyRegular_tensorProd_of_ne_top` and
  `not_exists_edgeRegularWith_common_eq_deg_of_pos` capture the non-existence regime when at least
  one factor is non-complete and a vertex degree is at least `2`.

## Formalization Notes

See `README.md#formalization-notes` for Section 5 (`main.tex` line 141): the assertion that no
graphs can have pseudo strongly regular direct product `G₁ × G₂` overlooks edgeless factors
(`k₁ = 0` or `k₂ = 0`), `1`-regular matchings (`k₁ = k₂ = 1`, e.g. `K₂ × K₂` and `K₂ × 2K₂`),
and equal-order complete graphs `Kₙ × Kₙ` for `n ≥ 3` (such as `K₃ × K₃`, which is
`(9, 4, 1, 2)`-strongly regular).
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Degree and Common-Neighbor API for `tensorProd` -/

section CommonNeighbors

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Canonical equivalence factoring `(G₁.tensorProd G₂).commonNeighbors x y` into
`G₁.commonNeighbors x.1 y.1 × G₂.commonNeighbors x.2 y.2`. -/
def commonNeighborsTensorProdEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x y : V₁ × V₂) :
    (G₁.tensorProd G₂).commonNeighbors x y ≃
      G₁.commonNeighbors x.1 y.1 × G₂.commonNeighbors x.2 y.2 where
  toFun p :=
    (⟨p.1.1, p.2.1.1, p.2.2.1⟩, ⟨p.1.2, p.2.1.2, p.2.2.2⟩)
  invFun q :=
    ⟨(q.1.1, q.2.1), ⟨⟨q.1.2.1, q.2.2.1⟩, ⟨q.1.2.2, q.2.2.2⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem commonNeighborsTensorProdEquiv_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x y : V₁ × V₂) (p : (G₁.tensorProd G₂).commonNeighbors x y) :
    commonNeighborsTensorProdEquiv G₁ G₂ x y p =
      (⟨p.1.1, p.2.1.1, p.2.2.1⟩, ⟨p.1.2, p.2.1.2, p.2.2.2⟩) := rfl

@[simp, grind =]
theorem commonNeighborsTensorProdEquiv_symm_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x y : V₁ × V₂) (a : G₁.commonNeighbors x.1 y.1) (b : G₂.commonNeighbors x.2 y.2) :
    (commonNeighborsTensorProdEquiv G₁ G₂ x y).symm (a, b) =
      ⟨(a.1, b.1), ⟨⟨a.2.1, b.2.1⟩, ⟨a.2.2, b.2.2⟩⟩⟩ := rfl

/-- In `G₁.tensorProd G₂`, the number of common neighbors of `x` and `y` is the product of the
common-neighbor counts of their first and second coordinates. -/
theorem card_commonNeighbors_tensorProd [Fintype V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (x y : V₁ × V₂) :
    Fintype.card ((G₁.tensorProd G₂).commonNeighbors x y) =
      Fintype.card (G₁.commonNeighbors x.1 y.1) * Fintype.card (G₂.commonNeighbors x.2 y.2) := by
  rw [Fintype.card_congr (commonNeighborsTensorProdEquiv G₁ G₂ x y), Fintype.card_prod]

/-- The common neighbors of a vertex `u` with itself in `G₁` have cardinality `G₁.degree u`. -/
theorem card_commonNeighbors_self [Fintype V₁] [DecidableRel G₁.Adj] (u : V₁) :
    Fintype.card (G₁.commonNeighbors u u) = G₁.degree u := by
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun p ↦ ⟨p.1, p.2.1⟩
      invFun := fun p ↦ ⟨p.1, ⟨p.2, p.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The direct product of a `k₁`-regular graph and a `k₂`-regular graph is
`(k₁ * k₂)`-regular. -/
theorem isRegularOfDegree_tensorProd [Fintype V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {k₁ k₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂) :
    (G₁.tensorProd G₂).IsRegularOfDegree (k₁ * k₂) := fun x ↦ by
  rw [degree_tensorProd, h₁ x.1, h₂ x.2]

end CommonNeighbors

/-! ### 2. Edge-Regularity of Direct Products -/

section EdgeRegularTensorProd

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- The direct product of an `(n₁, k₁, l₁)`-edge-regular graph and an `(n₂, k₂, l₂)`-edge-regular
graph is `(n₁ * n₂, k₁ * k₂, l₁ * l₂)`-edge-regular. -/
theorem isEdgeRegularWith_tensorProd {n₁ k₁ l₁ n₂ k₂ l₂ : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂) :
    (G₁.tensorProd G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ * k₂) (l₁ * l₂) := by
  refine isEdgeRegularWith_iff.mpr
    ⟨by rw [Fintype.card_prod, h₁.card_eq, h₂.card_eq], Nat.mul_pos h₁.pos h₂.pos,
      isRegularOfDegree_tensorProd h₁.regular h₂.regular, fun x y hxy ↦ ?_⟩
  rcases tensorProd_adj.mp hxy with ⟨hG, hH⟩
  rw [card_commonNeighbors_tensorProd, h₁.card_commonNeighbors_eq hG,
    h₂.card_commonNeighbors_eq hH]

/-- The direct product of two edge-regular graphs is edge-regular. -/
theorem isEdgeRegular_tensorProd (h₁ : G₁.IsEdgeRegular) (h₂ : G₂.IsEdgeRegular) :
    (G₁.tensorProd G₂).IsEdgeRegular := by
  obtain ⟨n₁, k₁, l₁, h₁'⟩ := h₁
  obtain ⟨n₂, k₂, l₂, h₂'⟩ := h₂
  exact (isEdgeRegularWith_tensorProd h₁' h₂').isEdgeRegular

end EdgeRegularTensorProd

/-! ### 3. Pseudo Strong Regularity of Direct Products -/

section PseudoSRGTensorProd

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Any nonempty finite `1`-regular graph is `(Fintype.card V, 1, 0)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_of_isRegularOfDegree_one [Nonempty V₁] [DecidableRel G₁.Adj]
    (hreg : G₁.IsRegularOfDegree 1) :
    G₁.IsPseudoSRGWith (Fintype.card V₁) 1 0 := by
  classical
  refine ⟨rfl, Fintype.card_pos, hreg, fun v w hne _ ↦ ?_⟩
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨z, hzv, hzw⟩ ↦ ?_⟩
  have hsub : ({v, w} : Finset V₁) ⊆ G₁.neighborFinset z := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_neighborFinset,
      mem_neighborFinset]
    exact ⟨hzv.symm, hzw.symm⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, card_neighborFinset_eq_degree, hreg z] at hcard
  omega

/-- The direct product of two nonempty finite `1`-regular graphs is
`(Fintype.card V₁ * Fintype.card V₂, 1, 0)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_tensorProd_of_deg_one [Nonempty V₁] [Nonempty V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h₁ : G₁.IsRegularOfDegree 1) (h₂ : G₂.IsRegularOfDegree 1) :
    (G₁.tensorProd G₂).IsPseudoSRGWith (Fintype.card V₁ * Fintype.card V₂) 1 0 := by
  rw [← Fintype.card_prod]
  exact isPseudoSRGWith_of_isRegularOfDegree_one
    (by simpa using isRegularOfDegree_tensorProd h₁ h₂)

/-- The direct product of two equal-order nonempty complete graphs `Kₙ × Kₙ` is strongly regular
with parameters `(n * n, (n - 1) * (n - 1), (n - 2) * (n - 2), (n - 1) * (n - 2))`. -/
theorem isSRGWith_tensorProd_top_top [DecidableEq V₁] [DecidableEq V₂]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    ((⊤ : SimpleGraph V₁).tensorProd (⊤ : SimpleGraph V₂)).IsSRGWith
      (Fintype.card V₁ * Fintype.card V₂)
      ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1))
      ((Fintype.card V₁ - 2) * (Fintype.card V₂ - 2))
      ((Fintype.card V₁ - 1) * (Fintype.card V₁ - 2)) where
  card := Fintype.card_prod V₁ V₂
  regular := isRegularOfDegree_tensorProd IsRegularOfDegree.top IsRegularOfDegree.top
  of_adj := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hxy ↦ by
    rcases tensorProd_adj.mp hxy with ⟨hG, hH⟩
    rw [card_commonNeighbors_tensorProd, card_commonNeighbors_top ((top_adj u₁ u₂).mp hG),
      card_commonNeighbors_top ((top_adj v₁ v₂).mp hH)]
  of_not_adj := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne hna ↦ by
    rw [card_commonNeighbors_tensorProd]
    by_cases hu : u₁ = u₂
    · subst hu
      have hv : v₁ ≠ v₂ := fun h ↦ hne (congrArg (u₁, ·) h)
      rw [card_commonNeighbors_self, IsRegularOfDegree.top u₁, card_commonNeighbors_top hv, hcard]
    · by_cases hv : v₁ = v₂
      · subst hv
        rw [card_commonNeighbors_self, IsRegularOfDegree.top v₁, card_commonNeighbors_top hu, hcard,
          mul_comm]
      · exact (hna ⟨(top_adj u₁ u₂).mpr hu, (top_adj v₁ v₂).mpr hv⟩).elim

/-- The direct product of two equal-order nonempty complete graphs `Kₙ × Kₙ` is pseudo strongly
regular with parameters `(n * n, (n - 1) * (n - 1), (n - 1) * (n - 2))`. -/
theorem isPseudoSRGWith_tensorProd_top_top [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₁]
    [Nonempty V₂] (hcard : Fintype.card V₁ = Fintype.card V₂) :
    ((⊤ : SimpleGraph V₁).tensorProd (⊤ : SimpleGraph V₂)).IsPseudoSRGWith
      (Fintype.card V₁ * Fintype.card V₂)
      ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1))
      ((Fintype.card V₁ - 1) * (Fintype.card V₁ - 2)) :=
  (isSRGWith_tensorProd_top_top hcard).isPseudoSRGWith_of_nonempty

private lemma eq_bot_of_isRegularOfDegree_zero [DecidableRel G₁.Adj]
    (hreg : G₁.IsRegularOfDegree 0) : G₁ = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  have hpos : 0 < G₁.degree u := huv.degree_pos_left
  rw [hreg u] at hpos
  omega

private lemma isPseudoSRGWith_of_eq_bot {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hbot : H = ⊥) : H.IsPseudoSRGWith (Fintype.card W) 0 0 := by
  refine ⟨rfl, Fintype.card_pos, fun x ↦ ?_, fun x y _ _ ↦ ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    have hemp : H.neighborFinset x = ∅ := by
      ext z
      simp [hbot]
    rw [hemp, Finset.card_empty]
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨z, hz⟩ ↦ by have h1 := hz.1; rw [hbot] at h1; exact h1⟩

private lemma exists_adj_of_isRegularOfDegree_pos [Nonempty V₁] [DecidableRel G₁.Adj] {k : ℕ}
    (hreg : G₁.IsRegularOfDegree k) (hk : 0 < k) : ∃ u₁ u₂ : V₁, G₁.Adj u₁ u₂ := by
  obtain ⟨u₁⟩ := ‹Nonempty V₁›
  obtain ⟨u₂, hadj⟩ := (G₁.degree_pos_iff_exists_adj u₁).mp (by rw [hreg u₁]; exact hk)
  exact ⟨u₁, u₂, hadj⟩

private lemma card_commonNeighbors_lt_degree_of_adj [DecidableRel G₁.Adj] {u₁ u₂ : V₁}
    (hadj : G₁.Adj u₁ u₂) : Fintype.card (G₁.commonNeighbors u₁ u₂) < G₁.degree u₁ := by
  classical
  have hsub : (G₁.commonNeighbors u₁ u₂).toFinset ⊆ (G₁.neighborFinset u₁).erase u₂ := by
    intro z hz
    simp only [Set.mem_toFinset, mem_commonNeighbors] at hz
    exact Finset.mem_erase.mpr ⟨hz.2.ne.symm, (mem_neighborFinset G₁ u₁ z).mpr hz.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Set.toFinset_card,
    Finset.card_erase_of_mem ((mem_neighborFinset G₁ u₁ u₂).mpr hadj),
    card_neighborFinset_eq_degree] at hcard
  have hpos : 0 < G₁.degree u₁ := hadj.degree_pos_left
  omega

private lemma deg_one_of_tensorProd_psrg_of_ne_top_right [Nonempty V₁] [Nonempty V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {k₁ k₂ n k μ : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (htop₂ : G₂ ≠ ⊤)
    (h : (G₁.tensorProd G₂).IsPseudoSRGWith n k μ) :
    k₁ = 1 ∧ k₂ = 1 := by
  classical
  obtain ⟨v₁, v₂, hv, hna₂⟩ := ne_top_iff_exists_not_adj.mp htop₂
  obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h₁ hk₁
  have hEq₁ : k₁ * Fintype.card (G₂.commonNeighbors v₁ v₂) = μ := by
    have hna : ¬ (G₁.tensorProd G₂).Adj (u₁, v₁) (u₁, v₂) := fun hadj ↦
      G₁.loopless.irrefl u₁ (tensorProd_adj.mp hadj).1
    have hcnt := h.card_commonNeighbors_eq_of_not_adj (fun heq ↦ hv (congrArg Prod.snd heq)) hna
    rwa [card_commonNeighbors_tensorProd, card_commonNeighbors_self, h₁ u₁] at hcnt
  have hEq₂ : Fintype.card (G₁.commonNeighbors u₁ u₂) * Fintype.card (G₂.commonNeighbors v₁ v₂) =
      μ := by
    have hna : ¬ (G₁.tensorProd G₂).Adj (u₁, v₁) (u₂, v₂) := fun hadj ↦
      hna₂ (tensorProd_adj.mp hadj).2
    have hcnt := h.card_commonNeighbors_eq_of_not_adj
      (fun heq ↦ hu.ne (congrArg Prod.fst heq)) hna
    rwa [card_commonNeighbors_tensorProd] at hcnt
  have hlt : Fintype.card (G₁.commonNeighbors u₁ u₂) < k₁ := by
    simpa [h₁ u₁] using card_commonNeighbors_lt_degree_of_adj hu
  have hc₀ : Fintype.card (G₂.commonNeighbors v₁ v₂) = 0 := by
    have hmul : k₁ * Fintype.card (G₂.commonNeighbors v₁ v₂) =
        Fintype.card (G₁.commonNeighbors u₁ u₂) * Fintype.card (G₂.commonNeighbors v₁ v₂) :=
      hEq₁.trans hEq₂.symm
    nlinarith
  have hμ₀ : μ = 0 := by
    rw [← hEq₁, hc₀, mul_zero]
  have hle₁ : k₁ ≤ 1 := by
    by_contra! hgt
    obtain ⟨u₀⟩ := ‹Nonempty V₁›
    obtain ⟨v₀⟩ := ‹Nonempty V₂›
    have hcard_nb : 1 < (G₁.neighborFinset u₀).card := by
      rw [card_neighborFinset_eq_degree, h₁ u₀]
      exact hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_nb
    rw [mem_neighborFinset] at ha hb
    have hna : ¬ (G₁.tensorProd G₂).Adj (a, v₀) (b, v₀) := fun hadj ↦
      G₂.loopless.irrefl v₀ (tensorProd_adj.mp hadj).2
    have hcnt := h.card_commonNeighbors_eq_of_not_adj
      (fun heq ↦ hab (congrArg Prod.fst heq)) hna
    rw [card_commonNeighbors_tensorProd, card_commonNeighbors_self, h₂ v₀, hμ₀] at hcnt
    have hpos_com : 0 < Fintype.card (G₁.commonNeighbors a b) :=
      Fintype.card_pos_iff.mpr ⟨⟨u₀, ha.symm, hb.symm⟩⟩
    nlinarith
  have hle₂ : k₂ ≤ 1 := by
    by_contra! hgt
    obtain ⟨u₀⟩ := ‹Nonempty V₁›
    obtain ⟨v₀⟩ := ‹Nonempty V₂›
    have hcard_nb : 1 < (G₂.neighborFinset v₀).card := by
      rw [card_neighborFinset_eq_degree, h₂ v₀]
      exact hgt
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp hcard_nb
    rw [mem_neighborFinset] at hc hd
    have hna : ¬ (G₁.tensorProd G₂).Adj (u₀, c) (u₀, d) := fun hadj ↦
      G₁.loopless.irrefl u₀ (tensorProd_adj.mp hadj).1
    have hcnt := h.card_commonNeighbors_eq_of_not_adj
      (fun heq ↦ hcd (congrArg Prod.snd heq)) hna
    rw [card_commonNeighbors_tensorProd, card_commonNeighbors_self, h₁ u₀, hμ₀] at hcnt
    have hpos_com : 0 < Fintype.card (G₂.commonNeighbors c d) :=
      Fintype.card_pos_iff.mpr ⟨⟨v₀, hc.symm, hd.symm⟩⟩
    nlinarith
  omega

/-- Exact characterization of when the direct product `G₁.tensorProd G₂` of two nonempty finite
regular graphs is pseudo strongly regular. -/
theorem isPseudoStronglyRegular_tensorProd_iff [Nonempty V₁] [Nonempty V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {k₁ k₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂) :
    (G₁.tensorProd G₂).IsPseudoStronglyRegular ↔
      k₁ = 0 ∨ k₂ = 0 ∨ (k₁ = 1 ∧ k₂ = 1) ∨
        (G₁ = ⊤ ∧ G₂ = ⊤ ∧ Fintype.card V₁ = Fintype.card V₂) := by
  classical
  refine ⟨fun ⟨n, k, μ, h⟩ ↦ ?_, ?_⟩
  · by_cases hk₁ : k₁ = 0
    · exact Or.inl hk₁
    · by_cases hk₂ : k₂ = 0
      · exact Or.inr (Or.inl hk₂)
      · have hk₁pos : 0 < k₁ := Nat.pos_of_ne_zero hk₁
        have hk₂pos : 0 < k₂ := Nat.pos_of_ne_zero hk₂
        by_cases htop : G₁ = ⊤ ∧ G₂ = ⊤
        · refine Or.inr (Or.inr (Or.inr ⟨htop.1, htop.2, ?_⟩))
          have h2₁ : 2 ≤ Fintype.card V₁ := by
            obtain ⟨u⟩ := ‹Nonempty V₁›
            have hlt := G₁.degree_lt_card_verts u
            rw [h₁ u] at hlt
            omega
          have h2₂ : 2 ≤ Fintype.card V₂ := by
            obtain ⟨v⟩ := ‹Nonempty V₂›
            have hlt := G₂.degree_lt_card_verts v
            rw [h₂ v] at hlt
            omega
          have hk₁_top : k₁ = Fintype.card V₁ - 1 := by
            obtain ⟨u⟩ := ‹Nonempty V₁›
            rw [← h₁ u, ← card_neighborFinset_eq_degree]
            have hnb : G₁.neighborFinset u = Finset.univ.erase u := by
              ext w
              simp [mem_neighborFinset, htop.1, ne_comm]
            rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
          have hk₂_top : k₂ = Fintype.card V₂ - 1 := by
            obtain ⟨v⟩ := ‹Nonempty V₂›
            rw [← h₂ v, ← card_neighborFinset_eq_degree]
            have hnb : G₂.neighborFinset v = Finset.univ.erase v := by
              ext w
              simp [mem_neighborFinset, htop.2, ne_comm]
            rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          obtain ⟨u₁, u₂, hu⟩ := Fintype.one_lt_card_iff.mp h2₁
          obtain ⟨v₁, v₂, hv⟩ := Fintype.one_lt_card_iff.mp h2₂
          have hna₁ : ¬ (G₁.tensorProd G₂).Adj (u₁, v₁) (u₁, v₂) := fun hadj ↦
            G₁.loopless.irrefl u₁ (tensorProd_adj.mp hadj).1
          have hna₂ : ¬ (G₁.tensorProd G₂).Adj (u₁, v₁) (u₂, v₁) := fun hadj ↦
            G₂.loopless.irrefl v₁ (tensorProd_adj.mp hadj).2
          have hc₁ := h.card_commonNeighbors_eq_of_not_adj
            (fun heq ↦ hv (congrArg Prod.snd heq)) hna₁
          have hc₂ := h.card_commonNeighbors_eq_of_not_adj
            (fun heq ↦ hu (congrArg Prod.fst heq)) hna₂
          rw [card_commonNeighbors_tensorProd, card_commonNeighbors_self, h₁ u₁] at hc₁
          rw [card_commonNeighbors_tensorProd, card_commonNeighbors_self, h₂ v₁] at hc₂
          have hcom₂ : Fintype.card (G₂.commonNeighbors v₁ v₂) = Fintype.card V₂ - 2 := by
            let _ := Classical.decEq V₂
            have heqv : G₂.commonNeighbors v₁ v₂ ≃ (⊤ : SimpleGraph V₂).commonNeighbors v₁ v₂ :=
              Equiv.subtypeEquivRight fun w ↦ by simp [mem_commonNeighbors, htop.2]
            exact (Fintype.card_congr heqv).trans (card_commonNeighbors_top hv)
          have hcom₁ : Fintype.card (G₁.commonNeighbors u₁ u₂) = Fintype.card V₁ - 2 := by
            let _ := Classical.decEq V₁
            have heqv : G₁.commonNeighbors u₁ u₂ ≃ (⊤ : SimpleGraph V₁).commonNeighbors u₁ u₂ :=
              Equiv.subtypeEquivRight fun w ↦ by simp [mem_commonNeighbors, htop.1]
            exact (Fintype.card_congr heqv).trans (card_commonNeighbors_top hu)
          rw [hcom₂] at hc₁
          rw [hcom₁] at hc₂
          have heq : k₁ * (Fintype.card V₂ - 2) = (Fintype.card V₁ - 2) * k₂ :=
            hc₁.trans hc₂.symm
          rw [hk₁_top, hk₂_top] at heq
          zify [show 1 ≤ Fintype.card V₁ by omega, show 2 ≤ Fintype.card V₁ by omega,
            show 1 ≤ Fintype.card V₂ by omega, show 2 ≤ Fintype.card V₂ by omega] at heq
          nlinarith
        · by_cases htop₂ : G₂ = ⊤
          · have htop₁ : G₁ ≠ ⊤ := fun h1 ↦ htop ⟨h1, htop₂⟩
            have h' : (G₂.tensorProd G₁).IsPseudoSRGWith n k μ :=
              Iso.tensorProdComm.isPseudoSRGWith_iff.mp h
            have hdeg := deg_one_of_tensorProd_psrg_of_ne_top_right h₂ h₁ hk₂pos hk₁pos htop₁ h'
            exact Or.inr (Or.inr (Or.inl ⟨hdeg.2, hdeg.1⟩))
          · exact Or.inr (Or.inr (Or.inl
              (deg_one_of_tensorProd_psrg_of_ne_top_right h₁ h₂ hk₁pos hk₂pos htop₂ h)))
  · rintro (rfl | rfl | ⟨rfl, rfl⟩ | ⟨ht1, ht2, hcard⟩)
    · have hbot := eq_bot_of_isRegularOfDegree_zero h₁
      exact (isPseudoSRGWith_of_eq_bot (by ext x y; simp [hbot])).isPseudoStronglyRegular
    · have hbot := eq_bot_of_isRegularOfDegree_zero h₂
      exact (isPseudoSRGWith_of_eq_bot (by ext x y; simp [hbot])).isPseudoStronglyRegular
    · exact (isPseudoSRGWith_tensorProd_of_deg_one h₁ h₂).isPseudoStronglyRegular
    · let _ := Classical.decEq V₁
      let _ := Classical.decEq V₂
      let i₁ : G₁ ≃g (⊤ : SimpleGraph V₁) := ⟨Equiv.refl V₁, by simp [ht1]⟩
      let i₂ : G₂ ≃g (⊤ : SimpleGraph V₂) := ⟨Equiv.refl V₂, by simp [ht2]⟩
      exact ((Iso.tensorProdCongr i₁ i₂).isPseudoSRGWith_iff.mpr
        (isPseudoSRGWith_tensorProd_top_top hcard)).isPseudoStronglyRegular

/-- If both factors have positive degree, at least one vertex degree is at least `2`, and at
least one factor is non-complete, then `G₁.tensorProd G₂` is not pseudo strongly regular. -/
theorem not_isPseudoStronglyRegular_tensorProd_of_ne_top [Nonempty V₁] [Nonempty V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {k₁ k₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h2 : 2 ≤ k₁ ∨ 2 ≤ k₂) (hne : G₁ ≠ ⊤ ∨ G₂ ≠ ⊤) :
    ¬ (G₁.tensorProd G₂).IsPseudoStronglyRegular := by
  rw [isPseudoStronglyRegular_tensorProd_iff h₁ h₂]
  rintro (rfl | rfl | ⟨rfl, rfl⟩ | ⟨h1, h2', _⟩)
  · omega
  · omega
  · rcases h2 with h2 | h2 <;> omega
  · exact hne.elim (fun h' ↦ h' h1) (fun h' ↦ h' h2')

/-- If both factors have positive degree, at least one vertex degree is at least `2`, and the
vertex sets have unequal cardinalities, then `G₁.tensorProd G₂` is not pseudo strongly
regular. -/
theorem not_isPseudoStronglyRegular_tensorProd_of_ne_card [Nonempty V₁] [Nonempty V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {k₁ k₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h2 : 2 ≤ k₁ ∨ 2 ≤ k₂)
    (hne : Fintype.card V₁ ≠ Fintype.card V₂) :
    ¬ (G₁.tensorProd G₂).IsPseudoStronglyRegular := by
  rw [isPseudoStronglyRegular_tensorProd_iff h₁ h₂]
  rintro (rfl | rfl | ⟨rfl, rfl⟩ | ⟨_, _, hcard⟩)
  · omega
  · omega
  · rcases h2 with h2 | h2 <;> omega
  · exact hne hcard

/-- In any `(n, k, l)`-edge-regular graph of positive degree `k`, `l < k`; in particular no
edge-regular graph with `0 < k` can satisfy `l = k`. -/
theorem not_exists_edgeRegularWith_common_eq_deg_of_pos [DecidableRel G₁.Adj] {n k : ℕ}
    (hk : 0 < k) : ¬ G₁.IsEdgeRegularWith n k k := fun h ↦ by
  have _ : Nonempty V₁ := h.nonempty
  obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h.regular hk
  have hlt := card_commonNeighbors_lt_degree_of_adj hu
  rw [h.card_commonNeighbors_eq hu, h.degree_eq u₁] at hlt
  omega

end PseudoSRGTensorProd

/-! ### 4. Concrete Witnesses and Source-Remark Counterexamples -/

section Witnesses

/-- Edgeless counterexample to the direct-product impossibility remark:
`⊥₂ × K₃` is `(6, 0, 0)`-pseudo strongly regular. -/
theorem bot_fin_two_tensorProd_top_fin_three_isPseudoSRGWith :
    ((⊥ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 3))).IsPseudoSRGWith 6 0 0 :=
  isPseudoSRGWith_of_eq_bot (bot_tensorProd _)

/-- `1`-regular complete counterexample to the direct-product impossibility remark:
`K₂ × K₂` is `(4, 1, 0)`-pseudo strongly regular (and `K₂` is `(2, 1, 0, 0)`-strongly regular). -/
theorem top_fin_two_tensorProd_top_fin_two_isPseudoSRGWith :
    (⊤ : SimpleGraph (Fin 2)).IsSRGWith 2 1 0 0 ∧
    ((⊤ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 2))).IsPseudoSRGWith 4 1 0 :=
  ⟨IsSRGWith.top, isPseudoSRGWith_tensorProd_of_deg_one IsRegularOfDegree.top IsRegularOfDegree.top⟩

/-- `1`-regular non-complete counterexample to the direct-product impossibility remark:
`K₂ × (2 K₂)` is `(8, 1, 0)`-pseudo strongly regular, with `2 K₂ ≠ ⊤` and positive factor
degrees. -/
theorem top_fin_two_tensorProd_twoK2_isPseudoSRGWith :
    let twoK2 := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    twoK2 ≠ ⊤ ∧
    ((⊤ : SimpleGraph (Fin 2)).tensorProd twoK2).IsPseudoSRGWith 8 1 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have htop : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (.inl 0) (.inr 0) := by decide
    rw [← h] at htop
    revert htop
    decide
  · refine isPseudoSRGWith_tensorProd_of_deg_one IsRegularOfDegree.top (fun x ↦ ?_)
    rw [← card_neighborSet_eq_degree]
    rcases x with a | b
    · have heqv : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).neighborSet (.inl a) ≃
          (⊤ : SimpleGraph (Fin 2)).neighborSet a :=
        { toFun := fun ⟨y, hy⟩ ↦ match y with
            | .inl a' => ⟨a', by simpa [ne_comm] using hy⟩
            | .inr _ => False.elim (by simp at hy)
          invFun := fun ⟨a', ha'⟩ ↦ ⟨.inl a', by simpa [ne_comm] using ha'⟩
          left_inv := fun ⟨y, hy⟩ ↦ by cases y with | inl _ => rfl | inr _ => simp at hy
          right_inv := fun _ ↦ rfl }
      have h1 : Fintype.card ((⊤ : SimpleGraph (Fin 2)).neighborSet a) = 1 := by
        rw [card_neighborSet_eq_degree, IsRegularOfDegree.top a]
        rfl
      convert (Fintype.card_congr heqv).trans h1
    · have heqv : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).neighborSet (.inr b) ≃
          (⊤ : SimpleGraph (Fin 2)).neighborSet b :=
        { toFun := fun ⟨y, hy⟩ ↦ match y with
            | .inr b' => ⟨b', by simpa [ne_comm] using hy⟩
            | .inl _ => False.elim (by simp at hy)
          invFun := fun ⟨b', hb'⟩ ↦ ⟨.inr b', by simpa [ne_comm] using hb'⟩
          left_inv := fun ⟨y, hy⟩ ↦ by cases y with | inr _ => rfl | inl _ => simp at hy
          right_inv := fun _ ↦ rfl }
      have h1 : Fintype.card ((⊤ : SimpleGraph (Fin 2)).neighborSet b) = 1 := by
        rw [card_neighborSet_eq_degree, IsRegularOfDegree.top b]
        rfl
      convert (Fintype.card_congr heqv).trans h1

/-- Nonzero-`μ` higher-degree counterexample to the direct-product impossibility remark:
`K₃ × K₃` is `(9, 4, 2)`-pseudo strongly regular (and `(9, 4, 1, 2)`-strongly regular). -/
theorem top_fin_three_tensorProd_top_fin_three_isPseudoSRGWith :
    ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))).IsSRGWith 9 4 1 2 ∧
    ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))).IsPseudoSRGWith 9 4 2 :=
  ⟨isSRGWith_tensorProd_top_top rfl, isPseudoSRGWith_tensorProd_top_top rfl⟩

/-- Non-existence witness for unequal-order complete factors: `K₃ × K₂` is not pseudo strongly
regular. -/
theorem not_isPseudoStronglyRegular_top_fin_three_tensorProd_top_fin_two :
    ¬ ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 2))).IsPseudoStronglyRegular :=
  not_isPseudoStronglyRegular_tensorProd_of_ne_card
    (G₁ := (⊤ : SimpleGraph (Fin 3))) (G₂ := (⊤ : SimpleGraph (Fin 2)))
    IsRegularOfDegree.top IsRegularOfDegree.top (by decide) (by decide) (Or.inl (by decide))
    (by decide)

end Witnesses

end Papers.arxiv_2110_02101
