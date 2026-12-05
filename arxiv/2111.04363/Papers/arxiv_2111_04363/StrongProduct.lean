module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Gao, Changqing Xi, Jun Yue, "The
   restrained double Roman domination and graph operations", arXiv:2111.04363 (v1),
   https://arxiv.org/abs/2111.04363. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Papers.arxiv_2111_04363.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Restrained Double Roman Domination on Strong Product Graphs

Bounds, product constructions, sharpness witnesses, and exact grid values for the restrained double
Roman domination number $\gamma_{rdR}(G \boxtimes H)$ of strong product graphs in Lean with standard
axioms.

## Main declarations

- **Imrich–Klavžar strong-product domination bounds**:
  `packingNumber_mul_dominationNumber_le_strongProd`,
  `dominationNumber_mul_packingNumber_le_strongProd`,
  `dominationNumber_strongProd_le_mul`,
  `dominationNumber_strongProd_bounds`.
- **Packing-domination and order bounds on $\gamma_{rdR}(G \boxtimes H)$**:
  `two_mul_max_packing_domination_le_strongProd`,
  `restrainedDoubleRomanDominationNumber_strongProd_le_two_mul_card_sub_two`,
  `restrainedDoubleRomanDominationNumber_strongProd_obs_bounds`,
  `strongProd_obs_upper_counterexample`.
- **Explicit product RDRD construction and layer-deficit upper bound**:
  `strongProdRDRD`, `IsDoubleRomanDominating.strongProd`,
  `IsRestrainedDoubleRomanDominating.strongProd`, `drdWeight_strongProdRDRD`,
  `restrainedDoubleRomanDominationNumber_strongProd_add_le_of_isMinRDRDFunction`,
  `restrainedDoubleRomanDominationNumber_strongProd_le_of_isMinRDRDFunction`.
- **Multiplicative $\gamma_{rdR}(G)\gamma_{rdR}(H) - 6$ bound and sharpness**:
  `restrainedDoubleRomanDominationNumber_strongProd_add_six_le_mul`,
  `restrainedDoubleRomanDominationNumber_strongProd_le_mul_sub_six`,
  `restrainedDoubleRomanDominationNumber_eq_three_of_universal_minDegree_two`,
  `restrainedDoubleRomanDominationNumber_strongProd_eq_mul_sub_six_of_universal`,
  `restrainedDoubleRomanDominationNumber_cycleGraph_three_strongProd_sharp`.
- **Exact values on strong products of paths $P_2 \boxtimes P_m$ and $P_3 \boxtimes P_m$**:
  `strongProdColWeight`, `sum_strongProdColWeight`,
  `strongProdColWeight_triple_ge_three`, `strongProdColWeight_ends_ge_three`,
  `restrainedDoubleRomanDominationNumber_pathGraph_strongProd`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2111.04363v1`
(`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 170–319):
- `` (lines 172–174): Imrich–Klavžar inequalities
  $\max\{P_2(G)\gamma(H), \gamma(G)P_2(H)\} \le \gamma(G \boxtimes H) \le 2\gamma(G)\gamma(H)$
  (together with the sharper product upper bound $\gamma(G \boxtimes H) \le \gamma(G)\gamma(H)$).
- `` (lines 180–185): lower bound
  $2\max\{P_2(G)\gamma(H), \gamma(G)P_2(H)\} \le \gamma_{rdR}(G \boxtimes H)$ and connected upper
  bound $\gamma_{rdR}(G \boxtimes H) \le 2nm - 2$ for $nm \ge 3$.
- `` (lines 187–222): product RDRD construction `strongProdRDRD` and eight-term layer
  deficit bound on $\gamma_{rdR}(G \boxtimes H)$.
- `` (lines 227–249): multiplicative bound
  $\gamma_{rdR}(G \boxtimes H) \le \gamma_{rdR}(G)\gamma_{rdR}(H) - 6$ for $|V(G)|, |V(H)| \ge 3$
  (proved without requiring connectivity), together with sharpness on universal-vertex graphs
  without leaves and on $C_3 \boxtimes C_3$.
- `` (lines 261–270): column-weight inequalities on $P_n \boxtimes P_m$
  ($n \in \{2, 3\}$, $m \ge 2$).
- `` (lines 273–319): exact formula for $\gamma_{rdR}(P_n \boxtimes P_m)$ when
  $n \in \{2, 3\}$ and $m \ge 2$.

## Formalization Notes

- Section 3, Observation 3.3 (``, lines 180–185): the proof applies Theorem 3.2
  (``, which requires order at least $3$) to the strong product $G \boxtimes H$ of
  order $nm$, leaving the hypothesis $nm \ge 3$ implicit in the statement. For $G = P_2$ and
  $H = P_1$ ($n = 2$, $m = 1$, both connected, $nm = 2$), $P_2 \boxtimes P_1 \cong K_2$ has
  $\gamma_{rdR}(P_2 \boxtimes P_1) = 3 > 2 = 2nm - 2$ (`strongProd_obs_upper_counterexample`).
  Adding `3 ≤ Fintype.card V * Fintype.card W` restores the upper bound
  (`restrainedDoubleRomanDominationNumber_strongProd_le_two_mul_card_sub_two`), while the lower
  bound holds unconditionally (`two_mul_max_packing_domination_le_strongProd`).
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2111_04363

/-! ### 1. Imrich–Klavžar Domination Bounds on Strong Products -/

section DominationBounds

variable {V W : Type*}

/-- Lower bound $\rho(G)\,\gamma(H) \le \gamma(G \boxtimes H)$ relating the `2`-packing number of
`G` and the domination number of `H` to the domination number of their strong product. -/
theorem packingNumber_mul_dominationNumber_le_strongProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.packingNumber * H.dominationNumber ≤ (G ⊠ H).dominationNumber := by
  classical
  obtain ⟨P, hP, hPcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  obtain ⟨D, hD, hDcard⟩ := (G ⊠ H).exists_isDominatingSet_card_eq_dominationNumber
  let fiber : V → Finset (V × W) := fun u ↦ D.filter fun p ↦ p.1 ∈ G.closedNeighborSet u
  have hdom : ∀ u : V, H.dominationNumber ≤ (fiber u).card := by
    intro u
    have hproj : H.IsDominatingSet (((fiber u).image Prod.snd : Finset W) : Set W) := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      push Not at hw
      by_cases huw : (u, w) ∈ D
      · exfalso
        exact hw (u, w) (Finset.mem_filter.mpr ⟨huw, G.self_mem_closedNeighborSet u⟩) rfl
      · obtain ⟨p, hpD, hadj⟩ := hD (u, w) huw
        rw [SimpleGraph.strongProd_adj] at hadj
        have hp_nb : p.1 ∈ G.closedNeighborSet u := by
          rw [SimpleGraph.mem_closedNeighborSet]
          exact hadj.2.1.imp Eq.symm id
        have hp_fib : p ∈ fiber u := Finset.mem_filter.mpr ⟨hpD, hp_nb⟩
        rcases hadj.2.2 with hweq | hwadj
        · exfalso; exact hw p hp_fib hweq.symm
        · exact ⟨p.2, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hp_fib), hwadj⟩
    exact (H.dominationNumber_le_of_isDominatingSet hproj).trans Finset.card_image_le
  have hdisj : (P : Set V).PairwiseDisjoint fiber := by
    intro u hu v hv hne
    have hd := (G.isTwoPacking_iff (P : Set V)).mp hP hu hv hne
    refine Finset.disjoint_left.mpr fun p hpu hpv ↦ ?_
    exact Set.disjoint_left.mp hd (Finset.mem_filter.mp hpu).2 (Finset.mem_filter.mp hpv).2
  have hsub : P.biUnion fiber ⊆ D :=
    Finset.biUnion_subset.mpr fun u _ ↦ Finset.filter_subset _ D
  calc G.packingNumber * H.dominationNumber
      = P.card * H.dominationNumber := by rw [hPcard]
    _ = ∑ _u ∈ P, H.dominationNumber := by simp
    _ ≤ ∑ u ∈ P, (fiber u).card := Finset.sum_le_sum fun u _ ↦ hdom u
    _ = (P.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ ≤ D.card := Finset.card_le_card hsub
    _ = (G ⊠ H).dominationNumber := hDcard

/-- Symmetric lower bound $\gamma(G)\,\rho(H) \le \gamma(G \boxtimes H)$ on the domination number
of a strong product. -/
theorem dominationNumber_mul_packingNumber_le_strongProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.dominationNumber * H.packingNumber ≤ (G ⊠ H).dominationNumber := by
  rw [Nat.mul_comm, (SimpleGraph.Iso.strongProdComm (G := G) (H := H)).dominationNumber_eq]
  exact packingNumber_mul_dominationNumber_le_strongProd H G

/-- Product upper bound $\gamma(G \boxtimes H) \le \gamma(G)\,\gamma(H)$: the Cartesian product of
dominating sets of `G` and `H` dominates `G ⊠ H`. -/
theorem dominationNumber_strongProd_le_mul [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).dominationNumber ≤ G.dominationNumber * H.dominationNumber := by
  classical
  obtain ⟨DG, hDG, hDGcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨DH, hDH, hDHcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  have hdom : (G ⊠ H).IsDominatingSet ((DG ×ˢ DH : Finset (V × W)) : Set (V × W)) := by
    rintro ⟨u, w⟩ huw
    have hu : ∃ u' ∈ DG, u = u' ∨ G.Adj u u' := by
      by_cases h : u ∈ DG
      · exact ⟨u, h, Or.inl rfl⟩
      · obtain ⟨u', hu', hadj⟩ := hDG u h
        exact ⟨u', hu', Or.inr hadj⟩
    have hw : ∃ w' ∈ DH, w = w' ∨ H.Adj w w' := by
      by_cases h : w ∈ DH
      · exact ⟨w, h, Or.inl rfl⟩
      · obtain ⟨w', hw', hadj⟩ := hDH w h
        exact ⟨w', hw', Or.inr hadj⟩
    obtain ⟨u', hu'DG, hu'rel⟩ := hu
    obtain ⟨w', hw'DH, hw'rel⟩ := hw
    have hmem : (u', w') ∈ (DG ×ˢ DH : Finset (V × W)) := Finset.mem_product.mpr ⟨hu'DG, hw'DH⟩
    refine ⟨(u', w'), hmem, ?_⟩
    rw [SimpleGraph.strongProd_adj]
    exact ⟨fun heq ↦ huw (heq ▸ hmem), hu'rel, hw'rel⟩
  exact ((G ⊠ H).dominationNumber_le_of_isDominatingSet hdom).trans_eq
    (by rw [Finset.card_product, hDGcard, hDHcard])

/-- Two-sided domination bounds on the strong product:
$\max\{\rho(G)\gamma(H), \gamma(G)\rho(H)\} \le \gamma(G \boxtimes H) \le 2\gamma(G)\gamma(H)$. -/
theorem dominationNumber_strongProd_bounds [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    max (G.packingNumber * H.dominationNumber) (G.dominationNumber * H.packingNumber) ≤
        (G ⊠ H).dominationNumber ∧
      (G ⊠ H).dominationNumber ≤ 2 * G.dominationNumber * H.dominationNumber :=
  ⟨max_le (packingNumber_mul_dominationNumber_le_strongProd G H)
      (dominationNumber_mul_packingNumber_le_strongProd G H),
    (dominationNumber_strongProd_le_mul G H).trans (by nlinarith)⟩

end DominationBounds

/-! ### 2. Packing-Domination Lower Bound and Order Upper Bound on $\gamma_{rdR}(G \boxtimes H)$ -/

section ObservationBounds

variable {V W : Type*}

/-- Unconditional lower bound
$2 \max\{\rho(G)\gamma(H), \gamma(G)\rho(H)\} \le \gamma_{rdR}(G \boxtimes H)$ on any finite graphs
`G` and `H`. -/
theorem two_mul_max_packing_domination_le_strongProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    2 * max (G.packingNumber * H.dominationNumber) (G.dominationNumber * H.packingNumber) ≤
      restrainedDoubleRomanDominationNumber (G ⊠ H) := by
  have h1 := (dominationNumber_strongProd_bounds G H).1
  have h2 := two_mul_dominationNumber_le_restrainedDoubleRomanDominationNumber (G ⊠ H)
  omega

/-- Connected order upper bound $\gamma_{rdR}(G \boxtimes H) \le 2|V||W| - 2$ when `G` and `H` are
connected and $|V| \cdot |W| \ge 3$. -/
theorem restrainedDoubleRomanDominationNumber_strongProd_le_two_mul_card_sub_two
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (hcard : 3 ≤ Fintype.card V * Fintype.card W) :
    restrainedDoubleRomanDominationNumber (G ⊠ H) ≤
      2 * (Fintype.card V * Fintype.card W) - 2 := by
  simpa [Fintype.card_prod] using
    restrainedDoubleRomanDominationNumber_le_two_mul_card_sub_two (hG.strongProd hH)
      (by simpa [Fintype.card_prod] using hcard)

/-- Combined two-sided bounds
$2\max\{\rho(G)\gamma(H), \gamma(G)\rho(H)\} \le \gamma_{rdR}(G \boxtimes H) \le 2|V||W| - 2$ for
connected graphs `G` and `H` with $|V| \cdot |W| \ge 3$. -/
theorem restrainedDoubleRomanDominationNumber_strongProd_obs_bounds
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (hcard : 3 ≤ Fintype.card V * Fintype.card W) :
    2 * max (G.packingNumber * H.dominationNumber) (G.dominationNumber * H.packingNumber) ≤
        restrainedDoubleRomanDominationNumber (G ⊠ H) ∧
      restrainedDoubleRomanDominationNumber (G ⊠ H) ≤
        2 * (Fintype.card V * Fintype.card W) - 2 :=
  ⟨two_mul_max_packing_domination_le_strongProd G H,
    restrainedDoubleRomanDominationNumber_strongProd_le_two_mul_card_sub_two hG hH hcard⟩

/-- When $|V| \cdot |W| < 3$, the upper bound $2|V||W| - 2$ fails on connected factors:
$P_2$ and $P_1$ are connected, $P_2 \boxtimes P_1 \cong K_2$ has
$\gamma_{rdR}(P_2 \boxtimes P_1) = 3$, and $2 \cdot (2 \cdot 1) - 2 = 2 < 3$. -/
theorem strongProd_obs_upper_counterexample :
    (SimpleGraph.pathGraph 2).Connected ∧
      (SimpleGraph.pathGraph 1).Connected ∧
      restrainedDoubleRomanDominationNumber
        (SimpleGraph.pathGraph 2 ⊠ SimpleGraph.pathGraph 1) = 3 ∧
      ¬ (restrainedDoubleRomanDominationNumber
          (SimpleGraph.pathGraph 2 ⊠ SimpleGraph.pathGraph 1) ≤
          2 * (Fintype.card (Fin 2) * Fintype.card (Fin 1)) - 2) := by
  have hc2 : (SimpleGraph.pathGraph 2).Connected := by
    rw [SimpleGraph.pathGraph_two_eq_top]
    exact SimpleGraph.connected_top
  have hc1 : (SimpleGraph.pathGraph 1).Connected :=
    ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
  have htop : SimpleGraph.pathGraph 2 ⊠ SimpleGraph.pathGraph 1 = ⊤ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [SimpleGraph.strongProd_adj, SimpleGraph.pathGraph_two_eq_top]
    have hbd : b = d := Subsingleton.elim b d
    subst hbd
    simp only [SimpleGraph.top_adj, ne_eq, Prod.mk.injEq, and_true, true_or]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Or.inr h⟩⟩
  have hrdrd : restrainedDoubleRomanDominationNumber
      (SimpleGraph.pathGraph 2 ⊠ SimpleGraph.pathGraph 1) = 3 := by
    rw [htop]
    exact restrainedDoubleRomanDominationNumber_top_of_two_le_card (by simp)
  refine ⟨hc2, hc1, hrdrd, ?_⟩
  rw [hrdrd]
  simp

end ObservationBounds

/-! ### 3. Explicit Strong-Product RDRD Construction and Layer-Deficit Bound -/

section ProductConstruction

variable {V W : Type*}

/-- Explicit vertex labeling on `V × W` combining two vertex labelings `f₁ : V → ℕ` and
`f₂ : W → ℕ` for the strong product `G ⊠ H`: assigns `3` on pairs of labels `(3, 3)`, `(2, 3)`,
`(3, 2)`, assigns `2` on `(2, 2)`, assigns `1` on `(1, 1)`, `(1, 2)`, `(1, 3)`, `(2, 1)`, `(3, 1)`,
and assigns `0` otherwise. -/
def strongProdRDRD (f₁ : V → ℕ) (f₂ : W → ℕ) (p : V × W) : ℕ :=
  match f₁ p.1, f₂ p.2 with
  | 3, 3 | 2, 3 | 3, 2 => 3
  | 2, 2 => 2
  | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 1
  | _, _ => 0

/-- Unfolding equation for `strongProdRDRD`. -/
lemma strongProdRDRD_def (f₁ : V → ℕ) (f₂ : W → ℕ) (p : V × W) :
    strongProdRDRD f₁ f₂ p =
      match f₁ p.1, f₂ p.2 with
      | 3, 3 | 2, 3 | 3, 2 => 3
      | 2, 2 => 2
      | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 1
      | _, _ => 0 := rfl

/-- Symmetry of `strongProdRDRD` under swapping coordinates. -/
@[simp]
lemma strongProdRDRD_swap (f₁ : V → ℕ) (f₂ : W → ℕ) (p : W × V) :
    strongProdRDRD f₁ f₂ p.swap = strongProdRDRD f₂ f₁ p := by
  dsimp [strongProdRDRD]
  rcases h1 : f₁ p.2 with _ | _ | _ | _ | n <;>
    rcases h2 : f₂ p.1 with _ | _ | _ | _ | m <;> rfl

/-- Every value of `strongProdRDRD f₁ f₂` is at most `3`. -/
lemma strongProdRDRD_le_three (f₁ : V → ℕ) (f₂ : W → ℕ) (p : V × W) :
    strongProdRDRD f₁ f₂ p ≤ 3 := by
  have haux : ∀ a b : ℕ,
      (match a, b with
        | 3, 3 | 2, 3 | 3, 2 => 3
        | 2, 2 => 2
        | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 1
        | _, _ => 0) ≤ 3 := by
    rintro (_ | _ | _ | _ | a) (_ | _ | _ | _ | b) <;> simp
  exact haux (f₁ p.1) (f₂ p.2)

/-- When `f₁ u ≤ 3` and `f₂ v ≤ 3`, `strongProdRDRD f₁ f₂ (u, v) = 0` iff `f₁ u = 0 ∨ f₂ v = 0`. -/
lemma strongProdRDRD_eq_zero_iff {f₁ : V → ℕ} {f₂ : W → ℕ} {p : V × W}
    (h1 : f₁ p.1 ≤ 3) (h2 : f₂ p.2 ≤ 3) :
    strongProdRDRD f₁ f₂ p = 0 ↔ f₁ p.1 = 0 ∨ f₂ p.2 = 0 := by
  rcases (by omega : f₁ p.1 = 0 ∨ f₁ p.1 = 1 ∨ f₁ p.1 = 2 ∨ f₁ p.1 = 3) with
      e1 | e1 | e1 | e1 <;>
    rcases (by omega : f₂ p.2 = 0 ∨ f₂ p.2 = 1 ∨ f₂ p.2 = 2 ∨ f₂ p.2 = 3) with
      e2 | e2 | e2 | e2 <;>
    simp [strongProdRDRD, e1, e2]

private lemma two_le_strongProdRDRD {f₁ : V → ℕ} {f₂ : W → ℕ} {p : V × W}
    (h1ge : 2 ≤ f₁ p.1) (h1le : f₁ p.1 ≤ 3) (h2ge : 2 ≤ f₂ p.2) (h2le : f₂ p.2 ≤ 3) :
    2 ≤ strongProdRDRD f₁ f₂ p := by
  rcases (by omega : f₁ p.1 = 2 ∨ f₁ p.1 = 3) with e1 | e1 <;>
    rcases (by omega : f₂ p.2 = 2 ∨ f₂ p.2 = 3) with e2 | e2 <;>
    simp [strongProdRDRD, e1, e2]

private lemma exists_closedNeighbor_two_le {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDoubleRomanDominating G f) (v : V) :
    ∃ v' : V, (v = v' ∨ G.Adj v v') ∧ 2 ≤ f v' := by
  by_cases hv : 2 ≤ f v
  · exact ⟨v, Or.inl rfl, hv⟩
  · rcases (by omega : f v = 0 ∨ f v = 1) with hv0 | hv1
    · rcases hf.zero_dom hv0 with ⟨u₁, _, _, hadj₁, _, hu₁, _⟩ | ⟨u, hadj, hu⟩
      · exact ⟨u₁, Or.inr hadj₁, by omega⟩
      · exact ⟨u, Or.inr hadj, by omega⟩
    · obtain ⟨u, hadj, hu⟩ := hf.one_dom hv1
      exact ⟨u, Or.inr hadj, hu⟩

private lemma zero_dom_strongProd_left {G : SimpleGraph V} {H : SimpleGraph W}
    {f₁ : V → ℕ} {f₂ : W → ℕ} (hf₁ : IsDoubleRomanDominating G f₁)
    (hf₂ : IsDoubleRomanDominating H f₂) {u : V} (v : W) (hu0 : f₁ u = 0) :
    (∃ q₁ q₂, q₁ ≠ q₂ ∧ (G ⊠ H).Adj (u, v) q₁ ∧ (G ⊠ H).Adj (u, v) q₂ ∧
        strongProdRDRD f₁ f₂ q₁ = 2 ∧ strongProdRDRD f₁ f₂ q₂ = 2) ∨
      (∃ q, (G ⊠ H).Adj (u, v) q ∧ strongProdRDRD f₁ f₂ q = 3) := by
  obtain ⟨v', hv'rel, hv'ge⟩ := exists_closedNeighbor_two_le hf₂ v
  have hv'le := hf₂.le_three v'
  rcases hf₁.zero_dom hu0 with ⟨u₁, u₂, hne, hadj₁, hadj₂, hu₁, hu₂⟩ | ⟨u', hadj, hu'⟩
  · rcases (by omega : f₂ v' = 2 ∨ f₂ v' = 3) with hv'2 | hv'3
    · refine Or.inl ⟨(u₁, v'), (u₂, v'), fun h ↦ hne (congrArg Prod.fst h), ?_, ?_, ?_, ?_⟩
      · exact ⟨fun h ↦ G.ne_of_adj hadj₁ (congrArg Prod.fst h), Or.inr hadj₁, hv'rel⟩
      · exact ⟨fun h ↦ G.ne_of_adj hadj₂ (congrArg Prod.fst h), Or.inr hadj₂, hv'rel⟩
      · simp [strongProdRDRD, hu₁, hv'2]
      · simp [strongProdRDRD, hu₂, hv'2]
    · refine Or.inr ⟨(u₁, v'),
        ⟨fun h ↦ G.ne_of_adj hadj₁ (congrArg Prod.fst h), Or.inr hadj₁, hv'rel⟩, ?_⟩
      simp [strongProdRDRD, hu₁, hv'3]
  · refine Or.inr ⟨(u', v'),
      ⟨fun h ↦ G.ne_of_adj hadj (congrArg Prod.fst h), Or.inr hadj, hv'rel⟩, ?_⟩
    rcases (by omega : f₂ v' = 2 ∨ f₂ v' = 3) with hv'2 | hv'3
    · simp [strongProdRDRD, hu', hv'2]
    · simp [strongProdRDRD, hu', hv'3]

/-- If `f₁` is a DRD-function on `G` and `f₂` is a DRD-function on `H`, then
`strongProdRDRD f₁ f₂` is a DRD-function on `G ⊠ H`. -/
theorem IsDoubleRomanDominating.strongProd {G : SimpleGraph V} {H : SimpleGraph W}
    {f₁ : V → ℕ} {f₂ : W → ℕ} (hf₁ : IsDoubleRomanDominating G f₁)
    (hf₂ : IsDoubleRomanDominating H f₂) :
    IsDoubleRomanDominating (G ⊠ H) (strongProdRDRD f₁ f₂) := by
  refine ⟨strongProdRDRD_le_three f₁ f₂, fun ⟨u, v⟩ hp0 ↦ ?_, fun ⟨u, v⟩ hp1 ↦ ?_⟩
  · rcases (strongProdRDRD_eq_zero_iff (hf₁.le_three u) (hf₂.le_three v)).mp hp0 with hu0 | hv0
    · exact zero_dom_strongProd_left hf₁ hf₂ v hu0
    · rcases zero_dom_strongProd_left hf₂ hf₁ u hv0 with
        ⟨q₁, q₂, hne, ha₁, ha₂, hq₁, hq₂⟩ | ⟨q, ha, hq⟩
      · refine Or.inl ⟨q₁.swap, q₂.swap, fun h ↦ hne (Prod.swap_injective h), ?_, ?_, ?_, ?_⟩
        · exact (SimpleGraph.Iso.strongProdComm (G := H) (H := G)).map_adj_iff.mpr ha₁
        · exact (SimpleGraph.Iso.strongProdComm (G := H) (H := G)).map_adj_iff.mpr ha₂
        · simpa using hq₁
        · simpa using hq₂
      · exact Or.inr ⟨q.swap,
          (SimpleGraph.Iso.strongProdComm (G := H) (H := G)).map_adj_iff.mpr ha,
          by simpa using hq⟩
  · have hu_le := hf₁.le_three u
    have hv_le := hf₂.le_three v
    have h1 : f₁ u = 1 ∨ f₂ v = 1 := by
      rcases (by omega : f₁ u = 0 ∨ f₁ u = 1 ∨ f₁ u = 2 ∨ f₁ u = 3) with e1 | e1 | e1 | e1 <;>
        rcases (by omega : f₂ v = 0 ∨ f₂ v = 1 ∨ f₂ v = 2 ∨ f₂ v = 3) with e2 | e2 | e2 | e2 <;>
        simp [strongProdRDRD, e1, e2] at hp1 ⊢
    rcases h1 with hu1 | hv1
    · obtain ⟨u', hadju, hu'ge⟩ := hf₁.one_dom hu1
      obtain ⟨v', hv'rel, hv'ge⟩ := exists_closedNeighbor_two_le hf₂ v
      refine ⟨(u', v'), ⟨fun h ↦ G.ne_of_adj hadju (congrArg Prod.fst h), Or.inr hadju, hv'rel⟩,
        two_le_strongProdRDRD (p := (u', v')) hu'ge (hf₁.le_three u') hv'ge (hf₂.le_three v')⟩
    · obtain ⟨v', hadjv, hv'ge⟩ := hf₂.one_dom hv1
      obtain ⟨u', hu'rel, hu'ge⟩ := exists_closedNeighbor_two_le hf₁ u
      refine ⟨(u', v'), ⟨fun h ↦ H.ne_of_adj hadjv (congrArg Prod.snd h), hu'rel, Or.inr hadjv⟩,
        two_le_strongProdRDRD (p := (u', v')) hu'ge (hf₁.le_three u') hv'ge (hf₂.le_three v')⟩

/-- If `f₁` is an RDRD-function on `G` and `f₂` is an RDRD-function on `H`, then
`strongProdRDRD f₁ f₂` is an RDRD-function on `G ⊠ H` (for arbitrary graphs `G` and `H`, without
requiring connectivity). -/
theorem IsRestrainedDoubleRomanDominating.strongProd {G : SimpleGraph V} {H : SimpleGraph W}
    {f₁ : V → ℕ} {f₂ : W → ℕ} (hf₁ : IsRestrainedDoubleRomanDominating G f₁)
    (hf₂ : IsRestrainedDoubleRomanDominating H f₂) :
    IsRestrainedDoubleRomanDominating (G ⊠ H) (strongProdRDRD f₁ f₂) := by
  refine ⟨hf₁.1.strongProd hf₂.1, fun ⟨u, v⟩ hp0 ↦ ?_⟩
  rcases (strongProdRDRD_eq_zero_iff (hf₁.le_three u) (hf₂.le_three v)).mp hp0 with hu0 | hv0
  · obtain ⟨u', hadj, hu'0⟩ := hf₁.zero_adj_zero hu0
    refine ⟨(u', v), ⟨fun h ↦ G.ne_of_adj hadj (congrArg Prod.fst h), Or.inr hadj, Or.inl rfl⟩, ?_⟩
    exact (strongProdRDRD_eq_zero_iff (hf₁.le_three u') (hf₂.le_three v)).mpr (Or.inl hu'0)
  · obtain ⟨v', hadj, hv'0⟩ := hf₂.zero_adj_zero hv0
    refine ⟨(u, v'), ⟨fun h ↦ H.ne_of_adj hadj (congrArg Prod.snd h), Or.inl rfl, Or.inr hadj⟩, ?_⟩
    exact (strongProdRDRD_eq_zero_iff (hf₁.le_three u) (hf₂.le_three v')).mpr (Or.inr hv'0)

private lemma sum_comp_eq_sum_drdLayer [Fintype V] {f : V → ℕ} (hf : ∀ v, f v ≤ 3) (g : ℕ → ℕ) :
    ∑ v : V, g (f v) =
      g 0 * (drdLayer f 0).card + g 1 * (drdLayer f 1).card +
        g 2 * (drdLayer f 2).card + g 3 * (drdLayer f 3).card := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := f) (t := Finset.range 4) (fun v _ ↦ Finset.mem_range.mpr (by have := hf v; omega))]
  have hsum : ∀ i, ∑ x ∈ Finset.univ.filter (fun v ↦ f v = i), g (f x) =
      g i * (drdLayer f i).card := by
    intro i
    have hflt : Finset.univ.filter (fun v ↦ f v = i) = drdLayer f i := by
      ext v; simp [mem_drdLayer]
    rw [hflt, Finset.sum_congr rfl (fun v hv ↦ by rw [(mem_drdLayer f i v).mp hv]),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  simp [Finset.sum_range_succ, hsum]

/-- Exact layer-cardinality formula for the weight of `strongProdRDRD f₁ f₂` when `f₁` and `f₂`
take values in `{0, 1, 2, 3}`. -/
theorem drdWeight_strongProdRDRD [Fintype V] [Fintype W] {f₁ : V → ℕ} {f₂ : W → ℕ}
    (hf₁ : ∀ u, f₁ u ≤ 3) (hf₂ : ∀ v, f₂ v ≤ 3) :
    drdWeight (strongProdRDRD f₁ f₂) =
      3 * (drdLayer f₁ 3).card * (drdLayer f₂ 3).card +
        3 * (drdLayer f₁ 2).card * (drdLayer f₂ 3).card +
        3 * (drdLayer f₁ 3).card * (drdLayer f₂ 2).card +
        2 * (drdLayer f₁ 2).card * (drdLayer f₂ 2).card +
        (drdLayer f₁ 1).card * (drdLayer f₂ 1).card +
        (drdLayer f₁ 1).card * (drdLayer f₂ 2).card +
        (drdLayer f₁ 1).card * (drdLayer f₂ 3).card +
        (drdLayer f₁ 2).card * (drdLayer f₂ 1).card +
        (drdLayer f₁ 3).card * (drdLayer f₂ 1).card := by
  let val : ℕ → ℕ → ℕ := fun a b ↦
    match a, b with
    | 3, 3 | 2, 3 | 3, 2 => 3
    | 2, 2 => 2
    | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 1
    | _, _ => 0
  have hprod : drdWeight (strongProdRDRD f₁ f₂) = ∑ u : V, ∑ v : W, val (f₁ u) (f₂ v) := by
    rw [drdWeight_def, Fintype.sum_prod_type]
    rfl
  let φ : ℕ → ℕ := fun a ↦
    val a 0 * (drdLayer f₂ 0).card + val a 1 * (drdLayer f₂ 1).card +
      val a 2 * (drdLayer f₂ 2).card + val a 3 * (drdLayer f₂ 3).card
  have hinner : (∑ u : V, ∑ v : W, val (f₁ u) (f₂ v)) = ∑ u : V, φ (f₁ u) :=
    Finset.sum_congr rfl fun u _ ↦ sum_comp_eq_sum_drdLayer hf₂ (val (f₁ u))
  rw [hprod, hinner, sum_comp_eq_sum_drdLayer hf₁ φ]
  simp only [φ, val]
  ring

/-- Additive eight-term layer-deficit bound on $\gamma_{rdR}(G \boxtimes H)$ for arbitrary
RDRD-functions `f₁` on `G` and `f₂` on `H`. -/
theorem restrainedDoubleRomanDominationNumber_strongProd_add_le
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {f₁ : V → ℕ} {f₂ : W → ℕ}
    (hf₁ : IsRestrainedDoubleRomanDominating G f₁)
    (hf₂ : IsRestrainedDoubleRomanDominating H f₂) :
    restrainedDoubleRomanDominationNumber (G ⊠ H) +
        (6 * (drdLayer f₁ 3).card * (drdLayer f₂ 3).card +
          3 * (drdLayer f₁ 3).card * (drdLayer f₂ 2).card +
          2 * (drdLayer f₁ 3).card * (drdLayer f₂ 1).card +
          3 * (drdLayer f₁ 2).card * (drdLayer f₂ 3).card +
          2 * (drdLayer f₁ 2).card * (drdLayer f₂ 2).card +
          (drdLayer f₁ 2).card * (drdLayer f₂ 1).card +
          (drdLayer f₁ 1).card * (drdLayer f₂ 2).card +
          2 * (drdLayer f₁ 1).card * (drdLayer f₂ 3).card) ≤
      drdWeight f₁ * drdWeight f₂ := by
  have hle :=
    restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      (hf₁.strongProd hf₂)
  have hident : drdWeight (strongProdRDRD f₁ f₂) +
      (6 * (drdLayer f₁ 3).card * (drdLayer f₂ 3).card +
        3 * (drdLayer f₁ 3).card * (drdLayer f₂ 2).card +
        2 * (drdLayer f₁ 3).card * (drdLayer f₂ 1).card +
        3 * (drdLayer f₁ 2).card * (drdLayer f₂ 3).card +
        2 * (drdLayer f₁ 2).card * (drdLayer f₂ 2).card +
        (drdLayer f₁ 2).card * (drdLayer f₂ 1).card +
        (drdLayer f₁ 1).card * (drdLayer f₂ 2).card +
        2 * (drdLayer f₁ 1).card * (drdLayer f₂ 3).card) =
      drdWeight f₁ * drdWeight f₂ := by
    rw [drdWeight_strongProdRDRD hf₁.le_three hf₂.le_three,
      drdWeight_eq_card_layers hf₁.le_three, drdWeight_eq_card_layers hf₂.le_three]
    ring
  omega

/-- Additive eight-term layer-deficit bound on $\gamma_{rdR}(G \boxtimes H)$ for minimum-weight
RDRD-functions `f₁` of `G` and `f₂` of `H`. -/
theorem restrainedDoubleRomanDominationNumber_strongProd_add_le_of_isMinRDRDFunction
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {f₁ : V → ℕ} {f₂ : W → ℕ}
    (hf₁ : IsMinRDRDFunction G f₁) (hf₂ : IsMinRDRDFunction H f₂) :
    restrainedDoubleRomanDominationNumber (G ⊠ H) +
        (6 * (drdLayer f₁ 3).card * (drdLayer f₂ 3).card +
          3 * (drdLayer f₁ 3).card * (drdLayer f₂ 2).card +
          2 * (drdLayer f₁ 3).card * (drdLayer f₂ 1).card +
          3 * (drdLayer f₁ 2).card * (drdLayer f₂ 3).card +
          2 * (drdLayer f₁ 2).card * (drdLayer f₂ 2).card +
          (drdLayer f₁ 2).card * (drdLayer f₂ 1).card +
          (drdLayer f₁ 1).card * (drdLayer f₂ 2).card +
          2 * (drdLayer f₁ 1).card * (drdLayer f₂ 3).card) ≤
      restrainedDoubleRomanDominationNumber G * restrainedDoubleRomanDominationNumber H := by
  rw [← hf₁.2, ← hf₂.2]
  exact restrainedDoubleRomanDominationNumber_strongProd_add_le hf₁.1 hf₂.1

/-- Subtracted eight-term layer-deficit bound on $\gamma_{rdR}(G \boxtimes H)$ for minimum-weight
RDRD-functions `f₁` of `G` and `f₂` of `H`. -/
theorem restrainedDoubleRomanDominationNumber_strongProd_le_of_isMinRDRDFunction
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {f₁ : V → ℕ} {f₂ : W → ℕ}
    (hf₁ : IsMinRDRDFunction G f₁) (hf₂ : IsMinRDRDFunction H f₂) :
    restrainedDoubleRomanDominationNumber (G ⊠ H) ≤
      restrainedDoubleRomanDominationNumber G * restrainedDoubleRomanDominationNumber H -
        6 * (drdLayer f₁ 3).card * (drdLayer f₂ 3).card -
        3 * (drdLayer f₁ 3).card * (drdLayer f₂ 2).card -
        2 * (drdLayer f₁ 3).card * (drdLayer f₂ 1).card -
        3 * (drdLayer f₁ 2).card * (drdLayer f₂ 3).card -
        2 * (drdLayer f₁ 2).card * (drdLayer f₂ 2).card -
        (drdLayer f₁ 2).card * (drdLayer f₂ 1).card -
        (drdLayer f₁ 1).card * (drdLayer f₂ 2).card -
        2 * (drdLayer f₁ 1).card * (drdLayer f₂ 3).card := by
  have h := restrainedDoubleRomanDominationNumber_strongProd_add_le_of_isMinRDRDFunction hf₁ hf₂
  omega

end ProductConstruction

/-! ### 4. Multiplicative $\gamma_{rdR}(G)\gamma_{rdR}(H) - 6$ Bound and Sharpness -/

section MulSubSix

variable {V W : Type*}

private lemma drdLayer_two_pos_of_three_eq_zero [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDoubleRomanDominating G f) (hcard : 3 ≤ Fintype.card V)
    (h3 : (drdLayer f 3).card = 0) : 1 ≤ (drdLayer f 2).card := by
  by_contra hlt
  have h2 : (drdLayer f 2).card = 0 := by omega
  have h0 : (drdLayer f 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases hf.zero_dom ((mem_drdLayer f 0 v).mp hv) with
      ⟨u₁, _, _, _, _, hu₁, _⟩ | ⟨u, _, hu⟩
    · have := Finset.card_pos.mpr ⟨u₁, (mem_drdLayer f 2 u₁).mpr hu₁⟩; omega
    · have := Finset.card_pos.mpr ⟨u, (mem_drdLayer f 3 u).mpr hu⟩; omega
  have h1 : (drdLayer f 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨u, _, hu⟩ := hf.one_dom ((mem_drdLayer f 1 v).mp hv)
    have hule := hf.le_three u
    rcases (by omega : f u = 2 ∨ f u = 3) with hu2 | hu3
    · have := Finset.card_pos.mpr ⟨u, (mem_drdLayer f 2 u).mpr hu2⟩; omega
    · have := Finset.card_pos.mpr ⟨u, (mem_drdLayer f 3 u).mpr hu3⟩; omega
  have hsum := card_drdLayer_sum hf.le_three
  omega

private lemma two_le_drdLayer_one_of_three_zero_two_one [Fintype V] {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsDoubleRomanDominating G f) (hcard : 3 ≤ Fintype.card V)
    (h3 : (drdLayer f 3).card = 0) (h2 : (drdLayer f 2).card = 1) :
    2 ≤ (drdLayer f 1).card := by
  have h0 : (drdLayer f 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases hf.zero_dom ((mem_drdLayer f 0 v).mp hv) with
      ⟨u₁, u₂, hne, _, _, hu₁, hu₂⟩ | ⟨u, _, hu⟩
    · have := Finset.one_lt_card.mpr
        ⟨u₁, (mem_drdLayer f 2 u₁).mpr hu₁, u₂, (mem_drdLayer f 2 u₂).mpr hu₂, hne⟩
      omega
    · have := Finset.card_pos.mpr ⟨u, (mem_drdLayer f 3 u).mpr hu⟩; omega
  have hsum := card_drdLayer_sum hf.le_three
  omega

/-- Additive form $\gamma_{rdR}(G \boxtimes H) + 6 \le \gamma_{rdR}(G)\,\gamma_{rdR}(H)$ for any
finite graphs `G` and `H` of orders $|V| \ge 3$ and $|W| \ge 3$ (holding without requiring
connectivity). -/
theorem restrainedDoubleRomanDominationNumber_strongProd_add_six_le_mul
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hn : 3 ≤ Fintype.card V) (hm : 3 ≤ Fintype.card W) :
    restrainedDoubleRomanDominationNumber (G ⊠ H) + 6 ≤
      restrainedDoubleRomanDominationNumber G * restrainedDoubleRomanDominationNumber H := by
  obtain ⟨f₁, hf₁⟩ := exists_isMinRDRDFunction G
  obtain ⟨f₂, hf₂⟩ := exists_isMinRDRDFunction H
  have hmain := restrainedDoubleRomanDominationNumber_strongProd_add_le_of_isMinRDRDFunction hf₁ hf₂
  set A1 := (drdLayer f₁ 1).card
  set A2 := (drdLayer f₁ 2).card
  set A3 := (drdLayer f₁ 3).card
  set B1 := (drdLayer f₂ 1).card
  set B2 := (drdLayer f₂ 2).card
  set B3 := (drdLayer f₂ 3).card
  have hsix : 6 ≤ 6 * A3 * B3 + 3 * A3 * B2 + 2 * A3 * B1 + 3 * A2 * B3 +
      2 * A2 * B2 + A2 * B1 + A1 * B2 + 2 * A1 * B3 := by
    rcases Nat.eq_zero_or_pos A3 with hA3 | hA3 <;>
      rcases Nat.eq_zero_or_pos B3 with hB3 | hB3
    · have hA2 : 1 ≤ A2 := drdLayer_two_pos_of_three_eq_zero hf₁.1.1 hn hA3
      have hB2 : 1 ≤ B2 := drdLayer_two_pos_of_three_eq_zero hf₂.1.1 hm hB3
      rcases (by omega : A2 = 1 ∨ 2 ≤ A2) with hA2_1 | hA2_2 <;>
        rcases (by omega : B2 = 1 ∨ 2 ≤ B2) with hB2_1 | hB2_2
      · have := two_le_drdLayer_one_of_three_zero_two_one hf₁.1.1 hn hA3 hA2_1
        have := two_le_drdLayer_one_of_three_zero_two_one hf₂.1.1 hm hB3 hB2_1
        nlinarith
      · have := two_le_drdLayer_one_of_three_zero_two_one hf₁.1.1 hn hA3 hA2_1
        nlinarith
      · have := two_le_drdLayer_one_of_three_zero_two_one hf₂.1.1 hm hB3 hB2_1
        nlinarith
      · nlinarith
    · have hA2 : 1 ≤ A2 := drdLayer_two_pos_of_three_eq_zero hf₁.1.1 hn hA3
      rcases (by omega : A2 = 1 ∨ 2 ≤ A2) with hA2_1 | hA2_2
      · have := two_le_drdLayer_one_of_three_zero_two_one hf₁.1.1 hn hA3 hA2_1
        nlinarith
      · nlinarith
    · have hB2 : 1 ≤ B2 := drdLayer_two_pos_of_three_eq_zero hf₂.1.1 hm hB3
      rcases (by omega : B2 = 1 ∨ 2 ≤ B2) with hB2_1 | hB2_2
      · have := two_le_drdLayer_one_of_three_zero_two_one hf₂.1.1 hm hB3 hB2_1
        nlinarith
      · nlinarith
    · nlinarith
  omega

/-- Multiplicative upper bound
$\gamma_{rdR}(G \boxtimes H) \le \gamma_{rdR}(G)\,\gamma_{rdR}(H) - 6$ for any finite graphs `G`
and `H` of orders $|V| \ge 3$ and $|W| \ge 3$. -/
theorem restrainedDoubleRomanDominationNumber_strongProd_le_mul_sub_six
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hn : 3 ≤ Fintype.card V) (hm : 3 ≤ Fintype.card W) :
    restrainedDoubleRomanDominationNumber (G ⊠ H) ≤
      restrainedDoubleRomanDominationNumber G * restrainedDoubleRomanDominationNumber H - 6 := by
  have h := restrainedDoubleRomanDominationNumber_strongProd_add_six_le_mul G H hn hm
  omega

/-- Any finite graph `G` of order $|V| \ge 3$ containing a universal vertex `u₀` and having no
isolated or degree-`1` vertices satisfies $\gamma_{rdR}(G) = 3$. -/
theorem restrainedDoubleRomanDominationNumber_eq_three_of_universal_minDegree_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    {u₀ : V} (hu₀ : ∀ v, v ≠ u₀ → G.Adj u₀ v) (hdeg : ∀ v, 2 ≤ G.degree v) :
    restrainedDoubleRomanDominationNumber G = 3 := by
  have hex_other : ∀ v : V, ∃ w, G.Adj v w ∧ w ≠ u₀ := by
    intro v
    have hcard : 1 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega
    obtain ⟨w₁, w₂, hw₁, hw₂, hwne⟩ := Finset.one_lt_card_iff.mp hcard
    by_cases h1 : w₁ = u₀
    · exact ⟨w₂, (G.mem_neighborFinset v w₂).mp hw₂, fun h2 ↦ hwne (h1.trans h2.symm)⟩
    · exact ⟨w₁, (G.mem_neighborFinset v w₁).mp hw₁, h1⟩
  classical
  apply le_antisymm
  · let f : V → ℕ := fun v ↦ if v = u₀ then 3 else 0
    have hf : IsRestrainedDoubleRomanDominating G f := by
      refine ⟨⟨fun v ↦ by dsimp [f]; split_ifs <;> decide, fun v hv ↦ ?_,
        fun v hv ↦ by dsimp [f] at hv; split_ifs at hv; omega⟩, fun v hv ↦ ?_⟩
      · have hne : v ≠ u₀ := fun h ↦ by simp [f, h] at hv
        exact Or.inr ⟨u₀, (hu₀ v hne).symm, by simp [f]⟩
      · obtain ⟨w, hadj, hwu₀⟩ := hex_other v
        exact ⟨w, hadj, by simp [f, hwu₀]⟩
    exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      hf).trans_eq (by simp [drdWeight_def, f])
  · have hle := restrainedDoubleRomanDominationNumber_anti (le_top : G ≤ ⊤)
    rw [restrainedDoubleRomanDominationNumber_top_of_two_le_card (by omega)] at hle
    exact hle

/-- Sharpness of $\gamma_{rdR}(G \boxtimes H) \le \gamma_{rdR}(G)\gamma_{rdR}(H) - 6$ for the
general family of graphs of order $\ge 3$ with a universal vertex and minimum degree at least `2`:
both factors and their strong product have RDRD-number `3 = 3 * 3 - 6`. -/
theorem restrainedDoubleRomanDominationNumber_strongProd_eq_mul_sub_six_of_universal
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 3 ≤ Fintype.card V) (hm : 3 ≤ Fintype.card W)
    {u₀ : V} (hu₀ : ∀ u, u ≠ u₀ → G.Adj u₀ u) (hdegG : ∀ u, 2 ≤ G.degree u)
    {w₀ : W} (hw₀ : ∀ w, w ≠ w₀ → H.Adj w₀ w) (hdegH : ∀ w, 2 ≤ H.degree w) :
    restrainedDoubleRomanDominationNumber (G ⊠ H) = 3 ∧
      restrainedDoubleRomanDominationNumber (G ⊠ H) =
        restrainedDoubleRomanDominationNumber G * restrainedDoubleRomanDominationNumber H - 6 := by
  have hG3 := restrainedDoubleRomanDominationNumber_eq_three_of_universal_minDegree_two
    hn hu₀ hdegG
  have hH3 := restrainedDoubleRomanDominationNumber_eq_three_of_universal_minDegree_two
    hm hw₀ hdegH
  have hexG : ∀ u : V, ∃ u', G.Adj u u' := fun u ↦ by
    have hpos : 0 < (G.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegG u; omega
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos
    exact ⟨u', (G.mem_neighborFinset u u').mp hu'⟩
  have hexH : ∀ w : W, ∃ w', H.Adj w w' := fun w ↦ by
    have hpos : 0 < (H.neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegH w; omega
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp hpos
    exact ⟨w', (H.mem_neighborFinset w w').mp hw'⟩
  classical
  have hGH_univ : ∀ p : V × W, p ≠ (u₀, w₀) → (G ⊠ H).Adj (u₀, w₀) p := by
    rintro ⟨u, w⟩ hne
    refine ⟨hne.symm, ?_, ?_⟩
    · by_cases hu : u = u₀
      · exact Or.inl hu.symm
      · exact Or.inr (hu₀ u hu)
    · by_cases hw : w = w₀
      · exact Or.inl hw.symm
      · exact Or.inr (hw₀ w hw)
  have hGH_deg : ∀ p : V × W, 2 ≤ (G ⊠ H).degree p := by
    rintro ⟨u, w⟩
    obtain ⟨u', hadj_u⟩ := hexG u
    obtain ⟨w', hadj_w⟩ := hexH w
    have h1 : (G ⊠ H).Adj (u, w) (u', w) :=
      ⟨fun h ↦ G.ne_of_adj hadj_u (congrArg Prod.fst h), Or.inr hadj_u, Or.inl rfl⟩
    have h2 : (G ⊠ H).Adj (u, w) (u, w') :=
      ⟨fun h ↦ H.ne_of_adj hadj_w (congrArg Prod.snd h), Or.inl rfl, Or.inr hadj_w⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.mpr ⟨(u', w), ((G ⊠ H).mem_neighborFinset _ _).mpr h1,
      (u, w'), ((G ⊠ H).mem_neighborFinset _ _).mpr h2,
      fun h ↦ G.ne_of_adj hadj_u (congrArg Prod.fst h).symm⟩
  have hGH3 := restrainedDoubleRomanDominationNumber_eq_three_of_universal_minDegree_two
    (G := G ⊠ H) (by rw [Fintype.card_prod]; nlinarith) hGH_univ hGH_deg
  exact ⟨hGH3, by rw [hGH3, hG3, hH3]⟩

/-- Concrete sharpness witness on $C_3 \boxtimes C_3$: both $C_3$ factors are connected of order
`3` without leaves, $\gamma_{rdR}(C_3 \boxtimes C_3) = 3$, and
$\gamma_{rdR}(C_3)\,\gamma_{rdR}(C_3) - 6 = 3$. -/
theorem restrainedDoubleRomanDominationNumber_cycleGraph_three_strongProd_sharp :
    (SimpleGraph.cycleGraph 3).Connected ∧
      restrainedDoubleRomanDominationNumber
        (SimpleGraph.cycleGraph 3 ⊠ SimpleGraph.cycleGraph 3) = 3 ∧
      restrainedDoubleRomanDominationNumber (SimpleGraph.cycleGraph 3) *
        restrainedDoubleRomanDominationNumber (SimpleGraph.cycleGraph 3) - 6 = 3 := by
  have hconn : (SimpleGraph.cycleGraph 3).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := 2)
  have hc3 : restrainedDoubleRomanDominationNumber (SimpleGraph.cycleGraph 3) = 3 := by
    simp [restrainedDoubleRomanDominationNumber_cycleGraph 3 (by decide)]
  have huniv : ∀ v : Fin 3, v ≠ 0 → (SimpleGraph.cycleGraph 3).Adj 0 v := by
    intro v hv; fin_cases v
    · exact absurd rfl hv
    · decide
    · decide
  have hdeg : ∀ v : Fin 3, 2 ≤ (SimpleGraph.cycleGraph 3).degree v := by
    intro v; rw [SimpleGraph.cycleGraph_degree_three_le]
  have hsharp := restrainedDoubleRomanDominationNumber_strongProd_eq_mul_sub_six_of_universal
    (G := SimpleGraph.cycleGraph 3) (H := SimpleGraph.cycleGraph 3)
    (by simp) (by simp) huniv hdeg huniv hdeg
  exact ⟨hconn, hsharp.1, by rw [hc3]⟩

end MulSubSix

/-! ### 5. Exact RDRD-Numbers of $P_2 \boxtimes P_m$ and $P_3 \boxtimes P_m$ -/

section PathStrongProd

/-- Weight $f_j = \sum_{i = 0}^{n - 1} f(i, j)$ of the `j`-th column of a labeling
`f : Fin n × Fin m → ℕ`. -/
def strongProdColWeight {n m : ℕ} (f : Fin n × Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ i : Fin n, f (i, j)

/-- Unfolding equation for `strongProdColWeight`. -/
lemma strongProdColWeight_def {n m : ℕ} (f : Fin n × Fin m → ℕ) (j : Fin m) :
    strongProdColWeight f j = ∑ i : Fin n, f (i, j) := rfl

/-- Summing the column weights `strongProdColWeight f j` over all columns `j : Fin m` recovers the
total weight `drdWeight f`. -/
@[simp]
theorem sum_strongProdColWeight {n m : ℕ} (f : Fin n × Fin m → ℕ) :
    ∑ j : Fin m, strongProdColWeight f j = drdWeight f := by
  rw [drdWeight_def, Fintype.sum_prod_type_right]
  rfl

private lemma three_le_sum_strongProdColWeight_of_closedNeighbor_subset {n m : ℕ}
    (hn : 2 ≤ n) {f : Fin n × Fin m → ℕ}
    (hf : IsDoubleRomanDominating (SimpleGraph.pathGraph n ⊠ SimpleGraph.pathGraph m) f)
    (j₀ : Fin m) (cols : Finset (Fin m))
    (hcols : ∀ c : Fin m, c = j₀ ∨ (SimpleGraph.pathGraph m).Adj j₀ c → c ∈ cols) :
    3 ≤ ∑ c ∈ cols, strongProdColWeight f c := by
  by_cases hall : ∀ i : Fin n, 2 ≤ f (i, j₀)
  · have hj₀_mem : j₀ ∈ cols := hcols j₀ (Or.inl rfl)
    have hcol_ge : 4 ≤ strongProdColWeight f j₀ := by
      calc 4 ≤ 2 * n := by omega
        _ = ∑ _i : Fin n, 2 := by simp [Nat.mul_comm]
        _ ≤ strongProdColWeight f j₀ := Finset.sum_le_sum fun i _ ↦ hall i
    have hle := Finset.single_le_sum (f := strongProdColWeight f) (fun _ _ ↦ Nat.zero_le _) hj₀_mem
    omega
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    let G := SimpleGraph.pathGraph n ⊠ SimpleGraph.pathGraph m
    have h3 := hf.three_le_sum_closedNeighborFinset (v := (i₀, j₀)) (Nat.le_of_lt_succ hi₀)
    have hsub : insert (i₀, j₀) (G.neighborFinset (i₀, j₀)) ⊆
        (Finset.univ : Finset (Fin n)) ×ˢ cols := by
      intro p hp
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ p.1, hcols p.2 ?_⟩
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hp
      rcases hp with rfl | hadj
      · exact Or.inl rfl
      · exact (SimpleGraph.strongProd_adj.mp hadj).2.2.imp Eq.symm id
    have hsum_prod : ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ cols, f p =
        ∑ c ∈ cols, strongProdColWeight f c := by
      rw [Finset.sum_product_right]
      rfl
    exact h3.trans ((Finset.sum_le_sum_of_subset hsub).trans_eq hsum_prod)

/-- Three consecutive columns of $P_n \boxtimes P_m$ ($n \in \{2, 3\}$) have combined weight at
least `3` under any RDRD-function `f`. -/
theorem strongProdColWeight_triple_ge_three {n m : ℕ} (hn : n = 2 ∨ n = 3)
    {f : Fin n × Fin m → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      (SimpleGraph.pathGraph n ⊠ SimpleGraph.pathGraph m) f)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < m) :
    3 ≤ strongProdColWeight f ⟨j - 1, by omega⟩ + strongProdColWeight f ⟨j, by omega⟩ +
      strongProdColWeight f ⟨j + 1, by omega⟩ := by
  let a : Fin m := ⟨j - 1, by omega⟩
  let b : Fin m := ⟨j, by omega⟩
  let c : Fin m := ⟨j + 1, hj2⟩
  have hle := three_le_sum_strongProdColWeight_of_closedNeighbor_subset
    (by omega) hf.1 b {a, b, c} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | hadj
      · exact Or.inr (Or.inl rfl)
      · rw [SimpleGraph.pathGraph_adj] at hadj
        rcases hadj with h1 | h2
        · exact Or.inr (Or.inr (Fin.ext (by dsimp [b, c] at h1 ⊢; omega)))
        · exact Or.inl (Fin.ext (by dsimp [a, b] at h2 ⊢; omega)))
  have habc : ({a, b, c} : Finset (Fin m)) = insert a {b, c} := rfl
  have hnot1 : a ∉ ({b, c} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b, c]; omega
  have hbc : b ≠ c := by simp [Fin.ext_iff, b, c]
  rw [habc, Finset.sum_insert hnot1, Finset.sum_pair hbc, ← Nat.add_assoc] at hle
  exact hle

/-- Both pairs of boundary columns (`0, 1` and `m - 2, m - 1`) of $P_n \boxtimes P_m$
($n \in \{2, 3\}$, $m \ge 2$) have combined weight at least `3` under any RDRD-function `f`. -/
theorem strongProdColWeight_ends_ge_three {n m : ℕ} (hn : n = 2 ∨ n = 3) (hm : 2 ≤ m)
    {f : Fin n × Fin m → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      (SimpleGraph.pathGraph n ⊠ SimpleGraph.pathGraph m) f) :
    3 ≤ strongProdColWeight f ⟨0, by omega⟩ + strongProdColWeight f ⟨1, by omega⟩ ∧
      3 ≤ strongProdColWeight f ⟨m - 2, by omega⟩ + strongProdColWeight f ⟨m - 1, by omega⟩ := by
  constructor
  · let c0 : Fin m := ⟨0, by omega⟩
    let c1 : Fin m := ⟨1, by omega⟩
    have hle := three_le_sum_strongProdColWeight_of_closedNeighbor_subset
      (by omega) hf.1 c0 {c0, c1} (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx with rfl | hadj
        · exact Or.inl rfl
        · rw [SimpleGraph.pathGraph_adj] at hadj
          rcases hadj with h1 | h2
          · exact Or.inr (Fin.ext (by dsimp [c0, c1] at h1 ⊢; omega))
          · dsimp [c0] at h2; omega)
    rwa [Finset.sum_pair (by simp [Fin.ext_iff, c0, c1])] at hle
  · let cm2 : Fin m := ⟨m - 2, by omega⟩
    let cm1 : Fin m := ⟨m - 1, by omega⟩
    have hle := three_le_sum_strongProdColWeight_of_closedNeighbor_subset
      (by omega) hf.1 cm1 {cm2, cm1} (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx with rfl | hadj
        · exact Or.inr rfl
        · rw [SimpleGraph.pathGraph_adj] at hadj
          have hxlt := x.2
          rcases hadj with h1 | h2
          · dsimp [cm1] at h1; omega
          · exact Or.inl (Fin.ext (by dsimp [cm2, cm1] at h2 ⊢; omega)))
    rwa [Finset.sum_pair (by simp [Fin.ext_iff, cm2, cm1]; omega)] at hle

private lemma isRestrainedDoubleRomanDominating_pathStrongProd_rowOne {n m : ℕ}
    (hn : n = 2 ∨ n = 3) (hm : 2 ≤ m) (S : Finset (Fin m))
    (hdom : ∀ j : Fin m, ∃ c ∈ S, j = c ∨ (SimpleGraph.pathGraph m).Adj j c) :
    IsRestrainedDoubleRomanDominating
      (SimpleGraph.pathGraph n ⊠ SimpleGraph.pathGraph m)
      (fun p ↦ if p.1.1 = 1 ∧ p.2 ∈ S then 3 else 0) := by
  let f : Fin n × Fin m → ℕ := fun p ↦ if p.1.1 = 1 ∧ p.2 ∈ S then 3 else 0
  have hn2 : 2 ≤ n := by omega
  refine ⟨⟨fun p ↦ by dsimp [f]; split_ifs <;> decide, fun ⟨i, j⟩ hp0 ↦ ?_,
    fun p hp1 ↦ by dsimp [f] at hp1; split_ifs at hp1; omega⟩, fun ⟨i, j⟩ hp0 ↦ ?_⟩
  · obtain ⟨c, hcS, hcrel⟩ := hdom j
    let r1 : Fin n := ⟨1, by omega⟩
    have hne : (i, j) ≠ (r1, c) := by
      intro heq
      have hi1 : i.1 = 1 := by simpa [r1] using congrArg (fun p : Fin n × Fin m ↦ p.1.1) heq
      have hjc : j = c := congrArg Prod.snd heq
      subst hjc
      simp [hi1, hcS] at hp0
    have hirel : i = r1 ∨ (SimpleGraph.pathGraph n).Adj i r1 := by
      rcases hn with rfl | rfl
      · have hi_lt := i.2
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1
        · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [r1]; omega)))
        · exact Or.inl (Fin.ext hi1)
      · have hi_lt := i.2
        rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with hi0 | hi1 | hi2
        · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [r1]; omega)))
        · exact Or.inl (Fin.ext hi1)
        · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [r1]; omega)))
    exact Or.inr ⟨(r1, c), ⟨hne, hirel, hcrel⟩, by simp [r1, hcS]⟩
  · have hex_adj : ∃ j' : Fin m, (SimpleGraph.pathGraph m).Adj j j' := by
      by_cases hj0 : j.1 = 0
      · exact ⟨⟨1, by omega⟩, SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp; omega))⟩
      · exact ⟨⟨j.1 - 1, by omega⟩, SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
    obtain ⟨j', hadjj⟩ := hex_adj
    by_cases hi1 : i.1 = 1
    · let r0 : Fin n := ⟨0, by omega⟩
      have hadji : (SimpleGraph.pathGraph n).Adj i r0 :=
        SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [r0]; omega))
      exact ⟨(r0, j'),
        ⟨fun h ↦ (SimpleGraph.pathGraph m).ne_of_adj hadjj (congrArg Prod.snd h),
          Or.inr hadji, Or.inr hadjj⟩,
        by simp [r0]⟩
    · exact ⟨(i, j'),
        ⟨fun h ↦ (SimpleGraph.pathGraph m).ne_of_adj hadjj (congrArg Prod.snd h),
          Or.inl rfl, Or.inr hadjj⟩,
        by simp [hi1]⟩

private lemma drdWeight_rowOne {n m : ℕ} (hn : 2 ≤ n) (S : Finset (Fin m)) :
    drdWeight (fun p : Fin n × Fin m ↦ if p.1.1 = 1 ∧ p.2 ∈ S then 3 else 0) = 3 * S.card := by
  let r1 : Fin n := ⟨1, by omega⟩
  have hiff : ∀ p : Fin n × Fin m, (p.1.1 = 1 ∧ p.2 ∈ S) ↔ p ∈ ({r1} : Finset (Fin n)) ×ˢ S := by
    intro ⟨i, j⟩
    rw [Finset.mem_product, Finset.mem_singleton]
    refine ⟨fun ⟨hi, hj⟩ ↦ ⟨Fin.ext hi, hj⟩, fun ⟨hi, hj⟩ ↦ ⟨by rw [hi], hj⟩⟩
  simp_rw [drdWeight_def, hiff]
  rw [← Finset.sum_filter]
  have hflt : (Finset.univ : Finset (Fin n × Fin m)).filter
      (fun p ↦ p ∈ ({r1} : Finset (Fin n)) ×ˢ S) = ({r1} : Finset (Fin n)) ×ˢ S := by
    ext p; simp
  rw [hflt, Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_singleton, one_mul,
    Nat.mul_comm]

/-- Exact restrained double Roman domination number of $P_n \boxtimes P_m$ for $n \in \{2, 3\}$ and
$m \ge 2$:
$\gamma_{rdR}(P_n \boxtimes P_m) = m$ if $m \equiv 0 \pmod{3}$, $m + 2$ if $m \equiv 1 \pmod{3}$,
and $m + 1$ if $m \equiv 2 \pmod{3}$. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_strongProd {n m : ℕ}
    (hn : n = 2 ∨ n = 3) (hm : 2 ≤ m) :
    restrainedDoubleRomanDominationNumber
      (SimpleGraph.pathGraph n ⊠ SimpleGraph.pathGraph m) =
      if m % 3 = 0 then m else if m % 3 = 1 then m + 2 else m + 1 := by
  have hn2 : 2 ≤ n := by omega
  apply le_antisymm
  · split_ifs with hm0 hm1
    · let S : Finset (Fin m) := Finset.univ.filter fun c ↦ c.1 % 3 = 1
      have hdom : ∀ j : Fin m, ∃ c ∈ S, j = c ∨ (SimpleGraph.pathGraph m).Adj j c := by
        intro j
        have hj_lt := j.2
        let c : Fin m := ⟨3 * (j.1 / 3) + 1, by omega⟩
        refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, by dsimp [c]; omega⟩, ?_⟩
        rcases (by omega : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2) with hr0 | hr1 | hr2
        · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [c]; omega)))
        · exact Or.inl (Fin.ext (by dsimp [c]; omega))
        · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [c]; omega)))
      have hf := isRestrainedDoubleRomanDominating_pathStrongProd_rowOne hn hm S hdom
      have hcardS : 3 * S.card = m := by
        let emb : Fin (m / 3) ↪ Fin m :=
          ⟨fun k ↦ ⟨3 * k.1 + 1, by have := k.2; omega⟩,
            fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
        have hSeq : S = Finset.univ.map emb := by
          ext c
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          refine ⟨fun hc ↦ ⟨⟨c.1 / 3, by have := c.2; omega⟩, ?_⟩, ?_⟩
          · apply Fin.ext; change 3 * (c.1 / 3) + 1 = c.1; omega
          · rintro ⟨k, rfl⟩; change (3 * k.1 + 1) % 3 = 1; omega
        rw [hSeq, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
      exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
        hf).trans_eq ((drdWeight_rowOne hn2 S).trans hcardS)
    · have hm4 : 4 ≤ m := by omega
      let S₀ : Finset (Fin m) := Finset.univ.filter fun c ↦ c.1 < m - 2 ∧ c.1 % 3 = 1
      let cm2 : Fin m := ⟨m - 2, by omega⟩
      let S : Finset (Fin m) := insert cm2 S₀
      have hdom : ∀ j : Fin m, ∃ c ∈ S, j = c ∨ (SimpleGraph.pathGraph m).Adj j c := by
        intro j
        have hj_lt := j.2
        by_cases hj_end : j.1 < m - 2
        · let c : Fin m := ⟨3 * (j.1 / 3) + 1, by omega⟩
          have hcS : c ∈ S := Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by dsimp [c]; omega⟩)
          refine ⟨c, hcS, ?_⟩
          rcases (by omega : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2) with hr0 | hr1 | hr2
          · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [c]; omega)))
          · exact Or.inl (Fin.ext (by dsimp [c]; omega))
          · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [c]; omega)))
        · refine ⟨cm2, Finset.mem_insert_self cm2 S₀, ?_⟩
          rcases (by omega : j.1 = m - 2 ∨ j.1 = m - 1) with hjeq | hjlast
          · exact Or.inl (Fin.ext hjeq)
          · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [cm2]; omega)))
      have hf := isRestrainedDoubleRomanDominating_pathStrongProd_rowOne hn hm S hdom
      have hnotMem : cm2 ∉ S₀ := by simp [S₀, cm2]
      have hcardS₀ : S₀.card = (m - 1) / 3 := by
        let emb : Fin ((m - 1) / 3) ↪ Fin m :=
          ⟨fun k ↦ ⟨3 * k.1 + 1, by have := k.2; omega⟩,
            fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
        have hSeq : S₀ = Finset.univ.map emb := by
          ext c
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          refine ⟨fun ⟨hc1, hc2⟩ ↦ ⟨⟨c.1 / 3, by omega⟩, ?_⟩, ?_⟩
          · apply Fin.ext; change 3 * (c.1 / 3) + 1 = c.1; omega
          · rintro ⟨k, rfl⟩; have := k.2
            change 3 * k.1 + 1 < m - 2 ∧ (3 * k.1 + 1) % 3 = 1; omega
        rw [hSeq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hcardS : 3 * S.card = m + 2 := by
        rw [Finset.card_insert_of_notMem hnotMem, hcardS₀]; omega
      exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
        hf).trans_eq ((drdWeight_rowOne hn2 S).trans hcardS)
    · have hm2_mod : m % 3 = 2 := by omega
      let S₀ : Finset (Fin m) := Finset.univ.filter fun c ↦ c.1 < m - 2 ∧ c.1 % 3 = 1
      let cm2 : Fin m := ⟨m - 2, by omega⟩
      let S : Finset (Fin m) := insert cm2 S₀
      have hdom : ∀ j : Fin m, ∃ c ∈ S, j = c ∨ (SimpleGraph.pathGraph m).Adj j c := by
        intro j
        have hj_lt := j.2
        by_cases hj_end : j.1 < m - 2
        · let c : Fin m := ⟨3 * (j.1 / 3) + 1, by omega⟩
          have hcS : c ∈ S := Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by dsimp [c]; omega⟩)
          refine ⟨c, hcS, ?_⟩
          rcases (by omega : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2) with hr0 | hr1 | hr2
          · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [c]; omega)))
          · exact Or.inl (Fin.ext (by dsimp [c]; omega))
          · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [c]; omega)))
        · refine ⟨cm2, Finset.mem_insert_self cm2 S₀, ?_⟩
          rcases (by omega : j.1 = m - 2 ∨ j.1 = m - 1) with hjeq | hjlast
          · exact Or.inl (Fin.ext hjeq)
          · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [cm2]; omega)))
      have hf := isRestrainedDoubleRomanDominating_pathStrongProd_rowOne hn hm S hdom
      have hnotMem : cm2 ∉ S₀ := by simp [S₀, cm2]
      have hcardS₀ : S₀.card = m / 3 := by
        let emb : Fin (m / 3) ↪ Fin m :=
          ⟨fun k ↦ ⟨3 * k.1 + 1, by have := k.2; omega⟩,
            fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
        have hSeq : S₀ = Finset.univ.map emb := by
          ext c
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          refine ⟨fun ⟨hc1, hc2⟩ ↦ ⟨⟨c.1 / 3, by omega⟩, ?_⟩, ?_⟩
          · apply Fin.ext; change 3 * (c.1 / 3) + 1 = c.1; omega
          · rintro ⟨k, rfl⟩; have := k.2
            change 3 * k.1 + 1 < m - 2 ∧ (3 * k.1 + 1) % 3 = 1; omega
        rw [hSeq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hcardS : 3 * S.card = m + 1 := by
        rw [Finset.card_insert_of_notMem hnotMem, hcardS₀]; omega
      exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
        hf).trans_eq ((drdWeight_rowOne hn2 S).trans hcardS)
  · rw [le_restrainedDoubleRomanDominationNumber_iff]
    intro f hf
    let g : ℕ → ℕ := fun j ↦ if h : j < m then strongProdColWeight f ⟨j, h⟩ else 0
    have hsum_g : ∑ j ∈ Finset.Ico 0 m, g j = drdWeight f := by
      have hr : Finset.Ico 0 m = Finset.range m := by ext x; simp
      rw [hr, ← sum_strongProdColWeight f]
      have hfin : (∑ j : Fin m, strongProdColWeight f j) =
          ∑ j : Fin m, g j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
      rw [hfin, Fin.sum_univ_eq_sum_range]
    have hblock : ∀ a q : ℕ, a + 3 * q ≤ m →
        3 * q ≤ ∑ j ∈ Finset.Ico a (a + 3 * q), g j := by
      intro a q hle
      induction q with
      | zero => simp
      | succ q ih =>
        have hih := ih (by omega)
        have h3 := strongProdColWeight_triple_ge_three hn hf
          (j := a + 3 * q + 1) (by omega) (by omega)
        rw [show a + 3 * (q + 1) = a + 3 * q + 1 + 1 + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
          Finset.sum_Ico_succ_top (by omega)]
        have hg0 : g (a + 3 * q) = strongProdColWeight f ⟨a + 3 * q + 1 - 1, by omega⟩ := by
          have hlt0 : a + 3 * q < m := by omega
          simp only [g, hlt0, ↓reduceDIte]
          congr 1
        have hg1 : g (a + 3 * q + 1) = strongProdColWeight f ⟨a + 3 * q + 1, by omega⟩ := by
          simp [g, show a + 3 * q + 1 < m by omega]
        have hg2 : g (a + 3 * q + 1 + 1) = strongProdColWeight f ⟨a + 3 * q + 1 + 1, by omega⟩ := by
          simp [g, show a + 3 * q + 1 + 1 < m by omega]
        rw [hg0, hg1, hg2]
        omega
    have hends := strongProdColWeight_ends_ge_three hn hm hf
    have hlend : ∑ j ∈ Finset.Ico 0 2, g j =
        strongProdColWeight f ⟨0, by omega⟩ + strongProdColWeight f ⟨1, by omega⟩ := by
      rw [show (2 : ℕ) = 0 + 1 + 1 from rfl,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
        Finset.Ico_self, Finset.sum_empty, Nat.zero_add]
      simp [g, show 0 < m by omega, show 1 < m by omega]
    rw [← hsum_g]
    split_ifs with hm0 hm1
    · have h := hblock 0 (m / 3) (by omega)
      rwa [Nat.zero_add, show 3 * (m / 3) = m by omega] at h
    · have hm4 : 4 ≤ m := by omega
      have hmid := hblock 2 ((m - 4) / 3) (by omega)
      rw [show 2 + 3 * ((m - 4) / 3) = m - 2 by omega] at hmid
      have hsplit1 : Finset.Ico 0 m = Finset.Ico 0 (m - 2) ∪ Finset.Ico (m - 2) m :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      have hdisj1 : Disjoint (Finset.Ico 0 (m - 2)) (Finset.Ico (m - 2) m) :=
        Finset.Ico_disjoint_Ico_consecutive 0 (m - 2) m
      have hsplit2 : Finset.Ico 0 (m - 2) = Finset.Ico 0 2 ∪ Finset.Ico 2 (m - 2) :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      have hdisj2 : Disjoint (Finset.Ico 0 2) (Finset.Ico 2 (m - 2)) :=
        Finset.Ico_disjoint_Ico_consecutive 0 2 (m - 2)
      rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
      have hrend : ∑ j ∈ Finset.Ico (m - 2) m, g j =
          strongProdColWeight f ⟨m - 2, by omega⟩ + strongProdColWeight f ⟨m - 1, by omega⟩ := by
        have hIco_eq : Finset.Ico (m - 2) m = {m - 2, m - 1} := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hIco_eq, Finset.sum_pair (by omega)]
        have he1 : g (m - 2) = strongProdColWeight f ⟨m - 2, by omega⟩ := by
          simp [g, show m - 2 < m by omega]
        have he2 : g (m - 1) = strongProdColWeight f ⟨m - 1, by omega⟩ := by
          simp [g, show m - 1 < m by omega]
        rw [he1, he2]
      rw [hlend, hrend]
      omega
    · have hm2_mod : m % 3 = 2 := by omega
      have hmid := hblock 2 (m / 3) (by omega)
      rw [show 2 + 3 * (m / 3) = m by omega] at hmid
      have hsplit : Finset.Ico 0 m = Finset.Ico 0 2 ∪ Finset.Ico 2 m :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      have hdisj : Disjoint (Finset.Ico 0 2) (Finset.Ico 2 m) :=
        Finset.Ico_disjoint_Ico_consecutive 0 2 m
      rw [hsplit, Finset.sum_union hdisj, hlend]
      omega

end PathStrongProd

end Papers.arxiv_2111_04363
