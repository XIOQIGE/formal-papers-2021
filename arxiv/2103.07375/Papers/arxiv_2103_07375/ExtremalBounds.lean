module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunjeong Yi, "On the edge dimension and
   fractional edge dimension of graphs", arXiv:2103.07375, https://arxiv.org/abs/2103.07375.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07375.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Extremal Bounds and Characterizations for Fractional Metric and Edge Metric Dimension

This module formalizes the extremal lower and upper bound characterizations for $\dim_f(G)$ and
$\mathrm{edim}_f(G)$ from Section 2 of Eunjeong Yi, *On the edge dimension and fractional edge
dimension of graphs* (`arXiv:2103.07375`):

1. **Universal bounds and $|V|/2$ derangement characterization (`\label{fracdim_bounds}`)**:
   $1 \le \dim_f(G) \le |V|/2$ for connected graphs of order $n \ge 2$, with equality
   $\dim_f(G) = |V|/2$ if and only if there exists a fixed-point-free bijection $\phi : V \simeq V$
   satisfying $|R_v\{v, \phi(v)\}| = 2$ for every $v \in V$.
2. **Clique-or-coclique blowup characterization (`\label{n_2}`)**: explicit blowup graph
   `cliqueCocliqueBlowup` representing $H[\mathcal{K} \cup \overline{\mathcal{K}}]$, proving
   $\dim_f(G) = |V|/2$ if and only if $G$ is isomorphic to a blowup of a connected graph $H$ by
   cliques and cocliques each of size at least $2$.
3. **Fractional edge dimension bounds and path characterizations (`\label{edim_frac_bounds}`,
   `\label{dim_frac_1}`, `\label{edim_frac_1}`)**: $1 \le \mathrm{edim}_f(G) \le |V|/2$ ($n \ge 3$),
   $\dim_f(G) = 1 \iff G \simeq_g P_n$ ($n \ge 2$), and
   $\mathrm{edim}_f(G) = 1 \iff G \simeq_g P_n$ ($n \ge 3$).
4. **Upper-bound implication and unbounded $\mathrm{edim}_f / \dim_f$ separation
   (`\label{edim_frac_n2}`, Figure 6)**: $\dim_f(G) = |V|/2 \implies \mathrm{edim}_f(G) = |V|/2$
   for connected graphs of order $n \ge 3$, while Zubrilina's graph family `zubrilinaGraph k` of
   order $k + 2^k$ ($k \ge 3$) satisfies $\dim(G_k) = \dim_f(G_k) = k$ and
   $\mathrm{edim}_f(G_k) = (k + 2^k)/2 = |V(G_k)|/2 > \dim_f(G_k)$ with arbitrarily large ratio.

## Main declarations

* `Papers.«arxiv-2103.07375».fracdim_bounds`,
  `Papers.«arxiv-2103.07375».fracdim_eq_half_card_iff_exists_derangement`.
* `Papers.«arxiv-2103.07375».cliqueCocliqueBlowup`,
  `Papers.«arxiv-2103.07375».fracdim_eq_half_card_iff_cliqueCocliqueBlowup`.
* `Papers.«arxiv-2103.07375».edim_frac_bounds`,
  `Papers.«arxiv-2103.07375».dim_frac_eq_one_iff_iso_pathGraph`,
  `Papers.«arxiv-2103.07375».edim_frac_eq_one_iff_iso_pathGraph`.
* `Papers.«arxiv-2103.07375».edim_frac_eq_half_card_of_dim_frac_eq_half_card`,
  `Papers.«arxiv-2103.07375».zubrilinaGraph`,
  `Papers.«arxiv-2103.07375».zubrilinaGraph_metricDim_eq`,
  `Papers.«arxiv-2103.07375».zubrilinaGraph_fractionalMetricDim_eq`,
  `Papers.«arxiv-2103.07375».zubrilinaGraph_fractionalEdgeMetricDim_eq`,
  `Papers.«arxiv-2103.07375».exists_edim_frac_eq_half_card_and_ratio_gt`.

## Source correspondence

* Section 2 (`main.tex:346-355`, `\label{fracdim_bounds}`, `\label{n_2}`): `fracdim_bounds`,
  `fracdim_eq_half_card_iff_exists_derangement`, `cliqueCocliqueBlowup`,
  `fracdim_eq_half_card_iff_cliqueCocliqueBlowup`.
* Section 2 (`main.tex:595-628`, `\label{edim_frac_bounds}`, `\label{dim_frac_1}`,
  `\label{edim_frac_1}`): `edim_frac_bounds`, `dim_frac_eq_one_iff_iso_pathGraph`,
  `edim_frac_eq_one_iff_iso_pathGraph`.
* Section 2 (`main.tex:632-707`, `\label{edim_frac_n2}`, `\label{fig_edim_big}`):
  `edim_frac_eq_half_card_of_dim_frac_eq_half_card`, `zubrilinaGraph`,
  `zubrilinaGraph_metricDim_eq`, `zubrilinaGraph_fractionalMetricDim_eq`,
  `zubrilinaGraph_fractionalEdgeMetricDim_eq`, `exists_edim_frac_eq_half_card_and_ratio_gt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

universe u

/-! ### 1. Characterizations of $\dim_f(G) = |V(G)|/2$ -/

section HalfOrderCharacterizations

variable {V : Type u}

private lemma adj_iff_edist_eq_one {G : SimpleGraph V} {u v : V} :
    G.Adj u v ↔ G.edist u v = 1 := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ ?_⟩
  · simpa using G.edist_le h.toWalk
  · have hpos : 0 < G.edist u v := G.edist_pos_of_ne h.ne
    have htop : G.edist u v ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (by simpa using G.edist_le h.toWalk) (ENat.natCast_lt_top 1))
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn] at hpos ⊢
    have hn_pos : 0 < n := Nat.cast_pos.mp hpos
    exact Nat.cast_le.mpr (by omega : 1 ≤ n)
  · have hne : u ≠ v := fun heq ↦ by subst heq; simp at h
    by_contra hnot
    have h2 : (2 : ℕ∞) ≤ G.edist u v := by
      rw [SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨p, rfl⟩
      cases p with
      | nil => exact (hne rfl).elim
      | cons ha p1 =>
        cases p1 with
        | nil => exact (hnot ha).elim
        | cons _ p2 =>
          exact (Nat.cast_le (α := ℕ∞)).mpr (by simp : 2 ≤ p2.length + 1 + 1)
    rw [h] at h2
    exact absurd h2 (by decide)

private lemma left_mem_vertexResolvingFinset {G : SimpleGraph V} [Fintype V]
    {x y : V} (hxy : x ≠ y) : x ∈ G.vertexResolvingFinset x y := by
  classical
  rw [G.mem_vertexResolvingFinset_iff, edist_self]
  exact (G.edist_pos_of_ne hxy).ne

private lemma right_mem_vertexResolvingFinset {G : SimpleGraph V} [Fintype V]
    {x y : V} (hxy : x ≠ y) : y ∈ G.vertexResolvingFinset x y := by
  classical
  rw [G.mem_vertexResolvingFinset_iff, edist_self]
  exact (G.edist_pos_of_ne hxy.symm).ne.symm

private lemma card_vertexResolvingFinset_eq_two_iff_isTwin [Fintype V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) :
    (G.vertexResolvingFinset x y).card = 2 ↔ G.IsTwin x y := by
  classical
  refine ⟨fun hcard ↦ ?_, fun ht ↦ ?_⟩
  · have hsub : ({x, y} : Finset V) ⊆ G.vertexResolvingFinset x y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hz_eq | hzy
      · rw [hz_eq]
        exact left_mem_vertexResolvingFinset hxy
      · rw [Finset.mem_singleton.mp hzy]
        exact right_mem_vertexResolvingFinset hxy
    have heq : G.vertexResolvingFinset x y = {x, y} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hxy])).symm
    refine (G.isTwin_iff_forall_adj_of_ne x y).mpr ⟨hxy, fun w hwx hwy ↦ ?_⟩
    have hw_not : w ∉ G.vertexResolvingFinset x y := by simp [heq, hwx, hwy]
    rw [G.mem_vertexResolvingFinset_iff, not_ne_iff] at hw_not
    rw [G.adj_comm x w, G.adj_comm y w, adj_iff_edist_eq_one, adj_iff_edist_eq_one, hw_not]
  · rw [vertexResolvingFinset_eq_pair_of_isTwin ht, Finset.card_pair ht.ne]

private lemma fractionalMetricDim_le_sub_one_div_two_of_not_isTwinVertex [Fintype V]
    {G : SimpleGraph V} {v₀ : V} (hnot : ¬ G.IsTwinVertex v₀) :
    G.fractionalMetricDim ≤ ((Fintype.card V : ℝ) - 1) / 2 := by
  classical
  let g : V → ℝ := fun u ↦ if u = v₀ then 0 else 1 / 2
  have hg : G.IsResolvingFun g := by
    refine ⟨fun u ↦ by dsimp [g]; split_ifs <;> norm_num, fun x y hxy ↦ ?_⟩
    by_cases hx : x = v₀
    · subst x
      have hnot_tw : ¬ G.IsTwin v₀ y := fun h ↦ hnot ⟨y, h⟩
      have hge2 := G.two_le_card_vertexResolvingFinset_of_ne hxy
      have hne2 : (G.vertexResolvingFinset v₀ y).card ≠ 2 :=
        mt (card_vertexResolvingFinset_eq_two_iff_isTwin hxy).mp hnot_tw
      have hge3 : 3 ≤ (G.vertexResolvingFinset v₀ y).card := by omega
      have hv0_mem : v₀ ∈ G.vertexResolvingFinset v₀ y := left_mem_vertexResolvingFinset hxy
      have herase_card : 2 ≤ ((G.vertexResolvingFinset v₀ y).erase v₀).card := by
        have hc := Finset.card_erase_add_one hv0_mem; omega
      have hsum_erase : ∑ z ∈ G.vertexResolvingFinset v₀ y, g z =
          ∑ _z ∈ (G.vertexResolvingFinset v₀ y).erase v₀, (1 / 2 : ℝ) := by
        rw [← Finset.add_sum_erase _ _ hv0_mem]
        have hg0 : g v₀ = 0 := by simp [g]
        rw [hg0, zero_add]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        simp [g, Finset.ne_of_mem_erase hz]
      rw [hsum_erase, Finset.sum_const, nsmul_eq_mul]
      have hR : (2 : ℝ) ≤ (((G.vertexResolvingFinset v₀ y).erase v₀).card : ℝ) := by
        exact_mod_cast herase_card
      linarith
    · by_cases hy : y = v₀
      · subst y
        have hnot_tw : ¬ G.IsTwin v₀ x := fun h ↦ hnot ⟨x, h⟩
        have hge2 := G.two_le_card_vertexResolvingFinset_of_ne hxy.symm
        have hne2 : (G.vertexResolvingFinset v₀ x).card ≠ 2 :=
          mt (card_vertexResolvingFinset_eq_two_iff_isTwin hxy.symm).mp hnot_tw
        have hge3 : 3 ≤ (G.vertexResolvingFinset v₀ x).card := by omega
        have hv0_mem : v₀ ∈ G.vertexResolvingFinset v₀ x :=
          left_mem_vertexResolvingFinset hxy.symm
        have herase_card : 2 ≤ ((G.vertexResolvingFinset v₀ x).erase v₀).card := by
          have hc := Finset.card_erase_add_one hv0_mem; omega
        rw [G.vertexResolvingFinset_comm x v₀]
        have hsum_erase : ∑ z ∈ G.vertexResolvingFinset v₀ x, g z =
            ∑ _z ∈ (G.vertexResolvingFinset v₀ x).erase v₀, (1 / 2 : ℝ) := by
          rw [← Finset.add_sum_erase _ _ hv0_mem]
          have hg0 : g v₀ = 0 := by simp [g]
          rw [hg0, zero_add]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          simp [g, Finset.ne_of_mem_erase hz]
        rw [hsum_erase, Finset.sum_const, nsmul_eq_mul]
        have hR : (2 : ℝ) ≤ (((G.vertexResolvingFinset v₀ x).erase v₀).card : ℝ) := by
          exact_mod_cast herase_card
        linarith
      · have hsub : ({x, y} : Finset V) ⊆ G.vertexResolvingFinset x y := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hz_eq | hzy
          · rw [hz_eq]
            exact left_mem_vertexResolvingFinset hxy
          · rw [Finset.mem_singleton.mp hzy]
            exact right_mem_vertexResolvingFinset hxy
        calc (1 : ℝ) = g x + g y := by simp [g, hx, hy]; norm_num
          _ = ∑ z ∈ ({x, y} : Finset V), g z := (Finset.sum_pair hxy).symm
          _ ≤ ∑ z ∈ G.vertexResolvingFinset x y, g z :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ by
                dsimp [g]; split_ifs <;> norm_num
  refine (G.fractionalMetricDim_le_sum hg).trans_eq ?_
  have hsum : ∑ u : V, g u = ∑ _u ∈ Finset.univ.erase v₀, (1 / 2 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    have hg0 : g v₀ = 0 := by simp [g]
    rw [hg0, zero_add]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [g, Finset.ne_of_mem_erase hu]
  have hc : (Finset.univ.erase v₀).card + 1 = Fintype.card V :=
    Finset.card_erase_add_one (Finset.mem_univ v₀)
  have hcR : ((Finset.univ.erase v₀).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have : ((Finset.univ.erase v₀).card : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hc
    linarith
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcR]
  ring

private def finShiftEquiv {n : ℕ} (hn : 2 ≤ n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext; dsimp
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      have heq : i.1 + 1 + (n - 1) = n + i.1 := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
    · have hi : i.1 + 1 = n := by omega
      have hn1 : n - 1 < n := by omega
      rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hn1]
      omega
  right_inv i := by
    ext; dsimp
    by_cases hi0 : i.1 = 0
    · have hn1 : n - 1 < n := by omega
      rw [hi0, zero_add, Nat.mod_eq_of_lt hn1]
      have heq : n - 1 + 1 = n := by omega
      rw [heq, Nat.mod_self]
    · have heq1 : i.1 + (n - 1) = n + (i.1 - 1) := by omega
      have hilt : i.1 - 1 < n := by omega
      rw [heq1, Nat.add_mod_left, Nat.mod_eq_of_lt hilt]
      have heq2 : i.1 - 1 + 1 = i.1 := by omega
      rw [heq2, Nat.mod_eq_of_lt i.2]

private lemma finShiftEquiv_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    finShiftEquiv hn i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [finShiftEquiv] at hv
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hi : i.1 + 1 = n := by omega
    rw [hi, Nat.mod_self] at hv; omega

private lemma exists_derangement_isTwin_of_forall_isTwinVertex [Finite V] {G : SimpleGraph V}
    (htw : ∀ v : V, G.IsTwinVertex v) :
    ∃ ϕ : V ≃ V, ∀ v : V, G.IsTwin v (ϕ v) := by
  classical
  cases nonempty_fintype V
  let proj : V → Quotient G.twinSetoid := Quotient.mk G.twinSetoid
  have hcard_fiber : ∀ q : Quotient G.twinSetoid, 2 ≤ Fintype.card {v : V // proj v = q} := by
    intro q
    refine Quotient.inductionOn q fun u ↦ ?_
    obtain ⟨w, huw⟩ := htw u
    have hproj : proj w = proj u := Quotient.sound (Or.inr huw.symm)
    let a : {v : V // proj v = proj u} := ⟨u, rfl⟩
    let b : {v : V // proj v = proj u} := ⟨w, hproj⟩
    have hab : a ≠ b := fun h ↦ huw.ne (congrArg Subtype.val h)
    exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  let fiberPerm : ∀ q : Quotient G.twinSetoid, {v : V // proj v = q} ≃ {v : V // proj v = q} :=
    fun q ↦
      let e := Fintype.equivFin {v : V // proj v = q}
      e.trans ((finShiftEquiv (hcard_fiber q)).trans e.symm)
  let se := Equiv.sigmaFiberEquiv proj
  let ϕ : V ≃ V := se.symm.trans ((Equiv.sigmaCongrRight fiberPerm).trans se)
  refine ⟨ϕ, fun v ↦ ?_⟩
  have hϕ_proj : proj (ϕ v) = proj v := by
    dsimp [ϕ, se]
    exact ((fiberPerm (proj v)) ⟨v, rfl⟩).2
  have hϕ_ne : ϕ v ≠ v := by
    intro heq
    have hsub : fiberPerm (proj v) ⟨v, rfl⟩ = ⟨v, rfl⟩ := by
      apply Subtype.ext
      exact heq
    dsimp [fiberPerm] at hsub
    let e := Fintype.equivFin {u : V // proj u = proj v}
    change e.symm (finShiftEquiv (hcard_fiber (proj v)) (e ⟨v, rfl⟩)) = ⟨v, rfl⟩ at hsub
    have hshift : finShiftEquiv (hcard_fiber (proj v)) (e ⟨v, rfl⟩) = e ⟨v, rfl⟩ := by
      simpa using congrArg e hsub
    exact finShiftEquiv_ne (hcard_fiber (proj v)) (e ⟨v, rfl⟩) hshift
  have hrel : G.twinSetoid.r v (ϕ v) := Quotient.exact hϕ_proj.symm
  rcases (G.twinSetoid_iff v (ϕ v)).mp hrel with hEq | ht
  · exact (hϕ_ne hEq.symm).elim
  · exact ht

/-- Universal lower and upper bounds on $\dim_f(G)$ for any finite graph of order at least $2$:
$1 \le \dim_f(G) \le |V(G)|/2$. -/
theorem fracdim_bounds [Fintype V] (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ G.fractionalMetricDim ∧ G.fractionalMetricDim ≤ (Fintype.card V : ℝ) / 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨G.one_le_fractionalMetricDim_of_nontrivial, G.fractionalMetricDim_le_half_card⟩

/-- Derangement characterization of $\dim_f(G) = |V(G)|/2$: for any finite graph $G$ of order
$n \ge 2$, $\dim_f(G) = n/2$ if and only if there exists a fixed-point-free bijection
$\phi : V \simeq V$ satisfying $|R_v\{v, \phi(v)\}| = 2$ for every $v \in V$. -/
theorem fracdim_eq_half_card_iff_exists_derangement [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    G.fractionalMetricDim = (Fintype.card V : ℝ) / 2 ↔
      ∃ ϕ : V ≃ V, (∀ v : V, ϕ v ≠ v) ∧ ∀ v : V, (G.vertexResolvingFinset v (ϕ v)).card = 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun heq ↦ ?_, fun ⟨ϕ, hne, hcard2⟩ ↦ ?_⟩
  · have htw : ∀ v : V, G.IsTwinVertex v := by
      intro v
      by_contra hnot
      have hle := fractionalMetricDim_le_sub_one_div_two_of_not_isTwinVertex hnot
      linarith
    obtain ⟨ϕ, hϕ⟩ := exists_derangement_isTwin_of_forall_isTwinVertex htw
    exact ⟨ϕ, fun v ↦ (hϕ v).ne.symm,
      fun v ↦ (card_vertexResolvingFinset_eq_two_iff_isTwin (hϕ v).ne).mpr (hϕ v)⟩
  · apply le_antisymm G.fractionalMetricDim_le_half_card
    refine G.le_fractionalMetricDim_of_forall fun g hg ↦ ?_
    have hpair : ∀ v : V, 1 ≤ g v + g (ϕ v) := fun v ↦
      hg.one_le_add_of_isTwin
        ((card_vertexResolvingFinset_eq_two_iff_isTwin (hne v).symm).mp (hcard2 v))
    have hsum : (Fintype.card V : ℝ) ≤ ∑ v : V, (g v + g (ϕ v)) := by
      calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
        _ ≤ ∑ v : V, (g v + g (ϕ v)) := Finset.sum_le_sum fun v _ ↦ hpair v
    have hcomp : ∑ v : V, g (ϕ v) = ∑ v : V, g v := Equiv.sum_comp ϕ g
    rw [Finset.sum_add_distrib, hcomp] at hsum
    linarith

/-- Given a base graph `H : SimpleGraph U`, fiber vertex types `W : U → Type u`, and a boolean
indicator `isCliqueFiber : U → Bool` selecting $K_{|W(u)|}$ (`true`) or $\overline{K}_{|W(u)|}$
(`false`) on each fiber, `cliqueCocliqueBlowup H W isCliqueFiber` is the graph in
$H[\mathcal{K} \cup \overline{\mathcal{K}}]$ obtained by replacing each $u \in U$ with $W(u)$. -/
def cliqueCocliqueBlowup {U : Type u} (H : SimpleGraph U) (W : U → Type u)
    (isCliqueFiber : U → Bool) : SimpleGraph (Σ u : U, W u) where
  Adj a b := (a.1 ≠ b.1 ∧ H.Adj a.1 b.1) ∨ (a.1 = b.1 ∧ a ≠ b ∧ isCliqueFiber a.1 = true)
  symm := ⟨fun a b h ↦ by
    rcases h with ⟨hne, hadj⟩ | ⟨heq, hne, hcl⟩
    · exact Or.inl ⟨hne.symm, hadj.symm⟩
    · exact Or.inr ⟨heq.symm, hne.symm, heq ▸ hcl⟩⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨hne, _⟩ | ⟨_, hne, _⟩ <;> exact hne rfl⟩

/-- Blowup characterization of $\dim_f(G) = |V(G)|/2$: for any finite connected graph $G$ of order
at least $2$, $\dim_f(G) = |V(G)|/2$ if and only if $G$ is isomorphic to a clique-or-coclique
blowup `cliqueCocliqueBlowup H W isCliqueFiber` of some finite connected graph $H$ with every fiber
having cardinality at least $2$. -/
theorem fracdim_eq_half_card_iff_cliqueCocliqueBlowup [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.fractionalMetricDim = (Fintype.card V : ℝ) / 2 ↔
      ∃ (U : Type u) (_ : Fintype U) (H : SimpleGraph U) (W : U → Type u) (_ : ∀ u, Fintype (W u))
        (isCliqueFiber : U → Bool), H.Connected ∧ (∀ u : U, 2 ≤ Fintype.card (W u)) ∧
          Nonempty (G ≃g cliqueCocliqueBlowup H W isCliqueFiber) := by
  classical
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨ϕ, hne, hcard2⟩ :=
      (fracdim_eq_half_card_iff_exists_derangement G hcard).mp heq
    have htw : ∀ v : V, G.IsTwinVertex v := fun v ↦
      ⟨ϕ v, (card_vertexResolvingFinset_eq_two_iff_isTwin (hne v).symm).mp (hcard2 v)⟩
    let U := Quotient G.twinSetoid
    let proj : V → U := Quotient.mk G.twinSetoid
    have adj_well_def : ∀ (a₁ b₁ a₂ b₂ : V),
        G.twinSetoid.r a₁ a₂ → G.twinSetoid.r b₁ b₂ →
        ((¬ G.twinSetoid.r a₁ b₁ ∧ G.Adj a₁ b₁) ↔ (¬ G.twinSetoid.r a₂ b₂ ∧ G.Adj a₂ b₂)) := by
      have step_left : ∀ {x x' y : V}, G.twinSetoid.r x x' → ¬ G.twinSetoid.r x y →
          (G.Adj x y ↔ G.Adj x' y) := by
        intro x x' y hxx' hnot
        rcases (G.twinSetoid_iff x x').mp hxx' with rfl | htw_xx'
        · exact Iff.rfl
        · have hyx : y ≠ x := fun h ↦ hnot (h ▸ G.twinSetoid.refl x)
          have hyx' : y ≠ x' := fun h ↦ hnot (h ▸ hxx')
          exact ((G.isTwin_iff_forall_adj_of_ne x x').mp htw_xx').2 y hyx hyx'
      intro a₁ b₁ a₂ b₂ ha hb
      have hnot_iff : ¬ G.twinSetoid.r a₁ b₁ ↔ ¬ G.twinSetoid.r a₂ b₂ :=
        ⟨fun h1 h2 ↦
          h1 (G.twinSetoid.trans ha (G.twinSetoid.trans h2 (G.twinSetoid.symm hb))),
         fun h2 h1 ↦
          h2 (G.twinSetoid.trans (G.twinSetoid.symm ha) (G.twinSetoid.trans h1 hb))⟩
      refine ⟨fun ⟨hn1, hadj1⟩ ↦ ⟨hnot_iff.mp hn1, ?_⟩,
        fun ⟨hn2, hadj2⟩ ↦ ⟨hnot_iff.mpr hn2, ?_⟩⟩
      · have hadj' : G.Adj a₂ b₁ := (step_left ha hn1).mp hadj1
        have hn' : ¬ G.twinSetoid.r b₁ a₂ := fun h ↦
          (hnot_iff.mp hn1) (G.twinSetoid.trans (G.twinSetoid.symm h) hb)
        exact ((step_left hb hn').mp hadj'.symm).symm
      · have hadj' : G.Adj a₁ b₂ := (step_left (G.twinSetoid.symm ha) hn2).mp hadj2
        have hn' : ¬ G.twinSetoid.r b₂ a₁ := fun h ↦
          (hnot_iff.mpr hn2) (G.twinSetoid.trans (G.twinSetoid.symm h) (G.twinSetoid.symm hb))
        exact ((step_left (G.twinSetoid.symm hb) hn').mp hadj'.symm).symm
    let H : SimpleGraph U :=
      { Adj := Quotient.lift₂ (fun a b ↦ ¬ G.twinSetoid.r a b ∧ G.Adj a b)
          (fun a₁ b₁ a₂ b₂ ha hb ↦ propext (adj_well_def a₁ b₁ a₂ b₂ ha hb))
        symm := ⟨Quotient.ind₂ fun a b ↦ fun ⟨hn, hadj⟩ ↦
          ⟨fun h ↦ hn (G.twinSetoid.symm h), hadj.symm⟩⟩
        loopless := ⟨Quotient.ind fun a ↦ fun ⟨hn, _⟩ ↦ hn (G.twinSetoid.refl a)⟩ }
    have hH_conn : H.Connected := by
      have : Nonempty V := hconn.nonempty
      refine { preconnected := ?_, nonempty := Nonempty.map proj ‹Nonempty V› }
      refine Quotient.ind₂ fun a b ↦ ?_
      obtain ⟨p⟩ := hconn a b
      induction p with
      | nil => exact Reachable.refl _
      | @cons u' v' _ hadj _ ih =>
        by_cases htw_step : G.twinSetoid.r u' v'
        · rw [Quotient.sound htw_step]
          exact ih
        · have hH_adj : H.Adj ⟦u'⟧ ⟦v'⟧ := ⟨htw_step, hadj⟩
          exact hH_adj.reachable.trans ih
    let W : U → Type u := fun q ↦ {v : V // proj v = q}
    have hW_card : ∀ q : U, 2 ≤ Fintype.card (W q) := by
      refine Quotient.ind fun u ↦ ?_
      obtain ⟨w, huw⟩ := htw u
      let x : W (proj u) := ⟨u, rfl⟩
      let y : W (proj u) := ⟨w, Quotient.sound (Or.inr huw.symm)⟩
      exact Fintype.one_lt_card_iff.mpr ⟨x, y, fun h ↦ huw.ne (congrArg Subtype.val h)⟩
    let isCliqueFiber : U → Bool := fun q ↦ decide (G.IsClique {v : V | proj v = q})
    let se := (Equiv.sigmaFiberEquiv proj).symm
    refine ⟨U, inferInstance, H, W, fun _ ↦ inferInstance, isCliqueFiber, hH_conn, hW_card,
      ⟨{ toEquiv := se, map_rel_iff' := ?_ }⟩⟩
    intro x y
    dsimp [cliqueCocliqueBlowup, se, Equiv.sigmaFiberEquiv, isCliqueFiber]
    refine ⟨fun h ↦ ?_, fun hxy ↦ ?_⟩
    · rcases h with ⟨hne_q, _, hadj⟩ | ⟨heq_q, hne_sig, hcl_bool⟩
      · exact hadj
      · have hxy_ne : x ≠ y := fun hEq ↦ hne_sig (by subst hEq; rfl)
        have hcl : G.IsClique {v : V | proj v = proj x} := of_decide_eq_true hcl_bool
        exact hcl rfl heq_q.symm hxy_ne
    · by_cases heq_q : proj x = proj y
      · right
        refine ⟨heq_q, fun hEq ↦ hxy.ne (congrArg (fun s : Σ q, W q ↦ s.2.1) hEq), ?_⟩
        refine decide_eq_true_iff.mpr ?_
        rcases isClique_or_isIndepSet_twinClass G x with hcl | hind
        · intro a ha b hb hab
          exact hcl (Quotient.exact ha.symm) (Quotient.exact hb.symm) hab
        · exfalso
          exact hind (G.twinSetoid.refl x) (Quotient.exact heq_q) hxy.ne hxy
      · left
        exact ⟨heq_q, fun hr ↦ heq_q (Quotient.sound hr), hxy⟩
  · rintro ⟨U, _, H, W, _, isCliqueFiber, _, hW_card, ⟨f⟩⟩
    let B := cliqueCocliqueBlowup H W isCliqueFiber
    have hB_tw : ∀ s : Σ u, W u, B.IsTwinVertex s := by
      rintro ⟨u, x⟩
      have hu_ge2 := hW_card u
      obtain ⟨x₁, x₂, hx12⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (W u))
      obtain ⟨y, hxy⟩ : ∃ y : W u, y ≠ x := by
        by_cases hx1 : x₁ = x
        · exact ⟨x₂, fun h ↦ hx12 (hx1.trans h.symm)⟩
        · exact ⟨x₁, hx1⟩
      refine ⟨⟨u, y⟩, (B.isTwin_iff_forall_adj_of_ne ⟨u, x⟩ ⟨u, y⟩).mpr
        ⟨fun hEq ↦ hxy (Sigma.mk.inj_iff.mp hEq |>.2 |> eq_of_heq).symm, fun z hzx hzy ↦ ?_⟩⟩
      rcases z with ⟨v, w⟩
      by_cases huv : u = v
      · subst huv
        have hwx : x ≠ w := fun h ↦ hzx (by subst h; rfl)
        have hwy : y ≠ w := fun h ↦ hzy (by subst h; rfl)
        have hne_xz : (⟨u, x⟩ : Σ u', W u') ≠ ⟨u, w⟩ := hzx.symm
        have hne_yz : (⟨u, y⟩ : Σ u', W u') ≠ ⟨u, w⟩ := hzy.symm
        simp [B, cliqueCocliqueBlowup, hne_xz, hne_yz]
      · simp [B, cliqueCocliqueBlowup, huv]
    obtain ⟨ϕB, hϕB⟩ := exists_derangement_isTwin_of_forall_isTwinVertex hB_tw
    have hB_eq : B.fractionalMetricDim = (Fintype.card (Σ u, W u) : ℝ) / 2 := by
      apply le_antisymm B.fractionalMetricDim_le_half_card
      refine B.le_fractionalMetricDim_of_forall fun g hg ↦ ?_
      have hsum : (Fintype.card (Σ u, W u) : ℝ) ≤ ∑ s : Σ u, W u, (g s + g (ϕB s)) := by
        calc (Fintype.card (Σ u, W u) : ℝ) = ∑ _s : Σ u, W u, (1 : ℝ) := by simp
          _ ≤ ∑ s : Σ u, W u, (g s + g (ϕB s)) :=
              Finset.sum_le_sum fun s _ ↦ hg.one_le_add_of_isTwin (hϕB s)
      rw [Finset.sum_add_distrib, Equiv.sum_comp ϕB g] at hsum
      linarith
    rw [f.fractionalMetricDim_eq, hB_eq, Fintype.card_congr f.toEquiv]

end HalfOrderCharacterizations

/-! ### 2. Lower-Bound Path Characterizations ($\dim_f(G) = 1$ and $\mathrm{edim}_f(G) = 1$) -/

section PathCharacterizations

variable {V : Type u}

/-- Universal lower and upper bounds on $\mathrm{edim}_f(G)$ for any finite connected graph of order
at least $3$: $1 \le \mathrm{edim}_f(G) \le |V(G)|/2$. -/
theorem edim_frac_bounds [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    1 ≤ G.fractionalEdgeMetricDim ∧ G.fractionalEdgeMetricDim ≤ (Fintype.card V : ℝ) / 2 :=
  ⟨hconn.one_le_fractionalEdgeMetricDim_of_three_le_card hcard,
    G.fractionalEdgeMetricDim_le_half_card⟩

private lemma iso_pathGraph_of_injective_dist [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u₀ : V} (hinj : Function.Injective (G.dist u₀)) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  let n := Fintype.card V
  have hpred : ∀ x : V, ∀ m : ℕ, G.dist u₀ x = m + 1 →
      ∃ z : V, G.Adj z x ∧ G.dist u₀ z = m := by
    intro x m hm
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ x
    have hrev : p.reverse.length = m + 1 := by simp [hp, hm]
    cases hq : p.reverse with
    | nil => rw [hq] at hrev; simp at hrev
    | cons hadj q =>
      rw [hq] at hrev
      simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hrev
      refine ⟨_, hadj.symm, le_antisymm ?_ ?_⟩
      · exact (G.dist_le q.reverse).trans_eq ((Walk.length_reverse q).trans hrev)
      · obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist u₀ _
        have hle := G.dist_le (r.append hadj.symm.toWalk)
        simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hr] at hle
        omega
  have hdown : ∀ k : ℕ, (∃ x : V, G.dist u₀ x = k) → ∀ j ≤ k, ∃ y : V, G.dist u₀ y = j := by
    intro k
    induction k with
    | zero =>
      rintro - j hj
      have rfl_j : j = 0 := by omega
      exact ⟨u₀, by simp [rfl_j]⟩
    | succ m ih =>
      rintro ⟨x, hx⟩ j hj
      obtain ⟨z, _, hz⟩ := hpred x m hx
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact ⟨x, hx⟩
      · exact ih ⟨z, hz⟩ j (by omega)
  have hlt_n : ∀ x : V, G.dist u₀ x < n := by
    intro x
    let K := G.dist u₀ x
    have hex : ∀ i : Fin (K + 1), ∃ y : V, G.dist u₀ y = i.1 :=
      fun i ↦ hdown K ⟨x, rfl⟩ i.1 (by omega)
    choose f hf using hex
    have hfinj : Function.Injective f := fun i j hij ↦ by
      ext
      rw [← hf i, ← hf j, hij]
    have hcard_le : K + 1 ≤ n := by
      simpa [n] using Fintype.card_le_of_injective f hfinj
    omega
  let d : V → Fin n := fun x ↦ ⟨G.dist u₀ x, hlt_n x⟩
  have hdinj : Function.Injective d := fun x y hxy ↦ hinj (congrArg Fin.val hxy)
  have hdbij : Function.Bijective d :=
    (Fintype.bijective_iff_injective_and_card d).mpr ⟨hdinj, by simp [n]⟩
  let e : V ≃ Fin n := Equiv.ofBijective d hdbij
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  rw [pathGraph_adj]
  change (G.dist u₀ x + 1 = G.dist u₀ y ∨ G.dist u₀ y + 1 = G.dist u₀ x) ↔ G.Adj x y
  refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
  · rcases h with hxy | hyx
    · obtain ⟨z, hzx, hz⟩ := hpred y (G.dist u₀ x) hxy.symm
      have rfl_z : z = x := hinj hz
      exact rfl_z ▸ hzx
    · obtain ⟨z, hzy, hz⟩ := hpred x (G.dist u₀ y) hyx.symm
      have rfl_z : z = y := hinj hz
      exact (rfl_z ▸ hzy).symm
  · obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist u₀ x
    obtain ⟨py, hpy⟩ := hconn.exists_walk_length_eq_dist u₀ y
    have hle1 : G.dist u₀ y ≤ G.dist u₀ x + 1 := by
      simpa [hpx] using G.dist_le (px.append hadj.toWalk)
    have hle2 : G.dist u₀ x ≤ G.dist u₀ y + 1 := by
      simpa [hpy] using G.dist_le (py.append hadj.symm.toWalk)
    have hne : G.dist u₀ x ≠ G.dist u₀ y := fun h ↦ hadj.ne (hinj h)
    omega

private lemma walk_pathGraph_range {n : ℕ} :
    ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≤ b →
      ∃ p : (pathGraph n).Walk ⟨a, ha⟩ ⟨b, hb⟩, p.length = b - a := by
  intro a b ha hb hab
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => exact ⟨Walk.nil, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (by omega) (le_add_right le_rfl)
    have hadj : (pathGraph n).Adj ⟨a + k, by omega⟩ ⟨a + (k + 1), hb⟩ :=
      pathGraph_adj.mpr (Or.inl (by dsimp; omega))
    exact ⟨p.append hadj.toWalk, by simp [hp]⟩

private lemma dist_pathGraph_zero {n : ℕ} {u : Fin n} (hu : u.1 = 0) (i : Fin n) :
    (pathGraph n).dist u i = i.1 := by
  have hn : 1 ≤ n := Nat.one_le_of_lt u.2
  have hu_eq : u = ⟨0, hn⟩ := Fin.ext hu
  subst hu_eq
  apply le_antisymm
  · obtain ⟨p, hp⟩ := walk_pathGraph_range hn i.2 (Nat.zero_le i.1)
    simpa [hp] using (pathGraph n).dist_le p
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨0, hn⟩ i
    rw [← hp]
    clear hp
    have hval : ∀ {a b : Fin n} (q : (pathGraph n).Walk a b), b.1 ≤ a.1 + q.length := by
      intro a b q
      induction q with
      | nil => simp
      | cons hadj r ihr =>
        have hstep := pathGraph_adj.mp hadj
        simp only [Walk.length_cons]
        rcases hstep with h1 | h2 <;> omega
    simpa using hval p

private def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv :=
    { toFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      invFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  map_rel_iff' := fun {i j} ↦ by
    simp only [Equiv.coe_fn_mk, pathGraph_adj]
    omega

private lemma dist_pathGraph_last {n : ℕ} {u : Fin n} (hu : u.1 = n - 1) (i : Fin n) :
    (pathGraph n).dist u i = n - 1 - i.1 := by
  have hn : 1 ≤ n := Nat.one_le_of_lt u.2
  have heq : u = pathGraphRevIso n ⟨0, hn⟩ := by
    ext; dsimp [pathGraphRevIso]; omega
  have hi : i = pathGraphRevIso n ⟨n - 1 - i.1, by omega⟩ := by
    ext; dsimp [pathGraphRevIso]; omega
  conv_lhs => rw [heq, hi]
  exact ((pathGraphRevIso n).dist_eq _ _).trans (dist_pathGraph_zero (u := ⟨0, hn⟩) rfl _)

private lemma fractionalMetricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).fractionalMetricDim = 1 := by
  have : Nontrivial (Fin n) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; decide)⟩
  apply le_antisymm _ (pathGraph n).one_le_fractionalMetricDim_of_nontrivial
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨n - 1, by omega⟩
  have hu01 : u₀ ≠ u₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
  let g : Fin n → ℝ := fun v ↦ if v = u₀ ∨ v = u₁ then 1 / 2 else 0
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hg : (pathGraph n).IsResolvingFun g := by
    refine ⟨fun v ↦ by dsimp [g]; split_ifs <;> norm_num, fun x y hxy ↦ ?_⟩
    have hsub : ({u₀, u₁} : Finset (Fin n)) ⊆ (pathGraph n).vertexResolvingFinset x y := by
      intro z hz
      rw [mem_vertexResolvingFinset_iff, ← (pathGraph n).mem_vertexResolvingSet_iff,
        hconn.mem_vertexResolvingSet_iff_dist]
      rcases Finset.mem_insert.mp hz with hz0 | hz1
      · rw [hz0, dist_pathGraph_zero (by rfl), dist_pathGraph_zero (by rfl)]
        exact Fin.val_ne_of_ne hxy
      · rw [Finset.mem_singleton.mp hz1, dist_pathGraph_last (by rfl),
          dist_pathGraph_last (by rfl)]
        intro heq
        exact hxy (Fin.ext (by omega))
    calc (1 : ℝ) = g u₀ + g u₁ := by simp [g, hu01]; norm_num
      _ = ∑ z ∈ ({u₀, u₁} : Finset (Fin n)), g z := (Finset.sum_pair hu01).symm
      _ ≤ ∑ z ∈ (pathGraph n).vertexResolvingFinset x y, g z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ by
            dsimp [g]; split_ifs <;> norm_num
  refine ((pathGraph n).fractionalMetricDim_le_sum hg).trans_eq ?_
  have hsum : ∑ v : Fin n, g v = ∑ _v ∈ ({u₀, u₁} : Finset (Fin n)), (1 / 2 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u₀, u₁} : Finset (Fin n)))]
    · exact Finset.sum_congr rfl fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv1
        · simp [g]
        · simp [g, Finset.mem_singleton.mp hv1]
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [g, hv.1, hv.2]
  rw [hsum, Finset.sum_pair hu01]
  norm_num

/-- Lower-bound characterization for $\dim_f$: for any finite connected graph $G$ of order
$n \ge 2$, $\dim_f(G) = 1$ if and only if $G$ is isomorphic to the path graph $P_n$. -/
theorem dim_frac_eq_one_iff_iso_pathGraph [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.fractionalMetricDim = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  refine ⟨fun heq ↦ ?_,
    fun ⟨f⟩ ↦ by rw [f.fractionalMetricDim_eq, fractionalMetricDim_pathGraph hcard]⟩
  obtain ⟨g, hg, hsum⟩ := G.exists_isResolvingFun_sum_eq_fractionalMetricDim
  rw [heq] at hsum
  have hex_pos : ∃ u₀ : V, 0 < g u₀ := by
    by_contra hnot
    push Not at hnot
    have h0 : ∀ v : V, g v = 0 := fun v ↦ le_antisymm (hnot v) (hg.nonneg v)
    simp [h0] at hsum
  obtain ⟨u₀, hu₀⟩ := hex_pos
  have hinj : Function.Injective (G.dist u₀) := by
    intro x y hxy
    by_contra hne
    have hnot_mem : u₀ ∉ G.vertexResolvingFinset x y := by
      rw [G.mem_vertexResolvingFinset_iff, ← G.mem_vertexResolvingSet_iff,
        hconn.mem_vertexResolvingSet_iff_dist]
      exact not_not.mpr hxy
    have hle_erase : ∑ z ∈ G.vertexResolvingFinset x y, g z ≤
        ∑ z ∈ Finset.univ.erase u₀, g z := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) (fun z _ _ ↦ hg.nonneg z)
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnot_mem (hEq ▸ hz), Finset.mem_univ z⟩
    have h1 := hg.one_le_sum hne
    have htot := Finset.add_sum_erase Finset.univ g (Finset.mem_univ u₀)
    linarith
  exact iso_pathGraph_of_injective_dist hconn hinj

private lemma fractionalEdgeMetricDim_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).fractionalEdgeMetricDim = 1 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  apply le_antisymm _
    (hconn.one_le_fractionalEdgeMetricDim_of_three_le_card (by simpa using hn))
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨n - 1, by omega⟩
  have hu01 : u₀ ≠ u₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
  let g : Fin n → ℝ := fun v ↦ if v = u₀ ∨ v = u₁ then 1 / 2 else 0
  have edge_canon : ∀ e : (pathGraph n).edgeSet, ∃ i : ℕ, ∃ hi : i + 1 < n,
      e.1 = s(⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      dsimp only
      rcases pathGraph_adj.mp he with hab | hba
      · dsimp only at hab
        have hb_lt : a.1 + 1 < n := by omega
        exact ⟨a.1, hb_lt, congrArg₂ (fun x y ↦ s(x, y)) rfl (Fin.ext hab.symm)⟩
      · dsimp only at hba
        have ha_lt : b.1 + 1 < n := by omega
        exact ⟨b.1, ha_lt,
          Sym2.eq_swap.trans (congrArg₂ (fun x y ↦ s(x, y)) rfl (Fin.ext hba.symm))⟩
  have hg : (pathGraph n).IsEdgeResolvingFun g := by
    refine ⟨fun v ↦ by dsimp [g]; split_ifs <;> norm_num, fun e₁ e₂ hne ↦ ?_⟩
    obtain ⟨i, hi, he1⟩ := edge_canon e₁
    obtain ⟨j, hj, he2⟩ := edge_canon e₂
    have hij : i ≠ j := fun h ↦ hne (Subtype.ext (by subst h; rw [he1, he2]))
    have hsub : ({u₀, u₁} : Finset (Fin n)) ⊆ (pathGraph n).edgeResolvingFinset e₁.1 e₂.1 := by
      intro z hz
      rw [mem_edgeResolvingFinset_iff, ← (pathGraph n).mem_edgeResolvingSet_iff,
        hconn.mem_edgeResolvingSet_iff_dist, he1, he2]
      simp only [SimpleGraph.edgeDist_def, Sym2.lift_mk]
      rcases Finset.mem_insert.mp hz with hz0 | hz1
      · rw [hz0, dist_pathGraph_zero (u := u₀) rfl, dist_pathGraph_zero (u := u₀) rfl,
          dist_pathGraph_zero (u := u₀) rfl, dist_pathGraph_zero (u := u₀) rfl]
        dsimp only
        omega
      · rw [Finset.mem_singleton.mp hz1, dist_pathGraph_last (u := u₁) rfl,
          dist_pathGraph_last (u := u₁) rfl, dist_pathGraph_last (u := u₁) rfl,
          dist_pathGraph_last (u := u₁) rfl]
        dsimp only
        omega
    calc (1 : ℝ) = g u₀ + g u₁ := by simp [g, hu01]; norm_num
      _ = ∑ z ∈ ({u₀, u₁} : Finset (Fin n)), g z := (Finset.sum_pair hu01).symm
      _ ≤ ∑ z ∈ (pathGraph n).edgeResolvingFinset e₁.1 e₂.1, g z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ by
            dsimp [g]; split_ifs <;> norm_num
  refine ((pathGraph n).fractionalEdgeMetricDim_le_sum hg).trans_eq ?_
  have hsum : ∑ v : Fin n, g v = ∑ _v ∈ ({u₀, u₁} : Finset (Fin n)), (1 / 2 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u₀, u₁} : Finset (Fin n)))]
    · exact Finset.sum_congr rfl fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv1
        · simp [g]
        · simp [g, Finset.mem_singleton.mp hv1]
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [g, hv.1, hv.2]
  rw [hsum, Finset.sum_pair hu01]
  norm_num

/-- Lower-bound characterization for $\mathrm{edim}_f$: for any finite connected graph $G$ of order
$n \ge 3$, $\mathrm{edim}_f(G) = 1$ if and only if $G$ is isomorphic to the path graph $P_n$. -/
theorem edim_frac_eq_one_iff_iso_pathGraph [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.fractionalEdgeMetricDim = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  refine ⟨fun heq ↦ ?_,
    fun ⟨f⟩ ↦ by rw [f.fractionalEdgeMetricDim_eq, fractionalEdgeMetricDim_pathGraph hcard]⟩
  obtain ⟨g, hg, hsum⟩ := G.exists_isEdgeResolvingFun_sum_eq_fractionalEdgeMetricDim
  rw [heq] at hsum
  have hex_pos : ∃ u₀ : V, 0 < g u₀ := by
    by_contra hnot
    push Not at hnot
    have h0 : ∀ v : V, g v = 0 := fun v ↦ le_antisymm (hnot v) (hg.nonneg v)
    simp [h0] at hsum
  obtain ⟨u₀, hu₀⟩ := hex_pos
  have hinj_edge : Function.Injective (fun e : G.edgeSet ↦ G.edgeDist u₀ e.1) := by
    intro e₁ e₂ hed
    by_contra hne
    have hnot_mem : u₀ ∉ G.edgeResolvingFinset e₁.1 e₂.1 := by
      rw [G.mem_edgeResolvingFinset_iff, ← G.mem_edgeResolvingSet_iff,
        hconn.mem_edgeResolvingSet_iff_dist]
      exact not_not.mpr hed
    have hle_erase : ∑ z ∈ G.edgeResolvingFinset e₁.1 e₂.1, g z ≤
        ∑ z ∈ Finset.univ.erase u₀, g z := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) (fun z _ _ ↦ hg.nonneg z)
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnot_mem (hEq ▸ hz), Finset.mem_univ z⟩
    have h1 := hg.one_le_sum hne
    have htot := Finset.add_sum_erase Finset.univ g (Finset.mem_univ u₀)
    linarith
  have hpred : ∀ x : V, x ≠ u₀ → ∃ z : V, G.Adj z x ∧ G.dist u₀ x = G.dist u₀ z + 1 := by
    intro x hx
    have hpos : 0 < G.dist u₀ x := hconn.pos_dist_of_ne hx.symm
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ x
    cases hq : p.reverse with
    | nil =>
      have hlen := congrArg Walk.length hq
      rw [Walk.length_reverse, hp] at hlen
      simp only [Walk.length_nil] at hlen
      omega
    | @cons _ w _ hadj q =>
      have hlen : q.length + 1 = G.dist u₀ x := by
        have := congrArg Walk.length hq
        simpa [hp] using this.symm
      refine ⟨w, hadj.symm, ?_⟩
      have hle : G.dist u₀ w ≤ q.length := by simpa using G.dist_le q.reverse
      obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist u₀ w
      have hge : G.dist u₀ x ≤ G.dist u₀ w + 1 := by
        simpa [hr] using G.dist_le (r.append hadj.symm.toWalk)
      omega
  have hinj_vert : Function.Injective (G.dist u₀) := by
    intro x y hxy
    by_cases hx0 : x = u₀
    · subst x
      have hy0 : G.dist u₀ y = 0 := by simpa using hxy.symm
      exact (hconn u₀ y).dist_eq_zero_iff.mp hy0
    · have hy0 : y ≠ u₀ := fun h ↦ by
        have hx_zero : G.dist u₀ x = 0 := by simpa [h] using hxy
        exact hx0 ((hconn u₀ x).dist_eq_zero_iff.mp hx_zero).symm
      obtain ⟨zx, hzx, hdx⟩ := hpred x hx0
      obtain ⟨zy, hzy, hdy⟩ := hpred y hy0
      let ex : G.edgeSet := ⟨s(zx, x), hzx⟩
      let ey : G.edgeSet := ⟨s(zy, y), hzy⟩
      have hex_dist : G.edgeDist u₀ ex.1 = G.dist u₀ zx := by
        simp [ex, SimpleGraph.edgeDist_def, hdx]
      have hey_dist : G.edgeDist u₀ ey.1 = G.dist u₀ zy := by
        simp [ey, SimpleGraph.edgeDist_def, hdy]
      have he_eq : ex = ey := hinj_edge (by dsimp only; rw [hex_dist, hey_dist]; omega)
      have hx_mem : x ∈ s(zy, y) := by
        have hm : x ∈ ex.1 := Sym2.mem_mk_right zx x
        rwa [he_eq] at hm
      rcases Sym2.mem_iff.mp hx_mem with rfl | rfl
      · exfalso
        have hz_mem : zx ∈ s(x, y) := by
          have hm : zx ∈ ex.1 := Sym2.mem_mk_left zx x
          rwa [he_eq] at hm
        rcases Sym2.mem_iff.mp hz_mem with rfl | rfl
        · exact hzx.ne rfl
        · omega
      · rfl
  exact iso_pathGraph_of_injective_dist hconn hinj_vert

end PathCharacterizations

/-! ### 3. Upper-Bound Implication and Unbounded $\mathrm{edim}_f / \dim_f$ Family -/

section UpperBoundSeparation

/-- For any finite connected graph $G$ of order $n \ge 3$, $\dim_f(G) = n/2$ implies
$\mathrm{edim}_f(G) = n/2$. -/
theorem edim_frac_eq_half_card_of_dim_frac_eq_half_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hdim : G.fractionalMetricDim = (Fintype.card V : ℝ) / 2) :
    G.fractionalEdgeMetricDim = (Fintype.card V : ℝ) / 2 := by
  obtain ⟨ϕ, hne, hcard2⟩ :=
    (fracdim_eq_half_card_iff_exists_derangement G (by omega)).mp hdim
  apply le_antisymm G.fractionalEdgeMetricDim_le_half_card
  refine G.le_fractionalEdgeMetricDim_of_forall fun h hh ↦ ?_
  have hpair : ∀ v : V, 1 ≤ h v + h (ϕ v) := fun v ↦
    obs_twin_d hconn hcard
      ((card_vertexResolvingFinset_eq_two_iff_isTwin (hne v).symm).mp (hcard2 v)) hh
  have hsum : (Fintype.card V : ℝ) ≤ ∑ v : V, (h v + h (ϕ v)) := by
    calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ ∑ v : V, (h v + h (ϕ v)) := Finset.sum_le_sum fun v _ ↦ hpair v
  rw [Finset.sum_add_distrib, Equiv.sum_comp ϕ h] at hsum
  linarith

/-- Zubrilina's graph $G_k$ on `Fin k ⊕ Finset (Fin k)` of order $k + 2^k$: both `.inl` ($A$) and
`.inr` ($B$) induce cliques, and `.inl i` is adjacent to `.inr S` iff `i ∈ S`. -/
def zubrilinaGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Finset (Fin k)) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => i ≠ j
    | .inr S, .inr T => S ≠ T
    | .inl i, .inr S => i ∈ S
    | .inr S, .inl i => i ∈ S
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact Ne.symm h
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h rfl⟩

private lemma connected_zubrilinaGraph {k : ℕ} (hk : 1 ≤ k) : (zubrilinaGraph k).Connected := by
  let i₀ : Fin k := ⟨0, hk⟩
  let topB : Fin k ⊕ Finset (Fin k) := .inr Finset.univ
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨topB⟩ }
  have reach_top : ∀ w : Fin k ⊕ Finset (Fin k), (zubrilinaGraph k).Reachable w topB := by
    rintro (i | S)
    · exact SimpleGraph.Adj.reachable (by simp [zubrilinaGraph, topB])
    · by_cases hS : S = Finset.univ
      · subst hS; exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [zubrilinaGraph, topB, hS])
  exact (reach_top u).trans (reach_top v).symm

private lemma dist_zubrilinaGraph_inl_inr {k : ℕ} (i : Fin k) (S : Finset (Fin k)) :
    (zubrilinaGraph k).dist (.inl i) (.inr S) = if i ∈ S then 1 else 2 := by
  have hk : 1 ≤ k := Nat.one_le_of_lt i.2
  have hconn := connected_zubrilinaGraph hk
  split_ifs with hi
  · exact dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hi])
  · apply le_antisymm
    · have h1 : (zubrilinaGraph k).Adj (.inl i) (.inr {i}) := by simp [zubrilinaGraph]
      have h2 : (zubrilinaGraph k).Adj (.inr {i}) (.inr S) := by
        simp only [zubrilinaGraph]
        intro heq
        exact hi (heq ▸ Finset.mem_singleton_self i)
      exact (zubrilinaGraph k).dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    · by_contra hlt
      rcases Nat.eq_zero_or_pos ((zubrilinaGraph k).dist (.inl i) (.inr S)) with h0 | hpos
      · exact absurd ((hconn _ _).dist_eq_zero_iff.mp h0) (by simp)
      · have h1 : (zubrilinaGraph k).dist (.inl i) (.inr S) = 1 := by omega
        exact hi (by simpa [zubrilinaGraph] using dist_eq_one_iff_adj.mp h1)

private lemma le_fractionalMetricDim_zubrilinaGraph {k : ℕ} (hk : 3 ≤ k) :
    (k : ℝ) ≤ (zubrilinaGraph k).fractionalMetricDim := by
  classical
  have hconn := connected_zubrilinaGraph (by omega : 1 ≤ k)
  refine (zubrilinaGraph k).le_fractionalMetricDim_of_forall fun g hg ↦ ?_
  let nxt : Fin k ≃ Fin k := finShiftEquiv (by omega : 2 ≤ k)
  have hnxt_ne : ∀ i : Fin k, nxt i ≠ i := finShiftEquiv_ne (by omega : 2 ≤ k)
  have hrv_sub : ∀ i : Fin k,
      (zubrilinaGraph k).vertexResolvingFinset (.inr {i}) (.inr {i, nxt i}) ⊆
        {.inr {i}, .inr {i, nxt i}, .inl (nxt i)} := by
    intro i z hz
    rw [mem_vertexResolvingFinset_iff, ← (zubrilinaGraph k).mem_vertexResolvingSet_iff,
      hconn.mem_vertexResolvingSet_iff_dist] at hz
    rcases z with j | U
    · rw [dist_zubrilinaGraph_inl_inr, dist_zubrilinaGraph_inl_inr] at hz
      by_cases hj_nxt : j = nxt i
      · simp [hj_nxt]
      · by_cases hji : j = i
        · subst hji; simp at hz
        · simp [hji, hj_nxt] at hz
    · by_cases hU1 : U = {i}
      · simp [hU1]
      · by_cases hU2 : U = {i, nxt i}
        · simp [hU2]
        · have hd1 : (zubrilinaGraph k).dist (.inr U) (.inr {i}) = 1 :=
            dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hU1])
          have hd2 : (zubrilinaGraph k).dist (.inr U) (.inr {i, nxt i}) = 1 :=
            dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hU2])
          exact (hz (hd1.trans hd2.symm)).elim
  have hineq : ∀ i : Fin k, 1 ≤ g (.inr {i}) + g (.inr {i, nxt i}) + g (.inl (nxt i)) := by
    intro i
    have hne_sets : (Sum.inr {i} : Fin k ⊕ Finset (Fin k)) ≠ .inr {i, nxt i} := fun heq ↦
      hnxt_ne i (Finset.mem_singleton.mp (by rw [Sum.inr_injective heq]; simp))
    have h1 := hg.one_le_sum hne_sets
    have hle_three := Finset.sum_le_sum_of_subset_of_nonneg (hrv_sub i) fun z _ _ ↦ hg.nonneg z
    have hsum3 : ∑ z ∈ ({.inr {i}, .inr {i, nxt i}, .inl (nxt i)} :
        Finset (Fin k ⊕ Finset (Fin k))), g z =
        g (.inr {i}) + g (.inr {i, nxt i}) + g (.inl (nxt i)) := by
      rw [Finset.sum_insert (by simp [hne_sets]), Finset.sum_pair (by simp), add_assoc]
    linarith
  have hsum_k : (k : ℝ) ≤
      ∑ i : Fin k, g (.inr {i}) + ∑ i : Fin k, g (.inr {i, nxt i}) +
        ∑ i : Fin k, g (.inl (nxt i)) := by
    have h0 : (k : ℝ) ≤ ∑ i : Fin k, (g (.inr {i}) + g (.inr {i, nxt i}) + g (.inl (nxt i))) :=
      calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hineq i
    simpa [Finset.sum_add_distrib, add_assoc] using h0
  have hinj_pair : Function.Injective (fun i : Fin k ↦ ({i, nxt i} : Finset (Fin k))) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hj_eq : j = nxt i := by
      have hj_mem : j ∈ ({i, nxt i} : Finset (Fin k)) := by rw [hij]; simp
      rcases Finset.mem_insert.mp hj_mem with rfl | hj2
      · exact (hne rfl).elim
      · exact Finset.mem_singleton.mp hj2
    have hnj_eq : nxt j = i := by
      have hnj_mem : nxt j ∈ ({i, nxt i} : Finset (Fin k)) := by rw [hij]; simp
      rcases Finset.mem_insert.mp hnj_mem with h1 | h2
      · exact h1
      · exact absurd (Finset.mem_singleton.mp h2) (by rw [← hj_eq]; exact hnxt_ne j)
    have hval1 := congrArg Fin.val hj_eq
    have hval2 := congrArg Fin.val hnj_eq
    dsimp [nxt, finShiftEquiv] at hval1 hval2
    have hmod : (i.1 + 2) % k = i.1 := by
      calc (i.1 + 2) % k = ((i.1 + 1) + 1) % k := rfl
        _ = ((i.1 + 1) % k + 1) % k := by rw [Nat.mod_add_mod]
        _ = (j.1 + 1) % k := by rw [← hval1]
        _ = i.1 := hval2
    by_cases hlt : i.1 + 2 < k
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hsub : (i.1 + 2) % k = i.1 + 2 - k := by
        have heq_k : i.1 + 2 = k + (i.1 + 2 - k) := by omega
        have hlt2 : i.1 + 2 - k < k := by omega
        conv_lhs => rw [heq_k, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at hmod; omega
  let S1 : Finset (Finset (Fin k)) := Finset.univ.image fun i : Fin k ↦ ({i} : Finset (Fin k))
  let S2 : Finset (Finset (Fin k)) :=
    Finset.univ.image fun i : Fin k ↦ ({i, nxt i} : Finset (Fin k))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro U hU1 hU2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hU1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hU2
    have hc1 : ({a} : Finset (Fin k)).card = 1 := Finset.card_singleton a
    have hc2 : ({b, nxt b} : Finset (Fin k)).card = 2 := Finset.card_pair (hnxt_ne b).symm
    rw [← hb, hc2] at hc1; omega
  have hsum_A : ∑ i : Fin k, g (.inl (nxt i)) = ∑ i : Fin k, g (.inl i) :=
    Equiv.sum_comp nxt (fun i ↦ g (.inl i))
  have hsum_B : ∑ i : Fin k, g (.inr {i}) + ∑ i : Fin k, g (.inr {i, nxt i}) ≤
      ∑ U : Finset (Fin k), g (.inr U) := by
    have hs1 : ∑ i : Fin k, g (.inr {i}) = ∑ U ∈ S1, g (.inr U) :=
      (Finset.sum_image (f := fun U ↦ g (.inr U))
        (g := fun i : Fin k ↦ ({i} : Finset (Fin k)))
        fun a _ b _ h ↦ Finset.singleton_injective h).symm
    have hs2 : ∑ i : Fin k, g (.inr {i, nxt i}) = ∑ U ∈ S2, g (.inr U) :=
      (Finset.sum_image (f := fun U ↦ g (.inr U))
        (g := fun i : Fin k ↦ ({i, nxt i} : Finset (Fin k)))
        fun a _ b _ h ↦ hinj_pair h).symm
    rw [hs1, hs2, ← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun U ↦ hg.nonneg (.inr U)
  have htot : ∑ v : Fin k ⊕ Finset (Fin k), g v =
      ∑ i : Fin k, g (.inl i) + ∑ U : Finset (Fin k), g (.inr U) := Fintype.sum_sum_type g
  linarith

/-- For every $k \ge 3$, Zubrilina's graph $G_k$ has integral metric dimension $\dim(G_k) = k$. -/
theorem zubrilinaGraph_metricDim_eq {k : ℕ} (hk : 3 ≤ k) :
    (zubrilinaGraph k).metricDim = k := by
  classical
  have hconn := connected_zubrilinaGraph (by omega : 1 ≤ k)
  let A : Finset (Fin k ⊕ Finset (Fin k)) := Finset.univ.image Sum.inl
  have hA_card : A.card = k := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hgenA : (zubrilinaGraph k).IsMetricGenerator (A : Set (Fin k ⊕ Finset (Fin k))) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    rcases x with i | S <;> rcases y with j | T
    · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
      refine ⟨.inl i, by simp [A], ?_⟩
      simp [dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hij] :
        (zubrilinaGraph k).Adj (.inl i) (.inl j))]
    · refine ⟨.inl i, by simp [A], ?_⟩
      rw [dist_self, dist_zubrilinaGraph_inl_inr]
      split_ifs <;> omega
    · refine ⟨.inl j, by simp [A], ?_⟩
      rw [dist_self, dist_zubrilinaGraph_inl_inr]
      split_ifs <;> omega
    · have hST : S ≠ T := fun h ↦ hxy (congrArg Sum.inr h)
      have hex : ∃ i : Fin k, ¬ (i ∈ S ↔ i ∈ T) := by
        by_contra hnot
        push Not at hnot
        exact hST (Finset.ext hnot)
      obtain ⟨i, hi⟩ := hex
      refine ⟨.inl i, by simp [A], ?_⟩
      rw [dist_zubrilinaGraph_inl_inr, dist_zubrilinaGraph_inl_inr]
      by_cases hiS : i ∈ S
      · have hiT : i ∉ T := fun hiT ↦ hi ⟨fun _ ↦ hiT, fun _ ↦ hiS⟩
        simp [hiS, hiT]
      · have hiT : i ∈ T := by_contra fun hiT ↦
          hi ⟨fun h ↦ (hiS h).elim, fun h ↦ (hiT h).elim⟩
        simp [hiS, hiT]
  apply le_antisymm (((zubrilinaGraph k).metricDim_le_of_isMetricGenerator hgenA).trans_eq hA_card)
  have hfrac := le_fractionalMetricDim_zubrilinaGraph hk
  exact_mod_cast hfrac.trans (zubrilinaGraph k).fractionalMetricDim_le_metricDim

/-- For every $k \ge 3$, Zubrilina's graph $G_k$ has fractional metric dimension
$\dim_f(G_k) = k$. -/
theorem zubrilinaGraph_fractionalMetricDim_eq {k : ℕ} (hk : 3 ≤ k) :
    (zubrilinaGraph k).fractionalMetricDim = (k : ℝ) := by
  apply le_antisymm
  · exact ((zubrilinaGraph k).fractionalMetricDim_le_metricDim).trans_eq
      (by exact_mod_cast zubrilinaGraph_metricDim_eq hk)
  · exact le_fractionalMetricDim_zubrilinaGraph hk

/-- For every $k \ge 3$, Zubrilina's graph $G_k$ attains the fractional edge metric dimension upper
bound $\mathrm{edim}_f(G_k) = (k + 2^k)/2 = |V(G_k)|/2$. -/
theorem zubrilinaGraph_fractionalEdgeMetricDim_eq {k : ℕ} (hk : 3 ≤ k) :
    (zubrilinaGraph k).fractionalEdgeMetricDim = ((k : ℝ) + (2 : ℝ) ^ k) / 2 := by
  classical
  have hconn := connected_zubrilinaGraph (by omega : 1 ≤ k)
  have hcard_tot : (Fintype.card (Fin k ⊕ Finset (Fin k)) : ℝ) = (k : ℝ) + (2 : ℝ) ^ k := by
    simp
  apply le_antisymm
  · simpa [hcard_tot] using (zubrilinaGraph k).fractionalEdgeMetricDim_le_half_card
  · refine (zubrilinaGraph k).le_fractionalEdgeMetricDim_of_forall fun h hh ↦ ?_
    let nxt : Fin k ≃ Fin k := finShiftEquiv (by omega : 2 ≤ k)
    have hnxt_ne : ∀ i : Fin k, nxt i ≠ i := finShiftEquiv_ne (by omega : 2 ≤ k)
    -- Step 1 (▲): ∑ i, h (.inl i) ≥ k / 2
    have hA_pair : ∀ i : Fin k, 1 ≤ h (.inl i) + h (.inl (nxt i)) := by
      intro i
      let U : Finset (Fin k) := {i, nxt i}
      let e₁ : (zubrilinaGraph k).edgeSet := ⟨s(.inr U, .inl i), by simp [zubrilinaGraph, U]⟩
      let e₂ : (zubrilinaGraph k).edgeSet := ⟨s(.inr U, .inl (nxt i)), by simp [zubrilinaGraph, U]⟩
      have hne_e : e₁ ≠ e₂ := fun heq ↦ by
        have hm : (Sum.inl (nxt i) : Fin k ⊕ Finset (Fin k)) ∈ s(.inr U, .inl i) := by
          have : (Sum.inl (nxt i) : Fin k ⊕ Finset (Fin k)) ∈ e₂.1 := Sym2.mem_mk_right _ _
          rwa [← heq] at this
        rcases Sym2.mem_iff.mp hm with h1 | h2
        · cases h1
        · exact hnxt_ne i (Sum.inl_injective h2)
      have hsub : (zubrilinaGraph k).edgeResolvingFinset e₁.1 e₂.1 ⊆ {.inl i, .inl (nxt i)} := by
        intro z hz
        rw [mem_edgeResolvingFinset_iff, ← (zubrilinaGraph k).mem_edgeResolvingSet_iff,
          hconn.mem_edgeResolvingSet_iff_dist] at hz
        dsimp [e₁, e₂] at hz
        rcases z with j | T
        · by_cases hji : j = i
          · simp [hji]
          · by_cases hj_nxt : j = nxt i
            · simp [hj_nxt]
            · have hd1 : (zubrilinaGraph k).dist (.inl j) (.inl i) = 1 :=
                dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hji])
              have hd2 : (zubrilinaGraph k).dist (.inl j) (.inl (nxt i)) = 1 :=
                dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hj_nxt])
              have hdU : 1 ≤ (zubrilinaGraph k).dist (.inl j) (.inr U) :=
                hconn.pos_dist_of_ne (by simp)
              rw [hd1, hd2, min_eq_right hdU] at hz
              exact (hz rfl).elim
        · by_cases hTU : T = U
          · subst hTU; simp at hz
          · have hdT : (zubrilinaGraph k).dist (.inr T) (.inr U) = 1 :=
              dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hTU])
            have h1 : 1 ≤ (zubrilinaGraph k).dist (.inr T) (.inl i) :=
              hconn.pos_dist_of_ne (by simp)
            have h2 : 1 ≤ (zubrilinaGraph k).dist (.inr T) (.inl (nxt i)) :=
              hconn.pos_dist_of_ne (by simp)
            rw [hdT, min_eq_left h1, min_eq_left h2] at hz
            exact (hz rfl).elim
      have h1 := hh.one_le_sum hne_e
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hh.nonneg z
      have hpair : ∑ z ∈ ({.inl i, .inl (nxt i)} : Finset (Fin k ⊕ Finset (Fin k))), h z =
          h (.inl i) + h (.inl (nxt i)) :=
        Finset.sum_pair (fun hEq ↦ hnxt_ne i (Sum.inl_injective hEq).symm)
      linarith
    have hA_sum : (k : ℝ) / 2 ≤ ∑ i : Fin k, h (.inl i) := by
      have hsum : (k : ℝ) ≤ ∑ i : Fin k, (h (.inl i) + h (.inl (nxt i))) :=
        calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hA_pair i
      rw [Finset.sum_add_distrib, Equiv.sum_comp nxt (fun i ↦ h (.inl i))] at hsum
      linarith
    -- Step 2 (◀): h (.inr {0}) + h (.inr univ) ≥ 1
    let i₀ : Fin k := ⟨0, by omega⟩
    let X : Finset (Fin k) := Finset.univ
    have h0_ne_X : ({i₀} : Finset (Fin k)) ≠ X := by
      intro heq
      have hc1 : ({i₀} : Finset (Fin k)).card = 1 := Finset.card_singleton i₀
      have hcX : X.card = k := by simp [X]
      rw [heq, hcX] at hc1; omega
    have hB_two : 1 ≤ h (.inr {i₀}) + h (.inr X) := by
      let e₁ : (zubrilinaGraph k).edgeSet := ⟨s(.inl i₀, .inr {i₀}), by simp [zubrilinaGraph]⟩
      let e₂ : (zubrilinaGraph k).edgeSet := ⟨s(.inl i₀, .inr X), by simp [zubrilinaGraph, X]⟩
      have hne_e : e₁ ≠ e₂ := fun heq ↦ by
        have hm : (Sum.inr X : Fin k ⊕ Finset (Fin k)) ∈ s(.inl i₀, .inr {i₀}) := by
          have : (Sum.inr X : Fin k ⊕ Finset (Fin k)) ∈ e₂.1 := Sym2.mem_mk_right _ _
          rwa [← heq] at this
        rcases Sym2.mem_iff.mp hm with h1 | h2
        · cases h1
        · exact h0_ne_X (Sum.inr_injective h2).symm
      have hsub : (zubrilinaGraph k).edgeResolvingFinset e₁.1 e₂.1 ⊆ {.inr {i₀}, .inr X} := by
        intro z hz
        rw [mem_edgeResolvingFinset_iff, ← (zubrilinaGraph k).mem_edgeResolvingSet_iff,
          hconn.mem_edgeResolvingSet_iff_dist] at hz
        dsimp [e₁, e₂] at hz
        rcases z with j | T
        · by_cases hji : j = i₀
          · subst hji; simp at hz
          · have hdj : (zubrilinaGraph k).dist (.inl j) (.inl i₀) = 1 :=
              dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hji])
            have h1 : 1 ≤ (zubrilinaGraph k).dist (.inl j) (.inr {i₀}) :=
              hconn.pos_dist_of_ne (by simp)
            have h2 : 1 ≤ (zubrilinaGraph k).dist (.inl j) (.inr X) :=
              hconn.pos_dist_of_ne (by simp)
            rw [hdj, min_eq_left h1, min_eq_left h2] at hz
            exact (hz rfl).elim
        · by_cases hT1 : T = {i₀}
          · simp [hT1]
          · by_cases hT2 : T = X
            · simp [hT2]
            · have hd1 : (zubrilinaGraph k).dist (.inr T) (.inr {i₀}) = 1 :=
                dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hT1])
              have hd2 : (zubrilinaGraph k).dist (.inr T) (.inr X) = 1 :=
                dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hT2])
              have hd0 : 1 ≤ (zubrilinaGraph k).dist (.inr T) (.inl i₀) :=
                hconn.pos_dist_of_ne (by simp)
              rw [hd1, hd2, min_eq_right hd0] at hz
              exact (hz rfl).elim
      have h1 := hh.one_le_sum hne_e
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hh.nonneg z
      have hpair : ∑ z ∈ ({.inr {i₀}, .inr X} : Finset (Fin k ⊕ Finset (Fin k))), h z =
          h (.inr {i₀}) + h (.inr X) :=
        Finset.sum_pair (fun hEq ↦ h0_ne_X (Sum.inr_injective hEq))
      linarith
    -- Step 3 (▶): on B' = univ \ {{i₀}, X}, 1 ≤ h (.inr Y) + h (.inr Z) for distinct Y, Z ∈ B'
    let B' : Finset (Finset (Fin k)) := (Finset.univ.erase {i₀}).erase X
    have hX_mem_erase : X ∈ (Finset.univ : Finset (Finset (Fin k))).erase {i₀} :=
      Finset.mem_erase.mpr ⟨h0_ne_X.symm, Finset.mem_univ X⟩
    have hpow_ge : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hB'_card_eq : B'.card + 2 = 2 ^ k := by
      have c1 := Finset.card_erase_add_one hX_mem_erase
      have c2 := Finset.card_erase_add_one (Finset.mem_univ ({i₀} : Finset (Fin k)))
      have c3 : (Finset.univ : Finset (Finset (Fin k))).card = 2 ^ k := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      dsimp only [B'] at c1 ⊢
      rw [c3] at c2
      omega
    have hB'_ge2 : 2 ≤ B'.card := by omega
    have hB'_pair : ∀ Y ∈ B', ∀ Z ∈ B', Y ≠ Z → 1 ≤ h (.inr Y) + h (.inr Z) := by
      intro Y hY Z hZ hYZ
      have hYX : Y ≠ X := (Finset.mem_erase.mp hY).1
      have hZX : Z ≠ X := (Finset.mem_erase.mp hZ).1
      let e₁ : (zubrilinaGraph k).edgeSet :=
        ⟨s(.inr X, .inr Y), by simp [zubrilinaGraph, hYX.symm]⟩
      let e₂ : (zubrilinaGraph k).edgeSet :=
        ⟨s(.inr X, .inr Z), by simp [zubrilinaGraph, hZX.symm]⟩
      have hne_e : e₁ ≠ e₂ := fun heq ↦ by
        have hm : (Sum.inr Z : Fin k ⊕ Finset (Fin k)) ∈ s(.inr X, .inr Y) := by
          have : (Sum.inr Z : Fin k ⊕ Finset (Fin k)) ∈ e₂.1 := Sym2.mem_mk_right _ _
          rwa [← heq] at this
        rcases Sym2.mem_iff.mp hm with h1 | h2
        · exact hZX (Sum.inr_injective h1)
        · exact hYZ (Sum.inr_injective h2).symm
      have hsub : (zubrilinaGraph k).edgeResolvingFinset e₁.1 e₂.1 ⊆ {.inr Y, .inr Z} := by
        intro z hz
        rw [mem_edgeResolvingFinset_iff, ← (zubrilinaGraph k).mem_edgeResolvingSet_iff,
          hconn.mem_edgeResolvingSet_iff_dist] at hz
        dsimp [e₁, e₂] at hz
        rcases z with j | T
        · have hdj : (zubrilinaGraph k).dist (.inl j) (.inr X) = 1 :=
            dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, X])
          have h1 : 1 ≤ (zubrilinaGraph k).dist (.inl j) (.inr Y) :=
            hconn.pos_dist_of_ne (by simp)
          have h2 : 1 ≤ (zubrilinaGraph k).dist (.inl j) (.inr Z) :=
            hconn.pos_dist_of_ne (by simp)
          rw [hdj, min_eq_left h1, min_eq_left h2] at hz
          exact (hz rfl).elim
        · by_cases hTX : T = X
          · subst hTX; simp at hz
          · by_cases hTY : T = Y
            · simp [hTY]
            · by_cases hTZ : T = Z
              · simp [hTZ]
              · have hdX : (zubrilinaGraph k).dist (.inr T) (.inr X) = 1 :=
                  dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hTX])
                have hdY : (zubrilinaGraph k).dist (.inr T) (.inr Y) = 1 :=
                  dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hTY])
                have hdZ : (zubrilinaGraph k).dist (.inr T) (.inr Z) = 1 :=
                  dist_eq_one_iff_adj.mpr (by simp [zubrilinaGraph, hTZ])
                rw [hdX, hdY, hdZ] at hz
                exact (hz rfl).elim
      have h1 := hh.one_le_sum hne_e
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hh.nonneg z
      have hpair : ∑ z ∈ ({.inr Y, .inr Z} : Finset (Fin k ⊕ Finset (Fin k))), h z =
          h (.inr Y) + h (.inr Z) :=
        Finset.sum_pair (fun hEq ↦ hYZ (Sum.inr_injective hEq))
      linarith
    have hB'_sum : (B'.card : ℝ) / 2 ≤ ∑ U ∈ B', h (.inr U) :=
      half_card_le_sum_of_forall_one_le_add hB'_ge2 hB'_pair
    have hB'_cardR : (B'.card : ℝ) = (2 : ℝ) ^ k - 2 := by
      have : (B'.card : ℝ) + 2 = ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hB'_card_eq
      rw [Nat.cast_pow, Nat.cast_ofNat] at this
      linarith
    have hB_decomp : ∑ U : Finset (Fin k), h (.inr U) =
        h (.inr {i₀}) + h (.inr X) + ∑ U ∈ B', h (.inr U) := by
      have e1 := Finset.add_sum_erase Finset.univ (fun U ↦ h (.inr U)) (Finset.mem_univ {i₀})
      have e2 := Finset.add_sum_erase (Finset.univ.erase {i₀}) (fun U ↦ h (.inr U)) hX_mem_erase
      dsimp [B']
      linarith
    have htot : ∑ v : Fin k ⊕ Finset (Fin k), h v =
        ∑ i : Fin k, h (.inl i) + ∑ U : Finset (Fin k), h (.inr U) := Fintype.sum_sum_type h
    linarith

/-- There exist finite connected graphs $G$ of order $n \ge 3$ with
$\mathrm{edim}_f(G) = n/2 > \dim_f(G)$ such that the ratio $\mathrm{edim}_f(G) / \dim_f(G)$ is
arbitrarily large. -/
theorem exists_edim_frac_eq_half_card_and_ratio_gt (M : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ 3 ≤ Fintype.card V ∧
      G.fractionalEdgeMetricDim = (Fintype.card V : ℝ) / 2 ∧
      G.fractionalMetricDim < G.fractionalEdgeMetricDim ∧
      M < G.fractionalEdgeMetricDim / G.fractionalMetricDim := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max M 1)
  let k := 2 * m + 3
  have hk : 3 ≤ k := by omega
  have hpow : 2 * k * (m + 1) < 2 ^ k := by
    have hsq : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := by
      intro t ht
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = d + 5 := ⟨t - 5, by omega⟩
      induction d with
      | zero => norm_num
      | succ d ih =>
        have hlin : 2 * d + 11 < (d + 5) * (d + 5) := by nlinarith
        have hexp : 2 ^ (d + 1 + 5) = 2 * 2 ^ (d + 5) := by ring
        have hih := ih (by omega)
        nlinarith
    rcases m with _ | m'
    · dsimp [k]; norm_num
    · have hk5 : 5 ≤ k := by dsimp [k]; omega
      have h1 : 2 * k * (m' + 1 + 1) < k * k := by dsimp [k]; nlinarith
      exact h1.trans (hsq k hk5)
  refine ⟨Fin k ⊕ Finset (Fin k), inferInstance, zubrilinaGraph k,
    connected_zubrilinaGraph (by omega), ?_, ?_, ?_, ?_⟩
  · have hcard : Fintype.card (Fin k ⊕ Finset (Fin k)) = k + 2 ^ k := by simp
    omega
  · rw [zubrilinaGraph_fractionalEdgeMetricDim_eq hk]
    simp
  · rw [zubrilinaGraph_fractionalMetricDim_eq hk, zubrilinaGraph_fractionalEdgeMetricDim_eq hk]
    have hpowR : (2 : ℝ) * (k : ℝ) * ((m : ℝ) + 1) < (2 : ℝ) ^ k := by exact_mod_cast hpow
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  · rw [zubrilinaGraph_fractionalMetricDim_eq hk, zubrilinaGraph_fractionalEdgeMetricDim_eq hk]
    have hpowR : (2 : ℝ) * (k : ℝ) * ((m : ℝ) + 1) < (2 : ℝ) ^ k := by exact_mod_cast hpow
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hM_lt : M < (m : ℝ) := (le_max_left M 1).trans_lt hm
    rw [lt_div_iff₀ hk_pos]
    nlinarith

end UpperBoundSeparation

end Papers.arxiv_2103_07375
