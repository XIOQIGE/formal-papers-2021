module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Arbelo, Ashley Armbruster, Jieqi Di,
   Nicholas Hanson, Nathan Shank, "On proportional network connectivity", arXiv:2106.16242 (v1),
   https://arxiv.org/abs/2106.16242. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2106_16242.Defs
public import Papers.arxiv_2106_16242.GeneralClasses

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Minimum Extremal Proportional Network Connectivity over $G(n, m)$

Formalizes Sections 4.0–4.2 of José Arbelo, Ashley Armbruster, Jieqi Di, Nicholas Hanson, and
Nathan Shank, *On proportional network connectivity* (`arXiv:2106.16242v1`), establishing the
maximum edge count of a failure-state graph and determining exact formulas for the minimum
component order proportion vertex and edge connectivities `covMin` and `coeMin` over $G(n, m)$.

## Main declarations

- **Subgraph and single-edge extension helpers**:
  `Papers.arxiv_2106_16242.exists_subgraph_card_eq`,
  `Papers.arxiv_2106_16242.exists_supergraph_add_edge`.
- **Maximal failure-state edge bound and construction**:
  `Papers.arxiv_2106_16242.card_edgeFinset_le_of_isFailureState`,
  `Papers.arxiv_2106_16242.exists_isFailureState_card_edgeFinset_eq`,
  `Papers.arxiv_2106_16242.exists_isFailureState_mem_graphClass`,
  `Papers.arxiv_2106_16242.lemma_4_4_disjoint_union_counterexample`.
- **Basic properties of `covMin` (with maximum-value erratum repair)**:
  `Papers.arxiv_2106_16242.covMin_mono`,
  `Papers.arxiv_2106_16242.covMin_succ_le`,
  `Papers.arxiv_2106_16242.covMin_eq_zero_of_le`,
  `Papers.arxiv_2106_16242.covMin_le_sub_floor`,
  `Papers.arxiv_2106_16242.covMin_choose_two`,
  `Papers.arxiv_2106_16242.covMin_max_counterexample`.
- **Threshold characterization of `covMin`**:
  `Papers.arxiv_2106_16242.covMinThreshold`,
  `Papers.arxiv_2106_16242.covMinThreshold_def`,
  `Papers.arxiv_2106_16242.covMinThreshold_apply`,
  `Papers.arxiv_2106_16242.covMin_eq_zero_of_le_threshold`,
  `Papers.arxiv_2106_16242.covMin_eq_of_threshold_lt_le`,
  `Papers.arxiv_2106_16242.covMin_eq_threshold`.
- **Piecewise closed form for `covMin` (with off-by-one erratum repair)**:
  `Papers.arxiv_2106_16242.covMinBlockC`,
  `Papers.arxiv_2106_16242.covMinBlockC_def`,
  `Papers.arxiv_2106_16242.covMinBlockC_apply`,
  `Papers.arxiv_2106_16242.covMinBlockC_eq_covMinThreshold`,
  `Papers.arxiv_2106_16242.covMin_piecewise`,
  `Papers.arxiv_2106_16242.covMin_piecewise_counterexample_gap`,
  `Papers.arxiv_2106_16242.covMin_piecewise_counterexample_overlap`.
- **Basic properties and closed form for `coeMin`**:
  `Papers.arxiv_2106_16242.coeMin_mono`,
  `Papers.arxiv_2106_16242.coeMin_succ_le`,
  `Papers.arxiv_2106_16242.coeMin_eq_zero_of_le`,
  `Papers.arxiv_2106_16242.coeMin_le_sub`,
  `Papers.arxiv_2106_16242.coeMin_choose_two`,
  `Papers.arxiv_2106_16242.coeMin_eq`,
  `Papers.arxiv_2106_16242.coeMin_eq_ite`.

## Source correspondence

- `NetworkConnectivity.tex` (`arXiv:2106.16242v1`), Sections 4.0–4.2
  (lines 294–464):
  - Lemma 4.4 (`\label{maxedgefailurestate}`, lines 294–309): maximal failure-state edge bound
    and disjoint-clique construction.
  - Lemma 4.5 (`\label{covminprop}`, lines 318–338): monotonicity, unit-step growth, zero-value
    threshold, and maximum value of $CO_v^{r^-}(G(n, m))$.
  - Theorem 4.6 (`\label{covmin}`, lines 356–384): threshold characterization of
    $CO_v^{r^-}(G(n, m))$.
  - Theorem 4.7 (lines 387–411): piecewise closed form for $CO_v^{r^-}(G(n, m))$.
  - Lemma 4.8 (`\label{coeminprop}`, lines 417–439) and Theorem 4.9 (lines 444–464): basic
    properties and closed form for $CO_e^{r^-}(G(n, m))$.

## Formalization Notes

- In Lemma 4.4 (line 295), the prose reverses the roles of $p$ and $\lfloor rn \rfloor$, writing
  "the disjoint union of $\lfloor rn \rfloor$ copies of $K_p$ with $K_q$" whereas the edge bound
  $p \binom{\lfloor rn \rfloor}{2} + \binom{q}{2}$ and the proof construct $p$ copies of
  $K_{\lfloor rn \rfloor}$ together with $K_q$; `lemma_4_4_disjoint_union_counterexample` refutes
  the swapped construction at $n = 6, r = 1 / 3$.
- In Lemma 4.5(d) (lines 324 and 336), the maximum of $CO_v^{r^-}(G(n, m))$ is stated as
  $n - \lfloor n / \lfloor rn \rfloor \rfloor$ instead of $CO_v^r(K_n) = n - \lfloor rn \rfloor$;
  `covMin_max_counterexample` refutes the stated formula at $n = 6, r = 1 / 2$ and
  `covMin_choose_two` proves the repaired identity.
- In Theorem 4.7 (line 393), the second branch indexes $0 < t \le q$ with
  $A + t p \lfloor rn \rfloor < m \le A + (t + 1) p \lfloor rn \rfloor$, leaving
  $(A, A + p \lfloor rn \rfloor]$ uncovered and overlapping $(B, C_{2,1}]$ when $q \ge 1$;
  `covMin_piecewise_counterexample_gap` ($n = 5, r = 1 / 2, m = 4$) and
  `covMin_piecewise_counterexample_overlap` ($n = 5, r = 1 / 2, m = 9$) exhibit both discrepancies,
  and `covMin_piecewise` proves the repaired theorem with $1 \le t \le q$ and
  $A + (t - 1) p \lfloor rn \rfloor < m \le A + t p \lfloor rn \rfloor$.
-/

@[expose] public section

namespace Papers.arxiv_2106_16242

open SimpleGraph

/-! ### Auxiliary Combinatorial and Graph Helpers -/

private lemma int_two_mul_choose_two (x : ℕ) :
    (2 : ℤ) * ((Nat.choose x 2 : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
    have hnat : 2 * Nat.choose x 2 = x * (x - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd]
    have hint : ((2 * Nat.choose x 2 : ℕ) : ℤ) = ((x * (x - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast at hint
    rw [hint]
    zify [hx1]

private def maxFailureGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.1 / k = v.1 / k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma hasComponentOrderBound_maxFailureGraph {n k : ℕ} (hk : 1 ≤ k) :
    HasComponentOrderBound (maxFailureGraph n k) k := by
  rw [hasComponentOrderBound_nat_iff]
  intro C
  obtain ⟨v, rfl⟩ := C.exists_rep
  have hreach : ∀ w : Fin n, (maxFailureGraph n k).Reachable v w → v.1 / k = w.1 / k := by
    rintro w ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact h.2.trans ih
  let g : ((maxFailureGraph n k).connectedComponentMk v).supp → Fin k := fun w ↦
    ⟨w.1.1 % k, Nat.mod_lt w.1.1 hk⟩
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ hw
    have hmod : w₁.1.1 % k = w₂.1.1 % k := Fin.ext_iff.mp hw
    have hdiv₁ : v.1 / k = w₁.1.1 / k :=
      hreach w₁.1 (SimpleGraph.ConnectedComponent.exact w₁.2.symm)
    have hdiv₂ : v.1 / k = w₂.1.1 / k :=
      hreach w₂.1 (SimpleGraph.ConnectedComponent.exact w₂.2.symm)
    have h1 := Nat.div_add_mod w₁.1.1 k
    have h2 := Nat.div_add_mod w₂.1.1 k
    rw [← hdiv₁] at h1
    rw [← hdiv₂] at h2
    exact Subtype.ext (Fin.ext (by omega))
  exact (Nat.card_le_card_of_injective g hg_inj).trans_eq (Nat.card_fin k)

private lemma card_edgeFinset_maxFailureGraph {n k p q : ℕ}
    (hk : 1 ≤ k) (hpq : n = p * k + q) (hq : q < k) :
    let _ := Classical.decRel (maxFailureGraph n k).Adj
    (maxFailureGraph n k).edgeFinset.card = p * Nat.choose k 2 + Nat.choose q 2 := by
  classical
  have hdeg_lt : ∀ v : Fin n, v.1 < p * k → (maxFailureGraph n k).degree v = k - 1 := by
    intro v hv_lt
    let t := v.1 / k
    have ht_lt : t < p := (Nat.div_lt_iff_lt_mul hk).mpr hv_lt
    let f : Fin k → Fin n := fun j ↦
      ⟨t * k + j.1, by
        have hj : j.1 < k := j.2
        have hmul := Nat.mul_le_mul_right k (by omega : t + 1 ≤ p)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega⟩
    have hfib : (Finset.univ.filter fun w : Fin n ↦ w.1 / k = t).card = k := by
      refine Finset.card_eq_of_bijective (fun i hi ↦ f ⟨i, hi⟩) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hdiv_mod := Nat.div_add_mod w.1 k
        have ht_eq : t = w.1 / k := hw.2.symm
        rw [← ht_eq, Nat.mul_comm k t] at hdiv_mod
        refine ⟨w.1 % k, Nat.mod_lt w.1 hk, ?_⟩
        dsimp only [f]
        exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [f]
        rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hi, zero_add]
      · intro i j _ _ h
        have hval := Fin.ext_iff.mp h
        dsimp only [f] at hval
        omega
    have hnf : (maxFailureGraph n k).neighborFinset v =
        (Finset.univ.filter fun w : Fin n ↦ w.1 / k = t).erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter]
      simp only [maxFailureGraph, Finset.mem_univ, true_and, ne_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, h2.symm⟩⟩
    have hv_mem : v ∈ Finset.univ.filter (fun w : Fin n ↦ w.1 / k = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem hv_mem, hfib]
  have hdeg_ge : ∀ v : Fin n, p * k ≤ v.1 → (maxFailureGraph n k).degree v = q - 1 := by
    intro v hv_ge
    have hv_div : v.1 / k = p := by
      have hvn : v.1 < n := v.2
      rw [Nat.div_eq_of_lt_le hv_ge]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    let f : Fin q → Fin n := fun j ↦ ⟨p * k + j.1, by have hj := j.2; omega⟩
    have hfib : (Finset.univ.filter fun w : Fin n ↦ w.1 / k = p).card = q := by
      refine Finset.card_eq_of_bijective (fun i hi ↦ f ⟨i, hi⟩) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hwn : w.1 < n := w.2
        have hdiv_mod := Nat.div_add_mod w.1 k
        have hw_div : w.1 / k = p := hw.2
        rw [hw_div, Nat.mul_comm k p] at hdiv_mod
        refine ⟨w.1 % k, by omega, ?_⟩
        dsimp only [f]
        exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [f]
        rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega : i < k), zero_add]
      · intro i j _ _ h
        have hval := Fin.ext_iff.mp h
        dsimp only [f] at hval
        omega
    have hnf : (maxFailureGraph n k).neighborFinset v =
        (Finset.univ.filter fun w : Fin n ↦ w.1 / k = p).erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter]
      simp only [maxFailureGraph, Finset.mem_univ, true_and, ne_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, hv_div ▸ h2.symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, hv_div ▸ h2.symm⟩⟩
    have hv_mem : v ∈ Finset.univ.filter (fun w : Fin n ↦ w.1 / k = p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_div⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem hv_mem, hfib]
  have hlow_card : (Finset.univ.filter fun v : Fin n ↦ v.1 < p * k).card = p * k := by
    refine Finset.card_eq_of_bijective (fun i hi ↦ ⟨i, by omega⟩) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact ⟨v.1, hv.2, Fin.ext rfl⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i j _ _ h
      exact Fin.ext_iff.mp h
  have hhigh_card : (Finset.univ.filter fun v : Fin n ↦ ¬v.1 < p * k).card = q := by
    have hadd := Finset.card_filter_add_card_filter_not
      (fun v : Fin n ↦ v.1 < p * k) (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin, hlow_card] at hadd
    omega
  have hsum_deg : ∑ v : Fin n, (maxFailureGraph n k).degree v = p * k * (k - 1) + q * (q - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n ↦ v.1 < p * k)]
    have h1 : ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < p * k),
        (maxFailureGraph n k).degree v = p * k * (k - 1) :=
      (Finset.sum_congr rfl fun v hv ↦ hdeg_lt v (Finset.mem_filter.mp hv).2).trans
        (by rw [Finset.sum_const, hlow_card, smul_eq_mul])
    have h2 : ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ ¬v.1 < p * k),
        (maxFailureGraph n k).degree v = q * (q - 1) :=
      (Finset.sum_congr rfl fun v hv ↦
        hdeg_ge v (not_lt.mp (Finset.mem_filter.mp hv).2)).trans
        (by rw [Finset.sum_const, hhigh_card, smul_eq_mul])
    rw [h1, h2]
  have hhand := (maxFailureGraph n k).sum_degrees_eq_twice_card_edges
  have hc_k : 2 * Nat.choose k 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hc_q : 2 * Nat.choose q 2 = q * (q - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd]
  have h2 : 2 * (maxFailureGraph n k).edgeFinset.card =
      2 * (p * Nat.choose k 2 + Nat.choose q 2) := by
    calc 2 * (maxFailureGraph n k).edgeFinset.card
        = ∑ v : Fin n, (maxFailureGraph n k).degree v := hhand.symm
      _ = p * k * (k - 1) + q * (q - 1) := hsum_deg
      _ = p * (2 * Nat.choose k 2) + 2 * Nat.choose q 2 := by rw [hc_k, hc_q, mul_assoc]
      _ = 2 * (p * Nat.choose k 2 + Nat.choose q 2) := by ring
  exact Nat.mul_left_cancel (by norm_num) h2

private lemma card_edgeFinset_le_of_hasComponentOrderBound {V : Type*} [Fintype V]
    (H : SimpleGraph V) [Fintype H.edgeSet] {K : ℕ} (hK : 1 ≤ K)
    (hH : HasComponentOrderBound H K) :
    H.edgeFinset.card ≤
      (Fintype.card V / K) * Nat.choose K 2 + Nat.choose (Fintype.card V % K) 2 := by
  classical
  have hfinC : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [hasComponentOrderBound_nat_iff] at hH
  have hcomp_edges : ∀ C : H.ConnectedComponent,
      C.toSimpleGraph.edgeSet.ncard ≤ Nat.choose C.supp.ncard 2 := by
    intro C
    have hfinCs : Fintype C := Fintype.ofFinite _
    rw [← SimpleGraph.coe_edgeFinset C.toSimpleGraph, Set.ncard_coe_finset]
    calc C.toSimpleGraph.edgeFinset.card
        ≤ Nat.choose (Fintype.card C) 2 :=
          SimpleGraph.card_edgeFinset_le_card_choose_two (G := C.toSimpleGraph)
      _ = Nat.choose C.supp.ncard 2 := by rw [← Nat.card_eq_fintype_card, C.ncard_supp]
  have hsum_supp : ∑ C : H.ConnectedComponent, C.supp.ncard = Fintype.card V := by
    rw [SimpleGraph.sum_connectedComponent_ncard_supp H, Nat.card_eq_fintype_card]
  have hconv := sum_choose_two_le_of_sum_eq_of_le (fun C : H.ConnectedComponent ↦ C.supp.ncard)
    hK hsum_supp (fun C ↦ hH C) (Nat.div_add_mod' (Fintype.card V) K).symm (Nat.mod_lt _ hK)
  calc H.edgeFinset.card
      = H.edgeSet.ncard := by rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
    _ = ∑ C : H.ConnectedComponent, C.toSimpleGraph.edgeSet.ncard :=
        (SimpleGraph.sum_connectedComponent_ncard_edgeSet H).symm
    _ ≤ ∑ C : H.ConnectedComponent, Nat.choose C.supp.ncard 2 :=
        Finset.sum_le_sum fun C _ ↦ hcomp_edges C
    _ ≤ (Fintype.card V / K) * Nat.choose K 2 + Nat.choose (Fintype.card V % K) 2 := hconv

/-- Every graph on `Fin n` with `M` edges contains a spanning subgraph on `Fin n` with `m ≤ M`
edges. -/
theorem exists_subgraph_card_eq {n m M : ℕ} (G₀ : SimpleGraph (Fin n))
    [Fintype G₀.edgeSet] (hM : G₀.edgeFinset.card = M) (hm : m ≤ M) :
    ∃ G : SimpleGraph (Fin n), G ≤ G₀ ∧ G ∈ GraphClass n m := by
  classical
  obtain ⟨Ekeep, hsub, hcard⟩ := Finset.exists_subset_card_eq (hm.trans_eq hM.symm)
  let E' : Finset (Sym2 (Fin n)) := G₀.edgeFinset \ Ekeep
  let G : SimpleGraph (Fin n) := G₀.deleteEdges (E' : Set (Sym2 (Fin n)))
  refine ⟨G, SimpleGraph.deleteEdges_le _, ?_⟩
  rw [mem_graphClass_iff_ncard]
  have hE'sub : (E' : Set (Sym2 (Fin n))) ⊆ G₀.edgeSet := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (Finset.sdiff_subset he)
  rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff hE'sub (Set.toFinite _),
    ← SimpleGraph.coe_edgeFinset G₀, Set.ncard_coe_finset, Set.ncard_coe_finset, hM]
  have hE'card : E'.card = M - m := by
    rw [Finset.card_sdiff_of_subset hsub, hM, hcard]
  omega

/-- Every graph on `Fin n` with `m` edges (`m + 1 ≤ Nat.choose n 2`) extends by one edge `e`
to a supergraph in `GraphClass n (m + 1)` whose deletion of `e` recovers the original graph. -/
theorem exists_supergraph_add_edge {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : G ∈ GraphClass n m) (hm : m + 1 ≤ Nat.choose n 2) :
    ∃ (G' : SimpleGraph (Fin n)) (e : Sym2 (Fin n)),
      G' ∈ GraphClass n (m + 1) ∧ e ∈ G'.edgeSet ∧ G'.deleteEdges {e} = G := by
  classical
  rw [mem_graphClass_iff] at hG
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have hsdiff_pos : 0 < ((⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset).card := by
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    rw [Finset.card_sdiff_of_subset hsub, htop, hG]
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
  obtain ⟨he_top, he_not_G⟩ := he
  let G' : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {e}
  have hnotdiag : ¬e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ he_top
  have hdisj : Disjoint ({e} : Set (Sym2 (Fin n))) Sym2.diagSet := by
    rw [Set.disjoint_singleton_left]
    exact hnotdiag
  have hedgeSet : G'.edgeSet = insert e G.edgeSet := by
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left,
      Set.union_singleton]
  have hG'mem : G' ∈ GraphClass n (m + 1) := by
    rw [mem_graphClass_iff_ncard, hedgeSet, Set.ncard_insert_of_notMem he_not_G (Set.toFinite _),
      ← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset, hG]
  have he_G' : e ∈ G'.edgeSet := by
    rw [hedgeSet]
    exact Set.mem_insert e G.edgeSet
  have hdel : G'.deleteEdges {e} = G := by
    rw [← SimpleGraph.edgeSet_inj, SimpleGraph.edgeSet_deleteEdges, hedgeSet,
      Set.insert_sdiff_self_of_notMem he_not_G]
  exact ⟨G', e, hG'mem, he_G', hdel⟩

/-! ### 1. Maximal Failure-State Edge Bound and Construction (Lemma 4.4) -/

/-- Any simple graph on `Fin n` in a failure state at proportion `r > 0` has at most
`p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2` edges, where
`n = p * Nat.floor (r * n) + q` with `q < Nat.floor (r * n)`. -/
theorem card_edgeFinset_le_of_isFailureState {n p q : ℕ} {r : ℝ} {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] (hr : 0 < r) (hpq : n = p * Nat.floor (r * n) + q)
    (hq : q < Nat.floor (r * n)) (hG : IsFailureState r G) :
    G.edgeFinset.card ≤ p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2 := by
  have hrn : 0 ≤ r * n := mul_nonneg hr.le (Nat.cast_nonneg n)
  set K := Nat.floor (r * n)
  have hK : 1 ≤ K := by omega
  rw [isFailureState_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff G hrn] at hG
  have hbound := card_edgeFinset_le_of_hasComponentOrderBound G hK hG
  have hdiv : Fintype.card (Fin n) / K = p := by
    rw [Fintype.card_fin, hpq, mul_comm p K, Nat.mul_add_div hK, Nat.div_eq_of_lt hq, add_zero]
  have hmod : Fintype.card (Fin n) % K = q := by
    rw [Fintype.card_fin, hpq, mul_comm p K, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  rwa [hdiv, hmod] at hbound

/-- For any `r > 0` and `n = p * Nat.floor (r * n) + q` with `q < Nat.floor (r * n)`, there exists
a failure-state graph on `Fin n` achieving `p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2`
edges. -/
theorem exists_isFailureState_card_edgeFinset_eq {n p q : ℕ} {r : ℝ} (hr : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n)) :
    ∃ G : SimpleGraph (Fin n), IsFailureState r G ∧
      let _ := Classical.decRel G.Adj
      G.edgeFinset.card = p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2 := by
  classical
  have hrn : 0 ≤ r * n := mul_nonneg hr.le (Nat.cast_nonneg n)
  set K := Nat.floor (r * n)
  have hK : 1 ≤ K := by omega
  refine ⟨maxFailureGraph n K, ?_, ?_⟩
  · rw [isFailureState_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn]
    exact hasComponentOrderBound_maxFailureGraph hK
  · dsimp only
    exact card_edgeFinset_maxFailureGraph hK hpq hq

/-- Packaging of the maximal failure-state construction as membership in `GraphClass`. -/
theorem exists_isFailureState_mem_graphClass {n p q : ℕ} {r : ℝ} (hr : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n)) :
    ∃ G : SimpleGraph (Fin n), IsFailureState r G ∧
      G ∈ GraphClass n (p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2) := by
  classical
  obtain ⟨G, hfail, hcard⟩ := exists_isFailureState_card_edgeFinset_eq hr hpq hq
  refine ⟨G, hfail, ?_⟩
  rw [mem_graphClass_iff]
  exact hcard

/-- Counterexample refuting the literal prose swap ("disjoint union of `⌊rn⌋` copies of `K_p` with
`K_q`") at `n = 6, r = 1 / 3` (`⌊rn⌋ = 2, p = 3, q = 0`): `2` disjoint copies of `K_3` is not in a
failure state and has `6` edges, whereas the maximal failure state (`3` disjoint copies of `K_2`)
has `3` edges. -/
theorem lemma_4_4_disjoint_union_counterexample :
    let r : ℝ := 1 / 3
    let k := Nat.floor (r * 6)
    let p := 6 / k
    let q := 6 % k
    let Gswap : SimpleGraph (Fin 6) :=
      { Adj := fun u v ↦ u ≠ v ∧ u.1 / p = v.1 / p
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    k = 2 ∧ p = 3 ∧ q = 0 ∧
      ¬IsFailureState r Gswap ∧
      (let _ := Classical.decRel Gswap.Adj; Gswap.edgeFinset.card = 6) ∧
      p * Nat.choose k 2 + Nat.choose q 2 = 3 := by
  classical
  have hk : Nat.floor ((1 / 3 : ℝ) * 6) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hp : 6 / Nat.floor ((1 / 3 : ℝ) * 6) = 3 := by rw [hk]
  have hq : 6 % Nat.floor ((1 / 3 : ℝ) * 6) = 0 := by rw [hk]
  let Gswap : SimpleGraph (Fin 6) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.1 / (6 / Nat.floor ((1 / 3 : ℝ) * 6)) =
        v.1 / (6 / Nat.floor ((1 / 3 : ℝ) * 6))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hGswap_eq : Gswap = maxFailureGraph 6 3 := by
    ext u v
    simp only [Gswap, maxFailureGraph, hp]
  have hnotfail : ¬IsFailureState (1 / 3 : ℝ) Gswap := by
    rw [isFailureState_iff, Fintype.card_fin, hasComponentOrderBound_iff]
    push Not
    let C := Gswap.connectedComponentMk (0 : Fin 6)
    refine ⟨C, ?_⟩
    let f : Fin 3 → C.supp := fun i ↦
      ⟨⟨i.1, by omega⟩, SimpleGraph.ConnectedComponent.sound (by
        have hi3 : i.1 < 3 := i.2
        by_cases hi : i.1 = 0
        · have heq : (⟨i.1, by omega⟩ : Fin 6) = 0 := Fin.ext hi
          rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hi (Fin.ext_iff.mp h), by
            dsimp only
            rw [hp]
            omega⟩)⟩
    have hf_inj : Function.Injective f := by
      intro i j h
      exact Fin.ext (congrArg (fun x : C.supp ↦ x.1.1) h)
    have hcard_ge : 3 ≤ Nat.card C.supp :=
      (Nat.card_fin 3).symm.trans_le (Nat.card_le_card_of_injective f hf_inj)
    have hcast : (3 : ℝ) ≤ (Nat.card C.supp : ℝ) := by exact_mod_cast hcard_ge
    linarith
  have hcard :
      let _ := Classical.decRel Gswap.Adj
      Gswap.edgeFinset.card = 6 := by
    dsimp only
    have hinst :
        @SimpleGraph.fintypeEdgeSet (Fin 6) Gswap _ (Classical.decRel Gswap.Adj) =
          @SimpleGraph.fintypeEdgeSet (Fin 6) Gswap _ (fun a b ↦ instDecidableAnd) :=
      Subsingleton.elim _ _
    rw [hinst, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
    have hncard : Gswap.edgeSet.ncard = (maxFailureGraph 6 3).edgeSet.ncard :=
      congrArg (fun X : SimpleGraph (Fin 6) ↦ X.edgeSet.ncard) hGswap_eq
    rw [hncard, ← Set.fintypeCard_eq_ncard, ← SimpleGraph.edgeFinset_card,
      card_edgeFinset_maxFailureGraph (n := 6) (k := 3) (p := 2) (q := 0)
        (by omega) (by omega) (by omega)]
    norm_num
  refine ⟨hk, hp, hq, hnotfail, hcard, ?_⟩
  rw [hk]
  norm_num

/-! ### 2. Basic Properties of `covMin` (Lemma 4.5, with Maximum-Value Erratum Repair) -/

/-- `covMin r n` is monotone nondecreasing in the edge count `m` for `m ≤ Nat.choose n 2`. -/
theorem covMin_mono (r : ℝ) {n m : ℕ} (hm : m + 1 ≤ Nat.choose n 2) :
    covMin r n m ≤ covMin r n (m + 1) := by
  classical
  obtain ⟨G', hG', hcov⟩ := exists_cov_eq_covMin r n (m + 1) hm
  rw [mem_graphClass_iff] at hG'
  have hpos : 0 < G'.edgeFinset.card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  let G := G'.deleteEdges {e}
  have he_set : e ∈ G'.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hG : G ∈ GraphClass n m := by
    rw [mem_graphClass_iff_ncard]
    dsimp only [G]
    rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he_set,
      ← SimpleGraph.coe_edgeFinset G', Set.ncard_coe_finset, hG']
    omega
  calc covMin r n m ≤ cov r G := covMin_le hG
    _ ≤ cov r G' := cov_mono_graph r (SimpleGraph.deleteEdges_le _)
    _ = covMin r n (m + 1) := hcov

private lemma covMin_mono_of_le (r : ℝ) {n m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ Nat.choose n 2) :
    covMin r n m₁ ≤ covMin r n m₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d := ⟨m₂ - m₁, by omega⟩
  clear hle
  induction d with
  | zero => simp
  | succ d ih => exact (ih (by omega)).trans (covMin_mono r (by omega))

/-- Increasing `m` by `1` increases `covMin r n m` by at most `1`. -/
theorem covMin_succ_le (r : ℝ) {n m : ℕ} (hm : m + 1 ≤ Nat.choose n 2) :
    covMin r n (m + 1) ≤ covMin r n m + 1 := by
  obtain ⟨G, hG, hcov⟩ := exists_cov_eq_covMin r n m (by omega)
  obtain ⟨G', e, hG', _, hdel⟩ := exists_supergraph_add_edge G hG hm
  calc covMin r n (m + 1) ≤ cov r G' := covMin_le hG'
    _ ≤ cov r (G'.deleteEdges {e}) + 1 := cov_deleteEdge_le r G' e
    _ = cov r G + 1 := by rw [hdel]
    _ = covMin r n m + 1 := by rw [hcov]

/-- For `m ≤ p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2`, `covMin r n m = 0`. -/
theorem covMin_eq_zero_of_le {n m p q : ℕ} {r : ℝ} (hr : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n))
    (hm : m ≤ p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2) :
    covMin r n m = 0 := by
  classical
  obtain ⟨Gmax, hfail, hcard⟩ := exists_isFailureState_card_edgeFinset_eq hr hpq hq
  obtain ⟨G, hle, hG⟩ := exists_subgraph_card_eq Gmax hcard hm
  have hrn : 0 ≤ r * Fintype.card (Fin n) := mul_nonneg hr.le (Nat.cast_nonneg _)
  have hfailG : IsFailureState r G := by
    rw [isFailureState_iff] at hfail ⊢
    exact hfail.mono_graph hle
  have hcov0 : cov r G = 0 := (cov_eq_zero_iff_isFailureState r G hrn).mpr hfailG
  exact Nat.eq_zero_of_le_zero ((covMin_le hG).trans_eq hcov0)

/-- For `0 ≤ r`, `covMin r n (Nat.choose n 2) = n - Nat.floor (r * n)` (repairing the
maximum-value formula by replacing `n / Nat.floor (r * n)` with `Nat.floor (r * n)`). -/
theorem covMin_choose_two {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    covMin r n (Nat.choose n 2) = n - Nat.floor (r * n) := by
  classical
  have htop_mem : (⊤ : SimpleGraph (Fin n)) ∈ GraphClass n (Nat.choose n 2) := by
    rw [mem_graphClass_iff]
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  refine le_antisymm ?_ ?_
  · exact (covMin_le htop_mem).trans_eq (cov_completeGraph hr0)
  · rw [le_covMin_iff r n (Nat.choose n 2) le_rfl]
    intro G hG
    rw [mem_graphClass_iff] at hG
    have htop_card : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    have heq : G = ⊤ := by
      rw [← SimpleGraph.edgeFinset_inj]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq, cov_completeGraph hr0]

/-- For `0 ≤ r` and `m ≤ Nat.choose n 2`, `covMin r n m ≤ n - Nat.floor (r * n)`. -/
theorem covMin_le_sub_floor {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hm : m ≤ Nat.choose n 2) :
    covMin r n m ≤ n - Nat.floor (r * n) :=
  (covMin_mono_of_le r hm le_rfl).trans_eq (covMin_choose_two hr0)

/-- Counterexample refuting the unadjusted maximum-value formula at `n = 6, r = 1 / 2`: the true
maximum is `3`, whereas `6 - 6 / Nat.floor ((1 / 2 : ℝ) * 6)` evaluates to `4`. -/
theorem covMin_max_counterexample :
    covMin (1 / 2 : ℝ) 6 (Nat.choose 6 2) = 3 ∧
      6 - 6 / Nat.floor ((1 / 2 : ℝ) * 6) = 4 := by
  have hfl : Nat.floor ((1 / 2 : ℝ) * 6) = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hfl_cast : Nat.floor ((1 / 2 : ℝ) * ((6 : ℕ) : ℝ)) = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [covMin_choose_two (by norm_num), hfl_cast]
  · rw [hfl]

/-! ### 3. Threshold Characterization of `covMin` (Theorem 4.6) -/

/-- Threshold edge function `f(k)` governing the jumps of `covMin r n m`. -/
noncomputable def covMinThreshold (r : ℝ) (n k : ℕ) : ℕ :=
  let K := Nat.floor (r * n)
  k * (n - k) + Nat.choose k 2 + ((n - k) / K) * Nat.choose K 2 + Nat.choose ((n - k) % K) 2

/-- Definitional expansion of `covMinThreshold`. -/
lemma covMinThreshold_def (r : ℝ) (n k : ℕ) :
    covMinThreshold r n k =
      (let K := Nat.floor (r * n)
      k * (n - k) + Nat.choose k 2 + ((n - k) / K) * Nat.choose K 2 +
        Nat.choose ((n - k) % K) 2) :=
  rfl

/-- Unfolding lemma for `covMinThreshold`. -/
@[simp, grind =]
theorem covMinThreshold_apply (r : ℝ) (n k : ℕ) :
    covMinThreshold r n k =
      k * (n - k) + Nat.choose k 2 + ((n - k) / Nat.floor (r * n)) *
        Nat.choose (Nat.floor (r * n)) 2 + Nat.choose ((n - k) % Nat.floor (r * n)) 2 :=
  rfl

private lemma choose_two_add (a b : ℕ) :
    Nat.choose (a + b) 2 = a * b + Nat.choose a 2 + Nat.choose b 2 := by
  have h2 : ((2 * Nat.choose (a + b) 2 : ℕ) : ℤ) =
      ((2 * (a * b + Nat.choose a 2 + Nat.choose b 2) : ℕ) : ℤ) := by
    calc ((2 * Nat.choose (a + b) 2 : ℕ) : ℤ)
        = (2 : ℤ) * ((Nat.choose (a + b) 2 : ℕ) : ℤ) := by push_cast; rfl
      _ = ((a + b : ℕ) : ℤ) * (((a + b : ℕ) : ℤ) - 1) := int_two_mul_choose_two (a + b)
      _ = (a : ℤ) * ((a : ℤ) - 1) + (b : ℤ) * ((b : ℤ) - 1) + 2 * (a : ℤ) * (b : ℤ) := by
          push_cast; ring
      _ = (2 : ℤ) * ((Nat.choose a 2 : ℕ) : ℤ) + (2 : ℤ) * ((Nat.choose b 2 : ℕ) : ℤ) +
            2 * (a : ℤ) * (b : ℤ) := by
          rw [← int_two_mul_choose_two a, ← int_two_mul_choose_two b]
      _ = ((2 * (a * b + Nat.choose a 2 + Nat.choose b 2) : ℕ) : ℤ) := by
          push_cast; ring
  exact Nat.mul_left_cancel (by norm_num) (Int.ofNat.inj h2)

private lemma card_sdiff_top_induce_compl {n : ℕ} (U : Finset (Fin n)) :
    ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U).card =
      Uᶜ.card * U.card + Nat.choose Uᶜ.card 2 := by
  classical
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have hpart := Finset.card_filter_add_card_filter_not
    (fun e : Sym2 (Fin n) ↦ e.toFinset ⊆ U) (s := (⊤ : SimpleGraph (Fin n)).edgeFinset)
  have hin : ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ e.toFinset ⊆ U).card =
      Nat.choose U.card 2 := by
    rw [SimpleGraph.card_filter_edgeFinset_toFinset_subset, SimpleGraph.edgeFinset_card,
      Set.fintypeCard_eq_ncard, SimpleGraph.induce_top, ← Set.fintypeCard_eq_ncard,
      ← SimpleGraph.edgeFinset_card]
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := U)
  have hn : n = Uᶜ.card + U.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    exact hadd.symm
  have hchoose : Nat.choose n 2 =
      Uᶜ.card * U.card + Nat.choose Uᶜ.card 2 + Nat.choose U.card 2 := by
    conv_lhs => rw [hn]
    exact choose_two_add Uᶜ.card U.card
  omega

private lemma floor_lt_of_lt_one {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hk : 1 ≤ Nat.floor (r * n)) :
    Nat.floor (r * n) < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_nat
  · simp at hk
  · have hle : (Nat.floor (r * n) : ℝ) ≤ r * n :=
      Nat.floor_le (mul_nonneg hr0.le (Nat.cast_nonneg n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_nat
    have hlt : (Nat.floor (r * n) : ℝ) < (n : ℝ) := by
      calc (Nat.floor (r * n) : ℝ) ≤ r * n := hle
        _ < 1 * n := mul_lt_mul_of_pos_right hr1 hn_pos
        _ = n := one_mul _
    exact Nat.cast_lt.mp hlt

private lemma card_edgeFinset_le_threshold_of_cov_le {n k : ℕ} {r : ℝ}
    (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (hr0 : 0 < r) (hr1 : r < 1) (hk_floor : 1 ≤ Nat.floor (r * n))
    (hk_le : k ≤ n - Nat.floor (r * n)) (hcov : cov r G ≤ k) :
    G.edgeFinset.card ≤ covMinThreshold r n k := by
  classical
  have hinst :
      @SimpleGraph.fintypeEdgeSet (Fin n) G _ (Classical.decRel G.Adj) = ‹Fintype G.edgeSet› :=
    Subsingleton.elim _ _
  set K := Nat.floor (r * n)
  have hKeq : Nat.floor (r * n) = K := rfl
  have hK_lt : K < n := floor_lt_of_lt_one hr0 hr1 hk_floor
  have hk_n : k ≤ n := by omega
  obtain ⟨S, hS, hScard⟩ := exists_isVertexDisconnectingSet_card_eq_cov r G
  have hdiff_le : k - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
  let S' := S ∪ T
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
    (Finset.mem_sdiff.mp (hTsub hxT)).2 hxS
  have hS'card : S'.card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  have hS' : IsVertexDisconnectingSet r G S' := hS.mono_set Finset.subset_union_left
  let U : Finset (Fin n) := Finset.univ \ S'
  have hU_compl : Uᶜ = S' := by
    ext x
    simp [U]
  have hU_card : U.card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S'), Finset.card_univ, Fintype.card_fin,
      hS'card]
  have hU_set : (U : Set (Fin n)) = (S'ᶜ : Set (Fin n)) := by
    ext x
    simp [U]
  have hrn : 0 ≤ r * n := mul_nonneg hr0.le (Nat.cast_nonneg n)
  rw [isVertexDisconnectingSet_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn,
    ← hU_set] at hS'
  have hin_le : (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U).card ≤
      ((n - k) / K) * Nat.choose K 2 + Nat.choose ((n - k) % K) 2 := by
    have hin_eq : (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U).card =
        (G.induce (U : Set (Fin n))).edgeFinset.card := by
      rw [← hinst]
      exact SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) U
    rw [hin_eq]
    have hbound := card_edgeFinset_le_of_hasComponentOrderBound (G.induce (U : Set (Fin n)))
      hk_floor hS'
    have hcardU : Fintype.card (U : Set (Fin n)) = n - k := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hU_card]
    rwa [hcardU] at hbound
  have hout_le : (G.edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U).card ≤
      k * (n - k) + Nat.choose k 2 := by
    have hsub : (G.edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U) ⊆
        ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨SimpleGraph.edgeFinset_mono le_top he.1, he.2⟩
    calc (G.edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U).card
        ≤ ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U).card :=
          Finset.card_le_card hsub
      _ = Uᶜ.card * U.card + Nat.choose Uᶜ.card 2 := card_sdiff_top_induce_compl U
      _ = k * (n - k) + Nat.choose k 2 := by rw [hU_compl, hS'card, hU_card]
  have hpart := Finset.card_filter_add_card_filter_not
    (fun e : Sym2 (Fin n) ↦ e.toFinset ⊆ U) (s := G.edgeFinset)
  rw [covMinThreshold_apply, hKeq]
  omega

private def thresholdGraph (n K k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.1 < k ∨ v.1 < k ∨ (u.1 - k) / K = (v.1 - k) / K)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma exists_graph_cov_eq_card_eq_threshold {n k : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hk_floor : 1 ≤ Nat.floor (r * n))
    (hk_le : k ≤ n - Nat.floor (r * n)) :
    ∃ G : SimpleGraph (Fin n), cov r G = k ∧
      let _ := Classical.decRel G.Adj
      G.edgeFinset.card = covMinThreshold r n k := by
  classical
  set K := Nat.floor (r * n)
  have hKeq : Nat.floor (r * n) = K := rfl
  have hK_lt : K < n := floor_lt_of_lt_one hr0 hr1 hk_floor
  have hk_n : k ≤ n := by omega
  let G := thresholdGraph n K k
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < k
  let U : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ k ≤ v.1
  have hU_compl : Uᶜ = S := by
    ext x
    simp [U, S]
  have hS_card : S.card = k := by
    refine Finset.card_eq_of_bijective (fun i hi ↦ ⟨i, by omega⟩) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact ⟨v.1, hv.2, Fin.ext rfl⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i j _ _ h
      exact Fin.ext_iff.mp h
  have hU_card : U.card = n - k := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have hsdiff : Finset.univ \ U = Uᶜ := rfl
    rw [hsdiff, hU_compl, hS_card, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hU_set : (U : Set (Fin n)) = (Sᶜ : Set (Fin n)) := by
    ext x
    simp [U, S]
  let eU : U ≃ Fin (n - k) :=
    { toFun := fun x ↦ ⟨x.1.1 - k, by have hx := (Finset.mem_filter.mp x.2).2; omega⟩
      invFun := fun i ↦
        have hlt : k + i.1 < n := by have hi := i.2; omega
        ⟨⟨k + i.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
      left_inv := fun x ↦ by
        have hx : k ≤ x.1.1 := (Finset.mem_filter.mp x.2).2
        exact Subtype.ext (Fin.ext (Nat.add_sub_of_le hx))
      right_inv := fun i ↦ Fin.ext (Nat.add_sub_cancel_left k i.1) }
  let φ : G.induce (U : Set (Fin n)) ≃g maxFailureGraph (n - k) K :=
    { toEquiv := eU
      map_rel_iff' := by
        intro x y
        have hx : k ≤ x.1.1 := (Finset.mem_filter.mp x.2).2
        have hy : k ≤ y.1.1 := (Finset.mem_filter.mp y.2).2
        rw [SimpleGraph.induce_adj]
        change (eU x ≠ eU y ∧ (eU x).1 / K = (eU y).1 / K) ↔
          (x.1 ≠ y.1 ∧ (x.1.1 < k ∨ y.1.1 < k ∨ (x.1.1 - k) / K = (y.1.1 - k) / K))
        have hne_iff : x.1 ≠ y.1 ↔ eU x ≠ eU y :=
          ⟨fun h heq ↦ h (Subtype.ext_iff.mp (eU.injective heq)),
           fun h heq ↦ h (congrArg eU (Subtype.ext heq))⟩
        have hdiv_iff : (x.1.1 - k) / K = (y.1.1 - k) / K ↔ (eU x).1 / K = (eU y).1 / K := Iff.rfl
        omega }
  have hcard : G.edgeFinset.card = covMinThreshold r n k := by
    have hin : (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U).card =
        ((n - k) / K) * Nat.choose K 2 + Nat.choose ((n - k) % K) 2 := by
      rw [SimpleGraph.card_filter_edgeFinset_toFinset_subset]
      have hiso : (G.induce (U : Set (Fin n))).edgeFinset.card =
          (maxFailureGraph (n - k) K).edgeFinset.card := by
        let f : Sym2 U ↪ Sym2 (Fin (n - k)) := ⟨Sym2.map φ, by
          intro a b hab
          induction a using Sym2.ind with
          | _ a₁ a₂ =>
            induction b using Sym2.ind with
            | _ b₁ b₂ =>
              simp only [Sym2.map_mk, Sym2.eq_iff, φ.injective.eq_iff] at hab ⊢
              exact hab⟩
        have hmap : (G.induce (U : Set (Fin n))).edgeFinset.map f =
            (maxFailureGraph (n - k) K).edgeFinset := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            rw [Finset.mem_map, SimpleGraph.mem_edgeFinset]
            constructor
            · rintro ⟨e', he', heq⟩
              induction e' using Sym2.ind with
              | _ u v =>
                rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
                have heq' : s(u, v) = s(φ.symm a, φ.symm b) := by
                  have h1 : Sym2.map φ.symm (Sym2.map φ s(u, v)) = Sym2.map φ.symm s(a, b) :=
                    congrArg (Sym2.map φ.symm) heq
                  simpa [Sym2.map_map] using h1
                rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact φ.symm.map_rel_iff.mp he'
                · exact (φ.symm.map_rel_iff.mp he').symm
            · intro hab
              refine ⟨s(φ.symm a, φ.symm b), ?_, ?_⟩
              · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
                exact φ.symm.map_rel_iff.mpr hab
              · change Sym2.map φ s(φ.symm a, φ.symm b) = s(a, b)
                rw [Sym2.map_mk, φ.apply_symm_apply, φ.apply_symm_apply]
        rw [← hmap, Finset.card_map]
      rw [hiso]
      exact card_edgeFinset_maxFailureGraph hk_floor
        (Nat.div_add_mod' (n - k) K).symm (Nat.mod_lt _ hk_floor)
    have hout_eq : (G.edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U) =
        ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        have hsub_iff : s(u, v).toFinset ⊆ U ↔ u ∈ U ∧ v ∈ U := by
          rw [Finset.subset_iff]
          constructor
          · intro h
            exact ⟨h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)),
              h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))⟩
          · rintro ⟨hu, hv⟩ x hx
            rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with rfl | rfl <;> assumption
        rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
          top_adj, hsub_iff]
        constructor
        · rintro ⟨⟨hne, _⟩, hnot⟩
          exact ⟨hne, hnot⟩
        · rintro ⟨hne, hnot⟩
          refine ⟨⟨hne, ?_⟩, hnot⟩
          by_cases hu : k ≤ u.1
          · have hv : ¬k ≤ v.1 := fun hv ↦ hnot
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
            right; left; omega
          · left; omega
    have hout : (G.edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ U).card =
        k * (n - k) + Nat.choose k 2 := by
      rw [hout_eq, card_sdiff_top_induce_compl U, hU_compl, hS_card, hU_card]
    have hpart := Finset.card_filter_add_card_filter_not
      (fun e : Sym2 (Fin n) ↦ e.toFinset ⊆ U) (s := G.edgeFinset)
    rw [covMinThreshold_apply, hKeq]
    omega
  have hcov : cov r G = k := by
    have hrn : 0 ≤ r * Fintype.card (Fin n) := mul_nonneg hr0.le (Nat.cast_nonneg _)
    refine le_antisymm ?_ ?_
    · have hS_vds : IsVertexDisconnectingSet r G S := by
        rw [isVertexDisconnectingSet_iff, hasComponentOrderBound_floor_iff _ hrn,
          Fintype.card_fin, ← hU_set, hasComponentOrderBound_iso_iff φ]
        exact hasComponentOrderBound_maxFailureGraph hk_floor
      exact (cov_le_card hS_vds).trans_eq hS_card
    · rw [le_cov_iff]
      intro S' hS'
      by_cases hk0 : k = 0
      · omega
      · by_cases hk_top : k = n - K
        · have hG_top : G = ⊤ := by
            ext u v
            simp only [G, thresholdGraph, top_adj, ne_eq]
            by_cases huv : u = v
            · simp [huv]
            · simp only [huv, not_false_eq_true, true_and, iff_true]
              by_cases hu : u.1 < k
              · exact Or.inl hu
              · by_cases hv : v.1 < k
                · exact Or.inr (Or.inl hv)
                · exact Or.inr (Or.inr (by
                    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]))
          have hn0 : 0 < n := by omega
          rw [hG_top] at hS'
          have hcov_le := cov_le_card hS'
          rw [cov_completeGraph hr0.le] at hcov_le
          omega
        · by_contra hlt
          push Not at hlt
          have hnot_sub : ¬(S ⊆ S') := by
            intro hsub
            have hle := Finset.card_le_card hsub
            omega
          obtain ⟨u₀, hu₀S, hu₀S'⟩ := Finset.not_subset.mp hnot_sub
          have hu₀_lt : u₀.1 < k := (Finset.mem_filter.mp hu₀S).2
          rw [Fintype.card_fin] at hrn
          rw [isVertexDisconnectingSet_iff, Fintype.card_fin,
            hasComponentOrderBound_floor_iff _ hrn, hasComponentOrderBound_nat_iff] at hS'
          let H := G.induce (S'ᶜ : Set (Fin n))
          let v₀ : (S'ᶜ : Set (Fin n)) := ⟨u₀, hu₀S'⟩
          let C := H.connectedComponentMk v₀
          have hsupp : C.supp = Set.univ := by
            ext x
            simp only [Set.mem_univ, iff_true]
            refine SimpleGraph.ConnectedComponent.sound ?_
            by_cases hx : v₀ = x
            · rw [hx]
            · have hadj : H.Adj v₀ x := by
                rw [SimpleGraph.induce_adj]
                exact ⟨fun h ↦ hx (Subtype.ext h), Or.inl hu₀_lt⟩
              exact hadj.reachable.symm
          have hC := hS' C
          have hcard_supp : Nat.card C.supp = n - S'.card := by
            rw [hsupp, Nat.card_univ]
            change (S'ᶜ : Set (Fin n)).ncard = n - S'.card
            rw [Set.ncard_compl (S' : Set (Fin n)), Set.ncard_coe_finset,
              Nat.card_eq_fintype_card, Fintype.card_fin]
          rw [hcard_supp] at hC
          omega
  exact ⟨G, hcov, hcard⟩

/-- If `m ≤ covMinThreshold r n 0`, then `covMin r n m = 0`. -/
theorem covMin_eq_zero_of_le_threshold {n m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hk : 1 ≤ Nat.floor (r * n)) (hm : m ≤ covMinThreshold r n 0) :
    covMin r n m = 0 := by
  classical
  obtain ⟨G₀, hcov₀, hcard₀⟩ :=
    exists_graph_cov_eq_card_eq_threshold (k := 0) hr0 hr1 hk (Nat.zero_le _)
  obtain ⟨G, hle, hG⟩ := exists_subgraph_card_eq G₀ hcard₀ hm
  have hle0 : cov r G ≤ 0 := (cov_mono_graph r hle).trans_eq hcov₀
  exact Nat.eq_zero_of_le_zero ((covMin_le hG).trans hle0)

/-- For `1 ≤ k ≤ n - Nat.floor (r * n)`, if
`covMinThreshold r n (k - 1) < m ≤ covMinThreshold r n k`, then `covMin r n m = k`. -/
theorem covMin_eq_of_threshold_lt_le {n m k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hk : 1 ≤ Nat.floor (r * n)) (hk1 : 1 ≤ k) (hk_le : k ≤ n - Nat.floor (r * n))
    (hm1 : covMinThreshold r n (k - 1) < m) (hm2 : m ≤ covMinThreshold r n k) :
    covMin r n m = k := by
  classical
  obtain ⟨Gk, hcov_k, hcard_k⟩ := exists_graph_cov_eq_card_eq_threshold hr0 hr1 hk hk_le
  have hm_choose : m ≤ Nat.choose n 2 := by
    have hle := SimpleGraph.card_edgeFinset_le_card_choose_two (G := Gk)
    rw [Fintype.card_fin] at hle
    omega
  refine le_antisymm ?_ ?_
  · obtain ⟨G, hle, hG⟩ := exists_subgraph_card_eq Gk hcard_k hm2
    exact (covMin_le hG).trans ((cov_mono_graph r hle).trans_eq hcov_k)
  · rw [le_covMin_iff r n m hm_choose]
    intro G hG
    rw [mem_graphClass_iff] at hG
    by_contra hlt
    push Not at hlt
    have hcov_le : cov r G ≤ k - 1 := by omega
    have hcard_le := card_edgeFinset_le_threshold_of_cov_le G hr0 hr1 hk (by omega) hcov_le
    omega

private lemma covMinThreshold_sub_floor {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hk : 1 ≤ Nat.floor (r * n)) :
    covMinThreshold r n (n - Nat.floor (r * n)) = Nat.choose n 2 := by
  set K := Nat.floor (r * n)
  have hK_lt : K < n := floor_lt_of_lt_one hr0 hr1 hk
  rw [covMinThreshold_apply]
  have hsub : n - (n - K) = K := by omega
  rw [hsub, Nat.div_self hk, Nat.mod_self, one_mul]
  have hchoose0 : Nat.choose 0 2 = 0 := rfl
  rw [hchoose0, add_zero]
  have hn : n = (n - K) + K := by omega
  conv_rhs => rw [hn]
  exact (choose_two_add (n - K) K).symm

/-- Combined threshold characterization of `covMin r n m` for all `m ≤ Nat.choose n 2`. -/
theorem covMin_eq_threshold {n m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hk : 1 ≤ Nat.floor (r * n)) (hm : m ≤ Nat.choose n 2) :
    covMin r n m = sInf {k : ℕ | m ≤ covMinThreshold r n k} := by
  let S : Set ℕ := {k : ℕ | m ≤ covMinThreshold r n k}
  have hmem_top : n - Nat.floor (r * n) ∈ S := by
    change m ≤ covMinThreshold r n (n - Nat.floor (r * n))
    rw [covMinThreshold_sub_floor hr0 hr1 hk]
    exact hm
  let k₀ := sInf S
  have hk₀_mem : m ≤ covMinThreshold r n k₀ := Nat.sInf_mem ⟨n - Nat.floor (r * n), hmem_top⟩
  have hk₀_le : k₀ ≤ n - Nat.floor (r * n) := Nat.sInf_le hmem_top
  by_cases hk₀ : k₀ = 0
  · have hk₀_eq : k₀ = 0 := hk₀
    rw [hk₀_eq] at hk₀_mem
    change covMin r n m = k₀
    rw [hk₀_eq]
    exact covMin_eq_zero_of_le_threshold hr0 hr1 hk hk₀_mem
  · have hk1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk₀
    have hnotmem : k₀ - 1 ∉ S := Nat.notMem_of_lt_sInf (by omega)
    have hm1 : covMinThreshold r n (k₀ - 1) < m := not_le.mp hnotmem
    exact covMin_eq_of_threshold_lt_le hr0 hr1 hk hk1 hk₀_le hm1 hk₀_mem

/-! ### 4. Piecewise Closed Form for `covMin` (Theorem 4.7, with Off-by-One Erratum Repair) -/

/-- Block threshold `C_{i, j}` in the piecewise closed form for `covMin`. -/
def covMinBlockC (K p B i j : ℕ) : ℕ :=
  (∑ t ∈ Finset.Ico 1 i, K ^ 2 * (p - t)) + (j - 1) * K * (p - i) + B

/-- Definitional expansion of `covMinBlockC`. -/
lemma covMinBlockC_def (K p B i j : ℕ) :
    covMinBlockC K p B i j =
      (∑ t ∈ Finset.Ico 1 i, K ^ 2 * (p - t)) + (j - 1) * K * (p - i) + B :=
  rfl

/-- Unfolding lemma for `covMinBlockC`. -/
@[simp, grind =]
theorem covMinBlockC_apply (K p B i j : ℕ) :
    covMinBlockC K p B i j =
      (∑ t ∈ Finset.Ico 1 i, K ^ 2 * (p - t)) + (j - 1) * K * (p - i) + B :=
  rfl

private lemma two_mul_sum_Ico_sub (K p i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p) :
    2 * (∑ t ∈ Finset.Ico 1 i, K ^ 2 * (p - t)) = K ^ 2 * ((i - 1) * (2 * p - i)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · have hi1' : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hip' : i ≤ p := by omega
      have hip2 : i ≤ 2 * p := by omega
      have hip2' : i + 1 ≤ 2 * p := by omega
      have hi_add : 1 ≤ i + 1 := by omega
      rw [Finset.sum_Ico_succ_top hi1', mul_add, ih hi1' hip']
      zify [hi1', hip', hip2, hip2', hi_add, show i + 1 ≤ p by omega]
      ring

/-- Exact algebraic identity identifying `covMinBlockC K p B i j` with
`covMinThreshold r n (q + (i - 1) * K + j - 1)` for `1 ≤ i ≤ p` and `1 ≤ j ≤ K`. -/
theorem covMinBlockC_eq_covMinThreshold {n p q i j : ℕ} {r : ℝ}
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n))
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hj1 : 1 ≤ j) (hjK : j ≤ Nat.floor (r * n)) :
    let K := Nat.floor (r * n)
    let B := p * Nat.choose K 2 + Nat.choose q 2 + q * p * K
    covMinBlockC K p B i j = covMinThreshold r n (q + (i - 1) * K + j - 1) := by
  set K := Nat.floor (r * n)
  let B := p * Nat.choose K 2 + Nat.choose q 2 + q * p * K
  let k := q + (i - 1) * K + j - 1
  have hK : 1 ≤ K := Nat.lt_of_le_of_lt (Nat.zero_le q) hq
  have hp1 : 1 ≤ p := by omega
  have hpK : (p - 1) * K + K = p * K := by
    calc (p - 1) * K + K = (p - 1 + 1) * K := by ring
      _ = p * K := by rw [Nat.sub_add_cancel hp1]
  have hmul_sub : (i - 1) * K + (p - i) * K = (p - 1) * K := by
    rw [← Nat.add_mul, show (i - 1) + (p - i) = p - 1 by omega]
  have hmul_le : (i - 1) * K ≤ (p - 1) * K := Nat.mul_le_mul_right K (by omega)
  have hk_le_n : k ≤ n := by omega
  have hn_sub : n - k = (p - i) * K + (K - j + 1) := by omega
  have hdiv_mod : ((n - k) / K) * Nat.choose K 2 + Nat.choose ((n - k) % K) 2 =
      (p - i) * Nat.choose K 2 + Nat.choose (K - j + 1) 2 := by
    rw [hn_sub]
    by_cases hj1' : j = 1
    · subst hj1'
      have hrem : K - 1 + 1 = K := by omega
      rw [hrem, show (p - i) * K + K = (p - i + 1) * K by ring, Nat.mul_div_cancel _ hK,
        Nat.mul_mod_left]
      have hc0 : Nat.choose 0 2 = 0 := rfl
      rw [hc0, add_zero, Nat.add_mul, Nat.one_mul]
    · have hrem_lt : K - j + 1 < K := by omega
      rw [add_comm ((p - i) * K) (K - j + 1), Nat.add_mul_div_right _ _ hK,
        Nat.div_eq_of_lt hrem_lt, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  dsimp only
  rw [covMinBlockC_apply, covMinThreshold_apply]
  change (∑ t ∈ Finset.Ico 1 i, K ^ 2 * (p - t)) + (j - 1) * K * (p - i) + B =
    k * (n - k) + Nat.choose k 2 + ((n - k) / K) * Nat.choose K 2 + Nat.choose ((n - k) % K) 2
  rw [add_assoc (k * (n - k) + Nat.choose k 2), hdiv_mod, hn_sub]
  have hsum := two_mul_sum_Ico_sub K p i hi1 hip
  have hk_pos : 1 ≤ q + (i - 1) * K + j := by omega
  have hip2 : i ≤ 2 * p := by omega
  have h2 : ((2 * ((∑ t ∈ Finset.Ico 1 i, K ^ 2 * (p - t)) + (j - 1) * K * (p - i) +
      (p * Nat.choose K 2 + Nat.choose q 2 + q * p * K)) : ℕ) : ℤ) =
      ((2 * (k * ((p - i) * K + (K - j + 1)) + Nat.choose k 2 +
        ((p - i) * Nat.choose K 2 + Nat.choose (K - j + 1) 2)) : ℕ) : ℤ) := by
    have hmul1 : 2 * ((∑ t ∈ Finset.Ico 1 i, K ^ 2 * (p - t)) + (j - 1) * K * (p - i) +
        (p * Nat.choose K 2 + Nat.choose q 2 + q * p * K)) =
        2 * (∑ t ∈ Finset.Ico 1 i, K ^ 2 * (p - t)) + 2 * ((j - 1) * K * (p - i)) +
          p * (2 * Nat.choose K 2) + 2 * Nat.choose q 2 + 2 * (q * p * K) := by ring
    have hmul2 : 2 * (k * ((p - i) * K + (K - j + 1)) + Nat.choose k 2 +
        ((p - i) * Nat.choose K 2 + Nat.choose (K - j + 1) 2)) =
        2 * (k * ((p - i) * K + (K - j + 1))) + 2 * Nat.choose k 2 +
          (p - i) * (2 * Nat.choose K 2) + 2 * Nat.choose (K - j + 1) 2 := by ring
    rw [hmul1, hmul2, hsum]
    push_cast
    rw [int_two_mul_choose_two K, int_two_mul_choose_two q, int_two_mul_choose_two k,
      int_two_mul_choose_two (K - j + 1)]
    dsimp only [k]
    zify [hi1, hip, hip2, hj1, hjK, hK, hk_pos]
    ring
  exact Nat.mul_left_cancel (by norm_num) (Int.ofNat.inj h2)

private lemma covMinThreshold_of_le_q {n p q t : ℕ} {r : ℝ}
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n)) (ht : t ≤ q) :
    covMinThreshold r n t = p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2 +
      t * p * Nat.floor (r * n) := by
  set K := Nat.floor (r * n)
  have hK : 1 ≤ K := by omega
  have hsub : n - t = p * K + (q - t) := by omega
  have hrem : q - t < K := by omega
  rw [covMinThreshold_apply]
  rw [hsub, mul_comm p K, Nat.mul_add_div hK, Nat.div_eq_of_lt hrem, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hrem]
  have h2 : ((2 * (t * (K * p + (q - t)) + Nat.choose t 2 + p * Nat.choose K 2 +
      Nat.choose (q - t) 2) : ℕ) : ℤ) =
      ((2 * (p * Nat.choose K 2 + Nat.choose q 2 + t * p * K) : ℕ) : ℤ) := by
    have hmul1 : 2 * (t * (K * p + (q - t)) + Nat.choose t 2 + p * Nat.choose K 2 +
        Nat.choose (q - t) 2) =
        2 * (t * (K * p + (q - t))) + 2 * Nat.choose t 2 + p * (2 * Nat.choose K 2) +
          2 * Nat.choose (q - t) 2 := by ring
    have hmul2 : 2 * (p * Nat.choose K 2 + Nat.choose q 2 + t * p * K) =
        p * (2 * Nat.choose K 2) + 2 * Nat.choose q 2 + 2 * (t * p * K) := by ring
    rw [hmul1, hmul2]
    push_cast
    rw [int_two_mul_choose_two t, int_two_mul_choose_two K, int_two_mul_choose_two (q - t),
      int_two_mul_choose_two q]
    zify [ht]
    ring
  exact Nat.mul_left_cancel (by norm_num) (Int.ofNat.inj h2)

/-- Repaired piecewise closed form for `covMin r n m`, correcting the second branch to
`1 ≤ t ≤ q` with `A + (t - 1) * p * K < m ≤ A + t * p * K`. -/
theorem covMin_piecewise {n m p q : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n)) :
    let K := Nat.floor (r * n)
    let A := p * Nat.choose K 2 + Nat.choose q 2
    let B := A + q * p * K
    (m ≤ A → covMin r n m = 0) ∧
    (∀ t, 1 ≤ t → t ≤ q → A + (t - 1) * p * K < m → m ≤ A + t * p * K →
      covMin r n m = t) ∧
    (∀ i j, 1 ≤ i → i ≤ p - 1 → 1 ≤ j → j < K →
      covMinBlockC K p B i j < m → m ≤ covMinBlockC K p B i (j + 1) →
      covMin r n m = (i - 1) * K + j + q) ∧
    (∀ i, 1 ≤ i → i ≤ p - 1 →
      covMinBlockC K p B i K < m → m ≤ covMinBlockC K p B (i + 1) 1 →
      covMin r n m = i * K + q) ∧
    (covMinBlockC K p B p 1 ≤ m → m ≤ Nat.choose n 2 → covMin r n m = (p - 1) * K + q) := by
  set K := Nat.floor (r * n)
  let A := p * Nat.choose K 2 + Nat.choose q 2
  let B := A + q * p * K
  have hK : 1 ≤ K := by omega
  have hK_lt : K < n := floor_lt_of_lt_one hr0 hr1 hK
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hp_eq : p = 0 := by omega
    rw [hp_eq, zero_mul, zero_add] at hpq
    omega
  have hn_sub_K : n - K = (p - 1) * K + q := by
    have hpK : (p - 1) * K + K = p * K := by
      calc (p - 1) * K + K = (p - 1 + 1) * K := by ring
        _ = p * K := by rw [Nat.sub_add_cancel hp1]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hmA
    exact covMin_eq_zero_of_le hr0 hpq hq hmA
  · intro t ht1 htq hm1 hm2
    have ht_le : t ≤ n - K := by omega
    have h1 : covMinThreshold r n (t - 1) = A + (t - 1) * p * K :=
      covMinThreshold_of_le_q hpq hq (by omega)
    have h2 : covMinThreshold r n t = A + t * p * K :=
      covMinThreshold_of_le_q hpq hq htq
    exact covMin_eq_of_threshold_lt_le hr0 hr1 hK ht1 ht_le (h1 ▸ hm1) (h2 ▸ hm2)
  · intro i j hi1 hip hj1 hjK hm1 hm2
    let k := (i - 1) * K + j + q
    have hk1 : 1 ≤ k := by omega
    have hk_le : k ≤ n - K := by
      have hmul : (i - 1) * K ≤ (p - 2) * K := Nat.mul_le_mul_right K (by omega)
      have hpK : (p - 2) * K + K = (p - 1) * K := by
        have hp2 : 2 ≤ p := by omega
        calc (p - 2) * K + K = (p - 2 + 1) * K := by ring
          _ = (p - 1) * K := by rw [show p - 2 + 1 = p - 1 by omega]
      omega
    have h1 : covMinBlockC K p B i j = covMinThreshold r n (k - 1) := by
      have heq : q + (i - 1) * K + j - 1 = k - 1 := by omega
      rw [← heq]
      exact covMinBlockC_eq_covMinThreshold hpq hq hi1 (by omega) hj1 (by omega)
    have h2 : covMinBlockC K p B i (j + 1) = covMinThreshold r n k := by
      have heq : q + (i - 1) * K + (j + 1) - 1 = k := by omega
      rw [← heq]
      exact covMinBlockC_eq_covMinThreshold hpq hq hi1 (by omega) (by omega) (by omega)
    exact covMin_eq_of_threshold_lt_le hr0 hr1 hK hk1 hk_le (h1 ▸ hm1) (h2 ▸ hm2)
  · intro i hi1 hip hm1 hm2
    let k := i * K + q
    have hk1 : 1 ≤ k := by
      have hmul : 1 ≤ i * K := Nat.mul_pos hi1 hK
      omega
    have hk_le : k ≤ n - K := by
      have hmul : i * K ≤ (p - 1) * K := Nat.mul_le_mul_right K hip
      omega
    have hiK_eq : (i - 1) * K + K = i * K := by
      calc (i - 1) * K + K = (i - 1 + 1) * K := by ring
        _ = i * K := by rw [Nat.sub_add_cancel hi1]
    have h1 : covMinBlockC K p B i K = covMinThreshold r n (k - 1) := by
      have heq : q + (i - 1) * K + K - 1 = k - 1 := by omega
      rw [← heq]
      exact covMinBlockC_eq_covMinThreshold hpq hq hi1 (by omega) hK le_rfl
    have h2 : covMinBlockC K p B (i + 1) 1 = covMinThreshold r n k := by
      have heq : q + (i + 1 - 1) * K + 1 - 1 = k := by simp [k, add_comm]
      rw [← heq]
      exact covMinBlockC_eq_covMinThreshold hpq hq (by omega) (by omega) le_rfl hK
    exact covMin_eq_of_threshold_lt_le hr0 hr1 hK hk1 hk_le (h1 ▸ hm1) (h2 ▸ hm2)
  · intro hm1 hm2
    have hCp1 : covMinBlockC K p B p 1 = Nat.choose n 2 := by
      have heq : q + (p - 1) * K + 1 - 1 = n - K := by omega
      rw [covMinBlockC_eq_covMinThreshold hpq hq hp1 le_rfl le_rfl hK, heq,
        covMinThreshold_sub_floor hr0 hr1 hK]
    have hm_eq : m = Nat.choose n 2 := le_antisymm hm2 (hCp1 ▸ hm1)
    rw [hm_eq, covMin_choose_two hr0.le, hn_sub_K]

/-- Gap counterexample for the unadjusted piecewise formula at `n = 5, r = 1 / 2, m = 4`:
`covMin (1 / 2 : ℝ) 5 4 = 1`, whereas `m = 4` satisfies none of the literal interval predicates
when the second branch uses `0 < t ≤ q` and `A + t * p * K < m ≤ A + (t + 1) * p * K`. -/
theorem covMin_piecewise_counterexample_gap :
    let r : ℝ := 1 / 2
    let K := Nat.floor (r * 5)
    let p := 5 / K
    let q := 5 % K
    let A := p * Nat.choose K 2 + Nat.choose q 2
    let B := A + q * p * K
    covMin r 5 4 = 1 ∧
      ¬(4 ≤ A) ∧
      ¬(∃ t, 0 < t ∧ t ≤ q ∧ A + t * p * K < 4 ∧ 4 ≤ A + (t + 1) * p * K) ∧
      ¬(∃ i j, 1 ≤ i ∧ i ≤ p - 1 ∧ 1 ≤ j ∧ j < K ∧
        covMinBlockC K p B i j < 4 ∧ 4 ≤ covMinBlockC K p B i (j + 1)) ∧
      ¬(∃ i, 1 ≤ i ∧ i ≤ p - 1 ∧
        covMinBlockC K p B i K < 4 ∧ 4 ≤ covMinBlockC K p B (i + 1) 1) ∧
      ¬(covMinBlockC K p B p 1 ≤ 4) := by
  have hk : Nat.floor ((1 / 2 : ℝ) * 5) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hk_cast : Nat.floor ((1 / 2 : ℝ) * ((5 : ℕ) : ℝ)) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hpiece := covMin_piecewise (n := 5) (m := 4) (p := 2) (q := 1) (r := 1 / 2)
    (by norm_num) (by norm_num) (by rw [hk_cast]) (by rw [hk_cast]; omega)
  have hcov : covMin (1 / 2 : ℝ) 5 4 = 1 := by
    refine hpiece.2.1 1 le_rfl le_rfl ?_ ?_
    · rw [hk_cast]
      norm_num
    · rw [hk_cast]
      norm_num
  refine ⟨hcov, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    norm_num
  · rw [hk]
    rintro ⟨t, ht0, ht1, hlt, _⟩
    have ht_eq : t = 1 := by omega
    subst ht_eq
    norm_num at hlt
  · rw [hk]
    rintro ⟨i, j, hi1, hip, hj1, hj2, hlt, _⟩
    have hi_eq : i = 1 := by omega
    have hj_eq : j = 1 := by omega
    subst hi_eq hj_eq
    simp at hlt
  · rw [hk]
    rintro ⟨i, hi1, hip, hlt, _⟩
    have hi_eq : i = 1 := by omega
    subst hi_eq
    simp at hlt
  · rw [hk]
    simp [Nat.Ico_succ_singleton]

/-- Overlap counterexample for the unadjusted piecewise formula at `n = 5, r = 1 / 2, m = 9`:
`covMin (1 / 2 : ℝ) 5 9 = 3`, whereas `m = 9` simultaneously satisfies the literal `t = 1`
branch (`6 < 9 ≤ 10`, yielding `1`) and the `i = 1` block branch (`8 < 9 ≤ 10`, yielding `3`). -/
theorem covMin_piecewise_counterexample_overlap :
    let r : ℝ := 1 / 2
    let K := Nat.floor (r * 5)
    let p := 5 / K
    let q := 5 % K
    let A := p * Nat.choose K 2 + Nat.choose q 2
    let B := A + q * p * K
    covMin r 5 9 = 3 ∧
      (0 < 1 ∧ 1 ≤ q ∧ A + 1 * p * K < 9 ∧ 9 ≤ A + (1 + 1) * p * K) ∧
      (1 ≤ 1 ∧ 1 ≤ p - 1 ∧ covMinBlockC K p B 1 K < 9 ∧ 9 ≤ covMinBlockC K p B (1 + 1) 1) ∧
      (1 : ℕ) ≠ 1 * K + q := by
  have hk : Nat.floor ((1 / 2 : ℝ) * 5) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hk_cast : Nat.floor ((1 / 2 : ℝ) * ((5 : ℕ) : ℝ)) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hpiece := covMin_piecewise (n := 5) (m := 9) (p := 2) (q := 1) (r := 1 / 2)
    (by norm_num) (by norm_num) (by rw [hk_cast]) (by rw [hk_cast]; omega)
  have hcov : covMin (1 / 2 : ℝ) 5 9 = 3 := by
    have h := hpiece.2.2.2.1 1 le_rfl le_rfl
      (by rw [hk_cast]; simp)
      (by rw [hk_cast]; simp [Nat.Ico_succ_singleton])
    rw [hk_cast] at h
    omega
  refine ⟨hcov, ?_, ?_, ?_⟩
  · rw [hk]
    norm_num
  · rw [hk]
    simp [Nat.Ico_succ_singleton]
  · rw [hk]
    omega

/-! ### 5. Basic Properties and Closed Form for `coeMin` (Lemma 4.8 and Theorem 4.9) -/

/-- `coeMin r n` is monotone nondecreasing in the edge count `m` for `m ≤ Nat.choose n 2` whenever
`0 < r` and `1 ≤ Nat.floor (r * n)`. -/
theorem coeMin_mono {n m : ℕ} {r : ℝ} (hr : 0 < r) (hk : 1 ≤ Nat.floor (r * n))
    (hm : m + 1 ≤ Nat.choose n 2) :
    coeMin r n m ≤ coeMin r n (m + 1) := by
  classical
  obtain ⟨G', hG', hcoe⟩ := exists_coe_eq_coeMin r n (m + 1) hm
  rw [mem_graphClass_iff] at hG'
  have hpos : 0 < G'.edgeFinset.card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  let G := G'.deleteEdges {e}
  have he_set : e ∈ G'.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hG : G ∈ GraphClass n m := by
    rw [mem_graphClass_iff_ncard]
    dsimp only [G]
    rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he_set,
      ← SimpleGraph.coe_edgeFinset G', Set.ncard_coe_finset, hG']
    omega
  have hrn : 0 ≤ r * Fintype.card (Fin n) := mul_nonneg hr.le (Nat.cast_nonneg _)
  have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
    refine le_trans ?_ (Nat.floor_le hrn)
    rw [Fintype.card_fin]
    exact_mod_cast hk
  calc coeMin r n m ≤ coe r G := coeMin_le hG
    _ ≤ coe r G' := coe_mono_graph r hr1 (SimpleGraph.deleteEdges_le _)
    _ = coeMin r n (m + 1) := hcoe

/-- Increasing `m` by `1` increases `coeMin r n m` by at most `1` whenever `0 < r` and
`1 ≤ Nat.floor (r * n)`. -/
theorem coeMin_succ_le {n m : ℕ} {r : ℝ} (hr : 0 < r) (hk : 1 ≤ Nat.floor (r * n))
    (hm : m + 1 ≤ Nat.choose n 2) :
    coeMin r n (m + 1) ≤ coeMin r n m + 1 := by
  obtain ⟨G, hG, hcoe⟩ := exists_coe_eq_coeMin r n m (by omega)
  obtain ⟨G', e, hG', he_G', hdel⟩ := exists_supergraph_add_edge G hG hm
  have hrn : 0 ≤ r * Fintype.card (Fin n) := mul_nonneg hr.le (Nat.cast_nonneg _)
  have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
    refine le_trans ?_ (Nat.floor_le hrn)
    rw [Fintype.card_fin]
    exact_mod_cast hk
  calc coeMin r n (m + 1) ≤ coe r G' := coeMin_le hG'
    _ ≤ coe r (G'.deleteEdges {e}) + 1 := coe_deleteEdge_le r G' e hr1 he_G'
    _ = coe r G + 1 := by rw [hdel]
    _ = coeMin r n m + 1 := by rw [hcoe]

/-- For `m ≤ p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2`, `coeMin r n m = 0`. -/
theorem coeMin_eq_zero_of_le {n m p q : ℕ} {r : ℝ} (hr : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n))
    (hm : m ≤ p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2) :
    coeMin r n m = 0 := by
  classical
  obtain ⟨Gmax, hfail, hcard⟩ := exists_isFailureState_card_edgeFinset_eq hr hpq hq
  obtain ⟨G, hle, hG⟩ := exists_subgraph_card_eq Gmax hcard hm
  have hk : 1 ≤ Nat.floor (r * n) := by omega
  have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.one_le_floor_iff _).mp hk
  have hfailG : IsFailureState r G := by
    rw [isFailureState_iff] at hfail ⊢
    exact hfail.mono_graph hle
  have hcoe0 : coe r G = 0 := (coe_eq_zero_iff_isFailureState r G hr1).mpr hfailG
  exact Nat.eq_zero_of_le_zero ((coeMin_le hG).trans_eq hcoe0)

/-- Closed form for `coeMin r n m`: for `m ≤ Nat.choose n 2`,
`coeMin r n m = m - (p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2)`. -/
theorem coeMin_eq {n m p q : ℕ} {r : ℝ} (hr : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n))
    (hm : m ≤ Nat.choose n 2) :
    coeMin r n m = m - (p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2) := by
  classical
  set K := Nat.floor (r * n)
  set A := p * Nat.choose K 2 + Nat.choose q 2
  have hk : 1 ≤ K := by omega
  have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.one_le_floor_iff _).mp hk
  by_cases hmA : m ≤ A
  · have hsub : m - A = 0 := Nat.sub_eq_zero_of_le hmA
    rw [hsub]
    exact coeMin_eq_zero_of_le hr hpq hq hmA
  · push Not at hmA
    refine le_antisymm ?_ ?_
    · obtain ⟨d, rfl⟩ : ∃ d, m = A + d := ⟨m - A, by omega⟩
      have hstep : ∀ d : ℕ, A + d ≤ Nat.choose n 2 → coeMin r n (A + d) ≤ d := by
        intro d hd
        induction d with
        | zero =>
          rw [add_zero]
          exact (coeMin_eq_zero_of_le hr hpq hq le_rfl).le
        | succ d ih =>
          have h1 := coeMin_succ_le (n := n) (m := A + d) hr hk (by omega)
          have h2 := ih (by omega)
          rw [← add_assoc]
          omega
      exact (hstep d hm).trans_eq (by omega)
    · rw [le_coeMin_iff r n m hm]
      intro G hG
      rw [mem_graphClass_iff] at hG
      obtain ⟨E', ⟨hsub, hbound⟩, hEcard⟩ := exists_isEdgeDisconnectingSet_card_eq_coe r G hr1
      let H := G.deleteEdges (E' : Set (Sym2 (Fin n)))
      have hfailH : IsFailureState r H := by
        rw [isFailureState_iff]
        exact hbound
      have hH_le : H.edgeFinset.card ≤ A := card_edgeFinset_le_of_isFailureState hr hpq hq hfailH
      have hE'_sub : E' ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hsub he)
      have hH_card : H.edgeFinset.card = m - coe r G := by
        rw [SimpleGraph.edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hE'_sub, hG, hEcard]
      omega

/-- Maximum value of `coeMin r n m` at `m = Nat.choose n 2`. -/
theorem coeMin_choose_two {n p q : ℕ} {r : ℝ} (hr : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n)) :
    coeMin r n (Nat.choose n 2) =
      Nat.choose n 2 - p * Nat.choose (Nat.floor (r * n)) 2 - Nat.choose q 2 := by
  rw [coeMin_eq hr hpq hq le_rfl, Nat.sub_add_eq]

/-- Upper bound `coeMin r n m ≤ Nat.choose n 2 - p * Nat.choose (Nat.floor (r * n)) 2 -
Nat.choose q 2` for all `m ≤ Nat.choose n 2`. -/
theorem coeMin_le_sub {n m p q : ℕ} {r : ℝ} (hr : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n))
    (hm : m ≤ Nat.choose n 2) :
    coeMin r n m ≤ Nat.choose n 2 - p * Nat.choose (Nat.floor (r * n)) 2 - Nat.choose q 2 := by
  rw [coeMin_eq hr hpq hq hm]
  omega

/-- Piecewise form of `coeMin r n m` for `m ≤ Nat.choose n 2`. -/
theorem coeMin_eq_ite {n m p q : ℕ} {r : ℝ} (hr : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n))
    (hm : m ≤ Nat.choose n 2) :
    let A := p * Nat.choose (Nat.floor (r * n)) 2 + Nat.choose q 2
    coeMin r n m = if m ≤ A then 0 else m - A := by
  dsimp only
  rw [coeMin_eq hr hpq hq hm]
  split_ifs <;> omega

end Papers.arxiv_2106_16242
