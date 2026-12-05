module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Simard, Clémence Magnien, Matthieu
   Latapy, "Computing Betweenness Centrality in Link Streams", arXiv:2102.06543,
   https://arxiv.org/abs/2102.06543, DOI: https://doi.org/10.7155/jgaa.00620. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06543.ContributionAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Betweenness Centrality of a Temporal Node and Algorithm 5 (Section 6)

This module formalizes Section 6 (`sec:betweenness`) of Frédéric Simard, Clémence Magnien, and
Matthieu Latapy, *"Computing Betweenness Centrality in Link Streams"* (`arXiv:2102.06543`):

## Main definitions

* `LinkStream.betweenness`: the betweenness centrality
  `B(t, v) = ∑_{u ∈ V} ∑_{w ∈ V} C_{tv}(u, w)` (`main.tex:161-166`).
* `LinkStream.betweennessAlgo`: Algorithm 5 (`Betweenness`, `main.tex:793-808`).

## Main results

* `LinkStream.betweennessAlgo_eq_betweenness`: exact correctness of Algorithm 5 computing
  `B(t, v)` for every temporal node `(t, v) ∈ T × V`.
* `LinkStream.betweenness_nonneg`: non-negativity of betweenness centrality.
* `LinkStream.length_latencyList_le`: polynomial bound `|(L.latencyList u w)| ≤ |𝒯| ≤ 2 m̄`
  supporting the polynomial-time complexity analysis (`main.tex:810`).
* Non-degenerate intended-domain witness theorems (`witnessStream_nondegenerate`) on a 3-vertex
  continuous-time link stream exhibiting positive 1-dimensional path volume, multiple latency
  pairs, non-trivial `NextList` denominators, and strictly positive betweenness centrality.
-/

public section

namespace Papers.arxiv_2102_06543

namespace LinkStream

variable {V : Type*} [Fintype V]

/-! ### Betweenness centrality and Algorithm 5 (`alg:bet`, `main.tex:161-166, 793-808`) -/

/-- Betweenness centrality `B(t, v) = ∑_{u, w ∈ V} C_{tv}(u, w)` of a temporal node `(t, v)` in
the link stream `L` (`main.tex:161-166`). -/
public noncomputable def betweenness (L : LinkStream V) (t : ℝ) (v : V) : ℝ :=
  ∑ u : V, ∑ w : V, L.nodePairContribution u w t v

/-- Algorithm 5 (`alg:bet`, `main.tex:793-808`): compute `B(t, v)` by calling Algorithm 2
(`latencyListsAlgo`) once per source node `u ∈ V` and summing Algorithm 4 (`contributionAlgo`) over
all targets `w ∈ V`. -/
public noncomputable def betweennessAlgo (L : LinkStream V) (t : ℝ) (v : V) : ℝ :=
  ∑ u : V,
    let LL := L.latencyListsAlgo u
    ∑ w : V, L.contributionAlgo u w t v (LL w)

/-- Correctness of Algorithm 5 (`alg:bet`, `main.tex:791-808`): for any link stream `L` and
temporal node `(t, v)`, `L.betweennessAlgo t v = L.betweenness t v`. -/
public theorem betweennessAlgo_eq_betweenness (L : LinkStream V) (t : ℝ) (v : V) :
    L.betweennessAlgo t v = L.betweenness t v := by
  unfold betweennessAlgo betweenness
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [L.latencyListsAlgo_eq_latencyList u w, L.contributionAlgo_eq_nodePairContribution u w t v]

/-- Every volume ratio `x ⧸ y` of volumes with nonnegative sizes is nonnegative. -/
private theorem volume_div_nonneg {x y : Volume} (hx : 0 ≤ x.size) (hy : 0 ≤ y.size) :
    0 ≤ x.div y := by
  by_cases hdim : x.dim = y.dim
  · rw [Volume.div_of_eq_dim hdim]
    exact div_nonneg hx hy
  · rw [Volume.div_of_ne_dim hdim]

/-- Every shortest-path volume has nonnegative size. -/
private theorem spVolume_size_nonneg (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) :
    0 ≤ (L.spVolume i u j w).size := by
  rw [spVolume_eq_pathSetVolume]
  rcases (L.spSet i u j w).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, pathSetVolume_empty]; exact le_rfl
  · exact le_of_lt (pathSetVolume_size_pos_of_nonempty
      (L.sp_isFiniteDisjointUnion_slidingSet i u j w) hne)

/-- Adding volumes with nonnegative sizes preserves nonnegative size. -/
private theorem volume_add_size_nonneg {x y : Volume} (hx : 0 ≤ x.size) (hy : 0 ≤ y.size) :
    0 ≤ (x.add y).size := by
  rcases lt_trichotomy x.dim y.dim with hlt | heq | hgt
  · rw [Volume.add_of_lt_dim hlt]; exact hy
  · rw [Volume.add_of_eq_dim heq]; exact add_nonneg hx hy
  · rw [Volume.add_of_gt_dim hgt]; exact hx

/-- Every node-pair contribution `C_{tv}(u, w)` is nonnegative. -/
public theorem nodePairContribution_nonneg (L : LinkStream V) (u w : V) (t : ℝ) (v : V) :
    0 ≤ L.nodePairContribution u w t v := by
  classical
  by_cases huw : u = w
  · subst huw
    rw [L.nodePairContribution_self_eq_zero]
  · by_cases hex : ∃ sa ∈ L.latencyList u w, sa.1 ≤ t ∧ t ≤ sa.2 ∧
        L.Reachable sa.1 u t v ∧ L.Reachable t v sa.2 w ∧
        L.edist sa.1 u sa.2 w = L.edist sa.1 u t v + L.edist t v sa.2 w
    · rcases hex with ⟨⟨s, a⟩, hsa_ll, hcond⟩
      have hlp := ((L.mem_latencyList_iff u w (s, a)).mp hsa_ll).2.2
      have hth := (L.sfpThroughVolume_ne_zero_iff huw hlp t v).mpr hcond
      rw [L.nodePairContribution_eq_sum hlp hth]
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun k' _ ↦ ?_
      have hs_le := L.centeredStartSeq_mono u w s a hlp.1
        (show k.castSucc ≤ k.succ from Nat.le_succ k.val)
      have ha_le := L.centeredArrivalSeq_mono u w s a hlp.2.1
        (show k'.castSucc ≤ k'.succ from Nat.le_succ k'.val)
      have hpos1 : 0 < (L.spVolume s u t v).size := by
        obtain ⟨q, hq, hql⟩ := L.exists_path_length_eq_edist hcond.2.2.1
        exact pathSetVolume_size_pos_of_nonempty
          (L.sp_isFiniteDisjointUnion_slidingSet s u t v) ⟨q, hq, hql⟩
      have hpos2 : 0 < (L.spVolume t v a w).size := by
        obtain ⟨q, hq, hql⟩ := L.exists_path_length_eq_edist hcond.2.2.2.1
        exact pathSetVolume_size_pos_of_nonempty
          (L.sp_isFiniteDisjointUnion_slidingSet t v a w) ⟨q, hq, hql⟩
      have hvol_th : 0 ≤ (L.sfpThroughVolume s u a w t v).size := by
        rw [(L.sfpThroughVolume_eq_mul_of_isLatencyPair huw hlp t v).1 hcond,
          Volume.mul_of_ne_zero (ne_of_gt hpos1) (ne_of_gt hpos2)]
        exact le_of_lt (mul_pos hpos1 hpos2)
      have hnonneg_list : ∀ xs : List (ℝ × ℝ),
          0 ≤ (Volume.listSum (xs.map fun q ↦ L.spVolume q.1 u q.2 w)).size := by
        intro xs
        induction xs with
        | nil => simp
        | cons q rest ih =>
          rw [List.map_cons, Volume.listSum_cons]
          exact volume_add_size_nonneg (L.spVolume_size_nonneg q.1 u q.2 w) ih
      have hden_v :
          0 ≤ ((Volume.listSum (((L.centeredLeftPairs u w s a).drop k.val).map
              fun q ↦ L.spVolume q.1 u q.2 w)).add
            ((Volume.listSum (((L.centeredRightPairs u w s a).take k'.val).map
              fun q ↦ L.spVolume q.1 u q.2 w)).add (L.spVolume s u a w))).size :=
        volume_add_size_nonneg (hnonneg_list _)
          (volume_add_size_nonneg (hnonneg_list _) (L.spVolume_size_nonneg s u a w))
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hs_le) (sub_nonneg.mpr ha_le))
        (volume_div_nonneg hvol_th hden_v)
    · rw [L.nodePairContribution_eq_zero_of_not_exists u w t v hex]

/-- Betweenness centrality `B(t, v)` is always nonnegative. -/
public theorem betweenness_nonneg (L : LinkStream V) (t : ℝ) (v : V) :
    0 ≤ L.betweenness t v :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ L.nodePairContribution_nonneg u w t v

/-- Polynomial size bound on every latency list (`main.tex:429, 810`): since start times in
`L.latencyList u w` are strictly increasing and belong to `L.eventTimes`,
`|(L.latencyList u w)| ≤ |𝒯| ≤ 2 m̄`. -/
public theorem length_latencyList_le (L : LinkStream V) (u w : V) :
    (L.latencyList u w).length ≤ L.eventTimes.card ∧
    (L.latencyList u w).length ≤ 2 * L.totalIntervals := by
  classical
  have hnd : ((L.latencyList u w).map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (L.latencyList_pairwise_strict u w).imp (S := fun p q ↦ p.1 ≠ q.1) fun h ↦ ne_of_lt h.1
  have hsub : ((L.latencyList u w).map Prod.fst).toFinset ⊆ L.eventTimes := by
    intro x hx
    rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨p, hp, rfl⟩
    exact ((L.mem_latencyList_iff u w p).mp hp).1
  have hle1 : (L.latencyList u w).length ≤ L.eventTimes.card := by
    calc (L.latencyList u w).length
        = ((L.latencyList u w).map Prod.fst).length := (List.length_map _).symm
      _ = ((L.latencyList u w).map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ L.eventTimes.card := Finset.card_le_card hsub
  exact ⟨hle1, hle1.trans L.card_eventTimes_le⟩

/-! ### Non-degenerate intended-domain witness (`Fin 3` continuous-time link stream) -/

/-- A concrete non-degenerate 3-vertex continuous-time link stream on `T = [0, 8]` with:
- link `{0, 1}` present on `[1, 2] ∪ [4, 5]` (two non-singleton intervals),
- link `{1, 2}` present on `[3, 3] ∪ [6, 6]` (two instantaneous contacts),
- no direct link `{0, 2}`. -/
public def witnessStream : LinkStream (Fin 3) where
  alpha := 0
  omega := 8
  alpha_le_omega := by norm_num
  intervals e :=
    if e = s((0 : Fin 3), 1) then
      [⟨1, 2, by norm_num⟩, ⟨4, 5, by norm_num⟩]
    else if e = s((1 : Fin 3), 2) then
      [⟨3, 3, le_rfl⟩, ⟨6, 6, le_rfl⟩]
    else []
  intervals_diag v := by
    fin_cases v <;> decide
  intervals_subset e I hI := by
    split_ifs at hI
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl <;> constructor <;> norm_num
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl <;> constructor <;> norm_num
    · cases hI
  intervals_pairwise e := by
    split_ifs
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true]
      norm_num
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true]
      norm_num
    · exact List.Pairwise.nil

/-- Exact adjacency characterization of `witnessStream`. -/
private theorem witnessStream_adj_iff (t : ℝ) (x y : Fin 3) :
    (witnessStream.snapshot t).Adj x y ↔
      (s(x, y) = s((0 : Fin 3), 1) ∧ ((1 ≤ t ∧ t ≤ 2) ∨ (4 ≤ t ∧ t ≤ 5))) ∨
      (s(x, y) = s((1 : Fin 3), 2) ∧ (t = 3 ∨ t = 6)) := by
  rw [witnessStream.snapshot_adj_iff]
  simp only [witnessStream]
  split_ifs with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, h1,
      true_and]
    have h12 : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2) := by decide
    simp [h12]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, h2,
      true_and]
    have h21 : s((1 : Fin 3), 2) ≠ s((0 : Fin 3), 1) := by decide
    simp only [h21, false_and, false_or]
    constructor
    · rintro (⟨h3a, h3b⟩ | ⟨h6a, h6b⟩)
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl)
      · left; exact ⟨le_rfl, le_rfl⟩
      · right; exact ⟨le_rfl, le_rfl⟩
  · simp [h1, h2]

/-- Joint non-vacuity and intended-domain witness theorem for `witnessStream`:
1. `(2, 3)` and `(5, 6)` are distinct non-instantaneous latency pairs from `0` to `2` in
   `witnessStream.latencyListsAlgo 0 2` (Algorithm 2);
2. `|SP((1, 0), (3, 2))|` is non-zero with positive dimension (Algorithm 1);
3. `C_{2.5, 1}(0, 2) > 0` and `B(2.5, 1) > 0`, computed identically by Algorithms 4 and 5. -/
public theorem witnessStream_nondegenerate :
    (2, 3) ∈ witnessStream.latencyListsAlgo 0 2 ∧
    (5, 6) ∈ witnessStream.latencyListsAlgo 0 2 ∧
    witnessStream.vspAlgo 1 0 3 2 = witnessStream.spVolume 1 0 3 2 ∧
    0 < witnessStream.contributionAlgo 0 2 (5 / 2) 1 (witnessStream.latencyListsAlgo 0 2) ∧
    0 < witnessStream.betweennessAlgo (5 / 2) 1 := by
  -- Any path in `witnessStream` from `(i, 0)` to `(j, 2)` takes `{0, 1}` then `{1, 2}`.
  have hpath02 : ∀ {i j : ℝ} {p : TemporalSeq (Fin 3)},
      witnessStream.IsPath i 0 j 2 p →
      ∃ r₁ r₂ : ℕ, ∃ h₁ : r₁ < p.steps.length, ∃ h₂ : r₂ < p.steps.length,
        r₁ < r₂ ∧
        ((1 ≤ (p.steps[r₁]'h₁).1 ∧ (p.steps[r₁]'h₁).1 ≤ 2) ∨
         (4 ≤ (p.steps[r₁]'h₁).1 ∧ (p.steps[r₁]'h₁).1 ≤ 5)) ∧
        ((p.steps[r₂]'h₂).1 = 3 ∨ (p.steps[r₂]'h₂).1 = 6) := by
    intro i j p hp
    -- First step leaving `0` must use `{0, 1}`; every earlier vertex equals `0`.
    have h0_ex : ∃ r₁ : ℕ, ∃ h₁ : r₁ < p.steps.length,
        s(p.vertex r₁, p.vertex (r₁ + 1)) = s((0 : Fin 3), 1) ∧
        p.vertex (r₁ + 1) = 1 ∧
        ∀ k, k ≤ r₁ → p.vertex k = 0 := by
      have hne_last : p.vertex p.steps.length ≠ 0 := by
        rw [p.vertex_length, hp.2.2.1]; decide
      let S : Finset (Fin (p.steps.length + 1)) :=
        Finset.univ.filter fun m ↦ p.vertex m.val ≠ 0
      have hSne : S.Nonempty :=
        ⟨⟨p.steps.length, Nat.lt_succ_self _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_last⟩⟩
      let m := S.min' hSne
      have hm_ne : p.vertex m.val ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hm_pos : 0 < m.val := by
        by_contra h0; push Not at h0
        have hm0 : m.val = 0 := Nat.eq_zero_of_le_zero h0
        exact hm_ne (by rw [hm0, p.vertex_zero, hp.2.1])
      have hr1_lt : m.val - 1 < p.steps.length := by have := m.isLt; omega
      have hall0 : ∀ k, k ≤ m.val - 1 → p.vertex k = 0 := by
        intro k hk
        by_contra hkne
        have hle : m ≤ ⟨k, by have := m.isLt; omega⟩ :=
          Finset.min'_le S ⟨k, by have := m.isLt; omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne⟩)
        have : m.val ≤ k := hle
        omega
      have hprev0 : p.vertex (m.val - 1) = 0 := hall0 (m.val - 1) le_rfl
      have hadj := hp.2.2.2.1 (m.val - 1) hr1_lt
      have hsucc : m.val - 1 + 1 = m.val := by omega
      rw [hprev0, hsucc] at hadj
      rcases (witnessStream_adj_iff _ _ _).mp hadj with ⟨hsym, _⟩ | ⟨hsym, _⟩
      · have hv1 : p.vertex m.val = 1 := by
          have hmem : p.vertex m.val ∈ s((0 : Fin 3), 1) := by
            rw [← hsym]; exact Sym2.mem_mk_right _ _
          simp only [Sym2.mem_iff] at hmem
          exact hmem.resolve_left hm_ne
        exact ⟨m.val - 1, hr1_lt, by rw [hprev0, hsucc]; exact hsym, hsucc ▸ hv1, hall0⟩
      · exfalso
        have hmem : (0 : Fin 3) ∈ s((1 : Fin 3), 2) := by
          rw [← hsym]; exact Sym2.mem_mk_left _ _
        revert hmem; decide
    rcases h0_ex with ⟨r₁, hr₁, hsym₁, hv1_eq, hall0⟩
    have hadj₁ := (witnessStream_adj_iff _ _ _).mp (hp.2.2.2.1 r₁ hr₁)
    have ht₁ : (1 ≤ (p.steps[r₁]'hr₁).1 ∧ (p.steps[r₁]'hr₁).1 ≤ 2) ∨
        (4 ≤ (p.steps[r₁]'hr₁).1 ∧ (p.steps[r₁]'hr₁).1 ≤ 5) := by
      rcases hadj₁ with ⟨_, ht⟩ | ⟨h2, _⟩
      · exact ht
      · exfalso; have : s((0 : Fin 3), 1) = s((1 : Fin 3), 2) := hsym₁.symm.trans h2
        revert this; decide
    -- First index where vertex `2` is reached must strictly follow `r₁`.
    have h2_ex : ∃ r₂ : ℕ, ∃ h₂ : r₂ < p.steps.length,
        r₁ < r₂ ∧ s(p.vertex r₂, p.vertex (r₂ + 1)) = s((1 : Fin 3), 2) := by
      let S2 : Finset (Fin (p.steps.length + 1)) :=
        Finset.univ.filter fun m ↦ p.vertex m.val = 2
      have hS2ne : S2.Nonempty :=
        ⟨⟨p.steps.length, Nat.lt_succ_self _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [p.vertex_length, hp.2.2.1]⟩⟩
      let m := S2.min' hS2ne
      have hm_eq : p.vertex m.val = 2 := (Finset.mem_filter.mp (Finset.min'_mem S2 hS2ne)).2
      have hm_gt : r₁ + 1 < m.val := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, hv1_eq] at hm_eq; revert hm_eq; decide
        · have h0 := hall0 m.val (by omega)
          rw [h0] at hm_eq; revert hm_eq; decide
      have hr2_lt : m.val - 1 < p.steps.length := by have := m.isLt; omega
      have hsucc : m.val - 1 + 1 = m.val := by omega
      have hadj2 := hp.2.2.2.1 (m.val - 1) hr2_lt
      rw [hsucc, hm_eq] at hadj2
      rcases (witnessStream_adj_iff _ _ _).mp hadj2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exfalso
        have : (2 : Fin 3) ∈ s((0 : Fin 3), 1) := by rw [← h1]; exact Sym2.mem_mk_right _ _
        revert this; decide
      · exact ⟨m.val - 1, hr2_lt, by omega, by rw [hsucc, hm_eq]; exact h2⟩
    rcases h2_ex with ⟨r₂, hr₂, hlt12, hsym₂⟩
    have hadj₂ := (witnessStream_adj_iff _ _ _).mp (hp.2.2.2.1 r₂ hr₂)
    have ht₂ : (p.steps[r₂]'hr₂).1 = 3 ∨ (p.steps[r₂]'hr₂).1 = 6 := by
      rcases hadj₂ with ⟨h1, _⟩ | ⟨_, ht⟩
      · exfalso; have : s((1 : Fin 3), 2) = s((0 : Fin 3), 1) := hsym₂.symm.trans h1
        revert this; decide
      · exact ht
    exact ⟨r₁, r₂, hr₁, hr₂, hlt12, ht₁, ht₂⟩
  -- Every path from `0` to `2` has length ≥ 2 and duration ≥ 1.
  have hdur_ge_one : ∀ {i j : ℝ} {p : TemporalSeq (Fin 3)},
      witnessStream.IsPath i 0 j 2 p → 1 ≤ p.duration ∧ 2 ≤ p.length := by
    intro i j p hp
    obtain ⟨r₁, r₂, hr₁, hr₂, hlt12, ht₁, ht₂⟩ := hpath02 hp
    have hne : p.steps ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlen : 0 < p.steps.length := List.length_pos_of_ne_nil hne
    have hstart : p.startTime hne ≤ (p.steps[r₁]'hr₁).1 := by
      simpa [TemporalSeq.startTime_eq_head, List.head_eq_getElem_zero] using
        hp.2.2.2.2.2 0 r₁ hlen hr₁ (Nat.zero_le _)
    have harr : (p.steps[r₂]'hr₂).1 ≤ p.arrivalTime hne := by
      simpa [TemporalSeq.arrivalTime_eq_getLast, List.getLast_eq_getElem] using
        hp.2.2.2.2.2 r₂ (p.steps.length - 1) hr₂ (by omega) (by omega)
    have hmon := hp.2.2.2.2.2 r₁ r₂ hr₁ hr₂ (le_of_lt hlt12)
    rw [p.duration_eq_sub hne]
    refine ⟨?_, by simp [TemporalSeq.length_eq_steps_length]; omega⟩
    rcases ht₁ with ⟨_, h1b⟩ | ⟨h4a, h4b⟩ <;> rcases ht₂ with h3 | h6 <;> linarith
  -- Explicit 2-step paths for `(2, 3)` and `(5, 6)`.
  let p₁ : TemporalSeq (Fin 3) := ⟨0, [(2, 1), (3, 2)]⟩
  let p₂ : TemporalSeq (Fin 3) := ⟨0, [(5, 1), (6, 2)]⟩
  have hp₁ : witnessStream.IsPath 2 0 3 2 p₁ := by
    refine ⟨by norm_num, rfl, by rw [p₁.last_of_steps_ne_nil (by simp [p₁])]; rfl,
      fun r hr ↦ ?_, fun r hr ↦ ?_, fun r₁ r₂ h₁ h₂ hle ↦ ?_⟩
    · simp only [p₁, List.length_cons, List.length_nil] at hr
      interval_cases r
      · rw [p₁.vertex_zero, p₁.vertex_succ (by simp [p₁]), witnessStream_adj_iff]
        left; exact ⟨rfl, Or.inl ⟨by simp [p₁], by simp [p₁]⟩⟩
      · rw [p₁.vertex_succ (by simp [p₁]), p₁.vertex_succ (by simp [p₁]), witnessStream_adj_iff]
        right; exact ⟨rfl, Or.inl rfl⟩
    · simp only [p₁, List.length_cons, List.length_nil] at hr
      interval_cases r <;> simp [p₁] <;> norm_num
    · simp only [p₁, List.length_cons, List.length_nil] at h₁ h₂
      interval_cases r₁ <;> interval_cases r₂ <;> simp [p₁]; norm_num at *
  have hp₂ : witnessStream.IsPath 5 0 6 2 p₂ := by
    refine ⟨by norm_num, rfl, by rw [p₂.last_of_steps_ne_nil (by simp [p₂])]; rfl,
      fun r hr ↦ ?_, fun r hr ↦ ?_, fun r₁ r₂ h₁ h₂ hle ↦ ?_⟩
    · simp only [p₂, List.length_cons, List.length_nil] at hr
      interval_cases r
      · rw [p₂.vertex_zero, p₂.vertex_succ (by simp [p₂]), witnessStream_adj_iff]
        left; exact ⟨rfl, Or.inr ⟨by simp only [p₂, List.getElem_cons_zero]; norm_num,
          by simp [p₂]⟩⟩
      · rw [p₂.vertex_succ (by simp [p₂]), p₂.vertex_succ (by simp [p₂]), witnessStream_adj_iff]
        right; exact ⟨rfl, Or.inr rfl⟩
    · simp only [p₂, List.length_cons, List.length_nil] at hr
      interval_cases r <;> simp [p₂] <;> norm_num
    · simp only [p₂, List.length_cons, List.length_nil] at h₁ h₂
      interval_cases r₁ <;> interval_cases r₂ <;> simp [p₂]; norm_num at *
  have hlp1 : witnessStream.IsLatencyPair 0 2 2 3 := by
    refine ⟨⟨by simp [witnessStream], by simp [witnessStream]; norm_num⟩,
      ⟨by simp [witnessStream], by simp [witnessStream]; norm_num⟩, ⟨p₁, hp₁⟩, ?_⟩
    apply le_antisymm (witnessStream.latency_le_sub ⟨p₁, hp₁⟩)
    obtain ⟨q, hq, hqdur⟩ := witnessStream.exists_fastestPath ⟨p₁, hp₁⟩
    rw [← hqdur]; linarith [(hdur_ge_one hq).1]
  have hlp2 : witnessStream.IsLatencyPair 0 2 5 6 := by
    refine ⟨⟨by simp [witnessStream], by simp [witnessStream]; norm_num⟩,
      ⟨by simp [witnessStream], by simp [witnessStream]; norm_num⟩, ⟨p₂, hp₂⟩, ?_⟩
    apply le_antisymm (witnessStream.latency_le_sub ⟨p₂, hp₂⟩)
    obtain ⟨q, hq, hqdur⟩ := witnessStream.exists_fastestPath ⟨p₂, hp₂⟩
    rw [← hqdur]; linarith [(hdur_ge_one hq).1]
  have hmem1 : (2, 3) ∈ witnessStream.latencyList 0 2 := by
    have ⟨h1, h2⟩ := isLatencyPair_eventTimes_of_ne hlp1 (by norm_num)
    exact (witnessStream.mem_latencyList_iff 0 2 (2, 3)).mpr ⟨h1, h2, hlp1⟩
  have hmem2 : (5, 6) ∈ witnessStream.latencyList 0 2 := by
    have ⟨h1, h2⟩ := isLatencyPair_eventTimes_of_ne hlp2 (by norm_num)
    exact (witnessStream.mem_latencyList_iff 0 2 (5, 6)).mpr ⟨h1, h2, hlp2⟩
  -- Prove `0 < witnessStream.nodePairContribution 0 2 (5 / 2) 1`.
  have hpos_contrib : 0 < witnessStream.nodePairContribution 0 2 (5 / 2) 1 := by
    have hed23 : witnessStream.edist 2 0 3 2 = 2 := by
      apply le_antisymm (witnessStream.edist_le_length hp₁)
      obtain ⟨q, hq, hql⟩ := witnessStream.exists_path_length_eq_edist ⟨p₁, hp₁⟩
      rw [← hql]; exact Nat.cast_le.mpr (hdur_ge_one hq).2
    have hsp1 : witnessStream.IsPath 2 0 (5 / 2) 1 (TemporalSeq.single 0 2 1) :=
      isPath_single le_rfl (by norm_num)
        ((witnessStream_adj_iff 2 0 1).mpr (Or.inl ⟨rfl, Or.inl ⟨by norm_num, by norm_num⟩⟩))
    have hsp2 : witnessStream.IsPath (5 / 2) 1 3 2 (TemporalSeq.single 1 3 2) :=
      isPath_single (by norm_num) le_rfl
        ((witnessStream_adj_iff 3 1 2).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    have hed_left : witnessStream.edist 2 0 (5 / 2) 1 = 1 := by
      apply le_antisymm (witnessStream.edist_le_length hsp1)
      obtain ⟨q, hq, hql⟩ := witnessStream.exists_path_length_eq_edist ⟨_, hsp1⟩
      rw [← hql]
      have hpos : 0 < q.length := by
        by_contra h0; push Not at h0
        have hnil : q.steps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
        have : (0 : Fin 3) = 1 := by
          have := hq.2.2.1; rw [q.last_of_steps_nil hnil, hq.2.1] at this; exact this
        revert this; decide
      exact Nat.cast_le.mpr hpos
    have hed_right : witnessStream.edist (5 / 2) 1 3 2 = 1 := by
      apply le_antisymm (witnessStream.edist_le_length hsp2)
      obtain ⟨q, hq, hql⟩ := witnessStream.exists_path_length_eq_edist ⟨_, hsp2⟩
      rw [← hql]
      have hpos : 0 < q.length := by
        by_contra h0; push Not at h0
        have hnil : q.steps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
        have : (1 : Fin 3) = 2 := by
          have := hq.2.2.1; rw [q.last_of_steps_nil hnil, hq.2.1] at this; exact this
        revert this; decide
      exact Nat.cast_le.mpr hpos
    have hcond : (2 : ℝ) ≤ 5 / 2 ∧ (5 / 2 : ℝ) ≤ 3 ∧
        witnessStream.Reachable 2 0 (5 / 2) 1 ∧ witnessStream.Reachable (5 / 2) 1 3 2 ∧
        witnessStream.edist 2 0 3 2 =
          witnessStream.edist 2 0 (5 / 2) 1 + witnessStream.edist (5 / 2) 1 3 2 :=
      ⟨by norm_num, by norm_num, ⟨_, hsp1⟩, ⟨_, hsp2⟩, by rw [hed23, hed_left, hed_right]; rfl⟩
    have hth := (witnessStream.sfpThroughVolume_ne_zero_iff (by decide) hlp1 (5 / 2) 1).mpr hcond
    -- Every `q ∈ witnessStream.spSet 2 0 3 2` equals `p₁` and involves `(5 / 2, 1)`.
    have hsp_eq_th :
        witnessStream.sfpThroughSet 2 0 3 2 (5 / 2) 1 = witnessStream.spSet 2 0 3 2 := by
      ext q
      constructor
      · intro hq
        rw [← witnessStream.sfpSet_eq_spSet_of_isLatencyPair hlp1]; exact hq.1
      · intro hq
        refine ⟨by change q ∈ witnessStream.sfpSet 2 0 3 2
                   rw [witnessStream.sfpSet_eq_spSet_of_isLatencyPair hlp1]; exact hq, ?_⟩
        obtain ⟨r₁, r₂, hr₁, hr₂, hlt12, ht₁, ht₂⟩ := hpath02 hq.1
        have hqlen : q.steps.length = 2 := Nat.cast_injective (hq.2.trans hed23)
        have hr10 : r₁ = 0 := by omega
        have hr21 : r₂ = 1 := by omega
        subst hr10 hr21
        have hq0_ge : (2 : ℝ) ≤ (q.steps[0]'hr₁).1 := by simpa using (hq.1.2.2.2.2.1 0 hr₁).1
        have hq1_le : (q.steps[1]'hr₂).1 ≤ 3 := (hq.1.2.2.2.2.1 1 hr₂).2
        have hq0_eq : (q.steps[0]'hr₁).1 = 2 := by
          rcases ht₁ with ⟨_, h2⟩ | ⟨h4, _⟩ <;> linarith [hq.1.2.2.2.2.2 0 1 hr₁ hr₂ (by omega)]
        have hq1_eq : (q.steps[1]'hr₂).1 = 3 := by rcases ht₂ with h3 | h6 <;> linarith
        have hv1 : (q.steps[0]'hr₁).2 = 1 := by
          have hadj0 := hq.1.2.2.2.1 0 hr₁
          rw [q.vertex_zero, hq.1.2.1, q.vertex_succ hr₁, hq0_eq, witnessStream_adj_iff] at hadj0
          rcases hadj0 with ⟨hsym, _⟩ | ⟨_, h36⟩
          · have hmem : (q.steps[0]'hr₁).2 ∈ s((0 : Fin 3), 1) := by
              rw [← hsym]; exact Sym2.mem_mk_right _ _
            have hne0 : (q.steps[0]'hr₁).2 ≠ 0 := fun h0 ↦ by simp [h0] at hsym
            simp only [Sym2.mem_iff] at hmem
            exact hmem.resolve_left hne0
          · rcases h36 with h3 | h6 <;> norm_num at *
        refine ⟨List.ne_nil_of_length_pos (by omega),
          Or.inr (Or.inr ⟨0, by omega, hv1.symm, ?_, ?_⟩)⟩
        · rw [hq0_eq]; norm_num
        · rw [hq1_eq]; norm_num
    have hvol_eq : witnessStream.sfpThroughVolume 2 0 3 2 (5 / 2) 1 =
        witnessStream.spVolume 2 0 3 2 := by
      rw [sfpThroughVolume_eq_pathSetVolume, spVolume_eq_pathSetVolume, hsp_eq_th]
    have hmid_pos : 0 < (witnessStream.spVolume 2 0 3 2).size :=
      pathSetVolume_size_pos_of_nonempty (witnessStream.sp_isFiniteDisjointUnion_slidingSet 2 0 3 2)
        ⟨p₁, hp₁, by simp [p₁, TemporalSeq.length_eq_steps_length, hed23]⟩
    -- Prove `S = 0 < 2` and `3 < 8 = A` (no strictly better pair exists since every path has
    -- duration ≥ 1 and length ≥ 2, and `2 ≠ 3`).
    have hS0 : witnessStream.contribLeftBound 0 2 2 3 = 0 := by
      rcases witnessStream.contribLeftBound_cases 0 2 2 3 with hα | ⟨h23, _, _⟩ |
          ⟨q, hq_ll, _, _, hbet⟩ | ⟨q, hq_ll, _, _, hq_eq, _, _⟩
      · exact hα
      · norm_num at h23
      · have hqlp := ((witnessStream.mem_latencyList_iff 0 2 q).mp hq_ll).2.2
        obtain ⟨r, hr, hrdur⟩ := witnessStream.exists_fastestPath hqlp.2.2.1
        have hd1 := (hdur_ge_one hr).1
        rw [hrdur, hqlp.2.2.2] at hd1
        rcases hbet with hlt_d | ⟨_, hlt_e⟩
        · linarith
        · obtain ⟨r', hr', hr'len⟩ := witnessStream.exists_path_length_eq_edist hqlp.2.2.1
          rw [← hr'len, hed23] at hlt_e
          have hle1 : r'.length ≤ 1 := by simpa using hlt_e
          have hge2 := (hdur_ge_one hr').2
          omega
      · exfalso
        have hqlp := ((witnessStream.mem_latencyList_iff 0 2 q).mp hq_ll).2.2
        obtain ⟨r, hr, hrdur⟩ := witnessStream.exists_fastestPath hqlp.2.2.1
        have hd1 := (hdur_ge_one hr).1
        rw [hrdur, hqlp.2.2.2, hq_eq, sub_self] at hd1
        linarith
    have hA8 : witnessStream.contribRightBound 0 2 2 3 = 8 := by
      rcases witnessStream.contribRightBound_cases 0 2 2 3 with hω | ⟨h23, _, _⟩ |
          ⟨q, hq_ll, _, _, hbet⟩ | ⟨q, hq_ll, _, _, hq_eq, _, _⟩
      · exact hω
      · norm_num at h23
      · have hqlp := ((witnessStream.mem_latencyList_iff 0 2 q).mp hq_ll).2.2
        obtain ⟨r, hr, hrdur⟩ := witnessStream.exists_fastestPath hqlp.2.2.1
        have hd1 := (hdur_ge_one hr).1
        rw [hrdur, hqlp.2.2.2] at hd1
        rcases hbet with hlt_d | ⟨_, hlt_e⟩
        · linarith
        · obtain ⟨r', hr', hr'len⟩ := witnessStream.exists_path_length_eq_edist hqlp.2.2.1
          rw [← hr'len, hed23] at hlt_e
          have hle1 : r'.length ≤ 1 := by simpa using hlt_e
          have hge2 := (hdur_ge_one hr').2
          omega
      · exfalso
        have hqlp := ((witnessStream.mem_latencyList_iff 0 2 q).mp hq_ll).2.2
        obtain ⟨r, hr, hrdur⟩ := witnessStream.exists_fastestPath hqlp.2.2.1
        have hd1 := (hdur_ge_one hr).1
        rw [hrdur, hqlp.2.2.2, hq_eq, sub_self] at hd1
        linarith
    -- Evaluate Lemma 6 and bound below by the single corner term `(k = Fin.last, k' = 0)`.
    rw [witnessStream.nodePairContribution_eq_sum hlp1 hth]
    set lp := witnessStream.centeredLeftPairs 0 2 2 3
    set rp := witnessStream.centeredRightPairs 0 2 2 3
    set sSeq := witnessStream.centeredStartSeq 0 2 2 3
    set aSeq := witnessStream.centeredArrivalSeq 0 2 2 3
    let term : Fin (lp.length + 1) → Fin (rp.length + 1) → ℝ := fun k k' ↦
      (sSeq k.succ - sSeq k.castSucc) * (aSeq k'.succ - aSeq k'.castSucc) *
      (witnessStream.sfpThroughVolume 2 0 3 2 (5 / 2) 1).div
        ((Volume.listSum ((lp.drop k.val).map fun q ↦ witnessStream.spVolume q.1 0 q.2 2)).add
          ((Volume.listSum ((rp.take k'.val).map fun q ↦ witnessStream.spVolume q.1 0 q.2 2)).add
            (witnessStream.spVolume 2 0 3 2)))
    have hterm_nonneg : ∀ k k', 0 ≤ term k k' := fun k k' ↦ by
      have hs_le := witnessStream.centeredStartSeq_mono 0 2 2 3 hlp1.1
        (show k.castSucc ≤ k.succ from Nat.le_succ k.val)
      have ha_le := witnessStream.centeredArrivalSeq_mono 0 2 2 3 hlp1.2.1
        (show k'.castSucc ≤ k'.succ from Nat.le_succ k'.val)
      have hvl : ∀ xs : List (ℝ × ℝ),
          0 ≤ (Volume.listSum (xs.map fun q ↦ witnessStream.spVolume q.1 0 q.2 2)).size := by
        intro xs; induction xs with
        | nil => simp
        | cons q rest ih =>
          rw [List.map_cons, Volume.listSum_cons]
          exact volume_add_size_nonneg (witnessStream.spVolume_size_nonneg ..) ih
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hs_le) (sub_nonneg.mpr ha_le))
        (volume_div_nonneg (by rw [hvol_eq]; exact le_of_lt hmid_pos)
          (volume_add_size_nonneg (hvl _)
            (volume_add_size_nonneg (hvl _) (le_of_lt hmid_pos))))
    let k0 : Fin (lp.length + 1) := Fin.last lp.length
    let k0' : Fin (rp.length + 1) := 0
    have hterm_pos : 0 < term k0 k0' := by
      have hs_lt : sSeq k0.castSucc < sSeq k0.succ := by
        have hsucc : sSeq k0.succ = 2 :=
          witnessStream.centeredStartSeq_of_last 0 2 2 3 (by simp [k0]) (by simp [k0, lp])
        rw [hsucc]
        dsimp only [sSeq]
        by_cases h0 : k0.castSucc.val = 0
        · rw [witnessStream.centeredStartSeq_of_val_zero 0 2 2 3 h0, hS0]; norm_num
        · have hlt : k0.castSucc.val - 1 < (witnessStream.centeredLeftPairs 0 2 2 3).length := by
            have h0' : k0.val ≠ 0 := h0
            simp only [k0, Fin.val_castSucc, Fin.val_last] at h0' ⊢
            change lp.length - 1 < lp.length
            omega
          rw [witnessStream.centeredStartSeq_of_pos_lt 0 2 2 3 h0 hlt]
          exact ((witnessStream.mem_centeredLeftPairs_iff 0 2 2 3 _).mp
            (List.getElem_mem hlt)).2.2.1
      have ha_lt : aSeq k0'.castSucc < aSeq k0'.succ := by
        have h0 : aSeq k0'.castSucc = 3 :=
          witnessStream.centeredArrivalSeq_of_val_zero 0 2 2 3 (by simp [k0'])
        rw [h0]
        dsimp only [aSeq]
        have hne : k0'.succ.val ≠ 0 := by simp [k0']
        by_cases hlt : k0'.succ.val - 1 < (witnessStream.centeredRightPairs 0 2 2 3).length
        · rw [witnessStream.centeredArrivalSeq_of_pos_lt 0 2 2 3 hne hlt]
          exact ((witnessStream.mem_centeredRightPairs_iff 0 2 2 3 _).mp
            (List.getElem_mem hlt)).2.1
        · rw [witnessStream.centeredArrivalSeq_of_last 0 2 2 3 hne (not_lt.mp hlt), hA8]; norm_num
      have hdiv1 : (witnessStream.sfpThroughVolume 2 0 3 2 (5 / 2) 1).div
          ((Volume.listSum ((lp.drop k0.val).map fun q ↦ witnessStream.spVolume q.1 0 q.2 2)).add
            ((Volume.listSum ((rp.take k0'.val).map fun q ↦ witnessStream.spVolume q.1 0 q.2 2)).add
              (witnessStream.spVolume 2 0 3 2))) = 1 := by
        simp only [k0, k0', Fin.val_last, Fin.val_zero, List.drop_length, List.take_zero,
          List.map_nil, Volume.listSum_nil, Volume.zero_add, hvol_eq]
        rw [Volume.div_of_eq_dim rfl, div_self (ne_of_gt hmid_pos)]
      change 0 < (sSeq k0.succ - sSeq k0.castSucc) * (aSeq k0'.succ - aSeq k0'.castSucc) * _
      rw [hdiv1, mul_one]
      exact mul_pos (sub_pos.mpr hs_lt) (sub_pos.mpr ha_lt)
    have hle_row : term k0 k0' ≤ ∑ k' : Fin (rp.length + 1), term k0 k' :=
      Finset.single_le_sum (f := fun k' ↦ term k0 k') (fun k' _ ↦ hterm_nonneg k0 k')
        (Finset.mem_univ k0')
    have hle_all : (∑ k' : Fin (rp.length + 1), term k0 k') ≤
        ∑ k : Fin (lp.length + 1), ∑ k' : Fin (rp.length + 1), term k k' :=
      Finset.single_le_sum (f := fun k ↦ ∑ k' : Fin (rp.length + 1), term k k')
        (fun k _ ↦ Finset.sum_nonneg fun k' _ ↦ hterm_nonneg k k') (Finset.mem_univ k0)
    exact lt_of_lt_of_le hterm_pos (hle_row.trans hle_all)
  have hpos_bet : 0 < witnessStream.betweenness (5 / 2) 1 := by
    unfold betweenness
    have hle1 : witnessStream.nodePairContribution 0 2 (5 / 2) 1 ≤
        ∑ w : Fin 3, witnessStream.nodePairContribution 0 w (5 / 2) 1 :=
      Finset.single_le_sum (f := fun w ↦ witnessStream.nodePairContribution 0 w (5 / 2) 1)
        (fun w _ ↦ witnessStream.nodePairContribution_nonneg 0 w (5 / 2) 1) (Finset.mem_univ 2)
    have hle2 : (∑ w : Fin 3, witnessStream.nodePairContribution 0 w (5 / 2) 1) ≤
        ∑ u : Fin 3, ∑ w : Fin 3, witnessStream.nodePairContribution u w (5 / 2) 1 :=
      Finset.single_le_sum
        (f := fun u ↦ ∑ w : Fin 3, witnessStream.nodePairContribution u w (5 / 2) 1)
        (fun u _ ↦ Finset.sum_nonneg fun w _ ↦
          witnessStream.nodePairContribution_nonneg u w (5 / 2) 1)
        (Finset.mem_univ 0)
    exact lt_of_lt_of_le hpos_contrib (hle1.trans hle2)
  refine ⟨?_, ?_, witnessStream.vspAlgo_eq_spVolume 1 0 3 2, ?_, ?_⟩
  · rw [witnessStream.latencyListsAlgo_eq_latencyList 0 2]; exact hmem1
  · rw [witnessStream.latencyListsAlgo_eq_latencyList 0 2]; exact hmem2
  · rw [witnessStream.latencyListsAlgo_eq_latencyList 0 2,
      witnessStream.contributionAlgo_eq_nodePairContribution 0 2 (5 / 2) 1]
    exact hpos_contrib
  · rw [witnessStream.betweennessAlgo_eq_betweenness (5 / 2) 1]
    exact hpos_bet

end LinkStream

end Papers.arxiv_2102_06543
