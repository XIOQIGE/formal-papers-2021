module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.SuperlinearPreprocHeap
public import Papers.arxiv_2101_01945.SuperlinearPreprocSCC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Support: Pull-Based SCC Dynamic Programming (`Z_c` Prefix Lists)

Given the reverse-topological Kosaraju SCC decomposition of a product CSR graph `G`
(`G.numVerts = N * Q`, `2 ≤ Q`, `comp[w] ≤ comp[v]` for all edges `v → w`, flat buckets
`sccOff` in bank `22`, `sccVerts` in bank `23`), computes for every SCC `c ∈ [0 .. ℓ)` a flat
prefix list `Z[c]` stored in banks `26` (`zOff`) and `27` (`zVals`):

- **`sccDPSortedProg`** (for **Theorem 7.1**): uses `heapInsertCapKProg` + `heapPopAllSortedProg`
  and timestamp bank `24` to compute the exact `min K |sccTargets c|` smallest reachable target
  vertices in strictly increasing order in `O((V + M) * K * (Nat.log 2 K + 1))` steps.
- **`sccDPUnsortedProg`** (for **Corollary 7.3**): uses timestamp bank `24` and direct capped
  append to compute `min K |sccTargets c|` distinct reachable target vertices in `O((V + M) * K)`
  steps.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Pure SCC Target Sets & Top-`K` Transfer Lemmas -/

/-- Set of database target indices `x < N` whose accepting product vertex `x * Q + 1` is reachable
in `G` from some (equivalently every) vertex in SCC `c`. -/
@[expose] noncomputable def sccTargets (G : CSRGraph) (N Q : ℕ) (comp : ℕ → ℕ) (c : ℕ) :
    Finset ℕ :=
  let := Classical.propDecidable
  (Finset.range N).filter fun x ↦ ∃ v < G.numVerts, comp v = c ∧ G.reaches v (x * Q + 1)

theorem mem_sccTargets_iff {G : CSRGraph} {N Q : ℕ} {comp : ℕ → ℕ} {c x : ℕ} :
    x ∈ sccTargets G N Q comp c ↔
      x < N ∧ ∃ v < G.numVerts, comp v = c ∧ G.reaches v (x * Q + 1) := by
  simp only [sccTargets, Finset.mem_filter, Finset.mem_range]

theorem sccTargets_mem_of_self {G : CSRGraph} {N Q : ℕ} {comp : ℕ → ℕ}
    (hV : G.numVerts = N * Q) (_hQ : 2 ≤ Q) {c v : ℕ}
    (hv : v < G.numVerts) (hc : comp v = c) (hmod : v % Q = 1) :
    v / Q ∈ sccTargets G N Q comp c := by
  rw [mem_sccTargets_iff]
  have hdiv : v / Q < N := by
    rw [hV] at hv
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have heq : v / Q * Q + 1 = v := by
    have := Nat.div_add_mod v Q
    rw [hmod] at this
    linarith [Nat.mul_comm Q (v / Q)]
  exact ⟨hdiv, v, hv, hc, by rw [heq]; exact G.reaches_refl_of_lt hv⟩

theorem sccTargets_subset_of_edge {G : CSRGraph} {N Q : ℕ} {comp : ℕ → ℕ}
    (hscc : ∀ u < G.numVerts, ∀ v < G.numVerts, comp u = comp v ↔ G.SameSCC u v)
    {c v w : ℕ} (hv : v < G.numVerts) (hcv : comp v = c) (he : G.hasEdge v w) :
    sccTargets G N Q comp (comp w) ⊆ sccTargets G N Q comp c := by
  intro x hx
  rw [mem_sccTargets_iff] at hx ⊢
  obtain ⟨hxN, w', hw', hcw', hrw'⟩ := hx
  have hw : w < G.numVerts := G.hasEdge_snd_lt he
  have hsame : G.SameSCC w w' := (hscc w hw w' hw').mp hcw'.symm
  exact ⟨hxN, v, hv, hcv,
    CSRGraph.reaches_trans (G.reaches_single he) (CSRGraph.reaches_trans hsame.1 hrw')⟩

theorem sccTargets_mem_iff_reaches {G : CSRGraph} {N Q : ℕ} {comp : ℕ → ℕ}
    (hscc : ∀ u < G.numVerts, ∀ v < G.numVerts, comp u = comp v ↔ G.SameSCC u v)
    {v x : ℕ} (hv : v < G.numVerts) (hx : x < N) :
    x ∈ sccTargets G N Q comp (comp v) ↔ G.reaches v (x * Q + 1) := by
  rw [mem_sccTargets_iff]
  constructor
  · rintro ⟨_, v', hv', hcv', hr'⟩
    exact CSRGraph.reaches_trans ((hscc v hv v' hv').mp hcv'.symm).1 hr'
  · intro hr
    exact ⟨hx, v, hv, rfl, hr⟩

theorem sccTargets_mem_decomp {G : CSRGraph} {N Q : ℕ} {comp : ℕ → ℕ}
    (htopo : ∀ u v, G.hasEdge u v → comp v ≤ comp u)
    {c x : ℕ} (hx : x ∈ sccTargets G N Q comp c) :
    (x * Q + 1 < G.numVerts ∧ comp (x * Q + 1) = c) ∨
      ∃ v w, v < G.numVerts ∧ comp v = c ∧ G.hasEdge v w ∧ comp w < c ∧
        x ∈ sccTargets G N Q comp (comp w) := by
  rw [mem_sccTargets_iff] at hx
  obtain ⟨hxN, v, hv, hcv, hreach⟩ := hx
  obtain ⟨_, htgt, hrt⟩ := hreach
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact Or.inl ⟨hv, hcv⟩
  | @head a b hab hbc ih =>
    have hba : comp b ≤ comp a := htopo a b hab
    have hb_lt : b < G.numVerts := G.hasEdge_snd_lt hab
    by_cases hlt : comp b < c
    · exact Or.inr ⟨a, b, hv, hcv, hab, hlt,
        mem_sccTargets_iff.mpr ⟨hxN, b, hb_lt, rfl, hb_lt, htgt, hbc⟩⟩
    · exact ih hb_lt (by omega) hb_lt

/-- If `xs` holds the top-`K` smallest elements of `S ⊆ T` and every `y ∈ T` having strictly fewer
than `K` elements of `T` below it belongs to `S`, then `xs` is also the top-`K` smallest of `T`. -/
theorem isTopKSmallest_of_subset_cover {K : ℕ} {S T : Finset ℕ} {xs : List ℕ}
    (hS : S ⊆ T) (hTop : IsTopKSmallest K S xs)
    (hcov : ∀ y ∈ T, (T.filter (· < y)).card < K → y ∈ S) :
    IsTopKSmallest K T xs := by
  obtain ⟨hnd, hlen, hsub, hsm⟩ := hTop
  have hsubT : ∀ x ∈ xs, x ∈ T := fun x hx ↦ hS (hsub x hx)
  have hxs_card : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hnd
  have hlt_all : ∀ x ∈ xs, ∀ y ∈ T, y ∉ xs → x < y := by
    intro x hx y hyT hynot
    by_contra hle
    have hy_lt_x : y < x := by
      have : y ≠ x := fun h ↦ hynot (h ▸ hx)
      omega
    have hdiff_ne : (T \ xs.toFinset).Nonempty :=
      ⟨y, Finset.mem_sdiff.mpr ⟨hyT, by simpa [List.mem_toFinset] using hynot⟩⟩
    set y0 := (T \ xs.toFinset).min' hdiff_ne
    have hy0_mem : y0 ∈ T \ xs.toFinset := Finset.min'_mem _ hdiff_ne
    have hy0_T : y0 ∈ T := (Finset.mem_sdiff.mp hy0_mem).1
    have hy0_not : y0 ∉ xs := by
      have := (Finset.mem_sdiff.mp hy0_mem).2
      simpa [List.mem_toFinset] using this
    have hy0_le_y : y0 ≤ y := Finset.min'_le _ y (Finset.mem_sdiff.mpr
      ⟨hyT, by simpa [List.mem_toFinset] using hynot⟩)
    have hfilt_sub : T.filter (· < y0) ⊆ xs.toFinset.erase x := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hz_in_xs : z ∈ xs.toFinset := by
        by_contra hznot
        have := Finset.min'_le (T \ xs.toFinset) z (Finset.mem_sdiff.mpr ⟨hz.1, hznot⟩)
        omega
      exact Finset.mem_erase.mpr ⟨by omega, hz_in_xs⟩
    have hfilt_card : (T.filter (· < y0)).card < K := by
      have hx_in : x ∈ xs.toFinset := List.mem_toFinset.mpr hx
      have h1 := Finset.card_le_card hfilt_sub
      rw [Finset.card_erase_of_mem hx_in, hxs_card] at h1
      have hxpos : 1 ≤ xs.length := List.length_pos_of_mem hx
      omega
    have hy0_S : y0 ∈ S := hcov y0 hy0_T hfilt_card
    have := hsm x hx y0 hy0_S hy0_not
    omega
  have hlenT : xs.length = min K T.card := by
    have hsub_fin : xs.toFinset ⊆ T := fun z hz ↦ hsubT z (List.mem_toFinset.mp hz)
    have hleT : xs.length ≤ T.card := by rw [← hxs_card]; exact Finset.card_le_card hsub_fin
    by_cases hltK : xs.length < K
    · have hTeq : T ⊆ xs.toFinset := by
        by_contra hnsub
        rw [Finset.not_subset] at hnsub
        obtain ⟨y, hyT, hynot⟩ := hnsub
        have hdiff_ne : (T \ xs.toFinset).Nonempty := ⟨y, Finset.mem_sdiff.mpr ⟨hyT, hynot⟩⟩
        set y0 := (T \ xs.toFinset).min' hdiff_ne
        have hy0_mem : y0 ∈ T \ xs.toFinset := Finset.min'_mem _ hdiff_ne
        have hy0_T : y0 ∈ T := (Finset.mem_sdiff.mp hy0_mem).1
        have hy0_not : y0 ∉ xs := by
          have := (Finset.mem_sdiff.mp hy0_mem).2
          simpa [List.mem_toFinset] using this
        have hfilt_sub : T.filter (· < y0) ⊆ xs.toFinset := by
          intro z hz
          rw [Finset.mem_filter] at hz
          by_contra hznot
          have := Finset.min'_le (T \ xs.toFinset) z (Finset.mem_sdiff.mpr ⟨hz.1, hznot⟩)
          omega
        have hfilt_card : (T.filter (· < y0)).card < K := by
          have h1 := Finset.card_le_card hfilt_sub
          rw [hxs_card] at h1; omega
        have hy0_S : y0 ∈ S := hcov y0 hy0_T hfilt_card
        have hScard : S.card = xs.length := by omega
        have hSsub : xs.toFinset ⊆ S := fun z hz ↦ hsub z (List.mem_toFinset.mp hz)
        have hSeq : xs.toFinset = S :=
          Finset.eq_of_subset_of_card_le hSsub (by rw [hxs_card, hScard])
        exact hy0_not (List.mem_toFinset.mp (hSeq.symm ▸ hy0_S))
      have hcardEq : T.card = xs.length :=
        le_antisymm (by rw [← hxs_card]; exact Finset.card_le_card hTeq) hleT
      omega
    · omega
  exact ⟨hnd, hlenT, hsubT, hlt_all⟩

theorem isTopKSmallest_of_perm {K : ℕ} {S : Finset ℕ} {xs ys : List ℕ}
    (h : IsTopKSmallest K S xs) (hp : ys.Perm xs) : IsTopKSmallest K S ys :=
  ⟨hp.nodup_iff.mpr h.1, hp.length_eq.trans h.2.1,
   fun x hx ↦ h.2.2.1 x (hp.subset hx),
   fun x hx y hy hny ↦ h.2.2.2 x (hp.subset hx) y hy (fun hmem ↦ hny (hp.symm.subset hmem))⟩

theorem isTopKSmallest_mem_of_lt_card {K : ℕ} {S : Finset ℕ} {xs : List ℕ}
    (h : IsTopKSmallest K S xs) {y : ℕ} (hy : y ∈ S)
    (hlt : (S.filter (· < y)).card < K) : y ∈ xs := by
  by_contra hynot
  have hsub : xs.toFinset ⊆ S.filter (· < y) := by
    intro x hx
    have hx' : x ∈ xs := List.mem_toFinset.mp hx
    exact Finset.mem_filter.mpr ⟨h.2.2.1 x hx', h.2.2.2 x hx' y hy hynot⟩
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.1, h.2.1] at hle
  have hSlt : (S.filter (· < y)).card < S.card := by
    have hss : S.filter (· < y) ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have : y ∈ S.filter (· < y) := by rwa [heq]
      rw [Finset.mem_filter] at this; omega
    exact Finset.card_lt_card hss
  omega

/-- Slice of bank `27` at `[base .. base + len)`. -/
@[expose] def zSlice (st : RAMState) (base len : ℕ) : List ℕ :=
  (List.range len).map (fun t ↦ st.mem 27 (base + t))

theorem zSlice_eq (st : RAMState) (base len : ℕ) :
    zSlice st base len = (List.range len).map (fun t ↦ st.mem 27 (base + t)) := rfl

theorem zSlice_length (st : RAMState) (base len : ℕ) : (zSlice st base len).length = len := by
  simp [zSlice]

theorem zSlice_eq_of_agree {st₁ st₂ : RAMState} {base len : ℕ}
    (h : ∀ a, base ≤ a → a < base + len → st₁.mem 27 a = st₂.mem 27 a) :
    zSlice st₁ base len = zSlice st₂ base len := by
  simp only [zSlice]
  exact List.map_congr_left fun t ht ↦ h (base + t) (by omega) (by rw [List.mem_range] at ht; omega)

/-! ### 2. Pull-Based SCC DP Programs (Sorted & Unsorted) -/

/-- Insert candidate `r31` into the current SCC's max-heap if `stamp[r31] ≠ c + 1` (`r42 = c`). -/
@[expose] def sccDPSortedInsertVal : RAMProg :=
  RAMProg.seqList
    [ .load 56 (.lit 24) (.reg 31)
    , .ite (.binOp .eq (.reg 56) (.binOp .add (.reg 42) (.lit 1)))
        .skip
        (RAMProg.seqList
          [ .store (.lit 24) (.reg 31) (.binOp .add (.reg 42) (.lit 1))
          , heapInsertCapKProg ]) ]

/-- Inner Z-list scan loop body for sorted DP. -/
@[expose] def sccDPSortedZBody : RAMProg :=
  RAMProg.seqList
    [ .load 31 (.lit 27) (.binOp .add (.reg 52) (.reg 54))
    , sccDPSortedInsertVal ]

/-- Inner outgoing-edge scan loop body for sorted DP. -/
@[expose] def sccDPSortedEdgeBody : RAMProg :=
  RAMProg.seqList
    [ .load 50 (.lit 2) (.binOp .add (.reg 47) (.reg 49))
    , .load 51 (.lit 19) (.reg 50)
    , .ite (.binOp .lt (.reg 51) (.reg 42))
        (RAMProg.seqList
          [ .load 52 (.lit 26) (.reg 51)
          , .load 53 (.lit 26) (.binOp .add (.reg 51) (.lit 1))
          , .forRange 54 (.binOp .sub (.reg 53) (.reg 52)) sccDPSortedZBody ])
        .skip ]

/-- Per-vertex body inside SCC `c` for sorted DP. -/
@[expose] def sccDPSortedVertBody : RAMProg :=
  RAMProg.seqList
    [ .load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45))
    , .assign 55 (.binOp .mod (.reg 46) (.reg 3))
    , .ite (.binOp .eq (.reg 55) (.lit 1))
        (RAMProg.seqList
          [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
          , sccDPSortedInsertVal ])
        .skip
    , .load 47 (.lit 1) (.reg 46)
    , .load 48 (.lit 1) (.binOp .add (.reg 46) (.lit 1))
    , .forRange 49 (.binOp .sub (.reg 48) (.reg 47)) sccDPSortedEdgeBody ]

/-- Per-component body `c = 0 .. ℓ - 1` for sorted DP. -/
@[expose] def sccDPSortedCompBody : RAMProg :=
  RAMProg.seqList
    [ .assign 30 (.lit 0)
    , .load 43 (.lit 22) (.reg 42)
    , .load 44 (.lit 22) (.binOp .add (.reg 42) (.lit 1))
    , .forRange 45 (.binOp .sub (.reg 44) (.reg 43)) sccDPSortedVertBody
    , .store (.lit 26) (.binOp .add (.reg 42) (.lit 1)) (.binOp .add (.reg 39) (.reg 30))
    , .assign 57 (.reg 30)
    , heapPopAllSortedProg
    , .assign 39 (.binOp .add (.reg 39) (.reg 57)) ]

/-- Complete sorted pull-based SCC DP program for **Theorem 7.1**. -/
@[expose] def sccDPSortedProg : RAMProg :=
  RAMProg.seqList
    [ .assign 39 (.lit 0)
    , .store (.lit 26) (.lit 0) (.lit 0)
    , .forRange 42 (.reg 7) sccDPSortedCompBody ]

/-! ### 3. Shared SCC Decomposition Hypothesis Bundle -/

/-- Valid Kosaraju SCC decomposition stored in banks `1, 2, 19, 22, 23` and registers `0..7`. -/
structure ValidSCCState (G : CSRGraph) (N Q K ℓ : ℕ) (st : RAMState) : Prop where
  hQ : 2 ≤ Q
  hK : 1 ≤ K
  hV : G.numVerts = N * Q
  hℓ : ℓ ≤ G.numVerts
  hr0 : st.regs 0 = N
  hr3 : st.regs 3 = Q
  hr4 : st.regs 4 = G.numVerts
  hr5 : st.regs 5 = G.numEdges
  hr6 : st.regs 6 = K
  hr7 : st.regs 7 = ℓ
  hGoff : ∀ i ≤ G.numVerts, st.mem 1 i = G.off i
  hGdst : ∀ p < G.numEdges, st.mem 2 p = G.dst p
  hcomp_lt : ∀ u < G.numVerts, st.mem 19 u < ℓ
  htopo : ∀ u v, G.hasEdge u v → st.mem 19 v ≤ st.mem 19 u
  hscc : ∀ u < G.numVerts, ∀ v < G.numVerts, st.mem 19 u = st.mem 19 v ↔ G.SameSCC u v
  hsccOff0 : st.mem 22 0 = 0
  hsccOffL : st.mem 22 ℓ = G.numVerts
  hsccOffMono : ∀ c < ℓ, st.mem 22 c < st.mem 22 (c + 1)
  hsccVertLt : ∀ i < G.numVerts, st.mem 23 i < G.numVerts
  hsccVertInj : ∀ i j, i < G.numVerts → j < G.numVerts → st.mem 23 i = st.mem 23 j → i = j
  hsccVertSurj : ∀ v < G.numVerts, ∃ i < G.numVerts, st.mem 23 i = v
  hsccVertComp : ∀ c < ℓ, ∀ i, st.mem 22 c ≤ i → i < st.mem 22 (c + 1) →
    st.mem 19 (st.mem 23 i) = c

theorem ValidSCCState.sccOff_le {G : CSRGraph} {N Q K ℓ : ℕ} {st : RAMState}
    (h : ValidSCCState G N Q K ℓ st) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ℓ) :
    st.mem 22 a ≤ st.mem 22 b := by
  have : ∀ d, a + d ≤ ℓ → st.mem 22 a ≤ st.mem 22 (a + d) := by
    intro d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (h.hsccOffMono (a + d) (by omega)).le
  simpa [Nat.add_sub_of_le hab] using this (b - a) (by omega)

theorem ValidSCCState.sccVert_of_comp {G : CSRGraph} {N Q K ℓ : ℕ} {st : RAMState}
    (h : ValidSCCState G N Q K ℓ st) {c v : ℕ} (hc : c < ℓ) (hv : v < G.numVerts)
    (hcv : st.mem 19 v = c) :
    ∃ i, st.mem 22 c ≤ i ∧ i < st.mem 22 (c + 1) ∧ st.mem 23 i = v := by
  obtain ⟨i, hi, hiv⟩ := h.hsccVertSurj v hv
  have hex : ∀ m ≤ ℓ, i < st.mem 22 m → ∃ c' < m, st.mem 22 c' ≤ i ∧ i < st.mem 22 (c' + 1) := by
    intro m; induction m with
    | zero => intro _ hlt; rw [h.hsccOff0] at hlt; omega
    | succ m ih =>
      intro hm hlt
      by_cases hltm : i < st.mem 22 m
      · obtain ⟨c', hc', h1, h2⟩ := ih (by omega) hltm
        exact ⟨c', by omega, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, by omega, hlt⟩
  obtain ⟨c', hc', h1, h2⟩ := hex ℓ le_rfl (by rw [h.hsccOffL]; exact hi)
  have hc'eq : c' = c := by
    have := h.hsccVertComp c' hc' i h1 h2
    rw [hiv, hcv] at this; exact this.symm
  subst hc'eq
  exact ⟨i, h1, h2, hiv⟩

theorem ValidSCCState.sum_edges_scc_le {G : CSRGraph} {N Q K ℓ : ℕ} {st : RAMState}
    (h : ValidSCCState G N Q K ℓ st) (k : ℕ) (hk : k ≤ G.numVerts) :
    (∑ i ∈ Finset.range k, (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i))) ≤ G.numEdges := by
  let f : ℕ → ℕ := fun v ↦ G.off (v + 1) - G.off v
  have hinj : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k,
      st.mem 23 a = st.mem 23 b → a = b := fun a ha b hb heq ↦
    h.hsccVertInj a b (by rw [Finset.mem_range] at ha; omega)
      (by rw [Finset.mem_range] at hb; omega) heq
  have himg_sub : (Finset.range k).image (st.mem 23) ⊆ Finset.range G.numVerts := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [Finset.mem_range] at hi ⊢
    exact h.hsccVertLt i (by omega)
  have hsum_eq : (∑ i ∈ Finset.range k, f (st.mem 23 i)) =
      ∑ v ∈ (Finset.range k).image (st.mem 23), f v :=
    (Finset.sum_image hinj).symm
  have hsum_all : (∑ v ∈ Finset.range G.numVerts, f v) = G.numEdges := by
    have htel : ∀ n ≤ G.numVerts, (∑ v ∈ Finset.range n, f v) = G.off n := by
      intro n; induction n with
      | zero => intro _; simp [G.hoff0]
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega)]
        have := G.hmono n (by omega)
        dsimp only [f]; omega
    exact htel G.numVerts le_rfl
  rw [hsum_eq]
  exact (Finset.sum_le_sum_of_subset himg_sub).trans hsum_all.le

/-! ### 4. Verification of `sccDPSortedProg` (Theorem 7.1) -/

private theorem sccDPSortedInsertVal_spec (inp : RAMInput) (st : RAMState)
    (K sz c x N : ℕ) (S : Finset ℕ)
    (hK : 1 ≤ K) (hr6 : st.regs 6 = K) (hr30 : st.regs 30 = sz) (hr31 : st.regs 31 = x)
    (hr42 : st.regs 42 = c) (hxN : x < N)
    (hStamp : ∀ y < N, st.mem 24 y = c + 1 ↔ y ∈ S)
    (hStampLe : ∀ y < N, st.mem 24 y ≤ c + 1)
    (hHeap : IsMaxHeap (st.mem 25) sz)
    (hTopK : IsTopKSmallest K S (heapElems st sz))
    (hB : ∀ i, 1 ≤ i → i ≤ sz → st.mem 25 i ≤ N) :
    let (st', s, m) := sccDPSortedInsertVal.exec inp st
    let S' := insert x S
    let sz' := min K S'.card
    st'.regs 30 = sz' ∧
    (∀ r, r < 30 ∨ r = 31 ∨ (39 ≤ r ∧ r ≠ 56) → st'.regs r = st.regs r) ∧
    (∀ b a, b ≠ 24 → b ≠ 25 → st'.mem b a = st.mem b a) ∧
    (∀ y < N, st'.mem 24 y = c + 1 ↔ y ∈ S') ∧
    (∀ y < N, st'.mem 24 y ≤ c + 1) ∧
    IsMaxHeap (st'.mem 25) sz' ∧
    IsTopKSmallest K S' (heapElems st' sz') ∧
    (∀ i, 1 ≤ i → i ≤ sz' → st'.mem 25 i ≤ N) ∧
    s ≤ 26 * Nat.log 2 K + 55 ∧
    m ≤ max (c + 1) (max N (max (2 * K + 2) 25)) := by
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hlen_sz : sz = min K S.card := by
    have := hTopK.2.1; rwa [heapElems_length] at this
  have hst56 : st.mem 24 x ≤ c + 1 := hStampLe x hxN
  dsimp only [sccDPSortedInsertVal, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
  rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [hr31, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 56), hr42]
  by_cases hmem : x ∈ S
  · have hstx : st.mem 24 x = c + 1 := (hStamp x hxN).mpr hmem
    have hS' : insert x S = S := Finset.insert_eq_of_mem hmem
    simp only [hstx, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
    refine ⟨by simp [hr30, hS', hlen_sz],
      fun r hro ↦ by rcases hro with h | h | ⟨_, hne⟩ <;> simp [show r ≠ 56 by omega],
      fun _ _ _ _ ↦ rfl,
      fun y hy ↦ by rw [hS']; exact hStamp y hy,
      fun y hy ↦ hStampLe y hy,
      by rw [hS', ← hlen_sz]; exact hHeap,
      by rw [hS', ← hlen_sz]; exact hTopK,
      by rw [hS', ← hlen_sz]; exact hB,
      by omega, by repeat' first | apply max_le | omega⟩
  · have hstx : st.mem 24 x ≠ c + 1 := fun h ↦ hmem ((hStamp x hxN).mp h)
    have hcard_ins : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hmem
    have hsz'_eq : min K (insert x S).card = min K (sz + 1) := by omega
    simp only [hstx, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
    simp only [RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 56), hr31]
    set st1 := (st.setReg 56 (st.mem 24 x)).setMem 24 x (c + 1)
    have hHeap1 : IsMaxHeap (st1.mem 25) sz := by
      simpa [st1, RAMState.setMem_eq, show (25 : ℕ) ≠ 24 by decide] using hHeap
    have hTop1 : IsTopKSmallest K S (heapElems st1 sz) := by
      have heq : heapElems st1 sz = heapElems st sz := heapElems_eq_of_agree fun i _ _ ↦ by
        simp [st1, RAMState.setMem_eq]
      rwa [heq]
    have hB1 : ∀ i, 1 ≤ i → i ≤ sz → st1.mem 25 i ≤ N := fun i hi1 hi2 ↦ by
      simpa [st1, RAMState.setMem_eq] using hB i hi1 hi2
    have hIns := heapInsertCapKProg_spec inp st1 K sz x N S hK
      (by simp [st1, hr6]) (by simp [st1, hr30]) (by simp [st1, hr31])
      hmem (by omega) hHeap1 hTop1 hB1
    rcases hrI : heapInsertCapKProg.exec inp st1 with ⟨st', sI, mI⟩
    rw [hrI] at hIns; dsimp only at hIns ⊢
    obtain ⟨h30', hreg', hmem', hHeap', hTop', hB', hsI, hmI⟩ := hIns
    refine ⟨by rw [hsz'_eq]; exact h30',
      fun r hro ↦ by
        have hr' : r < 30 ∨ r = 31 ∨ 39 ≤ r := by rcases hro with h | rfl | ⟨h, _⟩ <;> omega
        rw [hreg' r hr']
        simp [st1, show r ≠ 56 by rcases hro with h | rfl | ⟨_, h⟩ <;> omega],
      fun b a hb24 hb25 ↦ by
        rw [hmem' b a hb25]
        simp [st1, RAMState.setMem_eq, hb24],
      fun y hy ↦ by
        rw [hmem' 24 y (by decide)]
        simp only [st1, RAMState.setMem_eq, true_and, RAMState.setReg_mem, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [hyx, ↓reduceIte, false_or]; exact hStamp y hy,
      fun y hy ↦ by
        rw [hmem' 24 y (by decide)]
        simp only [st1, RAMState.setMem_eq, true_and, RAMState.setReg_mem]
        split_ifs
        · exact le_rfl
        · exact hStampLe y hy,
      by rw [hsz'_eq]; exact hHeap',
      by rw [hsz'_eq]; exact hTop',
      by rw [hsz'_eq]; exact hB',
      by omega, ?_⟩
    repeat' first | apply max_le | exact hmI.trans (by repeat' first | apply max_le | omega) | omega

private abbrev dpSortedBIns (K : ℕ) : ℕ := 26 * Nat.log 2 K + 55

private abbrev dpSortedMW (G : CSRGraph) (N Q K : ℕ) : ℕ :=
  max (G.numVerts * K + 1)
    (max (G.numEdges + 1) (max (2 * K + 2) (max (N + Q + 1) (max (G.numVerts + 1) 60))))

private theorem dpMW_vk {G : CSRGraph} {N Q K a : ℕ} (h : a ≤ G.numVerts * K + 1) :
    a ≤ dpSortedMW G N Q K := h.trans (le_max_left _ _)

private theorem dpMW_m {G : CSRGraph} {N Q K a : ℕ} (h : a ≤ G.numEdges + 1) :
    a ≤ dpSortedMW G N Q K := h.trans ((le_max_left _ _).trans (le_max_right _ _))

private theorem dpMW_k {G : CSRGraph} {N Q K a : ℕ} (h : a ≤ 2 * K + 2) :
    a ≤ dpSortedMW G N Q K :=
  h.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private theorem dpMW_nq {G : CSRGraph} {N Q K a : ℕ} (h : a ≤ N + Q + 1) :
    a ≤ dpSortedMW G N Q K :=
  h.trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _))

private theorem dpMW_v {G : CSRGraph} {N Q K a : ℕ} (h : a ≤ G.numVerts + 1) :
    a ≤ dpSortedMW G N Q K :=
  h.trans (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))

private theorem dpMW_c {G : CSRGraph} {N Q K a : ℕ} (h : a ≤ 60) :
    a ≤ dpSortedMW G N Q K :=
  h.trans (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))

private theorem dpMW_of_ins {G : CSRGraph} {N Q K c mI : ℕ} (hc : c < G.numVerts)
    (hmI : mI ≤ max (c + 1) (max N (max (2 * K + 2) 25))) :
    mI ≤ dpSortedMW G N Q K :=
  hmI.trans (max_le (dpMW_v (by omega)) (max_le (dpMW_nq (by omega))
    (max_le (dpMW_k le_rfl) (dpMW_c (by decide)))))

private def DPSortedOuterInv (G : CSRGraph) (N Q K : ℕ) (st : RAMState) (c : ℕ)
    (z : RAMState) : Prop :=
  (∀ r < 30, z.regs r = st.regs r) ∧
  (∀ b, b ≠ 24 → b ≠ 25 → b ≠ 26 → b ≠ 27 → ∀ a, z.mem b a = st.mem b a) ∧
  z.mem 26 0 = 0 ∧
  z.regs 39 = z.mem 26 c ∧
  z.mem 26 c ≤ c * K ∧
  (∀ y < N, z.mem 24 y ≤ c) ∧
  (∀ c' < c, z.mem 26 c' ≤ z.mem 26 (c' + 1) ∧ z.mem 26 (c' + 1) - z.mem 26 c' ≤ K) ∧
  (∀ c' < c,
    let zs := zSlice z (z.mem 26 c') (z.mem 26 (c' + 1) - z.mem 26 c')
    IsTopKSmallest K (sccTargets G N Q (st.mem 19) c') zs ∧ zs.Pairwise (· < ·))

private theorem dpSortedOuterInv_zOff_le {G : CSRGraph} {N Q K : ℕ} {st : RAMState} {c : ℕ}
    {z : RAMState} (hO : DPSortedOuterInv G N Q K st c z) {a : ℕ} (ha : a ≤ c) :
    z.mem 26 a ≤ z.mem 26 c := by
  have : ∀ d, a + d ≤ c → z.mem 26 a ≤ z.mem 26 (a + d) := by
    intro d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (hO.2.2.2.2.2.2.1 (a + d) (by omega)).1
  simpa [Nat.add_sub_of_le ha] using this (c - a) (by omega)

private def DPSortedCompInv (G : CSRGraph) (N Q K : ℕ) (st z : RAMState) (c : ℕ)
    (S : Finset ℕ) (u : RAMState) : Prop :=
  S ⊆ sccTargets G N Q (st.mem 19) c ∧
  (∀ r < 30, u.regs r = st.regs r) ∧
  u.regs 30 = min K S.card ∧
  u.regs 39 = z.mem 26 c ∧ u.regs 42 = c ∧
  u.regs 43 = st.mem 22 c ∧ u.regs 44 = st.mem 22 (c + 1) ∧
  (∀ b, b ≠ 24 → b ≠ 25 → ∀ a, u.mem b a = z.mem b a) ∧
  (∀ y < N, u.mem 24 y = c + 1 ↔ y ∈ S) ∧
  (∀ y < N, u.mem 24 y ≤ c + 1) ∧
  IsMaxHeap (u.mem 25) (min K S.card) ∧
  IsTopKSmallest K S (heapElems u (min K S.card)) ∧
  (∀ i, 1 ≤ i → i ≤ min K S.card → u.mem 25 i ≤ N)

private theorem dpSortedZLoop_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput)
    (st z : RAMState) (hSCC : ValidSCCState G N Q K ℓ st) (c : ℕ) (hc : c < ℓ)
    (hO : DPSortedOuterInv G N Q K st c z)
    (c2 : ℕ) (hc2 : c2 < c) (u0 : RAMState) (S0 : Finset ℕ)
    (hCI0 : DPSortedCompInv G N Q K st z c S0 u0)
    (hsubC2 : sccTargets G N Q (st.mem 19) c2 ⊆ sccTargets G N Q (st.mem 19) c)
    (hr52 : u0.regs 52 = z.mem 26 c2)
    (t : ℕ) (ht : t ≤ z.mem 26 (c2 + 1) - z.mem 26 c2) :
    let (u', sZ, mZ) := RAMProg.execFor 54 (sccDPSortedZBody.exec inp) t 0 u0
    ∃ S', DPSortedCompInv G N Q K st z c S' u' ∧ S0 ⊆ S' ∧
      (∀ r, r = 45 ∨ r = 46 ∨ r = 47 ∨ r = 48 ∨ r = 49 ∨ r = 50 ∨ r = 51 ∨ r = 52 ∨ r = 53 →
        u'.regs r = u0.regs r) ∧
      (∀ j < t, z.mem 27 (z.mem 26 c2 + j) ∈ S') ∧
      sZ ≤ t * (dpSortedBIns K + 7) ∧ mZ ≤ dpSortedMW G N Q K := by
  have hK := hSCC.hK
  have hℓ := hSCC.hℓ
  have hOzLe := hO.2.2.2.2.1
  have hOmono := hO.2.2.2.2.2.2.1
  have hOtop := hO.2.2.2.2.2.2.2
  set zBase := z.mem 26 c
  set zStart := z.mem 26 c2
  set lenZ := z.mem 26 (c2 + 1) - z.mem 26 c2
  have hzBase_le : zBase ≤ G.numVerts * K := hOzLe.trans (Nat.mul_le_mul_right K (by omega))
  have hzEnd_le : z.mem 26 (c2 + 1) ≤ zBase := dpSortedOuterInv_zOff_le hO (by omega)
  have hzStart_le : zStart ≤ z.mem 26 (c2 + 1) := (hOmono c2 hc2).1
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  induction t with
  | zero =>
    exact ⟨S0, hCI0, Finset.Subset.refl _, fun _ _ ↦ rfl, fun _ h ↦ by omega,
      Nat.zero_le _, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨S1, hCI1, hS01, hreg1, hcov1, hs1, hm1⟩ := ih (by omega)
    have hadd := RAMProg.execFor_add 54 (sccDPSortedZBody.exec inp) t 1 0 u0
    rcases hrT : RAMProg.execFor 54 (sccDPSortedZBody.exec inp) t 0 u0 with ⟨u1, s1, m1⟩
    rw [hrT] at hCI1 hreg1 hs1 hm1 hadd
    dsimp only at hCI1 hreg1 hs1 hm1 hadd
    rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hS1sub, h1r, h1r30, h1r39, h1r42, h1r43, h1r44, h1m, h1st, h1stLe, h1H, h1T, h1B⟩ :=
      hCI1
    set x := z.mem 27 (zStart + t)
    have hx_in_c2 : x ∈ sccTargets G N Q (st.mem 19) c2 := by
      have hx_zs : x ∈ zSlice z zStart lenZ := by
        simp only [zSlice, List.mem_map, List.mem_range]
        exact ⟨t, by omega, rfl⟩
      exact (hOtop c2 hc2).1.2.2.1 x hx_zs
    have hx_in_c : x ∈ sccTargets G N Q (st.mem 19) c := hsubC2 hx_in_c2
    have hxN : x < N := (mem_sccTargets_iff.mp hx_in_c).1
    set u1a := (u1.setReg 54 t).setReg 31 x
    have hheq1a : heapElems u1a (min K S1.card) = heapElems u1 (min K S1.card) :=
      heapElems_eq_of_agree fun _ _ _ ↦ rfl
    have hIns := sccDPSortedInsertVal_spec inp u1a K (min K S1.card) c x N S1 hK
      (by simp [u1a, h1r 6 (by omega), hSCC.hr6])
      (by simp [u1a, h1r30]) (by simp [u1a]) (by simp [u1a, h1r42]) hxN
      (fun y hy ↦ by simpa [u1a] using h1st y hy)
      (fun y hy ↦ by simpa [u1a] using h1stLe y hy)
      (by simpa [u1a] using h1H)
      (by rw [hheq1a]; exact h1T)
      (fun i hi1 hi2 ↦ by simpa [u1a] using h1B i hi1 hi2)
    rcases hrI : sccDPSortedInsertVal.exec inp u1a with ⟨u2, sI, mI⟩
    rw [hrI] at hIns; dsimp only at hIns
    obtain ⟨h2r30, h2r, h2m, h2st, h2stLe, h2H, h2T, h2B, hsI, hmI⟩ := hIns
    have hzb : sccDPSortedZBody.exec inp (u1.setReg 54 t) =
        (u2, 2 + sI, max (max (max 27 (max (zStart + t) (max zStart t))) x) mI) := by
      dsimp only [sccDPSortedZBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (52 : ℕ) ≠ 54),
        hreg1 52 (by omega), hr52, h1m 27 (by decide) (by decide)]
      rw [show (u1.setReg 54 t).setReg 31 x = u1a from rfl, hrI]
    rw [hzb]; dsimp only
    refine ⟨insert x S1,
      ⟨Finset.insert_subset hx_in_c hS1sub,
       fun r hr ↦ by rw [h2r r (Or.inl hr)]; simp [u1a, show r ≠ 31 by omega,
         show r ≠ 54 by omega, h1r r hr],
       h2r30,
       by rw [h2r 39 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1a, h1r39],
       by rw [h2r 42 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1a, h1r42],
       by rw [h2r 43 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1a, h1r43],
       by rw [h2r 44 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1a, h1r44],
       fun b hb24 hb25 a ↦ (h2m b a hb24 hb25).trans (h1m b hb24 hb25 a),
       h2st, h2stLe, h2H, h2T, h2B⟩,
      hS01.trans (Finset.subset_insert x S1),
      fun r hr ↦ by
        rw [h2r r (Or.inr (Or.inr ⟨by omega, by omega⟩))]
        simp only [u1a, RAMState.setReg_regs_ne _ (show r ≠ 31 by omega),
          RAMState.setReg_regs_ne _ (show r ≠ 54 by omega)]
        exact hreg1 r hr,
      fun j hj ↦ by
        by_cases hjt : j = t
        · subst hjt; exact Finset.mem_insert_self x S1
        · exact Finset.mem_insert_of_mem (hcov1 j (by omega)),
      by dsimp only [dpSortedBIns] at hs1 ⊢; nlinarith, ?_⟩
    have hM1 : mI ≤ dpSortedMW G N Q K := dpMW_of_ins (by omega) hmI
    have hzt : zStart + t ≤ G.numVerts * K := by dsimp only [zStart, lenZ] at *; omega
    repeat' apply max_le
    all_goals first | exact hm1 | exact hM1 | exact dpMW_c (by decide) |
      exact dpMW_vk (by omega) | exact dpMW_nq (by omega)

private theorem dpSortedEdgeLoop_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput)
    (st z : RAMState) (hSCC : ValidSCCState G N Q K ℓ st) (c : ℕ) (hc : c < ℓ)
    (hO : DPSortedOuterInv G N Q K st c z)
    (v : ℕ) (hv : v < G.numVerts) (hcv : st.mem 19 v = c) (u0 : RAMState) (S0 : Finset ℕ)
    (hCI0 : DPSortedCompInv G N Q K st z c S0 u0)
    (hr47 : u0.regs 47 = G.off v)
    (e : ℕ) (he : e ≤ G.off (v + 1) - G.off v) :
    let (u', sE, mE) := RAMProg.execFor 49 (sccDPSortedEdgeBody.exec inp) e 0 u0
    ∃ S', DPSortedCompInv G N Q K st z c S' u' ∧ S0 ⊆ S' ∧
      (∀ r, r = 45 ∨ r = 46 ∨ r = 47 ∨ r = 48 → u'.regs r = u0.regs r) ∧
      (∀ p < e, let w := G.dst (G.off v + p);
        st.mem 19 w < c → ∀ y ∈ zSlice z (z.mem 26 (st.mem 19 w))
          (z.mem 26 (st.mem 19 w + 1) - z.mem 26 (st.mem 19 w)), y ∈ S') ∧
      sE ≤ e * (K * (dpSortedBIns K + 7) + 25) ∧ mE ≤ dpSortedMW G N Q K := by
  have hℓ := hSCC.hℓ
  have hOm := hO.2.1
  have hOzLe := hO.2.2.2.2.1
  have hOmono := hO.2.2.2.2.2.2.1
  set comp := st.mem 19
  set V := G.numVerts
  set M := G.numEdges
  set zBase := z.mem 26 c
  set B_ins := dpSortedBIns K
  set M_W := dpSortedMW G N Q K
  have hzBase_le : zBase ≤ V * K := hOzLe.trans (Nat.mul_le_mul_right K (by omega))
  have hseq := fun a b s ↦ RAMProg.exec_seq a b inp s
  have hfor := fun r e b s ↦ RAMProg.exec_forRange r e b inp s
  have hoff_v1 : G.off (v + 1) ≤ M := G.off_le_numEdges (v + 1) (by omega)
  have hoff_v : G.off v ≤ G.off (v + 1) := G.hmono v hv
  induction e with
  | zero =>
    exact ⟨S0, hCI0, Finset.Subset.refl _, fun _ _ ↦ rfl, fun _ h ↦ by omega,
      Nat.zero_le _, Nat.zero_le _⟩
  | succ e ih =>
    obtain ⟨S1, hCI1, hS01, hreg1, hcov1, hs1, hm1⟩ := ih (by omega)
    have hadd := RAMProg.execFor_add 49 (sccDPSortedEdgeBody.exec inp) e 1 0 u0
    rcases hrE : RAMProg.execFor 49 (sccDPSortedEdgeBody.exec inp) e 0 u0 with ⟨u1, s1, m1⟩
    rw [hrE] at hCI1 hreg1 hs1 hm1 hadd
    dsimp only at hCI1 hreg1 hs1 hm1 hadd
    rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hS1sub, h1r, h1r30, h1r39, h1r42, h1r43, h1r44, h1m, h1st, h1stLe, h1H, h1T, h1B⟩ :=
      hCI1
    have hp_lt : G.off v + e < M := by omega
    set w := G.dst (G.off v + e)
    have hedge : G.hasEdge v w := ⟨hv, G.off v + e, by omega, by omega, rfl⟩
    have hw_lt : w < V := G.hdst _ hp_lt
    set c2 := comp w
    have hc2_le : c2 ≤ c := by rw [← hcv]; exact hSCC.htopo v w hedge
    set u1a := ((u1.setReg 49 e).setReg 50 w).setReg 51 c2
    have hpre2 : (RAMProg.seqList
        [ .load 50 (.lit 2) (.binOp .add (.reg 47) (.reg 49))
        , .load 51 (.lit 19) (.reg 50) ]).exec inp (u1.setReg 49 e) =
        (u1a, 3, max (max (max 2 (max (G.off v + e) (max (G.off v) e))) w)
          (max (max 19 w) c2)) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (47 : ℕ) ≠ 49),
        hreg1 47 (by omega), hr47,
        h1m 2 (by decide) (by decide), h1m 19 (by decide) (by decide),
        hOm 2 (by decide) (by decide) (by decide) (by decide),
        hOm 19 (by decide) (by decide) (by decide) (by decide),
        hSCC.hGdst _ hp_lt]
      rfl
    have hbody_eq : sccDPSortedEdgeBody.exec inp (u1.setReg 49 e) =
        let r1 := (RAMProg.seqList
          [ .load 50 (.lit 2) (.binOp .add (.reg 47) (.reg 49))
          , .load 51 (.lit 19) (.reg 50) ]).exec inp (u1.setReg 49 e)
        let r2 := (RAMProg.ite (.binOp .lt (.reg 51) (.reg 42))
          (RAMProg.seqList
            [ .load 52 (.lit 26) (.reg 51)
            , .load 53 (.lit 26) (.binOp .add (.reg 51) (.lit 1))
            , .forRange 54 (.binOp .sub (.reg 53) (.reg 52)) sccDPSortedZBody ])
          .skip).exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
      dsimp only [sccDPSortedEdgeBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton,
        RAMProg.exec_seq]
      exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
    rw [hbody_eq, hpre2]; dsimp only
    dsimp [-ne_eq, RAMProg.exec_ite, -RAMProg.exec_seq]
    simp only [u1a, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 51),
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 50),
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 49), h1r42]
    by_cases hc2_lt : c2 < c
    · simp only [hc2_lt, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
      set u1b := (u1a.setReg 52 (z.mem 26 c2)).setReg 53 (z.mem 26 (c2 + 1))
      have hCI1b : DPSortedCompInv G N Q K st z c S1 u1b :=
        ⟨hS1sub,
         fun r hr ↦ by simp [u1b, u1a, show r ≠ 53 by omega, show r ≠ 52 by omega,
           show r ≠ 51 by omega, show r ≠ 50 by omega, show r ≠ 49 by omega, h1r r hr],
         by simp [u1b, u1a, h1r30], by simp [u1b, u1a, h1r39], by simp [u1b, u1a, h1r42],
         by simp [u1b, u1a, h1r43], by simp [u1b, u1a, h1r44],
         fun b hb24 hb25 a ↦ h1m b hb24 hb25 a,
         h1st, h1stLe, h1H, h1T, h1B⟩
      have hsubC2 : sccTargets G N Q comp c2 ⊆ sccTargets G N Q comp c :=
        sccTargets_subset_of_edge hSCC.hscc hv hcv hedge
      have hZL := dpSortedZLoop_spec G N Q K ℓ inp st z hSCC c hc hO c2 hc2_lt u1b S1 hCI1b
        hsubC2 (by simp [u1b]) (z.mem 26 (c2 + 1) - z.mem 26 c2) le_rfl
      rcases hrZ : RAMProg.execFor 54 (sccDPSortedZBody.exec inp)
          (z.mem 26 (c2 + 1) - z.mem 26 c2) 0 u1b with ⟨u2, sZ, mZ⟩
      rw [hrZ] at hZL; dsimp only at hZL
      obtain ⟨S2, hCI2, hS12, hreg2, hcov2, hsZ, hmZ⟩ := hZL
      have hlenZ_le : z.mem 26 (c2 + 1) - z.mem 26 c2 ≤ K := (hOmono c2 hc2_lt).2
      have hzEnd_le : z.mem 26 (c2 + 1) ≤ zBase := dpSortedOuterInv_zOff_le hO (by omega)
      have hzStart_le : z.mem 26 c2 ≤ z.mem 26 (c2 + 1) := (hOmono c2 hc2_lt).1
      have hbranch : (RAMProg.seqList
          [ .load 52 (.lit 26) (.reg 51)
          , .load 53 (.lit 26) (.binOp .add (.reg 51) (.lit 1))
          , .forRange 54 (.binOp .sub (.reg 53) (.reg 52)) sccDPSortedZBody ]).exec inp u1a =
          (u2, 5 + sZ, max (max (max 26 c2) (z.mem 26 c2))
            (max (max (max 26 (max (c2 + 1) (max c2 1))) (z.mem 26 (c2 + 1)))
              (max (max (z.mem 26 (c2 + 1) - z.mem 26 c2)
                (max (z.mem 26 (c2 + 1)) (z.mem 26 c2))) mZ))) := by
        dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
        rw [hseq]; dsimp only; rw [hseq]; dsimp only; rw [hfor]
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [u1a, RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (51 : ℕ) ≠ 52),
          RAMState.setReg_regs_ne _ (by decide : (52 : ℕ) ≠ 53),
          h1m 26 (by decide) (by decide)]
        rw [show (u1a.setReg 52 (z.mem 26 c2)).setReg 53 (z.mem 26 (c2 + 1)) = u1b from rfl, hrZ]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton] at hbranch
      rw [hbranch]; dsimp only
      refine ⟨S2, hCI2, hS01.trans hS12,
        fun r hr ↦ by
          rw [hreg2 r (by rcases hr with rfl | rfl | rfl | rfl <;> omega)]
          simp only [u1b, u1a, RAMState.setReg_regs_ne _ (show r ≠ 53 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 52 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 51 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 50 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 49 by omega)]
          exact hreg1 r hr,
        fun p hp hwlt y hy ↦ by
          by_cases hpe : p = e
          · subst hpe
            simp only [zSlice, List.mem_map, List.mem_range] at hy
            obtain ⟨j, hj, rfl⟩ := hy
            exact hcov2 j hj
          · exact hS12 (hcov1 p (by omega) hwlt y hy),
        by
          have hleZ : (z.mem 26 (c2 + 1) - z.mem 26 c2) * (B_ins + 7) ≤ K * (B_ins + 7) :=
            Nat.mul_le_mul_right _ hlenZ_le
          dsimp only [B_ins] at hs1 hleZ ⊢
          nlinarith,
        ?_⟩
      have hV_eq : V = G.numVerts := rfl
      have hM_eq : M = G.numEdges := rfl
      have hzBase_le' : zBase ≤ G.numVerts * K := hzBase_le
      repeat' apply max_le
      all_goals first | exact hm1 | exact hmZ | exact dpMW_c (by decide) |
        exact dpMW_vk (by omega) | exact dpMW_m (by omega) | exact dpMW_v (by omega)
    · simp only [hc2_lt, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
      refine ⟨S1,
        ⟨hS1sub,
         fun r hr ↦ by simp [show r ≠ 51 by omega, show r ≠ 50 by omega,
           show r ≠ 49 by omega, h1r r hr],
         by simp [h1r30], by simp [h1r39], by simp [h1r42],
         by simp [h1r43], by simp [h1r44],
         fun b hb24 hb25 a ↦ h1m b hb24 hb25 a,
         h1st, h1stLe, h1H, h1T, h1B⟩,
        hS01,
        fun r hr ↦ by
          simp only [RAMState.setReg_regs_ne _ (show r ≠ 51 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 50 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 49 by omega)]
          exact hreg1 r hr,
        fun p hp hwlt y hy ↦ by
          by_cases hpe : p = e
          · subst hpe; exact absurd hwlt hc2_lt
          · exact hcov1 p (by omega) hwlt y hy,
        by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
      have hV_eq : V = G.numVerts := rfl
      have hM_eq : M = G.numEdges := rfl
      repeat' apply max_le
      all_goals first | exact hm1 | exact dpMW_c (by decide) | exact dpMW_m (by omega) |
        exact dpMW_v (by omega)

private theorem dpSortedVertLoop_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput)
    (st z : RAMState) (hSCC : ValidSCCState G N Q K ℓ st) (c : ℕ) (hc : c < ℓ)
    (hO : DPSortedOuterInv G N Q K st c z)
    (j : ℕ) (hj : j ≤ st.mem 22 (c + 1) - st.mem 22 c) :
    let (u', sV, mV) := RAMProg.execFor 45 (sccDPSortedVertBody.exec inp) j 0
      ((((z.setReg 42 c).setReg 30 0).setReg 43 (st.mem 22 c)).setReg 44 (st.mem 22 (c + 1)))
    ∃ S', DPSortedCompInv G N Q K st z c S' u' ∧
      (∀ i < j,
        let v := st.mem 23 (st.mem 22 c + i)
        (v % Q = 1 → v / Q ∈ S') ∧
        (∀ w, G.hasEdge v w → st.mem 19 w < c →
          ∀ y ∈ zSlice z (z.mem 26 (st.mem 19 w))
            (z.mem 26 (st.mem 19 w + 1) - z.mem 26 (st.mem 19 w)), y ∈ S')) ∧
      sV ≤ j * (dpSortedBIns K + 35) +
        (∑ i ∈ Finset.range j,
          (G.off (st.mem 23 (st.mem 22 c + i) + 1) - G.off (st.mem 23 (st.mem 22 c + i)))) *
          (K * (dpSortedBIns K + 7) + 25) ∧
      mV ≤ dpSortedMW G N Q K := by
  have hQ := hSCC.hQ
  have hK := hSCC.hK
  have hV := hSCC.hV
  have hℓ := hSCC.hℓ
  have ⟨hOr, hOm, _, hOr39, _, hOst, _, _⟩ := hO
  set comp := st.mem 19
  set sccOff := st.mem 22
  set sccVerts := st.mem 23
  set V := G.numVerts
  set M := G.numEdges
  set sStart := sccOff c
  set sEnd := sccOff (c + 1)
  have hV_eq : V = G.numVerts := rfl
  have hM_eq : M = G.numEdges := rfl
  have hsStart_eq : sStart = st.mem 22 c := rfl
  have hsEnd_eq : sEnd = st.mem 22 (c + 1) := rfl
  set z0 := z.setReg 42 c
  set z1 := (((z0.setReg 30 0).setReg 43 sStart).setReg 44 sEnd)
  set B_ins := dpSortedBIns K
  set M_W := dpSortedMW G N Q K
  have hsEnd_le : sEnd ≤ V := by
    change sEnd ≤ G.numVerts
    rw [← hSCC.hsccOffL]; exact hSCC.sccOff_le (by omega) le_rfl
  have hseq := fun a b s ↦ RAMProg.exec_seq a b inp s
  have hfor := fun r e b s ↦ RAMProg.exec_forRange r e b inp s
  induction j with
  | zero =>
    refine ⟨∅,
      ⟨Finset.empty_subset _,
       fun r hr ↦ by simp [z1, z0, show r ≠ 44 by omega, show r ≠ 43 by omega,
         show r ≠ 30 by omega, show r ≠ 42 by omega, hOr r hr],
       by simp [z1], by simp [z1, z0, hOr39], by simp [z1, z0], by simp [z1, sStart, sccOff],
       by simp [z1, sEnd, sccOff],
       fun _ _ _ _ ↦ rfl,
       fun y hy ↦ by have := hOst y hy; simp only [z1, z0, RAMState.setReg_mem,
         Finset.notMem_empty, iff_false]; omega,
       fun y hy ↦ by have := hOst y hy; simp only [z1, z0, RAMState.setReg_mem]; omega,
       fun i hi1 hi2 ↦ by simp at hi2; omega,
       ⟨by simp [heapElems_eq], by simp [heapElems_eq], fun _ h ↦ by simp [heapElems_eq] at h,
        fun _ h ↦ by simp [heapElems_eq] at h⟩,
       fun i hi1 hi2 ↦ by simp at hi2; omega⟩,
      fun _ h ↦ by omega, by simp, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨S1, hCI1, hcov1, hs1, hm1⟩ := ih (by omega)
    have hadd := RAMProg.execFor_add 45 (sccDPSortedVertBody.exec inp) j 1 0 z1
    rcases hrJ : RAMProg.execFor 45 (sccDPSortedVertBody.exec inp) j 0 z1 with ⟨u1, s1, m1⟩
    rw [hrJ] at hCI1 hs1 hm1 hadd
    dsimp only at hCI1 hs1 hm1 hadd
    rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hS1sub, h1r, h1r30, h1r39, h1r42, h1r43, h1r44, h1m, h1st, h1stLe, h1H, h1T, h1B⟩ :=
      hCI1
    set v := sccVerts (sStart + j)
    have hv_lt : v < V := hSCC.hsccVertLt (sStart + j) (by omega)
    have hcv : comp v = c := hSCC.hsccVertComp c hc (sStart + j) (by omega) (by omega)
    have hoff_v1 : G.off (v + 1) ≤ M := G.off_le_numEdges (v + 1) (by omega)
    have hoff_v : G.off v ≤ G.off (v + 1) := G.hmono v hv_lt
    set u1a := ((u1.setReg 45 j).setReg 46 v).setReg 55 (v % Q)
    have hSelfStep : ∃ u2 S2 s2 m2,
        (RAMProg.seqList
          [ .load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45))
          , .assign 55 (.binOp .mod (.reg 46) (.reg 3))
          , .ite (.binOp .eq (.reg 55) (.lit 1))
              (RAMProg.seqList
                [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
                , sccDPSortedInsertVal ])
              .skip ]).exec inp (u1.setReg 45 j) = (u2, s2, m2) ∧
        DPSortedCompInv G N Q K st z c S2 u2 ∧ S1 ⊆ S2 ∧ u2.regs 46 = v ∧
        (v % Q = 1 → v / Q ∈ S2) ∧ s2 ≤ B_ins + 16 ∧ m2 ≤ M_W := by
      have hpre_v : (RAMProg.seq
          (.load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45)))
          (.assign 55 (.binOp .mod (.reg 46) (.reg 3)))).exec inp (u1.setReg 45 j) =
          (u1a, 4, max (max (max 23 (max (sStart + j) (max sStart j))) v)
            (max (v % Q) (max v Q))) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (43 : ℕ) ≠ 45),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 46),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 45),
          h1r43, h1r 3 (by omega), hSCC.hr3,
          h1m 23 (by decide) (by decide),
          hOm 23 (by decide) (by decide) (by decide) (by decide)]
        rfl
      have hsp : (RAMProg.seqList
          [ .load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45))
          , .assign 55 (.binOp .mod (.reg 46) (.reg 3))
          , .ite (.binOp .eq (.reg 55) (.lit 1))
              (RAMProg.seqList
                [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
                , sccDPSortedInsertVal ])
              .skip ]).exec inp (u1.setReg 45 j) =
          let r1 := (RAMProg.seq
            (.load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45)))
            (.assign 55 (.binOp .mod (.reg 46) (.reg 3)))).exec inp (u1.setReg 45 j)
          let r2 := (RAMProg.ite (.binOp .eq (.reg 55) (.lit 1))
            (RAMProg.seqList
              [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
              , sccDPSortedInsertVal ])
            .skip).exec inp r1.1
          (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
      rw [hsp, hpre_v]; dsimp only
      dsimp [-ne_eq, RAMProg.exec_ite, -RAMProg.exec_seq]
      simp only [u1a, RAMState.setReg_regs_self]
      by_cases hmod : v % Q = 1
      · simp only [hmod, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
        have hx_in : v / Q ∈ sccTargets G N Q comp c :=
          sccTargets_mem_of_self hV hQ hv_lt hcv hmod
        have hxN : v / Q < N := (mem_sccTargets_iff.mp hx_in).1
        set u1b := u1a.setReg 31 (v / Q)
        have hheq1b : heapElems u1b (min K S1.card) = heapElems u1 (min K S1.card) :=
          heapElems_eq_of_agree fun _ _ _ ↦ rfl
        have hIns := sccDPSortedInsertVal_spec inp u1b K (min K S1.card) c (v / Q) N S1 hK
          (by simp [u1b, u1a, h1r 6 (by omega), hSCC.hr6])
          (by simp [u1b, u1a, h1r30]) (by simp [u1b]) (by simp [u1b, u1a, h1r42]) hxN
          (fun y hy ↦ by simpa [u1b, u1a] using h1st y hy)
          (fun y hy ↦ by simpa [u1b, u1a] using h1stLe y hy)
          (by simpa [u1b, u1a] using h1H)
          (by rw [hheq1b]; exact h1T)
          (fun i hi1 hi2 ↦ by simpa [u1b, u1a] using h1B i hi1 hi2)
        rcases hrI : sccDPSortedInsertVal.exec inp u1b with ⟨u2, sI, mI⟩
        rw [hrI] at hIns; dsimp only at hIns
        obtain ⟨h2r30, h2r, h2m, h2st, h2stLe, h2H, h2T, h2B, hsI, hmI⟩ := hIns
        have hbr : (RAMProg.seqList
            [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
            , sccDPSortedInsertVal ]).exec inp u1a =
            (u2, 2 + sI, max (max (v / Q) (max v Q)) mI) := by
          dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
          rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [u1a, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (46 : ℕ) ≠ 55),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 55),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 46),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 45),
            h1r 3 (by omega), hSCC.hr3]
          rw [show u1a.setReg 31 (v / Q) = u1b from rfl, hrI]
        dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton] at hbr
        rw [show (((u1.setReg 45 j).setReg 46 v).setReg 55 1) = u1a by simp [u1a, hmod], hbr]
        dsimp only
        refine ⟨u2, insert (v / Q) S1, _, _, rfl,
          ⟨Finset.insert_subset hx_in hS1sub,
           fun r hr ↦ by rw [h2r r (Or.inl hr)]; simp [u1b, u1a, show r ≠ 31 by omega,
             show r ≠ 55 by omega, show r ≠ 46 by omega, show r ≠ 45 by omega, h1r r hr],
           h2r30,
           by rw [h2r 39 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1b, u1a, h1r39],
           by rw [h2r 42 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1b, u1a, h1r42],
           by rw [h2r 43 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1b, u1a, h1r43],
           by rw [h2r 44 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1b, u1a, h1r44],
           fun b hb24 hb25 a ↦ (h2m b a hb24 hb25).trans (h1m b hb24 hb25 a),
           h2st, h2stLe, h2H, h2T, h2B⟩,
          Finset.subset_insert _ _,
          by rw [h2r 46 (Or.inr (Or.inr ⟨by omega, by decide⟩))]; simp [u1b, u1a],
          fun _ ↦ Finset.mem_insert_self _ _,
          by dsimp only [B_ins, dpSortedBIns]; omega, ?_⟩
        have hM1 : mI ≤ M_W := dpMW_of_ins (by omega) hmI
        have hvQ : v % Q < Q := Nat.mod_lt v (by omega)
        repeat' apply max_le
        all_goals first | exact hM1 | exact dpMW_c (by decide) | exact dpMW_v (by omega) |
          exact dpMW_nq (by omega)
      · simp only [hmod, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
        refine ⟨u1a, S1, _, _, rfl,
          ⟨hS1sub,
           fun r hr ↦ by simp [u1a, show r ≠ 55 by omega, show r ≠ 46 by omega,
             show r ≠ 45 by omega, h1r r hr],
           by simp [u1a, h1r30], by simp [u1a, h1r39], by simp [u1a, h1r42],
           by simp [u1a, h1r43], by simp [u1a, h1r44],
           fun b hb24 hb25 a ↦ h1m b hb24 hb25 a,
           h1st, h1stLe, h1H, h1T, h1B⟩,
          Finset.Subset.refl _, by simp [u1a], False.elim,
          by dsimp only [B_ins, dpSortedBIns]; omega, ?_⟩
        have hvQ : v % Q < Q := Nat.mod_lt v (by omega)
        repeat' apply max_le
        all_goals first | exact dpMW_c (by decide) | exact dpMW_v (by omega) |
          exact dpMW_nq (by omega)
    rcases hSelfStep with ⟨u2, S2, s2, m2, hSelf_eq, hCI2, hS12, hu2r46, hselfCov, hs2, hm2⟩
    set u2a := (u2.setReg 47 (G.off v)).setReg 48 (G.off (v + 1))
    have hCI2a : DPSortedCompInv G N Q K st z c S2 u2a :=
      ⟨hCI2.1,
       fun r hr ↦ by simp [u2a, show r ≠ 48 by omega, show r ≠ 47 by omega, hCI2.2.1 r hr],
       by simp [u2a, hCI2.2.2.1], by simp [u2a, hCI2.2.2.2.1],
       by simp [u2a, hCI2.2.2.2.2.1], by simp [u2a, hCI2.2.2.2.2.2.1],
       by simp [u2a, hCI2.2.2.2.2.2.2.1],
       fun b hb24 hb25 a ↦ hCI2.2.2.2.2.2.2.2.1 b hb24 hb25 a,
       hCI2.2.2.2.2.2.2.2.2.1, hCI2.2.2.2.2.2.2.2.2.2.1,
       hCI2.2.2.2.2.2.2.2.2.2.2.1, hCI2.2.2.2.2.2.2.2.2.2.2.2.1,
       hCI2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hEL := dpSortedEdgeLoop_spec G N Q K ℓ inp st z hSCC c hc hO v hv_lt hcv u2a S2 hCI2a
      (by simp [u2a]) (G.off (v + 1) - G.off v) le_rfl
    rcases hrEL : RAMProg.execFor 49 (sccDPSortedEdgeBody.exec inp)
        (G.off (v + 1) - G.off v) 0 u2a with ⟨u3, sE, mE⟩
    rw [hrEL] at hEL; dsimp only at hEL
    obtain ⟨S3, hCI3, hS23, _, hcovE, hsE, hmE⟩ := hEL
    have hTail_eq : (RAMProg.seqList
        [ .load 47 (.lit 1) (.reg 46)
        , .load 48 (.lit 1) (.binOp .add (.reg 46) (.lit 1))
        , .forRange 49 (.binOp .sub (.reg 48) (.reg 47)) sccDPSortedEdgeBody ]).exec inp u2 =
        (u3, 5 + sE, max (max (max 1 v) (G.off v))
          (max (max (max 1 (max (v + 1) (max v 1))) (G.off (v + 1)))
            (max (max (G.off (v + 1) - G.off v) (max (G.off (v + 1)) (G.off v))) mE))) := by
      dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [hseq]; dsimp only; rw [hseq]; dsimp only; rw [hfor]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (46 : ℕ) ≠ 47),
        RAMState.setReg_regs_ne _ (by decide : (47 : ℕ) ≠ 48),
        hu2r46, hCI2.2.2.2.2.2.2.2.1 1 (by decide) (by decide),
        hOm 1 (by decide) (by decide) (by decide) (by decide),
        hSCC.hGoff v (by omega), hSCC.hGoff (v + 1) (by omega)]
      rw [show (u2.setReg 47 (G.off v)).setReg 48 (G.off (v + 1)) = u2a from rfl, hrEL]
      exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    have hvb_split : sccDPSortedVertBody.exec inp (u1.setReg 45 j) =
        let r1 := (RAMProg.seqList
          [ .load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45))
          , .assign 55 (.binOp .mod (.reg 46) (.reg 3))
          , .ite (.binOp .eq (.reg 55) (.lit 1))
              (RAMProg.seqList
                [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
                , sccDPSortedInsertVal ])
              .skip ]).exec inp (u1.setReg 45 j)
        let r2 := (RAMProg.seqList
          [ .load 47 (.lit 1) (.reg 46)
          , .load 48 (.lit 1) (.binOp .add (.reg 46) (.lit 1))
          , .forRange 49 (.binOp .sub (.reg 48) (.reg 47)) sccDPSortedEdgeBody ]).exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
      dsimp [-ne_eq, sccDPSortedVertBody, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
    rw [hvb_split, hSelf_eq]; dsimp only
    rw [hTail_eq]; dsimp only
    refine ⟨S3, hCI3, fun i hi ↦ ?_, ?_, ?_⟩
    · by_cases hij : i = j
      · subst i
        refine ⟨fun hm ↦ hS23 (hselfCov hm), fun w hw hcw y hy ↦ ?_⟩
        obtain ⟨_, p, hp1, hp2, hdst⟩ := hw
        change G.off v ≤ p at hp1
        change p < G.off (v + 1) at hp2
        have hpe : p - G.off v < G.off (v + 1) - G.off v := by omega
        have haddp : G.off v + (p - G.off v) = p := by omega
        have := hcovE (p - G.off v) hpe
        rw [haddp, hdst] at this
        exact this hcw y hy
      · have hprev := hcov1 i (by omega)
        exact ⟨fun hm ↦ hS23 (hS12 (hprev.1 hm)),
          fun w hw hcw y hy ↦ hS23 (hS12 (hprev.2 w hw hcw y hy))⟩
    · dsimp only [B_ins, v, sStart, sccOff, sccVerts] at hs1 hs2 hsE ⊢
      rw [Finset.sum_range_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    · repeat' apply max_le
      all_goals first | exact hm1 | exact hm2 | exact hmE | exact dpMW_c (by decide) |
        exact dpMW_m (by omega) | exact dpMW_v (by omega)

private theorem dpSortedCompStep_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput)
    (st z : RAMState) (hSCC : ValidSCCState G N Q K ℓ st) (c : ℕ) (hc : c < ℓ)
    (hO : DPSortedOuterInv G N Q K st c z) :
    let (z', sC, mC) := sccDPSortedCompBody.exec inp (z.setReg 42 c)
    let nV := st.mem 22 (c + 1) - st.mem 22 c
    let nE := ∑ j ∈ Finset.range nV,
      (G.off (st.mem 23 (st.mem 22 c + j) + 1) - G.off (st.mem 23 (st.mem 22 c + j)))
    DPSortedOuterInv G N Q K st (c + 1) z' ∧
    sC ≤ nV * (dpSortedBIns K + 35) + nE * (K * (dpSortedBIns K + 7) + 25) +
        K * (26 * Nat.log 2 K + 50) + 35 ∧
    mC ≤ dpSortedMW G N Q K := by
  have hQ := hSCC.hQ
  have hK := hSCC.hK
  have hℓ := hSCC.hℓ
  obtain ⟨hOr, hOm, hOz0, hOr39, hOzLe, hOst, hOmono, hOtop⟩ := hO
  set comp := st.mem 19
  set sccOff := st.mem 22
  set sccVerts := st.mem 23
  set V := G.numVerts
  set z0 := z.setReg 42 c
  set zBase := z.mem 26 c
  set sStart := sccOff c
  set sEnd := sccOff (c + 1)
  set z1 := (((z0.setReg 30 0).setReg 43 sStart).setReg 44 sEnd)
  set M_W := dpSortedMW G N Q K
  have hsStart_lt : sStart < sEnd := hSCC.hsccOffMono c hc
  have hsEnd_le : sEnd ≤ V := by
    change sEnd ≤ G.numVerts
    rw [← hSCC.hsccOffL]; exact hSCC.sccOff_le (by omega) le_rfl
  have hzBase_le : zBase ≤ V * K := hOzLe.trans (Nat.mul_le_mul_right K (by omega))
  have hfor : ∀ r e b s, (RAMProg.forRange r e b).exec inp s =
      let res := RAMProg.execFor r (b.exec inp) (e.eval inp s.regs) 0 s
      (res.1, 1 + e.ops + res.2.1, max (e.maxVal inp s.regs) res.2.2) := fun _ _ _ _ ↦ rfl
  have hpre3 : (RAMProg.seqList
      [ .assign 30 (.lit 0)
      , .load 43 (.lit 22) (.reg 42)
      , .load 44 (.lit 22) (.binOp .add (.reg 42) (.lit 1)) ]).exec inp z0 =
      (z1, 4, max 0 (max (max (max 22 c) sStart)
        (max (max 22 (max (c + 1) (max c 1))) sEnd))) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [z0, RAMState.setReg_regs_self, RAMState.setReg_mem,
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 43),
      hOm 22 (by decide) (by decide) (by decide) (by decide)]
    rfl
  have hVAll := dpSortedVertLoop_spec G N Q K ℓ inp st z hSCC c hc
    ⟨hOr, hOm, hOz0, hOr39, hOzLe, hOst, hOmono, hOtop⟩ (sEnd - sStart) le_rfl
  rcases hrV : RAMProg.execFor 45 (sccDPSortedVertBody.exec inp) (sEnd - sStart) 0 z1 with
    ⟨uV, sV, mV⟩
  rw [hrV] at hVAll; dsimp only at hVAll
  obtain ⟨SF, hCIF, hcovF, hsV, hmV⟩ := hVAll
  obtain ⟨hSFsub, hFr, hFr30, hFr39, hFr42, _, _, hFm, hFst, hFstLe, hFH, hFT, hFB⟩ := hCIF
  have hTopFull : IsTopKSmallest K (sccTargets G N Q comp c) (heapElems uV (min K SF.card)) := by
    refine isTopKSmallest_of_subset_cover hSFsub hFT ?_
    intro y hyT hltK
    have hsStart_eq : sStart = st.mem 22 c := rfl
    have hsEnd_eq : sEnd = st.mem 22 (c + 1) := rfl
    rcases sccTargets_mem_decomp hSCC.htopo hyT with ⟨hyV, hcy⟩ | ⟨v, w, hvV, hcv, hvw, hcw, hyW⟩
    · obtain ⟨i, hi1, hi2, hiv⟩ := hSCC.sccVert_of_comp hc hyV hcy
      have hstep := (hcovF (i - sStart) (by omega)).1
      rw [show sStart + (i - sStart) = i by omega, hiv] at hstep
      have hmod : (y * Q + 1) % Q = 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (y * Q + 1) / Q = y := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      simpa [hdiv] using hstep hmod
    · obtain ⟨i, hi1, hi2, hiv⟩ := hSCC.sccVert_of_comp hc hvV hcv
      have hsubW : sccTargets G N Q comp (comp w) ⊆ sccTargets G N Q comp c :=
        sccTargets_subset_of_edge hSCC.hscc hvV hcv hvw
      have hfilt_le : ((sccTargets G N Q comp (comp w)).filter (· < y)).card < K :=
        (Finset.card_le_card (Finset.filter_subset_filter _ hsubW)).trans_lt hltK
      have hy_in_Z : y ∈ zSlice z (z.mem 26 (comp w))
          (z.mem 26 (comp w + 1) - z.mem 26 (comp w)) :=
        isTopKSmallest_mem_of_lt_card (hOtop (comp w) hcw).1 hyW hfilt_le
      have hstep := (hcovF (i - sStart) (by omega)).2
      rw [show sStart + (i - sStart) = i by omega, hiv] at hstep
      exact hstep w hvw hcw y hy_in_Z
  set lenC := min K SF.card
  set uV1 := (uV.setMem 26 (c + 1) (zBase + lenC)).setReg 57 lenC
  have hheqV1 : heapElems uV1 lenC = heapElems uV lenC :=
    heapElems_eq_of_agree fun _ _ _ ↦ by simp [uV1, RAMState.setMem_eq]
  have hPop := heapPopAllSortedProg_spec inp uV1 K lenC zBase N hK
    (by simp [uV1, hFr 6 (by omega), hSCC.hr6]) (by simp [uV1, hFr30]) (by simp [uV1, hFr39, zBase])
    (Nat.min_le_left _ _)
    (by simpa [uV1, RAMState.setMem_eq] using hFH)
    (by rw [hheqV1]; exact hTopFull.1)
    (fun i hi1 hi2 ↦ by simpa [uV1, RAMState.setMem_eq] using hFB i hi1 hi2)
  rcases hrPop : heapPopAllSortedProg.exec inp uV1 with ⟨uP, sP, mP⟩
  rw [hrPop] at hPop; dsimp only at hPop
  obtain ⟨_, hPr, hPm, hPperm, hPpw, hsP, hmP⟩ := hPop
  set uEnd := uP.setReg 39 (zBase + lenC)
  have hComp_exec : sccDPSortedCompBody.exec inp z0 =
      (uEnd, 4 + (2 + sV) + 4 + sP + 2,
        max (max 0 (max (max (max 22 c) sStart)
          (max (max 22 (max (c + 1) (max c 1))) sEnd)))
        (max (max (max (sEnd - sStart) (max sEnd sStart)) mV)
          (max (max (max 26 (max (max (c + 1) (max c 1)) (max (zBase + lenC) (max zBase lenC))))
            lenC)
            (max mP (max (zBase + lenC) (max zBase lenC)))))) := by
    have hsp1 : sccDPSortedCompBody.exec inp z0 =
        let r1 := (RAMProg.seqList
          [ .assign 30 (.lit 0)
          , .load 43 (.lit 22) (.reg 42)
          , .load 44 (.lit 22) (.binOp .add (.reg 42) (.lit 1)) ]).exec inp z0
        let r2 := (RAMProg.forRange 45 (.binOp .sub (.reg 44) (.reg 43))
          sccDPSortedVertBody).exec inp r1.1
        let r3 := (RAMProg.seqList
          [ .store (.lit 26) (.binOp .add (.reg 42) (.lit 1)) (.binOp .add (.reg 39) (.reg 30))
          , .assign 57 (.reg 30) ]).exec inp r2.1
        let r4 := heapPopAllSortedProg.exec inp r3.1
        let r5 := (RAMProg.assign 39 (.binOp .add (.reg 39) (.reg 57))).exec inp r4.1
        (r5.1, r1.2.1 + r2.2.1 + r3.2.1 + r4.2.1 + r5.2.1,
          max r1.2.2 (max r2.2.2 (max r3.2.2 (max r4.2.2 r5.2.2)))) := by
      dsimp [-ne_eq, sccDPSortedCompBody, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
    rw [hsp1, hpre3]; dsimp only
    rw [hfor]; dsimp [-ne_eq]
    simp only [z1, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (43 : ℕ) ≠ 44), hrV]
    simp only [hFr42, hFr39, hFr30]
    rw [show (uV.setMem 26 (c + 1) (zBase + lenC)).setReg 57 lenC = uV1 from rfl, hrPop]
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hPr 39 (Or.inr (Or.inr (Or.inl rfl))), hPr 57 (Or.inr (Or.inr (Or.inr (by omega))))]
    simp only [uV1, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (39 : ℕ) ≠ 57), RAMState.setMem_regs, hFr39]
    rfl
  rw [hComp_exec]; dsimp only
  have huEnd_m26 : ∀ a, uEnd.mem 26 a = if a = c + 1 then zBase + lenC else z.mem 26 a := by
    intro a
    simp only [uEnd, RAMState.setReg_mem]
    rw [hPm 26 a (by decide) (Or.inl (by decide))]
    simp only [uV1, RAMState.setReg_mem, RAMState.setMem_eq, true_and]
    split_ifs
    · rfl
    · exact hFm 26 (by decide) (by decide) a
  have huEnd_m27_old : ∀ a < zBase, uEnd.mem 27 a = z.mem 27 a := fun a ha ↦ by
    simp only [uEnd, RAMState.setReg_mem]
    rw [hPm 27 a (by decide) (Or.inr (Or.inl ha))]
    simp only [uV1, RAMState.setReg_mem, RAMState.setMem_eq, show (27 : ℕ) ≠ 26 by decide,
      false_and, ↓reduceIte]
    exact hFm 27 (by decide) (by decide) a
  have hPperm' : zSlice uEnd zBase lenC |>.Perm (heapElems uV lenC) := by
    have heq1 : zSlice uEnd zBase lenC = (List.range lenC).map (fun t ↦ uP.mem 27 (zBase + t)) :=
      rfl
    have heq2 : heapElems uV1 lenC = heapElems uV lenC :=
      heapElems_eq_of_agree fun _ _ _ ↦ by simp [uV1, RAMState.setMem_eq]
    rwa [heq1, ← heq2]
  refine ⟨⟨fun r hr ↦ by
      simp only [uEnd, RAMState.setReg_regs_ne _ (show r ≠ 39 by omega)]
      rw [hPr r (Or.inl hr)]
      simp only [uV1, RAMState.setReg_regs_ne _ (show r ≠ 57 by omega), RAMState.setMem_regs]
      exact hFr r hr,
    fun b h24 h25 h26 h27 a ↦ by
      simp only [uEnd, RAMState.setReg_mem]
      rw [hPm b a h25 (Or.inl h27)]
      simp only [uV1, RAMState.setReg_mem, RAMState.setMem_eq, h26, false_and, ↓reduceIte]
      exact (hFm b h24 h25 a).trans (hOm b h24 h25 h26 h27 a),
    by rw [huEnd_m26 0]; simp [hOz0],
    by simp [uEnd, huEnd_m26],
    by rw [huEnd_m26]; simp only [↓reduceIte]; have : lenC ≤ K := Nat.min_le_left _ _; nlinarith,
    fun y hy ↦ by
      simp only [uEnd, RAMState.setReg_mem]
      rw [hPm 24 y (by decide) (Or.inl (by decide))]
      simp only [uV1, RAMState.setReg_mem, RAMState.setMem_eq, show (24 : ℕ) ≠ 26 by decide,
        false_and, ↓reduceIte]
      exact hFstLe y hy,
    fun c' hc' ↦ by
      by_cases hcc : c' = c
      · subst c'
        rw [huEnd_m26 c, huEnd_m26 (c + 1)]
        simp only [show c ≠ c + 1 by omega, ↓reduceIte]
        exact ⟨by omega, by have : lenC ≤ K := Nat.min_le_left _ _; omega⟩
      · rw [huEnd_m26 c', huEnd_m26 (c' + 1)]
        simp only [show c' ≠ c + 1 by omega, show c' + 1 ≠ c + 1 by omega, ↓reduceIte]
        exact hOmono c' (by omega),
    fun c' hc' ↦ by
      by_cases hcc : c' = c
      · subst c'
        rw [huEnd_m26 c, huEnd_m26 (c + 1)]
        simp only [show c ≠ c + 1 by omega, ↓reduceIte,
          show zBase + lenC - z.mem 26 c = lenC by dsimp only [zBase]; omega]
        exact ⟨isTopKSmallest_of_perm hTopFull hPperm', hPpw⟩
      · rw [huEnd_m26 c', huEnd_m26 (c' + 1)]
        simp only [show c' ≠ c + 1 by omega, show c' + 1 ≠ c + 1 by omega, ↓reduceIte]
        have hle_b : z.mem 26 (c' + 1) ≤ zBase :=
          dpSortedOuterInv_zOff_le ⟨hOr, hOm, hOz0, hOr39, hOzLe, hOst, hOmono, hOtop⟩ (by omega)
        have hslice : zSlice uEnd (z.mem 26 c') (z.mem 26 (c' + 1) - z.mem 26 c') =
            zSlice z (z.mem 26 c') (z.mem 26 (c' + 1) - z.mem 26 c') :=
          zSlice_eq_of_agree fun a _ ha2 ↦ huEnd_m27_old a (by omega)
        rw [hslice]
        exact hOtop c' (by omega)⟩,
    by
      have hlenK : lenC ≤ K := Nat.min_le_left _ _
      have hP_le : lenC * (26 * Nat.log 2 K + 50) ≤ K * (26 * Nat.log 2 K + 50) :=
        Nat.mul_le_mul_right _ hlenK
      dsimp only [sStart, sEnd, sccOff, sccVerts] at hsV ⊢
      omega,
    ?_⟩
  have hV_eq : V = G.numVerts := rfl
  have hlenC_le : lenC ≤ K := Nat.min_le_left _ _
  have hzEnd_le : zBase + lenC ≤ G.numVerts * K := by
    calc zBase + lenC ≤ c * K + K := by omega
      _ = (c + 1) * K := by ring
      _ ≤ G.numVerts * K := Nat.mul_le_mul_right K (by omega)
  have hmP_W : mP ≤ M_W := hmP.trans (max_le (dpMW_vk (by omega))
    (max_le (dpMW_nq (by omega)) (max_le (dpMW_k le_rfl) (dpMW_c (by decide)))))
  repeat' apply max_le
  all_goals first | exact hmV | exact hmP_W | exact dpMW_c (by decide) | exact dpMW_v (by omega) |
    exact dpMW_vk (by omega)

/-- Exact specification of `sccDPSortedProg`: computes the top-`K` smallest reachable target list
`Z[c]` in strictly increasing order for every SCC `c < ℓ` in `O((V + M) * K * (log₂ K + 1))`
steps. -/
theorem sccDPSortedProg_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput) (st : RAMState)
    (hSCC : ValidSCCState G N Q K ℓ st)
    (hStamp0 : ∀ y < N, st.mem 24 y = 0) :
    let (st', s, m) := sccDPSortedProg.exec inp st
    (∀ r < 30, st'.regs r = st.regs r) ∧
    (∀ b, b ≠ 24 → b ≠ 25 → b ≠ 26 → b ≠ 27 → ∀ a, st'.mem b a = st.mem b a) ∧
    st'.mem 26 0 = 0 ∧
    (∀ c < ℓ, st'.mem 26 c ≤ st'.mem 26 (c + 1) ∧
      st'.mem 26 (c + 1) - st'.mem 26 c ≤ K) ∧
    st'.mem 26 ℓ ≤ ℓ * K ∧
    (∀ c < ℓ,
      let zs := zSlice st' (st'.mem 26 c) (st'.mem 26 (c + 1) - st'.mem 26 c)
      IsTopKSmallest K (sccTargets G N Q (st.mem 19) c) zs ∧
      zs.Pairwise (· < ·)) ∧
    s ≤ (G.numVerts + G.numEdges) * (K * (26 * Nat.log 2 K + 65) + 26 * Nat.log 2 K + 115) +
        50 * G.numVerts + 20 ∧
    m ≤ max (G.numVerts * K + 1)
        (max (G.numEdges + 1) (max (2 * K + 2) (max (N + Q + 1) (max (G.numVerts + 1) 60)))) := by
  have hℓ := hSCC.hℓ
  set sccOff := st.mem 22
  set sccVerts := st.mem 23
  set V := G.numVerts
  have hV_eq : V = G.numVerts := rfl
  set M := G.numEdges
  set B_ins := dpSortedBIns K
  set M_W := dpSortedMW G N Q K
  have hseq := fun a b s ↦ RAMProg.exec_seq a b inp s
  have hfor := fun r e b s ↦ RAMProg.exec_forRange r e b inp s
  set st0 := (st.setReg 39 0).setMem 26 0 0
  have hLoop : ∀ (c : ℕ) (hc : c ≤ ℓ),
      let (z, sL, mL) := RAMProg.execFor 42 (sccDPSortedCompBody.exec inp) c 0 st0
      DPSortedOuterInv G N Q K st c z ∧
      sL ≤ sccOff c * (B_ins + 35) +
        (∑ i ∈ Finset.range (sccOff c), (G.off (sccVerts i + 1) - G.off (sccVerts i))) *
          (K * (B_ins + 7) + 25) +
        c * (K * (26 * Nat.log 2 K + 50) + 36) ∧
      mL ≤ M_W := by
    intro c hc
    induction c with
    | zero =>
      refine ⟨⟨fun r hr ↦ by simp [st0, show r ≠ 39 by omega],
        fun b _ _ h26 _ a ↦ by simp [st0, RAMState.setMem_eq, h26],
        by simp [st0, RAMState.setMem_eq], by simp [st0, RAMState.setMem_eq],
        by simp [st0, RAMState.setMem_eq],
        fun y hy ↦ by simp [st0, RAMState.setMem_eq, hStamp0 y hy],
        fun _ h ↦ by omega, fun _ h ↦ by omega⟩,
        by simp [sccOff, hSCC.hsccOff0], Nat.zero_le _⟩
    | succ c ih =>
      obtain ⟨hO, hsL, hmL⟩ := ih (by omega)
      have hadd := RAMProg.execFor_add 42 (sccDPSortedCompBody.exec inp) c 1 0 st0
      rcases hrC : RAMProg.execFor 42 (sccDPSortedCompBody.exec inp) c 0 st0 with ⟨z, sL, mL⟩
      rw [hrC] at hO hsL hmL hadd; dsimp only at hO hsL hmL hadd
      rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
      have hSt := dpSortedCompStep_spec G N Q K ℓ inp st z hSCC c (by omega) hO
      rcases hrS : sccDPSortedCompBody.exec inp (z.setReg 42 c) with ⟨z', sC, mC⟩
      rw [hrS] at hSt; dsimp only at hSt ⊢
      obtain ⟨hO', hsC, hmC⟩ := hSt
      have hmono : sccOff c ≤ sccOff (c + 1) := (hSCC.hsccOffMono c (by omega)).le
      have hsum_split :
          (∑ i ∈ Finset.range (sccOff (c + 1)), (G.off (sccVerts i + 1) - G.off (sccVerts i))) =
          (∑ i ∈ Finset.range (sccOff c), (G.off (sccVerts i + 1) - G.off (sccVerts i))) +
          (∑ j ∈ Finset.range (sccOff (c + 1) - sccOff c),
            (G.off (sccVerts (sccOff c + j) + 1) - G.off (sccVerts (sccOff c + j)))) := by
        rw [← Finset.sum_range_add, Nat.add_sub_of_le hmono]
      refine ⟨hO', ?_, ?_⟩
      · have hv_split : sccOff (c + 1) * (B_ins + 35) =
            sccOff c * (B_ins + 35) + (sccOff (c + 1) - sccOff c) * (B_ins + 35) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hmono]
        rw [hv_split, hsum_split, Nat.add_mul]
        dsimp only [sccOff, sccVerts, B_ins] at hsL hsC ⊢
        nlinarith
      · repeat' apply max_le
        all_goals first | exact hmL | exact hmC | exact dpMW_v (by omega)
  have hAll := hLoop ℓ le_rfl
  rcases hrF : RAMProg.execFor 42 (sccDPSortedCompBody.exec inp) ℓ 0 st0 with ⟨st', sL, mL⟩
  rw [hrF] at hAll; dsimp only at hAll
  obtain ⟨⟨hFr, hFm, hFz0, _, hFzL, _, hFmono, hFtop⟩, hsL, hmL⟩ := hAll
  have hrun : sccDPSortedProg.exec inp st =
      (st', 3 + sL, max 0 (max 26 (max ℓ mL))) := by
    dsimp only [sccDPSortedProg, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq]; dsimp only; rw [hseq]; dsimp only; rw [hfor]
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 39),
      hSCC.hr7]
    rw [show (st.setReg 39 0).setMem 26 0 0 = st0 from rfl, hrF]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by simp only [max_assoc]; rfl))
  rw [hrun]; dsimp only
  have hsumM : (∑ i ∈ Finset.range (sccOff ℓ), (G.off (sccVerts i + 1) - G.off (sccVerts i))) ≤
    M := by
    rw [show sccOff ℓ = V from hSCC.hsccOffL]
    exact hSCC.sum_edges_scc_le V le_rfl
  refine ⟨hFr, hFm, hFz0, hFmono, hFzL, hFtop, ?_, ?_⟩
  · rw [show sccOff ℓ = V from hSCC.hsccOffL] at hsL
    have h1 : (∑ i ∈ Finset.range V, (G.off (sccVerts i + 1) - G.off (sccVerts i))) *
        (K * (B_ins + 7) + 25) ≤ M * (K * (B_ins + 7) + 25) :=
      Nat.mul_le_mul_right _ (by simpa [sccOff, hSCC.hsccOffL] using hsumM)
    have h2 : ℓ * (K * (26 * Nat.log 2 K + 50) + 36) ≤ V * (K * (26 * Nat.log 2 K + 50) + 36) :=
      Nat.mul_le_mul_right _ hℓ
    dsimp only [B_ins, dpSortedBIns] at hsL h1 ⊢
    nlinarith
  · repeat' apply max_le
    all_goals first | exact hmL | exact dpMW_c (by decide) | exact dpMW_v (by omega)

end

end Papers.arxiv_2101_01945
