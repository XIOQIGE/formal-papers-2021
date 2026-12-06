module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.MmoToMhsEquiv
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# W[1]-Hardness of `MajorityHarmlessSet` by Treewidth (Section 4, Theorem 3)

This module proves the treewidth upper bound for the `MinMaxOutdegree → MajorityHarmlessSet`
reduction (`mmoToMHS_treewidth_le`), establishes its polynomial-time computability
(`computableInPolyTime_mmoToMHS`), and deduces **Theorem 3** (`MajorityHarmlessSet_wHard`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 1: General Tree-Grafting Lemma -/

section TreeGrafting

private def graftAdj {I₀ J : Type*} (T₀ : SimpleGraph I₀) (par : J → I₀ ⊕ J) :
    (I₀ ⊕ J) → (I₀ ⊕ J) → Prop
  | .inl a, .inl b => T₀.Adj a b
  | .inl a, .inr j => par j = .inl a
  | .inr j, .inl a => par j = .inl a
  | .inr j₁, .inr j₂ => j₁ ≠ j₂ ∧ (par j₁ = .inr j₂ ∨ par j₂ = .inr j₁)

private def graftTree {I₀ J : Type*} (T₀ : SimpleGraph I₀) (par : J → I₀ ⊕ J) :
    SimpleGraph (I₀ ⊕ J) where
  Adj := graftAdj T₀ par
  symm := ⟨fun {u v} h => by
    rcases u with a | j <;> rcases v with b | j'
    · exact T₀.symm.symm a b h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases u with a | j
    · exact T₀.loopless.irrefl a h
    · exact h.1 rfl⟩

private lemma graftTree_adj_inr_inl {I₀ J : Type*} (T₀ : SimpleGraph I₀) (par : J → I₀ ⊕ J)
    (j : J) (a : I₀) : (graftTree T₀ par).Adj (.inr j) (.inl a) ↔ par j = .inl a := Iff.rfl

private lemma graftTree_adj_inr_inr {I₀ J : Type*} (T₀ : SimpleGraph I₀) (par : J → I₀ ⊕ J)
    (j₁ j₂ : J) :
    (graftTree T₀ par).Adj (.inr j₁) (.inr j₂) ↔
      j₁ ≠ j₂ ∧ (par j₁ = .inr j₂ ∨ par j₂ = .inr j₁) := Iff.rfl

private lemma graftTree_adj_of_par {I₀ J : Type*} (T₀ : SimpleGraph I₀) (par : J → I₀ ⊕ J)
    (rk : J → ℕ) (hrk : ∀ j j', par j = .inr j' → rk j' < rk j) (j : J) :
    (graftTree T₀ par).Adj (.inr j) (par j) := by
  cases hp : par j with
  | inl a => simp [graftTree_adj_inr_inl, hp]
  | inr j' =>
    have hlt := hrk j j' hp
    have hne : j ≠ j' := fun h => by subst h; omega
    exact (graftTree_adj_inr_inr T₀ par j j').mpr ⟨hne, Or.inl hp⟩

private def graftTree_walk_of_base {I₀ J : Type*} (T₀ : SimpleGraph I₀) (par : J → I₀ ⊕ J)
    {a b : I₀} (p : T₀.Walk a b) :
    (graftTree T₀ par).Walk (.inl a) (.inl b) :=
  p.map { toFun := Sum.inl, map_rel' := fun h => h }

private lemma graftTree_exists_walk_to_base {I₀ J : Type*} (T₀ : SimpleGraph I₀)
    (par : J → I₀ ⊕ J) {u v : I₀ ⊕ J} (p : (graftTree T₀ par).Walk u v) :
    (∀ w ∈ p.support, ∃ a : I₀, w = .inl a) →
    ∀ {a b : I₀} (hu : u = .inl a) (hv : v = .inl b),
    ∃ q : T₀.Walk a b, graftTree_walk_of_base T₀ par q = hu ▸ hv ▸ p := by
  induction p with
  | nil =>
    intro _ a b hu hv
    subst hu
    have hab : a = b := Sum.inl.inj hv
    subst hab
    exact ⟨.nil, rfl⟩
  | cons hadj p' ih =>
    intro hall a b hu hv
    subst hu
    have hw_mem : _ ∈ (Walk.cons hadj p').support :=
      List.mem_cons_of_mem _ p'.start_mem_support
    obtain ⟨c, hwc⟩ := hall _ hw_mem
    subst hwc
    have hpc : ∀ z ∈ p'.support, ∃ d : I₀, z = .inl d := fun z hz =>
      hall z (List.mem_cons_of_mem _ hz)
    obtain ⟨q', hq'⟩ := ih hpc rfl hv
    have hadj₀ : T₀.Adj a c := hadj
    refine ⟨Walk.cons hadj₀ q', ?_⟩
    subst hv
    simp only [graftTree_walk_of_base, Walk.map_cons]
    congr 1

private lemma cycle_getVert_ne {V : Type*} {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) :
    c.getVert 1 ≠ c.getVert (c.length - 1) := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  have htail : c.support.tail.Nodup := hc.support_nodup
  intro h
  have hi1 : 1 ≤ c.length := by omega
  have hi2 : c.length - 1 ≤ c.length := by omega
  have hsupp_len : c.support.length = c.length + 1 := Walk.length_support c
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, hsupp_len]; omega
  have ht1 : 0 < c.support.tail.length := by omega
  have ht2 : c.length - 2 < c.support.tail.length := by omega
  have hg1 : c.support.tail[0]'ht1 = c.getVert 1 := by
    rw [List.getElem_tail]
    exact (c.getVert_eq_support_getElem hi1).symm
  have hg2 : c.support.tail[c.length - 2]'ht2 = c.getVert (c.length - 1) := by
    rw [List.getElem_tail]
    have heq_idx : c.support[c.length - 2 + 1]'(by rw [hsupp_len]; omega) =
        c.support[c.length - 1]'(by rw [hsupp_len]; omega) := by
      congr 1; omega
    rw [heq_idx]
    exact (c.getVert_eq_support_getElem hi2).symm
  have heq_elem : c.support.tail[0]'ht1 = c.support.tail[c.length - 2]'ht2 := by
    rw [hg1, hg2, h]
  have hidx := htail.getElem_inj_iff.mp heq_elem
  omega

/-- Grafting finite ranked nodes `J` onto a tree `T₀` yields a tree `graftTree T₀ par`. -/
private lemma graftTree_isTree {I₀ J : Type*} [Finite J] (T₀ : SimpleGraph I₀) (hT₀ : T₀.IsTree)
    (par : J → I₀ ⊕ J) (rk : J → ℕ) (hrk : ∀ j j', par j = .inr j' → rk j' < rk j) :
    (graftTree T₀ par).IsTree := by
  classical
  have hreach_inl : ∀ k : ℕ, ∀ j : J, rk j ≤ k →
      ∃ a : I₀, (graftTree T₀ par).Reachable (.inr j) (.inl a) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      cases hp : par j with
      | inl a =>
        exact ⟨a, Adj.reachable ((graftTree_adj_inr_inl T₀ par j a).mpr hp)⟩
      | inr j' =>
        have hlt := hrk j j' hp
        omega
    | succ k ih =>
      intro j hj
      cases hp : par j with
      | inl a =>
        exact ⟨a, Adj.reachable ((graftTree_adj_inr_inl T₀ par j a).mpr hp)⟩
      | inr j' =>
        have hlt := hrk j j' hp
        obtain ⟨a, ha⟩ := ih j' (by omega)
        have hadj : (graftTree T₀ par).Adj (.inr j) (.inr j') := by
          rw [← hp]; exact graftTree_adj_of_par T₀ par rk hrk j
        exact ⟨a, hadj.reachable.trans ha⟩
  obtain ⟨a₀⟩ := hT₀.connected.nonempty
  have : Nonempty (I₀ ⊕ J) := ⟨.inl a₀⟩
  have hconn : (graftTree T₀ par).Connected := by
    refine ⟨fun u v => ?_⟩
    have hto0 : ∀ w : I₀ ⊕ J, (graftTree T₀ par).Reachable w (.inl a₀) := by
      rintro (a | j)
      · obtain ⟨p⟩ := hT₀.connected a a₀
        exact ⟨graftTree_walk_of_base T₀ par p⟩
      · obtain ⟨a, ha⟩ := hreach_inl (rk j) j le_rfl
        obtain ⟨p⟩ := hT₀.connected a a₀
        exact ha.trans ⟨graftTree_walk_of_base T₀ par p⟩
    exact (hto0 u).trans (hto0 v).symm
  refine ⟨hconn, fun {v} c hc => ?_⟩
  by_cases hhas : ∃ j : J, Sum.inr j ∈ c.support
  · let _ : Fintype J := Fintype.ofFinite J
    let S : Finset J := Finset.univ.filter fun j => Sum.inr j ∈ c.support
    obtain ⟨j₀, hj₀⟩ := hhas
    have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    obtain ⟨jmax, hjmax_mem, hjmax_le⟩ := S.exists_max_image rk hSne
    have hjmax_supp : Sum.inr jmax ∈ c.support := (Finset.mem_filter.mp hjmax_mem).2
    let c' := c.rotate (.inr jmax) hjmax_supp
    have hc' : c'.IsCycle := hc.rotate hjmax_supp
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    let u₁ := c'.getVert 1
    let u₂ := c'.getVert (c'.length - 1)
    have hu₁_adj : (graftTree T₀ par).Adj (.inr jmax) u₁ := by
      have h := c'.adj_getVert_succ (i := 0) (by omega)
      simp only [c', Walk.getVert_zero] at h
      exact h
    have hu₂_adj : (graftTree T₀ par).Adj (.inr jmax) u₂ := by
      have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
      have heq : c'.getVert (c'.length - 1 + 1) = .inr jmax := by
        rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length]
      rw [heq] at h
      exact h.symm
    have hu₁_supp : u₁ ∈ c.support :=
      (c.mem_support_rotate_iff (.inr jmax) hjmax_supp).mp (Walk.getVert_mem_support _ _)
    have hu₂_supp : u₂ ∈ c.support :=
      (c.mem_support_rotate_iff (.inr jmax) hjmax_supp).mp (Walk.getVert_mem_support _ _)
    have hpar_eq : ∀ u ∈ c.support, (graftTree T₀ par).Adj (.inr jmax) u → par jmax = u := by
      intro u hu hadj
      rcases u with a | j'
      · exact (graftTree_adj_inr_inl T₀ par jmax a).mp hadj
      · obtain ⟨_, hdir⟩ := (graftTree_adj_inr_inr T₀ par jmax j').mp hadj
        rcases hdir with h | h
        · exact h
        · exfalso
          have hlt := hrk j' jmax h
          have hj'S : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          have hle := hjmax_le j' hj'S
          omega
    have h1 : par jmax = u₁ := hpar_eq u₁ hu₁_supp hu₁_adj
    have h2 : par jmax = u₂ := hpar_eq u₂ hu₂_supp hu₂_adj
    exact cycle_getVert_ne hc' (h1.symm.trans h2)
  · push Not at hhas
    have hall : ∀ w ∈ c.support, ∃ a : I₀, w = .inl a := by
      intro w hw
      rcases w with a | j
      · exact ⟨a, rfl⟩
      · exact absurd hw (hhas j)
    obtain ⟨a, rfl⟩ := hall _ c.start_mem_support
    obtain ⟨q, hq_eq⟩ := graftTree_exists_walk_to_base T₀ par c hall rfl rfl
    let ι : T₀ →g graftTree T₀ par := { toFun := Sum.inl, map_rel' := fun h => h }
    have hq_map : q.map ι = c := hq_eq
    have hq_cyc : q.IsCycle := by
      have hlen_c : 3 ≤ c.length := hc.three_le_length
      have hlen_q : 3 ≤ q.length := by simpa [← hq_map, Walk.length_map] using hlen_c
      have hne_q : q ≠ .nil := by
        intro hnil
        rw [hnil] at hlen_q
        simp only [Walk.length_nil] at hlen_q
        omega
      have he_q : q.edges.Nodup := by
        have he := hc.edges_nodup
        rw [← hq_map, Walk.edges_map] at he
        exact he.of_map _
      have hs_q : q.support.tail.Nodup := by
        have hs := hc.support_nodup
        have hsm : (q.support.tail.map ι).Nodup := by
          simpa [← hq_map, Walk.support_map, List.map_tail] using hs
        exact hsm.of_map _
      exact ⟨⟨⟨he_q⟩, hne_q⟩, hs_q⟩
    exact hT₀.isAcyclic q hq_cyc

end TreeGrafting

/-! ### Part 2: Treewidth Upper Bound for `mmoToMHS` -/

section TreewidthBound

private abbrev MhsEdgeNode (x : MinMaxOutdegreeInstance) : Type :=
  Σ eIdx : Fin (mhsEdges x).length, Fin ((mhsEdges x)[eIdx.val]'eIdx.isLt).2

private abbrev MhsPendNode (x : MinMaxOutdegreeInstance) : Type :=
  Σ u : {u : Fin x.graph.distinctVertices.length // 2 * (x.r + 1) < mhsDw x u.val},
    Fin (mhsDw x u.1.val - x.r)

private abbrev MhsTriNode (x : MinMaxOutdegreeInstance) : Type :=
  Σ zc : {p : ℕ × ℕ // p ∈ mhsCoreWithTris x}, Fin zc.1.2

private abbrev MhsGraft (x : MinMaxOutdegreeInstance) : Type :=
  MhsEdgeNode x ⊕ MhsPendNode x ⊕ MhsTriNode x

private def mhsGraftRank (x : MinMaxOutdegreeInstance) : MhsGraft x → ℕ
  | .inl ⟨_, i⟩ => i.val
  | .inr (.inl _) => 0
  | .inr (.inr _) => mhsWMax x

private lemma mhsGraftRank_lt_wMax {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) :
    (∀ e : MhsEdgeNode x, mhsGraftRank x (.inl e) < mhsWMax x) ∧
    (∀ p : MhsPendNode x, mhsGraftRank x (.inr (.inl p)) < mhsWMax x) := by
  constructor
  · rintro ⟨eIdx, i⟩
    exact i.isLt.trans (mhsEdges_props hx eIdx.isLt).2.2.2.2.2.1
  · rintro ⟨_, _⟩
    dsimp [mhsGraftRank]; rw [mhsWMax_def]
    omega

private def mhsNonTriBag {n : ℕ} (x : MinMaxOutdegreeInstance)
    (B₀ : Fin n → Set (Fin x.graph.distinctVertices.length)) :
    Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x) → Set (MhsVert x)
  | .inl t => {v | ∃ u ∈ B₀ t, v.val = mhsVOrig u.val}
  | .inr (.inl ⟨eIdx, i⟩) =>
    let p := (mhsEdges x)[eIdx.val]'eIdx.isLt
    let u := p.1.1
    let wv := p.1.2
    if _h0 : i.val = 0 then
      {v | v.val = mhsVOrig u ∨ v.val = mhsVOrig wv ∨
           v.val = mhsVT1 x eIdx.val 0 0 ∨ v.val = mhsVT1 x eIdx.val 1 0 ∨
           v.val = mhsVT2 x eIdx.val 0 0}
    else
      let i' := i.val - 1
      {v | v.val = mhsVOrig u ∨ v.val = mhsVOrig wv ∨
           v.val = mhsVT1 x eIdx.val 0 i' ∨ v.val = mhsVT1 x eIdx.val 1 i' ∨
           v.val = mhsVT1 x eIdx.val 0 i.val ∨ v.val = mhsVT1 x eIdx.val 1 i.val ∨
           v.val = mhsVT2 x eIdx.val 0 i.val ∨
           v.val = mhsVT2 x eIdx.val 1 i' ∨ v.val = mhsVT2 x eIdx.val 2 i'}
  | .inr (.inr ⟨u, j⟩) =>
    {v | v.val = mhsVOrig u.1.val ∨ v.val = mhsVPend x u.1.val j.val}

private lemma mhsMain_verts_mem {x : MinMaxOutdegreeInstance} {w : ℕ}
    (hw : w ∈ (mmoToMHSMain x).graph.vertices) :
    (∃ z tc, (z, tc) ∈ mhsCoreWithTris x ∧ w = z) ∨
    (∃ z tc, (z, tc) ∈ mhsCoreWithTris x ∧ ∃ tIdx < tc,
      w = mhsVTriA x z tIdx ∨ w = mhsVTriB x z tIdx ∨ w = mhsVTriC x z tIdx) := by
  rw [mmoToMHSMain_def] at hw
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨⟨z, tc⟩, hzc, rfl⟩ | ⟨⟨z, tc⟩, hzc, tIdx, ht, h⟩
  · exact Or.inl ⟨z, tc, hzc, rfl⟩
  · exact Or.inr ⟨z, tc, hzc, tIdx, ht, h⟩

private lemma exists_nonTriBag_for_core {n : ℕ} (x : MinMaxOutdegreeInstance)
    (hx : x.ValidWeights) {T₀ : SimpleGraph (Fin n)}
    {B₀ : Fin n → Set (Fin x.graph.distinctVertices.length)}
    (hTD₀ : x.finGraph.IsTreeDecomposition T₀ B₀)
    (zc : {p : ℕ × ℕ // p ∈ mhsCoreWithTris x}) :
    ∃ node : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x),
      ∃ v : MhsVert x, v.val = zc.1.1 ∧ v ∈ mhsNonTriBag x B₀ node := by
  let v : MhsVert x := ⟨zc.1.1, mhsCore_vert_mem zc.2⟩
  rcases (mhsCoreWithTris_props hx zc.2).2.2 with
      ⟨u, hu, hz⟩ | ⟨u, hu, h4, j, hj, hz, _⟩ |
      ⟨eIdx, he, s, hs, i, hi, hz, _⟩ | ⟨eIdx, he, kind, hk, i, hz, _, hk0, hk1⟩
  · obtain ⟨t, ht⟩ := hTD₀.exists_mem_of_vertex ⟨u, hu⟩
    exact ⟨.inl t, v, rfl, ⟨u, hu⟩, ht, hz⟩
  · refine ⟨.inr (.inr ⟨⟨⟨u, hu⟩, h4⟩, ⟨j, hj⟩⟩), v, rfl, ?_⟩
    right; exact hz
  · refine ⟨.inr (.inl ⟨⟨eIdx, he⟩, ⟨i, hi⟩⟩), v, rfl, ?_⟩
    have hs01 : s = 0 ∨ s = 1 := by omega
    by_cases hi0 : i = 0
    · dsimp only [mhsNonTriBag]
      simp only [hi0, ↓reduceDIte, Set.mem_ofPred_eq]
      rcases hs01 with rfl | rfl
      · right; right; left; subst hi0; exact hz
      · right; right; right; left; subst hi0; exact hz
    · dsimp only [mhsNonTriBag]
      simp only [hi0, ↓reduceDIte, Set.mem_ofPred_eq]
      rcases hs01 with rfl | rfl
      · right; right; right; right; left; exact hz
      · right; right; right; right; right; left; exact hz
  · by_cases hkd0 : kind = 0
    · have hi : i < ((mhsEdges x)[eIdx]'he).2 := hk0 hkd0
      refine ⟨.inr (.inl ⟨⟨eIdx, he⟩, ⟨i, hi⟩⟩), v, rfl, ?_⟩
      by_cases hi0 : i = 0
      · dsimp only [mhsNonTriBag]
        simp only [hi0, ↓reduceDIte, Set.mem_ofPred_eq]
        right; right; right; right; subst hi0 hkd0; exact hz
      · dsimp only [mhsNonTriBag]
        simp only [hi0, ↓reduceDIte, Set.mem_ofPred_eq]
        right; right; right; right; right; right; left; subst hkd0; exact hz
    · have hi1 : i + 1 < ((mhsEdges x)[eIdx]'he).2 := hk1 hkd0
      refine ⟨.inr (.inl ⟨⟨eIdx, he⟩, ⟨i + 1, hi1⟩⟩), v, rfl, ?_⟩
      have hne0 : i + 1 ≠ 0 := by omega
      dsimp only [mhsNonTriBag]
      simp only [hne0, ↓reduceDIte, Set.mem_ofPred_eq]
      have hi'_eq : i + 1 - 1 = i := by omega
      have hkd12 : kind = 1 ∨ kind = 2 := by omega
      rcases hkd12 with rfl | rfl
      · right; right; right; right; right; right; right; left; rw [hi'_eq]; exact hz
      · right; right; right; right; right; right; right; right; rw [hi'_eq]; exact hz

private lemma orig_mem_edgeBag_iff {n : ℕ} {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {B₀ : Fin n → Set (Fin x.graph.distinctVertices.length)}
    {u : ℕ} (hu : u < x.graph.distinctVertices.length)
    (eIdx : Fin (mhsEdges x).length) (i : Fin ((mhsEdges x)[eIdx.val]'eIdx.isLt).2) :
    (⟨mhsVOrig u, mhsCore_vert_mem (mhsCore_mem_orig hu)⟩ : MhsVert x) ∈
        mhsNonTriBag x B₀ (.inr (.inl ⟨eIdx, i⟩)) ↔
      u = ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.1 ∨
      u = ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.2 := by
  have hp := mhsEdges_props hx eIdx.isLt
  have hu' := mhsVOrig_lt hu
  have hwm := hp.2.2.2.2.2.1
  constructor
  · intro h
    by_cases hi0 : i.val = 0
    · dsimp only [mhsNonTriBag] at h
      simp only [hi0, ↓reduceDIte, Set.mem_ofPred_eq] at h
      have hrg0' := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (by omega : 0 < mhsWMax x)
      have hrg1' := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (by omega : 0 < mhsWMax x)
      have hrg2' := mhsVT2_range eIdx.isLt (by omega : 0 < 3) (by omega : 0 < mhsWMax x)
      rcases h with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
    · dsimp only [mhsNonTriBag] at h
      simp only [hi0, ↓reduceDIte, Set.mem_ofPred_eq] at h
      have h1 := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (by omega : i.val - 1 < mhsWMax x)
      have h2 := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (by omega : i.val - 1 < mhsWMax x)
      have h3 := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (i.isLt.trans hwm)
      have h4 := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (i.isLt.trans hwm)
      have h5 := mhsVT2_range eIdx.isLt (by omega : 0 < 3) (i.isLt.trans hwm)
      have h6 := mhsVT2_range eIdx.isLt (by omega : 1 < 3) (by omega : i.val - 1 < mhsWMax x)
      have h7 := mhsVT2_range eIdx.isLt (by omega : 2 < 3) (by omega : i.val - 1 < mhsWMax x)
      rcases h with h | h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
  · rintro (rfl | rfl)
    · by_cases hi0 : i.val = 0 <;> simp [mhsNonTriBag, hi0]
    · by_cases hi0 : i.val = 0 <;> simp [mhsNonTriBag, hi0]

private lemma tri_pair_eq_of_mem (x : MinMaxOutdegreeInstance)
    {v z tc tIdx z' tc' t' : ℕ}
    (htc : tc < mhsTriCap x) (htc' : tc' < mhsTriCap x)
    (ht : tIdx < tc) (ht' : t' < tc')
    (hlt : mhsOffTri x ≤ v)
    (hv1 : v = z ∨ v = mhsVTriA x z tIdx ∨ v = mhsVTriB x z tIdx ∨ v = mhsVTriC x z tIdx)
    (hz1 : z < mhsOffTri x)
    (hv2 : v = z' ∨ v = mhsVTriA x z' t' ∨ v = mhsVTriB x z' t' ∨ v = mhsVTriC x z' t')
    (hz2 : z' < mhsOffTri x) :
    z' = z ∧ t' = tIdx := by
  have ht1 : tIdx < mhsTriCap x := ht.trans htc
  have ht1' : t' < mhsTriCap x := ht'.trans htc'
  have hc1 := mhsVTri_code_eq x z tIdx
  have hc2 := mhsVTri_code_eq x z' t'
  rcases hv1 with h1 | h1 | h1 | h1
  · omega
  · rcases hv2 with h2 | h2 | h2 | h2
    · omega
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.1, hc1.1] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      exact ⟨hinj.1, hinj.2.1⟩
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.2.1, hc1.1] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      omega
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.2.2, hc1.1] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      omega
  · rcases hv2 with h2 | h2 | h2 | h2
    · omega
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.1, hc1.2.1] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      omega
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.2.1, hc1.2.1] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      exact ⟨hinj.1, hinj.2.1⟩
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.2.2, hc1.2.1] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      omega
  · rcases hv2 with h2 | h2 | h2 | h2
    · omega
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.1, hc1.2.2] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      omega
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.2.1, hc1.2.2] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      omega
    · have heq := (h1.symm.trans h2).symm
      rw [hc2.2.2, hc1.2.2] at heq
      have hinj := mhsVTri_inj ht1' ht1 (by omega) (by omega) heq
      exact ⟨hinj.1, hinj.2.1⟩

/-- Treewidth upper bound for `mmoToMHSMain x`: at most `x.toSimpleGraph.treewidth + 8`. -/
theorem mmoToMHSMain_treewidth_le {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) :
    (mmoToMHSMain x).toSimpleGraph.treewidth ≤ x.toSimpleGraph.treewidth + 8 := by
  classical
  set tw := x.toSimpleGraph.treewidth
  have htw_fin : x.finGraph.treewidth = tw := x.finGraphIso.treewidth_eq
  obtain ⟨n, T₀, B₀, hTD₀, hbags₀⟩ := htw_fin ▸ x.finGraph.hasTreewidthLe_treewidth
  let vertBag : Fin x.graph.distinctVertices.length → Fin n := fun u =>
    Classical.choose (hTD₀.exists_mem_of_vertex u)
  have hvertBag : ∀ u, u ∈ B₀ (vertBag u) := fun u =>
    Classical.choose_spec (hTD₀.exists_mem_of_vertex u)
  let edgeBag : Fin (mhsEdges x).length → Fin n := fun eIdx =>
    let hp := mhsEdges_props hx eIdx.isLt
    Classical.choose (hTD₀.exists_bag_of_adj hp.2.2.2.1.2.2.1)
  have hedgeBag : ∀ eIdx : Fin (mhsEdges x).length,
      let hp := mhsEdges_props hx eIdx.isLt
      ⟨((mhsEdges x)[eIdx.val]'eIdx.isLt).1.1, hp.1⟩ ∈ B₀ (edgeBag eIdx) ∧
      ⟨((mhsEdges x)[eIdx.val]'eIdx.isLt).1.2, hp.2.1⟩ ∈ B₀ (edgeBag eIdx) := fun eIdx =>
    Classical.choose_spec (hTD₀.exists_bag_of_adj (mhsEdges_props hx eIdx.isLt).2.2.2.1.2.2.1)
  let liftNonTri : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x) → Fin n ⊕ MhsGraft x
    | .inl t => .inl t
    | .inr (.inl e) => .inr (.inl e)
    | .inr (.inr p) => .inr (.inr (.inl p))
  let homeNode : {p : ℕ × ℕ // p ∈ mhsCoreWithTris x} →
      Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x) := fun zc =>
    Classical.choose (exists_nonTriBag_for_core x hx hTD₀ zc)
  have hhomeNode : ∀ zc : {p : ℕ × ℕ // p ∈ mhsCoreWithTris x},
      ∃ v : MhsVert x, v.val = zc.1.1 ∧ v ∈ mhsNonTriBag x B₀ (homeNode zc) := fun zc =>
    Classical.choose_spec (exists_nonTriBag_for_core x hx hTD₀ zc)
  let par : MhsGraft x → Fin n ⊕ MhsGraft x
    | .inl ⟨eIdx, i⟩ =>
      if hi : i.val = 0 then .inl (edgeBag eIdx)
      else .inr (.inl ⟨eIdx, ⟨i.val - 1, by omega⟩⟩)
    | .inr (.inl ⟨u, _⟩) => .inl (vertBag u.1)
    | .inr (.inr ⟨zc, _⟩) => liftNonTri (homeNode zc)
  let bag : Fin n ⊕ MhsGraft x → Set (MhsVert x)
    | .inl t => mhsNonTriBag x B₀ (.inl t)
    | .inr (.inl e) => mhsNonTriBag x B₀ (.inr (.inl e))
    | .inr (.inr (.inl p)) => mhsNonTriBag x B₀ (.inr (.inr p))
    | .inr (.inr (.inr ⟨zc, tIdx⟩)) =>
      {v | v.val = zc.1.1 ∨ v.val = mhsVTriA x zc.1.1 tIdx.val ∨
           v.val = mhsVTriB x zc.1.1 tIdx.val ∨ v.val = mhsVTriC x zc.1.1 tIdx.val}
  have hbag_lift : ∀ node : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x),
      bag (liftNonTri node) = mhsNonTriBag x B₀ node := by
    rintro (t | e | p) <;> rfl
  let T := graftTree T₀ par
  have hrk : ∀ g g' : MhsGraft x, par g = .inr g' → mhsGraftRank x g' < mhsGraftRank x g := by
    intro g g' hp
    rcases g with ⟨eIdx, i⟩ | ⟨u, j⟩ | ⟨zc, tIdx⟩
    · dsimp [par] at hp
      split_ifs at hp with hi
      injection hp with hp'
      subst hp'
      dsimp [mhsGraftRank]
      omega
    · dsimp [par] at hp
      cases hp
    · dsimp [par] at hp
      cases hh : homeNode zc with
      | inl t => simp [liftNonTri, hh] at hp
      | inr gp =>
        cases gp with
        | inl e =>
          simp only [liftNonTri, hh] at hp
          injection hp with hp'
          subst hp'
          exact (mhsGraftRank_lt_wMax hx).1 e
        | inr p =>
          simp only [liftNonTri, hh] at hp
          injection hp with hp'
          subst hp'
          exact (mhsGraftRank_lt_wMax hx).2 p
  have hT_tree : T.IsTree := graftTree_isTree T₀ hTD₀.isTree par (mhsGraftRank x) hrk
  have hcover : (⋃ t, bag t) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases mhsMain_verts_mem v.2 with ⟨z, tc, hzc, hv⟩ | ⟨z, tc, hzc, tIdx, ht, htri⟩
    · obtain ⟨v', hv'eq, hv'mem⟩ := hhomeNode ⟨(z, tc), hzc⟩
      have hv_eq : v = v' := Subtype.ext (hv.trans hv'eq.symm)
      rw [← hv_eq, ← hbag_lift] at hv'mem
      exact ⟨liftNonTri (homeNode ⟨(z, tc), hzc⟩), hv'mem⟩
    · refine ⟨.inr (.inr (.inr ⟨⟨(z, tc), hzc⟩, ⟨tIdx, ht⟩⟩)), ?_⟩
      dsimp [bag]; exact Or.inr htri
  have hedge : ∀ ⦃a b : MhsVert x⦄, (mmoToMHSMain x).toSimpleGraph.Adj a b →
      ∃ t, a ∈ bag t ∧ b ∈ bag t := by
    intro a b hab
    rw [mhsMain_adj_iff hx] at hab
    suffices hdir : ∀ u v : MhsVert x, (u.val, v.val) ∈ mhsMainEdges x →
        ∃ t, u ∈ bag t ∧ v ∈ bag t by
      rcases hab with h | h
      · exact hdir a b h
      · obtain ⟨t, ht1, ht2⟩ := hdir b a h
        exact ⟨t, ht2, ht1⟩
    intro u v huv
    rw [mem_mhsMainEdges_iff] at huv
    rcases huv with ⟨eIdx, he, i, hi, heq⟩ |
        ⟨u₀, hu₀, h4, j, hj, ha, hb⟩ |
        ⟨eIdx, he, i, hi, heq⟩ |
        ⟨eIdx, he, i, hi, heq⟩ |
        ⟨eIdx, he, i, hi, heq⟩ |
        ⟨z, tc, hzc, tIdx, ht, htri⟩
    · refine ⟨.inr (.inl ⟨⟨eIdx, he⟩, ⟨i, hi⟩⟩), ?_⟩
      by_cases hi0 : i = 0
      · dsimp [bag, mhsNonTriBag]
        simp only [hi0]
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨Or.inl hu, Or.inr (Or.inr (Or.inl (by rw [hv, hi0])))⟩
        · exact ⟨Or.inr (Or.inl hu), Or.inr (Or.inr (Or.inr (Or.inl (by rw [hv, hi0]))))⟩
      · dsimp [bag, mhsNonTriBag]
        simp only [hi0]
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨Or.inl hu, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))⟩
        · exact ⟨Or.inr (Or.inl hu),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))⟩
    · refine ⟨.inr (.inr (.inl ⟨⟨⟨u₀, hu₀⟩, h4⟩, ⟨j, hj⟩⟩)), ?_⟩
      dsimp [bag, mhsNonTriBag]
      exact ⟨Or.inl ha, Or.inr hb⟩
    · refine ⟨.inr (.inl ⟨⟨eIdx, he⟩, ⟨i, hi⟩⟩), ?_⟩
      by_cases hi0 : i = 0
      · dsimp [bag, mhsNonTriBag]
        simp only [hi0]
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨Or.inr (Or.inr (Or.inl (by rw [hu, hi0]))),
            Or.inr (Or.inr (Or.inr (Or.inr (by rw [hv, hi0]))))⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by rw [hu, hi0])))),
            Or.inr (Or.inr (Or.inr (Or.inr (by rw [hv, hi0]))))⟩
      · dsimp [bag, mhsNonTriBag]
        simp only [hi0]
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))⟩
    · refine ⟨.inr (.inl ⟨⟨eIdx, he⟩, ⟨i + 1, hi⟩⟩), ?_⟩
      dsimp [bag, mhsNonTriBag]
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨Or.inr (Or.inr (Or.inl hu)),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))))⟩
    · refine ⟨.inr (.inl ⟨⟨eIdx, he⟩, ⟨i + 1, hi⟩⟩), ?_⟩
      dsimp [bag, mhsNonTriBag]
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv)))))))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hu))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv)))))))⟩
    · refine ⟨.inr (.inr (.inr ⟨⟨(z, tc), hzc⟩, ⟨tIdx, ht⟩⟩)), ?_⟩
      dsimp [bag]
      rcases htri with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨Or.inl hu, Or.inr (Or.inl hv)⟩
      · exact ⟨Or.inr (Or.inl hu), Or.inr (Or.inr (Or.inl hv))⟩
      · exact ⟨Or.inr (Or.inl hu), Or.inr (Or.inr (Or.inr hv))⟩
      · exact ⟨Or.inr (Or.inr (Or.inl hu)), Or.inr (Or.inr (Or.inr hv))⟩
  have hfiber : ∀ v : MhsVert x, (T.induce {t | v ∈ bag t}).Preconnected := by
    intro v
    have htri_step : ∀ (zc : {p : ℕ × ℕ // p ∈ mhsCoreWithTris x}) (tIdx : Fin zc.1.2)
        (ht : v ∈ bag (.inr (.inr (.inr ⟨zc, tIdx⟩)))) (hv_core : v.val < mhsOffTri x),
        ∃ hn : v ∈ bag (liftNonTri (homeNode zc)),
          (T.induce {t | v ∈ bag t}).Adj ⟨.inr (.inr (.inr ⟨zc, tIdx⟩)), ht⟩
            ⟨liftNonTri (homeNode zc), hn⟩ := by
      intro zc tIdx ht hv_core
      have hv_eq_zc : v.val = zc.1.1 := by
        dsimp [bag] at ht
        have htc := (mhsCoreWithTris_props hx zc.2).2.1
        have hrg := mhsVTri_range (z := zc.1.1) (tIdx.isLt.trans htc)
        rcases ht with h | h | h | h
        · exact h
        · omega
        · omega
        · omega
      obtain ⟨v', hv'eq, hv'mem⟩ := hhomeNode zc
      have hv_eq : v = v' := Subtype.ext (hv_eq_zc.trans hv'eq.symm)
      have hv_bag : v ∈ bag (liftNonTri (homeNode zc)) := by
        rw [hv_eq, hbag_lift]; exact hv'mem
      refine ⟨hv_bag, ?_⟩
      change T.Adj (.inr (.inr (.inr ⟨zc, tIdx⟩))) (par (.inr (.inr ⟨zc, tIdx⟩)))
      exact graftTree_adj_of_par T₀ par (mhsGraftRank x) hrk _
    have hconn_of_nonTri : ∀ (hv_core : v.val < mhsOffTri x)
        (anchor : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x))
        (ha : v ∈ bag (liftNonTri anchor))
        (hreach : ∀ s : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x),
          (hs : v ∈ bag (liftNonTri s)) →
          (T.induce {t | v ∈ bag t}).Reachable ⟨liftNonTri s, hs⟩ ⟨liftNonTri anchor, ha⟩),
        (T.induce {t | v ∈ bag t}).Preconnected := by
      intro hv_core anchor ha hreach
      have htot : ∀ t, (ht : v ∈ bag t) →
          (T.induce {t | v ∈ bag t}).Reachable ⟨t, ht⟩ ⟨liftNonTri anchor, ha⟩ := by
        intro t ht
        rcases t with t₀ | (e | p | ⟨zc, tIdx⟩)
        · exact hreach (.inl t₀) ht
        · exact hreach (.inr (.inl e)) ht
        · exact hreach (.inr (.inr p)) ht
        · obtain ⟨hn, hadj⟩ := htri_step zc tIdx ht hv_core
          exact hadj.reachable.trans (hreach (homeNode zc) hn)
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      exact (htot s₁ hs₁).trans (htot s₂ hs₂).symm
    rcases mhsMain_verts_mem v.2 with ⟨z, tc, hzc, hv_eq_z⟩ | ⟨z, tc, hzc, tIdx, ht, htri⟩
    · have hv_lt_tri : v.val < mhsOffTri x := by
        rw [hv_eq_z]; exact (mhsCoreWithTris_props hx hzc).1
      rcases (mhsCoreWithTris_props hx hzc).2.2 with
          ⟨u, hu, hz⟩ | ⟨u, hu, h4, j, hj, hz, _⟩ |
          ⟨eIdx, he, s, hs, i, hi, hz, _⟩ | ⟨eIdx, he, kind, hk, i, hz, _, hk0, hk1⟩
      · have hz' : v.val = mhsVOrig u := hv_eq_z.trans hz
        have hv_eq_u : v = ⟨mhsVOrig u, mhsCore_vert_mem (mhsCore_mem_orig hu)⟩ :=
          Subtype.ext hz'
        let uFin : Fin x.graph.distinctVertices.length := ⟨u, hu⟩
        let anchor : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x) := .inl (vertBag uFin)
        have hanchor : v ∈ bag (liftNonTri anchor) := by
          dsimp [liftNonTri, bag, mhsNonTriBag, anchor]
          exact ⟨uFin, hvertBag uFin, hz'⟩
        have hbase_reach : ∀ t₀ : Fin n, (ht₀ : v ∈ bag (.inl t₀)) →
            (T.induce {t | v ∈ bag t}).Reachable ⟨.inl t₀, ht₀⟩ ⟨.inl (vertBag uFin), hanchor⟩ := by
          intro t₀ ht₀
          obtain ⟨u', hu'mem, hu'eq⟩ := ht₀
          have hu'_eq : u' = uFin := Fin.ext (hz'.symm.trans hu'eq).symm
          subst hu'_eq
          obtain ⟨p⟩ := hTD₀.preconnected_fiber uFin ⟨t₀, hu'mem⟩ ⟨vertBag uFin, hvertBag uFin⟩
          let ι : T₀.induce {t | uFin ∈ B₀ t} →g T.induce {t | v ∈ bag t} :=
            { toFun := fun t => ⟨.inl t.1, ⟨uFin, t.2, hz'⟩⟩
              map_rel' := fun hadj => hadj }
          exact ⟨(p.map ι).copy rfl rfl⟩
        have hedge_reach : ∀ (eIdx : Fin (mhsEdges x).length) (m : ℕ)
            (i : Fin ((mhsEdges x)[eIdx.val]'eIdx.isLt).2), i.val = m →
            (hi : v ∈ bag (.inr (.inl ⟨eIdx, i⟩))) →
            (T.induce {t | v ∈ bag t}).Reachable ⟨.inr (.inl ⟨eIdx, i⟩), hi⟩
              ⟨liftNonTri anchor, hanchor⟩ := by
          intro eIdx m
          induction m with
          | zero =>
            intro i hi0 hi
            have huv : u = ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.1 ∨
                u = ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.2 := by
              rw [hv_eq_u] at hi
              exact (orig_mem_edgeBag_iff hx hu eIdx i).mp hi
            have heb : v ∈ bag (.inl (edgeBag eIdx)) := by
              dsimp [bag, mhsNonTriBag]
              rcases huv with heq | heq
              · refine ⟨⟨_, (mhsEdges_props hx eIdx.isLt).1⟩, (hedgeBag eIdx).1, ?_⟩
                rw [hz', heq]
              · refine ⟨⟨_, (mhsEdges_props hx eIdx.isLt).2.1⟩, (hedgeBag eIdx).2, ?_⟩
                rw [hz', heq]
            have hadj : (T.induce {t | v ∈ bag t}).Adj ⟨.inr (.inl ⟨eIdx, i⟩), hi⟩
                ⟨.inl (edgeBag eIdx), heb⟩ := by
              change T.Adj (.inr (.inl ⟨eIdx, i⟩)) (.inl (edgeBag eIdx))
              exact (graftTree_adj_inr_inl T₀ par _ _).mpr (by dsimp [par]; simp [hi0])
            exact hadj.reachable.trans (hbase_reach _ heb)
          | succ m ih =>
            intro i him hi
            have huv : u = ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.1 ∨
                u = ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.2 := by
              rw [hv_eq_u] at hi
              exact (orig_mem_edgeBag_iff hx hu eIdx i).mp hi
            let iPrev : Fin ((mhsEdges x)[eIdx.val]'eIdx.isLt).2 := ⟨i.val - 1, by omega⟩
            have hiprev_mem : v ∈ bag (.inr (.inl ⟨eIdx, iPrev⟩)) := by
              rw [hv_eq_u]
              exact (orig_mem_edgeBag_iff hx hu eIdx iPrev).mpr huv
            have hadj : (T.induce {t | v ∈ bag t}).Adj ⟨.inr (.inl ⟨eIdx, i⟩), hi⟩
                ⟨.inr (.inl ⟨eIdx, iPrev⟩), hiprev_mem⟩ := by
              change T.Adj (.inr (.inl ⟨eIdx, i⟩)) (.inr (.inl ⟨eIdx, iPrev⟩))
              refine (graftTree_adj_inr_inr T₀ par _ _).mpr ⟨fun h => ?_, Or.inl ?_⟩
              · injection h with h'
                have := congrArg (fun y : MhsEdgeNode x => y.2.val) h'
                dsimp [iPrev] at this; omega
              · dsimp [par]; simp [show i.val ≠ 0 by omega, iPrev]
            exact hadj.reachable.trans (ih iPrev (by dsimp [iPrev]; omega) hiprev_mem)
        refine hconn_of_nonTri hv_lt_tri anchor hanchor ?_
        rintro (t₀ | ⟨eIdx, i⟩ | ⟨u', j'⟩) hs
        · exact hbase_reach t₀ hs
        · exact hedge_reach eIdx i.val i rfl hs
        · dsimp [liftNonTri, bag, mhsNonTriBag] at hs
          have hu' : u = u'.1.val := by
            have hjm' : j'.val < mhsDMax x := by have := mhsDw_lt_dMax x u'.1.val; omega
            have := (mhsVPend_range (j := j'.val) u'.1.isLt hjm').1
            have := (mhsVPend_range (j := j'.val) u'.1.isLt hjm').2
            have := mhsVOrig_lt hu
            have h1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
            have h2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
            rcases hs with h | h
            · rw [hz'] at h; exact h
            · rw [hz'] at h; omega
          have hu'Fin : u'.1 = uFin := Fin.ext hu'.symm
          have hadj : (T.induce {t | v ∈ bag t}).Adj ⟨.inr (.inr (.inl ⟨u', j'⟩)), hs⟩
              ⟨liftNonTri anchor, hanchor⟩ := by
            change T.Adj (.inr (.inr (.inl ⟨u', j'⟩))) (.inl (vertBag uFin))
            exact (graftTree_adj_inr_inl T₀ par _ _).mpr (by dsimp [par]; rw [hu'Fin])
          exact hadj.reachable
      · have hz' : v.val = mhsVPend x u j := hv_eq_z.trans hz
        let anchor : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x) :=
          .inr (.inr ⟨⟨⟨u, hu⟩, h4⟩, ⟨j, hj⟩⟩)
        have hanchor : v ∈ bag (liftNonTri anchor) := by
          dsimp [liftNonTri, bag, mhsNonTriBag, anchor]
          right; exact hz'
        refine hconn_of_nonTri hv_lt_tri anchor hanchor ?_
        have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
        have hrg := mhsVPend_range hu hjm
        rintro (t₀ | ⟨eIdx, i⟩ | ⟨u', j'⟩) hs
        · exfalso
          obtain ⟨w, _, hw⟩ := hs
          have := mhsVOrig_lt w.isLt
          have h1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
          have h2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
          rw [hz'] at hw; omega
        · exfalso
          have hpe := mhsEdges_props hx eIdx.isLt
          have hwm := hpe.2.2.2.2.2.1
          have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
          have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
          have hO1 := mhsVOrig_lt hpe.1
          have hO2 := mhsVOrig_lt hpe.2.1
          dsimp [liftNonTri, bag, mhsNonTriBag] at hs
          split_ifs at hs with hi0
          · have h1 := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (by omega : 0 < mhsWMax x)
            have h2 := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (by omega : 0 < mhsWMax x)
            have h3 := mhsVT2_range eIdx.isLt (by omega : 0 < 3) (by omega : 0 < mhsWMax x)
            rcases hs with h | h | h | h | h <;> rw [hz'] at h <;> omega
          · have h1 := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (by omega : i.val - 1 < mhsWMax x)
            have h2 := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (by omega : i.val - 1 < mhsWMax x)
            have h3 := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (i.isLt.trans hwm)
            have h4' := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (i.isLt.trans hwm)
            have h5 := mhsVT2_range eIdx.isLt (by omega : 0 < 3) (i.isLt.trans hwm)
            have h6 := mhsVT2_range eIdx.isLt (by omega : 1 < 3) (by omega : i.val - 1 < mhsWMax x)
            have h7 := mhsVT2_range eIdx.isLt (by omega : 2 < 3) (by omega : i.val - 1 < mhsWMax x)
            rcases hs with h | h | h | h | h | h | h | h | h <;> rw [hz'] at h <;> omega
        · dsimp [liftNonTri, bag, mhsNonTriBag] at hs
          rcases hs with h | h
          · exfalso
            have := mhsVOrig_lt u'.1.isLt
            have h1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
            have h2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
            rw [hz'] at h; omega
          · have hj'm : j'.val < mhsDMax x := by have := mhsDw_lt_dMax x u'.1.val; omega
            rw [hz'] at h
            obtain ⟨hu_eq, hj_eq⟩ := mhsVPend_inj hjm hj'm h
            cases u' with
            | mk u'v hu'4 =>
              have hu'eq : u'v = ⟨u, hu⟩ := Fin.ext hu_eq.symm
              subst hu'eq
              have hj'eq : j' = ⟨j, hj⟩ := Fin.ext hj_eq.symm
              subst hj'eq
              exact Reachable.refl _
      · have hz' : v.val = mhsVT1 x eIdx s i := hv_eq_z.trans hz
        let anchor : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x) :=
          .inr (.inl ⟨⟨eIdx, he⟩, ⟨i, hi⟩⟩)
        have hpe := mhsEdges_props hx he
        have hwm := hpe.2.2.2.2.2.1
        have hrgv := mhsVT1_range he hs (hi.trans hwm)
        have hs01 : s = 0 ∨ s = 1 := by omega
        have hanchor : v ∈ bag (liftNonTri anchor) := by
          dsimp [liftNonTri, bag, mhsNonTriBag, anchor]
          by_cases hi0 : i = 0
          · simp only [hi0]
            rcases hs01 with rfl | rfl
            · right; right; left; rw [hz', hi0]
            · right; right; right; left; rw [hz', hi0]
          · simp only [hi0]
            rcases hs01 with rfl | rfl
            · right; right; right; right; left; exact hz'
            · right; right; right; right; right; left; exact hz'
        refine hconn_of_nonTri hv_lt_tri anchor hanchor ?_
        rintro (t₀ | ⟨e', i'⟩ | ⟨u', j'⟩) hs_mem
        · exfalso
          obtain ⟨w, _, hw⟩ := hs_mem
          have := mhsVOrig_lt w.isLt
          rw [hz'] at hw; omega
        · have hpe' := mhsEdges_props hx e'.isLt
          have hwm' := hpe'.2.2.2.2.2.1
          have hO1 := mhsVOrig_lt hpe'.1
          have hO2 := mhsVOrig_lt hpe'.2.1
          have ht12 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
          have hcases : (e'.val = eIdx ∧ i'.val = i) ∨ (e'.val = eIdx ∧ i'.val = i + 1) := by
            dsimp [liftNonTri, bag, mhsNonTriBag] at hs_mem
            split_ifs at hs_mem with hi'0
            · have h1 := mhsVT1_range e'.isLt (by omega : 0 < 2) (by omega : 0 < mhsWMax x)
              have h2 := mhsVT1_range e'.isLt (by omega : 1 < 2) (by omega : 0 < mhsWMax x)
              have h3 := mhsVT2_range e'.isLt (by omega : 0 < 3) (by omega : 0 < mhsWMax x)
              rcases hs_mem with h | h | h | h | h
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · obtain ⟨heq1, _, heq2⟩ := mhsVT1_inj hs (by omega) (hi.trans hwm)
                  (by omega) (hz'.symm.trans h)
                exact Or.inl ⟨heq1.symm, by omega⟩
              · obtain ⟨heq1, _, heq2⟩ := mhsVT1_inj hs (by omega) (hi.trans hwm)
                  (by omega) (hz'.symm.trans h)
                exact Or.inl ⟨heq1.symm, by omega⟩
              · exfalso; rw [hz'] at h; omega
            · have h3 := mhsVT1_range e'.isLt (by omega : 0 < 2) (i'.isLt.trans hwm')
              have h4' := mhsVT1_range e'.isLt (by omega : 1 < 2) (i'.isLt.trans hwm')
              have h5 := mhsVT2_range e'.isLt (by omega : 0 < 3) (i'.isLt.trans hwm')
              have h6 := mhsVT2_range e'.isLt (by omega : 1 < 3) (by omega : i'.val - 1 < mhsWMax x)
              have h7 := mhsVT2_range e'.isLt (by omega : 2 < 3) (by omega : i'.val - 1 < mhsWMax x)
              rcases hs_mem with h | h | h | h | h | h | h | h | h
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · obtain ⟨heq1, _, heq2⟩ := mhsVT1_inj hs (by omega) (hi.trans hwm)
                  (by omega) (hz'.symm.trans h)
                exact Or.inr ⟨heq1.symm, by omega⟩
              · obtain ⟨heq1, _, heq2⟩ := mhsVT1_inj hs (by omega) (hi.trans hwm)
                  (by omega) (hz'.symm.trans h)
                exact Or.inr ⟨heq1.symm, by omega⟩
              · obtain ⟨heq1, _, heq2⟩ := mhsVT1_inj hs (by omega) (hi.trans hwm)
                  (i'.isLt.trans hwm') (hz'.symm.trans h)
                exact Or.inl ⟨heq1.symm, heq2.symm⟩
              · obtain ⟨heq1, _, heq2⟩ := mhsVT1_inj hs (by omega) (hi.trans hwm)
                  (i'.isLt.trans hwm') (hz'.symm.trans h)
                exact Or.inl ⟨heq1.symm, heq2.symm⟩
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
          rcases hcases with ⟨he_eq, hi_eq⟩ | ⟨he_eq, hi_eq⟩
          · have he_fin : e' = ⟨eIdx, he⟩ := Fin.ext he_eq
            subst he_fin
            have hi_fin : i' = ⟨i, hi⟩ := Fin.ext hi_eq
            subst hi_fin
            exact Reachable.refl _
          · have he_fin : e' = ⟨eIdx, he⟩ := Fin.ext he_eq
            have hadj : (T.induce {t | v ∈ bag t}).Adj ⟨.inr (.inl ⟨e', i'⟩), hs_mem⟩
                ⟨liftNonTri anchor, hanchor⟩ := by
              change T.Adj (.inr (.inl ⟨e', i'⟩)) (.inr (.inl ⟨⟨eIdx, he⟩, ⟨i, hi⟩⟩))
              refine (graftTree_adj_inr_inr T₀ par _ _).mpr ⟨fun h => ?_, Or.inl ?_⟩
              · injection h with h'
                have := congrArg (fun y : MhsEdgeNode x => y.2.val) h'
                dsimp at this; omega
              · dsimp [par]
                simp only [show i'.val ≠ 0 by omega]
                subst he_fin
                exact congrArg
                  (fun k : Fin ((mhsEdges x)[eIdx]'he).2 =>
                    (Sum.inr (Sum.inl ⟨⟨eIdx, he⟩, k⟩) : Fin n ⊕ MhsGraft x))
                  (Fin.ext (by dsimp; omega))
            exact hadj.reachable
        · exfalso
          dsimp [liftNonTri, bag, mhsNonTriBag] at hs_mem
          have := mhsVOrig_lt u'.1.isLt
          have hjm : j'.val < mhsDMax x := by have := mhsDw_lt_dMax x u'.1.val; omega
          have := (mhsVPend_range (j := j'.val) u'.1.isLt hjm).1
          have := (mhsVPend_range (j := j'.val) u'.1.isLt hjm).2
          have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
          rcases hs_mem with h | h <;> rw [hz'] at h <;> omega
      · have hz' : v.val = mhsVT2 x eIdx kind i := hv_eq_z.trans hz
        have hpe := mhsEdges_props hx he
        have hwm := hpe.2.2.2.2.2.1
        let iA := if kind = 0 then i else i + 1
        have hiA : iA < ((mhsEdges x)[eIdx]'he).2 := by
          dsimp [iA]; split_ifs with h0
          · exact hk0 h0
          · exact hk1 h0
        have hi_wm : i < mhsWMax x := by
          dsimp [iA] at hiA; split_ifs at hiA <;> omega
        have hrgv := mhsVT2_range he hk hi_wm
        let anchor : Fin n ⊕ (MhsEdgeNode x ⊕ MhsPendNode x) :=
          .inr (.inl ⟨⟨eIdx, he⟩, ⟨iA, hiA⟩⟩)
        have hanchor : v ∈ bag (liftNonTri anchor) := by
          dsimp [liftNonTri, bag, mhsNonTriBag, anchor]
          by_cases hkd0 : kind = 0
          · have hiA_eq : iA = i := by simp [iA, hkd0]
            by_cases hi0 : iA = 0
            · simp only [hi0]
              right; right; right; right; rw [hz', hkd0, ← hiA_eq, hi0]
            · simp only [hi0]
              right; right; right; right; right; right; left; rw [hz', hkd0, hiA_eq]
          · have hiA_eq : iA = i + 1 := by simp [iA, hkd0]
            have hne0 : iA ≠ 0 := by omega
            simp only [hne0]
            have hi'_eq : iA - 1 = i := by omega
            have hkd12 : kind = 1 ∨ kind = 2 := by omega
            rcases hkd12 with rfl | rfl
            · right; right; right; right; right; right; right; left; rw [hz', hi'_eq]
            · right; right; right; right; right; right; right; right; rw [hz', hi'_eq]
        refine hconn_of_nonTri hv_lt_tri anchor hanchor ?_
        rintro (t₀ | ⟨e', i'⟩ | ⟨u', j'⟩) hs_mem
        · exfalso
          obtain ⟨w, _, hw⟩ := hs_mem
          have := mhsVOrig_lt w.isLt
          have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
          rw [hz'] at hw; omega
        · have hpe' := mhsEdges_props hx e'.isLt
          have hwm' := hpe'.2.2.2.2.2.1
          have hO1 := mhsVOrig_lt hpe'.1
          have hO2 := mhsVOrig_lt hpe'.2.1
          have ht12 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
          have heq_node : e'.val = eIdx ∧ i'.val = iA := by
            dsimp [liftNonTri, bag, mhsNonTriBag] at hs_mem
            split_ifs at hs_mem with hi'0
            · have h1 := mhsVT1_range e'.isLt (by omega : 0 < 2) (by omega : 0 < mhsWMax x)
              have h2 := mhsVT1_range e'.isLt (by omega : 1 < 2) (by omega : 0 < mhsWMax x)
              rcases hs_mem with h | h | h | h | h
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · obtain ⟨heq1, hkd_eq, heq2⟩ := mhsVT2_inj hk (by omega) hi_wm
                  (by omega) (hz'.symm.trans h)
                have hkd0 : kind = 0 := hkd_eq
                have hiA_eq : iA = i := by simp [iA, hkd0]
                exact ⟨heq1.symm, by omega⟩
            · have h1 := mhsVT1_range e'.isLt (by omega : 0 < 2) (by omega : i'.val - 1 < mhsWMax x)
              have h2 := mhsVT1_range e'.isLt (by omega : 1 < 2) (by omega : i'.val - 1 < mhsWMax x)
              have h3 := mhsVT1_range e'.isLt (by omega : 0 < 2) (i'.isLt.trans hwm')
              have h4' := mhsVT1_range e'.isLt (by omega : 1 < 2) (i'.isLt.trans hwm')
              rcases hs_mem with h | h | h | h | h | h | h | h | h
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · exfalso; rw [hz'] at h; omega
              · obtain ⟨heq1, hkd_eq, heq2⟩ := mhsVT2_inj hk (by omega) hi_wm
                  (i'.isLt.trans hwm') (hz'.symm.trans h)
                have hkd0 : kind = 0 := hkd_eq
                have hiA_eq : iA = i := by simp [iA, hkd0]
                exact ⟨heq1.symm, by omega⟩
              · obtain ⟨heq1, hkd_eq, heq2⟩ := mhsVT2_inj hk (by omega) hi_wm
                  (by omega) (hz'.symm.trans h)
                have hkd0 : kind ≠ 0 := by omega
                have hiA_eq : iA = i + 1 := by simp [iA, hkd0]
                exact ⟨heq1.symm, by omega⟩
              · obtain ⟨heq1, hkd_eq, heq2⟩ := mhsVT2_inj hk (by omega) hi_wm
                  (by omega) (hz'.symm.trans h)
                have hkd0 : kind ≠ 0 := by omega
                have hiA_eq : iA = i + 1 := by simp [iA, hkd0]
                exact ⟨heq1.symm, by omega⟩
          have he_fin : e' = ⟨eIdx, he⟩ := Fin.ext heq_node.1
          subst he_fin
          have hi_fin : i' = ⟨iA, hiA⟩ := Fin.ext heq_node.2
          subst hi_fin
          exact Reachable.refl _
        · exfalso
          dsimp [liftNonTri, bag, mhsNonTriBag] at hs_mem
          have := mhsVOrig_lt u'.1.isLt
          have hjm : j'.val < mhsDMax x := by have := mhsDw_lt_dMax x u'.1.val; omega
          have := (mhsVPend_range (j := j'.val) u'.1.isLt hjm).1
          have := (mhsVPend_range (j := j'.val) u'.1.isLt hjm).2
          have ht12 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
          have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
          have := hrgv.1
          have := hrgv.2
          rcases hs_mem with h | h <;> rw [hz'] at h <;> omega
    · have htc := (mhsCoreWithTris_props hx hzc).2.1
      have hcz := (mhsCoreWithTris_props hx hzc).1
      have hrgv := mhsVTri_range (z := z) (ht.trans htc)
      have hv_ge : mhsOffTri x ≤ v.val := by rcases htri with h | h | h <;> omega
      have hnon_base : ∀ t₀, v ∉ bag (.inl t₀) := by
        rintro t₀ ⟨u, _, hw⟩
        have := mhsVOrig_lt u.isLt
        have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
        have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
        have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
        omega
      have hnon_edge : ∀ e : MhsEdgeNode x, v ∉ bag (.inr (.inl e)) := by
        rintro ⟨eIdx, i⟩ hs_mem
        have hpe := mhsEdges_props hx eIdx.isLt
        have hwm := hpe.2.2.2.2.2.1
        have hO1 := mhsVOrig_lt hpe.1
        have hO2 := mhsVOrig_lt hpe.2.1
        have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
        have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
        have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
        dsimp [bag, mhsNonTriBag] at hs_mem
        split_ifs at hs_mem with hi0
        · have h1 := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (by omega : 0 < mhsWMax x)
          have h2 := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (by omega : 0 < mhsWMax x)
          have h3 := mhsVT2_range eIdx.isLt (by omega : 0 < 3) (by omega : 0 < mhsWMax x)
          rcases hs_mem with h | h | h | h | h <;> omega
        · have h1 := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (by omega : i.val - 1 < mhsWMax x)
          have h2 := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (by omega : i.val - 1 < mhsWMax x)
          have h3 := mhsVT1_range eIdx.isLt (by omega : 0 < 2) (i.isLt.trans hwm)
          have h4' := mhsVT1_range eIdx.isLt (by omega : 1 < 2) (i.isLt.trans hwm)
          have h5 := mhsVT2_range eIdx.isLt (by omega : 0 < 3) (i.isLt.trans hwm)
          have h6 := mhsVT2_range eIdx.isLt (by omega : 1 < 3) (by omega : i.val - 1 < mhsWMax x)
          have h7 := mhsVT2_range eIdx.isLt (by omega : 2 < 3) (by omega : i.val - 1 < mhsWMax x)
          rcases hs_mem with h | h | h | h | h | h | h | h | h <;> omega
      have hnon_pend : ∀ p : MhsPendNode x, v ∉ bag (.inr (.inr (.inl p))) := by
        rintro ⟨u, j⟩ hs_mem
        have h1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
        have h2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
        have h3 : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
        have hjm : j.val < mhsDMax x := by have := mhsDw_lt_dMax x u.1.val; omega
        have := mhsVPend_range u.1.isLt hjm
        have := mhsVOrig_lt u.1.isLt
        dsimp [bag, mhsNonTriBag] at hs_mem
        rcases hs_mem with h | h <;> omega
      have huniq_tri : ∀ tr : MhsTriNode x, v ∈ bag (.inr (.inr (.inr tr))) →
          tr = ⟨⟨(z, tc), hzc⟩, ⟨tIdx, ht⟩⟩ := by
        rintro ⟨⟨⟨z', tc'⟩, hzc'⟩, ⟨t', ht'⟩⟩ hs_mem
        have htc' := (mhsCoreWithTris_props hx hzc').2.1
        have hcz' := (mhsCoreWithTris_props hx hzc').1
        dsimp [bag] at hs_mem
        have hzt : z' = z ∧ t' = tIdx :=
          tri_pair_eq_of_mem x htc htc' ht ht' hv_ge (Or.inr htri) hcz hs_mem hcz'
        obtain ⟨rfl, rfl⟩ := hzt
        have htc_eq : tc' = tc := mhsCore_unique_tc hx hzc' hzc
        subst htc_eq
        rfl
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      have huniq : ∀ s (hs : v ∈ bag s), s = .inr (.inr (.inr ⟨⟨(z, tc), hzc⟩, ⟨tIdx, ht⟩⟩)) := by
        rintro (t₀ | e | p | tr) hs
        · exact absurd hs (hnon_base t₀)
        · exact absurd hs (hnon_edge e)
        · exact absurd hs (hnon_pend p)
        · exact congrArg (fun tr => Sum.inr (Sum.inr (Sum.inr tr))) (huniq_tri tr hs)
      have heq : s₁ = s₂ := (huniq s₁ hs₁).trans (huniq s₂ hs₂).symm
      subst heq
      exact Reachable.refl _
  have hTD : (mmoToMHSMain x).toSimpleGraph.IsTreeDecomposition T bag :=
    ⟨hT_tree, hcover, hedge, hfiber⟩
  have hwidth : (mmoToMHSMain x).toSimpleGraph.IsTreeDecompositionOfWidthLe T bag (tw + 8) := by
    refine ⟨hTD, fun t => ⟨Set.toFinite _, ?_⟩⟩
    rcases t with t₀ | (⟨eIdx, i⟩ | ⟨u, j⟩ | ⟨zc, tIdx⟩)
    · let f : {v : MhsVert x // v ∈ bag (.inl t₀)} →
          {u : Fin x.graph.distinctVertices.length // u ∈ B₀ t₀} := fun v =>
        let u := Classical.choose v.2
        have hu := Classical.choose_spec v.2
        ⟨u, hu.1⟩
      have hinj : Function.Injective f := fun a b hab => by
        have ha := (Classical.choose_spec a.2).2
        have hb := (Classical.choose_spec b.2).2
        have heq_u : Classical.choose a.2 = Classical.choose b.2 := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext
          (ha.trans (congrArg (fun u : Fin _ => mhsVOrig u.val) heq_u) |>.trans hb.symm))
      have hle := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
      exact hle.trans ((hbags₀ t₀).2.trans (by omega))
    · dsimp [bag, mhsNonTriBag]
      split_ifs with hi0
      · let ls : List ℕ :=
          [mhsVOrig ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.1,
           mhsVOrig ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.2,
           mhsVT1 x eIdx.val 0 0, mhsVT1 x eIdx.val 1 0, mhsVT2 x eIdx.val 0 0]
        have hsub :
            {v : MhsVert x | v.val = mhsVOrig ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.1 ∨
              v.val = mhsVOrig ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.2 ∨
              v.val = mhsVT1 x eIdx.val 0 0 ∨ v.val = mhsVT1 x eIdx.val 1 0 ∨
              v.val = mhsVT2 x eIdx.val 0 0} ⊆ {v : MhsVert x | v.val ∈ ls} := by
          intro v hv; simp [ls, hv]
        have hle := natCard_mem_list_le (fun v : MhsVert x => v.val) (fun _ _ h => Subtype.ext h) ls
        have hlen5 : ls.length = 5 := rfl
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (by rw [Set.ncard_def]; exact hle.trans (by omega))
      · let ls : List ℕ :=
          [mhsVOrig ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.1,
           mhsVOrig ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.2,
           mhsVT1 x eIdx.val 0 (i.val - 1), mhsVT1 x eIdx.val 1 (i.val - 1),
           mhsVT1 x eIdx.val 0 i.val, mhsVT1 x eIdx.val 1 i.val, mhsVT2 x eIdx.val 0 i.val,
           mhsVT2 x eIdx.val 1 (i.val - 1), mhsVT2 x eIdx.val 2 (i.val - 1)]
        have hsub :
            {v : MhsVert x | v.val = mhsVOrig ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.1 ∨
              v.val = mhsVOrig ((mhsEdges x)[eIdx.val]'eIdx.isLt).1.2 ∨
              v.val = mhsVT1 x eIdx.val 0 (i.val - 1) ∨ v.val = mhsVT1 x eIdx.val 1 (i.val - 1) ∨
              v.val = mhsVT1 x eIdx.val 0 i.val ∨ v.val = mhsVT1 x eIdx.val 1 i.val ∨
              v.val = mhsVT2 x eIdx.val 0 i.val ∨ v.val = mhsVT2 x eIdx.val 1 (i.val - 1) ∨
              v.val = mhsVT2 x eIdx.val 2 (i.val - 1)} ⊆ {v : MhsVert x | v.val ∈ ls} := by
          intro v hv; simp [ls, hv]
        have hle := natCard_mem_list_le (fun v : MhsVert x => v.val) (fun _ _ h => Subtype.ext h) ls
        have hlen9 : ls.length = 9 := rfl
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (by rw [Set.ncard_def]; exact hle.trans (by omega))
    · dsimp [bag, mhsNonTriBag]
      let ls : List ℕ := [mhsVOrig u.1.val, mhsVPend x u.1.val j.val]
      have hset : {v : MhsVert x | v.val = mhsVOrig u.1.val ∨ v.val = mhsVPend x u.1.val j.val} =
          {v : MhsVert x | v.val ∈ ls} := by
        ext v
        simp only [Set.mem_ofPred_eq, ls, List.mem_cons, List.not_mem_nil, or_false]
      rw [hset]
      have hle := natCard_mem_list_le (fun v : MhsVert x => v.val) (fun _ _ h => Subtype.ext h) ls
      have hlen2 : ls.length = 2 := rfl
      exact hle.trans (by omega)
    · dsimp [bag]
      let ls : List ℕ :=
        [zc.1.1, mhsVTriA x zc.1.1 tIdx.val, mhsVTriB x zc.1.1 tIdx.val,
         mhsVTriC x zc.1.1 tIdx.val]
      have hset : {v : MhsVert x | v.val = zc.1.1 ∨ v.val = mhsVTriA x zc.1.1 tIdx.val ∨
          v.val = mhsVTriB x zc.1.1 tIdx.val ∨ v.val = mhsVTriC x zc.1.1 tIdx.val} =
          {v : MhsVert x | v.val ∈ ls} := by
        ext v
        simp only [Set.mem_ofPred_eq, ls, List.mem_cons, List.not_mem_nil, or_false]
      rw [hset]
      have hle := natCard_mem_list_le (fun v : MhsVert x => v.val) (fun _ _ h => Subtype.ext h) ls
      have hlen4 : ls.length = 4 := rfl
      exact hle.trans (by omega)
  exact treewidth_le_iff.mpr (HasTreewidthLe.of_finite hwidth)

/-- Treewidth upper bound for `mmoToMHS x`: at most `x.toSimpleGraph.treewidth + 8`. -/
theorem mmoToMHS_treewidth_le (x : MinMaxOutdegreeInstance) :
    (mmoToMHS x).toSimpleGraph.treewidth ≤ x.toSimpleGraph.treewidth + 8 := by
  by_cases hv : validMMOBool x = true
  · have heq : mmoToMHS x = mmoToMHSMain x := by
      simp only [mmoToMHS_def, hv, ↓reduceIte]
    have htw : (mmoToMHS x).toSimpleGraph.treewidth =
        (mmoToMHSMain x).toSimpleGraph.treewidth :=
      congrArg (fun inst : MajorityHarmlessSetInstance => inst.toSimpleGraph.treewidth) heq
    rw [htw]
    exact mmoToMHSMain_treewidth_le ((validMMOBool_eq_true_iff x).mp hv)
  · have heq : mmoToMHS x = mhsNoInstance := by
      simp only [mmoToMHS_def, hv, Bool.false_eq_true, ↓reduceIte]
    have htw : (mmoToMHS x).toSimpleGraph.treewidth =
        mhsNoInstance.toSimpleGraph.treewidth :=
      congrArg (fun inst : MajorityHarmlessSetInstance => inst.toSimpleGraph.treewidth) heq
    rw [htw]
    exact mhsNoInstance_treewidth_le.trans (by omega)

end TreewidthBound

end Papers.arxiv_2111_06267

