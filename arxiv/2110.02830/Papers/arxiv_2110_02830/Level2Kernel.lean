module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02830.Complexity
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.BussKernel
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Level-2 Hypercube MSA: FPT Algorithm and Quadratic Kernelization

This module formalizes Claim `claim:1:2:m-1:hardness` (`main.tex:217-220, 640-650`) of
Mahapatra, Narayanan, and Narayanaswamy (arXiv:2110.02830): when `0^m ∈ R` and all non-root
terminals lie at level `2`, the Minimum Steiner Arborescence problem parameterized by the number
of Steiner nodes `p` admits both an `FPT` algorithm and a quadratic kernel via reduction to
`VertexCover` and Buss's kernelization.

## Main definitions

* `isLevel2InstanceBool`: executable polynomial-time predicate for valid level-2 MSA instances.
* `level2ToVC`: polynomial-time reduction from `Level2MSADecision` to `VertexCover`.
* `level2Kernel`: polynomial-time quadratic kernelization for `Level2MSADecision` parameterized by
  `p`.

## Main results

* `level2ToVC_mem_iff`: exact correctness of the reduction to `VertexCover`.
* `level2MSA_mem_FPT`: `Level2MSADecision ∈ FPT encMSAInstance (fun x ↦ x.budget)`.
* `level2Kernel_dim_le`, `level2Kernel_terminals_le`: quadratic dimension `≤ p(p + 2) + 2` and
  terminal-count `≤ p^2 + 2` bounds of `level2Kernel`.
* `isKernelization_level2Kernel`, `level2MSA_hasPolyKernel`: `Level2MSADecision` admits a
  polynomial kernel in `p`.
-/

public section

namespace Papers.arxiv_2110_02830

open Cslib.Complexity Turing.MultiTapeTM

private theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Executable check that `x` is a well-formed level-2 MSA instance (`0^m ∈ R` and all non-root
terminals have level `2`). -/
@[expose] def isLevel2InstanceBool (x : MSAInstance) : Bool :=
  msaWellFormedBool x &&
    x.terminals.any (fun t ↦ decide (t = zeroBitList x.dim)) &&
    x.terminals.all (fun t ↦ decide (t = zeroBitList x.dim) || decide (bitListLevel t = 2))

theorem isLevel2InstanceBool_eq_true_iff (x : MSAInstance) :
    isLevel2InstanceBool x = true ↔
      (∀ t ∈ x.terminals, t.length = x.dim) ∧
      zeroVertex x.dim ∈ toTerminalFinset x ∧
      ∀ t ∈ toTerminalFinset x, t ≠ zeroVertex x.dim → level t = 2 := by
  simp only [isLevel2InstanceBool, Bool.and_eq_true, msaWellFormedBool_eq_true_iff,
    List.any_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨hwf, ⟨z, hz, rfl⟩⟩, hlev⟩
    refine ⟨hwf, ?_, ?_⟩
    · rw [← toQVertex_zeroBitList x.dim]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
    · intro t ht hne
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      rcases hlev bs hbs with rfl | hl
      · exact absurd (toQVertex_zeroBitList x.dim) hne
      · rwa [← bitListLevel_eq_level (hwf bs hbs)]
  · rintro ⟨hwf, h0, hlev⟩
    refine ⟨⟨hwf, ?_⟩, ?_⟩
    · obtain ⟨bs, hbs, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h0)
      refine ⟨bs, hbs, ?_⟩
      rw [← toBitList_toQVertex (hwf bs hbs), heq]
      exact toBitList_zeroVertex x.dim
    · intro bs hbs
      by_cases h0bs : toQVertex x.dim bs = zeroVertex x.dim
      · left
        rw [← toBitList_toQVertex (hwf bs hbs), h0bs]
        exact toBitList_zeroVertex x.dim
      · right
        rw [bitListLevel_eq_level (hwf bs hbs)]
        exact hlev _ (List.mem_toFinset.mpr (List.mem_map_of_mem hbs)) h0bs

/-- Polynomial-time reduction from `Level2MSADecision` to `VertexCover` (`main.tex:644-646`):
maps a valid level-2 instance `⟨m, R, p⟩` to `⟨G([m], E), min m p⟩`, and invalid instances to
`VertexCover.Buss.noInstance`. -/
@[expose] def level2ToVC (x : MSAInstance) : VertexCoverInstance :=
  if isLevel2InstanceBool x then
    let edges := (List.range x.dim).flatMap fun i ↦
      ((List.range x.dim).filter fun j ↦
        decide (i < j) && x.terminals.any (fun t ↦ t.getD i false && t.getD j false)).map
        fun j ↦ (i, j)
    ⟨⟨List.range x.dim, edges⟩, min x.dim x.budget⟩
  else
    VertexCover.Buss.noInstance

/-- Correctness of the reduction `level2ToVC` (`main.tex:644-650`). -/
theorem level2ToVC_mem_iff (x : MSAInstance) :
    level2ToVC x ∈ VertexCover ↔ x ∈ Level2MSADecision := by
  unfold level2ToVC
  cases h : isLevel2InstanceBool x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false VertexCover.Buss.noInstance_notMem fun hx ↦ ?_
    obtain ⟨h1, h2, h3, _⟩ := mem_Level2MSADecision_iff.mp hx
    have htrue : isLevel2InstanceBool x = true :=
      (isLevel2InstanceBool_eq_true_iff x).mpr ⟨h1, h2, h3⟩
    exact Bool.noConfusion (h.symm.trans htrue)
  · simp only [↓reduceIte]
    obtain ⟨hwf, h0, hlev2⟩ := (isLevel2InstanceBool_eq_true_iff x).mp h
    rw [mem_Level2MSADecision_iff, and_iff_right hwf, and_iff_right h0, and_iff_right hlev2,
      level2_optSteinerNodes_le_iff_exists_vc h0 hlev2 x.budget,
      mem_VertexCover_iff_exists_card_le]
    let edges := (List.range x.dim).flatMap fun i ↦
      ((List.range x.dim).filter fun j ↦
        decide (i < j) && x.terminals.any (fun t ↦ t.getD i false && t.getD j false)).map
        fun j ↦ (i, j)
    let G : Graph := ⟨List.range x.dim, edges⟩
    have hVcard : G.vertices.toFinset.card = x.dim := by
      simp [G, List.toFinset_card_of_nodup List.nodup_range]
    have hcap_le : min x.dim x.budget ≤ G.vertices.toFinset.card := by
      rw [hVcard]; exact Nat.min_le_left _ _
    rw [and_iff_right hcap_le]
    have hadj_iff : ∀ u v : Fin x.dim,
        G.toSimpleGraph.Adj u.val v.val ↔ (level2Graph (toTerminalFinset x)).Adj u v := by
      intro u v
      rw [Graph.toSimpleGraph_adj]
      have hmem_e : ∀ a b : ℕ, (a, b) ∈ edges ↔
          a < x.dim ∧ b < x.dim ∧ a < b ∧
            ∃ t ∈ x.terminals, t.getD a false = true ∧ t.getD b false = true := by
        intro a b
        simp only [edges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Prod.mk.injEq]
        constructor
        · rintro ⟨i, hi, j, ⟨hj, hij, ht⟩, rfl, rfl⟩; exact ⟨hi, hj, hij, ht⟩
        · rintro ⟨ha, hb, hab, ht⟩; exact ⟨a, ha, b, ⟨hb, hab, ht⟩, rfl, rfl⟩
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · obtain ⟨_, _, _, t, ht, htu, htv⟩ := (hmem_e u.val v.val).mp h1
          exact ⟨fun h ↦ hne (congrArg Fin.val h), toQVertex x.dim t,
            List.mem_toFinset.mpr (List.mem_map_of_mem ht), htu, htv⟩
        · obtain ⟨_, _, _, t, ht, htv, htu⟩ := (hmem_e v.val u.val).mp h2
          exact ⟨fun h ↦ hne (congrArg Fin.val h), toQVertex x.dim t,
            List.mem_toFinset.mpr (List.mem_map_of_mem ht), htu, htv⟩
      · rintro ⟨hne, t, htR, htu, htv⟩
        obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp htR)
        have hne_val : u.val ≠ v.val := fun heq ↦ hne (Fin.ext heq)
        refine ⟨hne_val, ?_⟩
        by_cases hlt : u.val < v.val
        · exact Or.inl ((hmem_e u.val v.val).mpr ⟨u.isLt, v.isLt, hlt, bs, hbs, htu, htv⟩)
        · exact Or.inr ((hmem_e v.val u.val).mpr ⟨v.isLt, u.isLt, by omega, bs, hbs, htv, htu⟩)
    constructor
    · rintro ⟨S, hSV, hScov, hScard⟩
      let VC : Finset (Fin x.dim) := Finset.univ.filter fun c : Fin x.dim ↦ c.val ∈ S
      have hVC_card : VC.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
        · intro c hc; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
        · intro a _ b _ h; exact Fin.ext h
      refine ⟨VC, ?_, hVC_card.trans (hScard.trans (Nat.min_le_right _ _))⟩
      intro u v huv
      rcases hScov u.val (List.mem_range.mpr u.isLt) v.val (List.mem_range.mpr v.isLt)
          ((hadj_iff u v).mpr huv) with hu | hv
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    · rintro ⟨VC, hVC, hcard⟩
      let S : Finset ℕ := VC.image Fin.val
      have hS_le : S.card ≤ min x.dim x.budget := by
        refine le_min ?_ (Finset.card_image_le.trans hcard)
        calc S.card ≤ VC.card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin x.dim)).card := Finset.card_le_univ VC
          _ = x.dim := by simp
      refine ⟨S, ?_, ?_, hS_le⟩
      · intro v hv
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_range.mpr c.isLt
      · intro u hu v hv hadj
        have hu' : u < x.dim := List.mem_range.mp hu
        have hv' : v < x.dim := List.mem_range.mp hv
        rcases hVC ((hadj_iff ⟨u, hu'⟩ ⟨v, hv'⟩).mp hadj) with h1 | h2
        · exact Or.inl (Finset.mem_image.mpr ⟨⟨u, hu'⟩, h1, rfl⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨⟨v, hv'⟩, h2, rfl⟩)

/-- `level2ToVC` never increases the parameter (`(level2ToVC x).k ≤ x.budget + 1`, and
`≤ x.budget` on valid instances). -/
theorem level2ToVC_k_le (x : MSAInstance) : (level2ToVC x).k ≤ x.budget + 1 := by
  unfold level2ToVC
  split_ifs
  · dsimp only; exact (Nat.min_le_right _ _).trans (Nat.le_succ _)
  · simp [VertexCover.Buss.noInstance]

open ComputableInPolyTime in
/-- `isLevel2InstanceBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isLevel2InstanceBool :
    ComputableInPolyTime isLevel2InstanceBool encMSAInstance encBool := by
  polytime [isLevel2InstanceBool]

open ComputableInPolyTime in
/-- `level2ToVC` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_level2ToVC :
    ComputableInPolyTime level2ToVC encMSAInstance encVertexCoverInstance := by
  unfold level2ToVC
  have hyes : ComputableInPolyTime
      (fun x : MSAInstance ↦
        (⟨⟨List.range x.dim,
          (List.range x.dim).flatMap fun i ↦
            ((List.range x.dim).filter fun j ↦
              decide (i < j) && x.terminals.any (fun t ↦ t.getD i false && t.getD j false)).map
              fun j ↦ (i, j)⟩,
          min x.dim x.budget⟩ : VertexCoverInstance))
      encMSAInstance encVertexCoverInstance := by
    have hV : ComputableInPolyTime (fun x : MSAInstance ↦ List.range x.dim)
        encMSAInstance (encList encNat) := by
      simpa only [Function.comp_def, List.map_id'] using
        (map unary_to_binary).comp (range.comp computableInPolyTime_msaDim)
    have hE : ComputableInPolyTime
        (fun x : MSAInstance ↦
          (List.range x.dim).flatMap fun i ↦
            ((List.range x.dim).filter fun j ↦
              decide (i < j) && x.terminals.any (fun t ↦ t.getD i false && t.getD j false)).map
              fun j ↦ (i, j))
        encMSAInstance (encList (encPair encNat encNat)) := by
      polytime
    have hG : ComputableInPolyTime
        (fun x : MSAInstance ↦
          (⟨List.range x.dim,
            (List.range x.dim).flatMap fun i ↦
              ((List.range x.dim).filter fun j ↦
                decide (i < j) && x.terminals.any (fun t ↦ t.getD i false && t.getD j false)).map
                fun j ↦ (i, j)⟩ : Graph))
        encMSAInstance encGraph := encGraph_mk_polyTime hV hE
    have hk : ComputableInPolyTime (fun x : MSAInstance ↦ min x.dim x.budget)
        encMSAInstance encNat :=
      unary_to_binary.comp
        (binary_min_unary' computableInPolyTime_msaDim computableInPolyTime_msaBudget)
    exact encVertexCoverInstance_mk_polyTime hG hk
  exact ite' computableInPolyTime_isLevel2InstanceBool hyes (const VertexCover.Buss.noInstance)

/-- **Claim (`claim:1:2:m-1:hardness`, FPT part, `main.tex:217-220, 640-650`)**: When all
non-root terminals are at level `2`, the MSA problem is in `FPT` parameterized by the number of
Steiner nodes `p`. -/
theorem level2MSA_mem_FPT :
    Level2MSADecision ∈ FPT encMSAInstance (fun x ↦ x.budget) :=
  (FPTReducible.of_computableInPolyTime computableInPolyTime_level2ToVC
    (h := fun p ↦ p + 1) level2ToVC_k_le (fun x ↦ (level2ToVC_mem_iff x).symm)).mem_FPT
    VertexCover_mem_FPT

/-- Convert a `VertexCoverInstance` `z` back to its level-2 MSA instance
`⟨|V(z)|, {0^{|V|}} ∪ {x(e) | e ∈ E(z)}, z.k⟩`. -/
@[expose] def vcBackToLevel2 (z : VertexCoverInstance) : MSAInstance :=
  let n := z.graph.distinctVertices.length
  let es := graphUndirEdges z.graph
  ⟨n, zeroBitList n :: es.map (pairBitList n), z.k⟩

/-- Quadratic kernelization for `Level2MSADecision`: reduces `x` via `level2ToVC` and Buss's
kernel, checks that the reduced graph has at most `y.k ^ 2` undirected edges (since every low
vertex has degree at most `y.k`), and maps back to a level-2 MSA instance. -/
@[expose] def level2Kernel (x : MSAInstance) : MSAInstance :=
  if isLevel2InstanceBool x then
    let y := level2ToVC x
    let z := VertexCover.bussKernel y
    if VertexCover.Buss.accept y then
      if decide ((graphUndirEdges z.graph).length ≤ y.k * y.k) then
        vcBackToLevel2 z
      else
        level2NoInstance
    else
      level2NoInstance
  else
    level2NoInstance

/-- Any graph whose declared vertices all have degree at most `d` and which admits a vertex cover
of size at most `k` has at most `k * d` undirected edges. -/
private theorem length_graphUndirEdges_le_of_vc {G : Graph} {k d : ℕ}
    (hdeg : ∀ v ∈ G.vertices, VertexCover.Buss.degree G v ≤ d)
    (hvc : ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card ≤ k) :
    (graphUndirEdges G).length ≤ k * d := by
  classical
  obtain ⟨S, hSV, hScov, hScard⟩ := hvc
  let V := G.distinctVertices
  let E_set : Finset (ℕ × ℕ) := (graphUndirEdges G).toFinset
  have hE_card : (graphUndirEdges G).length = E_set.card :=
    (List.toFinset_card_of_nodup (nodup_graphUndirEdges G)).symm
  let inc (v : ℕ) : Finset ℕ := (V.filter (G.adjBool v)).toFinset
  have hinc_card : ∀ v ∈ S, (inc v).card ≤ d := by
    intro v hv
    have hnd := (Graph.nodup_distinctVertices G).filter (G.adjBool v)
    dsimp only [inc]
    rw [List.toFinset_card_of_nodup hnd, ← List.countP_eq_length_filter]
    exact hdeg v (hSV v hv)
  let pairs : Finset (ℕ × ℕ) := S.biUnion fun v ↦ (inc v).image fun w ↦ (v, w)
  have hpairs_card : pairs.card ≤ k * d := by
    calc pairs.card ≤ ∑ v ∈ S, ((inc v).image fun w ↦ (v, w)).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ S, (inc v).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _v ∈ S, d := Finset.sum_le_sum hinc_card
      _ = S.card * d := by simp
      _ ≤ k * d := Nat.mul_le_mul_right d hScard
  have hmem_pair : ∀ e ∈ E_set, ∃ p ∈ pairs,
      (p.1 = V.getD e.1 0 ∧ p.2 = V.getD e.2 0) ∨ (p.1 = V.getD e.2 0 ∧ p.2 = V.getD e.1 0) := by
    intro e he
    obtain ⟨hi, hj, _, hadj⟩ := mem_graphUndirEdges_iff.mp (List.mem_toFinset.mp he)
    have h1V : V.getD e.1 0 ∈ G.vertices := by
      rw [getD_eq_getElem' _ _ hi]; exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
    have h2V : V.getD e.2 0 ∈ G.vertices := by
      rw [getD_eq_getElem' _ _ hj]; exact Graph.mem_distinctVertices.mp (List.getElem_mem hj)
    rcases hScov _ h1V _ h2V hadj with h1S | h2S
    · refine ⟨(V.getD e.1 0, V.getD e.2 0), ?_, Or.inl ⟨rfl, rfl⟩⟩
      refine Finset.mem_biUnion.mpr ⟨_, h1S, Finset.mem_image.mpr ⟨V.getD e.2 0, ?_, rfl⟩⟩
      simp only [inc, List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff]
      exact ⟨Graph.mem_distinctVertices.mpr h2V, hadj⟩
    · refine ⟨(V.getD e.2 0, V.getD e.1 0), ?_, Or.inr ⟨rfl, rfl⟩⟩
      refine Finset.mem_biUnion.mpr ⟨_, h2S, Finset.mem_image.mpr ⟨V.getD e.1 0, ?_, rfl⟩⟩
      simp only [inc, List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff]
      exact ⟨Graph.mem_distinctVertices.mpr h1V, hadj.symm⟩
  let f : ℕ × ℕ → ℕ × ℕ := fun e ↦
    if h : e ∈ E_set then Classical.choose (hmem_pair e h) else (0, 0)
  have hinj : E_set.card ≤ pairs.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro e he
      have he' : e ∈ E_set := Finset.mem_coe.mp he
      change f e ∈ pairs
      dsimp only [f]; rw [dite_eq_left he']
      exact (Classical.choose_spec (hmem_pair e he')).1
    · intro e₁ he₁ e₂ he₂ heq
      have he₁' : e₁ ∈ E_set := Finset.mem_coe.mp he₁
      have he₂' : e₂ ∈ E_set := Finset.mem_coe.mp he₂
      dsimp only [f] at heq
      rw [dite_eq_left he₁', dite_eq_left he₂'] at heq
      have h1 := (Classical.choose_spec (hmem_pair e₁ he₁')).2
      have h2 := (Classical.choose_spec (hmem_pair e₂ he₂')).2
      rw [← heq] at h2
      obtain ⟨h1i, h1j, h1lt, _⟩ := mem_graphUndirEdges_iff.mp (List.mem_toFinset.mp he₁')
      obtain ⟨h2i, h2j, h2lt, _⟩ := mem_graphUndirEdges_iff.mp (List.mem_toFinset.mp he₂')
      have injV : ∀ {a b : ℕ}, a < V.length → b < V.length → V.getD a 0 = V.getD b 0 → a = b := by
        intro a b ha hb h
        rw [getD_eq_getElem' _ _ ha, getD_eq_getElem' _ _ hb] at h
        have := (List.nodup_iff_injective_getElem.mp (Graph.nodup_distinctVertices G))
          (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h
        exact congrArg Fin.val this
      rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact Prod.ext (injV h1i h2i (ha1.symm.trans ha2)) (injV h1j h2j (hb1.symm.trans hb2))
      · have := injV h1i h2j (ha1.symm.trans ha2)
        have := injV h1j h2i (hb1.symm.trans hb2)
        omega
      · have := injV h1j h2i (ha1.symm.trans ha2)
        have := injV h1i h2j (hb1.symm.trans hb2)
        omega
      · exact Prod.ext (injV h1i h2i (hb1.symm.trans hb2)) (injV h1j h2j (ha1.symm.trans ha2))
  omega

/-- Every vertex in the accepted Buss kernel has degree at most `y.k`. -/
private theorem degree_bussKernel_le {y : VertexCoverInstance}
    (hacc : VertexCover.Buss.accept y = true) {v : ℕ}
    (_hv : v ∈ (VertexCover.bussKernel y).graph.vertices) :
    VertexCover.Buss.degree (VertexCover.bussKernel y).graph v ≤ y.k := by
  have hz : VertexCover.bussKernel y = ⟨VertexCover.Buss.graph y, VertexCover.Buss.param y⟩ := by
    simp [VertexCover.bussKernel, hacc]
  rw [hz]
  dsimp only
  let G := VertexCover.Buss.graph y
  let A := VertexCover.Buss.active y
  have hA_nd : A.Nodup := ((Graph.nodup_distinctVertices y.graph).filter _).filter _
  have hA_sub_low : ∀ w ∈ A, w ∈ VertexCover.Buss.low y :=
    fun w hw ↦ (List.mem_filter.mp hw).1
  have hlow_sub : ∀ w ∈ VertexCover.Buss.low y,
      w ∈ y.graph.distinctVertices ∧ VertexCover.Buss.isHigh y w = false := fun w hw ↦ by
    have := List.mem_filter.mp hw
    simpa [Bool.not_eq_true'] using this
  have hG_edge : ∀ a b : ℕ, (a, b) ∈ (VertexCover.Buss.edges y) ↔
      a < A.length ∧ b < A.length ∧ y.graph.toSimpleGraph.Adj (A.getD a 0) (A.getD b 0) := by
    intro a b
    simp only [VertexCover.Buss.edges, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, Graph.adjBool_eq_true_iff, Prod.mk.injEq, A]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, hadj⟩, rfl, rfl⟩; exact ⟨hi, hj, hadj⟩
    · rintro ⟨ha, hb, hadj⟩; exact ⟨a, ha, b, ⟨hb, hadj⟩, rfl, rfl⟩
  by_cases hvA : v < A.length
  · let av := A.getD v 0
    have hav_mem : av ∈ A := by
      dsimp only [av]; rw [getD_eq_getElem' _ _ hvA]; exact List.getElem_mem hvA
    have hav_low := hlow_sub av (hA_sub_low av hav_mem)
    have hav_deg : VertexCover.Buss.degree y.graph av ≤ y.k := by
      have hnh : ¬ (VertexCover.cap y < VertexCover.Buss.degree y.graph av) := by
        simpa [VertexCover.Buss.isHigh] using hav_low.2
      have hcap := VertexCover.cap_le_snd y
      omega
    rw [VertexCover.Buss.degree, List.countP_eq_length_filter]
    have hnd1 := (Graph.nodup_distinctVertices G).filter (G.adjBool v)
    have hnd2 := (Graph.nodup_distinctVertices y.graph).filter (y.graph.adjBool av)
    rw [← List.toFinset_card_of_nodup hnd1]
    have hdeg_eq : VertexCover.Buss.degree y.graph av =
        (y.graph.distinctVertices.filter (y.graph.adjBool av)).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd2, VertexCover.Buss.degree, List.countP_eq_length_filter]
    rw [hdeg_eq] at hav_deg
    refine (Finset.card_le_card_of_injOn (fun u ↦ A.getD u 0) ?_ ?_).trans hav_deg
    · intro u hu
      have hu' := List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hu))
      have hadjG : G.toSimpleGraph.Adj v u := (Graph.adjBool_eq_true_iff G v u).mp hu'.2
      rw [Graph.toSimpleGraph_adj] at hadjG
      have hvu_A : u < A.length ∧ y.graph.toSimpleGraph.Adj av (A.getD u 0) := by
        rcases hadjG.2 with h1 | h2
        · obtain ⟨_, hu_lt, hadj⟩ := (hG_edge v u).mp h1
          exact ⟨hu_lt, hadj⟩
        · obtain ⟨hu_lt, _, hadj⟩ := (hG_edge u v).mp h2
          exact ⟨hu_lt, hadj.symm⟩
      have hau_mem : A.getD u 0 ∈ y.graph.distinctVertices := by
        have hmemA : A.getD u 0 ∈ A := by
          rw [getD_eq_getElem' _ _ hvu_A.1]; exact List.getElem_mem hvu_A.1
        exact (hlow_sub _ (hA_sub_low _ hmemA)).1
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hau_mem, (Graph.adjBool_eq_true_iff y.graph av _).mpr hvu_A.2⟩))
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' := List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hu₁))
      have hu₂' := List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hu₂))
      have hlt : ∀ {u : ℕ}, G.toSimpleGraph.Adj v u → u < A.length := by
        intro u hadj
        rcases (Graph.toSimpleGraph_adj.mp hadj).2 with h1 | h2
        · exact ((hG_edge v u).mp h1).2.1
        · exact ((hG_edge u v).mp h2).1
      have h1 : u₁ < A.length := hlt ((Graph.adjBool_eq_true_iff G v u₁).mp hu₁'.2)
      have h2 : u₂ < A.length := hlt ((Graph.adjBool_eq_true_iff G v u₂).mp hu₂'.2)
      dsimp only at heq
      rw [getD_eq_getElem' _ _ h1, getD_eq_getElem' _ _ h2] at heq
      have := (List.nodup_iff_injective_getElem.mp hA_nd) (a₁ := ⟨u₁, h1⟩) (a₂ := ⟨u₂, h2⟩) heq
      exact congrArg Fin.val this
  · have hzero : VertexCover.Buss.degree G v = 0 := by
      rw [VertexCover.Buss.degree, List.countP_eq_zero]
      intro u _
      rw [Bool.not_eq_true, Bool.eq_false_iff, ne_eq, Graph.adjBool_eq_true_iff,
        Graph.toSimpleGraph_adj]
      rintro ⟨_, h1 | h2⟩
      · exact hvA ((hG_edge v u).mp h1).1
      · exact hvA ((hG_edge u v).mp h2).2.1
    change VertexCover.Buss.degree G v ≤ y.k
    rw [hzero]
    exact Nat.zero_le _

/-- Every `vcBackToLevel2 z` is a well-formed level-2 instance and belongs to `Level2MSADecision`
iff `z` belongs to `VertexCover` (whenever `z.k ≤ |V(z)|`). -/
private theorem vcBackToLevel2_mem_iff {z : VertexCoverInstance}
    (hk_le_V : z.k ≤ z.graph.vertices.toFinset.card) :
    vcBackToLevel2 z ∈ Level2MSADecision ↔ z ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le, and_iff_right hk_le_V,
    vc_iff_level2_of_graph z.graph z.k, vcBackToLevel2, mem_Level2MSADecision_iff]
  let n := z.graph.distinctVertices.length
  let es := graphUndirEdges z.graph
  have hwf : ∀ t ∈ zeroBitList n :: es.map (pairBitList n), t.length = n := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact length_zeroBitList n
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht'; exact length_pairBitList n e
  have h0R : zeroVertex n ∈ toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), z.k⟩ := by
    rw [← toQVertex_zeroBitList n]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
  have hlev2 : ∀ t ∈ toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), z.k⟩,
      t ≠ zeroVertex n → level t = 2 := by
    intro t ht hne
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    rcases List.mem_cons.mp hbs with rfl | hbs'
    · exact absurd (toQVertex_zeroBitList n) hne
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp hbs'
      obtain ⟨hi, hj, hlt, _⟩ := mem_graphUndirEdges_iff.mp hij
      have hset : (Finset.univ.filter fun c : Fin n ↦
          zeroVertex n c ≠ toQVertex n (pairBitList n (i, j)) c) = {⟨i, hi⟩, ⟨j, hj⟩} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, toQVertex_apply, getD_pairBitList c.isLt, zeroVertex_apply,
          ne_eq, Bool.false_eq, Bool.not_eq_false, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
      rw [level_eq_hammingDist_zero, hammingDist]
      change (Finset.univ.filter fun c : Fin n ↦
        zeroVertex n c ≠ toQVertex n (pairBitList n (i, j)) c).card = 2
      rw [hset, Finset.card_pair
        (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hwf, h0R, hlev2, h⟩⟩

/-- `level2Kernel` preserves membership in `Level2MSADecision`. -/
theorem level2Kernel_mem_iff (x : MSAInstance) :
    level2Kernel x ∈ Level2MSADecision ↔ x ∈ Level2MSADecision := by
  unfold level2Kernel
  cases h : isLevel2InstanceBool x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false level2NoInstance_notMem fun hx ↦ ?_
    obtain ⟨h1, h2, h3, _⟩ := mem_Level2MSADecision_iff.mp hx
    exact Bool.noConfusion (h.symm.trans ((isLevel2InstanceBool_eq_true_iff x).mpr ⟨h1, h2, h3⟩))
  · simp only [↓reduceIte]
    set y := level2ToVC x
    set z := VertexCover.bussKernel y
    cases hacc : VertexCover.Buss.accept y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine iff_of_false level2NoInstance_notMem fun hx ↦ ?_
      have hy : y ∈ VertexCover := (level2ToVC_mem_iff x).mpr hx
      have hz_mem : z ∈ VertexCover := (VertexCover.bussKernel_mem_iff y).mpr hy
      have hz_no : z = VertexCover.Buss.noInstance := by simp [z, VertexCover.bussKernel, hacc]
      exact VertexCover.Buss.noInstance_notMem (hz_no ▸ hz_mem)
    · simp only [↓reduceIte]
      have hz_def : z = ⟨VertexCover.Buss.graph y, VertexCover.Buss.param y⟩ := by
        simp [z, VertexCover.bussKernel, hacc]
      have hzk_le : z.k ≤ y.k := by
        rw [hz_def]; dsimp only
        exact (Nat.sub_le _ _).trans (VertexCover.cap_le_snd y)
      split_ifs with hes
      · have hzk_le_V : z.k ≤ z.graph.vertices.toFinset.card := by
          rw [hz_def]; dsimp only [VertexCover.Buss.graph, VertexCover.Buss.numVertices]
          rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
          have hacc' := hacc
          simp only [VertexCover.Buss.accept, Bool.and_eq_true, decide_eq_true_eq] at hacc'
          have hlen_hl : (VertexCover.Buss.high y).length + (VertexCover.Buss.low y).length =
              y.graph.vertices.toFinset.card := by
            rw [← Graph.length_distinctVertices, VertexCover.Buss.high, VertexCover.Buss.low]
            exact (List.length_eq_length_filter_add _).symm
          have hcap_le_v : VertexCover.cap y ≤ y.graph.vertices.toFinset.card := by
            rw [VertexCover.cap_eq]; exact Nat.min_le_left _ _
          have hp_le_low : VertexCover.Buss.param y ≤ (VertexCover.Buss.low y).length := by
            rw [VertexCover.Buss.param]; omega
          exact le_min hp_le_low (Nat.le_add_left _ _)
        rw [vcBackToLevel2_mem_iff hzk_le_V, VertexCover.bussKernel_mem_iff y, level2ToVC_mem_iff x]
      · refine iff_of_false level2NoInstance_notMem fun hx ↦ ?_
        have hy : y ∈ VertexCover := (level2ToVC_mem_iff x).mpr hx
        have hz_mem : z ∈ VertexCover := (VertexCover.bussKernel_mem_iff y).mpr hy
        obtain ⟨_, hvc⟩ := mem_VertexCover_iff_exists_card_le.mp hz_mem
        have hle := length_graphUndirEdges_le_of_vc (fun v hv ↦ degree_bussKernel_le hacc hv) hvc
        have hle' : (graphUndirEdges z.graph).length ≤ y.k * y.k :=
          hle.trans (Nat.mul_le_mul_right y.k hzk_le)
        exact absurd (decide_eq_true hle') hes

private theorem level2Kernel_eq_or (x : MSAInstance) :
    level2Kernel x = level2NoInstance ∨
      (isLevel2InstanceBool x = true ∧
        VertexCover.Buss.accept (level2ToVC x) = true ∧
        (graphUndirEdges (VertexCover.bussKernel (level2ToVC x)).graph).length ≤
          (level2ToVC x).k * (level2ToVC x).k ∧
        level2Kernel x = vcBackToLevel2 (VertexCover.bussKernel (level2ToVC x))) := by
  unfold level2Kernel
  cases h1 : isLevel2InstanceBool x
  · exact Or.inl rfl
  · simp only [↓reduceIte]
    cases h2 : VertexCover.Buss.accept (level2ToVC x)
    · exact Or.inl rfl
    · simp only [↓reduceIte]
      split_ifs with h3
      · exact Or.inr ⟨trivial, trivial, decide_eq_true_eq.mp h3, rfl⟩
      · exact Or.inl rfl

/-- **Quadratic dimension bound of `level2Kernel`**: `(level2Kernel x).dim ≤ p * (p + 2) + 2`. -/
theorem level2Kernel_dim_le (x : MSAInstance) :
    (level2Kernel x).dim ≤ x.budget * (x.budget + 2) + 2 := by
  rcases level2Kernel_eq_or x with hno | ⟨h1, _, _, heq⟩
  · rw [hno, level2NoInstance_dim]; omega
  · rw [heq]; dsimp only [vcBackToLevel2]
    have hyk : (level2ToVC x).k ≤ x.budget := by simp [level2ToVC, h1]
    have h1' : (VertexCover.bussKernel (level2ToVC x)).graph.distinctVertices.length ≤
        (VertexCover.bussKernel (level2ToVC x)).graph.vertices.length := by
      rw [Graph.length_distinctVertices]
      exact List.toFinset_card_le _
    have h2' := VertexCover.length_bussKernel_vertices_le (level2ToVC x)
    have h3' : (level2ToVC x).k * ((level2ToVC x).k + 2) ≤ x.budget * (x.budget + 2) :=
      Nat.mul_le_mul hyk (Nat.add_le_add_right hyk 2)
    omega

/-- **Quadratic terminal-count bound of `level2Kernel`**:
`(level2Kernel x).terminals.length ≤ p ^ 2 + 2`. -/
theorem level2Kernel_terminals_le (x : MSAInstance) :
    (level2Kernel x).terminals.length ≤ x.budget ^ 2 + 2 := by
  rcases level2Kernel_eq_or x with hno | ⟨h1, _, hes, heq⟩
  · rw [hno, level2NoInstance_terminals_length]; omega
  · rw [heq]; dsimp only [vcBackToLevel2]
    have hyk : (level2ToVC x).k ≤ x.budget := by simp [level2ToVC, h1]
    have hsq : (level2ToVC x).k * (level2ToVC x).k ≤ x.budget ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hyk hyk
    simp only [List.length_cons, List.length_map]
    omega

/-- `level2Kernel` never increases the Steiner-node parameter `p`. -/
theorem level2Kernel_budget_le (x : MSAInstance) :
    (level2Kernel x).budget ≤ x.budget := by
  rcases level2Kernel_eq_or x with hno | ⟨h1, h2, _, heq⟩
  · rw [hno, level2NoInstance_budget]; omega
  · rw [heq]; dsimp only [vcBackToLevel2]
    have hyk : (level2ToVC x).k ≤ x.budget := by simp [level2ToVC, h1]
    have hzk : (VertexCover.bussKernel (level2ToVC x)).k ≤ (level2ToVC x).k := by
      simp only [VertexCover.bussKernel, h2, ↓reduceIte]
      exact (Nat.sub_le _ _).trans (VertexCover.cap_le_snd _)
    omega

/-- Upper bound on the encoded bit-length of `level2Kernel x` in terms of `p = x.budget`. -/
theorem length_encMSAInstance_level2Kernel_le (x : MSAInstance) :
    (encMSAInstance (level2Kernel x)).length ≤ 16 * (x.budget + 2) ^ 4 + 32 := by
  let k := level2Kernel x
  have hdim : k.dim ≤ x.budget * (x.budget + 2) + 2 := level2Kernel_dim_le x
  have hts : k.terminals.length ≤ x.budget ^ 2 + 2 := level2Kernel_terminals_le x
  have hbud : k.budget ≤ x.budget := level2Kernel_budget_le x
  have hwf : ∀ t ∈ k.terminals, t.length = k.dim := by
    dsimp only [k]
    rcases level2Kernel_eq_or x with hno | ⟨_, _, _, heq⟩
    · rw [hno]; exact level2NoInstance_wf
    · rw [heq]; intro t ht
      dsimp only [vcBackToLevel2] at ht ⊢
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact length_zeroBitList _
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht'; exact length_pairBitList _ _
  have hlist_le : ∀ (L : List (List Bool)) (d : ℕ), (∀ t ∈ L, t.length = d) →
      (encList encBits L).length ≤ L.length * (2 * d + 2) := by
    intro L d hL
    induction L with
    | nil => simp [encList_nil]
    | cons a as ih =>
      have ha : a.length = d := hL a List.mem_cons_self
      have has := ih (fun t ht ↦ hL t (List.mem_cons_of_mem a ht))
      rw [encList_cons, List.length_append, length_frame, List.length_cons]
      have hbits : (encBits a).length = d := ha
      rw [hbits]
      nlinarith
  have h1 := hlist_le k.terminals k.dim hwf
  have hnat : (encNat k.budget).length ≤ k.budget + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_self _).trans (Nat.le_succ _)
  have henc : (encMSAInstance k).length ≤
      2 * k.dim + 2 +
        (2 * (encList encBits k.terminals).length + 2 + (encNat k.budget).length) := by
    rw [length_encMSAInstance_eq]
    simp only [encUnary_apply, List.length_replicate]
    omega
  set p := x.budget
  have hdim' : k.dim ≤ (p + 2) ^ 2 := by nlinarith
  have hts' : k.terminals.length ≤ (p + 2) ^ 2 := by nlinarith
  have hmul : k.terminals.length * (2 * k.dim + 2) ≤ (p + 2) ^ 2 * (2 * (p + 2) ^ 2 + 2) :=
    Nat.mul_le_mul hts' (by omega)
  have hpow : (p + 2) ^ 2 * (p + 2) ^ 2 = (p + 2) ^ 4 := by ring
  have hsq_le : (p + 2) ^ 2 ≤ (p + 2) ^ 4 := by
    have hge : 1 ≤ (p + 2) ^ 2 := by nlinarith
    nlinarith
  nlinarith

open ComputableInPolyTime in
/-- `vcBackToLevel2` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vcBackToLevel2 :
    ComputableInPolyTime vcBackToLevel2 encVertexCoverInstance encMSAInstance := by
  unfold vcBackToLevel2
  exact computableInPolyTime_msaMk (by polytime) (by polytime) (by fun_prop)

private def level2KernelBody (p : VertexCoverInstance × VertexCoverInstance) : MSAInstance :=
  if VertexCover.Buss.accept p.1 then
    if decide ((graphUndirEdges p.2.graph).length ≤ p.1.k * p.1.k) then
      vcBackToLevel2 p.2
    else
      level2NoInstance
  else
    level2NoInstance

open ComputableInPolyTime in
private theorem computableInPolyTime_level2KernelBody :
    ComputableInPolyTime level2KernelBody
      (encPair encVertexCoverInstance encVertexCoverInstance) encMSAInstance := by
  unfold level2KernelBody
  have h1 : ComputableInPolyTime
      (fun p : VertexCoverInstance × VertexCoverInstance ↦ p.1)
      (encPair encVertexCoverInstance encVertexCoverInstance) encVertexCoverInstance :=
    fst encVertexCoverInstance encVertexCoverInstance
  have h2 : ComputableInPolyTime
      (fun p : VertexCoverInstance × VertexCoverInstance ↦ p.2)
      (encPair encVertexCoverInstance encVertexCoverInstance) encVertexCoverInstance :=
    snd encVertexCoverInstance encVertexCoverInstance
  have hacc : ComputableInPolyTime
      (fun p : VertexCoverInstance × VertexCoverInstance ↦ VertexCover.Buss.accept p.1)
      (encPair encVertexCoverInstance encVertexCoverInstance) encBool :=
    VertexCover.Buss.computableInPolyTime_accept.comp h1
  have hes_list : ComputableInPolyTime
      (fun p : VertexCoverInstance × VertexCoverInstance ↦ graphUndirEdges p.2.graph)
      (encPair encVertexCoverInstance encVertexCoverInstance)
      (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_graphUndirEdges.comp (encVertexCoverInstance_graph_polyTime h2)
  have hcond_es : ComputableInPolyTime
      (fun p : VertexCoverInstance × VertexCoverInstance ↦
        decide ((graphUndirEdges p.2.graph).length ≤ p.1.k * p.1.k))
      (encPair encVertexCoverInstance encVertexCoverInstance) encBool := by
    have hl := (length_list_binary (encPair encUnary encUnary)).comp hes_list
    have hk := encVertexCoverInstance_k_polyTime h1
    exact binary_le' hl (binary_mul' hk hk)
  have hbuild : ComputableInPolyTime
      (fun p : VertexCoverInstance × VertexCoverInstance ↦ vcBackToLevel2 p.2)
      (encPair encVertexCoverInstance encVertexCoverInstance) encMSAInstance :=
    computableInPolyTime_vcBackToLevel2.comp h2
  exact ite' hacc (ite' hcond_es hbuild (const level2NoInstance)) (const level2NoInstance)

open ComputableInPolyTime in
/-- `level2Kernel` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_level2Kernel :
    ComputableInPolyTime level2Kernel encMSAInstance encMSAInstance := by
  have hfn : level2Kernel = fun x : MSAInstance ↦
      if isLevel2InstanceBool x then
        level2KernelBody (level2ToVC x, VertexCover.bussKernel (level2ToVC x))
      else
        level2NoInstance := by
    funext x
    rfl
  rw [hfn]
  have hz : ComputableInPolyTime (fun x : MSAInstance ↦ VertexCover.bussKernel (level2ToVC x))
      encMSAInstance encVertexCoverInstance :=
    VertexCover.computableInPolyTime_bussKernel.comp computableInPolyTime_level2ToVC
  exact ite' computableInPolyTime_isLevel2InstanceBool
    (computableInPolyTime_level2KernelBody.comp (pair computableInPolyTime_level2ToVC hz))
    (const level2NoInstance)

/-- **Claim (`claim:1:2:m-1:hardness`, Kernelization part, `main.tex:217-220, 640-650`)**:
`level2Kernel` is a polynomial-time kernelization of `Level2MSADecision` parameterized by the
number of Steiner nodes `p`, with quadratic dimension `≤ p(p+2) + 2` and quadratic terminal
count `≤ p^2 + 2`. -/
theorem isKernelization_level2Kernel :
    IsKernelization encMSAInstance (fun x ↦ x.budget) Level2MSADecision level2Kernel
      (fun p ↦ 16 * (p + 2) ^ 4 + 32) where
  polyTime := computableInPolyTime_level2Kernel
  mem_iff := level2Kernel_mem_iff
  length_le := length_encMSAInstance_level2Kernel_le
  parameter_le x := by
    have h1 := level2Kernel_budget_le x
    have h2 : x.budget + 2 ≤ (x.budget + 2) ^ 4 :=
      Nat.le_self_pow (by decide : 4 ≠ 0) (x.budget + 2)
    omega

/-- `Level2MSADecision` admits a polynomial kernel (`HasPolyKernel`) in `p`. -/
theorem level2MSA_hasPolyKernel :
    HasPolyKernel encMSAInstance (fun x ↦ x.budget) Level2MSADecision := by
  refine ⟨level2Kernel, fun p ↦ 16 * (p + 2) ^ 4 + 32,
    Cslib.polynomiallyBounded_iff_le.mpr ⟨16 * 16 + 32, 4, fun n ↦ ?_⟩,
    isKernelization_level2Kernel⟩
  have hle : n + 2 ≤ 2 * (n + 1) := by omega
  have hpow : (n + 2) ^ 4 ≤ (2 * (n + 1)) ^ 4 := Nat.pow_le_pow_left hle 4
  have hpow2 : (2 * (n + 1)) ^ 4 = 16 * (n + 1) ^ 4 := by ring
  have h1 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

end Papers.arxiv_2110_02830
