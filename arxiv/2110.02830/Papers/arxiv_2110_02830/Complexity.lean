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

public import Papers.arxiv_2110_02830.Encoding
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Complexity and NP-Completeness for Hypercube MSA

This module formalizes Section 3 NP-completeness and the level-2 graph equivalence of
Mahapatra, Narayanan, and Narayanaswamy (arXiv:2110.02830):

## Main definitions

* `level2Graph`: the simple graph on `Fin m` whose edges are pairs `{u, v}` with `t u = t v = true`
  for some terminal `t ∈ R`.
* `vcToMSA`, `vcToMSASteiner`, `vcToMSAPenalty`: Day et al.'s polynomial-time reductions from
  `VertexCover` to `MSADecision`, `MSASteinerDecision`, and `MSAPenaltyDecision`
  (`main.tex:626-639`).

## Main results

* `level2_optSteinerNodes_le_iff_exists_vc`: exact equivalence between `optSteinerNodes m R ≤ p`
  and `VertexCover` on `level2Graph R` when all non-root terminals lie at level `2`.
* `msa_npHard`, `msa_npComplete`: `MSADecision` is `NP`-complete (`main.tex:620-636`).
* `msaSteiner_npComplete`, `msaPenalty_npComplete`: `MSASteinerDecision` and `MSAPenaltyDecision`
  are `NP`-complete (`main.tex:638`).
-/

public section

namespace Papers.arxiv_2110_02830

open Cslib.Complexity Turing.MultiTapeTM

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Level-2 Graph Equivalence (`main.tex:640-650`) -/

/-- The simple graph on `Fin m` induced by level-2 terminals: two distinct coordinates `u, v` are
adjacent iff some terminal `t ∈ R` has `t u = true` and `t v = true` (`main.tex:644`). -/
@[expose] def level2Graph {m : ℕ} (R : Finset (QVertex m)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ R, t u = true ∧ t v = true
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ ↦ ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- A level-2 vertex `t : QVertex m` has support `{u, v}` (`u ≠ v`) and exactly two parents in
`Q⃗_m`, namely `unitVertex m u` and `unitVertex m v`. -/
theorem level_two_eq_pair {m : ℕ} {t : QVertex m} (h : level t = 2) :
    ∃ u v : Fin m, u ≠ v ∧
      (∀ c : Fin m, t c = true ↔ c = u ∨ c = v) ∧
      ∀ p : QVertex m, (directedHypercube m).Adj p t ↔
        p = unitVertex m u ∨ p = unitVertex m v := by
  obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp h
  have hmem : ∀ c : Fin m, t c = true ↔ c = u ∨ c = v := by
    intro c
    have := Finset.ext_iff.mp hset c
    simpa [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using this
  refine ⟨u, v, huv, hmem, fun p ↦ ?_⟩
  constructor
  · intro hadj
    obtain ⟨c, hpc, ht_eq⟩ := directedHypercube_adj_iff_exists_update.mp hadj
    have htc : t c = true := by rw [ht_eq]; simp
    rcases (hmem c).mp htc with hcu | hcv
    · right
      funext j
      by_cases hjv : j = v
      · have htv : t v = true := (hmem v).mpr (Or.inr rfl)
        rw [ht_eq, Function.update_of_ne (by omega : v ≠ c)] at htv
        simp [hjv, htv]
      · by_cases hju : j = u
        · simp [hju, hcu.symm ▸ hpc, huv]
        · have htj : t j = false := by
            cases htj' : t j
            · rfl
            · rcases (hmem j).mp htj' with h1 | h2 <;> contradiction
          rw [ht_eq, Function.update_of_ne (by intro h; exact hju (h.trans hcu))] at htj
          simp [htj, hjv]
    · left
      funext j
      by_cases hju : j = u
      · have htu : t u = true := (hmem u).mpr (Or.inl rfl)
        rw [ht_eq, Function.update_of_ne (by intro h; exact huv (h.trans hcv))] at htu
        simp [hju, htu]
      · by_cases hjv : j = v
        · simp [hjv, hcv.symm ▸ hpc, huv.symm]
        · have htj : t j = false := by
            cases htj' : t j
            · rfl
            · rcases (hmem j).mp htj' with h1 | h2 <;> contradiction
          rw [ht_eq, Function.update_of_ne (by intro h; exact hjv (h.trans hcv))] at htj
          simp [htj, hju]
  · rintro (rfl | rfl)
    · refine directedHypercube_adj_iff_exists_update.mpr ⟨v, by simp [huv.symm], ?_⟩
      funext j
      by_cases hjv : j = v
      · rw [hjv]; simp [(hmem v).mpr (Or.inr rfl)]
      · by_cases hju : j = u
        · rw [hju]; simp [huv, (hmem u).mpr (Or.inl rfl)]
        · have htj : t j = false := by
            cases htj' : t j
            · rfl
            · rcases (hmem j).mp htj' with h1 | h2 <;> contradiction
          simp [hjv, hju, htj]
    · refine directedHypercube_adj_iff_exists_update.mpr ⟨u, by simp [huv], ?_⟩
      funext j
      by_cases hju : j = u
      · rw [hju]; simp [(hmem u).mpr (Or.inl rfl)]
      · by_cases hjv : j = v
        · rw [hjv]; simp [huv.symm, (hmem v).mpr (Or.inr rfl)]
        · have htj : t j = false := by
            cases htj' : t j
            · rfl
            · rcases (hmem j).mp htj' with h1 | h2 <;> contradiction
          simp [hju, hjv, htj]

/-- **Core Level-2 Equivalence (`main.tex:644-646`)**: When `0^m ∈ R` and all non-root terminals
are at level `2`, `optSteinerNodes m R ≤ p` if and only if `level2Graph R` has a vertex cover of
size at most `p`. -/
theorem level2_optSteinerNodes_le_iff_exists_vc {m : ℕ} {R : Finset (QVertex m)}
    (h0 : zeroVertex m ∈ R)
    (hlev2 : ∀ t ∈ R, t ≠ zeroVertex m → level t = 2) (p : ℕ) :
    optSteinerNodes m R ≤ p ↔
      ∃ VC : Finset (Fin m), (level2Graph R).IsVertexCover (VC : Set (Fin m)) ∧ VC.card ≤ p := by
  have hRne : R.Nonempty := ⟨zeroVertex m, h0⟩
  have hRpos : 1 ≤ R.card := Finset.one_le_card.mpr hRne
  constructor
  · intro hp
    obtain ⟨T, hT⟩ := exists_opt_arborescence m R
    have hsteiner : T.numSteinerNodes ≤ p := by
      rw [← optSteinerNodes_eq_of_opt hRne hT]; exact hp
    let VC : Finset (Fin m) := Finset.univ.filter fun c : Fin m ↦ unitVertex m c ∈ T.verts
    have hunit_not_R : ∀ c : Fin m, unitVertex m c ∉ R := by
      intro c hcR
      have hne : unitVertex m c ≠ zeroVertex m := by
        intro heq; have := congrFun heq c; simp at this
      have hl := hlev2 _ hcR hne
      rw [level_unitVertex] at hl
      omega
    have hVC_card : VC.card ≤ T.numSteinerNodes := by
      refine Finset.card_le_card_of_injOn (unitVertex m) ?_ ?_
      · intro c hc
        have hcV : unitVertex m c ∈ T.verts := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hcV, hunit_not_R c⟩)
      · intro c₁ _ c₂ _ heq
        by_contra hne
        have := congrFun heq c₁
        simp [hne] at this
    refine ⟨VC, ?_, hVC_card.trans hsteiner⟩
    intro u v ⟨huv, t, htR, htu, htv⟩
    have htne : t ≠ zeroVertex m := by
      intro heq; subst heq; simp at htu
    have hlt : level t = 2 := hlev2 t htR htne
    obtain ⟨a, b, hab, hmem, hpars⟩ := level_two_eq_pair hlt
    obtain ⟨par, hpar_edge, _⟩ := T.existsUnique_parent (T.terminals_subset htR) htne
    have hpar_mem : par ∈ T.verts := (T.edges_mem_verts (par, t) hpar_edge).1
    have hpar_adj : (directedHypercube m).Adj par t := T.edges_directed (par, t) hpar_edge
    have hua : u = a ∨ u = b := (hmem u).mp htu
    have hva : v = a ∨ v = b := (hmem v).mp htv
    rcases (hpars par).mp hpar_adj with rfl | rfl
    · have haVC : a ∈ VC := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpar_mem⟩
      rcases hua with rfl | rfl
      · exact Or.inl haVC
      · rcases hva with rfl | rfl
        · exact Or.inr haVC
        · exact absurd rfl huv
    · have hbVC : b ∈ VC := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpar_mem⟩
      rcases hua with rfl | rfl
      · rcases hva with rfl | rfl
        · exact absurd rfl huv
        · exact Or.inr hbVC
      · exact Or.inl hbVC
  · rintro ⟨VC, hVC, hcard⟩
    let S : Finset (QVertex m) := VC.image (unitVertex m)
    let V : Finset (QVertex m) := R ∪ S
    have hclosed : optCost m R ≤ R.card - 1 + p := by
      refine optCost_le_iff_exists_closed_verts.mpr ⟨V, Finset.mem_union_left _ h0,
        Finset.subset_union_left, ?_, ?_⟩
      · calc V.card ≤ R.card + S.card := Finset.card_union_le R S
          _ ≤ R.card + VC.card := Nat.add_le_add_left Finset.card_image_le _
          _ ≤ R.card - 1 + p + 1 := by omega
      · intro v hv hne
        rcases Finset.mem_union.mp hv with hvR | hvS
        · obtain ⟨u, w, huw, hmem, hpars⟩ := level_two_eq_pair (hlev2 v hvR hne)
          have hadj : (level2Graph R).Adj u w :=
            ⟨huw, v, hvR, (hmem u).mpr (Or.inl rfl), (hmem w).mpr (Or.inr rfl)⟩
          rcases hVC hadj with huVC | hwVC
          · exact ⟨unitVertex m u,
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ huVC),
              (hpars _).mpr (Or.inl rfl)⟩
          · exact ⟨unitVertex m w,
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwVC),
              (hpars _).mpr (Or.inr rfl)⟩
        · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hvS
          exact ⟨zeroVertex m, Finset.mem_union_left _ h0, adj_zero_unitVertex c⟩
    rw [optSteinerNodes_eq_sub]
    omega

/-! ### NP-Completeness of MSA (`main.tex:626-639`) -/

/-- The deduplicated undirected simple edges of a `Cslib.Complexity.Graph`, indexed by positions
in `G.distinctVertices` (`0 ≤ i < j < |V|`). -/
@[expose] def graphUndirEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map
      fun j ↦ (i, j)

/-- Level-2 bitstring of length `m` having `1` at indices `i` and `j`. -/
@[expose] def pairBitList (m : ℕ) (e : ℕ × ℕ) : List Bool :=
  (List.range m).map fun c ↦ decide (c = e.1) || decide (c = e.2)

@[simp]
theorem length_pairBitList (m : ℕ) (e : ℕ × ℕ) : (pairBitList m e).length = m := by
  simp [pairBitList]

theorem getD_pairBitList {m : ℕ} {e : ℕ × ℕ} {i : ℕ} (hi : i < m) :
    (pairBitList m e).getD i false = (decide (i = e.1) || decide (i = e.2)) := by
  simp [pairBitList, List.getD_eq_getElem?_getD, hi]

/-- Fixed NO-instance of `MSADecision`: `m = 2, R = {00, 11}, budget = 1` (since `optCost = 2`). -/
@[expose] def msaNoInstance : MSAInstance :=
  ⟨2, [[false, false], [true, true]], 1⟩

/-- Fixed NO-instance of `Level2MSADecision` and `MSASteinerDecision`:
`m = 2, R = {00, 11}, budget = 0` (`p_opt = 1`). -/
@[expose] def level2NoInstance : MSAInstance :=
  ⟨2, [[false, false], [true, true]], 0⟩

theorem level2NoInstance_dim : level2NoInstance.dim = 2 := rfl

theorem level2NoInstance_terminals_length : level2NoInstance.terminals.length = 2 := rfl

theorem level2NoInstance_budget : level2NoInstance.budget = 0 := rfl

theorem level2NoInstance_wf :
    ∀ t ∈ level2NoInstance.terminals, t.length = level2NoInstance.dim := by
  intro t ht
  simp only [level2NoInstance, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> rfl

/-- Fixed NO-instance of `MSAPenaltyDecision`: `m = 2, R = {00, 11}, budget = 0` fails since
`m = 2, optCost = 2` is YES — instead use `m = 2, R = {00, 01, 10, 11}, budget = 0` (`optCost = 3`).
-/
@[expose] def penaltyNoInstance : MSAInstance :=
  ⟨2, [[false, false], [false, true], [true, false], [true, true]], 0⟩

/-- Day et al. polynomial-time reduction from `VertexCover` to `MSADecision` (`main.tex:626-636`):
maps `(G, K)` (with `K ≤ |V|`) to `⟨|V|, {0^{|V|}} ∪ {x(e) | e ∈ E(G)}, K + |E(G)|⟩`, and maps
instances with `K > |V|` to `msaNoInstance`. -/
@[expose] def vcToMSA (y : VertexCoverInstance) : MSAInstance :=
  let n := y.graph.distinctVertices.length
  let es := graphUndirEdges y.graph
  if decide (y.k ≤ n) then
    ⟨n, zeroBitList n :: es.map (pairBitList n), y.k + es.length⟩
  else
    msaNoInstance

/-- Day et al. polynomial-time reduction from `VertexCover` to `MSASteinerDecision`
(`main.tex:638`): maps `(G, K)` (with `K ≤ |V|`) to `⟨|V|, {0^{|V|}} ∪ {x(e) | e ∈ E(G)}, K⟩`.
(With `0^{|V|} ∈ R`, the Steiner node budget is `K`; excluding `0^{|V|}` from `R` adds `1`.) -/
@[expose] def vcToMSASteiner (y : VertexCoverInstance) : MSAInstance :=
  let n := y.graph.distinctVertices.length
  let es := graphUndirEdges y.graph
  if decide (y.k ≤ n) then
    ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩
  else
    level2NoInstance

/-- Active (non-isolated) vertices of a `Graph`, i.e., vertices of `G.distinctVertices` adjacent
to at least one vertex in `G.distinctVertices`. -/
@[expose] def activeVertices (G : Graph) : List ℕ :=
  let V := G.distinctVertices
  V.filter fun u ↦ V.any fun v ↦ G.adjBool u v

/-- Undirected edges indexed by positions in `activeVertices G`. -/
@[expose] def activeUndirEdges (G : Graph) : List (ℕ × ℕ) :=
  let A := activeVertices G
  let n := A.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ decide (i < j) && G.adjBool (A.getD i 0) (A.getD j 0)).map
      fun j ↦ (i, j)

/-- Day et al. polynomial-time reduction from `VertexCover` to `MSAPenaltyDecision`
(`main.tex:638`): deletes isolated vertices so Assumption 1 holds on the `|A|` active vertices,
and maps `(G, K)` (with `K ≤ |V|` and `|A| ≤ K + |E|`) to
`⟨|A|, {0^{|A|}} ∪ {x(e) | e ∈ E}, K + |E| - |A|⟩`. -/
@[expose] def vcToMSAPenalty (y : VertexCoverInstance) : MSAInstance :=
  let V := y.graph.distinctVertices
  let A := activeVertices y.graph
  let n := A.length
  let es := activeUndirEdges y.graph
  if decide (y.k ≤ V.length) && decide (n ≤ y.k + es.length) then
    ⟨n, zeroBitList n :: es.map (pairBitList n), y.k + es.length - n⟩
  else
    penaltyNoInstance

private theorem optCost_two_pair :
    optCost 2 ({zeroVertex 2, fun _ ↦ true} : Finset (QVertex 2)) = 2 := by
  set R : Finset (QVertex 2) := {zeroVertex 2, fun _ ↦ true}
  have hA : HasAssumption1 R := hasAssumption1_iff.mpr fun c ↦
    ⟨⟨zeroVertex 2, by simp [R], rfl⟩, ⟨fun _ ↦ true, by simp [R], rfl⟩⟩
  have hge : 2 ≤ optCost 2 R := (le_max_right _ _).trans (lemma_optCost hA)
  have hle : optCost 2 R ≤ 2 := by
    refine optCost_le_iff_exists_closed_verts.mpr
      ⟨{zeroVertex 2, unitVertex 2 0, fun _ ↦ true}, by simp, ?_, Finset.card_le_three, ?_⟩
    · intro t ht
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp
    · intro v hv hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact ⟨zeroVertex 2, by simp, adj_zero_unitVertex 0⟩
      · refine ⟨unitVertex 2 0, by simp, directedHypercube_adj_iff_exists_update.mpr
          ⟨1, by decide, ?_⟩⟩
        funext j; fin_cases j <;> rfl
  omega

private theorem toTerminalFinset_msaNo :
    toTerminalFinset msaNoInstance = ({zeroVertex 2, fun _ ↦ true} : Finset (QVertex 2)) := by
  change ([toQVertex 2 [false, false], toQVertex 2 [true, true]] : List (QVertex 2)).toFinset =
    {zeroVertex 2, fun _ ↦ true}
  have h0 : toQVertex 2 [false, false] = zeroVertex 2 := by
    funext i; fin_cases i <;> rfl
  have h1 : toQVertex 2 [true, true] = fun _ ↦ true := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1]
  ext v
  simp

theorem msaNoInstance_notMem : msaNoInstance ∉ MSADecision := by
  intro hx
  have hcost := (mem_MSADecision_iff.mp hx).2
  change optCost 2 (toTerminalFinset msaNoInstance) ≤ 1 at hcost
  rw [toTerminalFinset_msaNo, optCost_two_pair] at hcost
  omega

theorem level2NoInstance_notMem : level2NoInstance ∉ Level2MSADecision := by
  intro hx
  have hst := (mem_Level2MSADecision_iff.mp hx).2.2.2
  change optSteinerNodes 2 (toTerminalFinset level2NoInstance) ≤ 0 at hst
  have hR_eq : toTerminalFinset level2NoInstance =
      ({zeroVertex 2, fun _ ↦ true} : Finset (QVertex 2)) := toTerminalFinset_msaNo
  have hne : (zeroVertex 2 : QVertex 2) ≠ fun _ ↦ true := by
    intro heq; have := congrFun heq 0; simp at this
  rw [hR_eq, optSteinerNodes_eq_sub, optCost_two_pair, Finset.card_pair hne] at hst
  omega

theorem level2NoInstance_notMem_steiner : level2NoInstance ∉ MSASteinerDecision := by
  intro hx
  have hst := (mem_MSASteinerDecision_iff.mp hx).2.2
  change optSteinerNodes 2 (toTerminalFinset level2NoInstance) ≤ 0 at hst
  have hR_eq : toTerminalFinset level2NoInstance =
      ({zeroVertex 2, fun _ ↦ true} : Finset (QVertex 2)) := toTerminalFinset_msaNo
  have hne : (zeroVertex 2 : QVertex 2) ≠ fun _ ↦ true := by
    intro heq; have := congrFun heq 0; simp at this
  rw [hR_eq, optSteinerNodes_eq_sub, optCost_two_pair, Finset.card_pair hne] at hst
  omega

theorem penaltyNoInstance_notMem : penaltyNoInstance ∉ MSAPenaltyDecision := by
  intro hx
  have hcost := (mem_MSAPenaltyDecision_iff.mp hx).2.2
  let R : Finset (QVertex 2) := ([toQVertex 2 [false, false], toQVertex 2 [false, true],
    toQVertex 2 [true, false], toQVertex 2 [true, true]] : List (QVertex 2)).toFinset
  have hcost' : optCost 2 R ≤ 2 := hcost
  have hcard : R.card = 4 := by
    have hnd : ([toQVertex 2 [false, false], toQVertex 2 [false, true],
        toQVertex 2 [true, false], toQVertex 2 [true, true]] : List (QVertex 2)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h
      · have := congrFun h 1; simp [toQVertex_apply] at this
      · have := congrFun h 0; simp [toQVertex_apply] at this
      · have := congrFun h 0; simp [toQVertex_apply] at this
      · have := congrFun h 0; simp [toQVertex_apply] at this
      · have := congrFun h 0; simp [toQVertex_apply] at this
      · have := congrFun h 1; simp [toQVertex_apply] at this
    exact (List.toFinset_card_of_nodup hnd).trans rfl
  obtain ⟨T, hT⟩ := exists_opt_arborescence 2 R
  have hle : R.card ≤ T.verts.card := Finset.card_le_card T.terminals_subset
  have hc : T.verts.card - 1 = optCost 2 R := by rw [← T.cost_eq_verts_card_sub_one, hT]
  omega

/-- Membership characterization for `graphUndirEdges G`. -/
theorem mem_graphUndirEdges_iff {G : Graph} {i j : ℕ} :
    (i, j) ∈ graphUndirEdges G ↔
      i < G.distinctVertices.length ∧ j < G.distinctVertices.length ∧ i < j ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  simp only [graphUndirEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨hi, hj, hij, hadj⟩
    exact ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

/-- `graphUndirEdges G` has no duplicate edge pairs. -/
theorem nodup_graphUndirEdges (G : Graph) : (graphUndirEdges G).Nodup := by
  rw [graphUndirEdges, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact ((List.nodup_range).filter _).map fun a b h ↦ congrArg Prod.snd h
  · exact List.Pairwise.imp (fun {a b} hne p hp1 hp2 ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
      exact hne (congrArg Prod.fst h2).symm) (List.nodup_range)

private theorem mem_activeVertices_iff {G : Graph} {u : ℕ} :
    u ∈ activeVertices G ↔
      u ∈ G.vertices ∧ ∃ v ∈ G.vertices, G.toSimpleGraph.Adj u v := by
  simp only [activeVertices, List.mem_filter, List.any_eq_true, Graph.mem_distinctVertices,
    Graph.adjBool_eq_true_iff]

private theorem nodup_activeVertices (G : Graph) : (activeVertices G).Nodup :=
  (Graph.nodup_distinctVertices G).filter _

private theorem mem_activeUndirEdges_iff {G : Graph} {i j : ℕ} :
    (i, j) ∈ activeUndirEdges G ↔
      i < (activeVertices G).length ∧ j < (activeVertices G).length ∧ i < j ∧
        G.toSimpleGraph.Adj ((activeVertices G).getD i 0) ((activeVertices G).getD j 0) := by
  simp only [activeUndirEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨hi, hj, hij, hadj⟩
    exact ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

private theorem nodup_activeUndirEdges (G : Graph) : (activeUndirEdges G).Nodup := by
  rw [activeUndirEdges, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact ((List.nodup_range).filter _).map fun a b h ↦ congrArg Prod.snd h
  · exact List.Pairwise.imp (fun {a b} hne p hp1 hp2 ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
      exact hne (congrArg Prod.fst h2).symm) (List.nodup_range)

/-- Helper: cardinality of `{0^n} ∪ {x(e) | e ∈ es}` equals `es.length + 1` whenever `es` is
nodup and consists of pairs `(i, j)` with `i < j < n`. -/
private theorem card_toTerminalFinset_of_edges {n : ℕ} {es : List (ℕ × ℕ)} (k : ℕ)
    (hnd_es : es.Nodup)
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 < e.2) :
    (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), k⟩).card = es.length + 1 := by
  have hnd : (zeroVertex n :: es.map (fun e ↦ toQVertex n (pairBitList n e))).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨⟨i, j⟩, hij, heq⟩ := List.mem_map.mp hmem
      obtain ⟨hi, _, _⟩ := hvalid (i, j) hij
      have hval := congrFun heq ⟨i, hi⟩
      simp [toQVertex_apply, pairBitList, List.getD_eq_getElem?_getD, hi] at hval
    · refine hnd_es.map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      obtain ⟨h1i, h1j, h1lt⟩ := hvalid e₁ he₁
      obtain ⟨h2i, h2j, h2lt⟩ := hvalid e₂ he₂
      have h1 : toQVertex n (pairBitList n e₁) ⟨e₁.1, h1i⟩ = true := by
        rw [toQVertex_apply, getD_pairBitList h1i]; simp
      have h2 : toQVertex n (pairBitList n e₁) ⟨e₁.2, h1j⟩ = true := by
        rw [toQVertex_apply, getD_pairBitList h1j]; simp
      rw [heq] at h1 h2
      simp only [toQVertex_apply, getD_pairBitList h1i, getD_pairBitList h1j,
        Bool.or_eq_true, decide_eq_true_eq] at h1 h2
      exact Prod.ext (by omega) (by omega)
  let inst : MSAInstance := ⟨n, zeroBitList n :: es.map (pairBitList n), k⟩
  have hset : toTerminalFinset inst =
      (zeroVertex n :: es.map (fun e ↦ toQVertex n (pairBitList n e))).toFinset := by
    ext v
    rw [mem_toTerminalFinset_iff (x := inst)]
    simp only [inst, List.mem_toFinset, List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨t, rfl | ⟨e, he, rfl⟩, rfl⟩
      · exact Or.inl (toQVertex_zeroBitList n)
      · exact Or.inr ⟨e, he, rfl⟩
    · rintro (rfl | ⟨e, he, rfl⟩)
      · exact ⟨zeroBitList n, Or.inl rfl, toQVertex_zeroBitList n⟩
      · exact ⟨pairBitList n e, Or.inr ⟨e, he, rfl⟩, rfl⟩
  change (toTerminalFinset inst).card = es.length + 1
  rw [hset, List.toFinset_card_of_nodup hnd]
  simp

/-- Helper connecting a list `L` of distinct vertices of `G` and its indexed undirected edges `es`
to the level-2 MSA terminal set `R = {0^n} ∪ {x(e) | e ∈ es}`. -/
private theorem vc_iff_level2_of_vertexList (G : Graph) (L : List ℕ) (k : ℕ)
    (hLnd : L.Nodup) (hLsub : ∀ v ∈ L, v ∈ G.vertices)
    (hLedge : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ L ∧ v ∈ L)
    (es : List (ℕ × ℕ))
    (hes : ∀ i j, (i, j) ∈ es ↔ i < L.length ∧ j < L.length ∧ i < j ∧
      G.toSimpleGraph.Adj (L.getD i 0) (L.getD j 0)) :
    (∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card ≤ k) ↔
    optSteinerNodes L.length
      (toTerminalFinset ⟨L.length, zeroBitList L.length :: es.map (pairBitList L.length), k⟩)
        ≤ k := by
  let n := L.length
  let inst : MSAInstance := ⟨n, zeroBitList n :: es.map (pairBitList n), k⟩
  let R := toTerminalFinset inst
  have h0R : zeroVertex n ∈ R := by
    rw [← toQVertex_zeroBitList n]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
  have hlev2 : ∀ t ∈ R, t ≠ zeroVertex n → level t = 2 := by
    intro t ht hne
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    rcases List.mem_cons.mp hbs with rfl | hbs'
    · exact absurd (toQVertex_zeroBitList n) hne
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp hbs'
      obtain ⟨hi, hj, hlt, _⟩ := (hes i j).mp hij
      have hset : (Finset.univ.filter fun c : Fin n ↦
          zeroVertex n c ≠ toQVertex n (pairBitList n (i, j)) c) = {⟨i, hi⟩, ⟨j, hj⟩} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, toQVertex_apply, getD_pairBitList c.isLt, zeroVertex_apply,
          ne_eq, Bool.false_eq, Bool.not_eq_false, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
      rw [level_eq_hammingDist_zero, hammingDist]
      change (Finset.univ.filter fun c : Fin n ↦
        zeroVertex n c ≠ toQVertex n (pairBitList n (i, j)) c).card = 2
      rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  rw [level2_optSteinerNodes_le_iff_exists_vc h0R hlev2 k]
  have hadj_iff : ∀ a b : Fin n,
      (level2Graph R).Adj a b ↔ G.toSimpleGraph.Adj (L.getD a.val 0) (L.getD b.val 0) := by
    intro a b
    constructor
    · rintro ⟨hab, t, htR, hta, htb⟩
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp htR)
      rcases List.mem_cons.mp hbs with rfl | hbs'
      · rw [toQVertex_zeroBitList] at hta; simp at hta
      · obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp hbs'
        obtain ⟨hi, hj, hlt, hadj⟩ := (hes i j).mp hij
        have ha : a.val = i ∨ a.val = j := by
          rw [toQVertex_apply, getD_pairBitList a.isLt] at hta; simpa using hta
        have hb : b.val = i ∨ b.val = j := by
          rw [toQVertex_apply, getD_pairBitList b.isLt] at htb; simpa using htb
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2
        · exact absurd (Fin.ext (h1.trans h2.symm)) hab
        · rwa [h1, h2]
        · rw [h1, h2]; exact hadj.symm
        · exact absurd (Fin.ext (h1.trans h2.symm)) hab
    · intro hadj
      have hne : a ≠ b := by
        intro heq; subst heq; exact G.toSimpleGraph.loopless.irrefl _ hadj
      refine ⟨hne, ?_⟩
      by_cases hlt : a.val < b.val
      · have hij : (a.val, b.val) ∈ es :=
          (hes a.val b.val).mpr ⟨a.isLt, b.isLt, hlt, hadj⟩
        refine ⟨toQVertex n (pairBitList n (a.val, b.val)),
          List.mem_toFinset.mpr (List.mem_map_of_mem
            (List.mem_cons_of_mem _ (List.mem_map_of_mem hij))), ?_, ?_⟩
        · rw [toQVertex_apply, getD_pairBitList a.isLt]; simp
        · rw [toQVertex_apply, getD_pairBitList b.isLt]; simp
      · have hgt : b.val < a.val := by
          have : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
          omega
        have hij : (b.val, a.val) ∈ es :=
          (hes b.val a.val).mpr ⟨b.isLt, a.isLt, hgt, hadj.symm⟩
        refine ⟨toQVertex n (pairBitList n (b.val, a.val)),
          List.mem_toFinset.mpr (List.mem_map_of_mem
            (List.mem_cons_of_mem _ (List.mem_map_of_mem hij))), ?_, ?_⟩
        · rw [toQVertex_apply, getD_pairBitList a.isLt]; simp
        · rw [toQVertex_apply, getD_pairBitList b.isLt]; simp
  constructor
  · rintro ⟨S, hSV, hScov, hScard⟩
    let VC : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ L.getD a.val 0 ∈ S
    have hVC_card : VC.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun a : Fin n ↦ L.getD a.val 0) ?_ ?_
      · intro a ha; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      · intro a _ b _ heq
        dsimp only at heq
        rw [list_getD_eq_getElem _ _ a.isLt, list_getD_eq_getElem _ _ b.isLt] at heq
        exact (List.nodup_iff_injective_getElem.mp hLnd) heq
    refine ⟨VC, ?_, hVC_card.trans hScard⟩
    intro a b hab
    have hadj := (hadj_iff a b).mp hab
    have haV : L.getD a.val 0 ∈ G.vertices := by
      rw [list_getD_eq_getElem _ _ a.isLt]; exact hLsub _ (List.getElem_mem a.isLt)
    have hbV : L.getD b.val 0 ∈ G.vertices := by
      rw [list_getD_eq_getElem _ _ b.isLt]; exact hLsub _ (List.getElem_mem b.isLt)
    rcases hScov _ haV _ hbV hadj with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h2⟩)
  · rintro ⟨VC, hVC, hcard⟩
    let S : Finset ℕ := VC.image fun a : Fin n ↦ L.getD a.val 0
    refine ⟨S, ?_, ?_, Finset.card_image_le.trans hcard⟩
    · intro v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      rw [list_getD_eq_getElem _ _ a.isLt]
      exact hLsub _ (List.getElem_mem a.isLt)
    · intro u hu v hv hadj
      obtain ⟨huL, hvL⟩ := hLedge u hu v hv hadj
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huL
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvL
      have hadj' : (level2Graph R).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
        rw [hadj_iff, list_getD_eq_getElem _ _ hi, list_getD_eq_getElem _ _ hj]
        exact hadj
      rcases hVC hadj' with h1 | h2
      · left
        exact Finset.mem_image.mpr ⟨⟨i, hi⟩, h1, list_getD_eq_getElem _ _ hi⟩
      · right
        exact Finset.mem_image.mpr ⟨⟨j, hj⟩, h2, list_getD_eq_getElem _ _ hj⟩

/-- Equivalence between a vertex cover of size `≤ k` in `G` and `optSteinerNodes ≤ k` for the
level-2 MSA terminal set `{0^n} ∪ {x(e) | e ∈ graphUndirEdges G}`. -/
theorem vc_iff_level2_of_graph (G : Graph) (k : ℕ) :
    (∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card ≤ k) ↔
    optSteinerNodes G.distinctVertices.length
      (toTerminalFinset ⟨G.distinctVertices.length,
        zeroBitList G.distinctVertices.length ::
          (graphUndirEdges G).map (pairBitList G.distinctVertices.length), k⟩) ≤ k :=
  vc_iff_level2_of_vertexList G G.distinctVertices k (Graph.nodup_distinctVertices G)
    (fun _ h ↦ Graph.mem_distinctVertices.mp h)
    (fun _ hu _ hv _ ↦ ⟨Graph.mem_distinctVertices.mpr hu, Graph.mem_distinctVertices.mpr hv⟩)
    (graphUndirEdges G) (fun _ _ ↦ mem_graphUndirEdges_iff)

/-- Correctness of Day et al.'s reduction (`main.tex:626-636`). -/
theorem vcToMSA_mem_iff (y : VertexCoverInstance) :
    vcToMSA y ∈ MSADecision ↔ y ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le, vcToMSA]
  have hlen : y.graph.distinctVertices.length = y.graph.vertices.toFinset.card :=
    Graph.length_distinctVertices y.graph
  split_ifs with hk
  · have hk' : y.k ≤ y.graph.vertices.toFinset.card := by
      rw [← hlen]; exact decide_eq_true_eq.mp hk
    rw [and_iff_right hk', vc_iff_level2_of_graph y.graph y.k, mem_MSADecision_iff]
    have hwf : ∀ t ∈ zeroBitList y.graph.distinctVertices.length ::
        (graphUndirEdges y.graph).map (pairBitList y.graph.distinctVertices.length),
        t.length = y.graph.distinctVertices.length := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact length_zeroBitList _
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht'; exact length_pairBitList _ _
    rw [and_iff_right hwf]
    have hcard := card_toTerminalFinset_of_edges y.k (nodup_graphUndirEdges y.graph)
      (fun e he ↦ by obtain ⟨h1, h2, h3, _⟩ := mem_graphUndirEdges_iff.mp he; exact ⟨h1, h2, h3⟩)
    have hR_same : toTerminalFinset ⟨y.graph.distinctVertices.length,
        zeroBitList y.graph.distinctVertices.length ::
          (graphUndirEdges y.graph).map (pairBitList y.graph.distinctVertices.length),
        y.k + (graphUndirEdges y.graph).length⟩ =
      toTerminalFinset ⟨y.graph.distinctVertices.length,
        zeroBitList y.graph.distinctVertices.length ::
          (graphUndirEdges y.graph).map (pairBitList y.graph.distinctVertices.length), y.k⟩ := rfl
    dsimp only
    rw [hR_same, optSteinerNodes_eq_sub, hcard]
    have hge : (graphUndirEdges y.graph).length ≤ optCost y.graph.distinctVertices.length
        (toTerminalFinset ⟨y.graph.distinctVertices.length,
          zeroBitList y.graph.distinctVertices.length ::
            (graphUndirEdges y.graph).map (pairBitList y.graph.distinctVertices.length), y.k⟩) := by
      obtain ⟨T, hT⟩ := exists_opt_arborescence y.graph.distinctVertices.length _
      rw [← hT, T.cost_eq_verts_card_sub_one]
      have := Finset.card_le_card T.terminals_subset
      omega
    omega
  · have hk' : ¬ (y.k ≤ y.graph.vertices.toFinset.card) := by
      rw [← hlen]; simpa using hk
    exact iff_of_false msaNoInstance_notMem fun ⟨h, _⟩ ↦ hk' h

/-- Correctness of Day et al.'s reduction to `MSASteinerDecision` (`main.tex:638`). -/
theorem vcToMSASteiner_mem_iff (y : VertexCoverInstance) :
    vcToMSASteiner y ∈ MSASteinerDecision ↔ y ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le, vcToMSASteiner]
  have hlen : y.graph.distinctVertices.length = y.graph.vertices.toFinset.card :=
    Graph.length_distinctVertices y.graph
  split_ifs with hk
  · have hk' : y.k ≤ y.graph.vertices.toFinset.card := by
      rw [← hlen]; exact decide_eq_true_eq.mp hk
    rw [and_iff_right hk', vc_iff_level2_of_graph y.graph y.k, mem_MSASteinerDecision_iff]
    let n := y.graph.distinctVertices.length
    have hwf : ∀ t ∈ zeroBitList n :: (graphUndirEdges y.graph).map (pairBitList n),
        t.length = n := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact length_zeroBitList _
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht'; exact length_pairBitList _ _
    have h0R : zeroVertex n ∈ toTerminalFinset
        ⟨n, zeroBitList n :: (graphUndirEdges y.graph).map (pairBitList n), y.k⟩ := by
      rw [← toQVertex_zeroBitList n]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
    rw [and_iff_right hwf, and_iff_right h0R]
  · have hk' : ¬ (y.k ≤ y.graph.vertices.toFinset.card) := by
      rw [← hlen]; simpa using hk
    exact iff_of_false level2NoInstance_notMem_steiner fun ⟨h, _⟩ ↦ hk' h

/-- Correctness of Day et al.'s reduction to `MSAPenaltyDecision` (`main.tex:638`). -/
theorem vcToMSAPenalty_mem_iff (y : VertexCoverInstance) :
    vcToMSAPenalty y ∈ MSAPenaltyDecision ↔ y ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le, vcToMSAPenalty]
  set V := y.graph.distinctVertices
  set A := activeVertices y.graph
  set n := A.length
  set es := activeUndirEdges y.graph
  have hlen : V.length = y.graph.vertices.toFinset.card := Graph.length_distinctVertices y.graph
  have hAssump : HasAssumption1
      (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k + es.length - n⟩) := by
    refine hasAssumption1_iff.mpr fun c ↦ ⟨?_, ?_⟩
    · refine ⟨zeroVertex n, ?_, rfl⟩
      rw [← toQVertex_zeroBitList n]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
    · have hcA : A.getD c.val 0 ∈ A := by
        rw [list_getD_eq_getElem _ _ c.isLt]; exact List.getElem_mem c.isLt
      obtain ⟨huV, v, hvV, hadj⟩ := mem_activeVertices_iff.mp hcA
      have hvA : v ∈ A := mem_activeVertices_iff.mpr ⟨hvV, _, huV, hadj.symm⟩
      obtain ⟨j, hj, hv_eq⟩ := List.mem_iff_getElem.mp hvA
      have hne : c.val ≠ j := by
        intro heq
        have hu_eq : A.getD c.val 0 = v := by
          rw [list_getD_eq_getElem _ _ c.isLt, ← hv_eq]; simp [heq]
        exact y.graph.toSimpleGraph.loopless.irrefl _ (hu_eq ▸ hadj)
      have hv_get : A.getD j 0 = v := by rw [list_getD_eq_getElem _ _ hj, hv_eq]
      by_cases hlt : c.val < j
      · have hij : (c.val, j) ∈ es :=
          mem_activeUndirEdges_iff.mpr ⟨c.isLt, hj, hlt, hv_get.symm ▸ hadj⟩
        refine ⟨toQVertex n (pairBitList n (c.val, j)),
          List.mem_toFinset.mpr (List.mem_map_of_mem
            (List.mem_cons_of_mem _ (List.mem_map_of_mem hij))), ?_⟩
        rw [toQVertex_apply, getD_pairBitList c.isLt]; simp
      · have hij : (j, c.val) ∈ es :=
          mem_activeUndirEdges_iff.mpr ⟨hj, c.isLt, by omega, hv_get.symm ▸ hadj.symm⟩
        refine ⟨toQVertex n (pairBitList n (j, c.val)),
          List.mem_toFinset.mpr (List.mem_map_of_mem
            (List.mem_cons_of_mem _ (List.mem_map_of_mem hij))), ?_⟩
        rw [toQVertex_apply, getD_pairBitList c.isLt]; simp
  have hvc_equiv := vc_iff_level2_of_vertexList y.graph A y.k (nodup_activeVertices y.graph)
    (fun _ h ↦ (mem_activeVertices_iff.mp h).1)
    (fun u hu v hv hadj ↦ ⟨mem_activeVertices_iff.mpr ⟨hu, v, hv, hadj⟩,
      mem_activeVertices_iff.mpr ⟨hv, u, hu, hadj.symm⟩⟩)
    es (fun _ _ ↦ mem_activeUndirEdges_iff)
  have hcard : (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩).card =
      es.length + 1 :=
    card_toTerminalFinset_of_edges y.k (nodup_activeUndirEdges y.graph)
      (fun e he ↦ by obtain ⟨h1, h2, h3, _⟩ := mem_activeUndirEdges_iff.mp he; exact ⟨h1, h2, h3⟩)
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hkV, hn_le⟩ := hcond
    have hk' : y.k ≤ y.graph.vertices.toFinset.card := hlen ▸ hkV
    rw [and_iff_right hk', hvc_equiv, mem_MSAPenaltyDecision_iff]
    have hwf : ∀ t ∈ zeroBitList n :: es.map (pairBitList n), t.length = n := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact length_zeroBitList _
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht'; exact length_pairBitList _ _
    rw [and_iff_right hwf, and_iff_right hAssump]
    have hR_same : toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n),
        y.k + es.length - n⟩ =
      toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩ := rfl
    dsimp only
    change optCost n (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n),
        y.k + es.length - n⟩) ≤ n + (y.k + es.length - n) ↔
      optSteinerNodes n (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩) ≤ y.k
    rw [hR_same, optSteinerNodes_eq_sub, hcard]
    have hge : es.length ≤ optCost n
        (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩) := by
      obtain ⟨T, hT⟩ := exists_opt_arborescence n
        (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩)
      have hcard_le := Finset.card_le_card T.terminals_subset
      have hc : T.verts.card - 1 = optCost n
          (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩) := by
        rw [← T.cost_eq_verts_card_sub_one, hT]
      omega
    omega
  · refine iff_of_false penaltyNoInstance_notMem fun ⟨hk', hvc⟩ ↦ ?_
    have hkV : y.k ≤ V.length := hlen.symm ▸ hk'
    have hst : optSteinerNodes n
        (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩) ≤ y.k :=
      hvc_equiv.mp hvc
    have hR_same : toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n),
        y.k + es.length - n⟩ =
      toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩ := rfl
    have hcost_ge : n ≤ optCost n
        (toTerminalFinset ⟨n, zeroBitList n :: es.map (pairBitList n), y.k⟩) :=
      (le_max_right _ _).trans (lemma_optCost (hR_same ▸ hAssump))
    rw [optSteinerNodes_eq_sub, hcard] at hst
    have hn_le : n ≤ y.k + es.length := by omega
    exact hcond (by simp [hkV, hn_le])

open ComputableInPolyTime in
/-- `graphUndirEdges` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_graphUndirEdges :
    ComputableInPolyTime graphUndirEdges encGraph (encList (encPair encUnary encUnary)) := by
  polytime [graphUndirEdges]

open ComputableInPolyTime in
/-- `activeVertices` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_activeVertices :
    ComputableInPolyTime activeVertices encGraph (encList encNat) := by
  polytime [activeVertices]

open ComputableInPolyTime in
/-- `activeUndirEdges` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_activeUndirEdges :
    ComputableInPolyTime activeUndirEdges encGraph (encList (encPair encUnary encUnary)) := by
  polytime [activeUndirEdges]

open ComputableInPolyTime in
/-- `pairBitList` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pairBitList :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) ↦ pairBitList p.1 p.2)
      (encPair encUnary (encPair encUnary encUnary)) encBits := by
  polytime [pairBitList]

open ComputableInPolyTime in
/-- `vcToMSA` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vcToMSA :
    ComputableInPolyTime vcToMSA encVertexCoverInstance encMSAInstance := by
  unfold vcToMSA
  have hcond : ComputableInPolyTime
      (fun y : VertexCoverInstance ↦ decide (y.k ≤ y.graph.distinctVertices.length))
      encVertexCoverInstance encBool := by
    have hn : ComputableInPolyTime (fun y : VertexCoverInstance ↦ y.graph.distinctVertices.length)
        encVertexCoverInstance encNat :=
      (length_list_binary encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
    exact binary_le' (by fun_prop) hn
  have hyes : ComputableInPolyTime
      (fun y : VertexCoverInstance ↦
        MSAInstance.mk y.graph.distinctVertices.length
          (zeroBitList y.graph.distinctVertices.length ::
            (graphUndirEdges y.graph).map (pairBitList y.graph.distinctVertices.length))
          (y.k + (graphUndirEdges y.graph).length))
      encVertexCoverInstance encMSAInstance := by
    refine computableInPolyTime_msaMk (by polytime) ?_ ?_
    · polytime
    · have hes : ComputableInPolyTime
          (fun y : VertexCoverInstance ↦ (graphUndirEdges y.graph).length)
          encVertexCoverInstance encNat :=
        (length_list_binary (encPair encUnary encUnary)).comp
          (computableInPolyTime_graphUndirEdges.comp (by fun_prop))
      exact binary_add' (by fun_prop) hes
  exact ite' hcond hyes (const msaNoInstance)

open ComputableInPolyTime in
/-- `vcToMSASteiner` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vcToMSASteiner :
    ComputableInPolyTime vcToMSASteiner encVertexCoverInstance encMSAInstance := by
  unfold vcToMSASteiner
  have hcond : ComputableInPolyTime
      (fun y : VertexCoverInstance ↦ decide (y.k ≤ y.graph.distinctVertices.length))
      encVertexCoverInstance encBool := by
    have hn : ComputableInPolyTime (fun y : VertexCoverInstance ↦ y.graph.distinctVertices.length)
        encVertexCoverInstance encNat :=
      (length_list_binary encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
    exact binary_le' (by fun_prop) hn
  have hyes : ComputableInPolyTime
      (fun y : VertexCoverInstance ↦
        MSAInstance.mk y.graph.distinctVertices.length
          (zeroBitList y.graph.distinctVertices.length ::
            (graphUndirEdges y.graph).map (pairBitList y.graph.distinctVertices.length))
          y.k)
      encVertexCoverInstance encMSAInstance :=
    computableInPolyTime_msaMk (by polytime) (by polytime) (by fun_prop)
  exact ite' hcond hyes (const level2NoInstance)

open ComputableInPolyTime in
/-- `vcToMSAPenalty` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vcToMSAPenalty :
    ComputableInPolyTime vcToMSAPenalty encVertexCoverInstance encMSAInstance := by
  unfold vcToMSAPenalty
  have hVlen : ComputableInPolyTime (fun y : VertexCoverInstance ↦ y.graph.distinctVertices.length)
      encVertexCoverInstance encNat :=
    (length_list_binary encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hAlen : ComputableInPolyTime (fun y : VertexCoverInstance ↦ (activeVertices y.graph).length)
      encVertexCoverInstance encNat :=
    (length_list_binary encNat).comp
      (computableInPolyTime_activeVertices.comp (by fun_prop))
  have hElen : ComputableInPolyTime
      (fun y : VertexCoverInstance ↦ (activeUndirEdges y.graph).length)
      encVertexCoverInstance encNat :=
    (length_list_binary (encPair encUnary encUnary)).comp
      (computableInPolyTime_activeUndirEdges.comp (by fun_prop))
  have hsum : ComputableInPolyTime
      (fun y : VertexCoverInstance ↦ y.k + (activeUndirEdges y.graph).length)
      encVertexCoverInstance encNat := binary_add' (by fun_prop) hElen
  have hcond : ComputableInPolyTime
      (fun y : VertexCoverInstance ↦
        decide (y.k ≤ y.graph.distinctVertices.length) &&
          decide ((activeVertices y.graph).length ≤ y.k + (activeUndirEdges y.graph).length))
      encVertexCoverInstance encBool :=
    (by polytime : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
      (encPair encBool encBool) encBool).comp
      (pair (binary_le' (by fun_prop) hVlen) (binary_le' hAlen hsum))
  have hyes : ComputableInPolyTime
      (fun y : VertexCoverInstance ↦
        MSAInstance.mk (activeVertices y.graph).length
          (zeroBitList (activeVertices y.graph).length ::
            (activeUndirEdges y.graph).map (pairBitList (activeVertices y.graph).length))
          (y.k + (activeUndirEdges y.graph).length - (activeVertices y.graph).length))
      encVertexCoverInstance encMSAInstance :=
    computableInPolyTime_msaMk (by polytime) (by polytime) (binary_sub' hsum hAlen)
  exact ite' hcond hyes (const penaltyNoInstance)

/-- **`MSADecision` is `NP`-hard** (Day et al. reduction from `VertexCover`, `main.tex:626-636`). -/
theorem msa_npHard : NPHard encMSAInstance MSADecision :=
  VertexCover_npHard.trans
    ⟨vcToMSA, computableInPolyTime_vcToMSA, fun y ↦ (vcToMSA_mem_iff y).symm⟩

/-- **`MSADecision` is `NP`-complete** (`main.tex:620-639`). -/
theorem msa_npComplete : NPComplete encMSAInstance MSADecision :=
  ⟨msa_mem_NP, msa_npHard⟩

/-- **`MSASteinerDecision` is `NP`-hard** (`main.tex:638`). -/
theorem msaSteiner_npHard : NPHard encMSAInstance MSASteinerDecision :=
  VertexCover_npHard.trans
    ⟨vcToMSASteiner, computableInPolyTime_vcToMSASteiner, fun y ↦ (vcToMSASteiner_mem_iff y).symm⟩

/-- **`MSAPenaltyDecision` is `NP`-hard** (`main.tex:638`). -/
theorem msaPenalty_npHard : NPHard encMSAInstance MSAPenaltyDecision :=
  VertexCover_npHard.trans
    ⟨vcToMSAPenalty, computableInPolyTime_vcToMSAPenalty, fun y ↦ (vcToMSAPenalty_mem_iff y).symm⟩

/-- Polynomial-time reduction from `MSASteinerDecision` to `MSADecision` (proving `∈ NP`). -/
@[expose] def msaSteinerToMSA (x : MSAInstance) : MSAInstance :=
  if msaWellFormedBool x && x.terminals.any (fun t ↦ decide (t = zeroBitList x.dim)) then
    ⟨x.dim, x.terminals,
      x.budget + (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).length - 1⟩
  else
    msaNoInstance

/-- Executable check for Assumption 1 on an `MSAInstance` (`∀ c < m, ∃ t₀ t₁, t₀[c]=0 ∧ t₁[c]=1`).
-/
@[expose] def hasAssumption1Bool (x : MSAInstance) : Bool :=
  (List.range x.dim).all fun c ↦
    x.terminals.any (fun t ↦ !t.getD c false) && x.terminals.any (fun t ↦ t.getD c false)

/-- Polynomial-time reduction from `MSAPenaltyDecision` to `MSADecision` (proving `∈ NP`). -/
@[expose] def msaPenaltyToMSA (x : MSAInstance) : MSAInstance :=
  if msaWellFormedBool x && hasAssumption1Bool x then
    ⟨x.dim, x.terminals, x.dim + x.budget⟩
  else
    msaNoInstance

theorem hasAssumption1Bool_eq_true_iff (x : MSAInstance) :
    hasAssumption1Bool x = true ↔ HasAssumption1 (toTerminalFinset x) := by
  rw [hasAssumption1_iff]
  simp only [hasAssumption1Bool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    List.any_eq_true, Bool.not_eq_true']
  constructor
  · intro h c
    obtain ⟨⟨t0, ht0, h0⟩, ⟨t1, ht1, h1⟩⟩ := h c.val c.isLt
    exact ⟨⟨toQVertex x.dim t0, List.mem_toFinset.mpr (List.mem_map_of_mem ht0), h0⟩,
      ⟨toQVertex x.dim t1, List.mem_toFinset.mpr (List.mem_map_of_mem ht1), h1⟩⟩
  · intro h c hc
    obtain ⟨⟨v0, hv0, h0⟩, ⟨v1, hv1, h1⟩⟩ := h ⟨c, hc⟩
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv0)
    obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv1)
    exact ⟨⟨t0, ht0, h0⟩, ⟨t1, ht1, h1⟩⟩

private theorem card_toTerminalFinset_eq_eraseDups {x : MSAInstance}
    (hwf : ∀ t ∈ x.terminals, t.length = x.dim) :
    (toTerminalFinset x).card = (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).length := by
  let dedup := x.terminals.eraseDupsBy fun a b ↦ decide (a = b)
  have hnd : (dedup.map (toQVertex x.dim)).Nodup := by
    refine (List.nodup_eraseDupsBy_eq x.terminals).map_on ?_
    intro a ha b hb heq
    have ha' := List.mem_eraseDupsBy_eq.mp ha
    have hb' := List.mem_eraseDupsBy_eq.mp hb
    rw [← toBitList_toQVertex (hwf a ha'), ← toBitList_toQVertex (hwf b hb'), heq]
  have hset : toTerminalFinset x = (dedup.map (toQVertex x.dim)).toFinset := by
    ext v
    simp only [mem_toTerminalFinset_iff, dedup, List.mem_toFinset, List.mem_map,
      List.mem_eraseDupsBy_eq]
  rw [hset, List.toFinset_card_of_nodup hnd, List.length_map]

theorem msaSteinerToMSA_mem_iff (x : MSAInstance) :
    msaSteinerToMSA x ∈ MSADecision ↔ x ∈ MSASteinerDecision := by
  unfold msaSteinerToMSA
  split_ifs with h
  · simp only [Bool.and_eq_true, msaWellFormedBool_eq_true_iff, List.any_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hwf, ⟨z, hz, rfl⟩⟩ := h
    have h0 : zeroVertex x.dim ∈ toTerminalFinset x := by
      rw [← toQVertex_zeroBitList x.dim]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
    rw [mem_MSADecision_iff, mem_MSASteinerDecision_iff, and_iff_right hwf, and_iff_right hwf,
      and_iff_right h0]
    dsimp only
    have hR_same : toTerminalFinset ⟨x.dim, x.terminals,
        x.budget + (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).length - 1⟩ =
        toTerminalFinset x := rfl
    rw [hR_same, optSteinerNodes_eq_sub, card_toTerminalFinset_eq_eraseDups hwf]
    have hpos : 1 ≤ (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).length := by
      rw [← card_toTerminalFinset_eq_eraseDups hwf]
      exact Finset.one_le_card.mpr ⟨zeroVertex x.dim, h0⟩
    have hge : (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).length - 1 ≤
        optCost x.dim (toTerminalFinset x) := by
      obtain ⟨T, hT⟩ := exists_opt_arborescence x.dim (toTerminalFinset x)
      rw [← hT, T.cost_eq_verts_card_sub_one, ← card_toTerminalFinset_eq_eraseDups hwf]
      have := Finset.card_le_card T.terminals_subset
      omega
    omega
  · refine iff_of_false msaNoInstance_notMem fun hx ↦ h ?_
    obtain ⟨hwf, h0, _⟩ := mem_MSASteinerDecision_iff.mp hx
    simp only [Bool.and_eq_true, msaWellFormedBool_eq_true_iff, List.any_eq_true,
      decide_eq_true_eq]
    refine ⟨hwf, ?_⟩
    obtain ⟨bs, hbs, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h0)
    refine ⟨bs, hbs, ?_⟩
    rw [← toBitList_toQVertex (hwf bs hbs), heq]
    exact toBitList_zeroVertex x.dim

theorem msaPenaltyToMSA_mem_iff (x : MSAInstance) :
    msaPenaltyToMSA x ∈ MSADecision ↔ x ∈ MSAPenaltyDecision := by
  unfold msaPenaltyToMSA
  split_ifs with h
  · simp only [Bool.and_eq_true, msaWellFormedBool_eq_true_iff,
      hasAssumption1Bool_eq_true_iff] at h
    obtain ⟨hwf, hA⟩ := h
    rw [mem_MSADecision_iff, mem_MSAPenaltyDecision_iff, and_iff_right hwf, and_iff_right hwf,
      and_iff_right hA]
    rfl
  · refine iff_of_false msaNoInstance_notMem fun hx ↦ h ?_
    obtain ⟨hwf, hA, _⟩ := mem_MSAPenaltyDecision_iff.mp hx
    simp only [Bool.and_eq_true, msaWellFormedBool_eq_true_iff, hasAssumption1Bool_eq_true_iff]
    exact ⟨hwf, hA⟩

open ComputableInPolyTime in
/-- `hasAssumption1Bool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hasAssumption1Bool :
    ComputableInPolyTime hasAssumption1Bool encMSAInstance encBool := by
  polytime [hasAssumption1Bool]

open ComputableInPolyTime in
/-- **`MSASteinerDecision` is in `NP`**, hence **`NP`-complete** (`main.tex:638`). -/
theorem msaSteiner_npComplete : NPComplete encMSAInstance MSASteinerDecision := by
  refine ⟨?_, msaSteiner_npHard⟩
  have hred : ComputableInPolyTime msaSteinerToMSA encMSAInstance encMSAInstance := by
    unfold msaSteinerToMSA
    have hcond : ComputableInPolyTime
        (fun x : MSAInstance ↦
          msaWellFormedBool x && x.terminals.any (fun t ↦ decide (t = zeroBitList x.dim)))
        encMSAInstance encBool := by polytime
    have hdedup : ComputableInPolyTime
        (fun x : MSAInstance ↦ x.terminals.eraseDupsBy fun a b ↦ decide (a = b))
        encMSAInstance (encList encBits) :=
      eraseDupsByWithInput computableInPolyTime_msaTerminals (by polytime)
    have hlen : ComputableInPolyTime
        (fun x : MSAInstance ↦ (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).length)
        encMSAInstance encNat :=
      (length_list_binary encBits).comp hdedup
    have hbud : ComputableInPolyTime
        (fun x : MSAInstance ↦
          x.budget + (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).length - 1)
        encMSAInstance encNat :=
      binary_sub' (binary_add' computableInPolyTime_msaBudget hlen) (const 1)
    exact ite' hcond
      (computableInPolyTime_msaMk computableInPolyTime_msaDim
        computableInPolyTime_msaTerminals hbud)
      (const msaNoInstance)
  exact PolyTimeReducible.mem_NP
    ⟨msaSteinerToMSA, hred, fun x ↦ (msaSteinerToMSA_mem_iff x).symm⟩ msa_mem_NP

open ComputableInPolyTime in
/-- **`MSAPenaltyDecision` is in `NP`**, hence **`NP`-complete** (`main.tex:638`). -/
theorem msaPenalty_npComplete : NPComplete encMSAInstance MSAPenaltyDecision := by
  refine ⟨?_, msaPenalty_npHard⟩
  have hred : ComputableInPolyTime msaPenaltyToMSA encMSAInstance encMSAInstance := by
    unfold msaPenaltyToMSA
    have hcond : ComputableInPolyTime
        (fun x : MSAInstance ↦ msaWellFormedBool x && hasAssumption1Bool x)
        encMSAInstance encBool := by polytime
    have hbud : ComputableInPolyTime (fun x : MSAInstance ↦ x.dim + x.budget)
        encMSAInstance encNat :=
      binary_add' (unary_to_binary.comp computableInPolyTime_msaDim) computableInPolyTime_msaBudget
    exact ite' hcond
      (computableInPolyTime_msaMk computableInPolyTime_msaDim
        computableInPolyTime_msaTerminals hbud)
      (const msaNoInstance)
  exact PolyTimeReducible.mem_NP
    ⟨msaPenaltyToMSA, hred, fun x ↦ (msaPenaltyToMSA_mem_iff x).symm⟩ msa_mem_NP

end Papers.arxiv_2110_02830
