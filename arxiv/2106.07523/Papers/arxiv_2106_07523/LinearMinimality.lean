module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07523.MinimalAlgo

/-!
# Linear-Time Frontier Execution and Complexity Bound for Algorithm 7.1

Formalizes the concrete 4-phase frontier-traversal execution of Algorithm 7.1 (`frontierRound`,
`runFrontierBFS`, `parentTowards`, `traceParentPath`, `algMiniExec`, `algMiniExecVisited`),
proves exact set equality with `algMini1` (`algMiniExecVisited_eq_algMini1`), and establishes the
Proposition 7.2 (Section 7) linear worst-case step bound `algMiniStepCount ≤ 10 * |V| + 2`
(contrasting with the exponential subset search of Appendix D.2, `fig:comp`).
-/

public section

namespace Papers.arxiv_2106_07523

open Function ProbabilityTheory Relation Set SimpleGraph

/-! ### Linear-Time Frontier Execution and Complexity Bound -/

/-- One round of a finite visited-frontier breadth-first traversal with per-vertex step cost. -/
def frontierRound {U : Type*} [DecidableEq U] (nbrs : U → Finset U) (cost : U → ℕ)
    (st : Finset U × Finset U × ℕ) : Finset U × Finset U × ℕ :=
  if st.2.1.Nonempty then
    let next := st.2.1.biUnion nbrs \ st.1
    (st.1 ∪ next, next, st.2.2 + ∑ u ∈ st.2.1, cost u)
  else st

/-- Execute `Fintype.card U` frontier rounds starting from `seed` with initial step count
`initSteps`. -/
def runFrontierBFS {U : Type*} [Fintype U] [DecidableEq U] (nbrs : U → Finset U) (cost : U → ℕ)
    (seed : Finset U) (initSteps : ℕ) : Finset U × Finset U × ℕ :=
  (frontierRound nbrs cost)^[Fintype.card U] (seed, seed, initSteps)

/-- Exact reachability and linear-cost characterization of `runFrontierBFS`. -/
theorem runFrontierBFS_spec {U : Type*} [Fintype U] [DecidableEq U] (nbrs : U → Finset U)
    (cost : U → ℕ) (seed : Finset U) (initSteps : ℕ) :
    let res := runFrontierBFS nbrs cost seed initSteps
    res.2.1 = ∅ ∧
      (res.1 : Set U) = {y : U | ∃ x ∈ seed, ReflTransGen (fun a b ↦ b ∈ nbrs a) x y} ∧
      res.2.2 = initSteps + ∑ u ∈ res.1, cost u := by
  let st : ℕ → Finset U × Finset U × ℕ :=
    fun k ↦ (frontierRound nbrs cost)^[k] (seed, seed, initSteps)
  let Reach : Set U := {y : U | ∃ x ∈ seed, ReflTransGen (fun a b ↦ b ∈ nbrs a) x y}
  have hinv : ∀ k : ℕ, (st k).2.1 ⊆ (st k).1 ∧ ((st k).1 : Set U) ⊆ Reach ∧
      (∀ x ∈ (st k).1 \ (st k).2.1, nbrs x ⊆ (st k).1) ∧
      (st k).2.2 = initSteps + ∑ u ∈ (st k).1 \ (st k).2.1, cost u := fun k ↦ by
    induction k with
    | zero => exact ⟨Finset.Subset.refl _, fun x hx ↦ ⟨x, hx, .refl⟩, by simp [st], by simp [st]⟩
    | succ k ih =>
      rw [show st (k + 1) = frontierRound nbrs cost (st k) from
        Function.iterate_succ_apply' _ _ _]; unfold frontierRound
      by_cases hne : (st k).2.1.Nonempty
      · simp only [hne, ↓reduceIte]
        let next := (st k).2.1.biUnion nbrs \ (st k).1
        have hsdiff : ((st k).1 ∪ next) \ next = (st k).1 :=
          Finset.union_sdiff_cancel_right Finset.disjoint_sdiff
        refine ⟨Finset.subset_union_right, fun y hy ↦ ?_, ?_, ?_⟩
        · rcases Finset.mem_union.mp hy with hyV | hyN
          · exact ih.2.1 hyV
          · obtain ⟨x, hxF, hxy⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hyN).1
            obtain ⟨x₀, hx₀, hr⟩ := ih.2.1 (ih.1 hxF); exact ⟨x₀, hx₀, hr.tail hxy⟩
        · rw [hsdiff]; intro x hxV y hxy
          by_cases hxF : x ∈ (st k).2.1
          · exact if hyV : y ∈ (st k).1 then Finset.mem_union_left _ hyV
              else Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxF, hxy⟩, hyV⟩)
          · exact Finset.mem_union_left _ (ih.2.2.1 x (Finset.mem_sdiff.mpr ⟨hxV, hxF⟩) hxy)
        · rw [hsdiff, ih.2.2.2, add_assoc, Finset.sum_sdiff ih.1]
      · simp only [hne, ↓reduceIte]; exact ih
  have hempty : (st (Fintype.card U)).2.1 = ∅ := by
    by_contra hne'
    have hne := Finset.nonempty_iff_ne_empty.mpr hne'
    have hall_ne : ∀ k ≤ Fintype.card U, (st k).2.1.Nonempty := fun k hk ↦ by_contra fun hk0 ↦ by
      have hfix : ∀ m, st (k + m) = st k := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [← Nat.add_assoc, show st (k + m + 1) = frontierRound nbrs cost (st (k + m)) from
            Function.iterate_succ_apply' _ _ _, ih]; unfold frontierRound; simp [hk0]
      have heq := hfix (Fintype.card U - k); rw [Nat.add_sub_of_le hk] at heq; exact hk0 (heq ▸ hne)
    have hgrow : ∀ k ≤ Fintype.card U, k ≤ ((st k).1 \ (st k).2.1).card := fun k ↦ by
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk; have hkne := hall_ne k (by omega)
        have hsdiff : (st (k + 1)).1 \ (st (k + 1)).2.1 = (st k).1 := by
          rw [show st (k + 1) = frontierRound nbrs cost (st k) from
            Function.iterate_succ_apply' _ _ _]; unfold frontierRound; simp only [hkne, ↓reduceIte]
          exact Finset.union_sdiff_cancel_right Finset.disjoint_sdiff
        have := Finset.card_sdiff_add_card_eq_card (hinv k).1
        have := Finset.Nonempty.card_pos hkne; have := ih (by omega); rw [hsdiff]; omega
    have := hgrow (Fintype.card U) le_rfl
    have := Finset.card_sdiff_add_card_eq_card (hinv (Fintype.card U)).1
    have := Finset.Nonempty.card_pos hne
    have : (st (Fintype.card U)).1.card ≤ Fintype.card U := Finset.card_le_univ _; omega
  obtain ⟨-, hsub, hclosed, hcost⟩ := hinv (Fintype.card U)
  rw [hempty, Finset.sdiff_empty] at hclosed hcost
  refine ⟨hempty, Subset.antisymm hsub ?_, hcost⟩
  rintro y ⟨x, hx, hxy⟩; change y ∈ (st (Fintype.card U)).1
  induction hxy with
  | refl =>
    have hmono : ∀ k, seed ⊆ (st k).1 := fun k ↦ by
      induction k with
      | zero => exact Finset.Subset.refl _
      | succ k ih =>
        rw [show st (k + 1) = frontierRound nbrs cost (st k) from
          Function.iterate_succ_apply' _ _ _]
        unfold frontierRound; split_ifs <;> [exact ih.trans Finset.subset_union_left; exact ih]
    exact hmono _ hx
  | @tail b c _ hstep ih => exact hclosed b ih hstep

/-- Parent pointer towards `r` on the tree `(H.induce (H.district r)).bidir`. -/
noncomputable def parentTowards {U : Type*} {H : MixedGraph U} {r : U}
    (hTr : (H.induce (H.district r)).bidir.IsTree) (u : U) : U :=
  @dite _ (u ∈ H.district r) (Classical.dec _)
    (fun hu ↦ (hTr.treeParent ⟨r, H.self_mem_district r⟩ ⟨u, hu⟩).1) (fun _ ↦ u)

@[simp] private lemma parentTowards_of_mem {U : Type*} {H : MixedGraph U} {r : U}
    (hTr : (H.induce (H.district r)).bidir.IsTree) {u : U} (hu : u ∈ H.district r) :
    parentTowards hTr u = (hTr.treeParent ⟨r, H.self_mem_district r⟩ ⟨u, hu⟩).1 := by
  unfold parentTowards; exact dite_eq_left_of_eq_true (eq_true hu)

/-- Trace `parentTowards hTr` from `a` up to `r`, returning `(pathFinset, pointerSteps)`. -/
noncomputable def traceParentPath {U : Type*} [DecidableEq U] {H : MixedGraph U}
    {r : U} (hTr : (H.induce (H.district r)).bidir.IsTree) (a : U) : Finset U × ℕ :=
  @dite _ (a ∈ H.district r) (Classical.dec _)
    (fun ha ↦
      let d := (H.induce (H.district r)).bidir.dist ⟨r, H.self_mem_district r⟩ ⟨a, ha⟩
      ((Finset.range (d + 1)).image (fun k ↦ (parentTowards hTr)^[k] a), d))
    (fun _ ↦ (∅, 0))

@[simp] private lemma traceParentPath_of_mem {U : Type*} [DecidableEq U]
    {H : MixedGraph U} {r : U} (hTr : (H.induce (H.district r)).bidir.IsTree) {a : U}
    (ha : a ∈ H.district r) : traceParentPath hTr a =
      (let d := (H.induce (H.district r)).bidir.dist ⟨r, H.self_mem_district r⟩ ⟨a, ha⟩
       ((Finset.range (d + 1)).image (fun k ↦ (parentTowards hTr)^[k] a), d)) := by
  unfold traceParentPath; exact dite_eq_left_of_eq_true (eq_true ha)

@[simp] private lemma traceParentPath_of_notMem {U : Type*} [DecidableEq U]
    {H : MixedGraph U} {r : U} (hTr : (H.induce (H.district r)).bidir.IsTree) {a : U}
    (ha : a ∉ H.district r) : traceParentPath hTr a = (∅, 0) := by
  unfold traceParentPath; exact dite_eq_right_of_eq_false (eq_false ha)

private lemma traceParentPath_spec {U : Type*} [Fintype U] [DecidableEq U] {H : MixedGraph U}
    {r : U} (hTr : (H.induce (H.district r)).bidir.IsTree) (a : U) :
    ((traceParentPath hTr a).1 : Set U) = districtPathVertices hTr a ∧
      (traceParentPath hTr a).2 ≤ Fintype.card U - 1 := by
  classical
  by_cases ha : a ∈ H.district r
  · rw [traceParentPath_of_mem hTr ha, districtPathVertices_of_mem hTr ha]; dsimp only
    let rC : H.district r := ⟨r, H.self_mem_district r⟩; let aC : H.district r := ⟨a, ha⟩
    let d := (H.induce (H.district r)).bidir.dist rC aC
    have hiter : ∀ k (x : H.district r),
        (parentTowards hTr)^[k] x.1 = ((hTr.treeParent rC)^[k] x).1 := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          parentTowards_of_mem hTr x.2, ih (hTr.treeParent rC x)]
    have hpath_eq : ∀ n (x : H.district r), (H.induce (H.district r)).bidir.dist rC x = n →
        (Finset.image (fun k ↦ ((hTr.treeParent rC)^[k] x).1) (Finset.range (n + 1)) : Set U) =
          Subtype.val '' treePathVertices hTr x rC := by
      intro n; induction n with
      | zero =>
        intro x hx; have hxr := (hTr.connected.dist_eq_zero_iff.mp hx).symm; subst hxr
        ext; simp [treePathVertices_self]
      | succ n ih =>
        intro x hx; have hne : x ≠ rC := fun h ↦ by simp [h] at hx
        have hlen := hTr.vertexLength_treeParent_add_one hne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
        have hsplit : treePathVertices hTr x rC =
            insert x (treePathVertices hTr (hTr.treeParent rC x) rC) := by
          ext u; rw [treePathVertices_comm hTr x rC, treePathVertices_comm hTr _ rC,
            mem_treePathVertices_iff, Set.mem_insert_iff, mem_treePathVertices_iff,
            ← hTr.isAncestor_def, ← hTr.isAncestor_def]
          exact hTr.isAncestor_iff_eq_or_isAncestor_treeParent hne
        rw [hsplit, Set.image_insert_eq, ← ih (hTr.treeParent rC x) (by omega)]
        ext z; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_insert_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, hk, rfl⟩; rcases k with _ | j
          · exact .inl rfl
          · exact .inr ⟨j, by omega,
              (congrArg Subtype.val (Function.iterate_succ_apply _ j x)).symm⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨j + 1, by omega, congrArg Subtype.val (Function.iterate_succ_apply _ j x)⟩
    have hiterA : ∀ k, (parentTowards hTr)^[k] a = ((hTr.treeParent rC)^[k] aC).1 :=
      fun k ↦ hiter k aC
    refine ⟨by simp_rw [hiterA]; exact hpath_eq d aC rfl, ?_⟩
    change d ≤ Fintype.card U - 1
    have hcard : (hTr.uniquePath rC aC).support.toFinset.card = d + 1 := by
      rw [List.toFinset_card_of_nodup (hTr.uniquePath_isPath rC aC).support_nodup,
        SimpleGraph.Walk.length_support, hTr.uniquePath_length_eq_dist]
    have : (hTr.uniquePath rC aC).support.toFinset.card ≤ Fintype.card (H.district r) :=
      Finset.card_le_univ _
    have : Fintype.card (H.district r) ≤ Fintype.card U :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective; omega
  · simp [ha]

private def bfsBidirDistrict {U : Type*} [Fintype U] [DecidableEq U] (H : MixedGraph U)
    [DecidableRel H.bidir.Adj] (r : U) : Finset U × Finset U × ℕ :=
  runFrontierBFS (fun u ↦ H.bidir.neighborFinset u)
    (fun u ↦ (H.bidir.neighborFinset u).card) {r} 1

private lemma bfsDistrict_visited_eq {U : Type*} [Fintype U] [DecidableEq U] (H : MixedGraph U)
    [DecidableRel H.bidir.Adj] (r : U) :
    ((bfsBidirDistrict H r).1 : Set U) = H.district r := by
  unfold bfsBidirDistrict; rw [(runFrontierBFS_spec _ _ _ _).2.1]; ext y; constructor
  · rintro ⟨x, hx, h⟩; rcases Finset.mem_singleton.mp hx with rfl; rw [H.mem_district_iff]
    induction h with
    | refl => exact .refl _
    | @tail _ _ _ hs ih => exact ih.trans ((H.bidir.mem_neighborFinset _ _).mp hs).reachable
  · intro hy; obtain ⟨p⟩ := H.mem_district_iff.mp hy; clear hy
    refine ⟨r, Finset.mem_singleton_self r, ?_⟩
    induction p with
    | nil => exact .refl
    | cons hadj _ ih => exact .head ((H.bidir.mem_neighborFinset _ _).mpr hadj) ih

private noncomputable def algMiniMainNbrs {U : Type*} [Fintype U] [DecidableEq U]
    {H : MixedGraph U} [DecidableRel H.dir.Adj] [DecidableRel H.bidir.Adj] {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) : U → Finset U := fun u ↦
  Finset.univ.filter (fun c ↦ H.dir.Adj u c) ∪
    if u ∈ (bfsBidirDistrict H v).1 then {parentTowards hTv u} else ∅

/-- Concrete 4-phase frontier execution of Algorithm 7.1, returning `(visitedFinset, totalSteps)`.
-/
noncomputable def algMiniExec {U : Type*} [Fintype U] [DecidableEq U] {H : MixedGraph U}
    [DecidableRel H.dir.Adj] [DecidableRel H.bidir.Adj] {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (w : U) : Finset U × ℕ :=
  let phase1v := bfsBidirDistrict H v
  let initPair : Finset U × ℕ :=
    if hw : w ∈ phase1v.1 then
      let phase1w := bfsBidirDistrict H w
      let ancV := runFrontierBFS (fun u ↦ Finset.univ.filter (fun p ↦ H.dir.Adj p u))
        (fun u ↦ H.dir.inDegree u) {v} 1
      let ancW := runFrontierBFS (fun u ↦ Finset.univ.filter (fun p ↦ H.dir.Adj p u))
        (fun u ↦ H.dir.inDegree u) {w} 1
      let br := canonicalBridge H v w
      have hw' : w ∈ H.district v := by
        have hwS : w ∈ (phase1v.1 : Set U) := hw; rwa [bfsDistrict_visited_eq H v] at hwS
      let hTw : (H.induce (H.district w)).bidir.IsTree := (H.district_eq_of_mem hw').symm ▸ hTv
      let trV := traceParentPath hTv br.1; let trW := traceParentPath hTw br.2
      ({br.1, br.2} ∪ trV.1 ∪ trW.1,
        phase1v.2.2 + phase1w.2.2 + ancV.2.2 + ancW.2.2 + H.bidir.edgeFinset.card + trV.2 + trW.2)
    else ({v, w}, phase1v.2.2)
  let phase4 := runFrontierBFS (algMiniMainNbrs hTv) (fun u ↦ H.dir.outDegree u + 1)
    initPair.1 initPair.2
  (phase4.1, phase4.2.2)

/-- Visited vertex set produced by `algMiniExec`. -/
noncomputable def algMiniExecVisited {U : Type*} [Fintype U] [DecidableEq U] {H : MixedGraph U}
    [DecidableRel H.dir.Adj] [DecidableRel H.bidir.Adj] {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (w : U) : Set U :=
  ((algMiniExec hTv w).1 : Set U)

/-- Total elementary step count of `algMiniExec`. -/
noncomputable def algMiniStepCount {U : Type*} [Fintype U] [DecidableEq U] {H : MixedGraph U}
    [DecidableRel H.dir.Adj] [DecidableRel H.bidir.Adj] {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (w : U) : ℕ :=
  (algMiniExec hTv w).2

/-- **Exact Output Agreement (`algMiniExecVisited = algMini1`)**: the concrete 4-phase frontier
execution produces the exact same minimal set as `algMini1`. -/
theorem algMiniExecVisited_eq_algMini1 {U : Type*} [Fintype U] [DecidableEq U] {H : MixedGraph U}
    [DecidableRel H.dir.Adj] [DecidableRel H.bidir.Adj] {v w : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree)
    (hif_forest : w ∈ H.district v → v ≠ w ∧ IsConvergingForest H.dir {v, w}) :
    algMiniExecVisited hTv w = algMini1 hTv w := by
  unfold algMiniExecVisited algMiniExec; dsimp only
  have hdistV : ((bfsBidirDistrict H v).1 : Set U) = H.district v := bfsDistrict_visited_eq H v
  have hw_iff : w ∈ (bfsBidirDistrict H v).1 ↔ w ∈ H.district v := by rw [← hdistV]; rfl
  have hmain_eq : ∀ (seed : Finset U) (n : ℕ),
      (∀ x ∈ (seed : Set U), districtPathVertices hTv x ⊆ (seed : Set U)) →
      ((runFrontierBFS (algMiniMainNbrs hTv) (fun u ↦ H.dir.outDegree u + 1) seed n).1 : Set U) =
        algMiniLoop hTv (seed : Set U) := fun seed n hpathS ↦ by
    obtain ⟨hW₀W, hdescW, hpathW, hminLoop⟩ := algMiniLoop_properties hTv hpathS
    rw [(runFrontierBFS_spec (algMiniMainNbrs hTv) _ seed n).2.1]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨x, hx, hxy⟩
      induction hxy with
      | refl => exact hW₀W hx
      | @tail m z _ hmz ih =>
        rcases Finset.mem_union.mp hmz with hdir | hpar
        · exact hdescW ▸ H.mem_descendants_iff.mpr ⟨m, ih, .single (Finset.mem_filter.mp hdir).2⟩
        · by_cases hm : m ∈ (bfsBidirDistrict H v).1
          · simp only [hm, ↓reduceIte, Finset.mem_singleton] at hpar; subst hpar
            have hmC : m ∈ H.district v := by rw [← hdistV]; exact hm
            refine hpathW m ih ?_
            rw [parentTowards_of_mem hTv hmC, districtPathVertices_of_mem hTv hmC]
            refine ⟨hTv.treeParent ⟨v, H.self_mem_district v⟩ ⟨m, hmC⟩, ?_, rfl⟩
            rw [treePathVertices_comm hTv, mem_treePathVertices_iff, ← hTv.isAncestor_def]
            by_cases hmv : (⟨m, hmC⟩ : H.district v) = ⟨v, H.self_mem_district v⟩
            · rw [hmv, hTv.treeParent_root]; exact hTv.isAncestor_refl _ _
            · exact hTv.treeParent_isAncestor hmv
          · simp [hm] at hpar
    · let RSet : Set U :=
        {y : U | ∃ x ∈ seed, ReflTransGen (fun a b ↦ b ∈ algMiniMainNbrs hTv a) x y}
      have hdescR : H.descendants RSet = RSet := Subset.antisymm
        (fun y hy ↦ by
          obtain ⟨x, ⟨x₀, hx₀, hr₀⟩, hxy⟩ := H.mem_descendants_iff.mp hy; clear hy
          refine ⟨x₀, hx₀, ?_⟩
          induction hxy with
          | refl => exact hr₀
          | @tail _ _ _ hadj ih =>
            exact ih.tail (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)))
        (H.subset_descendants RSet)
      refine hminLoop RSet (fun x hx ↦ ⟨x, hx, .refl⟩) hdescR fun x hxR ↦ ?_
      by_cases hxC : x ∈ H.district v
      · rw [← (traceParentPath_spec hTv x).1, traceParentPath_of_mem hTv hxC]; dsimp only
        have hsub : ∀ j, (parentTowards hTv)^[j] x =
            ((hTv.treeParent ⟨v, H.self_mem_district v⟩)^[j] ⟨x, hxC⟩).1 := fun j ↦ by
          induction j with
          | zero => rfl
          | succ j ihj =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihj,
              parentTowards_of_mem hTv (Subtype.prop _)]
        have hiterR : ∀ k, (parentTowards hTv)^[k] x ∈ RSet := fun k ↦ by
          induction k with
          | zero => exact hxR
          | succ k ih =>
            rw [Function.iterate_succ_apply']; obtain ⟨x₀, hx₀, hr₀⟩ := ih
            have hykV : (parentTowards hTv)^[k] x ∈ (bfsBidirDistrict H v).1 := by
              rw [← Finset.mem_coe, hdistV, hsub k]; exact Subtype.prop _
            exact ⟨x₀, hx₀, hr₀.tail
              (by unfold algMiniMainNbrs; exact Finset.mem_union_right _ (by simp [hykV]))⟩
        rintro z hz; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz; exact hiterR k
      · rw [districtPathVertices_of_notMem hTv hxC]; exact Set.empty_subset _
  by_cases hwV : w ∈ (bfsBidirDistrict H v).1
  · have hw : w ∈ H.district v := hw_iff.mp hwV
    simp only [hwV, ↓reduceDIte]
    let br := canonicalBridge H v w
    let hTw : (H.induce (H.district w)).bidir.IsTree := (H.district_eq_of_mem hw).symm ▸ hTv
    have hcoe : ((({br.1, br.2} ∪ (traceParentPath hTv br.1).1 ∪
        (traceParentPath hTw br.2).1) : Finset U) : Set U) =
        {br.1, br.2} ∪ districtTowards hTv {br.1} ∪ districtTowards hTw {br.2} := by
      ext z; simp [districtTowards_def, (traceParentPath_spec hTv br.1).1,
        (traceParentPath_spec hTw br.2).1, or_assoc]
    have hbr := isBridgeEdge_canonicalBridge (hif_forest hw).1 hw (hif_forest hw).2
    have hinv := (initIf_district_invariant hTv hw hbr).2
    have halg : algMini1 hTv w = algMiniLoop hTv
        ({br.1, br.2} ∪ districtTowards hTv {br.1} ∪ districtTowards hTw {br.2}) :=
      algMini1_of_mem_district hTv hw
    rw [hmain_eq _ _ (hcoe ▸ hinv), hcoe, halg]
  · have hw : w ∉ H.district v := mt hw_iff.mpr hwV
    simp only [hwV, ↓reduceDIte]
    have hcoe : (({v, w} : Finset U) : Set U) = {v, w} := by ext; simp
    have hpath₀ : ∀ x ∈ ({v, w} : Set U), districtPathVertices hTv x ⊆ {v, w} := fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hxw
      · rw [districtPathVertices_of_mem hTv (H.self_mem_district x)]; simp [treePathVertices_self]
      · rcases Set.mem_singleton_iff.mp hxw with rfl
        rw [districtPathVertices_of_notMem hTv hw]; exact Set.empty_subset _
    rw [hmain_eq _ _ (hcoe ▸ hpath₀), hcoe, algMini1_of_notMem_district hTv hw]

/-- **Worst-Case Linear Complexity of Algorithm 7.1 (Proposition 7.2, `O(|V|)` Step Bound)**: for
every valid input graph `H` (in either the bidirected-connected `if` branch with
`IsConvergingForest H.dir {v, w}` and `v ≠ w`, or the directed `else` branch with
`w ∉ H.district v`) satisfying the tree/forest edge bounds `H.dir.arcCount ≤ |V| - 1` and
`H.bidir.edgeFinset.card ≤ |V| - 1`, `algMiniStepCount` is at most `10 * |V| + 2`. -/
theorem algMiniStepCount_le {U : Type*} [Fintype U] [DecidableEq U] {H : MixedGraph U}
    [DecidableRel H.dir.Adj] [DecidableRel H.bidir.Adj] {v w : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree)
    (hdir_le : H.dir.arcCount ≤ Fintype.card U - 1)
    (hbi_le : H.bidir.edgeFinset.card ≤ Fintype.card U - 1)
    (hif_forest : w ∈ H.district v → v ≠ w ∧ IsConvergingForest H.dir {v, w}) :
    algMiniStepCount hTv w ≤ 10 * Fintype.card U + 2 := by
  unfold algMiniStepCount algMiniExec; dsimp only
  let n := Fintype.card U
  have hb_cost : ∀ r : U, (bfsBidirDistrict H r).2.2 ≤ 1 + 2 * H.bidir.edgeFinset.card :=
    fun r ↦ by
      unfold bfsBidirDistrict; rw [(runFrontierBFS_spec _ _ {r} 1).2.2]
      have hle : ∑ u ∈ (runFrontierBFS (fun u ↦ H.bidir.neighborFinset u)
          (fun u ↦ (H.bidir.neighborFinset u).card) {r} 1).1,
            (H.bidir.neighborFinset u).card ≤ ∑ u : U, H.bidir.degree u := by
        simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hle; omega
  have hmain_cost : ∀ (seed : Finset U) (init : ℕ),
      (runFrontierBFS (algMiniMainNbrs hTv) (fun u ↦ H.dir.outDegree u + 1) seed init).2.2 ≤
        init + H.dir.arcCount + n := fun seed init ↦ by
    rw [(runFrontierBFS_spec (algMiniMainNbrs hTv) _ seed init).2.2]
    have hle : ∑ u ∈ (runFrontierBFS (algMiniMainNbrs hTv) (fun u ↦ H.dir.outDegree u + 1)
        seed init).1, (H.dir.outDegree u + 1) ≤ ∑ u : U, (H.dir.outDegree u + 1) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hrhs : ∑ u : U, (H.dir.outDegree u + 1) = H.dir.arcCount + n := by
      rw [Finset.sum_add_distrib, H.dir.sum_outDegree_eq_arcCount, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one]
    omega
  by_cases hwV : w ∈ (bfsBidirDistrict H v).1
  · simp only [hwV, ↓reduceDIte]
    have hw : w ∈ H.district v := by
      have hwS : w ∈ ((bfsBidirDistrict H v).1 : Set U) := hwV
      rwa [bfsDistrict_visited_eq H v] at hwS
    obtain ⟨hvw, hF⟩ := hif_forest hw
    let ancNbr : U → Finset U := fun u ↦ Finset.univ.filter (fun p ↦ H.dir.Adj p u)
    let ancV := runFrontierBFS ancNbr (fun u ↦ H.dir.inDegree u) {v} 1
    let ancW := runFrontierBFS ancNbr (fun u ↦ H.dir.inDegree u) {w} 1
    have hanc_sub : ∀ r : U, ((runFrontierBFS ancNbr (fun u ↦ H.dir.inDegree u) {r} 1).1 :
        Set U) ⊆ H.ancestors {r} := fun r u hu ↦ by
      rw [(runFrontierBFS_spec ancNbr _ {r} 1).2.1] at hu
      obtain ⟨x, hx, hxu⟩ := hu; rcases Finset.mem_singleton.mp hx with rfl
      refine H.mem_ancestors_iff.mpr ⟨x, rfl, ?_⟩
      induction hxu with
      | refl => exact .refl
      | @tail _ _ _ hs ih => exact .head (Finset.mem_filter.mp hs).2 ih
    have hdisj_anc : Disjoint ancV.1 ancW.1 := Finset.disjoint_left.mpr fun u huv huw ↦ by
      obtain ⟨z₁, hz₁, huz₁⟩ := H.mem_ancestors_iff.mp (hanc_sub v huv)
      obtain ⟨z₂, hz₂, huz₂⟩ := H.mem_ancestors_iff.mp (hanc_sub w huw)
      rcases Set.mem_singleton_iff.mp hz₁ with rfl; rcases Set.mem_singleton_iff.mp hz₂ with rfl
      exact hvw (eq_of_reflTransGen_of_isConvergingForest hF (by simp) (by simp) huz₁ huz₂)
    have hanc_cost : ancV.2.2 + ancW.2.2 ≤ 2 + H.dir.arcCount := by
      have hv_c : ancV.2.2 = 1 + ∑ u ∈ ancV.1, H.dir.inDegree u :=
        (runFrontierBFS_spec ancNbr (fun u ↦ H.dir.inDegree u) {v} 1).2.2
      have hw_c : ancW.2.2 = 1 + ∑ u ∈ ancW.1, H.dir.inDegree u :=
        (runFrontierBFS_spec ancNbr (fun u ↦ H.dir.inDegree u) {w} 1).2.2
      have hunion : ∑ u ∈ ancV.1, H.dir.inDegree u + ∑ u ∈ ancW.1, H.dir.inDegree u =
          ∑ u ∈ ancV.1 ∪ ancW.1, H.dir.inDegree u := (Finset.sum_union hdisj_anc).symm
      have hle : ∑ u ∈ ancV.1 ∪ ancW.1, H.dir.inDegree u ≤ ∑ u : U, H.dir.inDegree u :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [H.dir.sum_inDegree_eq_arcCount] at hle; omega
    have h1v := hb_cost v; have h1w := hb_cost w
    have htr1 := (traceParentPath_spec hTv (canonicalBridge H v w).1).2
    have htr2 := (traceParentPath_spec ((H.district_eq_of_mem hw).symm ▸ hTv)
      (canonicalBridge H v w).2).2
    have hm := hmain_cost
      ({(canonicalBridge H v w).1, (canonicalBridge H v w).2} ∪
        (traceParentPath hTv (canonicalBridge H v w).1).1 ∪
        (traceParentPath ((H.district_eq_of_mem hw).symm ▸ hTv) (canonicalBridge H v w).2).1)
      ((bfsBidirDistrict H v).2.2 + (bfsBidirDistrict H w).2.2 +
        ancV.2.2 + ancW.2.2 + H.bidir.edgeFinset.card +
        (traceParentPath hTv (canonicalBridge H v w).1).2 +
        (traceParentPath ((H.district_eq_of_mem hw).symm ▸ hTv) (canonicalBridge H v w).2).2)
    have hcard_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨v⟩
    change (runFrontierBFS (algMiniMainNbrs hTv) (fun u ↦ H.dir.outDegree u + 1) _
        ((bfsBidirDistrict H v).2.2 + (bfsBidirDistrict H w).2.2 +
          ancV.2.2 + ancW.2.2 + H.bidir.edgeFinset.card +
          (traceParentPath hTv (canonicalBridge H v w).1).2 +
          (traceParentPath ((H.district_eq_of_mem hw).symm ▸ hTv)
            (canonicalBridge H v w).2).2)).2.2 ≤
      10 * n + 2
    omega
  · simp only [hwV, ↓reduceDIte]
    have h1v := hb_cost v; have hm := hmain_cost {v, w} (bfsBidirDistrict H v).2.2; omega

/-- Specialization of `algMiniStepCount_le` to spanning-tree converging-forest inputs (`if` branch),
deriving both `H.dir.arcCount ≤ |V| - 1` and `H.bidir.edgeFinset.card ≤ |V| - 1` automatically. -/
theorem algMiniStepCount_le_of_isTree {U : Type*} [Fintype U] [DecidableEq U] {H : MixedGraph U}
    [DecidableRel H.dir.Adj] [DecidableRel H.bidir.Adj] (hT : H.bidir.IsTree) {v w : U}
    (hvw : v ≠ w) (hF : IsConvergingForest H.dir {v, w}) :
    algMiniStepCount (isTree_induce_district_of_isTree hT v) w ≤ 10 * Fintype.card U + 2 := by
  have hbi : H.bidir.edgeFinset.card ≤ Fintype.card U - 1 := (card_edgeFinset_of_isTree hT).le
  have hdir : H.dir.arcCount ≤ Fintype.card U - 1 := by
    classical
    have hc := arcCount_of_isConvergingForest hF
    have hpos : 1 ≤ (Finset.univ.filter (· ∈ ({v, w} : Set U))).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩⟩
    omega
  exact algMiniStepCount_le _ hdir hbi fun _ ↦ ⟨hvw, hF⟩


end Papers.arxiv_2106_07523
