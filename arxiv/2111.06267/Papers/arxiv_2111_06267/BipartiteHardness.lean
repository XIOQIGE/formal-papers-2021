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

public import Papers.arxiv_2111_06267.MrssHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# W[1]-Hardness on Bipartite Graphs by Deletion Set to Height-3 Trees (Section 5, Theorems 4–5)

This module proves **Theorem 4** and **Theorem 5** (`main.tex:1272–1478`) of Gaikwad & Maity,
*The Harmless Set Problem*:

* `mrssToBHS`: polynomial-time reduction from `MRSS` to `BipartiteHarmlessSet` mapping an
  instance `x : MRSSInstance` to a bipartite `HarmlessSetInstance` with vertex deletion number to
  height-≤ 3 trees bounded by `x.target.length + 9`.
* `BipartiteHarmlessSet_wHard` (**Theorem 4**, `main.tex:1272`):
  `WHard 1 encBipartiteHarmlessSetInstance (fun x => deletionToHeightThreeTreesNum
    x.val.toSimpleGraph) BipartiteHarmlessSet`.
* **Theorem 5** (`main.tex:1465–1478`): `W[1]`-hardness of `BipartiteHarmlessSet` parameterized by
  `feedbackVertexNum.toNat`, `pathwidth`, `treedepth`, `deletionToPathwidthThreeNum`, and
  `deletionToTreedepthThreeNum`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 1: Forest Acyclicity Lemma, Normalization, and Degenerate Instances -/

section HelpersAndNormalization

/-- A graph `H` admitting a parent map `par` and bounded depth map `depth : V → ℕ` such that
`par v ≠ v → depth (par v) < depth v` and every edge is a parent-child edge is acyclic. -/
lemma isAcyclic_of_parent_depth {V : Type*} [Finite V] {H : SimpleGraph V}
    (par : V → V) (depth : V → ℕ)
    (hp : ∀ v, par v ≠ v → depth (par v) < depth v)
    (hadj : ∀ ⦃u v : V⦄, H.Adj u v → par u = v ∨ par v = u) :
    H.IsAcyclic := by
  classical
  intro v c hc
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset ℕ := (c.support.map depth).toFinset
  have hSne : S.Nonempty :=
    ⟨depth v, List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, c.start_mem_support, rfl⟩)⟩
  obtain ⟨vmax, hvmax_mem, hvmax_d⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp (S.max'_mem hSne))
  have hle : ∀ w ∈ c.support, depth w ≤ depth vmax := fun w hw => by
    rw [hvmax_d]
    exact Finset.le_max' S (depth w) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))
  let c' := c.rotate vmax hvmax_mem
  have hc' : c'.IsCycle := hc.rotate hvmax_mem
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  let u₁ := c'.getVert 1
  let u₂ := c'.getVert (c'.length - 1)
  have hu₁_adj : H.Adj vmax u₁ := by
    have h := c'.adj_getVert_succ (i := 0) (by omega)
    simpa only [c', Walk.getVert_zero] using h
  have hu₂_adj : H.Adj u₂ vmax := by
    have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    have heq : c'.getVert (c'.length - 1 + 1) = vmax := by
      rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length]
    rwa [heq] at h
  have hu₁_supp : u₁ ∈ c.support :=
    (c.mem_support_rotate_iff vmax hvmax_mem).mp (Walk.getVert_mem_support _ _)
  have hu₂_supp : u₂ ∈ c.support :=
    (c.mem_support_rotate_iff vmax hvmax_mem).mp (Walk.getVert_mem_support _ _)
  have hu₁_ne : u₁ ≠ vmax := hu₁_adj.ne.symm
  have hu₂_ne : u₂ ≠ vmax := hu₂_adj.ne
  have hpar1 : par vmax = u₁ := by
    rcases hadj hu₁_adj with h | h
    · exact h
    · exfalso
      have hne : par u₁ ≠ u₁ := fun heq => hu₁_ne (heq ▸ h)
      have := hp u₁ hne
      rw [h] at this
      have := hle u₁ hu₁_supp
      omega
  have hpar2 : par vmax = u₂ := by
    rcases hadj hu₂_adj with h | h
    · exfalso
      have hne : par u₂ ≠ u₂ := fun heq => hu₂_ne (heq ▸ h)
      have := hp u₂ hne
      rw [h] at this
      have := hle u₂ hu₂_supp
      omega
    · exact h
  have hu₁₂ : u₁ ≠ u₂ := by
    have htail : c'.support.tail.Nodup := hc'.support_nodup
    intro heq
    have hi1 : 1 ≤ c'.length := by omega
    have hi2 : c'.length - 1 ≤ c'.length := by omega
    have hsupp_len : c'.support.length = c'.length + 1 := Walk.length_support c'
    have hlen_tail : c'.support.tail.length = c'.length := by
      rw [List.length_tail, hsupp_len]; omega
    have ht1 : 0 < c'.support.tail.length := by omega
    have ht2 : c'.length - 2 < c'.support.tail.length := by omega
    have hg1 : c'.support.tail[0]'ht1 = u₁ := by
      rw [List.getElem_tail]
      exact (c'.getVert_eq_support_getElem hi1).symm
    have hg2 : c'.support.tail[c'.length - 2]'ht2 = u₂ := by
      rw [List.getElem_tail]
      have hs : c'.length - 2 + 1 = c'.length - 1 := by omega
      have heq_idx :
          c'.support[c'.length - 2 + 1]'(by rw [hsupp_len]; omega) =
            c'.support[c'.length - 1]'(by rw [hsupp_len]; omega) := by
        congr 1
      rw [heq_idx]
      exact (c'.getVert_eq_support_getElem hi2).symm
    have helem : c'.support.tail[0]'ht1 = c'.support.tail[c'.length - 2]'ht2 := by
      rw [hg1, hg2, heq]
    have hinj := htail.getElem_inj_iff.mp helem
    omega
  exact hu₁₂ (hpar1.symm.trans hpar2)

/-- Fixed YES-instance `K_2` with thresholds `[1, 1]` and target `0`, bipartite and acyclic. -/
@[expose] def bhsYesRaw : HarmlessSetInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, [1, 1], 0⟩

/-- Fixed NO-instance `K_2` with thresholds `[1, 1]` and target `1`, bipartite and acyclic. -/
@[expose] def bhsNoRaw : HarmlessSetInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, [1, 1], 1⟩

lemma k2_bipartite_and_forest :
    let G0 : Cslib.Complexity.Graph := ⟨[0, 1], [(0, 1)]⟩
    G0.induced.IsBipartite ∧ deletionToHeightThreeTreesNum G0.induced = 0 := by
  intro G0
  have hbip : G0.induced.IsBipartite := by
    refine ⟨{ toFun := fun v => if v.val = 0 then 0 else 1, map_rel' := ?_ }⟩
    intro u v huv
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
    rcases huv with ⟨_, hed | hed⟩
    · simp only [G0, List.mem_singleton, Prod.mk.injEq] at hed
      simp [hed.1, hed.2]
    · simp only [G0, List.mem_singleton, Prod.mk.injEq] at hed
      simp [hed.1, hed.2]
  have hfor : IsHeightLeThreeForest (G0.induced.induce (∅ : Set {v // v ∈ G0.vertices})ᶜ) := by
    let H := G0.induced.induce (∅ : Set {v // v ∈ G0.vertices})ᶜ
    let par : ↥(∅ : Set {v // v ∈ G0.vertices})ᶜ → ↥(∅ : Set {v // v ∈ G0.vertices})ᶜ :=
      fun _ => ⟨⟨0, by simp [G0]⟩, by simp⟩
    let dep : ↥(∅ : Set {v // v ∈ G0.vertices})ᶜ → ℕ :=
      fun v => if v.1.1 = 0 then 0 else 1
    have hp : ∀ v, par v ≠ v → dep (par v) < dep v := by
      intro ⟨⟨v, hv⟩, _⟩ hne
      simp only [G0, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exfalso; apply hne; rfl
      · dsimp only [dep, par]; simp
    have hadj : ∀ ⦃u v⦄, H.Adj u v → par u = v ∨ par v = u := by
      intro ⟨⟨u, hu⟩, _⟩ ⟨⟨v, hv⟩, _⟩ huv
      change G0.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ at huv
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
      rcases huv with ⟨_, hed | hed⟩
      · simp only [G0, List.mem_singleton, Prod.mk.injEq] at hed
        rcases hed with ⟨rfl, rfl⟩; exact Or.inr rfl
      · simp only [G0, List.mem_singleton, Prod.mk.injEq] at hed
        rcases hed with ⟨rfl, rfl⟩; exact Or.inl rfl
    exact ⟨isAcyclic_of_parent_depth par dep hp hadj, par, dep,
      fun v => by dsimp only [dep]; split_ifs <;> omega, hp, hadj⟩
  have hdel : deletionToHeightThreeTreesNum G0.induced = 0 :=
    Nat.eq_zero_of_le_zero (deletionToHeightThreeTreesNum_le ∅ Set.finite_empty (by simp) hfor)
  exact ⟨hbip, hdel⟩

/-- `bhsYesRaw` packaged as a `BipartiteHarmlessSetInstance`, lying in `BipartiteHarmlessSet`. -/
@[expose] def bhsYesInstance : BipartiteHarmlessSetInstance :=
  ⟨bhsYesRaw, k2_bipartite_and_forest.1⟩

/-- `bhsNoRaw` packaged as a `BipartiteHarmlessSetInstance`, not in `BipartiteHarmlessSet`. -/
@[expose] def bhsNoInstance : BipartiteHarmlessSetInstance :=
  ⟨bhsNoRaw, k2_bipartite_and_forest.1⟩

private lemma k2_threshold_one (v : {v // v ∈ bhsYesRaw.graph.vertices}) :
    bhsYesRaw.thresholdOf v = 1 := by
  rcases v with ⟨vv, hvv⟩
  have hvv' : vv = 0 ∨ vv = 1 := by simpa [bhsYesRaw] using hvv
  have hdv : bhsYesRaw.graph.distinctVertices = [0, 1] := by decide
  have heqv : (bhsYesRaw.graph.vertexEquiv.symm ⟨vv, hvv⟩).val = vv := by
    have h0 : bhsYesRaw.graph.distinctVertices.getD
        (bhsYesRaw.graph.vertexEquiv.symm ⟨vv, hvv⟩).val 0 = vv := by
      simpa using (bhsYesRaw.graph.vertexEquiv_apply
        (bhsYesRaw.graph.vertexEquiv.symm ⟨vv, hvv⟩)).symm
    have hlt := (bhsYesRaw.graph.vertexEquiv.symm ⟨vv, hvv⟩).isLt
    have hlt2 : (bhsYesRaw.graph.vertexEquiv.symm ⟨vv, hvv⟩).val < 2 := by
      simpa [hdv] using hlt
    have h0' : ([0, 1] : List ℕ).getD
        (bhsYesRaw.graph.vertexEquiv.symm ⟨vv, hvv⟩).val 0 = vv := by
      simpa [hdv] using h0
    rcases hvv' with rfl | rfl <;>
      interval_cases idx : (bhsYesRaw.graph.vertexEquiv.symm ⟨_, hvv⟩).val <;>
      simp_all
  rw [HarmlessSetInstance.thresholdOf_def, heqv]
  rcases hvv' with rfl | rfl <;> simp [bhsYesRaw]

private lemma k2_degree_one (v : {v // v ∈ bhsYesRaw.graph.vertices}) :
    let _ := Classical.decRel bhsYesRaw.toSimpleGraph.Adj
    bhsYesRaw.toSimpleGraph.degree v = 1 := by
  intro _
  rcases v with ⟨vv, hvv⟩
  have hvv' : vv = 0 ∨ vv = 1 := by simpa [bhsYesRaw] using hvv
  have hsub : bhsYesRaw.toSimpleGraph.neighborFinset ⟨vv, hvv⟩ =
      {⟨if vv = 0 then 1 else 0, by split_ifs <;> simp [bhsYesRaw]⟩} := by
    ext ⟨w, hw⟩
    have hw' : w = 0 ∨ w = 1 := by simpa [bhsYesRaw] using hw
    simp only [mem_neighborFinset, Finset.mem_singleton, Subtype.mk.injEq]
    rw [HarmlessSetInstance.toSimpleGraph_def, Graph.induced_adj, Graph.toSimpleGraph_adj]
    rcases hvv' with rfl | rfl <;> rcases hw' with rfl | rfl <;> simp [bhsYesRaw]
  rw [← card_neighborFinset_eq_degree, hsub, Finset.card_singleton]

theorem bhsYesInstance_mem : bhsYesInstance ∈ BipartiteHarmlessSet := by
  change bhsYesRaw ∈ HarmlessSet
  let _ := Classical.decRel bhsYesRaw.toSimpleGraph.Adj
  refine ⟨fun v => ?_, ⟨∅, ?_, Nat.zero_le _⟩⟩
  · have hd := k2_degree_one v
    rw [k2_threshold_one v, hd]
    omega
  · intro v
    rw [degIn_eq_card_filter, Finset.filter_empty, Finset.card_empty, k2_threshold_one v]
    decide

theorem bhsNoInstance_not_mem : bhsNoInstance ∉ BipartiteHarmlessSet := by
  change bhsNoRaw ∉ HarmlessSet
  rintro ⟨_, S, hS, hcard⟩
  have hcard1 : 1 ≤ S.card := hcard
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard1)
  rcases u with ⟨uv, huv⟩
  have huv' : uv = 0 ∨ uv = 1 := by simpa [bhsNoRaw] using huv
  let v : {v // v ∈ bhsNoRaw.graph.vertices} :=
    ⟨if uv = 0 then 1 else 0, by split_ifs <;> simp [bhsNoRaw]⟩
  have hadj : bhsNoRaw.toSimpleGraph.Adj v ⟨uv, huv⟩ := by
    rw [HarmlessSetInstance.toSimpleGraph_def, Graph.induced_adj, Graph.toSimpleGraph_adj]
    rcases huv' with rfl | rfl <;> simp [v, bhsNoRaw]
  have hlt := hS v
  have htv : bhsNoRaw.thresholdOf v = 1 := k2_threshold_one v
  have hpos : 0 < degIn bhsNoRaw.toSimpleGraph S v := by
    let _ := Classical.decRel bhsNoRaw.toSimpleGraph.Adj
    rw [degIn_eq_card_filter]
    exact Finset.card_pos.mpr ⟨⟨uv, huv⟩, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
  omega

/-- Coordinates of `x.target` that are strictly positive. -/
@[expose] def mrssPosCols (x : MRSSInstance) : List ℕ :=
  (List.range x.target.length).filter fun i => decide (0 < x.target.getD i 0)

/-- Filtered target vector keeping only strictly positive coordinates. -/
@[expose] def mrssNormTarget (x : MRSSInstance) : List ℕ :=
  (mrssPosCols x).map fun i => x.target.getD i 0

/-- Filtered candidate vectors restricted to `mrssPosCols x`. -/
@[expose] def mrssNormVecs (x : MRSSInstance) : List (List ℕ) :=
  x.vecs.map fun s => (mrssPosCols x).map fun i => s.getD i 0

/-- Maximum entry across `mrssNormVecs x`, floored at `1`. -/
@[expose] def mrssMaxEntry (vecs : List (List ℕ)) : ℕ :=
  vecs.foldl (fun acc s => s.foldl max acc) 1

private lemma one_le_foldl_max (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons y ys ih => exact (le_max_left a y).trans (ih (max a y))

private lemma le_foldl_max_of_mem {xs : List ℕ} {a y : ℕ} (hy : y ∈ xs) :
    y ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hzs
    · exact (le_max_right a y).trans (one_le_foldl_max zs (max a y))
    · exact ih (a := max a z) hzs

private lemma le_foldl_max_lists {xss : List (List ℕ)} {a : ℕ} :
    a ≤ xss.foldl (fun acc s => s.foldl max acc) a := by
  induction xss generalizing a with
  | nil => exact le_rfl
  | cons xs rest ih => exact (one_le_foldl_max xs a).trans (ih (a := _))

lemma one_le_mrssMaxEntry (vecs : List (List ℕ)) : 1 ≤ mrssMaxEntry vecs :=
  le_foldl_max_lists

lemma getD_le_mrssMaxEntry {vecs : List (List ℕ)} {s j : ℕ}
    (hs : s < vecs.length) (hj : j < (vecs.getD s []).length) :
    (vecs.getD s []).getD j 0 ≤ mrssMaxEntry vecs := by
  have hsmem : vecs.getD s [] ∈ vecs := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some,
      List.getElem_mem]
  have hjmem : (vecs.getD s []).getD j 0 ∈ vecs.getD s [] := by
    have hq : (vecs.getD s []).getD j 0 = (vecs.getD s [])[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hq]
    exact List.getElem_mem _
  unfold mrssMaxEntry
  have hgen : ∀ (xss : List (List ℕ)) (a : ℕ) (xs : List ℕ) (y : ℕ),
      xs ∈ xss → y ∈ xs → y ≤ xss.foldl (fun acc s => s.foldl max acc) a := by
    intro xss
    induction xss with
    | nil => intro _ _ _ hxs; simp at hxs
    | cons x rest ih =>
      intro a xs y hxs hy
      rcases List.mem_cons.mp hxs with rfl | hrest
      · exact (le_foldl_max_of_mem hy).trans le_foldl_max_lists
      · exact ih _ xs y hrest hy
  exact hgen vecs 1 (vecs.getD s []) ((vecs.getD s []).getD j 0) hsmem hjmem

/-- Normalization equivalence: filtering out `target[i] = 0` preserves `MRSS` when all vectors
have length `x.target.length`. -/
lemma mrss_norm_iff {x : MRSSInstance}
    (hunif : ∀ s ∈ x.vecs, s.length = x.target.length) :
    x ∈ MRSS ↔ (⟨min x.k' x.vecs.length, mrssNormTarget x, mrssNormVecs x⟩ : MRSSInstance) ∈
      MRSS := by
  let cols := mrssPosCols x
  let k0 := cols.length
  have hlen : ∀ s ∈ mrssNormVecs x, s.length = k0 := by
    intro s hs
    simp only [mrssNormVecs, List.mem_map] at hs
    obtain ⟨orig, _, rfl⟩ := hs
    simp [cols, k0]
  have hnorm_len : (mrssNormTarget x).length = k0 := by simp [mrssNormTarget, cols, k0]
  have hvecs_len : (mrssNormVecs x).length = x.vecs.length := by simp [mrssNormVecs]
  have hvec_get : ∀ i : Fin x.vecs.length, ∀ c : Fin k0,
      ((mrssNormVecs x).getD i.val []).getD c.val 0 =
        (x.vecs.getD i.val []).getD (cols.getD c.val 0) 0 := by
    intro i c
    simp [mrssNormVecs, cols, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c.isLt]
  have htg_get : ∀ c : Fin k0,
      (mrssNormTarget x).getD c.val 0 = x.target.getD (cols.getD c.val 0) 0 := by
    intro c
    simp [mrssNormTarget, cols, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c.isLt]
  have hcols_lt : ∀ c < k0, cols.getD c 0 < x.target.length := by
    intro c hc
    have hmem : cols.getD c 0 ∈ cols := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some,
        List.getElem_mem]
    simp only [cols, mrssPosCols, List.mem_filter, List.mem_range] at hmem
    exact hmem.1
  constructor
  · rintro ⟨_, I, hcard, hcov⟩
    refine ⟨by simpa [hnorm_len] using hlen,
      I.map (finCongr hvecs_len.symm).toEmbedding, ?_, ?_⟩
    · calc (I.map _).card = I.card := Finset.card_map _
        _ ≤ min x.k' x.vecs.length := by
          have : I.card ≤ x.vecs.length := by
            calc I.card ≤ (Finset.univ : Finset (Fin x.vecs.length)).card :=
                  Finset.card_le_univ I
              _ = x.vecs.length := Finset.card_fin _
          exact le_min hcard this
    · intro c hc
      rw [hnorm_len] at hc
      rw [htg_get ⟨c, hc⟩]
      calc x.target.getD (cols.getD c 0) 0
          ≤ ∑ i ∈ I, (x.vecs.getD i.val []).getD (cols.getD c 0) 0 :=
            hcov (cols.getD c 0) (hcols_lt c hc)
        _ = ∑ i ∈ I, ((mrssNormVecs x).getD i.val []).getD c 0 := by
            refine Finset.sum_congr rfl fun i _ => (hvec_get i ⟨c, hc⟩).symm
        _ = ∑ j ∈ I.map (finCongr hvecs_len.symm).toEmbedding,
              ((mrssNormVecs x).getD j.val []).getD c 0 := by
            rw [Finset.sum_map]; rfl
  · rintro ⟨_, I, hcard, hcov⟩
    refine ⟨hunif, I.map (finCongr hvecs_len).toEmbedding, ?_, ?_⟩
    · calc (I.map _).card = I.card := Finset.card_map _
        _ ≤ min x.k' x.vecs.length := hcard
        _ ≤ x.k' := min_le_left _ _
    · intro c hc
      by_cases hpos : 0 < x.target.getD c 0
      · have hmem : c ∈ cols := by
          simp only [cols, mrssPosCols, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hc, hpos⟩
        obtain ⟨idx, hidx, hceq⟩ := List.mem_iff_getElem.mp hmem
        have hget : cols.getD idx 0 = c := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, hceq]
        have hidx_t : idx < (mrssNormTarget x).length := by rw [hnorm_len]; exact hidx
        have h0 := hcov idx hidx_t
        rw [htg_get ⟨idx, hidx⟩, hget] at h0
        calc x.target.getD c 0
            ≤ ∑ j ∈ I, ((mrssNormVecs x).getD j.val []).getD idx 0 := h0
          _ = ∑ j ∈ I, (x.vecs.getD j.val []).getD c 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              let j' : Fin x.vecs.length := finCongr hvecs_len j
              have hv := hvec_get j' ⟨idx, hidx⟩
              have hjv : j'.val = j.val := rfl
              have hidxv : (⟨idx, hidx⟩ : Fin k0).val = idx := rfl
              rw [hjv, hidxv] at hv
              rw [hv, hget]
          _ = ∑ i ∈ I.map (finCongr hvecs_len).toEmbedding,
                (x.vecs.getD i.val []).getD c 0 := by
              rw [Finset.sum_map]; rfl
      · have h0 : x.target.getD c 0 = 0 := by omega
        rw [h0]
        exact Nat.zero_le _

end HelpersAndNormalization

/-! ### Part 2: Main Reduction Construction, Bipartiteness, and Forest Deletion Bound -/

section MainReduction

/-- Column sum `∑_{s < n} vecs[s][i]` in `mrssToBHSMain`. -/
@[expose] def mrssColSum (vecs : List (List ℕ)) (i : ℕ) : ℕ :=
  (vecs.map fun s => s.getD i 0).sum

/-- Total vertex count `V = 12 + k0 + n * (2 * M + 1)` of `mrssToBHSMain`. -/
@[expose] def bhsNumVerts (k0 n M : ℕ) : ℕ :=
  12 + k0 + n * (2 * M + 1)

/-- Vertex index of `u_i` (`i < k0`). -/
@[expose] def bhsIdxU (i : ℕ) : ℕ := 12 + i

/-- Vertex index of `a^s_j` (`s < n, j < M`). -/
@[expose] def bhsIdxA (k0 M s j : ℕ) : ℕ := 12 + k0 + s * (2 * M + 1) + j

/-- Vertex index of `b^s_j` (`s < n, j < M`). -/
@[expose] def bhsIdxB (k0 M s j : ℕ) : ℕ := 12 + k0 + s * (2 * M + 1) + M + j

/-- Vertex index of `c^s` (`s < n`). -/
@[expose] def bhsIdxC (k0 M s : ℕ) : ℕ := 12 + k0 + s * (2 * M + 1) + 2 * M

/-- Edge list of the reduction graph `mrssToBHSMain`. -/
@[expose] def bhsEdges (k0 M : ℕ) (vecs : List (List ℕ)) : List (ℕ × ℕ) :=
  let n := vecs.length
  let cyc : List (ℕ × ℕ) :=
    [(0, 1), (1, 2), (2, 3), (3, 0),
     (4, 5), (5, 6), (6, 7), (7, 4),
     (8, 9), (9, 10), (10, 11), (11, 8)]
  let cEdges : List (ℕ × ℕ) :=
    (List.range n).map fun s => (8, bhsIdxC k0 M s)
  let abEdges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun s =>
      (List.range M).flatMap fun j =>
        [(0, bhsIdxA k0 M s j), (4, bhsIdxB k0 M s j),
         (bhsIdxA k0 M s j, bhsIdxB k0 M s j), (bhsIdxB k0 M s j, bhsIdxC k0 M s)]
  let uEdges : List (ℕ × ℕ) :=
    (List.range k0).flatMap fun i =>
      (List.range n).flatMap fun s =>
        (List.range ((vecs.getD s []).getD i 0)).map fun j =>
          (bhsIdxU i, bhsIdxA k0 M s j)
  cyc ++ cEdges ++ abEdges ++ uEdges

/-- Threshold list at all vertices `0, ..., bhsNumVerts k0 vecs.length M - 1`. -/
@[expose] def bhsThresholds (k0 k'' M : ℕ) (vecs : List (List ℕ)) (target : List ℕ) :
    List ℕ :=
  let n := vecs.length
  let cycT : List ℕ :=
    [(n - k'') * M + 1, 1, 1, 1,
     n * M + 2, 1, 1, 1,
     k'' + 1, 1, 1, 1]
  let uT : List ℕ :=
    (List.range k0).map fun i => mrssColSum vecs i - target.getD i 0 + 1
  let treeT : List ℕ :=
    (List.range n).flatMap fun s =>
      let aT := (List.range M).map fun j =>
        2 + ((List.range k0).filter fun i => decide (j < (vecs.getD s []).getD i 0)).length
      let bT := (List.range M).map fun _ => 2
      aT ++ bT ++ [M + 1]
  cycT ++ uT ++ treeT

/-- Raw `HarmlessSetInstance` produced by the main bipartite reduction of Section 5. -/
@[expose] def mrssToBHSMainRaw (k0 k'' M : ℕ) (vecs : List (List ℕ)) (target : List ℕ) :
    HarmlessSetInstance :=
  let n := vecs.length
  let verts := List.range (bhsNumVerts k0 n M)
  let edges := bhsEdges k0 M vecs
  let thrs := bhsThresholds k0 k'' M vecs target
  let r := n * M + k0 + (n - k'') * M + k''
  ⟨⟨verts, edges⟩, thrs, r⟩

lemma bhsIdxU_lt {k0 n M i : ℕ} (hi : i < k0) : bhsIdxU i < bhsNumVerts k0 n M := by
  unfold bhsIdxU bhsNumVerts; omega

lemma bhsIdxA_lt {k0 n M s j : ℕ} (hs : s < n) (hj : j < M) :
    bhsIdxA k0 M s j < bhsNumVerts k0 n M := by
  unfold bhsIdxA bhsNumVerts
  have hmul : s * (2 * M + 1) + (2 * M + 1) ≤ n * (2 * M + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (2 * M + 1) hs
  omega

lemma bhsIdxB_lt {k0 n M s j : ℕ} (hs : s < n) (hj : j < M) :
    bhsIdxB k0 M s j < bhsNumVerts k0 n M := by
  unfold bhsIdxB bhsNumVerts
  have hmul : s * (2 * M + 1) + (2 * M + 1) ≤ n * (2 * M + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (2 * M + 1) hs
  omega

lemma bhsIdxC_lt {k0 n M s : ℕ} (hs : s < n) :
    bhsIdxC k0 M s < bhsNumVerts k0 n M := by
  unfold bhsIdxC bhsNumVerts
  have hmul : s * (2 * M + 1) + (2 * M + 1) ≤ n * (2 * M + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (2 * M + 1) hs
  omega

/-- Bipartition coloring on vertex IDs `v : ℕ`: `true` for `V₁`, `false` for `V₂`. -/
private def bhsColorBool (k0 M v : ℕ) : Bool :=
  if v < 12 then
    v == 0 || v == 2 || v == 5 || v == 7 || v == 8 || v == 10
  else if v < 12 + k0 then true
  else
    let off := (v - (12 + k0)) % (2 * M + 1)
    M ≤ off && off < 2 * M

private lemma bhsColorBool_idxU {k0 M i : ℕ} (hi : i < k0) :
    bhsColorBool k0 M (bhsIdxU i) = true := by
  unfold bhsColorBool bhsIdxU
  split_ifs with h1 h2
  · exfalso; omega
  · rfl
  · exfalso; omega

private lemma bhsColorBool_idxA {k0 M s j : ℕ} (hj : j < M) :
    bhsColorBool k0 M (bhsIdxA k0 M s j) = false := by
  unfold bhsColorBool bhsIdxA
  have h1 : ¬ 12 + k0 + s * (2 * M + 1) + j < 12 := by omega
  have h2 : ¬ 12 + k0 + s * (2 * M + 1) + j < 12 + k0 := by omega
  simp only [h1, h2, ↓reduceIte]
  have hmod : (12 + k0 + s * (2 * M + 1) + j - (12 + k0)) % (2 * M + 1) = j := by
    have heq : 12 + k0 + s * (2 * M + 1) + j - (12 + k0) = s * (2 * M + 1) + j := by omega
    rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inl (by omega)

private lemma bhsColorBool_idxB {k0 M s j : ℕ} (hj : j < M) :
    bhsColorBool k0 M (bhsIdxB k0 M s j) = true := by
  unfold bhsColorBool bhsIdxB
  have h1 : ¬ 12 + k0 + s * (2 * M + 1) + M + j < 12 := by omega
  have h2 : ¬ 12 + k0 + s * (2 * M + 1) + M + j < 12 + k0 := by omega
  simp only [h1, h2, ↓reduceIte]
  have hmod : (12 + k0 + s * (2 * M + 1) + M + j - (12 + k0)) % (2 * M + 1) = M + j := by
    have heq :
        12 + k0 + s * (2 * M + 1) + M + j - (12 + k0) = (M + j) + s * (2 * M + 1) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private lemma bhsColorBool_idxC {k0 M s : ℕ} :
    bhsColorBool k0 M (bhsIdxC k0 M s) = false := by
  unfold bhsColorBool bhsIdxC
  have h1 : ¬ 12 + k0 + s * (2 * M + 1) + 2 * M < 12 := by omega
  have h2 : ¬ 12 + k0 + s * (2 * M + 1) + 2 * M < 12 + k0 := by omega
  simp only [h1, h2, ↓reduceIte]
  have hmod : (12 + k0 + s * (2 * M + 1) + 2 * M - (12 + k0)) % (2 * M + 1) = 2 * M := by
    have heq :
        12 + k0 + s * (2 * M + 1) + 2 * M - (12 + k0) = 2 * M + s * (2 * M + 1) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (by omega)

lemma mrssToBHSMainRaw_isBipartite {k0 k'' M : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (hbound : ∀ s < vecs.length, ∀ i < k0, (vecs.getD s []).getD i 0 ≤ M) :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.IsBipartite := by
  refine ⟨{ toFun := fun v => if bhsColorBool k0 M v.val then 0 else 1, map_rel' := ?_ }⟩
  intro u v huv
  rw [HarmlessSetInstance.toSimpleGraph_def, Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  have hcol_diff : ∀ {a b}, (a, b) ∈ bhsEdges k0 M vecs →
      bhsColorBool k0 M a ≠ bhsColorBool k0 M b := by
    intro a b hab
    unfold bhsEdges at hab
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, List.mem_range, Prod.mk.injEq] at hab
    rcases hab with
      (((⟨h | h | h | h | h | h | h | h | h | h | h | h⟩ |
        ⟨s, _, rfl, rfl⟩) |
        ⟨s, _, j, hj, h | h | h | h⟩) |
        ⟨i, hi, s, hs, j, hj, rfl, rfl⟩)
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; simp [bhsColorBool]
    · rw [bhsColorBool_idxC]; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; rw [bhsColorBool_idxA hj]; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; rw [bhsColorBool_idxB hj]; simp [bhsColorBool]
    · rcases h with ⟨rfl, rfl⟩; rw [bhsColorBool_idxA hj, bhsColorBool_idxB hj]; decide
    · rcases h with ⟨rfl, rfl⟩; rw [bhsColorBool_idxB hj, bhsColorBool_idxC]; decide
    · have hjM : j < M := lt_of_lt_of_le hj (hbound s hs i hi)
      rw [bhsColorBool_idxU hi, bhsColorBool_idxA hjM]; decide
  rcases huv with ⟨_, hed | hed⟩
  · have hdiff := hcol_diff hed
    cases hca : bhsColorBool k0 M u.val <;> cases hcb : bhsColorBool k0 M v.val <;>
      simp_all
  · have hdiff := hcol_diff hed
    cases hca : bhsColorBool k0 M u.val <;> cases hcb : bhsColorBool k0 M v.val <;>
      simp_all

lemma mrssToBHSMainRaw_del_le {k0 k'' M : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (hk0 : 1 ≤ k0) (hM : 1 ≤ M) :
    deletionToHeightThreeTreesNum (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph ≤
      k0 + 9 := by
  let G := (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph
  let V := {v : ℕ // v ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}
  let D : Set V := {v | v.val < 9 ∨ (12 ≤ v.val ∧ v.val < 12 + k0)}
  have hV_eq : ∀ v : V, v.val < bhsNumVerts k0 vecs.length M := fun ⟨v, hv⟩ => by
    simpa [mrssToBHSMainRaw, List.mem_range] using hv
  have hD_fin : D.Finite := Set.toFinite D
  have hD_card : D.ncard ≤ k0 + 9 := by
    classical
    let fNat : ℕ → ℕ := fun v => if v < 9 then v else 9 + (v - 12)
    let f : V → Fin (k0 + 9) := fun v =>
      if hvD : v ∈ D then ⟨fNat v.val, by
        rcases hvD with h9 | hk <;> dsimp only [fNat] <;> split_ifs <;> omega⟩
      else ⟨0, by omega⟩
    have hf_val : ∀ v hv_mem, (⟨v, hv_mem⟩ : V) ∈ D → (f ⟨v, hv_mem⟩).val = fNat v := by
      intro v hv_mem hv
      dsimp only [f]
      simp only [hv, ↓reduceDIte]
    have hinj : Set.InjOn f D := by
      intro ⟨a, ha_v⟩ ha ⟨b, hb_v⟩ hb hab
      apply Subtype.ext
      change a = b
      have hval : fNat a = fNat b :=
        (hf_val a ha_v ha).symm.trans ((congrArg Fin.val hab).trans (hf_val b hb_v hb))
      change a < 9 ∨ (12 ≤ a ∧ a < 12 + k0) at ha
      change b < 9 ∨ (12 ≤ b ∧ b < 12 + k0) at hb
      dsimp only [fNat] at hval
      rcases ha with ha9 | ⟨ha12, _⟩ <;> rcases hb with hb9 | ⟨hb12, _⟩
      · simp only [ha9, hb9, ↓reduceIte] at hval; exact hval
      · have hb' : ¬ b < 9 := by omega
        simp only [ha9, hb', ↓reduceIte] at hval; omega
      · have ha' : ¬ a < 9 := by omega
        simp only [ha', hb9, ↓reduceIte] at hval; omega
      · have ha' : ¬ a < 9 := by omega
        have hb' : ¬ b < 9 := by omega
        simp only [ha', hb', ↓reduceIte] at hval; omega
    let _ : Fintype V := Fintype.ofFinite V
    have hcard_le : D.ncard ≤ Fintype.card (Fin (k0 + 9)) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun x : D => f x.1) fun x y h =>
        Subtype.ext (hinj x.2 y.2 h)
    simpa only [Fintype.card_fin] using hcard_le
  let n := vecs.length
  let parId (v : ℕ) : ℕ :=
    if v < 12 then 10
    else if v < 12 + k0 then v
    else
      let rem := (v - (12 + k0)) % (2 * M + 1)
      if rem < M then v + M
      else if rem < 2 * M then v - rem + 2 * M
      else v
  let depId (v : ℕ) : ℕ :=
    if v < 12 then (if v = 10 then 0 else 1)
    else if v < 12 + k0 then 0
    else
      let rem := (v - (12 + k0)) % (2 * M + 1)
      if rem < M then 2 else if rem < 2 * M then 1 else 0
  have hparId_notD : ∀ v : ℕ, v < bhsNumVerts k0 n M →
      ¬ (v < 9 ∨ (12 ≤ v ∧ v < 12 + k0)) →
      parId v < bhsNumVerts k0 n M ∧
        ¬ (parId v < 9 ∨ (12 ≤ parId v ∧ parId v < 12 + k0)) := by
    intro v hv hnotD
    dsimp only [parId]
    by_cases hv12 : v < 12
    · have : 10 < bhsNumVerts k0 n M := by unfold bhsNumVerts; omega
      simp [hv12, this]
    · have hnotk : ¬ v < 12 + k0 := by omega
      simp only [hv12, hnotk, ↓reduceIte]
      have hsub_lt : v - (12 + k0) < n * (2 * M + 1) := by
        unfold bhsNumVerts at hv; omega
      let q := (v - (12 + k0)) / (2 * M + 1)
      let rem := (v - (12 + k0)) % (2 * M + 1)
      have hdiv : v - (12 + k0) = q * (2 * M + 1) + rem :=
        (Nat.div_add_mod _ _).symm.trans (by rw [Nat.mul_comm])
      have hrem : rem < 2 * M + 1 := Nat.mod_lt _ (by omega)
      have hq_lt : q < n := by
        by_contra hge
        have : n * (2 * M + 1) ≤ q * (2 * M + 1) :=
          Nat.mul_le_mul_right (2 * M + 1) (Nat.le_of_not_lt hge)
        omega
      have hmul_le : q * (2 * M + 1) + (2 * M + 1) ≤ n * (2 * M + 1) := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (2 * M + 1) hq_lt
      split_ifs with hrM hr2M
      · change v + M < bhsNumVerts k0 n M ∧ ¬ (v + M < 9 ∨ (12 ≤ v + M ∧ v + M < 12 + k0))
        have hrem' : rem < M := hrM
        unfold bhsNumVerts at hv ⊢
        refine ⟨?_, ?_⟩
        · have heq : v + M = 12 + k0 + (q * (2 * M + 1) + rem + M) := by omega
          omega
        · omega
      · change v - rem + 2 * M < bhsNumVerts k0 n M ∧
          ¬ (v - rem + 2 * M < 9 ∨ (12 ≤ v - rem + 2 * M ∧ v - rem + 2 * M < 12 + k0))
        have hrem' : rem < 2 * M := hr2M
        unfold bhsNumVerts at hv ⊢
        refine ⟨?_, ?_⟩
        · have heq : v - rem + 2 * M = 12 + k0 + (q * (2 * M + 1) + 2 * M) := by omega
          omega
        · omega
      · exact ⟨hv, hnotD⟩
  let par : ↥Dᶜ → ↥Dᶜ := fun v =>
    let pv := parId v.1.1
    have hp := hparId_notD v.1.1 (hV_eq v.1) v.2
    ⟨⟨pv, by simpa [mrssToBHSMainRaw, List.mem_range] using hp.1⟩, hp.2⟩
  let dep : ↥Dᶜ → ℕ := fun v => depId v.1.1
  have hdep_le : ∀ v : ↥Dᶜ, dep v ≤ 2 := by
    intro v
    dsimp only [dep, depId]
    split_ifs <;> omega
  have hp_lt : ∀ v : ↥Dᶜ, par v ≠ v → dep (par v) < dep v := by
    intro ⟨⟨v, hv⟩, hvnot⟩ hne
    change ¬ (v < 9 ∨ (12 ≤ v ∧ v < 12 + k0)) at hvnot
    have hne' : parId v ≠ v := fun h => hne (Subtype.ext (Subtype.ext h))
    dsimp only [dep, par, depId, parId] at hne' ⊢
    by_cases hv12 : v < 12
    · simp only [hv12, ↓reduceIte] at hne' ⊢
      have hv10 : v ≠ 10 := fun h => by subst h; exact hne' rfl
      have h10_12 : (10 : ℕ) < 12 := by decide
      simp only [h10_12, hv10, ↓reduceIte]
      decide
    · have hnotk : ¬ v < 12 + k0 := fun hlt => hvnot (Or.inr ⟨by omega, hlt⟩)
      simp only [hv12, hnotk, ↓reduceIte] at hne' ⊢
      let q := (v - (12 + k0)) / (2 * M + 1)
      let rem := (v - (12 + k0)) % (2 * M + 1)
      have hdiv : v - (12 + k0) = q * (2 * M + 1) + rem :=
        (Nat.div_add_mod _ _).symm.trans (by rw [Nat.mul_comm])
      have hrem : rem < 2 * M + 1 := Nat.mod_lt _ (by omega)
      by_cases hrM : rem < M
      · have hrM' : (v - (12 + k0)) % (2 * M + 1) < M := hrM
        simp only [hrM', ↓reduceIte]
        have hrem' : (v + M - (12 + k0)) % (2 * M + 1) = rem + M := by
          have heq : v + M - (12 + k0) = (rem + M) + q * (2 * M + 1) := by omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        split_ifs <;> omega
      · by_cases hr2M : rem < 2 * M
        · have hrM' : ¬ (v - (12 + k0)) % (2 * M + 1) < M := hrM
          have hr2M' : (v - (12 + k0)) % (2 * M + 1) < 2 * M := hr2M
          simp only [hrM', hr2M', ↓reduceIte]
          have hrem' : (v - (v - (12 + k0)) % (2 * M + 1) + 2 * M - (12 + k0)) % (2 * M + 1) =
              2 * M := by
            have heq : v - rem + 2 * M - (12 + k0) = 2 * M + q * (2 * M + 1) := by omega
            change (v - rem + 2 * M - (12 + k0)) % (2 * M + 1) = 2 * M
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          split_ifs <;> omega
        · have hrM' : ¬ (v - (12 + k0)) % (2 * M + 1) < M := hrM
          have hr2M' : ¬ (v - (12 + k0)) % (2 * M + 1) < 2 * M := hr2M
          simp only [hrM', hr2M', ↓reduceIte] at hne'
          exact absurd rfl hne'
  have hpar_edge : ∀ {a b : ℕ}, (a, b) ∈ bhsEdges k0 M vecs →
      ¬ (a < 9 ∨ (12 ≤ a ∧ a < 12 + k0)) →
      ¬ (b < 9 ∨ (12 ≤ b ∧ b < 12 + k0)) →
      parId a = b ∨ parId b = a := by
    intro a b hab ha hb
    unfold bhsEdges at hab
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, List.mem_range, Prod.mk.injEq] at hab
    rcases hab with
      (((⟨h | h | h | h | h | h | h | h | h | h | h | h⟩ |
        ⟨s, _, rfl, rfl⟩) |
        ⟨s, _, j, hj, h | h | h | h⟩) |
        ⟨i, _, s, hs, j, hj, rfl, rfl⟩)
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exact Or.inl rfl
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr rfl
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact hb (Or.inl (by omega))
    · exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩; exfalso; exact ha (Or.inl (by omega))
    · rcases h with ⟨rfl, rfl⟩
      left
      dsimp only [parId]
      have h1 : ¬ bhsIdxA k0 M s j < 12 := by unfold bhsIdxA; omega
      have h2 : ¬ bhsIdxA k0 M s j < 12 + k0 := by unfold bhsIdxA; omega
      have hrem : (bhsIdxA k0 M s j - (12 + k0)) % (2 * M + 1) = j := by
        have heq : bhsIdxA k0 M s j - (12 + k0) = j + s * (2 * M + 1) := by
          unfold bhsIdxA; omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h1, h2, hrem, hj, ↓reduceIte]
      unfold bhsIdxA bhsIdxB; omega
    · rcases h with ⟨rfl, rfl⟩
      left
      dsimp only [parId]
      have h1 : ¬ bhsIdxB k0 M s j < 12 := by unfold bhsIdxB; omega
      have h2 : ¬ bhsIdxB k0 M s j < 12 + k0 := by unfold bhsIdxB; omega
      have hrem : (bhsIdxB k0 M s j - (12 + k0)) % (2 * M + 1) = M + j := by
        have heq : bhsIdxB k0 M s j - (12 + k0) = (M + j) + s * (2 * M + 1) := by
          unfold bhsIdxB; omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hnM : ¬ M + j < M := by omega
      have h2M : M + j < 2 * M := by omega
      simp only [h1, h2, hrem, hnM, h2M, ↓reduceIte]
      unfold bhsIdxB bhsIdxC; omega
    · exfalso; exact ha (Or.inr ⟨by unfold bhsIdxU; omega, by unfold bhsIdxU; omega⟩)
  have hadj : ∀ ⦃u v : ↥Dᶜ⦄, (G.induce Dᶜ).Adj u v → par u = v ∨ par v = u := by
    intro u v huv
    change G.Adj u.1 v.1 at huv
    dsimp only [G] at huv
    rw [HarmlessSetInstance.toSimpleGraph_def, Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
    rcases huv with ⟨_, hed | hed⟩
    · rcases hpar_edge hed u.2 v.2 with h | h
      · exact Or.inl (Subtype.ext (Subtype.ext h))
      · exact Or.inr (Subtype.ext (Subtype.ext h))
    · rcases hpar_edge hed v.2 u.2 with h | h
      · exact Or.inr (Subtype.ext (Subtype.ext h))
      · exact Or.inl (Subtype.ext (Subtype.ext h))
  exact deletionToHeightThreeTreesNum_le D hD_fin hD_card
    ⟨isAcyclic_of_parent_depth par dep hp_lt hadj, par, dep, hdep_le, hp_lt, hadj⟩

end MainReduction

/-! ### Part 3: Thresholds, Degrees, Validity, and Combinatorial Correctness -/

section MainCorrectness

lemma distinctVertices_range (V : ℕ) (es : List (ℕ × ℕ)) :
    (⟨List.range V, es⟩ : Cslib.Complexity.Graph).distinctVertices = List.range V := by
  unfold Cslib.Complexity.Graph.distinctVertices Cslib.Complexity.selectDistinct
  have hlen : (List.range V).length = V := List.length_range
  have hfilt : ((List.range V).zipIdx.filter fun e : ℕ × ℕ =>
      (List.replicate (List.range V).length true).getD e.2 false &&
        decide ((List.range V).idxOf e.1 = e.2)) = (List.range V).zipIdx := by
    rw [List.filter_eq_self]
    intro ⟨a, i⟩ hai
    have hget := List.mem_zipIdx_iff_getElem?.mp hai
    rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, hval⟩
    have hi : i < V := by rwa [hlen] at hlt
    rw [List.getElem_range] at hval
    have hval' : i = a := hval
    subst hval'
    have hrep : (List.replicate (List.range V).length true).getD i false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by rw [hlen]; exact hi)]
      rfl
    have hidx : (List.range V).idxOf i = i := by
      have hn := List.nodup_range (n := V)
      have hge : (List.range V)[i]'(by rw [hlen]; exact hi) = i := List.getElem_range _
      simpa [hge] using hn.idxOf_getElem i (by rw [hlen]; exact hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hrep, hidx⟩
  rw [hfilt]
  simp [List.zipIdx_map_fst]

lemma bhsIdxA_inj {k0 M s1 j1 s2 j2 : ℕ} (hj1 : j1 < M) (hj2 : j2 < M)
    (heq : bhsIdxA k0 M s1 j1 = bhsIdxA k0 M s2 j2) : s1 = s2 ∧ j1 = j2 := by
  unfold bhsIdxA at heq
  have hsub : s1 * (2 * M + 1) + j1 = s2 * (2 * M + 1) + j2 := by omega
  have h1 := congrArg (· / (2 * M + 1)) hsub
  have h2 := congrArg (· % (2 * M + 1)) hsub
  rw [Nat.add_comm (s1 * _), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add,
    Nat.add_comm (s2 * _), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add] at h1
  rw [Nat.add_comm (s1 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_comm (s2 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨h1, h2⟩

lemma bhsIdxB_inj {k0 M s1 j1 s2 j2 : ℕ} (hj1 : j1 < M) (hj2 : j2 < M)
    (heq : bhsIdxB k0 M s1 j1 = bhsIdxB k0 M s2 j2) : s1 = s2 ∧ j1 = j2 := by
  unfold bhsIdxB at heq
  have hsub : s1 * (2 * M + 1) + (M + j1) = s2 * (2 * M + 1) + (M + j2) := by omega
  have h1 := congrArg (· / (2 * M + 1)) hsub
  have h2 := congrArg (· % (2 * M + 1)) hsub
  rw [Nat.add_comm (s1 * _), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add,
    Nat.add_comm (s2 * _), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add] at h1
  rw [Nat.add_comm (s1 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_comm (s2 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨h1, by omega⟩

lemma bhsIdxC_inj {k0 M s1 s2 : ℕ} (heq : bhsIdxC k0 M s1 = bhsIdxC k0 M s2) : s1 = s2 := by
  unfold bhsIdxC at heq
  have hsub : s1 * (2 * M + 1) + 2 * M = s2 * (2 * M + 1) + 2 * M := by omega
  have h1 := congrArg (· / (2 * M + 1)) hsub
  rw [Nat.add_comm (s1 * _), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add,
    Nat.add_comm (s2 * _), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add] at h1
  exact h1

lemma bhsIdx_disjoint {k0 M s1 j1 s2 j2 : ℕ} (hj1 : j1 < M) (hj2 : j2 < M) :
    bhsIdxA k0 M s1 j1 ≠ bhsIdxB k0 M s2 j2 ∧
    bhsIdxA k0 M s1 j1 ≠ bhsIdxC k0 M s2 ∧
    bhsIdxB k0 M s1 j1 ≠ bhsIdxC k0 M s2 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold bhsIdxA bhsIdxB at h
    have h2 := congrArg (· % (2 * M + 1)) (by omega :
      s1 * (2 * M + 1) + j1 = s2 * (2 * M + 1) + (M + j2))
    rw [Nat.add_comm (s1 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
      Nat.add_comm (s2 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
    omega
  · unfold bhsIdxA bhsIdxC at h
    have h2 := congrArg (· % (2 * M + 1)) (by omega :
      s1 * (2 * M + 1) + j1 = s2 * (2 * M + 1) + 2 * M)
    rw [Nat.add_comm (s1 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
      Nat.add_comm (s2 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
    omega
  · unfold bhsIdxB bhsIdxC at h
    have h2 := congrArg (· % (2 * M + 1)) (by omega :
      s1 * (2 * M + 1) + (M + j1) = s2 * (2 * M + 1) + 2 * M)
    rw [Nat.add_comm (s1 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
      Nat.add_comm (s2 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
    omega

lemma bhsThresholds_getD_lt {k0 k'' M : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    {v : ℕ} (hv : v < bhsNumVerts k0 vecs.length M) :
    (bhsThresholds k0 k'' M vecs target).getD v 0 =
      if v < 12 then
        ([(vecs.length - k'') * M + 1, 1, 1, 1,
          vecs.length * M + 2, 1, 1, 1,
          k'' + 1, 1, 1, 1]).getD v 0
      else if v < 12 + k0 then
        mrssColSum vecs (v - 12) - target.getD (v - 12) 0 + 1
      else
        let rem := (v - (12 + k0)) % (2 * M + 1)
        let s := (v - (12 + k0)) / (2 * M + 1)
        if rem < M then
          2 + ((List.range k0).filter fun i => decide (rem < (vecs.getD s []).getD i 0)).length
        else if rem < 2 * M then 2
        else M + 1 := by
  let n := vecs.length
  let step := 2 * M + 1
  let cycT : List ℕ :=
    [(n - k'') * M + 1, 1, 1, 1, n * M + 2, 1, 1, 1, k'' + 1, 1, 1, 1]
  let uT : List ℕ := (List.range k0).map fun i => mrssColSum vecs i - target.getD i 0 + 1
  let f : ℕ → List ℕ := fun s =>
    ((List.range M).map fun j =>
      2 + ((List.range k0).filter fun i => decide (j < (vecs.getD s []).getD i 0)).length) ++
    ((List.range M).map fun _ => 2) ++ [M + 1]
  let treeT : List ℕ := (List.range n).flatMap f
  have hcyc_len : cycT.length = 12 := rfl
  have hu_len : uT.length = k0 := by simp [uT]
  have hf_len : ∀ s, (f s).length = step := fun s => by simp [f, step]; omega
  unfold bhsThresholds
  change (cycT ++ uT ++ treeT).getD v 0 = _
  rw [List.append_assoc]
  by_cases hv12 : v < 12
  · simp only [hv12, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    rfl
  · simp only [hv12, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcyc_len]
    by_cases hvk : v < 12 + k0
    · simp only [hvk, ↓reduceIte]
      have hlt_u : v - 12 < uT.length := by rw [hu_len]; omega
      rw [List.getElem?_append_left hlt_u, List.getElem?_eq_getElem hlt_u, Option.getD_some]
      simp [uT, List.getElem_map, List.getElem_range]
    · simp only [hvk, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hu_len]
      have hidx_eq : v - 12 - k0 = v - (12 + k0) := by omega
      rw [hidx_eq]
      have hsub_lt : v - (12 + k0) < n * step := by
        unfold bhsNumVerts at hv; dsimp only [n, step]; omega
      let s := (v - (12 + k0)) / step
      let rem := (v - (12 + k0)) % step
      have hs_lt : s < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsub_lt)
      have hrem_lt : rem < step := Nat.mod_lt _ (by dsimp only [step]; omega)
      have hdecomp : v - (12 + k0) = s * step + rem :=
        (Nat.div_add_mod _ _).symm.trans (by rw [Nat.mul_comm])
      have hflat : ∀ (xs : List ℕ) (g : ℕ → List ℕ) (q r : ℕ),
          (∀ y ∈ xs, (g y).length = step) →
          (hq : q < xs.length) → r < step →
          (xs.flatMap g)[q * step + r]? = (g (xs[q]'hq))[r]? := by
        intro xs g
        induction xs with
        | nil => intro q r _ hq; simp at hq
        | cons y ys ih =>
          intro q r hlen hq hr
          have hy : (g y).length = step := hlen y List.mem_cons_self
          rcases q with _ | q
          · simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
            rw [List.getElem?_append_left (by omega)]
          · simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hge : step ≤ (q + 1) * step + r := by
              rw [Nat.succ_mul]; omega
            rw [List.getElem?_append_right (by omega), hy]
            have heq : (q + 1) * step + r - step = q * step + r := by
              rw [Nat.succ_mul]; omega
            rw [heq]
            exact ih q r (fun z hz => hlen z (List.mem_cons_of_mem _ hz)) (by simpa using hq) hr
      have hf_eq := hflat (List.range n) f s rem (fun y _ => hf_len y)
        (by rw [List.length_range]; exact hs_lt) hrem_lt
      simp only [List.getElem_range] at hf_eq
      rw [← hdecomp] at hf_eq
      change (treeT[v - (12 + k0)]?).getD 0 = _
      rw [hf_eq]
      dsimp only [f]
      have hlen1 : ((List.range M).map fun j => 2 + ((List.range k0).filter fun i =>
          decide (j < (vecs.getD s []).getD i 0)).length).length = M := by simp
      have hlen2 : ((List.range M).map fun _ : ℕ => (2 : ℕ)).length = M := by simp
      rw [List.append_assoc]
      by_cases hrm : rem < M
      · have hrm' : (v - (12 + k0)) % (2 * M + 1) < M := hrm
        simp only [hrm', ↓reduceIte]
        have hlt1 : rem < ((List.range M).map fun j =>
            2 + ((List.range k0).filter fun i =>
              decide (j < (vecs.getD s []).getD i 0)).length).length := by
          rw [hlen1]; exact hrm
        rw [List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1, Option.getD_some,
          List.getElem_map, List.getElem_range]
      · have hrm' : ¬ (v - (12 + k0)) % (2 * M + 1) < M := hrm
        simp only [hrm', ↓reduceIte]
        rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1]
        by_cases hr2m : rem < 2 * M
        · have hr2m' : (v - (12 + k0)) % (2 * M + 1) < 2 * M := hr2m
          simp only [hr2m', ↓reduceIte]
          have hlt2 : rem - M < ((List.range M).map fun _ : ℕ => (2 : ℕ)).length := by
            rw [hlen2]; omega
          rw [List.getElem?_append_left hlt2, List.getElem?_eq_getElem hlt2, Option.getD_some,
            List.getElem_map]
        · have hr2m' : ¬ (v - (12 + k0)) % (2 * M + 1) < 2 * M := hr2m
          simp only [hr2m', ↓reduceIte]
          rw [List.getElem?_append_right (by rw [hlen2]; omega), hlen2]
          have hrem0 : rem - M - M = 0 := by dsimp only [step] at hrem_lt; omega
          simp [hrem0]

private lemma vertexEquiv_symm_range (V : ℕ) (es : List (ℕ × ℕ))
    (v : {w // w ∈ (⟨List.range V, es⟩ : Cslib.Complexity.Graph).vertices}) :
    ((⟨List.range V, es⟩ : Cslib.Complexity.Graph).vertexEquiv.symm v).val = v.val := by
  let G : Cslib.Complexity.Graph := ⟨List.range V, es⟩
  have hdv : G.distinctVertices = List.range V := distinctVertices_range V es
  let k : ℕ := (G.vertexEquiv.symm v).val
  have hget : G.distinctVertices.getD k 0 = v.val := by
    have h := G.vertexEquiv_apply (G.vertexEquiv.symm v)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  have hlt : k < V := by
    have hlt0 := (G.vertexEquiv.symm v).isLt
    simpa [hdv, List.length_range] using hlt0
  have hopt : G.distinctVertices[k]? = some k := by
    have heq := congrArg (·[k]?) hdv
    simpa [List.getElem?_range hlt] using heq
  rw [List.getD_eq_getElem?_getD, hopt, Option.getD_some] at hget
  exact hget

lemma mrssToBHSMainRaw_thresholdOf {k0 k'' M : ℕ} {vecs : List (List ℕ)}
    {target : List ℕ}
    (v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}) :
    (mrssToBHSMainRaw k0 k'' M vecs target).thresholdOf v =
      (bhsThresholds k0 k'' M vecs target).getD v.val 0 := by
  have heqv := vertexEquiv_symm_range (bhsNumVerts k0 vecs.length M) (bhsEdges k0 M vecs) v
  rw [HarmlessSetInstance.thresholdOf_def]
  exact congrArg (fun idx => (bhsThresholds k0 k'' M vecs target).getD idx 0) heqv

lemma mrssToBHSMainRaw_adj_symm {k0 k'' M : ℕ} {vecs : List (List ℕ)}
    {target : List ℕ}
    {u v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}} :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u v ↔
      u.val ≠ v.val ∧
        ((u.val, v.val) ∈ bhsEdges k0 M vecs ∨ (v.val, u.val) ∈ bhsEdges k0 M vecs) :=
  by rw [HarmlessSetInstance.toSimpleGraph_def, Graph.induced_adj, Graph.toSimpleGraph_adj]; rfl

lemma mem_bhsEdges_iff {k0 M a b : ℕ} {vecs : List (List ℕ)} :
    (a, b) ∈ bhsEdges k0 M vecs ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 4) ∨
      (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 10) ∨ (a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 8) ∨
      (∃ s < vecs.length, a = 8 ∧ b = bhsIdxC k0 M s) ∨
      (∃ s < vecs.length, ∃ j < M,
        (a = 0 ∧ b = bhsIdxA k0 M s j) ∨ (a = 4 ∧ b = bhsIdxB k0 M s j) ∨
        (a = bhsIdxA k0 M s j ∧ b = bhsIdxB k0 M s j) ∨
        (a = bhsIdxB k0 M s j ∧ b = bhsIdxC k0 M s)) ∨
      (∃ i < k0, ∃ s < vecs.length, ∃ j < (vecs.getD s []).getD i 0,
        a = bhsIdxU i ∧ b = bhsIdxA k0 M s j) := by
  unfold bhsEdges
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (((h | ⟨s, hs, rfl, rfl⟩) | ⟨s, hs, j, hj, h⟩) | ⟨i, hi, s, hs, j, hj, rfl, rfl⟩)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · iterate 12 apply Or.inr
      exact Or.inl ⟨s, hs, rfl, rfl⟩
    · iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, h⟩
    · iterate 14 apply Or.inr
      exact ⟨i, hi, s, hs, j, hj, rfl, rfl⟩
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨s, hs, rfl, rfl⟩ | ⟨s, hs, j, hj, h⟩ | ⟨i, hi, s, hs, j, hj, rfl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inl (by simp [h])))
    · exact Or.inl (Or.inl (Or.inr ⟨s, hs, rfl, rfl⟩))
    · exact Or.inl (Or.inr ⟨s, hs, j, hj, h⟩)
    · exact Or.inr ⟨i, hi, s, hs, j, hj, rfl, rfl⟩

lemma bhsAdj_zero {k0 k'' M : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    {u v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}}
    (hu : u.val = 0) :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u v ↔
      v.val = 1 ∨ v.val = 3 ∨ ∃ s < vecs.length, ∃ j < M, v.val = bhsIdxA k0 M s j := by
  rw [mrssToBHSMainRaw_adj_symm, hu]
  constructor
  · rintro ⟨_, hed | hed⟩ <;> rw [mem_bhsEdges_iff] at hed
    · rcases hed with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨_, _, h1, _⟩ | ⟨s, hs, j, hj, ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, _, _, _, h1, _⟩ <;>
      first
      | exact Or.inl h2
      | exact Or.inr (Or.inr ⟨s, hs, j, hj, h2⟩)
      | ((try simp only [bhsIdxA, bhsIdxB, bhsIdxU] at h1); omega)
    · rcases hed with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, _, _, h2⟩ | ⟨_, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
        ⟨_, _, _, _, _, _, _, h2⟩ <;>
      first
      | exact Or.inr (Or.inl h1)
      | ((try simp only [bhsIdxC, bhsIdxA, bhsIdxB] at h2); omega)
  · rintro (hv | hv | ⟨s, hs, j, hj, hv⟩)
    · refine ⟨by omega, Or.inl (mem_bhsEdges_iff.mpr (Or.inl ⟨rfl, hv⟩))⟩
    · refine ⟨by omega, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, rfl⟩)))
    · refine ⟨by unfold bhsIdxA at hv; omega, Or.inl (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, Or.inl ⟨rfl, hv⟩⟩

lemma bhsAdj_four {k0 k'' M : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    {u v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}}
    (hu : u.val = 4) :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u v ↔
      v.val = 5 ∨ v.val = 7 ∨ ∃ s < vecs.length, ∃ j < M, v.val = bhsIdxB k0 M s j := by
  rw [mrssToBHSMainRaw_adj_symm, hu]
  constructor
  · rintro ⟨_, hed | hed⟩ <;> rw [mem_bhsEdges_iff] at hed
    · rcases hed with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨_, _, h1, _⟩ | ⟨s, hs, j, hj, ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, _, _, _, h1, _⟩ <;>
      first
      | exact Or.inl h2
      | exact Or.inr (Or.inr ⟨s, hs, j, hj, h2⟩)
      | ((try simp only [bhsIdxA, bhsIdxB, bhsIdxU] at h1); omega)
    · rcases hed with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, _, _, h2⟩ | ⟨_, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
        ⟨_, _, _, _, _, _, _, h2⟩ <;>
      first
      | exact Or.inr (Or.inl h1)
      | ((try simp only [bhsIdxA, bhsIdxB, bhsIdxC] at h2); omega)
  · rintro (hv | hv | ⟨s, hs, j, hj, hv⟩)
    · refine ⟨by omega, Or.inl (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 4 apply Or.inr
      exact Or.inl ⟨rfl, hv⟩
    · refine ⟨by omega, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 7 apply Or.inr
      exact Or.inl ⟨hv, rfl⟩
    · refine ⟨by unfold bhsIdxB at hv; omega, Or.inl (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, Or.inr (Or.inl ⟨rfl, hv⟩)⟩

lemma bhsAdj_eight {k0 k'' M : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    {u v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}}
    (hu : u.val = 8) :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u v ↔
      v.val = 9 ∨ v.val = 11 ∨ ∃ s < vecs.length, v.val = bhsIdxC k0 M s := by
  rw [mrssToBHSMainRaw_adj_symm, hu]
  constructor
  · rintro ⟨_, hed | hed⟩ <;> rw [mem_bhsEdges_iff] at hed
    · rcases hed with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨s, hs, h1, h2⟩ | ⟨_, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, _, _, _, h1, _⟩ <;>
      first
      | exact Or.inl h2
      | exact Or.inr (Or.inr ⟨s, hs, h2⟩)
      | ((try simp only [bhsIdxA, bhsIdxB, bhsIdxU] at h1); omega)
    · rcases hed with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ |
        ⟨_, _, _, h2⟩ | ⟨_, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
        ⟨_, _, _, _, _, _, _, h2⟩ <;>
      first
      | exact Or.inr (Or.inl h1)
      | ((try simp only [bhsIdxA, bhsIdxB, bhsIdxC] at h2); omega)
  · rintro (hv | hv | ⟨s, hs, hv⟩)
    · refine ⟨by omega, Or.inl (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 8 apply Or.inr
      exact Or.inl ⟨rfl, hv⟩
    · refine ⟨by omega, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 11 apply Or.inr
      exact Or.inl ⟨hv, rfl⟩
    · refine ⟨by unfold bhsIdxC at hv; omega, Or.inl (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 12 apply Or.inr
      exact Or.inl ⟨s, hs, rfl, hv⟩

lemma bhsAdj_U {k0 k'' M i : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (hi : i < k0)
    (hbound : ∀ s < vecs.length, ∀ i' < k0, (vecs.getD s []).getD i' 0 ≤ M)
    {u v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}}
    (hu : u.val = bhsIdxU i) :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u v ↔
      ∃ s < vecs.length, ∃ j < (vecs.getD s []).getD i 0, v.val = bhsIdxA k0 M s j := by
  rw [mrssToBHSMainRaw_adj_symm, hu]
  constructor
  · rintro ⟨_, hed | hed⟩ <;> rw [mem_bhsEdges_iff] at hed
    · rcases hed with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨_, _, h1, _⟩ | ⟨_, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i', hi', s, hs, j, hj, h1, h2⟩ <;>
      first
      | (have hie : i' = i := by unfold bhsIdxU at h1; omega
         subst hie; exact ⟨s, hs, j, hj, h2⟩)
      | (simp only [bhsIdxU, bhsIdxA, bhsIdxB] at h1; omega)
    · rcases hed with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, _, _, h2⟩ | ⟨_, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
        ⟨_, _, _, _, _, _, _, h2⟩ <;>
      (simp only [bhsIdxU, bhsIdxA, bhsIdxB, bhsIdxC] at h2; omega)
  · rintro ⟨s, hs, j, hj, hv⟩
    have hjM : j < M := lt_of_lt_of_le hj (hbound s hs i hi)
    refine ⟨by unfold bhsIdxU; unfold bhsIdxA at hv; omega, Or.inl (mem_bhsEdges_iff.mpr ?_)⟩
    iterate 14 apply Or.inr
    exact ⟨i, hi, s, hs, j, hj, rfl, hv⟩

private lemma mem_bhsEdges_large_left {k0 M a b : ℕ} {vecs : List (List ℕ)}
    (ha : 12 ≤ a) (h : (a, b) ∈ bhsEdges k0 M vecs) :
    (∃ s < vecs.length, ∃ j < M,
      (a = bhsIdxA k0 M s j ∧ b = bhsIdxB k0 M s j) ∨
      (a = bhsIdxB k0 M s j ∧ b = bhsIdxC k0 M s)) ∨
    (∃ i < k0, ∃ s < vecs.length, ∃ j < (vecs.getD s []).getD i 0,
      a = bhsIdxU i ∧ b = bhsIdxA k0 M s j) := by
  rw [mem_bhsEdges_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
    ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
    ⟨_, _, h1, _⟩ | ⟨s, hs, j, hj, ⟨h1, _⟩ | ⟨h1, _⟩ | h | h⟩ |
    ⟨i, hi, s, hs, j, hj, h⟩ <;>
  first
  | exact Or.inl ⟨s, hs, j, hj, Or.inl h⟩
  | exact Or.inl ⟨s, hs, j, hj, Or.inr h⟩
  | exact Or.inr ⟨i, hi, s, hs, j, hj, h⟩
  | omega

private lemma mem_bhsEdges_large_right {k0 M a b : ℕ} {vecs : List (List ℕ)}
    (hb : 12 ≤ b) (h : (a, b) ∈ bhsEdges k0 M vecs) :
    (∃ s < vecs.length, a = 8 ∧ b = bhsIdxC k0 M s) ∨
    (∃ s < vecs.length, ∃ j < M,
      (a = 0 ∧ b = bhsIdxA k0 M s j) ∨ (a = 4 ∧ b = bhsIdxB k0 M s j) ∨
      (a = bhsIdxA k0 M s j ∧ b = bhsIdxB k0 M s j) ∨
      (a = bhsIdxB k0 M s j ∧ b = bhsIdxC k0 M s)) ∨
    (∃ i < k0, ∃ s < vecs.length, ∃ j < (vecs.getD s []).getD i 0,
      a = bhsIdxU i ∧ b = bhsIdxA k0 M s j) := by
  rw [mem_bhsEdges_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
    ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
    ⟨s, hs, h⟩ | ⟨s, hs, j, hj, h⟩ | ⟨i, hi, s, hs, j, hj, h⟩ <;>
  first
  | exact Or.inl ⟨s, hs, h⟩
  | exact Or.inr (Or.inl ⟨s, hs, j, hj, h⟩)
  | exact Or.inr (Or.inr ⟨i, hi, s, hs, j, hj, h⟩)
  | omega

lemma bhsAdj_A {k0 k'' M s j : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (hs : s < vecs.length) (hj : j < M)
    (hbound : ∀ s' < vecs.length, ∀ i' < k0, (vecs.getD s' []).getD i' 0 ≤ M)
    {u v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}}
    (hu : u.val = bhsIdxA k0 M s j) :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u v ↔
      v.val = 0 ∨ v.val = bhsIdxB k0 M s j ∨
      ∃ i < k0, j < (vecs.getD s []).getD i 0 ∧ v.val = bhsIdxU i := by
  rw [mrssToBHSMainRaw_adj_symm, hu]
  have h12 : 12 ≤ bhsIdxA k0 M s j := by unfold bhsIdxA; omega
  constructor
  · rintro ⟨_, hed | hed⟩
    · rcases mem_bhsEdges_large_left h12 hed with
        ⟨s', _, j', hj', ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, _, _, h1, _⟩
      · obtain ⟨rfl, rfl⟩ := bhsIdxA_inj hj hj' h1; exact Or.inr (Or.inl h2)
      · exact False.elim ((bhsIdx_disjoint hj hj').1 h1)
      · unfold bhsIdxA bhsIdxU at h1; omega
    · rcases mem_bhsEdges_large_right h12 hed with
        ⟨_, _, _, h2⟩ | ⟨s', _, j', hj', ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
        ⟨i', hi', s', hs', j', hj', h1, h2⟩
      · exact False.elim ((bhsIdx_disjoint hj hj).2.1 h2)
      · obtain ⟨rfl, rfl⟩ := bhsIdxA_inj hj hj' h2; exact Or.inl h1
      · exact False.elim ((bhsIdx_disjoint hj hj').1 h2)
      · exact False.elim ((bhsIdx_disjoint hj hj').1 h2)
      · exact False.elim ((bhsIdx_disjoint hj hj').2.1 h2)
      · have hj'M : j' < M := lt_of_lt_of_le hj' (hbound s' hs' i' hi')
        obtain ⟨rfl, rfl⟩ := bhsIdxA_inj hj hj'M h2
        exact Or.inr (Or.inr ⟨i', hi', hj', h1⟩)
  · rintro (hv | hv | ⟨i, hi, hji, hv⟩)
    · refine ⟨by omega, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, Or.inl ⟨hv, rfl⟩⟩
    · refine ⟨by rw [hv]; exact (bhsIdx_disjoint hj hj).1, Or.inl (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, Or.inr (Or.inr (Or.inl ⟨rfl, hv⟩))⟩
    · refine ⟨by unfold bhsIdxA; unfold bhsIdxU at hv; omega, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 14 apply Or.inr
      exact ⟨i, hi, s, hs, j, hji, hv, rfl⟩

lemma bhsAdj_B {k0 k'' M s j : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (hs : s < vecs.length) (hj : j < M)
    (hbound : ∀ s' < vecs.length, ∀ i' < k0, (vecs.getD s' []).getD i' 0 ≤ M)
    {u v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}}
    (hu : u.val = bhsIdxB k0 M s j) :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u v ↔
      v.val = 4 ∨ v.val = bhsIdxA k0 M s j ∨ v.val = bhsIdxC k0 M s := by
  rw [mrssToBHSMainRaw_adj_symm, hu]
  have h12 : 12 ≤ bhsIdxB k0 M s j := by unfold bhsIdxB; omega
  constructor
  · rintro ⟨_, hed | hed⟩
    · rcases mem_bhsEdges_large_left h12 hed with
        ⟨s', _, j', hj', ⟨h1, _⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, _, _, _, _, h1, _⟩
      · exact False.elim ((bhsIdx_disjoint hj' hj).1 h1.symm)
      · obtain ⟨rfl, rfl⟩ := bhsIdxB_inj hj hj' h1; exact Or.inr (Or.inr h2)
      · unfold bhsIdxB bhsIdxU at h1; omega
    · rcases mem_bhsEdges_large_right h12 hed with
        ⟨_, _, _, h2⟩ | ⟨s', _, j', hj', ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩⟩ |
        ⟨i', hi', s', hs', j', hj', _, h2⟩
      · exact False.elim ((bhsIdx_disjoint hj hj).2.2 h2)
      · exact False.elim ((bhsIdx_disjoint hj' hj).1 h2.symm)
      · obtain ⟨rfl, rfl⟩ := bhsIdxB_inj hj hj' h2; exact Or.inl h1
      · obtain ⟨rfl, rfl⟩ := bhsIdxB_inj hj hj' h2; exact Or.inr (Or.inl h1)
      · exact False.elim ((bhsIdx_disjoint hj hj).2.2 h2)
      · have hj'M : j' < M := lt_of_lt_of_le hj' (hbound s' hs' i' hi')
        exact False.elim ((bhsIdx_disjoint hj'M hj).1 h2.symm)
  · rintro (hv | hv | hv)
    · refine ⟨by omega, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, Or.inr (Or.inl ⟨hv, rfl⟩)⟩
    · refine ⟨by rw [hv]; exact (bhsIdx_disjoint hj hj).1.symm, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, Or.inr (Or.inr (Or.inl ⟨hv, rfl⟩))⟩
    · refine ⟨by rw [hv]; exact (bhsIdx_disjoint hj hj).2.2, Or.inl (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, Or.inr (Or.inr (Or.inr ⟨rfl, hv⟩))⟩

lemma bhsAdj_C {k0 k'' M s : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (hs : s < vecs.length) (hM : 1 ≤ M)
    (hbound : ∀ s' < vecs.length, ∀ i' < k0, (vecs.getD s' []).getD i' 0 ≤ M)
    {u v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices}}
    (hu : u.val = bhsIdxC k0 M s) :
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj u v ↔
      v.val = 8 ∨ ∃ j < M, v.val = bhsIdxB k0 M s j := by
  rw [mrssToBHSMainRaw_adj_symm, hu]
  have h12 : 12 ≤ bhsIdxC k0 M s := by unfold bhsIdxC; omega
  have h0M : 0 < M := hM
  constructor
  · rintro ⟨_, hed | hed⟩
    · rcases mem_bhsEdges_large_left h12 hed with
        ⟨_, _, _, hj', ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, _, _, h1, _⟩
      · exact False.elim ((bhsIdx_disjoint hj' h0M).2.1 h1.symm)
      · exact False.elim ((bhsIdx_disjoint hj' h0M).2.2 h1.symm)
      · unfold bhsIdxC bhsIdxU at h1; omega
    · rcases mem_bhsEdges_large_right h12 hed with
        ⟨_, _, h1, h2⟩ | ⟨s', _, j', hj', ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨i', hi', s', hs', j', hj', _, h2⟩
      · exact Or.inl h1
      · exact False.elim ((bhsIdx_disjoint hj' h0M).2.1 h2.symm)
      · exact False.elim ((bhsIdx_disjoint hj' h0M).2.2 h2.symm)
      · exact False.elim ((bhsIdx_disjoint hj' h0M).2.2 h2.symm)
      · obtain rfl := bhsIdxC_inj h2; exact Or.inr ⟨j', hj', h1⟩
      · have hj'M : j' < M := lt_of_lt_of_le hj' (hbound s' hs' i' hi')
        exact False.elim ((bhsIdx_disjoint hj'M h0M).2.1 h2.symm)
  · rintro (hv | ⟨j, hj, hv⟩)
    · refine ⟨by omega, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 12 apply Or.inr
      exact Or.inl ⟨s, hs, hv, rfl⟩
    · refine ⟨by rw [hv]; exact (bhsIdx_disjoint hj hj).2.2.symm, Or.inr (mem_bhsEdges_iff.mpr ?_)⟩
      iterate 13 apply Or.inr
      exact Or.inl ⟨s, hs, j, hj, Or.inr (Or.inr (Or.inr ⟨hv, rfl⟩))⟩

lemma bhsAdj_cycLeaf {k0 k'' M : ℕ} {vecs : List (List ℕ)} {target : List ℕ}
    (v : {w // w ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices})
    (hv : v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨
      v.val = 9 ∨ v.val = 10 ∨ v.val = 11) :
    let _ := Classical.decRel (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.Adj
    (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph.degree v = 2 := by
  intro _
  let G := (mrssToBHSMainRaw k0 k'' M vecs target).toSimpleGraph
  let p : ℕ := if v.val = 1 then 0 else if v.val = 2 then 1 else if v.val = 3 then 2 else
    if v.val = 5 then 4 else if v.val = 6 then 5 else if v.val = 7 then 6 else
    if v.val = 9 then 8 else if v.val = 10 then 9 else 10
  let q : ℕ := if v.val = 1 then 2 else if v.val = 2 then 3 else if v.val = 3 then 0 else
    if v.val = 5 then 6 else if v.val = 6 then 7 else if v.val = 7 then 4 else
    if v.val = 9 then 10 else if v.val = 10 then 11 else 8
  have hp_mem : p ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices := by
    simp only [mrssToBHSMainRaw, List.mem_range]; unfold bhsNumVerts; dsimp only [p]
    split_ifs <;> omega
  have hq_mem : q ∈ (mrssToBHSMainRaw k0 k'' M vecs target).graph.vertices := by
    simp only [mrssToBHSMainRaw, List.mem_range]; unfold bhsNumVerts; dsimp only [q]
    split_ifs <;> omega
  have hpq_ne : (⟨p, hp_mem⟩ : {w // w ∈ _}) ≠ ⟨q, hq_mem⟩ := by
    intro h; have hval := congrArg Subtype.val h; dsimp only [p, q] at hval
    rcases hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> simp [h1] at hval
  have hsmall : ∀ {a b}, (a, b) ∈ bhsEdges k0 M vecs →
      (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 9 ∨ a = 10 ∨ a = 11) →
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
      (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 4) ∨
      (a = 9 ∧ b = 10) ∨ (a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 8) := by
    intro a b hed ha
    rw [mem_bhsEdges_iff] at hed
    rcases hed with h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨_, _, h1, _⟩ | ⟨_, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨_, _, _, _, _, _, h1, _⟩
    · exfalso; rcases h with ⟨rfl, _⟩; rcases ha with h | h | h | h | h | h | h | h | h <;> omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; rcases h with ⟨rfl, _⟩; rcases ha with h | h | h | h | h | h | h | h | h <;> omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exfalso; rcases h with ⟨rfl, _⟩; rcases ha with h | h | h | h | h | h | h | h | h <;> omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    all_goals
      exfalso
      try simp only [bhsIdxA, bhsIdxB, bhsIdxU] at h1
      rcases ha with h | h | h | h | h | h | h | h | h <;> omega
  have hsmallR : ∀ {a b}, (a, b) ∈ bhsEdges k0 M vecs →
      (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 9 ∨ b = 10 ∨ b = 11) →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨
      (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 10) ∨ (a = 10 ∧ b = 11) := by
    intro a b hed hb
    rw [mem_bhsEdges_iff] at hed
    rcases hed with h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨_, _, _, h2⟩ | ⟨_, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
      ⟨_, _, _, _, _, _, _, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; rcases h with ⟨_, rfl⟩; rcases hb with h | h | h | h | h | h | h | h | h <;> omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exfalso; rcases h with ⟨_, rfl⟩; rcases hb with h | h | h | h | h | h | h | h | h <;> omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · exfalso; rcases h with ⟨_, rfl⟩; rcases hb with h | h | h | h | h | h | h | h | h <;> omega
    all_goals
      exfalso
      simp only [bhsIdxC, bhsIdxA, bhsIdxB] at h2
      rcases hb with h | h | h | h | h | h | h | h | h <;> omega
  have hcycEdge : ∀ a b, ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 0) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨
      (a = 7 ∧ b = 4) ∨ (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 10) ∨ (a = 10 ∧ b = 11) ∨
      (a = 11 ∧ b = 8)) → (a, b) ∈ bhsEdges k0 M vecs := by
    intro a b h; rw [mem_bhsEdges_iff]
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have hnf : G.neighborFinset v = {⟨p, hp_mem⟩, ⟨q, hq_mem⟩} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · intro huv
      rw [mrssToBHSMainRaw_adj_symm] at huv
      obtain ⟨_, hed | hed⟩ := huv
      · have hs := hsmall hed hv
        dsimp only [p, q]
        rcases hv with hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' <;>
          simp only [hv'] at hs ⊢ <;>
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | omega | (right; simp [h2])
      · have hs := hsmallR hed hv
        dsimp only [p, q]
        rcases hv with hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' <;>
          simp only [hv'] at hs ⊢ <;>
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | omega | (left; simp [h1])
    · rintro (hw | hw)
      · rw [mrssToBHSMainRaw_adj_symm, hw]
        dsimp only [p]
        rcases hv with hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' <;>
          exact ⟨by simp [hv'], Or.inr (hcycEdge _ _ (by simp [hv']))⟩
      · rw [mrssToBHSMainRaw_adj_symm, hw]
        dsimp only [q]
        rcases hv with hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' <;>
          exact ⟨by simp [hv'], Or.inl (hcycEdge _ _ (by simp [hv']))⟩
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair hpq_ne]
end MainCorrectness
end Papers.arxiv_2111_06267
