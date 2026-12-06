module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.UniversalObstructionsTreeRays

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Section 5: Claim 4 (Upper Bound) and Theorem 7 (Universal Obstruction Set for Edge-Treewidth)

This module completes the proof of Theorem 7 (`arXiv:2112.07524`, Section 5):

1. **Branch 2 (`biconnected_maxEdeg_bound_of_not_etwUnivObs`)**: any biconnected `FinMultigraph`
   excluding `etwUnivObs j k` (`j : Fin 5`) satisfies `maxEdeg H.graph ≤ (3+k) * (3+k)^(4*(3+k))`.
2. **Claim 4 (`claim4_etw_upper_bound`)**: excluding `etwUnivObs j k` for all `j : Fin 5` bounds
   `etw G.graph` by a function `f k` alone (combining Branch 1, Branch 2, and Theorem 6).
3. **Theorem 7 (`theorem7_isUniversalObstruction_etw`)**: `etwUnivObs` is a universal
   `≤_wtp`-obstruction set for edge-treewidth (`IsUniversalObstruction WeakTopMinor etwParam
   etwUnivObs`).
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 4. Branch 2 (High Edge-Degree Bound), Claim 4, and Theorem 7 -/

section Branch2AndTheorem7

/-- **Branch 2 of Claim 4**: in a biconnected finite loopless multigraph `H` excluding all five
obstructions `etwUnivObs j k`, every vertex has edge-degree at most `t * t^(4t)` (`t = 3 + k`). -/
theorem biconnected_maxEdeg_bound_of_not_etwUnivObs {k : ℕ} {H : FinMultigraph}
    (hconn : H.graph.toSimpleGraph.Connected)
    (hcut : ∀ v : Fin H.n, ¬ H.graph.toSimpleGraph.IsCutVertex v)
    (hno : ∀ j : Fin 5, ¬ WeakTopMinor (etwUnivObs j k) H) :
    maxEdeg H.graph ≤ (3 + k) * (3 + k) ^ (4 * (3 + k)) := by
  classical
  let t : ℕ := 3 + k
  have ht3 : 3 ≤ t := by omega
  rw [maxEdeg_le_iff]
  intro x
  by_contra hbig
  push Not at hbig
  -- Step 1: Exclude `θ_t` (`j = 0`): every neighbor `y` has multiplicity `< t`,
  -- so `|N(x)| > t^(4t)`.
  have hmult_lt : ∀ y : Fin H.n, H.graph.edgeMultiplicity x y < t := by
    intro y
    by_contra hge; push Not at hge
    apply hno 0
    change WeakTopMinor (thetaGraph t) H
    have hxy : x ≠ y := by
      intro h; subst h
      have h0 : H.graph.edgeMultiplicity x x = 0 := by
        rw [Multigraph.edgeMultiplicity_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ he
        exact H.loopless.ne_of_isLink ((H.graph.isLink_iff).mpr he) rfl
      omega
    let E_xy : Finset (Fin H.m) := Finset.univ.filter fun e ↦ H.graph.ends e = s(x, y)
    have hcard_ge : t ≤ E_xy.card := by rwa [Multigraph.edgeMultiplicity_def] at hge
    let eqv : E_xy ≃ Fin E_xy.card := Fintype.equivFinOfCardEq (Fintype.card_coe E_xy)
    let φV : Fin (thetaGraph t).n → Fin H.n := fun v ↦ if v.1 = 0 then x else y
    let φE : Fin (thetaGraph t).m → Fin H.m := fun e ↦
      (eqv.symm ⟨e.1, by have h := e.isLt; change e.1 < t at h; omega⟩).1
    have hφV : Function.Injective φV := by
      intro a b h; dsimp only [φV] at h
      have ha : a.1 < 2 := a.isLt; have hb : b.1 < 2 := b.isLt
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact (hxy h).elim
      · exact (hxy h.symm).elim
      · exact Fin.ext (by omega)
    have hφE : Function.Injective φE := by
      intro a b h
      have hk := eqv.symm.injective (Subtype.ext h)
      have hv := congrArg Fin.val hk; dsimp only at hv
      exact Fin.ext hv
    have hsub : IsMultigraphSubgraph (thetaGraph t).graph H.graph :=
      isMultigraphSubgraph_iff.mpr ⟨⟨φV, φE, fun e ↦ by
        have hmem := (Finset.mem_filter.mp
          (eqv.symm ⟨e.1, by have h := e.isLt; change e.1 < t at h; omega⟩).2).2
        change H.graph.ends (φE e) = Sym2.map φV s(⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩)
        rw [Sym2.map_mk]; exact hmem⟩, hφV, hφE⟩
    exact weakTopMinor_iff.mpr ⟨thetaGraph t, hsub, WeakContractStar.of_iso (Multigraph.Iso.refl _)⟩
  -- Deduce `t^(4t) < (H.graph.toSimpleGraph.neighborFinset x).card`.
  let N_x : Finset (Fin H.n) := H.graph.toSimpleGraph.neighborFinset x
  have hNx_big : t ^ (4 * t) < N_x.card := by
    let E_inc : Finset (Fin H.m) := Finset.univ.filter fun e : Fin H.m ↦ H.graph.Inc e x
    have hsub_inc : E_inc ⊆ N_x.biUnion fun y ↦
        Finset.univ.filter fun e : Fin H.m ↦ H.graph.ends e = s(x, y) := by
      intro e he
      have hinc := (Finset.mem_filter.mp he).2
      rcases H.graph.exists_isLink e with ⟨a, b, hab⟩
      have hne := H.loopless.ne_of_isLink hab
      have hmem := (H.graph.inc_iff).mp hinc
      rw [hab.ends_eq, Sym2.mem_iff] at hmem
      refine Finset.mem_biUnion.mpr ?_
      rcases hmem with rfl | rfl
      · refine ⟨b, (mem_neighborFinset _ _ _).mpr ((Multigraph.toSimpleGraph_adj _).mpr
          ((H.graph.adj_iff).mpr ⟨hne, e, hab.ends_eq⟩)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.ends_eq⟩⟩
      · refine ⟨a, (mem_neighborFinset _ _ _).mpr ((Multigraph.toSimpleGraph_adj _).mpr
          ((H.graph.adj_iff).mpr ⟨hne.symm, e, hab.symm.ends_eq⟩)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm.ends_eq⟩⟩
    have hed_le : edeg H.graph x ≤ N_x.card * t := by
      have hcard_inc : edeg H.graph x = E_inc.card := by
        rw [edeg_eq, ← Set.ncard_coe_finset]; congr 1; ext e; simp [E_inc]
      calc edeg H.graph x
          = E_inc.card := hcard_inc
        _ ≤ (N_x.biUnion fun y ↦ Finset.univ.filter fun e ↦ H.graph.ends e = s(x, y)).card :=
            Finset.card_le_card hsub_inc
        _ ≤ ∑ y ∈ N_x, (Finset.univ.filter fun e ↦ H.graph.ends e = s(x, y)).card :=
            Finset.card_biUnion_le
        _ = ∑ y ∈ N_x, H.graph.edgeMultiplicity x y := by
            refine Finset.sum_congr rfl fun y _ ↦ (Multigraph.edgeMultiplicity_def _ _ _).symm
        _ ≤ ∑ _y ∈ N_x, t := Finset.sum_le_sum fun y _ ↦ (hmult_lt y).le
        _ = N_x.card * t := by rw [Finset.sum_const, smul_eq_mul]
    have hlt_mul : t * t ^ (4 * t) < t * N_x.card := by
      have hbig' : t * t ^ (4 * t) < edeg H.graph x := hbig
      have : N_x.card * t = t * N_x.card := Nat.mul_comm _ _
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  -- Step 2: `H - x` is connected (`¬ IsCutVertex x`); extract pruned tree `T` spanning `N_x`.
  let V' := {v : Fin H.n // v ≠ x}
  let H_x : SimpleGraph V' := H.graph.toSimpleGraph.induce {v : Fin H.n | v ≠ x}
  let N' : Finset V' := N_x.attach.map
    ⟨fun y : {v : Fin H.n // v ∈ N_x} ↦
        (⟨y.1, ((mem_neighborFinset _ _ _).mp y.2).ne.symm⟩ : V'),
     fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := (· ≠ x))) h)⟩
  have hN'_card : N'.card = N_x.card := by
    rw [Finset.card_map, Finset.card_attach]
  have hN'_ne : N'.Nonempty := Finset.card_pos.mp (by
    have hpow : 1 ≤ t ^ (4 * t) := Nat.one_le_pow _ _ (by omega); omega)
  have hN'_adj : ∀ y : V', y ∈ N' → H.graph.toSimpleGraph.Adj x y.1 := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨z, _, hz⟩
    have hv : z.1 = y.1 := congrArg Subtype.val hz
    rw [← hv]; exact (mem_neighborFinset _ _ _).mp z.2
  have hHx_conn : H_x.Connected := by
    obtain ⟨y0, _⟩ := hN'_ne
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨y0⟩⟩
    obtain ⟨p, hp⟩ :=
      (hconn a.1 b.1).exists_walk_notMem_support_of_not_isCutVertex (hcut x) a.2 b.2
    have hlift : ∀ {u v : Fin H.n} (q : H.graph.toSimpleGraph.Walk u v), x ∉ q.support →
        ∀ (hu : u ≠ x) (hv : v ≠ x), H_x.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v q
      induction q with
      | nil => intro _ hu hv; exact Reachable.refl _
      | @cons u v w huv rest ih =>
        intro hno hu hw
        have hv : v ≠ x := fun h ↦ hno (List.mem_cons_of_mem u (h ▸ rest.start_mem_support))
        have hadj : H_x.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
        exact hadj.reachable.trans (ih (fun h ↦ hno (List.mem_cons_of_mem u h)) hv hw)
    exact hlift p hp a.2 b.2
  obtain ⟨U, T, hNU, hT_le, hT, hleaf⟩ := exists_pruned_tree_spanning H_x hHx_conn N' hN'_ne
  let embU : U → Fin H.n := fun u ↦ u.1.1
  have hembU_inj : Function.Injective embU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hembU_ne : ∀ u : U, embU u ≠ x := fun u ↦ u.1.2
  let embHom : T →g H.graph.toSimpleGraph := ⟨embU, fun h ↦ hT_le h⟩
  have hleaf_adj : ∀ u : U, (T.neighborSet u).ncard ≤ 1 → H.graph.toSimpleGraph.Adj x (embU u) :=
    fun u hdeg ↦ hN'_adj u.1 (hleaf u hdeg)
  -- Step 3: Exclude `dot(θ_t)` (`j = 1`) → every vertex of `T` has degree `≤ t - 1`.
  have hΔ : ∀ u : U, (T.neighborSet u).ncard ≤ t - 1 := by
    intro u
    by_contra hbig_u; push Not at hbig_u
    have hge_t : t ≤ (T.neighborFinset u).card := by
      rw [← Set.ncard_coe_finset, coe_neighborFinset]; omega
    let eqv : T.neighborFinset u ≃ Fin (T.neighborFinset u).card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let nbr (i : Fin t) : U := (eqv.symm ⟨i.1, by have := i.isLt; omega⟩).1
    have hnbr_adj : ∀ i : Fin t, T.Adj u (nbr i) := fun i ↦
      (mem_neighborFinset T u _).mp (eqv.symm ⟨i.1, by have := i.isLt; omega⟩).2
    have hnbr_inj : Function.Injective nbr := fun i j h ↦ by
      have hk := eqv.symm.injective (Subtype.ext h)
      have hv := congrArg Fin.val hk; dsimp only at hv; exact Fin.ext hv
    have hray_ex : ∀ i : Fin t, ∃ (ℓ : U) (r : T.Walk (nbr i) ℓ),
        (Walk.cons (hnbr_adj i) r).IsPath ∧ (T.neighborSet ℓ).ncard ≤ 1 := fun i ↦
      exists_leaf_ray_of_adj hT.isAcyclic (hnbr_adj i)
    choose ℓ r hr_path hℓ_leaf using hray_ex
    let rayH (i : Fin t) : H.graph.toSimpleGraph.Walk (embU u) x :=
      ((Walk.cons (hnbr_adj i) (r i)).map embHom).append
        (Walk.cons (hleaf_adj (ℓ i) (hℓ_leaf i)).symm Walk.nil)
    have hrayH_path : ∀ i : Fin t, (rayH i).IsPath := fun i ↦ by
      rw [Walk.isPath_def]
      dsimp only [rayH]
      rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons]
      exact List.nodup_append.mpr
        ⟨((hr_path i).map hembU_inj).support_nodup, List.nodup_singleton x,
         fun a ha b hb ↦ by
           rw [List.mem_singleton.mp hb]; intro heq; subst heq
           rw [Walk.support_map, List.mem_map] at ha
           rcases ha with ⟨z, _, hz⟩; exact hembU_ne z hz⟩
    have hrayH_len : ∀ i : Fin t, 2 ≤ (rayH i).length := fun i ↦ by
      dsimp only [rayH]; rw [Walk.length_append, Walk.length_map, Walk.length_cons,
        Walk.length_cons, Walk.length_nil]; omega
    have hrayH_disj : ∀ i j : Fin t, i ≠ j → ∀ z : Fin H.n,
        z ∈ (rayH i).support → z ∈ (rayH j).support → z = embU u ∨ z = x := by
      intro i j hij z hzi hzj
      by_cases hzx : z = x
      · exact Or.inr hzx
      by_cases hzu : z = embU u
      · exact Or.inl hzu
      exfalso
      have hmem_r : ∀ m : Fin t, z ∈ (rayH m).support →
          ∃ v : U, v ∈ (r m).support ∧ embU v = z := by
        intro m hzm
        dsimp only [rayH] at hzm
        rcases (Walk.mem_support_append_iff _ _).mp hzm with h1 | h2
        · rw [Walk.support_map, List.mem_map] at h1
          rcases h1 with ⟨v, hv, rfl⟩
          rw [Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact (hzu rfl).elim
          · exact ⟨v, hv', rfl⟩
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at h2
          rcases h2 with rfl | rfl
          · exact ⟨ℓ m, (r m).end_mem_support, rfl⟩
          · exact (hzx rfl).elim
      obtain ⟨vi, hvi, rfl⟩ := hmem_r i hzi
      obtain ⟨vj, hvj, hvij⟩ := hmem_r j hzj
      have hv_eq : vi = vj := hembU_inj hvij.symm
      subst hv_eq
      have hp1 : (Walk.cons (hnbr_adj i) ((r i).takeUntil vi hvi)).IsPath := by
        have htake : (Walk.cons (hnbr_adj i) (r i)).takeUntil vi (List.mem_cons_of_mem u hvi) =
            Walk.cons (hnbr_adj i) ((r i).takeUntil vi hvi) := by
          have hvu : vi ≠ u := fun h ↦ hzu (congrArg embU h)
          simp only [Walk.takeUntil, hvu.symm, ↓reduceDIte]
        rw [← htake]; exact (hr_path i).takeUntil (List.mem_cons_of_mem u hvi)
      have hp2 : (Walk.cons (hnbr_adj j) ((r j).takeUntil vi hvj)).IsPath := by
        have htake : (Walk.cons (hnbr_adj j) (r j)).takeUntil vi (List.mem_cons_of_mem u hvj) =
            Walk.cons (hnbr_adj j) ((r j).takeUntil vi hvj) := by
          have hvu : vi ≠ u := fun h ↦ hzu (congrArg embU h)
          simp only [Walk.takeUntil, hvu.symm, ↓reduceDIte]
        rw [← htake]; exact (hr_path j).takeUntil (List.mem_cons_of_mem u hvj)
      have hpeq := congrArg (fun p : T.Path u vi ↦ p.1.getVert 1)
        ((hT.isAcyclic.subsingleton_path u vi).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
      dsimp only at hpeq
      rw [Walk.getVert_cons_succ, Walk.getVert_zero,
        Walk.getVert_cons_succ, Walk.getVert_zero] at hpeq
      exact hij (hnbr_inj hpeq)
    apply hno 1
    change WeakTopMinor (dotTheta t) H
    rw [dotTheta_eq_fullSubdiv ht3]
    let φ₀ : Fin (thetaGraph t).n → Fin H.n := fun v ↦ if v.1 = 0 then embU u else x
    have hφ₀_inj : Function.Injective φ₀ := by
      intro a b h; dsimp only [φ₀] at h
      have ha : a.1 < 2 := a.isLt; have hb : b.1 < 2 := b.isLt
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact (hembU_ne u h).elim
      · exact (hembU_ne u h.symm).elim
      · exact Fin.ext (by omega)
    have hrange0 : ∀ z, z ∈ Set.range φ₀ ↔ z = embU u ∨ z = x := fun z ↦
      ⟨fun ⟨v, hv⟩ ↦ by dsimp only [φ₀] at hv; split_ifs at hv <;> simp [hv],
       fun h ↦ h.elim (fun h1 ↦ ⟨⟨0, Nat.zero_lt_two⟩, by simp [φ₀, h1]⟩)
         (fun h2 ↦ ⟨⟨1, Nat.one_lt_two⟩, by simp [φ₀, h2]⟩)⟩
    have hends0 : ∀ e : Fin (thetaGraph t).m,
        s(embU u, x) = s(φ₀ (edgeEndA (thetaGraph t) e), φ₀ (edgeEndB (thetaGraph t) e)) := by
      intro e
      have h1 : s(φ₀ (edgeEndA (thetaGraph t) e), φ₀ (edgeEndB (thetaGraph t) e)) =
          Sym2.map φ₀ ((thetaGraph t).graph.ends e) := by
        rw [(edgeEnd_isLink (thetaGraph t) e).ends_eq, Sym2.map_mk]
      rw [h1]; change s(embU u, x) = Sym2.map φ₀ s(⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩)
      rw [Sym2.map_mk]; rfl
    refine weakTopMinor_subdivideEdges_of_paths (G := thetaGraph t) Finset.univ
      (isSimpleMultigraph_fullSubdiv _) φ₀ hφ₀_inj
      (fun e ↦ orientWalk (rayH e) (hends0 e))
      (fun e ↦ (orientWalk_isPath _ _).mpr (hrayH_path e))
      (fun e _ ↦ by rw [orientWalk_length]; exact hrayH_len e)
      (fun e hnot _ ↦ (hnot (Finset.mem_univ e)).elim)
      (fun e z hz hA hB hmem ↦ ?_)
      (fun e1 e2 hne z hz1 hz2 ↦ ?_)
    · have hnot : z ∉ s(φ₀ (edgeEndA (thetaGraph t) e), φ₀ (edgeEndB (thetaGraph t) e)) := by
        rw [Sym2.mem_iff]; exact fun h ↦ h.elim hA hB
      rw [← hends0 e, Sym2.mem_iff] at hnot
      exact hnot ((hrange0 z).mp hmem)
    · rw [mem_support_orientWalk] at hz1 hz2
      exact (hrange0 z).mpr (hrayH_disj e1 e2 hne z hz1 hz2)
  -- Step 4: Long `K`-path in `T` via `tree_kdist_card_le`!
  let K : Set U := {u : U | u.1 ∈ N' ∨ 3 ≤ (T.neighborSet u).ncard}
  obtain ⟨r0', hr0'⟩ := hN'_ne
  let r0 : U := ⟨r0', hNU hr0'⟩
  have hr0K : r0 ∈ K := Or.inl hr0'
  have hK_card : t ^ (4 * t) < K.ncard := by
    have hmap : Set.MapsTo (fun y : V' ↦ if h : y ∈ U then (⟨y, h⟩ : U) else r0)
        (N' : Set V') K := by
      intro y hy
      have hyU : y ∈ U := hNU (Finset.mem_coe.mp hy)
      simp only [hyU, ↓reduceDIte]
      exact Or.inl (Finset.mem_coe.mp hy)
    have hinj : Set.InjOn (fun y : V' ↦ if h : y ∈ U then (⟨y, h⟩ : U) else r0) (N' : Set V') := by
      intro a ha b hb heq
      have haU : a ∈ U := hNU (Finset.mem_coe.mp ha)
      have hbU : b ∈ U := hNU (Finset.mem_coe.mp hb)
      simp only [haU, hbU, ↓reduceDIte] at heq
      exact congrArg Subtype.val heq
    have hle := Set.ncard_le_ncard_of_injOn _ hmap hinj (Set.toFinite _)
    rw [Set.ncard_coe_finset, hN'_card] at hle
    omega
  have hkd_le := tree_kdist_card_le hT (t - 1) hΔ K (fun _ h ↦ Or.inr h) r0 hr0K (4 * t)
  have ht_sub : t - 1 + 1 = t := by omega
  rw [ht_sub] at hkd_le
  have hex_v0 : ∃ v0 : U, v0 ∈ K ∧
      4 * t < ((hT.existsUnique_path r0 v0).choose).support.countP (fun v ↦ decide (v ∈ K)) := by
    by_contra hno_v; push Not at hno_v
    have hsub : K ⊆ {u : U | u ∈ K ∧
        ((hT.existsUnique_path r0 u).choose).support.countP (fun v ↦ decide (v ∈ K)) ≤ 4 * t} :=
      fun u hu ↦ ⟨hu, hno_v u hu⟩
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hkd_le
    omega
  obtain ⟨v0, _, hv0_cnt⟩ := hex_v0
  let P_T : T.Walk r0 v0 := (hT.existsUnique_path r0 v0).choose
  have hPT : P_T.IsPath := (hT.existsUnique_path r0 v0).choose_spec.1
  let L : List U := P_T.support.filter (fun u ↦ decide (u ∈ K))
  have hL_len : 4 * t + 1 ≤ L.length := by
    have hv0' : 4 * t < P_T.support.countP (fun v ↦ decide (v ∈ K)) := hv0_cnt
    dsimp only [L]; rw [← List.countP_eq_length_filter]; omega
  let L_N : List U := L.filter (fun u ↦ decide (u.1 ∈ N'))
  let L_B : List U := L.filter (fun u ↦ !decide (u.1 ∈ N'))
  have hLN_add_LB : L_N.length + L_B.length = L.length := by
    dsimp only [L_N, L_B]
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact (List.length_eq_countP_add_countP (l := L) (p := fun u : U ↦ decide (u.1 ∈ N'))).symm
  -- Helper: given any sublist `L'` of `P_T.support` of length `≥ 2 * t`, extract `y : Fin t → U`
  -- at even indices `0, 2, …, 2(t-1)` with pairwise internally-disjoint subpaths `Q_T j` of
  -- length `≥ 2` in `T`!
  have hpath_slice : ∀ (L' : List U), L'.Sublist P_T.support → 2 * t ≤ L'.length →
      ∃ (y : Fin t → U) (hy_mem : ∀ j, y j ∈ P_T.support)
        (Q : ∀ j : Fin (t - 1), T.Walk (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)),
        (∀ j, y j ∈ L') ∧ Function.Injective y ∧
        (∀ j, (Q j).IsPath) ∧ (∀ j, 2 ≤ (Q j).length) ∧
        (∀ j v, v ∈ (Q j).support → v ∈ P_T.support) ∧
        (∀ j v, v ∈ (Q j).support → v ≠ y ⟨j.1, by omega⟩ → v ≠ y ⟨j.1 + 1, by omega⟩ →
          v ∉ Set.range y) ∧
        (∀ j1 j2, j1 ≠ j2 → ∀ v, v ∈ (Q j1).support → v ∈ (Q j2).support → v ∈ Set.range y) := by
    intro L' hsubL hlenL
    let y : Fin t → U := fun j ↦ L'[2 * j.1]'(by have := j.isLt; omega)
    have hy_in_L' : ∀ j : Fin t, y j ∈ L' := fun j ↦ List.getElem_mem _
    have hy_mem : ∀ j : Fin t, y j ∈ P_T.support := fun j ↦ hsubL.subset (hy_in_L' j)
    -- Strict monotonicity of `P_T.support.idxOf` along any sublist `L'` of a `Nodup` list!
    have hidx_mono : ∀ {a b : ℕ} (ha : a < L'.length) (hb : b < L'.length), a < b →
        P_T.support.idxOf (L'[a]'ha) < P_T.support.idxOf (L'[b]'hb) := by
      have hgen : ∀ {l1 l2 : List U}, l1.Sublist l2 → l2.Nodup →
          ∀ {a b : ℕ} (ha : a < l1.length) (hb : b < l1.length), a < b →
            l2.idxOf (l1[a]'ha) < l2.idxOf (l1[b]'hb) := by
        intro l1 l2 hsub
        induction hsub with
        | slnil => intro _ a _ ha; simp at ha
        | @cons l1 l2 x hsub ih =>
          intro hnod a b ha hb hab
          rw [List.nodup_cons] at hnod
          have ha_ne : l1[a]'ha ≠ x := fun h ↦ hnod.1 (h ▸ hsub.subset (List.getElem_mem ha))
          have hb_ne : l1[b]'hb ≠ x := fun h ↦ hnod.1 (h ▸ hsub.subset (List.getElem_mem hb))
          rw [List.idxOf_cons_ne l2 ha_ne.symm, List.idxOf_cons_ne l2 hb_ne.symm]
          exact Nat.succ_lt_succ (ih hnod.2 ha hb hab)
        | @cons_cons l1 l2 x hsub ih =>
          intro hnod a b ha hb hab
          rw [List.nodup_cons] at hnod
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b =>
              have hb_ne : l1[b]'(Nat.lt_of_succ_lt_succ hb) ≠ x := fun h ↦
                hnod.1 (h ▸ hsub.subset (List.getElem_mem _))
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.idxOf_cons_self,
                List.idxOf_cons_ne l2 hb_ne.symm]
              exact Nat.zero_lt_succ _
          | succ a =>
            cases b with
            | zero => omega
            | succ b =>
              have ha_ne : l1[a]'(Nat.lt_of_succ_lt_succ ha) ≠ x := fun h ↦
                hnod.1 (h ▸ hsub.subset (List.getElem_mem _))
              have hb_ne : l1[b]'(Nat.lt_of_succ_lt_succ hb) ≠ x := fun h ↦
                hnod.1 (h ▸ hsub.subset (List.getElem_mem _))
              simp only [List.getElem_cons_succ, List.idxOf_cons_ne l2 ha_ne.symm,
                List.idxOf_cons_ne l2 hb_ne.symm]
              exact Nat.succ_lt_succ (ih hnod.2 _ _ (Nat.lt_of_succ_lt_succ hab))
      exact fun {a b} ha hb hab ↦ hgen hsubL hPT.support_nodup ha hb hab
    have hy_inj : Function.Injective y := by
      intro i j heq; by_contra hne
      have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have := hidx_mono (a := 2 * i.1) (b := 2 * j.1) (by have := i.isLt; omega)
          (by have := j.isLt; omega) (by omega)
        change P_T.support.idxOf (y i) < P_T.support.idxOf (y j) at this
        rw [heq] at this; exact lt_irrefl _ this
      · have := hidx_mono (a := 2 * j.1) (b := 2 * i.1) (by have := j.isLt; omega)
          (by have := i.isLt; omega) (by omega)
        change P_T.support.idxOf (y j) < P_T.support.idxOf (y i) at this
        rw [heq] at this; exact lt_irrefl _ this
    -- Characterization of `idxOf` on `takeUntil` and `dropUntil` of a simple path `P_T`!
    have hidx_take_drop : ∀ (a : U) (ha : a ∈ P_T.support),
        (∀ z ∈ (P_T.takeUntil a ha).support, P_T.support.idxOf z ≤ P_T.support.idxOf a) ∧
        (∀ z ∈ (P_T.dropUntil a ha).support, P_T.support.idxOf a ≤ P_T.support.idxOf z) ∧
        (∀ z ∈ P_T.support, P_T.support.idxOf a ≤ P_T.support.idxOf z →
          z ∈ (P_T.dropUntil a ha).support) ∧
        (∀ z ∈ P_T.support, P_T.support.idxOf z ≤ P_T.support.idxOf a →
          z ∈ (P_T.takeUntil a ha).support) := by
      intro a ha
      have hspec := Walk.take_spec P_T ha
      have hsupp : P_T.support =
          (P_T.takeUntil a ha).support ++ (P_T.dropUntil a ha).support.tail :=
        (congrArg Walk.support hspec.symm).trans (Walk.support_append _ _)
      have hnod := hPT.support_nodup
      rw [hsupp] at hnod
      have hnd := List.nodup_append.mp hnod
      have hlast_take : (P_T.takeUntil a ha).support.idxOf a =
          (P_T.takeUntil a ha).support.length - 1 := by
        have hlen_t := Walk.length_support (P_T.takeUntil a ha)
        have hget : (P_T.takeUntil a ha).support[(P_T.takeUntil a ha).length]'(by omega) = a := by
          rw [← Walk.getVert_eq_support_getElem _ le_rfl, Walk.getVert_length]
        have hidx_eq : (P_T.takeUntil a ha).support.idxOf a = (P_T.takeUntil a ha).length := by
          have hlt : (P_T.takeUntil a ha).support.idxOf a < (P_T.takeUntil a ha).support.length :=
            List.idxOf_lt_length_iff.mpr (P_T.takeUntil a ha).end_mem_support
          exact (List.Nodup.getElem_inj_iff hnd.1 (i := (P_T.takeUntil a ha).support.idxOf a)
            (j := (P_T.takeUntil a ha).length)).mp ((List.getElem_idxOf hlt).trans hget.symm)
        omega
      have hidx_a : P_T.support.idxOf a = (P_T.takeUntil a ha).support.length - 1 := by
        rw [hsupp, List.idxOf_append_of_mem (P_T.takeUntil a ha).end_mem_support, hlast_take]
      have h1 : ∀ z ∈ (P_T.takeUntil a ha).support, P_T.support.idxOf z ≤ P_T.support.idxOf a := by
        intro z hz
        rw [hidx_a, hsupp, List.idxOf_append_of_mem hz]
        have hlt := List.idxOf_lt_length_iff.mpr hz
        omega
      have h2 : ∀ z ∈ (P_T.dropUntil a ha).support, P_T.support.idxOf a ≤ P_T.support.idxOf z := by
        intro z hz
        have hcons : (P_T.dropUntil a ha).support = a :: (P_T.dropUntil a ha).support.tail := by
          cases hd : (P_T.dropUntil a ha).support with
          | nil => exact (Walk.support_ne_nil _ hd).elim
          | cons h l =>
            have hh : h = a := by
              have := Walk.head_support (P_T.dropUntil a ha)
              simp only [hd, List.head_cons] at this; exact this
            rw [hh]; rfl
        rw [hcons, List.mem_cons] at hz
        rcases hz with rfl | htail
        · exact le_rfl
        · have hnot : z ∉ (P_T.takeUntil a ha).support := fun h ↦ hnd.2.2 z h z htail rfl
          rw [hidx_a, hsupp, List.idxOf_append_of_notMem hnot]
          omega
      refine ⟨h1, h2, fun z hz hle ↦ ?_, fun z hz hle ↦ ?_⟩
      · rw [hsupp, List.mem_append] at hz
        rcases hz with ht | hd
        · have hle2 := h1 z ht
          have heq : P_T.support.idxOf z = P_T.support.idxOf a := le_antisymm hle2 hle
          have hza : z = a := by
            have hzLt : P_T.support.idxOf z < P_T.support.length :=
              List.idxOf_lt_length_iff.mpr (Walk.support_takeUntil_subset_support P_T ha ht)
            have haLt : P_T.support.idxOf a < P_T.support.length := List.idxOf_lt_length_iff.mpr ha
            have := congrArg (fun k ↦ P_T.support[k]?) heq
            rw [List.getElem?_eq_getElem hzLt, List.getElem?_eq_getElem haLt,
              List.getElem_idxOf hzLt, List.getElem_idxOf haLt] at this
            exact Option.some.inj this
          rw [hza]; exact (P_T.dropUntil a ha).start_mem_support
        · exact List.mem_of_mem_tail hd
      · rw [hsupp, List.mem_append] at hz
        rcases hz with ht | hd
        · exact ht
        · have hnot : z ∉ (P_T.takeUntil a ha).support := fun h ↦ hnd.2.2 z h z hd rfl
          rw [hidx_a, hsupp, List.idxOf_append_of_notMem hnot] at hle
          have hpos : 1 ≤ (P_T.takeUntil a ha).support.length := by
            rw [Walk.length_support]; omega
          omega
    -- Build `Q j` for each `j : Fin (t - 1)`.
    have hnext_in_drop : ∀ j : Fin (t - 1),
        y ⟨j.1 + 1, by omega⟩ ∈ (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _)).support := fun j ↦
      (hidx_take_drop _ (hy_mem _)).2.2.1 _ (hy_mem _)
        (hidx_mono (a := 2 * j.1) (b := 2 * (j.1 + 1)) (by omega) (by omega) (by omega)).le
    let Q (j : Fin (t - 1)) : T.Walk (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) :=
      (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _)).takeUntil _ (hnext_in_drop j)
    have hQ_path : ∀ j, (Q j).IsPath := fun j ↦
      (hPT.dropUntil (hy_mem _)).takeUntil (hnext_in_drop j)
    have hQ_sub : ∀ j v, v ∈ (Q j).support → v ∈ P_T.support := fun j v hv ↦
      Walk.support_dropUntil_subset_support P_T (hy_mem _)
        (Walk.support_takeUntil_subset_support _ (hnext_in_drop j) hv)
    have hQ_idx : ∀ j v, v ∈ (Q j).support →
        P_T.support.idxOf (y ⟨j.1, by omega⟩) ≤ P_T.support.idxOf v ∧
        P_T.support.idxOf v ≤ P_T.support.idxOf (y ⟨j.1 + 1, by omega⟩) := by
      intro j v hv
      have hlow : P_T.support.idxOf (y ⟨j.1, by omega⟩) ≤ P_T.support.idxOf v :=
        (hidx_take_drop _ (hy_mem _)).2.1 v
          (Walk.support_takeUntil_subset_support _ (hnext_in_drop j) hv)
      -- Also `Q j` is a prefix of `P_T.takeUntil (y (j+1))` by unique path!
      have hQ_in_take : v ∈ (P_T.takeUntil (y ⟨j.1 + 1, by omega⟩) (hy_mem _)).support := by
        have hcat : (P_T.takeUntil (y ⟨j.1, by omega⟩) (hy_mem _)).append (Q j) =
            P_T.takeUntil (y ⟨j.1 + 1, by omega⟩) (hy_mem _) := by
          have hp_app : ((P_T.takeUntil (y ⟨j.1, by omega⟩) (hy_mem _)).append (Q j)).IsPath := by
            rw [Walk.isPath_def, Walk.support_append]
            have hspec := Walk.take_spec P_T (hy_mem ⟨j.1, by omega⟩)
            have hnod := hPT.support_nodup
            rw [← hspec, Walk.support_append] at hnod
            have hnd := List.nodup_append.mp hnod
            refine List.nodup_append.mpr ⟨hnd.1, (hQ_path j).support_nodup.tail, fun a ha b hb ↦ ?_⟩
            have hb_drop : b ∈ (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _)).support.tail := by
              have hsub_t : (Q j).support.tail ⊆
                  (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _)).support.tail := by
                intro w hw
                have hw1 := Walk.support_takeUntil_subset_support _ (hnext_in_drop j)
                  (List.mem_of_mem_tail hw)
                have hne_start : w ≠ y ⟨j.1, by omega⟩ := by
                  have hnod_q := (hQ_path j).support_nodup
                  have hcons : (Q j).support = y ⟨j.1, by omega⟩ :: (Q j).support.tail := by
                    cases hq : (Q j).support with
                    | nil => exact (Walk.support_ne_nil _ hq).elim
                    | cons hd tl =>
                      have hhd : hd = y ⟨j.1, by omega⟩ := by
                        have := Walk.head_support (Q j); simp only [hq, List.head_cons] at this
                        exact this
                      rw [hhd]; rfl
                  rw [hcons, List.nodup_cons] at hnod_q
                  exact fun h ↦ hnod_q.1 (h ▸ hw)
                have hcons2 : (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _)).support =
                    y ⟨j.1, by omega⟩ ::
                      (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _)).support.tail := by
                  cases hd : (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _)).support with
                  | nil => exact (Walk.support_ne_nil _ hd).elim
                  | cons hd' tl =>
                    have hhd : hd' = y ⟨j.1, by omega⟩ := by
                      have := Walk.head_support (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _))
                      simp only [hd, List.head_cons] at this; exact this
                    rw [hhd]; rfl
                rw [hcons2, List.mem_cons] at hw1
                exact hw1.resolve_left hne_start
              exact hsub_t hb
            exact hnd.2.2 a ha b hb_drop
          exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp_app⟩
            ⟨_, hPT.takeUntil (hy_mem ⟨j.1 + 1, by omega⟩)⟩)
        rw [← hcat]; exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hv)
      exact ⟨hlow, (hidx_take_drop _ (hy_mem _)).1 v hQ_in_take⟩
    have hQ_len2 : ∀ j : Fin (t - 1), 2 ≤ (Q j).length := by
      intro j
      let mid := L'[2 * j.1 + 1]'(by omega)
      have hmid_mem : mid ∈ P_T.support := hsubL.subset (List.getElem_mem _)
      have hlt1 : P_T.support.idxOf (y ⟨j.1, by omega⟩) < P_T.support.idxOf mid :=
        hidx_mono (a := 2 * j.1) (b := 2 * j.1 + 1) (by omega) (by omega) (by omega)
      have hlt2 : P_T.support.idxOf mid < P_T.support.idxOf (y ⟨j.1 + 1, by omega⟩) :=
        hidx_mono (a := 2 * j.1 + 1) (b := 2 * (j.1 + 1)) (by omega) (by omega) (by omega)
      have hmid_in_Q : mid ∈ (Q j).support := by
        have hmid_drop : mid ∈ (P_T.dropUntil (y ⟨j.1, by omega⟩) (hy_mem _)).support :=
          (hidx_take_drop _ (hy_mem _)).2.2.1 mid hmid_mem hlt1.le
        have hmid_take : mid ∈ (P_T.takeUntil (y ⟨j.1 + 1, by omega⟩) (hy_mem _)).support :=
          (hidx_take_drop _ (hy_mem _)).2.2.2 mid hmid_mem hlt2.le
        -- `mid` is not in `takeUntil (y j)` (since `idxOf mid > idxOf (y j)`), and
        -- `takeUntil (y (j+1))` equals `(takeUntil (y j)).append (Q j)`.
        have hnot_pre : mid ∉ (P_T.takeUntil (y ⟨j.1, by omega⟩) (hy_mem _)).support := fun h ↦ by
          have := (hidx_take_drop _ (hy_mem _)).1 mid h; omega
        have hcat : (P_T.takeUntil (y ⟨j.1, by omega⟩) (hy_mem _)).append (Q j) =
            P_T.takeUntil (y ⟨j.1 + 1, by omega⟩) (hy_mem _) := by
          have hp_app : ((P_T.takeUntil (y ⟨j.1, by omega⟩) (hy_mem _)).append (Q j)).IsPath := by
            rw [Walk.isPath_def, Walk.support_append]
            have hspec := Walk.take_spec P_T (hy_mem ⟨j.1, by omega⟩)
            have hnod := hPT.support_nodup
            rw [← hspec, Walk.support_append] at hnod
            have hnd := List.nodup_append.mp hnod
            refine List.nodup_append.mpr ⟨hnd.1, (hQ_path j).support_nodup.tail, fun a ha b hb ↦ ?_⟩
            have hb_mem := List.mem_of_mem_tail hb
            have hidx_b := (hQ_idx j b hb_mem).1
            have hne_start : b ≠ y ⟨j.1, by omega⟩ := by
              have hnod_q := (hQ_path j).support_nodup
              have hcons : (Q j).support = y ⟨j.1, by omega⟩ :: (Q j).support.tail := by
                cases hq : (Q j).support with
                | nil => exact (Walk.support_ne_nil _ hq).elim
                | cons hd tl =>
                  have hhd : hd = y ⟨j.1, by omega⟩ := by
                    have := Walk.head_support (Q j); simp only [hq, List.head_cons] at this
                    exact this
                  rw [hhd]; rfl
              rw [hcons, List.nodup_cons] at hnod_q
              intro h; rw [h] at hb; exact hnod_q.1 hb
            intro heq; subst heq
            have hle_a := (hidx_take_drop _ (hy_mem _)).1 a ha
            have heq_idx : P_T.support.idxOf a = P_T.support.idxOf (y ⟨j.1, by omega⟩) :=
              le_antisymm hle_a hidx_b
            have haLt : P_T.support.idxOf a < P_T.support.length :=
              List.idxOf_lt_length_iff.mpr (hQ_sub j a hb_mem)
            have hyLt : P_T.support.idxOf (y ⟨j.1, by omega⟩) < P_T.support.length :=
              List.idxOf_lt_length_iff.mpr (hy_mem _)
            have := congrArg (fun idx ↦ P_T.support[idx]?) heq_idx
            rw [List.getElem?_eq_getElem haLt, List.getElem?_eq_getElem hyLt,
              List.getElem_idxOf haLt, List.getElem_idxOf hyLt] at this
            exact hne_start (Option.some.inj this)
          exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp_app⟩
            ⟨_, hPT.takeUntil (hy_mem ⟨j.1 + 1, by omega⟩)⟩)
        rw [← hcat] at hmid_take
        exact ((Walk.mem_support_append_iff _ _).mp hmid_take).resolve_left hnot_pre
      have hne1 : mid ≠ y ⟨j.1, by omega⟩ := fun h ↦ by rw [h] at hlt1; exact lt_irrefl _ hlt1
      have hne2 : mid ≠ y ⟨j.1 + 1, by omega⟩ := fun h ↦ by rw [h] at hlt2; exact lt_irrefl _ hlt2
      have hne12 : y ⟨j.1, by omega⟩ ≠ y ⟨j.1 + 1, by omega⟩ := fun h ↦ by
        have := hy_inj h; have := congrArg Fin.val this; dsimp only at this; omega
      have hsub3 : ({y ⟨j.1, by omega⟩, mid, y ⟨j.1 + 1, by omega⟩} : Finset U) ⊆
          (Q j).support.toFinset := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact (Q j).start_mem_support
        · exact hmid_in_Q
        · exact (Q j).end_mem_support
      have hcard3 : 3 ≤ (Q j).support.toFinset.card := by
        have hc : ({y ⟨j.1, by omega⟩, mid, y ⟨j.1 + 1, by omega⟩} : Finset U).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne12]), Finset.card_pair hne2]
        exact hc ▸ Finset.card_le_card hsub3
      have hlen_supp := Walk.length_support (Q j)
      have hle_len := List.toFinset_card_le (Q j).support
      omega
    refine ⟨y, hy_mem, Q, hy_in_L', hy_inj, hQ_path, hQ_len2, hQ_sub, ?_, ?_⟩
    · rintro j v hv hne1 hne2 ⟨m, rfl⟩
      obtain ⟨hlow, hhigh⟩ := hQ_idx j (y m) hv
      have hm1 : m.1 ≠ j.1 := fun h ↦ hne1 (congrArg y (Fin.ext h))
      have hm2 : m.1 ≠ j.1 + 1 := fun h ↦ hne2 (congrArg y (Fin.ext h))
      by_cases hlt : m.1 < j.1
      · have := hidx_mono (a := 2 * m.1) (b := 2 * j.1) (by have := m.isLt; omega) (by omega)
          (by omega)
        change P_T.support.idxOf (y m) < P_T.support.idxOf (y ⟨j.1, by omega⟩) at this; omega
      · have hgt : j.1 + 1 < m.1 := by omega
        have := hidx_mono (a := 2 * (j.1 + 1)) (b := 2 * m.1) (by omega) (by have := m.isLt; omega)
          (by omega)
        change P_T.support.idxOf (y ⟨j.1 + 1, by omega⟩) < P_T.support.idxOf (y m) at this; omega
    · intro j1 j2 hne v hv1 hv2
      obtain ⟨hl1, hh1⟩ := hQ_idx j1 v hv1
      obtain ⟨hl2, hh2⟩ := hQ_idx j2 v hv2
      have hne' : j1.1 ≠ j2.1 := fun h ↦ hne (Fin.ext h)
      have hv_in : v ∈ P_T.support := hQ_sub j1 v hv1
      have hidx_eq_imp : ∀ {w : U}, w ∈ P_T.support → P_T.support.idxOf v = P_T.support.idxOf w →
          v = w := fun {w} hw heq ↦ by
        have hvLt : P_T.support.idxOf v < P_T.support.length := List.idxOf_lt_length_iff.mpr hv_in
        have hwLt : P_T.support.idxOf w < P_T.support.length := List.idxOf_lt_length_iff.mpr hw
        have := congrArg (fun k ↦ P_T.support[k]?) heq
        rw [List.getElem?_eq_getElem hvLt, List.getElem?_eq_getElem hwLt,
          List.getElem_idxOf hvLt, List.getElem_idxOf hwLt] at this
        exact Option.some.inj this
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · by_cases hadj_j : j1.1 + 1 = j2.1
        · have heq_y : y ⟨j1.1 + 1, by omega⟩ = y ⟨j2.1, by omega⟩ :=
            congrArg y (Fin.ext hadj_j)
          rw [heq_y] at hh1
          exact ⟨⟨j2.1, by omega⟩, (hidx_eq_imp (hy_mem _) (le_antisymm hh1 hl2)).symm⟩
        · exfalso
          have := hidx_mono (a := 2 * (j1.1 + 1)) (b := 2 * j2.1) (by omega) (by omega) (by omega)
          change P_T.support.idxOf (y ⟨j1.1 + 1, by omega⟩) <
            P_T.support.idxOf (y ⟨j2.1, by omega⟩) at this
          omega
      · by_cases hadj_j : j2.1 + 1 = j1.1
        · have heq_y : y ⟨j2.1 + 1, by omega⟩ = y ⟨j1.1, by omega⟩ :=
            congrArg y (Fin.ext hadj_j)
          rw [heq_y] at hh2
          exact ⟨⟨j1.1, by omega⟩, (hidx_eq_imp (hy_mem _) (le_antisymm hh2 hl1)).symm⟩
        · exfalso
          have := hidx_mono (a := 2 * (j2.1 + 1)) (b := 2 * j1.1) (by omega) (by omega) (by omega)
          change P_T.support.idxOf (y ⟨j2.1 + 1, by omega⟩) <
            P_T.support.idxOf (y ⟨j1.1, by omega⟩) at this
          omega
  -- Helper: fan-graph vertex embedding and edge classification.
  have hfan_edge_ends : ∀ (e : Fin (fanGraph t).m),
      (∀ (he : e.1 < t), (fanGraph t).graph.ends e =
        s((⟨0, by change 0 < t + 1; omega⟩ : Fin (fanGraph t).n),
          ⟨e.1 + 1, by change e.1 + 1 < t + 1; omega⟩)) ∧
      (∀ (he : ¬ e.1 < t), (fanGraph t).graph.ends e =
        s((⟨e.1 - t + 1, by
            change e.1 - t + 1 < t + 1; have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩ :
            Fin (fanGraph t).n),
          ⟨e.1 - t + 2, by
            change e.1 - t + 2 < t + 1
            have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩)) := by
    intro e
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · change fanEnds t ⟨e.1, e.isLt⟩ = _; rw [fanEnds_eq]; simp only [he, ↓reduceDIte]; rfl
    · change fanEnds t ⟨e.1, e.isLt⟩ = _; rw [fanEnds_eq]; simp only [he, ↓reduceDIte]; rfl
  -- Step 5: Split on `2 * t ≤ L_N.length` (→ `tildeFan t`) vs `2 * t ≤ L_B.length` (→ `dotFan t`).
  by_cases hLN : 2 * t ≤ L_N.length
  · -- Subcase A: `tildeFan t ≤_wtp H`, contradicting `hno 2`!
    have hsubLN : L_N.Sublist P_T.support :=
      (List.filter_sublist).trans List.filter_sublist
    obtain ⟨y, _, Q, hy_in, hy_inj, hQ_path, hQ_len2, _, hQ_avoid, hQ_disj⟩ :=
      hpath_slice L_N hsubLN hLN
    have hy_adj_x : ∀ j : Fin t, H.graph.toSimpleGraph.Adj x (embU (y j)) := fun j ↦
      hN'_adj (y j).1 (of_decide_eq_true (List.mem_filter.mp (hy_in j)).2)
    let φ₀ : Fin (fanGraph t).n → Fin H.n := fun v ↦
      if hv : v.1 = 0 then x
      else embU (y ⟨v.1 - 1, by have := v.isLt; change v.1 < t + 1 at this; omega⟩)
    have hφ₀_inj : Function.Injective φ₀ := by
      intro a b h; dsimp only [φ₀] at h
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (by omega)
      · simp only [ha, hb, ↓reduceDIte] at h; exact (hembU_ne _ h.symm).elim
      · simp only [ha, hb, ↓reduceDIte] at h; exact (hembU_ne _ h).elim
      · simp only [ha, hb, ↓reduceDIte] at h
        have hv := congrArg Fin.val (hy_inj (hembU_inj h)); dsimp only at hv
        exact Fin.ext (by omega)
    have hrange0 : ∀ z, z ∈ Set.range φ₀ ↔ z = x ∨ ∃ j : Fin t, z = embU (y j) := fun z ↦ by
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v.1 = 0
        · exact Or.inl (by dsimp only [φ₀]; simp only [hv, ↓reduceDIte])
        · exact Or.inr ⟨⟨v.1 - 1, by have := v.isLt; change v.1 < t + 1 at this; omega⟩,
            by dsimp only [φ₀]; simp only [hv, ↓reduceDIte]⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨⟨0, by change 0 < t + 1; omega⟩, by dsimp only [φ₀]; simp⟩
        · refine ⟨⟨j.1 + 1, by change j.1 + 1 < t + 1; have := j.isLt; omega⟩, ?_⟩
          dsimp only [φ₀]
          have hne0 : ¬ j.1 + 1 = 0 := by omega
          simp only [hne0, ↓reduceDIte]
          congr 2
    have hq_ex : ∀ e : Fin (fanGraph t).m,
        ∃ (q : H.graph.toSimpleGraph.Walk (φ₀ (edgeEndA (fanGraph t) e))
            (φ₀ (edgeEndB (fanGraph t) e))),
          q.IsPath ∧
          (e.1 < t → q.length = 1) ∧
          (∀ he : ¬ e.1 < t, 2 ≤ q.length ∧
            ∀ z, z ∈ q.support ↔
              ∃ v ∈ (Q ⟨e.1 - t, by
                have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩).support,
                embU v = z) := by
      intro e
      have hsym : s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) =
          Sym2.map φ₀ ((fanGraph t).graph.ends e) := by
        rw [(edgeEnd_isLink (fanGraph t) e).ends_eq, Sym2.map_mk]
      by_cases he : e.1 < t
      · have hs : s(x, embU (y ⟨e.1, he⟩)) =
            s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) := by
          rw [hsym, (hfan_edge_ends e).1 he, Sym2.map_mk]
          refine congrArg₂ (fun a b ↦ s(a, b)) (by dsimp only [φ₀]; simp) ?_
          dsimp only [φ₀]
          have hne0 : ¬ e.1 + 1 = 0 := by omega
          simp only [hne0, ↓reduceDIte]; congr 2
        refine ⟨orientWalk (Walk.cons (hy_adj_x ⟨e.1, he⟩) Walk.nil) hs,
          (orientWalk_isPath _ _).mpr
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [(hy_adj_x _).ne])),
          fun _ ↦ by rw [orientWalk_length]; rfl, fun hnot ↦ (hnot he).elim⟩
      · have hjLt : e.1 - t < t - 1 := by
          have := e.isLt; change e.1 < t + (t - 1) at this; omega
        have hs : s(embU (y ⟨e.1 - t, by omega⟩), embU (y ⟨e.1 - t + 1, by omega⟩)) =
            s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) := by
          rw [hsym, (hfan_edge_ends e).2 he, Sym2.map_mk]
          have hne1 : ¬ e.1 - t + 1 = 0 := by omega
          have hne2 : ¬ e.1 - t + 2 = 0 := by omega
          refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
          · dsimp only [φ₀]; simp only [hne1, ↓reduceDIte]; congr 2
          · dsimp only [φ₀]; simp only [hne2, ↓reduceDIte]; congr 2
        refine ⟨orientWalk ((Q ⟨e.1 - t, hjLt⟩).map embHom) hs,
          (orientWalk_isPath _ _).mpr ((hQ_path _).map hembU_inj),
          fun hlt ↦ (he hlt).elim,
          fun _ ↦ ⟨by rw [orientWalk_length, Walk.length_map]; exact hQ_len2 _,
            fun z ↦ by rw [mem_support_orientWalk, Walk.support_map, List.mem_map]; rfl⟩⟩
    choose q hq_path hq_spoke hq_path_edge using hq_ex
    apply hno 2
    change WeakTopMinor (tildeFan t) H
    refine weakTopMinor_subdivideEdges_of_paths (G := fanGraph t) (fanInteriorPathEdges t)
      ((isSimpleMultigraph_fanGraph t).subdivideEdges _) φ₀ hφ₀_inj q hq_path
      (fun e heS ↦ by
        have hge := (Finset.mem_filter.mp heS).2
        exact (hq_path_edge e (by omega)).1)
      (fun e hnotS hlen ↦ by
        have hge : ¬ e.1 < t := fun hlt ↦ by have := hq_spoke e hlt; omega
        have hnot' : ¬ (t + 1 ≤ e.1 ∧ e.1 + 1 < t + (t - 1)) := fun h ↦
          hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have heLt : e.1 < t + (t - 1) := e.isLt
        by_cases hfirst : e.1 = t
        · refine ⟨⟨1, by change 1 < t + 1; omega⟩, ?_, ?_⟩
          · rw [(hfan_edge_ends e).2 hge, Sym2.mem_iff]; left; exact Fin.ext (by dsimp only; omega)
          · rw [edeg_fanGraph (by omega)]; simp [show (1 : ℕ) ≠ 0 by omega]
        · refine ⟨⟨t, by change t < t + 1; omega⟩, ?_, ?_⟩
          · rw [(hfan_edge_ends e).2 hge, Sym2.mem_iff]; right; exact Fin.ext (by dsimp only; omega)
          · rw [edeg_fanGraph (by omega)]; simp [show t ≠ 0 by omega])
      (fun e z hz hA hB hmem ↦ ?_)
      (fun e1 e2 hne z hz1 hz2 ↦ ?_)
    · by_cases he : e.1 < t
      · have hlen := hq_spoke e he
        obtain ⟨w, h1, rest, hqeq⟩ := walk_cons_decomp' (q e) (by omega)
        have hr0 : rest.length = 0 := by rw [hqeq, Walk.length_cons] at hlen; omega
        cases rest with
        | nil =>
          rw [hqeq, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
          exact hz.elim hA hB
        | cons _ _ => simp at hr0
      · obtain ⟨v, hv, rfl⟩ := (hq_path_edge e he).2 z |>.mp hz
        rcases (hrange0 (embU v)).mp hmem with hx | ⟨j, hj⟩
        · exact hembU_ne v hx
        · have hnot : embU v ∉ s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) := by
            rw [Sym2.mem_iff]; exact fun h ↦ h.elim hA hB
          have hsym : s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) =
              Sym2.map φ₀ ((fanGraph t).graph.ends e) := by
            rw [(edgeEnd_isLink (fanGraph t) e).ends_eq, Sym2.map_mk]
          rw [hsym, (hfan_edge_ends e).2 he, Sym2.map_mk, Sym2.mem_iff] at hnot
          push Not at hnot
          have hv1 : v ≠ y ⟨e.1 - t, by
              have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩ := by
            intro h; apply hnot.1; rw [h]; dsimp only [φ₀]
            have hne0 : ¬ e.1 - t + 1 = 0 := by omega
            simp only [hne0, ↓reduceDIte]; congr 2
          have hv2 : v ≠ y ⟨e.1 - t + 1, by
              have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩ := by
            intro h; apply hnot.2; rw [h]; dsimp only [φ₀]
            have hne0 : ¬ e.1 - t + 2 = 0 := by omega
            simp only [hne0, ↓reduceDIte]; congr 2
          exact hQ_avoid ⟨e.1 - t, by have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩
            v hv hv1 hv2 ⟨j, (hembU_inj hj).symm⟩
    · -- Disjointness of `q e1` and `q e2` (`e1 ≠ e2`):
      have hspoke_in_range : ∀ e : Fin (fanGraph t).m, e.1 < t →
          z ∈ (q e).support → z ∈ Set.range φ₀ := by
        intro e he hz
        have hlen := hq_spoke e he
        obtain ⟨_, _, rest, hqeq⟩ := walk_cons_decomp' (q e) (by omega)
        have hr0 : rest.length = 0 := by rw [hqeq, Walk.length_cons] at hlen; omega
        cases rest with
        | nil =>
          rw [hqeq, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
          exact hz.elim (fun h ↦ ⟨_, h.symm⟩) (fun h ↦ ⟨_, h.symm⟩)
        | cons _ _ => simp at hr0
      by_cases h1 : e1.1 < t
      · exact hspoke_in_range e1 h1 hz1
      by_cases h2 : e2.1 < t
      · exact hspoke_in_range e2 h2 hz2
      obtain ⟨v1, hv1, rfl⟩ := (hq_path_edge e1 h1).2 z |>.mp hz1
      obtain ⟨v2, hv2, hv12⟩ := (hq_path_edge e2 h2).2 (embU v1) |>.mp hz2
      have hveq : v1 = v2 := hembU_inj hv12.symm
      subst hveq
      have hjne : (⟨e1.1 - t, by have := e1.isLt; change e1.1 < t + (t - 1) at this; omega⟩ :
          Fin (t - 1)) ≠
            ⟨e2.1 - t, by have := e2.isLt; change e2.1 < t + (t - 1) at this; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this
        exact hne (Fin.ext (by omega))
      obtain ⟨j, hj⟩ := hQ_disj _ _ hjne v1 hv1 hv2
      exact (hrange0 (embU v1)).mpr (Or.inr ⟨j, congrArg embU hj.symm⟩)
  · -- Subcase B: `2 * t ≤ L_B.length` → `dotFan t ≤_wtp H`, contradicting `hno 3`!
    have hLB : 2 * t ≤ L_B.length := by omega
    have hsubLB : L_B.Sublist P_T.support :=
      (List.filter_sublist).trans List.filter_sublist
    obtain ⟨y, hy_mem, Q, hy_in, hy_inj, hQ_path, hQ_len2, hQ_sub, hQ_avoid, hQ_disj⟩ :=
      hpath_slice L_B hsubLB hLB
    -- Each `y j` is in `K \ N'`, so `3 ≤ deg_T(y j)`, hence has a neighbor `z_j ∉ P_T.support`!
    have hoff_ex : ∀ j : Fin t, ∃ z : U, T.Adj (y j) z ∧ z ∉ P_T.support := by
      intro j
      have hmemL := (List.mem_filter.mp (hy_in j)).1
      have hnotN : (y j).1 ∉ N' := by
        have hb := (List.mem_filter.mp (hy_in j)).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
        exact hb
      have hdeg3 : 3 ≤ (T.neighborSet (y j)).ncard :=
        (of_decide_eq_true (List.mem_filter.mp hmemL).2).resolve_left hnotN
      have hon_le2 := isAcyclic_ncard_neighbors_on_path_le_two hT.isAcyclic P_T hPT (hy_mem j)
      by_contra hno_z; push Not at hno_z
      have hsub : T.neighborSet (y j) ⊆ T.neighborSet (y j) ∩ {v | v ∈ P_T.support} :=
        fun z hz ↦ ⟨hz, hno_z z ((SimpleGraph.mem_neighborSet _ _ _).mp hz)⟩
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hon_le2
      omega
    choose z_off hz_adj hz_not_P using hoff_ex
    have hray_ex : ∀ j : Fin t, ∃ (ℓ : U) (r : T.Walk (z_off j) ℓ),
        (Walk.cons (hz_adj j) r).IsPath ∧ (T.neighborSet ℓ).ncard ≤ 1 := fun j ↦
      exists_leaf_ray_of_adj hT.isAcyclic (hz_adj j)
    choose ℓ r hr_path hℓ_leaf using hray_ex
    -- Each ray `r j` avoids `P_T.support` completely!
    have hr_avoid_P : ∀ j : Fin t, ∀ v ∈ (r j).support, v ∉ P_T.support := by
      intro j v hv hvP
      have hvy : v ≠ y j := fun h ↦ by
        have hnod := List.nodup_cons.mp (hr_path j).support_nodup
        exact hnod.1 (h ▸ hv)
      -- Two distinct simple paths in `T` from `y j` to `v`:
      -- (1) `Walk.cons (hz_adj j) ((r j).takeUntil v hv)` (starts with `z_off j ∉ P_T.support`),
      -- (2) the unique path in `T` between `y j` and `v` (which lies inside `P_T.support`!).
      have htake_eq : (Walk.cons (hz_adj j) (r j)).takeUntil v (List.mem_cons_of_mem _ hv) =
          Walk.cons (hz_adj j) ((r j).takeUntil v hv) := by
        simp only [Walk.takeUntil, hvy.symm, ↓reduceDIte]
      have hp1 : (Walk.cons (hz_adj j) ((r j).takeUntil v hv)).IsPath := by
        rw [← htake_eq]; exact (hr_path j).takeUntil (List.mem_cons_of_mem _ hv)
      -- Path inside `P_T` from `y j` to `v`:
      have hp2_ex : ∃ p : T.Walk (y j) v, p.IsPath ∧ ∀ w ∈ p.support, w ∈ P_T.support := by
        by_cases hv_drop : v ∈ (P_T.dropUntil (y j) (hy_mem j)).support
        · refine ⟨(P_T.dropUntil (y j) (hy_mem j)).takeUntil v hv_drop,
            (hPT.dropUntil (hy_mem j)).takeUntil hv_drop, fun w hw ↦
              Walk.support_dropUntil_subset_support P_T (hy_mem j)
                (Walk.support_takeUntil_subset_support _ hv_drop hw)⟩
        · have hv_take : v ∈ (P_T.takeUntil (y j) (hy_mem j)).support := by
            rw [← Walk.take_spec P_T (hy_mem j)] at hvP
            exact ((Walk.mem_support_append_iff _ _).mp hvP).resolve_right hv_drop
          refine ⟨((P_T.takeUntil (y j) (hy_mem j)).dropUntil v hv_take).reverse,
            ((hPT.takeUntil (hy_mem j)).dropUntil hv_take).reverse, fun w hw ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hw
              exact Walk.support_takeUntil_subset_support P_T (hy_mem j)
                (Walk.support_dropUntil_subset_support _ hv_take hw)⟩
      obtain ⟨p2, hp2, hp2_sub⟩ := hp2_ex
      have hpeq : Walk.cons (hz_adj j) ((r j).takeUntil v hv) = p2 :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
      have hz_mem : z_off j ∈ p2.support := by
        rw [← hpeq]; exact List.mem_cons_of_mem _ ((r j).takeUntil v hv).start_mem_support
      exact hz_not_P j (hp2_sub (z_off j) hz_mem)
    -- Rays `r j1` and `r j2` (`j1 ≠ j2`) are completely disjoint!
    have hr_disj : ∀ j1 j2 : Fin t, j1 ≠ j2 → ∀ v, v ∈ (r j1).support → v ∉ (r j2).support := by
      intro j1 j2 hne v hv1 hv2
      have hvy1 : v ≠ y j1 := fun h ↦ hr_avoid_P j1 v hv1 (h ▸ hy_mem j1)
      have hvy2 : v ≠ y j2 := fun h ↦ hr_avoid_P j2 v hv2 (h ▸ hy_mem j2)
      -- Path 1 from `y j1` to `v` via `r j1`:
      have hp1 : (Walk.cons (hz_adj j1) ((r j1).takeUntil v hv1)).IsPath := by
        have htake : (Walk.cons (hz_adj j1) (r j1)).takeUntil v (List.mem_cons_of_mem _ hv1) =
            Walk.cons (hz_adj j1) ((r j1).takeUntil v hv1) := by
          simp only [Walk.takeUntil, hvy1.symm, ↓reduceDIte]
        rw [← htake]; exact (hr_path j1).takeUntil (List.mem_cons_of_mem _ hv1)
      -- Path 2 from `y j1` to `v`: subpath of `P_T` from `y j1` to `y j2`, then `r j2` to `v`!
      have hpP_ex : ∃ pP : T.Walk (y j1) (y j2), pP.IsPath ∧ ∀ w ∈ pP.support, w ∈ P_T.support := by
        by_cases hdrop : y j2 ∈ (P_T.dropUntil (y j1) (hy_mem j1)).support
        · refine ⟨(P_T.dropUntil (y j1) (hy_mem j1)).takeUntil (y j2) hdrop,
            (hPT.dropUntil (hy_mem j1)).takeUntil hdrop, fun w hw ↦
              Walk.support_dropUntil_subset_support P_T (hy_mem j1)
                (Walk.support_takeUntil_subset_support _ hdrop hw)⟩
        · have htake : y j2 ∈ (P_T.takeUntil (y j1) (hy_mem j1)).support := by
            have hy2 := hy_mem j2
            rw [← Walk.take_spec P_T (hy_mem j1)] at hy2
            exact ((Walk.mem_support_append_iff _ _).mp hy2).resolve_right hdrop
          refine ⟨((P_T.takeUntil (y j1) (hy_mem j1)).dropUntil (y j2) htake).reverse,
            ((hPT.takeUntil (hy_mem j1)).dropUntil htake).reverse, fun w hw ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hw
              exact Walk.support_takeUntil_subset_support P_T (hy_mem j1)
                (Walk.support_dropUntil_subset_support _ htake hw)⟩
      obtain ⟨pP, hpP, hpP_sub⟩ := hpP_ex
      have hp_r2 : (Walk.cons (hz_adj j2) ((r j2).takeUntil v hv2)).IsPath := by
        have htake : (Walk.cons (hz_adj j2) (r j2)).takeUntil v (List.mem_cons_of_mem _ hv2) =
            Walk.cons (hz_adj j2) ((r j2).takeUntil v hv2) := by
          simp only [Walk.takeUntil, hvy2.symm, ↓reduceDIte]
        rw [← htake]; exact (hr_path j2).takeUntil (List.mem_cons_of_mem _ hv2)
      let p2 : T.Walk (y j1) v := pP.append (Walk.cons (hz_adj j2) ((r j2).takeUntil v hv2))
      have hp2 : p2.IsPath := by
        rw [Walk.isPath_def]; dsimp only [p2]
        rw [Walk.support_append, Walk.support_cons, List.tail_cons]
        refine List.nodup_append.mpr ⟨hpP.support_nodup, (hp_r2.of_cons).support_nodup,
          fun a ha b hb heq ↦ ?_⟩
        subst heq
        exact hr_avoid_P j2 a (Walk.support_takeUntil_subset_support (r j2) hv2 hb) (hpP_sub a ha)
      have hpeq : Walk.cons (hz_adj j1) ((r j1).takeUntil v hv1) = p2 :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
      have hpP_len : 1 ≤ pP.length := by
        have hlen_of_ne : ∀ {a b : U} (q : T.Walk a b), a ≠ b → 1 ≤ q.length := fun q h ↦ by
          cases q with
          | nil => exact (h rfl).elim
          | cons _ _ => exact Nat.succ_pos _
        exact hlen_of_ne pP (fun h ↦ hne (hy_inj h))
      obtain ⟨w1, hw1, pP', hpP_eq⟩ := walk_cons_decomp' pP hpP_len
      have hget1 : z_off j1 = w1 := by
        have h1 : (Walk.cons (hz_adj j1) ((r j1).takeUntil v hv1)).getVert 1 = z_off j1 := by
          rw [Walk.getVert_cons_succ, Walk.getVert_zero]
        rw [← h1, hpeq]
        dsimp only [p2]
        rw [hpP_eq, Walk.cons_append, Walk.getVert_cons_succ, Walk.getVert_zero]
      have hw1_mem : w1 ∈ pP.support := by
        rw [hpP_eq]; exact List.mem_cons_of_mem _ pP'.start_mem_support
      exact hz_not_P j1 (hget1.symm ▸ hpP_sub w1 hw1_mem)
    -- Lift rays `R_H j : Walk x (embU (y j))` of length `≥ 2` in `H`!
    let rayH (j : Fin t) : H.graph.toSimpleGraph.Walk x (embU (y j)) :=
      (((Walk.cons (hz_adj j) (r j)).map embHom).append
        (Walk.cons (hleaf_adj (ℓ j) (hℓ_leaf j)).symm Walk.nil)).reverse
    have hrayH_path : ∀ j : Fin t, (rayH j).IsPath := fun j ↦ by
      dsimp only [rayH]
      refine Walk.IsPath.reverse ?_
      rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons]
      exact List.nodup_append.mpr
        ⟨((hr_path j).map hembU_inj).support_nodup, List.nodup_singleton x,
         fun a ha b hb ↦ by
           rw [List.mem_singleton.mp hb]; intro heq; subst heq
           rw [Walk.support_map, List.mem_map] at ha
           rcases ha with ⟨w, _, hw⟩; exact hembU_ne w hw⟩
    have hrayH_len : ∀ j : Fin t, 2 ≤ (rayH j).length := fun j ↦ by
      dsimp only [rayH]; rw [Walk.length_reverse, Walk.length_append, Walk.length_map,
        Walk.length_cons, Walk.length_cons, Walk.length_nil]; omega
    have hrayH_supp : ∀ j z, z ∈ (rayH j).support →
        z = x ∨ z = embU (y j) ∨ ∃ v ∈ (r j).support, embU v = z := by
      intro j z hz
      dsimp only [rayH] at hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
      · rw [Walk.support_map, List.mem_map] at h1
        rcases h1 with ⟨v, hv, rfl⟩
        rw [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨v, hv', rfl⟩)
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h2
        rcases h2 with rfl | rfl
        · exact Or.inr (Or.inr ⟨ℓ j, (r j).end_mem_support, rfl⟩)
        · exact Or.inl rfl
    -- Now embed `dotFan t = weakSubdiv (fanGraph t)` via `weakTopMinor_subdivideEdges_of_paths`!
    let φ₀ : Fin (fanGraph t).n → Fin H.n := fun v ↦
      if hv : v.1 = 0 then x
      else embU (y ⟨v.1 - 1, by have := v.isLt; change v.1 < t + 1 at this; omega⟩)
    have hφ₀_inj : Function.Injective φ₀ := by
      intro a b h; dsimp only [φ₀] at h
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (by omega)
      · simp only [ha, hb, ↓reduceDIte] at h; exact (hembU_ne _ h.symm).elim
      · simp only [ha, hb, ↓reduceDIte] at h; exact (hembU_ne _ h).elim
      · simp only [ha, hb, ↓reduceDIte] at h
        have hv := congrArg Fin.val (hy_inj (hembU_inj h)); dsimp only at hv
        exact Fin.ext (by omega)
    have hrange0 : ∀ z, z ∈ Set.range φ₀ ↔ z = x ∨ ∃ j : Fin t, z = embU (y j) := fun z ↦ by
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v.1 = 0
        · exact Or.inl (by dsimp only [φ₀]; simp only [hv, ↓reduceDIte])
        · exact Or.inr ⟨⟨v.1 - 1, by have := v.isLt; change v.1 < t + 1 at this; omega⟩,
            by dsimp only [φ₀]; simp only [hv, ↓reduceDIte]⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨⟨0, by change 0 < t + 1; omega⟩, by dsimp only [φ₀]; simp⟩
        · refine ⟨⟨j.1 + 1, by change j.1 + 1 < t + 1; have := j.isLt; omega⟩, ?_⟩
          dsimp only [φ₀]
          have hne0 : ¬ j.1 + 1 = 0 := by omega
          simp only [hne0, ↓reduceDIte]
          congr 2
    have hq_ex : ∀ e : Fin (fanGraph t).m,
        ∃ (q : H.graph.toSimpleGraph.Walk (φ₀ (edgeEndA (fanGraph t) e))
            (φ₀ (edgeEndB (fanGraph t) e))),
          q.IsPath ∧ 2 ≤ q.length ∧
          (∀ he : e.1 < t, ∀ z, z ∈ q.support ↔ z ∈ (rayH ⟨e.1, he⟩).support) ∧
          (∀ he : ¬ e.1 < t, ∀ z, z ∈ q.support ↔
            ∃ v ∈ (Q ⟨e.1 - t, by have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩).support,
              embU v = z) := by
      intro e
      have hsym : s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) =
          Sym2.map φ₀ ((fanGraph t).graph.ends e) := by
        rw [(edgeEnd_isLink (fanGraph t) e).ends_eq, Sym2.map_mk]
      by_cases he : e.1 < t
      · have hs : s(x, embU (y ⟨e.1, he⟩)) =
            s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) := by
          rw [hsym, (hfan_edge_ends e).1 he, Sym2.map_mk]
          refine congrArg₂ (fun a b ↦ s(a, b)) (by dsimp only [φ₀]; simp) ?_
          dsimp only [φ₀]; have hne0 : ¬ e.1 + 1 = 0 := by omega
          simp only [hne0, ↓reduceDIte]; congr 2
        refine ⟨orientWalk (rayH ⟨e.1, he⟩) hs, (orientWalk_isPath _ _).mpr (hrayH_path _),
          by rw [orientWalk_length]; exact hrayH_len _,
          fun _ z ↦ mem_support_orientWalk _ _ z, fun hnot ↦ (hnot he).elim⟩
      · have hjLt : e.1 - t < t - 1 := by
          have := e.isLt; change e.1 < t + (t - 1) at this; omega
        have hs : s(embU (y ⟨e.1 - t, by omega⟩), embU (y ⟨e.1 - t + 1, by omega⟩)) =
            s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) := by
          rw [hsym, (hfan_edge_ends e).2 he, Sym2.map_mk]
          have hne1 : ¬ e.1 - t + 1 = 0 := by omega
          have hne2 : ¬ e.1 - t + 2 = 0 := by omega
          refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
          · dsimp only [φ₀]; simp only [hne1, ↓reduceDIte]; congr 2
          · dsimp only [φ₀]; simp only [hne2, ↓reduceDIte]; congr 2
        refine ⟨orientWalk ((Q ⟨e.1 - t, hjLt⟩).map embHom) hs,
          (orientWalk_isPath _ _).mpr ((hQ_path _).map hembU_inj),
          by rw [orientWalk_length, Walk.length_map]; exact hQ_len2 _,
          fun hlt ↦ (he hlt).elim,
          fun _ z ↦ by rw [mem_support_orientWalk, Walk.support_map, List.mem_map]; rfl⟩
    choose q hq_path hq_len2 hq_spoke hq_pedge using hq_ex
    apply hno 3
    change WeakTopMinor (dotFan t) H
    let S_dot : Finset (Fin (fanGraph t).m) :=
      Finset.univ.filter fun e : Fin (fanGraph t).m ↦
        ∀ v ∈ (fanGraph t).graph.ends e, 3 ≤ edeg (fanGraph t).graph v
    refine weakTopMinor_subdivideEdges_of_paths (G := fanGraph t) S_dot
      ((isSimpleMultigraph_fanGraph t).subdivideEdges _) φ₀ hφ₀_inj q hq_path
      (fun e _ ↦ hq_len2 e)
      (fun e hnotS _ ↦ by
        have hex : ∃ u ∈ (fanGraph t).graph.ends e, ¬ (3 ≤ edeg (fanGraph t).graph u) := by
          by_contra hall; push Not at hall
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        rcases hex with ⟨u, hu, hlt⟩
        have hge : 2 ≤ edeg (fanGraph t).graph u := by
          rw [edeg_fanGraph (by omega)]; split_ifs <;> omega
        exact ⟨u, hu, by omega⟩)
      (fun e z hz hA hB hmem ↦ ?_)
      (fun e1 e2 hne z hz1 hz2 ↦ ?_)
    · by_cases he : e.1 < t
      · have hz_r := (hq_spoke e he z).mp hz
        rcases hrayH_supp ⟨e.1, he⟩ z hz_r with hzx | hzy | ⟨v, hv, rfl⟩
        · have hsym : s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) =
              Sym2.map φ₀ ((fanGraph t).graph.ends e) := by
            rw [(edgeEnd_isLink (fanGraph t) e).ends_eq, Sym2.map_mk]
          have hmem_s : z ∈ s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) := by
            rw [hzx, hsym, (hfan_edge_ends e).1 he, Sym2.map_mk, Sym2.mem_iff]; left; simp [φ₀]
          rw [Sym2.mem_iff] at hmem_s; exact hmem_s.elim hA hB
        · have hsym : s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) =
              Sym2.map φ₀ ((fanGraph t).graph.ends e) := by
            rw [(edgeEnd_isLink (fanGraph t) e).ends_eq, Sym2.map_mk]
          have hmem_s : z ∈ s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) := by
            rw [hzy, hsym, (hfan_edge_ends e).1 he, Sym2.map_mk, Sym2.mem_iff]; right
            dsimp only [φ₀]; have hne0 : ¬ e.1 + 1 = 0 := by omega
            simp only [hne0, ↓reduceDIte]; congr 2
          rw [Sym2.mem_iff] at hmem_s; exact hmem_s.elim hA hB
        · rcases (hrange0 (embU v)).mp hmem with hx | ⟨j, hj⟩
          · exact hembU_ne v hx
          · exact hr_avoid_P ⟨e.1, he⟩ v hv (hembU_inj hj ▸ hy_mem j)
      · obtain ⟨v, hv, rfl⟩ := (hq_pedge e he z).mp hz
        rcases (hrange0 (embU v)).mp hmem with hx | ⟨j, hj⟩
        · exact hembU_ne v hx
        · have hnot : embU v ∉ s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) := by
            rw [Sym2.mem_iff]; exact fun h ↦ h.elim hA hB
          have hsym : s(φ₀ (edgeEndA (fanGraph t) e), φ₀ (edgeEndB (fanGraph t) e)) =
              Sym2.map φ₀ ((fanGraph t).graph.ends e) := by
            rw [(edgeEnd_isLink (fanGraph t) e).ends_eq, Sym2.map_mk]
          rw [hsym, (hfan_edge_ends e).2 he, Sym2.map_mk, Sym2.mem_iff] at hnot
          push Not at hnot
          have hv1 : v ≠ y ⟨e.1 - t, by
              have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩ := by
            intro h; apply hnot.1; rw [h]; dsimp only [φ₀]
            have hne0 : ¬ e.1 - t + 1 = 0 := by omega
            simp only [hne0, ↓reduceDIte]; congr 2
          have hv2 : v ≠ y ⟨e.1 - t + 1, by
              have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩ := by
            intro h; apply hnot.2; rw [h]; dsimp only [φ₀]
            have hne0 : ¬ e.1 - t + 2 = 0 := by omega
            simp only [hne0, ↓reduceDIte]; congr 2
          exact hQ_avoid ⟨e.1 - t, by have := e.isLt; change e.1 < t + (t - 1) at this; omega⟩
            v hv hv1 hv2 ⟨j, (hembU_inj hj).symm⟩
    · by_cases h1 : e1.1 < t <;> by_cases h2 : e2.1 < t
      · rcases hrayH_supp ⟨e1.1, h1⟩ z ((hq_spoke e1 h1 z).mp hz1) with hzx | hzy | ⟨v1, hv1, rfl⟩
        · rw [hzx]; exact (hrange0 x).mpr (Or.inl rfl)
        · rw [hzy]; exact (hrange0 _).mpr (Or.inr ⟨_, rfl⟩)
        · rcases hrayH_supp ⟨e2.1, h2⟩ (embU v1) ((hq_spoke e2 h2 _).mp hz2) with
            hx | hy | ⟨v2, hv2, hv12⟩
          · exact (hembU_ne v1 hx).elim
          · exact (hr_avoid_P _ v1 hv1 (hembU_inj hy ▸ hy_mem _)).elim
          · exfalso
            have hjne : (⟨e1.1, h1⟩ : Fin t) ≠ ⟨e2.1, h2⟩ := fun h ↦
              hne (Fin.ext (congrArg (Fin.val (n := t)) h))
            exact hr_disj _ _ hjne v1 hv1 (hembU_inj hv12 ▸ hv2)
      · rcases hrayH_supp ⟨e1.1, h1⟩ z ((hq_spoke e1 h1 z).mp hz1) with hzx | hzy | ⟨v1, hv1, rfl⟩
        · rw [hzx]; exact (hrange0 x).mpr (Or.inl rfl)
        · rw [hzy]; exact (hrange0 _).mpr (Or.inr ⟨_, rfl⟩)
        · obtain ⟨v2, hv2, hv12⟩ := (hq_pedge e2 h2 (embU v1)).mp hz2
          exact (hr_avoid_P _ v1 hv1 (hembU_inj hv12 ▸ hQ_sub _ v2 hv2)).elim
      · rcases hrayH_supp ⟨e2.1, h2⟩ z ((hq_spoke e2 h2 z).mp hz2) with hzx | hzy | ⟨v2, hv2, rfl⟩
        · rw [hzx]; exact (hrange0 x).mpr (Or.inl rfl)
        · rw [hzy]; exact (hrange0 _).mpr (Or.inr ⟨_, rfl⟩)
        · obtain ⟨v1, hv1, hv12⟩ := (hq_pedge e1 h1 (embU v2)).mp hz1
          exact (hr_avoid_P _ v2 hv2 (hembU_inj hv12 ▸ hQ_sub _ v1 hv1)).elim
      · obtain ⟨v1, hv1, rfl⟩ := (hq_pedge e1 h1 z).mp hz1
        obtain ⟨v2, hv2, hv12⟩ := (hq_pedge e2 h2 (embU v1)).mp hz2
        have hveq : v1 = v2 := hembU_inj hv12.symm
        subst hveq
        have hjne : (⟨e1.1 - t, by have := e1.isLt; change e1.1 < t + (t - 1) at this; omega⟩ :
            Fin (t - 1)) ≠
              ⟨e2.1 - t, by have := e2.isLt; change e2.1 < t + (t - 1) at this; omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this
          exact hne (Fin.ext (by omega))
        obtain ⟨j, hj⟩ := hQ_disj _ _ hjne v1 hv1 hv2
        exact (hrange0 (embU v1)).mpr (Or.inr ⟨j, congrArg embU hj.symm⟩)

/-- **Claim 4** (`arXiv:2112.07524`, Section 5): there exists a function `f : ℕ → ℕ` such that
every finite loopless multigraph `G` excluding all five obstructions `etwUnivObs j k` (`j : Fin 5`)
has `etw(G) ≤ f k`. -/
theorem claim4_etw_upper_bound :
    ∃ f : ℕ → ℕ, ∀ (k : ℕ) (G : FinMultigraph),
      (∀ j : Fin 5, ¬ WeakTopMinor (etwUnivObs j k) G) → etw G.graph ≤ f k := by
  classical
  have htw_fn : ∀ k : ℕ, ∃ W : ℕ, ∀ H : FinMultigraph,
      ¬ WeakTopMinor (dotWall (3 + k) (by omega)) H → H.graph.toSimpleGraph.treewidth ≤ W :=
    treewidth_bound_of_not_weakTopMinor_dotWall
  choose W hW using htw_fn
  let M : ℕ → ℕ := fun k ↦ (3 + k) * (3 + k) ^ (4 * (3 + k))
  let P : ℕ → ℕ := fun k ↦ max (M k) (W k)
  refine ⟨fun k ↦ P k ^ 4 + P k ^ 2, fun k G hno ↦ ?_⟩
  have hbp : blockParam G ≤ P k := by
    rw [blockParam_eq, blockMax_le_iff]
    intro B hB
    let H := G.induceFin B
    have hsub : IsMultigraphSubgraph H.graph G.graph := induceFin_isMultigraphSubgraph G B
    have hnoH : ∀ j : Fin 5, ¬ WeakTopMinor (etwUnivObs j k) H := fun j hwtp ↦
      hno j (hwtp.trans (weakTopMinor_iff.mpr
        ⟨H, hsub, WeakContractStar.of_iso (Multigraph.Iso.refl _)⟩))
    obtain ⟨iso⟩ := induceFin_iso_induce G B
    have hconnH : H.graph.toSimpleGraph.Connected := by
      have h1 : (induce G.graph (B : Set (Fin G.n))).toSimpleGraph.Connected := by
        rw [induce_toSimpleGraph]; exact hB.connected
      exact (isoToSimpleGraph iso).connected_iff.mp h1
    have hcutH : ∀ v : Fin H.n, ¬ H.graph.toSimpleGraph.IsCutVertex v := by
      intro v hv
      have h1 : ¬ (induce G.graph (B : Set (Fin G.n))).toSimpleGraph.IsCutVertex
          ((isoToSimpleGraph iso).symm v) := by
        have hnc := hB.not_isCutVertex ((isoToSimpleGraph iso).symm v)
        rwa [← induce_toSimpleGraph G.graph (B : Set (Fin G.n))] at hnc
      exact h1 ((isoToSimpleGraph iso).isCutVertex_iff.mp (by simpa using hv))
    have hdegH : maxEdeg H.graph ≤ M k :=
      biconnected_maxEdeg_bound_of_not_etwUnivObs hconnH hcutH hnoH
    have htwH : H.graph.toSimpleGraph.treewidth ≤ W k := hW k H (hnoH 4)
    exact max_le (hdegH.trans (le_max_left _ _)) (htwH.trans (le_max_right _ _))
  exact (etw_le_blockParam_quartic G).trans
    (Nat.add_le_add (Nat.pow_le_pow_left hbp 4) (Nat.pow_le_pow_left hbp 2))

/-- **Theorem 7** (`arXiv:2112.07524`, Section 5): the five-family set
`etwUnivObs = {θ, dot(θ), tilde(φ), dot(φ), dot(W)}` is a universal `≤_wtp`-obstruction set for
edge-treewidth (`etw ∼ p_{≤_wtp, A}`). -/
theorem theorem7_isUniversalObstruction_etw :
    IsUniversalObstruction WeakTopMinor etwParam etwUnivObs := by
  rw [isUniversalObstruction_iff]
  refine ⟨claim2_etwUnivObs_antichain, fun H G h ↦ by
    rw [etwParam_eq, etwParam_eq]; exact etw_le_of_weakTopMinor h, ?_⟩
  rw [paramEquiv_iff, paramLe_iff, paramLe_iff]
  obtain ⟨f, hf⟩ := claim4_etw_upper_bound
  refine ⟨⟨fun p ↦ f (p + 1), fun G ↦ ?_⟩,
          ⟨fun k ↦ k ^ 2, fun G ↦ by rw [etwParam_eq]; exact familyParam_etwUnivObs_le_etw_sq G⟩⟩
  rw [etwParam_eq]
  exact hf (familyParam WeakTopMinor etwUnivObs G + 1) G
    (not_rel_familyParam_succ (bddAbove_etwUnivObs G))

end Branch2AndTheorem7

end Papers.arxiv_2112_07524
