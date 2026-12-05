module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.FPTrie

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Counterexamples to the `slink` / `rslink` Invariant on Trie Position Heaps (Theorem 3)

Disproves the `slink`-closure and `rslink`-from-ancestor construction invariants asserted in
the proof of Theorem 3 (`main.tex:969-1038`) of Nishimoto–Fujisato–Nakashima–Inenaga
(`arXiv:2106.01595`):

* `cphTrie_not_slink_closed`: on a 6-node binary reversed trie (`σ_T = 2`),
  `[0, 1, 1, 0] ∈ cphTrie T` while `slink [0, 1, 1, 0] = [0, 1, 0] ∉ cphTrie T`.
* `cphTrie_parent_not_rslink`: on an 8-node ternary reversed trie (`σ_T = 3`), at step 7
  (inserting `u_7 = [0, 1, 1, 3, 4]`), the true parent `par = [0, 1, 1, 3]` in `CPH_6` has
  `slink par = [0, 1, 0] ∉ CPH_6`, so no node `v ∈ CPH_6` satisfies `IsRslink v a par`, and
  `par.length = 4 > (shtNodeOf W (parFp - 1)).length + 1 = 3`.
-/

namespace Papers.arxiv_2106_01595

public section

/-- Decidable verification helper for `pd S = P` on concrete `ℕ`-lists. -/
private theorem pd_eq_of_check (S P : List ℕ) (hlen : S.length = P.length)
    (hcheck : ∀ i : Fin S.length,
      let d := P[i.1]'(hlen ▸ i.2)
      if d = 0 then ∀ j : Fin i.1, S[i.1] < S[j.1]'(lt_trans j.2 i.2)
      else d ≤ i.1 ∧ S[i.1 - d]'(by omega) ≤ S[i.1] ∧
        ∀ k : Fin i.1, i.1 - d < k.1 → S[i.1] < S[k.1]'(lt_trans k.2 i.2)) :
    pd S = P := by
  refine List.ext_getElem (by rw [length_pd, hlen]) fun i hi _ => ?_
  have hiS : i < S.length := by rwa [length_pd] at hi
  rw [getElem_pd]
  have hc := hcheck ⟨i, hiS⟩
  dsimp only at hc
  by_cases hd0 : P[i]'(hlen ▸ hiS) = 0
  · rw [hd0]
    simp only [hd0, ↓reduceIte] at hc
    exact (pdAt_eq_zero_iff S hiS).mpr fun j hj => hc ⟨j, hj⟩
  · simp only [hd0, ↓reduceIte] at hc
    obtain ⟨hle, hle_val, hgt⟩ := hc
    exact (pdAt_eq_pos_iff S hiS (Nat.pos_of_ne_zero hd0)).mpr
      ⟨i - P[i]'(hlen ▸ hiS), by omega, by omega, hle_val,
        fun k hk1 hk2 => hgt ⟨k, hk2⟩ hk1⟩

/-- If every pair of distinct nodes in `T` has distinct `pd (triePathStr T u)`, then `T_FP` has
no merged nodes: `numFPNodes = T.numNodes`, `repNode[v] = v`, and `fpParent[v] = T.parent[v]`. -/
private theorem repNode_eq_id_of_pd_inj {α : Type*} [LinearOrder α] (T : RevTrie α)
    (hinj : ∀ u₁ < T.numNodes, ∀ u₂ < T.numNodes,
      pd (triePathStr T u₁) = pd (triePathStr T u₂) → u₁ = u₂) :
    let fpT := buildFpTrie T
    fpT.numFPNodes = T.numNodes ∧
    (∀ v < T.numNodes, fpT.repNode.getD v 0 = v) ∧
    (∀ v, 1 ≤ v → v < T.numNodes → fpT.fpParent.getD v 0 = T.parent.getD v 0) := by
  have hfp := buildFpTrie_spec T
  set fpT := buildFpTrie T
  obtain ⟨hN'1, hN'N, hvt, _, _, _, _, _, _, _, hrep0, hfp0, hrep_v, hrep_mono, hpar_v, hfp_u,
    hfp_iff, _, _, _, _, _⟩ := hfp
  have hfp_inj : ∀ u₁ < T.numNodes, ∀ u₂ < T.numNodes,
      fpT.fpNodeOf.getD u₁ 0 = fpT.fpNodeOf.getD u₂ 0 → u₁ = u₂ := fun u₁ h1 u₂ h2 heq => by
    have h1' := (hfp_iff u₁ h1 u₂ h2).mp heq
    exact hinj u₁ h1 u₂ h2 ((ctMatch_iff_pd_eq _ _).mp ((ctMatch_iff_fp_eq _ _).mpr h1'))
  have hN'_eq : fpT.numFPNodes = T.numNodes := by
    have hmaps : Set.MapsTo (fun u => fpT.fpNodeOf.getD u 0)
        (Finset.range T.numNodes : Set ℕ) (Finset.range fpT.numFPNodes : Set ℕ) := by
      intro u hu
      simp only [Finset.mem_coe, Finset.mem_range] at hu ⊢
      exact (hfp_u u hu).1
    have hinjOn : Set.InjOn (fun u => fpT.fpNodeOf.getD u 0)
        (Finset.range T.numNodes : Set ℕ) := by
      intro u₁ h1 u₂ h2 heq
      simp only [Finset.mem_coe, Finset.mem_range] at h1 h2
      exact hfp_inj u₁ h1 u₂ h2 heq
    have hcard := Finset.card_le_card_of_injOn _ hmaps hinjOn
    simp only [Finset.card_range] at hcard
    omega
  have hrep_ge : ∀ v < T.numNodes, v ≤ fpT.repNode.getD v 0 := by
    intro v
    induction v with
    | zero => intro _; exact Nat.zero_le _
    | succ v' ih =>
      intro hv
      have h1 := ih (by omega)
      have h2 := hrep_mono v' (v' + 1) (by omega) (by omega)
      omega
  have hrep_le : ∀ v < T.numNodes, fpT.repNode.getD v 0 ≤ v := by
    intro v hv
    by_contra hgt
    have hge : ∀ k, v + k < T.numNodes → v + k + 1 ≤ fpT.repNode.getD (v + k) 0 := by
      intro k
      induction k with
      | zero => intro _; simp only [Nat.add_zero]; omega
      | succ k' ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hrep_mono (v + k') (v + (k' + 1)) (by omega) (by omega)
        omega
    have hlast := hge (T.numNodes - 1 - v) (by omega)
    have hlt := (hrep_v (v + (T.numNodes - 1 - v)) (by omega)).1
    omega
  have hrep_id : ∀ v < T.numNodes, fpT.repNode.getD v 0 = v := fun v hv =>
    le_antisymm (hrep_le v hv) (hrep_ge v hv)
  have hpar_eq : ∀ v, 1 ≤ v → v < T.numNodes → fpT.fpParent.getD v 0 = T.parent.getD v 0 := by
    intro v hv1 hvN
    have hcons := (hpar_v v hv1 (by omega)).2.2
    have hp_lt : fpT.fpParent.getD v 0 < T.numNodes := by
      have := (hpar_v v hv1 (by omega)).1; omega
    rw [hrep_id v hvN, hrep_id _ hp_lt] at hcons
    have hpath_v : triePathStr T v = T.labelD v :: triePathStr T (T.parent.getD v 0) :=
      triePathStr_ne_zero T hv1 hvN
    rw [hpath_v, fp_cons] at hcons
    have hfp_eq : fp (triePathStr T (T.parent.getD v 0)) =
        fp (triePathStr T (fpT.fpParent.getD v 0)) := (List.cons.inj hcons).2
    have htp_lt : T.parent.getD v 0 < T.numNodes := (T.validTree.2.2.1 v hvN (by omega)).1
    exact (hinj _ htp_lt _ hp_lt
      ((ctMatch_iff_pd_eq _ _).mp ((ctMatch_iff_fp_eq _ _).mpr hfp_eq))).symm
  exact ⟨hN'_eq, hrep_id, hpar_eq⟩

/-- Concrete 6-node binary reversed trie disproving `slink`-closure of `CPH(T)`. -/
private def slinkCounterexampleTrie : RevTrie ℕ where
  numNodes := 6
  parent := [0, 0, 1, 2, 3, 3]
  edgeLabel := [0, 1, 2, 2, 1, 2]
  depth := [0, 1, 2, 3, 4, 4]
  edges := [(0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (3, 0, 5)]
  edgeStart := [0, 1, 2, 3, 5, 5, 5]
  validTree := by
    refine ⟨by decide, rfl, fun u hu hu0 => ?_, fun u hu => ?_, fun u hu => ?_,
      fun u hu e he => ?_, fun v hv hv0 => ?_, fun u hu => ?_⟩
    · rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rcases List.mem_cons.mp he with rfl | h2
        · decide
        · rw [List.mem_singleton.mp h2]; decide
      · exact False.elim (List.not_mem_nil he)
      · exact False.elim (List.not_mem_nil he)
    · rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  parent_len := rfl
  edgeLabel_len := rfl
  depth_len := rfl
  bfs_depth_mono := fun u v huv hv => by
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | decide
  distinct_sibling_labels := fun u v hu hv hu1 hv1 hpar _ => by
    rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with
      rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
        rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- **Counterexample 1 to the `slink`/`rslink` proof of Theorem 3 (`main.tex:969-1038`)**:
unlike string position heaps (Lemma 5), `CPH(T)` for a reversed trie `T` is NOT closed under
suffix links `slink`: on the 6-node binary reversed trie `slinkCounterexampleTrie`,
`[0, 1, 1, 0] ∈ cphTrie T` while `slink [0, 1, 1, 0] = [0, 1, 0] ∉ cphTrie T`. -/
theorem cphTrie_not_slink_closed :
    ∃ (T : RevTrie ℕ) (u : List ℕ), u ∈ cphTrie T ∧ slink u ∉ cphTrie T := by
  set T := slinkCounterexampleTrie
  have hp0 : triePathStr T 0 = [] := triePathStr_zero T
  have hl1 : T.labelD 1 = 1 := T.labelD_eq_getElem (by decide)
  have hl2 : T.labelD 2 = 2 := T.labelD_eq_getElem (by decide)
  have hl3 : T.labelD 3 = 2 := T.labelD_eq_getElem (by decide)
  have hl4 : T.labelD 4 = 1 := T.labelD_eq_getElem (by decide)
  have hl5 : T.labelD 5 = 2 := T.labelD_eq_getElem (by decide)
  have hp1 : triePathStr T 1 = [1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl1]; exact congrArg (1 :: ·) hp0
  have hp2 : triePathStr T 2 = [2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl2]; exact congrArg (2 :: ·) hp1
  have hp3 : triePathStr T 3 = [2, 2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl3]; exact congrArg (2 :: ·) hp2
  have hp4 : triePathStr T 4 = [1, 2, 2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl4]; exact congrArg (1 :: ·) hp3
  have hp5 : triePathStr T 5 = [2, 2, 2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl5]; exact congrArg (2 :: ·) hp3
  have hpd0 : pd (triePathStr T 0) = [] := by rw [hp0]; exact pd_nil
  have hpd1 : pd (triePathStr T 1) = [0] := by
    rw [hp1]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd2 : pd (triePathStr T 2) = [0, 0] := by
    rw [hp2]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd3 : pd (triePathStr T 3) = [0, 1, 0] := by
    rw [hp3]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd4 : pd (triePathStr T 4) = [0, 1, 1, 3] := by
    rw [hp4]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd5 : pd (triePathStr T 5) = [0, 1, 1, 0] := by
    rw [hp5]; exact pd_eq_of_check _ _ rfl (by decide)
  have hN6 : T.numNodes = 6 := rfl
  let L : List (List ℕ) := [[], [0], [0, 0], [0, 1, 0], [0, 1, 1, 3], [0, 1, 1, 0]]
  have hpd_tab : ∀ u (hu : u < 6), pd (triePathStr T u) = L[u]'(by simpa [L] using hu) := by
    intro u hu
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpd0
    · exact hpd1
    · exact hpd2
    · exact hpd3
    · exact hpd4
    · exact hpd5
  have hinj : ∀ u₁ < T.numNodes, ∀ u₂ < T.numNodes,
      pd (triePathStr T u₁) = pd (triePathStr T u₂) → u₁ = u₂ := by
    intro u₁ h1 u₂ h2 heq
    rw [hN6] at h1 h2
    rw [hpd_tab u₁ h1, hpd_tab u₂ h2] at heq
    have hnd : L.Nodup := by decide
    have hfin : (⟨u₁, by simpa [L] using h1⟩ : Fin L.length) = ⟨u₂, by simpa [L] using h2⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) heq
    exact congrArg Fin.val hfin
  obtain ⟨hN'_eq, hrep_id, _⟩ := repNode_eq_id_of_pd_inj T hinj
  have hW : trieSHTSeq T = [[0], [0, 0], [0, 1, 0], [0, 1, 1, 3], [0, 1, 1, 0]] := by
    rw [trieSHTSeq_eq, hN'_eq, hN6]
    change List.map (fun j => pd (triePathStr T ((buildFpTrie T).repNode.getD (j + 1) 0)))
      [0, 1, 2, 3, 4] = _
    simp only [List.map_cons, List.map_nil, hrep_id 1 (by decide), hrep_id 2 (by decide),
      hrep_id 3 (by decide), hrep_id 4 (by decide), hrep_id 5 (by decide),
      hpd1, hpd2, hpd3, hpd4, hpd5]
  have hpc : ∀ (L : List (List ℕ)),
      (∀ u ∈ L, ∀ k ∈ List.range (u.length + 1), u.take k ∈ L) →
        ∀ u ∈ L, ∀ p, p <+: u → p ∈ L := fun L h u hu p hp => by
    obtain ⟨r, rfl⟩ := hp
    have h1 := h (p ++ r) hu p.length (List.mem_range.mpr (by simp; omega))
    simpa [List.take_left] using h1
  have hcph : cphTrie T = [[], [0], [0, 0], [0, 1], [0, 1, 1], [0, 1, 1, 0]] := by
    rw [cphTrie_eq_shtBuild, hW]
    have h0 : shtBuild ([] : List (List ℕ)) = [[]] := shtBuild_nil
    have h1 : shtBuild [[0]] = [[], [0]] := by
      change shtBuild ([] ++ [[0]]) = _
      rw [shtBuild_append_singleton, h0,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 0) (by decide)
          (by decide) (by decide)]; rfl
    have h2 : shtBuild [[0], [0, 0]] = [[], [0], [0, 0]] := by
      change shtBuild ([[0]] ++ [[0, 0]]) = _
      rw [shtBuild_append_singleton, h1,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 1) (by decide)
          (by decide) (by decide)]; rfl
    have h3 : shtBuild [[0], [0, 0], [0, 1, 0]] = [[], [0], [0, 0], [0, 1]] := by
      change shtBuild ([[0], [0, 0]] ++ [[0, 1, 0]]) = _
      rw [shtBuild_append_singleton, h2,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 1) (by decide)
          (by decide) (by decide)]; rfl
    have h4 : shtBuild [[0], [0, 0], [0, 1, 0], [0, 1, 1, 3]] =
        [[], [0], [0, 0], [0, 1], [0, 1, 1]] := by
      change shtBuild ([[0], [0, 0], [0, 1, 0]] ++ [[0, 1, 1, 3]]) = _
      rw [shtBuild_append_singleton, h3,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 2) (by decide)
          (by decide) (by decide)]; rfl
    change shtBuild ([[0], [0, 0], [0, 1, 0], [0, 1, 1, 3]] ++ [[0, 1, 1, 0]]) = _
    rw [shtBuild_append_singleton, h4,
      shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 3) (by decide)
        (by decide) (by decide)]; rfl
  have hsl : slink [0, 1, 1, 0] = [0, 1, 0] := by
    have h1 : pd [2, 2, 2, 1] = [0, 1, 1, 0] := pd_eq_of_check _ _ rfl (by decide)
    have h2 : pd [2, 2, 1] = [0, 1, 0] := pd_eq_of_check _ _ rfl (by decide)
    rw [← h1, slink_pd_cons, h2]
  refine ⟨T, [0, 1, 1, 0], ?_, ?_⟩
  · rw [hcph]; decide
  · rw [hsl, hcph]; decide

/-- Concrete 8-node ternary reversed trie disproving the `rslink`-from-ancestor
construction invariant (`main.tex:1006-1038`). -/
private def rslinkCounterexampleTrie : RevTrie ℕ where
  numNodes := 8
  parent := [0, 0, 1, 2, 3, 4, 4, 4]
  edgeLabel := [0, 1, 2, 3, 3, 3, 2, 1]
  depth := [0, 1, 2, 3, 4, 5, 5, 5]
  edges := [(0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (4, 0, 5), (4, 0, 6), (4, 0, 7)]
  edgeStart := [0, 1, 2, 3, 4, 7, 7, 7, 7]
  validTree := by
    refine ⟨by decide, rfl, fun u hu hu0 => ?_, fun u hu => ?_, fun u hu => ?_,
      fun u hu e he => ?_, fun v hv hv0 => ?_, fun u hu => ?_⟩
    · rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rcases List.mem_cons.mp he with rfl | h2
        · decide
        · rcases List.mem_cons.mp h2 with rfl | h3
          · decide
          · rw [List.mem_singleton.mp h3]; decide
      · exact False.elim (List.not_mem_nil he)
      · exact False.elim (List.not_mem_nil he)
      · exact False.elim (List.not_mem_nil he)
    · rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  parent_len := rfl
  edgeLabel_len := rfl
  depth_len := rfl
  bfs_depth_mono := fun u v huv hv => by
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | decide
  distinct_sibling_labels := fun u v hu hv hu1 hv1 hpar _ => by
    rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- **Counterexample 2 to the `rslink`-based proof of Theorem 3 (`main.tex:1006-1038`)**:
on the 8-node ternary reversed trie `rslinkCounterexampleTrie`, at step `k = 6` (inserting node `7`,
whose `T_FP`-parent is node `4` with `shtNodeOf W 3 = [0, 1]`):
* the true parent `par = (shtNodeOf W 6).dropLast = [0, 1, 1, 3]` belongs to `shtBuild (W.take 6)`,
* no node `v ∈ shtBuild (W.take 6)` satisfies `IsRslink v a par` for any `a`
  (because `slink par = [0, 1, 0] ∉ shtBuild (W.take 6)`), and
* `par.length = 4 > (shtNodeOf W 3).length + 1 = 3`. -/
theorem cphTrie_parent_not_rslink :
    ∃ (T : RevTrie ℕ),
      let W := trieSHTSeq T
      let fpT := buildFpTrie T
      ∃ (k : ℕ) (_ : k < W.length),
        let par := (shtNodeOf W k).dropLast
        let parFp := fpT.fpParent.getD (k + 1) 0
        1 ≤ parFp ∧
        par ∈ shtBuild (W.take k) ∧
        (∀ v ∈ shtBuild (W.take k), ∀ a, ¬ IsRslink v a par) ∧
        (shtNodeOf W (parFp - 1)).length + 1 < par.length := by
  set T := rslinkCounterexampleTrie
  have hp0 : triePathStr T 0 = [] := triePathStr_zero T
  have hl1 : T.labelD 1 = 1 := T.labelD_eq_getElem (by decide)
  have hl2 : T.labelD 2 = 2 := T.labelD_eq_getElem (by decide)
  have hl3 : T.labelD 3 = 3 := T.labelD_eq_getElem (by decide)
  have hl4 : T.labelD 4 = 3 := T.labelD_eq_getElem (by decide)
  have hl5 : T.labelD 5 = 3 := T.labelD_eq_getElem (by decide)
  have hl6 : T.labelD 6 = 2 := T.labelD_eq_getElem (by decide)
  have hl7 : T.labelD 7 = 1 := T.labelD_eq_getElem (by decide)
  have hp1 : triePathStr T 1 = [1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl1]; exact congrArg (1 :: ·) hp0
  have hp2 : triePathStr T 2 = [2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl2]; exact congrArg (2 :: ·) hp1
  have hp3 : triePathStr T 3 = [3, 2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl3]; exact congrArg (3 :: ·) hp2
  have hp4 : triePathStr T 4 = [3, 3, 2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl4]; exact congrArg (3 :: ·) hp3
  have hp5 : triePathStr T 5 = [3, 3, 3, 2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl5]; exact congrArg (3 :: ·) hp4
  have hp6 : triePathStr T 6 = [2, 3, 3, 2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl6]; exact congrArg (2 :: ·) hp4
  have hp7 : triePathStr T 7 = [1, 3, 3, 2, 1] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl7]; exact congrArg (1 :: ·) hp4
  have hpd0 : pd (triePathStr T 0) = [] := by rw [hp0]; exact pd_nil
  have hpd1 : pd (triePathStr T 1) = [0] := by
    rw [hp1]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd2 : pd (triePathStr T 2) = [0, 0] := by
    rw [hp2]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd3 : pd (triePathStr T 3) = [0, 0, 0] := by
    rw [hp3]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd4 : pd (triePathStr T 4) = [0, 1, 0, 0] := by
    rw [hp4]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd5 : pd (triePathStr T 5) = [0, 1, 1, 0, 0] := by
    rw [hp5]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd6 : pd (triePathStr T 6) = [0, 1, 1, 3, 0] := by
    rw [hp6]; exact pd_eq_of_check _ _ rfl (by decide)
  have hpd7 : pd (triePathStr T 7) = [0, 1, 1, 3, 4] := by
    rw [hp7]; exact pd_eq_of_check _ _ rfl (by decide)
  have hN8 : T.numNodes = 8 := rfl
  let L : List (List ℕ) :=
    [[], [0], [0, 0], [0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0, 0],
      [0, 1, 1, 3, 0], [0, 1, 1, 3, 4]]
  have hpd_tab : ∀ u (hu : u < 8), pd (triePathStr T u) = L[u]'(by simpa [L] using hu) := by
    intro u hu
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpd0
    · exact hpd1
    · exact hpd2
    · exact hpd3
    · exact hpd4
    · exact hpd5
    · exact hpd6
    · exact hpd7
  have hinj : ∀ u₁ < T.numNodes, ∀ u₂ < T.numNodes,
      pd (triePathStr T u₁) = pd (triePathStr T u₂) → u₁ = u₂ := by
    intro u₁ h1 u₂ h2 heq
    rw [hN8] at h1 h2
    rw [hpd_tab u₁ h1, hpd_tab u₂ h2] at heq
    have hnd : L.Nodup := by decide
    have hfin : (⟨u₁, by simpa [L] using h1⟩ : Fin L.length) = ⟨u₂, by simpa [L] using h2⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) heq
    exact congrArg Fin.val hfin
  obtain ⟨hN'_eq, hrep_id, hpar_id⟩ := repNode_eq_id_of_pd_inj T hinj
  have hW : trieSHTSeq T =
      [[0], [0, 0], [0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0, 0],
        [0, 1, 1, 3, 0], [0, 1, 1, 3, 4]] := by
    rw [trieSHTSeq_eq, hN'_eq, hN8]
    change List.map (fun j => pd (triePathStr T ((buildFpTrie T).repNode.getD (j + 1) 0)))
      [0, 1, 2, 3, 4, 5, 6] = _
    simp only [List.map_cons, List.map_nil, hrep_id 1 (by decide), hrep_id 2 (by decide),
      hrep_id 3 (by decide), hrep_id 4 (by decide), hrep_id 5 (by decide),
      hrep_id 6 (by decide), hrep_id 7 (by decide),
      hpd1, hpd2, hpd3, hpd4, hpd5, hpd6, hpd7]
  have hpc : ∀ (L : List (List ℕ)),
      (∀ u ∈ L, ∀ k ∈ List.range (u.length + 1), u.take k ∈ L) →
        ∀ u ∈ L, ∀ p, p <+: u → p ∈ L := fun L h u hu p hp => by
    obtain ⟨r, rfl⟩ := hp
    have h1 := h (p ++ r) hu p.length (List.mem_range.mpr (by simp; omega))
    simpa [List.take_left] using h1
  have hV6 : shtBuild ((trieSHTSeq T).take 6) =
      [[], [0], [0, 0], [0, 0, 0], [0, 1], [0, 1, 1], [0, 1, 1, 3]] := by
    rw [hW]
    have h0 : shtBuild ([] : List (List ℕ)) = [[]] := shtBuild_nil
    have h1 : shtBuild [[0]] = [[], [0]] := by
      change shtBuild ([] ++ [[0]]) = _
      rw [shtBuild_append_singleton, h0,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 0) (by decide)
          (by decide) (by decide)]; rfl
    have h2 : shtBuild [[0], [0, 0]] = [[], [0], [0, 0]] := by
      change shtBuild ([[0]] ++ [[0, 0]]) = _
      rw [shtBuild_append_singleton, h1,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 1) (by decide)
          (by decide) (by decide)]; rfl
    have h3 : shtBuild [[0], [0, 0], [0, 0, 0]] = [[], [0], [0, 0], [0, 0, 0]] := by
      change shtBuild ([[0], [0, 0]] ++ [[0, 0, 0]]) = _
      rw [shtBuild_append_singleton, h2,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 2) (by decide)
          (by decide) (by decide)]; rfl
    have h4 : shtBuild [[0], [0, 0], [0, 0, 0], [0, 1, 0, 0]] =
        [[], [0], [0, 0], [0, 0, 0], [0, 1]] := by
      change shtBuild ([[0], [0, 0], [0, 0, 0]] ++ [[0, 1, 0, 0]]) = _
      rw [shtBuild_append_singleton, h3,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 1) (by decide)
          (by decide) (by decide)]; rfl
    have h5 : shtBuild [[0], [0, 0], [0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0, 0]] =
        [[], [0], [0, 0], [0, 0, 0], [0, 1], [0, 1, 1]] := by
      change shtBuild ([[0], [0, 0], [0, 0, 0], [0, 1, 0, 0]] ++ [[0, 1, 1, 0, 0]]) = _
      rw [shtBuild_append_singleton, h4,
        shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 2) (by decide)
          (by decide) (by decide)]; rfl
    change shtBuild ([[0], [0, 0], [0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0, 0]] ++
      [[0, 1, 1, 3, 0]]) = _
    rw [shtBuild_append_singleton, h5,
      shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 3) (by decide)
        (by decide) (by decide)]; rfl
  have hu6 : shtNodeOf (trieSHTSeq T) 6 = [0, 1, 1, 3, 4] := by
    rw [shtNodeOf_eq_shortestFreshPrefix (trieSHTSeq T) (by rw [hW]; decide), hV6]
    have hget6 : (trieSHTSeq T)[6]'(by rw [hW]; decide) = [0, 1, 1, 3, 4] := by simp [hW]
    rw [hget6, shortestFreshPrefix_eq_take_of_parent_mem (hpc _ (by decide)) (k := 4) (by decide)
      (by decide) (by decide)]; rfl
  have hu3 : shtNodeOf (trieSHTSeq T) 3 = [0, 1] := by
    rw [shtNodeOf_eq_getElem (trieSHTSeq T) (by rw [hW]; decide)]
    have htk := take_shtBuild (trieSHTSeq T) (m := 6) (by rw [hW]; decide)
    have hget : (shtBuild (trieSHTSeq T))[4]'(by rw [length_shtBuild, hW]; decide) =
        (shtBuild ((trieSHTSeq T).take 6))[4]'(by rw [hV6]; decide) := by
      have h1 : ((shtBuild (trieSHTSeq T)).take (6 + 1))[4]'(by
          rw [List.length_take, length_shtBuild, hW]; decide) =
          (shtBuild (trieSHTSeq T))[4]'(by rw [length_shtBuild, hW]; decide) :=
        List.getElem_take
      rw [← h1]; simp only [htk]
    rw [hget]; simp only [hV6]; rfl
  have hpar7 : (buildFpTrie T).fpParent.getD 7 0 = 4 := by
    rw [hpar_id 7 (by decide) (by decide)]; rfl
  have hsl : slink [0, 1, 1, 3] = [0, 1, 0] := by
    have h1 : pd [2, 3, 3, 2] = [0, 1, 1, 3] := pd_eq_of_check _ _ rfl (by decide)
    have h2 : pd [3, 3, 2] = [0, 1, 0] := pd_eq_of_check _ _ rfl (by decide)
    rw [← h1, slink_pd_cons, h2]
  refine ⟨T, 6, by rw [hW]; decide, ?_, ?_, ?_, ?_⟩
  · rw [hpar7]; decide
  · rw [hu6, hV6]; decide
  · intro v hv a hrs
    rw [hu6] at hrs
    have hv_eq : v = [0, 1, 0] := hrs.2.1.symm.trans hsl
    rw [hv_eq, hV6] at hv
    exact absurd hv (by decide)
  · rw [hpar7, hu3, hu6]; decide

end

end Papers.arxiv_2106_01595
