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

public import Papers.arxiv_2106_01595.StringMatching
public import Papers.arxiv_2106_01595.TrieCounterexamples
public import Papers.arxiv_2106_01595.TrieMatching

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses

Provides concrete, non-degenerate, unconditional witnesses under standard Lean axioms for the main
data structures and theorems of Nishimoto–Fujisato–Nakashima–Inenaga (`arXiv:2106.01595`):

* **Figure 1 strings (`fig1S1`, `fig1S2`, `main.tex:305-315`)**: distinct length-9 strings
  sharing the parent-distance encoding `[0, 0, 1, 2, 1, 2, 1, 4, 1]`, witnessing
  `cartesianTree_eq_iff_pd_eq` (Lemma 1), `ctMatch_iff_fp_eq` (Lemma 6), `onlinePDBuild_spec`
  (Lemma 3), `buildStringCPH_spec` (Theorem 1), `buildStringIndex_spec` (Theorem 2),
  `factorizePattern_spec` (Corollary 1, with `≥ 2` factor blocks), and `matchString_spec`
  (Theorem 4, with non-empty occurrence sets including multiple occurrences).
* **Reversed suffix link witness (`rslink_nonvacuous_witness`)**: witnesses Lemma 4
  (`rslink_label_le_alphabetSize`) and Lemma 5 (`rslink_label_monotonicity`) on a non-trivial
  parent–child reversed suffix link pair in `cph [1, 2, 1, 2]`.
* **Branching reversed trie with `T_FP` compression (`witnessTrie`)**: an 8-node reversed trie over
  a ternary alphabet (`σ_T = 3`) in which distinct nodes share identical fingerprint encodings and
  merge in `T_FP` (`numFPNodes ≤ 5 < 8 = numNodes`), witnessing `buildFpTrie_spec`,
  `buildLevelAncestor_spec`, `buildPDRandomAccess_spec` (Lemma 8), `buildTrieIndex_spec`
  (Theorem 3), `factorizePattern_spec` (with `≥ 2` factor blocks), and `matchTrie_spec`
  (Theorem 5, returning both merged nodes in an equivalence class `C_v`).
-/

namespace Papers.arxiv_2106_01595

public section

/-- Decidable verification helper for `pd S = P` on concrete `ℕ`-lists. -/
private theorem witness_pd_eq_of_check (S P : List ℕ) (hlen : S.length = P.length)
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

/-! ### String Witnesses (Figure 1, Theorems 1, 2, 4, Lemmas 1–6, Corollary 1) -/

/-- First example string from Figure 1 (`main.tex:305-315`): `S₁ = (3, 1, 6, 4, 8, 6, 7, 5, 9)`. -/
def fig1S1 : List ℕ := [3, 1, 6, 4, 8, 6, 7, 5, 9]

/-- Second example string from Figure 1 (`main.tex:305-315`): `S₂ = (7, 1, 3, 2, 8, 6, 9, 4, 5)`. -/
def fig1S2 : List ℕ := [7, 1, 3, 2, 8, 6, 9, 4, 5]

/-- Exact parent-distance encoding of `fig1S1`. -/
theorem pd_fig1S1 : pd fig1S1 = [0, 0, 1, 2, 1, 2, 1, 4, 1] :=
  witness_pd_eq_of_check fig1S1 [0, 0, 1, 2, 1, 2, 1, 4, 1] rfl (by decide)

/-- Exact parent-distance encoding of `fig1S2`. -/
theorem pd_fig1S2 : pd fig1S2 = [0, 0, 1, 2, 1, 2, 1, 4, 1] :=
  witness_pd_eq_of_check fig1S2 [0, 0, 1, 2, 1, 2, 1, 4, 1] rfl (by decide)

/-- `fig1S1` and `fig1S2` are distinct strings that Cartesian-tree match and share the same
parent-distance and fingerprint encodings (witnessing Lemmas 1 and 6). -/
theorem fig1_ctMatch_witness :
    fig1S1 ≠ fig1S2 ∧ ctMatch fig1S1 fig1S2 ∧
    pd fig1S1 = pd fig1S2 ∧ fp fig1S1 = fp fig1S2 := by
  have hpd : pd fig1S1 = pd fig1S2 := pd_fig1S1.trans pd_fig1S2.symm
  have hct : ctMatch fig1S1 fig1S2 := (ctMatch_iff_pd_eq fig1S1 fig1S2).mpr hpd
  exact ⟨by decide, hct, hpd, (ctMatch_iff_fp_eq fig1S1 fig1S2).mp hct⟩

/-- Non-degenerate joint witness for string indexing and pattern matching (Theorems 1, 2, 4,
Lemma 3, and Corollary 1):
1. `buildStringIndex fig1S1` satisfies `StringCPHIndexSpec fig1S1`;
2. `matchString idx fig1S2` returns position `0`, and `factorizePattern` splits `fig1S2` into
   at least `2` blocks;
3. `matchString idx [10, 20, 15]` returns multiple distinct occurrences (`1` and `3`). -/
theorem string_pipeline_nonvacuous_witness :
    let idx := buildStringIndex fig1S1
    let resFull := matchString idx fig1S2
    let frFull := factorizePattern fig1S2 idx.edges idx.edgeStart
    let resMulti := matchString idx [10, 20, 15]
    StringCPHIndexSpec fig1S1 idx ∧
    0 ∈ resFull.occurrences ∧
    2 ≤ frFull.blocks.length ∧
    1 ∈ resMulti.occurrences ∧
    3 ∈ resMulti.occurrences := by
  dsimp only
  have hidx : StringCPHIndexSpec fig1S1 (buildStringIndex fig1S1) := buildStringIndex_spec fig1S1
  have hresFull := matchString_spec fig1S1 fig1S2 hidx
  have hresMulti := matchString_spec fig1S1 [10, 20, 15] hidx
  have h0_occ : 0 ∈ stringOccurrences fig1S1 fig1S2 := by
    rw [mem_stringOccurrences_iff]
    refine ⟨by decide, ?_⟩
    simpa [fig1S1, fig1S2] using fig1_ctMatch_witness.2.1
  have h0_mem : 0 ∈ (matchString (buildStringIndex fig1S1) fig1S2).occurrences :=
    (hresFull.2.1 0).mpr h0_occ
  have hpd_pat : pd ([10, 20, 15] : List ℕ) = [0, 1, 2] :=
    witness_pd_eq_of_check [10, 20, 15] [0, 1, 2] rfl (by decide)
  have hpd_sub1 : pd ((fig1S1.drop 1).take 3) = [0, 1, 2] :=
    witness_pd_eq_of_check [1, 6, 4] [0, 1, 2] rfl (by decide)
  have hpd_sub3 : pd ((fig1S1.drop 3).take 3) = [0, 1, 2] :=
    witness_pd_eq_of_check [4, 8, 6] [0, 1, 2] rfl (by decide)
  have h1_mem : 1 ∈ (matchString (buildStringIndex fig1S1) [10, 20, 15]).occurrences := by
    rw [hresMulti.2.1, mem_stringOccurrences_iff, ctMatch_iff_pd_eq]
    exact ⟨by decide, hpd_sub1.trans hpd_pat.symm⟩
  have h3_mem : 3 ∈ (matchString (buildStringIndex fig1S1) [10, 20, 15]).occurrences := by
    rw [hresMulti.2.1, mem_stringOccurrences_iff, ctMatch_iff_pd_eq]
    exact ⟨by decide, hpd_sub3.trans hpd_pat.symm⟩
  have hge2 :
      2 ≤ (factorizePattern fig1S2 (buildStringIndex fig1S1).edges
        (buildStringIndex fig1S1).edgeStart).blocks.length := by
    have hvt := stringCPHIndex_validCPHTree hidx
    have h0cph : [0] ∈ cph fig1S1 := zero_mem_cph_of_ne_nil (by decide)
    have hfr := factorizePattern_spec fig1S2 hvt h0cph
    dsimp only at hfr
    obtain ⟨_, _, hpart, hblocks, _⟩ := hfr
    by_contra hlt
    have hle1 : (factorizePattern fig1S2 (buildStringIndex fig1S1).edges
        (buildStringIndex fig1S1).edgeStart).blocks.length ≤ 1 := by omega
    cases hbl : (factorizePattern fig1S2 (buildStringIndex fig1S1).edges
        (buildStringIndex fig1S1).edgeStart).blocks with
    | nil =>
      rw [hbl, blocksPartition_nil_iff] at hpart; simp [fig1S2] at hpart
    | cons b0 rest =>
      cases rest with
      | cons b1 rest' =>
        rw [hbl] at hle1; simp at hle1
      | nil =>
        rw [hbl] at hpart hblocks
        rw [blocksPartition_singleton_iff] at hpart
        obtain ⟨hoff, _, hlen⟩ := hpart
        have hb0 := hblocks b0 List.mem_cons_self
        have hmem_pd : pd fig1S2 ∈ cph fig1S1 := by
          have hget := hb0.2.1
          rw [hoff, List.drop_zero, show b0.len = fig1S2.length by omega, List.take_length] at hget
          rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0.1, Option.getD_some]
          exact List.getElem_mem hb0.1
        have h01_mem : [0, 1] ∈ cph fig1S1 := by
          have htail : fig1S1 = [3, 1, 6, 4, 8, 6, 7] ++ [5, 9] := rfl
          have hpd59 : pd ([5, 9] : List ℕ) = [0, 1] :=
            witness_pd_eq_of_check [5, 9] [0, 1] rfl (by decide)
          have h59 : [0, 1] ∈ cph ([5, 9] : List ℕ) := by
            have h1 : [0] ∈ cph ([9] : List ℕ) := by simp [cph_singleton]
            have hstep := take_succ_mem_cph_cons (c := 5) (T := [9]) (k := 1) (by decide)
              (by rw [hpd59]; exact h1)
            simpa [hpd59] using hstep
          rw [htail]
          exact mem_cph_append_left [3, 1, 6, 4, 8, 6, 7] [5, 9] h59
        let prefs : Finset (List ℕ) := (Finset.range 10).image fun k => (pd fig1S2).take k
        have hsub : insert [0, 1] prefs ⊆ (cph fig1S1).toFinset := by
          intro x hx
          rw [List.mem_toFinset]
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · exact h01_mem
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxp
            exact cph_prefix_closed fig1S1 hmem_pd (List.take_prefix k (pd fig1S2))
        have hnot_in : [0, 1] ∉ prefs := by
          intro hin
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hin
          rw [Finset.mem_range] at hk
          rw [pd_fig1S2] at hkeq
          have hk2 : k = 2 := by
            have := congrArg List.length hkeq
            simp only [List.length_take, List.length_cons, List.length_nil] at this
            omega
          subst hk2
          exact absurd hkeq (by decide)
        have hprefs_card : prefs.card = 10 := by
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_range 10
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_range] at ha hb
            have hlen_ab := congrArg List.length hab
            rw [List.length_take, List.length_take, length_pd] at hlen_ab
            have hlenS : fig1S2.length = 9 := rfl
            omega
        have hcard_le : (insert [0, 1] prefs).card ≤ (cph fig1S1).toFinset.card :=
          Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot_in, hprefs_card,
          List.toFinset_card_of_nodup (nodup_cph fig1S1), length_cph] at hcard_le
        have hlen1 : fig1S1.length = 9 := rfl
        omega
  exact ⟨hidx, h0_mem, hge2, h1_mem, h3_mem⟩

/-- Non-degenerate joint witness for Lemmas 4 and 5 (`rslink_label_le_alphabetSize` and
`rslink_label_monotonicity`): in `cph [1, 2, 1, 2]`, `u = [0, 1, 2]` and `u' = [0, 1]` satisfy
`IsRslink [0, 0] 2 [0, 1, 2]` and `IsRslink [0] 1 [0, 1]` with `u' = u.dropLast` and
`a = 2 = alphabetSize [1, 2, 1, 2]`. -/
theorem rslink_nonvacuous_witness :
    let S : List ℕ := [1, 2, 1, 2]
    [0, 1, 2] ∈ cph S ∧ [0, 1] ∈ cph S ∧
    IsRslink [0, 0] 2 [0, 1, 2] ∧
    IsRslink [0] 1 [0, 1] ∧
    [0, 1] = ([0, 1, 2] : List ℕ).dropLast ∧
    2 ≤ alphabetSize S := by
  dsimp only
  have hpd1212 : pd ([1, 2, 1, 2] : List ℕ) = [0, 1, 2, 1] :=
    witness_pd_eq_of_check [1, 2, 1, 2] [0, 1, 2, 1] rfl (by decide)
  have hpd12 : pd ([1, 2] : List ℕ) = [0, 1] :=
    witness_pd_eq_of_check [1, 2] [0, 1] rfl (by decide)
  have hpd121 : pd ([1, 2, 1] : List ℕ) = [0, 1, 2] :=
    witness_pd_eq_of_check [1, 2, 1] [0, 1, 2] rfl (by decide)
  have hpd21 : pd ([2, 1] : List ℕ) = [0, 0] :=
    witness_pd_eq_of_check [2, 1] [0, 0] rfl (by decide)
  have hpd2 : pd ([2] : List ℕ) = [0] :=
    witness_pd_eq_of_check [2] [0] rfl (by decide)
  have h01_tail : [0, 1] ∈ cph ([1, 2] : List ℕ) := by
    have h0 : [0] ∈ cph ([2] : List ℕ) := by simp [cph_singleton]
    have hstep := take_succ_mem_cph_cons (c := 1) (T := [2]) (k := 1) (by decide)
      (by rw [hpd12]; exact h0)
    simpa [hpd12] using hstep
  have h01_212 : [0, 1] ∈ cph ([2, 1, 2] : List ℕ) :=
    mem_cph_append_left [2] [1, 2] h01_tail
  have h012_mem : [0, 1, 2] ∈ cph ([1, 2, 1, 2] : List ℕ) := by
    have hstep := take_succ_mem_cph_cons (c := 1) (T := [2, 1, 2]) (k := 2) (by decide)
      (by rw [hpd1212]; exact h01_212)
    simpa [hpd1212] using hstep
  have h01_mem : [0, 1] ∈ cph ([1, 2, 1, 2] : List ℕ) :=
    cph_prefix_closed [1, 2, 1, 2] h012_mem ⟨[2], rfl⟩
  have hsl_u : slink [0, 1, 2] = [0, 0] := by
    rw [← hpd121, slink_pd_cons, hpd21]
  have hsl_u' : slink [0, 1] = [0] := by
    rw [← hpd12, slink_pd_cons, hpd2]
  have hfp_u : (frontPointers [0, 1, 2]).length = 2 := by
    rw [← List.toFinset_card_of_nodup (nodup_frontPointers [0, 1, 2])]
    have hset : (frontPointers [0, 1, 2]).toFinset = {1, 2} := by
      ext k; simp only [List.mem_toFinset, mem_frontPointers_iff, Finset.mem_insert,
        Finset.mem_singleton]
      have h3 : ([0, 1, 2] : List ℕ).length = 3 := rfl
      constructor
      · intro ⟨hk1, hklen, _⟩; omega
      · rintro (rfl | rfl) <;> exact ⟨by decide, by decide, by decide⟩
    rw [hset]; decide
  have hfp_u' : (frontPointers [0, 1]).length = 1 := by
    rw [← List.toFinset_card_of_nodup (nodup_frontPointers [0, 1])]
    have hset : (frontPointers [0, 1]).toFinset = {1} := by
      ext k; simp only [List.mem_toFinset, mem_frontPointers_iff, Finset.mem_singleton]
      have h2 : ([0, 1] : List ℕ).length = 2 := rfl
      constructor
      · intro ⟨hk1, hklen, _⟩; omega
      · rintro rfl; exact ⟨by decide, by decide, by decide⟩
    rw [hset]; decide
  have hrs_u : IsRslink [0, 0] 2 [0, 1, 2] := ⟨by decide, hsl_u, hfp_u⟩
  have hrs_u' : IsRslink [0] 1 [0, 1] := ⟨by decide, hsl_u', hfp_u'⟩
  exact ⟨h012_mem, h01_mem, hrs_u, hrs_u', rfl,
    rslink_label_le_alphabetSize [1, 2, 1, 2] h012_mem hrs_u⟩

/-! ### Reversed Trie Witness (Theorems 3 & 5, Lemma 8, `T_FP` Merging, Multi-Block DP) -/

/-- Concrete 8-node branching reversed trie over `{1, 2, 3}` (`σ_T = 3`) in which node pairs
`(1, 2)`, `(3, 4)`, and `(5, 6)` share identical fingerprint encodings and merge in `T_FP`:
* `triePathStr 1 = [2]`, `triePathStr 2 = [3]` (`pd = [0]`),
* `triePathStr 3 = [1, 2]`, `triePathStr 4 = [2, 3]` (`pd = [0, 1]`),
* `triePathStr 5 = [3, 1, 2]`, `triePathStr 6 = [3, 2, 3]` (`pd = [0, 0, 1]`),
* `triePathStr 7 = [1, 3, 1, 2]` (`pd = [0, 1, 2, 1]`). -/
def witnessTrie : RevTrie ℕ where
  numNodes := 8
  parent := [0, 0, 0, 1, 2, 3, 4, 5]
  edgeLabel := [0, 2, 3, 1, 2, 3, 3, 1]
  depth := [0, 1, 1, 2, 2, 3, 3, 4]
  edges := [(0, 0, 1), (0, 0, 2), (1, 0, 3), (2, 0, 4), (3, 0, 5), (4, 0, 6), (5, 0, 7)]
  edgeStart := [0, 2, 3, 4, 5, 6, 7, 7, 7]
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
      · rcases List.mem_cons.mp he with rfl | h2
        · decide
        · rw [List.mem_singleton.mp h2]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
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

/-- Non-degenerate joint witness for reversed-trie indexing and pattern matching (Theorems 3 & 5,
Lemma 8, `buildFpTrie_spec`, `buildLevelAncestor_spec`, and Corollary 1):
1. `buildTrieIndex witnessTrie` satisfies `TrieCPHIndexSpec witnessTrie`;
2. `T_FP` strictly compresses `witnessTrie` (`fpTrie.numFPNodes ≤ 5 < 8 = witnessTrie.numNodes`),
   merging nodes `5` and `6` into the same equivalence class `C_v`;
3. `trieAlphabetSize witnessTrie = 3`;
4. `pdRandomAccessQuery witnessTrie idx.pdRA 7 4` returns `1 = pdAt (triePathStr witnessTrie 7) 3`;
5. `matchTrie witnessTrie idx [9, 4, 7]` returns both merged nodes `5` and `6`;
6. `matchTrie witnessTrie idx [10, 30, 10, 20]` returns node `7`, and `factorizePattern` splits
   `[10, 30, 10, 20]` into at least `2` blocks (exercising the multi-block DP path). -/
theorem trie_pipeline_nonvacuous_witness :
    let T := witnessTrie
    let idx := buildTrieIndex T
    let resMerge := matchTrie T idx [9, 4, 7]
    let resDeep := matchTrie T idx [10, 30, 10, 20]
    let frDeep := factorizePattern [10, 30, 10, 20] idx.cphEdges idx.cphEdgeStart
    TrieCPHIndexSpec T idx ∧
    idx.fpTrie.numFPNodes ≤ 5 ∧
    idx.fpTrie.fpNodeOf.getD 5 0 = idx.fpTrie.fpNodeOf.getD 6 0 ∧
    trieAlphabetSize T = 3 ∧
    (pdRandomAccessQuery T idx.pdRA 7 4).1 = 1 ∧
    5 ∈ resMerge.occurrences ∧
    6 ∈ resMerge.occurrences ∧
    7 ∈ resDeep.occurrences ∧
    2 ≤ frDeep.blocks.length := by
  dsimp only
  set T := witnessTrie
  have hidx : TrieCPHIndexSpec T (buildTrieIndex T) := buildTrieIndex_spec T
  set idx := buildTrieIndex T
  have hfp : FPTrieSpec T idx.fpTrie := hidx.2.2.1
  have hpdRA : PDRandomAccessSpec T idx.pdRA := hidx.2.2.2.2.1
  have hvt : ValidCPHTree (cphTrie T) idx.cphParent idx.cphDepth idx.cphEdgeLabel
      idx.cphEdges idx.cphEdgeStart := hidx.2.2.2.2.2.1
  have hfp_eq : idx.fpTrie = buildFpTrie T := hidx.2.1
  have hp0 : triePathStr T 0 = [] := triePathStr_zero T
  have hl1 : T.labelD 1 = 2 := T.labelD_eq_getElem (by decide)
  have hl2 : T.labelD 2 = 3 := T.labelD_eq_getElem (by decide)
  have hl3 : T.labelD 3 = 1 := T.labelD_eq_getElem (by decide)
  have hl4 : T.labelD 4 = 2 := T.labelD_eq_getElem (by decide)
  have hl5 : T.labelD 5 = 3 := T.labelD_eq_getElem (by decide)
  have hl6 : T.labelD 6 = 3 := T.labelD_eq_getElem (by decide)
  have hl7 : T.labelD 7 = 1 := T.labelD_eq_getElem (by decide)
  have hp1 : triePathStr T 1 = [2] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl1]; exact congrArg (2 :: ·) hp0
  have hp2 : triePathStr T 2 = [3] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl2]; exact congrArg (3 :: ·) hp0
  have hp3 : triePathStr T 3 = [1, 2] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl3]; exact congrArg (1 :: ·) hp1
  have hp4 : triePathStr T 4 = [2, 3] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl4]; exact congrArg (2 :: ·) hp2
  have hp5 : triePathStr T 5 = [3, 1, 2] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl5]; exact congrArg (3 :: ·) hp3
  have hp6 : triePathStr T 6 = [3, 2, 3] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl6]; exact congrArg (3 :: ·) hp4
  have hp7 : triePathStr T 7 = [1, 3, 1, 2] := by
    rw [triePathStr_ne_zero T (by decide) (by decide), hl7]; exact congrArg (1 :: ·) hp5
  have hpd1 : pd (triePathStr T 1) = [0] := by
    rw [hp1]; exact witness_pd_eq_of_check _ _ rfl (by decide)
  have hpd2 : pd (triePathStr T 2) = [0] := by
    rw [hp2]; exact witness_pd_eq_of_check _ _ rfl (by decide)
  have hpd3 : pd (triePathStr T 3) = [0, 1] := by
    rw [hp3]; exact witness_pd_eq_of_check _ _ rfl (by decide)
  have hpd4 : pd (triePathStr T 4) = [0, 1] := by
    rw [hp4]; exact witness_pd_eq_of_check _ _ rfl (by decide)
  have hpd5 : pd (triePathStr T 5) = [0, 0, 1] := by
    rw [hp5]; exact witness_pd_eq_of_check _ _ rfl (by decide)
  have hpd6 : pd (triePathStr T 6) = [0, 0, 1] := by
    rw [hp6]; exact witness_pd_eq_of_check _ _ rfl (by decide)
  have hpd7 : pd (triePathStr T 7) = [0, 1, 2, 1] := by
    rw [hp7]; exact witness_pd_eq_of_check _ _ rfl (by decide)
  have hfp_iff := hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfp_12 : idx.fpTrie.fpNodeOf.getD 1 0 = idx.fpTrie.fpNodeOf.getD 2 0 :=
    (hfp_iff 1 (by decide) 2 (by decide)).mpr
      ((ctMatch_iff_fp_eq _ _).mp ((ctMatch_iff_pd_eq _ _).mpr (hpd1.trans hpd2.symm)))
  have hfp_34 : idx.fpTrie.fpNodeOf.getD 3 0 = idx.fpTrie.fpNodeOf.getD 4 0 :=
    (hfp_iff 3 (by decide) 4 (by decide)).mpr
      ((ctMatch_iff_fp_eq _ _).mp ((ctMatch_iff_pd_eq _ _).mpr (hpd3.trans hpd4.symm)))
  have hfp_56 : idx.fpTrie.fpNodeOf.getD 5 0 = idx.fpTrie.fpNodeOf.getD 6 0 :=
    (hfp_iff 5 (by decide) 6 (by decide)).mpr
      ((ctMatch_iff_fp_eq _ _).mp ((ctMatch_iff_pd_eq _ _).mpr (hpd5.trans hpd6.symm)))
  -- Prove `idx.fpTrie.numFPNodes ≤ 5` via surjectivity of `fpNodeOf` on `{0, 1, 3, 5, 7}`:
  have hN'_le : idx.fpTrie.numFPNodes ≤ 5 := by
    have hrep_v := hfp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hN8 : T.numNodes = 8 := rfl
    let S5 : Finset ℕ := {0, 1, 3, 5, 7}
    have hsub : Finset.range idx.fpTrie.numFPNodes ⊆
        S5.image (fun u => idx.fpTrie.fpNodeOf.getD u 0) := by
      intro v hv
      rw [Finset.mem_range] at hv
      obtain ⟨huN, hfu, _⟩ := hrep_v v hv
      rw [Finset.mem_image]
      set u := idx.fpTrie.repNode.getD v 0
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
        hu | hu | hu | hu | hu | hu | hu | hu
      · exact ⟨0, by decide, by rw [hu] at hfu; exact hfu⟩
      · exact ⟨1, by decide, by rwa [← hu]⟩
      · exact ⟨1, by decide, hfp_12.trans (by rwa [← hu])⟩
      · exact ⟨3, by decide, by rwa [← hu]⟩
      · exact ⟨3, by decide, hfp_34.trans (by rwa [← hu])⟩
      · exact ⟨5, by decide, by rwa [← hu]⟩
      · exact ⟨5, by decide, hfp_56.trans (by rwa [← hu])⟩
      · exact ⟨7, by decide, by rwa [← hu]⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at hc
    exact hc.trans (by decide)
  -- `trieAlphabetSize T = 3`:
  have hsig3 : trieAlphabetSize T = 3 := by
    have hcol := collectTrieAlphabet_spec T
    rcases hcol_eq : collectTrieAlphabet T with ⟨sigma, lIdx, stA⟩
    rw [hcol_eq] at hcol; dsimp only at hcol
    obtain ⟨hnd, hlen, hmem, _⟩ := hcol
    rw [← hlen, ← List.toFinset_card_of_nodup hnd]
    have hset : sigma.toFinset = {1, 2, 3} := by
      ext a
      rw [List.mem_toFinset, hmem, mem_trieAlphabet_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hN8 : T.numNodes = 8 := rfl
      constructor
      · rintro ⟨u, hu1, huN, rfl⟩
        rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl hl1)
        · exact Or.inr (Or.inr hl2)
        · exact Or.inl hl3
        · exact Or.inr (Or.inl hl4)
        · exact Or.inr (Or.inr hl5)
        · exact Or.inr (Or.inr hl6)
        · exact Or.inl hl7
      · rintro (rfl | rfl | rfl)
        · exact ⟨3, by decide, by decide, hl3⟩
        · exact ⟨1, by decide, by decide, hl1⟩
        · exact ⟨2, by decide, by decide, hl2⟩
    rw [hset]; decide
  -- Random-access PD query at `(7, 4)`:
  have hq74 : (pdRandomAccessQuery T idx.pdRA 7 4).1 = 1 := by
    have hq := (hpdRA.2.2.2 7 4 (by decide) (by decide) (by decide)).1
    rw [hq, hp7]
    have h4 : ([1, 3, 1, 2] : List ℕ).take 4 = [1, 3, 1, 2] := rfl
    rw [h4]
    have hget : (pd [1, 3, 1, 2])[3]'(by rw [length_pd]; decide) = 1 := by
      have hp7' : pd ([1, 3, 1, 2] : List ℕ) = [0, 1, 2, 1] := by rwa [hp7] at hpd7
      simp [hp7']
    simpa [getElem_pd] using hget
  -- Pattern matching witnesses:
  have hresMerge := matchTrie_spec T [9, 4, 7] hidx
  have hresDeep := matchTrie_spec T [10, 30, 10, 20] hidx
  have hpd_pm : pd ([9, 4, 7] : List ℕ) = [0, 0, 1] :=
    witness_pd_eq_of_check [9, 4, 7] [0, 0, 1] rfl (by decide)
  have hpd_pd : pd ([10, 30, 10, 20] : List ℕ) = [0, 1, 2, 1] :=
    witness_pd_eq_of_check [10, 30, 10, 20] [0, 1, 2, 1] rfl (by decide)
  have h5_mem : 5 ∈ (matchTrie T idx [9, 4, 7]).occurrences := by
    rw [hresMerge.2.1, mem_trieOccurrences_iff, ctMatch_iff_pd_eq]
    refine ⟨by decide, by decide, ?_⟩
    rw [pd_take, hpd5, hpd_pm]; rfl
  have h6_mem : 6 ∈ (matchTrie T idx [9, 4, 7]).occurrences := by
    rw [hresMerge.2.1, mem_trieOccurrences_iff, ctMatch_iff_pd_eq]
    refine ⟨by decide, by decide, ?_⟩
    rw [pd_take, hpd6, hpd_pm]; rfl
  have h7_mem : 7 ∈ (matchTrie T idx [10, 30, 10, 20]).occurrences := by
    rw [hresDeep.2.1, mem_trieOccurrences_iff, ctMatch_iff_pd_eq]
    refine ⟨by decide, by decide, ?_⟩
    rw [pd_take, hpd7, hpd_pd]; rfl
  -- Multi-block factorization (`≥ 2` blocks) for `[10, 30, 10, 20]`:
  have hge2 :
      2 ≤ (factorizePattern [10, 30, 10, 20] idx.cphEdges idx.cphEdgeStart).blocks.length := by
    have h0mem : [0] ∈ cphTrie T := zero_mem_cphTrie_of_one_lt (by decide)
    have hfr := factorizePattern_spec [10, 30, 10, 20] hvt h0mem
    dsimp only at hfr
    obtain ⟨_, _, hpart, hblocks, _⟩ := hfr
    by_contra hlt
    have hle1 : (factorizePattern [10, 30, 10, 20] idx.cphEdges
        idx.cphEdgeStart).blocks.length ≤ 1 := by omega
    cases hbl : (factorizePattern [10, 30, 10, 20] idx.cphEdges idx.cphEdgeStart).blocks with
    | nil =>
      rw [hbl, blocksPartition_nil_iff] at hpart; simp at hpart
    | cons b0 rest =>
      cases rest with
      | cons b1 rest' =>
        rw [hbl] at hle1; simp at hle1
      | nil =>
        rw [hbl] at hpart hblocks
        rw [blocksPartition_singleton_iff] at hpart
        obtain ⟨hoff, _, hlen⟩ := hpart
        have hb0 := hblocks b0 List.mem_cons_self
        have hmem_pd : [0, 1, 2, 1] ∈ cphTrie T := by
          have hget := hb0.2.1
          have hm4 : ([10, 30, 10, 20] : List ℕ).length = 4 := rfl
          rw [hoff, List.drop_zero, show b0.len = 4 by omega,
            show List.take 4 ([10, 30, 10, 20] : List ℕ) = [10, 30, 10, 20] from rfl,
            hpd_pd] at hget
          rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0.1, Option.getD_some]
          exact List.getElem_mem hb0.1
        -- Also `[0, 0] ∈ cphTrie T` because `v5 := fpNodeOf[5]` has `pd = [0, 0, 1]` and
        -- `shtNodeOf (trieSHTSeq T) (v5 - 1)` is a prefix of `[0, 0, 1]` of length `≥ 2`:
        have h00_mem : [0, 0] ∈ cphTrie T := by
          set v5 := idx.fpTrie.fpNodeOf.getD 5 0
          have hv5_lt : v5 < idx.fpTrie.numFPNodes :=
            (hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 5 (by decide)).1
          have hrep5_lt : idx.fpTrie.repNode.getD v5 0 < T.numNodes :=
            (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v5 hv5_lt).1
          have hfp_r5 : idx.fpTrie.fpNodeOf.getD (idx.fpTrie.repNode.getD v5 0) 0 = v5 :=
            (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v5 hv5_lt).2.1
          have hpd_r5 : pd (triePathStr T (idx.fpTrie.repNode.getD v5 0)) = [0, 0, 1] := by
            have hct := (ctMatch_iff_fp_eq _ _).mpr
              ((hfp_iff (idx.fpTrie.repNode.getD v5 0) hrep5_lt 5 (by decide)).mp hfp_r5)
            exact ((ctMatch_iff_pd_eq _ _).mp hct).trans hpd5
          have hv5_ne0 : v5 ≠ 0 := by
            intro hv0
            have hr0 : idx.fpTrie.repNode.getD 0 0 = 0 := hfp.2.2.2.2.2.2.2.2.2.2.1
            rw [hv0, hr0, hp0, pd_nil] at hpd_r5
            exact absurd hpd_r5 (by decide)
          have hW_len : (trieSHTSeq T).length = idx.fpTrie.numFPNodes - 1 := by
            rw [length_trieSHTSeq, ← hfp_eq]
          have hv5_sub_lt : v5 - 1 < (trieSHTSeq T).length := by omega
          have hget5 : (trieSHTSeq T)[v5 - 1]'hv5_sub_lt = [0, 0, 1] := by
            rw [getElem_trieSHTSeq T hv5_sub_lt, show v5 - 1 + 1 = v5 by omega, ← hfp_eq, hpd_r5]
          obtain ⟨hu_mem, hu_pref⟩ := shtNodeOf_mem_and_prefix (trieSHTSeq T) hv5_sub_lt
          rw [hget5] at hu_pref
          have hu_cph : shtNodeOf (trieSHTSeq T) (v5 - 1) ∈ cphTrie T := by
            rwa [cphTrie_eq_shtBuild]
          have hu_ne_nil : shtNodeOf (trieSHTSeq T) (v5 - 1) ≠ [] :=
            (shtNodeOf_spec (validSHTSeq_trieSHTSeq T) hv5_sub_lt).1
          have hv5_ne1 : v5 ≠ 1 := by
            intro hv1
            set v1 := idx.fpTrie.fpNodeOf.getD 1 0
            have hv1_lt : v1 < idx.fpTrie.numFPNodes :=
              (hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 (by decide)).1
            have hrep1_lt : idx.fpTrie.repNode.getD v1 0 < T.numNodes :=
              (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v1 hv1_lt).1
            have hfp_r1 : idx.fpTrie.fpNodeOf.getD (idx.fpTrie.repNode.getD v1 0) 0 = v1 :=
              (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v1 hv1_lt).2.1
            have hpd_r1 : pd (triePathStr T (idx.fpTrie.repNode.getD v1 0)) = [0] := by
              have hct := (ctMatch_iff_fp_eq _ _).mpr
                ((hfp_iff (idx.fpTrie.repNode.getD v1 0) hrep1_lt 1 (by decide)).mp hfp_r1)
              exact ((ctMatch_iff_pd_eq _ _).mp hct).trans hpd1
            have hv1_ne0 : v1 ≠ 0 := by
              intro hv0
              have hr0 : idx.fpTrie.repNode.getD 0 0 = 0 := hfp.2.2.2.2.2.2.2.2.2.2.1
              rw [hv0, hr0, hp0, pd_nil] at hpd_r1
              exact absurd hpd_r1 (by decide)
            have hv1_ne1 : v1 ≠ 1 := by
              intro h1eq
              rw [h1eq, ← hv1] at hpd_r1
              rw [hpd_r5] at hpd_r1
              exact absurd hpd_r1 (by decide)
            have hmono := hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v5 v1 (by omega) hv1_lt
            have hd5 : T.depth.getD (idx.fpTrie.repNode.getD v5 0) 0 = 3 := by
              have := congrArg List.length hpd_r5
              rw [length_pd, length_triePathStr] at this; simpa using this
            have hd1 : T.depth.getD (idx.fpTrie.repNode.getD v1 0) 0 = 1 := by
              have := congrArg List.length hpd_r1
              rw [length_pd, length_triePathStr] at this; simpa using this
            have hbd := T.bfs_depth_mono _ _ hmono hrep1_lt
            omega
          have hu_ne_zero : shtNodeOf (trieSHTSeq T) (v5 - 1) ≠ [0] := by
            have h0_lt : 0 < (trieSHTSeq T).length := by omega
            have hnode0 : shtNodeOf (trieSHTSeq T) 0 = [0] := by
              have hsp0 := shtNodeOf_mem_and_prefix (trieSHTSeq T) h0_lt
              have hne0 : shtNodeOf (trieSHTSeq T) 0 ≠ [] :=
                (shtNodeOf_spec (validSHTSeq_trieSHTSeq T) h0_lt).1
              have hlen0 : (shtNodeOf (trieSHTSeq T) 0).length ≤ 1 := by
                rw [shtNodeOf_eq_shortestFreshPrefix _ h0_lt]
                have hw0 : (trieSHTSeq T)[0]'h0_lt ≠ [] :=
                  ((validSHTSeq_iff _).mp (validSHTSeq_trieSHTSeq T)).1 _ (List.getElem_mem h0_lt)
                have htk1 : ((trieSHTSeq T)[0]'h0_lt).take 1 ∉
                    shtBuild ((trieSHTSeq T).take 0) := by
                  simp only [List.take_zero, shtBuild_nil, List.mem_singleton]
                  intro h; have hl := congrArg List.length h
                  rw [List.length_take, List.length_nil] at hl
                  have := List.length_pos_iff.mpr hw0; omega
                have hsfp := shortestFreshPrefix_eq_take_of_parent_mem
                  (shtBuild_prefix_closed (validSHTSeq_trieSHTSeq T |> fun _ => by
                    rw [List.take_zero]; exact (validSHTSeq_iff []).mpr ⟨by simp, by simp⟩))
                  (k := 0) (List.length_pos_iff.mpr hw0) (by simp) htk1
                rw [hsfp]; simp
              have htake1 : (shtNodeOf (trieSHTSeq T) 0).length = 1 := by
                have := List.length_pos_iff.mpr hne0; omega
              have hhd : ((trieSHTSeq T)[0]'h0_lt)[0]'(by
                  have := List.length_pos_iff.mpr
                    (((validSHTSeq_iff _).mp (validSHTSeq_trieSHTSeq T)).1 _
                      (List.getElem_mem h0_lt))
                  omega) = 0 := by
                have hget0 := getElem_trieSHTSeq T h0_lt
                simp only [hget0, getElem_pd, pdAt_zero]
              obtain ⟨r, hr⟩ := hsp0.2
              cases hu0 : shtNodeOf (trieSHTSeq T) 0 with
              | nil => exact absurd hu0 hne0
              | cons x xs =>
                rw [hu0] at htake1 hr
                have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using htake1)
                subst hxs
                have hx0 : x = 0 := by
                  have := congrArg (fun l => l.getD 0 1) hr
                  simp only [List.cons_append, List.nil_append, List.getD_cons_zero] at this
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by
                      have := List.length_pos_iff.mpr
                        (((validSHTSeq_iff _).mp (validSHTSeq_trieSHTSeq T)).1 _
                          (List.getElem_mem h0_lt))
                      omega), Option.getD_some, hhd] at this
                  exact this
                subst hx0; rfl
            intro hzeq
            have hinj := shtNodeOf_injective (validSHTSeq_trieSHTSeq T) hv5_sub_lt h0_lt
              (hzeq.trans hnode0.symm)
            omega
          have hu_len2 : 2 ≤ (shtNodeOf (trieSHTSeq T) (v5 - 1)).length := by
            by_contra hlt2
            have hle1 : (shtNodeOf (trieSHTSeq T) (v5 - 1)).length ≤ 1 := by omega
            cases hu : shtNodeOf (trieSHTSeq T) (v5 - 1) with
            | nil => exact hu_ne_nil hu
            | cons x xs =>
              rw [hu] at hle1 hu_pref
              have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hle1)
              subst hxs
              obtain ⟨r, hr⟩ := hu_pref
              have hx0 : x = 0 := by
                have := congrArg List.head? hr; simpa using this
              subst hx0; exact hu_ne_zero hu
          have h00_pref : [0, 0] <+: shtNodeOf (trieSHTSeq T) (v5 - 1) := by
            obtain ⟨r, hr⟩ := hu_pref
            have htk := congrArg (List.take 2) hr
            rw [List.take_append_of_le_length hu_len2] at htk
            have h2 : ([0, 0, 1] : List ℕ).take 2 = [0, 0] := rfl
            rw [h2] at htk
            rw [← htk]; exact List.take_prefix 2 _
          exact cphTrie_prefix_closed T _ hu_cph [0, 0] h00_pref
        let prefs : Finset (List ℕ) :=
          (Finset.range 5).image fun k => ([0, 1, 2, 1] : List ℕ).take k
        have hsub : insert [0, 0] prefs ⊆ (cphTrie T).toFinset := by
          intro x hx
          rw [List.mem_toFinset]
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · exact h00_mem
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxp
            exact cphTrie_prefix_closed T _ hmem_pd _ (List.take_prefix k [0, 1, 2, 1])
        have hnot_in : [0, 0] ∉ prefs := by
          intro hin
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hin
          rw [Finset.mem_range] at hk
          have hk2 : k = 2 := by
            have := congrArg List.length hkeq
            simp only [List.length_take, List.length_cons, List.length_nil] at this
            omega
          subst hk2
          exact absurd hkeq (by decide)
        have hprefs_card : prefs.card = 5 := by
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_range 5
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_range] at ha hb
            have hlen_ab := congrArg List.length hab
            simp only [List.length_take, List.length_cons, List.length_nil] at hlen_ab
            omega
        have hcard_le : (insert [0, 0] prefs).card ≤ (cphTrie T).toFinset.card :=
          Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot_in, hprefs_card,
          List.toFinset_card_of_nodup (nodup_cphTrie T), cphTrie_eq_shtBuild, length_shtBuild,
          length_trieSHTSeq, ← hfp_eq] at hcard_le
        have hN'1 : 1 ≤ idx.fpTrie.numFPNodes := hfp.1
        omega
  exact ⟨hidx, hN'_le, hfp_56, hsig3, hq74, h5_mem, h6_mem, h7_mem, hge2⟩

end

end Papers.arxiv_2106_01595
