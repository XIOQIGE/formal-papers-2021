module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "Defensive
   Alliances in Graphs", arXiv:2111.05545, https://arxiv.org/abs/2111.05545, DOI:
   https://doi.org/10.1016/j.tcs.2022.06.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CircleDominatingSet
public import Papers.arxiv_2111_05545.CircleForbiddenGadget

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Section 5 (Part 3): `NP`-Completeness of `Defensive Alliance^F` on Circle Graphs (Lemma 1)

Completes the four-step polynomial-time reduction `chordDSToChordForbiddenDA` from Keil's (1993)
`ChordDominatingSet` to `ChordForbiddenDefensiveAlliance` and `CircleForbiddenDefensiveAlliance`,
establishing **Lemma 1** (``, `October2021DA.tex`, `L1244–2210`) of Gaikwad and
Maity (`arXiv:2111.05545`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 4. Full Lemma 1 reduction, correctness, polynomial time, and `NP`-completeness -/

/-- Complete Step 1–4 chord diagram and forbidden list built from a valid chord diagram `D` and
budget `k` (`October2021DA.tex`, L1250–2179). -/
def lem1BuildInstance (D : ChordDiagram) (k : ℕ) : ChordForbiddenDAInstance :=
  let n := D.chords.length
  let N := normalizeChordDiagram D
  let D3 := lem1Step3Diagram N
  let cnt := lem1Step4Counts n
  let S := 8 * n + 24
  let D4 := attachPendants D3 S cnt
  let m3 := D3.chords.length
  let fb := (List.range (D4.chords.length - m3)).map fun r ↦ m3 + r
  ⟨D4, fb, 7 * n * (4 * n + 2) + n + k⟩

/-- Polynomial-time reduction from `ChordDominatingSet` to `ChordForbiddenDefensiveAlliance`
(Lemma 1, `October2021DA.tex`, ``, L1247–2210). -/
def chordDSToChordForbiddenDA (I : ChordDominatingSetInstance) : ChordForbiddenDAInstance :=
  if !I.diagram.isValidBool then chordForbiddenDANo
  else if decide (I.diagram.chords.length < I.bound) then chordForbiddenDANo
  else if decide (I.diagram.chords.length ≤ I.bound) then chordForbiddenDAYes
  else if I.bound == 0 then chordForbiddenDANo
  else lem1BuildInstance I.diagram I.bound

/-- Main alliance-vs-dominating-set equivalence of Lemma 1 (`October2021DA.tex`, L2180–2210). -/
private lemma lem1BuildInstance_mem_iff {D : ChordDiagram} (hD : D.WellFormed)
    (hn : 2 ≤ D.chords.length) (k : ℕ) :
    lem1BuildInstance D k ∈ ChordForbiddenDefensiveAlliance ↔
      ∃ S : Finset (Fin D.chords.length), S.card ≤ k ∧
        ∀ v : Fin D.chords.length, v ∈ S ∨ ∃ u ∈ S, D.toSimpleGraph.Adj v u := by
  let n := D.chords.length
  let N := normalizeChordDiagram D
  obtain ⟨hlenN, hvalN, hbndN, hcrossN⟩ := normalizeChordDiagram_spec hD
  let n' := N.chords.length
  let m' := 2 * n' + 1
  have hn'_eq : n' = n := hlenN
  have hn_ge : 2 ≤ n := hn
  have hn'2 : 2 ≤ n' := by omega
  have hbnd (v : Fin n') :
      1 ≤ (N.chords[v.1]).1 ∧ (N.chords[v.1]).1 < (N.chords[v.1]).2 ∧
        (N.chords[v.1]).2 ≤ 2 * n' := by
    obtain ⟨h1, h2, h3⟩ := hbndN v
    exact ⟨h1, h2, h3.trans_eq (congrArg (2 * ·) hn'_eq.symm)⟩
  obtain ⟨hlr, hinj, hsurj, hvalD3, hposD3, hcnt_le, e3, he3_ch, he3_cnt⟩ :=
    lem1Step3_index hn'2 hvalN hbnd
  let lp : Fin n' → Fin (2 * n') := fun v ↦ ⟨(N.chords[v.1]).1 - 1, by have := hbnd v; omega⟩
  let rp : Fin n' → Fin (2 * n') := fun v ↦ ⟨(N.chords[v.1]).2 - 1, by have := hbnd v; omega⟩
  change ∀ v : Fin n', (lp v).1 < (rp v).1 at hlr
  change Function.Injective (Sum.elim lp rp) at hinj
  change Function.Surjective (Sum.elim lp rp) at hsurj
  obtain ⟨_, _, _, _, hcross3⟩ := lem1CoreChord_cross_iff hn'2 lp rp hlr hinj
  let D3 := lem1Step3Diagram N
  let cnt := lem1Step4Counts n'
  have hS_bd : ∀ i : Fin D3.chords.length, 2 * cnt.getD i.1 0 + 4 ≤ 8 * n + 24 := fun i ↦ by
    have hc := hcnt_le i
    have hNlen : N.chords.length = n := hlenN
    change 2 * (lem1Step4Counts N.chords.length).getD i.1 0 + 4 ≤ 8 * n + 24
    omega
  obtain ⟨hm3_le, hvalD4, hadj_base, _, hpend_card, _⟩ :=
    attachPendants_spec hvalD3 hposD3 (S := 8 * n + 24) hS_bd
  let D4 := attachPendants D3 (8 * n + 24) cnt
  let m3 := D3.chords.length
  have hinst : lem1BuildInstance D k =
      ⟨D4, (List.range (D4.chords.length - m3)).map fun r ↦ m3 + r,
       7 * n * (4 * n + 2) + n + k⟩ := by
    dsimp only [lem1BuildInstance, n, N, D3, D4, m3, cnt, n']
    rw [hlenN]
  rw [hinst, mem_chordForbiddenDA_iff, and_iff_right hvalD4]
  have hfb_iff (w : Fin D4.chords.length) :
      w.1 ∉ ((List.range (D4.chords.length - m3)).map fun r ↦ m3 + r) ↔ w.1 < m3 := by
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    exact ⟨fun h ↦ by by_contra hge; exact h (w.1 - m3) (by omega) (by omega),
      fun hlt r _ ↦ by omega⟩
  -- Pull back non-forbidden vertices of `D4` along `emb : Lem1Core n' → Fin |D4|`
  let emb (x : Lem1Core n') : Fin D4.chords.length :=
    ⟨(e3 x).1, Nat.lt_of_lt_of_le (e3 x).2 hm3_le⟩
  have hemb_inj : Function.Injective emb := fun x y h ↦
    e3.injective (Fin.ext (congrArg (Fin.val (n := D4.chords.length)) h))
  -- Core neighbor-set inside `Lem1Core` and pendant count for each `x : Lem1Core`
  let coreN (x : Lem1Core n') : Finset (Lem1Core n') :=
    Finset.univ.filter fun y ↦ D3.toSimpleGraph.Adj (e3 x) (e3 y)
  let pendN (x : Lem1Core n') : ℕ := cnt.getD (e3 x).1 0
  -- Protection condition for `emb '' Rf` in `D4`:
  -- `|(coreN x \ Rf)| + pendN x ≤ |(coreN x ∩ Rf)| + 1`!
  have hprot_iff (Rf : Finset (Lem1Core n')) (x : Lem1Core n') :
      (D4.toSimpleGraph.neighborFinset (emb x) \ Rf.image emb).card ≤
        (D4.toSimpleGraph.neighborFinset (emb x) ∩ Rf.image emb).card + 1 ↔
      (coreN x \ Rf).card + pendN x ≤ (coreN x ∩ Rf).card + 1 := by
    let pSet := Finset.univ.filter fun w : Fin D4.chords.length ↦
      m3 ≤ w.1 ∧ D4.toSimpleGraph.Adj (emb x) w
    have hp_c : pSet.card = pendN x := hpend_card (e3 x)
    have hsplit : D4.toSimpleGraph.neighborFinset (emb x) = (coreN x).image emb ∪ pSet := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, coreN,
        pSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hw : w.1 < m3
      · have hnp : ¬ m3 ≤ w.1 := by omega
        simp only [hnp, false_and, or_false]
        let y := e3.symm ⟨w.1, hw⟩
        have hyw : emb y = w := by
          apply Fin.ext; dsimp [emb, y]; rw [e3.apply_symm_apply]
        constructor
        · intro hadj
          rw [← hyw] at hadj
          exact ⟨y, (hadj_base (e3 x) (e3 y)).mp hadj, hyw⟩
        · rintro ⟨z, hz, rfl⟩; exact (hadj_base (e3 x) (e3 z)).mpr hz
      · have hge : m3 ≤ w.1 := by omega
        have hno : ¬ ∃ z, D3.toSimpleGraph.Adj (e3 x) (e3 z) ∧ emb z = w := by
          rintro ⟨z, _, rfl⟩; exact hw (e3 z).2
        exact ⟨fun h ↦ .inr ⟨hge, h⟩, fun h ↦ h.elim (fun h1 ↦ (hno h1).elim) And.right⟩
    have hd_pR : Disjoint pSet (Rf.image emb) := Finset.disjoint_left.mpr fun w hp hR ↦ by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hR
      have := (Finset.mem_filter.mp hp).2.1; exact not_lt_of_ge this (e3 z).2
    have hd_cp : Disjoint ((coreN x).image emb) pSet := Finset.disjoint_left.mpr fun w hc hp ↦ by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
      exact not_lt_of_ge (Finset.mem_filter.mp hp).2.1 (e3 z).2
    have hin : (D4.toSimpleGraph.neighborFinset (emb x) ∩ Rf.image emb).card =
        (coreN x ∩ Rf).card := by
      rw [hsplit, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd_pR,
        Finset.union_empty, ← Finset.image_inter (coreN x) Rf hemb_inj,
        Finset.card_image_of_injective _ hemb_inj]
    have hout : (D4.toSimpleGraph.neighborFinset (emb x) \ Rf.image emb).card =
        (coreN x \ Rf).card + pendN x := by
      rw [hsplit, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hd_pR,
        Finset.card_union_of_disjoint (hd_cp.mono_left Finset.sdiff_subset),
        ← Finset.image_sdiff (coreN x) Rf hemb_inj,
        Finset.card_image_of_injective _ hemb_inj, hp_c]
    rw [hin, hout]
  -- Adjacency in `coreN` agrees with `D.toSimpleGraph` on `g1, g2`
  let castV (v : Fin n') : Fin D.chords.length := ⟨v.1, v.2.trans_eq hlenN⟩
  have hadjG_iff (u v : Fin n') :
      chordsCross ((lp u).1, (rp u).1) ((lp v).1, (rp v).1) = true ↔
        D.toSimpleGraph.Adj (castV u) (castV v) := by
    change _ ↔ chordsCross D.chords[u.1] D.chords[v.1] = true
    rw [← hcrossN (castV u) (castV v), chordsCross_eq_true_iff, chordsCross_eq_true_iff]
    obtain ⟨hu1, hu2, _⟩ := hbnd u; obtain ⟨hv1, hv2, _⟩ := hbnd v
    dsimp only [lp, rp, castV]
    dsimp only [N] at hu1 hu2 hv1 hv2 ⊢
    omega
  have hmem_coreN (x y : Lem1Core n') :
      y ∈ coreN x ↔ chordsCross (lem1CoreChord lp rp x) (lem1CoreChord lp rp y) = true := by
    simp only [coreN, Finset.mem_filter, Finset.mem_univ, true_and]
    change chordsCross (D3.chords[(e3 x).1]) (D3.chords[(e3 y).1]) = true ↔ _
    rw [he3_ch x, he3_ch y]
  -- Exact degree equality `|(coreN x)| = pendN x` for EVERY clique vertex `c1`/`c2`!
  have hclique_deg : ∀ (b : Bool) (p : Fin (2 * n')) (j : Fin m') (a : Fin 3),
      let x : Lem1Core n' := if b then .c2 p j a else .c1 p j a
      (coreN x).card = pendN x := by
    intro b p j a x
    have hpend : pendN x = if j.1 = 0 then 6 else 9 := by
      change cnt.getD (e3 x).1 0 = _; dsimp only [x]; cases b <;> exact he3_cnt _
    rw [hpend]
    let selfC : Finset (Lem1Core n') :=
      (Finset.univ.erase a).image fun a' ↦ if b then .c2 p j a' else .c1 p j a'
    have hself_c : selfC.card = 2 := by
      rw [Finset.card_image_of_injective _ fun u v h ↦ by cases b <;> cases h <;> rfl,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    let zSing : Finset (Lem1Core n') := {.z p j}
    let clq (b' : Bool) (q : Fin (2 * n')) (i : Fin m') : Finset (Lem1Core n') :=
      Finset.univ.image fun a' : Fin 3 ↦ if b' then .c2 q i a' else .c1 q i a'
    have hclq_c (b' : Bool) (q : Fin (2 * n')) (i : Fin m') : (clq b' q i).card = 3 := by
      rw [Finset.card_image_of_injective _ fun u v h ↦ by cases b' <;> cases h <;> rfl,
        Finset.card_univ, Fintype.card_fin]
    have hclq_disj {b1 b2 : Bool} {q1 q2 : Fin (2 * n')} {i1 i2 : Fin m'}
        (hne : (b1, q1, i1) ≠ (b2, q2, i2)) : Disjoint (clq b1 q1 i1) (clq b2 q2 i2) :=
      Finset.disjoint_left.mpr fun w h1 h2 ↦ hne <| by
        obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a2, _, he⟩ := Finset.mem_image.mp h2
        cases b1 <;> cases b2 <;> cases he <;> rfl
    have hself_disj {b' : Bool} {q : Fin (2 * n')} {i : Fin m'}
        (hne : (b, p, j) ≠ (b', q, i)) : Disjoint selfC (clq b' q i) :=
      (hclq_disj hne).mono_left fun w hw ↦ by
        obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hz_not {b' : Bool} {q : Fin (2 * n')} {i : Fin m'} : .z p j ∉ clq b' q i := by
      simp only [clq, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a'; cases b' <;> simp
    have hz_not_self : .z p j ∉ selfC := by
      simp only [selfC, Finset.mem_image, not_exists, not_and]
      intro a' _; cases b <;> simp
    have hmem_selfC (w : Lem1Core n') :
        w ∈ selfC ↔ match b, w with
          | false, .c1 q i a' => p = q ∧ j = i ∧ a ≠ a'
          | true, .c2 q i a' => p = q ∧ j = i ∧ a ≠ a'
          | _, _ => False := by
      simp only [selfC, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      cases b <;> cases w <;> simp only [Bool.false_eq_true, ↓reduceIte, Lem1Core.c1.injEq,
        Lem1Core.c2.injEq, reduceCtorEq, and_false, exists_false, iff_self]
      · exact ⟨fun ⟨_, hne, hq, hi, rfl⟩ ↦ ⟨hq, hi, hne.symm⟩,
          fun ⟨hq, hi, hne⟩ ↦ ⟨_, hne.symm, hq, hi, rfl⟩⟩
      · exact ⟨fun ⟨_, hne, hq, hi, rfl⟩ ↦ ⟨hq, hi, hne.symm⟩,
          fun ⟨hq, hi, hne⟩ ↦ ⟨_, hne.symm, hq, hi, rfl⟩⟩
    have hmem_clq (b' : Bool) (q : Fin (2 * n')) (i : Fin m') (w : Lem1Core n') :
        w ∈ clq b' q i ↔ match b', w with
          | false, .c1 q' i' _ => q = q' ∧ i = i'
          | true, .c2 q' i' _ => q = q' ∧ i = i'
          | _, _ => False := by
      simp only [clq, Finset.mem_image, Finset.mem_univ, true_and]
      cases b' <;> cases w <;> simp only [Bool.false_eq_true, ↓reduceIte, Lem1Core.c1.injEq,
        Lem1Core.c2.injEq, reduceCtorEq, exists_false, iff_self]
      · exact ⟨fun ⟨_, hq, hi, _⟩ ↦ ⟨hq, hi⟩, fun ⟨hq, hi⟩ ↦ ⟨_, hq, hi, rfl⟩⟩
      · exact ⟨fun ⟨_, hq, hi, _⟩ ↦ ⟨hq, hi⟩, fun ⟨hq, hi⟩ ↦ ⟨_, hq, hi, rfl⟩⟩
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]
      let j1 : Fin m' := ⟨1, by omega⟩
      have hj_ne : j.1 ≠ 2 * n' := by omega
      have heq : coreN x = insert (.z p j) (selfC ∪ clq b p j1) := by
        ext w; rw [hmem_coreN, hcross3 x w, Finset.mem_insert, Finset.mem_union,
          hmem_selfC, hmem_clq]
        cases b <;> cases w <;>
          simp only [x, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, ne_eq,
            Lem1Core.z.injEq, reduceCtorEq, false_or, or_false, iff_self]
        · dsimp only [j1]; omega
        · exact iff_false_intro fun h ↦ hj_ne h.2.1
        · exact iff_false_intro fun h ↦ hj_ne h.1
        · dsimp only [j1]; omega
      rw [heq, Finset.card_insert_of_notMem (Finset.notMem_union.mpr ⟨hz_not_self, hz_not⟩),
        Finset.card_union_of_disjoint (hself_disj fun h ↦ by
          have := congrArg (fun t ↦ t.2.2.1) h; dsimp [j1] at this; omega),
        hself_c, hclq_c]
    · simp only [hj0, ↓reduceIte]
      let jm : Fin m' := ⟨j.1 - 1, by omega⟩
      by_cases hjm : j.1 < 2 * n'
      · let jp : Fin m' := ⟨j.1 + 1, by omega⟩
        have hj_ne : j.1 ≠ 2 * n' := ne_of_lt hjm
        have heq : coreN x = insert (.z p j) (selfC ∪ clq b p jm ∪ clq b p jp) := by
          ext w; rw [hmem_coreN, hcross3 x w, Finset.mem_insert, Finset.mem_union,
            Finset.mem_union, hmem_selfC, hmem_clq, hmem_clq]
          cases b <;> cases w <;>
            simp only [x, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, ne_eq,
              Lem1Core.z.injEq, reduceCtorEq, false_or, or_false, iff_self]
          · dsimp only [jm, jp]; omega
          · exact iff_false_intro fun h ↦ hj_ne h.2.1
          · exact iff_false_intro fun h ↦ hj_ne h.1
          · dsimp only [jm, jp]; omega
        rw [heq, Finset.card_insert_of_notMem
            (Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr ⟨hz_not_self, hz_not⟩, hz_not⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hself_disj fun h ↦ by have := congrArg (fun t ↦ t.2.2.1) h; dsimp [jp] at this; omega,
             hclq_disj fun h ↦ by
               have := congrArg (fun t ↦ t.2.2.1) h; dsimp [jm, jp] at this; omega⟩),
          Finset.card_union_of_disjoint (hself_disj fun h ↦ by
            have := congrArg (fun t ↦ t.2.2.1) h; dsimp [jm] at this; omega),
          hself_c, hclq_c, hclq_c]
      · have hje : j.1 = 2 * n' := by have := j.2; omega
        let pAdj : Fin (2 * n') :=
          if b then ⟨(p.1 + 1) % (2 * n'), Nat.mod_lt _ (by omega)⟩
          else ⟨(p.1 + (2 * n' - 1)) % (2 * n'), Nat.mod_lt _ (by omega)⟩
        have hprev_iff (q : Fin (2 * n')) :
            p.1 = (q.1 + 1) % (2 * n') ↔ q.1 = (p.1 + (2 * n' - 1)) % (2 * n') := by
          have hp := p.2; have hq := q.2
          have h1 : (q.1 + 1) % (2 * n') = if q.1 + 1 = 2 * n' then 0 else q.1 + 1 := by
            split_ifs with h
            · rw [h, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          have h2 : (p.1 + (2 * n' - 1)) % (2 * n') =
              if p.1 = 0 then 2 * n' - 1 else p.1 - 1 := by
            split_ifs with h
            · rw [h, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            · rw [show p.1 + (2 * n' - 1) = (p.1 - 1) + 2 * n' by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
          rw [h1, h2]; split_ifs <;> omega
        have heq : coreN x = insert (.z p j) (selfC ∪ clq b p jm ∪ clq (!b) pAdj j) := by
          ext w; rw [hmem_coreN, hcross3 x w, Finset.mem_insert, Finset.mem_union,
            Finset.mem_union, hmem_selfC, hmem_clq, hmem_clq]
          cases b <;> cases w <;>
            simp only [x, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
              Fin.ext_iff, ne_eq, Lem1Core.z.injEq, reduceCtorEq, false_or, or_false, iff_self]
          · rename_i q i _; have := i.2; dsimp only [jm]; omega
          · rename_i q i _; dsimp only [pAdj]; rw [hje, hprev_iff q]
            exact ⟨fun ⟨hi, _, hq⟩ ↦ ⟨hq.symm, hi.symm⟩, fun ⟨hq, hi⟩ ↦ ⟨hi.symm, rfl, hq.symm⟩⟩
          · rename_i q i _; dsimp only [pAdj]; rw [hje]
            exact ⟨fun ⟨_, hi, hq⟩ ↦ ⟨hq.symm, hi.symm⟩, fun ⟨hq, hi⟩ ↦ ⟨rfl, hi.symm, hq.symm⟩⟩
          · rename_i q i _; have := i.2; dsimp only [jm]; omega
        rw [heq, Finset.card_insert_of_notMem
            (Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr ⟨hz_not_self, hz_not⟩, hz_not⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hself_disj (by intro h; have hb := congrArg Prod.fst h; cases b <;> cases hb),
             hclq_disj (by intro h; have hb := congrArg Prod.fst h; cases b <;> cases hb)⟩),
          Finset.card_union_of_disjoint (hself_disj fun h ↦ by
            have := congrArg (fun t ↦ t.2.2.1) h; dsimp [jm] at this; omega),
          hself_c, hclq_c, hclq_c]
  -- Unique owner `owner p : Fin n'` with `p = lp (owner p) ∨ p = rp (owner p)`
  have howner (p : Fin (2 * n')) :
      ∃ v : Fin n', ∀ u : Fin n', (p = lp u ∨ p = rp u) ↔ u = v := by
    obtain ⟨u | u, rfl⟩ := hsurj p
    · refine ⟨u, fun w ↦ ⟨?_, fun h ↦ h ▸ .inl rfl⟩⟩
      rintro (h | h)
      · exact Sum.inl.inj (@hinj (.inl u) (.inl w) h).symm
      · cases @hinj (.inl u) (.inr w) h
    · refine ⟨u, fun w ↦ ⟨?_, fun h ↦ h ▸ .inr rfl⟩⟩
      rintro (h | h)
      · cases @hinj (.inr u) (.inl w) h
      · exact Sum.inr.inj (@hinj (.inr u) (.inr w) h).symm
  -- Neighbor formula for `.z p j`: `{.g1 v, .g2 v} ∪ C¹_{p, j} ∪ C²_{p, j}` (`8` vertices)
  have hcoreN_z (p : Fin (2 * n')) (j : Fin m') (v : Fin n')
      (hv : ∀ u, (p = lp u ∨ p = rp u) ↔ u = v) :
      coreN (.z p j) = {.g1 v, .g2 v} ∪
        (Finset.univ.image (.c1 p j)) ∪ (Finset.univ.image (.c2 p j)) := by
    ext w; rw [hmem_coreN, hcross3 (.z p j) w]
    cases w <;> simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Lem1Core.g1.injEq, Lem1Core.g2.injEq,
      Lem1Core.c1.injEq, Lem1Core.c2.injEq, reduceCtorEq, exists_false, false_or, or_false, hv,
      iff_self]
    · exact ⟨fun ⟨hp, hj⟩ ↦ ⟨_, hp, hj, rfl⟩, fun ⟨_, hp, hj, _⟩ ↦ ⟨hp, hj⟩⟩
    · exact ⟨fun ⟨hp, hj⟩ ↦ ⟨_, hp, hj, rfl⟩, fun ⟨_, hp, hj, _⟩ ↦ ⟨hp, hj⟩⟩
  -- Neighbor formula for `.g1 v` and `.g2 v`
  let zOf (v : Fin n') : Finset (Lem1Core n') :=
    (Finset.univ.image (.z (lp v))) ∪ (Finset.univ.image (.z (rp v)))
  have hzOf_c (v : Fin n') : (zOf v).card = 4 * n' + 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
      have hzv := congrArg (Fin.val (n := 2 * n')) (Lem1Core.z.inj he).1
      have := hlr v; omega),
      Finset.card_image_of_injective _ fun a b h ↦ by cases h; rfl,
      Finset.card_image_of_injective _ fun a b h ↦ by cases h; rfl,
      Finset.card_univ, Fintype.card_fin]; omega
  let closedN (v : Fin n') : Finset (Fin n') :=
    insert v (Finset.univ.filter fun u : Fin n' ↦ D.toSimpleGraph.Adj (castV v) (castV u))
  have hcoreN_g (b : Bool) (v : Fin n') :
      let x : Lem1Core n' := if b then .g2 v else .g1 v
      coreN x = zOf v ∪ (((closedN v).image Lem1Core.g1 ∪ (closedN v).image Lem1Core.g2).erase x)
        := by
    intro x; ext w
    rw [hmem_coreN, hcross3 x w]
    cases b <;> cases w <;> simp only [x, zOf, closedN, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Lem1Core.g1.injEq, Lem1Core.g2.injEq,
      Lem1Core.z.injEq, reduceCtorEq, exists_false, false_or, or_false, not_false_eq_true,
      and_false, hadjG_iff, iff_self]
    · exact ⟨fun h ↦ ⟨fun e ↦ D.toSimpleGraph.loopless.irrefl _ (e ▸ h), _, .inr h, rfl⟩,
        fun ⟨hne, _, hu, he⟩ ↦ hu.elim (fun e ↦ (hne (he.symm.trans e)).elim) (fun h ↦ he ▸ h)⟩
    · exact ⟨fun h ↦ ⟨_, h.elim (fun e ↦ .inl e.symm) (.inr ·), rfl⟩,
        fun ⟨_, hu, he⟩ ↦ he ▸ hu.imp Eq.symm id⟩
    · exact ⟨fun h ↦ h.imp (fun e ↦ ⟨_, e.symm, rfl⟩) (fun e ↦ ⟨_, e.symm, rfl⟩),
        fun h ↦ h.imp (fun ⟨_, e, _⟩ ↦ e.symm) (fun ⟨_, e, _⟩ ↦ e.symm)⟩
    · exact ⟨fun h ↦ ⟨_, h.elim (fun e ↦ .inl e.symm) (.inr ·), rfl⟩,
        fun ⟨_, hu, he⟩ ↦ he ▸ hu.imp Eq.symm id⟩
    · exact ⟨fun h ↦ ⟨fun e ↦ D.toSimpleGraph.loopless.irrefl _ (e ▸ h), _, .inr h, rfl⟩,
        fun ⟨hne, _, hu, he⟩ ↦ hu.elim (fun e ↦ (hne (he.symm.trans e)).elim) (fun h ↦ he ▸ h)⟩
    · exact ⟨fun h ↦ h.imp (fun e ↦ ⟨_, e.symm, rfl⟩) (fun e ↦ ⟨_, e.symm, rfl⟩),
        fun h ↦ h.imp (fun ⟨_, e, _⟩ ↦ e.symm) (fun ⟨_, e, _⟩ ↦ e.symm)⟩
  -- `V_△` inside `Lem1Core n'`: all `z`, `c1`, `c2` vertices, of size `7 * n' * (4 * n' + 2)`
  let isTri : Lem1Core n' → Bool
    | .g1 _ | .g2 _ => false
    | _ => true
  let vTri : Finset (Lem1Core n') := Finset.univ.filter fun x ↦ isTri x = true
  have hvTri_c : vTri.card = 7 * n' * (4 * n' + 2) := by
    have hcomp : vTri = Finset.univ \
        (Finset.univ.image Lem1Core.g1 ∪ Finset.univ.image Lem1Core.g2) := by
      ext x
      simp only [vTri, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, true_and]
      cases x with
      | g1 v => exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ (h (.inl ⟨v, rfl⟩)).elim⟩
      | g2 v => exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ (h (.inr ⟨v, rfl⟩)).elim⟩
      | z _ _ | c1 _ _ _ | c2 _ _ _ =>
          exact ⟨fun _ h ↦ h.elim (fun ⟨_, e⟩ ↦ by cases e) (fun ⟨_, e⟩ ↦ by cases e),
            fun _ ↦ rfl⟩
    have hg_c : (Finset.univ.image (Lem1Core.g1 (n := n')) ∪
        Finset.univ.image Lem1Core.g2).card = 2 * n' := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2; cases he),
        Finset.card_image_of_injective _ fun a b h ↦ by cases h; rfl,
        Finset.card_image_of_injective _ fun a b h ↦ by cases h; rfl,
        Finset.card_univ, Fintype.card_fin]; omega
    have htot : Fintype.card (Lem1Core n') = 7 * n' * (4 * n' + 2) + 2 * n' := by
      let eqv : Lem1Core n' ≃
          Fin n' ⊕ Fin n' ⊕ (Fin (2 * n') × Fin m') ⊕
          (Fin (2 * n') × Fin m' × Fin 3) ⊕ (Fin (2 * n') × Fin m' × Fin 3) :=
        { toFun := fun
            | .g1 v => .inl v | .g2 v => .inr (.inl v) | .z p j => .inr (.inr (.inl (p, j)))
            | .c1 p j a => .inr (.inr (.inr (.inl (p, j, a))))
            | .c2 p j a => .inr (.inr (.inr (.inr (p, j, a))))
          invFun := fun
            | .inl v => .g1 v | .inr (.inl v) => .g2 v | .inr (.inr (.inl pj)) => .z pj.1 pj.2
            | .inr (.inr (.inr (.inl pja))) => .c1 pja.1 pja.2.1 pja.2.2
            | .inr (.inr (.inr (.inr pja))) => .c2 pja.1 pja.2.1 pja.2.2
          left_inv := fun x ↦ by cases x <;> rfl
          right_inv := fun x ↦ by
            rcases x with v | v | ⟨p, j⟩ | ⟨p, j, a⟩ | ⟨p, j, a⟩ <;> rfl }
      rw [Fintype.card_congr eqv]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, m']; ring
    rw [hcomp, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, htot, hg_c]; omega
  constructor
  · -- Reverse direction (`L2191–2210`): defensive alliance `R ⊆ V \ V_□` yields dominating set `S`
    rintro ⟨R, hDA, hRle, hRfb⟩
    have : DecidablePred fun x : Lem1Core n' ↦ emb x ∈ R := Classical.decPred _
    let Rf : Finset (Lem1Core n') := Finset.univ.filter fun x ↦ emb x ∈ R
    have hRimg : ((Rf.image emb : Finset _) : Set _) = R := by
      ext w; simp only [Rf, Finset.coe_image, Set.mem_image, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq]
      refine ⟨fun ⟨x, hx, he⟩ ↦ he ▸ hx, fun hw ↦ ?_⟩
      have hlt : w.1 < m3 := (hfb_iff w).mp (hRfb w hw)
      let x := e3.symm ⟨w.1, hlt⟩
      have hxw : emb x = w := Fin.ext (by change (e3 x).1 = w.1; rw [e3.apply_symm_apply])
      exact ⟨x, hxw ▸ hw, hxw⟩
    have hDAf := (PaperLib.SimpleGraph.isDefensiveAlliance_coe_iff_card_neighborFinset
      (G := D4.toSimpleGraph) (S := Rf.image emb)).mp (hRimg.symm ▸ hDA)
    have hRf_card : Rf.card ≤ 7 * n' * (4 * n' + 2) + n' + k := by
      rw [← Finset.card_image_of_injective Rf hemb_inj, ← Set.ncard_coe_finset, hRimg]
      change R.ncard ≤ 7 * N.chords.length * (4 * N.chords.length + 2) + N.chords.length + k
      rw [hlenN]; exact hRle
    have hprot (x : Lem1Core n') (hx : x ∈ Rf) :
        (coreN x \ Rf).card + pendN x ≤ (coreN x ∩ Rf).card + 1 :=
      (hprot_iff Rf x).mp (hDAf.2 (emb x) (Finset.mem_image_of_mem emb hx))
    -- Any clique vertex in `Rf` pulls ALL of its `coreN` neighbors into `Rf` (`L2196`)
    have hclq_pull (b : Bool) (p : Fin (2 * n')) (j : Fin m') (a : Fin 3)
        (hx : (if b then Lem1Core.c2 p j a else .c1 p j a) ∈ Rf) :
        coreN (if b then .c2 p j a else .c1 p j a) ⊆ Rf := by
      set x := if b then Lem1Core.c2 p j a else .c1 p j a
      have hp := hprot x hx
      have hd : (coreN x).card = pendN x := hclique_deg b p j a
      have htot := Finset.card_sdiff_add_card_inter (coreN x) Rf
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; omega
    -- If one side (`c1` or `c2`) of `(p, j)` has a vertex in `Rf`, BOTH sides + `z p j` are in `Rf`
    have hboth_of_one (b : Bool) (p : Fin (2 * n')) (j : Fin m') (a : Fin 3)
        (hx : (if b then Lem1Core.c2 p j a else .c1 p j a) ∈ Rf) :
        .z p j ∈ Rf ∧ (∀ a', .c1 p j a' ∈ Rf) ∧ (∀ a', .c2 p j a' ∈ Rf) := by
      have hsub := hclq_pull b p j a hx
      have hz : .z p j ∈ Rf := hsub (by rw [hmem_coreN, hcross3 _ _]; cases b <;> simp)
      have hsame : ∀ a' : Fin 3, (if b then Lem1Core.c2 p j a' else .c1 p j a') ∈ Rf := fun a' ↦ by
        by_cases he : a' = a
        · subst he; exact hx
        · exact hsub (by rw [hmem_coreN, hcross3 _ _]; cases b <;> simp [Ne.symm he])
      -- Now protection of `.z p j` forces at least one vertex of the opposite clique `!b` into `Rf`
      have hopp_ex : ∃ a' : Fin 3, (if !b then Lem1Core.c2 p j a' else .c1 p j a') ∈ Rf := by
        by_contra hno; push Not at hno
        obtain ⟨v, hv⟩ := howner p
        let oppS : Finset (Lem1Core n') :=
          Finset.univ.image fun a' : Fin 3 ↦ if !b then .c2 p j a' else .c1 p j a'
        let goodS : Finset (Lem1Core n') := {.g1 v, .g2 v} ∪
          Finset.univ.image fun a' : Fin 3 ↦ if b then .c2 p j a' else .c1 p j a'
        have hopp_sub : oppS ⊆ coreN (.z p j) \ Rf := fun w hw ↦ by
          obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_sdiff.mpr
            ⟨by rw [hcoreN_z p j v hv]; cases b <;> simp, hno a'⟩
        have hin_sub : coreN (.z p j) ∩ Rf ⊆ goodS := fun w hw ↦ by
          obtain ⟨hN, hR⟩ := Finset.mem_inter.mp hw
          rw [hcoreN_z p j v hv] at hN
          cases b <;> simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and, goodS, Bool.false_eq_true,
            ↓reduceIte] at hN ⊢
          · rcases hN with ((rfl | rfl) | ⟨a', rfl⟩) | ⟨a', rfl⟩
            · exact .inl (.inl rfl)
            · exact .inl (.inr rfl)
            · exact .inr ⟨a', rfl⟩
            · exact (hno a' hR).elim
          · rcases hN with ((rfl | rfl) | ⟨a', rfl⟩) | ⟨a', rfl⟩
            · exact .inl (.inl rfl)
            · exact .inl (.inr rfl)
            · exact (hno a' hR).elim
            · exact .inr ⟨a', rfl⟩
        have hopp_c : oppS.card = 3 := by
          rw [Finset.card_image_of_injective _ fun u u' h ↦ by cases b <;> cases h <;> rfl,
            Finset.card_univ, Fintype.card_fin]
        have hgood_c : goodS.card ≤ 5 := (Finset.card_union_le _ _).trans <| by
          have c1 : ({Lem1Core.g1 v, Lem1Core.g2 v} : Finset (Lem1Core n')).card ≤ 2 :=
            Finset.card_pair (by simp) |>.le
          have c2 : (Finset.univ.image fun a' : Fin 3 ↦
              if b then Lem1Core.c2 p j a' else .c1 p j a').card ≤ 3 :=
            Finset.card_image_le.trans (by simp)
          omega
        have hp := hprot _ hz
        have hp6 : pendN (.z p j) = 6 := he3_cnt (.z p j)
        have := hopp_c ▸ Finset.card_le_card hopp_sub
        have := (Finset.card_le_card hin_sub).trans hgood_c
        omega
      obtain ⟨a0, ha0⟩ := hopp_ex
      have hsub2 := hclq_pull (!b) p j a0 ha0
      have hopp : ∀ a' : Fin 3, (if !b then Lem1Core.c2 p j a' else .c1 p j a') ∈ Rf := fun a' ↦ by
        by_cases he : a' = a0
        · subst he; exact ha0
        · exact hsub2 (by rw [hmem_coreN, hcross3 _ _]; cases b <;> simp [Ne.symm he])
      cases b
      · exact ⟨hz, hsame, hopp⟩
      · exact ⟨hz, hopp, hsame⟩
    -- Propagate across an entire slot `p` (`0 ≤ j ≤ 2 n'`) and then to `(p + 1) % (2 n')`
    have hslot_all (p : Fin (2 * n')) (j0 : Fin m') (hj0 : .c1 p j0 0 ∈ Rf) :
        ∀ j : Fin m', .z p j ∈ Rf ∧ (∀ a, .c1 p j a ∈ Rf) ∧ (∀ a, .c2 p j a ∈ Rf) := by
      have hdown : ∀ d : ℕ, (h : d ≤ j0.1) → .c1 p ⟨j0.1 - d, by omega⟩ 0 ∈ Rf := by
        intro d; induction d with
        | zero => intro _; exact hj0
        | succ d ih =>
            intro hd
            have hcur := ih (by omega)
            exact hclq_pull false p ⟨j0.1 - d, by omega⟩ 0 hcur
              (by rw [hmem_coreN, hcross3 _ _]; dsimp; omega)
      have h0 : .c1 p ⟨0, by omega⟩ 0 ∈ Rf := by simpa using hdown j0.1 le_rfl
      have hup : ∀ r : ℕ, (hr : r < m') → .c1 p ⟨r, hr⟩ 0 ∈ Rf := by
        intro r; induction r with
        | zero => intro _; exact h0
        | succ r ih =>
            intro hr
            exact hclq_pull false p ⟨r, by omega⟩ 0 (ih (by omega))
              (by rw [hmem_coreN, hcross3 _ _]; dsimp; omega)
      exact fun j ↦ hboth_of_one false p j 0 (hup j.1 j.2)
    have hvTri_of_c1 (p0 : Fin (2 * n')) (j0 : Fin m') (hj0 : .c1 p0 j0 0 ∈ Rf) :
        vTri ⊆ Rf := by
      let jtop : Fin m' := ⟨2 * n', by omega⟩
      have hwalk : ∀ d : ℕ,
          .c1 ⟨(p0.1 + d) % (2 * n'), Nat.mod_lt _ (by omega)⟩ jtop 0 ∈ Rf := by
        intro d; induction d with
        | zero =>
            simpa [Nat.mod_eq_of_lt p0.2] using (hslot_all p0 j0 hj0 jtop).2.1 0
        | succ d ih =>
            let q : Fin (2 * n') := ⟨(p0.1 + d) % (2 * n'), Nat.mod_lt _ (by omega)⟩
            have hc2 : .c2 q jtop 0 ∈ Rf := (hslot_all q jtop ih jtop).2.2 0
            let qn : Fin (2 * n') := ⟨(p0.1 + (d + 1)) % (2 * n'), Nat.mod_lt _ (by omega)⟩
            have hqn : qn.1 = (q.1 + 1) % (2 * n') := by
              dsimp [qn, q]; rw [Nat.mod_add_mod, Nat.add_assoc]
            exact hclq_pull true q jtop 0 hc2
              (by rw [hmem_coreN, hcross3 _ _]; exact ⟨rfl, rfl, hqn⟩)
      have hall_p (p : Fin (2 * n')) : .c1 p jtop 0 ∈ Rf := by
        have h := hwalk (p.1 + 2 * n' - p0.1)
        have heq : (p0.1 + (p.1 + 2 * n' - p0.1)) % (2 * n') = p.1 := by
          rw [show p0.1 + (p.1 + 2 * n' - p0.1) = p.1 + 2 * n' by have := p0.2; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt p.2]
        convert h using 2; exact Fin.ext heq.symm
      intro w hw
      cases w with
      | g1 _ | g2 _ => exact Bool.noConfusion (Finset.mem_filter.mp hw).2
      | z p j => exact (hslot_all p jtop (hall_p p) j).1
      | c1 p j a => exact (hslot_all p jtop (hall_p p) j).2.1 a
      | c2 p j a => exact (hslot_all p jtop (hall_p p) j).2.2 a
    have hz_to_c1 (p : Fin (2 * n')) (j : Fin m') (hz : .z p j ∈ Rf) : .c1 p j 0 ∈ Rf := by
      have hex : (∃ a, .c1 p j a ∈ Rf) ∨ (∃ a, .c2 p j a ∈ Rf) := by
        by_contra hno; push Not at hno
        obtain ⟨v, hv⟩ := howner p
        have hin : (coreN (.z p j) ∩ Rf).card ≤ 2 := by
          have hsub : coreN (.z p j) ∩ Rf ⊆ {.g1 v, .g2 v} := fun w hw ↦ by
            obtain ⟨hN, hR⟩ := Finset.mem_inter.mp hw
            rw [hcoreN_z p j v hv] at hN
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, Finset.mem_univ, true_and] at hN ⊢
            rcases hN with (h | ⟨a, rfl⟩) | ⟨a, rfl⟩
            · exact h
            · exact (hno.1 a hR).elim
            · exact (hno.2 a hR).elim
          exact (Finset.card_le_card hsub).trans (Finset.card_pair (by simp)).le
        have hp := hprot _ hz
        have hp6 : pendN (.z p j) = 6 := he3_cnt (.z p j)
        omega
      rcases hex with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact (hboth_of_one false p j a ha).2.1 0
      · exact (hboth_of_one true p j a ha).2.1 0
    have hg_to_z (b : Bool) (v : Fin n')
        (hg : (if b then Lem1Core.g2 v else .g1 v) ∈ Rf) :
        ∃ w ∈ zOf v, w ∈ Rf := by
      by_contra hno; push Not at hno
      set x := if b then Lem1Core.g2 v else .g1 v
      have hdz : Disjoint (zOf v) Rf := Finset.disjoint_left.mpr hno
      have hout : 4 * n' + 2 ≤ (coreN x \ Rf).card :=
        hzOf_c v ▸ Finset.card_le_card fun w hw ↦
          Finset.mem_sdiff.mpr ⟨by rw [hcoreN_g b v]; exact Finset.mem_union_left _ hw, hno w hw⟩
      have hin : (coreN x ∩ Rf).card ≤ 2 * n' := by
        let gAll := (Finset.univ : Finset (Fin n')).image Lem1Core.g1 ∪
          Finset.univ.image Lem1Core.g2
        have hsub : coreN x ∩ Rf ⊆ gAll := fun w hw ↦ by
          obtain ⟨hN, hR⟩ := Finset.mem_inter.mp hw
          rw [hcoreN_g b v] at hN
          rcases Finset.mem_union.mp hN with hz | hg'
          · exact (hno w hz hR).elim
          · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hg') with h1 | h2
            · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1; simp [gAll]
            · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2; simp [gAll]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (by have c1 := Finset.card_image_le (f := Lem1Core.g1 (n := n')) (s := Finset.univ)
              have c2 := Finset.card_image_le (f := Lem1Core.g2 (n := n')) (s := Finset.univ)
              simp at c1 c2; omega))
      have hp := hprot x hg
      have hpc : pendN x = 4 * n' + 3 := by
        change cnt.getD (e3 x).1 0 = _; cases b <;> exact he3_cnt _
      omega
    -- Step 1 (`L2192–2207`): `vTri ⊆ Rf`
    have hvTri_sub : vTri ⊆ Rf := by
      obtain ⟨_, hw0⟩ := hDAf.1
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hw0
      cases x0 with
      | c1 p j a => exact hvTri_of_c1 p j ((hboth_of_one false p j a hx0).2.1 0)
      | c2 p j a => exact hvTri_of_c1 p j ((hboth_of_one true p j a hx0).2.1 0)
      | z p j => exact hvTri_of_c1 p j (hz_to_c1 p j hx0)
      | g1 v =>
          obtain ⟨w, hwz, hwR⟩ := hg_to_z false v hx0
          simp only [zOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwz
          rcases hwz with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact hvTri_of_c1 _ j (hz_to_c1 _ j hwR)
      | g2 v =>
          obtain ⟨w, hwz, hwR⟩ := hg_to_z true v hx0
          simp only [zOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwz
          rcases hwz with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact hvTri_of_c1 _ j (hz_to_c1 _ j hwR)
    -- Step 2 (`L2208`): for every `v : Fin n'`, `.g1 v ∈ Rf ∨ .g2 v ∈ Rf`
    have hor_g (v : Fin n') : .g1 v ∈ Rf ∨ .g2 v ∈ Rf := by
      by_contra hno; push Not at hno
      let j0 : Fin m' := ⟨0, by omega⟩
      have hz : .z (lp v) j0 ∈ Rf :=
        hvTri_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have hv_own : ∀ u, (lp v = lp u ∨ lp v = rp u) ↔ u = v := fun u ↦
        ⟨fun h ↦ h.elim (fun h1 ↦ Sum.inl.inj (@hinj (.inl u) (.inl v) h1.symm))
            (fun h2 ↦ by cases @hinj (.inl v) (.inr u) h2),
         fun h ↦ h ▸ .inl rfl⟩
      have hN := hcoreN_z (lp v) j0 v hv_own
      have hout : 2 ≤ (coreN (.z (lp v) j0) \ Rf).card :=
        Finset.card_pair (show Lem1Core.g1 v ≠ .g2 v by simp) ▸
          Finset.card_le_card fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;>
              exact Finset.mem_sdiff.mpr ⟨by rw [hN]; simp, by simp [hno]⟩
      have hin : (coreN (.z (lp v) j0) ∩ Rf).card ≤ 6 := by
        let clqs := Finset.univ.image (Lem1Core.c1 (lp v) j0) ∪
          Finset.univ.image (Lem1Core.c2 (lp v) j0)
        have hsub : coreN (.z (lp v) j0) ∩ Rf ⊆ clqs := fun w hw ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hw
          rw [hN] at h1
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with ((rfl | rfl) | hc1) | hc2
          · exact (hno.1 h2).elim
          · exact (hno.2 h2).elim
          · exact Finset.mem_union_left _ hc1
          · exact Finset.mem_union_right _ hc2
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (by have c1 := Finset.card_image_le (f := Lem1Core.c1 (lp v) j0) (s := Finset.univ)
              have c2 := Finset.card_image_le (f := Lem1Core.c2 (lp v) j0) (s := Finset.univ)
              simp only [Finset.card_univ, Fintype.card_fin] at c1 c2; omega))
      have hp := hprot _ hz
      have hp6 : pendN (.z (lp v) j0) = 6 := he3_cnt _
      omega
    -- Step 3 (`L2208–2210`): `S' = {v : .g1 v ∈ Rf ∧ .g2 v ∈ Rf}` has `|S'| ≤ k` and dominates `G`
    let S' : Finset (Fin n') := Finset.univ.filter fun v ↦ .g1 v ∈ Rf ∧ .g2 v ∈ Rf
    let pick1 (v : Fin n') : Lem1Core n' := if .g1 v ∈ Rf then .g1 v else .g2 v
    have hpick1_in (v : Fin n') : pick1 v ∈ Rf := by
      dsimp [pick1]; split_ifs with h
      · exact h
      · exact (hor_g v).resolve_left h
    have hS'_card : S'.card ≤ k := by
      let p1S := (Finset.univ : Finset (Fin n')).image pick1
      let p2S := S'.image Lem1Core.g2
      have hp1_c : p1S.card = n' := by
        rw [Finset.card_image_of_injective _ fun a b h ↦ by
          dsimp [pick1] at h; split_ifs at h <;> cases h <;> rfl,
          Finset.card_univ, Fintype.card_fin]
      have hp2_c : p2S.card = S'.card :=
        Finset.card_image_of_injective _ fun a b h ↦ by cases h; rfl
      have hd12 : Disjoint p1S p2S := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
        have hv1 : .g1 v ∈ Rf := (Finset.mem_filter.mp hv).2.1
        dsimp [pick1] at hu
        by_cases hu1 : .g1 u ∈ Rf
        · simp [hu1] at hu
        · simp only [hu1, ↓reduceIte, Lem1Core.g2.injEq] at hu; subst hu; exact hu1 hv1
      have hdT : Disjoint vTri (p1S ∪ p2S) := Finset.disjoint_left.mpr fun w hT hG ↦ by
        have hTw := (Finset.mem_filter.mp hT).2
        rcases Finset.mem_union.mp hG with h1 | h2
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
          dsimp [pick1] at hTw; split_ifs at hTw
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2; exact Bool.noConfusion hTw
      have hsub : vTri ∪ (p1S ∪ p2S) ⊆ Rf := fun w hw ↦ by
        simp only [Finset.mem_union] at hw
        rcases hw with hT | (h1 | h2)
        · exact hvTri_sub hT
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1; exact hpick1_in u
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hv).2.2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdT, Finset.card_union_of_disjoint hd12,
        hvTri_c, hp1_c, hp2_c] at hle; omega
    have hS'_dom (v : Fin n') : (closedN v ∩ S').Nonempty := by
      let b : Bool := !decide (Lem1Core.g1 v ∈ Rf)
      let x : Lem1Core n' := if b then .g2 v else .g1 v
      have hxR : x ∈ Rf := by
        dsimp only [x, b]
        by_cases h1 : Lem1Core.g1 v ∈ Rf
        · simp only [decide_eq_true h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h1
        · simp only [decide_eq_false h1, Bool.not_false, ↓reduceIte]
          exact (hor_g v).resolve_left h1
      let twins := (closedN v).image Lem1Core.g1 ∪ (closedN v).image Lem1Core.g2
      have htwins_c : twins.card = 2 * (closedN v).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2; cases he),
          Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl,
          Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl]; omega
      have htwins_in : (twins ∩ Rf).card = (closedN v).card + (closedN v ∩ S').card := by
        have hbij : twins ∩ Rf =
            (closedN v).image pick1 ∪ (closedN v ∩ S').image Lem1Core.g2 := by
          ext w
          simp only [twins, S', Finset.mem_inter, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨(⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩), hwR⟩
            · exact .inl ⟨u, hu, by simp [pick1, hwR]⟩
            · by_cases h1 : .g1 u ∈ Rf
              · exact .inr ⟨u, ⟨hu, h1, hwR⟩, rfl⟩
              · exact .inl ⟨u, hu, by simp [pick1, h1]⟩
          · rintro (⟨u, hu, rfl⟩ | ⟨u, ⟨hu, _, h2⟩, rfl⟩)
            · dsimp [pick1]; split_ifs with h1
              · exact ⟨.inl ⟨u, hu, rfl⟩, h1⟩
              · exact ⟨.inr ⟨u, hu, rfl⟩, (hor_g u).resolve_left h1⟩
            · exact ⟨.inr ⟨u, hu, rfl⟩, h2⟩
        have hd : Disjoint ((closedN v).image pick1) ((closedN v ∩ S').image Lem1Core.g2) :=
          Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp h2
            have h1' := (Finset.mem_filter.mp (Finset.mem_inter.mp hu').2).2.1
            dsimp [pick1] at hu
            by_cases h1u : .g1 u ∈ Rf
            · simp [h1u] at hu
            · simp only [h1u, ↓reduceIte, Lem1Core.g2.injEq] at hu; subst hu; exact h1u h1'
        rw [hbij, Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ fun u u' h ↦ by
            dsimp [pick1] at h; split_ifs at h <;> cases h <;> rfl,
          Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl]
      have hx_twins : x ∈ twins ∩ Rf := Finset.mem_inter.mpr
        ⟨by dsimp [x, twins]; cases b <;> simp [closedN], hxR⟩
      have hz_sub : zOf v ⊆ Rf := fun w hw ↦ hvTri_sub <| by
        simp only [zOf, Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hdz : Disjoint (zOf v) (twins.erase x) := Finset.disjoint_left.mpr fun w hz ht ↦ by
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase ht) with h1 | h2
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; simp [zOf] at hz
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; simp [zOf] at hz
      have her_in : (twins.erase x ∩ Rf).card = (twins ∩ Rf).card - 1 := by
        rw [Finset.erase_inter, Finset.card_erase_of_mem hx_twins]
      have her_out : (twins.erase x \ Rf).card = twins.card - (twins ∩ Rf).card := by
        have : twins.erase x \ Rf = twins \ Rf := Finset.erase_sdiff_comm twins Rf x |>.trans
          (Finset.erase_eq_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 hxR)
        rw [this]
        have htot := Finset.card_sdiff_add_card_inter twins Rf; omega
      have hp := hprot x hxR
      have hN : coreN x = zOf v ∪ twins.erase x := hcoreN_g b v
      rw [hN, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hz_sub,
        Finset.card_union_of_disjoint (hdz.mono_right Finset.inter_subset_left),
        Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hz_sub,
        Finset.empty_union, hzOf_c, her_in, her_out, htwins_c, htwins_in] at hp
      have hpc : pendN x = 4 * n' + 3 := by
        change cnt.getD (e3 x).1 0 = _; dsimp only [x]; cases b <;> exact he3_cnt _
      have hpos_cn : 1 ≤ (closedN v).card := Finset.one_le_card.mpr ⟨v, by simp [closedN]⟩
      exact Finset.card_pos.mp (by omega)
    refine ⟨S'.image castV, Finset.card_image_le.trans hS'_card, fun v ↦ ?_⟩
    let v' : Fin n' := ⟨v.1, v.2.trans_eq hlenN.symm⟩
    have hcv : castV v' = v := Fin.ext rfl
    obtain ⟨u', hu'⟩ := hS'_dom v'
    obtain ⟨huc, huS⟩ := Finset.mem_inter.mp hu'
    simp only [closedN, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at huc
    rcases huc with rfl | hadj
    · exact .inl (hcv ▸ Finset.mem_image_of_mem castV huS)
    · exact .inr ⟨castV u', Finset.mem_image_of_mem castV huS, hadj⟩
  · -- Forward direction (`L2182–2190`): `Rf = vTri ∪ V(G₂) ∪ {v₁ : v ∈ S}`
    rintro ⟨S, hScard, hSdom⟩
    let S' : Finset (Fin n') := Finset.univ.filter fun v ↦ castV v ∈ S
    let Rf : Finset (Lem1Core n') :=
      vTri ∪ Finset.univ.image Lem1Core.g2 ∪ S'.image Lem1Core.g1
    have hRf_card : Rf.card ≤ 7 * n * (4 * n + 2) + n + k := by
      have c1 := Finset.card_union_le (vTri ∪ Finset.univ.image Lem1Core.g2) (S'.image Lem1Core.g1)
      have c2 := Finset.card_union_le vTri (Finset.univ.image (Lem1Core.g2 (n := n')))
      have cg2 : (Finset.univ.image (Lem1Core.g2 (n := n'))).card ≤ n' :=
        Finset.card_image_le.trans (by simp)
      have cg1 : (S'.image Lem1Core.g1).card ≤ k := by
        refine Finset.card_image_le.trans ?_
        have hinjC : Function.Injective castV :=
          fun a b h ↦ Fin.ext (congrArg (Fin.val (n := D.chords.length)) h)
        rw [← Finset.card_image_of_injective S' hinjC]
        refine (Finset.card_le_card fun u hu ↦ ?_).trans hScard
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        exact (Finset.mem_filter.mp hv).2
      have h7 : vTri.card = 7 * n * (4 * n + 2) := by rw [hvTri_c]; dsimp only [n']; rw [hlenN]
      have cg2' : (Finset.univ.image (Lem1Core.g2 (n := n'))).card ≤ n := cg2.trans_eq hlenN
      dsimp only [Rf]; omega
    have hmem_Rf (w : Lem1Core n') :
        w ∈ Rf ↔ match w with | .g1 v => v ∈ S' | _ => True := by
      simp only [Rf, vTri, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases w with
      | g1 v =>
          simp only [isTri, Bool.false_eq_true, Lem1Core.g1.injEq, reduceCtorEq,
            exists_false, exists_eq_right, false_or]
      | g2 v => exact iff_true_intro (.inl (.inr ⟨v, rfl⟩))
      | z _ _ => exact iff_true_intro (.inl (.inl rfl))
      | c1 _ _ _ => exact iff_true_intro (.inl (.inl rfl))
      | c2 _ _ _ => exact iff_true_intro (.inl (.inl rfl))
    refine ⟨((Rf.image emb : Finset _) : Set _), ?_,
      by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans hRf_card,
      fun w hw ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        exact (hfb_iff (emb x)).mpr (e3 x).2⟩
    refine (PaperLib.SimpleGraph.isDefensiveAlliance_coe_iff_card_neighborFinset
      D4.toSimpleGraph (Rf.image emb)).mpr
      ⟨⟨emb (.g2 ⟨0, by omega⟩), Finset.mem_image_of_mem emb ((hmem_Rf _).mpr trivial)⟩,
        fun w hw ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    rw [hprot_iff]
    cases x with
    | c1 p j a =>
        have hsub : coreN (.c1 p j a) ⊆ Rf := fun y hy ↦ by
          rw [hmem_coreN, hcross3 _ _] at hy; cases y <;> simp only [hmem_Rf] at hy ⊢
        have hd : (coreN (.c1 p j a)).card = pendN (.c1 p j a) := hclique_deg false p j a
        rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.inter_eq_left.mpr hsub,
          Finset.card_empty, Nat.zero_add, hd]; omega
    | c2 p j a =>
        have hsub : coreN (.c2 p j a) ⊆ Rf := fun y hy ↦ by
          rw [hmem_coreN, hcross3 _ _] at hy; cases y <;> simp only [hmem_Rf] at hy ⊢
        have hd : (coreN (.c2 p j a)).card = pendN (.c2 p j a) := hclique_deg true p j a
        rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.inter_eq_left.mpr hsub,
          Finset.card_empty, Nat.zero_add, hd]; omega
    | z p j =>
        obtain ⟨v, hv⟩ := howner p
        have hN := hcoreN_z p j v hv
        let base7 : Finset (Lem1Core n') := {.g2 v} ∪
          Finset.univ.image (.c1 p j) ∪ Finset.univ.image (.c2 p j)
        have hb7_c : base7.card = 7 := by
          have hd1 : Disjoint ({Lem1Core.g2 v} : Finset _) (Finset.univ.image (.c1 p j)) := by simp
          have hd2 : Disjoint ({Lem1Core.g2 v} ∪ Finset.univ.image (.c1 p j))
              (Finset.univ.image (.c2 p j)) :=
            Finset.disjoint_left.mpr fun y h1 h2 ↦ by
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; simp at h1
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_singleton,
            Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl,
            Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl,
            Finset.card_univ, Fintype.card_fin]
        have hb7_in : base7 ⊆ coreN (.z p j) ∩ Rf := fun y hy ↦ Finset.mem_inter.mpr <| by
          simp only [base7, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and] at hy
          rcases hy with (rfl | ⟨a, rfl⟩) | ⟨a, rfl⟩ <;>
            exact ⟨by rw [hN]; simp, (hmem_Rf _).mpr trivial⟩
        have hout : (coreN (.z p j) \ Rf).card ≤ 1 :=
          (Finset.card_le_card (s := coreN (.z p j) \ Rf) (t := {.g1 v}) fun y hy ↦ by
            obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
            rw [hN] at h1
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, Finset.mem_univ, true_and] at h1 ⊢
            rcases h1 with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩
            · rfl
            all_goals exact (h2 ((hmem_Rf _).mpr trivial)).elim).trans (by simp)
        have hin := hb7_c ▸ Finset.card_le_card hb7_in
        have hp6 : pendN (.z p j) = 6 := he3_cnt (.z p j)
        omega
    | g2 v =>
        let g1All := (closedN v).image Lem1Core.g1
        let g2N := ((closedN v).erase v).image Lem1Core.g2
        have hN0 := hcoreN_g true v; simp only [↓reduceIte] at hN0
        have hN : coreN (.g2 v) = (zOf v ∪ g2N) ∪ g1All := by
          rw [hN0]; ext y
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, g1All, g2N, zOf,
            Finset.mem_univ, true_and]
          cases y <;> simp only [ne_eq, Lem1Core.g1.injEq, Lem1Core.g2.injEq, Lem1Core.z.injEq,
            reduceCtorEq, and_false, exists_eq_right, exists_false, or_false, false_or,
            not_false_eq_true, true_and, iff_self]
        have hzg_in : zOf v ∪ g2N ⊆ Rf := fun y hy ↦ by
          rcases Finset.mem_union.mp hy with hz | hg
          · simp only [zOf, Finset.mem_union, Finset.mem_image] at hz
            rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact (hmem_Rf _).mpr trivial
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hg; exact (hmem_Rf _).mpr trivial
        have hdz1 : Disjoint (zOf v) g2N := Finset.disjoint_left.mpr fun y hz hg ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hg
          simp only [zOf, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
            or_self] at hz
        have hdz2 : Disjoint (zOf v ∪ g2N) g1All := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
          simp only [zOf, g2N, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_self] at h1
        have hzg_c : (zOf v ∪ g2N).card = 4 * n' + 2 + ((closedN v).card - 1) := by
          rw [Finset.card_union_of_disjoint hdz1, hzOf_c,
            Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl,
            Finset.card_erase_of_mem (by simp [closedN])]
        have hg1_c : g1All.card = (closedN v).card :=
          Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl
        have hg1_pos : 1 ≤ (g1All ∩ Rf).card := by
          rcases hSdom (castV v) with hvs | ⟨u, huS, hadj⟩
          · exact Finset.one_le_card.mpr ⟨.g1 v, Finset.mem_inter.mpr
              ⟨Finset.mem_image_of_mem _ (by simp [closedN]),
               (hmem_Rf _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvs⟩)⟩⟩
          · let u' : Fin n' := ⟨u.1, u.2.trans_eq hlenN.symm⟩
            exact Finset.one_le_card.mpr ⟨.g1 u', Finset.mem_inter.mpr
              ⟨Finset.mem_image_of_mem _
                (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)),
               (hmem_Rf _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩)⟩⟩
        rw [hN, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hzg_in,
          Finset.card_union_of_disjoint (hdz2.mono_right Finset.inter_subset_left),
          Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hzg_in,
          Finset.empty_union, hzg_c]
        have htot := Finset.card_sdiff_add_card_inter g1All Rf
        have hpc : pendN (.g2 v) = 4 * n' + 3 := he3_cnt (.g2 v)
        have hpos_cn : 1 ≤ (closedN v).card := Finset.one_le_card.mpr ⟨v, by simp [closedN]⟩
        omega
    | g1 v =>
        let g1N := ((closedN v).erase v).image Lem1Core.g1
        let g2All := (closedN v).image Lem1Core.g2
        have hN0 := hcoreN_g false v; simp only [Bool.false_eq_true, ↓reduceIte] at hN0
        have hN : coreN (.g1 v) = (zOf v ∪ g2All) ∪ g1N := by
          rw [hN0]; ext y
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, g1N, g2All, zOf,
            Finset.mem_univ, true_and]
          cases y <;> simp only [ne_eq, Lem1Core.g1.injEq, Lem1Core.g2.injEq, Lem1Core.z.injEq,
            reduceCtorEq, and_false, exists_eq_right, exists_false, or_false, false_or,
            not_false_eq_true, true_and, iff_self]
        have hzg_in : zOf v ∪ g2All ⊆ Rf := fun y hy ↦ by
          rcases Finset.mem_union.mp hy with hz | hg
          · simp only [zOf, Finset.mem_union, Finset.mem_image] at hz
            rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact (hmem_Rf _).mpr trivial
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hg; exact (hmem_Rf _).mpr trivial
        have hdz1 : Disjoint (zOf v) g2All := Finset.disjoint_left.mpr fun y hz hg ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hg
          simp only [zOf, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
            or_self] at hz
        have hdz2 : Disjoint (zOf v ∪ g2All) g1N := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
          simp only [zOf, g2All, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_self] at h1
        have hzg_c : (zOf v ∪ g2All).card = 4 * n' + 2 + (closedN v).card := by
          rw [Finset.card_union_of_disjoint hdz1, hzOf_c,
            Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl]
        have hg1_c : g1N.card = (closedN v).card - 1 := by
          rw [Finset.card_image_of_injective _ fun u u' h ↦ by cases h; rfl,
            Finset.card_erase_of_mem (by simp [closedN])]
        rw [hN, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hzg_in,
          Finset.card_union_of_disjoint (hdz2.mono_right Finset.inter_subset_left),
          Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hzg_in,
          Finset.empty_union, hzg_c]
        have htot := Finset.card_sdiff_add_card_inter g1N Rf
        have hpc : pendN (.g1 v) = 4 * n' + 3 := he3_cnt (.g1 v)
        have hpos_cn : 1 ≤ (closedN v).card := Finset.one_le_card.mpr ⟨v, by simp [closedN]⟩
        omega

/-- Exact correctness of `chordDSToChordForbiddenDA`. -/
theorem chordDSToChordForbiddenDA_mem_iff (I : ChordDominatingSetInstance) :
    chordDSToChordForbiddenDA I ∈ ChordForbiddenDefensiveAlliance ↔ I ∈ ChordDominatingSet := by
  have hmem_ds (I : ChordDominatingSetInstance) :
      I ∈ ChordDominatingSet ↔ I.diagram.WellFormed ∧ I.bound ≤ I.diagram.chords.length ∧
        ∃ S : Finset (Fin I.diagram.chords.length), S.card ≤ I.bound ∧
          ∀ v : Fin I.diagram.chords.length,
            v ∈ S ∨ ∃ u ∈ S, I.diagram.toSimpleGraph.Adj v u := by
    rw [mem_chordDominatingSet_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨S, hdom, hle⟩ ↦ ⟨S, hle, fun v ↦ ?_⟩, fun ⟨S, hle, hdom⟩ ↦ ⟨S, ?_, hle⟩⟩
    · rcases SimpleGraph.isDominatingSet_iff.mp hdom v with hv | ⟨u, hu, hadj⟩
      · exact .inl (Finset.mem_coe.mp hv)
      · exact .inr ⟨u, Finset.mem_coe.mp hu, hadj⟩
    · refine SimpleGraph.isDominatingSet_iff.mpr fun v ↦ ?_
      rcases hdom v with hv | ⟨u, hu, hadj⟩
      · exact .inl (Finset.mem_coe.mpr hv)
      · exact .inr ⟨u, Finset.mem_coe.mpr hu, hadj⟩
  unfold chordDSToChordForbiddenDA
  by_cases h1 : (!I.diagram.isValidBool) = true
  · simp only [h1, ↓reduceIte, iff_false_intro chordForbiddenDANo_not_mem, false_iff, hmem_ds]
    have hnv : ¬ I.diagram.WellFormed := fun hv ↦ by
      have hok := (ChordDiagram.isValidBool_eq_true_iff _).mpr hv; simp [hok] at h1
    exact fun h ↦ hnv h.1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hval : I.diagram.WellFormed :=
      (ChordDiagram.isValidBool_eq_true_iff _).mp (by simpa [Bool.not_eq_true'] using h1)
    by_cases h2 : decide (I.diagram.chords.length < I.bound) = true
    · have hlt : I.diagram.chords.length < I.bound := of_decide_eq_true h2
      simp only [h2, ↓reduceIte, iff_false_intro chordForbiddenDANo_not_mem, false_iff, hmem_ds]
      rintro ⟨_, hle, _⟩; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hbd_le : I.bound ≤ I.diagram.chords.length := by simpa using h2
      by_cases h3 : decide (I.diagram.chords.length ≤ I.bound) = true
      · have hle : I.diagram.chords.length ≤ I.bound := of_decide_eq_true h3
        simp only [h3, ↓reduceIte, iff_true_intro chordForbiddenDAYes_mem, true_iff, hmem_ds,
          hval, hbd_le, true_and]
        exact ⟨Finset.univ, by simpa using hle, fun v ↦ .inl (Finset.mem_univ v)⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hbd_lt : I.bound < I.diagram.chords.length := by simpa using h3
        by_cases h4 : (I.bound == 0) = true
        · have hb0 : I.bound = 0 := beq_iff_eq.mp h4
          simp only [h4, ↓reduceIte, iff_false_intro chordForbiddenDANo_not_mem, false_iff, hmem_ds]
          rintro ⟨_, _, S, hSc, hdom⟩
          have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
          rcases hdom ⟨0, by omega⟩ with h | ⟨_, h, _⟩ <;> simp [hemp] at h
        · simp only [h4, Bool.false_eq_true, ↓reduceIte, hmem_ds, hval, hbd_le, true_and]
          have hb1 : 1 ≤ I.bound := by
            have : I.bound ≠ 0 := by simpa [beq_iff_eq] using h4
            omega
          exact lem1BuildInstance_mem_iff hval (by omega) I.bound

/-- `chordDSToChordForbiddenDA` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_chordDSToChordForbiddenDA :
    ComputableInPolyTime chordDSToChordForbiddenDA encChordDominatingSet encChordForbiddenDA := by
  have hD : ComputableInPolyTime ChordDominatingSetInstance.diagram
      encChordDominatingSet encChordDiagram := by fun_prop
  have hkB : ComputableInPolyTime ChordDominatingSetInstance.bound
      encChordDominatingSet encNat := by fun_prop
  have hN : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦ (normalizeChordDiagram I.diagram).chords)
      encChordDominatingSet (encList (encPair encNat encNat)) :=
    (encChordDiagram_chords_polyTime id').comp
      (computableInPolyTime_normalizeChordDiagram.comp hD)
  have hnU : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦ I.diagram.chords.length)
      encChordDominatingSet encUnary :=
    (length_list (encPair encNat encNat)).comp ((encChordDiagram_chords_polyTime id').comp hD)
  have hnB := unary_to_binary.comp hnU
  have hnNU : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦ (normalizeChordDiagram I.diagram).chords.length)
      encChordDominatingSet encUnary := (length_list (encPair encNat encNat)).comp hN
  have hnNB := unary_to_binary.comp hnNU
  have hD3 : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦
        (lem1Step3Diagram (normalizeChordDiagram I.diagram)).chords)
      encChordDominatingSet (encList (encPair encNat encNat)) := by
    have hg1 := mapWithInput hN
      (f := fun (I : ChordDominatingSetInstance) (c : ℕ × ℕ) ↦
        let n := (normalizeChordDiagram I.diagram).chords.length
        let W := 20 * (2 * n + 1) + 60
        (100 + (c.1 - 1) * W + 10 * (2 * n + 1) + 21,
         100 + (c.2 - 1) * W + 10 * (2 * n + 1) + 21))
      (by
        have hn1 := hnNB.comp (fst encChordDominatingSet (encPair encNat encNat))
        have hc := snd encChordDominatingSet (encPair encNat encNat)
        fun_prop)
    have hg2 := mapWithInput hN
      (f := fun (I : ChordDominatingSetInstance) (c : ℕ × ℕ) ↦
        let n := (normalizeChordDiagram I.diagram).chords.length
        let W := 20 * (2 * n + 1) + 60
        (100 + (c.1 - 1) * W + 10 * (2 * n + 1) + 22,
         100 + (c.2 - 1) * W + 10 * (2 * n + 1) + 22))
      (by
        have hn1 := hnNB.comp (fst encChordDominatingSet (encPair encNat encNat))
        have hc := snd encChordDominatingSet (encPair encNat encNat)
        fun_prop)
    have h2nR := range.comp (show ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦ 2 * (normalizeChordDiagram I.diagram).chords.length)
      encChordDominatingSet encUnary by fun_prop)
    have hmU : ComputableInPolyTime
        (fun I : ChordDominatingSetInstance ↦
          2 * (normalizeChordDiagram I.diagram).chords.length + 1)
        encChordDominatingSet encUnary := by fun_prop
    let encQ := encPair encChordDominatingSet encUnary
    let encR := encPair encQ encUnary
    let encS := encPair encR encUnary
    let encC := encPair encNat encNat
    have hmQ : ComputableInPolyTime (fun q : ChordDominatingSetInstance × ℕ ↦ List.range
        (2 * (normalizeChordDiagram q.1.diagram).chords.length + 1)) encQ (encList encUnary) :=
      range.comp (hmU.comp (fst encChordDominatingSet encUnary))
    have hzL : ComputableInPolyTime _ encChordDominatingSet (encList encC) :=
      flatMapWithInput h2nR
        (f := fun (I : ChordDominatingSetInstance) (p : ℕ) ↦
          let n := (normalizeChordDiagram I.diagram).chords.length
          let L := 100 + p * (20 * (2 * n + 1) + 60)
          (List.range (2 * n + 1)).map fun j ↦
            (L + 10 * (2 * n + 1 - j) + 4, L + 10 * (2 * n + 1) + 30 + 10 * (j + 1) - 4)) <|
        mapWithInput hmQ
          (f := fun (q : ChordDominatingSetInstance × ℕ) (j : ℕ) ↦
            let n := (normalizeChordDiagram q.1.diagram).chords.length
            let L := 100 + q.2 * (20 * (2 * n + 1) + 60)
            (L + 10 * (2 * n + 1 - j) + 4, L + 10 * (2 * n + 1) + 30 + 10 * (j + 1) - 4))
          (by
            have hn1 := unary_to_binary.comp
              (hnNU.comp ((fst encChordDominatingSet encUnary).comp (fst encQ encUnary)))
            have hp1 := unary_to_binary.comp
              ((snd encChordDominatingSet encUnary).comp (fst encQ encUnary))
            have hj1 := unary_to_binary.comp (snd encQ encUnary)
            fun_prop)
    have hr3Q : ComputableInPolyTime (fun _ : (ChordDominatingSetInstance × ℕ) × ℕ ↦ List.range 3)
        encR (encList encUnary) := const (List.range 3)
    have hc1L : ComputableInPolyTime _ encChordDominatingSet (encList encC) :=
      flatMapWithInput h2nR
        (f := fun (I : ChordDominatingSetInstance) (p : ℕ) ↦
          let n := (normalizeChordDiagram I.diagram).chords.length
          (List.range (2 * n + 1)).flatMap fun j ↦
            let al := 100 + p * (20 * (2 * n + 1) + 60) + 10 * (2 * n + 1 - j)
            (List.range 3).map fun a ↦ (al - 5 + a, al + 8 + a)) <|
        flatMapWithInput hmQ
          (f := fun (q : ChordDominatingSetInstance × ℕ) (j : ℕ) ↦
            let n := (normalizeChordDiagram q.1.diagram).chords.length
            let al := 100 + q.2 * (20 * (2 * n + 1) + 60) + 10 * (2 * n + 1 - j)
            (List.range 3).map fun a ↦ (al - 5 + a, al + 8 + a)) <|
          mapWithInput hr3Q
            (f := fun (r : (ChordDominatingSetInstance × ℕ) × ℕ) (a : ℕ) ↦
              let n := (normalizeChordDiagram r.1.1.diagram).chords.length
              let al := 100 + r.1.2 * (20 * (2 * n + 1) + 60) + 10 * (2 * n + 1 - r.2)
              (al - 5 + a, al + 8 + a))
            (by
              have hn1 := unary_to_binary.comp (hnNU.comp ((fst encChordDominatingSet encUnary).comp
                ((fst encQ encUnary).comp (fst encR encUnary))))
              have hp1 := unary_to_binary.comp ((snd encChordDominatingSet encUnary).comp
                ((fst encQ encUnary).comp (fst encR encUnary)))
              have hj1 := unary_to_binary.comp ((snd encQ encUnary).comp (fst encR encUnary))
              have ha1 := unary_to_binary.comp (snd encR encUnary)
              fun_prop)
    have hc2L : ComputableInPolyTime _ encChordDominatingSet (encList encC) :=
      flatMapWithInput h2nR
        (f := fun (I : ChordDominatingSetInstance) (p : ℕ) ↦
          let n := (normalizeChordDiagram I.diagram).chords.length
          let W := 20 * (2 * n + 1) + 60
          (List.range (2 * n + 1)).flatMap fun j ↦
            let be := 100 + p * W + 10 * (2 * n + 1) + 30 + 10 * (j + 1)
            (List.range 3).map fun a ↦
              if decide (j + 1 < 2 * n + 1) then (be - 10 + a, be + 3 + a)
              else if decide (p + 1 < 2 * n) then (be - 10 + a, 100 + (p + 1) * W + 8 + a)
              else (100 + 0 * W + 8 + a, be - 10 + a)) <|
        flatMapWithInput hmQ
          (f := fun (q : ChordDominatingSetInstance × ℕ) (j : ℕ) ↦
            let n := (normalizeChordDiagram q.1.diagram).chords.length
            let p := q.2
            let W := 20 * (2 * n + 1) + 60
            let be := 100 + p * W + 10 * (2 * n + 1) + 30 + 10 * (j + 1)
            (List.range 3).map fun a ↦
              if decide (j + 1 < 2 * n + 1) then (be - 10 + a, be + 3 + a)
              else if decide (p + 1 < 2 * n) then (be - 10 + a, 100 + (p + 1) * W + 8 + a)
              else (100 + 0 * W + 8 + a, be - 10 + a)) <|
          mapWithInput hr3Q
            (f := fun (r : (ChordDominatingSetInstance × ℕ) × ℕ) (a : ℕ) ↦
              let n := (normalizeChordDiagram r.1.1.diagram).chords.length
              let p := r.1.2
              let j := r.2
              let W := 20 * (2 * n + 1) + 60
              let be := 100 + p * W + 10 * (2 * n + 1) + 30 + 10 * (j + 1)
              if decide (j + 1 < 2 * n + 1) then (be - 10 + a, be + 3 + a)
              else if decide (p + 1 < 2 * n) then (be - 10 + a, 100 + (p + 1) * W + 8 + a)
              else (100 + 0 * W + 8 + a, be - 10 + a))
          (by
            have hnU1 := hnNU.comp ((fst encChordDominatingSet encUnary).comp
              ((fst encQ encUnary).comp (fst encR encUnary)))
            have hpU1 := (snd encChordDominatingSet encUnary).comp
              ((fst encQ encUnary).comp (fst encR encUnary))
            have hjU1 := (snd encQ encUnary).comp (fst encR encUnary)
            have hn1 := unary_to_binary.comp hnU1
            have hp1 := unary_to_binary.comp hpU1
            have hj1 := unary_to_binary.comp hjU1
            have ha1 := unary_to_binary.comp (snd encR encUnary)
            have hcnd1 : ComputableInPolyTime
                (fun s : ((ChordDominatingSetInstance × ℕ) × ℕ) × ℕ ↦
                  decide (s.1.2 + 1 < 2 * (normalizeChordDiagram s.1.1.1.diagram).chords.length +
                    1))
                encS encBool := by fun_prop
            have hcnd2 : ComputableInPolyTime
                (fun s : ((ChordDominatingSetInstance × ℕ) × ℕ) × ℕ ↦
                  decide (s.1.1.2 + 1 < 2 * (normalizeChordDiagram s.1.1.1.diagram).chords.length))
                encS encBool := by fun_prop
            exact ite' hcnd1 (by fun_prop) (ite' hcnd2 (by fun_prop) (by fun_prop)))
    convert listAppend' (listAppend' (listAppend' (listAppend' hg1 hg2) hzL) hc1L) hc2L using 1
    funext I; simp only [Function.comp_apply, decide_eq_true_eq]; rfl
  have hcnt : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦ lem1Step4Counts I.diagram.chords.length)
      encChordDominatingSet (encList encUnary) := by
    let encP := encPair encChordDominatingSet encUnary
    have hgC0 : ComputableInPolyTime _ encChordDominatingSet (encList encUnary) := mapWithInput
      (range.comp (show ComputableInPolyTime (fun I : ChordDominatingSetInstance ↦
        2 * I.diagram.chords.length) encChordDominatingSet encUnary by fun_prop))
      (f := fun (I : ChordDominatingSetInstance) (_ : ℕ) ↦ 4 * I.diagram.chords.length + 3)
      (by have := hnU.comp (fst encChordDominatingSet encUnary); fun_prop)
    have hgC : ComputableInPolyTime
        (fun I : ChordDominatingSetInstance ↦
          List.replicate (2 * I.diagram.chords.length) (4 * I.diagram.chords.length + 3))
        encChordDominatingSet (encList encUnary) := by
      convert hgC0 using 1; funext I; simp [List.map_const']
    have hzC0 : ComputableInPolyTime _ encChordDominatingSet (encList encUnary) := mapWithInput
      (range.comp (show ComputableInPolyTime (fun I : ChordDominatingSetInstance ↦
        2 * I.diagram.chords.length * (2 * I.diagram.chords.length + 1))
        encChordDominatingSet encUnary by fun_prop))
      (f := fun (_ : ChordDominatingSetInstance) (_ : ℕ) ↦ (6 : ℕ)) (const 6)
    have hzC : ComputableInPolyTime
        (fun I : ChordDominatingSetInstance ↦
          List.replicate (2 * I.diagram.chords.length * (2 * I.diagram.chords.length + 1)) 6)
        encChordDominatingSet (encList encUnary) := by
      convert hzC0 using 1; funext I; simp [List.map_const']
    have hcC : ComputableInPolyTime _ encChordDominatingSet (encList encUnary) := flatMapWithInput
      (range.comp (show ComputableInPolyTime (fun I : ChordDominatingSetInstance ↦
        2 * I.diagram.chords.length) encChordDominatingSet encUnary by fun_prop))
      (f := fun (I : ChordDominatingSetInstance) (_ : ℕ) ↦
        (List.range (2 * I.diagram.chords.length + 1)).flatMap fun j ↦
          List.replicate 3 (if j == 0 then 6 else 9)) <|
      flatMapWithInput
        (range.comp (show ComputableInPolyTime (fun p : ChordDominatingSetInstance × ℕ ↦
          2 * p.1.diagram.chords.length + 1) encP encUnary by
            have := hnU.comp (fst encChordDominatingSet encUnary); fun_prop))
        (f := fun (_ : ChordDominatingSetInstance × ℕ) (j : ℕ) ↦
          List.replicate 3 (if j == 0 then 6 else 9))
        (by
          have hj := snd encP encUnary
          have hd : ComputableInPolyTime
              (fun q : (ChordDominatingSetInstance × ℕ) × ℕ ↦ if q.2 == 0 then 6 else 9)
              (encPair encP encUnary) encUnary :=
            ite' (unary_beq hj (const 0)) (const 6) (const 9)
          exact cons' hd (cons' hd (cons' hd (const []))))
    exact listAppend' (listAppend' (listAppend' hgC hzC) hcC) hcC
  have hm3U : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦
        (lem1Step3Diagram (normalizeChordDiagram I.diagram)).chords.length)
      encChordDominatingSet encUnary := (length_list (encPair encNat encNat)).comp hD3
  have hD4 : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦
        (attachPendants (lem1Step3Diagram (normalizeChordDiagram I.diagram))
          (8 * I.diagram.chords.length + 24) (lem1Step4Counts I.diagram.chords.length)).chords)
      encChordDominatingSet (encList (encPair encNat encNat)) := by
    have hbase := mapWithInput hD3
      (f := fun (I : ChordDominatingSetInstance) (c : ℕ × ℕ) ↦
        let S := 8 * I.diagram.chords.length + 24
        (S * c.1, S * c.2))
      (by
        have hn1 := hnB.comp (fst encChordDominatingSet (encPair encNat encNat))
        have hc := snd encChordDominatingSet (encPair encNat encNat)
        fun_prop)
    have hpend : ComputableInPolyTime _ encChordDominatingSet (encList (encPair encNat encNat)) :=
      flatMapWithInput (range.comp hm3U)
        (f := fun (I : ChordDominatingSetInstance) (i : ℕ) ↦
          let S := 8 * I.diagram.chords.length + 24
          let l := ((lem1Step3Diagram (normalizeChordDiagram I.diagram)).chords.getD i (0, 0)).1
          (List.range ((lem1Step4Counts I.diagram.chords.length).getD i 0)).map fun t ↦
            (S * l - (t + 1), S * l + (t + 1))) <|
        mapWithInput
          (range.comp (listGetDWithInput (hcnt.comp (fst encChordDominatingSet encUnary))
            (snd encChordDominatingSet encUnary) 0))
          (f := fun (q : ChordDominatingSetInstance × ℕ) (t : ℕ) ↦
            let S := 8 * q.1.diagram.chords.length + 24
            let l := ((lem1Step3Diagram (normalizeChordDiagram q.1.diagram)).chords.getD
              q.2 (0, 0)).1
            (S * l - (t + 1), S * l + (t + 1)))
          (by
            let encP := encPair encChordDominatingSet encUnary
            have hI := (fst encChordDominatingSet encUnary).comp (fst encP encUnary)
            have hi := (snd encChordDominatingSet encUnary).comp (fst encP encUnary)
            have htB := unary_to_binary.comp (snd encP encUnary)
            have hn1 := hnB.comp hI
            have hl1 := (fst encNat encNat).comp (listGetDWithInput (hD3.comp hI) hi (0, 0))
            have hSl := binary_mul' (binary_add' (binary_mul' (const 8) hn1) (const 24)) hl1
            have ht1 := binary_add' htB (const 1)
            exact (binary_sub' hSl ht1).prod (binary_add' hSl ht1))
    exact listAppend' hbase hpend
  have hfb : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦
        let m3 := (lem1Step3Diagram (normalizeChordDiagram I.diagram)).chords.length
        let m4 := (attachPendants (lem1Step3Diagram (normalizeChordDiagram I.diagram))
          (8 * I.diagram.chords.length + 24)
          (lem1Step4Counts I.diagram.chords.length)).chords.length
        (List.range (m4 - m3)).map fun r ↦ m3 + r)
      encChordDominatingSet (encList encNat) := by
    have hm4U := (length_list (encPair encNat encNat)).comp hD4
    have hdiff := unary_sub' hm4U hm3U
    refine mapWithInput (range.comp hdiff)
      (f := fun (I : ChordDominatingSetInstance) (r : ℕ) ↦
        (lem1Step3Diagram (normalizeChordDiagram I.diagram)).chords.length + r) ?_
    have hm3' := unary_to_binary.comp (hm3U.comp (fst encChordDominatingSet encUnary))
    have hr := unary_to_binary.comp (snd encChordDominatingSet encUnary)
    exact binary_add' hm3' hr
  have hk' : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦
        let n := I.diagram.chords.length
        7 * n * (4 * n + 2) + n + I.bound)
      encChordDominatingSet encNat := by fun_prop
  have hbuild : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦ lem1BuildInstance I.diagram I.bound)
      encChordDominatingSet encChordForbiddenDA :=
    computableInPolyTime_chordForbiddenDAMk hD4 hfb hk'
  unfold chordDSToChordForbiddenDA
  have hc1 : ComputableInPolyTime (fun I : ChordDominatingSetInstance ↦ !I.diagram.isValidBool)
      encChordDominatingSet encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦ decide (I.diagram.chords.length < I.bound))
      encChordDominatingSet encBool := by fun_prop
  have hc3 : ComputableInPolyTime
      (fun I : ChordDominatingSetInstance ↦ decide (I.diagram.chords.length ≤ I.bound))
      encChordDominatingSet encBool := by fun_prop
  have hc4 : ComputableInPolyTime (fun I : ChordDominatingSetInstance ↦ I.bound == 0)
      encChordDominatingSet encBool := by fun_prop
  exact ite' hc1 (const chordForbiddenDANo) <| ite' hc2 (const chordForbiddenDANo) <|
    ite' hc3 (const chordForbiddenDAYes) <| ite' hc4 (const chordForbiddenDANo) hbuild

/-- Polynomial-time projection from `ChordForbiddenDAInstance` to `CircleForbiddenDAInstance`. -/
def chordToCircleForbiddenDA (I : ChordForbiddenDAInstance) : CircleForbiddenDAInstance :=
  if h : I.diagram.isValidBool = true then
    ⟨⟨I.diagram.toGraph, I.forbidden, I.k⟩,
      ((ChordDiagram.isValidBool_eq_true_iff _).mp h).isCircleGraph_induced⟩
  else
    ⟨⟨c4Graph, [], 1⟩, c4Graph_isCircle⟩

/-- Exact correctness of `chordToCircleForbiddenDA`. -/
theorem chordToCircleForbiddenDA_mem_iff (I : ChordForbiddenDAInstance) :
    chordToCircleForbiddenDA I ∈ CircleForbiddenDefensiveAlliance ↔
      I ∈ ChordForbiddenDefensiveAlliance := by
  change (chordToCircleForbiddenDA I).base ∈ ForbiddenDefensiveAlliance ↔
    I ∈ ChordForbiddenDefensiveAlliance
  rw [mem_chordForbiddenDA_iff]
  unfold chordToCircleForbiddenDA
  by_cases h : I.diagram.isValidBool = true
  · simp only [h, ↓reduceDIte, (ChordDiagram.isValidBool_eq_true_iff _).mp h, true_and]
    let e := I.diagram.inducedIso
    refine ⟨fun ⟨S, hDA, hle, hfb⟩ ↦
        ⟨e '' S, (e.isDefensiveAlliance_image_iff S).mpr hDA,
         (Set.ncard_image_of_injective S e.injective).le.trans hle, ?_⟩,
      fun ⟨T, hDA, hle, hfb⟩ ↦
        ⟨e.symm '' T, (e.symm.isDefensiveAlliance_image_iff T).mpr hDA,
         (Set.ncard_image_of_injective T e.symm.injective).le.trans hle, ?_⟩⟩
    · rintro _ ⟨u, hu, rfl⟩; exact hfb u hu
    · rintro _ ⟨i, hi, rfl⟩; exact hfb i hi
  · simp only [h, Bool.false_eq_true, ↓reduceDIte,
      show ¬ I.diagram.WellFormed from fun hv ↦ h ((ChordDiagram.isValidBool_eq_true_iff _).mpr hv),
      false_and, iff_false]
    rintro ⟨S, hDA, hle, _⟩
    exact daNoInstance_not_mem ⟨S, hDA, hle⟩

/-- `chordToCircleForbiddenDA` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_chordToCircleForbiddenDA :
    ComputableInPolyTime chordToCircleForbiddenDA encChordForbiddenDA encCircleForbiddenDA := by
  suffices hf : ComputableInPolyTime (fun I ↦ (chordToCircleForbiddenDA I).base)
      encChordForbiddenDA encForbiddenDA by
    rcases hf with ⟨tm, time, poly, hout⟩; exact ⟨tm, time, poly, hout⟩
  have heq : (fun I ↦ (chordToCircleForbiddenDA I).base) = fun I : ChordForbiddenDAInstance ↦
      if I.diagram.isValidBool then ⟨I.diagram.toGraph, I.forbidden, I.k⟩
      else ⟨c4Graph, [], 1⟩ := by
    funext I; unfold chordToCircleForbiddenDA
    by_cases h : I.diagram.isValidBool = true <;> simp [h]
  rw [heq]
  exact ite' (by fun_prop) (by fun_prop) (const _)

/-- **Lemma 1 (Explicit Chord Diagrams)** (`October2021DA.tex`, ``, L1244–1246):
`Defensive Alliance^F` on explicit chord diagrams is `NP`-hard. -/
theorem lemma1_chordForbiddenDA_npHard :
    NPHard encChordForbiddenDA ChordForbiddenDefensiveAlliance :=
  PaperLib.Computability.chordDominatingSet_npHard.trans
    ⟨chordDSToChordForbiddenDA, computableInPolyTime_chordDSToChordForbiddenDA,
     fun I ↦ (chordDSToChordForbiddenDA_mem_iff I).symm⟩

/-- **Lemma 1 (Explicit Chord Diagrams, `NP`-Completeness)** (`October2021DA.tex`,
``, L1244–1246): `Defensive Alliance^F` on explicit chord diagrams is
`NP`-complete. -/
theorem lemma1_chordForbiddenDA_npComplete :
    NPComplete encChordForbiddenDA ChordForbiddenDefensiveAlliance :=
  ⟨chordForbiddenDA_mem_NP, lemma1_chordForbiddenDA_npHard⟩

/-- **Lemma 1 (`NP`-Hardness)** (`October2021DA.tex`, ``, L1244–1246):
`Defensive Alliance^F` on circle graphs is `NP`-hard. -/
theorem lemma1_circleForbiddenDA_npHard :
    NPHard encCircleForbiddenDA CircleForbiddenDefensiveAlliance :=
  lemma1_chordForbiddenDA_npHard.trans
    ⟨chordToCircleForbiddenDA, computableInPolyTime_chordToCircleForbiddenDA,
     fun I ↦ (chordToCircleForbiddenDA_mem_iff I).symm⟩

/-- **Lemma 1** (`October2021DA.tex`, ``, L1244–1246):
**The `Defensive Alliance^F` problem on circle graphs is `NP`-complete.** -/
theorem lemma1_circleForbiddenDA_npComplete :
    NPComplete encCircleForbiddenDA CircleForbiddenDefensiveAlliance :=
  ⟨circleForbiddenDA_mem_NP, lemma1_circleForbiddenDA_npHard⟩

/-- **Corollary**: `Defensive Alliance^F` on general graphs (``) is `NP`-complete. -/
theorem forbiddenDefensiveAlliance_npComplete :
    NPComplete encForbiddenDA ForbiddenDefensiveAlliance :=
  ⟨forbiddenDA_mem_NP,
   lemma1_circleForbiddenDA_npHard.trans
     ⟨CircleForbiddenDAInstance.base, computableInPolyTime_circleForbiddenDABase,
      fun _ ↦ Iff.rfl⟩⟩

end Papers.arxiv_2111_05545
