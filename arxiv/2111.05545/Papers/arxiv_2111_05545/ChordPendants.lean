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

public import Papers.arxiv_2111_05545.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Section 5 (Part 1): Chord-Diagram Endpoint Normalization and Step-4 Pendant Attachment

Order-preserving normalization `normalizeChordDiagram` of valid chord diagrams onto endpoints
`{1, …, 2 n}` and scaled degree-`1` forbidden pendant-chord attachment `attachPendants` (Step 4 of
Lemma 1, `October2021DA.tex`, `L2176–2179`) for Gaikwad and Maity (`arXiv:2111.05545`).
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Order-preserving endpoint normalization onto `{1, …, 2 n}` -/

/-- Normalize every endpoint `x` of `D` to `1 + |{y ∈ D.endpoints : y < x}|` (`∈ {1, …, 2 |D|}`). -/
def normalizeChordDiagram (D : ChordDiagram) : ChordDiagram where
  chords := D.chords.map fun c ↦
    (1 + (D.endpoints.filter fun y ↦ decide (y < c.1)).length,
     1 + (D.endpoints.filter fun y ↦ decide (y < c.2)).length)

private lemma rank_lt_rank_of_mem {E : List ℕ} (hnd : E.Nodup) {a b : ℕ}
    (ha : a ∈ E) :
    (E.filter fun y ↦ decide (y < a)).length < (E.filter fun y ↦ decide (y < b)).length ↔
      a < b := by
  classical
  have hcard (x : ℕ) :
      (E.filter fun y ↦ decide (y < x)).length = (E.toFinset.filter (· < x)).card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext y; simp
  rw [hcard a, hcard b]
  constructor
  · intro hlt; by_contra hge
    have hsub : E.toFinset.filter (· < b) ⊆ E.toFinset.filter (· < a) := fun y hy ↦ by
      simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, by omega⟩
    exact not_le_of_gt hlt (Finset.card_le_card hsub)
  · intro hab
    refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.trans hab⟩
    · have := hsub (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hab⟩)
      simp at this

private lemma rank_lt_length_of_mem {E : List ℕ} (hnd : E.Nodup) {a : ℕ} (ha : a ∈ E) :
    (E.filter fun y ↦ decide (y < a)).length < E.length := by
  classical
  rw [← List.toFinset_card_of_nodup (hnd.filter _), ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [List.mem_toFinset, List.mem_filter] at hy ⊢; exact hy.1
  · have := hsub (List.mem_toFinset.mpr ha); simp at this

/-- A chord diagram with `q` chords has `2 q` endpoints. -/
lemma endpoints_length (D : ChordDiagram) :
    D.endpoints.length = 2 * D.chords.length := by
  suffices ∀ L : List (ℕ × ℕ), (L.flatMap fun c ↦ [c.1, c.2]).length = 2 * L.length from
    this D.chords
  intro L; induction L with
  | nil => rfl
  | cons _ tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega

private lemma endpoints_getElem (D : ChordDiagram) (i : Fin D.chords.length) :
    D.endpoints[2 * i.1]'(by rw [endpoints_length]; omega) = (D.chords[i.1]).1 ∧
    D.endpoints[2 * i.1 + 1]'(by rw [endpoints_length]; omega) = (D.chords[i.1]).2 := by
  suffices ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length)
      (h1 : 2 * k < (L.flatMap fun c ↦ [c.1, c.2]).length)
      (h2 : 2 * k + 1 < (L.flatMap fun c ↦ [c.1, c.2]).length),
      (L.flatMap fun c ↦ [c.1, c.2])[2 * k]'h1 = L[k].1 ∧
      (L.flatMap fun c ↦ [c.1, c.2])[2 * k + 1]'h2 = L[k].2 from this D.chords i.1 i.2 _ _
  intro L; induction L with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons hd tl ih =>
      intro k hk h1 h2; rcases k with _ | k
      · exact ⟨rfl, rfl⟩
      · have hk' : k < tl.length := Nat.lt_of_succ_lt_succ hk
        have h1' : 2 * k < (tl.flatMap fun c ↦ [c.1, c.2]).length := by
          rw [List.flatMap_cons, List.length_append] at h1; dsimp at h1; omega
        have h2' : 2 * k + 1 < (tl.flatMap fun c ↦ [c.1, c.2]).length := by
          rw [List.flatMap_cons, List.length_append] at h2; dsimp at h2; omega
        obtain ⟨ih1, ih2⟩ := ih k hk' h1' h2'
        refine ⟨?_, ?_⟩
        · change (hd.1 :: hd.2 :: tl.flatMap fun c ↦ [c.1, c.2])[2 * k + 1 + 1] = (tl[k]'hk').1
          simpa only [List.getElem_cons_succ] using ih1
        · change (hd.1 :: hd.2 :: tl.flatMap fun c ↦ [c.1, c.2])[2 * k + 1 + 1 + 1] = (tl[k]'hk').2
          simpa only [List.getElem_cons_succ] using ih2

private lemma endpoints_inj_of_nodup {D : ChordDiagram} (hnd : D.endpoints.Nodup)
    {a b : ℕ} (ha : a < D.endpoints.length) (hb : b < D.endpoints.length)
    (he : D.endpoints[a]'ha = D.endpoints[b]'hb) : a = b :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) he)

private lemma chord_endpoints_mem (D : ChordDiagram) (i : Fin D.chords.length) :
    (D.chords[i.1]).1 ∈ D.endpoints ∧ (D.chords[i.1]).2 ∈ D.endpoints := by
  have hc : D.chords[i.1] ∈ D.chords := List.getElem_mem i.2
  exact ⟨List.mem_flatMap.mpr ⟨_, hc, by simp⟩, List.mem_flatMap.mpr ⟨_, hc, by simp⟩⟩

/-- Properties of `normalizeChordDiagram D` for valid `D`: preserves validity, chord count, and
crossing graph, and places all endpoints bijectively in `{1, …, 2 |D|}`. -/
theorem normalizeChordDiagram_spec {D : ChordDiagram} (hD : D.WellFormed) :
    let N := normalizeChordDiagram D
    N.chords.length = D.chords.length ∧
    N.WellFormed ∧
    (∀ i : Fin N.chords.length,
      1 ≤ (N.chords[i.1]).1 ∧ (N.chords[i.1]).1 < (N.chords[i.1]).2 ∧
      (N.chords[i.1]).2 ≤ 2 * D.chords.length) ∧
    (∀ i j : Fin D.chords.length,
      chordsCross (N.chords[i.1]'(by simp [N, normalizeChordDiagram]))
        (N.chords[j.1]'(by simp [N, normalizeChordDiagram])) =
      chordsCross D.chords[i.1] D.chords[j.1]) := by
  obtain ⟨hlt, hnd⟩ := hD
  intro N
  have hlen : N.chords.length = D.chords.length := by simp [N, normalizeChordDiagram]
  have hord {a b : ℕ} (ha : a ∈ D.endpoints) :
      1 + (D.endpoints.filter fun y ↦ decide (y < a)).length <
        1 + (D.endpoints.filter fun y ↦ decide (y < b)).length ↔ a < b :=
    Nat.add_lt_add_iff_left.trans (rank_lt_rank_of_mem hnd ha)
  have heq_iff {a b : ℕ} (ha : a ∈ D.endpoints) (hb : b ∈ D.endpoints) :
      1 + (D.endpoints.filter fun y ↦ decide (y < a)).length =
        1 + (D.endpoints.filter fun y ↦ decide (y < b)).length → a = b := fun h ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · have := (hord ha).mpr hab; omega
    · rfl
    · have := (hord hb).mpr hba; omega
  have hget (i : Fin D.chords.length) :
      N.chords[i.1]'(by rw [hlen]; exact i.2) =
        (1 + (D.endpoints.filter fun y ↦ decide (y < (D.chords[i.1]).1)).length,
         1 + (D.endpoints.filter fun y ↦ decide (y < (D.chords[i.1]).2)).length) := by
    simp [N, normalizeChordDiagram]
  have hbounds (i : Fin N.chords.length) :
      1 ≤ (N.chords[i.1]).1 ∧ (N.chords[i.1]).1 < (N.chords[i.1]).2 ∧
      (N.chords[i.1]).2 ≤ 2 * D.chords.length := by
    let i' : Fin D.chords.length := ⟨i.1, hlen ▸ i.2⟩
    have ⟨hm1, hm2⟩ := chord_endpoints_mem D i'
    have h12 : (D.chords[i'.1]).1 < (D.chords[i'.1]).2 := hlt _ (List.getElem_mem i'.2)
    have hr2 := rank_lt_length_of_mem hnd hm2
    rw [endpoints_length] at hr2
    have hg := hget i'
    refine ⟨by rw [hg]; dsimp; omega, by rw [hg]; exact (hord hm1).mpr h12,
      by rw [hg]; dsimp; omega⟩
  have hval : N.WellFormed := by
    refine ChordDiagram.isValid_of_inj (fun i ↦ (hbounds i).2.1)
      (fun i j h ↦ ?_) (fun i j h ↦ ?_) (fun i j h ↦ ?_)
    · let i' : Fin D.chords.length := ⟨i.1, hlen ▸ i.2⟩
      let j' : Fin D.chords.length := ⟨j.1, hlen ▸ j.2⟩
      rw [hget i', hget j'] at h
      have he := heq_iff (chord_endpoints_mem D i').1 (chord_endpoints_mem D j').1 h
      rw [← (endpoints_getElem D i').1, ← (endpoints_getElem D j').1] at he
      have := endpoints_inj_of_nodup hnd _ _ he; dsimp [i', j'] at this; exact Fin.ext (by omega)
    · let i' : Fin D.chords.length := ⟨i.1, hlen ▸ i.2⟩
      let j' : Fin D.chords.length := ⟨j.1, hlen ▸ j.2⟩
      rw [hget i', hget j'] at h
      have he := heq_iff (chord_endpoints_mem D i').2 (chord_endpoints_mem D j').2 h
      rw [← (endpoints_getElem D i').2, ← (endpoints_getElem D j').2] at he
      have := endpoints_inj_of_nodup hnd _ _ he; dsimp [i', j'] at this; exact Fin.ext (by omega)
    · let i' : Fin D.chords.length := ⟨i.1, hlen ▸ i.2⟩
      let j' : Fin D.chords.length := ⟨j.1, hlen ▸ j.2⟩
      rw [hget i', hget j'] at h
      have he := heq_iff (chord_endpoints_mem D i').1 (chord_endpoints_mem D j').2 h
      rw [← (endpoints_getElem D i').1, ← (endpoints_getElem D j').2] at he
      have := endpoints_inj_of_nodup hnd _ _ he; dsimp [i', j'] at this; omega
  refine ⟨hlen, hval, hbounds, fun i j ↦ ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [chordsCross_eq_true_iff, hget i, hget j]
  have ⟨hi1, hi2⟩ := chord_endpoints_mem D i
  have ⟨hj1, hj2⟩ := chord_endpoints_mem D j
  simp only [hord hi1, hord hj1, hord hi2, hord hj2]

/-- `normalizeChordDiagram` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_normalizeChordDiagram :
    ComputableInPolyTime normalizeChordDiagram encChordDiagram encChordDiagram := by
  let encE := encPair encNat encNat
  let encDE := encPair encChordDiagram encE
  have hc := encChordDiagram_chords_polyTime id'
  have hends : ComputableInPolyTime ChordDiagram.endpoints encChordDiagram (encList encNat) := by
    change ComputableInPolyTime (fun D : ChordDiagram ↦ D.chords.flatMap fun c ↦ [c.1, c.2])
      encChordDiagram (encList encNat)
    exact flatMapWithInput (f := fun (_ : ChordDiagram) (c : ℕ × ℕ) ↦ [c.1, c.2]) hc
      (cons' ((fst encNat encNat).comp' (snd encChordDiagram encE))
        (cons' ((snd encNat encNat).comp' (snd encChordDiagram encE)) (const [])))
  have hends1 := hends.comp' (fst encChordDiagram encE)
  have hc1 := (fst encNat encNat).comp' (snd encChordDiagram encE)
  have hc2 := (snd encNat encNat).comp' (snd encChordDiagram encE)
  have hf1 := binary_add' (const 1) <| unary_to_binary.comp' <| (length_list encNat).comp' <|
    filterWithInput (test := fun (p : ChordDiagram × (ℕ × ℕ)) y ↦ decide (y < p.2.1)) hends1
      (binary_lt' (snd encDE encNat) (hc1.comp' (fst encDE encNat)))
  have hf2 := binary_add' (const 1) <| unary_to_binary.comp' <| (length_list encNat).comp' <|
    filterWithInput (test := fun (p : ChordDiagram × (ℕ × ℕ)) y ↦ decide (y < p.2.2)) hends1
      (binary_lt' (snd encDE encNat) (hc2.comp' (fst encDE encNat)))
  exact encChordDiagram_mk_polyTime <| mapWithInput
    (f := fun (D : ChordDiagram) (c : ℕ × ℕ) ↦
      (1 + (D.endpoints.filter fun y ↦ decide (y < c.1)).length,
       1 + (D.endpoints.filter fun y ↦ decide (y < c.2)).length)) hc (hf1.prod hf2)

/-! ### 2. Universal Step-4 pendant attachment on scaled valid chord diagrams -/

/-- Scale every endpoint of `D` by `S` and append `cnt i` nested degree-`1` pendant chords
`(S * l_i - (t + 1), S * l_i + (t + 1))` around the left endpoint `S * l_i` of each chord `i`. -/
@[expose] def attachPendants (D : ChordDiagram) (S : ℕ) (cnt : List ℕ) : ChordDiagram where
  chords :=
    (D.chords.map fun c ↦ (S * c.1, S * c.2)) ++
    ((List.range D.chords.length).flatMap fun i ↦
      let l := (D.chords.getD i (0, 0)).1
      (List.range (cnt.getD i 0)).map fun t ↦ (S * l - (t + 1), S * l + (t + 1)))

/-- Validity, crossing-graph adjacency, and polynomial-time specification of `attachPendants`. -/
lemma attachPendants_spec {D : ChordDiagram} (hD : D.WellFormed)
    (hpos : ∀ i : Fin D.chords.length, 1 ≤ (D.chords[i.1]).1)
    {S : ℕ} {cnt : List ℕ} (hS : ∀ i : Fin D.chords.length, 2 * cnt.getD i.1 0 + 4 ≤ S) :
    let D' := attachPendants D S cnt
    let m := D.chords.length
    have hm : m ≤ D'.chords.length := by
      simp only [D', m, attachPendants, List.length_append, List.length_map]; omega
    m ≤ D'.chords.length ∧
    D'.WellFormed ∧
    (∀ i j : Fin m,
      D'.toSimpleGraph.Adj ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
        ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ ↔ D.toSimpleGraph.Adj i j) ∧
    (∀ (k1 k2 : Fin D'.chords.length), m ≤ k1.1 → m ≤ k2.1 → ¬ D'.toSimpleGraph.Adj k1 k2) ∧
    (∀ i : Fin m,
      (Finset.univ.filter fun k : Fin D'.chords.length ↦
        m ≤ k.1 ∧ D'.toSimpleGraph.Adj ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ k).card =
          cnt.getD i.1 0) ∧
    (∀ k : Fin D'.chords.length, m ≤ k.1 →
      ∃ i : Fin m, ∀ j : Fin D'.chords.length,
        D'.toSimpleGraph.Adj k j ↔ j = ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) := by
  intro D' m hm_le
  let baseL := D.chords.map fun c ↦ (S * c.1, S * c.2)
  let pendL := (List.range m).flatMap fun i ↦
    let l := (D.chords.getD i (0, 0)).1
    (List.range (cnt.getD i 0)).map fun t ↦ (S * l - (t + 1), S * l + (t + 1))
  have hbase_len : baseL.length = m := List.length_map _
  have hD'_len : D'.chords.length = m + pendL.length := by
    change (baseL ++ pendL).length = _; rw [List.length_append, hbase_len]
  have hll (i j : Fin m) (h : (D.chords[i.1]).1 = (D.chords[j.1]).1) : i = j := by
    rw [← (endpoints_getElem D i).1, ← (endpoints_getElem D j).1] at h
    have := endpoints_inj_of_nodup hD.2 _ _ h; exact Fin.ext (by omega)
  have hrr (i j : Fin m) (h : (D.chords[i.1]).2 = (D.chords[j.1]).2) : i = j := by
    rw [← (endpoints_getElem D i).2, ← (endpoints_getElem D j).2] at h
    have := endpoints_inj_of_nodup hD.2 _ _ h; exact Fin.ext (by omega)
  have hlr (i j : Fin m) : (D.chords[i.1]).1 ≠ (D.chords[j.1]).2 := fun h ↦ by
    rw [← (endpoints_getElem D i).1, ← (endpoints_getElem D j).2] at h
    have := endpoints_inj_of_nodup hD.2 _ _ h; omega
  have hltD (i : Fin m) : (D.chords[i.1]).1 < (D.chords[i.1]).2 :=
    hD.1 _ (List.getElem_mem i.2)
  have hgetD_eq {i : ℕ} (hi : i < m) : D.chords.getD i (0, 0) = D.chords[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hpend_decode : ∀ (r : ℕ) (hr : r < pendL.length),
      ∃ (i : Fin m) (t : Fin (cnt.getD i.1 0)),
        pendL[r] = (S * (D.chords[i.1]).1 - (t.1 + 1), S * (D.chords[i.1]).1 + (t.1 + 1)) := by
    intro r hr
    obtain ⟨c, hc⟩ : ∃ c ∈ pendL, c = pendL[r] := ⟨pendL[r], List.getElem_mem hr, rfl⟩
    simp only [pendL, List.mem_flatMap, List.mem_range, List.mem_map] at hc
    obtain ⟨⟨i, hi, t, ht, rfl⟩, heq⟩ := hc
    rw [hgetD_eq hi] at heq; exact ⟨⟨i, hi⟩, ⟨t, ht⟩, heq.symm⟩
  have hgap {a b d1 d2 : ℕ} (hd1 : 2 * d1 + 2 ≤ S) (hd2 : 2 * d2 + 2 ≤ S)
      (hab : a < b) : S * a + d1 < S * b - d2 := by
    have : S * (a + 1) ≤ S * b := Nat.mul_le_mul_left S hab
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hpend_nodup : pendL.Nodup := by
    dsimp only [pendL]; rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ List.Nodup.map (fun _ _ he ↦ by have := (Prod.mk.inj he).2; omega)
      List.nodup_range, List.nodup_range.imp_of_mem fun {i j} hi hj hne ↦ ?_⟩
    rw [List.mem_range] at hi hj
    refine List.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
    simp only [List.mem_map, List.mem_range] at hc1 hc2
    obtain ⟨t1, ht1, rfl⟩ := hc1; obtain ⟨t2, ht2, he⟩ := hc2
    rw [hgetD_eq hi, hgetD_eq hj] at he
    have hneL : (D.chords[i]).1 ≠ (D.chords[j]).1 :=
      fun h ↦ hne (congrArg Fin.val (hll ⟨i, hi⟩ ⟨j, hj⟩ h))
    have hs1 : 2 * cnt.getD i 0 + 4 ≤ S := hS ⟨i, hi⟩
    have hs2 : 2 * cnt.getD j 0 + 4 ≤ S := hS ⟨j, hj⟩
    have he2 : S * (D.chords[i]).1 + (t1 + 1) = S * (D.chords[j]).1 + (t2 + 1) :=
      (Prod.mk.inj he).2.symm
    rcases lt_or_gt_of_ne hneL with hlt' | hgt'
    · have h0 := hgap (d1 := t1 + 1) (d2 := 0) (by omega) (by omega) hlt'
      omega
    · have h0 := hgap (d1 := t2 + 1) (d2 := 0) (by omega) (by omega) hgt'
      omega
  have hpend_inj {r1 r2 : ℕ} (h1 : r1 < pendL.length) (h2 : r2 < pendL.length)
      (he : pendL[r1]'h1 = pendL[r2]'h2) : r1 = r2 :=
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hpend_nodup)
      (a₁ := ⟨r1, h1⟩) (a₂ := ⟨r2, h2⟩) he)
  have hget_base (i : Fin m) :
      D'.chords[i.1]'(Nat.lt_of_lt_of_le i.2 hm_le) =
        (S * (D.chords[i.1]).1, S * (D.chords[i.1]).2) := by
    have hltb : i.1 < baseL.length := by rw [hbase_len]; exact i.2
    have hap : (baseL ++ pendL)[i.1]'(Nat.lt_of_lt_of_le i.2 hm_le) = baseL[i.1]'hltb :=
      List.getElem_append_left hltb
    exact hap.trans (by simp [baseL])
  have hget_pend (k : Fin D'.chords.length) (hk : m ≤ k.1) :
      D'.chords[k.1] = pendL[k.1 - m]'(by omega) := by
    change (baseL ++ pendL)[k.1] = _
    rw [List.getElem_append_right (by rw [hbase_len]; exact hk)]; simp [hbase_len]
  -- Crossing formula for pendant `(i, t)` vs base `j`
  have hcross_pb (i j : Fin m) (t : Fin (cnt.getD i.1 0)) :
      chordsCross (S * (D.chords[i.1]).1 - (t.1 + 1), S * (D.chords[i.1]).1 + (t.1 + 1))
        (S * (D.chords[j.1]).1, S * (D.chords[j.1]).2) = decide (i = j) := by
    have hsi := hS i; have hpi := hpos i; have ht := t.2
    have hposLi : t.1 + 1 < S * (D.chords[i.1]).1 := by
      have : S * 1 ≤ S * (D.chords[i.1]).1 := Nat.mul_le_mul_left S hpi; omega
    apply Bool.eq_iff_iff.mpr
    rw [chordsCross_eq_true_iff, decide_eq_true_eq]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]; left
      have hlr_gap : S * ((D.chords[i.1]).1 + 1) ≤ S * (D.chords[i.1]).2 :=
        Nat.mul_le_mul_left S (hltD i)
      rw [Nat.mul_add, Nat.mul_one] at hlr_gap
      exact ⟨by omega, by omega, by omega⟩
    · simp only [hij, iff_false]
      have hne1 : (D.chords[i.1]).1 ≠ (D.chords[j.1]).1 := fun h ↦ hij (hll i j h)
      have hne2 : (D.chords[i.1]).1 ≠ (D.chords[j.1]).2 := hlr i j
      have hlj := hltD j
      rcases lt_or_gt_of_ne hne1 with h1 | h1
      · have := hgap (d1 := t.1 + 1) (d2 := 0) (by omega) (by omega) h1
        have := Nat.mul_lt_mul_of_pos_left hlj (by omega : 0 < S); omega
      · rcases lt_or_gt_of_ne hne2 with h2 | h2
        · have := hgap (d1 := 0) (d2 := t.1 + 1) (by omega) (by omega) h1
          have := hgap (d1 := t.1 + 1) (d2 := 0) (by omega) (by omega) h2; omega
        · have := hgap (d1 := 0) (d2 := t.1 + 1) (by omega) (by omega) h2
          have := Nat.mul_lt_mul_of_pos_left hlj (by omega : 0 < S); omega
  have hcross_pp (i1 i2 : Fin m) (t1 : Fin (cnt.getD i1.1 0)) (t2 : Fin (cnt.getD i2.1 0)) :
      chordsCross (S * (D.chords[i1.1]).1 - (t1.1 + 1), S * (D.chords[i1.1]).1 + (t1.1 + 1))
        (S * (D.chords[i2.1]).1 - (t2.1 + 1), S * (D.chords[i2.1]).1 + (t2.1 + 1)) = false := by
    rw [Bool.eq_false_iff, ne_eq, chordsCross_eq_true_iff]
    have := hS i1; have := hS i2
    have : t1.1 + 1 < S * (D.chords[i1.1]).1 := by
      have := Nat.mul_le_mul_left S (hpos i1); omega
    have : t2.1 + 1 < S * (D.chords[i2.1]).1 := by
      have := Nat.mul_le_mul_left S (hpos i2); omega
    by_cases hij : i1 = i2
    · subst hij; omega
    · rcases lt_or_gt_of_ne (fun h ↦ hij (hll i1 i2 h)) with h | h
      · have := hgap (d1 := t1.1 + 1) (d2 := t2.1 + 1) (by omega) (by omega) h; omega
      · have := hgap (d1 := t2.1 + 1) (d2 := t1.1 + 1) (by omega) (by omega) h; omega
  have hp_eq {r1 r2 : ℕ} (hr1 : r1 < pendL.length) (hr2 : r2 < pendL.length)
      (he : (pendL[r1]).1 = (pendL[r2]).1 ∨ (pendL[r1]).2 = (pendL[r2]).2) : r1 = r2 := by
    obtain ⟨i1, t1, hp1⟩ := hpend_decode r1 hr1; obtain ⟨i2, t2, hp2⟩ := hpend_decode r2 hr2
    have heq_c : pendL[r1] = pendL[r2] := by
      rw [hp1, hp2] at he ⊢; dsimp at he; have := hS i1; have := hS i2
      have : t1.1 + 1 < S * (D.chords[i1.1]).1 := by have := Nat.mul_le_mul_left S (hpos i1); omega
      have hij : i1 = i2 := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h ↦ hne (hll i1 i2 h)) with h | h
        · have := hgap (d1 := t1.1 + 1) (d2 := t2.1 + 1) (by omega) (by omega) h; omega
        · have := hgap (d1 := t2.1 + 1) (d2 := t1.1 + 1) (by omega) (by omega) h; omega
      subst hij; have ht : t1.1 = t2.1 := by omega
      simp [ht]
    exact hpend_inj hr1 hr2 heq_c
  have hval : D'.WellFormed := by
    have hSpos (i : Fin m) : 0 < S := by have := hS i; omega
    have hnot_mult (i : Fin m) (t : Fin (cnt.getD i.1 0)) (q : ℕ) :
        S * (D.chords[i.1]).1 - (t.1 + 1) ≠ S * q ∧
        S * (D.chords[i.1]).1 + (t.1 + 1) ≠ S * q := by
      have := hS i; have := t.2
      constructor <;> intro he <;> have hmod := congrArg (· % S) he
      · have hrew : S * (D.chords[i.1]).1 - (t.1 + 1) =
            S * ((D.chords[i.1]).1 - 1) + (S - (t.1 + 1)) := by
          have h1 : (D.chords[i.1]).1 = ((D.chords[i.1]).1 - 1) + 1 := by have := hpos i; omega
          conv_lhs => rw [h1, Nat.mul_add, Nat.mul_one]
          omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_mod_right] at hmod; omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_mod_right] at hmod; omega
    refine ChordDiagram.isValid_of_inj
      (fun a ↦ by
        by_cases ha : a.1 < m
        · rw [hget_base ⟨a.1, ha⟩]; exact Nat.mul_lt_mul_of_pos_left (hltD ⟨a.1, ha⟩) (hSpos ⟨a.1,
          ha⟩)
        · rw [hget_pend a (by omega)]
          obtain ⟨_, _, he⟩ := hpend_decode (a.1 - m) (by omega); rw [he]; dsimp; omega)
      (fun a b he ↦ by
        by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
        · rw [hget_base ⟨a.1, ha⟩, hget_base ⟨b.1, hb⟩] at he
          have h' := hll ⟨a.1, ha⟩ ⟨b.1, hb⟩ (Nat.eq_of_mul_eq_mul_left (hSpos ⟨a.1, ha⟩) he)
          exact Fin.ext (congrArg (Fin.val (n := m)) h')
        · rw [hget_base ⟨a.1, ha⟩, hget_pend b (by omega)] at he
          obtain ⟨i, t, hp⟩ := hpend_decode (b.1 - m) (by omega)
          rw [hp] at he; exact ((hnot_mult i t _).1 he.symm).elim
        · rw [hget_pend a (by omega), hget_base ⟨b.1, hb⟩] at he
          obtain ⟨i, t, hp⟩ := hpend_decode (a.1 - m) (by omega)
          rw [hp] at he; exact ((hnot_mult i t _).1 he).elim
        · rw [hget_pend a (by omega), hget_pend b (by omega)] at he
          have := hp_eq (r1 := a.1 - m) (r2 := b.1 - m) (by omega) (by omega) (.inl he)
          exact Fin.ext (by omega))
      (fun a b he ↦ by
        by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
        · rw [hget_base ⟨a.1, ha⟩, hget_base ⟨b.1, hb⟩] at he
          have h' := hrr ⟨a.1, ha⟩ ⟨b.1, hb⟩ (Nat.eq_of_mul_eq_mul_left (hSpos ⟨a.1, ha⟩) he)
          exact Fin.ext (congrArg (Fin.val (n := m)) h')
        · rw [hget_base ⟨a.1, ha⟩, hget_pend b (by omega)] at he
          obtain ⟨i, t, hp⟩ := hpend_decode (b.1 - m) (by omega)
          rw [hp] at he; exact ((hnot_mult i t _).2 he.symm).elim
        · rw [hget_pend a (by omega), hget_base ⟨b.1, hb⟩] at he
          obtain ⟨i, t, hp⟩ := hpend_decode (a.1 - m) (by omega)
          rw [hp] at he; exact ((hnot_mult i t _).2 he).elim
        · rw [hget_pend a (by omega), hget_pend b (by omega)] at he
          have := hp_eq (r1 := a.1 - m) (r2 := b.1 - m) (by omega) (by omega) (.inr he)
          exact Fin.ext (by omega))
      (fun a b he ↦ by
        by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
        · rw [hget_base ⟨a.1, ha⟩, hget_base ⟨b.1, hb⟩] at he
          exact hlr ⟨a.1, ha⟩ ⟨b.1, hb⟩ (Nat.eq_of_mul_eq_mul_left (hSpos ⟨a.1, ha⟩) he)
        · rw [hget_base ⟨a.1, ha⟩, hget_pend b (by omega)] at he
          obtain ⟨i, t, hp⟩ := hpend_decode (b.1 - m) (by omega)
          rw [hp] at he; exact (hnot_mult i t _).2 he.symm
        · rw [hget_pend a (by omega), hget_base ⟨b.1, hb⟩] at he
          obtain ⟨i, t, hp⟩ := hpend_decode (a.1 - m) (by omega)
          rw [hp] at he; exact (hnot_mult i t _).1 he
        · rw [hget_pend a (by omega), hget_pend b (by omega)] at he
          obtain ⟨i1, t1, hp1⟩ := hpend_decode (a.1 - m) (by omega)
          obtain ⟨i2, t2, hp2⟩ := hpend_decode (b.1 - m) (by omega)
          rw [hp1, hp2] at he; dsimp at he; have := hS i1; have := hS i2
          by_cases hij : i1 = i2
          · subst hij; omega
          · rcases lt_or_gt_of_ne (fun h ↦ hij (hll i1 i2 h)) with h | h
            · have := hgap (d1 := 0) (d2 := 0) (by omega) (by omega) h; omega
            · have := hgap (d1 := t2.1 + 1) (d2 := t1.1 + 1) (by omega) (by omega) h; omega)
  refine ⟨hm_le, hval, fun i j ↦ ?_, fun k1 k2 hk1 hk2 ↦ ?_, fun i ↦ ?_, fun k hk ↦ ?_⟩
  · change chordsCross D'.chords[i.1] D'.chords[j.1] = true ↔
      chordsCross D.chords[i.1] D.chords[j.1] = true
    rw [hget_base i, hget_base j, chordsCross_eq_true_iff, chordsCross_eq_true_iff]
    have h0 : 0 < S := by have := hS i; omega
    simp [Nat.mul_lt_mul_left h0]
  · change ¬ (chordsCross D'.chords[k1.1] D'.chords[k2.1] = true)
    rw [hget_pend k1 hk1, hget_pend k2 hk2]
    obtain ⟨i1, t1, hp1⟩ := hpend_decode (k1.1 - m) (by omega)
    obtain ⟨i2, t2, hp2⟩ := hpend_decode (k2.1 - m) (by omega)
    rw [hp1, hp2, hcross_pp]; simp
  · -- Exact pendant count `cnt.getD i.1 0` via chord bijection
    classical
    let F := Finset.univ.filter fun k : Fin D'.chords.length ↦
      m ≤ k.1 ∧ D'.toSimpleGraph.Adj ⟨i.1, by omega⟩ k
    let target : Finset (ℕ × ℕ) := (Finset.range (cnt.getD i.1 0)).image fun t ↦
      (S * (D.chords[i.1]).1 - (t + 1), S * (D.chords[i.1]).1 + (t + 1))
    have ht_card : target.card = cnt.getD i.1 0 := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by have := (Prod.mk.inj h).2; omega,
        Finset.card_range]
    rw [← ht_card]
    refine Finset.card_bij (fun (k : Fin D'.chords.length) _ ↦ D'.chords[k.1])
      (fun k hk ↦ ?_) (fun a ha b hb he ↦ ?_) (fun c hc ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hadj : chordsCross D'.chords[k.1] D'.chords[i.1] = true := by
        rw [chordsCross_comm]; exact hk.2
      rw [hget_pend k hk.1, hget_base i] at hadj; rw [hget_pend k hk.1]
      obtain ⟨i', t, hp⟩ := hpend_decode (k.1 - m) (by omega)
      rw [hp, hcross_pb i' i t, decide_eq_true_eq] at hadj; subst hadj
      rw [hp]; exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr t.2, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [hget_pend a ha.1, hget_pend b hb.1] at he
      have := hpend_inj (by omega) (by omega) he; exact Fin.ext (by omega)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
      rw [Finset.mem_range] at ht
      have hmemP : (S * (D.chords[i.1]).1 - (t + 1), S * (D.chords[i.1]).1 + (t + 1)) ∈ pendL :=
        List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2, List.mem_map.mpr
          ⟨t, List.mem_range.mpr ht, by rw [hgetD_eq i.2]⟩⟩
      obtain ⟨r, hr, hgetr⟩ := List.getElem_of_mem hmemP
      have hk_lt : m + r < D'.chords.length := by rw [hD'_len]; exact Nat.add_lt_add_left hr m
      have hgk : D'.chords[m + r]'hk_lt =
          (S * (D.chords[i.1]).1 - (t + 1), S * (D.chords[i.1]).1 + (t + 1)) := by
        have hp : D'.chords[m + r]'hk_lt = pendL[m + r - m]'(by omega) :=
          hget_pend ⟨m + r, hk_lt⟩ (Nat.le_add_right m r)
        have hsub : m + r - m = r := Nat.add_sub_cancel_left m r
        have hp' : pendL[m + r - m]'(by omega) = pendL[r]'hr := by simp only [hsub]
        exact hp.trans (hp'.trans hgetr)
      refine ⟨⟨m + r, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right m r, ?_⟩,
        hgk⟩
      have hcc : chordsCross (D'.chords[m + r]'hk_lt)
          (D'.chords[i.1]'(Nat.lt_of_lt_of_le i.2 hm_le)) = true := by
        rw [hgk, hget_base i, hcross_pb i i ⟨t, ht⟩]; exact decide_eq_true rfl
      exact (chordsCross_comm _ _).trans hcc
  · have hkm : k.1 - m < pendL.length := by have := k.2; omega
    obtain ⟨i, t, hp⟩ := hpend_decode (k.1 - m) hkm
    refine ⟨i, fun j ↦ ?_⟩
    have hkj : D'.toSimpleGraph.Adj k j ↔ chordsCross (D'.chords[k.1]'k.2) (D'.chords[j.1]'j.2) =
        true := Iff.rfl
    rw [hkj, hget_pend k hk, hp]
    by_cases hj : j.1 < m
    · rw [hget_base ⟨j.1, hj⟩, hcross_pb i ⟨j.1, hj⟩ t, decide_eq_true_eq]
      exact ⟨fun h ↦ Fin.ext (congrArg (Fin.val (n := m)) h).symm,
        fun h ↦ Fin.ext (congrArg (Fin.val (n := D'.chords.length)) h).symm⟩
    · have hjm : m ≤ j.1 := Nat.le_of_not_lt hj
      have hjlen : j.1 - m < pendL.length := by have := j.2; omega
      rw [hget_pend j hjm]
      obtain ⟨i2, t2, hp2⟩ := hpend_decode (j.1 - m) hjlen
      rw [hp2, hcross_pp]; simp only [Bool.false_eq_true, false_iff]
      intro he; exact hj (by rw [he]; exact i.2)


end Papers.arxiv_2111_05545
