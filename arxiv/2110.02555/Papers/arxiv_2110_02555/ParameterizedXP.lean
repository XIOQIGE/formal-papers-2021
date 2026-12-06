module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2110_02555.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.Doubling
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
public import Papers.arxiv_2110_02555.ForcedEdges
import Papers.arxiv_2110_02555.PolyTimeOps

/-!
# Slicewise Polynomial-Time (`XP`) Algorithm for FC-SRI (Section 4.1, Theorem 8)

Formalization of Theorem 8 of `arXiv:2110.02555` (`main.tex:838-846`): `FC-DEC-SRI` lies in `XP`
parameterized by the target number of first choices `k`, via exhaustive search over `k`-subsets of
agents invoking the polynomial-time forced-edge SRI solver `solveForcedEdges`, with explicit
`O(n^{k+2})` operation count bound `Nat.choose n k * n ^ 2 ≤ n ^ (k + 2)`.

## Main definitions

* `fcSearchBits`, `fcCandAgents`, `fcForcedEdges`, `fcCheckCand`, `fcForcedSearch`.

## Main results

* `FCDecSRI_mem_XP`, `fcForcedSearch_calls_bound`.
-/

public section

namespace Papers.arxiv_2110_02555

open Cslib Cslib.Complexity Turing.MultiTapeTM SRIInstance

private theorem poly_congr_xp {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem firstChoiceCount_le_numAgents_xp (I : SRIInstance) (M : SRIMatching) :
    I.firstChoiceCount M ≤ I.numAgents := by
  unfold firstChoiceCount countRank
  exact (List.countP_le_length).trans (by simp)

/-! ### Theorem 8: `FC-DEC-SRI ∈ XP` parameterized by `k` (`main.tex:838-846`) -/

/-- Number of bits needed to encode a candidate `min n k`-tuple of agents from `{0, …, n - 1}`. -/
@[expose] def fcSearchBits (I : SRIInstance) (k : ℕ) : ℕ :=
  min I.numAgents k * I.numAgents.size

/-- Unpacks a bit-packed integer `r` into a list of `k'` candidate agent indices in
`{0, …, n - 1}`. -/
@[expose] def fcCandAgents (n k' r : ℕ) : List ℕ :=
  (BitString.listRows k' n.size (BitString.lowBits (k' * n.size) r)).map
    (BitString.boundedBinaryValue n)

/-- Builds the deduplicated forced-edge list `F` enforcing that every agent `u ∈ U` receives its
first choice in `I`, deduplicating mutual first choices `{u, v} ⊆ U` by keeping the pair with
`u < v`. -/
@[expose] def fcForcedEdges (I : SRIInstance) (U : List ℕ) : List (ℕ × ℕ) :=
  (U.filter fun u =>
    let v := (I.prefList u).getD 0 0
    !(decide (v ∈ U) && decide ((I.prefList v).getD 0 0 = u) && decide (v < u))).map
    fun u => (u, (I.prefList u).getD 0 0)

/-- Checks whether candidate tuple `r` encodes `k` distinct agents in `I` whose first-choice edges
can be extended to a stable matching of `I` via `solveForcedEdges`. -/
@[expose] def fcCheckCand (I : SRIInstance) (k r : ℕ) : Bool :=
  let n := I.numAgents
  let k' := min n k
  let U := fcCandAgents n k' r
  isWellFormedBool I &&
    decide (k' = k) &&
    (List.range k').all (fun i =>
      (List.range k').all fun j =>
        decide (i = j) || decide (U.getD i 0 ≠ U.getD j 0)) &&
    U.all (fun u => decide (u < n) && decide (0 < (I.prefList u).length)) &&
    (solveForcedEdges I (fcForcedEdges I U)).isSome

/-- Exhaustive forced-edge search over the first `bound` packed `k`-tuples of agents. -/
@[expose] def fcForcedSearch (I : SRIInstance) (k bound : ℕ) : Bool :=
  (List.range bound).any fun r => fcCheckCand I k r

private theorem fcForcedSearch_eq_true_iff (I : SRIInstance) (k : ℕ) :
    fcForcedSearch I k (2 ^ fcSearchBits I k) = true ↔ (I, k) ∈ FCDecSRI := by
  simp only [fcForcedSearch, List.any_eq_true, List.mem_range, fcCheckCand, Bool.and_eq_true,
    decide_eq_true_eq, isWellFormedBool_eq_true_iff, FCDecSRI, Set.mem_ofPred_eq]
  set n := I.numAgents
  set k' := min n k
  constructor
  · rintro ⟨r, _, ⟨⟨⟨hwf, hk'⟩, hnod_b⟩, hall_u⟩, hsol⟩
    set U := fcCandAgents n k' r
    have hU_len : U.length = k' := by simp [U, fcCandAgents]
    have hU_nodup : U.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      have hi' : i ∈ List.range k' := List.mem_range.mpr (by omega)
      have hj' : j ∈ List.range k' := List.mem_range.mpr (by omega)
      have hbij := List.all_eq_true.mp (List.all_eq_true.mp hnod_b i hi') j hj'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbij
      rcases hbij with h1 | h2
      · exact Fin.ext h1
      · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h2
        exact absurd hEq h2
    obtain ⟨M, hM_eq⟩ := Option.isSome_iff_exists.mp hsol
    obtain ⟨hM_stab, hM_F⟩ := solveForcedEdges_sound hwf hM_eq
    refine ⟨hwf, M, hM_stab, ?_⟩
    have hU_fc : ∀ u ∈ U, u < n ∧
        (match M.ofPartner u with | some b => decide (I.rank u b = 1) | none => false) = true := by
      intro u hu
      have hu_ok := List.all_eq_true.mp hall_u u hu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_ok
      obtain ⟨hu_lt, hpl_pos⟩ := hu_ok
      set v := (I.prefList u).getD 0 0
      have hv_eq : (I.prefList u)[0]'hpl_pos = v := (List.getD_eq_getElem _ _ hpl_pos).symm
      have hMu : M.ofPartner u = some v := by
        by_cases hdrop : v ∈ U ∧ (I.prefList v).getD 0 0 = u ∧ v < u
        · have hv_in : (v, u) ∈ fcForcedEdges I U := by
            unfold fcForcedEdges
            rw [List.mem_map]
            refine ⟨v, List.mem_filter.mpr ⟨hdrop.1, ?_⟩, by rw [hdrop.2.1]⟩
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not]
            right; rw [hdrop.2.1]; exact Nat.not_lt.mpr hdrop.2.2.le
          exact hM_stab.1.symm (hM_F (v, u) hv_in)
        · have hu_in : (u, v) ∈ fcForcedEdges I U := by
            unfold fcForcedEdges
            rw [List.mem_map]
            refine ⟨u, List.mem_filter.mpr ⟨hu, ?_⟩, rfl⟩
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases h1 : v ∈ U
            · by_cases h2 : (I.prefList v).getD 0 0 = u
              · right; intro h3; exact hdrop ⟨h1, h2, h3⟩
              · left; right; exact h2
            · left; left; exact h1
          exact hM_F (u, v) hu_in
      refine ⟨hu_lt, ?_⟩
      rw [hMu]; dsimp only; rw [decide_eq_true_eq]
      unfold rank
      have hv_mem : v ∈ I.prefList u := hv_eq ▸ List.getElem_mem hpl_pos
      simp only [hv_mem, ↓reduceIte]
      have hnod_p := hwf.1 u hu_lt
      have hidx : (I.prefList u).idxOf v = 0 := by
        rw [← hv_eq]; exact List.Nodup.idxOf_getElem hnod_p 0 hpl_pos
      omega
    have hcard_le : U.toFinset.card ≤ I.firstChoiceCount M := by
      unfold firstChoiceCount countRank
      have hnd_r : (List.range n).Nodup := List.nodup_range
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd_r.filter _)]
      refine Finset.card_le_card fun u hu => ?_
      rw [List.mem_toFinset] at hu
      obtain ⟨hu_lt, hu_fc⟩ := hU_fc u hu
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨hu_lt, hu_fc⟩
    rw [List.toFinset_card_of_nodup hU_nodup, hU_len, hk'] at hcard_le
    exact hcard_le
  · rintro ⟨hwf, M, hM_stab, hfc⟩
    have hkn : k ≤ n := le_trans hfc (firstChoiceCount_le_numAgents_xp I M)
    have hk' : k' = k := Nat.min_eq_right hkn
    let fcList : List ℕ := (List.range n).filter fun u =>
      match M.ofPartner u with | some b => decide (I.rank u b = 1) | none => false
    have hfc_len : k ≤ fcList.length := by
      unfold firstChoiceCount countRank at hfc
      rw [List.countP_eq_length_filter] at hfc
      exact hfc
    let U0 : List ℕ := fcList.take k
    have hU0_len : U0.length = k := by simp [U0, hfc_len]
    have hU0_nodup : U0.Nodup := (List.nodup_range.filter _).take
    have hU0_mem : ∀ u ∈ U0, u < n ∧
        ∃ b, M.ofPartner u = some b ∧ I.rank u b = 1 := by
      intro u hu
      have hu' := List.mem_of_mem_take hu
      simp only [fcList, List.mem_filter, List.mem_range] at hu'
      refine ⟨hu'.1, ?_⟩
      cases hMu : M.ofPartner u with
      | none => simp [hMu] at hu'
      | some b =>
        simp only [hMu, decide_eq_true_eq] at hu'
        exact ⟨b, rfl, hu'.2⟩
    -- Pack `U0` into `r < 2 ^ (k * n.size)` exactly as in `WeightedCircuitSAT_mem_XP`.
    let words : List (List Bool) := U0.map (BitString.binaryWord n.size)
    have hwords_len : ∀ w ∈ words, w.length = n.size := fun w hw => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      exact BitString.length_binaryWord ((hU0_mem j hj).1.trans (Nat.lt_size_self n))
    let bs : List Bool := words.flatten
    have hbs_len : bs.length = k * n.size := by
      have hmap : words.map List.length = List.replicate U0.length n.size := by
        refine List.ext_getElem (by simp [words]) fun idx h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_replicate]
        exact hwords_len _ (List.getElem_mem _)
      rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul, hU0_len]
    let r : ℕ := (BitVec.ofBoolListLE bs).toNat
    have hr_lt : r < 2 ^ fcSearchBits I k := by
      change r < 2 ^ (k' * n.size); rw [hk']
      exact (BitVec.isLt _).trans_eq (by simp [hbs_len])
    have hlow : BitString.lowBits (k * n.size) r = bs := by
      refine List.ext_getElem (by simp [hbs_len]) fun j hj1 hj2 => ?_
      simp only [BitString.lowBits, List.getElem_map, List.getElem_range, r, BitVec.testBit_toNat,
        BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj2, Option.getD_some]
    have hcand : fcCandAgents n k' r = U0 := by
      rw [hk', fcCandAgents, hlow]
      refine List.ext_getElem (by simp [hU0_len]) fun idx h1 h2 => ?_
      simp only [BitString.length_listRows, List.length_map] at h1
      have hidx_w : idx < words.length := by simpa [words, hU0_len] using h1
      simp only [List.getElem_map, BitString.listRows, List.getElem_range]
      rw [BitString.listRow_flatten hwords_len hidx_w, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidx_w, Option.getD_some]
      simp only [words, List.getElem_map, BitString.boundedBinaryValue_eq,
        BitString.binaryValue_binaryWord]
      exact Nat.min_eq_right (hU0_mem _ (List.getElem_mem _)).1.le
    -- Verify every forced edge in `fcForcedEdges I U0` is matched in `M` and pairwise disjoint.
    have hfirst_eq : ∀ u ∈ U0, 0 < (I.prefList u).length ∧
        M.ofPartner u = some ((I.prefList u).getD 0 0) := by
      intro u hu
      obtain ⟨_, b, hMb, hrb⟩ := hU0_mem u hu
      have hb_mem : b ∈ I.prefList u := (hM_stab.1.acceptable hMb).mem_left
      have hpos : 0 < (I.prefList u).length := List.length_pos_of_mem hb_mem
      have hidx : (I.prefList u).idxOf b = 0 := by
        unfold rank at hrb; simp only [hb_mem, ↓reduceIte] at hrb; omega
      have hb_eq : (I.prefList u).getD 0 0 = b := by
        rw [List.getD_eq_getElem _ _ hpos]
        have hget := List.getElem_idxOf (xs := I.prefList u) (List.idxOf_lt_length_of_mem hb_mem)
        simpa [hidx] using hget
      exact ⟨hpos, hb_eq ▸ hMb⟩
    have hF_in_M : ∀ e ∈ fcForcedEdges I U0, M.ofPartner e.1 = some e.2 := by
      intro e he
      unfold fcForcedEdges at he
      rw [List.mem_map] at he
      obtain ⟨u, hu_f, rfl⟩ := he
      exact (hfirst_eq u (List.mem_filter.mp hu_f).1).2
    have hF_nodup : (forcedUsed (fcForcedEdges I U0)).Nodup := by
      let Uf := U0.filter fun u =>
        let v := (I.prefList u).getD 0 0
        !(decide (v ∈ U0) && decide ((I.prefList v).getD 0 0 = u) && decide (v < u))
      have hUf_nodup : Uf.Nodup := hU0_nodup.filter _
      have hUf_sub : ∀ u ∈ Uf, u ∈ U0 := fun u hu => (List.mem_filter.mp hu).1
      have hUf_not_mut : ∀ u ∈ Uf, ∀ v ∈ Uf, (I.prefList u).getD 0 0 ≠ v := by
        intro u hu v hv hEq
        have huM := (hfirst_eq u (hUf_sub u hu)).2
        have hvM := (hfirst_eq v (hUf_sub v hv)).2
        have hv_u : (I.prefList v).getD 0 0 = u :=
          Option.some.inj (hvM.symm.trans (hM_stab.1.symm (hEq ▸ huM)))
        have huv_ne : u ≠ v := hM_stab.1.ne_partner (hEq ▸ huM)
        have hfu := (List.mem_filter.mp hu).2
        have hfv := (List.mem_filter.mp hv).2
        simp only [hEq, hv_u, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at hfu hfv
        have h1 : ¬ (v < u) := by
          rcases hfu with (h | h) | h
          · exact absurd (hUf_sub v hv) h
          · exact absurd trivial h
          · exact h
        have h2 : ¬ (u < v) := by
          rcases hfv with (h | h) | h
          · exact absurd (hUf_sub u hu) h
          · exact absurd trivial h
          · exact h
        omega
      have hflat_nd : ∀ (L : List ℕ), L.Nodup → (∀ u ∈ L, u ∈ Uf) →
          (L.flatMap fun u => [u, (I.prefList u).getD 0 0]).Nodup := by
        intro L; induction L with
        | nil => intros; simp
        | cons x xs ih =>
          intro hnd hsub
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.nodup_append]
          have hx_in : x ∈ Uf := hsub x (List.mem_cons_self ..)
          have hxM := (hfirst_eq x (hUf_sub x hx_in)).2
          refine ⟨?_, ih hnd.2 fun u hu => hsub u (List.mem_cons_of_mem _ hu), fun a ha b hb => ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              List.nodup_nil, not_false_eq_true, and_true]
            exact hM_stab.1.ne_partner hxM
          · simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ha hb
            obtain ⟨y, hy_xs, hb_y⟩ := hb
            have hy_in : y ∈ Uf := hsub y (List.mem_cons_of_mem _ hy_xs)
            have hxy : x ≠ y := fun hEq => hnd.1 (hEq ▸ hy_xs)
            have hyM := (hfirst_eq y (hUf_sub y hy_in)).2
            rcases ha with ha | ha <;> rcases hb_y with hb | hb <;> rw [ha, hb]
            · exact hxy
            · exact (hUf_not_mut y hy_in x hx_in).symm
            · exact hUf_not_mut x hx_in y hy_in
            · intro hEq
              have := Option.some.inj ((hM_stab.1.symm hxM).symm.trans (hM_stab.1.symm (hEq ▸ hyM)))
              exact hxy this
      have hused_eq : forcedUsed (fcForcedEdges I U0) =
          Uf.flatMap fun u => [u, (I.prefList u).getD 0 0] := by
        unfold fcForcedEdges; exact forcedUsed_map _ _
      rw [hused_eq]
      exact hflat_nd Uf hUf_nodup fun _ h => h
    obtain ⟨M', hM'_eq, _, _⟩ := solveForcedEdges_complete hwf hF_nodup ⟨M, hM_stab, hF_in_M⟩
    refine ⟨r, hr_lt, ⟨⟨⟨hwf, hk'⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hcand, List.all_eq_true]
      intro i hi
      rw [List.all_eq_true]
      intro j hj
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        have hi_lt : i < U0.length := by rw [hU0_len, ← hk']; exact List.mem_range.mp hi
        have hj_lt : j < U0.length := by rw [hU0_len, ← hk']; exact List.mem_range.mp hj
        rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hj_lt]
        intro hEq
        exact hij ((List.Nodup.getElem_inj_iff hU0_nodup).mp hEq)
    · rw [hcand, List.all_eq_true]
      intro u hu
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(hU0_mem u hu).1, (hfirst_eq u hu).1⟩
    · rw [hcand, hM'_eq]; rfl

private theorem computableInPolyTime_fcSearchBits :
    ComputableInPolyTime (fun p : SRIInstance × ℕ => fcSearchBits p.1 p.2) encSRINat encUnary := by
  unfold fcSearchBits
  have hn := computableInPolyTime_numAgents.comp (ComputableInPolyTime.fst encSRIInstance encNat)
  have hk := ComputableInPolyTime.snd encSRIInstance encNat
  have hk' := ComputableInPolyTime.binary_min_unary' hn hk
  have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hn)
  exact ComputableInPolyTime.unary_mul' hk' hs

private theorem computableInPolyTime_fcCheckCand :
    ComputableInPolyTime
      (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => fcCheckCand q.1.1.1 q.1.1.2 q.2)
      (encPair (encPair encSRINat encUnary) encUnary) encBool := by
  let EC := encPair (encPair encSRINat encUnary) encUnary
  have hI : ComputableInPolyTime (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.1.1.1)
      EC encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance encNat).comp
      ((ComputableInPolyTime.fst encSRINat encUnary).comp (ComputableInPolyTime.fst _ _))
  have hk : ComputableInPolyTime (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.1.1.2) EC encNat :=
    (ComputableInPolyTime.snd encSRIInstance encNat).comp
      ((ComputableInPolyTime.fst encSRINat encUnary).comp (ComputableInPolyTime.fst _ _))
  have hr_u : ComputableInPolyTime (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.2) EC encUnary :=
    ComputableInPolyTime.snd _ _
  have hr_b := ComputableInPolyTime.unary_to_binary.comp hr_u
  have hn_u : ComputableInPolyTime (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.1.1.1.numAgents)
      EC encUnary := computableInPolyTime_numAgents.comp hI
  have hn_b := ComputableInPolyTime.unary_to_binary.comp hn_u
  have hk'_u := ComputableInPolyTime.binary_min_unary' hn_u hk
  have hk'_b := ComputableInPolyTime.unary_to_binary.comp hk'_u
  have hs_u := ComputableInPolyTime.binary_size.comp hn_b
  have hwidth := ComputableInPolyTime.unary_mul' hk'_u hs_u
  have hlow := ComputableInPolyTime.bitsLow hwidth hr_b
  have hrows := ComputableInPolyTime.bitsRowsWithInput hk'_u hs_u hlow
  have hU_u : ComputableInPolyTime
      (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => fcCandAgents q.1.1.1.numAgents
        (min q.1.1.1.numAgents q.1.1.2) q.2)
      EC (encList encUnary) :=
    poly_congr_xp (ComputableInPolyTime.mapWithInput
      (f := fun (q : ((SRIInstance × ℕ) × ℕ) × ℕ) (w : List Bool) =>
        BitString.boundedBinaryValue q.1.1.1.numAgents w)
      hrows
      (poly_congr_xp (ComputableInPolyTime.bitsBoundedBinaryValueWithInput
        (hn_u.comp (ComputableInPolyTime.fst EC encBits))
        (ComputableInPolyTime.snd EC encBits)) fun _ => by dsimp only [Function.comp_def]))
      fun _ => by dsimp only [Function.comp_def, fcCandAgents]
  have hU_b : ComputableInPolyTime
      (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => fcCandAgents q.1.1.1.numAgents
        (min q.1.1.1.numAgents q.1.1.2) q.2)
      EC (encList encNat) :=
    poly_congr_xp ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hU_u)
      fun _ => by simp
  have hwf_b := computableInPolyTime_isWellFormedBool.comp hI
  have hk_eq := ComputableInPolyTime.decide_eq' hk'_b hk
  have hrk' := ComputableInPolyTime.range.comp hk'_u
  have hnod : ComputableInPolyTime
      (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ =>
        let U := fcCandAgents q.1.1.1.numAgents (min q.1.1.1.numAgents q.1.1.2) q.2
        (List.range (min q.1.1.1.numAgents q.1.1.2)).all fun i =>
          (List.range (min q.1.1.1.numAgents q.1.1.2)).all fun j =>
            decide (i = j) || decide (U.getD i 0 ≠ U.getD j 0))
      EC encBool := by
    let EC2 := encPair EC encUnary
    have hinner : ComputableInPolyTime
        (fun w : ((((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let U := fcCandAgents w.1.1.1.1.1.numAgents
            (min w.1.1.1.1.1.numAgents w.1.1.1.1.2) w.1.1.2
          decide (w.1.2 = w.2) || decide (U.getD w.1.2 0 ≠ U.getD w.2 0))
        (encPair EC2 encUnary) encBool := by
      have hU2 := hU_b.comp ((ComputableInPolyTime.fst EC encUnary).comp
        (ComputableInPolyTime.fst EC2 encUnary))
      have hi2 : ComputableInPolyTime (fun w : ((((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => w.1.2)
          (encPair EC2 encUnary) encUnary :=
        (ComputableInPolyTime.snd EC encUnary).comp (ComputableInPolyTime.fst EC2 encUnary)
      have hj2 : ComputableInPolyTime (fun w : ((((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => w.2)
          (encPair EC2 encUnary) encUnary := ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.unary_to_binary.comp hi2)
          (ComputableInPolyTime.unary_to_binary.comp hj2))
        (ComputableInPolyTime.decide_ne
          (ComputableInPolyTime.listGetDWithInput hU2 hi2 0)
          (ComputableInPolyTime.listGetDWithInput hU2 hj2 0))
    have hmid := ComputableInPolyTime.allWithInput
      (test := fun (w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ) (j : ℕ) =>
        let U := fcCandAgents w.1.1.1.1.numAgents (min w.1.1.1.1.numAgents w.1.1.1.2) w.1.2
        decide (w.2 = j) || decide (U.getD w.2 0 ≠ U.getD j 0))
      (hrk'.comp (ComputableInPolyTime.fst EC encUnary)) hinner
    exact ComputableInPolyTime.allWithInput
      (test := fun (q : ((SRIInstance × ℕ) × ℕ) × ℕ) (i : ℕ) =>
        let U := fcCandAgents q.1.1.1.numAgents (min q.1.1.1.numAgents q.1.1.2) q.2
        (List.range (min q.1.1.1.numAgents q.1.1.2)).all fun j =>
          decide (i = j) || decide (U.getD i 0 ≠ U.getD j 0))
      hrk' hmid
  have hall_u : ComputableInPolyTime
      (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ =>
        (fcCandAgents q.1.1.1.numAgents (min q.1.1.1.numAgents q.1.1.2) q.2).all fun u =>
          decide (u < q.1.1.1.numAgents) && decide (0 < (q.1.1.1.prefList u).length))
      EC encBool := by
    have htest : ComputableInPolyTime
        (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ =>
          decide (w.2 < w.1.1.1.1.numAgents) && decide (0 < (w.1.1.1.1.prefList w.2).length))
        (encPair EC encNat) encBool := by
      have hI2 := hI.comp (ComputableInPolyTime.fst EC encNat)
      have hn2 := hn_b.comp (ComputableInPolyTime.fst EC encNat)
      have hu2 : ComputableInPolyTime (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ => w.2)
          (encPair EC encNat) encNat := ComputableInPolyTime.snd _ _
      have hpl := computableInPolyTime_prefList_binary.comp (hI2.prod hu2)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_lt' hu2 hn2)
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.length_list encNat).comp hpl)))
    exact ComputableInPolyTime.allWithInput
      (test := fun (q : ((SRIInstance × ℕ) × ℕ) × ℕ) (u : ℕ) =>
        decide (u < q.1.1.1.numAgents) && decide (0 < (q.1.1.1.prefList u).length))
      hU_b htest
  have hF : ComputableInPolyTime
      (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ =>
        fcForcedEdges q.1.1.1 (fcCandAgents q.1.1.1.numAgents (min q.1.1.1.numAgents q.1.1.2) q.2))
      EC (encList (encPair encNat encNat)) := by
    unfold fcForcedEdges
    have hftest : ComputableInPolyTime
        (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ =>
          let U := fcCandAgents w.1.1.1.1.numAgents (min w.1.1.1.1.numAgents w.1.1.1.2) w.1.2
          let v := (w.1.1.1.1.prefList w.2).getD 0 0
          !(decide (v ∈ U) && decide ((w.1.1.1.1.prefList v).getD 0 0 = w.2) && decide (v < w.2)))
        (encPair EC encNat) encBool := by
      have hI2 := hI.comp (ComputableInPolyTime.fst EC encNat)
      have hU2 := hU_b.comp (ComputableInPolyTime.fst EC encNat)
      have hu2 : ComputableInPolyTime (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ => w.2)
          (encPair EC encNat) encNat := ComputableInPolyTime.snd _ _
      have hv2 : ComputableInPolyTime
          (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ => (w.1.1.1.1.prefList w.2).getD 0 0)
          (encPair EC encNat) encNat :=
        ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_prefList_binary.comp (hI2.prod hu2))
          (ComputableInPolyTime.const 0) 0
      have hfv2 : ComputableInPolyTime
          (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ =>
            (w.1.1.1.1.prefList ((w.1.1.1.1.prefList w.2).getD 0 0)).getD 0 0)
          (encPair EC encNat) encNat :=
        ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_prefList_binary.comp (hI2.prod hv2))
          (ComputableInPolyTime.const 0) 0
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.decide_mem hU2 hv2)
            (ComputableInPolyTime.decide_eq' hfv2 hu2))
          (ComputableInPolyTime.binary_lt' hv2 hu2))
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (q : ((SRIInstance × ℕ) × ℕ) × ℕ) (u : ℕ) =>
        let U := fcCandAgents q.1.1.1.numAgents (min q.1.1.1.numAgents q.1.1.2) q.2
        let v := (q.1.1.1.prefList u).getD 0 0
        !(decide (v ∈ U) && decide ((q.1.1.1.prefList v).getD 0 0 = u) && decide (v < u)))
      hU_b hftest
    have hmapf : ComputableInPolyTime
        (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ => (w.2, (w.1.1.1.1.prefList w.2).getD 0 0))
        (encPair EC encNat) (encPair encNat encNat) := by
      have hI2 := hI.comp (ComputableInPolyTime.fst EC encNat)
      have hu2 : ComputableInPolyTime (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ => w.2)
          (encPair EC encNat) encNat := ComputableInPolyTime.snd _ _
      exact hu2.prod (ComputableInPolyTime.listGetDWithInput
        (computableInPolyTime_prefList_binary.comp (hI2.prod hu2)) (ComputableInPolyTime.const 0) 0)
    exact ComputableInPolyTime.mapWith
      (f := fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ => (w.2, (w.1.1.1.1.prefList w.2).getD 0 0))
      hmapf (ComputableInPolyTime.id' (encIn := EC)) hfilt
  have hsolve : ComputableInPolyTime
      (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ =>
        (solveForcedEdges q.1.1.1
          (fcForcedEdges q.1.1.1
            (fcCandAgents q.1.1.1.numAgents (min q.1.1.1.numAgents q.1.1.2) q.2))).isSome)
      EC encBool :=
    ComputableInPolyTime.optionIsSome
      (poly_congr_xp (computableInPolyTime_solveForcedEdges.comp (hI.prod hF))
        fun _ => by dsimp only [Function.comp_def])
  exact poly_congr_xp
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hwf_b hk_eq) hnod) hall_u) hsolve)
    fun _ => rfl

private theorem computableInPolyTime_fcForcedSearch :
    ComputableInPolyTime (fun p : (SRIInstance × ℕ) × ℕ => fcForcedSearch p.1.1 p.1.2 p.2)
      (encPair encSRINat encUnary) encBool :=
  ComputableInPolyTime.anyWithInput
    (test := fun (p : (SRIInstance × ℕ) × ℕ) (r : ℕ) => fcCheckCand p.1.1 p.1.2 r)
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encSRINat encUnary))
    computableInPolyTime_fcCheckCand

/-- **Theorem 8 (`XP` membership, `main.tex:838-846`)**: `FC-DEC-SRI` lies in `XP` parameterized
by the target number of first choices `k`. -/
theorem FCDecSRI_mem_XP : FCDecSRI ∈ XP encSRINat (·.2) := by
  obtain ⟨C, D, hO⟩ := computableInPolyTime_fcForcedSearch.exists_computableInO_pad
    computableInPolyTime_fcSearchBits
  have hbound (p : SRIInstance × ℕ) :
      C * 2 ^ (D * fcSearchBits p.1 p.2) * ((encSRINat p).length + 1) ^ D ≤
        C * 2 ^ (D * p.2) * ((encSRINat p).length + 1) ^ (D * p.2 + D) := by
    set L := (encSRINat p).length
    have hnL : p.1.numAgents ≤ L :=
      (numAgents_le_length_encSRIInstance p.1).trans
        (length_le_encPair_left encSRIInstance encNat p)
    have h2s : 2 ^ p.1.numAgents.size ≤ 2 * (L + 1) :=
      (Nat.two_pow_size_le p.1.numAgents).trans (by omega)
    have hexp : 2 ^ (D * fcSearchBits p.1 p.2) ≤ (2 * (L + 1)) ^ (D * p.2) :=
      calc 2 ^ (D * (min p.1.numAgents p.2 * p.1.numAgents.size))
          = (2 ^ p.1.numAgents.size) ^ (D * min p.1.numAgents p.2) := by rw [← pow_mul]; ring
        _ ≤ (2 * (L + 1)) ^ (D * p.2) := (Nat.pow_le_pow_left h2s _).trans
            (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left D (Nat.min_le_right _ _)))
    calc C * 2 ^ (D * fcSearchBits p.1 p.2) * (L + 1) ^ D
        ≤ C * (2 * (L + 1)) ^ (D * p.2) * (L + 1) ^ D := by gcongr
      _ = C * 2 ^ (D * p.2) * (L + 1) ^ (D * p.2 + D) := by rw [mul_pow, pow_add]; ring
  refine mem_XP_iff_exists_computableInO.mpr
    ⟨fun p => fcForcedSearch p.1 p.2 (2 ^ fcSearchBits p.1 p.2),
     fun k => C * 2 ^ (D * k), fun k => D * k + D,
     hO.mono_le hbound hbound, fun p => (fcForcedSearch_eq_true_iff p.1 p.2).symm⟩

/-- **Theorem 8 (operation-count bound, `main.tex:838-846`)**: the number of `k`-element agent
subsets multiplied by the `O(n²)` per-call cost of `solveForcedEdges` is at most `n ^ (k + 2)`. -/
theorem fcForcedSearch_calls_bound (n k : ℕ) :
    Nat.choose n k * n ^ 2 ≤ n ^ (k + 2) := by
  have hch : Nat.choose n k ≤ n ^ k := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k)
  calc Nat.choose n k * n ^ 2
      ≤ n ^ k * n ^ 2 := Nat.mul_le_mul_right _ hch
    _ = n ^ (k + 2) := by rw [pow_add]

end Papers.arxiv_2110_02555
